import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.Common

/-!
# File 6: ephemeral registers

`EphemeralRegister α n` is Bluespec's ephemeral history register `Ehr#(n, α)`: a register that
holds a value of type `α` and has `n` ports. Within one clock cycle:

* port `i` reads the value written by the highest port below `i` that has written in this cycle,
  or the value stored at the start of the cycle if none has (`read`, `read_write_above`,
  `read_write_below`);
* a write on port `i` is seen by the ports above `i`, not by the ports below it;
* at the end of the cycle (`commit`), the write of the highest port that wrote becomes the stored
  value, and no write is pending any more (`commit_fresh`, `commit_write_of_fresh`).

Port `0` always reads the stored value (`read_zero`). One action that reads and writes on a single
port, followed by `commit`, behaves as a plain register (`update_of_fresh`, `update_init`). With two
ports, port `1` reads what port `0` wrote in the same cycle (`read_one_write_zero`), and the write of
port `1` is the one stored (`commit_write_zero_one`): file 7 passes what `collect_e` gathers to
`propagate_e` this way.

File 7 keeps every taint of a tainted LTS in an ephemeral register of its own.
-/

namespace ReachingStar.Bluespec

/-! ## 1. Ephemeral registers -/

/-- An ephemeral history register, Bluespec `Ehr#(n, α)`: the value stored at the start of the
cycle and what each of the `n` ports has written in this cycle.

Arguments:
* `α`: the type of the value.
* `n`: the number of ports. -/
structure EphemeralRegister (α : Type) (n : Nat) where
  /-- The value stored at the start of the cycle. -/
  cur : α
  /-- What each port wrote in this cycle: `none` if it did not write. -/
  writes : Fin n → Option α

namespace EphemeralRegister

variable {α : Type} {n : Nat}

/-- The write of the highest port among `0, …, k - 1` that wrote, if any.

Arguments:
* `w`: what each port wrote.
* `k`: how many ports, from `0`, are considered. -/
def lastBelow (w : Fin n → Option α) : Nat → Option α
  | 0 => none
  | k + 1 => (if h : k < n then w ⟨k, h⟩ else none).or (lastBelow w k)

/-- A register holding `x` with no write in this cycle, Bluespec `mkEhr(x)`.

Arguments:
* `x`: the stored value. -/
def init (x : α) : EphemeralRegister α n := ⟨x, fun _ => none⟩

/-- What port `i` reads: the write of the highest port below `i` in this cycle, or the stored value.

Arguments:
* `r`: the register.
* `i`: the port. -/
def read (r : EphemeralRegister α n) (i : Fin n) : α :=
  (lastBelow r.writes i.val).getD r.cur

/-- Port `i` writes `x` in this cycle.

Arguments:
* `r`: the register.
* `i`: the port.
* `x`: the value written. -/
def write (r : EphemeralRegister α n) (i : Fin n) (x : α) : EphemeralRegister α n :=
  { r with writes := Function.update r.writes i (some x) }

/-- The end of the cycle: the write of the highest port that wrote is stored, and no write is
pending.

Arguments:
* `r`: the register. -/
def commit (r : EphemeralRegister α n) : EphemeralRegister α n :=
  ⟨(lastBelow r.writes n).getD r.cur, fun _ => none⟩

/-- No port has written in this cycle.

Arguments:
* `r`: the register. -/
def Fresh (r : EphemeralRegister α n) : Prop :=
  ∀ i, r.writes i = none

/-- One action in a cycle of its own: port `i` reads, writes `f` of what it read, and the cycle
ends.

Arguments:
* `r`: the register.
* `i`: the port.
* `f`: the new value as a function of the value read. -/
def update (r : EphemeralRegister α n) (i : Fin n) (f : α → α) : EphemeralRegister α n :=
  (r.write i (f (r.read i))).commit

/-- With no write, no port has a last write.

Arguments:
* `k`: the number of ports considered.

Proof: By induction on `k`; each step adds `none`. -/
theorem lastBelow_none (k : Nat) : lastBelow (fun _ : Fin n => (none : Option α)) k = none := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [lastBelow, ih]
    split <;> rfl

/-- With a single write, on port `i`, the last write below `k` is that write iff `i < k`.

Arguments:
* `i`: the port that wrote.
* `x`: the value it wrote.
* `k`: the number of ports considered.

Proof: By induction on `k`. Port `k` wrote iff `k = i`; otherwise it adds `none`. -/
theorem lastBelow_single (i : Fin n) (x : α) (k : Nat) :
    lastBelow (Function.update (fun _ : Fin n => (none : Option α)) i (some x)) k =
      if i.val < k then some x else none := by
  induction k with
  | zero => simp [lastBelow]
  | succ k ih =>
    rw [lastBelow, ih]
    by_cases hk : k = i.val
    · subst hk
      have hfin : (⟨i.val, i.isLt⟩ : Fin n) = i := Fin.eta i i.isLt
      rw [dif_pos i.isLt, hfin, Function.update_apply, if_pos rfl]
      simp
    · have hcell : (if h : k < n then
          Function.update (fun _ : Fin n => (none : Option α)) i (some x) ⟨k, h⟩ else none) =
          none := by
        split
        · rename_i h
          have hne : (⟨k, h⟩ : Fin n) ≠ i := fun he => hk (congrArg Fin.val he)
          rw [Function.update_apply, if_neg hne]
        · rfl
      rw [hcell]
      show (if i.val < k then some x else none) = if i.val < k + 1 then some x else none
      by_cases hi : i.val < k
      · rw [if_pos hi, if_pos (by omega)]
      · rw [if_neg hi, if_neg (by omega)]

/-- A register just built has no pending write.

Arguments:
* `x`: the stored value.

Proof: By definition. -/
theorem init_fresh (x : α) : (init x : EphemeralRegister α n).Fresh :=
  fun _ => rfl

/-- After `commit`, no write is pending.

Arguments:
* `r`: the register.

Proof: By definition. -/
theorem commit_fresh (r : EphemeralRegister α n) : r.commit.Fresh :=
  fun _ => rfl

/-- With no write in this cycle, every port reads the stored value.

Arguments:
* `h`: no port has written.
* `i`: the port.

Proof: The writes are all `none`, so `lastBelow_none`. -/
theorem read_of_fresh {r : EphemeralRegister α n} (h : r.Fresh) (i : Fin n) : r.read i = r.cur := by
  have hw : r.writes = fun _ => none := funext h
  unfold read
  rw [hw, lastBelow_none, Option.getD_none]

/-- Port `0` always reads the stored value: no port is below it.

Arguments:
* `r`: the register.
* `i`: a port numbered `0`.

Proof: `lastBelow _ 0 = none`. -/
theorem read_zero (r : EphemeralRegister α n) (i : Fin n) (hi : i.val = 0) : r.read i = r.cur := by
  show (lastBelow r.writes i.val).getD r.cur = r.cur
  simp only [hi, lastBelow, Option.getD_none]

/-- A write on port `i` is seen by every port above `i` when no other port wrote.

Arguments:
* `x`: the stored value.
* `i`, `j`: the writing and the reading port.
* `y`: the value written.
* `hij`: `i < j`.

Proof: `lastBelow_single`. -/
theorem read_write_above (x : α) (i j : Fin n) (y : α) (hij : i.val < j.val) :
    ((init x : EphemeralRegister α n).write i y).read j = y := by
  show (lastBelow (Function.update (fun _ : Fin n => (none : Option α)) i (some y)) j.val).getD x = y
  rw [lastBelow_single, if_pos hij, Option.getD_some]

/-- A write on port `i` is not seen by the ports up to `i`.

Arguments:
* `x`: the stored value.
* `i`, `j`: the writing and the reading port.
* `y`: the value written.
* `hji`: `j ≤ i`.

Proof: `lastBelow_single`. -/
theorem read_write_below (x : α) (i j : Fin n) (y : α) (hji : j.val ≤ i.val) :
    ((init x : EphemeralRegister α n).write i y).read j = x := by
  show (lastBelow (Function.update (fun _ : Fin n => (none : Option α)) i (some y)) j.val).getD x = x
  rw [lastBelow_single, if_neg (by omega), Option.getD_none]

/-- One write in a cycle with no other write is stored by `commit`.

Arguments:
* `h`: no port had written before.
* `i`: the port.
* `y`: the value written.

Proof: The writes are those of `init`; `lastBelow_single` with `i < n`. -/
theorem commit_write_of_fresh {r : EphemeralRegister α n} (h : r.Fresh) (i : Fin n) (y : α) :
    (r.write i y).commit = init y := by
  have hw : r.writes = fun _ => none := funext h
  show EphemeralRegister.mk ((lastBelow (Function.update r.writes i (some y)) n).getD r.cur)
      (fun _ => none) = EphemeralRegister.mk y (fun _ => none)
  rw [hw, lastBelow_single, if_pos i.isLt, Option.getD_some]

/-- On a register with no pending write, one action in a cycle of its own stores `f` of the stored
value: the register behaves as a plain register.

Arguments:
* `h`: no port has written in this cycle.
* `i`: the port.
* `f`: the update.

Proof: Port `i` reads the stored value (`read_of_fresh`), and `commit_write_of_fresh`. -/
theorem update_of_fresh {r : EphemeralRegister α n} (h : r.Fresh) (i : Fin n) (f : α → α) :
    r.update i f = init (f r.cur) := by
  unfold update
  rw [read_of_fresh h, commit_write_of_fresh h]

/-- `update` on a register just built.

Arguments:
* `x`: the stored value.
* `i`: the port.
* `f`: the update.

Proof: `update_of_fresh` with `init_fresh`. -/
theorem update_init (x : α) (i : Fin n) (f : α → α) :
    (init x : EphemeralRegister α n).update i f = init (f x) :=
  update_of_fresh (init_fresh x) i f

/-- With no pending write, the end of the cycle keeps the stored value.

Arguments:
* `h`: no port has written in this cycle.

Proof: No port has a last write (`lastBelow_none`). -/
theorem commit_of_fresh {r : EphemeralRegister α n} (h : r.Fresh) : r.commit = init r.cur := by
  have hw : r.writes = fun _ => none := funext h
  show EphemeralRegister.mk ((lastBelow r.writes n).getD r.cur) (fun _ => none) =
    EphemeralRegister.mk r.cur (fun _ => none)
  rw [hw, lastBelow_none]
  rfl

/-- Two ports: port `1` reads what port `0` wrote in this cycle.

Arguments:
* `x`: the stored value.
* `y`: the value port `0` writes.

Proof: `read_write_above`, with `0 < 1`. -/
theorem read_one_write_zero (x y : α) :
    ((init x : EphemeralRegister α 2).write 0 y).read 1 = y :=
  read_write_above x 0 1 y (by decide)

/-- Two ports: port `0` writes, then port `1` writes, and the cycle ends: the write of port `1` is
stored.

Arguments:
* `x`: the stored value.
* `y`, `z`: the values ports `0` and `1` write.

Proof: By computation: port `1` is the highest port that wrote. -/
theorem commit_write_zero_one (x y z : α) :
    (((init x : EphemeralRegister α 2).write 0 y).write 1 z).commit = init z :=
  rfl

end EphemeralRegister

end ReachingStar.Bluespec
