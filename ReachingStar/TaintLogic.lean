import ReachingStar.NonInterference
import ReachingStar.EphemeralRegister

/-!
# File 7: taint logic

A taint logic tracks, for a module (file 4) and any LTS on its states, the level of every register;
a taint carries levels of the lattice of file 1. It takes the module as argument.

1. **The general state of a tainted LTS**: `n` registers (`ι` has `n` elements; `Fin n` in
   `TaintedStateN`), register `x` holding a value of type `τ x`, and their taints
   (`TaintedState L ι τ p`). Every register carries two taints (`TaintPair`): the functional taint
   `F`, the level of the information its value may hold, and the timing taint `T`, the level of the
   information that may decide when it got its value. `TaintStore L ι p` keeps every taint in an
   ephemeral register of its own (file 6), with `p` ports; with no pending write an action stores
   the transformer of the stored taints (`TaintStore.levels_act`).
   **Propagation order.** Taint propagates in the order `collect_e < e < propagate_e`, in one clock
   cycle, for every step `e` (rule or method): `collect_e` reads on port `q` the taints of what `e`
   reads (sources and guard) and passes what it gathers through the collect register (an ephemeral
   register, written on port `0`, read on port `1`); `e` computes the values; `propagate_e` writes on
   port `q` the taints of the registers `e` writes (`Propagation`, `Propagation.cycle`,
   `TaintedState.cycle`). From a store with no pending write, the cycle is the action of the step's
   transformer (`Propagation.cycle_of_fresh`, `Propagation.cycle_eq_act`,
   `TaintedState.cycle_of_fresh`), and every transformer is such a propagation
   (`Propagation.ofTrans`).
2. **Taints carry levels.** Taints are ordered component by component (`TaintPair.le_iff`). A taint
   of the registers `ι` is `RegTaint ι L`; the level of a register is the join of its two levels
   (`RegTaint.level`), monotone in the taint (`RegTaint.level_mono`), and higher taints relate more
   states (`RegTaint.lowEquiv_of_le`).
3. **The taint logic of a module** (`TaintLogic L Θ ι τ m`): the registers of a state, the level of
   each register under a taint `θ : Θ`, the initial taint, a transformer for every rule and every
   method, and the sinks of every method: the level of its guard (when it can be called) and of its
   result (what it returns). `Reach` is the set of taints the transformers reach from the initial
   one, whatever the guards. With taints of registers (`Θ = RegTaint ι L`), the **tainted LTS** of
   the module (`TaintLogic.taintedLTS`) runs the module's steps (file 4's `Module.rawLTS`) together
   with the taint store; every store it reaches holds a reachable taint
   (`TaintLogic.taintedLTS_reach`). In the propagation order (`TaintLogic.Ordered`: a propagation
   for every rule and method with the logic's transformer; every logic has one,
   `TaintLogic.Ordered.ofTrans`), the tainted LTS runs every step as one cycle of
   `collect_e < e < propagate_e` (`TaintLogic.Ordered.lts`); its reachable states hold a reachable
   taint with an empty collect register (`Ordered.lts_reach`), and its steps are those of
   `taintedLTS` (`Ordered.lts_step_iff`).
4. **Security policy and sink logic.** A `TaintPolicy` gives the sources (the level of each argument
   of each method) and the level of each call (`vis`: who sees it). The sinks of a call are cleared
   for the observer `o` (`CleanAt`) when, if `o` sees the call, it sees the level of the guard and
   of the result. The logic is untainted for `o` (`Untainted`) when every reachable taint is clean.
5. **Untainted → low equivalence preserved → FNTI.**
   - Reads and writes: a read whose level `o` sees gives the same value on low-equivalent register
     files (`eq_of_untainted`); a sound update keeps them low-equivalent under the new taints
     (`lowEquiv_update`); both at once (`lowEquiv_step`).
   - **Pushing taint** (`RegTaint.push θ x srcs ℓ pc`): a register written from the registers
     `srcs` and from arguments of level `ℓ`, at a moment decided at level `pc`, gets the join of
     their levels (`RegTaint.joinOf`) as functional taint and `pc` as timing taint; the others keep
     theirs. Pushed taints are sound for the write (`RegTaint.soundUpdate_push`), and pushing into the
     taint store of a state is one step of it (`TaintedState.push`, `TaintedState.push_levels`).
   - A taint logic is sound for an observer in an LTS `A` of the module (`TaintLogic.Sound`) when,
     untainted, low equivalence under reachable taints (`TaintLogic.Rel`, file 5's `lowEquiv`)
     unwinds in `A` (file 5's `Unwinds`). For FNI, FI and FNTI, `A` is `⟦M⟧_ORAAT` with `↓F`; for
     TNI, `A` is `⟦M⟧_{S,CA}` with `↓T` lifted to cycles.
   - Then: untainted → low equivalence preserved (`TaintLogic.lowEquiv_preserved`) → FNTI
     (`TaintLogic.TFNI_of_untainted`, through `View.TFNI_of_lowEquiv`), hence FNI and FI
     (`TaintLogic.FNI_of_untainted`, `TaintLogic.FNIHat_of_untainted`), and TNI for a logic sound
     on cycle-accurate (`TaintLogic.TNI_of_untainted`, through `View.TNI_of_lowEquiv`).
6. **A stronger policy respects a weaker one.** `π'` is stronger than `π` (`TaintPolicy.Stronger`)
   when its sources are higher and its calls more visible. For a family of taint logics monotone in
   the policy and the taint (`TaintLogic.MonoFamily`), every taint reachable under `π` is below one
   reachable under `π'` (`TaintLogic.reach_stronger`), so untainted under the stronger policy implies
   untainted under the weaker one (`TaintLogic.untainted_of_stronger`), and FNTI under the weaker one
   (`TaintLogic.TFNI_of_stronger`).

File 12 instantiates the logic for the multiplier (`multTaint`, `multTaint_sound`,
`taint_TFNI_of_logic`, `multFamily_mono`), with every step in the propagation order
(`collect_mulStep < mulStep < propagate_mulStep`, …, `TaintModuleOrdered`).
-/

/-! ## 1. The general state of a tainted LTS: registers, and their taints in ephemeral registers -/

namespace ReachingStar.Bluespec

/-! ### 1.1 Taints, one ephemeral register each -/

/-- The two taints of a register.

Arguments:
* `L`: the security levels. -/
structure TaintPair (L : Type) where
  /-- The functional taint: the level of the information the value may hold. -/
  F : L
  /-- The timing taint: the level of the information that may decide when the value was written. -/
  T : L

/-- An ephemeral register holding one taint, with `p` ports (`Ehr#(p, L)`). The multiplier uses
`p = 2`: port `0` for rules, port `1` for methods.

Arguments:
* `L`: the security levels.
* `p`: the number of ports. -/
abbrev TaintReg (L : Type) (p : Nat := 2) : Type := EphemeralRegister L p

/-- The taints of the registers `ι`, every taint in an ephemeral register of its own with `p`
ports (each a `TaintReg L p`).

Arguments:
* `L`: the security levels.
* `ι`: the registers.
* `p`: the number of ports. -/
structure TaintStore (L : Type) (ι : Type) (p : Nat) where
  /-- The functional taint of each register. -/
  F : ι → EphemeralRegister L p
  /-- The timing taint of each register. -/
  T : ι → EphemeralRegister L p

namespace TaintStore

variable {L ι : Type} {p : Nat}

/-- The taints a port reads.

Arguments:
* `st`: the store.
* `q`: the port. -/
def read (st : TaintStore L ι p) (q : Fin p) : ι → TaintPair L :=
  fun x => ⟨(st.F x).read q, (st.T x).read q⟩

/-- A port writes every taint.

Arguments:
* `st`: the store.
* `q`: the port.
* `t`: the taints written. -/
def write (st : TaintStore L ι p) (q : Fin p) (t : ι → TaintPair L) : TaintStore L ι p :=
  ⟨fun x => (st.F x).write q (t x).F, fun x => (st.T x).write q (t x).T⟩

/-- The end of the cycle: every register commits.

Arguments:
* `st`: the store. -/
def commit (st : TaintStore L ι p) : TaintStore L ι p :=
  ⟨fun x => (st.F x).commit, fun x => (st.T x).commit⟩

/-- One action in a cycle of its own: port `q` reads the taints, writes `f` of them, and the cycle
ends.

Arguments:
* `st`: the store.
* `q`: the port.
* `f`: the transformer. -/
def act (st : TaintStore L ι p) (q : Fin p) (f : (ι → TaintPair L) → ι → TaintPair L) :
    TaintStore L ι p :=
  (st.write q (f (st.read q))).commit

/-- Registers holding the taints `t`, with no write in this cycle.

Arguments:
* `t`: the taints. -/
def init (t : ι → TaintPair L) : TaintStore L ι p :=
  ⟨fun x => EphemeralRegister.init (t x).F, fun x => EphemeralRegister.init (t x).T⟩

/-- The stored taints.

Arguments:
* `st`: the store. -/
def levels (st : TaintStore L ι p) : ι → TaintPair L :=
  fun x => ⟨(st.F x).cur, (st.T x).cur⟩

/-- No register has a pending write.

Arguments:
* `st`: the store. -/
def Fresh (st : TaintStore L ι p) : Prop :=
  ∀ x, (st.F x).Fresh ∧ (st.T x).Fresh

/-- Registers just built hold their taints.

Proof: By definition. -/
theorem levels_init (t : ι → TaintPair L) : (init t : TaintStore L ι p).levels = t := rfl

/-- Registers just built have no pending write.

Proof: `EphemeralRegister.init_fresh` for each. -/
theorem init_fresh (t : ι → TaintPair L) : (init t : TaintStore L ι p).Fresh :=
  fun _ => ⟨EphemeralRegister.init_fresh _, EphemeralRegister.init_fresh _⟩

/-- After an action, no write is pending.

Proof: `EphemeralRegister.commit_fresh` for each. -/
theorem act_fresh (st : TaintStore L ι p) (q : Fin p) (f : (ι → TaintPair L) → ι → TaintPair L) :
    (st.act q f).Fresh :=
  fun _ => ⟨EphemeralRegister.commit_fresh _, EphemeralRegister.commit_fresh _⟩

/-- With no pending write, every port reads the stored taints.

Proof: `EphemeralRegister.read_of_fresh` for each register. -/
theorem read_of_fresh {st : TaintStore L ι p} (h : st.Fresh) (q : Fin p) :
    st.read q = st.levels := by
  funext x
  show (⟨(st.F x).read q, (st.T x).read q⟩ : TaintPair L) = ⟨(st.F x).cur, (st.T x).cur⟩
  rw [EphemeralRegister.read_of_fresh (h x).1, EphemeralRegister.read_of_fresh (h x).2]

/-- With no pending write, an action stores `f` of the stored taints: the store behaves as plain
registers.

Proof: The port reads the stored taints (`read_of_fresh`), and each register stores the one write
of the cycle (`EphemeralRegister.commit_write_of_fresh`). -/
theorem act_of_fresh {st : TaintStore L ι p} (h : st.Fresh) (q : Fin p)
    (f : (ι → TaintPair L) → ι → TaintPair L) : st.act q f = init (f st.levels) := by
  have hr := read_of_fresh h q
  show (TaintStore.mk (fun x => ((st.F x).write q (f (st.read q) x).F).commit)
      (fun x => ((st.T x).write q (f (st.read q) x).T).commit) : TaintStore L ι p) =
    TaintStore.mk (fun x => EphemeralRegister.init (f st.levels x).F)
      (fun x => EphemeralRegister.init (f st.levels x).T)
  rw [hr]
  congr 1 <;> funext x
  · exact EphemeralRegister.commit_write_of_fresh (h x).1 q _
  · exact EphemeralRegister.commit_write_of_fresh (h x).2 q _

/-- The taints stored after an action from a store with no pending write.

Proof: `act_of_fresh`, then `levels_init`. -/
theorem levels_act {st : TaintStore L ι p} (h : st.Fresh) (q : Fin p)
    (f : (ι → TaintPair L) → ι → TaintPair L) : (st.act q f).levels = f st.levels := by
  rw [act_of_fresh h, levels_init]

end TaintStore

/-! ### 1.2 The general tainted state -/

/-- The state of a tainted module: the registers `ι`, register `x` holding a value of type `τ x`,
and their taints, each in an ephemeral register with `p` ports.

Arguments:
* `L`: the security levels.
* `ι`: the registers.
* `τ`: the type of each register.
* `p`: the number of ports of the taint registers. -/
structure TaintedState (L : Type) (ι : Type) (τ : ι → Type) (p : Nat) where
  /-- The value of each register. -/
  regs   : (x : ι) → τ x
  /-- The taints of the registers. -/
  taints : TaintStore L ι p

/-- The state of a tainted module with `n` registers, numbered `0, …, n - 1`.

Arguments:
* `L`: the security levels.
* `n`: the number of registers.
* `τ`: the type of each register.
* `p`: the number of ports of the taint registers. -/
abbrev TaintedStateN (L : Type) (n : Nat) (τ : Fin n → Type) (p : Nat) :=
  TaintedState L (Fin n) τ p

namespace TaintedState

variable {L ι : Type} {τ : ι → Type} {p : Nat}

/-- One action in a cycle of its own: the registers get new values, and port `q` updates the
taints with `f`.

Arguments:
* `s`: the state.
* `regs'`: the new values of the registers.
* `q`: the port.
* `f`: the taint transformer. -/
def step (s : TaintedState L ι τ p) (regs' : (x : ι) → τ x) (q : Fin p)
    (f : (ι → TaintPair L) → ι → TaintPair L) : TaintedState L ι τ p :=
  ⟨regs', s.taints.act q f⟩

/-- Registers holding `v`, with the taints `t` and no pending write.

Arguments:
* `v`: the values.
* `t`: the taints. -/
def init (v : (x : ι) → τ x) (t : ι → TaintPair L) : TaintedState L ι τ p :=
  ⟨v, TaintStore.init t⟩

/-- After a step from a state with no pending write, the taints are `f` of the stored taints.

Arguments:
* `h`: no taint register has a pending write.

Proof: `TaintStore.levels_act`. -/
theorem step_levels {s : TaintedState L ι τ p} (h : s.taints.Fresh) (regs' : (x : ι) → τ x)
    (q : Fin p) (f : (ι → TaintPair L) → ι → TaintPair L) :
    (s.step regs' q f).taints.levels = f s.taints.levels :=
  TaintStore.levels_act h q f

/-- After a step, no taint register has a pending write.

Proof: `TaintStore.act_fresh`. -/
theorem step_fresh (s : TaintedState L ι τ p) (regs' : (x : ι) → τ x) (q : Fin p)
    (f : (ι → TaintPair L) → ι → TaintPair L) : (s.step regs' q f).taints.Fresh :=
  TaintStore.act_fresh _ q f

end TaintedState

/-! ### 1.3 The propagation order: `collect_e < e < propagate_e`

Taint propagates in three rules, scheduled in this order in one clock cycle, for every step `e` (a
rule or a method):

* `collect_e`, before `e`: reads on port `q` the taints of what `e` reads (its sources and its
  guard), gathers what they give (`Propagation.collect`), and writes it on port `0` of the collect
  register, an ephemeral register with two ports holding `Option C`;
* `e` itself: the registers get their new values; it reads and writes no taint;
* `propagate_e`, after `e`: reads port `1` of the collect register, so it sees what `collect_e`
  wrote in this cycle, writes on port `q` the new taints of the registers `e` writes
  (`Propagation.propagate`; the other registers are not written), and clears the collect register
  on port `1`.

`propagate_e` writes only when `collect_e` fired in the same cycle: the collect register is empty
(`none`) at the start of every cycle, and the cycle leaves it empty. `collect_e` reads port `q` and
`propagate_e` writes port `q`, so `collect_e` reads the taints as they were before `e`.

From a store with no pending write and an empty collect register, the cycle stores the transformer
of the step (`Propagation.trans`: `propagate` of what `collect` gathered, at the registers written)
and leaves the collect register empty (`Propagation.cycle_of_fresh`): it is the action of the step
on the store (`Propagation.cycle_eq_act`), and with the values, file 7's `TaintedState.step`
(`TaintedState.cycle_of_fresh`). Every transformer is a propagation in this order
(`Propagation.ofTrans`, `Propagation.ofTrans_trans`), so the order costs no generality. -/

/-- A port writes the taints of the registers `w` gives (`none`: that register is not written).

Arguments:
* `st`: the store.
* `q`: the port.
* `w`: the taint written to each register, if any. -/
def TaintStore.writeSome {L ι : Type} {p : Nat} (st : TaintStore L ι p) (q : Fin p)
    (w : ι → Option (TaintPair L)) : TaintStore L ι p :=
  ⟨fun x => (w x).elim (st.F x) (fun t => (st.F x).write q t.F),
    fun x => (w x).elim (st.T x) (fun t => (st.T x).write q t.T)⟩

/-- From a store with no pending write, writing the taints of some registers and ending the cycle
stores them; the other registers keep their taints.

Arguments:
* `h`: no taint register has a pending write.
* `q`: the port.
* `w`: the taint written to each register, if any.

Proof: Register by register: a written register stores its one write
(`EphemeralRegister.commit_write_of_fresh`), the others keep their value
(`EphemeralRegister.commit_of_fresh`). -/
theorem TaintStore.commit_writeSome_of_fresh {L ι : Type} {p : Nat} {st : TaintStore L ι p}
    (h : st.Fresh) (q : Fin p) (w : ι → Option (TaintPair L)) :
    (st.writeSome q w).commit = TaintStore.init (fun x => (w x).getD (st.levels x)) := by
  show (TaintStore.mk (fun x => ((w x).elim (st.F x) (fun t => (st.F x).write q t.F)).commit)
      (fun x => ((w x).elim (st.T x) (fun t => (st.T x).write q t.T)).commit) : TaintStore L ι p) =
    TaintStore.mk (fun x => EphemeralRegister.init ((w x).getD (st.levels x)).F)
      (fun x => EphemeralRegister.init ((w x).getD (st.levels x)).T)
  congr 1 <;> funext x <;> cases hw : w x with
  | none =>
    first
      | exact EphemeralRegister.commit_of_fresh (h x).1
      | exact EphemeralRegister.commit_of_fresh (h x).2
  | some t =>
    first
      | exact EphemeralRegister.commit_write_of_fresh (h x).1 q t.F
      | exact EphemeralRegister.commit_write_of_fresh (h x).2 q t.T

/-- The taint propagation of one step `e`, in two halves: `collect_e` and `propagate_e`.

Arguments:
* `L`: the security levels.
* `ι`: the registers.
* `C`: what `collect_e` gathers and passes to `propagate_e`. -/
structure Propagation (L ι C : Type) where
  /-- `collect_e`: what the taints `e` reads (its sources and its guard) give, gathered before `e`. -/
  collect : (ι → TaintPair L) → C
  /-- `propagate_e`: the new taint of each register `e` writes, from what `collect_e` gathered
  (`none`: the register is not written), written after `e`. -/
  propagate : C → ι → Option (TaintPair L)

namespace Propagation

variable {L ι C : Type} {p : Nat}

/-- The taints after the step: `propagate` of what `collect` gathered, at the registers written; the
others keep their taint.

Arguments:
* `P`: the propagation.
* `θ`: the taints before the step. -/
def trans (P : Propagation L ι C) (θ : ι → TaintPair L) : ι → TaintPair L :=
  fun x => (P.propagate (P.collect θ) x).getD (θ x)

/-- A transformer as a propagation in the order `collect_e < e < propagate_e`: `collect_e` gathers
the new taints, and `propagate_e` writes them to every register.

Arguments:
* `f`: the transformer. -/
def ofTrans (f : (ι → TaintPair L) → ι → TaintPair L) : Propagation L ι (ι → TaintPair L) :=
  ⟨f, fun c x => some (c x)⟩

/-- `ofTrans f` propagates as `f`.

Proof: By definition. -/
theorem ofTrans_trans (f : (ι → TaintPair L) → ι → TaintPair L) : (ofTrans f).trans = f :=
  rfl

/-- One clock cycle of `collect_e < e < propagate_e` on the taints: the store and the collect
register before and after. `e` touches no taint, so it does not appear here (see
`TaintedState.cycle`).

Arguments:
* `P`: the propagation of `e`.
* `q`: the port of the taint registers.
* `st`: the taint store.
* `cr`: the collect register. -/
def cycle (P : Propagation L ι C) (q : Fin p) (st : TaintStore L ι p)
    (cr : EphemeralRegister (Option C) 2) : TaintStore L ι p × EphemeralRegister (Option C) 2 :=
  -- `collect_e`: reads the taints on port `q`, writes the collect register on port `0`
  let cr₁ := cr.write 0 (some (P.collect (st.read q)))
  -- `e`: no taint is read or written
  -- `propagate_e`: reads the collect register on port `1`, writes the taints on port `q`,
  -- clears the collect register on port `1`
  let st₂ := (cr₁.read 1).elim st (fun c => st.writeSome q (P.propagate c))
  (st₂.commit, (cr₁.write 1 none).commit)

/-- From a store with no pending write and an empty collect register, the cycle stores the
transformer of the step and leaves the collect register empty.

Arguments:
* `h`: no taint register has a pending write.
* `q`: the port.

Proof: `collect_e` reads the stored taints (`TaintStore.read_of_fresh`); `propagate_e` reads what
`collect_e` wrote (`EphemeralRegister.read_one_write_zero`) and its writes are stored
(`TaintStore.commit_writeSome_of_fresh`); the clearing write of port `1` is stored
(`EphemeralRegister.commit_write_zero_one`). -/
theorem cycle_of_fresh (P : Propagation L ι C) {st : TaintStore L ι p} (h : st.Fresh) (q : Fin p) :
    P.cycle q st (EphemeralRegister.init none) =
      (TaintStore.init (P.trans st.levels), EphemeralRegister.init none) := by
  unfold cycle
  simp only [EphemeralRegister.read_one_write_zero, Option.elim, EphemeralRegister.commit_write_zero_one,
    TaintStore.commit_writeSome_of_fresh h, TaintStore.read_of_fresh h]
  rfl

/-- From a store with no pending write and an empty collect register, the taints after the cycle
are the action of the step's transformer (`TaintStore.act`): the propagation order gives the atomic
step.

Arguments:
* `h`: no taint register has a pending write.
* `q`: the port.

Proof: `cycle_of_fresh` and `TaintStore.act_of_fresh`. -/
theorem cycle_eq_act (P : Propagation L ι C) {st : TaintStore L ι p} (h : st.Fresh) (q : Fin p) :
    (P.cycle q st (EphemeralRegister.init none)).1 = st.act q P.trans := by
  rw [cycle_of_fresh P h q, TaintStore.act_of_fresh h]

/-- After the cycle, no taint register has a pending write.

Proof: `TaintStore.commit` leaves none. -/
theorem cycle_fresh (P : Propagation L ι C) (q : Fin p) (st : TaintStore L ι p)
    (cr : EphemeralRegister (Option C) 2) : (P.cycle q st cr).1.Fresh :=
  fun _ => ⟨EphemeralRegister.commit_fresh _, EphemeralRegister.commit_fresh _⟩

/-- From a store with no pending write and an empty collect register, the stored taints after the
cycle are the transformer of the stored ones.

Proof: `cycle_of_fresh`, then `TaintStore.levels_init`. -/
theorem cycle_levels (P : Propagation L ι C) {st : TaintStore L ι p} (h : st.Fresh) (q : Fin p) :
    (P.cycle q st (EphemeralRegister.init none)).1.levels = P.trans st.levels := by
  rw [cycle_of_fresh P h q, TaintStore.levels_init]

end Propagation

/-- One clock cycle of `collect_e < e < propagate_e` on a tainted state: `collect_e` reads the
taints, `e` gives the registers their new values, `propagate_e` writes the taints of the registers
`e` writes.

Arguments:
* `s`: the state.
* `P`: the propagation of `e`.
* `q`: the port of the taint registers.
* `regs'`: the values `e` writes.
* `cr`: the collect register. -/
def TaintedState.cycle {L ι C : Type} {τ : ι → Type} {p : Nat} (s : TaintedState L ι τ p)
    (P : Propagation L ι C) (q : Fin p) (regs' : (x : ι) → τ x)
    (cr : EphemeralRegister (Option C) 2) : TaintedState L ι τ p × EphemeralRegister (Option C) 2 :=
  (⟨regs', (P.cycle q s.taints cr).1⟩, (P.cycle q s.taints cr).2)

/-- From a state with no pending taint write and an empty collect register, the cycle
`collect_e < e < propagate_e` is the step of the transformer (`TaintedState.step`), and leaves the
collect register empty.

Arguments:
* `h`: no taint register has a pending write.

Proof: `Propagation.cycle_of_fresh` and `TaintStore.act_of_fresh`. -/
theorem TaintedState.cycle_of_fresh {L ι C : Type} {τ : ι → Type} {p : Nat}
    {s : TaintedState L ι τ p} (h : s.taints.Fresh) (P : Propagation L ι C) (q : Fin p)
    (regs' : (x : ι) → τ x) :
    s.cycle P q regs' (EphemeralRegister.init none) =
      (s.step regs' q P.trans, EphemeralRegister.init none) := by
  unfold TaintedState.cycle TaintedState.step
  rw [Propagation.cycle_of_fresh P h q, TaintStore.act_of_fresh h]

end ReachingStar.Bluespec

open BluespecPrelude
open BluespecVerification

namespace ReachingStar.Security

open ReachingStar.Bluespec


/-! ## 2. Taints carry levels -/

section TaintsCarryLevels

variable {L ι : Type}

/-- Taints are ordered component by component: functional with functional, timing with timing. -/
instance instPreorderTaintPair [Preorder L] : Preorder (TaintPair L) :=
  Preorder.lift fun p => (p.F, p.T)

/-- `p ≤ q` for taints: both levels are below.

Proof: By definition. -/
theorem _root_.ReachingStar.Bluespec.TaintPair.le_iff [Preorder L] {p q : TaintPair L} :
    p ≤ q ↔ p.F ≤ q.F ∧ p.T ≤ q.T :=
  Iff.rfl

/-- A taint of the registers `ι`: a functional and a timing level for each, the levels the store of
section 1 holds (`TaintStore.levels`).

Arguments:
* `ι`: the registers.
* `L`: the security levels. -/
abbrev RegTaint (ι L : Type) : Type := ι → TaintPair L

/-- The level of register `x` under the taint `θ`: the join of its functional and timing levels.

Arguments:
* `θ`: the taint.
* `x`: the register. -/
def RegTaint.level [Lattice L] (θ : RegTaint ι L) (x : ι) : L := (θ x).F ⊔ (θ x).T

/-- The level of a register grows with the taint.

Arguments:
* `h`: `θ ≤ θ'`, register by register.
* `x`: the register.

Proof: `sup_le_sup` on the two levels (`TaintPair.le_iff`). -/
theorem RegTaint.level_mono [Lattice L] {θ θ' : RegTaint ι L} (h : θ ≤ θ') (x : ι) :
    RegTaint.level θ x ≤ RegTaint.level θ' x :=
  sup_le_sup (TaintPair.le_iff.mp (h x)).1 (TaintPair.le_iff.mp (h x)).2

/-- The taint at `⊥`: nothing is secret.

Arguments:
* `ι`: the registers. -/
def RegTaint.bot [Lattice L] [OrderBot L] (ι : Type) : RegTaint ι L := fun _ => ⟨⊥, ⊥⟩

/-- Under the taint at `⊥`, every register is at `⊥`.

Proof: `⊥ ⊔ ⊥ = ⊥`, by antisymmetry. -/
theorem RegTaint.level_bot [Lattice L] [OrderBot L] (x : ι) :
    RegTaint.level (RegTaint.bot (L := L) ι) x = ⊥ := by
  show (⊥ : L) ⊔ ⊥ = ⊥
  exact le_antisymm (sup_le le_rfl le_rfl) le_sup_left

/-- Higher taints relate more states: low equivalence under `θ` is low equivalence under any
`θ' ≥ θ`.

Arguments:
* `h`: `θ ≤ θ'`.
* `hl`: the states are low-equivalent under `θ`.

Proof: `lowEquiv_anti` (file 5) with `RegTaint.level_mono`. -/
theorem RegTaint.lowEquiv_of_le [Lattice L] {S : Type} {τ : ι → Type}
    {regs : S → (x : ι) → τ x} {θ θ' : RegTaint ι L} (h : θ ≤ θ') {o : L} {s s' : S}
    (hl : lowEquiv regs (RegTaint.level θ) o s s') : lowEquiv regs (RegTaint.level θ') o s s' :=
  lowEquiv_anti (RegTaint.level_mono h) hl

end TaintsCarryLevels

/-! ## 3. The taint logic of a module -/

/-- A taint logic for the module `m`, with levels `L` and taints `Θ`.

Arguments:
* `L`: the security levels.
* `Θ`: the taints (for the multiplier, its `Taint L`).
* `ι`: the registers.
* `τ`: the type of each register.
* `m`: the module. -/
structure TaintLogic (L Θ ι : Type) (τ : ι → Type) {R M : Type} (m : Bluespec.Module R M) where
  /-- The registers of a state. -/
  regs : m.State → (x : ι) → τ x
  /-- The level of each register under a taint. -/
  level : Θ → ι → L
  /-- The taint of the initial state. -/
  init : Θ
  /-- The transformer of each rule. -/
  rule : R → Θ → Θ
  /-- The transformer of each method; it reads the levels of the arguments (the sources). -/
  meth : M → Θ → Θ
  /-- The sink of a call: the level of its guard, which decides when it can be called. -/
  guard : M → Θ → L
  /-- The sink of a call: the level of its result. -/
  result : M → Θ → L

namespace TaintLogic

variable {L Θ ι : Type} {τ : ι → Type} {R M : Type} {m : Bluespec.Module R M}

/-- The taints the transformers reach from the initial taint, through any rule or method, whether or
not its guard holds.

Arguments:
* `T`: the taint logic. -/
inductive Reach (T : TaintLogic L Θ ι τ m) : Θ → Prop where
  /-- The initial taint. -/
  | init : Reach T T.init
  /-- A rule. -/
  | rule (r : R) {θ : Θ} : Reach T θ → Reach T (T.rule r θ)
  /-- A method. -/
  | meth (n : M) {θ : Θ} : Reach T θ → Reach T (T.meth n θ)

/-- The transformer of one step of the module: a rule's, or the method's of a call.

Arguments:
* `T`: the taint logic.
* the step (Star's `MethodOrRule`, file 4). -/
def trans (T : TaintLogic L Θ ι τ m) : MethodOrRule R M → Θ → Θ
  | .rule r => T.rule r
  | .method n _ => T.meth n

/-- A reachable taint stays reachable through the transformer of any step.

Arguments:
* `h`: `θ` is reachable.
* `ev`: the step.

Proof: By cases on the step: `Reach.rule` or `Reach.meth`. -/
theorem Reach.trans {T : TaintLogic L Θ ι τ m} {θ : Θ} (h : T.Reach θ) (ev : MethodOrRule R M) :
    T.Reach (T.trans ev θ) := by
  cases ev with
  | rule r => exact Reach.rule r h
  | method n _ => exact Reach.meth n h

/-- The tainted LTS of `m` under a logic whose taints are taints of registers: a state is the
state of the module and the taint store (every taint in an ephemeral register, port `q` used by
every step), and a step is a step of the module (a rule or a call, file 4's `Module.rawLTS`) with
the logic's transformer of that step applied to the store. It starts from `init` with the initial
taint stored and no pending write.

Arguments:
* `T`: the taint logic.
* `q`: the port of the taint registers that the steps use.
* `init`: the initial state of the module. -/
def taintedLTS {p : Nat} (T : TaintLogic L (RegTaint ι L) ι τ m) (q : Fin p) (init : m.State) :
    LTS (m.State × TaintStore L ι p) (MethodOrRule R M) where
  T := {t | (m.rawLTS init).Step t.1.1 t.2.1 t.2.2.1 ∧ t.2.2.2 = t.1.2.act q (T.trans t.2.1)}
  I := (init, TaintStore.init T.init)

/-- Every state reachable in the tainted LTS has a taint store with no pending write, holding a
taint the logic reaches.

Arguments:
* `h`: the state is reachable from the initial state.

Proof: By induction on the path. The initial store is fresh and holds the initial taint. A step
acts on a fresh store, so the stored taint becomes the transformer of the step applied to the
stored one (`TaintStore.levels_act`), which is reachable (`Reach.trans`). -/
theorem taintedLTS_reach {p : Nat} {T : TaintLogic L (RegTaint ι L) ι τ m} {q : Fin p}
    {init : m.State} {x : m.State × TaintStore L ι p}
    (h : (T.taintedLTS q init).Reachable (T.taintedLTS q init).I x) :
    x.2.Fresh ∧ T.Reach x.2.levels := by
  unfold LTS.Reachable at h
  induction h with
  | refl => exact ⟨TaintStore.init_fresh _, Reach.init⟩
  | @tail b c _ hst ih =>
    obtain ⟨hfresh, hreach⟩ := ih
    obtain ⟨ev, -, hact⟩ := hst
    have hc : c.2 = b.2.act q (T.trans ev) := hact
    rw [hc]
    refine ⟨TaintStore.act_fresh _ q _, ?_⟩
    rw [TaintStore.levels_act hfresh]
    exact Reach.trans hreach ev


/-! ### 3.1 The tainted LTS in the propagation order

A logic on taints of registers propagates in the order `collect_e < e < propagate_e` when every
rule and every method has a propagation (section 1.3) whose transformer is the logic's
(`TaintLogic.Ordered`). Every logic does (`TaintLogic.Ordered.ofTrans`). The tainted LTS in this
order (`TaintLogic.Ordered.lts`) runs every step as one cycle of its three rules, with the taint
store and the collect register. Its reachable states have no pending taint write, an empty collect
register and a taint the logic reaches (`Ordered.lts_reach`), and from those states its steps are
the steps of `taintedLTS` (`Ordered.lts_step_iff`). -/

/-- The logic `T` propagates in the order `collect_e < e < propagate_e`: the propagation of each
rule and method, with the logic's transformer.

Arguments:
* `T`: the taint logic.
* `C`: what `collect_e` gathers. -/
structure Ordered (T : TaintLogic L (RegTaint ι L) ι τ m) (C : Type) where
  /-- `collect_r` and `propagate_r` of each rule `r`. -/
  rule : R → Propagation L ι C
  /-- `collect_n` and `propagate_n` of each method `n`. -/
  meth : M → Propagation L ι C
  /-- The propagation of a rule gives the logic's transformer. -/
  rule_trans : ∀ r, (rule r).trans = T.rule r
  /-- The propagation of a method gives the logic's transformer. -/
  meth_trans : ∀ n, (meth n).trans = T.meth n

namespace Ordered

variable {T : TaintLogic L (RegTaint ι L) ι τ m} {C : Type}

/-- Every logic propagates in the order `collect_e < e < propagate_e`: `collect_e` gathers the new
taints, `propagate_e` writes them.

Arguments:
* `T`: the taint logic. -/
def ofTrans (T : TaintLogic L (RegTaint ι L) ι τ m) : T.Ordered (RegTaint ι L) :=
  ⟨fun r => Propagation.ofTrans (T.rule r), fun n => Propagation.ofTrans (T.meth n),
    fun _ => rfl, fun _ => rfl⟩

/-- The propagation of one step of the module: a rule's, or the method's of a call.

Arguments:
* `O`: the order.
* the step. -/
def prop (O : T.Ordered C) : MethodOrRule R M → Propagation L ι C
  | .rule r => O.rule r
  | .method n _ => O.meth n

/-- The propagation of a step gives the logic's transformer of that step.

Arguments:
* `O`: the order.
* `e`: the step.

Proof: By cases on the step: `rule_trans` or `meth_trans`. -/
theorem prop_trans (O : T.Ordered C) (e : MethodOrRule R M) : (O.prop e).trans = T.trans e := by
  cases e with
  | rule r => exact O.rule_trans r
  | method n _ => exact O.meth_trans n

/-- The tainted LTS of `m` in the order `collect_e < e < propagate_e`: a state is the state of the
module, the taint store and the collect register; a step `e` is a step of the module with one cycle
of `collect_e`, `e`, `propagate_e` on the store and the collect register. It starts from `init`
with the initial taint stored, no pending write and an empty collect register.

Arguments:
* `O`: the order.
* `q`: the port of the taint registers.
* `init`: the initial state of the module. -/
def lts {p : Nat} (O : T.Ordered C) (q : Fin p) (init : m.State) :
    LTS (m.State × (TaintStore L ι p × EphemeralRegister (Option C) 2)) (MethodOrRule R M) where
  T := {t | (m.rawLTS init).Step t.1.1 t.2.1 t.2.2.1 ∧
    t.2.2.2 = (O.prop t.2.1).cycle q t.1.2.1 t.1.2.2}
  I := (init, (TaintStore.init T.init, EphemeralRegister.init none))

/-- Every reachable state of the tainted LTS in the propagation order has no pending taint write,
an empty collect register, and a taint the logic reaches.

Arguments:
* `h`: the state is reachable from the initial state.

Proof: By induction on the path. A cycle from such a state stores the transformer of the step and
leaves the collect register empty (`Propagation.cycle_of_fresh`), and the transformer is the logic's
(`prop_trans`), which keeps the taint reachable (`Reach.trans`). -/
theorem lts_reach {p : Nat} {O : T.Ordered C} {q : Fin p} {init : m.State}
    {x : m.State × (TaintStore L ι p × EphemeralRegister (Option C) 2)}
    (h : (O.lts q init).Reachable (O.lts q init).I x) :
    x.2.1.Fresh ∧ x.2.2 = EphemeralRegister.init none ∧ T.Reach x.2.1.levels := by
  unfold LTS.Reachable at h
  induction h with
  | refl => exact ⟨TaintStore.init_fresh _, rfl, Reach.init⟩
  | @tail b c _ hst ih =>
    obtain ⟨hfresh, hcr, hreach⟩ := ih
    obtain ⟨ev, -, hcyc⟩ := hst
    have hc : c.2 = (O.prop ev).cycle q b.2.1 b.2.2 := hcyc
    rw [hcr, Propagation.cycle_of_fresh _ hfresh q] at hc
    rw [hc]
    refine ⟨TaintStore.init_fresh _, rfl, ?_⟩
    rw [TaintStore.levels_init, prop_trans]
    exact Reach.trans hreach ev

/-- From a state with no pending taint write and an empty collect register, a step of the tainted
LTS in the propagation order is a step of `taintedLTS` that leaves the collect register empty.

Arguments:
* `h`: no taint register has a pending write.

Proof: The cycle is the action of the step's transformer (`Propagation.cycle_of_fresh`,
`TaintStore.act_of_fresh`), which is the logic's (`prop_trans`). -/
theorem lts_step_iff {p : Nat} (O : T.Ordered C) (q : Fin p) (init : m.State) {s s' : m.State}
    {st st' : TaintStore L ι p} {cr' : EphemeralRegister (Option C) 2} (h : st.Fresh)
    (e : MethodOrRule R M) :
    (O.lts q init).Step (s, (st, EphemeralRegister.init none)) e (s', (st', cr')) ↔
      (T.taintedLTS q init).Step (s, st) e (s', st') ∧ cr' = EphemeralRegister.init none := by
  show ((m.rawLTS init).Step s e s' ∧ (st', cr') = (O.prop e).cycle q st (EphemeralRegister.init none)) ↔
    ((m.rawLTS init).Step s e s' ∧ st' = st.act q (T.trans e)) ∧ cr' = EphemeralRegister.init none
  rw [Propagation.cycle_of_fresh _ h q, TaintStore.act_of_fresh h, prop_trans, Prod.mk.injEq]
  exact ⟨fun ⟨hs, h1, h2⟩ => ⟨⟨hs, h1⟩, h2⟩, fun ⟨⟨hs, h1⟩, h2⟩ => ⟨hs, h1, h2⟩⟩

end Ordered

/-! ## 4. Security policy and sink logic -/

/-- The sinks of `θ` are clean for the observer `o`: for every call `o` sees (`vis n ≤ o`), `o` sees
the level of its guard and of its result.

Arguments:
* `T`: the taint logic.
* `vis`: the level of each call.
* `o`: the level of the observer.
* `θ`: the taint. -/
def CleanAt [LE L] (T : TaintLogic L Θ ι τ m) (vis : M → L) (o : L) (θ : Θ) : Prop :=
  ∀ n, vis n ≤ o → T.guard n θ ≤ o ∧ T.result n θ ≤ o

/-- The logic is untainted for `o`: every reachable taint is clean.

Arguments:
* `T`: the taint logic.
* `vis`: the level of each call.
* `o`: the level of the observer. -/
def Untainted [LE L] (T : TaintLogic L Θ ι τ m) (vis : M → L) (o : L) : Prop :=
  ∀ θ, T.Reach θ → T.CleanAt vis o θ

/-- The sinks of a call `o` sees are below `o` when the logic is untainted.

Arguments:
* `h`: the logic is untainted.
* `hθ`: `θ` is reachable.
* `hn`: `o` sees the call.

Proof: By definition. -/
theorem Untainted.guard_le [LE L] {T : TaintLogic L Θ ι τ m} {vis : M → L} {o : L}
    (h : T.Untainted vis o) {θ : Θ} (hθ : T.Reach θ) {n : M} (hn : vis n ≤ o) :
    T.guard n θ ≤ o :=
  (h θ hθ n hn).1

/-- The result of a call `o` sees is below `o` when the logic is untainted.

Arguments:
* `h`: the logic is untainted.
* `hθ`: `θ` is reachable.
* `hn`: `o` sees the call.

Proof: By definition. -/
theorem Untainted.result_le [LE L] {T : TaintLogic L Θ ι τ m} {vis : M → L} {o : L}
    (h : T.Untainted vis o) {θ : Θ} (hθ : T.Reach θ) {n : M} (hn : vis n ≤ o) :
    T.result n θ ≤ o :=
  (h θ hθ n hn).2

end TaintLogic

/-- A policy for a taint logic: its sources and the visibility of its sinks.

Arguments:
* `L`: the security levels.
* `M`: the method names. -/
structure TaintPolicy (L M : Type) where
  /-- The sources: the level of argument `k` of every call of `n`. -/
  src : M → Nat → L
  /-- The level of every call of `n`: an observer at or above it sees the call, and its sinks. -/
  vis : M → L

/-- `π'` is stronger than `π`: every source is at least as high, and every call at least as
visible.

Arguments:
* `π'`: the stronger policy.
* `π`: the weaker policy. -/
def TaintPolicy.Stronger {L M : Type} [LE L] (π' π : TaintPolicy L M) : Prop :=
  (∀ n k, π.src n k ≤ π'.src n k) ∧ ∀ n, π'.vis n ≤ π.vis n

/-- Every policy is stronger than itself.

Proof: `le_rfl` everywhere. -/
theorem TaintPolicy.Stronger.refl {L M : Type} [Preorder L] (π : TaintPolicy L M) :
    π.Stronger π :=
  ⟨fun _ _ => le_rfl, fun _ => le_rfl⟩

/-- Stronger is transitive.

Arguments:
* `h₁`: `π''` is stronger than `π'`.
* `h₂`: `π'` is stronger than `π`.

Proof: `le_trans` for the sources and for the calls. -/
theorem TaintPolicy.Stronger.trans {L M : Type} [Preorder L] {π π' π'' : TaintPolicy L M}
    (h₁ : π''.Stronger π') (h₂ : π'.Stronger π) : π''.Stronger π :=
  ⟨fun n k => le_trans (h₂.1 n k) (h₁.1 n k), fun n => le_trans (h₁.2 n) (h₂.2 n)⟩

/-! ## 5. Untainted → low equivalence preserved → FNTI

### Reads and writes of a register file -/

section ReadsAndWrites

variable {S ι L : Type} {τ : ι → Type}

variable {regs : S → (x : ι) → τ x} {lv lv' : ι → L} {o o' : L} {s s' s'' : S}

/-- `f` reads only the registers in `D`: register files that agree on `D` give the same result.

Arguments:
* `f`: a function of the register file.
* `D`: the registers it may read. -/
def ReadsOnly {α : Sort _} (f : ((x : ι) → τ x) → α) (D : ι → Prop) : Prop :=
  ∀ r r' : (x : ι) → τ x, (∀ y, D y → r y = r' y) → f r = f r'

/-- `f` has the level `ℓ` under the taints `lv`: it reads only registers of level `≤ ℓ`.

Arguments:
* `lv`: the level of each register.
* `ℓ`: the level of the result.
* `f`: a function of the register file (a guard, a returned value). -/
def HasLevel [LE L] {α : Sort _} (lv : ι → L) (ℓ : L) (f : ((x : ι) → τ x) → α) : Prop :=
  ReadsOnly f (fun y => lv y ≤ ℓ)

/-- The taints `lv'` after the update `f` are sound for the taints `lv` before it: each new
register reads only registers whose old taint is below its new taint.

Arguments:
* `lv`, `lv'`: the taints before and after.
* `f`: the update of the register file. -/
def SoundUpdate [LE L] (lv lv' : ι → L) (f : ((x : ι) → τ x) → (x : ι) → τ x) : Prop :=
  ∀ x, ReadsOnly (fun r => f r x) (fun y => lv y ≤ lv' x)

/-- A value of level `ℓ` also has every higher level.

Arguments:
* `hf`: `f` has the level `ℓ`.
* `h`: `ℓ ≤ ℓ'`.

Proof: The registers below `ℓ` are below `ℓ'`. -/
theorem HasLevel.mono [Preorder L] {α : Sort _} {f : ((x : ι) → τ x) → α} {ℓ ℓ' : L}
    (hf : HasLevel lv ℓ f) (h : ℓ ≤ ℓ') : HasLevel lv ℓ' f :=
  fun r r' hrr => hf r r' fun y hy => hrr y (le_trans hy h)

/-- Untainted reads: a value whose level `o` sees is the same on low-equivalent register files.
For a guard: the method is ready on both or on neither; for a returned value: both return the same.

Arguments:
* `hf`: `f` has the level `ℓ`.
* `hℓ`: `o` sees `ℓ` (the read is untainted for `o`).
* `h`: the two register files are low-equivalent.

Proof: The registers `f` reads have levels `≤ ℓ ≤ o`, where the files agree. -/
theorem eq_of_untainted [Preorder L] {α : Sort _} {f : ((x : ι) → τ x) → α} {ℓ : L}
    {r r' : (x : ι) → τ x} (hf : HasLevel lv ℓ f) (hℓ : ℓ ≤ o)
    (h : lowEquiv (fun r : (x : ι) → τ x => r) lv o r r') : f r = f r' :=
  hf r r' fun y hy => h y (le_trans hy hℓ)

/-- Untainted updates preserve low equivalence: with sound taints, low-equivalent register files
stay low-equivalent under the new taints.

Arguments:
* `hf`: the taints `lv'` are sound for the update `f`.
* `h`: the two register files are low-equivalent under `lv`.

Proof: A register `x` with `lv' x ≤ o` reads only registers `y` with `lv y ≤ lv' x ≤ o`, where the
files agree. -/
theorem lowEquiv_update [Preorder L] {f : ((x : ι) → τ x) → (x : ι) → τ x}
    {r r' : (x : ι) → τ x} (hf : SoundUpdate lv lv' f)
    (h : lowEquiv (fun r : (x : ι) → τ x => r) lv o r r') :
    lowEquiv (fun r : (x : ι) → τ x => r) lv' o (f r) (f r') :=
  fun x hx => hf x r r' fun y hy => h y (le_trans hy hx)

/-- Two states are low-equivalent under some reachable taint.

Arguments:
* `Reach`: the reachable taints.
* `regs`: the registers of a state.
* `lv`: the level of each register under a taint.
* `o`: the level of the observer.
* `s`, `s'`: the two states. -/
def TaintLowEquiv [LE L] {Θ : Type} (Reach : Θ → Prop) (regs : S → (x : ι) → τ x)
    (lv : Θ → ι → L) (o : L) (s s' : S) : Prop :=
  ∃ θ, Reach θ ∧ lowEquiv regs (lv θ) o s s'

/-- One untainted step: a guard (or a result) whose level `o` sees is the same on low-equivalent
register files, and a sound update keeps them low-equivalent under the new taints.

Arguments:
* `hg`: the guard has the level `ℓ`.
* `hℓ`: `o` sees `ℓ`.
* `hf`: the taints `lv'` are sound for the update `f`.
* `h`: the two register files are low-equivalent under `lv`.

Proof: `eq_of_untainted` and `lowEquiv_update`. -/
theorem lowEquiv_step [Preorder L] {α : Sort _} {g : ((x : ι) → τ x) → α}
    {f : ((x : ι) → τ x) → (x : ι) → τ x} {ℓ : L} {r r' : (x : ι) → τ x}
    (hg : HasLevel lv ℓ g) (hℓ : ℓ ≤ o) (hf : SoundUpdate lv lv' f)
    (h : lowEquiv (fun r : (x : ι) → τ x => r) lv o r r') :
    g r = g r' ∧ lowEquiv (fun r : (x : ι) → τ x => r) lv' o (f r) (f r') :=
  ⟨eq_of_untainted hg hℓ h, lowEquiv_update hf h⟩


end ReadsAndWrites

/-! ### Pushing taint

When a register `x` is written, its new value is computed from some registers `srcs` and from
arguments of level `ℓ`, and the write happens at a moment decided at level `pc`. Pushing taint gives
`x` the join of the levels of `srcs` and `ℓ` as functional taint, and `pc` as timing taint; the
other registers keep their taints. The pushed taints are sound for the write. -/

section PushTaint

variable {ι L : Type} {τ : ι → Type}

/-- The join of the levels of the registers `srcs` under `θ`, and of `ℓ`.

Arguments:
* `θ`: the taint.
* `srcs`: the registers.
* `ℓ`: a level to join, such as the level of the arguments read. -/
def RegTaint.joinOf [Lattice L] (θ : RegTaint ι L) (srcs : List ι) (ℓ : L) : L :=
  srcs.foldr (fun y acc => RegTaint.level θ y ⊔ acc) ℓ

/-- Every register of `srcs` is below the join.

Arguments:
* `hy`: `y` is one of the registers.

Proof: By induction on `srcs`, with `le_sup_left` and `le_sup_right`. -/
theorem RegTaint.le_joinOf [Lattice L] {θ : RegTaint ι L} {srcs : List ι} {ℓ : L} {y : ι}
    (hy : y ∈ srcs) : RegTaint.level θ y ≤ RegTaint.joinOf θ srcs ℓ := by
  induction srcs with
  | nil => exact absurd hy (by simp)
  | cons z zs ih =>
    show RegTaint.level θ y ≤ RegTaint.level θ z ⊔ RegTaint.joinOf θ zs ℓ
    rcases List.mem_cons.mp hy with rfl | h
    · exact le_sup_left
    · exact le_trans (ih h) le_sup_right

/-- `ℓ` is below the join.

Proof: By induction on `srcs`, with `le_sup_right`. -/
theorem RegTaint.le_joinOf_self [Lattice L] {θ : RegTaint ι L} {srcs : List ι} {ℓ : L} :
    ℓ ≤ RegTaint.joinOf θ srcs ℓ := by
  induction srcs with
  | nil => exact le_rfl
  | cons z zs ih =>
    show ℓ ≤ RegTaint.level θ z ⊔ RegTaint.joinOf θ zs ℓ
    exact le_trans ih le_sup_right

/-- A value computed from the registers `srcs` (and from arguments) has the level of their join.

Arguments:
* `hr`: `g` reads only the registers `srcs`.

Proof: The registers it reads are below the join (`RegTaint.le_joinOf`). -/
theorem RegTaint.hasLevel_joinOf [Lattice L] {θ : RegTaint ι L} {srcs : List ι} {ℓ : L}
    {α : Sort _} {g : ((y : ι) → τ y) → α} (hr : ReadsOnly g (fun y => y ∈ srcs)) :
    HasLevel (RegTaint.level θ) (RegTaint.joinOf θ srcs ℓ) g :=
  fun r r' hrr => hr r r' fun y hy => hrr y (RegTaint.le_joinOf hy)

/-- Push taint into the register `x`: its functional taint becomes the join of the levels of the
registers `srcs` it is computed from and of `ℓ` (the levels of the arguments it reads), and its
timing taint `pc` (the level of what decided that it is written now). The other registers keep
their taints.

Arguments:
* `θ`: the taint before the write.
* `x`: the register written.
* `srcs`: the registers its new value is computed from.
* `ℓ`: the level of the arguments its new value is computed from.
* `pc`: the level of what decided the write. -/
def RegTaint.push [DecidableEq ι] [Lattice L] (θ : RegTaint ι L) (x : ι) (srcs : List ι)
    (ℓ pc : L) : RegTaint ι L :=
  Function.update θ x ⟨RegTaint.joinOf θ srcs ℓ, pc⟩

/-- The register written gets the pushed taint.

Proof: `Function.update_apply`. -/
theorem RegTaint.push_self [DecidableEq ι] [Lattice L] (θ : RegTaint ι L) (x : ι)
    (srcs : List ι) (ℓ pc : L) :
    RegTaint.push θ x srcs ℓ pc x = ⟨RegTaint.joinOf θ srcs ℓ, pc⟩ := by
  unfold RegTaint.push
  rw [Function.update_apply, if_pos rfl]

/-- The other registers keep their taints.

Arguments:
* `hy`: `y` is not the register written.

Proof: `Function.update_apply`. -/
theorem RegTaint.push_ne [DecidableEq ι] [Lattice L] (θ : RegTaint ι L) (x : ι)
    (srcs : List ι) (ℓ pc : L) {y : ι} (hy : y ≠ x) : RegTaint.push θ x srcs ℓ pc y = θ y := by
  unfold RegTaint.push
  rw [Function.update_apply, if_neg hy]

/-- The level of the register written: the join of its sources, and `pc`.

Proof: `RegTaint.push_self`. -/
theorem RegTaint.level_push_self [DecidableEq ι] [Lattice L] (θ : RegTaint ι L) (x : ι)
    (srcs : List ι) (ℓ pc : L) :
    RegTaint.level (RegTaint.push θ x srcs ℓ pc) x = RegTaint.joinOf θ srcs ℓ ⊔ pc := by
  unfold RegTaint.level
  rw [RegTaint.push_self]

/-- The level of another register does not change.

Arguments:
* `hy`: `y` is not the register written.

Proof: `RegTaint.push_ne`. -/
theorem RegTaint.level_push_ne [DecidableEq ι] [Lattice L] (θ : RegTaint ι L) (x : ι)
    (srcs : List ι) (ℓ pc : L) {y : ι} (hy : y ≠ x) :
    RegTaint.level (RegTaint.push θ x srcs ℓ pc) y = RegTaint.level θ y := by
  unfold RegTaint.level
  rw [RegTaint.push_ne θ x srcs ℓ pc hy]

/-- Every source of the register written is below its new level.

Arguments:
* `hy`: `y` is one of the sources.

Proof: `RegTaint.level_push_self`, then `RegTaint.le_joinOf`. -/
theorem RegTaint.le_level_push [DecidableEq ι] [Lattice L] {θ : RegTaint ι L} {x : ι}
    {srcs : List ι} {ℓ pc : L} {y : ι} (hy : y ∈ srcs) :
    RegTaint.level θ y ≤ RegTaint.level (RegTaint.push θ x srcs ℓ pc) x := by
  rw [RegTaint.level_push_self]
  exact le_trans (RegTaint.le_joinOf hy) le_sup_left

/-- Pushed taints are sound for a write of `x` computed from `srcs`: the update `f` changes only
`x`, and its new value reads only the registers `srcs`.

Arguments:
* `hw`: `f` changes no register but `x`.
* `hr`: the new value of `x` reads only the registers `srcs`.

Proof: For `x`, its sources are below its new level (`RegTaint.le_level_push`). Another register
keeps its value and its level (`RegTaint.level_push_ne`). -/
theorem RegTaint.soundUpdate_push [DecidableEq ι] [Lattice L] {θ : RegTaint ι L} {x : ι}
    {srcs : List ι} {ℓ pc : L} {f : ((y : ι) → τ y) → (y : ι) → τ y}
    (hw : ∀ r y, y ≠ x → f r y = r y) (hr : ReadsOnly (fun r => f r x) (fun y => y ∈ srcs)) :
    SoundUpdate (RegTaint.level θ) (RegTaint.level (RegTaint.push θ x srcs ℓ pc)) f := by
  intro y r r' hrr
  by_cases hy : y = x
  · subst hy
    exact hr r r' fun z hz => hrr z (RegTaint.le_level_push hz)
  · show f r y = f r' y
    rw [hw r y hy, hw r' y hy]
    exact hrr y (le_of_eq (RegTaint.level_push_ne θ x srcs ℓ pc hy).symm)

/-- Pushing taint in a tainted state: the registers get their new values, and port `q` of the taint
store pushes taint into `x`, in a cycle of its own.

Arguments:
* `s`: the state.
* `regs'`: the new values of the registers.
* `q`: the port.
* `x`, `srcs`, `ℓ`, `pc`: the write, as in `RegTaint.push`. -/
def _root_.ReachingStar.Bluespec.TaintedState.push [DecidableEq ι] [Lattice L] {p : Nat}
    (s : TaintedState L ι τ p) (regs' : (y : ι) → τ y) (q : Fin p) (x : ι) (srcs : List ι)
    (ℓ pc : L) : TaintedState L ι τ p :=
  s.step regs' q (fun θ => RegTaint.push θ x srcs ℓ pc)

/-- From a store with no pending write, pushing taint stores the pushed taints.

Arguments:
* `h`: no taint register has a pending write.

Proof: `TaintedState.step_levels`. -/
theorem _root_.ReachingStar.Bluespec.TaintedState.push_levels [DecidableEq ι] [Lattice L]
    {p : Nat} {s : TaintedState L ι τ p} (h : s.taints.Fresh) (regs' : (y : ι) → τ y) (q : Fin p)
    (x : ι) (srcs : List ι) (ℓ pc : L) :
    (s.push regs' q x srcs ℓ pc).taints.levels = RegTaint.push s.taints.levels x srcs ℓ pc :=
  TaintedState.step_levels h regs' q _

end PushTaint


/-! ### Low equivalence preserved → FNTI (ORAAT) and TNI (cycle-accurate) -/

section Chain

variable {R M : Type} {I O : Type*}

/-- Low equivalence preserved → FNTI: if low equivalence under reachable taints unwinds in
`⟦M⟧_ORAAT` through `↓F` at every index, and some taint is reachable, the module is FNTI.

Arguments:
* `h0`: a reachable taint, under which the initial state is low-equivalent to itself.
* `hU`: low equivalence under reachable taints unwinds at every index.

Proof: `View.TFNI_iff_unwinds`, with `lowEquiv_refl` at the initial state. -/
theorem View.TFNI_of_lowEquiv {ι L Θ : Type} {τ : ι → Type} [LE L] {V : View (Label M) I O}
    {m : Module R M} {init : m.State} {Reach : Θ → Prop} {regs : m.State → (x : ι) → τ x}
    {lv : Θ → ι → L} {o : L} {θ₀ : Θ} (h0 : Reach θ₀)
    (hU : ∀ i, Unwinds V.F (V.keep i) (m.oraat init) (TaintLowEquiv Reach regs lv o)) :
    V.TFNI m init :=
  View.TFNI_iff_unwinds.mpr fun i => ⟨_, hU i, θ₀, h0, lowEquiv_refl⟩

/-- Low equivalence preserved → TNI: if low equivalence under reachable taints unwinds in
`⟦M⟧_{S,CA}` through `↓T` lifted to cycles at every index, the module is TNI.

Arguments:
* `h0`: a reachable taint.
* `hU`: low equivalence under reachable taints unwinds through `↓T` on cycles at every index.

Proof: `View.TNI_iff_unwinds`, with `lowEquiv_refl` at the initial state. -/
theorem View.TNI_of_lowEquiv {ι L Θ : Type} {τ : ι → Type} [LE L] {V : View (Label M) I O}
    {m : Module R M} {sched : Schedule R M} {init : m.State} {Reach : Θ → Prop}
    {regs : m.State → (x : ι) → τ x} {lv : Θ → ι → L} {o : L} {θ₀ : Θ} (h0 : Reach θ₀)
    (hU : ∀ i, Unwinds V.cycle.T (V.cycle.keep i) (m.ca sched init)
      (TaintLowEquiv Reach regs lv o)) :
    V.TNI sched m init :=
  View.TNI_iff_unwinds.mpr fun i => ⟨_, hU i, θ₀, h0, lowEquiv_refl⟩

end Chain

/-! ### The chain for a taint logic -/

section LogicChain

variable {L Θ ι : Type} {τ : ι → Type} {R M : Type} {E I O : Type*} {m : Bluespec.Module R M}
  {A : LTS m.State (LTSLabel E)}

namespace TaintLogic

/-- Low equivalence under some reachable taint of `T`.

Arguments:
* `T`: the taint logic.
* `o`: the level of the observer. -/
def Rel [LE L] (T : TaintLogic L Θ ι τ m) (o : L) : m.State → m.State → Prop :=
  TaintLowEquiv T.Reach T.regs T.level o

/-- `T` is sound for the observer `ob` and the filters `keep` at level `o`: when it is untainted,
low equivalence under reachable taints unwinds at every index (file 5). For a module, this is the
step lemma: an untainted step from low-equivalent states is matched by a kept step with the same
observation into low-equivalent states.

Arguments:
* `T`: the taint logic.
* `vis`: the level of each call.
* `ob`: the observer.
* `keep`: the filter of each index.
* `o`: the level of the observer.
* `A`: the semantics (ORAAT `m.oraat init`, cycle-accurate `m.ca sched init`, …). -/
def Sound [LE L] (T : TaintLogic L Θ ι τ m) (vis : M → L) (ob : Observer E O)
    (keep : I → LTSLabel E → Prop) (o : L) (A : LTS m.State (LTSLabel E)) : Prop :=
  T.Untainted vis o → ∀ i, Unwinds ob (keep i) A (T.Rel o)

/-- Untainted → low equivalence is preserved: for a sound logic, untainted means that low
equivalence under reachable taints unwinds at every index.

Arguments:
* `hS`: the logic is sound.
* `hU`: the logic is untainted.
* `i`: the index.

Proof: Soundness applied to `hU`. -/
theorem lowEquiv_preserved [LE L] {T : TaintLogic L Θ ι τ m} {vis : M → L}
    {ob : Observer E O} {keep : I → LTSLabel E → Prop} {o : L}
    (hS : T.Sound vis ob keep o A) (hU : T.Untainted vis o) (i : I) :
    Unwinds ob (keep i) A (T.Rel o) :=
  hS hU i

/-- Untainted → FNTI: a logic sound on `⟦M⟧_ORAAT` through `↓F` and untainted makes the module
FNTI.

Arguments:
* `hS`: the logic is sound on `⟦M⟧_ORAAT` for `V.F` and the filters of `V`.
* `hU`: the logic is untainted.

Proof: `lowEquiv_preserved`, then `View.TFNI_of_lowEquiv` from the initial taint. -/
theorem TFNI_of_untainted [LE L] {T : TaintLogic L Θ ι τ m} {vis : M → L}
    {V : View (Label M) I O} {init : m.State} {o : L}
    (hS : T.Sound vis V.F V.keep o (m.oraat init)) (hU : T.Untainted vis o) : V.TFNI m init :=
  View.TFNI_of_lowEquiv (V := V) (Reach := T.Reach) (regs := T.regs) (lv := T.level) (o := o)
    (θ₀ := T.init) Reach.init (fun i => lowEquiv_preserved hS hU i)

/-- Untainted → FNI.

Proof: `TFNI_of_untainted`, then `TFNI.toFNI`. -/
theorem FNI_of_untainted [LE L] {T : TaintLogic L Θ ι τ m} {vis : M → L}
    {V : View (Label M) I O} {init : m.State} {o : L}
    (hS : T.Sound vis V.F V.keep o (m.oraat init)) (hU : T.Untainted vis o) : V.FNI m init :=
  (TFNI_of_untainted hS hU).toFNI

/-- Untainted → FI.

Proof: `TFNI_of_untainted`, then `TFNI.toFNIHat`. -/
theorem FNIHat_of_untainted [LE L] {T : TaintLogic L Θ ι τ m} {vis : M → L}
    {V : View (Label M) I O} {init : m.State} {o : L}
    (hS : T.Sound vis V.F V.keep o (m.oraat init)) (hU : T.Untainted vis o) : V.FNIHat m init :=
  (TFNI_of_untainted hS hU).toFNIHat

/-- Untainted → TNI: a logic sound on `⟦M⟧_{S,CA}` through `↓T` lifted to cycles and untainted
makes the module TNI.

Arguments:
* `hS`: the logic is sound on `⟦M⟧_{S,CA}` for `V.cycle.T` and the filters of `V.cycle`.
* `hU`: the logic is untainted.

Proof: `lowEquiv_preserved`, then `View.TNI_of_lowEquiv` from the initial taint. -/
theorem TNI_of_untainted [LE L] {T : TaintLogic L Θ ι τ m} {vis : M → L}
    {V : View (Label M) I O} {sched : Schedule R M} {init : m.State} {o : L}
    (hS : T.Sound vis V.cycle.T V.cycle.keep o (m.ca sched init)) (hU : T.Untainted vis o) :
    V.TNI sched m init :=
  View.TNI_of_lowEquiv (V := V) (Reach := T.Reach) (regs := T.regs) (lv := T.level)
    (o := o) (θ₀ := T.init) Reach.init (fun i => lowEquiv_preserved hS hU i)

end TaintLogic

end LogicChain

/-! ## 6. A stronger policy respects a weaker policy -/


section Stronger

variable {L Θ ι : Type} {τ : ι → Type} {R M : Type} {E I O : Type*} {m : Bluespec.Module R M}
  {A : LTS m.State (LTSLabel E)}

namespace TaintLogic

/-- A family of taint logics, one per policy, monotone in the policy and in the taint: a stronger
policy and a higher taint give higher taints and higher sinks.

Arguments:
* `T`: the taint logic of each policy. -/
structure MonoFamily [Preorder L] [Preorder Θ] (T : TaintPolicy L M → TaintLogic L Θ ι τ m) :
    Prop where
  /-- The initial taint grows with the policy. -/
  init : ∀ π π' : TaintPolicy L M, π'.Stronger π → (T π).init ≤ (T π').init
  /-- The transformers of the rules are monotone. -/
  rule : ∀ (π π' : TaintPolicy L M) (r : R) (θ θ' : Θ), π'.Stronger π → θ ≤ θ' →
    (T π).rule r θ ≤ (T π').rule r θ'
  /-- The transformers of the methods are monotone. -/
  meth : ∀ (π π' : TaintPolicy L M) (n : M) (θ θ' : Θ), π'.Stronger π → θ ≤ θ' →
    (T π).meth n θ ≤ (T π').meth n θ'
  /-- The guard levels are monotone. -/
  guard : ∀ (π π' : TaintPolicy L M) (n : M) (θ θ' : Θ), π'.Stronger π → θ ≤ θ' →
    (T π).guard n θ ≤ (T π').guard n θ'
  /-- The result levels are monotone. -/
  result : ∀ (π π' : TaintPolicy L M) (n : M) (θ θ' : Θ), π'.Stronger π → θ ≤ θ' →
    (T π).result n θ ≤ (T π').result n θ'

/-- Every taint reachable under a weaker policy is below a taint reachable under a stronger one.

Arguments:
* `hT`: the family is monotone.
* `hπ`: `π'` is stronger than `π`.
* `h`: `θ` is reachable under `π`.

Proof: By induction on `Reach`: the initial taints are ordered, and each transformer is
monotone. -/
theorem reach_stronger [Preorder L] [Preorder Θ] {T : TaintPolicy L M → TaintLogic L Θ ι τ m}
    (hT : MonoFamily T) {π π' : TaintPolicy L M} (hπ : π'.Stronger π) {θ : Θ}
    (h : (T π).Reach θ) : ∃ θ', (T π').Reach θ' ∧ θ ≤ θ' := by
  induction h with
  | init => exact ⟨_, .init, hT.init π π' hπ⟩
  | rule r _ ih =>
    obtain ⟨θ', h', hle⟩ := ih
    exact ⟨_, .rule r h', hT.rule π π' r _ θ' hπ hle⟩
  | meth n _ ih =>
    obtain ⟨θ', h', hle⟩ := ih
    exact ⟨_, .meth n h', hT.meth π π' n _ θ' hπ hle⟩

/-- A stronger policy respects a weaker one: untainted under `π'` implies untainted under `π`.

Arguments:
* `hT`: the family is monotone.
* `hπ`: `π'` is stronger than `π`.
* `h`: the logic of `π'` is untainted for `o`.

Proof: A call `o` sees under `π` is one it sees under `π'`. A taint reachable under `π` is below
one reachable under `π'` (`reach_stronger`), whose sinks are clean; the sinks are monotone. -/
theorem untainted_of_stronger [Preorder L] [Preorder Θ]
    {T : TaintPolicy L M → TaintLogic L Θ ι τ m} (hT : MonoFamily T) {π π' : TaintPolicy L M}
    (hπ : π'.Stronger π) {o : L} (h : (T π').Untainted π'.vis o) : (T π).Untainted π.vis o := by
  intro θ hθ n hn
  obtain ⟨θ', hθ', hle⟩ := reach_stronger hT hπ hθ
  obtain ⟨hg, hr⟩ := h θ' hθ' n (le_trans (hπ.2 n) hn)
  exact ⟨le_trans (hT.guard π π' n θ θ' hπ hle) hg, le_trans (hT.result π π' n θ θ' hπ hle) hr⟩

/-- FNTI under a weaker policy, from untainted under a stronger one: the logic of `π` is sound, and
the logic of `π'` untainted.

Arguments:
* `hT`: the family is monotone.
* `hπ`: `π'` is stronger than `π`.
* `hS`: the logic of `π` is sound.
* `h`: the logic of `π'` is untainted for `o`.

Proof: `untainted_of_stronger`, then `TFNI_of_untainted`. -/
theorem TFNI_of_stronger [Preorder L] [Preorder Θ] {T : TaintPolicy L M → TaintLogic L Θ ι τ m}
    (hT : MonoFamily T) {π π' : TaintPolicy L M} (hπ : π'.Stronger π) {V : View (Label M) I O}
    {init : m.State} {o : L} (hS : (T π).Sound π.vis V.F V.keep o (m.oraat init))
    (h : (T π').Untainted π'.vis o) : V.TFNI m init :=
  TFNI_of_untainted hS (untainted_of_stronger hT hπ h)

end TaintLogic

end Stronger

end ReachingStar.Security
