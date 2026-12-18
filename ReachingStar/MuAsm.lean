import ReachingStar.Contract
import Mathlib.Order.Basic

/-!
# File 11 (example): µASM and the hardware-software contracts

The µASM language and processor of "Hardware-Software Contracts for Secure Speculation", on the
contract framework of file 10. The original files are kept as sections, in this order:

* `MuAsm`: the language, the leaks and the paper's observers `ct` and `arch`
  (`ObsMode.observer`, of the shared type `Observer` of file 5), the sequential and speculative
  contracts, Example 1.
* `Runs`: a step seen through an observer (`observe_of_some`). The generic runs (`Run`,
  `run_lockstep`, `run_cons`, `append_split`) are in file 10.
* `Programming`: programming against contracts (IV) and Tables I and II.
* `Processor`: the processor model, caches and leaks.
* `OoO`: the out-of-order processor with speculation.
* `SeqProof`: Theorem 2, the sequential processor satisfies the sequential contracts.
* `Countermeasures`: delays, taint tracking, Examples 2 and 3.
* `ProgrammingN`: programming against contracts with an n-level policy.
-/

open HSContract (LStep Run runN runN_sound run_lockstep run_cons append_split)

/-! ## Part `MuAsm` -/

section FromMuAsm

/-
µASM: the ISA language of Guarnieri, Köpf, Reineke and Vila, "Hardware-Software Contracts for
Secure Speculation" (IEEE S&P 2021, arXiv 2006.03841): syntax (II-A), architectural semantics
(II-B), and the four contracts ⟦·⟧^seq_ct, ⟦·⟧^seq_arch, ⟦·⟧^spec_ct, ⟦·⟧^spec_arch (III-B,
Figures 2 and 3), with Definitions 1 and 2 and Proposition 1.

Observers have the shared type `ReachingStar.Security.Observer` of file 5, the type the
multiplier uses too. The paper's two observers are named by `ObsMode` (`ct`, `arch`);
`ObsMode.observer` is each as an `ReachingStar.Security.Observer Leak Obs`. `contractWith md ob` is the contract
of any observer `ob`, and the paper's contracts are its instances (`contract_eq`).

Lean 4 core only: no Mathlib.

Design choices, where the paper leaves room:
* `pc` is a field of the state, not a register name. Only `jmp` and `beqz` change it, which is what
  the paper's side conditions `x ≠ pc` enforce.
* Data values are natural numbers. `⊥` is only used for code locations (`Loc := Option Nat`):
  `pc = none` means the program has terminated.
* Running past the last instruction terminates the program (`pc := ⊥`), without an observation.
* Booleans are `0` and `1`; `ite c e₁ e₂` is `e₁` when `c ≠ 0`.
* Always-mispredict (`spec`) mode: a speculative path that terminates is rolled back, as in
  Spectector; `spbarr` outside speculation behaves like `skip`.
* Traces are given by the relation `Run`, for terminating runs only, as in the paper. `runN` computes
  traces with a step bound, for tests; `runN_sound` turns its result into a `Run`.
-/

namespace MuAsm

/-! ## Syntax -/

/-- Register names. The program counter is not a register name: see `Arch.pc`. -/
abbrev Reg := Nat

/-- Code locations. `none` is `⊥`: jumping there terminates the program. -/
abbrev Loc := Option Nat

/-- Unary operators `⊖`. -/
inductive UnOp where
  /-- Logical not: `1` if the operand is `0`, else `0`. -/
  | lnot
  deriving DecidableEq, Repr

/-- Binary operators `⊗`. Comparisons return `1` (true) or `0` (false). -/
inductive BinOp where
  | add | sub | mul | div | mod
  | and | or | xor | shl | shr
  | lt | le | eq
  deriving DecidableEq, Repr

/-- Expressions `e := n | x | ⊖e | e₁ ⊗ e₂ | ite(e₁, e₂, e₃)`. -/
inductive Expr where
  | const (n : Nat)
  | reg (x : Reg)
  | un (op : UnOp) (e : Expr)
  | bin (op : BinOp) (e₁ e₂ : Expr)
  | ite (c e₁ e₂ : Expr)
  deriving DecidableEq, Repr

/-- Instructions `i := skip | x ← e | load x, e | store x, e | jmp e | beqz x, ℓ | spbarr`. -/
inductive Instr where
  | skip
  /-- `x ← e`. -/
  | assign (x : Reg) (e : Expr)
  /-- `load x, e`: `x ← m(e)`. -/
  | load (x : Reg) (e : Expr)
  /-- `store x, e`: `m(e) ← x`. -/
  | store (x : Reg) (e : Expr)
  /-- `jmp e`: indirect jump to `e`. -/
  | jmp (e : Expr)
  /-- `beqz x, ℓ`: jump to `ℓ` if `x = 0`, else fall through. -/
  | beqz (x : Reg) (ℓ : Loc)
  /-- Speculation barrier. -/
  | spbarr
  deriving DecidableEq, Repr

/-- Programs are sequences of instructions; the instruction at location `ℓ` is `p[ℓ]`. -/
abbrev Prog := List Instr

/-- The instruction at location `ℓ`, if any. -/
def fetch (p : Prog) (ℓ : Nat) : Option Instr := p[ℓ]?

/-! ## Architectural states -/

/-- Memories map addresses to values. -/
abbrev Mem := Nat → Nat

/-- Register assignments. -/
abbrev Regs := Reg → Nat

/-- Architectural states `σ = ⟨m, a⟩`, with the program counter kept apart. -/
structure Arch where
  mem : Mem
  regs : Regs
  pc : Loc

/-- The initial state for a memory `m`: all registers, `pc` included, are `0`. -/
def Arch.init (m : Mem) : Arch := ⟨m, fun _ => 0, some 0⟩

/-- `f[k ↦ v]`. -/
def update (f : Nat → Nat) (k v : Nat) : Nat → Nat := fun j => if j = k then v else f j

/-- Unary operators on values. -/
def UnOp.eval : UnOp → Nat → Nat
  | .lnot, a => if a = 0 then 1 else 0

/-- Binary operators on values. -/
def BinOp.eval : BinOp → Nat → Nat → Nat
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .div, a, b => a / b
  | .mod, a, b => a % b
  | .and, a, b => a &&& b
  | .or,  a, b => a ||| b
  | .xor, a, b => a ^^^ b
  | .shl, a, b => a <<< b
  | .shr, a, b => a >>> b
  | .lt,  a, b => if a < b then 1 else 0
  | .le,  a, b => if a ≤ b then 1 else 0
  | .eq,  a, b => if a = b then 1 else 0

/-- `(|e|)(a)`: the value of `e` under the register assignment `a`. -/
def evalExpr (a : Regs) : Expr → Nat
  | .const n => n
  | .reg x => a x
  | .un op e => op.eval (evalExpr a e)
  | .bin op e₁ e₂ => op.eval (evalExpr a e₁) (evalExpr a e₂)
  | .ite c e₁ e₂ => if evalExpr a c = 0 then evalExpr a e₂ else evalExpr a e₁

/-! ## Leaks and observer modes -/

/-- Everything one architectural step can reveal. An observer chooses what is visible. -/
inductive Leak where
  /-- The new program counter, after `jmp` or `beqz`. -/
  | pc (ℓ : Loc)
  /-- A load from address `n`, which read the value `v`. -/
  | load (n v : Nat)
  /-- A store to address `n`. -/
  | store (n : Nat)
  deriving DecidableEq, Repr

/-- Contract observations (labels). -/
inductive Obs where
  /-- `pc ℓ`. -/
  | pc (ℓ : Loc)
  /-- `load n` (the `ct` observer). -/
  | load (n : Nat)
  /-- `load n = v` (the `arch` observer). -/
  | loadv (n v : Nat)
  /-- `store n`. -/
  | store (n : Nat)
  deriving DecidableEq, Repr

/-- The paper's two observers, by name; `ObsMode.observer` gives each as an observer
(`ReachingStar.Security.Observer Leak Obs`). -/
inductive ObsMode where
  /-- Program counter and addresses of loads and stores. -/
  | ct
  /-- `ct`, plus the values read by loads. -/
  | arch
  deriving DecidableEq, Repr

/-- What each of the paper's observers sees of a leak (it always sees something). -/
def ObsMode.view : ObsMode → Leak → Obs
  | .ct,   .pc ℓ     => .pc ℓ
  | .ct,   .load n _ => .load n
  | .ct,   .store n  => .store n
  | .arch, .pc ℓ     => .pc ℓ
  | .arch, .load n v => .loadv n v
  | .arch, .store n  => .store n

/-- Forget loaded values: turns an `arch` observation into the `ct` one. -/
def Obs.erase : Obs → Obs
  | .loadv n _ => .load n
  | o => o

/-- The `ct` observer sees exactly the `arch` observation with loaded values erased. -/
theorem view_ct_eq : ObsMode.view .ct = Obs.erase ∘ ObsMode.view .arch := by
  funext l
  cases l <;> rfl

/-! Runs of deterministic labelled systems (`LStep`, `Run`, `runN`) are those of file 10
(`HSContract`). -/

/-- A step on leaks, seen through one of the paper's observers. -/
def observe {S : Type} (o : ObsMode) (step : LStep S Leak) (s : S) : Option (List Obs × S) :=
  (step s).map (fun r => (r.1.map o.view, r.2))

/-- The `ct` view of a step is its `arch` view with loaded values erased.

Proof: By cases on the step, then `view_ct_eq`. -/
theorem observe_ct {S : Type} (step : LStep S Leak) (s : S) :
    observe .ct step s = (observe .arch step s).map (fun r => (r.1.map Obs.erase, r.2)) := by
  unfold observe
  cases step s with
  | none => rfl
  | some r =>
    show some (r.1.map (ObsMode.view .ct), r.2) =
      some ((r.1.map (ObsMode.view .arch)).map Obs.erase, r.2)
    rw [List.map_map, view_ct_eq]

/-- One of the paper's observers as an observer of leaks: it sees `view` of every leak.

Arguments:
* `o`: `ct` or `arch`. -/
def ObsMode.observer (o : ObsMode) : ReachingStar.Security.Observer Leak Obs := fun l => some (o.view l)

/-- Seeing a list of leaks through `o.observer` is mapping `o.view` over it.

Proof: By induction on the list. -/
theorem filterMap_observer (o : ObsMode) :
    ∀ ls : List Leak, ls.filterMap o.observer = ls.map o.view
  | [] => rfl
  | l :: ls => by
    show o.view l :: ls.filterMap o.observer = o.view l :: ls.map o.view
    rw [filterMap_observer o ls]

/-- A step seen through one of the paper's observers is the step seen through it as an
`ReachingStar.Security.Observer`.

Proof: By `filterMap_observer`, inside the step. -/
theorem observe_eq {S : Type} (o : ObsMode) (step : LStep S Leak) :
    observe o step = HSContract.observeWith o.observer step := by
  funext s
  show (step s).map (fun r => (r.1.map o.view, r.2)) =
    (step s).map (fun r => (r.1.filterMap o.observer, r.2))
  congr 1
  funext r
  rw [filterMap_observer]

/-! ## Architectural semantics `σ → σ'` (II-B) -/

/-- One architectural step, with what it leaks; `none` once the program has terminated. With the
leaks seen through an observer, this is the sequential contract step (Figure 2). -/
def archStep (p : Prog) (σ : Arch) : Option (List Leak × Arch) :=
  match σ.pc with
  | none => none
  | some ℓ =>
    let next : Loc := some (ℓ + 1)
    match fetch p ℓ with
    | none => some ([], { σ with pc := none })
    | some .skip => some ([], { σ with pc := next })
    | some .spbarr => some ([], { σ with pc := next })
    | some (.assign x e) =>
      some ([], { σ with regs := update σ.regs x (evalExpr σ.regs e), pc := next })
    | some (.load x e) =>
      let n := evalExpr σ.regs e
      some ([.load n (σ.mem n)], { σ with regs := update σ.regs x (σ.mem n), pc := next })
    | some (.store x e) =>
      let n := evalExpr σ.regs e
      some ([.store n], { σ with mem := update σ.mem n (σ.regs x), pc := next })
    | some (.jmp e) =>
      let t : Loc := some (evalExpr σ.regs e)
      some ([.pc t], { σ with pc := t })
    | some (.beqz x t) =>
      let t' : Loc := if σ.regs x = 0 then t else next
      some ([.pc t'], { σ with pc := t' })

/-- A terminated state takes no step. -/
theorem archStep_halted {p : Prog} {σ : Arch} (h : σ.pc = none) : archStep p σ = none := by
  simp [archStep, h]

/-! ## Always-mispredict semantics (Figure 3) -/

/-- Speculative windows: `none` is `∞`, the window of non-speculative execution. -/
abbrev Window := Option Nat

/-- Configurations of the always-mispredict semantics: stacks of states with their windows. The
initial configuration is `[(σ, ∞)]`. -/
abbrev SpecConf := List (Arch × Window)

/-- Rule ROLLBACK: drop the top of the stack and resume the state below it, exposing its program
counter. -/
def rollback : SpecConf → Option (List Leak × SpecConf)
  | [] => none
  | (σ', ω') :: s' => some ([.pc σ'.pc], (σ', ω') :: s')

/-- One step of the always-mispredict semantics with speculative window `w` (Figure 3). -/
def specStep (w : Nat) (p : Prog) (c : SpecConf) : Option (List Leak × SpecConf) :=
  match c with
  | [] => none
  | (σ, ω) :: s =>
    if ω = some 0 then
      -- ROLLBACK: the window is used up
      rollback s
    else
      -- the window after one more step (`∞` stays `∞`)
      let ω' : Window := ω.map (· - 1)
      match σ.pc with
      | none =>
        -- the path terminated: roll back if it was speculative, otherwise stop
        rollback s
      | some ℓ =>
        match fetch p ℓ with
        | some (.beqz x t) =>
          -- BRANCH: run the mispredicted target first, remember the correct one below it
          let correct : Loc := if σ.regs x = 0 then t else some (ℓ + 1)
          let mispred : Loc := if σ.regs x = 0 then some (ℓ + 1) else t
          let ωm : Window := if ω = none then some w else ω'
          some ([.pc mispred],
            ({ σ with pc := mispred }, ωm) :: ({ σ with pc := correct }, ω') :: s)
        | some .spbarr =>
          -- BARRIER: end the current speculation (no effect outside speculation)
          some ([], ({ σ with pc := some (ℓ + 1) }, if ω = none then none else some 0) :: s)
        | _ =>
          -- STEP: one architectural step
          match archStep p σ with
          | none => none
          | some (ls, σ') => some (ls, (σ', ω') :: s)

/-! ## Contracts (III) -/

/-- Execution modes. -/
inductive Mode where
  /-- Sequential, in-order execution. -/
  | seq
  /-- Always-mispredict execution with speculative window `w`. -/
  | spec (w : Nat)

/-- A contract (or any trace semantics): `c p m t` says that the run of `p` from the initial state
with memory `m` terminates with trace `t`. -/
abbrev Contract := Prog → Mem → List Obs → Prop

/-- The contract `⟦·⟧^mode_observer`. -/
def contract : Mode → ObsMode → Contract
  | .seq,    o => fun p m t => Run (observe o (archStep p)) (Arch.init m) t
  | .spec w, o => fun p m t => Run (observe o (specStep w p)) [(Arch.init m, none)] t

/-- The contract `⟦·⟧^mode_ob` of any observer `ob` of leaks: the runs of the mode, seen through
`ob`.

Arguments:
* `md`: the execution mode.
* `ob`: the observer. -/
def contractWith : Mode → ReachingStar.Security.Observer Leak Obs → Contract
  | .seq,    ob => fun p m t => Run (HSContract.observeWith ob (archStep p)) (Arch.init m) t
  | .spec w, ob => fun p m t =>
      Run (HSContract.observeWith ob (specStep w p)) [(Arch.init m, none)] t

/-- The paper's contracts are `contractWith` for its two observers.

Proof: `observe_eq` in each mode. -/
theorem contract_eq (md : Mode) (o : ObsMode) : contract md o = contractWith md o.observer := by
  cases md with
  | seq => funext p m t; simp only [contract, contractWith, observe_eq]
  | spec w => funext p m t; simp only [contract, contractWith, observe_eq]

/-- Definition 1, `{|·|} ⊢ ⟦·⟧`: if two initial states have the same contract trace, they have the
same hardware trace. `hw p m h` says that the hardware run of `p` from memory `m` has trace `h`, of
any observation type `α`. As in the paper, only terminating runs count. -/
def Satisfies {α : Type} (hw : Prog → Mem → List α → Prop) (c : Contract) : Prop :=
  ∀ p m m' t h h', c p m t → c p m' t → hw p m h → hw p m' h' → h = h'

/-- Definition 2, `⟦·⟧₁ ⊒ ⟦·⟧₂`: `⟦·⟧₁` is stronger, since its traces are equal whenever those of
`⟦·⟧₂` are. -/
def Stronger (c₁ c₂ : Contract) : Prop :=
  ∀ p m m' t t₁ t₁', c₂ p m t → c₂ p m' t → c₁ p m t₁ → c₁ p m' t₁' → t₁ = t₁'

@[inherit_doc] scoped infix:50 " ⊒ " => Stronger

/-- Contract traces are unique.

Proof: `HSContract.Run.det`. -/
theorem contract_det {md : Mode} {o : ObsMode} {p : Prog} {m : Mem} {t₁ t₂ : List Obs}
    (h₁ : contract md o p m t₁) (h₂ : contract md o p m t₂) : t₁ = t₂ := by
  cases md <;> exact HSContract.Run.det h₁ h₂

/-- Proposition 1: hardware that satisfies a contract satisfies every weaker contract. Since traces
only exist for terminating runs, the stronger contract must terminate whenever the weaker one does.

Proof: Both stronger traces exist and are equal, so `hsat` applies. -/
theorem satisfies_of_stronger {α : Type} {hw : Prog → Mem → List α → Prop} {c₁ c₂ : Contract}
    (hsat : Satisfies hw c₁) (hstr : c₁ ⊒ c₂)
    (htot : ∀ p m t, c₂ p m t → ∃ t₁, c₁ p m t₁) : Satisfies hw c₂ := by
  intro p m m' t h h' hc hc' hh hh'
  obtain ⟨t₁, h₁⟩ := htot p m t hc
  obtain ⟨t₁', h₁'⟩ := htot p m' t hc'
  have heq : t₁ = t₁' := hstr p m m' t t₁ t₁' hc hc' h₁ h₁'
  rw [← heq] at h₁'
  exact hsat p m m' t₁ h h' h₁ h₁' hh hh'

/-- The `ct` trace is the `arch` trace with loaded values erased.

Proof: `HSContract.Run.map` with `observe_ct`. -/
theorem ct_of_arch (md : Mode) {p : Prog} {m : Mem} {t : List Obs}
    (h : contract md .arch p m t) : contract md .ct p m (t.map Obs.erase) := by
  cases md with
  | seq => exact HSContract.Run.map Obs.erase (observe_ct (archStep p)) h
  | spec w => exact HSContract.Run.map Obs.erase (observe_ct (specStep w p)) h

/-- `⟦·⟧^mode_ct ⊒ ⟦·⟧^mode_arch`, for both execution modes (an edge of Figure 4).

Proof: Both `ct` traces are the common `arch` trace with loaded values erased. -/
theorem ct_stronger_arch (md : Mode) : contract md .ct ⊒ contract md .arch := by
  intro p m m' t t₁ t₁' h h' h₁ h₁'
  rw [contract_det h₁ (ct_of_arch md h), contract_det h₁' (ct_of_arch md h')]

/-- Hardware that satisfies `⟦·⟧^mode_ct` satisfies `⟦·⟧^mode_arch`.

Proof: Proposition 1 with `ct_stronger_arch`. -/
theorem satisfies_arch_of_ct {α : Type} {hw : Prog → Mem → List α → Prop} (md : Mode)
    (h : Satisfies hw (contract md .ct)) : Satisfies hw (contract md .arch) :=
  satisfies_of_stronger h (ct_stronger_arch md) (fun _ _ _ hc => ⟨_, ct_of_arch md hc⟩)

/-! ## Example 1: Spectre v1

The program of Example 1, with the index `y` read from address `100` (registers start at `0`),
`size_A = 4`, `A` at address `200` and `B` at address `300`:

```
0  load y, 100
1  x ← y < 4          // checking y < size_A
2  beqz x, ⊥
3  load z, 200 + y    // accessing A[y]
4  z ← z * 64
5  load w, 300 + z    // accessing B[A[y] * 64]
```

With `y = 10`, the bounds check fails. The memories `mem₀` and `mem₁` differ only at `A + 10 = 210`,
which is out of bounds. `⟦·⟧^seq_ct` cannot tell them apart; `⟦·⟧^spec_ct` can, through the address
of the speculative load from `B`. -/

namespace Example1

def regX : Reg := 0
def regY : Reg := 1
def regZ : Reg := 2
def regW : Reg := 3

def prog : Prog :=
  [ .load regY (.const 100),
    .assign regX (.bin .lt (.reg regY) (.const 4)),
    .beqz regX none,
    .load regZ (.bin .add (.const 200) (.reg regY)),
    .assign regZ (.bin .mul (.reg regZ) (.const 64)),
    .load regW (.bin .add (.const 300) (.reg regZ)) ]

/-- `y = 10` and `A[10] = 0`. -/
def mem₀ : Mem := fun n => if n = 100 then 10 else 0

/-- `y = 10` and `A[10] = 1`. -/
def mem₁ : Mem := fun n => if n = 100 then 10 else if n = 210 then 1 else 0

/-- Both memories have the same `⟦·⟧^seq_ct` trace: the load of `y`, then the jump to `⊥`. -/
theorem seq_ct_same :
    contract .seq .ct prog mem₀ [.load 100, .pc none] ∧
    contract .seq .ct prog mem₁ [.load 100, .pc none] :=
  ⟨runN_sound (n := 20) (by decide), runN_sound (n := 20) (by decide)⟩

/-- They even have the same `⟦·⟧^seq_arch` trace: `A[10]` is never read architecturally. -/
theorem seq_arch_same :
    contract .seq .arch prog mem₀ [.loadv 100 10, .pc none] ∧
    contract .seq .arch prog mem₁ [.loadv 100 10, .pc none] :=
  ⟨runN_sound (n := 20) (by decide), runN_sound (n := 20) (by decide)⟩

/-- Under `⟦·⟧^spec_ct`, the mispredicted path loads `B + A[10] * 64`: address `300` or `364`. -/
theorem spec_ct_differ :
    contract (.spec 10) .ct prog mem₀
      [.load 100, .pc (some 3), .load 210, .load 300, .pc none] ∧
    contract (.spec 10) .ct prog mem₁
      [.load 100, .pc (some 3), .load 210, .load 364, .pc none] :=
  ⟨runN_sound (n := 20) (by decide), runN_sound (n := 20) (by decide)⟩

/-- Example 1: `⟦·⟧^seq_ct` cannot distinguish `mem₀` from `mem₁`, but `⟦·⟧^spec_ct` can. -/
theorem example1 :
    (∃ t, contract .seq .ct prog mem₀ t ∧ contract .seq .ct prog mem₁ t) ∧
    (∃ t₀ t₁, contract (.spec 10) .ct prog mem₀ t₀ ∧
      contract (.spec 10) .ct prog mem₁ t₁ ∧ t₀ ≠ t₁) :=
  ⟨⟨_, seq_ct_same.1, seq_ct_same.2⟩,
   ⟨_, _, spec_ct_differ.1, spec_ct_differ.2, by decide⟩⟩

#eval runN (observe .ct (archStep prog)) 20 (Arch.init mem₀)
#eval runN (observe .ct (specStep 10 prog)) 20 [(Arch.init mem₀, none)]
#eval runN (observe .ct (specStep 10 prog)) 20 [(Arch.init mem₁, none)]

end Example1

end MuAsm

end FromMuAsm

/-! ## Part `Runs` -/

section FromRuns

/-
Facts about the runs of deterministic labelled systems (`Run` of the `MuAsm` section), shared by the proof
of Theorem 2 (the `SeqProof` section) and the multiplier (file 12).

* `run_lockstep`: two related states, whose steps keep the relation and show the same labels, have
  the same trace. This is the induction of Appendix A of the paper.
* `run_cons`: a run starts with the first step.
* `append_split`: splitting equal concatenations at equal lengths.
* `observe_of_some`: a step seen through an observer.

Lean 4 core only.
-/

namespace MuAsm

/-- A step seen through an observer.

Proof: By definition. -/
theorem observe_of_some {S : Type} {o : ObsMode} {step : LStep S Leak} {s s₁ : S}
    {ls : List Leak} (h : step s = some (ls, s₁)) :
    observe o step s = some (ls.map o.view, s₁) := by
  first
    | exact congrArg (Option.map (fun r => (r.1.map o.view, r.2))) h
    | simp [observe, h]

end MuAsm

end FromRuns

/-! ## Part `Programming` -/

section FromProgramming

/-
III-B5 and IV of the paper on µASM: more contracts, and programming against contracts.

* `ctpc w`: `⟦·⟧^{seq-spec}_{ct-pc}`, which exposes `ct` observations on sequential paths and only
  the program counter on speculative ones (the contract of `loadDelay`, Theorem 3).
* `topC`: `⟦·⟧^⊤`, no observations.
* Policies `π : addresses → {L, H}`, low-equivalence of memories (registers start at `0`, so
  initial states differ only in memory), and the instances of file 10:
  vanilla/general sandboxing, vanilla/general constant-time, wSNI (Definition 4),
  SNI (Definition 5), and Propositions 2, 3 and 4.
* Tables I and II, on µASM versions of the programs `P1`, `P1'`, `P2`, `P2'` (Figures 1 and 5)
  and their fenced versions. The entries "Y, ⊒" are proved for every program
  (`rel_of_stronger`); the entries "N" are refuted by computing two runs. The entries "Y, wSNI"
  and "Y, SNI" were checked with Spectector in the paper; here they are only checked on the same
  pair of memories (`…_agrees`), which is evidence, not a proof.

Lean 4 core only.
-/

namespace MuAsm

open HSContract (NI RelNI Det)

/-! ## The framework, instantiated -/

/-- `Satisfies` of the `MuAsm` section is Definition 1 of the framework.

Proof: Both unfold to the same statement. -/
theorem satisfies_iff {α : Type} (hw : Prog → Mem → List α → Prop) (c : Contract) :
    Satisfies hw c ↔ HSContract.Satisfies hw c :=
  Iff.rfl

/-- `⊒` of the `MuAsm` section is Definition 2 of the framework.

Proof: Both unfold to the same statement. -/
theorem stronger_iff (c₁ c₂ : Contract) : (c₁ ⊒ c₂) ↔ HSContract.Stronger c₁ c₂ :=
  Iff.rfl

/-- The contracts of the `MuAsm` section are deterministic.

Proof: `contract_det`. -/
theorem contract_det' (md : Mode) (o : ObsMode) : Det (contract md o) :=
  fun _ _ _ _ h h' => contract_det h h'

/-! ## More contracts (III-B5) -/

/-- Whether the top of the stack is a speculative path (its window is not `∞`). -/
def speculating : SpecConf → Bool
  | (_, some _) :: _ => true
  | _ => false

/-- The program counter part of a leak. -/
def Leak.pcOnly : Leak → Option Obs
  | .pc ℓ => some (.pc ℓ)
  | _ => none

/-- One step of `⟦·⟧^{seq-spec}_{ct-pc}`: the always-mispredict step, observed through `ct` on
sequential paths and through the program counter only on speculative ones.

Arguments:
* `w`: the speculative window.
* `p`: the program. -/
def ctpcStep (w : Nat) (p : Prog) : LStep SpecConf Obs := fun c =>
  (specStep w p c).map fun r =>
    (if speculating c then r.1.filterMap Leak.pcOnly else r.1.map (ObsMode.view .ct), r.2)

/-- `⟦·⟧^{seq-spec}_{ct-pc}` with speculative window `w`.

Arguments:
* `w`: the speculative window. -/
def ctpc (w : Nat) : Contract :=
  fun p m t => Run (ctpcStep w p) [(Arch.init m, none)] t

/-- `⟦·⟧^{seq-spec}_{ct-pc}` is deterministic.

Proof: `HSContract.Run.det`. -/
theorem ctpc_det (w : Nat) : Det (ctpc w) :=
  fun _ _ _ _ h h' => HSContract.Run.det h h'

/-- `⟦·⟧^⊤`: the runs of `⟦·⟧^seq_ct`, observing nothing. -/
def topC : Contract := HSContract.top (contract .seq .ct)

/-! ## Policies and secure programming (IV) -/

/-- Security levels. -/
inductive Level where
  | L
  | H
  deriving DecidableEq, Repr

/-- A policy labels every memory address low or high. -/
abbrev Policy := Nat → Level

/-- `σ ≃π σ'`: the initial states agree on every low address (their registers are all `0`).

Arguments:
* `π`: the policy.
* `m`, `m'`: the two memories. -/
def lowEq (π : Policy) (m m' : Mem) : Prop :=
  ∀ n, π n = .L → m n = m' n

/-- Memories that differ only at a high address are low-equivalent.

Arguments:
* `a`: the address.
* `ha`: it is high.
* `h`: the memories agree elsewhere.

Proof: By cases on the address. -/
theorem lowEq_of_agree {π : Policy} {m m' : Mem} (a : Nat) (ha : π a = .H)
    (h : ∀ n, n ≠ a → m n = m' n) : lowEq π m m' := by
  intro n hn
  by_cases e : n = a
  · subst e
    rw [ha] at hn
    cases hn
  · exact h n e

/-- Vanilla sandboxing: `p` never reads a high address architecturally, that is
`p ⊢ NI(π, ⟦·⟧^seq_arch)`.

Arguments:
* `π`: the policy (high outside the sandbox).
* `p`: the program. -/
def vanillaSandboxed (π : Policy) (p : Prog) : Prop :=
  NI (lowEq π) (contract .seq .arch) p

/-- General sandboxing w.r.t. a contract: vanilla-sandboxed and NI w.r.t. the contract.

Arguments:
* `π`: the policy.
* `c`: the contract.
* `p`: the program. -/
def generallySandboxed (π : Policy) (c : Contract) (p : Prog) : Prop :=
  vanillaSandboxed π p ∧ NI (lowEq π) c p

/-- Definition 4, weak speculative non-interference w.r.t. a contract: what `⟦·⟧^seq_arch` hides,
the contract hides.

Arguments:
* `c`: the contract.
* `p`: the program. -/
def wSNI (c : Contract) (p : Prog) : Prop :=
  RelNI (fun _ _ => True) (contract .seq .arch) c p

/-- Vanilla constant-time: `p ⊢ NI(π, ⟦·⟧^seq_ct)`.

Arguments:
* `π`: the policy.
* `p`: the program. -/
def vanillaCT (π : Policy) (p : Prog) : Prop :=
  NI (lowEq π) (contract .seq .ct) p

/-- General constant-time w.r.t. a contract: `p ⊢ NI(π, ⟦·⟧)`.

Arguments:
* `π`: the policy.
* `c`: the contract.
* `p`: the program. -/
def generallyCT (π : Policy) (c : Contract) (p : Prog) : Prop :=
  NI (lowEq π) c p

/-- Definition 5, speculative non-interference w.r.t. a policy and a contract: on low-equivalent
memories, what `⟦·⟧^seq_ct` hides, the contract hides.

Arguments:
* `π`: the policy.
* `c`: the contract.
* `p`: the program. -/
def SNI (π : Policy) (c : Contract) (p : Prog) : Prop :=
  RelNI (lowEq π) (contract .seq .ct) c p

/-- Proposition 2 on µASM: a program NI w.r.t. a contract is NI w.r.t. every hardware that
satisfies it.

Arguments:
* `hni`: `p ⊢ NI(π, ⟦·⟧)`.
* `hsat`: `{|·|} ⊢ ⟦·⟧`.
* `ht`: the contract terminates whenever the hardware does.

Proof: `HSContract.ni_hw`. -/
theorem prop2 {α : Type} {hw : Prog → Mem → List α → Prop} {π : Policy} {c : Contract}
    {p : Prog} (hni : NI (lowEq π) c p) (hsat : Satisfies hw c)
    (ht : ∀ m h, hw p m h → ∃ t, c p m t) : NI (lowEq π) hw p :=
  HSContract.ni_hw hni hsat ht

/-- Proposition 3: vanilla-sandboxed and wSNI give generally-sandboxed.

Arguments:
* `hv`: vanilla-sandboxed.
* `hw`: wSNI.
* `ht`: `⟦·⟧^seq_arch` terminates whenever the contract does.

Proof: `HSContract.ni_of_rel`. -/
theorem prop3 {π : Policy} {c : Contract} {p : Prog} (hv : vanillaSandboxed π p) (hw : wSNI c p)
    (ht : ∀ m t₂, c p m t₂ → ∃ t, contract .seq .arch p m t) : generallySandboxed π c p :=
  ⟨hv, HSContract.ni_of_rel hv
    (fun m m' t t₂ t₂' _ hb hb' hc hc' => hw m m' t t₂ t₂' trivial hb hb' hc hc') ht⟩

/-- Proposition 4: vanilla-constant-time and SNI give generally-constant-time.

Arguments:
* `hv`: vanilla-constant-time.
* `hs`: SNI.
* `ht`: `⟦·⟧^seq_ct` terminates whenever the contract does.

Proof: `HSContract.ni_of_rel`. -/
theorem prop4 {π : Policy} {c : Contract} {p : Prog} (hv : vanillaCT π p) (hs : SNI π c p)
    (ht : ∀ m t₂, c p m t₂ → ∃ t, contract .seq .ct p m t) : generallyCT π c p :=
  HSContract.ni_of_rel hv hs ht

/-- Entries "Y, ⊒" of Table I: every program is wSNI w.r.t. `⟦·⟧^seq_ct` and `⟦·⟧^seq_arch`.

Proof: `⟦·⟧^seq_ct ⊒ ⟦·⟧^seq_arch` (`ct_stronger_arch`) and reflexivity. -/
theorem wSNI_seq (p : Prog) : wSNI (contract .seq .ct) p ∧ wSNI (contract .seq .arch) p :=
  ⟨HSContract.rel_of_stronger (ct_stronger_arch .seq),
    HSContract.rel_refl (contract_det' .seq .arch)⟩

/-- Entries "Y, ⊒" of Table II: every program is SNI w.r.t. `⟦·⟧^seq_ct`.

Proof: Reflexivity. -/
theorem SNI_seq (π : Policy) (p : Prog) : SNI π (contract .seq .ct) p :=
  HSContract.rel_refl (contract_det' .seq .ct)

/-- Vanilla-constant-time programs are generally-constant-time w.r.t. `⟦·⟧^seq_ct`.

Proof: The definitions coincide. -/
theorem generallyCT_seq {π : Policy} {p : Prog} (h : vanillaCT π p) :
    generallyCT π (contract .seq .ct) p :=
  h

/-! ## Running contracts -/

/-- The trace of `⟦p⟧^mode_o` from memory `m`, if the run ends within `n` steps.

Arguments:
* `md`, `o`: the contract.
* `p`: the program.
* `m`: the memory.
* `n`: the step bound. -/
def runC (md : Mode) (o : ObsMode) (p : Prog) (m : Mem) (n : Nat) : Option (List Obs) :=
  match md with
  | .seq => runN (observe o (archStep p)) n (Arch.init m)
  | .spec w => runN (observe o (specStep w p)) n [(Arch.init m, none)]

/-- A computed trace is the contract trace.

Proof: `runN_sound`. -/
theorem contract_of_runC {md : Mode} {o : ObsMode} {p : Prog} {m : Mem} {n : Nat}
    {t : List Obs} (h : runC md o p m n = some t) : contract md o p m t := by
  cases md with
  | seq => exact runN_sound h
  | spec w => exact runN_sound h

/-- The trace of `⟦p⟧^{seq-spec}_{ct-pc}` from memory `m`, if the run ends within `n` steps.

Arguments:
* `w`: the speculative window.
* `p`: the program.
* `m`: the memory.
* `n`: the step bound. -/
def runCtpc (w : Nat) (p : Prog) (m : Mem) (n : Nat) : Option (List Obs) :=
  runN (ctpcStep w p) n [(Arch.init m, none)]

/-- A computed trace is the contract trace.

Proof: `runN_sound`. -/
theorem ctpc_of_run {w : Nat} {p : Prog} {m : Mem} {n : Nat} {t : List Obs}
    (h : runCtpc w p m n = some t) : ctpc w p m t :=
  runN_sound h

/-- A computed counterexample to relative non-interference: two low-equivalent memories with the
same base trace and different target traces.

Arguments:
* `rb`, `rc`: runners for the base and target contracts.
* `hrb`, `hrc`: they compute contract traces.
* `hl`: the memories are low-equivalent.
* `h`: the computed facts.

Proof: Relative NI would make the target traces equal. -/
theorem not_rel_by {low : Mem → Mem → Prop} {base c : Contract} {p : Prog} {m m' : Mem}
    (rb rc : Mem → Option (List Obs)) (hrb : ∀ m t, rb m = some t → base p m t)
    (hrc : ∀ m t, rc m = some t → c p m t) (hl : low m m')
    (h : (rb m).isSome = true ∧ rb m = rb m' ∧ (rc m).isSome = true ∧ (rc m').isSome = true ∧
      rc m ≠ rc m') : ¬ RelNI low base c p := by
  intro hrel
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  obtain ⟨tb, eb⟩ := Option.isSome_iff_exists.mp h₁
  obtain ⟨tc, ec⟩ := Option.isSome_iff_exists.mp h₃
  obtain ⟨tc', ec'⟩ := Option.isSome_iff_exists.mp h₄
  have e := hrel m m' tb tc tc' hl (hrb m tb eb) (hrb m' tb (h₂.symm.trans eb)) (hrc m tc ec)
    (hrc m' tc' ec')
  apply h₅
  rw [ec, ec', e]

/-- A computed counterexample to non-interference: two low-equivalent memories with different
traces.

Arguments:
* `rc`: a runner for the contract.
* `hrc`: it computes contract traces.
* `hl`: the memories are low-equivalent.
* `h`: the computed facts.

Proof: NI would make the traces equal. -/
theorem not_ni_by {low : Mem → Mem → Prop} {c : Contract} {p : Prog} {m m' : Mem}
    (rc : Mem → Option (List Obs)) (hrc : ∀ m t, rc m = some t → c p m t) (hl : low m m')
    (h : (rc m).isSome = true ∧ (rc m').isSome = true ∧ rc m ≠ rc m') : ¬ NI low c p := by
  intro hni
  obtain ⟨h₁, h₂, h₃⟩ := h
  obtain ⟨tc, ec⟩ := Option.isSome_iff_exists.mp h₁
  obtain ⟨tc', ec'⟩ := Option.isSome_iff_exists.mp h₂
  have e := hni m m' tc tc' hl (hrc m tc ec) (hrc m' tc' ec')
  apply h₃
  rw [ec, ec', e]

/-! ## Tables I and II

Registers: `x = 0`, `y = 1`, `z = 2`, `w = 3`. The index `y` is read from address `100`,
`size_A = 4`, `A` is at `200` and `B` at `300`. The policy `πA` makes `A[i]` high for `i` out of
bounds (addresses `204 … 299`) and every other address low. The memories `memA₀` and `memA₁` set
`y = 10` and differ only at `A[10] = 210`. -/

namespace Tables

def X : Reg := 0
def Y : Reg := 1
def Z : Reg := 2
def W : Reg := 3

/-- `load y, 100`. -/
def ldY : Instr := .load Y (.const 100)
/-- `x ← y < size_A`. -/
def chk : Instr := .assign X (.bin .lt (.reg Y) (.const 4))
/-- `load z, A + y`. -/
def ldA : Instr := .load Z (.bin .add (.const 200) (.reg Y))
/-- `z ← z * 64`. -/
def mul64 : Instr := .assign Z (.bin .mul (.reg Z) (.const 64))
/-- `load w, B + z`. -/
def ldB : Instr := .load W (.bin .add (.const 300) (.reg Z))
/-- `load w, B[0]`. -/
def ldB0 : Instr := .load W (.const 300)

/-- `P1` (Figure 1a, Example 1): the bounds check before the access to `A`. -/
def P1 : Prog := [ldY, chk, .beqz X none, ldA, mul64, ldB]
/-- `P1` with a fence after the branch. -/
def P1f : Prog := [ldY, chk, .beqz X none, .spbarr, ldA, mul64, ldB]
/-- `P1'` (Figure 5a): the leak goes through a branch on `A[y]`. -/
def P1' : Prog := [ldY, chk, .beqz X none, ldA, .beqz Z none, ldB0]
/-- `P1'` with fences after the branches. -/
def P1'f : Prog := [ldY, chk, .beqz X none, .spbarr, ldA, .beqz Z none, .spbarr, ldB0]
/-- `P2` (Figure 1b): `A[y]` read before the bounds check. -/
def P2 : Prog := [ldY, ldA, chk, .beqz X none, mul64, ldB]
/-- `P2` with a fence after the branch. -/
def P2f : Prog := [ldY, ldA, chk, .beqz X none, .spbarr, mul64, ldB]
/-- `P2'` (Figure 5b). -/
def P2' : Prog := [ldY, ldA, chk, .beqz X none, .beqz Z none, ldB0]
/-- `P2'` with fences after the branches. -/
def P2'f : Prog := [ldY, ldA, chk, .beqz X none, .spbarr, .beqz Z none, .spbarr, ldB0]

/-- `A[i]` is high out of bounds, everything else low. -/
def πA : Policy := fun n => if 204 ≤ n ∧ n < 300 then .H else .L

/-- `y = 10`, `A[10] = 0`. -/
def memA₀ : Mem := fun n => if n = 100 then 10 else 0
/-- `y = 10`, `A[10] = 1`. -/
def memA₁ : Mem := fun n => if n = 210 then 1 else memA₀ n

/-- The two memories are low-equivalent.

Proof: They differ only at `210`, which is high. -/
theorem memA_low : lowEq πA memA₀ memA₁ :=
  lowEq_of_agree 210 rfl (fun n hn => by simp [memA₁, hn])

/-- Speculative window of the contracts. -/
def win : Nat := 10
/-- Step bound for the runs. -/
def fuel : Nat := 60

/-- Runner for `⟦·⟧^seq_arch`. -/
def rArch (p : Prog) (m : Mem) : Option (List Obs) := runC .seq .arch p m fuel
/-- Runner for `⟦·⟧^seq_ct`. -/
def rCt (p : Prog) (m : Mem) : Option (List Obs) := runC .seq .ct p m fuel
/-- Runner for `⟦·⟧^spec_ct`. -/
def rSpec (p : Prog) (m : Mem) : Option (List Obs) := runC (.spec win) .ct p m fuel
/-- Runner for `⟦·⟧^{seq-spec}_{ct-pc}`. -/
def rCtpc (p : Prog) (m : Mem) : Option (List Obs) := runCtpc win p m fuel

/-! ### Table I: sandboxing (wSNI) -/

/-- Table I, `P1` w.r.t. `⟦·⟧^spec_ct`: N. The speculative load from `B` shows `A[10]`.

Proof: By computation. -/
theorem P1_not_wSNI_spec : ¬ wSNI (contract (.spec win) .ct) P1 :=
  not_rel_by (m := memA₀) (m' := memA₁) (rArch P1) (rSpec P1)
    (fun _ _ h => contract_of_runC h) (fun _ _ h => contract_of_runC h) trivial (by decide)

/-- Table I, `P1'` w.r.t. `⟦·⟧^spec_ct`: N. The speculative branch on `A[10]` shows it.

Proof: By computation. -/
theorem P1'_not_wSNI_spec : ¬ wSNI (contract (.spec win) .ct) P1' :=
  not_rel_by (m := memA₀) (m' := memA₁) (rArch P1') (rSpec P1')
    (fun _ _ h => contract_of_runC h) (fun _ _ h => contract_of_runC h) trivial (by decide)

/-- Table I, `P1'` w.r.t. `⟦·⟧^{seq-spec}_{ct-pc}`: N. The speculative program counter shows
`A[10]`.

Proof: By computation. -/
theorem P1'_not_wSNI_ctpc : ¬ wSNI (ctpc win) P1' :=
  not_rel_by (m := memA₀) (m' := memA₁) (rArch P1') (rCtpc P1')
    (fun _ _ h => contract_of_runC h) (fun _ _ h => ctpc_of_run h) trivial (by decide)

/-- Table I, the entries "Y, wSNI" on the pair `memA₀`, `memA₁`: `P1` w.r.t. `⟦·⟧^{seq-spec}_{ct-pc}`,
and the fenced programs w.r.t. both speculative contracts, give equal traces.

Proof: By computation. -/
theorem tableI_agrees :
    rCtpc P1 memA₀ = rCtpc P1 memA₁ ∧
    rSpec P1f memA₀ = rSpec P1f memA₁ ∧ rCtpc P1f memA₀ = rCtpc P1f memA₁ ∧
    rSpec P1'f memA₀ = rSpec P1'f memA₁ ∧ rCtpc P1'f memA₀ = rCtpc P1'f memA₁ := by
  decide

/-! ### Table II: constant-time (SNI) -/

/-- Table II, `⟦·⟧^seq_arch` column: N for all four programs. They load `A[10]`
architecturally, and `⟦·⟧^seq_arch` exposes the value.

Proof: By computation. -/
theorem tableII_not_CT_arch :
    ¬ generallyCT πA (contract .seq .arch) P2 ∧ ¬ generallyCT πA (contract .seq .arch) P2f ∧
    ¬ generallyCT πA (contract .seq .arch) P2' ∧ ¬ generallyCT πA (contract .seq .arch) P2'f :=
  ⟨not_ni_by (rArch P2) (fun _ _ h => contract_of_runC h) memA_low (by decide),
   not_ni_by (rArch P2f) (fun _ _ h => contract_of_runC h) memA_low (by decide),
   not_ni_by (rArch P2') (fun _ _ h => contract_of_runC h) memA_low (by decide),
   not_ni_by (rArch P2'f) (fun _ _ h => contract_of_runC h) memA_low (by decide)⟩

/-- Table II, `P2` w.r.t. `⟦·⟧^spec_ct`: N. The speculative load from `B` shows `A[10]`.

Proof: By computation. -/
theorem P2_not_SNI_spec : ¬ SNI πA (contract (.spec win) .ct) P2 :=
  not_rel_by (rCt P2) (rSpec P2) (fun _ _ h => contract_of_runC h)
    (fun _ _ h => contract_of_runC h) memA_low (by decide)

/-- Table II, `P2'` w.r.t. `⟦·⟧^spec_ct`: N.

Proof: By computation. -/
theorem P2'_not_SNI_spec : ¬ SNI πA (contract (.spec win) .ct) P2' :=
  not_rel_by (rCt P2') (rSpec P2') (fun _ _ h => contract_of_runC h)
    (fun _ _ h => contract_of_runC h) memA_low (by decide)

/-- Table II, `P2'` w.r.t. `⟦·⟧^{seq-spec}_{ct-pc}`: N.

Proof: By computation. -/
theorem P2'_not_SNI_ctpc : ¬ SNI πA (ctpc win) P2' :=
  not_rel_by (rCt P2') (rCtpc P2') (fun _ _ h => contract_of_runC h)
    (fun _ _ h => ctpc_of_run h) memA_low (by decide)

/-- Table II, the entries "Y, SNI" on the pair `memA₀`, `memA₁`.

Proof: By computation. -/
theorem tableII_agrees :
    rCtpc P2 memA₀ = rCtpc P2 memA₁ ∧
    rSpec P2f memA₀ = rSpec P2f memA₁ ∧ rCtpc P2f memA₀ = rCtpc P2f memA₁ ∧
    rSpec P2'f memA₀ = rSpec P2'f memA₁ ∧ rCtpc P2'f memA₀ = rCtpc P2'f memA₁ := by
  decide

end Tables

end MuAsm

end FromProgramming

/-! ## Part `Processor` -/

section FromProcessor

/-
Step 5: processors for µASM, and the contracts they satisfy (V and VI of the paper).

Hardware model. The paper's hardware semantics is parametric in the cache, the branch predictor and
the scheduler, and the adversary sees `A(µ) = ⟨buf↓, cs, bp, sc⟩`. This file keeps that structure
at the granularity of one instruction:
* `Cache`: the paper's cache interface (`access`, `update`; Table III), for any model.
* A processor is a leak-producing step function on its own states, a data-independent `shape` of
  the in-flight work (the analogue of `buf↓`: which instructions are in flight and where) and the
  address of the instruction fetch.
* `hwStep`: one hardware step. The cache is updated with the fetched instruction's address and with
  every data address the step touches; the adversary observes the shape and the new cache.

Processors:
* `seqHw`: in-order, no speculation (`seq`, VI-A). One hardware step per instruction, which is the
  `fetch`, `execute 1`, `retire` round of the sequential scheduler.
* `specHw`: always mispredicts and runs the wrong path for `w` steps before rolling back, with the
  cache keeping what the wrong path touched (the effect of Spectre v1).

Results:
* `hw_lockstep`: the general argument. If two configurations with the same contract trace stay in
  lock-step (same shape, same number of leaks per step, and the same next shape when the leaks look
  the same), their hardware traces are equal.
* `seq_satisfies`: `{|·|}_seq ⊢ ⟦·⟧^seq_o` for both observers, any cache (Theorem 2).
* `spec_satisfies`: `{|·|}_spec ⊢ ⟦·⟧^spec_o` for both observers, any cache (Theorem 1, for this
  processor).
* `spec_not_seq_ct`: `{|·|}_spec ⊬ ⟦·⟧^seq_ct`, on Example 1.

Lean 4 core only, like the `MuAsm` section.
-/

namespace MuAsm

/-! ## Microarchitectural components -/

/-- A cache model (Table III): states, the initial state, whether an access hits, and the update
on an access. States only track addresses. -/
structure Cache where
  /-- Cache states. -/
  St : Type
  /-- The initial state (invalidated cache). -/
  init : St
  /-- `access cs n`: whether accessing `n` in `cs` hits. -/
  access : St → Nat → Bool
  /-- `update cs n`: the state after accessing `n`. -/
  update : St → Nat → St

/-- The cache after accessing the addresses `as` in order.

Arguments:
* `C`: the cache model.
* `cs`: the current state.
* `as`: the addresses. -/
def touch (C : Cache) (cs : C.St) (as : List Nat) : C.St :=
  as.foldl C.update cs

/-- The data address a leak touches, if any. -/
def Leak.addr : Leak → Option Nat
  | .pc _ => none
  | .load n _ => some n
  | .store n => some n

/-- Both observers see a `pc` leak as it is.

Proof: By cases on the observer. -/
theorem view_pc (o : ObsMode) (ℓ : Loc) : o.view (.pc ℓ) = .pc ℓ := by
  cases o <;> rfl

/-- Leaks that look the same to an observer touch the same address.

Arguments:
* `o`: the observer.
* `h`: the leaks look the same.

Proof: Both observers show the address of loads and stores. -/
theorem view_addr (o : ObsMode) {l l' : Leak} (h : o.view l = o.view l') : l.addr = l'.addr := by
  cases o <;> cases l <;> cases l' <;> simp_all [ObsMode.view, Leak.addr]

/-- Leak lists that look the same touch the same addresses.

Arguments:
* `o`: the observer.
* the hypothesis: the lists look the same.

Proof: By induction, with `view_addr`. -/
theorem filterMap_addr_eq (o : ObsMode) :
    ∀ {ls ls' : List Leak}, ls.map o.view = ls'.map o.view →
      ls.filterMap Leak.addr = ls'.filterMap Leak.addr
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | l :: ls, l' :: ls', h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [List.filterMap_cons, List.filterMap_cons, view_addr o h.1, filterMap_addr_eq o h.2]

/-! ## Hardware steps and traces -/

/-- One hardware step on top of a leak-producing step: the cache is updated with the fetch address
and the data addresses touched; the adversary observes the shape before the step and the new cache.

Arguments:
* `C`: the cache model.
* `step`: the processor's step.
* `shape`: the data-independent view of the in-flight work.
* `fetchAddr`: the address of the instruction fetch. -/
def hwStep {S Sh : Type} (C : Cache) (step : LStep S Leak) (shape : S → Sh)
    (fetchAddr : S → Option Nat) : LStep (S × C.St) (Sh × C.St) := fun c =>
  (step c.1).map fun r =>
    let cs₁ := touch C c.2 ((fetchAddr c.1).toList ++ r.1.filterMap Leak.addr)
    ([(shape c.1, cs₁)], (r.2, cs₁))

section Steps

variable {S Sh : Type} (C : Cache) (step : LStep S Leak) (shape : S → Sh)
  (fetchAddr : S → Option Nat)

/-- A final configuration is final for the hardware.

Proof: By definition. -/
theorem hwStep_none {s : S} {cs : C.St} (h : step s = none) :
    hwStep C step shape fetchAddr (s, cs) = none := by
  first
    | exact congrArg (Option.map _) h
    | simp [hwStep, h]

/-- A step of the processor is a hardware step.

Proof: By definition. -/
theorem hwStep_some {s s₁ : S} {cs : C.St} {ls : List Leak} (h : step s = some (ls, s₁)) :
    hwStep C step shape fetchAddr (s, cs) =
      some ([(shape s, touch C cs ((fetchAddr s).toList ++ ls.filterMap Leak.addr))],
        (s₁, touch C cs ((fetchAddr s).toList ++ ls.filterMap Leak.addr))) := by
  first
    | exact congrArg (Option.map _) h
    | simp [hwStep, h]

end Steps

-- `observe_of_some` (a step seen through an observer) is the theorem of the same name in the
-- Runs part above: this file had an identical copy, removed in the merged file.

/-- A final observed step is final.

Proof: Otherwise the observed step is `some`. -/
theorem step_none_of_observe {S : Type} {o : ObsMode} {step : LStep S Leak} {s : S}
    (h : observe o step s = none) : step s = none := by
  cases hs : step s with
  | none => rfl
  | some r =>
    obtain ⟨ls, s₁⟩ := r
    rw [observe_of_some hs] at h
    cases h

/-- An observed step comes from a step with those leaks.

Proof: By cases on the step. -/
theorem step_some_of_observe {S : Type} {o : ObsMode} {step : LStep S Leak} {s s₁ : S}
    {obs : List Obs} (h : observe o step s = some (obs, s₁)) :
    ∃ ls, step s = some (ls, s₁) ∧ obs = ls.map o.view := by
  cases hs : step s with
  | none =>
    have h' : observe o step s = none := by
      first
        | exact congrArg (Option.map _) hs
        | simp [observe, hs]
    rw [h'] at h
    cases h
  | some r =>
    obtain ⟨ls, s₂⟩ := r
    rw [observe_of_some hs] at h
    injection h with h'
    injection h' with h1 h2
    subst h2
    exact ⟨ls, rfl, h1.symm⟩

/-! ## The general argument -/

/-- Lock-step contract satisfaction. Let `Same` relate configurations whose in-flight work has the
same shape. If
* `Same` configurations are final together (`hnone`),
* their steps have the same number of leaks (`hlen`),
* their next configurations are `Same` when the leaks look the same to `o` (`hnext`),
* and they have the same shape and fetch address (`hshape`),
then two `Same` configurations with the same observed trace have the same hardware trace.

Arguments:
* `C`, `step`, `shape`, `fetchAddr`: the hardware.
* `o`: the observer of the contract.
* `Same`: the lock-step relation.
* `hr`, `hr'`: the two runs have the same observed trace.
* `hS`: the start configurations are `Same`.
* `hw`, `hw'`: the hardware runs, from the same cache.

Proof: By induction on the first run. Each step has as many leaks on both sides (`hlen`), so the
common trace splits at the same point and the leaks of the step look the same; then the next
configurations are `Same` (`hnext`), the shapes agree (`hshape`), and the caches touched the same
addresses (`filterMap_addr_eq`). -/
theorem hw_lockstep {S Sh : Type} (C : Cache) (step : LStep S Leak) (shape : S → Sh)
    (fetchAddr : S → Option Nat) (o : ObsMode) (Same : S → S → Prop)
    (hnone : ∀ s s', Same s s' → (step s = none ↔ step s' = none))
    (hlen : ∀ s s' ls ls' s₁ s₁', Same s s' → step s = some (ls, s₁) →
      step s' = some (ls', s₁') → ls.length = ls'.length)
    (hnext : ∀ s s' ls ls' s₁ s₁', Same s s' → step s = some (ls, s₁) →
      step s' = some (ls', s₁') → ls.map o.view = ls'.map o.view → Same s₁ s₁')
    (hshape : ∀ s s', Same s s' → shape s = shape s' ∧ fetchAddr s = fetchAddr s')
    {s s' : S} {t : List Obs} {cs : C.St} {w w' : List (Sh × C.St)}
    (hr : Run (observe o step) s t) (hr' : Run (observe o step) s' t) (hS : Same s s')
    (hw : Run (hwStep C step shape fetchAddr) (s, cs) w)
    (hw' : Run (hwStep C step shape fetchAddr) (s', cs) w') : w = w' := by
  induction hr generalizing s' cs w w' with
  | halt hs =>
    have h₀ := step_none_of_observe hs
    have h₀' := (hnone _ _ hS).mp h₀
    cases hw with
    | halt _ =>
      cases hw' with
      | halt _ => rfl
      | next hx _ =>
        rw [hwStep_none C step shape fetchAddr h₀'] at hx
        cases hx
    | next hx _ =>
      rw [hwStep_none C step shape fetchAddr h₀] at hx
      cases hx
  | @next s s₁ obs t₁ hs hrun ih =>
    obtain ⟨ls, hls, rfl⟩ := step_some_of_observe hs
    cases hs' : step s' with
    | none =>
      rw [(hnone _ _ hS).mpr hs'] at hls
      cases hls
    | some r =>
      obtain ⟨ls', s₁'⟩ := r
      have hobs' : observe o step s' = some (ls'.map o.view, s₁') := observe_of_some hs'
      generalize hT : ls.map o.view ++ t₁ = T at hr'
      cases hr' with
      | halt hx =>
        rw [hobs'] at hx
        cases hx
      | @next _ s₂ obs' t₂ hx hrun' =>
        rw [hobs'] at hx
        injection hx with hx'
        injection hx' with e1 e2
        subst e1
        subst e2
        have hl := hlen _ _ _ _ _ _ hS hls hs'
        obtain ⟨hobs, rfl⟩ := List.append_inj hT (by simp [hl])
        have hS₁ := hnext _ _ _ _ _ _ hS hls hs' hobs
        obtain ⟨hsh, hf⟩ := hshape _ _ hS
        cases hw with
        | halt hx =>
          rw [hwStep_some C step shape fetchAddr hls] at hx
          cases hx
        | @next _ c₁ wo w₁ hx hw₁ =>
          cases hw' with
          | halt hx' =>
            rw [hwStep_some C step shape fetchAddr hs'] at hx'
            cases hx'
          | @next _ c₁' wo' w₁' hx' hw₁' =>
            rw [hwStep_some C step shape fetchAddr hls] at hx
            rw [hwStep_some C step shape fetchAddr hs'] at hx'
            injection hx with hx₁
            injection hx₁ with ewo ec
            injection hx' with hx₁'
            injection hx₁' with ewo' ec'
            subst ewo
            subst ec
            subst ewo'
            subst ec'
            have hcs : touch C cs ((fetchAddr s').toList ++ ls'.filterMap Leak.addr) =
                touch C cs ((fetchAddr s).toList ++ ls.filterMap Leak.addr) := by
              rw [← hf, ← filterMap_addr_eq o hobs]
            rw [hcs] at hw₁'
            rw [hsh, hcs, ih hrun' hS₁ hw₁ hw₁']

/-! ## The in-order processor (`seq`) -/

/-- The number of leaks of an instruction. -/
def leakCount : Option Instr → Nat
  | none => 0
  | some .skip => 0
  | some (.assign _ _) => 0
  | some (.load _ _) => 1
  | some (.store _ _) => 1
  | some (.jmp _) => 1
  | some (.beqz _ _) => 1
  | some .spbarr => 0

/-- The program counter an observation shows, if it is a `pc` observation. -/
def Obs.pcOf : Obs → Loc
  | .pc ℓ => ℓ
  | _ => none

/-- The next program counter after the instruction at `ℓ`, from what the step showed: jumps and
branches show it, other instructions go to `ℓ + 1`.

Arguments:
* `p`: the program.
* `ℓ`: the current program counter.
* `obs`: what the step showed. -/
def nextPc (p : Prog) (ℓ : Nat) (obs : List Obs) : Loc :=
  match fetch p ℓ with
  | none => none
  | some .skip => some (ℓ + 1)
  | some (.assign _ _) => some (ℓ + 1)
  | some (.load _ _) => some (ℓ + 1)
  | some (.store _ _) => some (ℓ + 1)
  | some (.jmp _) => (obs.headD (.pc none)).pcOf
  | some (.beqz _ _) => (obs.headD (.pc none)).pcOf
  | some .spbarr => some (ℓ + 1)

/-- An architectural step from a running state is not final.

Proof: Every instruction (and running past the end) takes a step. -/
theorem archStep_ne_none {p : Prog} {σ : Arch} {ℓ : Nat} (hpc : σ.pc = some ℓ) :
    archStep p σ ≠ none := by
  unfold archStep
  rw [hpc]
  cases hf : fetch p ℓ with
  | none => simp [hf]
  | some i => cases i <;> simp [hf]

/-- An architectural step is final exactly when the program has terminated.

Proof: `archStep_halted` and `archStep_ne_none`. -/
theorem archStep_none_iff {p : Prog} {σ : Arch} : archStep p σ = none ↔ σ.pc = none := by
  constructor
  · intro h
    cases hpc : σ.pc with
    | none => rfl
    | some ℓ => exact absurd h (archStep_ne_none hpc)
  · exact archStep_halted

/-- The shape of an architectural step: its number of leaks only depends on the instruction, and
its next program counter on the instruction and on what the step showed.

Arguments:
* `o`: the observer.
* `hpc`: the program counter.
* `h`: the step.

Proof: By cases on the instruction. -/
theorem archStep_shape (o : ObsMode) {p : Prog} {σ σ₁ : Arch} {ℓ : Nat} {ls : List Leak}
    (hpc : σ.pc = some ℓ) (h : archStep p σ = some (ls, σ₁)) :
    ls.length = leakCount (fetch p ℓ) ∧ σ₁.pc = nextPc p ℓ (ls.map o.view) := by
  unfold archStep at h
  rw [hpc] at h
  cases hf : fetch p ℓ with
  | none =>
    simp only [hf] at h
    injection h with h'
    injection h' with e1 e2
    subst e1
    subst e2
    simp [leakCount, nextPc, hf]
  | some i =>
    cases i <;>
      (simp only [hf] at h
       injection h with h'
       injection h' with e1 e2
       subst e1
       subst e2
       simp [leakCount, nextPc, hf, view_pc, Obs.pcOf])

/-- The data-independent view of the in-order processor: the program counter and the instruction
there. -/
def seqShape (p : Prog) (σ : Arch) : Loc × Option Instr := (σ.pc, σ.pc.bind (fetch p))

/-- `{|·|}_seq`: the hardware trace of the in-order processor with cache `C`.

Arguments:
* `C`: the cache model. -/
def seqHw (C : Cache) : Prog → Mem → List ((Loc × Option Instr) × C.St) → Prop :=
  fun p m w => Run (hwStep C (archStep p) (seqShape p) Arch.pc) (Arch.init m, C.init) w

/-- Theorem 2: the in-order processor satisfies `⟦·⟧^seq_o`, for both observers and any cache.

Proof: `hw_lockstep` with `Same σ σ' := σ.pc = σ'.pc`: the instruction, hence the number of leaks
and the shape, only depends on `pc` (`archStep_shape`), and the next `pc` is shown by jumps and
branches. -/
theorem seq_satisfies (C : Cache) (o : ObsMode) : Satisfies (seqHw C) (contract .seq o) := by
  intro p m m' t w w' hc hc' hw hw'
  refine hw_lockstep C (archStep p) (seqShape p) Arch.pc o (fun σ σ' => σ.pc = σ'.pc)
    ?_ ?_ ?_ ?_ hc hc' rfl hw hw'
  · intro σ σ' hS
    rw [archStep_none_iff, archStep_none_iff, hS]
  · intro σ σ' ls ls' σ₁ σ₁' hS h h'
    cases hpc : σ.pc with
    | none =>
      rw [archStep_halted hpc] at h
      cases h
    | some ℓ =>
      rw [(archStep_shape o hpc h).1, (archStep_shape o (hS.symm.trans hpc) h').1]
  · intro σ σ' ls ls' σ₁ σ₁' hS h h' hv
    cases hpc : σ.pc with
    | none =>
      rw [archStep_halted hpc] at h
      cases h
    | some ℓ =>
      show σ₁.pc = σ₁'.pc
      rw [(archStep_shape o hpc h).2, (archStep_shape o (hS.symm.trans hpc) h').2, hv]
  · intro σ σ' hS
    refine ⟨?_, hS⟩
    unfold seqShape
    rw [hS]

/-- Theorem 2 for `ct`. -/
theorem seq_satisfies_ct (C : Cache) : Satisfies (seqHw C) (contract .seq .ct) :=
  seq_satisfies C .ct

/-! ## The always-mispredicting processor (`spec`) -/

/-- The shape of one entry of the stack: its program counter and window. -/
def shp (x : Arch × Window) : Loc × Window := (x.1.pc, x.2)

/-- The data-independent view of the speculating processor: the program counter and window of
every path in flight. -/
def specShape (c : SpecConf) : List (Loc × Window) := c.map shp

/-- The address of the instruction fetch: the program counter of the current path. -/
def specFetch (c : SpecConf) : Option Nat := ((specShape c).head?).bind Prod.fst

/-- `{|·|}_spec`: the hardware trace of the speculating processor with window `w` and cache `C`.

Arguments:
* `C`: the cache model.
* `w`: the speculative window. -/
def specHw (C : Cache) (w : Nat) : Prog → Mem → List (List (Loc × Window) × C.St) → Prop :=
  fun p m h => Run (hwStep C (specStep w p) specShape specFetch) ([(Arch.init m, none)], C.init) h

/-- The shapes from which the speculating processor stops: nothing in flight, or a single path that
is used up or terminated. -/
def haltShape : List (Loc × Window) → Prop
  | [] => True
  | (pc, ω) :: rest => rest = [] ∧ (ω = some 0 ∨ pc = none)

/-- The number of leaks of a step of the speculating processor, from its shape. -/
def specLen (p : Prog) : List (Loc × Window) → Nat
  | [] => 0
  | (pc, ω) :: _ =>
    if ω = some 0 then 1
    else
      match pc with
      | none => 1
      | some ℓ =>
        match fetch p ℓ with
        | some (.beqz _ _) => 1
        | some .spbarr => 0
        | i => leakCount i

/-- The shape after a step of the speculating processor, from the shape before and what the step
showed. For a branch, the step shows the mispredicted target; the correct one is the other target. -/
def specNext (w : Nat) (p : Prog) : List (Loc × Window) → List Obs → List (Loc × Window)
  | [], _ => []
  | (pc, ω) :: rest, obs =>
    if ω = some 0 then rest
    else
      match pc with
      | none => rest
      | some ℓ =>
        match fetch p ℓ with
        | some (.beqz _ t) =>
          ((obs.headD (.pc none)).pcOf, if ω = none then some w else ω.map (· - 1)) ::
            ((if (obs.headD (.pc none)).pcOf = some (ℓ + 1) then t else some (ℓ + 1)),
              ω.map (· - 1)) :: rest
        | some .spbarr => (some (ℓ + 1), if ω = none then none else some 0) :: rest
        | _ => (nextPc p ℓ obs, ω.map (· - 1)) :: rest

/-- The speculating processor stops exactly at the halting shapes.

Proof: By cases on the top of the stack; a running path always steps (`archStep_ne_none`). -/
theorem specStep_none_iff (w : Nat) (p : Prog) (c : SpecConf) :
    specStep w p c = none ↔ haltShape (c.map shp) := by
  cases c with
  | nil => simp [specStep, haltShape]
  | cons x s =>
    obtain ⟨σ, ω⟩ := x
    by_cases hω : ω = some 0
    · subst hω
      cases s with
      | nil => simp [specStep, rollback, haltShape, shp]
      | cons y s₂ =>
        obtain ⟨σ₂, ω₂⟩ := y
        simp [specStep, rollback, haltShape, shp]
    · cases hpc : σ.pc with
      | none =>
        cases s with
        | nil => simp [specStep, rollback, haltShape, shp, hω, hpc]
        | cons y s₂ =>
          obtain ⟨σ₂, ω₂⟩ := y
          simp [specStep, rollback, haltShape, shp, hω, hpc]
      | some ℓ =>
        have hne : specStep w p ((σ, ω) :: s) ≠ none := by
          cases ha : archStep p σ with
          | none => exact absurd ha (archStep_ne_none hpc)
          | some r =>
            cases hf : fetch p ℓ with
            | none => simp [specStep, hω, hpc, hf, ha]
            | some i => cases i <;> simp [specStep, hω, hpc, hf, ha]
        simp only [hne, false_iff]
        simp [haltShape, shp, hω, hpc]

/-- The shape of a step of the speculating processor: its number of leaks only depends on the
shape, and the next shape on the shape and on what the step showed.

Arguments:
* `o`: the observer.
* `h`: the step.

Proof: By cases on the top of the stack and on the instruction (ROLLBACK, BRANCH, BARRIER, STEP).
For BRANCH, the correct target is determined by the mispredicted one; for STEP,
`archStep_shape`. -/
theorem specStep_shape (o : ObsMode) {w : Nat} {p : Prog} {c c₁ : SpecConf} {ls : List Leak}
    (h : specStep w p c = some (ls, c₁)) :
    ls.length = specLen p (c.map shp) ∧ c₁.map shp = specNext w p (c.map shp) (ls.map o.view) := by
  cases c with
  | nil => simp [specStep] at h
  | cons x s =>
    obtain ⟨σ, ω⟩ := x
    by_cases hω : ω = some 0
    · -- ROLLBACK: the window is used up
      subst hω
      cases s with
      | nil => simp [specStep, rollback] at h
      | cons y s₂ =>
        obtain ⟨σ₂, ω₂⟩ := y
        simp [specStep, rollback] at h
        obtain ⟨rfl, rfl⟩ := h
        simp [specLen, specNext, shp, view_pc]
    · cases hpc : σ.pc with
      | none =>
        -- ROLLBACK: the path terminated
        cases s with
        | nil => simp [specStep, rollback, hω, hpc] at h
        | cons y s₂ =>
          obtain ⟨σ₂, ω₂⟩ := y
          simp [specStep, rollback, hω, hpc] at h
          obtain ⟨rfl, rfl⟩ := h
          simp [specLen, specNext, shp, hω, hpc, view_pc]
      | some ℓ =>
        cases ha : archStep p σ with
        | none => exact absurd ha (archStep_ne_none hpc)
        | some r =>
          obtain ⟨ls₀, σ₀⟩ := r
          have hsh := archStep_shape o hpc ha
          cases hf : fetch p ℓ with
          | none =>
            -- STEP past the end of the program
            simp [specStep, hω, hpc, hf, ha] at h
            obtain ⟨rfl, rfl⟩ := h
            rw [hf] at hsh
            exact ⟨by simp [specLen, shp, hω, hpc, hf, hsh.1],
              by simp [specNext, shp, hω, hpc, hf, hsh.2]⟩
          | some i =>
            cases i with
            | beqz x t =>
              -- BRANCH
              simp [specStep, hω, hpc, hf] at h
              obtain ⟨rfl, rfl⟩ := h
              refine ⟨by simp [specLen, shp, hω, hpc, hf], ?_⟩
              by_cases hx : σ.regs x = 0
              · simp [specNext, shp, hω, hpc, hf, hx, view_pc, Obs.pcOf]
              · by_cases ht : t = some (ℓ + 1)
                · simp [specNext, shp, hω, hpc, hf, hx, ht, view_pc, Obs.pcOf]
                · simp [specNext, shp, hω, hpc, hf, hx, ht, view_pc, Obs.pcOf]
            | spbarr =>
              -- BARRIER
              simp [specStep, hω, hpc, hf] at h
              obtain ⟨rfl, rfl⟩ := h
              exact ⟨by simp [specLen, shp, hω, hpc, hf], by simp [specNext, shp, hω, hpc, hf]⟩
            | skip =>
              simp [specStep, hω, hpc, hf, ha] at h
              obtain ⟨rfl, rfl⟩ := h
              rw [hf] at hsh
              exact ⟨by simp [specLen, shp, hω, hpc, hf, hsh.1],
                by simp [specNext, shp, hω, hpc, hf, hsh.2]⟩
            | assign x e =>
              simp [specStep, hω, hpc, hf, ha] at h
              obtain ⟨rfl, rfl⟩ := h
              rw [hf] at hsh
              exact ⟨by simp [specLen, shp, hω, hpc, hf, hsh.1],
                by simp [specNext, shp, hω, hpc, hf, hsh.2]⟩
            | load x e =>
              simp [specStep, hω, hpc, hf, ha] at h
              obtain ⟨rfl, rfl⟩ := h
              rw [hf] at hsh
              exact ⟨by simp [specLen, shp, hω, hpc, hf, hsh.1],
                by simp [specNext, shp, hω, hpc, hf, hsh.2]⟩
            | store x e =>
              simp [specStep, hω, hpc, hf, ha] at h
              obtain ⟨rfl, rfl⟩ := h
              rw [hf] at hsh
              exact ⟨by simp [specLen, shp, hω, hpc, hf, hsh.1],
                by simp [specNext, shp, hω, hpc, hf, hsh.2]⟩
            | jmp e =>
              simp [specStep, hω, hpc, hf, ha] at h
              obtain ⟨rfl, rfl⟩ := h
              rw [hf] at hsh
              exact ⟨by simp [specLen, shp, hω, hpc, hf, hsh.1],
                by simp [specNext, shp, hω, hpc, hf, hsh.2]⟩

/-- Theorem 1, for the speculating processor: it satisfies `⟦·⟧^spec_o`, for both observers and
any cache.

Proof: `hw_lockstep` with `Same c c' := c.map shp = c'.map shp` and `specStep_none_iff`,
`specStep_shape`. -/
theorem spec_satisfies (C : Cache) (w : Nat) (o : ObsMode) :
    Satisfies (specHw C w) (contract (.spec w) o) := by
  intro p m m' t h h' hc hc' hw hw'
  refine hw_lockstep C (specStep w p) specShape specFetch o (fun c c' => c.map shp = c'.map shp)
    ?_ ?_ ?_ ?_ hc hc' rfl hw hw'
  · intro c c' hS
    rw [specStep_none_iff, specStep_none_iff, hS]
  · intro c c' ls ls' c₁ c₁' hS h₁ h₁'
    rw [(specStep_shape o h₁).1, (specStep_shape o h₁').1, hS]
  · intro c c' ls ls' c₁ c₁' hS h₁ h₁' hv
    show c₁.map shp = c₁'.map shp
    rw [(specStep_shape o h₁).2, (specStep_shape o h₁').2, hS, hv]
  · intro c c' hS
    refine ⟨hS, ?_⟩
    unfold specFetch specShape
    rw [hS]

/-! ## Speculation breaks the sequential contract (Example 1) -/

/-- A concrete cache: the list of accessed addresses, most recent first. -/
abbrev listCache : Cache where
  St := List Nat
  init := []
  access cs n := cs.contains n
  update cs n := n :: cs

/-- The hardware run of Example 1 on the speculating processor, with window `10`, from memory `m`.

Arguments:
* `m`: the memory. -/
def example1Hw (m : Mem) : Option (List (List (Loc × Window) × List Nat)) :=
  runN (hwStep listCache (specStep 10 Example1.prog) specShape specFetch) 30
    ([(Arch.init m, none)], listCache.init)

/-- Both runs terminate, and their hardware traces differ: the wrong path loads from `300` or
`364`, and the cache keeps it.

Proof: By computation. -/
theorem example1Hw_differ :
    (example1Hw Example1.mem₀).isSome ∧ (example1Hw Example1.mem₁).isSome ∧
      example1Hw Example1.mem₀ ≠ example1Hw Example1.mem₁ := by
  decide

/-- The speculating processor does not satisfy `⟦·⟧^seq_ct`: in Example 1, `mem₀` and `mem₁` have
the same `⟦·⟧^seq_ct` trace (`seq_ct_same`) but different hardware traces.

Proof: `example1Hw_differ` and `Example1.seq_ct_same`. -/
theorem spec_not_seq_ct : ¬ Satisfies (specHw listCache 10) (contract .seq .ct) := by
  intro hsat
  obtain ⟨h₀, h₁, hne⟩ := example1Hw_differ
  obtain ⟨w₀, e₀⟩ := Option.isSome_iff_exists.mp h₀
  obtain ⟨w₁, e₁⟩ := Option.isSome_iff_exists.mp h₁
  have heq := hsat Example1.prog Example1.mem₀ Example1.mem₁ _ w₀ w₁
    Example1.seq_ct_same.1 Example1.seq_ct_same.2 (runN_sound e₀) (runN_sound e₁)
  rw [e₀, e₁, heq] at hne
  exact hne rfl

/-- The in-order processor satisfies `⟦·⟧^seq_ct` with the same cache, so on Example 1 its hardware
traces agree. -/
example : Satisfies (seqHw listCache) (contract .seq .ct) := seq_satisfies_ct listCache

#eval example1Hw Example1.mem₀
#eval example1Hw Example1.mem₁

end MuAsm

end FromProcessor

/-! ## Part `OoO` -/

section FromOoO

/-
V of the paper: the out-of-order processor, parametric in the cache, the branch predictor and the
pipeline scheduler (Table III), and the adversary that observes the data-independent projection
of the reorder buffer, the cache, the predictor and the scheduler (V-C).

Hardware states `⟨m, a, buf, cs, bp, sc⟩` (`Hw`):
* `buf`, the reorder buffer: commands `i@T`, where `T` is `ε` (`none`) or the address of the
  branch whose prediction produced the command. Commands are µASM instructions whose expressions
  may be resolved to values (`Cmd`), plus `pc ← e` / `pc ← ℓ`.
* `cs`, `bp`, `sc`: the states of the cache, the predictor and the scheduler.

Steps (rule STEP): the scheduler chooses a directive `d = next(sc)`; one pipeline step `⇒d` runs
(`fetch`, `execute i`, `retire`); then `sc' = update(sc, buf'↓)`. If the chosen pipeline step
cannot run (a full buffer, an unresolved operand, …), the step stalls: nothing changes but the
scheduler. Choices made where the paper defers to its technical report:
* fetching an address with no instruction appends `pc ← ⊥` (the program terminates, as in the
  architectural semantics of the `MuAsm` section);
* a load waits for every earlier store and barrier (EXECUTE-LOAD-HIT has `store ∉ buf`,
  `spbarr ∉ buf`); a load miss only updates the cache, like FETCH-MISS;
* a branch resolves when its condition register is known: if the prediction was right the tag is
  removed, otherwise later commands are squashed (EXECUTE-BRANCH-ROLLBACK); both update the
  predictor with the outcome.

`gate` restricts which loads may execute: `noGate` for the baseline, and the eager-delay of
`loadDelay` in the `Countermeasures` section.

Hardware traces: `{|p|}(σ) = A(µ₀) · … · A(µₙ)` (`hwSem`), with `A(µ) = ⟨buf↓, cs, bp, sc⟩`.

Lean 4 core only.
-/

namespace MuAsm.OoO

/-! ## Components (Table III) -/

/-- Caches: states only track addresses; `access` says whether an access hits. -/
structure Cache where
  /-- Cache states. -/
  St : Type
  /-- The initial (invalidated) state. -/
  init : St
  /-- `access cs ℓ`: whether accessing `ℓ` hits. -/
  access : St → Nat → Bool
  /-- `update cs ℓ`: the state after accessing `ℓ`. -/
  update : St → Nat → St

/-- Branch predictors. -/
structure Predictor where
  /-- Predictor states. -/
  St : Type
  /-- The initial state. -/
  init : St
  /-- `predict bp ℓ`: the predicted target of the branch at `ℓ`. -/
  predict : St → Nat → Loc
  /-- `update bp ℓ t`: record that the branch at `ℓ` went to `t`. -/
  update : St → Nat → Loc → St

/-- Scheduler directives. -/
inductive Dir where
  /-- Fetch the instruction at the program counter. -/
  | fetch
  /-- Execute the `i`-th command of the buffer (from `1`). -/
  | execute (i : Nat)
  /-- Retire the first command of the buffer. -/
  | retire
  deriving DecidableEq, Repr

/-! ## The reorder buffer -/

/-- Commands of the reorder buffer. -/
inductive Cmd where
  | skip
  | spbarr
  /-- `x ← e`, not yet evaluated. -/
  | assign (x : Reg) (e : Expr)
  /-- `x ← v`, resolved; `v = none` is `⊥`. -/
  | value (x : Reg) (v : Option Nat)
  /-- `load x, e`, not yet performed. -/
  | load (x : Reg) (e : Expr)
  /-- `store x, e`, not yet resolved. -/
  | store (x : Reg) (e : Expr)
  /-- `store v, n`, resolved: write `v` at `n` on retirement. -/
  | storeR (v n : Nat)
  /-- `pc ← e`, not yet evaluated (indirect jump). -/
  | jump (e : Expr)
  /-- `pc ← ℓ`, resolved; `ℓ = none` is `⊥`. -/
  | setPc (t : Loc)
  deriving DecidableEq, Repr

/-- Buffer entries `i@T`: `T = none` is `ε`, `T = some ℓ` marks a prediction for the branch at
`ℓ`. -/
structure Entry where
  cmd : Cmd
  tag : Option Nat
  deriving DecidableEq, Repr

/-- Reorder buffers. -/
abbrev Buf := List Entry

/-- Resolved (`R`) or unresolved (`UR`) parts in `buf↓`. -/
inductive Res where
  | R
  | UR
  deriving DecidableEq, Repr

/-- The data-independent projection of a command: expressions and values become `R` or `UR`. -/
inductive CmdShape where
  | skip
  | spbarr
  | assign (x : Reg) (r : Res)
  | load (x : Reg)
  | store (r : Res)
  | pc (r : Res)
  deriving DecidableEq, Repr

/-- Projected entries. -/
abbrev EntryShape := CmdShape × Option Nat

/-- The projection of a command. -/
def Cmd.shape : Cmd → CmdShape
  | .skip => .skip
  | .spbarr => .spbarr
  | .assign x _ => .assign x .UR
  | .value x _ => .assign x .R
  | .load x _ => .load x
  | .store _ _ => .store .UR
  | .storeR _ _ => .store .R
  | .jump _ => .pc .UR
  | .setPc _ => .pc .R

/-- The projection of an entry. -/
def Entry.shape (e : Entry) : EntryShape := (e.cmd.shape, e.tag)

/-- `buf↓`. -/
def shapes (b : Buf) : List EntryShape := b.map Entry.shape

/-- Pipeline schedulers: they see only `buf↓`. -/
structure Scheduler where
  /-- Scheduler states. -/
  St : Type
  /-- The initial state. -/
  init : St
  /-- The next directive. -/
  next : St → Dir
  /-- The new state, from `buf'↓`. -/
  update : St → List EntryShape → St

/-! ## Partial assignments and `apl` -/

/-- Register assignments with unknown values (`⊥`). -/
abbrev PRegs := Reg → Option Nat

/-- `a[x ↦ v]` on partial assignments. -/
def pupd (a : PRegs) (x : Reg) (v : Option Nat) : PRegs := fun y => if y = x then v else a y

/-- `(|e|)(a)` on a partial assignment: `⊥` if a register it reads is `⊥`. -/
def evalP (a : PRegs) : Expr → Option Nat
  | .const n => some n
  | .reg x => a x
  | .un op e => (evalP a e).map op.eval
  | .bin op e₁ e₂ => (evalP a e₁).bind fun v₁ => (evalP a e₂).map (op.eval v₁)
  | .ite c e₁ e₂ => (evalP a c).bind fun v => if v = 0 then evalP a e₂ else evalP a e₁

/-- On a total assignment, partial evaluation is evaluation.

Proof: By induction on the expression. -/
theorem evalP_total (a : Regs) (e : Expr) : evalP (fun x => some (a x)) e = some (evalExpr a e) := by
  induction e with
  | const n => rfl
  | reg x => rfl
  | un op e ih => simp [evalP, evalExpr, ih]
  | bin op e₁ e₂ ih₁ ih₂ => simp [evalP, evalExpr, ih₁, ih₂]
  | ite c e₁ e₂ ihc ih₁ ih₂ =>
    by_cases h : evalExpr a c = 0 <;> simp [evalP, evalExpr, ihc, ih₁, ih₂, h]

/-- Whether an entry is a barrier. -/
def isBar (e : Entry) : Bool :=
  match e.cmd with
  | .spbarr => true
  | _ => false

/-- Whether an entry is a store. -/
def isStoreE (e : Entry) : Bool :=
  match e.cmd with
  | .store _ _ => true
  | .storeR _ _ => true
  | _ => false

/-- The effect of one in-flight command on the registers and the program counter. -/
def aplStep (st : PRegs × Loc) (e : Entry) : PRegs × Loc :=
  match e.cmd with
  | .assign x _ => (pupd st.1 x none, st.2)
  | .value x v => (pupd st.1 x v, st.2)
  | .load x _ => (pupd st.1 x none, st.2)
  | .jump _ => (st.1, none)
  | .setPc t => (st.1, t)
  | _ => st

/-- `apl(buf, a)`: the registers and program counter after the pending changes of `buf`, with `⊥`
for unresolved values; everything is `⊥` behind a barrier.

Arguments:
* `b`: the buffer.
* `a`: the committed registers.
* `pc`: the committed program counter. -/
def apl (b : Buf) (a : Regs) (pc : Loc) : PRegs × Loc :=
  if b.any isBar then (fun _ => none, none) else b.foldl aplStep (fun x => some (a x), pc)

/-- With nothing in flight, `apl` is the committed state.

Proof: By definition. -/
theorem apl_nil (a : Regs) (pc : Loc) : apl [] a pc = (fun x => some (a x), pc) := by
  simp [apl]

/-- `(|e|)(apl(pre, a))`, the value of an operand for the command after `pre`. With nothing in
flight the value is computed directly, which is the same thing (`evalPre_eq`) and lets in-order
execution compute by definition.

Arguments:
* `pre`: the commands before the executed one.
* `a`, `pc`: the committed registers and program counter.
* `e`: the expression. -/
def evalPre (pre : Buf) (a : Regs) (pc : Loc) (e : Expr) : Option Nat :=
  match pre with
  | [] => some (evalExpr a e)
  | _ => evalP (apl pre a pc).1 e

/-- `evalPre` is evaluation under `apl`.

Proof: With nothing in flight, `evalP_total`; otherwise by definition. -/
theorem evalPre_eq (pre : Buf) (a : Regs) (pc : Loc) (e : Expr) :
    evalPre pre a pc e = evalP (apl pre a pc).1 e := by
  cases pre with
  | nil => exact (evalP_total a e).symm
  | cons _ _ => rfl

/-- The target of the branch at `ℓ` to `t`, when its condition register holds `v`. -/
def brTarget (ℓ : Nat) (t : Loc) (v : Nat) : Loc := if v = 0 then t else some (ℓ + 1)

/-- The commands younger than a resolved branch: kept if the prediction was right (`ok`),
squashed otherwise. -/
def keepIf (ok : Bool) (post : Buf) : Buf := post.filter fun _ => ok

/-! ## Hardware states and steps -/

/-- Hardware states `⟨m, a, buf, cs, bp, sc⟩`. -/
structure Hw (C : Cache) (B : Predictor) (S : Scheduler) where
  arch : Arch
  buf : Buf
  cs : C.St
  bp : B.St
  sc : S.St

section Steps

variable {C : Cache} {B : Predictor} {S : Scheduler}

/-- The commands appended when fetching the instruction `i` at `ℓ` (FETCH rules): a predicted
`pc ← ℓ'@ℓ` for branches, `pc ← e` for jumps, `i · pc ← ℓ + 1` otherwise, and `pc ← ⊥` past the
end of the program (`i = none`).

Arguments:
* `B`: the predictor.
* `bp`: the predictor state.
* `ℓ`: the address.
* `i`: the instruction there. -/
def fetchCmdsOf (B : Predictor) (bp : B.St) (ℓ : Nat) : Option Instr → Buf
  | none => [⟨.setPc none, none⟩]
  | some .skip => [⟨.skip, none⟩, ⟨.setPc (some (ℓ + 1)), none⟩]
  | some .spbarr => [⟨.spbarr, none⟩, ⟨.setPc (some (ℓ + 1)), none⟩]
  | some (.assign x e) => [⟨.assign x e, none⟩, ⟨.setPc (some (ℓ + 1)), none⟩]
  | some (.load x e) => [⟨.load x e, none⟩, ⟨.setPc (some (ℓ + 1)), none⟩]
  | some (.store x e) => [⟨.store x e, none⟩, ⟨.setPc (some (ℓ + 1)), none⟩]
  | some (.jmp e) => [⟨.jump e, none⟩]
  | some (.beqz _ _) => [⟨.setPc (B.predict bp ℓ), some ℓ⟩]

/-- The commands appended when fetching at `ℓ` in program `p`. -/
def fetchCmds (B : Predictor) (p : Prog) (bp : B.St) (ℓ : Nat) : Buf :=
  fetchCmdsOf B bp ℓ (fetch p ℓ)

/-- `⇒fetch`: if the buffer is not full and the next program counter is known, access the cache
there; on a hit, append the fetched commands (FETCH-…-HIT), on a miss only update the cache
(FETCH-MISS).

Arguments:
* `p`: the program.
* `w`: the size of the reorder buffer.
* `h`: the state. -/
def fetchStep (p : Prog) (w : Nat) (h : Hw C B S) : Hw C B S :=
  if h.buf.length < w then
    match (apl h.buf h.arch.regs h.arch.pc).2 with
    | none => h
    | some ℓ =>
      if C.access h.cs ℓ then
        { h with cs := C.update h.cs ℓ, buf := h.buf ++ fetchCmds B p h.bp ℓ }
      else
        { h with cs := C.update h.cs ℓ }
  else h

/-- `⇒execute i` on the entry `e` with the buffer `pre · e · post`.

Arguments:
* `p`: the program.
* `gate`: whether a load with this prefix may execute.
* `pre`, `e`, `post`: the buffer around the entry.
* `h`: the state. -/
def execEntry (p : Prog) (gate : Buf → Bool) (pre : Buf) (e : Entry) (post : Buf)
    (h : Hw C B S) : Hw C B S :=
  let a' := (apl pre h.arch.regs h.arch.pc).1
  let ev := evalPre pre h.arch.regs h.arch.pc
  let bar := pre.any isBar
  match e.cmd with
  | .assign x ex =>
    match ev ex with
    | some v => { h with buf := pre ++ ⟨.value x (some v), e.tag⟩ :: post }
    | none => h
  | .load x ex =>
    if bar || pre.any isStoreE || !gate pre then h
    else
      match ev ex with
      | some n =>
        if C.access h.cs n then
          { h with buf := pre ++ ⟨.value x (some (h.arch.mem n)), e.tag⟩ :: post,
                   cs := C.update h.cs n }
        else
          { h with cs := C.update h.cs n }
      | none => h
  | .store x ex =>
    match a' x, ev ex with
    | some v, some n => { h with buf := pre ++ ⟨.storeR v n, e.tag⟩ :: post }
    | _, _ => h
  | .jump ex =>
    match ev ex with
    | some n => { h with buf := pre ++ ⟨.setPc (some n), e.tag⟩ :: post }
    | none => h
  | .setPc t =>
    match e.tag with
    | none => h
    | some ℓ₀ =>
      if bar then h
      else
        match fetch p ℓ₀ with
        | some (.beqz x ℓ'') =>
          match a' x with
          | some v =>
            -- EXECUTE-BRANCH-COMMIT if the prediction `t` was right (the younger commands stay),
            -- EXECUTE-BRANCH-ROLLBACK otherwise (they are squashed); either way the entry becomes
            -- `pc ← ℓ'@ε` with the correct target and the predictor learns it
            { h with buf := pre ++ ⟨.setPc (brTarget ℓ₀ ℓ'' v), none⟩ ::
                              keepIf (decide (brTarget ℓ₀ ℓ'' v = t)) post,
                     bp := B.update h.bp ℓ₀ (brTarget ℓ₀ ℓ'' v) }
          | none => h
        | _ => h
  | _ => h

/-- `⇒execute i`: execute the `i`-th command (from `1`).

Arguments:
* `p`: the program.
* `gate`: the load gate.
* `i`: the index.
* `h`: the state. -/
def executeStep (p : Prog) (gate : Buf → Bool) (i : Nat) (h : Hw C B S) : Hw C B S :=
  match h.buf.drop (i - 1) with
  | [] => h
  | e :: post => execEntry p gate (h.buf.take (i - 1)) e post h

/-- `⇒retire`: retire the first command if it is resolved and not predicted (RETIRE-…).

Arguments:
* `h`: the state. -/
def retireStep (h : Hw C B S) : Hw C B S :=
  match h.buf with
  | ⟨.skip, none⟩ :: rest => { h with buf := rest }
  | ⟨.spbarr, none⟩ :: rest => { h with buf := rest }
  | ⟨.value x (some v), none⟩ :: rest =>
    { h with arch := { h.arch with regs := update h.arch.regs x v }, buf := rest }
  | ⟨.storeR v n, none⟩ :: rest =>
    { h with arch := { h.arch with mem := update h.arch.mem n v }, buf := rest,
             cs := C.update h.cs n }
  | ⟨.setPc t, none⟩ :: rest => { h with arch := { h.arch with pc := t }, buf := rest }
  | _ => h

/-- `⇒d`.

Arguments:
* `p`: the program.
* `w`: the size of the reorder buffer.
* `gate`: the load gate.
* the directive and the state. -/
def coreStep (p : Prog) (w : Nat) (gate : Buf → Bool) : Dir → Hw C B S → Hw C B S
  | .fetch, h => fetchStep p w h
  | .execute i, h => executeStep p gate i h
  | .retire, h => retireStep h

/-- Final states: nothing in flight and the program has terminated. -/
def Hw.final (h : Hw C B S) : Bool := h.buf.isEmpty && h.arch.pc.isNone

/-- Rule STEP.

Arguments:
* `p`: the program.
* `w`: the size of the reorder buffer.
* `gate`: the load gate.
* `h`: the state. -/
def hwStep (p : Prog) (w : Nat) (gate : Buf → Bool) (h : Hw C B S) : Option (Hw C B S) :=
  if h.final then none
  else
    let h' := coreStep p w gate (S.next h.sc) h
    some { h' with sc := S.update h.sc (shapes h'.buf) }

end Steps

/-! ## The adversary and hardware traces -/

/-- Observations of the adversary: `⟨buf↓, cs, bp, sc⟩`. -/
abbrev AObs (C : Cache) (B : Predictor) (S : Scheduler) :=
  List EntryShape × C.St × B.St × S.St

/-- `A(⟨m, a, buf, cs, bp, sc⟩) = ⟨buf↓, cs, bp, sc⟩` (V-C). -/
def adv {C : Cache} {B : Predictor} {S : Scheduler} (h : Hw C B S) : AObs C B S :=
  (shapes h.buf, h.cs, h.bp, h.sc)

/-- Hardware steps, labelled with what the adversary sees after them.

Arguments:
* `p`: the program.
* `w`: the size of the reorder buffer.
* `gate`: the load gate. -/
def hwL {C : Cache} {B : Predictor} {S : Scheduler} (p : Prog) (w : Nat) (gate : Buf → Bool)
    (h : Hw C B S) : Option (List (AObs C B S) × Hw C B S) :=
  (hwStep p w gate h).map fun h' => ([adv h'], h')

/-- The initial hardware state for memory `m`: registers and program counter `0`, an empty buffer
and initial components.

Arguments:
* `C`, `B`, `S`: the components.
* `m`: the memory. -/
def initHw (C : Cache) (B : Predictor) (S : Scheduler) (m : Mem) : Hw C B S :=
  ⟨Arch.init m, [], C.init, B.init, S.init⟩

/-- `{|p|}(σ) = A(µ₀) · … · A(µₙ)`: the hardware trace semantics.

Arguments:
* `C`, `B`, `S`: the components.
* `w`: the size of the reorder buffer.
* `gate`: the load gate. -/
def hwSem (C : Cache) (B : Predictor) (S : Scheduler) (w : Nat) (gate : Buf → Bool) :
    Prog → Mem → List (AObs C B S) → Prop :=
  fun p m h => ∃ t, Run (hwL p w gate) (initHw C B S m) t ∧ h = adv (initHw C B S m) :: t

/-- No restriction on loads: the baseline processor. -/
def noGate : Buf → Bool := fun _ => true

/-- `{|·|}`: the baseline out-of-order processor.

Arguments:
* `C`, `B`, `S`: the components.
* `w`: the size of the reorder buffer. -/
abbrev baseHw (C : Cache) (B : Predictor) (S : Scheduler) (w : Nat) :
    Prog → Mem → List (AObs C B S) → Prop :=
  hwSem C B S w noGate

/-! ## Schedulers -/

/-- Whether a projected head can retire. -/
def retirable : CmdShape → Option Nat → Bool
  | .skip, none => true
  | .spbarr, none => true
  | .assign _ .R, none => true
  | .store .R, none => true
  | .pc .R, none => true
  | _, _ => false

/-- The directive of the sequential scheduler (VI-A): `fetch` on an empty buffer, `retire` if
the first command is resolved, `execute 1` otherwise. -/
def seqDir : List EntryShape → Dir
  | [] => .fetch
  | (c, tag) :: _ => if retirable c tag then .retire else .execute 1

/-- The sequential scheduler: its state is its next directive. -/
abbrev seqSched : Scheduler where
  St := Dir
  init := .fetch
  next d := d
  update _ sh := seqDir sh

/-- A scheduler that follows a script of directives, then behaves like the sequential one. -/
abbrev scriptSched (script : List Dir) : Scheduler where
  St := List Dir × Dir
  init := (script, .fetch)
  next st :=
    match st.1 with
    | d :: _ => d
    | [] => st.2
  update st sh := (st.1.drop 1, seqDir sh)

/-- `{|·|}_seq`: the processor with the sequential scheduler (`seq`, VI-A).

Arguments:
* `C`, `B`: the cache and the predictor.
* `w`: the size of the reorder buffer. -/
abbrev seqHw (C : Cache) (B : Predictor) (w : Nat) :
    Prog → Mem → List (AObs C B seqSched) → Prop :=
  hwSem C B seqSched w noGate

/-! ## Concrete components, for counterexamples -/

/-- A cache that always hits and logs every accessed address, most recent first. The log is what
a trace-based adversary probing the cache learns. -/
abbrev logCache : Cache where
  St := List Nat
  init := []
  access _ _ := true
  update cs n := n :: cs

/-- A predictor that always predicts that branches fall through. -/
abbrev fallthrough : Predictor where
  St := Unit
  init := ()
  predict _ ℓ := some (ℓ + 1)
  update _ _ _ := ()

/-! ## Contract satisfaction and its refutation -/

/-- A computed counterexample to `{|·|} ⊢ ⟦·⟧`: two memories with the same contract trace whose
hardware runs end within `n` steps with different traces.

Arguments:
* `n`: the step bound.
* `hc`, `hc'`: the contract traces.
* `h`: the computed facts about the hardware runs.

Proof: Satisfaction would make the hardware traces equal. -/
theorem not_satisfies_by {C : Cache} {B : Predictor} {S : Scheduler} {w : Nat}
    {gate : Buf → Bool} {c : Contract} {p : Prog} {m m' : Mem} {t : List Obs} (n : Nat)
    (hc : c p m t) (hc' : c p m' t)
    (h : (runN (hwL p w gate) n (initHw C B S m)).isSome = true ∧
      (runN (hwL p w gate) n (initHw C B S m')).isSome = true ∧
      runN (hwL p w gate) n (initHw C B S m) ≠ runN (hwL p w gate) n (initHw C B S m')) :
    ¬ Satisfies (hwSem C B S w gate) c := by
  intro hsat
  obtain ⟨h₁, h₂, h₃⟩ := h
  obtain ⟨t₁, e₁⟩ := Option.isSome_iff_exists.mp h₁
  obtain ⟨t₂, e₂⟩ := Option.isSome_iff_exists.mp h₂
  have e := hsat p m m' t _ _ hc hc' ⟨t₁, runN_sound e₁, rfl⟩ ⟨t₂, runN_sound e₂, rfl⟩
  apply h₃
  rw [e₁, e₂, (List.cons.inj e).2]

/-! ## Example 1 on the baseline processor

The processor fetches the whole program of Example 1, predicting that the bounds check falls
through, and executes the three loads before resolving the branch. The load from `B` touches
`300 + A[10] * 64`, which the cache keeps after the rollback. -/

namespace Example1HW

/-- Fetch the six instructions (eleven entries), then execute `load y`, `load z, A + y`,
`z ← z * 64` and `load w, B + z`; the branch is entry `5`. -/
def script : List Dir :=
  [.fetch, .fetch, .fetch, .fetch, .fetch, .fetch, .execute 1, .execute 6, .execute 8,
    .execute 10]

/-- The hardware run of Example 1 from memory `m`, on the baseline processor. -/
def run (m : Mem) : Option (List (AObs logCache fallthrough (scriptSched script))) :=
  runN (hwL (C := logCache) (B := fallthrough) (S := scriptSched script) Example1.prog 16 noGate)
    100 (initHw logCache fallthrough (scriptSched script) m)

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 4000000 in
/-- Both runs end, with different traces.

Proof: By computation. -/
theorem differ :
    (run Example1.mem₀).isSome = true ∧ (run Example1.mem₁).isSome = true ∧
      run Example1.mem₀ ≠ run Example1.mem₁ := by
  decide

/-- The baseline processor does not satisfy `⟦·⟧^seq_ct`.

Proof: `differ`, with the common `⟦·⟧^seq_ct` trace of `Example1.seq_ct_same`. -/
theorem base_not_seq_ct :
    ¬ Satisfies (baseHw logCache fallthrough (scriptSched script) 16) (contract .seq .ct) :=
  not_satisfies_by 100 Example1.seq_ct_same.1 Example1.seq_ct_same.2 differ

end Example1HW

end MuAsm.OoO

end FromOoO

/-! ## Part `SeqProof` -/

section FromSeqProof

/-
Theorem 2 of the paper: the out-of-order processor of the `OoO` section with the sequential scheduler
satisfies the sequential constant-time contract, for every cache, every branch predictor and every
reorder buffer with room for one instruction:

  {|·|}_seq ⊢ ⟦·⟧^seq_ct            (`theorem2`)

and therefore also `⟦·⟧^seq_arch` (`theorem2_arch`).

The proof follows Appendix A of the paper, specialised to the sequential scheduler.
* Phases. Under `seq` the buffer only ever holds the commands of one instruction, in one of six
  phases (`Phase`): nothing in flight (`bnd`), fetched (`issued`), executed (`resolved`), a fetched
  jump (`jmp`), a fetched branch with its prediction (`br t`), and only `pc ← ℓ'` left (`after`).
  `hstate σ ℓ i k cs bp` is the hardware state in phase `k` of the instruction `i` at `ℓ`, started
  from the architectural state `σ`, with cache `cs` and predictor `bp`. This plays the role of the
  paper's relation `≡ⱼ` between contract and hardware states.
* Steps (`hwStep_halt`, `hwStep_fetch`, `step_mid`). One hardware step moves to the next phase, and
  from `after` to the next instruction, whose architectural state is the one the contract step
  produces (`archOut`). Where a step goes depends only on `ℓ`, the instruction, the cache, the
  predictor, and what the contract step shows (`ctObs`): the address of a load or a store, the
  target of a jump or a branch.
* Indistinguishability (`Pair`, the paper's `≈`): two hardware states in the same phase of the same
  instruction, with the same cache and predictor, from architectural states that have the same
  contract trace. Paired states look the same to the adversary (`adv_hstate`), and their steps lead
  to paired states (`pair_step`), because the contract steps of paired states show the same thing
  (`split_common`). This is the paper's indistinguishability lemma.
* `run_lockstep` (the `Runs` section): paired states have the same hardware trace.

Most step computations hold by definition (`rfl`); case splits are only needed on cache hits and
on the instruction at a branch's address.

Lean 4 core only.
-/

namespace MuAsm.OoO

/-! ## The contract step in closed form -/

/-- What the architectural step from `σ` at `ℓ` does, for the instruction `i` there: its leaks and
the next architectural state (`archStep_eq`). -/
def archOut (σ : Arch) (ℓ : Nat) : Option Instr → List Leak × Arch
  | none => ([], { σ with pc := none })
  | some .skip => ([], { σ with pc := some (ℓ + 1) })
  | some .spbarr => ([], { σ with pc := some (ℓ + 1) })
  | some (.assign x e) =>
    ([], { σ with regs := update σ.regs x (evalExpr σ.regs e), pc := some (ℓ + 1) })
  | some (.load x e) =>
    ([.load (evalExpr σ.regs e) (σ.mem (evalExpr σ.regs e))],
      { σ with regs := update σ.regs x (σ.mem (evalExpr σ.regs e)), pc := some (ℓ + 1) })
  | some (.store x e) =>
    ([.store (evalExpr σ.regs e)],
      { σ with mem := update σ.mem (evalExpr σ.regs e) (σ.regs x), pc := some (ℓ + 1) })
  | some (.jmp e) =>
    ([.pc (some (evalExpr σ.regs e))], { σ with pc := some (evalExpr σ.regs e) })
  | some (.beqz x t) =>
    ([.pc (brTarget ℓ t (σ.regs x))], { σ with pc := brTarget ℓ t (σ.regs x) })

/-- The architectural step from a running state is `archOut`.

Arguments:
* `p`: the program.
* `hpc`: the program counter.

Proof: Unfold the step at `ℓ`, then by cases on the instruction. -/
theorem archStep_eq (p : Prog) {σ : Arch} {ℓ : Nat} (hpc : σ.pc = some ℓ) :
    archStep p σ = some ((archOut σ ℓ (fetch p ℓ)).1, (archOut σ ℓ (fetch p ℓ)).2) := by
  first
    | (obtain ⟨m, a, pc⟩ := σ
       obtain rfl : pc = some ℓ := hpc
       unfold archStep
       dsimp only
       cases hf : fetch p ℓ with
       | none => rfl
       | some i => cases i <;> rfl)
    | (simp only [archStep, hpc]
       cases hf : fetch p ℓ with
       | none => rfl
       | some i => cases i <;> rfl)
    | (cases hf : fetch p ℓ with
       | none => simp [archStep, hpc, hf, archOut]
       | some i => cases i <;> simp [archStep, hpc, hf, archOut, brTarget])

/-- The number of leaks of an instruction. -/
def leakCount : Option Instr → Nat
  | some (.load _ _) | some (.store _ _) | some (.jmp _) | some (.beqz _ _) => 1
  | _ => 0

/-- The program counter that a `pc` observation shows. -/
def pcOfObs : List Obs → Loc
  | [.pc t] => t
  | _ => none

/-- The address that a load or store observation shows. -/
def addrOf : List Obs → Nat
  | [.load n] => n
  | [.store n] => n
  | _ => 0

/-- The next program counter after the instruction `i` at `ℓ`, from what its step showed. -/
def nextPcOf (ℓ : Nat) (i : Option Instr) (obs : List Obs) : Loc :=
  match i with
  | none => none
  | some (.jmp _) | some (.beqz _ _) => pcOfObs obs
  | some _ => some (ℓ + 1)

/-- Runs of the contract `⟦·⟧^seq_ct` from an architectural state. -/
abbrev CtRun (p : Prog) (σ : Arch) (t : List Obs) : Prop :=
  Run (observe .ct (archStep p)) σ t

/-- What the contract step of `i` at `ℓ` from `σ` shows. -/
def ctObs (σ : Arch) (ℓ : Nat) (i : Option Instr) : List Obs :=
  (archOut σ ℓ i).1.map (ObsMode.view .ct)

/-- The number of leaks only depends on the instruction.

Proof: By cases on the instruction. -/
theorem out_len (σ : Arch) (ℓ : Nat) (i : Option Instr) :
    (archOut σ ℓ i).1.length = leakCount i := by
  rcases i with _ | i
  · rfl
  · cases i <;> rfl

/-- The next program counter is determined by what the step shows.

Proof: By cases on the instruction. -/
theorem out_pc (σ : Arch) (ℓ : Nat) (i : Option Instr) :
    (archOut σ ℓ i).2.pc = nextPcOf ℓ i (ctObs σ ℓ i) := by
  rcases i with _ | i
  · rfl
  · cases i <;> rfl

/-- Two states at the same program counter with the same contract trace: their next steps show
the same thing, lead to the same program counter, and the rest of the trace is common.

Arguments:
* `hpc`, `hpc'`: the program counters.
* `hr`, `hr'`: the contract runs.

Proof: Both runs start with the step of `archStep_eq`. The two steps have as many observations
(`out_len`), so the common trace splits at the same place; then `out_pc` gives the program
counters. -/
theorem split_common {p : Prog} {σ σ' : Arch} {ℓ : Nat} {t : List Obs}
    (hpc : σ.pc = some ℓ) (hpc' : σ'.pc = some ℓ) (hr : CtRun p σ t) (hr' : CtRun p σ' t) :
    ctObs σ ℓ (fetch p ℓ) = ctObs σ' ℓ (fetch p ℓ) ∧
      (archOut σ ℓ (fetch p ℓ)).2.pc = (archOut σ' ℓ (fetch p ℓ)).2.pc ∧
      ∃ t₁, CtRun p (archOut σ ℓ (fetch p ℓ)).2 t₁ ∧ CtRun p (archOut σ' ℓ (fetch p ℓ)).2 t₁ := by
  obtain ⟨t₁, e₁, r₁⟩ :=
    run_cons (step := observe .ct (archStep p)) (observe_of_some (archStep_eq p hpc)) hr
  obtain ⟨t₂, e₂, r₂⟩ :=
    run_cons (step := observe .ct (archStep p)) (observe_of_some (archStep_eq p hpc')) hr'
  have hlen : (ctObs σ ℓ (fetch p ℓ)).length = (ctObs σ' ℓ (fetch p ℓ)).length := by
    first
      | (unfold ctObs
         rw [List.length_map, List.length_map, out_len, out_len])
      | simp [ctObs, out_len]
  obtain ⟨h1, h2⟩ := append_split (e₁.symm.trans e₂) hlen
  have hobs : ctObs σ ℓ (fetch p ℓ) = ctObs σ' ℓ (fetch p ℓ) := h1
  refine ⟨hobs, ?_, t₁, r₁, ?_⟩
  · rw [out_pc, out_pc, hobs]
  · rw [h2]
    exact r₂

/-! ## Phases of one instruction -/

/-- The phases of one instruction in the sequential pipeline. -/
inductive Phase where
  /-- Nothing in flight: the next step fetches. -/
  | bnd
  /-- `i · pc ← ℓ + 1` fetched, `i` not yet executed (non-control instructions). -/
  | issued
  /-- `i` executed, waiting to retire. -/
  | resolved
  /-- `pc ← e` fetched (jumps). -/
  | jmp
  /-- `pc ← t@ℓ` fetched with the prediction `t` (branches). -/
  | br (t : Loc)
  /-- Only `pc ← ℓ'` left: the next step completes the instruction. -/
  | after
  deriving DecidableEq

/-- The command of a fetched non-control instruction. -/
def instCmd : Option Instr → Cmd
  | some .skip => .skip
  | some .spbarr => .spbarr
  | some (.assign x e) => .assign x e
  | some (.load x e) => .load x e
  | some (.store x e) => .store x e
  | _ => .skip

/-- The command of an executed instruction, from the state before it. -/
def resCmd (σ : Arch) : Option Instr → Cmd
  | some (.assign x e) => .value x (some (evalExpr σ.regs e))
  | some (.load x e) => .value x (some (σ.mem (evalExpr σ.regs e)))
  | some (.store x e) => .storeR (σ.regs x) (evalExpr σ.regs e)
  | _ => .skip

/-- The target expression of a jump. -/
def jmpExpr : Option Instr → Expr
  | some (.jmp e) => e
  | _ => .const 0

/-- The buffer in each phase of the instruction `i` at `ℓ`, started from `σ`. -/
def phaseBuf (σ : Arch) (ℓ : Nat) (i : Option Instr) : Phase → Buf
  | .bnd => []
  | .issued => [⟨instCmd i, none⟩, ⟨.setPc (some (ℓ + 1)), none⟩]
  | .resolved => [⟨resCmd σ i, none⟩, ⟨.setPc (some (ℓ + 1)), none⟩]
  | .jmp => [⟨.jump (jmpExpr i), none⟩]
  | .br t => [⟨.setPc t, some ℓ⟩]
  | .after => [⟨.setPc (archOut σ ℓ i).2.pc, none⟩]

/-- The committed architectural state in each phase: `σ` until the effect of the instruction has
retired, then the state after it, except for the program counter. -/
def phaseArch (σ : Arch) (ℓ : Nat) (i : Option Instr) : Phase → Arch
  | .after => { (archOut σ ℓ i).2 with pc := σ.pc }
  | _ => σ

/-- The projection of a fetched command. -/
def instShape : Option Instr → CmdShape
  | some .skip => .skip
  | some .spbarr => .spbarr
  | some (.assign x _) => .assign x .UR
  | some (.load x _) => .load x
  | some (.store _ _) => .store .UR
  | _ => .skip

/-- The projection of an executed command. -/
def resShape : Option Instr → CmdShape
  | some (.assign x _) => .assign x .R
  | some (.load x _) => .assign x .R
  | some (.store _ _) => .store .R
  | _ => .skip

/-- `buf↓` in each phase: it does not depend on the architectural state. -/
def phaseShape (ℓ : Nat) (i : Option Instr) : Phase → List EntryShape
  | .bnd => []
  | .issued => [(instShape i, none), (.pc .R, none)]
  | .resolved => [(resShape i, none), (.pc .R, none)]
  | .jmp => [(.pc .UR, none)]
  | .br _ => [(.pc .R, some ℓ)]
  | .after => [(.pc .R, none)]

/-- `buf↓` of a phase buffer is `phaseShape`.

Proof: By cases on the phase and the instruction. -/
theorem shapes_phaseBuf (σ : Arch) (ℓ : Nat) (i : Option Instr) (k : Phase) :
    shapes (phaseBuf σ ℓ i k) = phaseShape ℓ i k := by
  cases k <;> (rcases i with _ | i) <;> (try cases i) <;> rfl

section Seq

variable {C : Cache} {B : Predictor}

/-- The state of the sequential processor with this architectural state, buffer, cache and
predictor; the scheduler state is the directive for the buffer. -/
def mkHw (a : Arch) (b : Buf) (cs : C.St) (bp : B.St) : Hw C B seqSched :=
  ⟨a, b, cs, bp, seqDir (shapes b)⟩

/-- Recompute the scheduler state, as rule STEP does. -/
def fixHw (h : Hw C B seqSched) : Hw C B seqSched := mkHw h.arch h.buf h.cs h.bp

/-- The hardware state in phase `k` of the instruction `i` at `ℓ`, started from `σ`. -/
def hstate (σ : Arch) (ℓ : Nat) (i : Option Instr) (k : Phase) (cs : C.St) (bp : B.St) :
    Hw C B seqSched :=
  mkHw (phaseArch σ ℓ i k) (phaseBuf σ ℓ i k) cs bp

/-- The adversary cannot tell two states in the same phase apart.

Proof: Both views are `phaseShape` with the same cache and predictor (`shapes_phaseBuf`). -/
theorem adv_hstate (σ σ' : Arch) (ℓ : Nat) (i : Option Instr) (k : Phase) (cs : C.St)
    (bp : B.St) : adv (hstate σ ℓ i k cs bp) = adv (hstate σ' ℓ i k cs bp) := by
  show (shapes (phaseBuf σ ℓ i k), cs, bp, seqDir (shapes (phaseBuf σ ℓ i k))) =
    (shapes (phaseBuf σ' ℓ i k), cs, bp, seqDir (shapes (phaseBuf σ' ℓ i k)))
  rw [shapes_phaseBuf, shapes_phaseBuf]

/-- The phase reached by fetching `i` at `ℓ`. -/
def fetchPhase (bp : B.St) (ℓ : Nat) : Option Instr → Phase
  | none => .after
  | some (.jmp _) => .jmp
  | some (.beqz _ _) => .br (B.predict bp ℓ)
  | some _ => .issued

/-- Fetching gives the state of `fetchPhase`.

Proof: By cases on the instruction; the state past the end of the program is `σ` with its own
program counter. -/
theorem fetch_hstate (σ : Arch) (ℓ : Nat) (i : Option Instr) (cs : C.St) (bp : B.St) :
    mkHw σ (fetchCmdsOf B bp ℓ i) cs bp = hstate σ ℓ i (fetchPhase bp ℓ i) cs bp := by
  rcases i with _ | i
  · rfl
  · cases i <;> rfl

/-- The phases that an instruction goes through. -/
def Valid (i : Option Instr) : Phase → Prop
  | .bnd => False
  | .after => True
  | .issued =>
    match i with
    | some .skip | some .spbarr | some (.assign _ _) | some (.load _ _) | some (.store _ _) => True
    | _ => False
  | .resolved =>
    match i with
    | some (.assign _ _) | some (.load _ _) | some (.store _ _) => True
    | _ => False
  | .jmp =>
    match i with
    | some (.jmp _) => True
    | _ => False
  | .br _ =>
    match i with
    | some (.beqz _ _) => True
    | _ => False

/-- Fetching reaches a phase of the instruction.

Proof: By cases on the instruction. -/
theorem valid_fetch (bp : B.St) (ℓ : Nat) (i : Option Instr) : Valid i (fetchPhase bp ℓ i) := by
  rcases i with _ | i
  · exact True.intro
  · cases i <;> exact True.intro

/-- The next phase, cache and predictor within an instruction, from what its contract step shows:
loads and stores touch the address `addrOf obs`, a load may miss and retry, and a branch teaches
the predictor its target `pcOfObs obs`. -/
def inner (ℓ : Nat) (i : Option Instr) (k : Phase) (cs : C.St) (bp : B.St) (obs : List Obs) :
    Phase × C.St × B.St :=
  match k, i with
  | .issued, some (.assign _ _) => (.resolved, cs, bp)
  | .issued, some (.load _ _) =>
    (if C.access cs (addrOf obs) then .resolved else .issued, C.update cs (addrOf obs), bp)
  | .issued, some (.store _ _) => (.resolved, cs, bp)
  | .issued, _ => (.after, cs, bp)
  | .resolved, some (.store _ _) => (.after, C.update cs (addrOf obs), bp)
  | .resolved, _ => (.after, cs, bp)
  | .jmp, _ => (.after, cs, bp)
  | .br _, _ => (.after, cs, B.update bp ℓ (pcOfObs obs))
  | k, _ => (k, cs, bp)

/-- The state after one step in phase `k`: the next phase of the same instruction, or after
`after` the next instruction, from the state the contract step produces. -/
def phaseNext (σ : Arch) (ℓ : Nat) (i : Option Instr) (k : Phase) (cs : C.St) (bp : B.St)
    (obs : List Obs) : Hw C B seqSched :=
  match k with
  | .after => mkHw (archOut σ ℓ i).2 [] cs bp
  | k => hstate σ ℓ i (inner ℓ i k cs bp obs).1 (inner ℓ i k cs bp obs).2.1
    (inner ℓ i k cs bp obs).2.2

/-- Steps within an instruction stay in its phases.

Proof: By cases on the phase and the instruction. -/
theorem valid_inner {ℓ : Nat} {i : Option Instr} {k : Phase} (cs : C.St) (bp : B.St)
    (obs : List Obs) (hv : Valid i k) : Valid i (inner ℓ i k cs bp obs).1 := by
  cases k with
  | bnd => exact False.elim hv
  | after => exact True.intro
  | jmp => exact True.intro
  | br _ => exact True.intro
  | resolved =>
    rcases i with _ | i
    · exact True.intro
    · cases i <;> exact True.intro
  | issued =>
    rcases i with _ | i
    · exact True.intro
    · cases i <;> first
        | exact True.intro
        | (show Valid _ (if C.access cs (addrOf obs) then Phase.resolved else Phase.issued)
           cases C.access cs (addrOf obs) <;> exact True.intro)

/-- The adversary cannot tell the next states apart.

Proof: After `after` both buffers are empty; otherwise `adv_hstate`. -/
theorem adv_next (σ σ' : Arch) (ℓ : Nat) (i : Option Instr) (k : Phase) (cs : C.St) (bp : B.St)
    (obs : List Obs) : adv (phaseNext σ ℓ i k cs bp obs) = adv (phaseNext σ' ℓ i k cs bp obs) := by
  cases k <;> first | exact adv_hstate σ σ' ℓ i _ _ _ | rfl

/-! ## Hardware steps of the sequential processor -/

/-- With nothing in flight and the program terminated, the processor stops.

Proof: The state is final. -/
theorem hwStep_halt (p : Prog) (w : Nat) {σ : Arch} (hpc : σ.pc = none) (cs : C.St) (bp : B.St) :
    hwStep p w noGate (mkHw (B := B) σ [] cs bp) = none := by
  obtain ⟨m, a, pc⟩ := σ
  obtain rfl : pc = none := hpc
  rfl

/-- A fetch, computed.

Proof: By definition. -/
theorem fetch_raw (p : Prog) (w : Nat) (m : Mem) (a : Regs) (ℓ : Nat) (cs : C.St) (bp : B.St) :
    hwStep p (w + 1) noGate (mkHw (B := B) ⟨m, a, some ℓ⟩ [] cs bp) =
      some (fixHw (if C.access cs ℓ then
        (⟨⟨m, a, some ℓ⟩, fetchCmds B p bp ℓ, C.update cs ℓ, bp, Dir.fetch⟩ : Hw C B seqSched)
      else ⟨⟨m, a, some ℓ⟩, [], C.update cs ℓ, bp, Dir.fetch⟩)) := by
  first
    | rfl
    | (cases h : C.access cs ℓ <;>
        simp [hwStep, Hw.final, coreStep, fetchStep, mkHw, fixHw, apl, seqDir, shapes, h])

/-- With nothing in flight and the program running, the processor fetches at `ℓ`: on a hit it
appends the fetched commands, on a miss it only touches the cache.

Arguments:
* `p`: the program.
* `hw`: the buffer has room.
* `hpc`: the program counter.
* `cs`, `bp`: the cache and the predictor.

Proof: `fetch_raw`, then by cases on the cache access. -/
theorem hwStep_fetch (p : Prog) {w : Nat} (hw : 0 < w) {σ : Arch} {ℓ : Nat}
    (hpc : σ.pc = some ℓ) (cs : C.St) (bp : B.St) :
    hwStep p w noGate (mkHw σ [] cs bp) =
      some (if C.access cs ℓ then mkHw σ (fetchCmds B p bp ℓ) (C.update cs ℓ) bp
        else mkHw σ [] (C.update cs ℓ) bp) := by
  obtain ⟨w', rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
  obtain ⟨m, a, pc⟩ := σ
  obtain rfl : pc = some ℓ := hpc
  rw [fetch_raw]
  cases C.access cs ℓ <;> rfl

/-- Executing a fetched load, computed.

Proof: By definition. -/
theorem load_raw (p : Prog) (w : Nat) (σ : Arch) (ℓ : Nat) (x : Reg) (e : Expr) (cs : C.St)
    (bp : B.St) :
    hwStep p w noGate (hstate σ ℓ (some (.load x e)) .issued cs bp) =
      some (fixHw (if C.access cs (evalExpr σ.regs e) then
        (⟨σ, [⟨.value x (some (σ.mem (evalExpr σ.regs e))), none⟩, ⟨.setPc (some (ℓ + 1)), none⟩],
          C.update cs (evalExpr σ.regs e), bp, Dir.execute 1⟩ : Hw C B seqSched)
      else ⟨σ, [⟨.load x e, none⟩, ⟨.setPc (some (ℓ + 1)), none⟩],
          C.update cs (evalExpr σ.regs e), bp, Dir.execute 1⟩)) := by
  first
    | rfl
    | (cases h : C.access cs (evalExpr σ.regs e) <;>
        simp [hwStep, Hw.final, coreStep, executeStep, execEntry, hstate, phaseArch, phaseBuf,
          instCmd, mkHw, fixHw, evalPre, noGate, seqDir, shapes, Entry.shape, Cmd.shape,
          retirable, h])

/-- Executing a fetched load: on a hit it is resolved, on a miss it stays and the cache is
touched.

Proof: `load_raw`, then by cases on the cache access. -/
theorem step_issued_load (p : Prog) (w : Nat) (σ : Arch) (ℓ : Nat) (x : Reg) (e : Expr)
    (cs : C.St) (bp : B.St) :
    hwStep p w noGate (hstate σ ℓ (some (.load x e)) .issued cs bp) =
      some (hstate σ ℓ (some (.load x e))
        (if C.access cs (evalExpr σ.regs e) then .resolved else .issued)
        (C.update cs (evalExpr σ.regs e)) bp) := by
  rw [load_raw]
  cases C.access cs (evalExpr σ.regs e) <;> rfl

/-- Executing a fetched branch, up to the branch's own execution.

Proof: By definition. -/
theorem br_raw (p : Prog) (w : Nat) (σ : Arch) (ℓ : Nat) (x : Reg) (t tp : Loc) (cs : C.St)
    (bp : B.St) :
    hwStep p w noGate (hstate σ ℓ (some (.beqz x t)) (.br tp) cs bp) =
      some (fixHw (execEntry p noGate [] ⟨.setPc tp, some ℓ⟩ []
        (mkHw σ [⟨.setPc tp, some ℓ⟩] cs bp))) := by
  rfl

/-- Executing a branch with nothing before it: the entry becomes `pc ← t'@ε` with the correct
target `t'`, whatever the prediction, and the predictor learns `t'`.

Arguments:
* `p`: the program.
* `σ`: the architectural state.
* `hf`: the instruction at the branch's address.
* `tp`: the prediction.
* `b`, `cs`, `bp`: the rest of the state.

Proof: Unfold `execEntry` and rewrite the instruction with `hf`; nothing comes after the branch,
so commit and rollback agree. -/
theorem exec_branch (p : Prog) (σ : Arch) {ℓ : Nat} {x : Reg} {t : Loc}
    (hf : fetch p ℓ = some (.beqz x t)) (tp : Loc) (b : Buf) (cs : C.St) (bp : B.St) :
    execEntry p noGate [] ⟨.setPc tp, some ℓ⟩ [] (mkHw σ b cs bp) =
      ⟨σ, [⟨.setPc (brTarget ℓ t (σ.regs x)), none⟩], cs,
        B.update bp ℓ (brTarget ℓ t (σ.regs x)), seqDir (shapes b)⟩ := by
  first
    | (unfold execEntry
       simp only [hf]
       rfl)
    | (simp [execEntry, hf, mkHw, apl, keepIf]; done)
    | simp [execEntry, hf, mkHw, apl, keepIf, List.filter, evalPre]

/-- Executing a fetched branch completes its execution.

Arguments:
* `hf`: the instruction at `ℓ`.

Proof: `br_raw` and `exec_branch`. -/
theorem step_br (p : Prog) (w : Nat) (σ : Arch) {ℓ : Nat} {x : Reg} {t : Loc}
    (hf : fetch p ℓ = some (.beqz x t)) (tp : Loc) (cs : C.St) (bp : B.St) :
    hwStep p w noGate (hstate σ ℓ (some (.beqz x t)) (.br tp) cs bp) =
      some (hstate σ ℓ (some (.beqz x t)) .after cs (B.update bp ℓ (brTarget ℓ t (σ.regs x)))) := by
  rw [br_raw, exec_branch p σ hf] <;> rfl

/-- One step in a phase of an instruction goes to `phaseNext`, with what the contract step shows.

Arguments:
* `p`, `w`: the program and the buffer size.
* `cs`, `bp`: the cache and the predictor.
* `hf`: the instruction at `ℓ`.
* `hv`: `k` is a phase of `i`.

Proof: By cases on the phase and the instruction. Every case holds by definition, except loads
(`step_issued_load`, a cache hit or miss) and branches (`step_br`, which looks up the program). -/
theorem step_mid (p : Prog) (w : Nat) {σ : Arch} {ℓ : Nat} {i : Option Instr} {k : Phase}
    (cs : C.St) (bp : B.St) (hf : fetch p ℓ = i) (hv : Valid i k) :
    hwStep p w noGate (hstate σ ℓ i k cs bp) = some (phaseNext σ ℓ i k cs bp (ctObs σ ℓ i)) := by
  cases k with
  | bnd => exact False.elim hv
  | after => rfl
  | issued =>
    rcases i with _ | i
    · exact False.elim hv
    · cases i with
      | skip => rfl
      | spbarr => rfl
      | assign x e => rfl
      | load x e => exact step_issued_load p w σ ℓ x e cs bp
      | store x e => rfl
      | jmp e => exact False.elim hv
      | beqz x t => exact False.elim hv
  | resolved =>
    rcases i with _ | i
    · exact False.elim hv
    · cases i <;> first | exact False.elim hv | rfl
  | jmp =>
    rcases i with _ | i
    · exact False.elim hv
    · cases i <;> first | exact False.elim hv | rfl
  | br tp =>
    rcases i with _ | i
    · exact False.elim hv
    · cases i <;> first | exact False.elim hv | exact step_br p w σ hf tp cs bp

/-! ## Indistinguishability -/

/-- `≈` for the sequential processor: two states in the same phase of the same instruction, with
the same cache and predictor, from architectural states with the same contract trace. -/
inductive Pair (p : Prog) : Hw C B seqSched → Hw C B seqSched → Prop where
  /-- Between instructions. -/
  | bnd {σ σ' : Arch} {cs : C.St} {bp : B.St} {t : List Obs} :
      CtRun p σ t → CtRun p σ' t → σ.pc = σ'.pc → Pair p (mkHw σ [] cs bp) (mkHw σ' [] cs bp)
  /-- Within the instruction at `ℓ`. -/
  | mid {σ σ' : Arch} {ℓ : Nat} {k : Phase} {cs : C.St} {bp : B.St} {t : List Obs} :
      CtRun p σ t → CtRun p σ' t → σ.pc = some ℓ → σ'.pc = some ℓ → Valid (fetch p ℓ) k →
      Pair p (hstate σ ℓ (fetch p ℓ) k cs bp) (hstate σ' ℓ (fetch p ℓ) k cs bp)

/-- A final hardware step has no labelled step.

Proof: By definition of `hwL`. -/
theorem hwL_none {p : Prog} {w : Nat} {h : Hw C B seqSched} (e : hwStep p w noGate h = none) :
    hwL p w noGate h = none := by
  unfold hwL
  rw [e] <;> rfl

/-- A hardware step is labelled with what the adversary sees after it.

Proof: By definition of `hwL`. -/
theorem hwL_some {p : Prog} {w : Nat} {h h' : Hw C B seqSched}
    (e : hwStep p w noGate h = some h') : hwL p w noGate h = some ([adv h'], h') := by
  unfold hwL
  rw [e] <;> rfl

/-- Two steps to paired states that look the same.

Proof: Both labels are the adversary's view of the new states. -/
theorem pair_of_steps {p : Prog} {w : Nat} {h₁ h₂ h₁' h₂' : Hw C B seqSched}
    (e₁ : hwStep p w noGate h₁ = some h₁') (e₂ : hwStep p w noGate h₂ = some h₂')
    (ha : adv h₁' = adv h₂') (hp : Pair p h₁' h₂') :
    (hwL p w noGate h₁ = none ∧ hwL p w noGate h₂ = none) ∨
      ∃ ls h₁'' h₂'', hwL p w noGate h₁ = some (ls, h₁'') ∧
        hwL p w noGate h₂ = some (ls, h₂'') ∧ Pair p h₁'' h₂'' :=
  .inr ⟨[adv h₁'], h₁', h₂', hwL_some e₁, by rw [hwL_some e₂, ha], hp⟩

/-- The next states of paired states are paired.

Arguments:
* `r`, `r'`, `hpc`, `hpc'`: the contract runs and program counters before the instruction.
* `r₁`, `r₁'`, `hpc₁`: the same after it (from `split_common`).
* `hv`: `k` is a phase of the instruction.
* `obs`: what the contract step shows.

Proof: After `after`, the states are between instructions; otherwise they are in the next phase
(`valid_inner`). -/
theorem pair_next {p : Prog} {σ σ' : Arch} {ℓ : Nat} {k : Phase} {cs : C.St} {bp : B.St}
    {t t₁ : List Obs} (r : CtRun p σ t) (r' : CtRun p σ' t) (hpc : σ.pc = some ℓ)
    (hpc' : σ'.pc = some ℓ) (r₁ : CtRun p (archOut σ ℓ (fetch p ℓ)).2 t₁)
    (r₁' : CtRun p (archOut σ' ℓ (fetch p ℓ)).2 t₁)
    (hpc₁ : (archOut σ ℓ (fetch p ℓ)).2.pc = (archOut σ' ℓ (fetch p ℓ)).2.pc)
    (hv : Valid (fetch p ℓ) k) (obs : List Obs) :
    Pair p (phaseNext σ ℓ (fetch p ℓ) k cs bp obs) (phaseNext σ' ℓ (fetch p ℓ) k cs bp obs) := by
  cases k with
  | bnd => exact False.elim hv
  | after => exact Pair.bnd r₁ r₁' hpc₁
  | issued => exact Pair.mid r r' hpc hpc' (valid_inner cs bp obs hv)
  | resolved => exact Pair.mid r r' hpc hpc' (valid_inner cs bp obs hv)
  | jmp => exact Pair.mid r r' hpc hpc' (valid_inner cs bp obs hv)
  | br _ => exact Pair.mid r r' hpc hpc' (valid_inner cs bp obs hv)

/-- The indistinguishability lemma for `seq`: paired states are final together, or step to paired
states that look the same to the adversary.

Arguments:
* `p`: the program.
* `hw`: the buffer has room.
* `hp`: the states are paired.

Proof. Between instructions: if the program has terminated, both states are final; otherwise both
fetch at the same program counter with the same cache, so both hit or both miss (`hwStep_fetch`).
Within an instruction: the contract steps show the same thing (`split_common`), so `step_mid`
gives next states built from the same phase, cache and predictor. -/
theorem pair_step (p : Prog) {w : Nat} (hw : 0 < w) {h₁ h₂ : Hw C B seqSched}
    (hp : Pair p h₁ h₂) :
    (hwL p w noGate h₁ = none ∧ hwL p w noGate h₂ = none) ∨
      ∃ ls h₁' h₂', hwL p w noGate h₁ = some (ls, h₁') ∧
        hwL p w noGate h₂ = some (ls, h₂') ∧ Pair p h₁' h₂' := by
  cases hp with
  | @bnd σ σ' cs bp t r r' hpc =>
    cases hσ : σ.pc with
    | none =>
      have hσ' : σ'.pc = none := hpc.symm.trans hσ
      exact .inl ⟨hwL_none (hwStep_halt p w hσ cs bp), hwL_none (hwStep_halt p w hσ' cs bp)⟩
    | some ℓ =>
      have hσ' : σ'.pc = some ℓ := hpc.symm.trans hσ
      cases hacc : C.access cs ℓ with
      | true =>
        have e₁ : hwStep p w noGate (mkHw σ [] cs bp) =
            some (hstate σ ℓ (fetch p ℓ) (fetchPhase bp ℓ (fetch p ℓ)) (C.update cs ℓ) bp) := by
          rw [hwStep_fetch p hw hσ cs bp, hacc]
          exact congrArg some (fetch_hstate σ ℓ (fetch p ℓ) (C.update cs ℓ) bp)
        have e₂ : hwStep p w noGate (mkHw σ' [] cs bp) =
            some (hstate σ' ℓ (fetch p ℓ) (fetchPhase bp ℓ (fetch p ℓ)) (C.update cs ℓ) bp) := by
          rw [hwStep_fetch p hw hσ' cs bp, hacc]
          exact congrArg some (fetch_hstate σ' ℓ (fetch p ℓ) (C.update cs ℓ) bp)
        exact pair_of_steps e₁ e₂ (adv_hstate σ σ' ℓ _ _ _ _)
          (Pair.mid r r' hσ hσ' (valid_fetch bp ℓ (fetch p ℓ)))
      | false =>
        have e₁ : hwStep p w noGate (mkHw σ [] cs bp) = some (mkHw σ [] (C.update cs ℓ) bp) := by
          rw [hwStep_fetch p hw hσ cs bp, hacc] <;> rfl
        have e₂ : hwStep p w noGate (mkHw σ' [] cs bp) =
            some (mkHw σ' [] (C.update cs ℓ) bp) := by
          rw [hwStep_fetch p hw hσ' cs bp, hacc] <;> rfl
        exact pair_of_steps e₁ e₂ rfl (Pair.bnd r r' hpc)
  | @mid σ σ' ℓ k cs bp t r r' hpc hpc' hv =>
    obtain ⟨hobs, hpc₁, t₁, r₁, r₁'⟩ := split_common hpc hpc' r r'
    have e₁ := step_mid p w (σ := σ) cs bp (rfl : fetch p ℓ = fetch p ℓ) hv
    have e₂ := step_mid p w (σ := σ') cs bp (rfl : fetch p ℓ = fetch p ℓ) hv
    rw [← hobs] at e₂
    exact pair_of_steps e₁ e₂ (adv_next σ σ' ℓ _ k cs bp _)
      (pair_next r r' hpc hpc' r₁ r₁' hpc₁ hv _)

end Seq

/-! ## Theorem 2 -/

/-- **Theorem 2.** `{|·|}_seq ⊢ ⟦·⟧^seq_ct`, for every cache, every branch predictor and every
reorder buffer with room for an instruction.

Arguments:
* `C`, `B`: the cache and the predictor.
* `hw`: the buffer has room.

Proof: The initial hardware states of two memories with the same contract trace are paired
(`Pair.bnd`); `run_lockstep` with `pair_step` gives equal hardware traces, and the first
observations agree since the initial states only differ in memory. -/
theorem theorem2 (C : Cache) (B : Predictor) {w : Nat} (hw : 0 < w) :
    Satisfies (seqHw C B w) (contract .seq .ct) := by
  intro p m m' t h h' hc hc' hh hh'
  obtain ⟨T, rT, rfl⟩ := hh
  obtain ⟨T', rT', rfl⟩ := hh'
  have hp : Pair p (mkHw (Arch.init m) [] C.init B.init) (mkHw (Arch.init m') [] C.init B.init) :=
    Pair.bnd hc hc' rfl
  have hT : T = T' :=
    run_lockstep (step := hwL (C := C) (B := B) (S := seqSched) p w noGate) (Pair p)
      (fun _ _ hq => pair_step p hw hq) hp rT rT'
  subst hT
  rfl

/-- `{|·|}_seq ⊢ ⟦·⟧^seq_arch`.

Proof: Proposition 1 with `⟦·⟧^seq_ct ⊒ ⟦·⟧^seq_arch` (`satisfies_arch_of_ct`). -/
theorem theorem2_arch (C : Cache) (B : Predictor) {w : Nat} (hw : 0 < w) :
    Satisfies (seqHw C B w) (contract .seq .arch) :=
  satisfies_arch_of_ct .seq (theorem2 C B hw)

end MuAsm.OoO

end FromSeqProof

/-! ## Part `Countermeasures` -/

section FromCountermeasures

/-
VI of the paper: countermeasures on the processor of the `OoO` section, and the contracts they satisfy.

* `seq` (VI-A): the sequential scheduler. Theorem 2 is proved in the `SeqProof` section.
* `loadDelay` (VI-B): a load waits until every earlier branch is resolved (`delayGate`).
* `tt` (VI-C): speculative taint tracking in the style of STT. Buffer entries carry labels (sets of
  buffer indexes). Before a step that fetches or executes a transmit instruction, labelled
  assignments are masked to `x ← ⊥` (`unlbl`, Figure 7); after the step, what masking hid is put
  back (`restore`) and the labels are updated (`relabel`).

Results.
* Counterexamples, computed: `loadDelay_not_seq_ct` (Example 2) and `tt_not_seq_ct` (Example 3).
  With `base_not_seq_ct` (Example 1, the `OoO` section) and `base_not_seq_arch` they are the negative
  edges of Figure 8.
* Theorems 1 and 3–6 of the paper are stated as propositions (`Theorem1`, `Theorem3` …
  `Theorem6`) and not proved here: their proofs need the speculative correspondence of Appendix A.
  The `consistent_*` facts test them on the examples: where a countermeasure leaks, the contract it
  is claimed to satisfy also tells the two memories apart; where the contract cannot, the
  countermeasure does not leak.

The scheduler of the counterexamples is a script followed by the sequential scheduler; the paper's
results hold for every scheduler, so one script is enough to refute a claim.

Lean 4 core only.
-/

namespace MuAsm.OoO

/-! ## loadDelay -/

/-- loadDelay (rule STEP-EAGER-DELAY): a load may execute only if every earlier `pc` entry is
resolved, `∀ pc ← ℓ@T ∈ buf[0..i−1]. T = ε`. -/
def delayGate (pre : Buf) : Bool := pre.all fun e => e.tag.isNone

/-- `{|·|}_loadDelay`.

Arguments:
* `C`, `B`, `S`: the components.
* `w`: the size of the reorder buffer. -/
abbrev loadDelayHw (C : Cache) (B : Predictor) (S : Scheduler) (w : Nat) :
    Prog → Mem → List (AObs C B S) → Prop :=
  hwSem C B S w delayGate

/-! ## tt: speculative taint tracking -/

/-- A label: the indexes (from `1`) of the buffer entries a command may depend on. -/
abbrev Label := List Nat

/-- Transmit instructions: loads, stores and assignments to the program counter. -/
def isTransmit (e : Entry) : Bool :=
  match e.cmd with
  | .load _ _ | .store _ _ | .storeR _ _ | .jump _ | .setPc _ => true
  | _ => false

/-- `mask` on one entry (Figure 7): a labelled assignment becomes `x ← ⊥`. -/
def maskEntry (e : Entry) (L : Label) : Entry :=
  if L.isEmpty then e
  else
    match e.cmd with
    | .assign x _ | .value x _ => ⟨.value x none, e.tag⟩
    | _ => e

/-- `mask(buf)`, with one label per entry. -/
def mask : Buf → List Label → Buf
  | [], _ => []
  | e :: b, [] => e :: mask b []
  | e :: b, L :: ls => maskEntry e L :: mask b ls

/-- `unlbl(buf, d)` (Figure 7): masked for `fetch` and for executing a transmit instruction,
unchanged otherwise. -/
def unlbl (b : Buf) (ls : List Label) : Dir → Buf
  | .fetch => mask b ls
  | .retire => b
  | .execute i =>
    match b.drop (i - 1) with
    | e :: _ => if isTransmit e then mask b ls else b
    | [] => b

/-- Undo masking after a step: an entry that the step left as it was gets its original command
back; changed and new entries stay.

Arguments: the original buffer, the masked one, and the buffer after the step. -/
def restore : Buf → Buf → Buf → Buf
  | o :: os, m :: ms, n :: ns => (if n = m then o else n) :: restore os ms ns
  | _, _, ns => ns

/-- The register an entry writes. -/
def writes (e : Entry) : Option Reg :=
  match e.cmd with
  | .assign x _ | .value x _ | .load x _ => some x
  | _ => none

/-- The registers an expression reads. -/
def exprRegs : Expr → List Reg
  | .const _ => []
  | .reg x => [x]
  | .un _ e => exprRegs e
  | .bin _ e₁ e₂ => exprRegs e₁ ++ exprRegs e₂
  | .ite c e₁ e₂ => exprRegs c ++ exprRegs e₁ ++ exprRegs e₂

/-- The label of register `x` after the buffer: that of the youngest entry that writes `x`, or `∅`
if none does. -/
def regLabel (b : Buf) (ls : List Label) (x : Reg) : Label :=
  (b.zip ls).foldl (fun acc q => if writes q.1 = some x then q.2 else acc) []

/-- The indexes, counted from `j`, of the predicted (unresolved) branches in the buffer. -/
def branchIdx : Buf → Nat → List Nat
  | [], _ => []
  | e :: b, j => (if e.tag.isSome then [j] else []) ++ branchIdx b (j + 1)

/-- The label of a newly fetched command (VI-C3): a load gets the indexes of the unresolved
branches, an assignment the labels of the registers it reads, anything else `∅`. -/
def newLabel (b : Buf) (ls : List Label) (e : Entry) : Label :=
  match e.cmd with
  | .load _ _ => branchIdx b 1
  | .assign _ ex => (exprRegs ex).foldr (fun x acc => regLabel b ls x ++ acc) []
  | _ => []

/-- Retirement moves indexes down by one; indexes that reach `0` are dropped. -/
def shiftLabel (L : Label) : Label := (L.map (· - 1)).filter (· ≠ 0)

/-- `lbl(buf', buf, d)` for STT (VI-C3):
* `fetch`: new commands get `newLabel`;
* `retire`: the retired command's label goes and indexes shift;
* `execute i`: labels of squashed commands go, and resolving the branch at index `i` removes `i`
  from every label.

Arguments:
* `old`, `ls`: the buffer and labels before the step.
* `d`: the directive.
* `new`: the buffer after the step. -/
def relabel (old : Buf) (ls : List Label) (d : Dir) (new : Buf) : List Label :=
  match d with
  | .fetch => ls ++ (new.drop old.length).map (newLabel old ls)
  | .retire => if new.length < old.length then (ls.drop 1).map shiftLabel else ls
  | .execute i =>
    let ls' := ls.take new.length
    match old.drop (i - 1), new.drop (i - 1) with
    | ⟨.setPc _, some _⟩ :: _, ⟨.setPc _, none⟩ :: _ => ls'.map fun L => L.filter (· ≠ i)
    | _, _ => ls'

/-- Hardware states of `tt`: a hardware state and one label per buffer entry. -/
structure HwT (C : Cache) (B : Predictor) (S : Scheduler) where
  hw : Hw C B S
  lbl : List Label

section TT

variable {C : Cache} {B : Predictor} {S : Scheduler}

/-- Rule STEP of `tt`: `buf_ul = unlbl(buf, d)`, one pipeline step on `buf_ul`, then
`buf' = lbl(buf'_ul, buf, d)` and `sc' = update(sc, buf'↓)`.

Arguments:
* `p`: the program.
* `w`: the size of the reorder buffer.
* `h`: the state. -/
def ttStep (p : Prog) (w : Nat) (h : HwT C B S) : Option (HwT C B S) :=
  if h.hw.final then none
  else
    let d := S.next h.hw.sc
    let bul := unlbl h.hw.buf h.lbl d
    let h' := coreStep p w noGate d { h.hw with buf := bul }
    let buf' := restore h.hw.buf bul h'.buf
    some ⟨{ h' with buf := buf', sc := S.update h.hw.sc (shapes buf') },
      relabel h.hw.buf h.lbl d buf'⟩

/-- `tt` steps, labelled with what the adversary sees after them (labels are not observed). -/
def ttL (p : Prog) (w : Nat) (h : HwT C B S) : Option (List (AObs C B S) × HwT C B S) :=
  (ttStep p w h).map fun h' => ([adv h'.hw], h')

end TT

/-- The initial `tt` state: nothing in flight, no labels. -/
def ttInit (C : Cache) (B : Predictor) (S : Scheduler) (m : Mem) : HwT C B S :=
  ⟨initHw C B S m, []⟩

/-- `{|·|}_tt`.

Arguments:
* `C`, `B`, `S`: the components.
* `w`: the size of the reorder buffer. -/
def ttSem (C : Cache) (B : Predictor) (S : Scheduler) (w : Nat) :
    Prog → Mem → List (AObs C B S) → Prop :=
  fun p m h => ∃ t, Run (ttL p w) (ttInit C B S m) t ∧ h = adv (initHw C B S m) :: t

/-- A computed counterexample to `{|·|}_tt ⊢ ⟦·⟧`.

Arguments:
* `n`: the step bound.
* `hc`, `hc'`: the common contract trace.
* `h`: the computed facts about the `tt` runs.

Proof: Satisfaction would make the hardware traces equal. -/
theorem tt_not_satisfies_by {C : Cache} {B : Predictor} {S : Scheduler} {w : Nat} {c : Contract}
    {p : Prog} {m m' : Mem} {t : List Obs} (n : Nat) (hc : c p m t) (hc' : c p m' t)
    (h : (runN (ttL p w) n (ttInit C B S m)).isSome = true ∧
      (runN (ttL p w) n (ttInit C B S m')).isSome = true ∧
      runN (ttL p w) n (ttInit C B S m) ≠ runN (ttL p w) n (ttInit C B S m')) :
    ¬ Satisfies (ttSem C B S w) c := by
  intro hsat
  obtain ⟨h₁, h₂, h₃⟩ := h
  obtain ⟨t₁, e₁⟩ := Option.isSome_iff_exists.mp h₁
  obtain ⟨t₂, e₂⟩ := Option.isSome_iff_exists.mp h₂
  have e := hsat p m m' t _ _ hc hc' ⟨t₁, runN_sound e₁, rfl⟩ ⟨t₂, runN_sound e₂, rfl⟩
  apply h₃
  rw [e₁, e₂, (List.cons.inj e).2]

/-! ## Theorems 1 and 3–6, stated

The speculative window of the contracts is the size of the reorder buffer. -/

/-- Theorem 1: `{|·|} ⊢ ⟦·⟧^spec_ct`, for every cache, predictor and scheduler. -/
def Theorem1 : Prop :=
  ∀ (C : Cache) (B : Predictor) (S : Scheduler) (w : Nat),
    Satisfies (baseHw C B S w) (contract (.spec w) .ct)

/-- Theorem 3: `{|·|}_loadDelay ⊢ ⟦·⟧^{seq-spec}_{ct-pc}`. -/
def Theorem3 : Prop :=
  ∀ (C : Cache) (B : Predictor) (S : Scheduler) (w : Nat), Satisfies (loadDelayHw C B S w) (ctpc w)

/-- Theorem 4: `{|·|}_loadDelay ⊢ ⟦·⟧^seq_arch`. -/
def Theorem4 : Prop :=
  ∀ (C : Cache) (B : Predictor) (S : Scheduler) (w : Nat),
    Satisfies (loadDelayHw C B S w) (contract .seq .arch)

/-- Theorem 5: `{|·|}_tt ⊢ ⟦·⟧^spec_ct`. -/
def Theorem5 : Prop :=
  ∀ (C : Cache) (B : Predictor) (S : Scheduler) (w : Nat),
    Satisfies (ttSem C B S w) (contract (.spec w) .ct)

/-- Theorem 6: `{|·|}_tt ⊢ ⟦·⟧^seq_arch`. -/
def Theorem6 : Prop :=
  ∀ (C : Cache) (B : Predictor) (S : Scheduler) (w : Nat),
    Satisfies (ttSem C B S w) (contract .seq .arch)

/-! ## Runners for the examples

A cache that always hits and logs the accessed addresses (instruction and data), the fall-through
predictor, a reorder buffer of `16` entries, and a scripted scheduler. -/

/-- The buffer size of the examples. -/
def bufSize : Nat := 16

/-- The step bound of the examples (every run below ends within it). -/
def hwFuel : Nat := 30

/-- The adversary's trace of `{|p|}_loadDelay`, if the run ends within `hwFuel` steps. -/
def runLD (p : Prog) (script : List Dir) (m : Mem) :
    Option (List (AObs logCache fallthrough (scriptSched script))) :=
  runN (hwL (C := logCache) (B := fallthrough) (S := scriptSched script) p bufSize delayGate)
    hwFuel (initHw logCache fallthrough (scriptSched script) m)

/-- The adversary's trace of `{|p|}_tt`, if the run ends within `hwFuel` steps. -/
def runTT (p : Prog) (script : List Dir) (m : Mem) :
    Option (List (AObs logCache fallthrough (scriptSched script))) :=
  runN (ttL (C := logCache) (B := fallthrough) (S := scriptSched script) p bufSize)
    hwFuel (ttInit logCache fallthrough (scriptSched script) m)

/-- The adversary's trace of the baseline `{|p|}`, if the run ends within `hwFuel` steps. -/
def runBase (p : Prog) (script : List Dir) (m : Mem) :
    Option (List (AObs logCache fallthrough (scriptSched script))) :=
  runN (hwL (C := logCache) (B := fallthrough) (S := scriptSched script) p bufSize noGate)
    hwFuel (initHw logCache fallthrough (scriptSched script) m)

/-! ## Example 1 on the baseline: `⟦·⟧^seq_arch` fails too -/

/-- The baseline processor does not satisfy `⟦·⟧^seq_arch`: Example 1 never reads `A[10]`
architecturally.

Proof: `Example1HW.differ`, with the common `⟦·⟧^seq_arch` trace of `Example1.seq_arch_same`. -/
theorem base_not_seq_arch :
    ¬ Satisfies (baseHw logCache fallthrough (scriptSched Example1HW.script) 16)
      (contract .seq .arch) :=
  not_satisfies_by 100 Example1.seq_arch_same.1 Example1.seq_arch_same.2 Example1HW.differ

/-! ## Example 2: loadDelay leaks through nested branches

```
0  load x, 210            // x = A[10]
1  load t, 220            // t = A[20]
2  y ← lnot (t | 1)       // y = 0
3  beqz y, 6              // always taken; predicted to fall through
4  beqz x, 6              // reached only speculatively
5  skip
```

The memories differ at `A[10]`. Under `⟦·⟧^seq_ct` both runs show `load 210 · load 220 · pc 6`.
The processor fetches through both branches (predicting fall-through), loads `x` (no branch before
it), and resolves the inner branch while the outer one is unresolved: with `x = 0` it rolls back
and squashes the `skip`, with `x = 1` it keeps it, and the buffer shows the difference. -/

namespace Example2

def regX : Reg := 0
def regT : Reg := 1
def regY : Reg := 2

def prog : Prog :=
  [ .load regX (.const 210),
    .load regT (.const 220),
    .assign regY (.un .lnot (.bin .or (.reg regT) (.const 1))),
    .beqz regY (some 6),
    .beqz regX (some 6),
    .skip ]

/-- `A[10] = 0`. -/
def mem₀ : Mem := fun _ => 0

/-- `A[10] = 1`. -/
def mem₁ : Mem := fun n => if n = 210 then 1 else 0

/-- Both memories have the same `⟦·⟧^seq_ct` trace.

Proof: By computation. -/
theorem seq_ct_same :
    contract .seq .ct prog mem₀ [.load 210, .load 220, .pc (some 6)] ∧
    contract .seq .ct prog mem₁ [.load 210, .load 220, .pc (some 6)] :=
  ⟨runN_sound (n := 20) (by decide), runN_sound (n := 20) (by decide)⟩

/-- Fetch the six instructions (ten entries), execute `load x`, then the inner branch (entry 8). -/
def script : List Dir :=
  [.fetch, .fetch, .fetch, .fetch, .fetch, .fetch, .execute 1, .execute 8]

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 4000000 in
/-- Both `loadDelay` runs end, with different traces.

Proof: By computation. -/
theorem differ :
    (runLD prog script mem₀).isSome = true ∧ (runLD prog script mem₁).isSome = true ∧
      runLD prog script mem₀ ≠ runLD prog script mem₁ := by
  decide

/-- **Example 2.** `{|·|}_loadDelay ⊬ ⟦·⟧^seq_ct`.

Proof: `differ`, with the common trace of `seq_ct_same`. -/
theorem loadDelay_not_seq_ct :
    ¬ Satisfies (loadDelayHw logCache fallthrough (scriptSched script) bufSize)
      (contract .seq .ct) :=
  not_satisfies_by hwFuel seq_ct_same.1 seq_ct_same.2 differ

/-- Consistency with Theorems 3 and 4: the contracts that loadDelay is claimed to satisfy tell the
memories apart (`⟦·⟧^{seq-spec}_{ct-pc}` through the speculative program counter at the inner
branch, `⟦·⟧^seq_arch` through the loaded value).

Proof: By computation. -/
theorem consistent :
    (runCtpc bufSize prog mem₀ 40).isSome = true ∧ (runCtpc bufSize prog mem₁ 40).isSome = true ∧
      runCtpc bufSize prog mem₀ 40 ≠ runCtpc bufSize prog mem₁ 40 ∧
    runC .seq .arch prog mem₀ 20 ≠ runC .seq .arch prog mem₁ 20 := by
  decide

end Example2

/-! ## Example 3: tt leaks non-transiently loaded data

```
0  load y, 100            // y = 10
1  load z, 200 + y        // z = A[y], before the bounds check
2  x ← y < 4
3  beqz x, ⊥              // bounds check; predicted to fall through
4  z ← z * 64
5  load w, 300 + z        // B[A[y] * 64], only speculatively
```

The memories are those of Example 1 and differ at `A[10]`. Under `⟦·⟧^seq_ct` both runs show
`load 100 · load 210 · pc ⊥`. `z` comes from a load with an empty label (no branch before it), so
`z ← z * 64` has an empty label too, and `tt` lets the speculative load of `B + z` run: the cache
logs `300` or `364`. -/

namespace Example3

open Example1 (regX regY regZ regW)

def prog : Prog :=
  [ .load regY (.const 100),
    .load regZ (.bin .add (.const 200) (.reg regY)),
    .assign regX (.bin .lt (.reg regY) (.const 4)),
    .beqz regX none,
    .assign regZ (.bin .mul (.reg regZ) (.const 64)),
    .load regW (.bin .add (.const 300) (.reg regZ)) ]

/-- Both memories have the same `⟦·⟧^seq_ct` trace.

Proof: By computation. -/
theorem seq_ct_same :
    contract .seq .ct prog Example1.mem₀ [.load 100, .load 210, .pc none] ∧
    contract .seq .ct prog Example1.mem₁ [.load 100, .load 210, .pc none] :=
  ⟨runN_sound (n := 20) (by decide), runN_sound (n := 20) (by decide)⟩

/-- Fetch the six instructions (eleven entries), execute both loads, the bounds check, the
multiplication and the load from `B` (entry 10), then the branch (entry 7). -/
def script : List Dir :=
  [.fetch, .fetch, .fetch, .fetch, .fetch, .fetch,
    .execute 1, .execute 3, .execute 5, .execute 8, .execute 10, .execute 7]

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 4000000 in
/-- Both `tt` runs end, with different traces.

Proof: By computation. -/
theorem differ :
    (runTT prog script Example1.mem₀).isSome = true ∧
      (runTT prog script Example1.mem₁).isSome = true ∧
      runTT prog script Example1.mem₀ ≠ runTT prog script Example1.mem₁ := by
  decide

/-- **Example 3.** `{|·|}_tt ⊬ ⟦·⟧^seq_ct`.

Proof: `differ`, with the common trace of `seq_ct_same`. -/
theorem tt_not_seq_ct :
    ¬ Satisfies (ttSem logCache fallthrough (scriptSched script) bufSize) (contract .seq .ct) :=
  tt_not_satisfies_by hwFuel seq_ct_same.1 seq_ct_same.2 differ

/-- Consistency with Theorems 5 and 6: `⟦·⟧^spec_ct` and `⟦·⟧^seq_arch` tell the memories apart.

Proof: By computation. -/
theorem consistent :
    runC (.spec bufSize) .ct prog Example1.mem₀ 40 ≠ runC (.spec bufSize) .ct prog Example1.mem₁ 40 ∧
    runC .seq .arch prog Example1.mem₀ 20 ≠ runC .seq .arch prog Example1.mem₁ 20 := by
  decide

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 4000000 in
/-- loadDelay does not leak on Example 3: the load from `B` waits for the bounds check.

Proof: By computation. -/
theorem loadDelay_same :
    (runLD prog script Example1.mem₀).isSome = true ∧
      runLD prog script Example1.mem₀ = runLD prog script Example1.mem₁ := by
  decide

end Example3

/-! ## Example 1 under the countermeasures

Both countermeasures stop Spectre v1, with the schedule that makes the baseline leak:
`loadDelay` delays the load of `A[y]`, and under `tt` the value of `A[y]` is labelled with the
unresolved branch, so the load from `B` sees `z = ⊥` and waits. -/

section Example1Countermeasures

open Example1HW (script)

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 0

/-- Under `loadDelay`, the run of Example 1 with the schedule of `Example1HW` ends.

Proof: By computation. -/
theorem consistent_example1_ld_ends :
    (runLD Example1.prog script Example1.mem₀).isSome = true := by
  decide

/-- Under `loadDelay`, the two memories of Example 1 give the same trace.

Proof: By computation. -/
theorem consistent_example1_ld_same :
    runLD Example1.prog script Example1.mem₀ = runLD Example1.prog script Example1.mem₁ := by
  decide

/-- Under `tt`, the run of Example 1 with the schedule of `Example1HW` ends.

Proof: By computation. -/
theorem consistent_example1_tt_ends :
    (runTT Example1.prog script Example1.mem₀).isSome = true := by
  decide

/-- Under `tt`, the two memories of Example 1 give the same trace.

Proof: By computation. -/
theorem consistent_example1_tt_same :
    runTT Example1.prog script Example1.mem₀ = runTT Example1.prog script Example1.mem₁ := by
  decide

/-- On the baseline processor, the two memories of Example 1 give different traces.

Proof: By computation. -/
theorem consistent_example1_base_differ :
    runBase Example1.prog script Example1.mem₀ ≠ runBase Example1.prog script Example1.mem₁ := by
  decide

end Example1Countermeasures

/-- With the schedule of `Example1HW`, neither countermeasure leaks on Example 1, while the
baseline does.

Proof: The five computations above. -/
theorem consistent_example1 :
    (runLD Example1.prog Example1HW.script Example1.mem₀).isSome = true ∧
      runLD Example1.prog Example1HW.script Example1.mem₀ =
        runLD Example1.prog Example1HW.script Example1.mem₁ ∧
    (runTT Example1.prog Example1HW.script Example1.mem₀).isSome = true ∧
      runTT Example1.prog Example1HW.script Example1.mem₀ =
        runTT Example1.prog Example1HW.script Example1.mem₁ ∧
    runBase Example1.prog Example1HW.script Example1.mem₀ ≠
      runBase Example1.prog Example1HW.script Example1.mem₁ :=
  ⟨consistent_example1_ld_ends, consistent_example1_ld_same, consistent_example1_tt_ends,
    consistent_example1_tt_same, consistent_example1_base_differ⟩

end MuAsm.OoO

end FromCountermeasures

/-! ## Part `ProgrammingN` -/

section FromProgrammingN

/-
n-level memory policies for µASM programs.

Every address has a level in `L`; the observer at level `o` may know the addresses whose level is
`≤ o`. The level belongs to the policy: what the observer sees of a run is the contract's observer
(`ReachingStar.Security.Observer`, as `ct` and `arch`). The program-level properties of the Programming part
hold for an n-level policy when they hold at every level. `PolicyN.view` is the two-level policy
seen at one level, and `lowEqN_iff` relates the two.
-/

namespace MuAsm

open HSContract (NI RelNI)

/-- An n-level memory policy: every address has a level in `L`.

Arguments:
* `L`: the levels. -/
abbrev PolicyN (L : Type) := Nat → L

section NLevel

variable {L : Type} [Preorder L] [DecidableLE L]

/-- `m ≃_{π,o} m'`: the memories agree on every address whose level `o` sees.

Arguments:
* `π`: the policy.
* `o`: the level of the observer.
* `m`, `m'`: the memories. -/
def lowEqN (π : PolicyN L) (o : L) (m m' : Mem) : Prop :=
  ∀ n, π n ≤ o → m n = m' n

/-- The policy as `o` sees it: the addresses it sees are `L`, the others `H`.

Arguments:
* `π`: the policy.
* `o`: the level of the observer. -/
def PolicyN.view (π : PolicyN L) (o : L) : Policy :=
  fun n => if π n ≤ o then .L else .H

/-- `lowEqN` is `lowEq` for the policy `o` sees.

Proof: By cases on `π n ≤ o` for every address. -/
theorem lowEqN_iff (π : PolicyN L) (o : L) (m m' : Mem) :
    lowEqN π o m m' ↔ lowEq (PolicyN.view π o) m m' := by
  unfold lowEqN lowEq PolicyN.view
  constructor
  · intro h n hn
    by_cases hl : π n ≤ o
    · exact h n hl
    · simp [hl] at hn
  · intro h n hn
    exact h n (by simp [hn])

/-- `lowEqN π o` is `lowEq` of the view, as relations.

Proof: `lowEqN_iff`. -/
theorem lowEqN_eq (π : PolicyN L) (o : L) : lowEqN π o = lowEq (PolicyN.view π o) := by
  funext m m'
  exact propext (lowEqN_iff π o m m')

/-- Vanilla sandboxing at every level: for no level `o` does `p` read, architecturally, an address of
level `≰ o` in a way the `arch` observer can tell.

Arguments:
* `π`: the policy.
* `p`: the program. -/
def vanillaSandboxedN (π : PolicyN L) (p : Prog) : Prop :=
  ∀ o, NI (lowEqN π o) (contract .seq .arch) p

/-- General sandboxing with respect to a contract, at every level.

Arguments:
* `π`: the policy.
* `c`: the contract.
* `p`: the program. -/
def generallySandboxedN (π : PolicyN L) (c : Contract) (p : Prog) : Prop :=
  vanillaSandboxedN π p ∧ ∀ o, NI (lowEqN π o) c p

/-- Vanilla constant time at every level: `p ⊢ NI(≃_{π,o}, ⟦·⟧^seq_ct)`.

Arguments:
* `π`: the policy.
* `p`: the program. -/
def vanillaCTN (π : PolicyN L) (p : Prog) : Prop :=
  ∀ o, NI (lowEqN π o) (contract .seq .ct) p

/-- General constant time with respect to a contract, at every level.

Arguments:
* `π`: the policy.
* `c`: the contract.
* `p`: the program. -/
def generallyCTN (π : PolicyN L) (c : Contract) (p : Prog) : Prop :=
  ∀ o, NI (lowEqN π o) c p

/-- Speculative non-interference (Definition 5) at every level.

Arguments:
* `π`: the policy.
* `c`: the contract.
* `p`: the program. -/
def SNIN (π : PolicyN L) (c : Contract) (p : Prog) : Prop :=
  ∀ o, RelNI (lowEqN π o) (contract .seq .ct) c p

/-- n-level vanilla sandboxing is vanilla sandboxing at every level.

Proof: `lowEqN_eq`. -/
theorem vanillaSandboxedN_iff (π : PolicyN L) (p : Prog) :
    vanillaSandboxedN π p ↔ ∀ o, vanillaSandboxed (PolicyN.view π o) p := by
  simp only [vanillaSandboxedN, vanillaSandboxed, lowEqN_eq]

/-- n-level vanilla constant time is vanilla constant time at every level.

Proof: `lowEqN_eq`. -/
theorem vanillaCTN_iff (π : PolicyN L) (p : Prog) :
    vanillaCTN π p ↔ ∀ o, vanillaCT (PolicyN.view π o) p := by
  simp only [vanillaCTN, vanillaCT, lowEqN_eq]

/-- n-level SNI is SNI at every level.

Proof: `lowEqN_eq`. -/
theorem SNIN_iff (π : PolicyN L) (c : Contract) (p : Prog) :
    SNIN π c p ↔ ∀ o, SNI (PolicyN.view π o) c p := by
  simp only [SNIN, SNI, lowEqN_eq]

end NLevel

end MuAsm

end FromProgrammingN
