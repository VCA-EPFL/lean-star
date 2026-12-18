/-
µASM: the ISA language of Guarnieri, Köpf, Reineke and Vila, "Hardware-Software Contracts for
Secure Speculation" (IEEE S&P 2021, arXiv 2006.03841): syntax (§II-A), architectural semantics
(§II-B), and the four contracts ⟦·⟧^seq_ct, ⟦·⟧^seq_arch, ⟦·⟧^spec_ct, ⟦·⟧^spec_arch (§III-B,
Figures 2 and 3), with Definitions 1 and 2 and Proposition 1.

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

/-- Everything one architectural step can reveal. Observer modes choose what is visible. -/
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

/-- Observer modes. -/
inductive Observer where
  /-- Program counter and addresses of loads and stores. -/
  | ct
  /-- `ct`, plus the values read by loads. -/
  | arch
  deriving DecidableEq, Repr

/-- What an observer mode sees of a leak. -/
def Observer.view : Observer → Leak → Obs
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
theorem view_ct_eq : Observer.view .ct = Obs.erase ∘ Observer.view .arch := by
  funext l
  cases l <;> rfl

/-! ## Deterministic labelled systems and their runs -/

/-- A deterministic labelled step: `none` if the configuration is final, otherwise the labels of
the step (zero or more) and the next configuration. -/
abbrev LStep (S L : Type) := S → Option (List L × S)

/-- `Run step s t`: the run from `s` terminates, and its trace is `t`. -/
inductive Run {S L : Type} (step : LStep S L) : S → List L → Prop where
  | halt {s : S} : step s = none → Run step s []
  | next {s s' : S} {ls t : List L} :
      step s = some (ls, s') → Run step s' t → Run step s (ls ++ t)

/-- A configuration has at most one trace.

Proof: By induction on the first run; the step function is deterministic. -/
theorem Run.det {S L : Type} {step : LStep S L} {s : S} {t₁ t₂ : List L}
    (h₁ : Run step s t₁) (h₂ : Run step s t₂) : t₁ = t₂ := by
  induction h₁ generalizing t₂ with
  | halt hs =>
    cases h₂ with
    | halt _ => rfl
    | next hs' _ =>
      rw [hs] at hs'
      cases hs'
  | next hs _ ih =>
    cases h₂ with
    | halt hs' =>
      rw [hs] at hs'
      cases hs'
    | next hs' r' =>
      rw [hs] at hs'
      cases hs'
      rw [ih r']

/-- If `step₂` is `step₁` with every label passed through `f`, then so are its runs.

Proof: By induction on the run. -/
theorem Run.map {S L₁ L₂ : Type} {step₁ : LStep S L₁} {step₂ : LStep S L₂} (f : L₁ → L₂)
    (hstep : ∀ s, step₂ s = (step₁ s).map (fun r => (r.1.map f, r.2)))
    {s : S} {t : List L₁} (h : Run step₁ s t) : Run step₂ s (t.map f) := by
  induction h with
  | halt hs => exact .halt (by simp [hstep, hs])
  | next hs _ ih =>
    rw [List.map_append]
    exact .next (by simp [hstep, hs]) ih

/-- Runs `step` for at most `n` steps: `some t` if the run ends within them, with trace `t`. -/
def runN {S L : Type} (step : LStep S L) : Nat → S → Option (List L)
  | 0, _ => none
  | n + 1, s =>
    match step s with
    | none => some []
    | some (ls, s') => (runN step n s').map (ls ++ ·)

/-- `runN` is sound: a trace it returns is the trace of the run.

Proof: By induction on the step bound. -/
theorem runN_sound {S L : Type} {step : LStep S L} :
    ∀ {n : Nat} {s : S} {t : List L}, runN step n s = some t → Run step s t
  | 0, _, _, h => by simp [runN] at h
  | n + 1, s, t, h => by
    simp only [runN] at h
    split at h
    · rename_i hs
      simp at h
      subst h
      exact .halt hs
    · rename_i ls s' hs
      cases hr : runN step n s' with
      | none =>
        rw [hr] at h
        simp at h
      | some t' =>
        rw [hr] at h
        simp at h
        subst h
        exact .next hs (runN_sound hr)

/-- A step on leaks, seen through an observer mode. -/
def observe {S : Type} (o : Observer) (step : LStep S Leak) (s : S) : Option (List Obs × S) :=
  (step s).map (fun r => (r.1.map o.view, r.2))

/-- The `ct` view of a step is its `arch` view with loaded values erased.

Proof: By cases on the step, then `view_ct_eq`. -/
theorem observe_ct {S : Type} (step : LStep S Leak) (s : S) :
    observe .ct step s = (observe .arch step s).map (fun r => (r.1.map Obs.erase, r.2)) := by
  unfold observe
  cases step s with
  | none => rfl
  | some r =>
    show some (r.1.map (Observer.view .ct), r.2) =
      some ((r.1.map (Observer.view .arch)).map Obs.erase, r.2)
    rw [List.map_map, view_ct_eq]

/-! ## Architectural semantics `σ → σ'` (§II-B) -/

/-- One architectural step, with what it leaks; `none` once the program has terminated. With the
leaks seen through an observer mode, this is the sequential contract step (Figure 2). -/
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

/-! ## Contracts (§III) -/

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
def contract : Mode → Observer → Contract
  | .seq,    o => fun p m t => Run (observe o (archStep p)) (Arch.init m) t
  | .spec w, o => fun p m t => Run (observe o (specStep w p)) [(Arch.init m, none)] t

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

Proof: `Run.det`. -/
theorem contract_det {md : Mode} {o : Observer} {p : Prog} {m : Mem} {t₁ t₂ : List Obs}
    (h₁ : contract md o p m t₁) (h₂ : contract md o p m t₂) : t₁ = t₂ := by
  cases md <;> exact Run.det h₁ h₂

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

Proof: `Run.map` with `observe_ct`. -/
theorem ct_of_arch (md : Mode) {p : Prog} {m : Mem} {t : List Obs}
    (h : contract md .arch p m t) : contract md .ct p m (t.map Obs.erase) := by
  cases md with
  | seq => exact Run.map Obs.erase (observe_ct (archStep p)) h
  | spec w => exact Run.map Obs.erase (observe_ct (specStep w p)) h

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
