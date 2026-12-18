/-
Steps 3 and 4 in the framework of hardware-software contracts.

The multiplier of `Multiplier.lean` becomes an instance of the framework of `ContractFramework.lean`:
* Programs are the sequences of calls that software makes (`MProg`); inputs are the operands of the
  successive `put`s (`MIn`).
* Hardware (`implT`): the implementation, run by the program from the idle state. A call whose
  guard holds completes; otherwise a rule fires, taking one clock cycle (`mulStepFast` if `a = 0`,
  `mulStep` otherwise). The adversary sees the calls and the cycles: the timing channel of Step 6.
  Returned values are data the program receives, not side-channel observations.
* Contracts: the specification, run by the same program, observed through its labels:
  * `cCalls`: which method is called;
  * `cFun`: the calls and the values `getV` returns, the specification's interface (the labels
    that FNI compares, `↓F`);
  * `cZero`: the calls and, for each `put`, whether the first operand is `0`.

Results.
* Step 3 recast. `impl_not_cFun`, `impl_not_cCalls`: the implementation leaks more than the
  specification. `put(0, 0)` and `put(1, 0)` have the same product, but the shortcut `mulStepFast`
  finishes the first in one cycle and the second takes eight. With `a` secret the timing is not
  non-interferent (`impl_not_NI_aSecret`), and the implementation does not satisfy the contract
  that exposes only `b` (`impl_not_lowC_b`).
* Step 4 recast. `impl_cZero`: `{|·|}_impl ⊢ ⟦·⟧_zero`, the timing reveals exactly whether `a = 0`,
  which is what the taint of Steps 4 and 6 tracks (the guards of the rules read `a = 0`, `busy` and
  `step`). With `a` public every program is NI w.r.t. `⟦·⟧_zero` (`cZero_NI`), hence, by
  Proposition 2, its timing is NI on the implementation (`impl_NI_aPublic`).
* FNI as contract satisfaction (`satisfies_lowC_iff`): NI for every program is satisfaction of the
  contract `lowC lo` that exposes exactly the low part `lo` of the input. So `impl_lowC_a`: the
  implementation satisfies the contract that exposes the first operands.

The step functions are those `ImplModule` and `SpecModule` are built from (`meth_*`, `rule_*`);
the guards `meth_RDY_*` and the rule conditions are restated as `iReady`, `sReady` and `iTick`.

Lean 4 core, on top of `Multiplier.lean`.
-/
import Multiplier
import ContractFramework
import Runs

namespace ReachingStar.Bluespec.Multiplier.Contracts

/-! ## Programs, inputs, events -/

/-- The words the multiplier takes. -/
abbrev MWord := BitVec ReachingStar.MultiplierImpl.width

/-- The calls software makes. -/
inductive Call where
  | put
  | getV
  | getA
  deriving DecidableEq, Repr

/-- Programs: a sequence of calls. -/
abbrev MProg := List Call

/-- Inputs: the operands of the successive `put`s. -/
abbrev MIn := List (MWord × MWord)

/-- Events of a run. -/
inductive Ev where
  /-- A call completes. -/
  | call (c : Call)
  /-- `getV` returns `v`. -/
  | ret (v : Nat)
  /-- Whether the first operand of a `put` is `0`. -/
  | zero (z : Bool)
  /-- A clock cycle in which a rule fires. -/
  | tick
  deriving DecidableEq, Repr

/-- Configurations: the calls left, the operands left, and the module state. -/
structure Cfg (St : Type) where
  prog : MProg
  ins : MIn
  st : St

/-- A step seen through an observer `f`, which keeps or drops events.

Arguments:
* `f`: the observer.
* `step`: the step.
* `c`: the configuration. -/
def obs {St : Type} (f : Ev → Option Ev) (step : Cfg St → Option (List Ev × Cfg St))
    (c : Cfg St) : Option (List Ev × Cfg St) :=
  (step c).map fun r => (r.1.filterMap f, r.2)

/-- An observed step.

Proof: By definition. -/
theorem obs_some {St : Type} {f : Ev → Option Ev} {step : Cfg St → Option (List Ev × Cfg St)}
    {c c' : Cfg St} {ls : List Ev} (h : step c = some (ls, c')) :
    obs f step c = some (ls.filterMap f, c') := by
  first
    | exact congrArg (Option.map (fun r => (r.1.filterMap f, r.2))) h
    | simp [obs, h]

/-! ## The implementation -/

/-- Implementation states. -/
abbrev IState := ReachingStar.MultiplierImpl.State

/-- Specification states. -/
abbrev SState := ReachingStar.MultiplierSpec.State

/-- The guards of the implementation's methods (`meth_RDY_*`). -/
def iReady (s : IState) : Call → Bool
  | .put => decide (s.busy = false)
  | .getV | .getA => decide (s.busy = true ∧ s.step = ReachingStar.MultiplierImpl.width)

/-- One clock cycle: the rule whose guard holds fires, `mulStepFast` if `a = 0` and `mulStep`
otherwise; `none` if neither guard holds. -/
def iTick (s : IState) : Option IState :=
  if s.busy = true ∧ s.step < ReachingStar.MultiplierImpl.width then
    if s.a = 0 then some (ReachingStar.MultiplierImpl.rule_mulStepFast s).2
    else some (ReachingStar.MultiplierImpl.rule_mulStep s).2
  else none

/-- The implementation run by a program. A call whose guard holds completes; otherwise a rule fires;
if neither can happen the configuration is stuck and steps to itself, so the run never ends. -/
def iStep (c : Cfg IState) : Option (List Ev × Cfg IState) :=
  match c.prog with
  | [] => none
  | k :: p =>
    if iReady c.st k then
      match k with
      | .put =>
        some ([.call .put],
          ⟨p, c.ins.tail, (ReachingStar.MultiplierImpl.meth_put c.st (c.ins.headD (0, 0)).1
            (c.ins.headD (0, 0)).2).avAction_⟩)
      | .getV =>
        some ([.call .getV, .ret (ReachingStar.MultiplierImpl.meth_getV c.st).avValue_],
          ⟨p, c.ins, (ReachingStar.MultiplierImpl.meth_getV c.st).avAction_⟩)
      | .getA =>
        some ([.call .getA], ⟨p, c.ins, (ReachingStar.MultiplierImpl.meth_getA c.st).avAction_⟩)
    else
      match iTick c.st with
      | some s' => some ([.tick], ⟨k :: p, c.ins, s'⟩)
      | none => some ([], ⟨k :: p, c.ins, c.st⟩)

/-! ## The specification -/

/-- The guards of the specification's methods (`meth_RDY_*`). -/
def sReady (σ : SState) : Call → Bool
  | .put => decide (σ.busy = false)
  | .getV | .getA => decide (σ.busy = true)

/-- The specification run by a program. Each call completes at once; a `put` also shows whether
its first operand is `0` (only `⟦·⟧_zero` keeps that event). A call whose guard is false is stuck. -/
def sStep (c : Cfg SState) : Option (List Ev × Cfg SState) :=
  match c.prog with
  | [] => none
  | k :: p =>
    if sReady c.st k then
      match k with
      | .put =>
        some ([.call .put, .zero (decide ((c.ins.headD (0, 0)).1.toNat = 0))],
          ⟨p, c.ins.tail, (ReachingStar.MultiplierSpec.meth_put c.st (c.ins.headD (0, 0)).1
            (c.ins.headD (0, 0)).2).avAction_⟩)
      | .getV =>
        some ([.call .getV, .ret (ReachingStar.MultiplierSpec.meth_getV c.st).avValue_],
          ⟨p, c.ins, (ReachingStar.MultiplierSpec.meth_getV c.st).avAction_⟩)
      | .getA =>
        some ([.call .getA], ⟨p, c.ins, (ReachingStar.MultiplierSpec.meth_getA c.st).avAction_⟩)
    else some ([], c)

/-! ## Observers, hardware and contracts -/

/-- The timing adversary: calls and cycles. -/
def tView : Ev → Option Ev
  | .call c => some (.call c)
  | .tick => some .tick
  | _ => none

/-- `⟦·⟧_calls`: calls only. -/
def callsView : Ev → Option Ev
  | .call c => some (.call c)
  | _ => none

/-- `⟦·⟧_fun`: calls and returned values. -/
def funView : Ev → Option Ev
  | .call c => some (.call c)
  | .ret v => some (.ret v)
  | _ => none

/-- `⟦·⟧_zero`: calls and whether the first operand of each `put` is `0`. -/
def zeroView : Ev → Option Ev
  | .call c => some (.call c)
  | .zero z => some (.zero z)
  | _ => none

/-- `{|·|}_impl`: the timing of the implementation, from the idle state. -/
def implT : HSContract.TraceSem MProg MIn Ev := fun p i t =>
  MuAsm.Run (obs tView iStep) ⟨p, i, ReachingStar.MultiplierImpl.idle_state⟩ t

/-- The contract that observes the specification through `f`, from its initial state. -/
def specC (f : Ev → Option Ev) : HSContract.TraceSem MProg MIn Ev := fun p i t =>
  MuAsm.Run (obs f sStep) ⟨p, i, ReachingStar.MultiplierSpec.init_state⟩ t

/-- `⟦·⟧_calls`. -/
abbrev cCalls : HSContract.TraceSem MProg MIn Ev := specC callsView

/-- `⟦·⟧_fun`. -/
abbrev cFun : HSContract.TraceSem MProg MIn Ev := specC funView

/-- `⟦·⟧_zero`. -/
abbrev cZero : HSContract.TraceSem MProg MIn Ev := specC zeroView

/-! ## Step 3 recast: the timing leaks beyond the specification -/

/-- `put` then `getV`. -/
def prog₁ : MProg := [.put, .getV]

/-- `put(0, 0)`. -/
def in₀ : MIn := [(0, 0)]

/-- `put(1, 0)`. -/
def in₁ : MIn := [(1, 0)]

/-- The hardware trace of `p` from `i`, if the run ends within `30` steps. -/
def runImpl (p : MProg) (i : MIn) : Option (List Ev) :=
  MuAsm.runN (obs tView iStep) 30 ⟨p, i, ReachingStar.MultiplierImpl.idle_state⟩

/-- Both inputs have the same `⟦·⟧_fun` trace: the product is `0`.

Proof: By computation. -/
theorem fun_same :
    cFun prog₁ in₀ [.call .put, .call .getV, .ret 0] ∧
    cFun prog₁ in₁ [.call .put, .call .getV, .ret 0] :=
  ⟨MuAsm.runN_sound (n := 10) (by decide), MuAsm.runN_sound (n := 10) (by decide)⟩

/-- Both inputs have the same `⟦·⟧_calls` trace.

Proof: By computation. -/
theorem calls_same :
    cCalls prog₁ in₀ [.call .put, .call .getV] ∧ cCalls prog₁ in₁ [.call .put, .call .getV] :=
  ⟨MuAsm.runN_sound (n := 10) (by decide), MuAsm.runN_sound (n := 10) (by decide)⟩

/-- The implementation takes one cycle for `put(0, 0)` and eight for `put(1, 0)`.

Proof: By computation. -/
theorem impl_differ :
    (runImpl prog₁ in₀).isSome = true ∧ (runImpl prog₁ in₁).isSome = true ∧
      runImpl prog₁ in₀ ≠ runImpl prog₁ in₁ := by
  decide

/-- A computed counterexample to `{|·|}_impl ⊢ c` on `prog₁`.

Arguments:
* `hc`, `hc'`: the common contract trace of `in₀` and `in₁`.

Proof: Satisfaction would make the hardware traces of `impl_differ` equal. -/
theorem not_satisfies_of {O : Type} {c : HSContract.TraceSem MProg MIn O} {t : List O}
    (hc : c prog₁ in₀ t) (hc' : c prog₁ in₁ t) : ¬ HSContract.Satisfies implT c := by
  intro hsat
  obtain ⟨h₁, h₂, h₃⟩ := impl_differ
  obtain ⟨T₁, e₁⟩ := Option.isSome_iff_exists.mp h₁
  obtain ⟨T₂, e₂⟩ := Option.isSome_iff_exists.mp h₂
  apply h₃
  rw [e₁, e₂, hsat prog₁ in₀ in₁ t T₁ T₂ hc hc' (MuAsm.runN_sound e₁) (MuAsm.runN_sound e₂)]

/-- `{|·|}_impl ⊬ ⟦·⟧_fun`: the timing leaks beyond the specification's interface.

Proof: `not_satisfies_of` with `fun_same`. -/
theorem impl_not_cFun : ¬ HSContract.Satisfies implT cFun :=
  not_satisfies_of fun_same.1 fun_same.2

/-- `{|·|}_impl ⊬ ⟦·⟧_calls`.

Proof: `not_satisfies_of` with `calls_same`. -/
theorem impl_not_cCalls : ¬ HSContract.Satisfies implT cCalls :=
  not_satisfies_of calls_same.1 calls_same.2

/-- `b` public, `a` secret: the inputs agree on the second operands. -/
def lowB (i i' : MIn) : Prop := i.map Prod.snd = i'.map Prod.snd

/-- With `a` secret, `put; getV` is not non-interferent on the implementation.

Proof: `in₀` and `in₁` agree on `b`, and their timing differs (`impl_differ`). -/
theorem impl_not_NI_aSecret : ¬ HSContract.NI lowB implT prog₁ := by
  intro hni
  obtain ⟨h₁, h₂, h₃⟩ := impl_differ
  obtain ⟨T₁, e₁⟩ := Option.isSome_iff_exists.mp h₁
  obtain ⟨T₂, e₂⟩ := Option.isSome_iff_exists.mp h₂
  apply h₃
  rw [e₁, e₂, hni in₀ in₁ T₁ T₂ rfl (MuAsm.runN_sound e₁) (MuAsm.runN_sound e₂)]

/-! ## The timing abstraction -/

/-- What the timing of the implementation depends on: `busy`, `step`, and whether `a = 0`. -/
structure TAbs where
  busy : Bool
  step : Nat
  zero : Bool
  deriving DecidableEq

/-- The timing abstraction of a state. -/
def tabs (s : IState) : TAbs := ⟨s.busy, s.step, decide (s.a = 0)⟩

/-- One clock cycle on the abstraction. -/
def tabsTick (t : TAbs) : Option TAbs :=
  if t.busy = true ∧ t.step < ReachingStar.MultiplierImpl.width then
    some ⟨t.busy, if t.zero = true then ReachingStar.MultiplierImpl.width else t.step + 1, t.zero⟩
  else none

/-- `mulStepFast`, when it fires, keeps `busy` and `a` and sets `step` to `width`.

Proof: Unfold the rule; its guard holds. -/
theorem tabs_fast {s : IState}
    (h : s.busy = true ∧ s.a = 0 ∧ s.step < ReachingStar.MultiplierImpl.width) :
    tabs (ReachingStar.MultiplierImpl.rule_mulStepFast s).2 =
      ⟨s.busy, ReachingStar.MultiplierImpl.width, decide (s.a = 0)⟩ := by
  first
    | (unfold ReachingStar.MultiplierImpl.rule_mulStepFast
       rw [if_pos h] <;> rfl)
    | simp [ReachingStar.MultiplierImpl.rule_mulStepFast, h, tabs]

/-- `mulStep`, when it fires, keeps `busy` and `a` and increments `step`.

Proof: Unfold the rule; its guard holds. -/
theorem tabs_mul {s : IState}
    (h : s.busy = true ∧ s.a ≠ 0 ∧ s.step < ReachingStar.MultiplierImpl.width) :
    tabs (ReachingStar.MultiplierImpl.rule_mulStep s).2 =
      ⟨s.busy, s.step + 1, decide (s.a = 0)⟩ := by
  first
    | (unfold ReachingStar.MultiplierImpl.rule_mulStep
       rw [if_pos h] <;> rfl)
    | simp [ReachingStar.MultiplierImpl.rule_mulStep, h, tabs]

/-- A clock cycle commutes with the abstraction.

Proof: By cases on the guards. -/
theorem tick_tabs (s : IState) : (iTick s).map tabs = tabsTick (tabs s) := by
  unfold iTick tabsTick
  by_cases hc : s.busy = true ∧ s.step < ReachingStar.MultiplierImpl.width
  · have hc' : (tabs s).busy = true ∧ (tabs s).step < ReachingStar.MultiplierImpl.width := hc
    rw [if_pos hc, if_pos hc']
    by_cases ha : s.a = 0
    · have hz : (tabs s).zero = true := decide_eq_true ha
      rw [if_pos ha, if_pos hz]
      exact congrArg some (tabs_fast ⟨hc.1, ha, hc.2⟩)
    · have hz : ¬ (tabs s).zero = true := fun h => ha (of_decide_eq_true h)
      rw [if_neg ha, if_neg hz]
      exact congrArg some (tabs_mul ⟨hc.1, ha, hc.2⟩)
  · have hc' : ¬ ((tabs s).busy = true ∧ (tabs s).step < ReachingStar.MultiplierImpl.width) := hc
    rw [if_neg hc, if_neg hc'] <;> rfl

/-- A clock cycle keeps `busy`.

Proof: `tick_tabs`: the abstract cycle keeps `busy`. -/
theorem tick_busy {s s' : IState} (h : iTick s = some s') : s'.busy = s.busy := by
  have e := tick_tabs s
  rw [h] at e
  unfold tabsTick at e
  by_cases hc : (tabs s).busy = true ∧ (tabs s).step < ReachingStar.MultiplierImpl.width
  · rw [if_pos hc] at e
    exact congrArg TAbs.busy (Option.some.inj e)
  · rw [if_neg hc] at e
    first | exact Option.noConfusion e | simp at e

/-- The guards only depend on the abstraction.

Proof: They read `busy` and `step`. -/
theorem ready_tabs {s₁ s₂ : IState} (h : tabs s₁ = tabs s₂) (k : Call) :
    iReady s₁ k = iReady s₂ k := by
  have hb : s₁.busy = s₂.busy := congrArg TAbs.busy h
  have hs : s₁.step = s₂.step := congrArg TAbs.step h
  cases k <;> simp only [iReady, hb, hs]

/-- A ready implementation call is ready in a specification state with the same `busy`.

Proof: The specification's guards only read `busy`. -/
theorem sReady_of {σ : SState} {s : IState} {k : Call} (hb : σ.busy = s.busy)
    (hk : iReady s k = true) : sReady σ k = true := by
  cases k with
  | put =>
    have h : s.busy = false := of_decide_eq_true hk
    exact decide_eq_true (hb.trans h)
  | getV =>
    have h : s.busy = true ∧ s.step = ReachingStar.MultiplierImpl.width := of_decide_eq_true hk
    exact decide_eq_true (hb.trans h.1)
  | getA =>
    have h : s.busy = true ∧ s.step = ReachingStar.MultiplierImpl.width := of_decide_eq_true hk
    exact decide_eq_true (hb.trans h.1)

/-! ## Steps, computed -/

section Steps

variable {p : MProg} {i : MIn} {s : IState} {σ : SState} {k : Call}

theorem iStep_put (hk : iReady s .put = true) :
    iStep ⟨.put :: p, i, s⟩ = some ([.call .put],
      ⟨p, i.tail, (ReachingStar.MultiplierImpl.meth_put s (i.headD (0, 0)).1
        (i.headD (0, 0)).2).avAction_⟩) := by
  simp [iStep, hk]

theorem iStep_getV (hk : iReady s .getV = true) :
    iStep ⟨.getV :: p, i, s⟩ = some ([.call .getV,
      .ret (ReachingStar.MultiplierImpl.meth_getV s).avValue_],
      ⟨p, i, (ReachingStar.MultiplierImpl.meth_getV s).avAction_⟩) := by
  simp [iStep, hk]

theorem iStep_getA (hk : iReady s .getA = true) :
    iStep ⟨.getA :: p, i, s⟩ = some ([.call .getA],
      ⟨p, i, (ReachingStar.MultiplierImpl.meth_getA s).avAction_⟩) := by
  simp [iStep, hk]

theorem iStep_tick {s' : IState} (hk : iReady s k = false) (ht : iTick s = some s') :
    iStep ⟨k :: p, i, s⟩ = some ([.tick], ⟨k :: p, i, s'⟩) := by
  simp [iStep, hk, ht]

theorem iStep_stuck (hk : iReady s k = false) (ht : iTick s = none) :
    iStep ⟨k :: p, i, s⟩ = some ([], ⟨k :: p, i, s⟩) := by
  simp [iStep, hk, ht]

theorem sStep_put (hk : sReady σ .put = true) :
    sStep ⟨.put :: p, i, σ⟩ = some ([.call .put, .zero (decide ((i.headD (0, 0)).1.toNat = 0))],
      ⟨p, i.tail, (ReachingStar.MultiplierSpec.meth_put σ (i.headD (0, 0)).1
        (i.headD (0, 0)).2).avAction_⟩) := by
  simp [sStep, hk]

theorem sStep_getV (hk : sReady σ .getV = true) :
    sStep ⟨.getV :: p, i, σ⟩ = some ([.call .getV,
      .ret (ReachingStar.MultiplierSpec.meth_getV σ).avValue_],
      ⟨p, i, (ReachingStar.MultiplierSpec.meth_getV σ).avAction_⟩) := by
  simp [sStep, hk]

theorem sStep_getA (hk : sReady σ .getA = true) :
    sStep ⟨.getA :: p, i, σ⟩ = some ([.call .getA],
      ⟨p, i, (ReachingStar.MultiplierSpec.meth_getA σ).avAction_⟩) := by
  simp [sStep, hk]

theorem sStep_wait (hk : sReady σ k = false) : sStep ⟨k :: p, i, σ⟩ = some ([], ⟨k :: p, i, σ⟩) := by
  simp [sStep, hk]

/-- A running implementation configuration always steps.

Proof: By cases on the guard and on the rules. -/
theorem iStep_ne_none (k : Call) (p : MProg) (i : MIn) (s : IState) :
    iStep ⟨k :: p, i, s⟩ ≠ none := by
  intro h
  cases hk : iReady s k with
  | true =>
    cases k with
    | put => rw [iStep_put hk] at h; cases h
    | getV => rw [iStep_getV hk] at h; cases h
    | getA => rw [iStep_getA hk] at h; cases h
  | false =>
    cases ht : iTick s with
    | none => rw [iStep_stuck hk ht] at h; cases h
    | some s' => rw [iStep_tick hk ht] at h; cases h

end Steps

/-! ## Step 4 recast: `{|·|}_impl ⊢ ⟦·⟧_zero` -/

/-- Indistinguishability (`≈`) for the timing adversary: same calls left, same timing abstraction,
and specification configurations with the same `busy` flags and the same `⟦·⟧_zero` future. -/
def TRel : Cfg IState → Cfg IState → Prop
  | ⟨p₁, i₁, s₁⟩, ⟨p₂, i₂, s₂⟩ =>
    p₁ = p₂ ∧ tabs s₁ = tabs s₂ ∧
      ∃ (σ₁ σ₂ : SState) (t : List Ev),
        MuAsm.Run (obs zeroView sStep) ⟨p₁, i₁, σ₁⟩ t ∧
        MuAsm.Run (obs zeroView sStep) ⟨p₂, i₂, σ₂⟩ t ∧
        σ₁.busy = s₁.busy ∧ σ₂.busy = s₂.busy

/-- The indistinguishability lemma: related configurations are final together, or show the same
events and stay related.

Proof. A call completes on both sides or on neither (`ready_tabs`). If it completes, the
specification completes it too (`sReady_of`); for a `put`, the common `⟦·⟧_zero` trace shows the
same zero flag on both sides, so the new abstractions agree. Otherwise both fire a rule or both are
stuck (`tick_tabs`), and the specification waits. -/
theorem trel_step (c₁ c₂ : Cfg IState) (hr : TRel c₁ c₂) :
    (obs tView iStep c₁ = none ∧ obs tView iStep c₂ = none) ∨
      ∃ ls c₁' c₂', obs tView iStep c₁ = some (ls, c₁') ∧ obs tView iStep c₂ = some (ls, c₂') ∧
        TRel c₁' c₂' := by
  obtain ⟨p₁, i₁, s₁⟩ := c₁
  obtain ⟨p₂, i₂, s₂⟩ := c₂
  obtain ⟨hp, ht, σ₁, σ₂, t, r₁, r₂, hb₁, hb₂⟩ := hr
  subst hp
  cases p₁ with
  | nil => exact .inl ⟨rfl, rfl⟩
  | cons k p =>
    have hrdy := ready_tabs ht k
    cases hk : iReady s₁ k with
    | false =>
      have hk₂ : iReady s₂ k = false := hrdy.symm.trans hk
      have hmap : (iTick s₁).map tabs = (iTick s₂).map tabs := by
        rw [tick_tabs, tick_tabs, ht]
      cases h₁ : iTick s₁ with
      | none =>
        cases h₂ : iTick s₂ with
        | none =>
          exact .inr ⟨[], _, _, obs_some (iStep_stuck hk h₁), obs_some (iStep_stuck hk₂ h₂),
            rfl, ht, σ₁, σ₂, t, r₁, r₂, hb₁, hb₂⟩
        | some s₂' =>
          rw [h₁, h₂] at hmap
          first | exact Option.noConfusion hmap | simp at hmap
      | some s₁' =>
        cases h₂ : iTick s₂ with
        | none =>
          rw [h₁, h₂] at hmap
          first | exact Option.noConfusion hmap | simp at hmap
        | some s₂' =>
          rw [h₁, h₂] at hmap
          have hts : tabs s₁' = tabs s₂' := Option.some.inj hmap
          exact .inr ⟨[.tick], _, _, obs_some (iStep_tick hk h₁), obs_some (iStep_tick hk₂ h₂),
            rfl, hts, σ₁, σ₂, t, r₁, r₂, hb₁.trans (tick_busy h₁).symm,
            hb₂.trans (tick_busy h₂).symm⟩
    | true =>
      have hk₂ : iReady s₂ k = true := hrdy.symm.trans hk
      have hs₁ := sReady_of hb₁ hk
      have hs₂ := sReady_of hb₂ hk₂
      cases k with
      | put =>
        obtain ⟨t₁, et₁, r₁'⟩ := MuAsm.run_cons (step := obs zeroView sStep)
          (obs_some (f := zeroView) (sStep_put hs₁)) r₁
        obtain ⟨t₂, et₂, r₂'⟩ := MuAsm.run_cons (step := obs zeroView sStep)
          (obs_some (f := zeroView) (sStep_put hs₂)) r₂
        obtain ⟨hz, htt⟩ := MuAsm.append_split (et₁.symm.trans et₂) rfl
        subst htt
        have hz₁ : Ev.zero (decide ((i₁.headD (0, 0)).1.toNat = 0)) =
            Ev.zero (decide ((i₂.headD (0, 0)).1.toNat = 0)) := by
          first
            | exact (List.cons.inj (List.cons.inj hz).2).1
            | exact congrArg (fun l => l.getD 1 Ev.tick) hz
        have hzz := Ev.zero.inj hz₁
        refine .inr ⟨[.call .put], _, _, obs_some (iStep_put hk), obs_some (iStep_put hk₂), rfl,
          ?_, _, _, _, r₁', r₂', rfl, rfl⟩
        show (⟨true, 0, decide ((i₁.headD (0, 0)).1.toNat = 0)⟩ : TAbs) =
          ⟨true, 0, decide ((i₂.headD (0, 0)).1.toNat = 0)⟩
        rw [hzz]
      | getV =>
        obtain ⟨t₁, et₁, r₁'⟩ := MuAsm.run_cons (step := obs zeroView sStep)
          (obs_some (f := zeroView) (sStep_getV hs₁)) r₁
        obtain ⟨t₂, et₂, r₂'⟩ := MuAsm.run_cons (step := obs zeroView sStep)
          (obs_some (f := zeroView) (sStep_getV hs₂)) r₂
        obtain ⟨_, htt⟩ := MuAsm.append_split (et₁.symm.trans et₂) rfl
        subst htt
        exact .inr ⟨[.call .getV], _, _, obs_some (iStep_getV hk), obs_some (iStep_getV hk₂),
          rfl, ht, _, _, _, r₁', r₂', hb₁, hb₂⟩
      | getA =>
        obtain ⟨t₁, et₁, r₁'⟩ := MuAsm.run_cons (step := obs zeroView sStep)
          (obs_some (f := zeroView) (sStep_getA hs₁)) r₁
        obtain ⟨t₂, et₂, r₂'⟩ := MuAsm.run_cons (step := obs zeroView sStep)
          (obs_some (f := zeroView) (sStep_getA hs₂)) r₂
        obtain ⟨_, htt⟩ := MuAsm.append_split (et₁.symm.trans et₂) rfl
        subst htt
        have hs : s₁.step = s₂.step := congrArg TAbs.step ht
        have ha : decide (s₁.a = 0) = decide (s₂.a = 0) := congrArg TAbs.zero ht
        refine .inr ⟨[.call .getA], _, _, obs_some (iStep_getA hk), obs_some (iStep_getA hk₂),
          rfl, ?_, _, _, _, r₁', r₂', rfl, rfl⟩
        show (⟨false, s₁.step, decide (s₁.a = 0)⟩ : TAbs) = ⟨false, s₂.step, decide (s₂.a = 0)⟩
        rw [hs, ha]

/-- **Step 4 recast.** `{|·|}_impl ⊢ ⟦·⟧_zero`: inputs that agree on the calls and on whether each
first operand is `0` have the same timing.

Proof: The idle states are related (`TRel`); `run_lockstep` with `trel_step`. -/
theorem impl_cZero : HSContract.Satisfies implT cZero := by
  intro p i i' t h h' hc hc' hh hh'
  have hr : TRel ⟨p, i, ReachingStar.MultiplierImpl.idle_state⟩
      ⟨p, i', ReachingStar.MultiplierImpl.idle_state⟩ :=
    ⟨rfl, rfl, _, _, t, hc, hc', rfl, rfl⟩
  exact MuAsm.run_lockstep (step := obs tView iStep) TRel trel_step hr hh hh'

/-! ## Programming against `⟦·⟧_zero` -/

/-- `a` public, `b` secret: the inputs agree on the first operands. -/
def lowA (i i' : MIn) : Prop := i.map Prod.fst = i'.map Prod.fst

/-- Inputs that agree on the first operands agree on the next one.

Proof: By cases on the inputs. -/
theorem lowA_head {i i' : MIn} (h : lowA i i') : (i.headD (0, 0)).1 = (i'.headD (0, 0)).1 := by
  cases i with
  | nil =>
    cases i' with
    | nil => rfl
    | cons _ _ => first | exact List.noConfusion h | exact absurd h (by simp [lowA])
  | cons x xs =>
    cases i' with
    | nil => first | exact List.noConfusion h | exact absurd h (by simp [lowA])
    | cons y ys => exact (List.cons.inj h).1

/-- … and on the rest.

Proof: By cases on the inputs. -/
theorem lowA_tail {i i' : MIn} (h : lowA i i') : lowA i.tail i'.tail := by
  cases i with
  | nil =>
    cases i' with
    | nil => exact rfl
    | cons _ _ => first | exact List.noConfusion h | exact absurd h (by simp [lowA])
  | cons x xs =>
    cases i' with
    | nil => first | exact List.noConfusion h | exact absurd h (by simp [lowA])
    | cons y ys => exact (List.cons.inj h).2

/-- Specification configurations with the same calls left, the same `busy`, and inputs that agree
on the first operands. -/
def SRel : Cfg SState → Cfg SState → Prop
  | ⟨p₁, i₁, σ₁⟩, ⟨p₂, i₂, σ₂⟩ => p₁ = p₂ ∧ σ₁.busy = σ₂.busy ∧ lowA i₁ i₂

/-- Related specification configurations show the same `⟦·⟧_zero` events and stay related.

Proof: The guards read `busy`; a `put` shows the zero flag of the first operand, which agrees
(`lowA_head`); `getV`'s value is not observed. -/
theorem srel_step (d₁ d₂ : Cfg SState) (hr : SRel d₁ d₂) :
    (obs zeroView sStep d₁ = none ∧ obs zeroView sStep d₂ = none) ∨
      ∃ ls d₁' d₂', obs zeroView sStep d₁ = some (ls, d₁') ∧
        obs zeroView sStep d₂ = some (ls, d₂') ∧ SRel d₁' d₂' := by
  obtain ⟨p₁, i₁, σ₁⟩ := d₁
  obtain ⟨p₂, i₂, σ₂⟩ := d₂
  obtain ⟨hp, hb, hl⟩ := hr
  subst hp
  cases p₁ with
  | nil => exact .inl ⟨rfl, rfl⟩
  | cons k p =>
    have hrdy : sReady σ₁ k = sReady σ₂ k := by
      cases k <;> simp only [sReady, hb]
    cases hk : sReady σ₁ k with
    | false =>
      have hk₂ : sReady σ₂ k = false := hrdy.symm.trans hk
      exact .inr ⟨[], _, _, obs_some (sStep_wait hk), obs_some (sStep_wait hk₂), rfl, hb, hl⟩
    | true =>
      have hk₂ : sReady σ₂ k = true := hrdy.symm.trans hk
      cases k with
      | put =>
        have e₂ := obs_some (f := zeroView) (sStep_put (p := p) (i := i₂) hk₂)
        rw [← lowA_head hl] at e₂
        exact .inr ⟨_, _, _, obs_some (sStep_put hk), e₂, rfl, rfl, lowA_tail hl⟩
      | getV =>
        exact .inr ⟨[.call .getV], _, _, obs_some (sStep_getV hk), obs_some (sStep_getV hk₂),
          rfl, hb, hl⟩
      | getA =>
        exact .inr ⟨[.call .getA], _, _, obs_some (sStep_getA hk), obs_some (sStep_getA hk₂),
          rfl, rfl, hl⟩

/-- With `a` public, every program is NI w.r.t. `⟦·⟧_zero`.

Proof: `run_lockstep` with `srel_step`. -/
theorem cZero_NI (p : MProg) : HSContract.NI lowA cZero p := by
  intro i i' t t' hl hc hc'
  have hr : SRel ⟨p, i, ReachingStar.MultiplierSpec.init_state⟩
      ⟨p, i', ReachingStar.MultiplierSpec.init_state⟩ := ⟨rfl, rfl, hl⟩
  exact MuAsm.run_lockstep (step := obs zeroView sStep) SRel srel_step hr hc hc'

/-- Whenever the implementation's run ends, so does the specification's, from any state with the
same `busy`.

Proof: By induction on the implementation's run. A completed call is completed by the
specification; a cycle or a stuck step leaves the specification where it is. -/
theorem total_aux {c : Cfg IState} {T : List Ev} (r : MuAsm.Run (obs tView iStep) c T) :
    ∀ σ : SState, σ.busy = c.st.busy →
      ∃ t, MuAsm.Run (obs zeroView sStep) ⟨c.prog, c.ins, σ⟩ t := by
  induction r with
  | @halt c hn =>
    intro σ _
    obtain ⟨p, i, s⟩ := c
    cases p with
    | nil => exact ⟨[], MuAsm.Run.halt rfl⟩
    | cons k p =>
      exfalso
      cases e : iStep ⟨k :: p, i, s⟩ with
      | none => exact iStep_ne_none k p i s e
      | some r =>
        obtain ⟨ls, c'⟩ := r
        rw [obs_some e] at hn
        cases hn
  | @next c c' ls T' hs _ ih =>
    intro σ hσ
    obtain ⟨p, i, s⟩ := c
    cases p with
    | nil => first | cases hs | exact absurd hs (by simp [obs, iStep])
    | cons k p =>
      cases hk : iReady s k with
      | false =>
        cases ht : iTick s with
        | none =>
          rw [obs_some (iStep_stuck hk ht)] at hs
          cases hs
          exact ih σ hσ
        | some s' =>
          rw [obs_some (iStep_tick hk ht)] at hs
          cases hs
          exact ih σ (hσ.trans (tick_busy ht).symm)
      | true =>
        have hsr := sReady_of hσ hk
        cases k with
        | put =>
          rw [obs_some (iStep_put hk)] at hs
          cases hs
          obtain ⟨t, rt⟩ := ih (ReachingStar.MultiplierSpec.meth_put σ (i.headD (0, 0)).1
            (i.headD (0, 0)).2).avAction_ rfl
          exact ⟨_, MuAsm.Run.next (obs_some (sStep_put hsr)) rt⟩
        | getV =>
          rw [obs_some (iStep_getV hk)] at hs
          cases hs
          obtain ⟨t, rt⟩ := ih (ReachingStar.MultiplierSpec.meth_getV σ).avAction_ hσ
          exact ⟨_, MuAsm.Run.next (obs_some (sStep_getV hsr)) rt⟩
        | getA =>
          rw [obs_some (iStep_getA hk)] at hs
          cases hs
          obtain ⟨t, rt⟩ := ih (ReachingStar.MultiplierSpec.meth_getA σ).avAction_ rfl
          exact ⟨_, MuAsm.Run.next (obs_some (sStep_getA hsr)) rt⟩

/-- `⟦·⟧_zero` terminates whenever the implementation does.

Proof: `total_aux` from the initial states, which are both idle. -/
theorem impl_total (p : MProg) (i : MIn) (h : List Ev) (hh : implT p i h) : ∃ t, cZero p i t :=
  total_aux hh ReachingStar.MultiplierSpec.init_state rfl

/-- With `a` public, every program has NI timing on the implementation.

Proof: Proposition 2 (`HSContract.ni_hw`) with `cZero_NI`, `impl_cZero` and `impl_total`. -/
theorem impl_NI_aPublic (p : MProg) : HSContract.NI lowA implT p :=
  HSContract.ni_hw (cZero_NI p) impl_cZero (impl_total p)

/-! ## FNI as contract satisfaction -/

/-- The contract that exposes exactly the low part `lo i` of the input. -/
def lowC {X : Type} (lo : MIn → X) : HSContract.TraceSem MProg MIn X := fun _ i t => t = [lo i]

/-- NI for every program, with the policy "`lo` is public", is satisfaction of `lowC lo`.

Arguments:
* `lo`: the low part of inputs.
* `hw`: a hardware semantics.

Proof: Two inputs have the same `lowC lo` trace exactly when they agree on `lo`. -/
theorem satisfies_lowC_iff {X H : Type} (lo : MIn → X) (hw : HSContract.TraceSem MProg MIn H) :
    HSContract.Satisfies hw (lowC lo) ↔ ∀ p, HSContract.NI (fun i i' => lo i = lo i') hw p := by
  constructor
  · intro hsat p i i' h h' hl hh hh'
    have hl' : lo i = lo i' := hl
    exact hsat p i i' [lo i] h h' rfl (show [lo i] = [lo i'] by rw [hl']) hh hh'
  · intro hni p i i' t h h' hc hc' hh hh'
    have e₁ : t = [lo i] := hc
    have e₂ : t = [lo i'] := hc'
    exact hni p i i' h h' (List.cons.inj (e₁.symm.trans e₂)).1 hh hh'

/-- The implementation satisfies the contract that exposes the first operands: with `b` secret its
timing is FNI.

Proof: `satisfies_lowC_iff` and `impl_NI_aPublic`. -/
theorem impl_lowC_a : HSContract.Satisfies implT (lowC fun i => i.map Prod.fst) :=
  (satisfies_lowC_iff _ implT).mpr impl_NI_aPublic

/-- The implementation does not satisfy the contract that exposes the second operands: with `a`
secret its timing is not FNI.

Proof: `satisfies_lowC_iff` and `impl_not_NI_aSecret`. -/
theorem impl_not_lowC_b : ¬ HSContract.Satisfies implT (lowC fun i => i.map Prod.snd) :=
  fun h => impl_not_NI_aSecret ((satisfies_lowC_iff _ implT).mp h prog₁)

end ReachingStar.Bluespec.Multiplier.Contracts
