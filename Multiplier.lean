/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Star.Bluespec.Basic
import Star.Bluespec.Lib.BluespecPrelude
import Star.Bluespec.Lib.BluespecVerification
import NFI

open BluespecPrelude
open BluespecVerification
open ReachingStar.Security

namespace ReachingStar.MultiplierParams
/-! ## Parameters -/

/-- The base the multiplier counts in. -/
def base  : Nat := 2

/-- The number of digits of the operands, here bits. -/
def width : Nat := 8






end ReachingStar.MultiplierParams

namespace ReachingStar.MultiplierSpec

/-- The externally observable state of the specification. -/
structure State where
  /-- The result of the multiplication. -/
  result : Nat
  /-- Whether a computation is in progress. -/
  busy   : Bool


/-- The initial state of the specification: no result yet and no computation in progress
(`busy = false`). It is the state `SpecModule.init` names. -/
def init_state : ReachingStar.MultiplierSpec.State :=
      { result := 0
      , busy := false }

def def_state : ReachingStar.MultiplierSpec.State :=
    init_state

/-- The operand width of the specification. -/
def width   : Nat := ReachingStar.MultiplierParams.width

/-- The base of the specification. -/
def base    : Nat := ReachingStar.MultiplierParams.base

/-- The modulus: the computation is done in `ℤ/(base^width)ℤ`. -/
def modulus : Nat := base ^ width

/-- Specification of `put`: stores the product of the operands and sets `busy`.

Arguments:
* `_`: the current state, ignored.
* `v1`: the first operand.
* `v2`: the second operand. -/
def meth_put (_ : State) (v1 v2 : BitVec width) : t_actionvalue_ unit_ State :=
  { avValue_ := Unit_
  , avAction_ := { result := (v1.toNat * v2.toNat) % modulus, busy := true } }

/-- Guard of `put`: ready when not busy.

Arguments:
* `s`: the current state. -/
def meth_RDY_put (s : State) : t_bool :=
  if s.busy then BFalse Unit_ else BTrue Unit_

/-- Specification of `getV`: returns the result and keeps the state.

Arguments:
* `s`: the current state. -/
def meth_getV (s : State) : t_actionvalue_ Nat State :=
  { avValue_ := s.result
  , avAction_ := s }

/-- Guard of `getV`: ready when busy.

Arguments:
* `s`: the current state. -/
def meth_RDY_getV (s : State) : t_bool :=
  if s.busy then BTrue Unit_ else BFalse Unit_

/-- Specification of `getA`: acknowledges the result and clears `busy`.

Arguments:
* `s`: the current state. -/
def meth_getA (s : State) : t_actionvalue_ unit_ State :=
  { avValue_ := Unit_
  , avAction_ := { s with busy := false } }

/-- Guard of `getA`: ready when busy.

Arguments:
* `s`: the current state. -/
def meth_RDY_getA (s : State) : t_bool :=
  if s.busy then BTrue Unit_ else BFalse Unit_

end ReachingStar.MultiplierSpec

namespace ReachingStar.MultiplierImpl

/-- The internal state of the iterative implementation. -/
structure State where
  /-- The first operand. -/
  a     : Nat
  /-- The second operand, consumed digit by digit. -/
  b     : Nat
  /-- The intermediate product. -/
  prod  : Nat
  /-- The intermediate carry. -/
  carry : Nat
  /-- The step counter. -/
  step  : Nat
  /-- Whether a computation is in progress. -/
  busy  : Bool


structure State_Security_Level where
  /-- The first operand. -/
  a_S     : TwoLevel
  /-- The second operand, consumed digit by digit. -/
  b_S     : TwoLevel
  /-- The intermediate product. -/
  prod_S  : TwoLevel
  /-- The intermediate carry. -/
  carry_S : TwoLevel
  /-- The step counter. -/
  step_S : TwoLevel
  /-- Whether a computation is in progress. -/
  busy_S  : TwoLevel


def init_state (v1 v2 : BitVec width) : ReachingStar.MultiplierImpl.State :=
      { a := v1.toNat
      , b := v2.toNat
      , prod := 0
      , carry := 0
      , step := 0
      , busy := true }


/-- The busy state right after `put 0 0`. It is no longer the initial state of `ImplModule`: see
`idle_state`. -/
def def_state : ReachingStar.MultiplierImpl.State :=
  init_state (width := ReachingStar.MultiplierParams.width) 0 0

/-- The idle state: every register is zero and no computation is in progress (`busy = false`).
`ImplModule` starts here, as do `SpecModule` (`{ result := 0, busy := false }`),
`Taint.idleI` and `ConstantModule`. -/
def idle_state : ReachingStar.MultiplierImpl.State :=
  { a := 0, b := 0, prod := 0, carry := 0, step := 0, busy := false }

/-- The operand width of the implementation. -/
def width    : Nat := ReachingStar.MultiplierParams.width

/-- The base of the implementation. -/
def base     : Nat := ReachingStar.MultiplierParams.base

/-- The modulus: the computation is done in `ℤ/(base^width)ℤ`. -/
def modulus  : Nat := base ^ width

/-- The weight of the most significant digit. -/
def topPlace : Nat := modulus / base

/-- The lowest digit of a number.

Arguments:
* `x`: the number. -/
def unit_place (x : Nat) : Nat := x % base

/-- The first operand multiplied by the lowest digit of `b`.

Arguments:
* `s`: the current state. -/
def selected (s : State) : Nat := s.a * unit_place s.b

/-- `selected` plus the carry of the previous step.

Arguments:
* `s`: the current state. -/
def stepSum (s : State) : Nat := selected s + s.carry

/-! ## Methods -/

/-- Implementation of `put`: stores the operands and starts the computation.

Arguments:
* `_`: the current state, ignored.
* `v1`: the first operand.
* `v2`: the second operand. -/
def meth_put (_ : State) (v1 v2 : BitVec width) : t_actionvalue_ unit_ State :=
  { avValue_  := Unit_
  , avAction_ := init_state v1 v2 }
/-- Guard of `put`: ready when not busy.
Arguments:
* `s`: the current state. -/
def meth_RDY_put (s : State) : t_bool :=
  if s.busy then BFalse Unit_ else BTrue Unit_

/-- Implementation of `getV`: returns the product and keeps the state.

Arguments:
* `s`: the current state. -/
def meth_getV (s : State) : t_actionvalue_ Nat State :=
  { avValue_ := s.prod
  , avAction_ := s }

/-- Guard of `getV`: ready when the computation is finished.

Arguments:
* `s`: the current state. -/
def meth_RDY_getV (s : State) : t_bool :=
  if s.busy ∧ s.step = width then BTrue Unit_ else BFalse Unit_

/-- Implementation of `getA`: clears `busy`.

Arguments:
* `s`: the current state. -/
def meth_getA (s : State) : t_actionvalue_ unit_ State :=
  { avValue_ := Unit_
  , avAction_ := { s with busy := false } }

/-- Guard of `getA`: ready when the computation is finished.

Arguments:
* `s`: the current state. -/
def meth_RDY_getA (s : State) : t_bool :=
  if s.busy ∧ s.step = width then BTrue Unit_ else BFalse Unit_

/-! ## Rules -/

/-- One step of the iterative multiplication, when `a ≠ 0`. It returns whether the rule fires and
the next state.

Arguments:
* `s`: the current state. -/
def rule_mulStep (s : State) : t_bool × State :=
  if s.busy ∧ s.a ≠ 0 ∧ s.step < width then
    (BTrue Unit_,
      { s with
        b := s.b / base
        prod := (stepSum s % base) * topPlace + s.prod / base
        carry := stepSum s / base
        step := s.step + 1 })
  else (BFalse Unit_, s)

/-- The shortcut when `a = 0`: it finishes the computation at once. It returns whether the rule
fires and the next state.

Arguments:
* `s`: the current state. -/
def rule_mulStepFast (s : State) : t_bool × State :=
  if s.busy ∧ s.a = 0 ∧ s.step < width then
    (BTrue Unit_, { s with prod := s.a, step := width })
  else (BFalse Unit_, s)

end ReachingStar.MultiplierImpl

namespace ReachingStar.Bluespec.Multiplier

/-- The operand width is positive.

Proof: By computation. -/
private theorem width_pos : 0 < ReachingStar.MultiplierImpl.width := by
  simp [ReachingStar.MultiplierImpl.width, ReachingStar.MultiplierParams.width]

/-- The method names of the multiplier. -/
@[grind cases]
inductive Method : Type where
/-- Starts a multiplication. -/
| put
/-- Acknowledges the result. -/
| getA
/-- Returns the result. -/
| getV

/-- The rule names of the implementation. -/
@[grind cases]
inductive Rule : Type where
/-- One step of the iteration. -/
| mulStep
/-- The shortcut when `a = 0`. -/
| mulStepFast

/-- The specification of the multiplier: its methods compute the product in one step, and it has no
rules. -/
def SpecModule : Bluespec.Module Empty Method where
  State := ReachingStar.MultiplierSpec.State
  methods
    | .put  => ofAVMethod2 ReachingStar.MultiplierSpec.meth_put
        ReachingStar.MultiplierSpec.meth_RDY_put
    | .getA => ofAVMethod0 ReachingStar.MultiplierSpec.meth_getA
        ReachingStar.MultiplierSpec.meth_RDY_getA
    | .getV => ofAVMethod0 ReachingStar.MultiplierSpec.meth_getV
        ReachingStar.MultiplierSpec.meth_RDY_getV
  rules := Empty.casesOn _
  init := fun s => s = { result := 0, busy := false }

/-- The implementation of the multiplier: `put` starts an iteration that the rules run. It starts
idle (`busy = false`), like `SpecModule`. -/
def ImplModule : Bluespec.Module Rule Method where
  State := ReachingStar.MultiplierImpl.State
  methods
    | .put  => ofAVMethod2 ReachingStar.MultiplierImpl.meth_put
        ReachingStar.MultiplierImpl.meth_RDY_put
    | .getA => ofAVMethod0 ReachingStar.MultiplierImpl.meth_getA
        ReachingStar.MultiplierImpl.meth_RDY_getA
    | .getV => ofAVMethod0 ReachingStar.MultiplierImpl.meth_getV
        ReachingStar.MultiplierImpl.meth_RDY_getV
  rules
    | .mulStep => ofRule ReachingStar.MultiplierImpl.rule_mulStep
    | .mulStepFast => ofRule ReachingStar.MultiplierImpl.rule_mulStepFast
  init := fun s => s = ReachingStar.MultiplierImpl.idle_state

noncomputable def multPolicy : TwoLevelPolicy Method :=
  ImplModule.twoLevelPolicy fun
    | .put  => some ([.high, .low], .low)  
    | .getA => some ([], .low)             
    | .getV => some ([], .low)



 /-- Inversion on methods: a method step is a `put` with two arguments, a `getA` or a `getV`.

Arguments:
* `i`, `i'`: the start and end states.
* `e`: the label.

Proof: By cases on the method name. -/
@[local grind →] theorem ImplModule.get_method_cases :
  ImplModule.getMethod i e i' →
  (∃ (v1 v2 : BitVec ReachingStar.MultiplierImpl.width) (v : unit_),
      e.1 = .put ∧ e.2 = Footprint.arg2 v1 v2 v) ∨
    (∃ (v : unit_), e.1 = .getA ∧ e.2 = Footprint.arg0 v) ∨
    (∃ (v : Nat), e.1 = .getV ∧ e.2 = Footprint.arg0 v) := by
  intro h
  obtain ⟨name, footprint⟩ := e
  cases name <;>
    (dsimp [ImplModule, Module.getMethod, ofAVMethod0, ofAVMethod2] at *; grind)

/-- Inversion on rules: a rule step fires `mulStep` or `mulStepFast`.

Arguments:
* `i`, `i'`: the start and end states.

Proof: By cases on the rule name. -/
@[local grind →] theorem ImplModule.get_rule_cases :
  ImplModule.getARule i i' →
  ImplModule.getRule .mulStep i i' ∨ ImplModule.getRule .mulStepFast i i' := by
  intro h
  obtain ⟨r, hr⟩ := h
  cases r
  · exact Or.inl hr
  · exact Or.inr hr

/-! ## Local confluence: two rule firings can always be rejoined -/

/-- Two `mulStep` steps from one state rejoin.

Arguments:
* `a`: the common start state.
* `b`, `c`: the two end states.

Proof: The rule is deterministic, so `b = c`. -/
@[local grind →] theorem commutes_mulStep_mulStep {a b c : ImplModule.State} :
  ImplModule.getRule .mulStep a c →
  ImplModule.getRule .mulStep a b →
  ∃ d, Relation.ReflTransGen ImplModule.getARule c d ∧
    Relation.ReflTransGen ImplModule.getARule b d := by
  intro hc hb
  have hcb : c = b := by
    dsimp [ImplModule, Module.getRule, ofRule,
      ReachingStar.MultiplierImpl.rule_mulStep] at hc hb
    split at hc
    · split at hb
      · injection hc with _ hc'
        injection hb with _ hb'
        rw [← hc', ← hb']
      · contradiction
    · simp at hc
  subst b
  exact ⟨c, Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩

/-- Two `mulStepFast` steps from one state rejoin.

Arguments:
* `a`: the common start state.
* `b`, `c`: the two end states.

Proof: The rule is deterministic, so `b = c`. -/
@[local grind →] theorem commutes_mulStepFast_mulStepFast {a b c : ImplModule.State} :
  ImplModule.getRule .mulStepFast a c →
  ImplModule.getRule .mulStepFast a b →
  ∃ d, Relation.ReflTransGen ImplModule.getARule c d ∧
    Relation.ReflTransGen ImplModule.getARule b d := by
  intro hc hb
  have hcb : c = b := by
    dsimp [ImplModule, Module.getRule, ofRule,
      ReachingStar.MultiplierImpl.rule_mulStepFast] at hc hb
    split at hc
    · split at hb
      · injection hc with _ hc'
        injection hb with _ hb'
        rw [← hc', ← hb']
      · contradiction
    · simp at hc
  subst b
  exact ⟨c, Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩

/-- `mulStep` and `mulStepFast` from one state rejoin.

Arguments:
* `a`: the common start state.
* `b`, `c`: the two end states.

Proof: Their guards need `a ≠ 0` and `a = 0`, so they are never both enabled. -/
@[local grind →] theorem commutes_mulStep_mulStepFast {a b c : ImplModule.State} :
  ImplModule.getRule .mulStep a c →
  ImplModule.getRule .mulStepFast a b →
  ∃ d, Relation.ReflTransGen ImplModule.getARule c d ∧
    Relation.ReflTransGen ImplModule.getARule b d := by
  intro hc hb
  dsimp [ImplModule, Module.getRule, ofRule,
    ReachingStar.MultiplierImpl.rule_mulStep,
    ReachingStar.MultiplierImpl.rule_mulStepFast] at hc hb
  split at hc
  · rename_i hn
    split at hb
    · rename_i hf
      exact (hn.2.1 hf.2.1).elim
    · simp_all
  · simp_all

/-- `mulStepFast` and `mulStep` from one state rejoin.

Arguments:
* `a`: the common start state.
* `b`, `c`: the two end states.

Proof: Their guards need `a = 0` and `a ≠ 0`, so they are never both enabled. -/
@[local grind →] theorem commutes_mulStepFast_mulStep {a b c : ImplModule.State} :
  ImplModule.getRule .mulStepFast a c →
  ImplModule.getRule .mulStep a b →
  ∃ d, Relation.ReflTransGen ImplModule.getARule c d ∧
    Relation.ReflTransGen ImplModule.getARule b d := by
  intro hc hb
  dsimp [ImplModule, Module.getRule, ofRule,
    ReachingStar.MultiplierImpl.rule_mulStepFast,
    ReachingStar.MultiplierImpl.rule_mulStep] at hc hb
  split at hc
  · rename_i hf
    split at hb
    · rename_i hn
      exact (hn.2.1 hf.2.1).elim
    · simp_all
  · simp_all

/-! ## Reconvergence: the order of a rule and a method does not matter -/

/-- `mulStep` and `put` from one state commute.

Arguments:
* `s`: the common start state.
* `s'`: the end state of the rule.
* `s''`: the end state of the method.
* `v1`, `v2`: the operands of `put`.
* `v`: its return value.

Proof: A rule needs `busy` and `put` needs not `busy`, so they are never both enabled. -/
@[local grind →] theorem reconverge_mulStep_put
    (s s' s'' : ImplModule.State)
    (v1 v2 : BitVec ReachingStar.MultiplierImpl.width) (v : unit_) :
  ImplModule.getRule .mulStep s s' →
  ImplModule.getMethod s ⟨.put, Footprint.arg2 v1 v2 v⟩ s'' →
  ∃ s''', ImplModule.getMethod s' ⟨.put, Footprint.arg2 v1 v2 v⟩ s''' ∧
    ImplModule.getRule .mulStep s'' s''' := by
  intro hr hm
  dsimp [ImplModule, Module.getRule, Module.getMethod, ofRule, ofAVMethod2,
    ReachingStar.MultiplierImpl.rule_mulStep,
    ReachingStar.MultiplierImpl.meth_put,
    ReachingStar.MultiplierImpl.meth_RDY_put] at hr hm
  split at hr
  · rename_i hcond
    obtain ⟨-, -, -, -, -, hready⟩ := hm
    simp [hcond.1] at hready
  · simp_all

/-- `mulStep` and `getA` from one state commute.

Arguments:
* `s`: the common start state.
* `s'`: the end state of the rule.
* `s''`: the end state of the method.
* `v`: the return value of the method.

Proof: A rule needs `step < width` and `getA` needs `step = width`, so they are never both
enabled. -/
@[local grind →] theorem reconverge_mulStep_getA
    (s s' s'' : ImplModule.State) (v : unit_) :
  ImplModule.getRule .mulStep s s' →
  ImplModule.getMethod s ⟨.getA, Footprint.arg0 v⟩ s'' →
  ∃ s''', ImplModule.getMethod s' ⟨.getA, Footprint.arg0 v⟩ s''' ∧
    ImplModule.getRule .mulStep s'' s''' := by
  intro hr hm
  dsimp [ImplModule, Module.getRule, Module.getMethod, ofRule, ofAVMethod0,
    ReachingStar.MultiplierImpl.rule_mulStep,
    ReachingStar.MultiplierImpl.meth_getA,
    ReachingStar.MultiplierImpl.meth_RDY_getA] at hr hm
  split at hr
  · rename_i hcond
    obtain ⟨-, -, -, hready⟩ := hm
    have hne : s.step ≠ ReachingStar.MultiplierImpl.width := by omega
    simp [hcond.1, hne] at hready
  · simp_all

/-- `mulStep` and `getV` from one state commute.

Arguments:
* `s`: the common start state.
* `s'`: the end state of the rule.
* `s''`: the end state of the method.
* `v`: the return value of the method.

Proof: A rule needs `step < width` and `getV` needs `step = width`, so they are never both
enabled. -/
@[local grind →] theorem reconverge_mulStep_getV
    (s s' s'' : ImplModule.State) (v : Nat) :
  ImplModule.getRule .mulStep s s' →
  ImplModule.getMethod s ⟨.getV, Footprint.arg0 v⟩ s'' →
  ∃ s''', ImplModule.getMethod s' ⟨.getV, Footprint.arg0 v⟩ s''' ∧
    ImplModule.getRule .mulStep s'' s''' := by
  intro hr hm
  dsimp [ImplModule, Module.getRule, Module.getMethod, ofRule, ofAVMethod0,
    ReachingStar.MultiplierImpl.rule_mulStep,
    ReachingStar.MultiplierImpl.meth_getV,
    ReachingStar.MultiplierImpl.meth_RDY_getV] at hr hm
  split at hr
  · rename_i hcond
    obtain ⟨-, -, -, hready⟩ := hm
    have hne : s.step ≠ ReachingStar.MultiplierImpl.width := by omega
    simp [hcond.1, hne] at hready
  · simp_all

/-- `mulStepFast` and `put` from one state commute.

Arguments:
* `s`: the common start state.
* `s'`: the end state of the rule.
* `s''`: the end state of the method.
* `v1`, `v2`: the operands of `put`.
* `v`: its return value.

Proof: A rule needs `busy` and `put` needs not `busy`, so they are never both enabled. -/
@[local grind →] theorem reconverge_mulStepFast_put
    (s s' s'' : ImplModule.State)
    (v1 v2 : BitVec ReachingStar.MultiplierImpl.width) (v : unit_) :
  ImplModule.getRule .mulStepFast s s' →
  ImplModule.getMethod s ⟨.put, Footprint.arg2 v1 v2 v⟩ s'' →
  ∃ s''', ImplModule.getMethod s' ⟨.put, Footprint.arg2 v1 v2 v⟩ s''' ∧
    ImplModule.getRule .mulStepFast s'' s''' := by
  intro hr hm
  dsimp [ImplModule, Module.getRule, Module.getMethod, ofRule, ofAVMethod2,
    ReachingStar.MultiplierImpl.rule_mulStepFast,
    ReachingStar.MultiplierImpl.meth_put,
    ReachingStar.MultiplierImpl.meth_RDY_put] at hr hm
  split at hr
  · rename_i hcond
    obtain ⟨-, -, -, -, -, hready⟩ := hm
    simp [hcond.1] at hready
  · simp_all

/-- `mulStepFast` and `getA` from one state commute.

Arguments:
* `s`: the common start state.
* `s'`: the end state of the rule.
* `s''`: the end state of the method.
* `v`: the return value of the method.

Proof: A rule needs `step < width` and `getA` needs `step = width`, so they are never both
enabled. -/
@[local grind →] theorem reconverge_mulStepFast_getA
    (s s' s'' : ImplModule.State) (v : unit_) :
  ImplModule.getRule .mulStepFast s s' →
  ImplModule.getMethod s ⟨.getA, Footprint.arg0 v⟩ s'' →
  ∃ s''', ImplModule.getMethod s' ⟨.getA, Footprint.arg0 v⟩ s''' ∧
    ImplModule.getRule .mulStepFast s'' s''' := by
  intro hr hm
  dsimp [ImplModule, Module.getRule, Module.getMethod, ofRule, ofAVMethod0,
    ReachingStar.MultiplierImpl.rule_mulStepFast,
    ReachingStar.MultiplierImpl.meth_getA,
    ReachingStar.MultiplierImpl.meth_RDY_getA] at hr hm
  split at hr
  · rename_i hcond
    obtain ⟨-, -, -, hready⟩ := hm
    have hne : s.step ≠ ReachingStar.MultiplierImpl.width := by omega
    simp [hcond.1, hne] at hready
  · simp_all

/-- `mulStepFast` and `getV` from one state commute.

Arguments:
* `s`: the common start state.
* `s'`: the end state of the rule.
* `s''`: the end state of the method.
* `v`: the return value of the method.

Proof: A rule needs `step < width` and `getV` needs `step = width`, so they are never both
enabled. -/
@[local grind →] theorem reconverge_mulStepFast_getV
    (s s' s'' : ImplModule.State) (v : Nat) :
  ImplModule.getRule .mulStepFast s s' →
  ImplModule.getMethod s ⟨.getV, Footprint.arg0 v⟩ s'' →
  ∃ s''', ImplModule.getMethod s' ⟨.getV, Footprint.arg0 v⟩ s''' ∧
    ImplModule.getRule .mulStepFast s'' s''' := by
  intro hr hm
  dsimp [ImplModule, Module.getRule, Module.getMethod, ofRule, ofAVMethod0,
    ReachingStar.MultiplierImpl.rule_mulStepFast,
    ReachingStar.MultiplierImpl.meth_getV,
    ReachingStar.MultiplierImpl.meth_RDY_getV] at hr hm
  split at hr
  · rename_i hcond
    obtain ⟨-, -, -, hready⟩ := hm
    have hne : s.step ≠ ReachingStar.MultiplierImpl.width := by omega
    simp [hcond.1, hne] at hready
  · simp_all

/-- The refinement relation: an implementation state corresponds to a specification state when, once
busy, it has finished its computation and `prod` is the result.

Arguments:
* first argument: the implementation state.
* second argument: the specification state. -/
inductive flush : ImplModule.State → SpecModule.State → Prop where
/-- Relates a finished implementation state to the specification state with `result := prod` and the
same `busy`.

Arguments:
* `a`, `b`, `prod`, `carry`, `step`, `busy`: the fields of the implementation state. -/
| intro {a b prod carry step busy} :
    (busy = true → step = ReachingStar.MultiplierImpl.width) →
    flush
      { a := a, b := b, prod := prod, carry := carry, step := step, busy := busy }
      { result := prod, busy := busy }

/-! ## Indistinguishability -/

/-- From related states, a `put` of the implementation is a `put` of the specification.

Arguments:
* `i`, `i'`: the implementation states.
* `s`: the specification state.
* `v1`, `v2`: the operands.
* `v`: the return value.

Proof: The two guards agree on `busy`. -/
@[local grind →] theorem flush_indistinguishable_put
    (i i' : ImplModule.State) (s : SpecModule.State)
    (v1 v2 : BitVec ReachingStar.MultiplierImpl.width) (v : unit_) :
  flush i s →
  ImplModule.getMethod i ⟨.put, Footprint.arg2 v1 v2 v⟩ i' →
  ∃ s', SpecModule.getMethod s ⟨.put, Footprint.arg2 v1 v2 v⟩ s' := by
  intro hf hm
  cases hf
  dsimp [SpecModule, ImplModule, Module.getMethod, ofAVMethod2,
    ReachingStar.MultiplierSpec.meth_put,
    ReachingStar.MultiplierSpec.meth_RDY_put,
    ReachingStar.MultiplierImpl.meth_put,
    ReachingStar.MultiplierImpl.meth_RDY_put] at hm ⊢
  cases v
  first
    | (obtain ⟨-, -, -, -, -, hrdy⟩ := hm
       exact ⟨_, v1, v2, Unit_, rfl, rfl, hrdy⟩)
    | grind

/-- From related states, a `getA` of the implementation is a `getA` of the specification.

Arguments:
* `i`, `i'`: the implementation states.
* `s`: the specification state.
* `v`: the return value.

Proof: The guards agree, because a busy flushed state is finished. -/
@[local grind →] theorem flush_indistinguishable_getA
    (i i' : ImplModule.State) (s : SpecModule.State) (v : unit_) :
  flush i s →
  ImplModule.getMethod i ⟨.getA, Footprint.arg0 v⟩ i' →
  ∃ s', SpecModule.getMethod s ⟨.getA, Footprint.arg0 v⟩ s' := by
  intro hf hm
  cases hf
  dsimp [SpecModule, ImplModule, Module.getMethod, ofAVMethod0,
    ReachingStar.MultiplierSpec.meth_getA,
    ReachingStar.MultiplierSpec.meth_RDY_getA,
    ReachingStar.MultiplierImpl.meth_getA,
    ReachingStar.MultiplierImpl.meth_RDY_getA] at hm ⊢
  cases v
  grind

/-- From related states, a `getV` of the implementation is a `getV` of the specification.

Arguments:
* `i`, `i'`: the implementation states.
* `s`: the specification state.
* `v`: the return value.

Proof: The guards agree and `prod` is the result. -/
@[local grind →] theorem flush_indistinguishable_getV
    (i i' : ImplModule.State) (s : SpecModule.State) (v : Nat) :
  flush i s →
  ImplModule.getMethod i ⟨.getV, Footprint.arg0 v⟩ i' →
  ∃ s', SpecModule.getMethod s ⟨.getV, Footprint.arg0 v⟩ s' := by
  intro hf hm
  cases hf
  dsimp [SpecModule, ImplModule, Module.getMethod, ofAVMethod0,
    ReachingStar.MultiplierSpec.meth_getV,
    ReachingStar.MultiplierSpec.meth_RDY_getV,
    ReachingStar.MultiplierImpl.meth_getV,
    ReachingStar.MultiplierImpl.meth_RDY_getV] at hm ⊢
  grind

/-- The loop invariant of the iteration: `prod` holds the low part `lo` already computed, and `lo`
with what is left gives the result.

Arguments:
* `result`: the expected final product.
* `s`: the current implementation state. -/
private def mulInv (result : Nat) (s : ImplModule.State) : Prop :=
  ∃ lo,
    s.busy = true ∧
    s.step ≤ ReachingStar.MultiplierImpl.width ∧
    s.prod = lo * ReachingStar.MultiplierImpl.base ^
      (ReachingStar.MultiplierImpl.width - s.step) ∧
    lo < ReachingStar.MultiplierImpl.base ^ s.step ∧
    result =
      (lo + ReachingStar.MultiplierImpl.base ^ s.step *
        (s.carry + s.a * s.b)) % ReachingStar.MultiplierImpl.modulus ∧
    (s.a = 0 → lo = 0 ∧ s.carry = 0)

/-- `topPlace` is the weight `base ^ (width - 1)` of the most significant digit.

Proof: By computation. -/
private theorem topPlace_eq_pow :
    ReachingStar.MultiplierImpl.topPlace =
      ReachingStar.MultiplierImpl.base ^
        (ReachingStar.MultiplierImpl.width - 1) := by
  rfl

/-- One `mulStep` preserves the value `lo + base^k * (carry + a * b)` still to be accumulated.

Arguments:
* `a`, `b`, `carry`: the fields of the state.
* `lo`: the low part already computed.
* `k`: the current step.

Proof: Split `a * b` and the carry into their digit and quotient, then rearrange. -/
private theorem radix_value_step (a b carry lo k : Nat) :
    lo + (a * (b % ReachingStar.MultiplierImpl.base) + carry) %
          ReachingStar.MultiplierImpl.base *
          ReachingStar.MultiplierImpl.base ^ k +
        ReachingStar.MultiplierImpl.base ^ (k + 1) *
          ((a * (b % ReachingStar.MultiplierImpl.base) + carry) /
              ReachingStar.MultiplierImpl.base +
            a * (b / ReachingStar.MultiplierImpl.base)) =
      lo + ReachingStar.MultiplierImpl.base ^ k * (carry + a * b) := by
  calc
    _ = lo + ReachingStar.MultiplierImpl.base ^ k *
        ((a * (b % ReachingStar.MultiplierImpl.base) + carry) %
            ReachingStar.MultiplierImpl.base +
          ReachingStar.MultiplierImpl.base *
            ((a * (b % ReachingStar.MultiplierImpl.base) + carry) /
              ReachingStar.MultiplierImpl.base) +
          ReachingStar.MultiplierImpl.base * a *
            (b / ReachingStar.MultiplierImpl.base)) := by
          rw [pow_succ]
          ring
    _ = lo + ReachingStar.MultiplierImpl.base ^ k *
        (a * (b % ReachingStar.MultiplierImpl.base) + carry +
          ReachingStar.MultiplierImpl.base * a *
            (b / ReachingStar.MultiplierImpl.base)) := by
          rw [Nat.mod_add_div]
    _ = lo + ReachingStar.MultiplierImpl.base ^ k *
        (carry + a *
          (b % ReachingStar.MultiplierImpl.base +
            ReachingStar.MultiplierImpl.base *
              (b / ReachingStar.MultiplierImpl.base))) := by
          ring
    _ = lo + ReachingStar.MultiplierImpl.base ^ k * (carry + a * b) := by
          rw [Nat.mod_add_div]

/-- Shifting `prod` right and adding the new top digit keeps `prod = lo * base^(width - k)`.

Arguments:
* `lo`: the low part.
* `digit`: the new digit.
* `k`: the current step.
* `hk`: `k < width`.

Proof: Rewrite the powers of `base`, cancel the division by `base`, and rearrange. -/
private theorem radix_prod_step (lo digit k : Nat)
    (hk : k < ReachingStar.MultiplierImpl.width) :
    digit * ReachingStar.MultiplierImpl.topPlace +
        (lo * ReachingStar.MultiplierImpl.base ^
          (ReachingStar.MultiplierImpl.width - k)) /
          ReachingStar.MultiplierImpl.base =
      (lo + digit * ReachingStar.MultiplierImpl.base ^ k) *
        ReachingStar.MultiplierImpl.base ^
          (ReachingStar.MultiplierImpl.width - (k + 1)) := by
  have h₁ : ReachingStar.MultiplierImpl.width - k =
      (ReachingStar.MultiplierImpl.width - (k + 1)) + 1 := by omega
  have h₂ : ReachingStar.MultiplierImpl.width - 1 =
      k + (ReachingStar.MultiplierImpl.width - (k + 1)) := by omega
  rw [topPlace_eq_pow, h₁, h₂, pow_add, pow_succ]
  rw [show lo *
      (ReachingStar.MultiplierImpl.base ^
          (ReachingStar.MultiplierImpl.width - (k + 1)) *
        ReachingStar.MultiplierImpl.base) =
      (lo * ReachingStar.MultiplierImpl.base ^
          (ReachingStar.MultiplierImpl.width - (k + 1))) *
        ReachingStar.MultiplierImpl.base by
        simp [mul_assoc]]
  have hcancel :
      (lo * ReachingStar.MultiplierImpl.base ^
          (ReachingStar.MultiplierImpl.width - (k + 1))) *
          ReachingStar.MultiplierImpl.base /
          ReachingStar.MultiplierImpl.base =
        lo * ReachingStar.MultiplierImpl.base ^
          (ReachingStar.MultiplierImpl.width - (k + 1)) := by
    simp [ReachingStar.MultiplierImpl.base,
      ReachingStar.MultiplierParams.base]
  rw [hcancel]
  ring

/-- Adding a digit at position `k` keeps the low part below `base^(k + 1)`.

Arguments:
* `lo`: the low part.
* `digit`: the new digit.
* `k`: the position.
* `hlo`: `lo < base^k`.
* `hdigit`: `digit < base`.

Proof: By cases on the digit. -/
private theorem radix_lo_bound (lo digit k : Nat)
    (hlo : lo < ReachingStar.MultiplierImpl.base ^ k)
    (hdigit : digit < ReachingStar.MultiplierImpl.base) :
    lo + digit * ReachingStar.MultiplierImpl.base ^ k <
      ReachingStar.MultiplierImpl.base ^ (k + 1) := by
  simp only [ReachingStar.MultiplierImpl.base,
    ReachingStar.MultiplierParams.base] at hlo hdigit ⊢
  interval_cases digit <;> simp_all [pow_succ] <;> omega

/-- The loop invariant holds right after `put(v1, v2)`, for the result `v1 * v2 mod base^width`.

Arguments:
* `v1`, `v2`: the operands, as numbers.

Proof: Take `lo = 0`. -/
private theorem mulInv_initial (v1 v2 : Nat) :
    mulInv ((v1 * v2) % ReachingStar.MultiplierImpl.modulus)
      { a := v1, b := v2, prod := 0, carry := 0, step := 0, busy := true } := by
  refine ⟨0, rfl, by simp, ?_, by simp [ReachingStar.MultiplierImpl.base], ?_, ?_⟩
  · simp
  · simp [ReachingStar.MultiplierImpl.base]
  · intro h
    exact ⟨rfl, rfl⟩

/-- When the loop is done, the invariant gives `prod = result`.

Arguments:
* `hi`: the invariant.
* `hdone`: `step = width`.

Proof: At `step = width` the invariant reduces to `prod = lo = result`. -/
private theorem mulInv_done {result : Nat} {s : ImplModule.State}
    (hi : mulInv result s)
    (hdone : s.step = ReachingStar.MultiplierImpl.width) :
    s.prod = result := by
  obtain ⟨lo, -, -, hprod, hlo, hresult, -⟩ := hi
  rw [hdone] at hprod hlo hresult
  simp only [Nat.sub_self, pow_zero, mul_one] at hprod
  rw [hprod]
  have hresult' : result = lo := by
    simpa [ReachingStar.MultiplierImpl.modulus,
      Nat.mod_eq_of_lt hlo, Nat.add_mul_mod_self_left] using hresult
  exact hresult'.symm

/-- While the loop is not done, some rule fires and preserves the invariant.

Arguments:
* `hi`: the invariant.
* `hlt`: `step < width`.

Proof: If `a = 0` then `mulStepFast` fires and everything stays `0`; otherwise `mulStep` fires,
and the `radix_*` lemmas give the invariant for the next state. -/
private theorem mulInv_step {result : Nat} {s : ImplModule.State}
    (hi : mulInv result s)
    (hlt : s.step < ReachingStar.MultiplierImpl.width) :
    ∃ s', ImplModule.getARule s s' ∧ mulInv result s' := by
  obtain ⟨lo, hbusy, hle, hprod, hlo, hresult, hzero⟩ := hi
  by_cases ha : s.a = 0

  · let s' : ImplModule.State :=
      (ReachingStar.MultiplierImpl.rule_mulStepFast s).2

    have hs_a : s'.a = s.a := by
      simp [s', ReachingStar.MultiplierImpl.rule_mulStepFast,
        hbusy, ha, hlt]
    have hs_prod : s'.prod = s.a := by
      simp [s', ReachingStar.MultiplierImpl.rule_mulStepFast,
        hbusy, ha, hlt]
    have hs_carry : s'.carry = s.carry := by
      simp [s', ReachingStar.MultiplierImpl.rule_mulStepFast,
        hbusy, ha, hlt]
    have hs_step : s'.step = ReachingStar.MultiplierImpl.width := by
      simp [s', ReachingStar.MultiplierImpl.rule_mulStepFast,
        hbusy, ha, hlt]
    have hs_busy : s'.busy = s.busy := by
      simp [s', ReachingStar.MultiplierImpl.rule_mulStepFast,
        hbusy, ha, hlt]

    refine ⟨s', ?_, ?_⟩

    · refine ⟨.mulStepFast, ?_⟩
      dsimp [ImplModule, Module.getRule, ofRule, s']
      simp [ReachingStar.MultiplierImpl.rule_mulStepFast,
        hbusy, ha, hlt]

    · obtain ⟨hlo0, hcarry0⟩ := hzero ha
      have hresult0 : result = 0 := by
        simpa [ha, hlo0, hcarry0] using hresult

      refine ⟨0, ?_, ?_, ?_, ?_, ?_, ?_⟩

      · rw [hs_busy]
        exact hbusy
      · rw [hs_step]
      · rw [hs_prod, hs_step, ha]
        simp
      · rw [hs_step]
        norm_num [ReachingStar.MultiplierImpl.base,
          ReachingStar.MultiplierImpl.width,
          ReachingStar.MultiplierParams.base,
          ReachingStar.MultiplierParams.width]
      · rw [hresult0, hs_step, hs_carry, hs_a, ha]
        simp [hcarry0]
      · intro _
        constructor
        · rfl
        · rw [hs_carry]
          exact hcarry0

  · let digit := ReachingStar.MultiplierImpl.stepSum s %
      ReachingStar.MultiplierImpl.base
    let lo' := lo + digit * ReachingStar.MultiplierImpl.base ^ s.step
    let s' : ImplModule.State :=
      (ReachingStar.MultiplierImpl.rule_mulStep s).2

    have hs_a : s'.a = s.a := by
      simp [s', ReachingStar.MultiplierImpl.rule_mulStep,
        hbusy, ha, hlt]
    have hs_b : s'.b = s.b / ReachingStar.MultiplierImpl.base := by
      simp [s', ReachingStar.MultiplierImpl.rule_mulStep,
        hbusy, ha, hlt]
    have hs_prod :
        s'.prod =
          (ReachingStar.MultiplierImpl.stepSum s %
              ReachingStar.MultiplierImpl.base) *
              ReachingStar.MultiplierImpl.topPlace +
            s.prod / ReachingStar.MultiplierImpl.base := by
      simp [s', ReachingStar.MultiplierImpl.rule_mulStep,
        hbusy, ha, hlt]
    have hs_carry :
        s'.carry = ReachingStar.MultiplierImpl.stepSum s /
          ReachingStar.MultiplierImpl.base := by
      simp [s', ReachingStar.MultiplierImpl.rule_mulStep,
        hbusy, ha, hlt]
    have hs_step : s'.step = s.step + 1 := by
      simp [s', ReachingStar.MultiplierImpl.rule_mulStep,
        hbusy, ha, hlt]
    have hs_busy : s'.busy = s.busy := by
      simp [s', ReachingStar.MultiplierImpl.rule_mulStep,
        hbusy, ha, hlt]

    refine ⟨s', ?_, ?_⟩

    · refine ⟨.mulStep, ?_⟩
      dsimp [ImplModule, Module.getRule, ofRule, s']
      simp [ReachingStar.MultiplierImpl.rule_mulStep,
        hbusy, ha, hlt]

    · refine ⟨lo', ?_, ?_, ?_, ?_, ?_, ?_⟩

      · rw [hs_busy]
        exact hbusy
      · rw [hs_step]
        omega
      · rw [hs_prod, hs_step]
        dsimp [lo', digit]
        rw [hprod]
        exact radix_prod_step lo
          (ReachingStar.MultiplierImpl.stepSum s %
            ReachingStar.MultiplierImpl.base)
          s.step hlt
      · rw [hs_step]
        dsimp [lo', digit]
        exact radix_lo_bound lo
          (ReachingStar.MultiplierImpl.stepSum s %
            ReachingStar.MultiplierImpl.base)
          s.step hlo
          (Nat.mod_lt _ (by
            norm_num [ReachingStar.MultiplierImpl.base,
              ReachingStar.MultiplierParams.base]))
      · rw [hs_a, hs_b, hs_carry, hs_step]
        dsimp [lo', digit]
        rw [hresult]
        apply congrArg
          (fun x => x % ReachingStar.MultiplierImpl.modulus)
        simpa [ReachingStar.MultiplierImpl.stepSum,
          ReachingStar.MultiplierImpl.selected,
          ReachingStar.MultiplierImpl.topPlace] using
          (radix_value_step s.a s.b s.carry lo s.step).symm
      · intro ha'
        rw [hs_a] at ha'
        exact (ha ha').elim

/-- Every rule strictly decreases `width - step`.

Arguments:
* `hr`: the rule step.

Proof: By cases on the rule, using its guard `step < width`. -/
private theorem rule_measure_decreases {s s' : ImplModule.State}
    (hr : ImplModule.getARule s s') :
    ReachingStar.MultiplierImpl.width - s'.step <
      ReachingStar.MultiplierImpl.width - s.step := by
  rcases ImplModule.get_rule_cases hr with hr | hr
  · dsimp [ImplModule, Module.getRule, ofRule,
      ReachingStar.MultiplierImpl.rule_mulStep] at hr
    split at hr
    · rename_i hcond
      obtain ⟨-, -, hlt⟩ := hcond
      injection hr with _ hstate
      subst s'
      dsimp
      omega
    · simp_all
  · dsimp [ImplModule, Module.getRule, ofRule,
      ReachingStar.MultiplierImpl.rule_mulStepFast] at hr
    split at hr
    · rename_i hcond
      obtain ⟨-, -, hlt⟩ := hcond
      injection hr with _ hstate
      subst s'
      dsimp
      omega
    · simp_all

/-- From a state with the invariant, rules reach a finished state that still has it.

Arguments:
* `hi`: the invariant.

Proof: By strong induction on `width - step`, firing `mulInv_step` until `step = width`. -/
private theorem mulInv_reaches_done {result : Nat} {s : ImplModule.State}
    (hi : mulInv result s) :
    ∃ t, Relation.ReflTransGen ImplModule.getARule s t ∧
      t.step = ReachingStar.MultiplierImpl.width ∧ mulInv result t := by
  let P : Nat → Prop := fun n =>
    ∀ u : ImplModule.State,
      ReachingStar.MultiplierImpl.width - u.step = n →
      mulInv result u →
      ∃ t, Relation.ReflTransGen ImplModule.getARule u t ∧
        t.step = ReachingStar.MultiplierImpl.width ∧ mulInv result t
  have hP : ∀ n, P n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        dsimp [P]
        intro u hmeasure hiu
        have hiu_copy := hiu
        obtain ⟨-, -, hle, -, -, -, -⟩ := hiu_copy
        by_cases hdone : u.step = ReachingStar.MultiplierImpl.width
        · exact ⟨u, Relation.ReflTransGen.refl, hdone, hiu⟩
        · have hlt : u.step < ReachingStar.MultiplierImpl.width := by omega
          obtain ⟨u₁, hu₁, hi₁⟩ := mulInv_step hiu hlt
          have hdec : ReachingStar.MultiplierImpl.width - u₁.step < n := by
            rw [← hmeasure]
            exact rule_measure_decreases hu₁
          obtain ⟨t, hstar, ht, hit⟩ :=
            ih (ReachingStar.MultiplierImpl.width - u₁.step) hdec u₁ rfl hi₁
          exact ⟨t, Relation.ReflTransGen.head hu₁ hstar, ht, hit⟩
  exact hP (ReachingStar.MultiplierImpl.width - s.step) s rfl hi

/-! ## Reaching a flushed state again -/

/-- After a matched `put`, the implementation reaches a flushed state related to the new
specification state.

Arguments:
* `i`, `i'`: the implementation states.
* `s`, `s'`: the specification states.
* `v1`, `v2`: the operands.
* `v`: the return value.

Proof: Run the rules from the state after `put` with `mulInv_initial` and `mulInv_reaches_done`;
`mulInv_done` shows that `prod` is the product. -/
@[local grind →] theorem reach_flush_again_put
    (i i' : ImplModule.State) (s s' : SpecModule.State)
    (v1 v2 : BitVec ReachingStar.MultiplierImpl.width) (v : unit_) :
  flush i s →
  ImplModule.getMethod i ⟨.put, Footprint.arg2 v1 v2 v⟩ i' →
  SpecModule.getMethod s ⟨.put, Footprint.arg2 v1 v2 v⟩ s' →
  ∃ i'', Relation.ReflTransGen ImplModule.getARule i' i'' ∧ flush i'' s' := by
  intro hf hm hs
  dsimp [SpecModule, ImplModule, Module.getMethod, ofAVMethod2,
    ReachingStar.MultiplierSpec.meth_put,
    ReachingStar.MultiplierSpec.meth_RDY_put,
    ReachingStar.MultiplierImpl.meth_put,
    ReachingStar.MultiplierImpl.meth_RDY_put] at hm hs
  have key : ∀ x y : Nat, ∃ t,
      Relation.ReflTransGen ImplModule.getARule
        ({ a := x, b := y, prod := 0, carry := 0, step := 0, busy := true } :
          ReachingStar.MultiplierImpl.State) t ∧
      flush t
        ({ result := (x * y) % ReachingStar.MultiplierSpec.modulus, busy := true } :
          ReachingStar.MultiplierSpec.State) := by
    intro x y
    obtain ⟨t, hstar, hstep, hinv⟩ := mulInv_reaches_done (mulInv_initial x y)
    have hprod := mulInv_done hinv hstep
    refine ⟨t, hstar, ?_⟩
    have hbusy : t.busy = true := by
      obtain ⟨-, hb, -⟩ := hinv
      exact hb
    rw [show ReachingStar.MultiplierSpec.modulus =
      ReachingStar.MultiplierImpl.modulus by rfl]
    rw [← hprod, ← hbusy]
    exact flush.intro (by intro; exact hstep)
  obtain ⟨iw1, iw2, iv, hm_action, hm_fp, -⟩ := hm
  cases iv
  cases v
  cases hm_fp
  obtain ⟨sw1, sw2, sv, hs_action, hs_fp, -⟩ := hs
  cases sv
  cases hs_fp
  injection hm_action with _ hm_state
  injection hs_action with _ hs_state
  rw [← hm_state, ← hs_state]
  exact key _ _

/-- After a matched `getA`, the implementation is flushed again, related to the new specification
state.

Arguments:
* `i`, `i'`: the implementation states.
* `s`, `s'`: the specification states.
* `v`: the return value.

Proof: `getA` clears `busy` on both sides, so no rule is needed. -/
@[local grind →] theorem reach_flush_again_getA
    (i i' : ImplModule.State) (s s' : SpecModule.State) (v : unit_) :
  flush i s →
  ImplModule.getMethod i ⟨.getA, Footprint.arg0 v⟩ i' →
  SpecModule.getMethod s ⟨.getA, Footprint.arg0 v⟩ s' →
  ∃ i'', Relation.ReflTransGen ImplModule.getARule i' i'' ∧ flush i'' s' := by
  intro hf hm hs
  cases hf with
  | intro hcond =>
      dsimp [SpecModule, ImplModule, Module.getMethod, ofAVMethod0,
        ReachingStar.MultiplierSpec.meth_getA,
        ReachingStar.MultiplierSpec.meth_RDY_getA,
        ReachingStar.MultiplierImpl.meth_getA,
        ReachingStar.MultiplierImpl.meth_RDY_getA] at hm hs
      obtain ⟨iv, hm_action, hm_fp, -⟩ := hm
      obtain ⟨sv, hs_action, hs_fp, -⟩ := hs
      cases iv
      cases sv
      cases v
      cases hm_fp
      cases hs_fp
      injection hm_action with _ hm_state
      injection hs_action with _ hs_state
      refine ⟨i', Relation.ReflTransGen.refl, ?_⟩
      rw [← hm_state, ← hs_state]
      exact flush.intro (by simp)

/-- After a matched `getV`, the implementation is flushed again, related to the new specification
state.

Arguments:
* `i`, `i'`: the implementation states.
* `s`, `s'`: the specification states.
* `v`: the return value.

Proof: `getV` changes neither state. -/
@[local grind →] theorem reach_flush_again_getV
    (i i' : ImplModule.State) (s s' : SpecModule.State) (v : Nat) :
  flush i s →
  ImplModule.getMethod i ⟨.getV, Footprint.arg0 v⟩ i' →
  SpecModule.getMethod s ⟨.getV, Footprint.arg0 v⟩ s' →
  ∃ i'', Relation.ReflTransGen ImplModule.getARule i' i'' ∧ flush i'' s' := by
  intro hf hm hs
  cases hf with
  | intro hcond =>
      dsimp [SpecModule, ImplModule, Module.getMethod, ofAVMethod0,
        ReachingStar.MultiplierSpec.meth_getV,
        ReachingStar.MultiplierSpec.meth_RDY_getV,
        ReachingStar.MultiplierImpl.meth_getV,
        ReachingStar.MultiplierImpl.meth_RDY_getV] at hm hs
      obtain ⟨wm, hm_action, hm_fp, -⟩ := hm
      obtain ⟨ws, hs_action, hs_fp, -⟩ := hs
      cases hm_fp
      cases hs_fp
      injection hm_action with _ hm_state
      injection hs_action with _ hs_state
      refine ⟨i', Relation.ReflTransGen.refl, ?_⟩
      rw [← hm_state, ← hs_state]
      exact flush.intro hcond

/-- From a flushed state `mulStep` cannot fire, so `flush` is preserved.

Arguments:
* `i`, `i'`: the implementation states.
* `s`: the specification state.

Proof: A busy flushed state has `step = width`, against the guard. -/
@[local grind →] theorem flush_reaches_flush_mulStep
    (i i' : ImplModule.State) (s : SpecModule.State) :
  flush i s → ImplModule.getRule .mulStep i i' → flush i' s := by
  intro hf hr
  cases hf with
  | intro hdone =>
      dsimp [ImplModule, Module.getRule, ofRule,
        ReachingStar.MultiplierImpl.rule_mulStep] at hr
      split at hr
      · rename_i hcond
        have := hdone hcond.1
        omega
      · simp_all

/-- From a flushed state `mulStepFast` cannot fire, so `flush` is preserved.

Arguments:
* `i`, `i'`: the implementation states.
* `s`: the specification state.

Proof: A busy flushed state has `step = width`, against the guard. -/
@[local grind →] theorem flush_reaches_flush_mulStepFast
    (i i' : ImplModule.State) (s : SpecModule.State) :
  flush i s → ImplModule.getRule .mulStepFast i i' → flush i' s := by
  intro hf hr
  cases hf with
  | intro hdone =>
      dsimp [ImplModule, Module.getRule, ofRule,
        ReachingStar.MultiplierImpl.rule_mulStepFast] at hr
      split at hr
      · rename_i hcond
        have := hdone hcond.1
        omega
      · simp_all

/-- The rules of the implementation always terminate.

Proof: By strong induction on `width - step`, which every rule decreases. -/
theorem rules_strongly_normalising : strongly_normalising ImplModule.getARule := by
  intro s
  let P : Nat → Prop := fun n =>
    ∀ u : ImplModule.State,
      ReachingStar.MultiplierImpl.width - u.step = n →
      strongly_normalising' ImplModule.getARule u
  have hP : ∀ n, P n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        dsimp [P]
        intro u hmeasure
        apply strongly_normalising'.step
        intro u' hr
        have hdec : ReachingStar.MultiplierImpl.width - u'.step < n := by
          rw [← hmeasure]
          exact rule_measure_decreases hr
        exact ih (ReachingStar.MultiplierImpl.width - u'.step) hdec u' rfl
  exact hP (ReachingStar.MultiplierImpl.width - s.step) s rfl

attribute [local grind →] commutes_weakly' Module.getARule relation_method relation_flush_method'
attribute [grind cases] Event

/-- The multiplier as a structured refinement of `SpecModule` by `ImplModule`. -/
def multiplier_refinement : StructuredRefinement where
  Method := Method
  Rule := Rule
  spec := SpecModule
  impl := ImplModule
  flushed := flush
  rules_strongly_normalising := rules_strongly_normalising

/-! ## Initial states

`StructuredRefinement` has no obligation about initial states: Star checks them separately, with
`initial_refinement`, which asks every initial implementation state to be related by
`φ_ind flushed impl.getARule` to some initial specification state. With both modules idle, the two
initial states are directly flushed: no rule step is needed. -/

/-- The initial states of `ImplModule` and `SpecModule` are related by `φ_ind flush`. This is the
statement of Star's `initial_refinement` for `multiplier_refinement`.

Proof: The idle implementation state is flushed with `{ result := 0, busy := false }`: it is not
busy, so `flush.intro` has nothing to check. -/
theorem multiplier_initial_refinement :
    ∀ i, ImplModule.init i →
      ∃ s, SpecModule.init s ∧ φ_ind flush ImplModule.getARule i s := by
  intro i h
  have hi : i = ReachingStar.MultiplierImpl.idle_state := h
  subst hi
  exact ⟨{ result := 0, busy := false }, rfl,
    φ_ind.base _ _ (flush.intro (by intro hb; cases hb))⟩

/- With the public `lean-star` API (`initial_refinement sr implInit specInit` and
`trace_inclusion_of_initial_refinement` in `Star/Evaluation/Allocator/Basic.lean`), trace inclusion
follows in one line. Uncomment it if your version of Star has the same signatures:

theorem multiplier_trace_inclusion :
    trace_inclusion multiplier_refinement ImplModule.init SpecModule.init :=
  trace_inclusion_of_initial_refinement multiplier_refinement multiplier_initial_refinement
-/

/-! ## Equivalence from the idle initial state

Both modules start idle (`busy = false`). The proof is a weak bisimulation built from two
simulations, one per direction, in the style of `weakBisimu`. -/

/-- The rules are deterministic: two rule steps from one state end in the same state.

Arguments:
* `h₁`, `h₂`: the two rule steps from `s`.

Proof: The same rule is deterministic; `mulStep` and `mulStepFast` are never both enabled, because
their guards need `a ≠ 0` and `a = 0`. -/
private theorem getARule_deterministic {s s₁ s₂ : ImplModule.State}
    (h₁ : ImplModule.getARule s s₁) (h₂ : ImplModule.getARule s s₂) : s₁ = s₂ := by
  rcases ImplModule.get_rule_cases h₁ with hr₁ | hr₁ <;>
    rcases ImplModule.get_rule_cases h₂ with hr₂ | hr₂
  · -- mulStep, mulStep
    dsimp [ImplModule, Module.getRule, ofRule,
      ReachingStar.MultiplierImpl.rule_mulStep] at hr₁ hr₂
    split at hr₁
    · split at hr₂
      · injection hr₁ with _ hs₁
        injection hr₂ with _ hs₂
        rw [← hs₁, ← hs₂]
      · contradiction
    · simp at hr₁
  · -- mulStep, mulStepFast
    dsimp [ImplModule, Module.getRule, ofRule,
      ReachingStar.MultiplierImpl.rule_mulStep,
      ReachingStar.MultiplierImpl.rule_mulStepFast] at hr₁ hr₂
    split at hr₁
    · rename_i hn
      split at hr₂
      · rename_i hf
        exact (hn.2.1 hf.2.1).elim
      · simp at hr₂
    · simp at hr₁
  · -- mulStepFast, mulStep
    dsimp [ImplModule, Module.getRule, ofRule,
      ReachingStar.MultiplierImpl.rule_mulStepFast,
      ReachingStar.MultiplierImpl.rule_mulStep] at hr₁ hr₂
    split at hr₁
    · rename_i hf
      split at hr₂
      · rename_i hn
        exact (hn.2.1 hf.2.1).elim
      · simp at hr₂
    · simp at hr₁
  · -- mulStepFast, mulStepFast
    dsimp [ImplModule, Module.getRule, ofRule,
      ReachingStar.MultiplierImpl.rule_mulStepFast] at hr₁ hr₂
    split at hr₁
    · split at hr₂
      · injection hr₁ with _ hs₁
        injection hr₂ with _ hs₂
        rw [← hs₁, ← hs₂]
      · contradiction
    · simp at hr₁

/-- A rule only fires in a busy state.

Arguments:
* `hr`: the rule step.

Proof: Both guards start with `busy`. -/
private theorem rule_needs_busy {i i' : ImplModule.State}
    (hr : ImplModule.getARule i i') : i.busy = true := by
  rcases ImplModule.get_rule_cases hr with hr | hr
  · dsimp [ImplModule, Module.getRule, ofRule,
      ReachingStar.MultiplierImpl.rule_mulStep] at hr
    split at hr
    · rename_i hcond
      exact hcond.1
    · simp_all
  · dsimp [ImplModule, Module.getRule, ofRule,
      ReachingStar.MultiplierImpl.rule_mulStepFast] at hr
    split at hr
    · rename_i hcond
      exact hcond.1
    · simp_all

/-- Every rule step preserves the loop invariant.

Arguments:
* `hi`: the invariant before the step.
* `hr`: the rule step.

Proof: The step needs `step < width`, so `mulInv_step` gives a rule step that keeps the invariant;
by determinism it is this step. -/
private theorem mulInv_rule_preserved {result : Nat} {s s' : ImplModule.State}
    (hi : mulInv result s) (hr : ImplModule.getARule s s') : mulInv result s' := by
  have hlt : s.step < ReachingStar.MultiplierImpl.width := by
    have := rule_measure_decreases hr
    omega
  obtain ⟨s'', hr'', hi''⟩ := mulInv_step hi hlt
  rw [getARule_deterministic hr hr'']
  exact hi''

/-- The forward relation, for `ImplModule` simulated by `SpecModule`: `busy` agrees, and while busy
the implementation satisfies the loop invariant for the specification's result.

Arguments:
* `i`: the implementation state.
* `s`: the specification state. -/
private def implSpecRel (i : ImplModule.State) (s : SpecModule.State) : Prop :=
  i.busy = s.busy ∧ (i.busy = true → mulInv s.result i)

/-- The backward relation, for `SpecModule` simulated by `ImplModule`: `busy` agrees, and while busy
the implementation has finished and holds the specification's result.

Arguments:
* `s`: the specification state.
* `i`: the implementation state. -/
private def specImplRel (s : SpecModule.State) (i : ImplModule.State) : Prop :=
  i.busy = s.busy ∧
    (i.busy = true → i.step = ReachingStar.MultiplierImpl.width ∧ i.prod = s.result)

/-- `ImplModule` and `SpecModule` are equivalent, both starting idle.

Proof:
* Forward (`implSpecRel`): a rule step needs `busy` and keeps `mulInv` (`mulInv_rule_preserved`),
  and the specification stays put. `put` starts the invariant (`mulInv_initial`). `getV` is ready
  only at `step = width`, where `mulInv_done` gives `prod = result`.
* Backward (`specImplRel`): the specification has no rules. After `put`, the implementation runs
  its rules to the end (`mulInv_reaches_done`), so it is finished with `prod = result`. `getA` and
  `getV` are then ready on both sides. -/
theorem multiplier_equivalence : equivalence ImplModule SpecModule := by
  constructor
  -- ImplModule is simulated by SpecModule
  · unfold simulation
    refine ⟨implSpecRel, ?_, ?_, ?_⟩
    -- initial states: both idle
    · intro i h
      refine ⟨{ result := 0, busy := false }, rfl, ?_⟩
      have hi : i = ReachingStar.MultiplierImpl.idle_state := h
      subst hi
      exact ⟨rfl, fun h => by simp [ReachingStar.MultiplierImpl.idle_state] at h⟩
    -- rule steps: the specification does not move
    · rintro i i' s hr ⟨hbusy, hinv⟩
      have hib : i.busy = true := rule_needs_busy hr
      have hinv' : mulInv s.result i' := mulInv_rule_preserved (hinv hib) hr
      have hb' : i'.busy = true := by
        obtain ⟨_, hb', -⟩ := hinv'
        exact hb'
      exact ⟨s, Relation.ReflTransGen.refl, hb'.trans (hib.symm.trans hbusy), fun _ => hinv'⟩
    -- method steps
    · rintro i ⟨name, fp⟩ i' s hm ⟨hbusy, hinv⟩
      cases name
      · -- put
        obtain ⟨v1, v2, v, hact, rfl, hrdy⟩ := hm
        have hi' : i' = ReachingStar.MultiplierImpl.init_state v1 v2 :=
          (congrArg (fun r => r.avAction_) hact).symm
        have hnb : i.busy = false := by
          cases h : i.busy
          · rfl
          · simp [ReachingStar.MultiplierImpl.meth_RDY_put, h] at hrdy
        subst hi'
        cases v
        refine ⟨{ result := (v1.toNat * v2.toNat) % ReachingStar.MultiplierSpec.modulus,
                  busy := true },
                { result := (v1.toNat * v2.toNat) % ReachingStar.MultiplierSpec.modulus,
                  busy := true },
                ⟨v1, v2, Unit_, rfl, rfl, ?_⟩, Relation.ReflTransGen.refl,
                rfl, fun _ => mulInv_initial v1.toNat v2.toNat⟩
        simp [ReachingStar.MultiplierSpec.meth_RDY_put, ← hbusy, hnb]
      · -- getA
        obtain ⟨v, hact, rfl, hrdy⟩ := hm
        have hi' : i' = { i with busy := false } :=
          (congrArg (fun r => r.avAction_) hact).symm
        have hib : i.busy = true := by
          cases h : i.busy
          · simp [ReachingStar.MultiplierImpl.meth_RDY_getA, h] at hrdy
          · rfl
        subst hi'
        cases v
        refine ⟨{ s with busy := false }, { s with busy := false },
                ⟨Unit_, rfl, rfl, ?_⟩, Relation.ReflTransGen.refl,
                rfl, fun h => by simp at h⟩
        simp [ReachingStar.MultiplierSpec.meth_RDY_getA, ← hbusy, hib]
      · -- getV
        obtain ⟨v, hact, rfl, hrdy⟩ := hm
        have hv : i.prod = v := congrArg (fun r => r.avValue_) hact
        have hi' : i' = i := (congrArg (fun r => r.avAction_) hact).symm
        rw [hi']
        have hib : i.busy = true ∧ i.step = ReachingStar.MultiplierImpl.width := by
          unfold ReachingStar.MultiplierImpl.meth_RDY_getV at hrdy
          split at hrdy
          · assumption
          · simp at hrdy
        have hprod : i.prod = s.result := mulInv_done (hinv hib.1) hib.2
        refine ⟨s, s, ⟨v, ?_, rfl, ?_⟩, Relation.ReflTransGen.refl, hbusy, hinv⟩
        · simp only [ReachingStar.MultiplierSpec.meth_getV, ← hv, hprod]
        · simp [ReachingStar.MultiplierSpec.meth_RDY_getV, ← hbusy, hib.1]
  -- SpecModule is simulated by ImplModule
  · unfold simulation
    refine ⟨specImplRel, ?_, ?_, ?_⟩
    -- initial states: both idle
    · intro s h
      have hs : s = { result := 0, busy := false } := h
      subst hs
      exact ⟨ReachingStar.MultiplierImpl.idle_state, rfl, rfl,
        fun h => by simp [ReachingStar.MultiplierImpl.idle_state] at h⟩
    -- the specification has no rules
    · intro s s' i hs _
      rcases hs with ⟨r, _⟩
      cases r
    -- method steps
    · rintro s ⟨name, fp⟩ s' i hm ⟨hbusy, hfin⟩
      cases name
      · -- put: the implementation runs its rules to the end after `put`
        obtain ⟨v1, v2, v, hact, rfl, hrdy⟩ := hm
        have hs' : s' = { result := (v1.toNat * v2.toNat) % ReachingStar.MultiplierSpec.modulus,
                          busy := true } :=
          (congrArg (fun r => r.avAction_) hact).symm
        have hsb : s.busy = false := by
          cases h : s.busy
          · rfl
          · simp [ReachingStar.MultiplierSpec.meth_RDY_put, h] at hrdy
        subst hs'
        cases v
        obtain ⟨t, hrun, hdone, hinv⟩ := mulInv_reaches_done (mulInv_initial v1.toNat v2.toNat)
        refine ⟨ReachingStar.MultiplierImpl.init_state v1 v2, t,
                ⟨v1, v2, Unit_, rfl, rfl, ?_⟩, hrun,
                ?_, fun _ => ⟨hdone, mulInv_done hinv hdone⟩⟩
        · simp [ReachingStar.MultiplierImpl.meth_RDY_put, hbusy, hsb]
        · obtain ⟨_, hb, -⟩ := hinv
          exact hb
      · -- getA
        obtain ⟨v, hact, rfl, hrdy⟩ := hm
        have hs' : s' = { s with busy := false } :=
          (congrArg (fun r => r.avAction_) hact).symm
        have hsb : s.busy = true := by
          cases h : s.busy
          · simp [ReachingStar.MultiplierSpec.meth_RDY_getA, h] at hrdy
          · rfl
        subst hs'
        cases v
        have hib : i.busy = true := hbusy.trans hsb
        have hdone : i.step = ReachingStar.MultiplierImpl.width := (hfin hib).1
        refine ⟨{ i with busy := false }, { i with busy := false },
                ⟨Unit_, rfl, rfl, ?_⟩, Relation.ReflTransGen.refl,
                rfl, fun h => by simp at h⟩
        simp [ReachingStar.MultiplierImpl.meth_RDY_getA, hib, hdone]
      · -- getV
        obtain ⟨v, hact, rfl, hrdy⟩ := hm
        have hv : s.result = v := congrArg (fun r => r.avValue_) hact
        have hs' : s' = s := (congrArg (fun r => r.avAction_) hact).symm
        rw [hs']
        have hsb : s.busy = true := by
          cases h : s.busy
          · simp [ReachingStar.MultiplierSpec.meth_RDY_getV, h] at hrdy
          · rfl
        have hib : i.busy = true := hbusy.trans hsb
        obtain ⟨hdone, hprod⟩ := hfin hib
        refine ⟨i, i, ⟨v, ?_, rfl, ?_⟩, Relation.ReflTransGen.refl, hbusy, hfin⟩
        · simp only [ReachingStar.MultiplierImpl.meth_getV, hprod, hv]
        · simp [ReachingStar.MultiplierImpl.meth_RDY_getV, hib, hdone]

------------OKAY UNTIL HERE-------------------------

end ReachingStar.Bluespec.Multiplier
