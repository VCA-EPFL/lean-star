import ReachingStar.Observer
import ReachingStar.TaintLogic
import ReachingStar.Contract
import Mathlib.Order.Lattice
import Mathlib.Order.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# File 12 (example): the multiplier

The Bluespec multiplier, with the framework of files 1–10.

1. **State.** The specification (`SpecModule`, one step) and the iterative implementation
   (`ImplModule`, base `2`, width `8`: `mulStepFast` when `a = 0`, eight `mulStep` otherwise), and
   the variants `ImplOf val` (whatever `getV` returns) and `ConstImpl`.
2. **The tainted state.** The six registers `Reg` and their functional and timing taints: the
   general tainted state of file 7 (`TaintStore L Reg 2`, `TaintedConfig`), the taint transformers,
   and the tainted module `TaintModule`. Every step `e` propagates taint in the order of file 7,
   `collect_e < e < propagate_e` (`collect_mulStep`, `propagate_mulStep`, `taint_mulStep`, …;
   `taintRule_eq_propagate`, `taintMethod_eq_propagate`), and `TaintModuleOrdered` runs every step as
   one cycle of the three (`ordered_rules_iff`, `ordered_methods_iff`).
3. **Labels and their levels.** The labels `put(a, b)`, `getA`, `getV`, the policy `multPolicy`
   (transitions and results at `⊥`, operands at `ℓa`, `ℓb`), the indices `MultIdx`, and what `↓F`
   and `↓T` see of each label.
4. **Correctness** (`multiplier_equivalence`), kept as verified, up to `OKAY UNTIL HERE`.
5. **Properties.**
   - 5.1 As modules, the specification and the implementation are equivalent in Milner's sense and
     not in the weak or strong sense (`multiplier_equivalenceHat`, `multiplier_not_equivalence`,
     `multiplier_not_strongEquivalence`). The constant multiplier is equivalent to its
     specification (`const_equivalence`, Star's; `const_equivalenceHat`, Milner's), and
     `ImplModule` to no multiplier that always returns the same value
     (`impl_not_equivalence_implOf`, `impl_not_equivalenceHat_implOf`).
   - 5.2 The taint does not change correctness (`taint_correct`).
   - 5.3 The multiplier is not FNI when `o` does not see `a` (`mult_not_FNI`, `mult_not_NFI`).
   - 5.4 A taint that leaks nothing gives `TFNI`, hence `FNI` and `NFI` (`taint_TFNI`, `taint_FNI`,
     `taint_NFI_mult`); contraposed, not FNI means a reachable leak (`leak_of_not_FNI`).
   - 5.6 The functional properties on ORAAT: `TFNI`, `FNI`, `FNIHat` hold iff `o` sees both
     operands (`mult_TFNI`, `mult_not_FNIHat`, …).
   - 5.6.1 `TNI` (Definition 4, cycle-accurate): low equivalence under reachable taints matches every
     transition by one of the same name (`taint_stepBisimT`), so `ImplOf val` is `TNI` for every
     schedule when no reachable taint leaks in timing (`taint_TNI`, `mult_TNI` when `o` sees `a`,
     `const_TNIN`); when `o` does not see `a`, no `ImplOf val` is `TNI` for the schedule `multSched`
     (`implOf_not_TNI`, `const_not_TNI`, `mult_not_TNI`). The classification (`mult_classification`,
     `mult_classificationN`): `TNI` for `multSched` iff `o` sees `a`.
   - 5.7 Contracts for the multiplier (file 10): timing as contract satisfaction.
   - 5.9 Executable taint runs: the taint tracking on concrete calls (`runRule`, `runMethod`,
     `Reachable`, `programP`), computed in the three-level chain `Fin 3`: with `a` at the top the
     value of `getV` is at the top (`not_untainted`).
   - 5.10 The taint logic of file 7: the multiplier's taints as a `TaintLogic` (`multTaint`), with
     the same reachable taints (`multTaint_reach_iff`), untainted exactly when no reachable taint
     leaks (`multTaint_untainted_iff`), and sound (`multTaint_sound`); FNTI by the generic chain
     (`taint_TFNI_of_logic`). The taints are ordered (`Taint.le_iff`), the transformers and sinks
     are monotone (`taintRule_mono`, `taintMethod_mono`, `guardLevel_mono`), so a stronger policy
     respects a weaker one: untainted with operands at `ℓa' ≥ ℓa`, `ℓb' ≥ ℓb` gives FNTI at `ℓa`,
     `ℓb` (`multFamily_mono`, `taint_TFNI_of_stronger`).
-/

/-! ## Part 1. State: the specification and the implementation -/

section StateOfMultiplier

/-!
### The multiplier: specification and implementation

The one declaration of the multiplier, used by every other file.

* `MultiplierParams`: the base and the width.
* `MultiplierSpec`: the specification state `(result, busy)` and its methods.
* `MultiplierImpl`: the implementation state `(a, b, prod, carry, step, busy)`, the named states
  (`idle_state`, `init_state`, `def_state`, `doneFast`), its methods and its two rules.
* `Method`, `Rule`, `SpecModule`, `ImplModule`.
* Variants: `ImplOf val` is `ImplModule` with `getV` returning `val s` (`ImplModule` is
  `ImplOf (·.prod)`), `ConstImpl` returns `0`, and `SpecConstModule` is its specification.
-/

open BluespecPrelude
open BluespecVerification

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

/-- The specification state named `def_state`: the initial state. -/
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


/-- `start(v₁, v₂)`: the state right after `put(v₁, v₂)`.

Arguments:
* `v1`, `v2`: the operands. -/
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
`ImplOf` and `ConstImpl`. -/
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

/-- The state after `put(0, 0)` and `mulStepFast`: done at once. -/
def doneFast : State :=
  { a := 0, b := 0, prod := 0, carry := 0, step := width, busy := true }

end ReachingStar.MultiplierImpl

namespace ReachingStar.Bluespec.Multiplier

/-- The operand width is positive.

Proof: By computation. -/
theorem width_pos : 0 < ReachingStar.MultiplierImpl.width := by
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

/-- The operands of `put`: words of `width` bits. -/
abbrev Word := BitVec ReachingStar.MultiplierImpl.width

/-- The idle state as a state of `ImplModule`: the initial state of every module here. -/
def idleI : ImplModule.State := ReachingStar.MultiplierImpl.idle_state

/-! ## Variants -/

/-- `getV` returning `val s` and keeping the state.

Arguments:
* `val`: the value returned.
* `s`: the current state. -/
def getVWith (val : ReachingStar.MultiplierImpl.State → Nat) (s : ReachingStar.MultiplierImpl.State) :
    t_actionvalue_ Nat ReachingStar.MultiplierImpl.State :=
  { avValue_ := val s, avAction_ := s }

/-- `ImplModule`, except that `getV` returns `val s`. Same states, rules, guards and initial state.

Arguments:
* `val`: the value `getV` returns. -/
def ImplOf (val : ReachingStar.MultiplierImpl.State → Nat) : Bluespec.Module Rule Method where
  State := ReachingStar.MultiplierImpl.State
  methods
    | .put  => ofAVMethod2 ReachingStar.MultiplierImpl.meth_put
        ReachingStar.MultiplierImpl.meth_RDY_put
    | .getA => ofAVMethod0 ReachingStar.MultiplierImpl.meth_getA
        ReachingStar.MultiplierImpl.meth_RDY_getA
    | .getV => ofAVMethod0 (getVWith val) ReachingStar.MultiplierImpl.meth_RDY_getV
  rules
    | .mulStep => ofRule ReachingStar.MultiplierImpl.rule_mulStep
    | .mulStepFast => ofRule ReachingStar.MultiplierImpl.rule_mulStepFast
  init := fun s => s = ReachingStar.MultiplierImpl.idle_state

/-- `ImplModule` is `ImplOf (·.prod)`.

Proof: The two definitions unfold to the same module. -/
theorem implOf_prod : ImplOf (fun s => s.prod) = ImplModule := by
  first
    | rfl
    | (unfold ImplOf ImplModule
       congr 1 <;> funext x <;> cases x <;> rfl)

/-- The constant multiplier: `getV` always returns `0`. -/
abbrev ConstImpl : Bluespec.Module Rule Method := ImplOf (fun _ => 0)

/-- `getV` of the specification of `ConstImpl`: returns `0` and keeps the state.

Arguments:
* `s`: the current state. -/
def specConstGetV (s : ReachingStar.MultiplierSpec.State) :
    t_actionvalue_ Nat ReachingStar.MultiplierSpec.State :=
  { avValue_ := 0, avAction_ := s }

/-- The specification of `ConstImpl`: as `SpecModule`, but `getV` returns `0`. -/
def SpecConstModule : Bluespec.Module Empty Method where
  State := ReachingStar.MultiplierSpec.State
  methods
    | .put  => ofAVMethod2 ReachingStar.MultiplierSpec.meth_put
        ReachingStar.MultiplierSpec.meth_RDY_put
    | .getA => ofAVMethod0 ReachingStar.MultiplierSpec.meth_getA
        ReachingStar.MultiplierSpec.meth_RDY_getA
    | .getV => ofAVMethod0 specConstGetV ReachingStar.MultiplierSpec.meth_RDY_getV
  rules := Empty.casesOn _
  init := fun s => s = { result := 0, busy := false }

/-! ## Action methods and value methods

`put` and `getA` are action methods: they change the state and return `()`. `getV` is a value
method: it returns the result and keeps the state (`impl_keepsState`, `spec_keepsState`). So the
ORAAT LTS of each module is `⟦M⟧_ORAAT ≜ (⟨M⟩.St, L_AM ∪ L_VM ∪ {τ}, T_AM ∪ T_VM ∪ T_R, ⟨M⟩.Init)`
of file 4 (`impl_oraat_eq`, `spec_oraat_eq`). -/

/-- The kind of each method: `put` and `getA` are action methods, `getV` a value method. -/
def methodKind : Method → ReachingStar.Security.MethodKind
  | .put  => .action
  | .getA => .action
  | .getV => .value

/-- The value method `getV` of the implementation keeps the state.

Proof: `getV` returns `prod` with the state unchanged. -/
theorem impl_keepsState : ImplModule.KeepsState methodKind := by
  rintro s ⟨n, fp⟩ s' hk h
  cases n with
  | put => cases hk
  | getA => cases hk
  | getV =>
    obtain ⟨v, hv, -, -⟩ := h
    simp only [ReachingStar.MultiplierImpl.meth_getV] at hv
    cases hv
    rfl

/-- The value method `getV` of the specification keeps the state.

Proof: `getV` returns `result` with the state unchanged. -/
theorem spec_keepsState : SpecModule.KeepsState methodKind := by
  rintro s ⟨n, fp⟩ s' hk h
  cases n with
  | put => cases hk
  | getA => cases hk
  | getV =>
    obtain ⟨v, hv, -, -⟩ := h
    simp only [ReachingStar.MultiplierSpec.meth_getV] at hv
    cases hv
    rfl

/-- The ORAAT LTS of the implementation is `⟦M⟧_ORAAT` with action methods, value methods and
rules.

Proof: `Module.oraat_eq_oraatOfKinds` with `impl_keepsState`. -/
theorem impl_oraat_eq (init : ImplModule.State) :
    ImplModule.oraat init = ImplModule.oraatOfKinds methodKind init :=
  Module.oraat_eq_oraatOfKinds impl_keepsState init

/-- The ORAAT LTS of the specification is `⟦M⟧_ORAAT` with action methods, value methods and
rules.

Proof: `Module.oraat_eq_oraatOfKinds` with `spec_keepsState`. -/
theorem spec_oraat_eq (init : SpecModule.State) :
    SpecModule.oraat init = SpecModule.oraatOfKinds methodKind init :=
  Module.oraat_eq_oraatOfKinds spec_keepsState init

end ReachingStar.Bluespec.Multiplier

end StateOfMultiplier

/-! ## Part 2. The tainted state of the multiplier

Every register `x` of the implementation carries two taints, each a level of the lattice `L`:

* the functional taint `x_F`: the level of the information its value may hold;
* the timing taint `x_T`: the level of the information that may decide when it got its value.

The configuration of the tainted multiplier is the general tainted state of file 7: the six
registers `Reg` (`a`, `b`, `prod`, `carry`, `step`, `busy`, of types `Reg.Ty`) and their taints,
every taint in an ephemeral register of its own with two ports (`TaintStore L Reg 2`): rules read
and write on port `0`, methods on port `1`. A step of the module is one action in a clock cycle of
its own, so every action reads the stored taints and the cycle commits its writes.

Taint propagates in the order of file 7, `collect_e < e < propagate_e`, for every rule and method
`e`: `collect_e` reads the taints of the sources and the guard of `e` before `e` and gathers the new
taints of the registers `e` writes (`collect_mulStep`, `collect_mulStepFast`, `collect_put`,
`collect_getA`, `collect_getV`); `propagate_e` writes them after `e` (`propagate`). The transformers
(`taintRule`, `taintMethod`) are defined this way, and update the functional taints with the
functional levels only, and the timing taints with the timing levels and the whole control level:

* the control level of a rule is `g_F = busy_F ⊔ a_F ⊔ step_F` (functional) and
  `g_T = busy_T ⊔ a_T ⊔ step_T` (timing); a register written by a rule gets
  `x_F := sources_F ⊔ g_F` and `x_T := sources_T ⊔ g_F ⊔ g_T`;
* `put(a, b)` gets the levels `ℓ_a`, `ℓ_b` of its arguments into `a_F`, `b_F`; its guard reads
  `busy`, so every functional taint also gets `busy_F` and every timing taint `busy_F ⊔ busy_T`;
* `getA` writes `busy` under its guard (`busy`, `step`); `getV` writes nothing.

The levels an observer may learn from a call are split the same way: `resultLevel` (functional, the
value `getV` returns) and `guardLevel` (timing, whether and when the method is ready).
-/

section TaintedStateOfMultiplier

open BluespecPrelude
open BluespecVerification
open ReachingStar.Security
open ReachingStar.MultiplierImpl

namespace ReachingStar.Bluespec.Multiplier.Taint

/-! ### The registers -/

/-- The registers of the implementation. -/
inductive Reg where
  /-- The first operand. -/
  | a
  /-- The second operand. -/
  | b
  /-- The intermediate product. -/
  | prod
  /-- The intermediate carry. -/
  | carry
  /-- The step counter. -/
  | step
  /-- Whether a computation is in progress. -/
  | busy

/-- The type of each register. -/
def Reg.Ty : Reg → Type
  | .a     => Nat
  | .b     => Nat
  | .prod  => Nat
  | .carry => Nat
  | .step  => Nat
  | .busy  => Bool

/-- The registers of an implementation state.

Arguments:
* `s`: the state. -/
def regsOf (s : ReachingStar.MultiplierImpl.State) : (x : Reg) → x.Ty
  | .a     => s.a
  | .b     => s.b
  | .prod  => s.prod
  | .carry => s.carry
  | .step  => s.step
  | .busy  => s.busy

/-- The implementation state with the given registers.

Arguments:
* `r`: the value of each register. -/
def stateOf (r : (x : Reg) → x.Ty) : ReachingStar.MultiplierImpl.State :=
  ⟨r .a, r .b, r .prod, r .carry, r .step, r .busy⟩

/-- A state is its registers.

Proof: By definition. -/
theorem stateOf_regsOf (s : ReachingStar.MultiplierImpl.State) : stateOf (regsOf s) = s := rfl

/-- Registers are a state.

Proof: Register by register. -/
theorem regsOf_stateOf (r : (x : Reg) → x.Ty) : regsOf (stateOf r) = r := by
  funext x
  cases x <;> rfl

/-! ### Taint levels -/

/-- The taints of the implementation registers: a functional and a timing level for each.

Arguments:
* `L`: the security levels. -/
structure Taint (L : Type) where
  /-- The functional taint of the first operand: the level of its value. -/
  a_F : L
  /-- The timing taint of the first operand: the level of when it got its value. -/
  a_T : L
  /-- The functional taint of the second operand: the level of its value. -/
  b_F : L
  /-- The timing taint of the second operand: the level of when it got its value. -/
  b_T : L
  /-- The functional taint of the product: the level of its value. -/
  prod_F : L
  /-- The timing taint of the product: the level of when it got its value. -/
  prod_T : L
  /-- The functional taint of the carry: the level of its value. -/
  carry_F : L
  /-- The timing taint of the carry: the level of when it got its value. -/
  carry_T : L
  /-- The functional taint of the step counter: the level of its value. -/
  step_F : L
  /-- The timing taint of the step counter: the level of when it got its value. -/
  step_T : L
  /-- The functional taint of `busy`: the level of its value. -/
  busy_F : L
  /-- The timing taint of `busy`: the level of when it got its value. -/
  busy_T : L

/-! ### The taints as a function of the register -/

/-- The taints of the registers as a function, the form the store of file 7 uses.

Arguments:
* `t`: the taints. -/
def Taint.toFun {L : Type} (t : Taint L) : Reg → TaintPair L
  | .a     => ⟨t.a_F, t.a_T⟩
  | .b     => ⟨t.b_F, t.b_T⟩
  | .prod  => ⟨t.prod_F, t.prod_T⟩
  | .carry => ⟨t.carry_F, t.carry_T⟩
  | .step  => ⟨t.step_F, t.step_T⟩
  | .busy  => ⟨t.busy_F, t.busy_T⟩

/-- The taints of the registers given as a function.

Arguments:
* `g`: the taints of each register. -/
def Taint.ofFun {L : Type} (g : Reg → TaintPair L) : Taint L :=
  ⟨(g .a).F, (g .a).T, (g .b).F, (g .b).T, (g .prod).F, (g .prod).T, (g .carry).F, (g .carry).T,
    (g .step).F, (g .step).T, (g .busy).F, (g .busy).T⟩

/-- `ofFun` undoes `toFun`.

Proof: By definition. -/
theorem Taint.ofFun_toFun {L : Type} (t : Taint L) : Taint.ofFun t.toFun = t := rfl

/-! ### The propagation order: `collect_e < e < propagate_e`

Every step `e` of the multiplier propagates taint in the order of file 7 (section 1.3), in one
clock cycle: `collect_e` reads the taints of the sources and of the guard of `e`, before `e`, and
gathers the new taint of each register `e` writes (`Collected`); `e` computes the values;
`propagate_e` writes what `collect_e` gathered to those registers, after `e` (`propagate`; the
other registers keep their taint). The transformer of each step is defined this way:
`taint_mulStep t = propagate_mulStep (collect_mulStep t) t`, and likewise for `mulStepFast`, `put`,
`getA` and `getV`; `taint_mulStep_eq`, … give the taints written, register by register. -/

/-- What `collect_e` gathers for `propagate_e`: the new taint of each register the step `e` writes
(`none`: `e` does not write it).

Arguments:
* `L`: the security levels. -/
abbrev Collected (L : Type) : Type := Reg → Option (TaintPair L)

/-- `propagate_e`, after `e`: writes what `collect_e` gathered to the registers `e` writes; the
other registers keep their taint. The same for every step.

Arguments:
* `c`: what `collect_e` gathered.
* `t`: the taints. -/
def propagate {L : Type} (c : Collected L) (t : Taint L) : Taint L :=
  Taint.ofFun (fun x => (c x).getD (t.toFun x))

section Levels

variable {L : Type} [Lattice L] [OrderBot L]

/-- Every taint at `⊥`: nothing is secret. -/
def botTaint : Taint L := ⟨⊥, ⊥, ⊥, ⊥, ⊥, ⊥, ⊥, ⊥, ⊥, ⊥, ⊥, ⊥⟩

/-- The functional control level: the functional taints of `busy`, `a` and `step`, which decide
which rule fires.

Arguments:
* `t`: the taints. -/
def ctrlF (t : Taint L) : L := t.busy_F ⊔ t.a_F ⊔ t.step_F

/-- The timing control level: the timing taints of `busy`, `a` and `step`.

Arguments:
* `t`: the taints. -/
def ctrlT (t : Taint L) : L := t.busy_T ⊔ t.a_T ⊔ t.step_T

/-- `collect_mulStep`, before `mulStep`: `b`, `prod`, `carry` and `step` are written. Functional
taints get the functional sources and `g_F`; timing taints get the timing sources and `g_F ⊔ g_T`.

Arguments:
* `t`: the taints before the step. -/
def collect_mulStep (t : Taint L) : Collected L
  | .b     => some ⟨t.b_F ⊔ ctrlF t, t.b_T ⊔ (ctrlF t ⊔ ctrlT t)⟩
  | .prod  => some ⟨t.a_F ⊔ t.b_F ⊔ t.carry_F ⊔ t.prod_F ⊔ ctrlF t,
                    t.a_T ⊔ t.b_T ⊔ t.carry_T ⊔ t.prod_T ⊔ (ctrlF t ⊔ ctrlT t)⟩
  | .carry => some ⟨t.a_F ⊔ t.b_F ⊔ t.carry_F ⊔ ctrlF t,
                    t.a_T ⊔ t.b_T ⊔ t.carry_T ⊔ (ctrlF t ⊔ ctrlT t)⟩
  | .step  => some ⟨t.step_F ⊔ ctrlF t, t.step_T ⊔ (ctrlF t ⊔ ctrlT t)⟩
  | .a     => none
  | .busy  => none

omit [Lattice L] [OrderBot L] in
/-- `propagate_mulStep`, after `mulStep`: writes what `collect_mulStep` gathered (`propagate`). -/
abbrev propagate_mulStep : Collected L → Taint L → Taint L := propagate

/-- `mulStep` in the order `collect_mulStep < mulStep < propagate_mulStep`: `b`, `prod`, `carry`
and `step` change.

Arguments:
* `t`: the taints before the step. -/
def taint_mulStep (t : Taint L) : Taint L :=
  propagate_mulStep (collect_mulStep t) t

/-- The taints `mulStep` writes: functional taints get the functional sources and `g_F`; timing
taints get the timing sources and `g_F ⊔ g_T`.

Proof: By definition of `collect_mulStep` and `propagate`. -/
theorem taint_mulStep_eq (t : Taint L) : taint_mulStep t =
    { t with
      b_F     := t.b_F ⊔ ctrlF t
      b_T     := t.b_T ⊔ (ctrlF t ⊔ ctrlT t)
      prod_F  := t.a_F ⊔ t.b_F ⊔ t.carry_F ⊔ t.prod_F ⊔ ctrlF t
      prod_T  := t.a_T ⊔ t.b_T ⊔ t.carry_T ⊔ t.prod_T ⊔ (ctrlF t ⊔ ctrlT t)
      carry_F := t.a_F ⊔ t.b_F ⊔ t.carry_F ⊔ ctrlF t
      carry_T := t.a_T ⊔ t.b_T ⊔ t.carry_T ⊔ (ctrlF t ⊔ ctrlT t)
      step_F  := t.step_F ⊔ ctrlF t
      step_T  := t.step_T ⊔ (ctrlF t ⊔ ctrlT t) } :=
  rfl

/-- `collect_mulStepFast`, before `mulStepFast`: `prod := a` and `step := width` are written.

Arguments:
* `t`: the taints before the step. -/
def collect_mulStepFast (t : Taint L) : Collected L
  | .prod  => some ⟨t.a_F ⊔ ctrlF t, t.a_T ⊔ (ctrlF t ⊔ ctrlT t)⟩
  | .step  => some ⟨ctrlF t, ctrlF t ⊔ ctrlT t⟩
  | .a     => none
  | .b     => none
  | .carry => none
  | .busy  => none

omit [Lattice L] [OrderBot L] in
/-- `propagate_mulStepFast`, after `mulStepFast`: writes what `collect_mulStepFast` gathered. -/
abbrev propagate_mulStepFast : Collected L → Taint L → Taint L := propagate

/-- `mulStepFast` in the order `collect_mulStepFast < mulStepFast < propagate_mulStepFast`:
`prod := a` and `step := width`.

Arguments:
* `t`: the taints before the step. -/
def taint_mulStepFast (t : Taint L) : Taint L :=
  propagate_mulStepFast (collect_mulStepFast t) t

/-- The taints `mulStepFast` writes.

Proof: By definition of `collect_mulStepFast` and `propagate`. -/
theorem taint_mulStepFast_eq (t : Taint L) : taint_mulStepFast t =
    { t with
      prod_F := t.a_F ⊔ ctrlF t
      prod_T := t.a_T ⊔ (ctrlF t ⊔ ctrlT t)
      step_F := ctrlF t
      step_T := ctrlF t ⊔ ctrlT t } :=
  rfl

/-- The transformer of a rule.

Arguments:
* the rule and the taints before the step. -/
def taintRule : Rule → Taint L → Taint L
  | .mulStep     => taint_mulStep
  | .mulStepFast => taint_mulStepFast

/-- The level of the `k`-th argument of `put` (`⊥` past the list).

Arguments:
* `lv`: the levels of the arguments of `put`.
* `k`: the position. -/
def argLevel (lv : List L) (k : Nat) : L := lv.getD k ⊥

/-- `collect_put`, before `put(a, b)`: every register is written under the guard `¬busy`. `a_F` and
`b_F` get the levels of the arguments.

Arguments:
* `lv`: the levels of the arguments of `put`.
* `t`: the taints before the call. -/
def collect_put (lv : List L) (t : Taint L) : Collected L
  | .a     => some ⟨argLevel lv 0 ⊔ t.busy_F, t.busy_F ⊔ t.busy_T⟩
  | .b     => some ⟨argLevel lv 1 ⊔ t.busy_F, t.busy_F ⊔ t.busy_T⟩
  | .prod  => some ⟨t.busy_F, t.busy_F ⊔ t.busy_T⟩
  | .carry => some ⟨t.busy_F, t.busy_F ⊔ t.busy_T⟩
  | .step  => some ⟨t.busy_F, t.busy_F ⊔ t.busy_T⟩
  | .busy  => some ⟨t.busy_F, t.busy_F ⊔ t.busy_T⟩

omit [Lattice L] [OrderBot L] in
/-- `propagate_put`, after `put`: writes what `collect_put` gathered. -/
abbrev propagate_put : Collected L → Taint L → Taint L := propagate

/-- `put(a, b)` in the order `collect_put < put < propagate_put`: every register is written.

Arguments:
* `lv`: the levels of the arguments of `put`.
* `t`: the taints before the call. -/
def taint_put (lv : List L) (t : Taint L) : Taint L :=
  propagate_put (collect_put lv t) t

/-- The taints `put` writes.

Proof: By definition of `collect_put` and `propagate`. -/
theorem taint_put_eq (lv : List L) (t : Taint L) : taint_put lv t =
    { a_F := argLevel lv 0 ⊔ t.busy_F, a_T := t.busy_F ⊔ t.busy_T,
      b_F := argLevel lv 1 ⊔ t.busy_F, b_T := t.busy_F ⊔ t.busy_T,
      prod_F := t.busy_F, prod_T := t.busy_F ⊔ t.busy_T, carry_F := t.busy_F,
      carry_T := t.busy_F ⊔ t.busy_T, step_F := t.busy_F, step_T := t.busy_F ⊔ t.busy_T,
      busy_F := t.busy_F, busy_T := t.busy_F ⊔ t.busy_T } :=
  rfl

/-- `collect_getA`, before `getA`: `busy := false` is written under the guard `busy ∧ step = width`.

Arguments:
* `t`: the taints before the call. -/
def collect_getA (t : Taint L) : Collected L
  | .busy  => some ⟨t.busy_F ⊔ t.step_F, t.busy_F ⊔ t.busy_T ⊔ t.step_F ⊔ t.step_T⟩
  | .a     => none
  | .b     => none
  | .prod  => none
  | .carry => none
  | .step  => none

omit [Lattice L] [OrderBot L] in
/-- `propagate_getA`, after `getA`: writes what `collect_getA` gathered. -/
abbrev propagate_getA : Collected L → Taint L → Taint L := propagate

/-- `getA` in the order `collect_getA < getA < propagate_getA`: `busy` is written.

Arguments:
* `t`: the taints before the call. -/
def taint_getA (t : Taint L) : Taint L :=
  propagate_getA (collect_getA t) t

/-- The taints `getA` writes.

Proof: By definition of `collect_getA` and `propagate`. -/
theorem taint_getA_eq (t : Taint L) : taint_getA t =
    { t with busy_F := t.busy_F ⊔ t.step_F, busy_T := t.busy_F ⊔ t.busy_T ⊔ t.step_F ⊔ t.step_T } :=
  rfl

omit [Lattice L] [OrderBot L] in
/-- `collect_getV`, before `getV`: `getV` writes no register.

Arguments:
* `t`: the taints before the call. -/
def collect_getV (_t : Taint L) : Collected L := fun _ => none

omit [Lattice L] [OrderBot L] in
/-- `propagate_getV`, after `getV`: writes what `collect_getV` gathered, nothing. -/
abbrev propagate_getV : Collected L → Taint L → Taint L := propagate

/-- `getV` in the order `collect_getV < getV < propagate_getV`: nothing is written.

Arguments:
* `t`: the taints before the call. -/
def taint_getV (t : Taint L) : Taint L :=
  propagate_getV (collect_getV t) t

/-- `getV` writes nothing.

Proof: By definition of `collect_getV` and `propagate`. -/
theorem taint_getV_eq (t : Taint L) : taint_getV t = t :=
  rfl

/-- The transformer of a method.

Arguments:
* `lv`: the levels of the arguments of `put`.
* the method and the taints before the call. -/
def taintMethod (lv : List L) : Method → Taint L → Taint L
  | .put  => taint_put lv
  | .getA => taint_getA
  | .getV => taint_getV

/-- `collect_r` of a rule.

Arguments:
* the rule and the taints before the step. -/
def collectRule : Rule → Taint L → Collected L
  | .mulStep     => collect_mulStep
  | .mulStepFast => collect_mulStepFast

/-- `collect_n` of a method.

Arguments:
* `lv`: the levels of the arguments of `put`.
* the method and the taints before the call. -/
def collectMethod (lv : List L) : Method → Taint L → Collected L
  | .put  => collect_put lv
  | .getA => collect_getA
  | .getV => collect_getV

/-- Every rule propagates in the order `collect_r < r < propagate_r`.

Proof: By cases on the rule; by definition. -/
theorem taintRule_eq_propagate (r : Rule) (t : Taint L) :
    taintRule r t = propagate (collectRule r t) t := by
  cases r <;> rfl

/-- Every method propagates in the order `collect_n < n < propagate_n`.

Proof: By cases on the method; by definition. -/
theorem taintMethod_eq_propagate (lv : List L) (n : Method) (t : Taint L) :
    taintMethod lv n t = propagate (collectMethod lv n t) t := by
  cases n <;> rfl

/-! ### Functional: what a call returns -/

/-- The functional level of what a method returns: the value of `getV` has the level of `prod`;
`put` and `getA` return nothing.

Arguments:
* the method and the taints. -/
def resultLevel : Method → Taint L → L
  | .put,  _ => ⊥
  | .getA, _ => ⊥
  | .getV, t => t.prod_F

/-! ### Timing: when a call is possible -/

/-- The timing level of a method: the level of the decision whether it is ready, its guard. The
guard reads the values of `busy` (and `step`) at that cycle, so it has both their taints.

Arguments:
* the method and the taints. -/
def guardLevel : Method → Taint L → L
  | .put,  t => t.busy_F ⊔ t.busy_T
  | .getA, t => t.busy_F ⊔ t.busy_T ⊔ t.step_F ⊔ t.step_T
  | .getV, t => t.busy_F ⊔ t.busy_T ⊔ t.step_F ⊔ t.step_T

/-- The taints the transformers reach from `⊥`, through any rule or method, whether or not its
guard holds. It contains the taints of every reachable configuration (`taintReach_shadow`).

Arguments:
* `lv`: the levels of the arguments of `put`. -/
inductive ShadowReach (lv : List L) : Taint L → Prop where
  | init : ShadowReach lv botTaint
  | rule (r : Rule) {t : Taint L} : ShadowReach lv t → ShadowReach lv (taintRule r t)
  | meth (m : Method) {t : Taint L} : ShadowReach lv t → ShadowReach lv (taintMethod lv m t)

end Levels

/-! ### The taint state: the store of file 7 -/

/-- The taint state: every taint in its own ephemeral register with two ports, `TaintStore` of
file 7 on the registers `Reg`.

Arguments:
* `L`: the security levels. -/
def TaintState (L : Type) : Type := TaintStore L Reg 2

/-- The port rules use. -/
def rulePort : Fin 2 := 0

/-- The port methods use. -/
def methodPort : Fin 2 := 1

/-- The configuration of the tainted multiplier as the general tainted state of file 7.

Arguments:
* `L`: the security levels. -/
abbrev TaintedConfig (L : Type) := TaintedState L Reg Reg.Ty 2

/-- A configuration `(state, taints)` as the general tainted state.

Arguments:
* `c`: the configuration. -/
def toTainted {L : Type} (c : ReachingStar.MultiplierImpl.State × TaintStore L Reg 2) :
    TaintedConfig L :=
  ⟨regsOf c.1, c.2⟩

/-- The general tainted state as a configuration `(state, taints)`.

Arguments:
* `s`: the tainted state. -/
def ofTainted {L : Type} (s : TaintedConfig L) :
    ReachingStar.MultiplierImpl.State × TaintStore L Reg 2 :=
  (stateOf s.regs, s.taints)

/-- The two forms of a configuration agree.

Proof: `stateOf_regsOf`. -/
theorem ofTainted_toTainted {L : Type} (c : ReachingStar.MultiplierImpl.State × TaintStore L Reg 2) :
    ofTainted (toTainted c) = c := rfl

namespace TaintState

variable {L : Type}

/-- One action in a cycle of its own: port `p` reads the taints, writes `f` of them, and the cycle
ends (`TaintStore.act`).

Arguments:
* `st`: the taint state.
* `p`: the port.
* `f`: the transformer. -/
def act (st : TaintState L) (p : Fin 2) (f : Taint L → Taint L) : TaintState L :=
  TaintStore.act st p (fun g => (f (Taint.ofFun g)).toFun)

/-- Registers holding the taints `t`, with no write in this cycle.

Arguments:
* `t`: the taints. -/
def init (t : Taint L) : TaintState L :=
  TaintStore.init t.toFun

/-- The stored taints.

Arguments:
* `st`: the taint state. -/
def levels (st : TaintState L) : Taint L :=
  Taint.ofFun (TaintStore.levels st)

/-- No register has a pending write.

Arguments:
* `st`: the taint state. -/
def Fresh (st : TaintState L) : Prop :=
  TaintStore.Fresh st

/-- Registers just built hold their taints.

Proof: By definition. -/
theorem levels_init (t : Taint L) : (init t).levels = t := rfl

/-- Registers just built have no pending write.

Proof: `TaintStore.init_fresh`. -/
theorem init_fresh (t : Taint L) : (init t).Fresh :=
  TaintStore.init_fresh _

/-- After an action, no write is pending.

Proof: `TaintStore.act_fresh`. -/
theorem act_fresh (st : TaintState L) (p : Fin 2) (f : Taint L → Taint L) : (st.act p f).Fresh :=
  TaintStore.act_fresh _ _ _

/-- The taints stored after an action from a state with no pending write.

Proof: `TaintStore.levels_act`, then `Taint.ofFun_toFun`. -/
theorem levels_act {st : TaintState L} (h : st.Fresh) (p : Fin 2) (f : Taint L → Taint L) :
    (st.act p f).levels = f st.levels :=
  (congrArg Taint.ofFun (TaintStore.levels_act h p (fun g => (f (Taint.ofFun g)).toFun))).trans
    (Taint.ofFun_toFun (f st.levels))

end TaintState

/-! ### The tainted multiplier -/

section Module

variable {L : Type} [Lattice L] [OrderBot L]

/-- The multiplier with its taint state. A rule or method fires exactly when it fires in
`ImplModule`, and then updates the taints, rules on port `0` and methods on port `1`. It starts in
`ImplModule`'s initial state with every taint at `⊥`.

Arguments:
* `lv`: the levels of the arguments of `put`. -/
def TaintModule (lv : List L) : Bluespec.Module Rule Method where
  State := ReachingStar.MultiplierImpl.State × TaintState L
  methods n fp c c' :=
    ImplModule.getMethod c.1 ⟨n, fp⟩ c'.1 ∧ c'.2 = c.2.act methodPort (taintMethod lv n)
  rules r c c' := ImplModule.getRule r c.1 c'.1 ∧ c'.2 = c.2.act rulePort (taintRule r)
  init c := ImplModule.init c.1 ∧ c.2 = TaintState.init botTaint

/-! ### The tainted multiplier in the propagation order

The steps of the multiplier as file 7's propagations (`ruleProp`, `methodProp`): their transformers
are `taintRule` and `taintMethod` (`ruleProp_trans`, `methodProp_trans`), so the multiplier's logic
propagates in the order `collect_e < e < propagate_e`. `TaintModuleOrdered` runs every rule and
method as one cycle of its three rules, rules on port `0` and methods on port `1` of the taint
registers, with the collect register. From a taint state with no pending write and an empty collect
register, its steps are the steps of `TaintModule` and leave the collect register empty
(`ordered_rules_iff`, `ordered_methods_iff`). -/

/-- The propagation of a rule on the registers (file 7): `collect_r` reads the taints of the
registers, `propagate_r` writes what it gathered.

Arguments:
* `r`: the rule. -/
def ruleProp (r : Rule) : Propagation L Reg (Collected L) :=
  ⟨fun g => collectRule r (Taint.ofFun g), id⟩

/-- The propagation of a method on the registers (file 7).

Arguments:
* `lv`: the levels of the arguments of `put`.
* `n`: the method. -/
def methodProp (lv : List L) (n : Method) : Propagation L Reg (Collected L) :=
  ⟨fun g => collectMethod lv n (Taint.ofFun g), id⟩

/-- The propagation of a rule gives its transformer.

Proof: `taintRule_eq_propagate`, then register by register. -/
theorem ruleProp_trans (r : Rule) (g : Reg → TaintPair L) :
    (ruleProp r).trans g = (taintRule r (Taint.ofFun g)).toFun := by
  rw [taintRule_eq_propagate]
  funext x
  cases x <;> rfl

/-- The propagation of a method gives its transformer.

Proof: `taintMethod_eq_propagate`, then register by register. -/
theorem methodProp_trans (lv : List L) (n : Method) (g : Reg → TaintPair L) :
    (methodProp lv n).trans g = (taintMethod lv n (Taint.ofFun g)).toFun := by
  rw [taintMethod_eq_propagate]
  funext x
  cases x <;> rfl

/-- From a taint state with no pending write and an empty collect register, one cycle of
`collect_r < r < propagate_r` on port `0` is the action of the rule (`TaintState.act`), and leaves
the collect register empty.

Arguments:
* `h`: no taint register has a pending write.
* `r`: the rule.

Proof: `Propagation.cycle_of_fresh`, `TaintStore.act_of_fresh` and `ruleProp_trans`. -/
theorem cycle_rule {st : TaintState L} (h : st.Fresh) (r : Rule) :
    (ruleProp r).cycle rulePort st (EphemeralRegister.init none) =
      (st.act rulePort (taintRule r), EphemeralRegister.init none) := by
  rw [Propagation.cycle_of_fresh _ h]
  show (TaintStore.init ((ruleProp r).trans (TaintStore.levels st)), _) =
    (TaintStore.act st rulePort (fun g => (taintRule r (Taint.ofFun g)).toFun), _)
  rw [TaintStore.act_of_fresh h, ruleProp_trans]

/-- From a taint state with no pending write and an empty collect register, one cycle of
`collect_n < n < propagate_n` on port `1` is the action of the method, and leaves the collect
register empty.

Arguments:
* `h`: no taint register has a pending write.
* `lv`: the levels of the arguments of `put`.
* `n`: the method.

Proof: `Propagation.cycle_of_fresh`, `TaintStore.act_of_fresh` and `methodProp_trans`. -/
theorem cycle_method {st : TaintState L} (h : st.Fresh) (lv : List L) (n : Method) :
    (methodProp lv n).cycle methodPort st (EphemeralRegister.init none) =
      (st.act methodPort (taintMethod lv n), EphemeralRegister.init none) := by
  rw [Propagation.cycle_of_fresh _ h]
  show (TaintStore.init ((methodProp lv n).trans (TaintStore.levels st)), _) =
    (TaintStore.act st methodPort (fun g => (taintMethod lv n (Taint.ofFun g)).toFun), _)
  rw [TaintStore.act_of_fresh h, methodProp_trans]

/-- The tainted multiplier in the propagation order: a rule or method fires exactly when it fires
in `ImplModule`, with one cycle of `collect_e < e < propagate_e` on the taint state (rules on port
`0`, methods on port `1`) and the collect register. It starts in `ImplModule`'s initial state with
every taint at `⊥` and an empty collect register.

Arguments:
* `lv`: the levels of the arguments of `put`. -/
def TaintModuleOrdered (lv : List L) : Bluespec.Module Rule Method where
  State := ReachingStar.MultiplierImpl.State × (TaintState L × EphemeralRegister (Option (Collected L)) 2)
  methods n fp c c' :=
    ImplModule.getMethod c.1 ⟨n, fp⟩ c'.1 ∧
      c'.2 = (methodProp lv n).cycle methodPort c.2.1 c.2.2
  rules r c c' := ImplModule.getRule r c.1 c'.1 ∧ c'.2 = (ruleProp r).cycle rulePort c.2.1 c.2.2
  init c := ImplModule.init c.1 ∧ c.2 = (TaintState.init botTaint, EphemeralRegister.init none)

/-- From a taint state with no pending write and an empty collect register, a rule of the
multiplier in the propagation order is the rule of `TaintModule`, and leaves the collect register
empty.

Arguments:
* `h`: no taint register has a pending write.

Proof: `cycle_rule`. -/
theorem ordered_rules_iff (lv : List L) (r : Rule) {s s' : ReachingStar.MultiplierImpl.State}
    {st st' : TaintState L} {cr' : EphemeralRegister (Option (Collected L)) 2} (h : st.Fresh) :
    (TaintModuleOrdered lv).rules r (s, (st, EphemeralRegister.init none)) (s', (st', cr')) ↔
      (TaintModule lv).rules r (s, st) (s', st') ∧ cr' = EphemeralRegister.init none := by
  show (ImplModule.getRule r s s' ∧ (st', cr') = (ruleProp r).cycle rulePort st _) ↔
    (ImplModule.getRule r s s' ∧ st' = st.act rulePort (taintRule r)) ∧ _
  rw [cycle_rule h, Prod.mk.injEq]
  exact ⟨fun ⟨hs, h1, h2⟩ => ⟨⟨hs, h1⟩, h2⟩, fun ⟨⟨hs, h1⟩, h2⟩ => ⟨hs, h1, h2⟩⟩

/-- From a taint state with no pending write and an empty collect register, a method of the
multiplier in the propagation order is the method of `TaintModule`, and leaves the collect register
empty.

Arguments:
* `h`: no taint register has a pending write.

Proof: `cycle_method`. -/
theorem ordered_methods_iff (lv : List L) (n : Method) (fp) {s s' : ReachingStar.MultiplierImpl.State}
    {st st' : TaintState L} {cr' : EphemeralRegister (Option (Collected L)) 2} (h : st.Fresh) :
    (TaintModuleOrdered lv).methods n fp (s, (st, EphemeralRegister.init none)) (s', (st', cr')) ↔
      (TaintModule lv).methods n fp (s, st) (s', st') ∧ cr' = EphemeralRegister.init none := by
  show (ImplModule.getMethod s ⟨n, fp⟩ s' ∧ (st', cr') = (methodProp lv n).cycle methodPort st _) ↔
    (ImplModule.getMethod s ⟨n, fp⟩ s' ∧ st' = st.act methodPort (taintMethod lv n)) ∧ _
  rw [cycle_method h, Prod.mk.injEq]
  exact ⟨fun ⟨hs, h1, h2⟩ => ⟨⟨hs, h1⟩, h2⟩, fun ⟨⟨hs, h1⟩, h2⟩ => ⟨hs, h1, h2⟩⟩

end Module

end ReachingStar.Bluespec.Multiplier.Taint

end TaintedStateOfMultiplier

/-! ## Part 3. Labels and their levels

A label of the multiplier is a method name (`put`, `getA`, `getV`) and a footprint. Its levels:

* `multPolicy ℓa ℓb`: every transition and every return value at `⊥`; `put`'s operands at `ℓa`
  and `ℓb`.
* The indices of an observer `o` are `MultIdx ℓa ℓb o`: the pairs of words that are `0` where `o`
  sees the operand. There is exactly one index per combination of the operands `o` does not see, so
  every index is used by some `put`. `multNPolicy ℓa ℓb` adds the encoding `gIdx`.
* What the observers `↓F` and `↓T` of file 8 see of each label (`projectF_put`, `projectT_put`,
  `getV_inj`, …), and which labels are low (`isLow_put_low`, `isLow_getA`, `isLow_getV`).

Whether `o` sees an operand is the Boolean `decide (ℓ ≤ o)`: `keep`, `ow` and `Canon` take it as
an argument.
-/

section LabelsOfMultiplier

open BluespecPrelude
open BluespecVerification
open ReachingStar.Security
open ReachingStar.MultiplierImpl

namespace ReachingStar.Bluespec.Multiplier.Taint

/-! ### Keeping and overwriting what an observer does not see -/

/-- A `Fin 2` is `0` or `1`.

Proof: By cases. -/
theorem fin2 (k : Fin 2) : k = 0 ∨ k = 1 := by
  match k with
  | ⟨0, _⟩ => exact .inl rfl
  | ⟨1, _⟩ => exact .inr rfl
  | ⟨n + 2, h⟩ => exact absurd h (by omega)

/-- Keeps a value the observer does not see, and zeroes one it sees.

Arguments:
* the first argument: whether the observer sees the value.
* the second argument: the value. -/
def keep : Bool → Word → Word
  | true,  _ => 0
  | false, x => x

/-- Overwrites a value the observer does not see with `d`, and keeps one it sees.

Arguments:
* the first argument: whether the observer sees the value.
* the second argument: the value written over a hidden one.
* the third argument: the value. -/
def ow : Bool → Word → Word → Word
  | true,  _, x => x
  | false, d, _ => d

/-- `keep` fixes `0`.

Proof: By cases. -/
theorem keep_zero (s : Bool) : keep s 0 = 0 := by
  cases s <;> rfl

/-- `keep` is idempotent.

Proof: By cases. -/
theorem keep_keep (s : Bool) (x : Word) : keep s (keep s x) = keep s x := by
  cases s <;> rfl

/-- `keep` after overwriting gives the kept overwrite value.

Proof: By cases. -/
theorem keep_ow (s : Bool) (d x : Word) : keep s (ow s d x) = keep s d := by
  cases s <;> rfl

/-- Overwriting with the kept part of the value itself changes nothing.

Proof: By cases. -/
theorem ow_keep (s : Bool) (x : Word) : ow s (keep s x) x = x := by
  cases s <;> rfl

/-- A value the observer sees is not overwritten.

Proof: By definition. -/
theorem ow_seen {s : Bool} {d x : Word} (h : s = true) : x = ow s d x := by
  subst h
  rfl

/-- The indices: one per combination of the operands of `put` the observer does not see, as a pair
of words that is `0` where the observer sees the operand.

Arguments:
* `s0`, `s1`: whether the observer sees each operand. -/
abbrev Canon (s0 s1 : Bool) : Type :=
  {d : Word × Word // keep s0 d.1 = d.1 ∧ keep s1 d.2 = d.2}

/-- The default index: both words `0`. -/
instance (s0 s1 : Bool) : Zero (Canon s0 s1) := ⟨⟨(0, 0), keep_zero s0, keep_zero s1⟩⟩

/-- The index of the hidden operands of `put a b`.

Arguments:
* `s0`, `s1`: whether the observer sees each operand.
* `a`, `b`: the operands. -/
def canon (s0 s1 : Bool) (a b : Word) : Canon s0 s1 :=
  ⟨(keep s0 a, keep s1 b), keep_keep s0 a, keep_keep s1 b⟩

/-- Overwriting the hidden operands with an index gives that index.

Proof: `keep_ow`, and the index is fixed by `keep`. -/
theorem canon_ow {s0 s1 : Bool} (i : Canon s0 s1) (a b : Word) :
    canon s0 s1 (ow s0 i.val.1 a) (ow s1 i.val.2 b) = i := by
  obtain ⟨⟨d1, d2⟩, h1, h2⟩ := i
  have h1' : keep s0 d1 = d1 := h1
  have h2' : keep s1 d2 = d2 := h2
  apply Subtype.ext
  show (keep s0 (ow s0 d1 a), keep s1 (ow s1 d2 b)) = (d1, d2)
  rw [keep_ow, keep_ow, h1', h2']

/-! ### The multiplier's policy -/

section Policy

variable {L : Type} [Lattice L] [OrderBot L] [DecidableLE L]

/-- The levels of the arguments of each method: `put`'s operands at `ℓa` and `ℓb`; `getA` and
`getV` have none.

Arguments:
* `la`, `lb`: the levels of `put`'s operands. -/
def ruleArgs (la lb : L) : Method → List L
  | .put  => [la, lb]
  | .getA => []
  | .getV => []

/-- The levels of the multiplier's methods: every transition and every return value at `⊥` (every
observer sees every call happen and every result), `put`'s operands at `ℓa` and `ℓb`.

Arguments:
* `la`, `lb`: the levels of `put`'s operands.
* `n`: the method. -/
def ruleN (la lb : L) (n : Method) : MethodLevels L :=
  ⟨⊥, ruleArgs la lb n, ⊥⟩

/-- The multiplier's n-level policy.

Arguments:
* `la`, `lb`: the levels of `put`'s operands. -/
noncomputable def multPolicy (la lb : L) : SecurityPolicy L Method :=
  SecurityPolicy.ofRule ImplModule (ruleN la lb) ⊥

/-- The indices of the observer `o`.

Arguments:
* `la`, `lb`: the levels of `put`'s operands.
* `o`: the level of the observer. -/
abbrev MultIdx (la lb : L) (o : L) : Type := Canon (decide (la ≤ o)) (decide (lb ≤ o))

open Classical in
/-- The encoding of hidden inputs for `o`: the index of the `put` whose hidden operands these are,
or `0`.

Arguments:
* `la`, `lb`: the levels.
* `o`: the level of the observer.
* `e`: a `highInputs` label. -/
noncomputable def gIdx (la lb : L) (o : L) (e : Label Method) : MultIdx la lb o :=
  if h : ∃ (a b : Word) (v : unit_),
      e = (multPolicy la lb).highInputs o ⟨.put, Footprint.arg2 a b v⟩ then
    canon _ _ (Classical.choose h) (Classical.choose (Classical.choose_spec h))
  else 0

/-- The multiplier's policy with its encoding of hidden inputs.

Arguments:
* `la`, `lb`: the levels of `put`'s operands. -/
noncomputable def multNPolicy (la lb : L) : NPolicy L (MultIdx la lb) Method :=
  ⟨multPolicy la lb, gIdx la lb⟩

variable {la lb o : L}

/-- Every observer sees every transition of the multiplier: they are all at `⊥`.

Arguments:
* `e`: the label.

Proof: `bot_le`. -/
theorem multPolicy_trans (e : Label Method) : (multPolicy la lb e).trans ≤ o :=
  bot_le

/-- Every observer sees every return value of the multiplier.

Arguments:
* `e`: the label.

Proof: Its transition and its value are at `⊥`. -/
theorem seenRet_multPolicy (e : Label Method) : (multPolicy la lb).seenRet o e = true := by
  rw [SecurityPolicy.seenRet_of_trans_le (multPolicy_trans e)]
  exact sees_of_le bot_le

/-- The levels of a `put` label.

Proof: By definition. -/
theorem multPolicy_put (a b : Word) (v : unit_) :
    multPolicy la lb ⟨.put, Footprint.arg2 a b v⟩ =
      EventLevels.ofList (Footprint.arg2 a b v) ⊥ [la, lb] ⊥ ⊥ :=
  rfl

/-- The levels of a `getA` label.

Proof: By definition. -/
theorem multPolicy_getA (fp : Footprint) :
    multPolicy la lb ⟨.getA, fp⟩ = EventLevels.ofList fp ⊥ [] ⊥ ⊥ :=
  rfl

/-- The levels of a `getV` label.

Proof: By definition. -/
theorem multPolicy_getV (fp : Footprint) :
    multPolicy la lb ⟨.getV, fp⟩ = EventLevels.ofList fp ⊥ [] ⊥ ⊥ :=
  rfl

/-- The level of `put`'s first operand is `ℓa`.

Proof: `ofList_arg2_fst`. -/
theorem multPolicy_args_put0 (a b : Word) (v : unit_) :
    (multPolicy la lb ⟨.put, Footprint.arg2 a b v⟩).args (0 : Fin 2) = la :=
  EventLevels.ofList_arg2_fst a b v ⊥ la lb ⊥ ⊥

/-- The level of `put`'s second operand is `ℓb`.

Proof: `ofList_arg2_snd`. -/
theorem multPolicy_args_put1 (a b : Word) (v : unit_) :
    (multPolicy la lb ⟨.put, Footprint.arg2 a b v⟩).args (1 : Fin 2) = lb :=
  EventLevels.ofList_arg2_snd a b v ⊥ la lb ⊥ ⊥

/-- `o` sees the first operand of `put` iff `ℓa ≤ o`.

Proof: `o` sees the transition (`seenArg_of_trans_le`); then `ofList_arg2_fst`. -/
theorem seenArg_put0 (a b : Word) (v : unit_) :
    (multPolicy la lb).seenArg o ⟨.put, Footprint.arg2 a b v⟩ (0 : Fin 2) = decide (la ≤ o) := by
  rw [SecurityPolicy.seenArg_of_trans_le (multPolicy_trans _)]
  show decide ((EventLevels.ofList (Footprint.arg2 a b v) ⊥ [la, lb] ⊥ ⊥).args (0 : Fin 2) ≤ o) =
    decide (la ≤ o)
  rw [EventLevels.ofList_arg2_fst]

/-- `o` sees the second operand of `put` iff `ℓb ≤ o`.

Proof: `o` sees the transition (`seenArg_of_trans_le`); then `ofList_arg2_snd`. -/
theorem seenArg_put1 (a b : Word) (v : unit_) :
    (multPolicy la lb).seenArg o ⟨.put, Footprint.arg2 a b v⟩ (1 : Fin 2) = decide (lb ≤ o) := by
  rw [SecurityPolicy.seenArg_of_trans_le (multPolicy_trans _)]
  show decide ((EventLevels.ofList (Footprint.arg2 a b v) ⊥ [la, lb] ⊥ ⊥).args (1 : Fin 2) ≤ o) =
    decide (lb ≤ o)
  rw [EventLevels.ofList_arg2_snd]

/-- `put` has an input `o` does not see when `o` misses one operand's level.

Proof: That operand is not seen. -/
theorem hasHigh_put (hh : ¬ la ≤ o ∨ ¬ lb ≤ o) (a b : Word) (v : unit_) :
    (multPolicy la lb).HasHighInput o ⟨.put, Footprint.arg2 a b v⟩ := by
  rcases hh with h | h
  · exact ⟨(0 : Fin 2), (seenArg_put0 a b v).trans (decide_eq_false h)⟩
  · exact ⟨(1 : Fin 2), (seenArg_put1 a b v).trans (decide_eq_false h)⟩

/-- `put` is not low for `o` when `o` misses one operand's level.

Proof: A low label has no hidden input. -/
theorem not_isLow_put (hh : ¬ la ≤ o ∨ ¬ lb ≤ o) (a b : Word) (v : unit_) :
    ¬ (multPolicy la lb).IsLow o ⟨.put, Footprint.arg2 a b v⟩ :=
  fun h => SecurityPolicy.not_hasHighInput_of_isLow h (hasHigh_put hh a b v)

/-- `put` is low for `o` when `o` sees both operands.

Proof: The transition and the return value are at `⊥`, and both arguments are seen. -/
theorem isLow_put_low (ha : la ≤ o) (hb : lb ≤ o) (a b : Word) (v : unit_) :
    (multPolicy la lb).IsLow o ⟨.put, Footprint.arg2 a b v⟩ := by
  refine ⟨multPolicy_trans _, fun k => ?_, bot_le⟩
  show (EventLevels.ofList (Footprint.arg2 a b v) ⊥ [la, lb] ⊥ ⊥).args k ≤ o
  rcases fin2 k with rfl | rfl
  · rw [EventLevels.ofList_arg2_fst]
    exact ha
  · rw [EventLevels.ofList_arg2_snd]
    exact hb

/-- `getA` is low: no argument, and its transition and return value are at `⊥`.

Proof: The level list is empty. -/
theorem isLow_getA (fp : Footprint) : (multPolicy la lb).IsLow o ⟨.getA, fp⟩ := by
  refine ⟨multPolicy_trans _, fun k => ?_, bot_le⟩
  show (EventLevels.ofList fp ⊥ [] ⊥ ⊥).args k ≤ o
  rw [EventLevels.ofList_nil_args]
  exact bot_le

/-- `getV` is low: no argument, and its transition and return value are at `⊥`.

Proof: The level list is empty. -/
theorem isLow_getV (fp : Footprint) : (multPolicy la lb).IsLow o ⟨.getV, fp⟩ := by
  refine ⟨multPolicy_trans _, fun k => ?_, bot_le⟩
  show (EventLevels.ofList fp ⊥ [] ⊥ ⊥).args k ≤ o
  rw [EventLevels.ofList_nil_args]
  exact bot_le

/-! #### The functional observer `↓F` -/

/-- Every method label projects to a visible label with the same name.

Proof: Every transition is seen (`projectF_of_trans_le`). -/
theorem projectF_eq (e : Label Method) :
    ∃ fp, (multPolicy la lb).projectF o (.vis e) = .vis ⟨e.name, fp⟩ :=
  ⟨_, SecurityPolicy.projectF_of_trans_le (multPolicy_trans e)⟩

/-- The multiplier's policy hides no method from `↓F`.

Proof: `projectF_eq`. -/
theorem multPolicy_noHighF (e : Label Method) : (multPolicy la lb).projectF o (.vis e) ≠ .τ := by
  intro h
  obtain ⟨fp, hfp⟩ := projectF_eq (la := la) (lb := lb) (o := o) e
  rw [hfp] at h
  cases h

/-- Labels with equal functional projections have the same method name.

Proof: `projectF_eq` on both sides. -/
theorem name_eq_of_projectF {e e' : Label Method}
    (h : (multPolicy la lb).projectF o (.vis e) = (multPolicy la lb).projectF o (.vis e')) :
    e.name = e'.name := by
  obtain ⟨fp, hfp⟩ := projectF_eq (la := la) (lb := lb) (o := o) e
  obtain ⟨fp', hfp'⟩ := projectF_eq (la := la) (lb := lb) (o := o) e'
  rw [hfp, hfp'] at h
  have h' := congrArg Event.name (LTSLabel.vis.inj h)
  exact h'

/-- The functional projection of a `put` label: its mask on the seen side.

Proof: `projectF_of_trans_le`. -/
theorem projectF_put (a b : Word) (v : unit_) :
    (multPolicy la lb).projectF o (.vis ⟨.put, Footprint.arg2 a b v⟩) =
      .vis ((multPolicy la lb).mask .seen o true ⟨.put, Footprint.arg2 a b v⟩) :=
  SecurityPolicy.projectF_of_trans_le (multPolicy_trans _)

/-- The functional projection of a `getV` label: its mask on the seen side, with the value.

Proof: `projectF_of_trans_le`. -/
theorem projectF_getV (v : Nat) :
    (multPolicy la lb).projectF o (.vis ⟨.getV, Footprint.arg0 v⟩) =
      .vis ((multPolicy la lb).mask .seen o true ⟨.getV, Footprint.arg0 v⟩) :=
  SecurityPolicy.projectF_of_trans_le (multPolicy_trans _)

/-- Masking two `put` labels for `o` gives the same label when the operands `o` sees agree,
whatever is shown of the return value.

Arguments:
* `v`: the return value.
* `r`: whether the return value may be shown.
* `ha`, `hb`: the operands agree where `o` sees them.

Proof: The masked operands agree (`seenArg_put0`, `seenArg_put1`); `mask_arg2_congr`. -/
theorem maskPut_congr {a b a' b' : Word} (v : unit_) (r : Bool) (ha : la ≤ o → a = a')
    (hb : lb ≤ o → b = b') :
    (multPolicy la lb).mask .seen o r ⟨.put, Footprint.arg2 a b v⟩ =
      (multPolicy la lb).mask .seen o r ⟨.put, Footprint.arg2 a' b' v⟩ := by
  have e0 : maskOpt ((multPolicy la lb).seenArg o ⟨.put, Footprint.arg2 a b v⟩ (0 : Fin 2)) a =
      maskOpt ((multPolicy la lb).seenArg o ⟨.put, Footprint.arg2 a b v⟩ (0 : Fin 2)) a' := by
    rw [seenArg_put0]
    by_cases h : la ≤ o
    · rw [ha h]
    · simp [maskOpt, h]
  have e1 : maskOpt ((multPolicy la lb).seenArg o ⟨.put, Footprint.arg2 a b v⟩ (1 : Fin 2)) b =
      maskOpt ((multPolicy la lb).seenArg o ⟨.put, Footprint.arg2 a b v⟩ (1 : Fin 2)) b' := by
    rw [seenArg_put1]
    by_cases h : lb ≤ o
    · rw [hb h]
    · simp [maskOpt, h]
  exact congrArg (fun fp => (⟨Method.put, fp⟩ : Label Method))
    (mask_arg2_congr v (fun k => (multPolicy la lb).seenArg o ⟨.put, Footprint.arg2 a b v⟩ k)
      (r && (multPolicy la lb).seenRet o ⟨.put, Footprint.arg2 a b v⟩) e0 e1)

/-- What the functional observer sees of a `put` label.

Proof: `observerF_of_trans_le`. -/
theorem observerF_put (a b : Word) (v : unit_) :
    (multPolicy la lb).observerF o ⟨.put, Footprint.arg2 a b v⟩ =
      some ((multPolicy la lb).mask .seen o true ⟨.put, Footprint.arg2 a b v⟩) :=
  SecurityPolicy.observerF_of_trans_le (multPolicy_trans _)

/-- The functional observer sees the same of two `put` labels when the operands `o` sees agree.

Proof: `observerF_put` on both sides, then `maskPut_congr`. -/
theorem observerF_put_congr {a b a' b' : Word} (v : unit_) (ha : la ≤ o → a = a')
    (hb : lb ≤ o → b = b') :
    (multPolicy la lb).observerF o ⟨.put, Footprint.arg2 a b v⟩ =
      (multPolicy la lb).observerF o ⟨.put, Footprint.arg2 a' b' v⟩ := by
  rw [observerF_put, observerF_put]
  exact congrArg some (maskPut_congr v true ha hb)

/-- Two `put` labels have the same functional projection when the operands `o` sees agree.

Proof: `observerF_put_congr`. -/
theorem projectF_put_congr {a b a' b' : Word} (v : unit_) (ha : la ≤ o → a = a')
    (hb : lb ≤ o → b = b') :
    (multPolicy la lb).projectF o (.vis ⟨.put, Footprint.arg2 a b v⟩) =
      (multPolicy la lb).projectF o (.vis ⟨.put, Footprint.arg2 a' b' v⟩) :=
  congrArg LTSLabel.ofOption (observerF_put_congr v ha hb)

/-- Two `getV` labels with the same functional projection return the same value.

Proof: The return value is at `⊥`, so every observer sees it (`seenRet_multPolicy`). -/
theorem getV_inj {v v' : Nat}
    (h : (multPolicy la lb).projectF o (.vis ⟨.getV, Footprint.arg0 v⟩) =
      (multPolicy la lb).projectF o (.vis ⟨.getV, Footprint.arg0 v'⟩)) : v = v' := by
  rw [projectF_getV, projectF_getV] at h
  have h1 := congrArg Event.footprint (LTSLabel.vis.inj h)
  have h2 : maskOpt ((multPolicy la lb).seenRet o ⟨.getV, Footprint.arg0 v⟩) v =
      maskOpt ((multPolicy la lb).seenRet o ⟨.getV, Footprint.arg0 v'⟩) v' :=
    eq_of_heq (fp_ret_heq h1)
  simp only [seenRet_multPolicy] at h2
  first
    | exact Option.some.inj h2
    | simpa using h2

/-! #### The timing observer `↓T` -/

/-- The timing projection of a `put` label: its mask on the seen side, without the return value.

Proof: `projectT_of_trans_le`. -/
theorem projectT_put (a b : Word) (v : unit_) :
    (multPolicy la lb).projectT o (.vis ⟨.put, Footprint.arg2 a b v⟩) =
      .vis ((multPolicy la lb).mask .seen o false ⟨.put, Footprint.arg2 a b v⟩) :=
  SecurityPolicy.projectT_of_trans_le (multPolicy_trans _)

/-- What the timing observer sees of a `put` label: never the return value.

Proof: `observerT_of_trans_le`. -/
theorem observerT_put (a b : Word) (v : unit_) :
    (multPolicy la lb).observerT o ⟨.put, Footprint.arg2 a b v⟩ =
      some ((multPolicy la lb).mask .seen o false ⟨.put, Footprint.arg2 a b v⟩) :=
  SecurityPolicy.observerT_of_trans_le (multPolicy_trans _)

/-- The timing observer sees the same of two `put` labels when the operands `o` sees agree.

Proof: `observerT_put` on both sides, then `maskPut_congr`. -/
theorem observerT_put_congr {a b a' b' : Word} (v : unit_) (ha : la ≤ o → a = a')
    (hb : lb ≤ o → b = b') :
    (multPolicy la lb).observerT o ⟨.put, Footprint.arg2 a b v⟩ =
      (multPolicy la lb).observerT o ⟨.put, Footprint.arg2 a' b' v⟩ := by
  rw [observerT_put, observerT_put]
  exact congrArg some (maskPut_congr v false ha hb)

/-- Two `put` labels have the same timing projection when the operands `o` sees agree.

Proof: `observerT_put_congr`. -/
theorem projectT_put_congr {a b a' b' : Word} (v : unit_) (ha : la ≤ o → a = a')
    (hb : lb ≤ o → b = b') :
    (multPolicy la lb).projectT o (.vis ⟨.put, Footprint.arg2 a b v⟩) =
      (multPolicy la lb).projectT o (.vis ⟨.put, Footprint.arg2 a' b' v⟩) :=
  congrArg LTSLabel.ofOption (observerT_put_congr v ha hb)

/-- Two `getV` labels have the same timing projection: `↓T` never shows the returned value.

Proof: Both are the mask without the return value, and `getV` has no argument. -/
theorem projectT_getV_congr (v v' : Nat) :
    (multPolicy la lb).projectT o (.vis ⟨.getV, Footprint.arg0 v⟩) =
      (multPolicy la lb).projectT o (.vis ⟨.getV, Footprint.arg0 v'⟩) := by
  rw [SecurityPolicy.projectT_of_trans_le (multPolicy_trans _),
    SecurityPolicy.projectT_of_trans_le (multPolicy_trans _)]
  first
    | rfl
    | done

/-- Every method label has a visible timing projection with the same name.

Proof: Every transition is seen (`projectT_of_trans_le`). -/
theorem projectT_eq (e : Label Method) :
    ∃ fp, (multPolicy la lb).projectT o (.vis e) = .vis ⟨e.name, fp⟩ :=
  ⟨_, SecurityPolicy.projectT_of_trans_le (multPolicy_trans e)⟩

/-- The multiplier's policy hides no method from `↓T`.

Proof: `projectT_eq`. -/
theorem multPolicy_noHighT (e : Label Method) : (multPolicy la lb).projectT o (.vis e) ≠ .τ := by
  intro h
  obtain ⟨fp, hfp⟩ := projectT_eq (la := la) (lb := lb) (o := o) e
  rw [hfp] at h
  cases h

/-- Labels with equal timing projections have the same method name.

Proof: `projectT_eq` on both sides. -/
theorem name_eq_of_projectT {e e' : Label Method}
    (h : (multPolicy la lb).projectT o (.vis e) = (multPolicy la lb).projectT o (.vis e')) :
    e.name = e'.name := by
  obtain ⟨fp, hfp⟩ := projectT_eq (la := la) (lb := lb) (o := o) e
  obtain ⟨fp', hfp'⟩ := projectT_eq (la := la) (lb := lb) (o := o) e'
  rw [hfp, hfp'] at h
  exact congrArg Event.name (LTSLabel.vis.inj h)

/-! #### Indices -/

/-- The hidden inputs of a `put` label: its mask on the hidden side.

Proof: By definition. -/
theorem highInputs_put (a b : Word) (v : unit_) :
    (multPolicy la lb).highInputs o ⟨.put, Footprint.arg2 a b v⟩ =
      ⟨.put, maskFootprint (Footprint.arg2 a b v)
        (fun k => !((multPolicy la lb).seenArg o ⟨.put, Footprint.arg2 a b v⟩ k)) false⟩ :=
  rfl

/-- `put` labels with the same hidden inputs agree on the operands `o` does not see.

Proof: `highInputs` shows exactly those operands; `mask_arg2_inj`. -/
theorem hi_inj {a₁ b₁ a₂ b₂ : Word} {v₁ v₂ : unit_}
    (h : (multPolicy la lb).highInputs o ⟨.put, Footprint.arg2 a₁ b₁ v₁⟩ =
      (multPolicy la lb).highInputs o ⟨.put, Footprint.arg2 a₂ b₂ v₂⟩) :
    (¬ la ≤ o → a₁ = a₂) ∧ (¬ lb ≤ o → b₁ = b₂) := by
  rw [highInputs_put, highInputs_put] at h
  obtain ⟨h0, h1⟩ := mask_arg2_inj (Event.mk.inj h).2
  refine ⟨fun hl => ?_, fun hl => ?_⟩
  · simpa [seenArg_put0, hl] using h0
  · simpa [seenArg_put1, hl] using h1

/-- `canon` only depends on the operands `o` does not see.

Proof: `keep` zeroes the others. -/
theorem canon_congr {a₁ b₁ a₂ b₂ : Word} (ha : ¬ la ≤ o → a₁ = a₂) (hb : ¬ lb ≤ o → b₁ = b₂) :
    canon (decide (la ≤ o)) (decide (lb ≤ o)) a₁ b₁ =
      canon (decide (la ≤ o)) (decide (lb ≤ o)) a₂ b₂ := by
  have e0 : keep (decide (la ≤ o)) a₁ = keep (decide (la ≤ o)) a₂ := by
    by_cases h : la ≤ o
    · simp [keep, h]
    · simp [keep, h, ha h]
  have e1 : keep (decide (lb ≤ o)) b₁ = keep (decide (lb ≤ o)) b₂ := by
    by_cases h : lb ≤ o
    · simp [keep, h]
    · simp [keep, h, hb h]
  apply Subtype.ext
  show (keep (decide (la ≤ o)) a₁, keep (decide (lb ≤ o)) b₁) =
    (keep (decide (la ≤ o)) a₂, keep (decide (lb ≤ o)) b₂)
  rw [e0, e1]

/-- `gIdx` decodes the hidden inputs of `put a b` to `canon a b`.

Proof: `gIdx` picks some `put a' b'` with the same hidden inputs; by `hi_inj` it has the same
hidden operands, so `canon_congr` applies. -/
theorem g_put (a b : Word) (v : unit_) :
    gIdx la lb o ((multPolicy la lb).highInputs o ⟨.put, Footprint.arg2 a b v⟩) =
      canon (decide (la ≤ o)) (decide (lb ≤ o)) a b := by
  have h : ∃ (a' b' : Word) (v' : unit_),
      (multPolicy la lb).highInputs o ⟨.put, Footprint.arg2 a b v⟩ =
        (multPolicy la lb).highInputs o ⟨.put, Footprint.arg2 a' b' v'⟩ := ⟨a, b, v, rfl⟩
  rw [gIdx, dif_pos h]
  obtain ⟨v₀, hv₀⟩ := Classical.choose_spec (Classical.choose_spec h)
  obtain ⟨ha, hb⟩ := hi_inj hv₀
  exact canon_congr (fun hl => (ha hl).symm) (fun hl => (hb hl).symm)

/-- The index of a `put` with an operand `o` does not see is `canon a b`.

Proof: `idx_of_hasHighInput`, then `g_put`. -/
theorem idx_put (hh : ¬ la ≤ o ∨ ¬ lb ≤ o) (a b : Word) (v : unit_) :
    (multPolicy la lb).idx o (gIdx la lb o) ⟨.put, Footprint.arg2 a b v⟩ =
      canon (decide (la ≤ o)) (decide (lb ≤ o)) a b := by
  rw [SecurityPolicy.idx_of_hasHighInput _ _ _ (hasHigh_put hh a b v)]
  exact g_put a b v

/-- A `put` whose hidden operands are overwritten by the index `i` passes the filter of index `i`.

Proof: If `o` sees both operands, `put` is low. Otherwise its index is `canon`, which is `i` by
`canon_ow`. -/
theorem filter_put_ow (i : MultIdx la lb o) (a b : Word) (v : unit_) :
    (multPolicy la lb).low o (.vis ⟨.put, Footprint.arg2 (ow (decide (la ≤ o)) i.val.1 a)
        (ow (decide (lb ≤ o)) i.val.2 b) v⟩) ∨
      (multPolicy la lb).idxL o (gIdx la lb o) (.vis ⟨.put, Footprint.arg2
        (ow (decide (la ≤ o)) i.val.1 a) (ow (decide (lb ≤ o)) i.val.2 b) v⟩) = i := by
  by_cases hh : ¬ la ≤ o ∨ ¬ lb ≤ o
  · right
    show (multPolicy la lb).idx o (gIdx la lb o) ⟨.put, Footprint.arg2
      (ow (decide (la ≤ o)) i.val.1 a) (ow (decide (lb ≤ o)) i.val.2 b) v⟩ = i
    rw [idx_put hh]
    exact canon_ow i a b
  · left
    have h0 : la ≤ o := by
      by_contra h
      exact hh (.inl h)
    have h1 : lb ≤ o := by
      by_contra h
      exact hh (.inr h)
    exact isLow_put_low h0 h1 _ _ v

end Policy

end ReachingStar.Bluespec.Multiplier.Taint

end LabelsOfMultiplier

/-! ## Part 4. Correctness -/

section CorrectnessOfMultiplier

/-!
### The multiplier is correct (verified)

* `multiplier_refinement`: the structured refinement of `SpecModule` by `ImplModule` (local
  confluence, reconvergence, `flush`, the loop invariant `mulInv`, strong normalisation of the
  rules).
* `multiplier_initial_refinement`: the idle initial states are related.
* `multiplier_equivalence`: `ImplModule` and `SpecModule` are equivalent (Star's `equivalence`).

The loop invariant and its lemmas (`mulInv`, `mulInv_initial`, `mulInv_step`, `mulInv_done`,
`mulInv_reaches_done`, `mulInv_rule_preserved`) are public: the properties of Part 5 use them.
Everything up to the line `OKAY UNTIL HERE` is kept as verified.
-/

open BluespecPrelude
open BluespecVerification
open ReachingStar.Security

namespace ReachingStar.Bluespec.Multiplier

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
def mulInv (result : Nat) (s : ImplModule.State) : Prop :=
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
theorem topPlace_eq_pow :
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
theorem radix_value_step (a b carry lo k : Nat) :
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
theorem radix_prod_step (lo digit k : Nat)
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
theorem radix_lo_bound (lo digit k : Nat)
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
theorem mulInv_initial (v1 v2 : Nat) :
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
theorem mulInv_done {result : Nat} {s : ImplModule.State}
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
theorem mulInv_step {result : Nat} {s : ImplModule.State}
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
theorem rule_measure_decreases {s s' : ImplModule.State}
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
theorem mulInv_reaches_done {result : Nat} {s : ImplModule.State}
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
simulations, one per direction, in the style of `const_equivalence`. -/

/-- The rules are deterministic: two rule steps from one state end in the same state.

Arguments:
* `h₁`, `h₂`: the two rule steps from `s`.

Proof: The same rule is deterministic; `mulStep` and `mulStepFast` are never both enabled, because
their guards need `a ≠ 0` and `a = 0`. -/
theorem getARule_deterministic {s s₁ s₂ : ImplModule.State}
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
theorem rule_needs_busy {i i' : ImplModule.State}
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
theorem mulInv_rule_preserved {result : Nat} {s s' : ImplModule.State}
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
def implSpecRel (i : ImplModule.State) (s : SpecModule.State) : Prop :=
  i.busy = s.busy ∧ (i.busy = true → mulInv s.result i)

/-- The backward relation, for `SpecModule` simulated by `ImplModule`: `busy` agrees, and while busy
the implementation has finished and holds the specification's result.

Arguments:
* `s`: the specification state.
* `i`: the implementation state. -/
def specImplRel (s : SpecModule.State) (i : ImplModule.State) : Prop :=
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

end CorrectnessOfMultiplier

/-! ## Part 5. Properties -/

section SpecImplModules

open BluespecPrelude
open BluespecVerification
open ReachingStar.Security

namespace ReachingStar.Bluespec.Multiplier

/-! ### 5.1 The specification and the implementation as modules

`multiplier_equivalence` uses Star's `equivalence`: one simulation in each direction, with two
different relations. Here the same correctness is stated with the relations of file 2 between the
two modules (`Module.equivalent k`, on their ORAAT semantics), with one relation for both
directions (a bisimulation).

* `multiplier_equivalenceHat`: `⟦ImplModule⟧_ORAAT` and `⟦SpecModule⟧_ORAAT` are equivalent in
  Milner's sense (`Module.equivalent .milner`): the implementation's rule steps are matched by no step of
  the specification.
* `multiplier_not_equivalence`: they are not equivalent in the sense of Definition 2
  (`Module.equivalent .weak`), where a `τ` step must be matched by at least one `τ` step: the
  specification has no rules. Hence not strongly equivalent either (`multiplier_not_strongEquivalence`). -/

/-- The idle state of `SpecModule`: its initial state. -/
def specIdle : SpecModule.State := ReachingStar.MultiplierSpec.init_state

/-- `implSpecRel` is a Milner weak bisimulation between `⟦ImplModule⟧_ORAAT` and
`⟦SpecModule⟧_ORAAT`.

Proof: `implSpecRel i s`: `busy` agrees, and while busy the implementation satisfies the loop
invariant for the specification's result.
* A rule step of the implementation needs `busy` and keeps `mulInv` (`mulInv_rule_preserved`); the
  specification answers with no step.
* `put` on either side is answered by `put` on the other: both are idle, and the invariant starts
  (`mulInv_initial`).
* `getA` or `getV` of the implementation is ready only at `step = width`, where `prod` is the
  result (`mulInv_done`); the specification, busy, answers with the same call.
* `getA` or `getV` of the specification: the implementation, busy, first runs its rules to the end
  (`mulInv_reaches_done`), then answers with the same call.
* The specification has no rules. -/
theorem implSpecRel_isEquivalenceHat :
    LTS.IsEquivalenceHat (ImplModule.oraat idleI) (SpecModule.oraat specIdle) implSpecRel := by
  intro i s hR l
  obtain ⟨hbusy, hinv⟩ := hR
  constructor
  -- a step of the implementation
  · intro i' hst
    cases l with
    | τ =>
      have hr : ImplModule.getARule i i' := Module.oraat_tau_iff.mp hst
      have hib : i.busy = true := rule_needs_busy hr
      have hinv' : mulInv s.result i' := mulInv_rule_preserved (hinv hib) hr
      have hb' : i'.busy = true := by
        obtain ⟨_, hb', -⟩ := hinv'
        exact hb'
      exact ⟨s, Relation.ReflTransGen.refl, hb'.trans (hib.symm.trans hbusy), fun _ => hinv'⟩
    | vis e =>
      have hm := Module.oraat_vis_iff.mp hst
      obtain ⟨name, fp⟩ := e
      cases name with
      | put =>
        obtain ⟨v1, v2, v, hact, rfl, hrdy⟩ := hm
        have hi' : i' = ReachingStar.MultiplierImpl.init_state v1 v2 :=
          (congrArg (fun r => r.avAction_) hact).symm
        have hnb : i.busy = false := by
          cases h : i.busy
          · rfl
          · simp [ReachingStar.MultiplierImpl.meth_RDY_put, h] at hrdy
        subst hi'
        cases v
        have hsm : SpecModule.getMethod s ⟨.put, Footprint.arg2 v1 v2 Unit_⟩
            { result := (v1.toNat * v2.toNat) % ReachingStar.MultiplierSpec.modulus,
              busy := true } := by
          refine ⟨v1, v2, Unit_, rfl, rfl, ?_⟩
          simp [ReachingStar.MultiplierSpec.meth_RDY_put, ← hbusy, hnb]
        exact ⟨_, LTS.WeakStep.of_step (Module.oraat_vis_iff.mpr hsm), rfl,
          fun _ => mulInv_initial v1.toNat v2.toNat⟩
      | getA =>
        obtain ⟨v, hact, rfl, hrdy⟩ := hm
        have hi' : i' = { i with busy := false } :=
          (congrArg (fun r => r.avAction_) hact).symm
        have hib : i.busy = true := by
          cases h : i.busy
          · simp [ReachingStar.MultiplierImpl.meth_RDY_getA, h] at hrdy
          · rfl
        subst hi'
        cases v
        have hsm : SpecModule.getMethod s ⟨.getA, Footprint.arg0 Unit_⟩ { s with busy := false } := by
          refine ⟨Unit_, rfl, rfl, ?_⟩
          simp [ReachingStar.MultiplierSpec.meth_RDY_getA, ← hbusy, hib]
        exact ⟨_, LTS.WeakStep.of_step (Module.oraat_vis_iff.mpr hsm), rfl,
          fun h => by simp at h⟩
      | getV =>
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
        have hsm : SpecModule.getMethod s ⟨.getV, Footprint.arg0 v⟩ s := by
          refine ⟨v, ?_, rfl, ?_⟩
          · simp only [ReachingStar.MultiplierSpec.meth_getV, ← hv, hprod]
          · simp [ReachingStar.MultiplierSpec.meth_RDY_getV, ← hbusy, hib.1]
        exact ⟨s, LTS.WeakStep.of_step (Module.oraat_vis_iff.mpr hsm), hbusy, hinv⟩
  -- a step of the specification
  · intro s' hst
    cases l with
    | τ =>
      obtain ⟨r, -⟩ := Module.oraat_tau_iff.mp hst
      cases r
    | vis e =>
      have hm := Module.oraat_vis_iff.mp hst
      obtain ⟨name, fp⟩ := e
      cases name with
      | put =>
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
        have him : ImplModule.getMethod i ⟨.put, Footprint.arg2 v1 v2 Unit_⟩
            (ReachingStar.MultiplierImpl.init_state v1 v2) := by
          refine ⟨v1, v2, Unit_, rfl, rfl, ?_⟩
          simp [ReachingStar.MultiplierImpl.meth_RDY_put, hbusy, hsb]
        exact ⟨_, LTS.WeakStep.of_step (Module.oraat_vis_iff.mpr him), rfl,
          fun _ => mulInv_initial v1.toNat v2.toNat⟩
      | getA =>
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
        obtain ⟨t, hrun, hdone, hinvt⟩ := mulInv_reaches_done (hinv hib)
        have htb : t.busy = true := by
          obtain ⟨_, hb, -⟩ := hinvt
          exact hb
        have him : ImplModule.getMethod t ⟨.getA, Footprint.arg0 Unit_⟩ { t with busy := false } := by
          refine ⟨Unit_, rfl, rfl, ?_⟩
          simp [ReachingStar.MultiplierImpl.meth_RDY_getA, htb, hdone]
        exact ⟨{ t with busy := false },
          ⟨t, { t with busy := false }, Module.oraat_tauStar hrun, Module.oraat_vis_iff.mpr him,
            Relation.ReflTransGen.refl⟩,
          rfl, fun h => by simp at h⟩
      | getV =>
        obtain ⟨v, hact, rfl, hrdy⟩ := hm
        have hv : s.result = v := congrArg (fun r => r.avValue_) hact
        have hs' : s' = s := (congrArg (fun r => r.avAction_) hact).symm
        rw [hs']
        have hsb : s.busy = true := by
          cases h : s.busy
          · simp [ReachingStar.MultiplierSpec.meth_RDY_getV, h] at hrdy
          · rfl
        have hib : i.busy = true := hbusy.trans hsb
        obtain ⟨t, hrun, hdone, hinvt⟩ := mulInv_reaches_done (hinv hib)
        have htb : t.busy = true := by
          obtain ⟨_, hb, -⟩ := hinvt
          exact hb
        have hprod : t.prod = s.result := mulInv_done hinvt hdone
        have him : ImplModule.getMethod t ⟨.getV, Footprint.arg0 v⟩ t := by
          refine ⟨v, ?_, rfl, ?_⟩
          · simp only [ReachingStar.MultiplierImpl.meth_getV, hprod, hv]
          · simp [ReachingStar.MultiplierImpl.meth_RDY_getV, htb, hdone]
        exact ⟨t,
          ⟨t, t, Module.oraat_tauStar hrun, Module.oraat_vis_iff.mpr him,
            Relation.ReflTransGen.refl⟩,
          htb.trans hsb.symm, fun _ => hinvt⟩

/-- `ImplModule` and `SpecModule`, from their idle states, are equivalent in Milner's sense: one
weak bisimulation, `implSpecRel`, relates them.

Proof: `implSpecRel_isEquivalenceHat`; the idle states are related (neither is busy). -/
theorem multiplier_equivalenceHat :
    Module.equivalent .milner ImplModule idleI SpecModule specIdle :=
  ⟨implSpecRel, implSpecRel_isEquivalenceHat, rfl, fun h => absurd h (by decide)⟩

/-- The Milner equivalence of the implementation and the specification in the form of file 2's
`LTS.EquivalentVia`: one relation, `implSpecRel`, used both ways, the two ORAAT LTSs and the two
idle states.

Proof: `LTS.equivalentVia_iff` with `implSpecRel_isEquivalenceHat`; the idle states are related. -/
theorem multiplier_equivalentVia :
    LTS.EquivalentVia .milner implSpecRel (ImplModule.oraat idleI) idleI
      (SpecModule.oraat specIdle) specIdle :=
  LTS.equivalentVia_iff.mpr ⟨implSpecRel_isEquivalenceHat, rfl, fun h => absurd h (by decide)⟩

/-- Milner simulation of the implementation by the specification: every step of
`⟦ImplModule⟧_ORAAT` is answered by `⟦SpecModule⟧_ORAAT` in Milner's way (a rule step by no step,
a call by the same call), along `implSpecRel`.

Proof: The first half of the bisimulation of `multiplier_equivalentVia`
(`LTS.isBisim_iff_isSimBy`). -/
theorem multiplier_milnerSim_impl_spec :
    EquivalenceKind.milner.IsSim (ImplModule.oraat idleI) (SpecModule.oraat specIdle)
      implSpecRel :=
  (LTS.isBisim_iff_isSimBy.mp multiplier_equivalentVia.1).1

/-- Milner simulation of the specification by the implementation, along `implSpecRel` read
backwards: every call of the specification is answered by the implementation, after it runs its
rules to the end.

Proof: The second half of the bisimulation of `multiplier_equivalentVia`
(`LTS.isBisim_iff_isSimBy`). -/
theorem multiplier_milnerSim_spec_impl :
    EquivalenceKind.milner.IsSim (SpecModule.oraat specIdle) (ImplModule.oraat idleI)
      (fun s i => implSpecRel i s) :=
  (LTS.isBisim_iff_isSimBy.mp multiplier_equivalentVia.1).2


/-- `ImplModule` and `SpecModule` are not equivalent in the sense of Definition 2
(`Module.equivalent .weak`), where a `τ` step must be matched by at least one `τ` step.

Proof: After `put(1, 1)`, the implementation can fire a rule (the path to the end of
`mulInv_reaches_done` is not empty, since `step` starts at `0`). The specification has no rules, so
it has no `τ` step to answer with. -/
theorem multiplier_not_equivalence :
    ¬ Module.equivalent .weak ImplModule idleI SpecModule specIdle := by
  rintro ⟨R, hR, hinit⟩
  have hRI : R idleI specIdle := hinit
  have hput : ImplModule.getMethod idleI ⟨.put, Footprint.arg2 (1 : Word) (1 : Word) Unit_⟩
      (ReachingStar.MultiplierImpl.init_state 1 1) :=
    ⟨1, 1, Unit_, rfl, rfl, rfl⟩
  obtain ⟨s₁, -, hR₁⟩ := (hR _ _ hRI _).1 _ (Module.oraat_vis_iff.mpr hput)
  -- the implementation can fire a rule after `put(1, 1)`
  obtain ⟨t, hrun, hdone, -⟩ :=
    mulInv_reaches_done (mulInv_initial (1 : Word).toNat (1 : Word).toNat)
  obtain ⟨c, hr⟩ : ∃ c, ImplModule.getARule (ReachingStar.MultiplierImpl.init_state 1 1) c := by
    rcases Relation.ReflTransGen.cases_head hrun with h | ⟨c, hr, -⟩
    · subst h
      exact absurd hdone (by decide)
    · exact ⟨c, hr⟩
  -- the specification cannot answer that `τ` step
  obtain ⟨_, ⟨_, _, -, hst, -⟩, -⟩ := (hR _ _ hR₁ .τ).1 _ (Module.oraat_tau_iff.mpr hr)
  obtain ⟨r, -⟩ := Module.oraat_tau_iff.mp hst
  cases r

/-- `ImplModule` and `SpecModule` are not strongly equivalent.

Proof: A strong equivalence is a weak one (`Module.equivalent.mono`), which
`multiplier_not_equivalence` rules out. -/
theorem multiplier_not_strongEquivalence :
    ¬ Module.equivalent .strong ImplModule idleI SpecModule specIdle :=
  fun h => multiplier_not_equivalence (h.mono (by decide))

/-! ### The constant multiplier and its specification (Star's `equivalence`)

`ConstImpl` always returns `0` from `getV`; its specification `SpecConstModule` too. They are
equivalent in Star's sense (`const_equivalence`), and, as modules of file 4, in Milner's sense
(`const_equivalenceHat`) but not in the weak or strong sense (`const_not_equivalence`). `ImplModule`
is equivalent to no multiplier that always returns the same value (`impl_not_equivalence_implOf`,
and `impl_not_equivalenceHat_implOf` for the relations of file 2). -/


/-- The relation from `ConstImpl` to `SpecConstModule`: the same `busy`.

Arguments:
* `i`: the implementation state.
* `s`: the specification state. -/
def constRel (i : ReachingStar.MultiplierImpl.State) (s : ReachingStar.MultiplierSpec.State) : Prop :=
  i.busy = s.busy

/-- The relation from `SpecConstModule` to `ConstImpl`: the same `busy`, and a busy implementation
has finished.

Arguments:
* `s`: the specification state.
* `i`: the implementation state. -/
def constBackRel (s : ReachingStar.MultiplierSpec.State) (i : ReachingStar.MultiplierImpl.State) : Prop :=
  i.busy = s.busy ∧ ( i.busy = true → i.step = ReachingStar.MultiplierImpl.width )

/-- The initial state of `SpecConstModule`. -/
def constSpecInit : ReachingStar.MultiplierSpec.State :=
  { result := 0, busy := false }



/-- A busy state `n` steps before the end reaches, by rules of `ConstImpl`, a busy state that has
finished.

Arguments:
* `n`: the number of steps left.

Proof: By induction on `n`: `mulStepFast` finishes at once when `a = 0`, otherwise one `mulStep`
leaves `n - 1` steps. -/
theorem const_drain : ∀ n (i : ReachingStar.MultiplierImpl.State), i.busy = true →
    i.step + n = ReachingStar.MultiplierImpl.width →
    ∃ i'', Relation.ReflTransGen ConstImpl.getARule i i'' ∧ i''.busy = true ∧
      i''.step = ReachingStar.MultiplierImpl.width := by
  intro n
  -- proof by induction 
  induction n with
  -- base case 
  | zero =>
    intros i hb hs
    exists i
  -- induction step 
  | succ n ih =>
    intros i hb hs
    by_cases ha : i.a = 0
    -- mulStepFast case 
    · exists { i with prod := i.a, step := ReachingStar.MultiplierImpl.width }
      constructor
      · apply Relation.ReflTransGen.single
        exists .mulStepFast
        unfold ConstImpl ImplOf Module.getRule ofRule MultiplierImpl.rule_mulStepFast
        simp_all
        omega
      · simp_all
    -- mulstep  case 
    · have hnext := ih
        { i with b := i.b / MultiplierImpl.base
                 prod := (MultiplierImpl.stepSum i % MultiplierImpl.base)
                   * MultiplierImpl.topPlace + i.prod / MultiplierImpl.base
                 carry := MultiplierImpl.stepSum i / MultiplierImpl.base
                 step := i.step + 1 } hb (by simp; omega)
      rcases hnext with ⟨i'', hr, hb'', hs''⟩
      exists i''
      constructor
      · apply Relation.ReflTransGen.head _ hr
        exists .mulStep
        unfold ConstImpl ImplOf Module.getRule ofRule MultiplierImpl.rule_mulStep
        simp_all
        omega
      · exact ⟨hb'', hs''⟩

/-- `ConstImpl` is equivalent to its specification `SpecConstModule`.

Proof: Two simulations: `constRel` (same `busy`) from the implementation, and `constBackRel` from
the specification, where a `put` of the specification is followed by `const_drain`. -/
theorem const_equivalence :
    equivalence ConstImpl SpecConstModule := by
  -- equivalence is two ways implication
  constructor

  -- Breaking simulation into both directions 
  · unfold simulation
     -- introducing the relation 
    exists constRel   
    constructor
    --proving the three properties of simulation
    -- starting states must be related
    · intros i h
      -- there exists a init state 
      exists constSpecInit
      constructor 
      constructor
      unfold ConstImpl ImplOf  at h 
      simp at h
      rw [ h]
      unfold constRel constSpecInit
      simp_all

    -- internal cases :  pairs of intenal states going through a rule should still be connected 
    · intros i i' s hi R 
      rcases hi with  ⟨ r,h⟩ 
      cases r
      -- rule is mulStep
      · unfold ConstImpl ImplOf at h
        unfold Module.getRule  at h
        simp_all
        unfold ofRule at h
        unfold MultiplierImpl.rule_mulStep at h
        simp_all
        unfold constRel 
        exists s
        constructor 
        · exact Relation.ReflTransGen.refl
        · split at h 
          · simp_all
            rw [← h ]
            unfold constRel at R
            simp_all
          · simp at h
      -- rule is mulStepFast
      · unfold ConstImpl ImplOf at h
        unfold Module.getRule  at h
        simp_all
        unfold ofRule at h
        unfold MultiplierImpl.rule_mulStepFast at h
        simp_all
        exists s
        constructor
        · exact Relation.ReflTransGen.refl
        · split at h
          · simp at h
            rw [← h]
            unfold constRel at R
            unfold constRel
            simp_all
          · simp at  h
    -- external cases 
    · intros i m i' s hm R
      rcases m with ⟨name, fp⟩
      cases name
      -- methods (externals rules), the follow the following sturcture
      -- Unfolding the ConstImpl def 
      -- isntantiating the two linked states
      -- unfolding wih the proposed relation 
      -- proving the relative transitive closure and the relation between the two starting, linked states
      · -- put
        unfold ConstImpl ImplOf Module.getMethod ofAVMethod2 at hm
        simp at hm
        rcases hm with ⟨v1, v2, v, hput, hfp, hrdy⟩
        exists { result := (v1.toNat * v2.toNat) % MultiplierSpec.modulus, busy := true }
        exists { result := (v1.toNat * v2.toNat) % MultiplierSpec.modulus, busy := true }
        constructor
        · unfold SpecConstModule Module.getMethod ofAVMethod2
          exists v1, v2, v
          unfold constRel at R
          simp_all [MultiplierImpl.meth_RDY_put, MultiplierSpec.meth_RDY_put, MultiplierSpec.meth_put]
          exact ⟨rfl, rfl⟩
        · constructor
          · exact Relation.ReflTransGen.refl
          · unfold MultiplierImpl.meth_put at hput
            simp at hput
            rw [← hput]
            unfold constRel
            rfl
      · -- getA 
        unfold ConstImpl ImplOf Module.getMethod ofAVMethod0 at hm
        simp at hm
        rcases hm with ⟨v, hgetA, hfp, hrdy⟩
        exists { s with busy := false }
        exists { s with busy := false }
        constructor
        · unfold SpecConstModule Module.getMethod ofAVMethod0
          exists v
          unfold constRel at R
          simp_all [MultiplierImpl.meth_RDY_getA, MultiplierSpec.meth_RDY_getA, MultiplierSpec.meth_getA]
        · constructor
          · exact Relation.ReflTransGen.refl
          · unfold MultiplierImpl.meth_getA at hgetA
            simp at hgetA
            rw [← hgetA]
            unfold constRel
            rfl
      · --getV
        unfold ConstImpl ImplOf Module.getMethod ofAVMethod0 at hm
        simp at hm
        rcases hm with ⟨v, hgetV, hfp, hrdy⟩
        exists s
        exists s
        constructor
        · unfold SpecConstModule Module.getMethod ofAVMethod0
          exists v
          unfold constRel at R
          unfold getVWith at hgetV
          simp_all [specConstGetV, MultiplierImpl.meth_RDY_getV, MultiplierSpec.meth_RDY_getV]
        · constructor
          · exact Relation.ReflTransGen.refl
          · unfold getVWith at hgetV
            simp at hgetV
            rw [← hgetV.2]
            exact R
    -- Second implication
  · unfold simulation
    exists constBackRel
    constructor
    -- startign state     
    · intros s h
      exists { a := 0, b := 0, prod := 0, carry := 0, step := 0, busy := false }
      constructor
      · rfl
      · unfold SpecConstModule at h
        simp at h
        rw [h]
        unfold constBackRel
        simp_all
    -- internal state 
    · intros s s' i hs R
      rcases hs with ⟨r, h⟩
      cases r
    -- external states
    -- mainly follow the logic from the first implication except for the put function with the special const_drain function   
    · intros s m s' i hm R
      rcases m with ⟨name, fp⟩
      cases name
      -- put 
      ·
        unfold SpecConstModule Module.getMethod ofAVMethod2 at hm
        simp at hm
        rcases hm with ⟨v1, v2, v, hput, hfp, hrdy⟩
        have hdrain := const_drain MultiplierImpl.width (MultiplierImpl.init_state v1 v2) rfl
          (by unfold MultiplierImpl.init_state; simp)
        rcases hdrain with ⟨i'', hr, hb'', hs''⟩
        exists MultiplierImpl.init_state v1 v2
        exists i''
        constructor
        · unfold ConstImpl ImplOf Module.getMethod ofAVMethod2
          exists v1, v2, v
          unfold constBackRel at R
          simp_all [MultiplierImpl.meth_RDY_put, MultiplierSpec.meth_RDY_put, MultiplierImpl.meth_put]
          exact ⟨rfl, rfl⟩
        · constructor
          · exact hr
          · unfold MultiplierSpec.meth_put at hput
            simp at hput
            rw [← hput]
            unfold constBackRel
            simp_all
      -- getA
      ·
        unfold SpecConstModule Module.getMethod ofAVMethod0 at hm
        simp at hm
        rcases hm with ⟨v, hgetA, hfp, hrdy⟩
        exists { i with busy := false }
        exists { i with busy := false }
        constructor
        · unfold ConstImpl ImplOf Module.getMethod ofAVMethod0
          exists v
          unfold constBackRel at R
          simp_all [MultiplierImpl.meth_RDY_getA, MultiplierSpec.meth_RDY_getA, MultiplierImpl.meth_getA]
        · constructor
          · exact Relation.ReflTransGen.refl
          · unfold MultiplierSpec.meth_getA at hgetA
            simp at hgetA
            rw [← hgetA]
            unfold constBackRel
            simp
      -- getV 
      ·
        unfold SpecConstModule Module.getMethod ofAVMethod0 at hm
        simp at hm
        rcases hm with ⟨v, hgetV, hfp, hrdy⟩
        exists i
        exists i
        constructor
        · unfold ConstImpl ImplOf Module.getMethod ofAVMethod0
          exists v
          unfold constBackRel at R
          unfold specConstGetV at hgetV
          simp_all [getVWith, MultiplierImpl.meth_RDY_getV, MultiplierSpec.meth_RDY_getV]
        · constructor
          · exact Relation.ReflTransGen.refl
          · unfold specConstGetV at hgetV
            simp at hgetV
            rw [← hgetV.2]
            exact R

/-- A rule step of `ImplOf val` is a rule step of `ImplModule`: the rules are the same.

Proof: By cases on the rule; both modules unfold to the same rule. -/
theorem implOf_getARule {val : ReachingStar.MultiplierImpl.State → Nat}
    {i i' : ReachingStar.MultiplierImpl.State} :
    (ImplOf val).getARule i i' ↔ ImplModule.getARule i i' := by
  constructor
  · rintro ⟨r, hr⟩
    cases r
    · exact ⟨.mulStep, hr⟩
    · exact ⟨.mulStepFast, hr⟩
  · rintro ⟨r, hr⟩
    cases r
    · exact ⟨.mulStep, hr⟩
    · exact ⟨.mulStepFast, hr⟩

/-- Rule paths of `ImplModule` are rule paths of `ImplOf val`.

Arguments:
* `h`: the path of `ImplModule`.

Proof: `implOf_getARule` step by step. -/
theorem implOf_rules_star {val : ReachingStar.MultiplierImpl.State → Nat}
    {i i' : ReachingStar.MultiplierImpl.State}
    (h : Relation.ReflTransGen ImplModule.getARule i i') :
    Relation.ReflTransGen (ImplOf val).getARule i i' :=
  Relation.ReflTransGen.mono (fun _ _ hr => implOf_getARule.mpr hr) h

/-- The relation for `ConstImpl` and `SpecConstModule` as modules of file 4: the same `busy`, and a
busy implementation satisfies the loop invariant for some result.

Arguments:
* `i`: the implementation state.
* `s`: the specification state. -/
def constHatRel (i : ReachingStar.MultiplierImpl.State) (s : ReachingStar.MultiplierSpec.State) :
    Prop :=
  i.busy = s.busy ∧ (i.busy = true → ∃ r, mulInv r i)

/-- `ConstImpl` and `SpecConstModule`, from their idle states, are equivalent in Milner's sense: one
weak bisimulation, `constHatRel`, relates them.

Proof: As `multiplier_equivalenceHat`, with `0` for every value of `getV`:
* a rule step of the implementation needs `busy` and keeps the invariant; the specification answers
  with no step;
* `put` on either side is answered by `put` on the other, and the invariant starts;
* `getA`, `getV` of the implementation are answered by the same call;
* `getA`, `getV` of the specification: the implementation first runs its rules to the end
  (`mulInv_reaches_done`), then answers with the same call. -/
theorem const_equivalenceHat :
    Module.equivalent .milner ConstImpl idleI SpecConstModule constSpecInit := by
  refine ⟨constHatRel, ?_, rfl, fun h => absurd h (by decide)⟩
  intro i s hR l
  obtain ⟨hbusy, hinv⟩ := hR
  constructor
  -- a step of the implementation
  · intro i' hst
    cases l with
    | τ =>
      have hr : ImplModule.getARule i i' := implOf_getARule.mp (Module.oraat_tau_iff.mp hst)
      have hib : i.busy = true := rule_needs_busy hr
      obtain ⟨r, hr0⟩ := hinv hib
      have hinv' : mulInv r i' := mulInv_rule_preserved hr0 hr
      have hb' : i'.busy = true := by
        obtain ⟨_, hb', -⟩ := hinv'
        exact hb'
      exact ⟨s, Relation.ReflTransGen.refl, hb'.trans (hib.symm.trans hbusy),
        fun _ => ⟨r, hinv'⟩⟩
    | vis e =>
      have hm := Module.oraat_vis_iff.mp hst
      obtain ⟨name, fp⟩ := e
      cases name with
      | put =>
        obtain ⟨v1, v2, v, hact, rfl, hrdy⟩ := hm
        have hi' : i' = ReachingStar.MultiplierImpl.init_state v1 v2 :=
          (congrArg (fun r => r.avAction_) hact).symm
        have hnb : i.busy = false := by
          cases h : i.busy
          · rfl
          · simp [ReachingStar.MultiplierImpl.meth_RDY_put, h] at hrdy
        subst hi'
        cases v
        have hsm : SpecConstModule.getMethod s ⟨.put, Footprint.arg2 v1 v2 Unit_⟩
            { result := (v1.toNat * v2.toNat) % ReachingStar.MultiplierSpec.modulus,
              busy := true } := by
          refine ⟨v1, v2, Unit_, rfl, rfl, ?_⟩
          simp [ReachingStar.MultiplierSpec.meth_RDY_put, ← hbusy, hnb]
        exact ⟨_, LTS.WeakStep.of_step (Module.oraat_vis_iff.mpr hsm), rfl,
          fun _ => ⟨_, mulInv_initial v1.toNat v2.toNat⟩⟩
      | getA =>
        obtain ⟨v, hact, rfl, hrdy⟩ := hm
        have hi' : i' = { i with busy := false } :=
          (congrArg (fun r => r.avAction_) hact).symm
        have hib : i.busy = true := by
          cases h : i.busy
          · simp [ReachingStar.MultiplierImpl.meth_RDY_getA, h] at hrdy
          · rfl
        subst hi'
        cases v
        have hsm : SpecConstModule.getMethod s ⟨.getA, Footprint.arg0 Unit_⟩
            { s with busy := false } := by
          refine ⟨Unit_, rfl, rfl, ?_⟩
          simp [ReachingStar.MultiplierSpec.meth_RDY_getA, ← hbusy, hib]
        exact ⟨_, LTS.WeakStep.of_step (Module.oraat_vis_iff.mpr hsm), rfl,
          fun h => by simp at h⟩
      | getV =>
        obtain ⟨v, hact, rfl, hrdy⟩ := hm
        have hv : 0 = v := congrArg (fun r => r.avValue_) hact
        have hi' : i' = i := (congrArg (fun r => r.avAction_) hact).symm
        rw [hi']
        have hib : i.busy = true ∧ i.step = ReachingStar.MultiplierImpl.width := by
          unfold ReachingStar.MultiplierImpl.meth_RDY_getV at hrdy
          split at hrdy
          · assumption
          · simp at hrdy
        have hsm : SpecConstModule.getMethod s ⟨.getV, Footprint.arg0 v⟩ s := by
          refine ⟨v, ?_, rfl, ?_⟩
          · simp only [specConstGetV, ← hv]
          · simp [ReachingStar.MultiplierSpec.meth_RDY_getV, ← hbusy, hib.1]
        exact ⟨s, LTS.WeakStep.of_step (Module.oraat_vis_iff.mpr hsm), hbusy, hinv⟩
  -- a step of the specification
  · intro s' hst
    cases l with
    | τ =>
      obtain ⟨r, -⟩ := Module.oraat_tau_iff.mp hst
      cases r
    | vis e =>
      have hm := Module.oraat_vis_iff.mp hst
      obtain ⟨name, fp⟩ := e
      cases name with
      | put =>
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
        have him : ConstImpl.getMethod i ⟨.put, Footprint.arg2 v1 v2 Unit_⟩
            (ReachingStar.MultiplierImpl.init_state v1 v2) := by
          refine ⟨v1, v2, Unit_, rfl, rfl, ?_⟩
          simp [ReachingStar.MultiplierImpl.meth_RDY_put, hbusy, hsb]
        exact ⟨_, LTS.WeakStep.of_step (Module.oraat_vis_iff.mpr him), rfl,
          fun _ => ⟨_, mulInv_initial v1.toNat v2.toNat⟩⟩
      | getA =>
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
        obtain ⟨r, hr0⟩ := hinv hib
        obtain ⟨t, hrun, hdone, hinvt⟩ := mulInv_reaches_done hr0
        have htb : t.busy = true := by
          obtain ⟨_, hb, -⟩ := hinvt
          exact hb
        have him : ConstImpl.getMethod t ⟨.getA, Footprint.arg0 Unit_⟩ { t with busy := false } := by
          refine ⟨Unit_, rfl, rfl, ?_⟩
          simp [ReachingStar.MultiplierImpl.meth_RDY_getA, htb, hdone]
        exact ⟨{ t with busy := false },
          ⟨t, { t with busy := false }, Module.oraat_tauStar (implOf_rules_star hrun),
            Module.oraat_vis_iff.mpr him, Relation.ReflTransGen.refl⟩,
          rfl, fun h => by simp at h⟩
      | getV =>
        obtain ⟨v, hact, rfl, hrdy⟩ := hm
        have hv : 0 = v := congrArg (fun r => r.avValue_) hact
        have hs' : s' = s := (congrArg (fun r => r.avAction_) hact).symm
        rw [hs']
        have hsb : s.busy = true := by
          cases h : s.busy
          · simp [ReachingStar.MultiplierSpec.meth_RDY_getV, h] at hrdy
          · rfl
        have hib : i.busy = true := hbusy.trans hsb
        obtain ⟨r, hr0⟩ := hinv hib
        obtain ⟨t, hrun, hdone, hinvt⟩ := mulInv_reaches_done hr0
        have htb : t.busy = true := by
          obtain ⟨_, hb, -⟩ := hinvt
          exact hb
        have him : ConstImpl.getMethod t ⟨.getV, Footprint.arg0 v⟩ t := by
          refine ⟨v, ?_, rfl, ?_⟩
          · simp only [getVWith, ← hv]
          · simp [ReachingStar.MultiplierImpl.meth_RDY_getV, htb, hdone]
        exact ⟨t,
          ⟨t, t, Module.oraat_tauStar (implOf_rules_star hrun), Module.oraat_vis_iff.mpr him,
            Relation.ReflTransGen.refl⟩,
          htb.trans hsb.symm, fun _ => ⟨r, hinvt⟩⟩

/-- `ConstImpl` and `SpecConstModule` are not equivalent in the weak sense (Definition 2).

Proof: As `multiplier_not_equivalence`: after `put(1, 1)` the implementation can fire a rule, and
the specification has no rule to answer with. -/
theorem const_not_equivalence :
    ¬ Module.equivalent .weak ConstImpl idleI SpecConstModule constSpecInit := by
  rintro ⟨R, hR, hinit⟩
  have hRI : R idleI constSpecInit := hinit
  have hput : ConstImpl.getMethod idleI ⟨.put, Footprint.arg2 (1 : Word) (1 : Word) Unit_⟩
      (ReachingStar.MultiplierImpl.init_state 1 1) :=
    ⟨1, 1, Unit_, rfl, rfl, rfl⟩
  obtain ⟨s₁, -, hR₁⟩ := (hR _ _ hRI _).1 _ (Module.oraat_vis_iff.mpr hput)
  obtain ⟨t, hrun, hdone, -⟩ :=
    mulInv_reaches_done (mulInv_initial (1 : Word).toNat (1 : Word).toNat)
  obtain ⟨c, hr⟩ : ∃ c, ImplModule.getARule (ReachingStar.MultiplierImpl.init_state 1 1) c := by
    rcases Relation.ReflTransGen.cases_head hrun with h | ⟨c, hr, -⟩
    · subst h
      exact absurd hdone (by decide)
    · exact ⟨c, hr⟩
  obtain ⟨_, ⟨_, _, -, hst, -⟩, -⟩ :=
    (hR _ _ hR₁ .τ).1 _ (Module.oraat_tau_iff.mpr (implOf_getARule.mpr hr))
  obtain ⟨r, -⟩ := Module.oraat_tau_iff.mp hst
  cases r

/-- `ConstImpl` and `SpecConstModule` are not strongly equivalent.

Proof: A strong equivalence is a weak one (`Module.equivalent.mono`). -/
theorem const_not_strongEquivalence :
    ¬ Module.equivalent .strong ConstImpl idleI SpecConstModule constSpecInit :=
  fun h => const_not_equivalence (h.mono (by decide))

/-- `ImplModule` is not equivalent to `ImplOf (fun _ => d)`.

Proof: Only the simulation `ImplModule → ImplOf (fun _ => d)` is used. Its relation `φ` follows every run of
`ImplModule`, and at every related state where `getV` is ready, `ImplOf (fun _ => d)` must return the same
value as `ImplModule`, so `prod = d`. From the idle start, running `0 * 0` gives `d = 0` and
running `2 * 1` gives `d = 2`. -/
theorem impl_not_equivalence_implOf (d : Nat) :
    ¬ equivalence ImplModule (ImplOf (fun _ => d)) := by

  -- tkae only one side of the equivalence
  rintro ⟨⟨φ, hinit, hint, hext⟩, -⟩
  -- two related states keep being related,i.e. if a i->* i', R i s then R i's' 
  --
  -- TODO s is not related to s' 
  have hrules : ∀ {i i' s}, Relation.ReflTransGen ImplModule.getARule i i' → φ i s →
      ∃ s', φ i' s' :=
    fun h hφ => reach_related _ _ φ hint h hφ
   
  -- two related states (a,e )∈ R and getV is ready to fire then the a.prod is equla to d
  have hforced : ∀ {a e}, φ a e → MultiplierImpl.meth_RDY_getV a = BTrue Unit_ →
      a.prod = d := by
    intro a e hφ hrdy
    obtain ⟨_, _, ⟨v, hv, he, -⟩, -⟩ :=
      hext a ⟨.getV, Footprint.arg0 a.prod⟩ a e ⟨a.prod, rfl, rfl, hrdy⟩ hφ
    simp only [getVWith, t_actionvalue_.mk.injEq] at hv
    simp only [Footprint.arg0, Footprint.mk.injEq, heq_eq_eq, true_and] at he
    exact he.trans hv.1.symm
 
  -- the idle initial state of ImplModule is related to some initial state t0 of ImplOf (fun _ => d)
  obtain ⟨t0, -, h_init_related⟩ := hinit MultiplierImpl.idle_state rfl

  -- for every input pair: from the idle state, `put x y` and run the rules to the end. This gives
  -- a related state where getV is ready and prod is the product
  have results_existence : ∀ x y : BitVec MultiplierImpl.width, ∃ a' e', φ a' e' ∧
      MultiplierImpl.meth_RDY_getV a' = BTrue Unit_ ∧
      a'.prod = x.toNat * y.toNat % MultiplierImpl.modulus := by
    intro x y
    -- `put` is ready in the idle state, since it is not busy
    obtain ⟨_, e1, -, -, h1⟩ :=
      hext MultiplierImpl.idle_state ⟨.put, Footprint.arg2 x y Unit_⟩ _ t0
        ⟨x, y, Unit_, rfl, rfl, rfl⟩ h_init_related
    obtain ⟨t, hrun, hdone, hinv⟩ := mulInv_reaches_done (mulInv_initial x.toNat y.toNat)
    obtain ⟨e', hφ'⟩ := hrules hrun h1
    exact ⟨t, e', hφ',
      by simp [MultiplierImpl.meth_RDY_getV, hinv.choose_spec.1, hdone],
      mulInv_done hinv hdone⟩

  -- `0 * 0` forces `d = 0` and `2 * 1` forces `d = 2`: contradiction
  obtain ⟨a₀, e₀, hφ₀, hrdy₀, hprod₀⟩ := results_existence 0 0
  obtain ⟨a₂, e₂, hφ₂, hrdy₂, hprod₂⟩ := results_existence 2 1
  have h := (hforced hφ₀ hrdy₀).trans (hforced hφ₂ hrdy₂).symm
  rw [hprod₀, hprod₂] at h
  exact absurd h (by decide)

/-- `ImplModule` is not equivalent, even in Milner's sense, to a multiplier that always returns the
same value `d`.

Proof: As `impl_not_equivalence_implOf`, with the Milner weak bisimulation `R`:
* `R` follows every rule path of `ImplModule`, each `τ` matched by `τ*` (`reach_related`);
* at a related state where `getV` is ready, the call returning `prod` must be matched by a call
  returning `d`, so `prod = d`;
* from the idle start, running `0 * 0` gives `d = 0` and running `2 * 1` gives `d = 2`. -/
theorem impl_not_equivalenceHat_implOf (d : Nat) :
    ¬ Module.equivalent .milner ImplModule idleI (ImplOf (fun _ => d)) idleI := by
  rintro ⟨R, hR, hinit⟩
  have hRI : R idleI idleI := hinit
  -- `R` follows every rule path of `ImplModule`
  have hrules : ∀ {i i' : ImplModule.State} {s : (ImplOf (fun _ => d)).State},
      Relation.ReflTransGen ImplModule.getARule i i' → R i s → ∃ s', R i' s' := by
    intro i i' s h hφ
    exact reach_related ImplModule.getARule (fun _ _ => True) R
      (fun a a' b ha hab => by
        obtain ⟨b', -, hb'⟩ := (hR a b hab .τ).1 a' (Module.oraat_tau_iff.mpr ha)
        exact ⟨b', Relation.ReflTransGen.refl, hb'⟩) h hφ
  -- at a related state where `getV` is ready, `prod = d`
  have hforced : ∀ {a : ImplModule.State} {e : (ImplOf (fun _ => d)).State}, R a e →
      MultiplierImpl.meth_RDY_getV a = BTrue Unit_ → a.prod = d := by
    intro a e hφ hrdy
    have hst : (ImplModule.oraat idleI).Step a (.vis ⟨.getV, Footprint.arg0 a.prod⟩) a :=
      Module.oraat_vis_iff.mpr ⟨a.prod, rfl, rfl, hrdy⟩
    obtain ⟨_, ⟨_, _, -, hs₂, -⟩, -⟩ := (hR a e hφ _).1 a hst
    obtain ⟨v, hv, he, -⟩ := Module.oraat_vis_iff.mp hs₂
    simp only [getVWith, t_actionvalue_.mk.injEq] at hv
    simp only [Footprint.arg0, Footprint.mk.injEq, heq_eq_eq, true_and] at he
    exact he.trans hv.1.symm
  -- for every input pair, a related state where `getV` is ready and `prod` is the product
  have results_existence : ∀ x y : BitVec MultiplierImpl.width, ∃ a' e', R a' e' ∧
      MultiplierImpl.meth_RDY_getV a' = BTrue Unit_ ∧
      a'.prod = x.toNat * y.toNat % MultiplierImpl.modulus := by
    intro x y
    have hput : ImplModule.getMethod idleI ⟨.put, Footprint.arg2 x y Unit_⟩
        (MultiplierImpl.init_state x y) :=
      ⟨x, y, Unit_, rfl, rfl, rfl⟩
    obtain ⟨e1, -, h1⟩ := (hR _ _ hRI _).1 _ (Module.oraat_vis_iff.mpr hput)
    obtain ⟨t, hrun, hdone, hinv⟩ := mulInv_reaches_done (mulInv_initial x.toNat y.toNat)
    obtain ⟨e', hφ'⟩ := hrules hrun h1
    exact ⟨t, e', hφ',
      by simp [MultiplierImpl.meth_RDY_getV, hinv.choose_spec.1, hdone],
      mulInv_done hinv hdone⟩
  -- `0 * 0` forces `d = 0` and `2 * 1` forces `d = 2`
  obtain ⟨a₀, e₀, hφ₀, hrdy₀, hprod₀⟩ := results_existence 0 0
  obtain ⟨a₂, e₂, hφ₂, hrdy₂, hprod₂⟩ := results_existence 2 1
  have h := (hforced hφ₀ hrdy₀).trans (hforced hφ₂ hrdy₂).symm
  rw [hprod₀, hprod₂] at h
  exact absurd h (by decide)

/-- `ImplModule` is not weakly equivalent to a multiplier that always returns the same value.

Proof: A weak equivalence is a Milner one (`Module.equivalent.mono`). -/
theorem impl_not_weakEquivalence_implOf (d : Nat) :
    ¬ Module.equivalent .weak ImplModule idleI (ImplOf (fun _ => d)) idleI :=
  fun h => impl_not_equivalenceHat_implOf d (h.mono (by decide))

/-- `ImplModule` is not strongly equivalent to a multiplier that always returns the same value.

Proof: A strong equivalence is a Milner one (`Module.equivalent.mono`). -/
theorem impl_not_strongEquivalence_implOf (d : Nat) :
    ¬ Module.equivalent .strong ImplModule idleI (ImplOf (fun _ => d)) idleI :=
  fun h => impl_not_equivalenceHat_implOf d (h.mono (by decide))

end ReachingStar.Bluespec.Multiplier

end SpecImplModules

/-! ### 5.2 Adding the taint does not affect correctness

* `taint_erasure`, `taint_correct`: the tainted multiplier is equivalent to the multiplier and to
  the specification.
* `ShadowReach lv`: the taints the transformers reach from `⊥`, whether or not a guard holds;
  `TaintReach` and `taintReach_shadow`: every reachable configuration of `TaintModule` has its
  taints committed and in `ShadowReach`.
-/

section TaintCorrect

open BluespecPrelude
open BluespecVerification
open ReachingStar.Security
open ReachingStar.MultiplierImpl

namespace ReachingStar.Bluespec.Multiplier.Taint

variable {L : Type} [Lattice L] [OrderBot L]

/-- Forgetting the taints, the tainted multiplier is the multiplier.

Proof: Relate a state to every configuration that carries it. Each step of one side is the same
step on the other; the taint update is always defined. -/
theorem taint_erasure (lv : List L) : equivalence ImplModule (TaintModule lv) := by
  constructor
  · unfold simulation
    refine ⟨fun i c => c.1 = i, ?_, ?_, ?_⟩
    · intro i h
      exact ⟨(i, TaintState.init botTaint), ⟨h, rfl⟩, rfl⟩
    · rintro _ i' c ⟨r, hr⟩ rfl
      exact ⟨(i', c.2.act rulePort (taintRule r)), .single ⟨r, hr, rfl⟩, rfl⟩
    · rintro _ ⟨n, fp⟩ i' c hm rfl
      exact ⟨(i', c.2.act methodPort (taintMethod lv n)),
        (i', c.2.act methodPort (taintMethod lv n)), ⟨hm, rfl⟩, .refl, rfl⟩
  · unfold simulation
    refine ⟨fun c i => c.1 = i, ?_, ?_, ?_⟩
    · intro c h
      exact ⟨c.1, h.1, rfl⟩
    · rintro c c' _ ⟨r, hr, -⟩ rfl
      exact ⟨c'.1, .single ⟨r, hr⟩, rfl⟩
    · rintro c ⟨n, fp⟩ c' _ ⟨hm, -⟩ rfl
      exact ⟨c'.1, c'.1, hm, .refl, rfl⟩

/-- Step 2: the tainted multiplier is equivalent to the specification, for every policy.

Proof: `taint_erasure`, then `multiplier_equivalence`. -/
theorem taint_correct (lv : List L) : equivalence (TaintModule lv) SpecModule :=
  equiv_trans (equiv_symm (taint_erasure lv)) multiplier_equivalence

/-- The configurations `TaintModule lv` reaches from its initial configurations.

Arguments:
* `lv`: the levels of the arguments of `put`. -/
inductive TaintReach (lv : List L) : (TaintModule lv).State → Prop where
  | init {c : (TaintModule lv).State} : (TaintModule lv).init c → TaintReach lv c
  | rule {c c' : (TaintModule lv).State} :
      TaintReach lv c → (TaintModule lv).getARule c c' → TaintReach lv c'
  | meth {c c' : (TaintModule lv).State} {e : Label Method} :
      TaintReach lv c → (TaintModule lv).getMethod c e c' → TaintReach lv c'

/-- A reachable configuration has its taints committed, and they are in `ShadowReach`.

Proof: By induction on reachability. An action from committed registers stores the transformer of
the stored taints (`TaintState.levels_act`) and commits (`TaintState.act_fresh`). -/
theorem taintReach_shadow {lv : List L} {c : (TaintModule lv).State} (h : TaintReach lv c) :
    c.2.Fresh ∧ ShadowReach lv c.2.levels := by
  induction h with
  | init hi =>
    obtain ⟨-, h2⟩ := hi
    rw [h2]
    exact ⟨TaintState.init_fresh _, by rw [TaintState.levels_init]; exact .init⟩
  | rule _ hr ih =>
    obtain ⟨r, -, h2⟩ := hr
    rw [h2]
    exact ⟨TaintState.act_fresh _ _ _, by rw [TaintState.levels_act ih.1]; exact .rule r ih.2⟩
  | meth _ hm ih =>
    obtain ⟨-, h2⟩ := hm
    rw [h2]
    exact ⟨TaintState.act_fresh _ _ _, by rw [TaintState.levels_act ih.1]; exact .meth _ ih.2⟩

end ReachingStar.Bluespec.Multiplier.Taint

end TaintCorrect

/-! ### 5.3 The multiplier is not FNI

* `mult_not_FNI`: if `o` does not see `a`, the multiplier is not FNI for `o`.
  The witness is the index `0`, that is `a = 0`: `⟦M⟧^{P,o}` runs `put(1, 1)`, its rules, then
  `getV`, which returns `1`; `⟦M⟧^{P,o}_0` must answer `put(1, 1)` with a `put` whose `a` is `0`,
  and every `getV` after it returns `0`.
* `mult_not_NFI`: the same for `NFI`, through `FNI_iff_NFI` and the overwriting `fix`.
-/

section NotFNIOfMultiplier

open BluespecPrelude
open BluespecVerification
open ReachingStar.Security
open ReachingStar.MultiplierImpl

namespace ReachingStar.Bluespec.Multiplier.Taint

/-- Rules cannot fire in the idle state, so rule paths from it stay there.

Proof: A rule needs `busy` (`rule_needs_busy`), and the idle state is not busy. -/
theorem idle_rules {s : ImplModule.State}
    (h : Relation.ReflTransGen ImplModule.getARule idleI s) : s = idleI := by
  induction h with
  | refl => rfl
  | tail _ hr ih =>
    subst ih
    exact absurd (rule_needs_busy hr) (by decide)

/-- Rule paths keep the loop invariant.

Proof: By induction, with `mulInv_rule_preserved`. -/
theorem mulInv_star {r : Nat} {s s' : ImplModule.State}
    (h : Relation.ReflTransGen ImplModule.getARule s s') (hi : mulInv r s) : mulInv r s' := by
  induction h with
  | refl => exact hi
  | tail _ hr ih => exact mulInv_rule_preserved ih hr

/-- `1 * 1` is `1` modulo `2^8`. -/
theorem one_mul_one_mod :
    ((1 : Word).toNat * (1 : Word).toNat) % ReachingStar.MultiplierImpl.modulus = 1 := by
  first
    | decide
    | rfl
    | simp [ReachingStar.MultiplierImpl.modulus, ReachingStar.MultiplierImpl.base,
        ReachingStar.MultiplierImpl.width, ReachingStar.MultiplierParams.base,
        ReachingStar.MultiplierParams.width]

/-- `0 * b` is not `1` modulo `2^8`. -/
theorem zero_mul_mod_ne_one (b : Word) :
    ((0 : Word).toNat * b.toNat) % ReachingStar.MultiplierImpl.modulus ≠ 1 := by
  first
    | simp
    | (rw [show (0 : Word).toNat = 0 from rfl, Nat.zero_mul, Nat.zero_mod]; decide)

section NotFNI

variable {L : Type} [Lattice L] [OrderBot L] [DecidableLE L]

/-- Step 3: if `o` does not see `a`, the multiplier is not FNI for `o`, whatever the level of `b`.

Proof: Suppose a weak bisimulation `R` relates `⟦M⟧^{P,o}` and `⟦M⟧^{P,o}_0` from the idle state.
1. `⟦M⟧^{P,o}` runs `put(1, 1)`. `⟦M⟧^{P,o}_0` must answer with `τ*`, a `put` with the same
   projection, and `τ*`. From the idle state no rule fires (`idle_rules`), and the `put` must have
   index `0` (`idx_put`), so its `a` is `0`. Its rules keep `mulInv r` with `r = 0 * b ≠ 1`.
2. `⟦M⟧^{P,o}` runs its rules to the end (`mulInv_reaches_done`); `⟦M⟧^{P,o}_0` answers with rules
   (`IsEquivalence.tauStar_left`), keeping `mulInv r`.
3. `⟦M⟧^{P,o}` calls `getV`, which returns `1`. `⟦M⟧^{P,o}_0` must answer with a `getV` with the
   same projection, after rules. That `getV` returns `r` (`mulInv_done`), and the projections show
   `r = 1` (`getV_inj`): a contradiction. -/
theorem mult_not_FNI (la lb o : L) (ha : ¬ la ≤ o) :
    ¬ FNI (multNPolicy la lb) o ImplModule idleI := by
  intro hFNI
  obtain ⟨R, hR, hinit⟩ := hFNI 0
  have hRI : R idleI idleI := hinit
  -- 1. `put(1, 1)` on the left
  have hput : ImplModule.getMethod idleI ⟨.put, Footprint.arg2 (1 : Word) (1 : Word) Unit_⟩
      (init_state 1 1) :=
    ⟨1, 1, Unit_, rfl, rfl, rfl⟩
  have hstep₁ := semF_vis (P := multPolicy la lb) (o := o) (init := idleI) hput
  obtain ⟨b₁, hb₁, hR₁⟩ := (hR _ _ hRI _).1 _ hstep₁
  -- the answer on the right has `a = 0`
  have hInv₁ : ∃ r, r ≠ 1 ∧ mulInv r b₁ := by
    obtain ⟨c₁, c₂, hτ₁, hs, hτ₂⟩ := hb₁
    have hc₁ : c₁ = idleI := idle_rules (semFAt_tauStar_rules multPolicy_noHighF hτ₁)
    subst hc₁
    obtain ⟨l₀, hl, hs', hk⟩ := semFAt_inv hs
    cases l₀ with
    | τ => exact absurd hl.symm (multPolicy_noHighF _)
    | vis e =>
      have hm := Module.oraat_vis_iff.mp hs'
      have hn := name_eq_of_projectF hl
      obtain ⟨n, fp⟩ := e
      cases n with
      | getA => cases hn
      | getV => cases hn
      | put =>
        obtain ⟨a', b', v', hact, rfl, -⟩ := hm
        have hc₂ : c₂ = init_state a' b' := (congrArg (fun r => r.avAction_) hact).symm
        subst hc₂
        rcases hk with hlow | hidx
        · exact absurd hlow (not_isLow_put (.inl ha) a' b' v')
        · have hidx' : (multPolicy la lb).idx o (gIdx la lb o)
              ⟨.put, Footprint.arg2 a' b' v'⟩ = 0 := hidx
          rw [idx_put (.inl ha)] at hidx'
          have h0 : keep (decide (la ≤ o)) a' = 0 :=
            congrArg (fun c : MultIdx la lb o => c.val.1) hidx'
          have ha' : a' = 0 := by simpa [keep, ha] using h0
          subst ha'
          exact ⟨_, zero_mul_mod_ne_one b',
            mulInv_star (semFAt_tauStar_rules multPolicy_noHighF hτ₂) (mulInv_initial _ _)⟩
  -- 2. the rules on the left, matched by rules on the right
  obtain ⟨t, hrun, hdone, hinvt⟩ :=
    mulInv_reaches_done (mulInv_initial (1 : Word).toNat (1 : Word).toNat)
  obtain ⟨b₂, hb₂, hR₂⟩ :=
    LTS.IsEquivalence.tauStar_left (EquivalenceKind.isRel_weak.mp hR) hR₁ (semF_tauStar hrun)
  have hInv₂ : ∃ r, r ≠ 1 ∧ mulInv r b₂ := by
    obtain ⟨r, hr, hi⟩ := hInv₁
    exact ⟨r, hr, mulInv_star (semFAt_tauStar_rules multPolicy_noHighF hb₂) hi⟩
  -- 3. `getV` on the left returns `1`
  have hbusy : t.busy = true := by
    obtain ⟨_, hb, -⟩ := hinvt
    exact hb
  have hprod : t.prod = 1 := (mulInv_done hinvt hdone).trans one_mul_one_mod
  have hget : ImplModule.getMethod t ⟨.getV, Footprint.arg0 t.prod⟩ t := by
    refine ⟨t.prod, rfl, rfl, ?_⟩
    simp [ReachingStar.MultiplierImpl.meth_RDY_getV, hbusy, hdone]
  have hstepV := semF_vis (P := multPolicy la lb) (o := o) (init := idleI) hget
  obtain ⟨b₃, ⟨c₃, c₄, hτ₃, hs₃, -⟩, -⟩ := (hR _ _ hR₂ _).1 _ hstepV
  obtain ⟨r, hr1, hir⟩ : ∃ r, r ≠ 1 ∧ mulInv r c₃ := by
    obtain ⟨r, hr, hi⟩ := hInv₂
    exact ⟨r, hr, mulInv_star (semFAt_tauStar_rules multPolicy_noHighF hτ₃) hi⟩
  -- the answer on the right returns `r`
  obtain ⟨l₀, hl, hs', -⟩ := semFAt_inv hs₃
  cases l₀ with
  | τ => exact absurd hl.symm (multPolicy_noHighF _)
  | vis e =>
    have hm := Module.oraat_vis_iff.mp hs'
    have hn := name_eq_of_projectF hl
    obtain ⟨n, fp⟩ := e
    cases n with
    | put => cases hn
    | getA => cases hn
    | getV =>
      obtain ⟨v, hact, rfl, hrdy⟩ := hm
      have hv : c₃.prod = v := congrArg (fun r => r.avValue_) hact
      have hready : c₃.busy = true ∧ c₃.step = ReachingStar.MultiplierImpl.width := by
        unfold ReachingStar.MultiplierImpl.meth_RDY_getV at hrdy
        split at hrdy
        · assumption
        · simp at hrdy
      have hvr : v = r := hv.symm.trans (mulInv_done hir hready.2)
      have hv1 : v = 1 := (getV_inj hl).trans hprod
      exact hr1 (hvr.symm.trans hv1)

/-- The multiplier is not n-level FNI as soon as some observer does not see `a`.

Proof: `mult_not_FNI` for that observer. -/
theorem mult_not_FNIN (la lb o : L) (ha : ¬ la ≤ o) :
    ¬ FNIN (multNPolicy la lb) ImplModule idleI :=
  fun h => mult_not_FNI la lb o ha (h o)

/-! ### NFI -/

/-- The overwriting of `NFI`: `put` runs with the operands `o` does not see replaced by `d1`,
`d2`; other labels run as themselves.

Arguments:
* `la`, `lb`: the levels of `put`'s operands.
* `o`: the level of the observer.
* `d1`, `d2`: the values written over the hidden operands.
* `e`, `e'`: the label called and the label that runs. -/
def fix (la lb o : L) (d1 d2 : Word) (e e' : Label Method) : Prop :=
  (∃ (v1 v2 : Word) (v : unit_), e = ⟨.put, Footprint.arg2 v1 v2 v⟩ ∧
    e' = ⟨.put, Footprint.arg2 (ow (decide (la ≤ o)) d1 v1) (ow (decide (lb ≤ o)) d2 v2) v⟩) ∨
  (e.name ≠ .put ∧ e' = e)

/-- `fix` with the words of index `i` is a well-behaved overwriting at `i`.

Proof:
* The overwritten `put` has the same projection (`projectF_put_congr`) and passes the filter
  (`filter_put_ow`); other labels are unchanged and low.
* A real `put` that passes the filter already has the hidden operands of `i` (`idx_put`), so it runs
  as itself (`ow_keep`); if `o` sees both operands, `ow` changes nothing. -/
theorem fixes_fix {la lb o : L} (val : ReachingStar.MultiplierImpl.State → Nat)
    (i : MultIdx la lb o) :
    Fixes (multPolicy la lb) o (gIdx la lb o) i (ImplOf val) (fix la lb o i.val.1 i.val.2) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro e e' (⟨a, b, v, rfl, rfl⟩ | ⟨-, rfl⟩)
    · exact (projectF_put_congr v (fun h => ow_seen (decide_eq_true h))
        (fun h => ow_seen (decide_eq_true h))).symm
    · rfl
  · rintro e e' (⟨a, b, v, rfl, rfl⟩ | ⟨hne, he⟩)
    · exact filter_put_ow i a b v
    · subst e'
      obtain ⟨n, fp⟩ := e
      cases n with
      | put => exact absurd rfl hne
      | getA => exact .inl (isLow_getA fp)
      | getV => exact .inl (isLow_getV fp)
  · rintro ⟨n, fp⟩ hreal hk
    cases n with
    | put =>
      obtain ⟨s, s', a, b, v, -, rfl, -⟩ := hreal
      refine .inl ⟨a, b, v, rfl, ?_⟩
      by_cases hh : ¬ la ≤ o ∨ ¬ lb ≤ o
      · rcases hk with hlow | hidx
        · exact absurd hlow (not_isLow_put hh a b v)
        · change (multPolicy la lb).idx o (gIdx la lb o) ⟨.put, Footprint.arg2 a b v⟩ = i at hidx
          rw [idx_put hh] at hidx
          subst hidx
          show (⟨.put, Footprint.arg2 a b v⟩ : Label Method) =
            ⟨.put, Footprint.arg2 (ow (decide (la ≤ o)) (keep (decide (la ≤ o)) a) a)
              (ow (decide (lb ≤ o)) (keep (decide (lb ≤ o)) b) b) v⟩
          rw [ow_keep, ow_keep]
      · have h0 : la ≤ o := by
          by_contra h
          exact hh (.inl h)
        have h1 : lb ≤ o := by
          by_contra h
          exact hh (.inr h)
        simp [ow, h0, h1]
    | getA => exact .inr ⟨fun h => (by cases h), rfl⟩
    | getV => exact .inr ⟨fun h => (by cases h), rfl⟩

/-- Step 3 for `NFI`: if `o` does not see `a`, the multiplier is not NFI for `o` either.

Proof: `FNI_iff_NFI` (with `fixes_fix` for `ImplOf (·.prod)`, which is `ImplModule`) and
`mult_not_FNI`. -/
theorem mult_not_NFI (la lb o : L) (ha : ¬ la ≤ o) :
    ¬ NFI (multNPolicy la lb) o ImplModule idleI := by
  intro h
  have hr : ∀ i, ∃ r, Fixes (multNPolicy la lb).P o ((multNPolicy la lb).g o) i ImplModule r := by
    intro i
    refine ⟨fix la lb o i.val.1 i.val.2, ?_⟩
    rw [← implOf_prod]
    exact fixes_fix (fun s => s.prod) i
  exact mult_not_FNI la lb o ha ((FNI_iff_NFI (multNPolicy la lb) o ImplModule idleI hr).mpr h)

/-- The multiplier is not n-level NFI as soon as some observer does not see `a`.

Proof: `mult_not_NFI` for that observer. -/
theorem mult_not_NFIN (la lb o : L) (ha : ¬ la ≤ o) :
    ¬ NFIN (multNPolicy la lb) ImplModule idleI :=
  fun h => mult_not_NFI la lb o ha (h o)

/-- When `o` sees both operands, `fix` runs every label as itself.

Arguments:
* `ha`, `hb`: `o` sees `a` and `b`.
* `h`: `e` runs as `e'`.

Proof: `ow` keeps the values `o` sees. -/
theorem fix_low_eq {la lb o : L} (ha : la ≤ o) (hb : lb ≤ o) {d1 d2 : Word}
    {e e' : Label Method} (h : fix la lb o d1 d2 e e') : e' = e := by
  rcases h with ⟨v1, v2, v, rfl, rfl⟩ | ⟨-, rfl⟩
  · simp [ow, ha, hb]
  · rfl

/-- When `o` sees both operands, every call of the multiplier runs as itself under `fix`.

Arguments:
* `ha`, `hb`: `o` sees `a` and `b`.
* `h`: `e` is a call of `ImplModule`.

Proof: A `put` keeps its operands (`ow` keeps what `o` sees); other labels run as themselves. -/
theorem fix_self {la lb o : L} (ha : la ≤ o) (hb : lb ≤ o) {d1 d2 : Word}
    {s s' : ImplModule.State} {e : Label Method} (h : ImplModule.getMethod s e s') :
    fix la lb o d1 d2 e e := by
  obtain ⟨n, fp⟩ := e
  cases n with
  | put =>
    obtain ⟨v1, v2, v, -, rfl, -⟩ := h
    exact .inl ⟨v1, v2, v, rfl, by simp [ow, ha, hb]⟩
  | getA => exact .inr ⟨fun h => (by cases h), rfl⟩
  | getV => exact .inr ⟨fun h => (by cases h), rfl⟩

end NotFNI

end ReachingStar.Bluespec.Multiplier.Taint

end NotFNIOfMultiplier

/-! ### 5.4 The taint implies FNI -/

section TaintSoundness

/-!
### Step 4: the taint implies non-interference

For an observer `o`, a reachable taint can show two kinds of leak:

* functional (`NoLeakF`): the value `getV` returns has a level `o` does not see;
* timing (`NoLeakT`): a guard level is one `o` does not see, so `o` could learn something from
  whether, or when, a method is ready.

The soundness proof follows the two runs step by step, keeping them low-equivalent: the registers
whose functional and timing taints `o` both sees are equal. It needs both conditions (`NoLeak`), and
gives `TFNI`, hence `FNI` (`taint_TFNI`, `taint_FNI`). The timing condition alone gives `TNI`
(section 5.6.1). Deriving `FNI` from the functional condition alone needs a weak bisimulation in
which the two runs take different numbers of rule steps; it is not done here.

When no reachable taint leaks in timing, every timing taint stays visible (`tBounded`): timing taints
only ever receive control levels. This is why `prod_F` alone is enough for the value of `getV`
(`prod_sound`).
-/

open BluespecPrelude
open BluespecVerification
open ReachingStar.Security
open ReachingStar.MultiplierImpl

namespace ReachingStar.Bluespec.Multiplier.Taint

variable {L : Type} [Lattice L] [OrderBot L] [DecidableLE L]

/-! ## Functional: the level of the returned value -/

/-- The functional level of what `ImplModule`'s `getV` returns: `prod_F`. It is
`resultLevel .getV`.

Arguments:
* `t`: the taints. -/
def prodVal (t : Taint L) : L := t.prod_F

/-- `prodVal` is the result level of `getV`.

Proof: By definition. -/
theorem prodVal_eq (t : Taint L) : prodVal t = resultLevel .getV t := rfl

/-- The functional level of what `ConstImpl`'s `getV` returns: the constant `0` depends on nothing.

Arguments:
* `t`: the taints. -/
def constVal (_t : Taint L) : L := ⊥

/-- No functional leak to `o`: the value `getV` returns has a level `o` sees.

Arguments:
* `o`: the level of the observer.
* `vl`: the level of the value `getV` returns.
* `t`: the taints. -/
def NoLeakF (o : L) (vl : Taint L → L) (t : Taint L) : Prop := vl t ≤ o

/-- `ConstImpl` never leaks functionally.

Proof: `⊥ ≤ o`. -/
theorem const_no_functional_leak (o : L) (t : Taint L) : NoLeakF o constVal t :=
  bot_le

/-! ## Timing: the guard levels -/

/-- No timing leak to `o`: every guard level is one `o` sees.

Arguments:
* `o`: the level of the observer.
* `t`: the taints. -/
def NoLeakT (o : L) (t : Taint L) : Prop := ∀ m, guardLevel m t ≤ o

/-- No timing leak means `o` sees `busy` and `step`, both taints.

Proof: The `put` guard reads `busy`, the `getV` guard `busy` and `step`. -/
theorem noLeakT_parts {o : L} {t : Taint L} (h : NoLeakT o t) :
    t.busy_F ⊔ t.busy_T ≤ o ∧ t.step_F ⊔ t.step_T ≤ o := by
  have hput : t.busy_F ⊔ t.busy_T ≤ o := h .put
  have hgetV : t.busy_F ⊔ t.busy_T ⊔ t.step_F ⊔ t.step_T ≤ o := h .getV
  refine ⟨hput, ?_⟩
  simp only [sup_le_iff] at hgetV ⊢
  tauto

/-- The whole control level: the functional and timing taints of `busy`, `a` and `step`.

Arguments:
* `t`: the taints. -/
def ctrl (t : Taint L) : L := ctrlF t ⊔ ctrlT t

/-- If no reachable taint leaks in timing, the control level stays visible.

Proof: One `mulStep` joins the control level into `step_T`, which the `getV` guard reads. -/
theorem ctrl_le {lv : List L} {o : L} (hsafe : ∀ t, ShadowReach lv t → NoLeakT o t)
    {t : Taint L} (ht : ShadowReach lv t) : ctrl t ≤ o := by
  have h := (noLeakT_parts (hsafe _ (ShadowReach.rule .mulStep ht))).2
  have h' : (t.step_F ⊔ ctrlF t) ⊔ (t.step_T ⊔ (ctrlF t ⊔ ctrlT t)) ≤ o := h
  exact le_sup_right.trans (le_sup_right.trans h')

/-- Every timing taint is one `o` sees.

Arguments:
* `o`: the level of the observer.
* `t`: the taints. -/
def TBounded (o : L) (t : Taint L) : Prop :=
  t.a_T ≤ o ∧ t.b_T ≤ o ∧ t.prod_T ≤ o ∧ t.carry_T ≤ o ∧ t.step_T ≤ o ∧ t.busy_T ≤ o

/-- If no reachable taint leaks in timing, every timing taint stays visible.

Proof: By induction on `ShadowReach`. A timing taint only receives timing taints, the control level
(`ctrl_le`) or a guard level (`put`, `getA`), all visible. -/
theorem tBounded {lv : List L} {o : L} (hsafe : ∀ t, ShadowReach lv t → NoLeakT o t)
    {t : Taint L} (ht : ShadowReach lv t) : TBounded o t := by
  induction ht with
  | init => exact ⟨bot_le, bot_le, bot_le, bot_le, bot_le, bot_le⟩
  | rule r ht' ih =>
    have hg := ctrl_le hsafe ht'
    unfold TBounded at ih ⊢
    unfold ctrl ctrlF ctrlT at hg
    simp only [sup_le_iff] at hg
    cases r <;>
      simp only [taintRule, taint_mulStep_eq, taint_mulStepFast_eq, ctrlF, ctrlT, sup_le_iff] <;>
      tauto
  | meth m ht' ih =>
    have hp := hsafe _ ht'
    have hput := hp .put
    have hgetA := hp .getA
    unfold TBounded at ih ⊢
    simp only [guardLevel, sup_le_iff] at hput hgetA
    cases m <;>
      simp only [taintMethod, taint_put_eq, taint_getA_eq, taint_getV_eq, sup_le_iff] <;>
      tauto

/-! ## Functional and timing together: low-equivalence and one step -/

/-- `s ≈_{t,o} s'`: the states agree on every register whose functional and timing taints `o`
both sees.

Arguments:
* `o`: the level of the observer.
* `t`: the taints.
* `s`, `s'`: the two states. -/
def lowEq (o : L) (t : Taint L) (s s' : State) : Prop :=
  (t.a_F ⊔ t.a_T ≤ o → s.a = s'.a) ∧ (t.b_F ⊔ t.b_T ≤ o → s.b = s'.b) ∧
  (t.prod_F ⊔ t.prod_T ≤ o → s.prod = s'.prod) ∧
  (t.carry_F ⊔ t.carry_T ≤ o → s.carry = s'.carry) ∧
  (t.step_F ⊔ t.step_T ≤ o → s.step = s'.step) ∧ (t.busy_F ⊔ t.busy_T ≤ o → s.busy = s'.busy)

/-- Every state is low-equivalent to itself.

Proof: Each field is equal to itself. -/
theorem lowEq_refl {o : L} {t : Taint L} {s : State} : lowEq o t s s :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- Low-equivalence is symmetric.

Proof: Each field equation is symmetric. -/
theorem lowEq_symm {o : L} {t : Taint L} {s s' : State} (h : lowEq o t s s') : lowEq o t s' s := by
  obtain ⟨eA, eB, eP, eC, eS, eU⟩ := h
  exact ⟨fun h => (eA h).symm, fun h => (eB h).symm, fun h => (eP h).symm,
    fun h => (eC h).symm, fun h => (eS h).symm, fun h => (eU h).symm⟩

/-- The level of a register for low equivalence: the join of its functional and timing taints.

Arguments:
* `t`: the taints.
* `x`: the register. -/
def taintLevel (t : Taint L) (x : Reg) : L := (t.toFun x).F ⊔ (t.toFun x).T

/-- The multiplier's low equivalence is the low equivalence on states of file 5, on its registers
(`regsOf`) at the levels `taintLevel t`.

Proof: Register by register. -/
theorem lowEq_iff_lowEquiv {o : L} {t : Taint L} {s s' : State} :
    lowEq o t s s' ↔ lowEquiv regsOf (taintLevel t) o s s' := by
  constructor
  · rintro ⟨ha, hb, hp, hc, hs, hu⟩ x hx
    cases x
    · exact ha hx
    · exact hb hx
    · exact hp hx
    · exact hc hx
    · exact hs hx
    · exact hu hx
  · intro h
    exact ⟨h .a, h .b, h .prod, h .carry, h .step, h .busy⟩

/-- Low-equivalent states agree on `busy` when `o` sees it.

Proof: The last conjunct. -/
theorem lowEq_busy {o : L} {t : Taint L} {s s' : State} (h : lowEq o t s s')
    (hb : t.busy_F ⊔ t.busy_T ≤ o) : s.busy = s'.busy :=
  h.2.2.2.2.2 hb

/-- Low-equivalent states agree on `step` when `o` sees it.

Proof: The fifth conjunct. -/
theorem lowEq_step {o : L} {t : Taint L} {s s' : State} (h : lowEq o t s s')
    (hs : t.step_F ⊔ t.step_T ≤ o) : s.step = s'.step :=
  h.2.2.2.2.1 hs

/-- A visible control level means `o` sees `busy`, `a` and `step`.

Proof: Split the joins. -/
theorem ctrl_parts {o : L} {t : Taint L} (h : ctrl t ≤ o) :
    t.busy_F ⊔ t.busy_T ≤ o ∧ t.a_F ⊔ t.a_T ≤ o ∧ t.step_F ⊔ t.step_T ≤ o := by
  unfold ctrl ctrlF ctrlT at h
  simp only [sup_le_iff] at h ⊢
  tauto

/-- `stepSum` only reads `a`, `b` and `carry`.

Proof: Unfold and rewrite. -/
theorem stepSum_eq {s s' : State} (ha : s.a = s'.a) (hb : s.b = s'.b) (hc : s.carry = s'.carry) :
    stepSum s = stepSum s' := by
  unfold stepSum selected unit_place
  rw [ha, hb, hc]

/-- `mulStep` from two low-equivalent states with a visible control level: both fire, and the
results are low-equivalent under the new taints.

Proof: The guard reads only `busy`, `a` and `step`, which are equal. A new field is visible only if
everything it is computed from is visible. -/
theorem unwind_mulStep {o : L} {t : Taint L} {s s' s₁ : State} (hc : ctrl t ≤ o)
    (h : lowEq o t s s') (hr : rule_mulStep s = (BTrue Unit_, s₁)) :
    ∃ s₁', rule_mulStep s' = (BTrue Unit_, s₁') ∧ lowEq o (taint_mulStep t) s₁ s₁' := by
  obtain ⟨hb, ha, hst⟩ := ctrl_parts hc
  obtain ⟨eA, eB, eP, eC, eS, eU⟩ := h
  have ea : s.a = s'.a := eA ha
  have es : s.step = s'.step := eS hst
  have eu : s.busy = s'.busy := eU hb
  unfold rule_mulStep at hr
  split at hr
  · rename_i hcond
    injection hr with _ hs₁
    subst hs₁
    have hcond' : s'.busy = true ∧ s'.a ≠ 0 ∧ s'.step < width := by
      rw [← ea, ← es, ← eu]
      exact hcond
    refine ⟨_, by unfold rule_mulStep; exact if_pos hcond', ?_⟩
    refine ⟨fun _ => ea, fun hh => ?_, fun hh => ?_, fun hh => ?_, fun _ => ?_, fun _ => eu⟩
    · -- b
      have hh' : (t.b_F ⊔ ctrlF t) ⊔ (t.b_T ⊔ (ctrlF t ⊔ ctrlT t)) ≤ o := hh
      have hbb : t.b_F ⊔ t.b_T ≤ o := by
        simp only [sup_le_iff] at hh' ⊢
        tauto
      show s.b / base = s'.b / base
      rw [eB hbb]
    · -- prod
      have hh' : (t.a_F ⊔ t.b_F ⊔ t.carry_F ⊔ t.prod_F ⊔ ctrlF t) ⊔
          (t.a_T ⊔ t.b_T ⊔ t.carry_T ⊔ t.prod_T ⊔ (ctrlF t ⊔ ctrlT t)) ≤ o := hh
      have hx : t.b_F ⊔ t.b_T ≤ o ∧ t.carry_F ⊔ t.carry_T ≤ o ∧ t.prod_F ⊔ t.prod_T ≤ o := by
        simp only [sup_le_iff] at hh' ⊢
        tauto
      show (stepSum s % base) * topPlace + s.prod / base =
        (stepSum s' % base) * topPlace + s'.prod / base
      rw [stepSum_eq ea (eB hx.1) (eC hx.2.1), eP hx.2.2]
    · -- carry
      have hh' : (t.a_F ⊔ t.b_F ⊔ t.carry_F ⊔ ctrlF t) ⊔
          (t.a_T ⊔ t.b_T ⊔ t.carry_T ⊔ (ctrlF t ⊔ ctrlT t)) ≤ o := hh
      have hx : t.b_F ⊔ t.b_T ≤ o ∧ t.carry_F ⊔ t.carry_T ≤ o := by
        simp only [sup_le_iff] at hh' ⊢
        tauto
      show stepSum s / base = stepSum s' / base
      rw [stepSum_eq ea (eB hx.1) (eC hx.2)]
    · -- step
      show s.step + 1 = s'.step + 1
      rw [es]
  · simp at hr

/-- `mulStepFast` from two low-equivalent states with a visible control level: both fire, and the
results are low-equivalent under the new taints.

Proof: As for `unwind_mulStep`; the new `prod` is `a` and the new `step` is `width`. -/
theorem unwind_mulStepFast {o : L} {t : Taint L} {s s' s₁ : State} (hc : ctrl t ≤ o)
    (h : lowEq o t s s') (hr : rule_mulStepFast s = (BTrue Unit_, s₁)) :
    ∃ s₁', rule_mulStepFast s' = (BTrue Unit_, s₁') ∧ lowEq o (taint_mulStepFast t) s₁ s₁' := by
  obtain ⟨hb, ha, hst⟩ := ctrl_parts hc
  obtain ⟨eA, eB, eP, eC, eS, eU⟩ := h
  have ea : s.a = s'.a := eA ha
  have es : s.step = s'.step := eS hst
  have eu : s.busy = s'.busy := eU hb
  unfold rule_mulStepFast at hr
  split at hr
  · rename_i hcond
    injection hr with _ hs₁
    subst hs₁
    have hcond' : s'.busy = true ∧ s'.a = 0 ∧ s'.step < width := by
      rw [← ea, ← es, ← eu]
      exact hcond
    refine ⟨_, by unfold rule_mulStepFast; exact if_pos hcond', ?_⟩
    exact ⟨fun _ => ea, eB, fun _ => ea, eC, fun _ => rfl, fun _ => eu⟩
  · simp at hr

/-- `put` from any two states: the new states are low-equivalent under the new taints as soon as
the operands agree where `o` sees them.

Proof: `a` and `b` get the level of their operand; every other register gets a constant. -/
theorem unwind_put {o : L} {lv : List L} {t : Taint L} {x1 x2 y1 y2 : Word}
    (h1 : argLevel lv 0 ≤ o → x1 = y1) (h2 : argLevel lv 1 ≤ o → x2 = y2) :
    lowEq o (taint_put lv t) (init_state x1 x2) (init_state y1 y2) := by
  refine ⟨fun hh => ?_, fun hh => ?_, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  · have hh' : (argLevel lv 0 ⊔ t.busy_F) ⊔ (t.busy_F ⊔ t.busy_T) ≤ o := hh
    show x1.toNat = y1.toNat
    rw [h1 (le_sup_left.trans (le_sup_left.trans hh'))]
  · have hh' : (argLevel lv 1 ⊔ t.busy_F) ⊔ (t.busy_F ⊔ t.busy_T) ≤ o := hh
    show x2.toNat = y2.toNat
    rw [h2 (le_sup_left.trans (le_sup_left.trans hh'))]

/-- `put` is ready in both states or in neither when `busy` agrees.

Proof: The guard only reads `busy`. -/
theorem rdy_put_transfer {s s' : State} (hb : s.busy = s'.busy)
    (h : meth_RDY_put s = BTrue Unit_) : meth_RDY_put s' = BTrue Unit_ := by
  unfold meth_RDY_put at h ⊢
  rw [← hb]
  exact h

/-- A rule step from two low-equivalent states with a visible control level: the other state takes
the same rule, and the results are low-equivalent under the new taints.

Proof: `unwind_mulStep` or `unwind_mulStepFast`. -/
theorem unwind_rule {o : L} {val : State → Nat} {t : Taint L} {s s' s₁ : State}
    (hc : ctrl t ≤ o) (h : lowEq o t s s') (hr : (ImplOf val).getARule s s₁) :
    ∃ r s₁', (ImplOf val).getARule s' s₁' ∧ lowEq o (taintRule r t) s₁ s₁' := by
  obtain ⟨r, hr⟩ := hr
  cases r
  · obtain ⟨s₁', h₁, h₂⟩ := unwind_mulStep hc h hr
    exact ⟨.mulStep, s₁', ⟨.mulStep, h₁⟩, h₂⟩
  · obtain ⟨s₁', h₁, h₂⟩ := unwind_mulStepFast hc h hr
    exact ⟨.mulStepFast, s₁', ⟨.mulStepFast, h₁⟩, h₂⟩

/-- `getA` from two low-equivalent states where `o` sees `busy` and `step`: the other state takes
`getA` too, and the results are low-equivalent under the new taints.

Proof: The guard reads `busy` and `step`; `getA` only clears `busy`. -/
theorem unwind_getA {o : L} {val : State → Nat} {t : Taint L} {s s' s₁ : State} {fp : Footprint}
    (hb : t.busy_F ⊔ t.busy_T ≤ o) (hs : t.step_F ⊔ t.step_T ≤ o) (h : lowEq o t s s')
    (hm : (ImplOf val).getMethod s ⟨.getA, fp⟩ s₁) :
    ∃ s₁', (ImplOf val).getMethod s' ⟨.getA, fp⟩ s₁' ∧ lowEq o (taint_getA t) s₁ s₁' := by
  obtain ⟨v, hact, rfl, hrdy⟩ := hm
  have hs₁ : s₁ = { s with busy := false } := (congrArg (fun r => r.avAction_) hact).symm
  subst hs₁
  have eu := lowEq_busy h hb
  have es := lowEq_step h hs
  obtain ⟨eA, eB, eP, eC, eS, -⟩ := h
  cases v
  refine ⟨{ s' with busy := false }, ⟨Unit_, rfl, rfl, ?_⟩, ⟨eA, eB, eP, eC, eS, fun _ => rfl⟩⟩
  unfold meth_RDY_getA at hrdy ⊢
  rw [← eu, ← es]
  exact hrdy

/-- A sound value level: `val` agrees on low-equivalent states whenever `o` sees the control level,
every timing taint and the level `vl`.

Arguments:
* `val`: the value `getV` returns.
* `vl`: its functional level. -/
def ValSound (val : State → Nat) (vl : Taint L → L) : Prop :=
  ∀ (o : L) t s s', ctrl t ≤ o → TBounded o t → lowEq o t s s' → vl t ≤ o → val s = val s'

/-- `prod_F` is a sound level for `prod`.

Proof: `prod_T` is visible (`TBounded`), so `o` sees `prod`. -/
theorem prod_sound : ValSound (L := L) (fun s => s.prod) prodVal := by
  intro o t s s' _ hT h hv
  obtain ⟨-, -, eP, -, -, -⟩ := h
  exact eP (sup_le hv hT.2.2.1)

/-- `⊥` is a sound level for the constant `0`.

Proof: `0 = 0`. -/
theorem const_sound : ValSound (L := L) (fun _ => 0) constVal :=
  fun _ _ _ _ _ _ _ _ => rfl

/-- `getV` from two low-equivalent states, with a visible control level, visible timing taints and
a visible value level: the other state returns the same value, and the states stay low-equivalent.

Proof: `hval` gives the same value; the guard reads `busy` and `step`. -/
theorem unwind_getV {o : L} {val : State → Nat} {vl : Taint L → L} {t : Taint L}
    {s s' s₁ : State} {fp : Footprint} (hval : ValSound val vl) (hc : ctrl t ≤ o)
    (hT : TBounded o t) (hv : vl t ≤ o) (h : lowEq o t s s')
    (hm : (ImplOf val).getMethod s ⟨.getV, fp⟩ s₁) :
    ∃ s₁', (ImplOf val).getMethod s' ⟨.getV, fp⟩ s₁' ∧ lowEq o t s₁ s₁' := by
  obtain ⟨v, hact, rfl, hrdy⟩ := hm
  have hval_s : val s = v := congrArg (fun r => r.avValue_) hact
  have hs₁ : s₁ = s := (congrArg (fun r => r.avAction_) hact).symm
  subst s₁
  have heq : val s = val s' := hval o t s s' hc hT h hv
  obtain ⟨hb, -, hst⟩ := ctrl_parts hc
  have eu := lowEq_busy h hb
  have es := lowEq_step h hst
  refine ⟨s', ⟨v, ?_, rfl, ?_⟩, h⟩
  · unfold getVWith
    rw [← heq, hval_s]
  · unfold meth_RDY_getV at hrdy ⊢
    rw [← eu, ← es]
    exact hrdy

/-! ## Functional and timing together: no leak gives TFNI -/

/-- No leak to `o`: no functional leak and no timing leak.

Arguments:
* `o`: the level of the observer.
* `vl`: the functional level of the value `getV` returns.
* `t`: the taints. -/
def NoLeak (o : L) (vl : Taint L → L) (t : Taint L) : Prop := NoLeakF o vl t ∧ NoLeakT o t

/-- The relation of the proof: the two states are low-equivalent under some reachable taint.

Arguments:
* `o`: the level of the observer.
* `lv`: the levels of the arguments of `put`.
* `s`, `s'`: the two states. -/
def taintRel (o : L) (lv : List L) (s s' : State) : Prop :=
  ∃ t, ShadowReach lv t ∧ lowEq o t s s'

/-- If no reachable taint leaks to `o`, `taintRel` is a strong bisimulation between `⟦ImplOf val⟧`
and `⟦ImplOf val⟧_i` for every index `i`, both seen through any observer `ob` that sees the same of
two `put` labels whose operands agree where `o` sees them.

Proof: Take states `s`, `s'` low-equivalent under a reachable taint `t`.
* A rule step of either side is matched by the same rule on the other (`unwind_rule`).
* A `put` of `⟦M⟧` is matched by `put` with its hidden operands replaced by those of `i`, which
  passes the filter (`filter_put_ow`) and has the same projection (`hput`); the new states are
  low-equivalent (`unwind_put`). A `put` of `⟦M⟧_i` is matched by the same `put`.
* `getA` and `getV` are matched by themselves (`unwind_getA`, `unwind_getV`); they are low, so they
  pass the filter. -/
theorem taint_bisim_with {la lb o : L} {O : Type*}
    (ob : ReachingStar.Security.Observer (Label Method) O)
    (hput₀ : ∀ (a b a' b' : Word) (v : unit_), (la ≤ o → a = a') → (lb ≤ o → b = b') →
      ob ⟨.put, Footprint.arg2 a b v⟩ = ob ⟨.put, Footprint.arg2 a' b' v⟩)
    {val : State → Nat} {vl : Taint L → L} (hval : ValSound val vl)
    (hsafe : ∀ t, ShadowReach [la, lb] t → NoLeak o vl t) (i : MultIdx la lb o) :
    LTS.IsStrongEquivalence (semWith ob (ImplOf val) idleI)
      (semAtWith (multPolicy la lb) o ob (gIdx la lb o) i (ImplOf val) idleI)
      (taintRel o [la, lb]) := by
  have hput : ∀ (a b a' b' : Word) (v : unit_), (la ≤ o → a = a') → (lb ≤ o → b = b') →
      LTSLabel.observe ob (.vis ⟨.put, Footprint.arg2 a b v⟩) =
        LTSLabel.observe ob (.vis ⟨.put, Footprint.arg2 a' b' v⟩) :=
    fun a b a' b' v ha hb => congrArg LTSLabel.ofOption (hput₀ a b a' b' v ha hb)
  have hsT : ∀ t, ShadowReach [la, lb] t → NoLeakT o t := fun t ht => (hsafe t ht).2
  rintro s s' ⟨t, ht, hlow⟩ l
  have hc := ctrl_le hsT ht
  have hT := tBounded hsT ht
  obtain ⟨hgb, hgs⟩ := noLeakT_parts (hsafe t ht).2
  have hgv : vl t ≤ o := (hsafe t ht).1
  have hseen : ∀ (k : L) (d x : Word), k ≤ o → x = ow (decide (k ≤ o)) d x :=
    fun k d x hk => ow_seen (decide_eq_true hk)
  constructor
  -- a step of `⟦M⟧`
  · intro s₁ hst
    obtain ⟨l₀, hl, hs⟩ := semWith_inv hst
    subst hl
    cases l₀ with
    | τ =>
      obtain ⟨r, s₁', hr', hlow'⟩ := unwind_rule hc hlow (Module.oraat_tau_iff.mp hs)
      exact ⟨s₁', semAtWith_mk (Module.oraat_tau_iff.mpr hr') (.inl trivial),
        taintRule r t, .rule r ht, hlow'⟩
    | vis e =>
      have hm := Module.oraat_vis_iff.mp hs
      obtain ⟨n, fp⟩ := e
      cases n with
      | put =>
        obtain ⟨a, b, v, hact, rfl, hrdy⟩ := hm
        have hs₁ : s₁ = init_state a b := (congrArg (fun r => r.avAction_) hact).symm
        subst hs₁
        cases v
        have hm' : (ImplOf val).getMethod s'
            ⟨.put, Footprint.arg2 (ow (decide (la ≤ o)) i.val.1 a)
              (ow (decide (lb ≤ o)) i.val.2 b) Unit_⟩
            (init_state (ow (decide (la ≤ o)) i.val.1 a) (ow (decide (lb ≤ o)) i.val.2 b)) :=
          ⟨ow (decide (la ≤ o)) i.val.1 a, ow (decide (lb ≤ o)) i.val.2 b, Unit_, rfl, rfl,
            rdy_put_transfer (lowEq_busy hlow hgb) hrdy⟩
        refine ⟨init_state (ow (decide (la ≤ o)) i.val.1 a) (ow (decide (lb ≤ o)) i.val.2 b), ?_,
          taint_put [la, lb] t, .meth .put ht, ?_⟩
        · rw [hput a b (ow (decide (la ≤ o)) i.val.1 a) (ow (decide (lb ≤ o)) i.val.2 b) Unit_
            (hseen la i.val.1 a) (hseen lb i.val.2 b)]
          exact semAtWith_mk (Module.oraat_vis_iff.mpr hm') (filter_put_ow i a b Unit_)
        · exact unwind_put (fun hl => hseen la i.val.1 a hl) (fun hl => hseen lb i.val.2 b hl)
      | getA =>
        obtain ⟨s₁', hj, hlow'⟩ := unwind_getA hgb hgs hlow hm
        exact ⟨s₁', semAtWith_mk (Module.oraat_vis_iff.mpr hj) (.inl (isLow_getA fp)),
          taint_getA t, .meth .getA ht, hlow'⟩
      | getV =>
        obtain ⟨s₁', hj, hlow'⟩ := unwind_getV hval hc hT hgv hlow hm
        exact ⟨s₁', semAtWith_mk (Module.oraat_vis_iff.mpr hj) (.inl (isLow_getV fp)),
          t, ht, hlow'⟩
  -- a step of `⟦M⟧_i`
  · intro s₁' hst
    obtain ⟨l₀, hl, hs, -⟩ := semAtWith_inv hst
    subst hl
    cases l₀ with
    | τ =>
      obtain ⟨r, s₁, hr', hlow'⟩ :=
        unwind_rule (val := val) hc (lowEq_symm hlow) (Module.oraat_tau_iff.mp hs)
      exact ⟨s₁, semWith_mk (Module.oraat_tau_iff.mpr hr'), taintRule r t, .rule r ht,
        lowEq_symm hlow'⟩
    | vis e =>
      have hm := Module.oraat_vis_iff.mp hs
      obtain ⟨n, fp⟩ := e
      cases n with
      | put =>
        obtain ⟨a, b, v, hact, rfl, hrdy⟩ := hm
        have hs₁ : s₁' = init_state a b := (congrArg (fun r => r.avAction_) hact).symm
        subst hs₁
        cases v
        have hm' : (ImplOf val).getMethod s ⟨.put, Footprint.arg2 a b Unit_⟩ (init_state a b) :=
          ⟨a, b, Unit_, rfl, rfl, rdy_put_transfer (lowEq_busy hlow hgb).symm hrdy⟩
        exact ⟨init_state a b, semWith_mk (Module.oraat_vis_iff.mpr hm'),
          taint_put [la, lb] t, .meth .put ht, lowEq_refl⟩
      | getA =>
        obtain ⟨s₁, hj, hlow'⟩ := unwind_getA hgb hgs (lowEq_symm hlow) hm
        exact ⟨s₁, semWith_mk (Module.oraat_vis_iff.mpr hj), taint_getA t, .meth .getA ht,
          lowEq_symm hlow'⟩
      | getV =>
        obtain ⟨s₁, hj, hlow'⟩ := unwind_getV hval hc hT hgv (lowEq_symm hlow) hm
        exact ⟨s₁, semWith_mk (Module.oraat_vis_iff.mpr hj), t, ht, lowEq_symm hlow'⟩

/-- If no reachable taint leaks to `o`, `ImplOf val` is TFNI for `o`.

Proof: `taint_bisim_with` with the observer `↓F` (`observerF_put_congr`); the initial states are related by the
taints at `⊥`. -/
theorem taint_TFNI (la lb o : L) (val : State → Nat) (vl : Taint L → L)
    (hval : ValSound val vl) (hsafe : ∀ t, ShadowReach [la, lb] t → NoLeak o vl t) :
    TFNI (multNPolicy la lb) o (ImplOf val) idleI := fun i =>
  ⟨taintRel o [la, lb],
    taint_bisim_with ((multPolicy la lb).observerF o)
      (fun _ _ _ _ v ha hb => observerF_put_congr v ha hb) hval hsafe i,
    botTaint, .init, lowEq_refl⟩

/-- The relation of the proof is low equivalence on states (file 5) under a reachable taint.

Proof: `lowEq_iff_lowEquiv` under the same taint. -/
theorem taintRel_iff {o : L} {lv : List L} {s s' : State} :
    taintRel o lv s s' ↔ TaintLowEquiv (ShadowReach lv) regsOf taintLevel o s s' := by
  constructor
  · rintro ⟨t, ht, hl⟩
    exact ⟨t, ht, lowEq_iff_lowEquiv.mp hl⟩
  · rintro ⟨t, ht, hl⟩
    exact ⟨t, ht, lowEq_iff_lowEquiv.mpr hl⟩

/-- Untainted → low equivalence is preserved: if no reachable taint leaks to `o`, low equivalence
under reachable taints unwinds through `↓F` at every index (file 5's `Unwinds`).

Proof: `taint_bisim_with` is a strong bisimulation; `isStrongEquivalence_iff_unwinds` turns it into
the unwinding conditions, and `taintRel_iff` makes its relation the low equivalence of file 5. -/
theorem taint_unwinds (la lb o : L) (val : State → Nat) (vl : Taint L → L)
    (hval : ValSound val vl) (hsafe : ∀ t, ShadowReach [la, lb] t → NoLeak o vl t)
    (i : MultIdx la lb o) :
    Unwinds ((multPolicy la lb).observerF o)
      (fun l => (multPolicy la lb).low o l ∨ (multPolicy la lb).idxL o (gIdx la lb o) l = i)
      ((ImplOf val).oraat idleI) (TaintLowEquiv (ShadowReach [la, lb]) regsOf taintLevel o) := by
  have hEq : taintRel o [la, lb] = TaintLowEquiv (ShadowReach [la, lb]) regsOf taintLevel o :=
    funext fun s => funext fun s' => propext taintRel_iff
  -- Rewrite `taintRel` in the result rather than the goal: the goal's `TaintLowEquiv` is over
  -- `(ImplOf val).State`, which `rw` does not unfold to `State`; `exact` does.
  have h := isStrongEquivalence_iff_unwinds.mp
    (taint_bisim_with ((multPolicy la lb).observerF o)
      (fun _ _ _ _ v ha hb => observerF_put_congr v ha hb) hval hsafe i)
  rw [hEq] at h
  exact h

/-- `taint_TFNI` by the chain of file 7: untainted → low equivalence preserved
(`taint_unwinds`) → FNTI (`View.TFNI_of_lowEquiv`).

Proof: `View.TFNI_of_lowEquiv`, from the taints at `⊥`. -/
theorem taint_TFNI_of_lowEquiv (la lb o : L) (val : State → Nat) (vl : Taint L → L)
    (hval : ValSound val vl) (hsafe : ∀ t, ShadowReach [la, lb] t → NoLeak o vl t) :
    TFNI (multNPolicy la lb) o (ImplOf val) idleI :=
  View.TFNI_of_lowEquiv (V := (multNPolicy la lb).view o) (m := ImplOf val) (init := idleI)
    (Reach := ShadowReach [la, lb])
    (regs := regsOf) (lv := taintLevel) (o := o) (θ₀ := botTaint) ShadowReach.init
    (fun i => taint_unwinds la lb o val vl hval hsafe i)

/-- `taint_TFNI` for every observer.

Proof: `taint_TFNI` observer by observer. -/
theorem taint_TFNIN (la lb : L) (val : State → Nat) (vl : Taint L → L)
    (hval : ValSound val vl) (hsafe : ∀ o t, ShadowReach [la, lb] t → NoLeak o vl t) :
    TFNIN (multNPolicy la lb) (ImplOf val) idleI :=
  fun o => taint_TFNI la lb o val vl hval (hsafe o)

/-- Step 4: if no reachable taint leaks to `o`, `ImplOf val` is FNI for `o`.

Proof: `taint_TFNI`, then `TFNI.toFNI`. -/
theorem taint_FNI (la lb o : L) (val : State → Nat) (vl : Taint L → L)
    (hval : ValSound val vl) (hsafe : ∀ t, ShadowReach [la, lb] t → NoLeak o vl t) :
    FNI (multNPolicy la lb) o (ImplOf val) idleI :=
  (taint_TFNI la lb o val vl hval hsafe).toFNI

/-- Step 4 for every observer.

Proof: `taint_TFNIN`, then `TFNIN.toFNIN`. -/
theorem taint_FNIN (la lb : L) (val : State → Nat) (vl : Taint L → L)
    (hval : ValSound val vl) (hsafe : ∀ o t, ShadowReach [la, lb] t → NoLeak o vl t) :
    FNIN (multNPolicy la lb) (ImplOf val) idleI :=
  (taint_TFNIN la lb val vl hval hsafe).toFNIN

/-- Step 4 for the multiplier.

Proof: `taint_FNI` for `ImplOf (·.prod)`, which is `ImplModule` (`implOf_prod`). -/
theorem taint_FNI_mult (la lb o : L) (hsafe : ∀ t, ShadowReach [la, lb] t → NoLeak o prodVal t) :
    FNI (multNPolicy la lb) o ImplModule idleI :=
  FNI_transport implOf_prod HEq.rfl
    (taint_FNI la lb o (fun s => s.prod) prodVal prod_sound hsafe)

/-- Step 4 for `NFI`: if no reachable taint leaks to `o`, overwriting the hidden operands of
`ImplOf val` cannot be seen by `o`.

Proof: `FNI_iff_NFI`, with `fixes_fix` at every index, and `taint_FNI`. -/
theorem taint_NFI (la lb o : L) (val : State → Nat) (vl : Taint L → L)
    (hval : ValSound val vl) (hsafe : ∀ t, ShadowReach [la, lb] t → NoLeak o vl t) :
    NFI (multNPolicy la lb) o (ImplOf val) idleI :=
  (FNI_iff_NFI (multNPolicy la lb) o (ImplOf val) idleI (fun i => ⟨_, fixes_fix val i⟩)).mp
    (taint_FNI la lb o val vl hval hsafe)

/-- `taint_NFI` for every observer.

Proof: `taint_NFI` observer by observer. -/
theorem taint_NFIN (la lb : L) (val : State → Nat) (vl : Taint L → L)
    (hval : ValSound val vl) (hsafe : ∀ o t, ShadowReach [la, lb] t → NoLeak o vl t) :
    NFIN (multNPolicy la lb) (ImplOf val) idleI :=
  fun o => taint_NFI la lb o val vl hval (hsafe o)

/-! ## Leaks of the multiplier -/

/-- Steps 3 and 4 together: if `o` does not see `a`, the taint must report a leak, since the
multiplier is not FNI.

Proof: By contradiction, `taint_FNI_mult` would contradict `mult_not_FNI`. -/
theorem mult_leaks (la lb o : L) (ha : ¬ la ≤ o) :
    ∃ t, ShadowReach [la, lb] t ∧ ¬ NoLeak o prodVal t :=
  Classical.byContradiction fun hall =>
    mult_not_FNI la lb o ha (taint_FNI_mult la lb o
      (fun t ht => Classical.byContradiction fun hn => hall ⟨t, ht, hn⟩))

/-- The leak in timing: after `put` and one `mulStep`, the timing taint of `step` holds `a`'s level,
and the `getV` guard reads `step` (`mulStepFast` finishes at once when `a = 0`).

Proof: Compute the taints. -/
theorem mult_timing_leak (la lb o : L) (ha : ¬ la ≤ o) :
    ∃ t, ShadowReach [la, lb] t ∧ ¬ NoLeakT o t := by
  refine ⟨_, .rule .mulStep (.meth .put .init), fun h => ha ?_⟩
  have hg := h .getV
  simp [guardLevel, taintRule, taint_mulStep_eq, taintMethod, taint_put_eq, ctrlF, ctrlT, botTaint,
    argLevel] at hg
  tauto

/-- The leak in value: after `put` and one `mulStep`, the functional taint of `prod` holds `a`'s
level.

Proof: Compute the taints. -/
theorem mult_functional_leak (la lb o : L) (ha : ¬ la ≤ o) :
    ∃ t, ShadowReach [la, lb] t ∧ ¬ NoLeakF o prodVal t := by
  refine ⟨_, .rule .mulStep (.meth .put .init), fun h => ha ?_⟩
  have hv : prodVal (taintRule .mulStep (taintMethod [la, lb] .put botTaint)) ≤ o := h
  simp [prodVal, taintRule, taint_mulStep_eq, taintMethod, taint_put_eq, ctrlF, botTaint, argLevel] at hv
  tauto

/-- With `b` hidden from `o`, the multiplier leaks `b` in value: `getV` returns `a * b`.

Proof: Compute the taints. -/
theorem mult_functional_leak_b (la lb o : L) (hb : ¬ lb ≤ o) :
    ∃ t, ShadowReach [la, lb] t ∧ ¬ NoLeakF o prodVal t := by
  refine ⟨_, .rule .mulStep (.meth .put .init), fun h => hb ?_⟩
  have hv : prodVal (taintRule .mulStep (taintMethod [la, lb] .put botTaint)) ≤ o := h
  simp [prodVal, taintRule, taint_mulStep_eq, taintMethod, taint_put_eq, ctrlF, botTaint, argLevel] at hv
  tauto

/-! ## `ConstImpl` with `a` at `⊥` -/

/-- The control registers keep both taints at `⊥`.

Arguments:
* `t`: the taints. -/
def CtrlBot (t : Taint L) : Prop :=
  t.busy_F = ⊥ ∧ t.busy_T = ⊥ ∧ t.a_F = ⊥ ∧ t.a_T = ⊥ ∧ t.step_F = ⊥ ∧ t.step_T = ⊥

/-- With `a` at `⊥`, every reachable taint keeps the control registers at `⊥`.

Proof: By induction on `ShadowReach`: every control taint is a join of control taints and of
`a`'s level. -/
theorem ctrl_bot {lb : L} {t : Taint L} (h : ShadowReach [⊥, lb] t) : CtrlBot t := by
  induction h with
  | init => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | rule r _ ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih
    cases r <;>
      simp [CtrlBot, taintRule, taint_mulStep_eq, taint_mulStepFast_eq, ctrlF, ctrlT,
        h1, h2, h3, h4, h5, h6]
  | meth m _ ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih
    cases m <;>
      simp [CtrlBot, taintMethod, taint_put_eq, taint_getA_eq, taint_getV_eq, argLevel,
        h1, h2, h3, h4, h5, h6]

/-- With `a` at `⊥`, no reachable taint leaks `ConstImpl`'s result to any observer.

Proof: The guards only read control taints, at `⊥` (`ctrl_bot`); the value is at `⊥`. -/
theorem const_safe (lb : L) :
    ∀ (o : L) (t : Taint L), ShadowReach [⊥, lb] t → NoLeak o constVal t := by
  intro o t ht
  obtain ⟨h1, h2, -, -, h5, h6⟩ := ctrl_bot ht
  refine ⟨bot_le, fun m => ?_⟩
  cases m <;> simp [guardLevel, h1, h2, h5, h6]

/-- `ConstImpl` with `a` at `⊥` is TFNI for every observer, whatever the level of `b`; the taint
proves it. With `b` hidden, this is the non-vacuous instance of step 4.

Proof: `taint_TFNIN` with `const_sound` and `const_safe`. -/
theorem const_TFNIN (lb : L) : TFNIN (multNPolicy (⊥ : L) lb) ConstImpl idleI :=
  taint_TFNIN ⊥ lb (fun _ => 0) constVal const_sound (const_safe lb)

/-- `ConstImpl` with `a` at `⊥` is FNI for every observer.

Proof: `const_TFNIN`. -/
theorem const_FNIN (lb : L) : FNIN (multNPolicy (⊥ : L) lb) ConstImpl idleI :=
  (const_TFNIN lb).toFNIN

/-- `ConstImpl` with `a` at `⊥` is NFI for every observer.

Proof: `taint_NFIN` with `const_sound` and `const_safe`. -/
theorem const_NFIN (lb : L) : NFIN (multNPolicy (⊥ : L) lb) ConstImpl idleI :=
  taint_NFIN ⊥ lb (fun _ => 0) constVal const_sound (const_safe lb)

/-! ## More consequences of the soundness theorem -/

/-- No leak is no functional leak and no timing leak.

Proof: By definition. -/
theorem noLeak_iff (o : L) (vl : Taint L → L) (t : Taint L) :
    NoLeak o vl t ↔ NoLeakF o vl t ∧ NoLeakT o t :=
  Iff.rfl

/-- `ConstImpl` can only leak in timing: its value is at `⊥`.

Proof: `const_no_functional_leak`. -/
theorem noLeak_const_iff (o : L) (t : Taint L) : NoLeak o constVal t ↔ NoLeakT o t :=
  ⟨fun h => h.2, fun h => ⟨const_no_functional_leak o t, h⟩⟩

/-- Step 4 for the multiplier, for every observer.

Proof: `taint_FNI_mult` observer by observer. -/
theorem taint_FNIN_mult (la lb : L)
    (hsafe : ∀ o t, ShadowReach [la, lb] t → NoLeak o prodVal t) :
    FNIN (multNPolicy la lb) ImplModule idleI :=
  fun o => taint_FNI_mult la lb o (hsafe o)

/-- `taint_TFNIN` for the multiplier, with the functional and the timing condition given apart.

Proof: `taint_TFNIN` with `prod_sound`; together the two conditions are `NoLeak`. -/
theorem taint_TFNIN_split (la lb : L)
    (hF : ∀ o t, ShadowReach [la, lb] t → NoLeakF o prodVal t)
    (hT : ∀ o t, ShadowReach [la, lb] t → NoLeakT o t) :
    TFNIN (multNPolicy la lb) (ImplOf (fun s => s.prod)) idleI :=
  taint_TFNIN la lb (fun s => s.prod) prodVal prod_sound (fun o t ht => ⟨hF o t ht, hT o t ht⟩)

/-- `taint_FNIN_mult`, with the functional and the timing condition given apart.

Proof: `taint_FNIN_mult`; together the two conditions are `NoLeak`. -/
theorem taint_FNIN_mult_split (la lb : L)
    (hF : ∀ o t, ShadowReach [la, lb] t → NoLeakF o prodVal t)
    (hT : ∀ o t, ShadowReach [la, lb] t → NoLeakT o t) :
    FNIN (multNPolicy la lb) ImplModule idleI :=
  taint_FNIN_mult la lb (fun o t ht => ⟨hF o t ht, hT o t ht⟩)

/-- Step 4 for `NFI`, for the multiplier.

Proof: `FNI_iff_NFI` (with `fixes_fix` for `ImplOf (·.prod)`, which is `ImplModule`) and
`taint_FNI_mult`. -/
theorem taint_NFI_mult (la lb o : L)
    (hsafe : ∀ t, ShadowReach [la, lb] t → NoLeak o prodVal t) :
    NFI (multNPolicy la lb) o ImplModule idleI := by
  have hr : ∀ i, ∃ r, Fixes (multNPolicy la lb).P o ((multNPolicy la lb).g o) i ImplModule r := by
    intro i
    refine ⟨fix la lb o i.val.1 i.val.2, ?_⟩
    rw [← implOf_prod]
    exact fixes_fix (fun s => s.prod) i
  exact (FNI_iff_NFI (multNPolicy la lb) o ImplModule idleI hr).mp (taint_FNI_mult la lb o hsafe)

/-- Step 4 contraposed: if the multiplier is not FNI for `o`, some reachable taint leaks to `o`.

Arguments:
* `h`: the multiplier is not FNI for `o`.

Proof: By contradiction with `taint_FNI_mult`. -/
theorem leak_of_not_FNI (la lb o : L) (h : ¬ FNI (multNPolicy la lb) o ImplModule idleI) :
    ∃ t, ShadowReach [la, lb] t ∧ ¬ NoLeak o prodVal t :=
  Classical.byContradiction fun hall =>
    h (taint_FNI_mult la lb o
      (fun t ht => Classical.byContradiction fun hn => hall ⟨t, ht, hn⟩))

/-- With `a` hidden from `o`, `ConstImpl` leaks nothing in value but leaks in timing.

Proof: `const_no_functional_leak` and `mult_timing_leak`. -/
theorem const_timing_leak (la lb o : L) (ha : ¬ la ≤ o) :
    (∀ t, NoLeakF o constVal t) ∧ ∃ t, ShadowReach [la, lb] t ∧ ¬ NoLeakT o t :=
  ⟨const_no_functional_leak o, mult_timing_leak la lb o ha⟩

/-- With `a` hidden from `o`, the taint rejects `ConstImpl`: some reachable taint leaks in timing.

Proof: `mult_timing_leak`. -/
theorem const_rejected (la lb o : L) (ha : ¬ la ≤ o) :
    ∃ t, ShadowReach [la, lb] t ∧ ¬ NoLeak o constVal t := by
  obtain ⟨t, ht, hn⟩ := mult_timing_leak la lb o ha
  exact ⟨t, ht, fun h => hn h.2⟩

end ReachingStar.Bluespec.Multiplier.Taint

end TaintSoundness

/-! ### 5.6 Which properties the multiplier has -/

section ClassificationOfMultiplier

/-!
### Which properties the multiplier has

For the policy `multNPolicy la lb` (put's operands at `la` and `lb`, everything else at `⊥`) and an
observer at level `o`, the multiplier `ImplModule` is:

| `o` sees     | `TFNI` | `FNI` | `FNIHat` | `TNI` (`multSched`) |
|--------------|--------|-------|----------|---------------------|
| `a` and `b`  | yes    | yes   | yes      | yes                 |
| `a`, not `b` | no     | no    | no       | yes                 |
| not `a`      | no     | no    | no       | no                  |

(`mult_classification`, section 5.6.1). The three functional properties (on ORAAT) hold exactly when
`o` sees both operands, because `getV` returns `a * b`; `TNI` (on cycle-accurate) holds exactly when
`o` sees `a`, because only `a` decides how many cycles a multiplication takes.

* Positive: when every step is low for `o`, the two LTSs coincide (`TFNI_of_low`, `impl_low`,
  `mult_TFNI`); `TFNI` gives `FNI` and `FNIHat`. When `o` sees `a`, the control taints stay below
  `a`'s level (`ctrl_le_a`), so nothing leaks in timing (`noLeakT_of_ctrlLe`), and the multiplier
  is `TNI` (`mult_TNI`, section 5.6.1).
* Negative: if `o` misses an operand, `getV` reveals it even when the number of internal steps is
  ignored (`mult_not_FNIHat`), which rules out `FNI` and `TFNI` too. If `o` misses `a`, the number
  of cycles reveals it (`mult_not_TNI`, section 5.6.1).
-/

open BluespecPrelude
open BluespecVerification
open ReachingStar.Security
open ReachingStar.MultiplierImpl

namespace ReachingStar.Bluespec.Multiplier.Taint

variable {L : Type} [Lattice L] [OrderBot L] [DecidableLE L]

/-! ## `o` sees both operands: every property holds -/

/-- When `o` sees both operands, every step of the multiplier is low for `o`.

Arguments:
* `ha`, `hb`: `o` sees `a` and `b`.
* `h`: a step of `⟦ImplModule⟧_ORAAT`.

Proof: A rule is `τ`, which is low. A method call is `put` with both operands seen
(`isLow_put_low`), or `getA`, `getV`, which have no arguments and a result at `⊥` (`isLow_getA`,
`isLow_getV`). -/
theorem impl_low {la lb o : L} (ha : la ≤ o) (hb : lb ≤ o) {s s' : ImplModule.State}
    {l : LTSLabel (Label Method)} (h : (ImplModule.oraat idleI).Step s l s') :
    (multPolicy la lb).low o l := by
  cases l with
  | τ => trivial
  | vis e =>
    have hm := Module.oraat_vis_iff.mp h
    obtain ⟨n, fp⟩ := e
    cases n with
    | put =>
      obtain ⟨a, b, v, -, rfl, -⟩ := hm
      exact isLow_put_low ha hb a b v
    | getA => exact isLow_getA fp
    | getV => exact isLow_getV fp

/-- When `o` sees both operands, the multiplier is `TFNI` for `o`.

Proof: `TFNI_of_low` with `impl_low`. -/
theorem mult_TFNI (la lb o : L) (ha : la ≤ o) (hb : lb ≤ o) :
    TFNI (multNPolicy la lb) o ImplModule idleI :=
  TFNI_of_low (fun h => impl_low ha hb h)

/-- When `o` sees both operands, the multiplier is `FNI` for `o`.

Proof: `mult_TFNI`, then `TFNI.toFNI`. -/
theorem mult_FNI (la lb o : L) (ha : la ≤ o) (hb : lb ≤ o) :
    FNI (multNPolicy la lb) o ImplModule idleI :=
  (mult_TFNI la lb o ha hb).toFNI

/-- When `o` sees both operands, the multiplier is `FNIHat` for `o`.

Proof: `mult_FNI`, then `FNI.toHat`. -/
theorem mult_FNIHat (la lb o : L) (ha : la ≤ o) (hb : lb ≤ o) :
    FNIHat (multNPolicy la lb) o ImplModule idleI :=
  (mult_FNI la lb o ha hb).toHat

/-! ## `o` sees `a`: nothing leaks in timing -/

/-- The control taints are at most `c`.

Arguments:
* `c`: the bound.
* `t`: the taints. -/
def CtrlLe (c : L) (t : Taint L) : Prop :=
  t.busy_F ≤ c ∧ t.busy_T ≤ c ∧ t.a_F ≤ c ∧ t.a_T ≤ c ∧ t.step_F ≤ c ∧ t.step_T ≤ c

/-- Every reachable taint keeps the control registers at most at `a`'s level: `b`'s level never
reaches `busy`, `a` or `step`.

Proof: By induction on `ShadowReach`: every control taint is a join of control taints and, for
`a` after `put`, of `a`'s level. -/
theorem ctrl_le_a {la lb : L} {t : Taint L} (h : ShadowReach [la, lb] t) : CtrlLe la t := by
  induction h with
  | init => exact ⟨bot_le, bot_le, bot_le, bot_le, bot_le, bot_le⟩
  | rule r _ ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih
    cases r <;>
      simp [CtrlLe, taintRule, taint_mulStep_eq, taint_mulStepFast_eq, ctrlF, ctrlT, sup_le_iff,
        h1, h2, h3, h4, h5, h6]
  | meth m _ ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih
    cases m <;>
      simp [CtrlLe, taintMethod, taint_put_eq, taint_getA_eq, taint_getV_eq, argLevel, sup_le_iff,
        h1, h2, h3, h4, h5, h6]

/-- Control taints at most `c ≤ o` leak nothing in timing to `o`.

Arguments:
* `hc`: the control taints are at most `c`.
* `ho`: `o` sees `c`.

Proof: Every guard level is a join of `busy` and `step` taints. -/
theorem noLeakT_of_ctrlLe {c o : L} {t : Taint L} (hc : CtrlLe c t) (ho : c ≤ o) :
    NoLeakT o t := by
  obtain ⟨h1, h2, -, -, h5, h6⟩ := hc
  have g1 : t.busy_F ≤ o := le_trans h1 ho
  have g2 : t.busy_T ≤ o := le_trans h2 ho
  have g5 : t.step_F ≤ o := le_trans h5 ho
  have g6 : t.step_T ≤ o := le_trans h6 ho
  intro m
  cases m <;> simp [guardLevel, sup_le_iff, g1, g2, g5, g6]

/-! ## `o` misses an operand: no functional property holds -/

/-- `a * 0` is not `1` modulo `2^8`. -/
theorem mul_zero_mod_ne_one (a : Word) :
    (a.toNat * (0 : Word).toNat) % ReachingStar.MultiplierImpl.modulus ≠ 1 := by
  first
    | simp
    | (rw [show (0 : Word).toNat = 0 from rfl, Nat.mul_zero, Nat.zero_mod]; decide)

/-- If `o` misses an operand, the multiplier is not even `FNIHat` for `o`: `getV` reveals the
operand, whatever the number of internal steps.

Proof: Suppose a Milner weak bisimulation `R` relates `⟦M⟧^{P,o}` and `⟦M⟧^{P,o}_0` from the idle
state.
1. `⟦M⟧^{P,o}` runs `put(1, 1)`. `⟦M⟧^{P,o}_0` must answer with `τ*`, a `put`, and `τ*`. From the
   idle state no rule fires (`idle_rules`). The `put` has a hidden operand, so it must have index
   `0` (`idx_put`): its hidden operand is `0`, and its product `r` is not `1`
   (`zero_mul_mod_ne_one`, `mul_zero_mod_ne_one`). Its rules keep `mulInv r`.
2. `⟦M⟧^{P,o}` runs its rules to the end (`mulInv_reaches_done`); `⟦M⟧^{P,o}_0` answers with rules
   (`IsEquivalenceHat.tauStar_left`), keeping `mulInv r`.
3. `⟦M⟧^{P,o}` calls `getV`, which returns `1`. `⟦M⟧^{P,o}_0` must answer, after rules, with a
   `getV` that `↓F` sees the same of, which returns `r` (`mulInv_done`); so `r = 1` (`getV_inj`), a
   contradiction. -/
theorem mult_not_FNIHat (la lb o : L) (hh : ¬ la ≤ o ∨ ¬ lb ≤ o) :
    ¬ FNIHat (multNPolicy la lb) o ImplModule idleI := by
  intro hF
  obtain ⟨R, hR, hinit⟩ := hF 0
  have hRI : R idleI idleI := hinit
  -- 1. `put(1, 1)` on the left
  have hput : ImplModule.getMethod idleI ⟨.put, Footprint.arg2 (1 : Word) (1 : Word) Unit_⟩
      (init_state 1 1) :=
    ⟨1, 1, Unit_, rfl, rfl, rfl⟩
  have hstep₁ := semF_vis (P := multPolicy la lb) (o := o) (init := idleI) hput
  obtain ⟨b₁, hb₁, hR₁⟩ := (hR _ _ hRI _).1 _ hstep₁
  -- the answer on the right has a hidden operand `0`, so its product is not `1`
  have hInv₁ : ∃ r, r ≠ 1 ∧ mulInv r b₁ := by
    obtain ⟨c₁, c₂, hτ₁, hs, hτ₂⟩ := LTS.WeakStepHat.toWeakStep (multPolicy_noHighF _) hb₁
    have hc₁ : c₁ = idleI := idle_rules (semFAt_tauStar_rules multPolicy_noHighF hτ₁)
    subst hc₁
    obtain ⟨l₀, hl, hs', hk⟩ := semFAt_inv hs
    cases l₀ with
    | τ => exact absurd hl.symm (multPolicy_noHighF _)
    | vis e =>
      have hm := Module.oraat_vis_iff.mp hs'
      have hn := name_eq_of_projectF hl
      obtain ⟨n, fp⟩ := e
      cases n with
      | getA => cases hn
      | getV => cases hn
      | put =>
        obtain ⟨a', b', v', hact, rfl, -⟩ := hm
        have hc₂ : c₂ = init_state a' b' := (congrArg (fun r => r.avAction_) hact).symm
        subst hc₂
        rcases hk with hlow | hidx
        · exact absurd hlow (not_isLow_put hh a' b' v')
        · have hidx' : (multPolicy la lb).idx o (gIdx la lb o)
              ⟨.put, Footprint.arg2 a' b' v'⟩ = 0 := hidx
          rw [idx_put hh] at hidx'
          have h0 : keep (decide (la ≤ o)) a' = 0 :=
            congrArg (fun c : MultIdx la lb o => c.val.1) hidx'
          have h1 : keep (decide (lb ≤ o)) b' = 0 :=
            congrArg (fun c : MultIdx la lb o => c.val.2) hidx'
          have hr : (a'.toNat * b'.toNat) % ReachingStar.MultiplierImpl.modulus ≠ 1 := by
            rcases hh with ha | hb
            · have ha' : a' = 0 := by simpa [keep, ha] using h0
              subst ha'
              exact zero_mul_mod_ne_one b'
            · have hb' : b' = 0 := by simpa [keep, hb] using h1
              subst hb'
              exact mul_zero_mod_ne_one a'
          exact ⟨_, hr,
            mulInv_star (semFAt_tauStar_rules multPolicy_noHighF hτ₂) (mulInv_initial _ _)⟩
  -- 2. the rules on the left, matched by rules on the right
  obtain ⟨t, hrun, hdone, hinvt⟩ :=
    mulInv_reaches_done (mulInv_initial (1 : Word).toNat (1 : Word).toNat)
  obtain ⟨b₂, hb₂, hR₂⟩ :=
    LTS.IsEquivalenceHat.tauStar_left (EquivalenceKind.isRel_milner.mp hR) hR₁ (semF_tauStar hrun)
  have hInv₂ : ∃ r, r ≠ 1 ∧ mulInv r b₂ := by
    obtain ⟨r, hr, hi⟩ := hInv₁
    exact ⟨r, hr, mulInv_star (semFAt_tauStar_rules multPolicy_noHighF hb₂) hi⟩
  -- 3. `getV` on the left returns `1`
  have hbusy : t.busy = true := by
    obtain ⟨_, hb, -⟩ := hinvt
    exact hb
  have hprod : t.prod = 1 := (mulInv_done hinvt hdone).trans one_mul_one_mod
  have hget : ImplModule.getMethod t ⟨.getV, Footprint.arg0 t.prod⟩ t := by
    refine ⟨t.prod, rfl, rfl, ?_⟩
    simp [ReachingStar.MultiplierImpl.meth_RDY_getV, hbusy, hdone]
  have hstepV := semF_vis (P := multPolicy la lb) (o := o) (init := idleI) hget
  obtain ⟨b₃, hb₃, -⟩ := (hR _ _ hR₂ _).1 _ hstepV
  obtain ⟨c₃, c₄, hτ₃, hs₃, -⟩ := LTS.WeakStepHat.toWeakStep (multPolicy_noHighF _) hb₃
  obtain ⟨r, hr1, hir⟩ : ∃ r, r ≠ 1 ∧ mulInv r c₃ := by
    obtain ⟨r, hr, hi⟩ := hInv₂
    exact ⟨r, hr, mulInv_star (semFAt_tauStar_rules multPolicy_noHighF hτ₃) hi⟩
  -- the answer on the right returns `r`
  obtain ⟨l₀, hl, hs', -⟩ := semFAt_inv hs₃
  cases l₀ with
  | τ => exact absurd hl.symm (multPolicy_noHighF _)
  | vis e =>
    have hm := Module.oraat_vis_iff.mp hs'
    have hn := name_eq_of_projectF hl
    obtain ⟨n, fp⟩ := e
    cases n with
    | put => cases hn
    | getA => cases hn
    | getV =>
      obtain ⟨v, hact, rfl, hrdy⟩ := hm
      have hv : c₃.prod = v := congrArg (fun r => r.avValue_) hact
      have hready : c₃.busy = true ∧ c₃.step = ReachingStar.MultiplierImpl.width := by
        unfold ReachingStar.MultiplierImpl.meth_RDY_getV at hrdy
        split at hrdy
        · assumption
        · simp at hrdy
      have hvr : v = r := hv.symm.trans (mulInv_done hir hready.2)
      have hv1 : v = 1 := (getV_inj hl).trans hprod
      exact hr1 (hvr.symm.trans hv1)

/-- If `o` misses an operand, the multiplier is not `FNI` for `o`.

Proof: `FNI` implies `FNIHat` (`FNI.toHat`), which `mult_not_FNIHat` rules out. -/
theorem mult_not_FNI' (la lb o : L) (hh : ¬ la ≤ o ∨ ¬ lb ≤ o) :
    ¬ FNI (multNPolicy la lb) o ImplModule idleI :=
  fun h => mult_not_FNIHat la lb o hh h.toHat

/-- If `o` misses an operand, the multiplier is not `TFNI` for `o`.

Proof: `TFNI` implies `FNI` (`TFNI.toFNI`), which `mult_not_FNI'` rules out. -/
theorem mult_not_TFNI (la lb o : L) (hh : ¬ la ≤ o ∨ ¬ lb ≤ o) :
    ¬ TFNI (multNPolicy la lb) o ImplModule idleI :=
  fun h => mult_not_FNI' la lb o hh h.toFNI

end ReachingStar.Bluespec.Multiplier.Taint

end ClassificationOfMultiplier

/-! ### 5.6.1 Timing non-interference on the cycle-accurate semantics (Definition 4)

`TNI` is Definition 4: strong bisimulation of `⟦M⟧_{S,CA}` seen through `↓T` lifted to cycles.

* `taint_stepBisimT`: if no reachable taint leaks in timing to `o`, low equivalence under reachable
  taints matches every transition of `ImplOf val` by a transition of the same name, seen the same
  through `↓T` and kept at the index (file 5's `StepBisim`): each rule by the same rule (the control
  registers agree), `put` by `put` with its hidden operands replaced by those of the index, `getA`
  and `getV` by themselves (`↓T` hides the value `getV` returns).
* `taint_TNI`: so `ImplOf val` is `TNI` for `o` and every schedule (file 8's `TNI_of_stepBisim`),
  `mult_TNI` when `o` sees `a`, `const_TNIN` when `a` is at `⊥`.
* `implOf_not_TNI`: if `o` does not see `a`, no `ImplOf val` is `TNI` for `o` and the schedule
  `multSched` (the methods, then the rules): with `a = 0`, `put` and `mulStepFast` finish in the
  first cycle and `getV` is ready in the second; with `a = 1`, `put` and one `mulStep` leave
  `step = 1`, and `getV` is not ready in the second cycle. `const_not_TNI`, `mult_not_TNI`.
* `mult_classification`: `TFNI`, `FNI`, `FNIHat` (ORAAT) exactly when `o` sees both operands, `TNI`
  (cycle-accurate, `multSched`) exactly when `o` sees `a`.
-/

section TimingCAOfMultiplier

open BluespecPrelude
open BluespecVerification
open ReachingStar.Security
open ReachingStar.MultiplierImpl

namespace ReachingStar.Bluespec.Multiplier.Taint

variable {L : Type} [Lattice L] [OrderBot L] [DecidableLE L]

/-! #### Guards and rules -/

/-- `put` needs `busy = false`.

Proof: Its guard. -/
theorem put_ready {val : State → Nat} {fp : Footprint} {s s' : State}
    (h : (ImplOf val).methods .put fp s s') : s.busy = false := by
  obtain ⟨_, _, _, -, -, hrdy⟩ := h
  unfold meth_RDY_put at hrdy
  cases hb : s.busy
  · rfl
  · rw [hb] at hrdy
    simp at hrdy

/-- `getA` needs `busy` and `step = width`.

Proof: Its guard. -/
theorem getA_ready {val : State → Nat} {fp : Footprint} {s s' : State}
    (h : (ImplOf val).methods .getA fp s s') : s.busy = true ∧ s.step = width := by
  obtain ⟨_, -, -, hrdy⟩ := h
  unfold meth_RDY_getA at hrdy
  split at hrdy
  · assumption
  · simp at hrdy

/-- `getV` needs `busy` and `step = width`.

Proof: Its guard. -/
theorem getV_ready {val : State → Nat} {fp : Footprint} {s s' : State}
    (h : (ImplOf val).methods .getV fp s s') : s.busy = true ∧ s.step = width := by
  obtain ⟨_, -, -, hrdy⟩ := h
  unfold meth_RDY_getV at hrdy
  split at hrdy
  · assumption
  · simp at hrdy

/-- Every rule needs `busy`.

Proof: The conditions of `mulStep` and `mulStepFast`. -/
theorem rule_busy {val : State → Nat} {r : Rule} {s s' : State}
    (h : (ImplOf val).getRule r s s') : s.busy = true := by
  cases r with
  | mulStep =>
    have h' : rule_mulStep s = (BTrue Unit_, s') := h
    unfold rule_mulStep at h'
    split at h'
    · rename_i hc
      exact hc.1
    · simp at h'
  | mulStepFast =>
    have h' : rule_mulStepFast s = (BTrue Unit_, s') := h
    unfold rule_mulStepFast at h'
    split at h'
    · rename_i hc
      exact hc.1
    · simp at h'

/-- `mulStep` counts one step and keeps `busy` and `a`.

Proof: Its update. -/
theorem mulStep_post {val : State → Nat} {s s' : State}
    (h : (ImplOf val).getRule .mulStep s s') :
    s'.step = s.step + 1 ∧ s'.busy = s.busy ∧ s'.a = s.a := by
  have h' : rule_mulStep s = (BTrue Unit_, s') := h
  unfold rule_mulStep at h'
  split at h'
  · injection h' with _ hs
    subst hs
    exact ⟨rfl, rfl, rfl⟩
  · simp at h'

/-- `mulStepFast` needs `a = 0`.

Proof: Its condition. -/
theorem mulStepFast_a {val : State → Nat} {s s' : State}
    (h : (ImplOf val).getRule .mulStepFast s s') : s.a = 0 := by
  have h' : rule_mulStepFast s = (BTrue Unit_, s') := h
  unfold rule_mulStepFast at h'
  split at h'
  · rename_i hc
    exact hc.2.1
  · simp at h'

/-- A rule that fires and one that does not give different results.

Proof: Different constructors of `t_bool`. -/
theorem pair_ne {α : Type} {x y : α} : (BFalse Unit_, x) ≠ (BTrue Unit_, y) := fun h => by
  cases h

/-- `mulStep` can fire when busy, with `a ≠ 0` and `step < width`.

Arguments:
* `hb`, `ha`, `hs`: the condition of `mulStep`.

Proof: Its condition holds. -/
theorem mulStep_enabled {val : State → Nat} {s : State} (hb : s.busy = true) (ha : s.a ≠ 0)
    (hs : s.step < width) : ∃ s', (ImplOf val).getRule .mulStep s s' := by
  refine ⟨{ s with
    b := s.b / base
    prod := (stepSum s % base) * topPlace + s.prod / base
    carry := stepSum s / base
    step := s.step + 1 }, ?_⟩
  show rule_mulStep s = _
  unfold rule_mulStep
  exact if_pos ⟨hb, ha, hs⟩

/-- From a state that is not busy, a cycle of a schedule without `put` takes nothing.

Arguments:
* `hc`: the cycle.

Proof: By induction on the cycle: `getA`, `getV` and every rule need `busy`. -/
theorem cyc_quiet {val : State → Nat} {S : Schedule Rule Method} {s s' : (ImplOf val).State}
    {ℓ : List (Label Method)} (hc : Cyc (ImplOf val) S s ℓ s') :
    (∀ x ∈ S, x ≠ .meth .put) → s.busy = false → ℓ = [] := by
  induction hc with
  | nil => exact fun _ _ => rfl
  | rule hr _ _ =>
    intro _ hb
    rw [rule_busy hr] at hb
    cases hb
  | skipRule _ _ ih => exact fun hS hb => ih (fun x hx => hS x (List.mem_cons_of_mem _ hx)) hb
  | @meth n _ _ _ _ _ _ hm _ _ =>
    intro hS hb
    cases n with
    | put => exact absurd rfl (hS _ List.mem_cons_self)
    | getA =>
      rw [(getA_ready hm).1] at hb
      cases hb
    | getV =>
      rw [(getV_ready hm).1] at hb
      cases hb
  | skipMeth _ ih => exact fun hS hb => ih (fun x hx => hS x (List.mem_cons_of_mem _ hx)) hb

/-- A cycle of a schedule of rules only takes no method.

Arguments:
* `hc`: the cycle.

Proof: By induction on the cycle; a method is not in the schedule. -/
theorem cyc_rules_nil {val : State → Nat} {S : Schedule Rule Method} {s s' : (ImplOf val).State}
    {ℓ : List (Label Method)} (hc : Cyc (ImplOf val) S s ℓ s') :
    (∀ x ∈ S, ∃ r, x = .rule r) → ℓ = [] := by
  induction hc with
  | nil => exact fun _ => rfl
  | rule _ _ ih => exact fun hS => ih (fun x hx => hS x (List.mem_cons_of_mem _ hx))
  | skipRule _ _ ih => exact fun hS => ih (fun x hx => hS x (List.mem_cons_of_mem _ hx))
  | meth _ _ _ =>
    intro hS
    obtain ⟨r, hr⟩ := hS _ List.mem_cons_self
    cases hr
  | skipMeth _ ih => exact fun hS => ih (fun x hx => hS x (List.mem_cons_of_mem _ hx))

/-! #### Every transition matched: `TNI` for every schedule -/

/-- The timing observer sees the same of two `getV` labels: it hides the value.

Proof: Both are the mask without the return value, and `getV` has no argument. -/
theorem observerT_getV_congr {la lb o : L} (v v' : Nat) :
    (multPolicy la lb).observerT o ⟨.getV, Footprint.arg0 v⟩ =
      (multPolicy la lb).observerT o ⟨.getV, Footprint.arg0 v'⟩ := by
  rw [SecurityPolicy.observerT_of_trans_le (multPolicy_trans _),
    SecurityPolicy.observerT_of_trans_le (multPolicy_trans _)]
  first
    | rfl
    | done

/-- If no reachable taint leaks in timing to `o`, low equivalence under reachable taints
(`taintRel`) matches every transition of `ImplOf val` by a transition of the same name, seen the
same through `↓T` and kept at the index `i`.

Arguments:
* `hT`: no reachable taint leaks in timing to `o`.
* `i`: the index.

Proof: Take states low-equivalent under a reachable taint `t`; the control level is visible
(`ctrl_le`), and so are `busy` and `step` (`noLeakT_parts`).
* A rule is the same rule on the other side (`unwind_mulStep`, `unwind_mulStepFast`).
* `put` on the left is `put` with its hidden operands replaced by those of `i` on the right, which
  `↓T` sees the same (`observerT_put_congr`) and the filter keeps (`filter_put_ow`); a kept `put`
  on the right is the same `put` on the left. The new states are low-equivalent (`unwind_put`).
* `getA` is `getA` (`unwind_getA`). `getV` is `getV` returning the other state's value, which `↓T`
  does not see (`observerT_getV_congr`); its guard reads `busy` and `step`. Both are low. -/
theorem taint_stepBisimT (la lb o : L) (val : State → Nat)
    (hT : ∀ t, ShadowReach [la, lb] t → NoLeakT o t) (i : MultIdx la lb o) :
    StepBisim (ImplOf val) ((multNPolicy la lb).view o).T (((multNPolicy la lb).view o).keep i)
      (taintRel o [la, lb]) := by
  have hseen : ∀ (k : L) (d x : Word), k ≤ o → x = ow (decide (k ≤ o)) d x :=
    fun k d x hk => ow_seen (decide_eq_true hk)
  refine ⟨?_, ?_, ?_, ?_⟩
  -- a rule on the left
  · rintro s s' s₁ r ⟨t, ht, hlow⟩ hr
    have hc := ctrl_le hT ht
    cases r with
    | mulStep =>
      obtain ⟨s₁', h₁, h₂⟩ := unwind_mulStep hc hlow hr
      exact ⟨s₁', h₁, taintRule .mulStep t, .rule .mulStep ht, h₂⟩
    | mulStepFast =>
      obtain ⟨s₁', h₁, h₂⟩ := unwind_mulStepFast hc hlow hr
      exact ⟨s₁', h₁, taintRule .mulStepFast t, .rule .mulStepFast ht, h₂⟩
  -- a rule on the right
  · rintro s s' s₁' r ⟨t, ht, hlow⟩ hr
    have hc := ctrl_le hT ht
    cases r with
    | mulStep =>
      obtain ⟨s₁, h₁, h₂⟩ := unwind_mulStep hc (lowEq_symm hlow) hr
      exact ⟨s₁, h₁, taintRule .mulStep t, .rule .mulStep ht, lowEq_symm h₂⟩
    | mulStepFast =>
      obtain ⟨s₁, h₁, h₂⟩ := unwind_mulStepFast hc (lowEq_symm hlow) hr
      exact ⟨s₁, h₁, taintRule .mulStepFast t, .rule .mulStepFast ht, lowEq_symm h₂⟩
  -- a call on the left
  · rintro s s' s₁ n fp ⟨t, ht, hlow⟩ hm
    have hc := ctrl_le hT ht
    obtain ⟨hgb, hgs⟩ := noLeakT_parts (hT t ht)
    cases n with
    | put =>
      obtain ⟨a, b, v, hact, rfl, hrdy⟩ := hm
      have hs₁ : s₁ = init_state a b := (congrArg (fun r => r.avAction_) hact).symm
      subst hs₁
      cases v
      exact ⟨Footprint.arg2 (ow (decide (la ≤ o)) i.val.1 a) (ow (decide (lb ≤ o)) i.val.2 b) Unit_,
        init_state (ow (decide (la ≤ o)) i.val.1 a) (ow (decide (lb ≤ o)) i.val.2 b),
        ⟨ow (decide (la ≤ o)) i.val.1 a, ow (decide (lb ≤ o)) i.val.2 b, Unit_, rfl, rfl,
          rdy_put_transfer (lowEq_busy hlow hgb) hrdy⟩,
        (observerT_put_congr Unit_ (hseen la i.val.1 a) (hseen lb i.val.2 b)).symm,
        filter_put_ow i a b Unit_,
        taint_put [la, lb] t, .meth .put ht,
        unwind_put (fun hl => hseen la i.val.1 a hl) (fun hl => hseen lb i.val.2 b hl)⟩
    | getA =>
      obtain ⟨s₁', hj, hlow'⟩ := unwind_getA hgb hgs hlow hm
      exact ⟨fp, s₁', hj, rfl, .inl (isLow_getA fp), taint_getA t, .meth .getA ht, hlow'⟩
    | getV =>
      obtain ⟨v, hact, rfl, hrdy⟩ := hm
      have hs₁ : s₁ = s := (congrArg (fun r => r.avAction_) hact).symm
      subst hs₁
      obtain ⟨hb, -, hst⟩ := ctrl_parts hc
      refine ⟨Footprint.arg0 (val s'), s', ⟨val s', rfl, rfl, ?_⟩, observerT_getV_congr _ _,
        .inl (isLow_getV _), t, ht, hlow⟩
      unfold meth_RDY_getV at hrdy ⊢
      rw [← lowEq_busy hlow hb, ← lowEq_step hlow hst]
      exact hrdy
  -- a kept call on the right
  · rintro s s' s₁' n fp ⟨t, ht, hlow⟩ hm -
    have hc := ctrl_le hT ht
    obtain ⟨hgb, hgs⟩ := noLeakT_parts (hT t ht)
    cases n with
    | put =>
      obtain ⟨a, b, v, hact, rfl, hrdy⟩ := hm
      have hs₁ : s₁' = init_state a b := (congrArg (fun r => r.avAction_) hact).symm
      subst hs₁
      cases v
      exact ⟨Footprint.arg2 a b Unit_, init_state a b,
        ⟨a, b, Unit_, rfl, rfl, rdy_put_transfer (lowEq_busy hlow hgb).symm hrdy⟩, rfl,
        taint_put [la, lb] t, .meth .put ht, lowEq_refl⟩
    | getA =>
      obtain ⟨s₁, hj, hlow'⟩ := unwind_getA hgb hgs (lowEq_symm hlow) hm
      exact ⟨fp, s₁, hj, rfl, taint_getA t, .meth .getA ht, lowEq_symm hlow'⟩
    | getV =>
      obtain ⟨v, hact, rfl, hrdy⟩ := hm
      have hs₁ : s₁' = s' := (congrArg (fun r => r.avAction_) hact).symm
      subst hs₁
      obtain ⟨hb, -, hst⟩ := ctrl_parts hc
      refine ⟨Footprint.arg0 (val s), s, ⟨val s, rfl, rfl, ?_⟩, observerT_getV_congr _ _,
        t, ht, hlow⟩
      unfold meth_RDY_getV at hrdy ⊢
      rw [lowEq_busy hlow hb, lowEq_step hlow hst]
      exact hrdy

/-- If no reachable taint leaks in timing to `o`, `ImplOf val` is `TNI` (Definition 4) for `o` and
every schedule, whatever value `getV` returns.

Proof: `TNI_of_stepBisim` with `taint_stepBisimT`; the initial state is related to itself by the
taints at `⊥`. -/
theorem taint_TNI (la lb o : L) (val : State → Nat) (sched : Schedule Rule Method)
    (hT : ∀ t, ShadowReach [la, lb] t → NoLeakT o t) :
    TNI (multNPolicy la lb) o sched (ImplOf val) idleI :=
  TNI_of_stepBisim (fun i => taint_stepBisimT la lb o val hT i) ⟨botTaint, .init, lowEq_refl⟩

/-- `taint_TNI` for every observer.

Proof: `taint_TNI` observer by observer. -/
theorem taint_TNIN (la lb : L) (val : State → Nat) (sched : Schedule Rule Method)
    (hT : ∀ o t, ShadowReach [la, lb] t → NoLeakT o t) :
    TNIN (multNPolicy la lb) sched (ImplOf val) idleI :=
  fun o => taint_TNI la lb o val sched (hT o)

/-- `taint_TNIN` for the multiplier itself.

Proof: `taint_TNIN` for `ImplOf (·.prod)`, which is `ImplModule` (`implOf_prod`). -/
theorem mult_TNIN (la lb : L) (sched : Schedule Rule Method)
    (hT : ∀ o t, ShadowReach [la, lb] t → NoLeakT o t) :
    TNIN (multNPolicy la lb) sched ImplModule idleI := fun o =>
  TNI_transport implOf_prod HEq.rfl (taint_TNIN la lb (fun s => s.prod) sched hT o)

/-- `ConstImpl` with `a` at `⊥` is `TNI` for every observer, every level of `b` and every
schedule.

Proof: `taint_TNIN` with the timing half of `const_safe`. -/
theorem const_TNIN (lb : L) (sched : Schedule Rule Method) :
    TNIN (multNPolicy (⊥ : L) lb) sched ConstImpl idleI :=
  taint_TNIN ⊥ lb (fun _ => 0) sched (fun o t ht => (const_safe lb o t ht).2)

/-- When `o` sees `a`, the multiplier is `TNI` for `o` and every schedule, whatever the level of
`b`.

Proof: No reachable taint leaks in timing (`ctrl_le_a`, `noLeakT_of_ctrlLe`), so `taint_TNI`
applies to `ImplOf (·.prod)`, which is `ImplModule` (`implOf_prod`). -/
theorem mult_TNI (la lb o : L) (ha : la ≤ o) (sched : Schedule Rule Method) :
    TNI (multNPolicy la lb) o sched ImplModule idleI :=
  TNI_transport implOf_prod HEq.rfl
    (taint_TNI la lb o (fun s => s.prod) sched
      (fun _ ht => noLeakT_of_ctrlLe (ctrl_le_a ht) ha))

/-! #### `o` misses `a`: not `TNI` for the schedule `multSched` -/

/-- A schedule of the multiplier: the methods `put`, `getA`, `getV`, then the rules `mulStep` and
`mulStepFast`, each once per cycle. -/
def multSched : Schedule Rule Method :=
  [.meth .put, .meth .getA, .meth .getV, .rule .mulStep, .rule .mulStepFast]

/-- Through `↓T`, a cycle with one call is seen as one observation.

Proof: `↓T` sees every call (`observerT_of_trans_le`). -/
theorem filterMap_observerT_single {la lb o : L} (e : Label Method) :
    [e].filterMap ((multPolicy la lb).observerT o) ≠ [] := by
  rw [List.filterMap_cons, SecurityPolicy.observerT_of_trans_le (multPolicy_trans e)]
  simp

/-- The first cycle with `a = 0`: `put(0, 0)`, then `mulStepFast` finishes.

Proof: `put` is ready in the idle state, `mulStep` cannot fire (`a = 0`), `mulStepFast` fires. -/
theorem cyc_first_fast (val : State → Nat) :
    Cyc (ImplOf val) multSched idleI [⟨.put, Footprint.arg2 (0 : Word) (0 : Word) Unit_⟩]
      doneFast := by
  refine Cyc.meth ⟨0, 0, Unit_, rfl, rfl, rfl⟩ (Cyc.skipMeth (Cyc.skipMeth
    (Cyc.skipRule ?_ (Cyc.rule rfl (Cyc.nil _)))))
  intro s₁ h
  have h' : rule_mulStep (init_state 0 0) = (BTrue Unit_, s₁) := h
  unfold rule_mulStep at h'
  split at h'
  · rename_i hc
    exact hc.2.1 rfl
  · exact pair_ne h'

/-- The second cycle with `a = 0`: `getV`, and no rule can fire.

Proof: `getV` is ready in `doneFast`; neither rule can fire there (`step = width`). -/
theorem cyc_second_fast (val : State → Nat) :
    Cyc (ImplOf val) multSched doneFast [⟨.getV, Footprint.arg0 (val doneFast)⟩] doneFast := by
  refine Cyc.skipMeth (Cyc.skipMeth (Cyc.meth ⟨val doneFast, rfl, rfl, rfl⟩
    (Cyc.skipRule ?_ (Cyc.skipRule ?_ (Cyc.nil _)))))
  · intro s₁ h
    have h' : rule_mulStep doneFast = (BTrue Unit_, s₁) := h
    unfold rule_mulStep at h'
    split at h'
    · rename_i hc
      exact absurd hc.2.2 (by decide)
    · exact pair_ne h'
  · intro s₁ h
    have h' : rule_mulStepFast doneFast = (BTrue Unit_, s₁) := h
    unfold rule_mulStepFast at h'
    split at h'
    · rename_i hc
      exact absurd hc.2.2 (by decide)
    · exact pair_ne h'

/-- From a busy state whose computation is not finished, a cycle of `multSched` takes no method.

Arguments:
* `hc`: the cycle.
* `hb`: `busy`.
* `hs`: `step ≠ width`.

Proof: `put` needs `busy = false`, `getA` and `getV` need `step = width`, and the rules come after
the methods (`cyc_rules_nil`). -/
theorem cyc_running_nil {val : State → Nat} {s s' : (ImplOf val).State} {ℓ : List (Label Method)}
    (hc : Cyc (ImplOf val) multSched s ℓ s') (hb : s.busy = true) (hs : s.step ≠ width) :
    ℓ = [] := by
  have hrules : ∀ x ∈ ([.rule .mulStep, .rule .mulStepFast] : Schedule Rule Method),
      ∃ r, x = .rule r := by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  unfold multSched at hc
  cases hc with
  | meth hm _ =>
    rw [put_ready hm] at hb
    cases hb
  | skipMeth hc =>
    cases hc with
    | meth hm _ => exact absurd (getA_ready hm).2 hs
    | skipMeth hc =>
      cases hc with
      | meth hm _ => exact absurd (getV_ready hm).2 hs
      | skipMeth hc => exact cyc_rules_nil hc hrules

/-- After a cycle of `multSched` from the idle state that takes exactly a `put(1, b')`, the
multiplier is busy and its computation is not finished.

Arguments:
* `hc`: the rest of the cycle after `put(1, b')`.

Proof: `getA` and `getV` are not ready (`step = 0`); `mulStep` fires once (`step = 1`);
`mulStepFast` needs `a = 0`. -/
theorem cyc_after_put_one {val : State → Nat} {b' : Word} {s₀ s' : (ImplOf val).State}
    {ℓ : List (Label Method)}
    (hc : Cyc (ImplOf val) [.meth .getA, .meth .getV, .rule .mulStep, .rule .mulStepFast] s₀ ℓ s')
    (hs₀ : s₀ = init_state 1 b') : s'.busy = true ∧ s'.step ≠ width := by
  have hst0 : s₀.step = 0 := by rw [hs₀]; rfl
  have hb0 : s₀.busy = true := by rw [hs₀]; rfl
  have ha0 : s₀.a ≠ 0 := by
    rw [hs₀]
    show (1 : Word).toNat ≠ 0
    decide
  have h0 : s₀.step ≠ width := by
    rw [hst0]
    decide
  cases hc with
  | meth hm _ => exact absurd (getA_ready hm).2 h0
  | skipMeth hc =>
    cases hc with
    | meth hm _ => exact absurd (getV_ready hm).2 h0
    | skipMeth hc =>
      cases hc with
      | skipRule hr _ =>
        obtain ⟨s₁, h₁⟩ := mulStep_enabled (val := val) hb0 ha0 (by rw [hst0]; decide)
        exact absurd h₁ (hr s₁)
      | rule hr hc =>
        obtain ⟨hstep, hbusy, ha⟩ := mulStep_post hr
        cases hc with
        | rule hr' _ =>
          have := mulStepFast_a hr'
          rw [ha] at this
          exact absurd this ha0
        | skipRule _ hc =>
          cases hc
          refine ⟨hbusy.trans hb0, ?_⟩
          rw [hstep, hst0]
          decide

/-- If `o` does not see `a`, no `ImplOf val` is `TNI` (Definition 4) for `o` and the schedule
`multSched`, whatever value `getV` returns.

Proof: Suppose a strong bisimulation `R` for the index of `a = 1`.
1. The left runs the cycle `put(0, 0)`, `mulStepFast` (`cyc_first_fast`) and is finished. The right
   must answer with a kept cycle seen the same: one call, a `put` (from the idle state nothing else
   happens, `cyc_quiet`), which the index forces to be `put(1, b')`; then one `mulStep` and the
   computation is not finished (`cyc_after_put_one`).
2. The left runs the cycle `getV` (`cyc_second_fast`). The right must answer with a cycle with one
   call, but takes none (`cyc_running_nil`). -/
theorem implOf_not_TNI (la lb o : L) (ha : ¬ la ≤ o) (val : State → Nat) :
    ¬ TNI (multNPolicy la lb) o multSched (ImplOf val) idleI := by
  intro hT
  obtain ⟨R, hR, hinit⟩ := hT (canon _ _ 1 0)
  have hRI : R idleI idleI := hinit
  -- 1. the first cycle
  have hs₁ := LTS.observed_mk (ob := Observer.cycle ((multNPolicy la lb).view o).T)
    (Module.ca_vis_iff.mpr (cycleStep_iff_cyc.mpr (cyc_first_fast val)) :
      ((ImplOf val).ca multSched idleI).Step idleI (.vis _) doneFast)
  obtain ⟨b₁, hb₁, hR₁⟩ := (hR _ _ hRI _).1 _ hs₁
  obtain ⟨l₀, hl, hca, hk⟩ := LTS.observedKeep_inv hb₁
  have hbusy₁ : b₁.busy = true ∧ b₁.step ≠ width := by
    cases l₀ with
    | τ => exact absurd hca (Module.ca_tauFree _ _)
    | vis es =>
      have hc := cycleStep_iff_cyc.mp (Module.ca_vis_iff.mp hca)
      have hf : es.filterMap ((multPolicy la lb).observerT o) =
          [(⟨.put, Footprint.arg2 (0 : Word) (0 : Word) Unit_⟩ : Label Method)].filterMap
            ((multPolicy la lb).observerT o) := LTSLabel.vis.inj hl
      have hne : es ≠ [] := by
        rintro rfl
        exact filterMap_observerT_single _ hf.symm
      obtain ⟨s0, hs0, hc⟩ : ∃ s0 : (ImplOf val).State, s0 = idleI ∧
          Cyc (ImplOf val) multSched s0 es b₁ := ⟨_, rfl, hc⟩
      unfold multSched at hc
      cases hc with
      | skipMeth hc =>
        refine absurd (cyc_quiet hc ?_ (by rw [hs0]; rfl)) hne
        intro x hx
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> exact fun h => by cases h
      | @meth _ fp _ _ s₁ _ ℓ hm hc =>
        obtain ⟨a', b', v', hact, rfl, -⟩ := hm
        have hs₁' : s₁ = init_state a' b' := (congrArg (fun r => r.avAction_) hact).symm
        subst hs₁'
        have hkp : ((multNPolicy la lb).view o).keep (canon _ _ 1 0)
            (.vis ⟨.put, Footprint.arg2 a' b' v'⟩) := hk _ List.mem_cons_self
        rcases hkp with hlow | hidx
        · exact absurd hlow (not_isLow_put (.inl ha) a' b' v')
        · have hidx' : (multPolicy la lb).idx o (gIdx la lb o)
              ⟨.put, Footprint.arg2 a' b' v'⟩ = canon _ _ 1 0 := hidx
          rw [idx_put (.inl ha)] at hidx'
          have h1 : keep (decide (la ≤ o)) a' = keep (decide (la ≤ o)) 1 :=
            congrArg (fun c : MultIdx la lb o => c.val.1) hidx'
          have ha' : a' = 1 := by simpa [keep, ha] using h1
          subst ha'
          exact cyc_after_put_one hc rfl
  -- 2. the second cycle
  have hs₂ := LTS.observed_mk (ob := Observer.cycle ((multNPolicy la lb).view o).T)
    (Module.ca_vis_iff.mpr (cycleStep_iff_cyc.mpr (cyc_second_fast val)) :
      ((ImplOf val).ca multSched idleI).Step doneFast (.vis _) doneFast)
  obtain ⟨b₂, hb₂, -⟩ := (hR _ _ hR₁ _).1 _ hs₂
  obtain ⟨l₂, hl₂, hca₂, -⟩ := LTS.observedKeep_inv hb₂
  cases l₂ with
  | τ => exact absurd hca₂ (Module.ca_tauFree _ _)
  | vis es =>
    have hc := cycleStep_iff_cyc.mp (Module.ca_vis_iff.mp hca₂)
    have hnil := cyc_running_nil hc hbusy₁.1 hbusy₁.2
    subst hnil
    have hf : ([] : List (Label Method)).filterMap ((multPolicy la lb).observerT o) =
        [(⟨.getV, Footprint.arg0 (val doneFast)⟩ : Label Method)].filterMap
          ((multPolicy la lb).observerT o) := LTSLabel.vis.inj hl₂
    exact filterMap_observerT_single _ hf.symm

/-- If `o` does not see `a`, `ConstImpl` is not `TNI` for `o` and `multSched`, although `getV`
always returns `0`.

Proof: `implOf_not_TNI`. -/
theorem const_not_TNI (la lb o : L) (ha : ¬ la ≤ o) :
    ¬ TNI (multNPolicy la lb) o multSched ConstImpl idleI :=
  implOf_not_TNI la lb o ha (fun _ => 0)

/-- If some observer does not see `a`, `ConstImpl` is not `TNI` for every observer.

Proof: `const_not_TNI` for that observer. -/
theorem const_not_TNIN (la lb o : L) (ha : ¬ la ≤ o) :
    ¬ TNIN (multNPolicy la lb) multSched ConstImpl idleI :=
  fun h => const_not_TNI la lb o ha (h o)

/-- If `o` does not see `a`, the multiplier is not `TNI` for `o` and `multSched`.

Proof: `implOf_not_TNI` for `ImplOf (·.prod)`, which is `ImplModule` (`implOf_prod`). -/
theorem mult_not_TNI (la lb o : L) (ha : ¬ la ≤ o) :
    ¬ TNI (multNPolicy la lb) o multSched ImplModule idleI :=
  fun h => implOf_not_TNI la lb o ha (fun s => s.prod)
    (TNI_transport implOf_prod.symm HEq.rfl h)

/-! #### The classification -/

/-- Which properties the multiplier has for the observer at level `o`: the three functional ones
(on ORAAT) exactly when `o` sees both operands, `TNI` (Definition 4, schedule `multSched`) exactly
when `o` sees `a`.

Proof: Each direction is one of the theorems above: `mult_TFNI`, `mult_FNI`, `mult_FNIHat`,
`mult_not_TFNI`, `mult_not_FNI'`, `mult_not_FNIHat` (section 5.6), `mult_TNI`, `mult_not_TNI`. -/
theorem mult_classification (la lb o : L) :
    (TFNI (multNPolicy la lb) o ImplModule idleI ↔ la ≤ o ∧ lb ≤ o) ∧
    (FNI (multNPolicy la lb) o ImplModule idleI ↔ la ≤ o ∧ lb ≤ o) ∧
    (FNIHat (multNPolicy la lb) o ImplModule idleI ↔ la ≤ o ∧ lb ≤ o) ∧
    (TNI (multNPolicy la lb) o multSched ImplModule idleI ↔ la ≤ o) := by
  have hneg : ¬ (la ≤ o ∧ lb ≤ o) → ¬ la ≤ o ∨ ¬ lb ≤ o := fun h => by
    by_cases ha : la ≤ o
    · exact .inr (fun hb => h ⟨ha, hb⟩)
    · exact .inl ha
  refine ⟨⟨fun h => ?_, fun hab => mult_TFNI la lb o hab.1 hab.2⟩,
    ⟨fun h => ?_, fun hab => mult_FNI la lb o hab.1 hab.2⟩,
    ⟨fun h => ?_, fun hab => mult_FNIHat la lb o hab.1 hab.2⟩,
    ⟨fun h => ?_, fun ha => mult_TNI la lb o ha multSched⟩⟩
  · by_contra hc
    exact mult_not_TFNI la lb o (hneg hc) h
  · by_contra hc
    exact mult_not_FNI' la lb o (hneg hc) h
  · by_contra hc
    exact mult_not_FNIHat la lb o (hneg hc) h
  · by_contra hc
    exact mult_not_TNI la lb o hc h

/-- For every observer at once: `TFNIN`, `FNIN` and `FNIHatN` exactly when both operands are at
`⊥`, and `TNIN` for `multSched` exactly when `a` is at `⊥`.

Proof: `mult_classification` at every level, and at `o = ⊥` for the converse. -/
theorem mult_classificationN (la lb : L) :
    (TFNIN (multNPolicy la lb) ImplModule idleI ↔ la = ⊥ ∧ lb = ⊥) ∧
    (FNIN (multNPolicy la lb) ImplModule idleI ↔ la = ⊥ ∧ lb = ⊥) ∧
    (FNIHatN (multNPolicy la lb) ImplModule idleI ↔ la = ⊥ ∧ lb = ⊥) ∧
    (TNIN (multNPolicy la lb) multSched ImplModule idleI ↔ la = ⊥) := by
  have hc := fun o => mult_classification la lb o
  refine ⟨⟨fun h => ?_, fun hab o => ?_⟩, ⟨fun h => ?_, fun hab o => ?_⟩,
    ⟨fun h => ?_, fun hab o => ?_⟩, ⟨fun h => ?_, fun ha o => ?_⟩⟩
  · obtain ⟨ha, hb⟩ := (hc ⊥).1.mp (h ⊥)
    exact ⟨le_bot_iff.mp ha, le_bot_iff.mp hb⟩
  · exact (hc o).1.mpr ⟨(le_bot_iff.mpr hab.1).trans bot_le, (le_bot_iff.mpr hab.2).trans bot_le⟩
  · obtain ⟨ha, hb⟩ := (hc ⊥).2.1.mp (h ⊥)
    exact ⟨le_bot_iff.mp ha, le_bot_iff.mp hb⟩
  · exact (hc o).2.1.mpr ⟨(le_bot_iff.mpr hab.1).trans bot_le, (le_bot_iff.mpr hab.2).trans bot_le⟩
  · obtain ⟨ha, hb⟩ := (hc ⊥).2.2.1.mp (h ⊥)
    exact ⟨le_bot_iff.mp ha, le_bot_iff.mp hb⟩
  · exact (hc o).2.2.1.mpr ⟨(le_bot_iff.mpr hab.1).trans bot_le, (le_bot_iff.mpr hab.2).trans bot_le⟩
  · exact le_bot_iff.mp ((hc ⊥).2.2.2.mp (h ⊥))
  · exact (hc o).2.2.2.mpr ((le_bot_iff.mpr ha).trans bot_le)

end ReachingStar.Bluespec.Multiplier.Taint

end TimingCAOfMultiplier


/-! ### 5.7 Contracts for the multiplier -/

section ContractsOfMultiplier

/-
Steps 3 and 4 in the framework of hardware-software contracts.

The multiplier of Part 1 becomes an instance of the framework of file 10:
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

* n-level input policies: the operands of each `put` have levels `ℓa`, `ℓb`, and the observer at
  level `o` sees the operands whose level is `≤ o` (`lowInN`). The level is part of the policy, not of
  the observer. `lowB` and `lowA` are `lowInN` at a level that sees only `b`, or only `a`
  (`lowInN_iff_lowB`, `lowInN_iff_lowA`).

On top of Part 1, the contract framework (file 10) and runs
(file 10).
-/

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

/-- A step seen through an observer `f` (`ReachingStar.Security.Observer Ev Ev`, the type the µASM contracts
and the multiplier's projections use): the shared `HSContract.observeWith`.

Arguments:
* `f`: the observer.
* `step`: the step. -/
abbrev obs {St : Type} (f : ReachingStar.Security.Observer Ev Ev) (step : Cfg St → Option (List Ev × Cfg St)) :
    Cfg St → Option (List Ev × Cfg St) :=
  HSContract.observeWith f step

/-- An observed step.

Proof: `HSContract.observeWith_some`. -/
theorem obs_some {St : Type} {f : ReachingStar.Security.Observer Ev Ev}
    {step : Cfg St → Option (List Ev × Cfg St)} {c c' : Cfg St} {ls : List Ev}
    (h : step c = some (ls, c')) : obs f step c = some (ls.filterMap f, c') :=
  HSContract.observeWith_some h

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
def tView : ReachingStar.Security.Observer Ev Ev
  | .call c => some (.call c)
  | .tick => some .tick
  | _ => none

/-- `⟦·⟧_calls`: calls only. -/
def callsView : ReachingStar.Security.Observer Ev Ev
  | .call c => some (.call c)
  | _ => none

/-- `⟦·⟧_fun`: calls and returned values. -/
def funView : ReachingStar.Security.Observer Ev Ev
  | .call c => some (.call c)
  | .ret v => some (.ret v)
  | _ => none

/-- `⟦·⟧_zero`: calls and whether the first operand of each `put` is `0`. -/
def zeroView : ReachingStar.Security.Observer Ev Ev
  | .call c => some (.call c)
  | .zero z => some (.zero z)
  | _ => none

/-- `{|·|}_impl`: the timing of the implementation, from the idle state. -/
def implT : HSContract.TraceSem MProg MIn Ev := fun p i t =>
  HSContract.Run (obs tView iStep) ⟨p, i, ReachingStar.MultiplierImpl.idle_state⟩ t

/-- The contract that observes the specification through `f`, from its initial state. -/
def specC (f : ReachingStar.Security.Observer Ev Ev) : HSContract.TraceSem MProg MIn Ev := fun p i t =>
  HSContract.Run (obs f sStep) ⟨p, i, ReachingStar.MultiplierSpec.init_state⟩ t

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
  HSContract.runN (obs tView iStep) 30 ⟨p, i, ReachingStar.MultiplierImpl.idle_state⟩

/-- Both inputs have the same `⟦·⟧_fun` trace: the product is `0`.

Proof: By computation. -/
theorem fun_same :
    cFun prog₁ in₀ [.call .put, .call .getV, .ret 0] ∧
    cFun prog₁ in₁ [.call .put, .call .getV, .ret 0] :=
  ⟨HSContract.runN_sound (n := 10) (by decide), HSContract.runN_sound (n := 10) (by decide)⟩

/-- Both inputs have the same `⟦·⟧_calls` trace.

Proof: By computation. -/
theorem calls_same :
    cCalls prog₁ in₀ [.call .put, .call .getV] ∧ cCalls prog₁ in₁ [.call .put, .call .getV] :=
  ⟨HSContract.runN_sound (n := 10) (by decide), HSContract.runN_sound (n := 10) (by decide)⟩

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
  rw [e₁, e₂, hsat prog₁ in₀ in₁ t T₁ T₂ hc hc' (HSContract.runN_sound e₁) (HSContract.runN_sound e₂)]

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
  rw [e₁, e₂, hni in₀ in₁ T₁ T₂ rfl (HSContract.runN_sound e₁) (HSContract.runN_sound e₂)]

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
        HSContract.Run (obs zeroView sStep) ⟨p₁, i₁, σ₁⟩ t ∧
        HSContract.Run (obs zeroView sStep) ⟨p₂, i₂, σ₂⟩ t ∧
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
        obtain ⟨t₁, et₁, r₁'⟩ := HSContract.run_cons (step := obs zeroView sStep)
          (obs_some (f := zeroView) (sStep_put hs₁)) r₁
        obtain ⟨t₂, et₂, r₂'⟩ := HSContract.run_cons (step := obs zeroView sStep)
          (obs_some (f := zeroView) (sStep_put hs₂)) r₂
        obtain ⟨hz, htt⟩ := HSContract.append_split (et₁.symm.trans et₂) rfl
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
        obtain ⟨t₁, et₁, r₁'⟩ := HSContract.run_cons (step := obs zeroView sStep)
          (obs_some (f := zeroView) (sStep_getV hs₁)) r₁
        obtain ⟨t₂, et₂, r₂'⟩ := HSContract.run_cons (step := obs zeroView sStep)
          (obs_some (f := zeroView) (sStep_getV hs₂)) r₂
        obtain ⟨_, htt⟩ := HSContract.append_split (et₁.symm.trans et₂) rfl
        subst htt
        exact .inr ⟨[.call .getV], _, _, obs_some (iStep_getV hk), obs_some (iStep_getV hk₂),
          rfl, ht, _, _, _, r₁', r₂', hb₁, hb₂⟩
      | getA =>
        obtain ⟨t₁, et₁, r₁'⟩ := HSContract.run_cons (step := obs zeroView sStep)
          (obs_some (f := zeroView) (sStep_getA hs₁)) r₁
        obtain ⟨t₂, et₂, r₂'⟩ := HSContract.run_cons (step := obs zeroView sStep)
          (obs_some (f := zeroView) (sStep_getA hs₂)) r₂
        obtain ⟨_, htt⟩ := HSContract.append_split (et₁.symm.trans et₂) rfl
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
  exact HSContract.run_lockstep (step := obs tView iStep) TRel trel_step hr hh hh'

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
  exact HSContract.run_lockstep (step := obs zeroView sStep) SRel srel_step hr hc hc'

/-- Whenever the implementation's run ends, so does the specification's, from any state with the
same `busy`.

Proof: By induction on the implementation's run. A completed call is completed by the
specification; a cycle or a stuck step leaves the specification where it is. -/
theorem total_aux {c : Cfg IState} {T : List Ev} (r : HSContract.Run (obs tView iStep) c T) :
    ∀ σ : SState, σ.busy = c.st.busy →
      ∃ t, HSContract.Run (obs zeroView sStep) ⟨c.prog, c.ins, σ⟩ t := by
  induction r with
  | @halt c hn =>
    intro σ _
    obtain ⟨p, i, s⟩ := c
    cases p with
    | nil => exact ⟨[], HSContract.Run.halt rfl⟩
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
          exact ⟨_, HSContract.Run.next (obs_some (sStep_put hsr)) rt⟩
        | getV =>
          rw [obs_some (iStep_getV hk)] at hs
          cases hs
          obtain ⟨t, rt⟩ := ih (ReachingStar.MultiplierSpec.meth_getV σ).avAction_ hσ
          exact ⟨_, HSContract.Run.next (obs_some (sStep_getV hsr)) rt⟩
        | getA =>
          rw [obs_some (iStep_getA hk)] at hs
          cases hs
          obtain ⟨t, rt⟩ := ih (ReachingStar.MultiplierSpec.meth_getA σ).avAction_ rfl
          exact ⟨_, HSContract.Run.next (obs_some (sStep_getA hsr)) rt⟩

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

/-! ## n-level input policies -/

section NLevel

variable {L : Type} [Preorder L] [DecidableLE L]

/-- What `o` sees of a pair of operands with levels `la` and `lb`.

Arguments:
* `la`, `lb`: the levels of the operands.
* `o`: the level of the observer.
* `x`: the operands. -/
def seenIn (la lb o : L) (x : MWord × MWord) : Option MWord × Option MWord :=
  (if la ≤ o then some x.1 else none, if lb ≤ o then some x.2 else none)

/-- `i ≃_{la,lb,o} i'`: the observer at level `o` sees the same operands in both inputs.

Arguments:
* `la`, `lb`: the levels of the operands.
* `o`: the level of the observer.
* `i`, `i'`: the inputs. -/
def lowInN (la lb o : L) (i i' : MIn) : Prop :=
  i.map (seenIn la lb o) = i'.map (seenIn la lb o)

/-- At a level that sees `b` but not `a`, `lowInN` is `lowB`.

Proof: What is seen at level `o` is an injective image of the second operands. -/
theorem lowInN_iff_lowB {la lb o : L} (ha : ¬ la ≤ o) (hb : lb ≤ o) (i i' : MIn) :
    lowInN la lb o i i' ↔ lowB i i' := by
  have hs : seenIn la lb o = (fun y => ((none : Option MWord), some y)) ∘ Prod.snd := by
    funext x
    simp [seenIn, ha, hb]
  have hinj : Function.Injective (fun y : MWord => ((none : Option MWord), some y)) := by
    intro y y' h
    simpa using h
  unfold lowInN lowB
  rw [hs, ← List.map_map, ← List.map_map]
  exact (List.map_injective_iff.mpr hinj).eq_iff

/-- At a level that sees `a` but not `b`, `lowInN` is `lowA`.

Proof: What is seen at level `o` is an injective image of the first operands. -/
theorem lowInN_iff_lowA {la lb o : L} (ha : la ≤ o) (hb : ¬ lb ≤ o) (i i' : MIn) :
    lowInN la lb o i i' ↔ lowA i i' := by
  have hs : seenIn la lb o = (fun y => (some y, (none : Option MWord))) ∘ Prod.fst := by
    funext x
    simp [seenIn, ha, hb]
  have hinj : Function.Injective (fun y : MWord => (some y, (none : Option MWord))) := by
    intro y y' h
    simpa using h
  unfold lowInN lowA
  rw [hs, ← List.map_map, ← List.map_map]
  exact (List.map_injective_iff.mpr hinj).eq_iff

end NLevel

end ReachingStar.Bluespec.Multiplier.Contracts

end ContractsOfMultiplier

/-! ### 5.9 Executable taint runs

The taint tracking run on concrete calls. A configuration is a state with its taints; a rule fires
or not; a call runs if it is ready and returns its value with the level it reveals (the level of
the result joined with the level of the guard). `programP` runs `put(v1, v2)` from idle, the rules
to the end, `getV` and `getA`. The levels are the three-level chain `Fin 3`: with `a` at the top, the value of
`getV` is at the top (`not_untainted`), as `mult_not_NFI` predicts. -/

section ExecutableTaintRuns

open BluespecPrelude
open BluespecVerification
open ReachingStar.Security
open ReachingStar.MultiplierImpl

namespace ReachingStar.Bluespec.Multiplier.Taint

variable {L : Type} [Lattice L] [OrderBot L] [DecidableLE L]

/-- A configuration: an implementation state and its taints.

Arguments:
* `L`: the security levels. -/
abbrev Config (L : Type) : Type := ReachingStar.MultiplierImpl.State × Taint L

/-- One rule on a configuration: if the rule fires, the state and the taints change; otherwise
nothing changes.

Arguments:
* the rule and the configuration. -/
def runRule : Rule → Config L → Config L
  | .mulStep, c =>
      let (fired, s') := ReachingStar.MultiplierImpl.rule_mulStep c.1
      ite_bsv fired (s', taintRule .mulStep c.2) c
  | .mulStepFast, c =>
      let (fired, s') := ReachingStar.MultiplierImpl.rule_mulStepFast c.1
      ite_bsv fired (s', taintRule .mulStepFast c.2) c

/-- The guard of a method.

Arguments:
* the method. -/
def rdy : Method → ReachingStar.MultiplierImpl.State → t_bool
  | .put  => ReachingStar.MultiplierImpl.meth_RDY_put
  | .getA => ReachingStar.MultiplierImpl.meth_RDY_getA
  | .getV => ReachingStar.MultiplierImpl.meth_RDY_getV

/-- What a method computes: its value and the next state.

Arguments:
* the method, its arguments and the state. -/
def exec : Method → List Word → ReachingStar.MultiplierImpl.State →
    Nat × ReachingStar.MultiplierImpl.State
  | .put,  vs, s =>
      (0, (ReachingStar.MultiplierImpl.meth_put s (vs.getD 0 0) (vs.getD 1 0)).avAction_)
  | .getA, _,  s => (0, (ReachingStar.MultiplierImpl.meth_getA s).avAction_)
  | .getV, _,  s => ((ReachingStar.MultiplierImpl.meth_getV s).avValue_,
      (ReachingStar.MultiplierImpl.meth_getV s).avAction_)

/-- A call on a configuration: if the method is ready, its value with the level it reveals (the
result's level joined with the guard's), and the new configuration; otherwise `0` with the guard's
level, and nothing changes.

Arguments:
* `lv`: the levels of `put`'s arguments.
* `m`: the method.
* `vs`: its arguments.
* `c`: the configuration. -/
def runMethod (lv : List L) (m : Method) (vs : List Word) (c : Config L) :
    (Nat × L) × Config L :=
  let (v, s') := exec m vs c.1
  ite_bsv (rdy m c.1) ((v, resultLevel m c.2 ⊔ guardLevel m c.2), (s', taintMethod lv m c.2))
    ((0, guardLevel m c.2), c)

/-- The idle state, with every taint at `⊥`. -/
def initConfig : Config L := (ReachingStar.MultiplierImpl.idle_state, botTaint)

/-- The configurations reached from `initConfig` by rules and calls.

Arguments:
* `lv`: the levels of `put`'s arguments. -/
inductive Reachable (lv : List L) : Config L → Prop where
  | init : Reachable lv initConfig
  | rule (r : Rule) {c : Config L} : Reachable lv c → Reachable lv (runRule r c)
  | call (m : Method) (vs : List Word) {c : Config L} :
      Reachable lv c → Reachable lv (runMethod lv m vs c).2

/-- The levels of `put`'s two arguments, read from a list (`⊥` past its end).

Arguments:
* `lv`: the list. -/
def normLv (lv : List L) : List L := [argLevel lv 0, argLevel lv 1]

/-- Only the first two levels matter to the transformers.

Proof: By cases on the method; the transformers read `argLevel lv 0` and `argLevel lv 1`. -/
theorem taintMethod_norm (lv : List L) : taintMethod lv = taintMethod (normLv lv) := by
  funext m t
  cases m <;> first | rfl | simp [taintMethod, taint_put_eq, normLv, argLevel]

/-- Only the first two levels matter to the calls.

Proof: `taintMethod_norm`. -/
theorem runMethod_norm (lv : List L) : runMethod lv = runMethod (normLv lv) := by
  funext m vs c
  unfold runMethod
  rw [taintMethod_norm lv]

/-- Only the first two levels matter to reachability.

Proof: By induction, with `runMethod_norm` in both directions. -/
theorem reach_norm {lv : List L} {c : Config L} : Reachable lv c ↔ Reachable (normLv lv) c := by
  constructor
  · intro h
    induction h with
    | init => exact .init
    | rule r _ ih => exact .rule r ih
    | call m vs _ ih =>
      rw [runMethod_norm lv]
      exact .call m vs ih
  · intro h
    induction h with
    | init => exact .init
    | rule r _ ih => exact .rule r ih
    | call m vs _ ih =>
      rw [← runMethod_norm lv]
      exact .call m vs ih

/-- `put(3, 4)` then one `mulStep`: the configuration where `a`'s level reaches `prod`.

Arguments:
* `lv`: the levels of `put`'s arguments. -/
def bad (lv : List L) : Config L := runRule .mulStep (runMethod lv .put [3, 4] initConfig).2

/-- `bad lv` is reachable.

Proof: A call of `put`, then a rule. -/
theorem reach_bad (lv : List L) : Reachable lv (bad lv) :=
  .rule .mulStep (.call .put [3, 4] .init)

/-- One round of the rules: `mulStepFast`, then `mulStep`.

Arguments:
* `c`: the configuration. -/
def callEnabled (c : Config L) : Config L := runRule .mulStep (runRule .mulStepFast c)

/-- `n` rounds of the rules.

Arguments:
* the number of rounds and the configuration. -/
def settleN : Nat → Config L → Config L
  | 0, c => c
  | n + 1, c => settleN n (callEnabled c)

/-- Enough rounds of the rules to finish a multiplication: `width + 1`.

Arguments:
* `c`: the configuration. -/
def settle (c : Config L) : Config L := settleN (ReachingStar.MultiplierImpl.width + 1) c

/-- The session: `put(v1, v2)` from idle, the rules to the end, then `getV` (its value and the level
it reveals) and `getA`.

Arguments:
* `lv`: the levels of `put`'s arguments.
* `v1`, `v2`: the operands. -/
def programP (lv : List L) (v1 v2 : Word) : (Nat × L) × Config L :=
  let c := settle (runMethod lv .put [v1, v2] initConfig).2
  ((runMethod lv .getV [] c).1, (runMethod lv .getA [] c).2)

/-- The taint says the observer `o` may see the value of `getV`, whatever the operands.

Arguments:
* `lv`: the levels of `put`'s arguments.
* `o`: the level of the observer. -/
def untainted (lv : List L) (o : L) : Prop := ∀ v1 v2 : Word, (programP lv v1 v2).1.2 ≤ o

/-- NFI implies untainted when `o` does not see `a`: vacuously, since the multiplier is not NFI.

Arguments:
* `ha`: `o` does not see `a`.

Proof: `mult_not_NFI`. -/
theorem NFI_implies_untainted (la lb o : L) (ha : ¬ la ≤ o) :
    NFI (multNPolicy la lb) o ImplModule idleI → untainted [la, lb] o :=
  fun h => absurd h (mult_not_NFI la lb o ha)

/-- `put(3, 4)` with `a` at the top (`Fin 3`): `getV` returns `12`, at the top level.

Proof: By evaluation. -/
theorem programP_3_4 : (programP [(⊤ : Fin 3), ⊥] 3 4).1 = (12, ⊤) := by
  native_decide

/-- `put(3, 0)` with `a` at the top (`Fin 3`): `getV` returns `0`, at the top level.

Proof: By evaluation. -/
theorem programP_3_0 : (programP [(⊤ : Fin 3), ⊥] 3 0).1 = (0, ⊤) := by
  native_decide

/-- `put(0, 3)` with `a` at the top (`Fin 3`): `getV` returns `0`, at the top level (`mulStepFast`).

Proof: By evaluation. -/
theorem programP_0_3 : (programP [(⊤ : Fin 3), ⊥] 0 3).1 = (0, ⊤) := by
  native_decide

/-- With `a` at the top (`Fin 3`), `prod` is at the top in `bad`.

Proof: By evaluation. -/
theorem bad_secret_a : (bad [(⊤ : Fin 3), ⊥]).2.prod_F = ⊤ := by
  native_decide

/-- With both operands at the bottom, `prod` is at the bottom in `bad`.

Proof: By evaluation. -/
theorem bad_public : (bad [(⊥ : Fin 3), ⊥]).2.prod_F = ⊥ := by
  native_decide

/-- The level of `getV` after `put(3, 4)` with `a` at the top (`Fin 3`) is at the top.

Proof: `programP_3_4`. -/
theorem programP_secret_a : (programP [(⊤ : Fin 3), ⊥] 3 4).1.2 = ⊤ :=
  congrArg Prod.snd programP_3_4

/-- With `a` at the top (`Fin 3`), the multiplier is tainted.

Proof: `put(3, 4)` gives a `getV` at the top (`programP_secret_a`). -/
theorem not_untainted : ¬ untainted [(⊤ : Fin 3), ⊥] ⊥ := fun h => by
  have h34 := h 3 4
  rw [programP_secret_a] at h34
  exact absurd h34 (by decide)

/-- Untainted implies NFI, with `a` at the top (`Fin 3`): vacuously, since the multiplier is tainted.

Proof: `not_untainted`. -/
theorem untainted_implies_NFI :
    untainted [(⊤ : Fin 3), ⊥] ⊥ → NFI (multNPolicy (⊤ : Fin 3) ⊥) ⊥ ImplModule idleI :=
  fun h => absurd h not_untainted

/-- Not FNI implies tainted, with `a` at the top (`Fin 3`) (the contrapositive of "untainted implies FNI").

Proof: The multiplier is tainted (`not_untainted`). -/
theorem not_FNI_implies_tainted :
    ¬ FNI (multNPolicy (⊤ : Fin 3) ⊥) ⊥ ImplModule idleI →
      ¬ untainted [(⊤ : Fin 3), ⊥] ⊥ :=
  fun _ => not_untainted

end ReachingStar.Bluespec.Multiplier.Taint

end ExecutableTaintRuns

/-! ### 5.10 The taint logic of file 7 for the multiplier

The multiplier's taints are an instance of the generic taint logic of file 7: the registers `Reg`,
the level `taintLevel` of each, the transformers `taintRule` and `taintMethod`, and the sinks
`guardLevel` (when a call is possible) and `multResult` (what it returns). The generic notions are
the multiplier's: `Reach` is `ShadowReach`, `Untainted` is "no reachable taint leaks", and soundness
is `taint_unwinds`. A stronger policy (higher operand levels) respects a weaker one. -/

section TaintLogicOfMultiplier

open BluespecPrelude
open BluespecVerification
open ReachingStar.Security
open ReachingStar.MultiplierImpl

namespace ReachingStar.Bluespec.Multiplier.Taint

variable {L : Type} [Lattice L] [OrderBot L] [DecidableLE L]

/-! #### The multiplier as a taint logic -/

/-- The level of what a call returns: `getV` returns a value of level `vl`; `put` and `getA`
return nothing.

Arguments:
* `vl`: the level of the value `getV` returns.
* the method and the taints. -/
def multResult (vl : Taint L → L) : Method → Taint L → L
  | .put,  _ => ⊥
  | .getA, _ => ⊥
  | .getV, t => vl t

/-- The multiplier's taint tracking as a taint logic of file 7, for `ImplOf val`.

Arguments:
* `val`: what `getV` returns.
* `vl`: the level of the value `getV` returns.
* `lv`: the levels of the arguments of `put` (the sources). -/
def multTaint (val : State → Nat) (vl : Taint L → L) (lv : List L) :
    TaintLogic L (Taint L) Reg Reg.Ty (ImplOf val) where
  regs := regsOf
  level := taintLevel
  init := botTaint
  rule := taintRule
  meth := taintMethod lv
  guard := guardLevel
  result := multResult vl

/-- The taints the logic reaches are the multiplier's reachable taints.

Proof: By induction on each, constructor for constructor. -/
theorem multTaint_reach_iff {val : State → Nat} {vl : Taint L → L} {lv : List L} {t : Taint L} :
    (multTaint val vl lv).Reach t ↔ ShadowReach lv t := by
  constructor
  · intro h
    induction h with
    | init => exact ShadowReach.init
    | rule r _ ih => exact ShadowReach.rule r ih
    | meth n _ ih => exact ShadowReach.meth n ih
  · intro h
    induction h with
    | init => exact TaintLogic.Reach.init
    | rule r _ ih => exact TaintLogic.Reach.rule r ih
    | meth n _ ih => exact TaintLogic.Reach.meth n ih

/-- The logic is untainted for `o` (every call is seen, at `⊥`) exactly when no reachable taint
leaks to `o`.

Proof: The guard sinks are `NoLeakT`; the result sink of `getV` is `NoLeakF`, the others are `⊥`
(`noLeak_iff`, `multTaint_reach_iff`). -/
theorem multTaint_untainted_iff {val : State → Nat} {vl : Taint L → L} {lv : List L} {o : L} :
    (multTaint val vl lv).Untainted (fun _ => ⊥) o ↔ ∀ t, ShadowReach lv t → NoLeak o vl t := by
  constructor
  · intro h t ht
    have hc := h t (multTaint_reach_iff.mpr ht)
    exact (noLeak_iff o vl t).mpr
      ⟨(hc .getV bot_le).2, (fun n => (hc n bot_le).1 : ∀ n, guardLevel n t ≤ o)⟩
  · intro h t ht n _
    have hn := (noLeak_iff o vl t).mp (h t (multTaint_reach_iff.mp ht))
    refine ⟨hn.2 n, ?_⟩
    cases n with
    | put => exact bot_le
    | getA => exact bot_le
    | getV => exact hn.1

/-- The relation of the logic is the multiplier's: low equivalence under a reachable taint.

Proof: `multTaint_reach_iff`, state by state. -/
theorem multTaint_rel_eq {val : State → Nat} {vl : Taint L → L} {lv : List L} {o : L} :
    (multTaint val vl lv).Rel o = TaintLowEquiv (ShadowReach lv) regsOf taintLevel o := by
  funext s s'
  apply propext
  constructor
  · rintro ⟨t, ht, hl⟩
    exact ⟨t, multTaint_reach_iff.mp ht, hl⟩
  · rintro ⟨t, ht, hl⟩
    exact ⟨t, multTaint_reach_iff.mpr ht, hl⟩

/-- The multiplier's logic is sound for `↓F` and the filters of the view at `o`: untainted, low
equivalence under reachable taints unwinds at every index.

Arguments:
* `hval`: `vl` is a sound level for `val`.

Proof: `multTaint_untainted_iff` turns untainted into "no reachable taint leaks"; then
`taint_unwinds`, with `multTaint_rel_eq`. -/
theorem multTaint_sound (la lb o : L) (val : State → Nat) (vl : Taint L → L)
    (hval : ValSound val vl) :
    (multTaint val vl [la, lb]).Sound (fun _ => ⊥) ((multNPolicy la lb).view o).F
      ((multNPolicy la lb).view o).keep o ((ImplOf val).oraat idleI) := by
  intro hU i
  rw [multTaint_rel_eq]
  exact taint_unwinds la lb o val vl hval (multTaint_untainted_iff.mp hU) i

/-- `taint_TFNI` by the generic chain of file 7: untainted → low equivalence preserved → FNTI.

Proof: `TaintLogic.TFNI_of_untainted` with `multTaint_sound` and `multTaint_untainted_iff`. -/
theorem taint_TFNI_of_logic (la lb o : L) (val : State → Nat) (vl : Taint L → L)
    (hval : ValSound val vl) (hsafe : ∀ t, ShadowReach [la, lb] t → NoLeak o vl t) :
    TFNI (multNPolicy la lb) o (ImplOf val) idleI :=
  TaintLogic.TFNI_of_untainted (V := (multNPolicy la lb).view o)
    (multTaint_sound la lb o val vl hval) (multTaint_untainted_iff.mpr hsafe)

/-- FI by the generic chain of file 7.

Proof: `TaintLogic.FNIHat_of_untainted`. -/
theorem taint_FNIHat_of_logic (la lb o : L) (val : State → Nat) (vl : Taint L → L)
    (hval : ValSound val vl) (hsafe : ∀ t, ShadowReach [la, lb] t → NoLeak o vl t) :
    FNIHat (multNPolicy la lb) o (ImplOf val) idleI :=
  TaintLogic.FNIHat_of_untainted (V := (multNPolicy la lb).view o)
    (multTaint_sound la lb o val vl hval) (multTaint_untainted_iff.mpr hsafe)

/-! #### A stronger policy respects a weaker one -/

/-- The taints are ordered register by register, each by its functional and its timing level
(`TaintPair.le_iff`). -/
instance instPreorderTaint : Preorder (Taint L) := Preorder.lift Taint.toFun

/-- `t ≤ t'`: every level of `t` is below the same level of `t'`.

Proof: Register by register. -/
theorem Taint.le_iff {t t' : Taint L} :
    t ≤ t' ↔ (t.a_F ≤ t'.a_F ∧ t.a_T ≤ t'.a_T) ∧ (t.b_F ≤ t'.b_F ∧ t.b_T ≤ t'.b_T) ∧
      (t.prod_F ≤ t'.prod_F ∧ t.prod_T ≤ t'.prod_T) ∧
      (t.carry_F ≤ t'.carry_F ∧ t.carry_T ≤ t'.carry_T) ∧
      (t.step_F ≤ t'.step_F ∧ t.step_T ≤ t'.step_T) ∧
      (t.busy_F ≤ t'.busy_F ∧ t.busy_T ≤ t'.busy_T) := by
  constructor
  · intro h
    exact ⟨h .a, h .b, h .prod, h .carry, h .step, h .busy⟩
  · rintro ⟨ha, hb, hp, hc, hs, hu⟩ x
    cases x <;> assumption

/-- The transformer of a rule is monotone.

Arguments:
* `r`: the rule.
* `h`: `t ≤ t'`.

Proof: Every new level is a join of old levels (`sup_le_sup`). -/
theorem taintRule_mono (r : Rule) {t t' : Taint L} (h : t ≤ t') :
    taintRule r t ≤ taintRule r t' := by
  obtain ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ := Taint.le_iff.mp h
  refine Taint.le_iff.mpr ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    cases r <;> simp only [taintRule, taint_mulStep_eq, taint_mulStepFast_eq, ctrlF, ctrlT] <;>
    (repeat' apply sup_le_sup) <;> assumption

/-- The transformer of a method is monotone in the taints and in the levels of the arguments of
`put`.

Arguments:
* `n`: the method.
* `ha`, `hb`: the levels of the arguments are below.
* `h`: `t ≤ t'`.

Proof: Every new level is a join of old levels and argument levels (`sup_le_sup`). -/
theorem taintMethod_mono (n : Method) {a b a' b' : L} (ha : a ≤ a') (hb : b ≤ b')
    {t t' : Taint L} (h : t ≤ t') : taintMethod [a, b] n t ≤ taintMethod [a', b'] n t' := by
  have h0 : argLevel [a, b] 0 ≤ argLevel [a', b'] 0 := ha
  have h1 : argLevel [a, b] 1 ≤ argLevel [a', b'] 1 := hb
  obtain ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ := Taint.le_iff.mp h
  refine Taint.le_iff.mpr ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    cases n <;> simp only [taintMethod, taint_put_eq, taint_getA_eq, taint_getV_eq] <;>
    (repeat' apply sup_le_sup) <;> assumption

/-- The guard levels are monotone.

Arguments:
* `n`: the method.
* `h`: `t ≤ t'`.

Proof: Each guard level is a join of levels (`sup_le_sup`). -/
theorem guardLevel_mono (n : Method) {t t' : Taint L} (h : t ≤ t') :
    guardLevel n t ≤ guardLevel n t' := by
  obtain ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ := Taint.le_iff.mp h
  cases n <;> simp only [guardLevel] <;> (repeat' apply sup_le_sup) <;> assumption

/-- The result levels are monotone when `vl` is.

Arguments:
* `hvl`: `vl` is monotone.
* `n`: the method.
* `h`: `t ≤ t'`.

Proof: `⊥ ≤ ⊥` for `put` and `getA`; `hvl` for `getV`. -/
theorem multResult_mono {vl : Taint L → L} (hvl : Monotone vl) (n : Method) {t t' : Taint L}
    (h : t ≤ t') : multResult vl n t ≤ multResult vl n t' := by
  cases n with
  | put => exact le_rfl
  | getA => exact le_rfl
  | getV => exact hvl h

/-- The policy of file 7 for the operands at `ℓa` and `ℓb`: `put`'s arguments are the sources, every
call is seen by everyone.

Arguments:
* `la`, `lb`: the levels of the operands. -/
def multTaintPolicy (la lb : L) : TaintPolicy L Method :=
  ⟨fun _ k => argLevel [la, lb] k, fun _ => ⊥⟩

/-- Higher operand levels give a stronger policy.

Arguments:
* `ha`, `hb`: `ℓa ≤ ℓa'`, `ℓb ≤ ℓb'`.

Proof: Position by position: `0` and `1` are the operands, the others are `⊥`; every call is at
`⊥`. -/
theorem multTaintPolicy_stronger {la lb la' lb' : L} (ha : la ≤ la') (hb : lb ≤ lb') :
    (multTaintPolicy la' lb').Stronger (multTaintPolicy la lb) :=
  ⟨fun _ k => match k with
    | 0 => ha
    | 1 => hb
    | _ + 2 => le_rfl,
   fun _ => le_rfl⟩

/-- The multiplier's taint logic for each policy of file 7: the sources of `put` are its
arguments `0` and `1`.

Arguments:
* `val`: what `getV` returns.
* `vl`: the level of the value `getV` returns.
* `π`: the policy. -/
def multFamily (val : State → Nat) (vl : Taint L → L) (π : TaintPolicy L Method) :
    TaintLogic L (Taint L) Reg Reg.Ty (ImplOf val) :=
  multTaint val vl [π.src .put 0, π.src .put 1]

/-- The multiplier's family of taint logics is monotone (file 7's `MonoFamily`) when `vl` is.

Arguments:
* `val`: what `getV` returns.
* `hvl`: `vl` is monotone.

Proof: `taintRule_mono`, `taintMethod_mono`, `guardLevel_mono`, `multResult_mono`; the initial taint
is `⊥` for every policy. -/
theorem multFamily_mono (val : State → Nat) {vl : Taint L → L} (hvl : Monotone vl) :
    TaintLogic.MonoFamily (multFamily val vl) :=
  ⟨fun _ _ _ => le_rfl,
   fun _ _ r _ _ _ h => taintRule_mono r h,
   fun _ _ n _ _ hπ h => taintMethod_mono n (hπ.1 .put 0) (hπ.1 .put 1) h,
   fun _ _ n _ _ _ h => guardLevel_mono n h,
   fun _ _ n _ _ _ h => multResult_mono hvl n h⟩

/-- A stronger policy respects a weaker one: if no reachable taint leaks with the operands at
`ℓa' ≥ ℓa` and `ℓb' ≥ ℓb`, `ImplOf val` is FNTI with the operands at `ℓa` and `ℓb`.

Arguments:
* `ha`, `hb`: the operand levels are below.
* `hval`: `vl` is a sound level for `val`.
* `hvl`: `vl` is monotone.
* `hsafe`: no taint reachable at `ℓa'`, `ℓb'` leaks to `o`.

Proof: `TaintLogic.untainted_of_stronger` (`multFamily_mono`, `multTaintPolicy_stronger`) moves
untainted from `ℓa', ℓb'` to `ℓa, ℓb` (`multTaint_untainted_iff`); then `taint_TFNI`. -/
theorem taint_TFNI_of_stronger (la lb la' lb' o : L) (ha : la ≤ la') (hb : lb ≤ lb')
    (val : State → Nat) (vl : Taint L → L) (hval : ValSound val vl) (hvl : Monotone vl)
    (hsafe : ∀ t, ShadowReach [la', lb'] t → NoLeak o vl t) :
    TFNI (multNPolicy la lb) o (ImplOf val) idleI := by
  have hU' : (multFamily val vl (multTaintPolicy la' lb')).Untainted
      (multTaintPolicy la' lb').vis o :=
    multTaint_untainted_iff.mpr hsafe
  have hU : (multFamily val vl (multTaintPolicy la lb)).Untainted
      (multTaintPolicy la lb).vis o :=
    TaintLogic.untainted_of_stronger (multFamily_mono val hvl) (multTaintPolicy_stronger ha hb) hU'
  exact taint_TFNI la lb o val vl hval (multTaint_untainted_iff.mp hU)

end ReachingStar.Bluespec.Multiplier.Taint

end TaintLogicOfMultiplier
