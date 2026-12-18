/-
Non-interference for Bluespec modules, defined with the security policies of `SecurityPolicy.lean`.

A policy `P` classifies every label: high (`P e = none`), or low with a level per argument and for
the return value. An `IndexedPolicy` adds `g`, which encodes the high inputs of a label as an index
(`idx_P`; labels without high input get the default index `0`).

The idea: fix the high inputs to one combination `i`, keep only the transitions that agree with it
(`m|i`), and look at the result through the policy (`↓F_P` or `↓T_P`). The module is
non-interferent if the views for any two combinations `i`, `j` are equivalent: a low observer
cannot tell which high inputs were used.

* `FNI`: functional. The view `↓F_P` shows low arguments and low return values; internal steps
  are invisible (weak `equivalence`, the same notion as in the multiplier proofs).
* `TFNI`: functional and timing-sensitive. The same view, compared in lock-step, so the number of
  internal steps is observable too.
* `TNI`: timing only. The view `↓T_P` hides return values; compared in lock-step.
* `FNIMulti`: a multi-level policy is FNI if it is FNI for every observer level.

Adjust the imports to your project: this needs the Bluespec `Module` (`init`, `rules`, `getARule`,
`getMethod`), `simulation` and `equivalence`, and `SecurityPolicy.lean`.
-/
import Star.Bluespec.Basic
import Star.Bluespec.Lib.BluespecVerification
import NFI
import Mathlib.Logic.Relation

namespace ReachingStar.Security

open ReachingStar.Bluespec
open BluespecVerification

variable {R R' M I : Type}

/-! ## Restricting to one combination of high inputs -/

/-- `P.keeps i e`: the label `e` has no high input (index `0`), or its high inputs are the
combination `i`.

Arguments:
* `P`: the policy, with its encoding of high inputs.
* `i`: the combination of high inputs.
* `e`: the label. -/
noncomputable def IndexedPolicy.keeps [Zero I] (P : IndexedPolicy I M) (i : I)
    (e : Label M) : Prop :=
  P.toTwoLevelPolicy.idx P.g e = 0 ∨ P.toTwoLevelPolicy.idx P.g e = i

/-- A label without high input is kept for every combination.

Arguments:
* `P`: the policy.
* `i`: the combination.
* `h`: `e` has no high input.

Proof: Its index is the default `0`. -/
theorem IndexedPolicy.keeps_of_not_hasHighInput [Zero I] (P : IndexedPolicy I M) (i : I)
    {e : Label M} (h : ¬ P.toTwoLevelPolicy.HasHighInput e) : P.keeps i e :=
  Or.inl (P.toTwoLevelPolicy.idx_of_not_hasHighInput P.g h)

/-- A fully low label (`low_P`) has no high input.

Arguments:
* `h`: `e` is low, with all arguments and its return value low.

Proof: Every argument has the level `low`. -/
theorem TwoLevelPolicy.not_hasHighInput_of_isLow {P : TwoLevelPolicy M} {e : Label M}
    (h : P.IsLow e) : ¬ P.HasHighInput e := by
  obtain ⟨lv, hP, hargs, -⟩ := h
  rintro ⟨a, ha⟩
  simp [TwoLevelPolicy.argLevel, hP, hargs] at ha

/-- Fully low labels are kept for every combination: restricting never removes low behaviour.

Arguments:
* `P`: the policy.
* `i`: the combination.
* `h`: `e` is low.

Proof: `not_hasHighInput_of_isLow`, then `keeps_of_not_hasHighInput`. -/
theorem IndexedPolicy.keeps_of_isLow [Zero I] (P : IndexedPolicy I M) (i : I) {e : Label M}
    (h : P.toTwoLevelPolicy.IsLow e) : P.keeps i e :=
  P.keeps_of_not_hasHighInput i (TwoLevelPolicy.not_hasHighInput_of_isLow h)

/-! ## Views of a module -/

/-- `↓F_P(m|i)`: the module `m` with its high inputs fixed to `i`, seen through `↓F_P`.
* A kept method call whose label is low shows as a method call with the masked label: low
  arguments and, if low, the return value.
* A kept method call whose label is high becomes an internal step (rule `none`).
* Rules stay internal steps (rule `some r`).
* Method calls with other high inputs are removed.

Arguments:
* `m`: the module.
* `P`: the policy, with its encoding of high inputs.
* `i`: the combination of high inputs. -/
noncomputable def _root_.ReachingStar.Bluespec.Module.viewF [Zero I]
    (m : Bluespec.Module R M) (P : IndexedPolicy I M) (i : I) :
    Bluespec.Module (Option R) M where
  State := m.State
  methods name fp s s' :=
    ∃ e, m.getMethod s e s' ∧ P.keeps i e ∧
      P.toTwoLevelPolicy.projectF (.vis e) = .vis ⟨name, fp⟩
  rules
    | some r => m.rules r
    | none => fun s s' =>
      ∃ e, m.getMethod s e s' ∧ P.keeps i e ∧ P.toTwoLevelPolicy.projectF (.vis e) = .τ
  init := m.init

/-- `↓T_P(m|i)`: as `viewF`, but through `↓T_P`, which also hides return values: the view shows
which methods are called, when, and with which low arguments.

Arguments:
* `m`: the module.
* `P`: the policy, with its encoding of high inputs.
* `i`: the combination of high inputs. -/
noncomputable def _root_.ReachingStar.Bluespec.Module.viewT [Zero I]
    (m : Bluespec.Module R M) (P : IndexedPolicy I M) (i : I) :
    Bluespec.Module (Option R) M where
  State := m.State
  methods name fp s s' :=
    ∃ e, m.getMethod s e s' ∧ P.keeps i e ∧
      P.toTwoLevelPolicy.projectT (.vis e) = .vis ⟨name, fp⟩
  rules
    | some r => m.rules r
    | none => fun s s' =>
      ∃ e, m.getMethod s e s' ∧ P.keeps i e ∧ P.toTwoLevelPolicy.projectT (.vis e) = .τ
  init := m.init

/-! ## Lock-step equivalence (timing-sensitive) -/

/-- Lock-step simulation: as `simulation`, but every rule step is matched by exactly one rule step,
and every method call by the same call with no rule step around it.

Arguments:
* `A`: the simulated module.
* `B`: the simulating module. -/
def lockSim (A : Bluespec.Module R M) (B : Bluespec.Module R' M) : Prop :=
  ∃ φ : A.State → B.State → Prop,
    (∀ i, A.init i → ∃ s, B.init s ∧ φ i s) ∧
    (∀ i i' s, A.getARule i i' → φ i s → ∃ s', B.getARule s s' ∧ φ i' s') ∧
    (∀ i e i' s, A.getMethod i e i' → φ i s → ∃ s', B.getMethod s e s' ∧ φ i' s')

/-- Lock-step equivalence: lock-step simulation both ways.

Arguments:
* `A`, `B`: the two modules. -/
def lockEquivalence (A : Bluespec.Module R M) (B : Bluespec.Module R' M) : Prop :=
  lockSim A B ∧ lockSim B A

/-- A lock-step simulation is a simulation.

Proof: One rule step is a sequence of rule steps; a method call is followed by no rule step. -/
theorem simulation_of_lockSim {A : Bluespec.Module R M} {B : Bluespec.Module R' M}
    (h : lockSim A B) : simulation A B := by
  obtain ⟨φ, hinit, hrule, hmeth⟩ := h
  unfold simulation
  refine ⟨φ, hinit, ?_, ?_⟩
  · intro i i' s hr hφ
    obtain ⟨s', hs, hφ'⟩ := hrule i i' s hr hφ
    exact ⟨s', .single hs, hφ'⟩
  · intro i e i' s hm hφ
    obtain ⟨s', hs, hφ'⟩ := hmeth i e i' s hm hφ
    exact ⟨s', s', hs, .refl, hφ'⟩

/-! ## Non-interference -/

/-- Functional non-interference: for any two combinations of high inputs, the views `↓F_P(m|i)`
and `↓F_P(m|j)` are equivalent. A low observer sees the same low arguments and low return values,
whatever the high inputs; internal steps are not observed.

Arguments:
* `m`: the module.
* `P`: the policy, with its encoding of high inputs. -/
noncomputable def FNI [Zero I] (m : Bluespec.Module R M) (P : IndexedPolicy I M) : Prop :=
  ∀ i j : I, equivalence (m.viewF P i) (m.viewF P j)

/-- Timing-sensitive functional non-interference: as `FNI`, compared in lock-step, so the number
of internal steps between method calls is observed too.

Arguments:
* `m`: the module.
* `P`: the policy, with its encoding of high inputs. -/
noncomputable def TFNI [Zero I] (m : Bluespec.Module R M) (P : IndexedPolicy I M) : Prop :=
  ∀ i j : I, lockEquivalence (m.viewF P i) (m.viewF P j)

/-- Timing non-interference: the views `↓T_P(m|i)` and `↓T_P(m|j)` are lock-step equivalent. The
observer sees when methods can be called and with which low arguments, but no return value.

Arguments:
* `m`: the module.
* `P`: the policy, with its encoding of high inputs. -/
noncomputable def TNI [Zero I] (m : Bluespec.Module R M) (P : IndexedPolicy I M) : Prop :=
  ∀ i j : I, lockEquivalence (m.viewT P i) (m.viewT P j)

/-- Timing-sensitive FNI implies FNI.

Proof: `simulation_of_lockSim` in both directions. -/
theorem TFNI.toFNI [Zero I] {m : Bluespec.Module R M} {P : IndexedPolicy I M}
    (h : TFNI m P) : FNI m P := fun i j => by
  obtain ⟨h₁, h₂⟩ := h i j
  exact ⟨simulation_of_lockSim h₁, simulation_of_lockSim h₂⟩

/-! ## Multi-level policies -/

/-- FNI for a multi-level policy: FNI for the two-level view of every observer level `obs`
(levels `≤ obs` are low for that observer).

Arguments:
* `m`: the module.
* `P`: the multi-level policy.
* `g`: the encoding of high inputs, shared by all observers. -/
noncomputable def FNIMulti {L : Type} [Fintype L] [Preorder L] [DecidableLE L] [Zero I]
    (m : Bluespec.Module R M) (P : SecurityPolicy L M) (g : Label M → I) : Prop :=
  ∀ obs : L, FNI m ⟨P obs, g⟩

/-! ## Using it for the multiplier

* Policy: `multPolicy` (in `Multiplier.lean`), with `put`'s first argument high.
* Encoding: `g` maps a label to the value of its high argument, e.g. `I := Nat` with `g e` the
  value of `a` in `put`; labels without a high input get `0` from `idx` anyway.
* Then `↓F_P(ImplModule|i)` only accepts `put` with `a = i`, and shows `put(_, b)` and `getV`'s
  result. `¬ FNI ImplModule ⟨multPolicy, g⟩` follows from `i = 1`, `j = 0` and `put(·, 1)`:
  `getV` returns `1` in one view and `0` in the other.
* `M0 = overwrite (fix lv d1 d2) ImplModule` is the substitution form of the same comparison, and
  `Taint.taint_implies_FNI` builds the lock-step relation that `TFNI` asks for. -/

end ReachingStar.Security
