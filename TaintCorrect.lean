/-
Step 2: adding the functional taint does not change what the multiplier computes.

`TaintModule lv` runs `ImplModule` on the state and the taint on the shadow, in the same steps.
* `taint_erasure`: forgetting the shadow, `TaintModule lv` and `ImplModule` are equivalent.
* `taint_correct`: `TaintModule lv` is equivalent to the specification `SpecModule`.

`sim_trans` and `equiv_trans` compose simulations; they only use the shape of `simulation` that the
multiplier proofs already rely on.
-/
import Taint

open BluespecPrelude
open BluespecVerification
open ReachingStar.Security
open ReachingStar.MultiplierImpl

namespace ReachingStar.Bluespec.Multiplier.Taint

/-! ## Composing simulations -/

/-- A path of rule steps of `A` is followed by a path of rule steps of `B` along the relation.

Arguments:
* `hrule`: the rule clause of a simulation of `A` by `B`.
* `h`: the path in `A`.
* `hφ`: its start is related to `s`.

Proof: By induction on the path, matching each step with the rule clause. -/
theorem sim_rules_star {R₁ R₂ M : Type} {A : Bluespec.Module R₁ M} {B : Bluespec.Module R₂ M}
    {φ : A.State → B.State → Prop}
    (hrule : ∀ i i' s, A.getARule i i' → φ i s →
      ∃ s', Relation.ReflTransGen B.getARule s s' ∧ φ i' s')
    {i i' : A.State} {s : B.State} (h : Relation.ReflTransGen A.getARule i i') (hφ : φ i s) :
    ∃ s', Relation.ReflTransGen B.getARule s s' ∧ φ i' s' := by
  induction h with
  | refl => exact ⟨s, .refl, hφ⟩
  | tail _ hr ih =>
    obtain ⟨s₁, h₁, hφ₁⟩ := ih
    obtain ⟨s₂, h₂, hφ₂⟩ := hrule _ _ s₁ hr hφ₁
    exact ⟨s₂, h₁.trans h₂, hφ₂⟩

/-- Simulations compose.

Arguments:
* `hAB`: `B` simulates `A`.
* `hBC`: `C` simulates `B`.

Proof: Relate `a` and `c` through some `b`. A rule step of `A` becomes rule steps of `B`, then rule
steps of `C`; a method call of `A` becomes a call and rule steps of `B`, then of `C`. -/
theorem sim_trans {R₁ R₂ R₃ M : Type} {A : Bluespec.Module R₁ M} {B : Bluespec.Module R₂ M}
    {C : Bluespec.Module R₃ M} (hAB : simulation A B) (hBC : simulation B C) :
    simulation A C := by
  unfold simulation at hAB hBC
  obtain ⟨φ, hiφ, hrφ, hmφ⟩ := hAB
  obtain ⟨ψ, hiψ, hrψ, hmψ⟩ := hBC
  unfold simulation
  refine ⟨fun a c => ∃ b, φ a b ∧ ψ b c, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨b, hb, hab⟩ := hiφ a ha
    obtain ⟨c, hc, hbc⟩ := hiψ b hb
    exact ⟨c, hc, b, hab, hbc⟩
  · rintro a a' c hr ⟨b, hab, hbc⟩
    obtain ⟨b', hbb, hab'⟩ := hrφ a a' b hr hab
    obtain ⟨c', hcc, hbc'⟩ := sim_rules_star hrψ hbb hbc
    exact ⟨c', hcc, b', hab', hbc'⟩
  · rintro a e a' c hm ⟨b, hab, hbc⟩
    obtain ⟨b₁, b₂, hb₁, hbb, hab'⟩ := hmφ a e a' b hm hab
    obtain ⟨c₁, c₂, hc₁, hcc, hbc₁⟩ := hmψ b e b₁ c hb₁ hbc
    obtain ⟨c₃, hcc', hbc₂⟩ := sim_rules_star hrψ hbb hbc₁
    exact ⟨c₁, c₃, hc₁, hcc.trans hcc', b₂, hab', hbc₂⟩

/-- Equivalence is symmetric.

Arguments:
* `h`: `A` and `B` are equivalent.

Proof: Swap the two simulations. -/
theorem equiv_symm {R₁ R₂ M : Type} {A : Bluespec.Module R₁ M} {B : Bluespec.Module R₂ M}
    (h : equivalence A B) : equivalence B A := by
  obtain ⟨h₁, h₂⟩ := h
  exact ⟨h₂, h₁⟩

/-- Equivalence is transitive.

Arguments:
* `h₁`: `A` and `B` are equivalent.
* `h₂`: `B` and `C` are equivalent.

Proof: `sim_trans` in both directions. -/
theorem equiv_trans {R₁ R₂ R₃ M : Type} {A : Bluespec.Module R₁ M} {B : Bluespec.Module R₂ M}
    {C : Bluespec.Module R₃ M} (h₁ : equivalence A B) (h₂ : equivalence B C) :
    equivalence A C := by
  obtain ⟨hAB, hBA⟩ := h₁
  obtain ⟨hBC, hCB⟩ := h₂
  exact ⟨sim_trans hAB hBC, sim_trans hCB hBA⟩

/-! ## The tainted multiplier -/

/-- The multiplier with its functional taint, on configurations `(state, shadow)`. A rule or method
fires exactly when it fires in `ImplModule`, and then updates the shadow with the taint. It starts
in `ImplModule`'s initial state with an all-low shadow.

Arguments:
* `lv`: the levels of the arguments of `put`. -/
def TaintModule (lv : List TwoLevel) : Bluespec.Module Rule Method where
  State := Config
  methods n fp c c' :=
    ImplModule.getMethod c.1 ⟨n, fp⟩ c'.1 ∧ c'.2 = (taintMethod lv n c.2).2
  rules r c c' := ImplModule.getRule r c.1 c'.1 ∧ c'.2 = taintRule r c.2
  init c := ImplModule.init c.1 ∧ c.2 = lowShadow

/-- Forgetting the shadow, the tainted multiplier is the multiplier.

Proof: Relate a state to every configuration that carries it. Each step of one side is the same
step on the other; the shadow is always defined. -/
theorem taint_erasure (lv : List TwoLevel) : equivalence ImplModule (TaintModule lv) := by
  constructor
  · unfold simulation
    refine ⟨fun i c => c.1 = i, ?_, ?_, ?_⟩
    · intro i h
      exact ⟨(i, lowShadow), ⟨h, rfl⟩, rfl⟩
    · rintro _ i' c ⟨r, hr⟩ rfl
      exact ⟨(i', taintRule r c.2), .single ⟨r, hr, rfl⟩, rfl⟩
    · rintro _ ⟨n, fp⟩ i' c hm rfl
      exact ⟨(i', (taintMethod lv n c.2).2), (i', (taintMethod lv n c.2).2), ⟨hm, rfl⟩, .refl,
        rfl⟩
  · unfold simulation
    refine ⟨fun c i => c.1 = i, ?_, ?_, ?_⟩
    · intro c h
      exact ⟨c.1, h.1, rfl⟩
    · rintro c c' _ ⟨r, hr, -⟩ rfl
      exact ⟨c'.1, .single ⟨r, hr⟩, rfl⟩
    · rintro c ⟨n, fp⟩ c' _ ⟨hm, -⟩ rfl
      exact ⟨c'.1, c'.1, hm, .refl, rfl⟩

/-- Step 2: the tainted multiplier is equivalent to the specification, for every taint policy.

Proof: `taint_erasure`, then `multiplier_equivalence`. -/
theorem taint_correct (lv : List TwoLevel) : equivalence (TaintModule lv) SpecModule :=
  equiv_trans (equiv_symm (taint_erasure lv)) multiplier_equivalence

end ReachingStar.Bluespec.Multiplier.Taint
