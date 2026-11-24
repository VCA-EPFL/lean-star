/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

FLUSH-ANCHORED refinement: when the abstraction relation `flush` is
preserved DIRECTLY by every internal rule step (rather than merely
re-establishable via confluence), trace refinement follows by plain
induction over the trace — no strong normalisation of the rules, no rule
commutation, no Newman.

This fits "future-universal" abstraction relations: e.g. an
order-universal drain replay whose drain relation CONTAINS the internal
rules, so that a rule step is a drain step and preservation is
definitional.  (The `Star.Bluespec.Rel` relativization is the right tool
only when `flush` itself is NOT rule-inductive; for a `flush` that
tolerates latent divergence — one a rule step can make observable — the
relativized obligations are generally false, so this direct form is the
sound choice.)
-/

import Star.Theory.ARS2
import Star.Bluespec.Basic

namespace ReachingStar

section Direct

variable {A B : Type _} {E : Type _}
variable (flush : A → B → Prop) (rule : Rule A)
variable (method_i : Method A E) (method_s : Method B E)

/-- Strong normalisation at a point yields a reachable normal form
(constructively, by induction on the accessibility). -/
theorem has_nf_of_sn {α : Rule A} {a : A} (h : strongly_normalising' α a) :
    has_nf α a := by
  induction h with
  | @step a hstep ih =>
      by_cases hnf : is_nf α a
      · exact ⟨a, trans_refl.refl, hnf⟩
      · obtain ⟨b, hb⟩ : ∃ b, α a b := by
          by_contra hno
          exact hnf fun b hb => hno ⟨b, hb⟩
        obtain ⟨c, hbc, hcnf⟩ := ih b hb
        exact ⟨c, trans_refl.step hb hbc, hcnf⟩

/-- Strong normalisation from a decreasing natural measure. -/
theorem sn_of_measure {α : Rule A} (μ : A → Nat)
    (hdec : ∀ a b, α a b → μ b < μ a) : ∀ a, strongly_normalising' α a := by
  have h : ∀ n a, μ a < n → strongly_normalising' α a := by
    intro n
    induction n with
    | zero => intro a ha; omega
    | succ n ih =>
        intro a ha
        constructor
        intro b hb
        exact ih b (by have := hdec a b hb; omega)
  intro a
  exact h (μ a + 1) a (by omega)

/-- `flush` preserved by single rule steps is preserved along rule paths. -/
theorem flush_trans_refl
    (hrule : ∀ i i' s, flush i s → rule i i' → flush i' s)
    {i i' : A} {s : B} (hf : flush i s) (hp : trans_refl rule i i') :
    flush i' s := by
  induction hp with
  | refl => exact hf
  | step h1 _ ih => exact ih (hrule _ _ _ hf h1)

/-- The flush-anchored core theorem: with direct preservation of `flush`
under rules and methods, plus indistinguishability at `flush`, every
implementation trace is a specification trace and `flush` re-establishes.
Identical conclusion shape to `enough_star`, with `flush` itself carried
instead of `φ_ind`. -/
theorem enough_star_flush (i i' : A) (s : B) (l : List E)
    (hrule : ∀ i i' s, flush i s → rule i i' → flush i' s)
    (hind : ∀ i i' s e, flush i s → method_i i e i' → ∃ s', method_s s e s')
    (hpres : ∀ i i' s s' e, flush i s → method_i i e i' → method_s s e s' → flush i' s') :
    flush i s → star_extend rule method_i i l i' →
    ∃ s', star method_s s l s' ∧ flush i' s' := by
  intro h1 h2
  induction h2 with
  | refl => exact ⟨s, star.refl s, h1⟩
  | step_int l' ia ib _ hstep ih =>
      obtain ⟨s1, hstar, hf⟩ := ih
      exact ⟨s1, hstar, flush_trans_refl flush rule hrule hf hstep⟩
  | step_ext l' ia ib e _ hm ih =>
      obtain ⟨s1, hstar, hf⟩ := ih
      obtain ⟨s2, hms⟩ := hind _ _ _ _ hf hm
      exact ⟨s2, star.step _ _ _ _ _ hstar hms, hpres _ _ _ _ _ hf hm hms⟩

end Direct

namespace Bluespec

open BluespecPrelude

/-- Refinement bundle for a rule-inductive `flushed`: the abstraction
relation is preserved DIRECTLY by every internal rule and by every method
(against the spec's step).  No SN, no commutation, no confluence. -/
structure StructuredRefinementDirect where
  Method : Type
  Rule : Type
  spec : Module Empty Method
  impl : Module Rule Method
  flushed : impl.State → spec.State → Prop
  flushed_rule_preserved : ∀ {i i' s},
    flushed i s → impl.getARule i i' → flushed i' s := by grind
  flushed_indistinguishable :
    ∀ {i i' s e}, relation_method flushed impl.getMethod spec.getMethod i i' s e := by grind
  flushed_method_preserved_direct : ∀ {i i' s s' e},
    flushed i s → impl.getMethod i e i' → spec.getMethod s e s' → flushed i' s' := by grind

section DIRECTREFINEMENT

variable (sr : StructuredRefinementDirect)

theorem enough_star_direct {i i' : sr.impl.State} {s : sr.spec.State} {l : List (Event sr.Method)} :
  sr.flushed i s →
  star_extend sr.impl.getARule sr.impl.getMethod i l i' →
  ∃ s', star sr.spec.getMethod s l s'
        ∧ sr.flushed i' s' := by
  have hrule := @sr.flushed_rule_preserved
  have hind := @sr.flushed_indistinguishable
  have hpres := @sr.flushed_method_preserved_direct
  cases sr; dsimp at *
  apply ReachingStar.enough_star_flush
  · intro i i' s hf h; exact hrule hf h
  · intro i i' s e hf hm; exact hind hf hm
  · intro i i' s s' e hf hm hms; exact hpres hf hm hms

end DIRECTREFINEMENT

end Bluespec

end ReachingStar
