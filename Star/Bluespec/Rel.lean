/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

RELATIVIZED refinement: the rule-commutation and strong-normalisation
obligations carry a reachability hypothesis — states reachable (by internal
rules) from a `φ_ind`-related state — mirroring the `flush` hypothesis the
method obligations already carry.  This supports systems whose FULL rule
relation is neither terminating nor confluent (e.g. a speculative processor
against an unbounded observation buffer, or one with ill-formed unreachable
states), as long as both hold on the reachable part.

Everything reduces to the global theory: define the RESTRICTED relation
`ruleR = rule with source in the closure`; the closure is forward-closed by
construction, so relativized SN / weak commutation become GLOBAL properties
of `ruleR`, `newmans_lemma` applies verbatim, and the resulting diamond is
transported back to `rule`-paths anchored at closure states.  Only
`enoght_internal` needs a relativized copy (all its diamond applications
happen at `φ_ind` peaks).
-/

import Star.Commute.ARS
import Star.Bluespec.Basic

namespace ReachingStar

section Rel

variable {A B : Type _} {E : Type _}
variable (flush : A → B → Prop) (rule : Rule A)
variable (method_i : Method A E) (method_s : Method B E)

/-- Forward closure (by internal rules) of the `φ_ind`-related states. -/
def reachPhi (a : A) : Prop :=
  ∃ i s, φ_ind flush rule i s ∧ Relation.ReflTransGen rule i a

theorem reachPhi_of_φ_ind {i : A} {s : B} (h : φ_ind flush rule i s) :
    reachPhi flush rule i := ⟨i, s, h, .refl⟩

theorem reachPhi_trans {a b : A} (h : reachPhi flush rule a)
    (hp : Relation.ReflTransGen rule a b) : reachPhi flush rule b := by
  obtain ⟨i, s, hφ, hp0⟩ := h
  exact ⟨i, s, hφ, hp0.trans hp⟩

theorem reachPhi_step {a b : A} (h : reachPhi flush rule a) (hs : rule a b) :
    reachPhi flush rule b :=
  reachPhi_trans flush rule h (Relation.ReflTransGen.single hs)

/-- `rule` restricted to sources inside the closure. -/
def ruleR : Rule A := fun a b => reachPhi flush rule a ∧ rule a b

theorem ruleR_le {a b : A} (h : ruleR flush rule a b) : rule a b := h.2

theorem reflTransGen_of_ruleR {a b : A}
    (h : Relation.ReflTransGen (ruleR flush rule) a b) :
    Relation.ReflTransGen rule a b :=
  Relation.ReflTransGen.mono (fun _ _ => ruleR_le flush rule) h

/-- A `rule`-path from a closure state is a `ruleR`-path (the closure is
forward-closed, so every intermediate source is in it). -/
theorem reflTransGen_ruleR_of_rule {a b : A} (ha : reachPhi flush rule a)
    (h : Relation.ReflTransGen rule a b) :
    Relation.ReflTransGen (ruleR flush rule) a b := by
  induction h with
  | refl => exact .refl
  | tail hp hs ih =>
      exact ih.tail ⟨reachPhi_trans flush rule ha hp, hs⟩

/-- SN of a sub-relation follows from SN of the ambient relation. -/
private theorem sn_mono {a : A} (h : strongly_normalising' rule a) :
    strongly_normalising' (ruleR flush rule) a := by
  induction h with
  | step _ ih =>
      constructor
      intro b hb
      exact ih b (ruleR_le flush rule hb)

/-- Relativized SN gives GLOBAL SN of the restricted relation: outside the
closure `ruleR` has no steps at all. -/
theorem ruleR_sn
    (hsn : ∀ a, reachPhi flush rule a → strongly_normalising' rule a) :
    strongly_normalising (ruleR flush rule) := by
  intro a
  by_cases h : reachPhi flush rule a
  · exact sn_mono flush rule (hsn a h)
  · constructor
    intro b hb
    exact absurd hb.1 h

/-- Relativized weak commutation gives GLOBAL weak commutation of the
restricted relation. -/
theorem ruleR_commutes_weakly
    (hc : ∀ a b c, reachPhi flush rule a → rule a b → rule a c →
        ∃ d, Relation.ReflTransGen rule b d ∧ Relation.ReflTransGen rule c d) :
    commutes_weakly' (ruleR flush rule) (ruleR flush rule) := by
  intro a b c hac hab
  obtain ⟨ha, hac'⟩ := hac
  obtain ⟨_, hab'⟩ := hab
  obtain ⟨d, hbd, hcd⟩ := hc a b c ha hab' hac'
  exact ⟨d,
    reflTransGen_ruleR_of_rule flush rule (reachPhi_step flush rule ha hac') hcd,
    reflTransGen_ruleR_of_rule flush rule (reachPhi_step flush rule ha hab') hbd⟩

/-- Newman, relativized: the confluence diamond for `rule`-paths anchored at
a closure state, from SN + weak commutation ON THE CLOSURE ONLY. -/
theorem diamond_rel
    (hsn : ∀ a, reachPhi flush rule a → strongly_normalising' rule a)
    (hc : ∀ a b c, reachPhi flush rule a → rule a b → rule a c →
        ∃ d, Relation.ReflTransGen rule b d ∧ Relation.ReflTransGen rule c d)
    {a b c : A} (ha : reachPhi flush rule a)
    (hab : Relation.ReflTransGen rule a b)
    (hac : Relation.ReflTransGen rule a c) :
    ∃ d, Relation.ReflTransGen rule b d ∧ Relation.ReflTransGen rule c d := by
  have hdia : has_diamond_property (Relation.ReflTransGen (ruleR flush rule)) :=
    newmans_lemma (ruleR_commutes_weakly flush rule hc)
                  (ruleR_sn flush rule hsn)
  obtain ⟨d, hcd, hbd⟩ :=
    hdia (reflTransGen_ruleR_of_rule flush rule ha hac)
         (reflTransGen_ruleR_of_rule flush rule ha hab)
  exact ⟨d, reflTransGen_of_ruleR flush rule hbd,
            reflTransGen_of_ruleR flush rule hcd⟩

/-- `enoght_internal` with the diamond available only at `φ_ind` peaks —
which is where all its applications happen. -/
theorem enoght_internal_rel (i : A) (s : B)
    (he : ∀ i i' s, relation_flush flush i i' s rule)
    (hdia : ∀ {a b c : A}, reachPhi flush rule a →
        trans_refl rule a c → trans_refl rule a b →
        ∃ d, trans_refl rule c d ∧ trans_refl rule b d)
    (hφ₀ : φ_ind flush rule i s) :
    ∀ i', trans_refl rule i i' → φ_ind flush rule i' s := by
  induction hφ₀ with
  | base i s h3 =>
      intro i' hstep
      constructor
      unfold relation_flush at he
      exact he i i' s h3 hstep
  | rule_step i i'' s h1 h2 h4 =>
      intro i' hstep
      have hreach : reachPhi flush rule i :=
        reachPhi_of_φ_ind flush rule (φ_ind.rule_step i i'' s h1 h2)
      obtain ⟨d, H1, H2⟩ := hdia hreach hstep h2
      exact φ_ind.rule_step _ d _ (h4 d H2) H1

/-- The relativized core theorem: identical statement to `enough_star`, but
SN and rule commutation are only required on the closure. -/
theorem enough_star_rel (i i' : A) (s : B) (l : List E)
    (hm : ∀ i i' s, relation_flush flush i i' s rule)
    (hm' : ∀ i i' s s' e, relation_flush_method flush rule method_i method_s i i' s s' e)
    (hm'' : ∀ i i' s e, relation_method flush method_i method_s i i' s e)
    (hsn : ∀ a, reachPhi flush rule a → strongly_normalising' rule a)
    (hc : ∀ a b c, reachPhi flush rule a → rule a b → rule a c →
        ∃ d, Relation.ReflTransGen rule b d ∧ Relation.ReflTransGen rule c d)
    (hmr : commutes_weakly_method_rule method_i rule) :
    φ_ind flush rule i s → star_extend rule method_i i l i' →
    ∃ s', star method_s s l s' ∧ φ_ind flush rule i' s' := by
  have hdia : ∀ {a b c : A}, reachPhi flush rule a →
      trans_refl rule a c → trans_refl rule a b →
      ∃ d, trans_refl rule c d ∧ trans_refl rule b d := by
    intro a b c ha hac hab
    rw [trans_refl_equiv] at hac hab
    obtain ⟨d, h1, h2⟩ := diamond_rel flush rule hsn hc ha hab hac
    exact ⟨d, by rw [trans_refl_equiv]; exact h2, by rw [trans_refl_equiv]; exact h1⟩
  intro h1 h2
  revert h1 s
  induction h2 <;> intro s
  · intro h3
    exact ⟨s, star.refl s, h3⟩
  · rename_i l' i_1 i_2 h9 h7 hi
    intro h11
    have h10 := hi _ h11
    obtain ⟨s_1, H1, H2⟩ := h10
    have h2 := enoght_internal_rel flush rule _ _ hm hdia H2 _ h7
    exact ⟨s_1, H1, h2⟩
  · clear i'
    rename_i l' i' i'' e _ h2 h3
    intro h4
    have h5 := h3 _ h4
    obtain ⟨s', h6, h6'⟩ := h5
    have h7 := enoght_external flush rule method_i method_s _ _ hm' hm'' h6' hmr _ _ h2
    obtain ⟨s2, h8, h8'⟩ := h7
    exact ⟨s2, star.step _ _ _ _ _ h6 h8, h8'⟩

end Rel

namespace Bluespec

open BluespecPrelude

/-- `StructuredRefinement` with SN and rule commutation RELATIVIZED to the
forward closure of the `φ_ind` states.  Everything else is identical; the
global structure remains available for systems that satisfy the stronger
obligations (its SN + weak commutation trivially imply these). -/
structure StructuredRefinementRel where
  Method : Type
  Rule : Type
  spec : Module Empty Method
  impl : Module Rule Method
  flushed : impl.State → spec.State → Prop
  rules_sn_rel : ∀ a, reachPhi flushed impl.getARule a →
      strongly_normalising' impl.getARule a
  rules_commute_weakly_rel : ∀ a b c, reachPhi flushed impl.getARule a →
      impl.getARule a b → impl.getARule a c →
      ∃ d, Relation.ReflTransGen impl.getARule b d
         ∧ Relation.ReflTransGen impl.getARule c d
  method_rule_commute {a b c : impl.State} {e : Event Method} :
    impl.getARule a b →
      impl.getMethod a e c → ∃ d, impl.getMethod b e d ∧ impl.getARule c d := by grind
  flushed_indistinguishable :
    ∀ {i i' s e}, relation_method flushed impl.getMethod spec.getMethod i i' s e := by grind
  flushed_method_preserved : ∀ {i i' s s' e},
    relation_flush_method' flushed impl.getARule impl.getMethod spec.getMethod i i' s s' e := by grind
  flush_reaches_flush : ∀ {i i' s}, relation_flush' flushed i i' s impl.getARule := by
    unfold relation_flush'
    intro i i' s hflush htrans
    induction htrans with
    | refl => grind
    | tail htrans hget ih => grind

section RELREFINEMENT

variable (sr : StructuredRefinementRel)

theorem method_rule_commute_rel
    : commutes_weakly_method_rule' sr.impl.getMethod sr.impl.getARule := by
  apply method_rule_commute_trans_refl
  apply @sr.method_rule_commute

theorem enough_star_rel {i i' : sr.impl.State} {s : sr.spec.State} {l : List (Event sr.Method)} :
  φ_ind sr.flushed sr.impl.getARule i s →
  star_extend sr.impl.getARule sr.impl.getMethod i l i' →
  ∃ s', star sr.spec.getMethod s l s'
        ∧ φ_ind sr.flushed sr.impl.getARule i' s' := by
  have hmr := @method_rule_commute_rel sr
  have hsn := sr.rules_sn_rel
  have hcw := sr.rules_commute_weakly_rel
  have hflush := @sr.flush_reaches_flush
  have hfm := @sr.flushed_method_preserved
  have hind := @sr.flushed_indistinguishable
  cases sr; dsimp at *
  apply ReachingStar.enough_star_rel
  · simp_rw [← relation_flush'_iff_relation_flush]; assumption
  · simp_rw [← relation_flush_method'_iff_relation_flush_method]; assumption
  · assumption
  · assumption
  · assumption
  · rw [← commutes_weakly_method_rule'_iff_commutes_weakly_method_rule]; assumption

end RELREFINEMENT

end Bluespec

end ReachingStar
