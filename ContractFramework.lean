/-
Facts about the runs of deterministic labelled systems (`Run` of `MuAsm.lean`), shared by the proof
of Theorem 2 (`SeqProof.lean`) and the multiplier (`MultContract.lean`).

* `run_lockstep`: two related states, whose steps keep the relation and show the same labels, have
  the same trace. This is the induction of Appendix A of the paper.
* `run_cons`: a run starts with the first step.
* `append_split`: splitting equal concatenations at equal lengths.
* `observe_of_some`: a step seen through an observer.

Lean 4 core only.
-/
import MuAsm

namespace MuAsm

/-- Lock-step runs. If related states are final together, or both step with the same labels to
related states, then two related states with terminating runs have the same trace.

Arguments:
* `R`: the relation.
* `hR`: the step condition.
* `hr`: the start states are related.
* `h₁`, `h₂`: the runs.

Proof: By induction on the first run, following the second run step by step. -/
theorem run_lockstep {S L : Type} {step : LStep S L} (R : S → S → Prop)
    (hR : ∀ s₁ s₂, R s₁ s₂ → (step s₁ = none ∧ step s₂ = none) ∨
      ∃ ls s₁' s₂', step s₁ = some (ls, s₁') ∧ step s₂ = some (ls, s₂') ∧ R s₁' s₂')
    {s₁ s₂ : S} {t₁ t₂ : List L} (hr : R s₁ s₂) (h₁ : Run step s₁ t₁) (h₂ : Run step s₂ t₂) :
    t₁ = t₂ := by
  induction h₁ generalizing s₂ t₂ with
  | halt hs =>
    rcases hR _ _ hr with ⟨_, hs₂⟩ | ⟨ls, s₁', s₂', e₁, _, _⟩
    · cases h₂ with
      | halt _ => rfl
      | next hs' _ =>
        rw [hs₂] at hs'
        cases hs'
    · rw [hs] at e₁
      cases e₁
  | next hs _ ih =>
    rcases hR _ _ hr with ⟨hn, _⟩ | ⟨ls', s₁', s₂', e₁, e₂, hr'⟩
    · rw [hs] at hn
      cases hn
    · rw [hs] at e₁
      cases e₁
      cases h₂ with
      | halt hn =>
        rw [hn] at e₂
        cases e₂
      | next hs₂ r₂ =>
        rw [e₂] at hs₂
        cases hs₂
        rw [ih hr' r₂]

/-- The first step of a run.

Arguments:
* `hs`: the first step.
* `hr`: the run.

Proof: The run starts with that step. -/
theorem run_cons {S L : Type} {step : LStep S L} {s s₁ : S} {ls t : List L}
    (hs : step s = some (ls, s₁)) (hr : Run step s t) : ∃ t₁, t = ls ++ t₁ ∧ Run step s₁ t₁ := by
  cases hr with
  | halt hn =>
    rw [hs] at hn
    cases hn
  | next hs' r =>
    rw [hs] at hs'
    cases hs'
    exact ⟨_, rfl, r⟩

/-- Splitting equal concatenations at equal lengths.

Proof: By induction on the first prefix. -/
theorem append_split {α : Type} :
    ∀ {s₁ s₂ t₁ t₂ : List α}, s₁ ++ t₁ = s₂ ++ t₂ → s₁.length = s₂.length → s₁ = s₂ ∧ t₁ = t₂
  | [], [], _, _, h, _ => ⟨rfl, h⟩
  | [], _ :: _, _, _, _, hl => by first | exact Nat.noConfusion hl | simp at hl
  | _ :: _, [], _, _, _, hl => by first | exact Nat.noConfusion hl | simp at hl
  | _ :: _, _ :: _, _, _, h, hl => by
    obtain ⟨e₁, e₂⟩ := List.cons.inj h
    obtain ⟨e₃, e₄⟩ := append_split e₂ (by simpa using hl)
    exact ⟨by rw [e₁, e₃], e₄⟩

/-- A step seen through an observer.

Proof: By definition. -/
theorem observe_of_some {S : Type} {o : Observer} {step : LStep S Leak} {s s₁ : S}
    {ls : List Leak} (h : step s = some (ls, s₁)) :
    observe o step s = some (ls.map o.view, s₁) := by
  first
    | exact congrArg (Option.map (fun r => (r.1.map o.view, r.2))) h
    | simp [observe, h]

end MuAsm
