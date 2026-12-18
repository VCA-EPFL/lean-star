import ReachingStar.NonInterference

/-!
# File 10: contracts

The framework of "Hardware-Software Contracts for Secure Speculation" (Guarnieri, Köpf, Reineke,
Vila), III and IV, for any machine.

A trace semantics `sem p i t` says that program `p`, run from input `i` (the initial architectural
state), terminates with trace `t`. Contracts and hardware semantics are both trace semantics; they
differ in what they observe. The definitions below only depend on that shape, so the same
framework serves the µASM processor (file 11) and the multiplier (file 12).

* Runs of deterministic labelled systems (`LStep`, `Run`): a run is deterministic (`Run.det`),
  relabelling (`Run.map`), bounded execution (`runN`, `runN_sound`), and lock-step runs have the
  same trace (`run_lockstep`, the induction of Appendix A of the paper).
* Steps seen through an observer (`observeWith`). Observers have the type `Observer` of file 5,
  the same as the observers `↓F` and `↓T` of file 8 and the µASM observers of file 11.
* Definition 1 `{|·|} ⊢ ⟦·⟧` (`Satisfies`), Definition 2 `⟦·⟧₁ ⊒ ⟦·⟧₂` (`Stronger`),
  Proposition 1 (`satisfies_of_stronger`).
* Definition 3, non-interference w.r.t. a semantics and a low-equivalence (`NI`), and
  Proposition 2 (`ni_hw`): a program that is NI w.r.t. a contract is NI w.r.t. every hardware that
  satisfies the contract.
* Definitions 4 and 5 (wSNI, SNI) are both "relative non-interference" (`RelNI`): whatever a base
  contract hides, the target contract hides too. Propositions 3 and 4 are `ni_of_rel`.
* The top contract `⟦·⟧^⊤` (`top`): no observations, satisfied only by hardware that runs every
  program securely (`ni_of_top`).

Partial traces: as in the paper only terminating runs have a trace, so several results need that
one semantics terminates whenever another does (`TermOf`).
-/

namespace HSContract

/-- A trace semantics: `sem p i t` says that the run of `p` from input `i` terminates with trace
`t`.

Arguments:
* `P`: programs.
* `I`: inputs (initial architectural states).
* `O`: observations. -/
abbrev TraceSem (P I O : Type) := P → I → List O → Prop

variable {P I O O₁ O₂ O₃ H : Type}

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

/-! ## Steps seen through an observer

Observers have the type `Observer` of file 5 (`ReachingStar.Security.Observer`): what the
observer sees of each event, `none` when it sees nothing of it. -/

/-- A step seen through an observer: its events are replaced by what `ob` sees of them.

Arguments:
* `ob`: the observer.
* `step`: the step: `none` once the run is over, otherwise its events and the next state.
* `s`: the state. -/
def observeWith {S E : Type} (ob : ReachingStar.Security.Observer E O)
    (step : S → Option (List E × S)) (s : S) :
    Option (List O × S) :=
  (step s).map fun r => (r.1.filterMap ob, r.2)

/-- A step, seen through an observer.

Proof: By definition. -/
theorem observeWith_some {S E : Type} {ob : ReachingStar.Security.Observer E O}
    {step : S → Option (List E × S)}
    {s s' : S} {ls : List E} (h : step s = some (ls, s')) :
    observeWith ob step s = some (ls.filterMap ob, s') := by
  first
    | exact congrArg (Option.map (fun r => (r.1.filterMap ob, r.2))) h
    | simp [observeWith, h]

/-- A final step stays final when seen through an observer.

Proof: By definition. -/
theorem observeWith_none {S E : Type} {ob : ReachingStar.Security.Observer E O}
    {step : S → Option (List E × S)}
    {s : S} (h : step s = none) : observeWith ob step s = none := by
  first
    | exact congrArg (Option.map (fun r => (r.1.filterMap ob, r.2))) h
    | simp [observeWith, h]

/-- A deterministic semantics has at most one trace per program and input.

Arguments:
* `sem`: the semantics. -/
def Det (sem : TraceSem P I O) : Prop :=
  ∀ p i t t', sem p i t → sem p i t' → t = t'

/-- Definition 1, `{|·|} ⊢ ⟦·⟧`: inputs with the same contract trace have the same hardware trace.

Arguments:
* `hw`: the hardware semantics.
* `c`: the contract. -/
def Satisfies (hw : TraceSem P I H) (c : TraceSem P I O) : Prop :=
  ∀ p i i' t h h', c p i t → c p i' t → hw p i h → hw p i' h' → h = h'

/-- Definition 2, `⟦·⟧₁ ⊒ ⟦·⟧₂`: `c₁` leaks less, since its traces agree whenever those of `c₂` do.

Arguments:
* `c₁`: the stronger contract.
* `c₂`: the weaker contract. -/
def Stronger (c₁ : TraceSem P I O₁) (c₂ : TraceSem P I O₂) : Prop :=
  ∀ p i i' t t₁ t₁', c₂ p i t → c₂ p i' t → c₁ p i t₁ → c₁ p i' t₁' → t₁ = t₁'

/-- `c₁` terminates whenever `c₂` does.

Arguments:
* `c₁`, `c₂`: the two semantics. -/
def TermOf (c₁ : TraceSem P I O₁) (c₂ : TraceSem P I O₂) : Prop :=
  ∀ p i t, c₂ p i t → ∃ t₁, c₁ p i t₁

/-- A deterministic contract is stronger than itself.

Arguments:
* `hd`: the contract is deterministic.

Proof: Both traces are the unique one. -/
theorem stronger_refl {c : TraceSem P I O} (hd : Det c) : Stronger c c := by
  intro p i i' t t₁ t₁' h h' h₁ h₁'
  rw [hd p i t₁ t h₁ h, hd p i' t₁' t h₁' h']

/-- `⊒` is transitive.

Arguments:
* `h₁₂`: `c₁ ⊒ c₂`.
* `h₂₃`: `c₂ ⊒ c₃`.
* `ht`: `c₂` terminates whenever `c₃` does.

Proof: The `c₂` traces exist and agree, so the `c₁` traces agree. -/
theorem stronger_trans {c₁ : TraceSem P I O₁} {c₂ : TraceSem P I O₂} {c₃ : TraceSem P I O₃}
    (h₁₂ : Stronger c₁ c₂) (h₂₃ : Stronger c₂ c₃) (ht : TermOf c₂ c₃) : Stronger c₁ c₃ := by
  intro p i i' t t₁ t₁' hc hc' h₁ h₁'
  obtain ⟨t₂, h₂⟩ := ht p i t hc
  obtain ⟨t₂', h₂'⟩ := ht p i' t hc'
  have e : t₂ = t₂' := h₂₃ p i i' t t₂ t₂' hc hc' h₂ h₂'
  subst e
  exact h₁₂ p i i' t₂ t₁ t₁' h₂ h₂' h₁ h₁'

/-- Proposition 1: hardware that satisfies a contract satisfies every weaker contract.

Arguments:
* `hsat`: `{|·|} ⊢ c₁`.
* `hstr`: `c₁ ⊒ c₂`.
* `ht`: `c₁` terminates whenever `c₂` does.

Proof: The `c₁` traces exist and agree, so `hsat` applies. -/
theorem satisfies_of_stronger {hw : TraceSem P I H} {c₁ : TraceSem P I O₁}
    {c₂ : TraceSem P I O₂} (hsat : Satisfies hw c₁) (hstr : Stronger c₁ c₂) (ht : TermOf c₁ c₂) :
    Satisfies hw c₂ := by
  intro p i i' t h h' hc hc' hh hh'
  obtain ⟨t₁, h₁⟩ := ht p i t hc
  obtain ⟨t₁', h₁'⟩ := ht p i' t hc'
  have e : t₁ = t₁' := hstr p i i' t t₁ t₁' hc hc' h₁ h₁'
  subst e
  exact hsat p i i' t₁ h h' h₁ h₁' hh hh'

/-! ## Programming against contracts (IV) -/

/-- Definition 3, `p ⊢ NI(π, ⟦·⟧)`: low-equivalent inputs give the same trace. The policy `π` is
given by its low-equivalence `low`.

Arguments:
* `low`: low-equivalence of inputs.
* `sem`: a contract or a hardware semantics.
* `p`: the program. -/
def NI (low : I → I → Prop) (sem : TraceSem P I O) (p : P) : Prop :=
  ∀ i i' t t', low i i' → sem p i t → sem p i' t' → t = t'

/-- Proposition 2: a program that is NI w.r.t. a contract is NI w.r.t. every hardware that
satisfies the contract.

Arguments:
* `hni`: `p ⊢ NI(π, ⟦·⟧)`.
* `hsat`: `{|·|} ⊢ ⟦·⟧`.
* `ht`: the contract terminates whenever the hardware does.

Proof: The contract traces of low-equivalent inputs agree (`hni`), so the hardware traces agree
(`hsat`). -/
theorem ni_hw {low : I → I → Prop} {hw : TraceSem P I H} {c : TraceSem P I O} {p : P}
    (hni : NI low c p) (hsat : Satisfies hw c) (ht : ∀ i h, hw p i h → ∃ t, c p i t) :
    NI low hw p := by
  intro i i' h h' hl hh hh'
  obtain ⟨t, hc⟩ := ht i h hh
  obtain ⟨t', hc'⟩ := ht i' h' hh'
  have e : t = t' := hni i i' t t' hl hc hc'
  subst e
  exact hsat p i i' t h h' hc hc' hh hh'

/-- Relative non-interference: on low-equivalent inputs, `c` hides whatever `base` hides.
* Definition 4, wSNI w.r.t. `⟦·⟧`: `low` relates all inputs and `base` is `⟦·⟧^seq_arch`.
* Definition 5, SNI w.r.t. `π` and `⟦·⟧`: `base` is `⟦·⟧^seq_ct`.

Arguments:
* `low`: low-equivalence of inputs.
* `base`: the base contract.
* `c`: the target contract.
* `p`: the program. -/
def RelNI (low : I → I → Prop) (base : TraceSem P I O₁) (c : TraceSem P I O₂) (p : P) : Prop :=
  ∀ i i' t t₂ t₂', low i i' → base p i t → base p i' t → c p i t₂ → c p i' t₂' → t₂ = t₂'

/-- Propositions 3 and 4: NI w.r.t. the base contract and relative NI give NI w.r.t. the target.
* Proposition 3: vanilla-sandboxed (NI w.r.t. `⟦·⟧^seq_arch`) and wSNI give generally-sandboxed.
* Proposition 4: vanilla-constant-time (NI w.r.t. `⟦·⟧^seq_ct`) and SNI give
  generally-constant-time.

Arguments:
* `hni`: NI w.r.t. `base`.
* `hrel`: relative NI.
* `ht`: `base` terminates whenever `c` does.

Proof: The base traces of low-equivalent inputs agree (`hni`), so the target traces agree
(`hrel`). -/
theorem ni_of_rel {low : I → I → Prop} {base : TraceSem P I O₁} {c : TraceSem P I O₂} {p : P}
    (hni : NI low base p) (hrel : RelNI low base c p) (ht : ∀ i t₂, c p i t₂ → ∃ t, base p i t) :
    NI low c p := by
  intro i i' t₂ t₂' hl hc hc'
  obtain ⟨t, hb⟩ := ht i t₂ hc
  obtain ⟨t', hb'⟩ := ht i' t₂' hc'
  have e : t = t' := hni i i' t t' hl hb hb'
  subst e
  exact hrel i i' t t₂ t₂' hl hb hb' hc hc'

/-- A contract stronger than the base is related to it for every program and policy: the entries
"Y, ⊒" of Tables I and II.

Arguments:
* `h`: `c ⊒ base`.

Proof: Definition 2. -/
theorem rel_of_stronger {low : I → I → Prop} {base : TraceSem P I O₁} {c : TraceSem P I O₂}
    {p : P} (h : Stronger c base) : RelNI low base c p :=
  fun i i' t t₂ t₂' _ hb hb' hc hc' => h p i i' t t₂ t₂' hb hb' hc hc'

/-- Relative NI against itself always holds for a deterministic contract.

Arguments:
* `hd`: the contract is deterministic.

Proof: `stronger_refl`. -/
theorem rel_refl {low : I → I → Prop} {c : TraceSem P I O} {p : P} (hd : Det c) :
    RelNI low c c p :=
  rel_of_stronger (stronger_refl hd)

/-! ## The top contract -/

/-- `⟦·⟧^⊤`: the runs of `c`, with no observation at all.

Arguments:
* `c`: the semantics that decides termination. -/
def top (c : TraceSem P I O) : TraceSem P I O :=
  fun p i t => (∃ t', c p i t') ∧ t = []

/-- `⟦·⟧^⊤` is stronger than every contract.

Proof: Its traces are all empty. -/
theorem top_stronger (c₀ : TraceSem P I O) (c : TraceSem P I O₂) : Stronger (top c₀) c := by
  intro p i i' t t₁ t₁' _ _ h₁ h₁'
  rw [h₁.2, h₁'.2]

/-- Hardware that satisfies `⟦·⟧^⊤` runs every program securely, for every policy.

Arguments:
* `hsat`: `{|·|} ⊢ ⟦·⟧^⊤`.
* `ht`: `c₀` terminates whenever the hardware does.

Proof: Every program is NI w.r.t. `⟦·⟧^⊤`; then Proposition 2. -/
theorem ni_of_top {hw : TraceSem P I H} {c₀ : TraceSem P I O} (hsat : Satisfies hw (top c₀))
    (ht : ∀ p i h, hw p i h → ∃ t, c₀ p i t) (low : I → I → Prop) (p : P) : NI low hw p := by
  refine ni_hw (c := top c₀) ?_ hsat ?_
  · intro i i' t t' _ h h'
    rw [h.2, h'.2]
  · intro i h hh
    exact ⟨[], ht p i h hh, rfl⟩

end HSContract
