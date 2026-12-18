import ReachingStar.Semantics

/-!
# File 5: non-interference, in general and in its particular cases

Non-interference is defined once, for an LTS, and every other form is a case of it.

1. **Observers** (`Observer E O := E → Option O`): what an observer sees of a label, nothing for
   `none`. `LTSLabel.observe` applies it to the labels of an LTS (`τ` stays `τ`). An LTS through an
   observer is `A.observed ob`, its steps kept by a filter `A.observedKeep ob keep`.
2. **Non-interference in general, of an LTS**: `NI k ob keep A`: for every index `i`, `A` seen
   through `ob` (`A.observed ob`: the labels `l↓`, the transitions `(s, l↓, s')`) is `k`-equivalent
   to its transitions kept at `i` (`A.observedKeep ob (keep i)`), `k` strong, weak or Milner (file 2).
   This is the only definition of non-interference: a semantics of file 4 is an LTS, and its
   non-interference is `NI` of that LTS. It is monotone in `k` (`NI.mono`); without `τ` steps the
   three equivalences coincide (`NI.strong_of_tauFree`).
3. **The properties of a view** (`View`: a functional observer `F`, a timing observer `T`, the
   filter of each index). FNI is ORAAT with weak bisimulation through `F` (`V.FNI m init`,
   Definition 3); FI (`V.FNIHat`) is ORAAT with Milner's equivalence and FNTI (`V.TFNI`) ORAAT with
   strong bisimulation, both through `F`; TNI is cycle-accurate with strong bisimulation through `T`
   lifted to cycles (`V.TNI sched m init`, Definition 4). `TFNI → FNI → FI`.
4. **FNI with ORAAT**: the ORAAT LTS through an observer (`semWith`, `semKeep`), FNI by
   restriction (`NI_iff_restrict`, `View.FNI_iff_restrict`) and by overwriting the inputs the
   observer does not see, NFI (`NIOverwrite`, `NI_iff_NIOverwrite`, `View.FNI_iff_NFI`).
5. **TNI with cycle-accurate**: a relation that matches every transition by one of the same name
   (`StepBisim`) is a strong bisimulation of the cycles for every schedule
   (`StepBisim.ca_isStrongEquivalence`), hence TNI (`View.TNI_of_stepBisim`).
6. **NI with both NTI and NFI** (`View.FullNI V sched m init`: FNI and TNI; `View.FullNFI`: NFI and
   TNI; `View.FullNI_iff_FullNFI`), and FNTI with TNI gives it (`View.FullNI_of_TFNI`).
7. **Low equivalence on states** (`lowEquiv regs lv o`): the states agree on every register whose
   level `o` sees.
8. **Unwinding** (`Unwinds ob keep A`): a relation that unwinds is a strong bisimulation
   (`isStrongEquivalence_iff_unwinds`, `NI_strong_iff_unwinds`), hence FNTI on ORAAT
   (`View.TFNI_iff_unwinds`) and TNI on cycle-accurate (`View.TNI_iff_unwinds`).

The way from taints to FNTI (untainted → low equivalence preserved → FNTI) is in file 7.
-/

open BluespecPrelude
open BluespecVerification

namespace ReachingStar.Security

open ReachingStar.Bluespec

/-! ## 1. Observers, and an LTS seen through an observer -/

/-- An observer: what it sees of each label, `none` when it sees nothing of it. The same type
serves the contracts (file 10), the µASM observers (file 11) and the observers `↓F` and `↓T` of a
level (file 8). Security levels are not part of the observer: file 8 builds observers from levels.

Arguments:
* `E`: the labels.
* `O`: the observations. -/
abbrev Observer (E O : Type*) := E → Option O

/-- An observation as a label: nothing seen is `τ`.

Arguments:
* `x`: the observation, if any. -/
def LTSLabel.ofOption {O : Type _} : Option O → LTSLabel O
  | none   => .τ
  | some y => .vis y

/-- What the observer `ob` sees of an LTS label: `τ` stays `τ`, and a visible label becomes what
`ob` sees of it, `τ` when it sees nothing (the step then looks internal).

Arguments:
* `ob`: the observer.
* the result: maps a label to what `ob` sees of it. -/
def LTSLabel.observe {E O : Type*} (ob : Observer E O) : LTSLabel E → LTSLabel O
  | .vis e => LTSLabel.ofOption (ob e)
  | .τ     => .τ

/-- An observer sees `τ` as `τ`.

Proof: By definition. -/
@[simp] theorem LTSLabel.observe_tau {E O : Type*} (ob : Observer E O) :
    LTSLabel.observe ob .τ = .τ := rfl

/-- What an observer sees of a visible label.

Proof: By definition. -/
theorem LTSLabel.observe_vis {E O : Type*} (ob : Observer E O) (e : E) :
    LTSLabel.observe ob (.vis e) = LTSLabel.ofOption (ob e) := rfl

/-! ### An LTS seen through an observer

The labels of an LTS are `LTSLabel E`: for the ORAAT semantics (file 4) calls, `τ` for rules; for
the cycle-accurate semantics the list of calls of a cycle, no `τ`. `A.observed ob` is `A` seen
through the observer `ob`, and `A.observedKeep ob keep` its steps that pass the filter `keep`, seen
through `ob`. -/

namespace LTS

variable {S E O : Type*}

/-- `A` seen through the observer `ob`: every label becomes what `ob` sees of it.

Arguments:
* `ob`: the observer.
* `A`: the semantics. -/
noncomputable def observed (ob : Observer E O) (A : LTS S (LTSLabel E)) : LTS S (LTSLabel O) :=
  A.map (LTSLabel.observe ob)

/-- The steps of `A` whose label passes `keep`, seen through `ob`.

Arguments:
* `ob`: the observer.
* `keep`: which labels are kept.
* `A`: the semantics. -/
noncomputable def observedKeep (ob : Observer E O) (keep : LTSLabel E → Prop)
    (A : LTS S (LTSLabel E)) : LTS S (LTSLabel O) where
  T := {t | ∃ l, LTSLabel.observe ob l = t.2.1 ∧ A.Step t.1 l t.2.2 ∧ keep l}
  I := A.I

variable {ob : Observer E O} {keep : LTSLabel E → Prop} {A : LTS S (LTSLabel E)} {s s' : S}

/-- A step of `A.observed ob` comes from a step of `A`.

Proof: By definition. -/
theorem observed_inv {l : LTSLabel O} (h : (A.observed ob).Step s l s') :
    ∃ l₀, LTSLabel.observe ob l₀ = l ∧ A.Step s l₀ s' :=
  h

/-- A step of `A` is a step of `A.observed ob`.

Proof: By definition. -/
theorem observed_mk {l₀ : LTSLabel E} (h : A.Step s l₀ s') :
    (A.observed ob).Step s (LTSLabel.observe ob l₀) s' :=
  ⟨l₀, rfl, h⟩

/-- A step of `A.observedKeep ob keep` comes from a step of `A` that passes the filter.

Proof: By definition. -/
theorem observedKeep_inv {l : LTSLabel O} (h : (A.observedKeep ob keep).Step s l s') :
    ∃ l₀, LTSLabel.observe ob l₀ = l ∧ A.Step s l₀ s' ∧ keep l₀ :=
  h

/-- A step of `A` that passes the filter is a step of `A.observedKeep ob keep`.

Proof: By definition. -/
theorem observedKeep_mk {l₀ : LTSLabel E} (h : A.Step s l₀ s') (hk : keep l₀) :
    (A.observedKeep ob keep).Step s (LTSLabel.observe ob l₀) s' :=
  ⟨l₀, rfl, h, hk⟩

/-- A semantics with no `τ` step, seen through an observer that sees something of every label, has
no `τ` step.

Arguments:
* `hA`: `A` has no `τ` step.
* `hob`: `ob` sees something of every visible label.

Proof: A `τ` step of `A.observed ob` comes from a `τ` step of `A` or from a label `ob` sees nothing
of; neither exists. -/
theorem observed_tauFree (hA : A.TauFree) (hob : ∀ e, LTSLabel.observe ob (.vis e) ≠ .τ) :
    (A.observed ob).TauFree := by
  intro s s' h
  obtain ⟨l, hl, hs⟩ := observed_inv h
  cases l with
  | τ => exact hA _ _ hs
  | vis e => exact hob e hl

/-- The same for the kept steps.

Arguments:
* `hA`: `A` has no `τ` step.
* `hob`: `ob` sees something of every visible label.

Proof: As `observed_tauFree`. -/
theorem observedKeep_tauFree (hA : A.TauFree) (hob : ∀ e, LTSLabel.observe ob (.vis e) ≠ .τ) :
    (A.observedKeep ob keep).TauFree := by
  intro s s' h
  obtain ⟨l, hl, hs, -⟩ := observedKeep_inv h
  cases l with
  | τ => exact hA _ _ hs
  | vis e => exact hob e hl

end LTS

/-! ## 2. Non-interference in general

Non-interference is a property of an LTS `A` (`NI`), and only of an LTS: the semantics of a module
(file 4) is an LTS, so ORAAT non-interference is `NI` of `⟦M⟧_ORAAT` (section 4) and cycle-accurate
non-interference `NI` of `⟦M⟧_{S,CA}` (section 5). -/

section General

variable {S E O I : Type*}

/-- Non-interference for the equivalence `k`, the observer `ob` and the filters `keep`, in the
semantics `A`: for every index `i`, `A` seen through `ob` is `k`-equivalent to its steps kept by
`keep i`. The index `i` fixes the inputs the observer does not see; equivalence means that changing
them cannot be seen.

Arguments:
* `k`: the equivalence.
* `ob`: the observer of the labels of `A`.
* `keep`: the filter of each index.
* `A`: the LTS. -/
def NI (k : EquivalenceKind) (ob : Observer E O) (keep : I → LTSLabel E → Prop)
    (A : LTS S (LTSLabel E)) : Prop :=
  ∀ i, k.rel (A.observed ob) (A.observedKeep ob (keep i))

variable {k k' : EquivalenceKind} {ob : Observer E O} {keep : I → LTSLabel E → Prop}
  {A : LTS S (LTSLabel E)}

/-- Non-interference for a stronger equivalence implies it for a weaker one.

Arguments:
* `hk`: `k ≤ k'`.
* `h`: non-interference for `k`.

Proof: `EquivalenceKind.rel.mono` for every index. -/
theorem NI.mono (hk : k ≤ k') (h : NI k ob keep A) : NI k' ob keep A :=
  fun i => (h i).mono hk

/-- A semantics whose every step is kept at every index is non-interferent for every equivalence:
the two LTSs have the same steps.

Arguments:
* `hkeep`: every step of `A` is kept at every index.

Proof: Equality is a strong bisimulation: a step of `A.observed ob` passes every filter, so it is
a step of `A.observedKeep` with the same label, and every step of `A.observedKeep` is one of
`A.observed ob`. Then `NI.mono`. -/
theorem NI_of_keep (hkeep : ∀ {s s' : S} {l : LTSLabel E}, A.Step s l s' → ∀ i, keep i l) :
    NI k ob keep A := by
  have hs : NI .strong ob keep A := by
    intro i
    refine ⟨Eq, fun a b hab l => ?_, rfl⟩
    subst hab
    refine ⟨fun a' hst => ?_, fun b' hst => ?_⟩
    · obtain ⟨l₀, rfl, hs⟩ := LTS.observed_inv hst
      exact ⟨a', LTS.observedKeep_mk hs (hkeep hs i), rfl⟩
    · obtain ⟨l₀, rfl, hs, -⟩ := LTS.observedKeep_inv hst
      exact ⟨b', LTS.observed_mk hs, rfl⟩
  exact hs.mono (EquivalenceKind.strong_le k)

/-- In a semantics with no `τ` step, seen through an observer that sees something of every label,
the three equivalences coincide: non-interference for any `k` is strong non-interference.

Arguments:
* `hA`: `A` has no `τ` step.
* `hob`: `ob` sees something of every visible label.
* `h`: non-interference for `k`.

Proof: Both LTSs have no `τ` step (`LTS.observed_tauFree`, `LTS.observedKeep_tauFree`), so
`EquivalenceKind.rel_iff_strong_of_tauFree` at every index. -/
theorem NI.strong_of_tauFree (hA : A.TauFree) (hob : ∀ e, LTSLabel.observe ob (.vis e) ≠ .τ)
    (h : NI k ob keep A) : NI .strong ob keep A := fun i =>
  (EquivalenceKind.rel_iff_strong_of_tauFree (LTS.observed_tauFree hA hob)
    (LTS.observedKeep_tauFree hA hob) k).mp (h i)

end General

/-! ## 3. The properties of a view: FNI, FI and FNTI on ORAAT, TNI on cycle-accurate

A view gives a functional observer, a timing observer and the filters of the indices, on calls.
The functional properties are `NI` of `⟦M⟧_ORAAT` through `↓F`: FNI with weak bisimulation
(Definition 3), FI with Milner's equivalence, FNTI with strong bisimulation. TNI is `NI` of
`⟦M⟧_{S,CA}` with strong bisimulation through `↓T` lifted to cycles (Definition 4): of a cycle an
observer sees the list of what it sees of its calls (`Observer.cycle`), and a cycle is kept at an
index when all its calls are (`keepCycle`, `View.cycle`). -/


/-- A view for non-interference, on labels `E`: a functional observer `F` (the values it may see,
arguments and results), a timing observer `T` (which calls happen, and when), and the filter of
each index.

Arguments:
* `E`: the labels of the semantics (a call for ORAAT, the calls of a cycle for cycle-accurate).
* `I`: the indices.
* `O`: the observations. -/
structure View (E I O : Type*) where
  /-- The functional observer `↓F`. -/
  F : Observer E O
  /-- The timing observer `↓T`. -/
  T : Observer E O
  /-- `keep i l`: the label `l` is kept at the index `i`. -/
  keep : I → LTSLabel E → Prop
  /-- `τ` is kept at every index. -/
  keep_tau : ∀ i, keep i .τ

section Cycle

variable {E O I : Type*}

/-- The observer `ob` on cycles: of a cycle, the list of what `ob` sees of each of its calls.
Every cycle is seen, even when `ob` sees none of its calls.

Arguments:
* `ob`: the observer of calls. -/
def Observer.cycle (ob : Observer E O) : Observer (List E) (List O) :=
  fun es => some (es.filterMap ob)

/-- A cycle is kept when every one of its calls is kept; `τ` is kept.

Arguments:
* `keep`: the filter on calls. -/
def keepCycle (keep : LTSLabel E → Prop) : LTSLabel (List E) → Prop
  | .vis es => ∀ e ∈ es, keep (.vis e)
  | .τ => True

/-- A view on calls lifted to cycles.

Arguments:
* `V`: the view on calls. -/
def View.cycle (V : View E I O) : View (List E) I (List O) where
  F := Observer.cycle V.F
  T := Observer.cycle V.T
  keep i := keepCycle (V.keep i)
  keep_tau _ := trivial

/-- Through a lifted observer, a cycle is the list of what is seen of its calls, never `τ`.

Proof: By definition. -/
theorem Observer.cycle_observe (ob : Observer E O) (es : List E) :
    LTSLabel.observe (Observer.cycle ob) (.vis es) = .vis (es.filterMap ob) :=
  rfl

/-- A lifted observer sees every cycle.

Proof: `Observer.cycle_observe`: a visible label is not `τ`. -/
theorem Observer.cycle_ne_tau (ob : Observer E O) (es : List E) :
    LTSLabel.observe (Observer.cycle ob) (.vis es) ≠ .τ := by
  rw [Observer.cycle_observe]
  intro h
  cases h

end Cycle

namespace View

variable {R M : Type} {I O : Type*}

/-- FNI (Definition 3): `⟦M⟧_ORAAT` with weak bisimulation through `↓F`, for every index
`∀ i, ⟦M⟧^P_ORAAT ≈ ⟦M⟧^{P_i}_ORAAT`.

Arguments:
* `V`: the view on calls.
* `m`: the module.
* `init`: the initial state. -/
def FNI (V : View (Label M) I O) (m : Module R M) (init : m.State) : Prop :=
  NI .weak V.F V.keep (m.oraat init)

/-- FI (`FNIHat`): `⟦M⟧_ORAAT` with Milner's equivalence through `↓F`; the number of internal steps
is not observed at all.

Arguments:
* `V`: the view on calls.
* `m`: the module.
* `init`: the initial state. -/
def FNIHat (V : View (Label M) I O) (m : Module R M) (init : m.State) : Prop :=
  NI .milner V.F V.keep (m.oraat init)

/-- FNTI (`TFNI`): `⟦M⟧_ORAAT` with strong bisimulation through `↓F`: functional values and the
number of internal steps at once.

Arguments:
* `V`: the view on calls.
* `m`: the module.
* `init`: the initial state. -/
def TFNI (V : View (Label M) I O) (m : Module R M) (init : m.State) : Prop :=
  NI .strong V.F V.keep (m.oraat init)

/-- TNI (Definition 4): `⟦M⟧_{S,CA}` with strong bisimulation through `↓T` lifted to cycles, for
every index `∀ i, ⟦M⟧^P_{S,CA} ∼ ⟦M⟧^{P_i}_{S,CA}`; a cycle is kept at `i` when all its labels are.

Arguments:
* `V`: the view on calls.
* `sched`: the schedule.
* `m`: the module.
* `init`: the initial state. -/
def TNI (V : View (Label M) I O) (sched : Schedule R M) (m : Module R M) (init : m.State) : Prop :=
  NI .strong V.cycle.T V.cycle.keep (m.ca sched init)

variable {V : View (Label M) I O} {m : Module R M} {init : m.State}

/-- `TFNI` implies `FNI`.

Proof: `NI.mono`, strong ≤ weak. -/
theorem TFNI.toFNI (h : V.TFNI m init) : V.FNI m init :=
  NI.mono (by decide) h

/-- `FNI` implies `FNIHat`.

Proof: `NI.mono`, weak ≤ Milner. -/
theorem FNI.toHat (h : V.FNI m init) : V.FNIHat m init :=
  NI.mono (by decide) h

/-- `TFNI` implies `FNIHat`.

Proof: `TFNI.toFNI`, then `FNI.toHat`. -/
theorem TFNI.toFNIHat (h : V.TFNI m init) : V.FNIHat m init :=
  h.toFNI.toHat

/-- A module whose every ORAAT step is kept at every index is `TFNI`.

Arguments:
* `hkeep`: every step of `⟦M⟧_ORAAT` is kept at every index.

Proof: `NI_of_keep`. -/
theorem TFNI_of_keep (hkeep : ∀ {s s' : m.State} {l : LTSLabel (Label M)},
      (m.oraat init).Step s l s' → ∀ i, V.keep i l) :
    V.TFNI m init :=
  NI_of_keep hkeep

end View

/-! ## 4. FNI with ORAAT

Definition 3: the FNI of `M` is `NI` of `⟦M⟧_ORAAT` for weak bisimulation and the functional
observer, `V.FNI m init`: for every `i`, `⟦M⟧^P_ORAAT ≈ ⟦M⟧^{P_i}_ORAAT`, where
`⟦M⟧^P_ORAAT = (S, L_P, T_P, I)` has the labels `l↓F` (`T_P = {(s, l↓F, s') | (s, l, s') ∈ T}`,
`semWith`) and `⟦M⟧^{P_i}_ORAAT` keeps the transitions whose label is low or has index `i`
(`semKeep`). The labels of ORAAT are calls, so a view applies to them as it is. FNI has two
equivalent forms: by restriction (`NI_iff_restrict`) and by overwriting the inputs the observer does
not see, NFI (`NI_iff_NIOverwrite`, `View.FNI_iff_NFI`). -/

/-! ### 4.1 The ORAAT semantics seen through an observer -/

section Observed

variable {R M : Type} {O : Type*}

/-- `⟦M⟧_ORAAT` seen through the observer `ob`: every label becomes what `ob` sees of it. It is
`(m.oraat init).observed ob`.

Arguments:
* `ob`: the observer.
* `m`: the module.
* `init`: the initial state. -/
noncomputable def semWith (ob : Observer (Label M) O) (m : Module R M)
    (init : m.State) : LTS m.State (LTSLabel O) :=
  (m.oraat init).observed ob

/-- The steps of `⟦M⟧_ORAAT` whose label passes `keep`, seen through `ob`. It is
`(m.oraat init).observedKeep ob keep`.

Arguments:
* `ob`: the observer.
* `keep`: which labels are kept.
* `m`: the module.
* `init`: the initial state. -/
noncomputable def semKeep (ob : Observer (Label M) O) (keep : LTSLabel (Label M) → Prop)
    (m : Module R M) (init : m.State) : LTS m.State (LTSLabel O) :=
  (m.oraat init).observedKeep ob keep

variable {ob : Observer (Label M) O} {keep : LTSLabel (Label M) → Prop}
  {m : Module R M} {init s s' : m.State}

/-- A step of `semWith ob` comes from a step of `⟦M⟧_ORAAT`.

Proof: By definition. -/
theorem semWith_inv {l : LTSLabel O} (h : (semWith ob m init).Step s l s') :
    ∃ l₀, LTSLabel.observe ob l₀ = l ∧ (m.oraat init).Step s l₀ s' :=
  h

/-- A step of `⟦M⟧_ORAAT` is a step of `semWith ob`.

Proof: By definition. -/
theorem semWith_mk {l₀ : LTSLabel (Label M)} (h : (m.oraat init).Step s l₀ s') :
    (semWith ob m init).Step s (LTSLabel.observe ob l₀) s' :=
  ⟨l₀, rfl, h⟩

/-- A method call is a step of `semWith ob`.

Proof: `oraat_vis_iff`, then `semWith_mk`. -/
theorem semWith_vis {e : Label M} (h : m.getMethod s e s') :
    (semWith ob m init).Step s (LTSLabel.observe ob (.vis e)) s' :=
  semWith_mk (Module.oraat_vis_iff.mpr h)

/-- A rule step is a `τ` step of `semWith ob`: an observer sees nothing of a rule.

Proof: `oraat_tau_iff`, then `semWith_mk`. -/
theorem semWith_rule (h : m.getARule s s') : (semWith ob m init).Step s .τ s' :=
  semWith_mk (Module.oraat_tau_iff.mpr h)

/-- Rule steps are `τ*` paths of `semWith ob`.

Proof: By induction, with `semWith_rule`. -/
theorem semWith_tauStar (h : Relation.ReflTransGen m.getARule s s') :
    (semWith ob m init).TauStar s s' := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hr ih => exact Relation.ReflTransGen.tail ih (semWith_rule hr)

/-- A step of `semKeep` comes from a step of `⟦M⟧_ORAAT` that passes the filter.

Proof: By definition. -/
theorem semKeep_inv {l : LTSLabel O} (h : (semKeep ob keep m init).Step s l s') :
    ∃ l₀, LTSLabel.observe ob l₀ = l ∧ (m.oraat init).Step s l₀ s' ∧ keep l₀ :=
  h

/-- A step of `⟦M⟧_ORAAT` that passes the filter is a step of `semKeep`.

Proof: By definition. -/
theorem semKeep_mk {l₀ : LTSLabel (Label M)} (h : (m.oraat init).Step s l₀ s') (hk : keep l₀) :
    (semKeep ob keep m init).Step s (LTSLabel.observe ob l₀) s' :=
  ⟨l₀, rfl, h, hk⟩

/-- A rule step is a `τ` step of `semKeep` when the filter keeps `τ`.

Proof: `semKeep_mk`. -/
theorem semKeep_rule (hτ : keep .τ) (h : m.getARule s s') :
    (semKeep ob keep m init).Step s .τ s' :=
  semKeep_mk (Module.oraat_tau_iff.mpr h) hτ

/-- A method call that passes the filter is a step of `semKeep`.

Proof: `semKeep_mk`. -/
theorem semKeep_vis {e : Label M} (h : m.getMethod s e s') (hk : keep (.vis e)) :
    (semKeep ob keep m init).Step s (LTSLabel.observe ob (.vis e)) s' :=
  semKeep_mk (Module.oraat_vis_iff.mpr h) hk

/-- When `ob` sees something of every method call, a `τ` step of `semKeep` is a rule step.

Arguments:
* `hP`: no method label looks internal to `ob`.
* `h`: the `τ` step.

Proof: A `τ` label comes from `τ`, a rule step, or from a hidden method, which `hP` excludes. -/
theorem semKeep_tau_rule (hP : ∀ e, LTSLabel.observe ob (.vis e) ≠ .τ)
    (h : (semKeep ob keep m init).Step s .τ s') : m.getARule s s' := by
  obtain ⟨l₀, hl, hs, -⟩ := semKeep_inv h
  cases l₀ with
  | τ => exact Module.oraat_tau_iff.mp hs
  | vis e => exact absurd hl (hP e)

/-- When `ob` sees something of every method call, a `τ*` path of `semKeep` is a sequence of rule
steps.

Proof: By induction, with `semKeep_tau_rule`. -/
theorem semKeep_tauStar_rules (hP : ∀ e, LTSLabel.observe ob (.vis e) ≠ .τ)
    (h : (semKeep ob keep m init).TauStar s s') : Relation.ReflTransGen m.getARule s s' := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih => exact Relation.ReflTransGen.tail ih (semKeep_tau_rule hP hst)

end Observed

/-! ### 4.2 Non-interference in the ORAAT semantics -/

section ORAAT

variable {R M : Type} {O I : Type*}

variable {k k' : EquivalenceKind} {ob : Observer (Label M) O}
  {keep : I → LTSLabel (Label M) → Prop} {m : Module R M} {init : m.State}

/-- Non-interference in the ORAAT semantics compares `semWith` and `semKeep`.

Proof: By definition. -/
theorem NI_oraat_iff :
    NI k ob keep (m.oraat init) ↔ ∀ i, k.rel (semWith ob m init) (semKeep ob (keep i) m init) :=
  Iff.rfl

/-- Non-interference is preserved by equality of modules and of their initial states.

Proof: Substitute. -/
theorem NI.transport {m' : Module R M} (h : m = m') {init' : m'.State} (hi : HEq init init')
    (hN : NI k ob keep (m.oraat init)) : NI k ob keep (m'.oraat init') := by
  subst h
  have he := eq_of_heq hi
  subst he
  exact hN

/-! ### 4.3 ORAAT, by restriction: `M_i`, the methods of `M` kept at `i` -/

/-- The restriction of `m` to the method calls `keep` keeps, with the same states and rules.

Arguments:
* `keep`: which labels are kept.
* `m`: the module. -/
def _root_.ReachingStar.Bluespec.Module.restrict (keep : LTSLabel (Label M) → Prop)
    (m : Module R M) : Module R M where
  State   := m.State
  rules   := m.rules
  methods := fun n fp s s' => m.methods n fp s s' ∧ keep (.vis ⟨n, fp⟩)
  init    := m.init

/-- A transition of the restriction is a transition of `m` that passes the filter.

Arguments:
* `hτ`: the filter keeps `τ`.

Proof: By cases on the label: rules are unchanged, and a method of the restriction is a method of
`m` that passes the filter. -/
theorem restrict_step {kp : LTSLabel (Label M) → Prop} (hτ : kp .τ) {s s' : m.State}
    {l : LTSLabel (Label M)} :
    ((m.restrict kp).oraat init).Step s l s' ↔ (m.oraat init).Step s l s' ∧ kp l := by
  cases l with
  | τ =>
      constructor
      · intro h
        exact ⟨Module.oraat_tau_iff.mpr ((Module.oraat_tau_iff (m := m.restrict kp)).mp h), hτ⟩
      · rintro ⟨h, -⟩
        exact (Module.oraat_tau_iff (m := m.restrict kp)).mpr ((Module.oraat_tau_iff (m := m)).mp h)
  | vis e =>
      constructor
      · intro h
        obtain ⟨hm, hk⟩ := (Module.oraat_vis_iff (m := m.restrict kp)).mp h
        exact ⟨Module.oraat_vis_iff.mpr hm, hk⟩
      · rintro ⟨h, hk⟩
        exact (Module.oraat_vis_iff (m := m.restrict kp)).mpr
          ⟨(Module.oraat_vis_iff (m := m)).mp h, hk⟩

/-- Seen through `ob`, the restriction is `semKeep`.

Arguments:
* `hτ`: the filter keeps `τ`.

Proof: The two sets of transitions are equal by `restrict_step`. -/
theorem sem_restrict {kp : LTSLabel (Label M) → Prop} (hτ : kp .τ) :
    semWith ob (m.restrict kp) init = semKeep ob kp m init := by
  have hT : (semWith ob (m.restrict kp) init).T = (semKeep ob kp m init).T := by
    ext ⟨s, l, s'⟩
    constructor
    · rintro ⟨l₀, hl, h⟩
      obtain ⟨h₁, h₂⟩ := (restrict_step hτ).mp h
      exact ⟨l₀, hl, h₁, h₂⟩
    · rintro ⟨l₀, hl, h, hk⟩
      exact ⟨l₀, hl, (restrict_step hτ).mpr ⟨h, hk⟩⟩
  exact congrArg (fun T => LTS.mk T init) hT

/-- Non-interference through restriction: `M` is `k`-equivalent, through `ob`, to each of its
restrictions.

Arguments:
* `hτ`: every filter keeps `τ`.

Proof: Rewrite with `sem_restrict`. -/
theorem NI_iff_restrict (hτ : ∀ i, keep i .τ) :
    NI k ob keep (m.oraat init) ↔
      ∀ i, k.rel (semWith ob m init) (semWith ob (m.restrict (keep i)) init) := by
  rw [NI_oraat_iff]
  constructor
  · intro h i
    rw [sem_restrict (hτ i)]
    exact h i
  · intro h i
    rw [← sem_restrict (hτ i)]
    exact h i

/-! ### 4.4 ORAAT, by overwriting the inputs the observer does not see (NFI) -/

/-- `m` where a call labelled `e` runs as any `e'` with `r e e'`. The event stays the caller's `e`.

Arguments:
* `r`: the overwriting.
* `m`: the module. -/
def overwrite (r : Label M → Label M → Prop) (m : Module R M) : Module R M where
  State   := m.State
  rules   := m.rules
  methods := fun n fp s s' => ∃ e', r ⟨n, fp⟩ e' ∧ m.getMethod s e' s'
  init    := m.init

/-- `r` overwrites the inputs `ob` does not see in a well-behaved way, for the filter `kp`: `r e e'`
means that `e` runs as `e'`. The observer cannot see the overwriting, the label that runs is kept,
and a real label that is kept runs as itself.

Arguments:
* `ob`: the observer.
* `kp`: the filter.
* `m`: the module.
* `r`: the overwriting, a relation between labels. -/
def IsOverwrite (ob : Observer (Label M) O) (kp : LTSLabel (Label M) → Prop) (m : Module R M)
    (r : Label M → Label M → Prop) : Prop :=
  (∀ e e', r e e' → LTSLabel.observe ob (.vis e') = LTSLabel.observe ob (.vis e)) ∧
  (∀ e e', r e e' → kp (.vis e')) ∧
  (∀ e, m.Real e.name e.footprint → kp (.vis e) → r e e)

/-- Overwriting gives `semKeep`.

Arguments:
* `hτ`: the filter keeps `τ`.
* `h`: `r` is a well-behaved overwriting.
* `init`: the initial state.

Proof: The two sets of transitions are equal. A call `e` running as `e'` has the label of `e'`
and passes the filter, and a kept label runs as itself. -/
theorem sem_overwrite {kp : LTSLabel (Label M) → Prop} (hτ : kp .τ)
    {r : Label M → Label M → Prop} (h : IsOverwrite ob kp m r) (init : m.State) :
    semWith ob (overwrite r m) init = semKeep ob kp m init := by
  have hT : (semWith ob (overwrite r m) init).T = (semKeep ob kp m init).T := by
    ext ⟨s, l, s'⟩
    constructor
    · rintro ⟨l₀, hl, hs⟩
      cases l₀ with
      | τ =>
          exact ⟨.τ, hl, (Module.oraat_tau_iff (m := m)).mpr
            ((Module.oraat_tau_iff (m := overwrite r m)).mp hs), hτ⟩
      | vis e =>
          obtain ⟨e', hr, hm⟩ := (Module.oraat_vis_iff (m := overwrite r m)).mp hs
          exact ⟨.vis e', (h.1 _ _ hr).trans hl, (Module.oraat_vis_iff (m := m)).mpr hm,
            h.2.1 _ _ hr⟩
    · rintro ⟨l₀, hl, hs, hk⟩
      cases l₀ with
      | τ =>
          exact ⟨.τ, hl, (Module.oraat_tau_iff (m := overwrite r m)).mpr
            ((Module.oraat_tau_iff (m := m)).mp hs)⟩
      | vis e =>
          have hm := (Module.oraat_vis_iff (m := m)).mp hs
          exact ⟨.vis e, hl, (Module.oraat_vis_iff (m := overwrite r m)).mpr
            ⟨e, h.2.2 e ⟨s, s', hm⟩ hk, hm⟩⟩
  exact congrArg (fun T => LTS.mk T init) hT

/-- Non-interference by overwriting: overwriting the inputs the observer does not see, with those
of any index, cannot be told apart through `ob`.

Arguments:
* `k`: the equivalence.
* `ob`: the observer.
* `keep`: the filter of each index.
* `m`: the module.
* `init`: the initial state. -/
def NIOverwrite (k : EquivalenceKind) (ob : Observer (Label M) O) (keep : I → LTSLabel (Label M) → Prop)
    (m : Module R M) (init : m.State) : Prop :=
  ∀ (i : I) (r : Label M → Label M → Prop), IsOverwrite ob (keep i) m r →
    k.rel (semWith ob m init) (semWith ob (overwrite r m) init)

/-- Non-interference and non-interference by overwriting agree when every index has a
well-behaved overwriting.

Arguments:
* `hτ`: every filter keeps `τ`.
* `hr`: every index `i` has an overwriting.

Proof: By `sem_overwrite`, the LTS of an overwriting at `i` is `semKeep` at `i`. -/
theorem NI_iff_NIOverwrite (hτ : ∀ i, keep i .τ) (hr : ∀ i, ∃ r, IsOverwrite ob (keep i) m r) :
    NI k ob keep (m.oraat init) ↔ NIOverwrite k ob keep m init := by
  rw [NI_oraat_iff]
  constructor
  · intro h i r hf
    rw [sem_overwrite (hτ i) hf]
    exact h i
  · intro h i
    obtain ⟨r, hf⟩ := hr i
    rw [← sem_overwrite (hτ i) hf]
    exact h i r hf

end ORAAT

namespace View

variable {R M : Type} {I O : Type*} {V : View (Label M) I O} {m : Module R M} {init : m.State}

/-- FNI in the ORAAT semantics, through restriction.

Proof: `NI_iff_restrict`. -/
theorem FNI_iff_restrict :
    V.FNI m init ↔
      ∀ i, LTS.equivalence (semWith V.F m init) (semWith V.F (m.restrict (V.keep i)) init) :=
  NI_iff_restrict V.keep_tau

/-- FNI in the ORAAT semantics and its version by overwriting agree when every index has a
well-behaved overwriting.

Arguments:
* `hr`: every index `i` has an overwriting.

Proof: `NI_iff_NIOverwrite`. -/
theorem FNI_iff_NFI (hr : ∀ i, ∃ r, IsOverwrite V.F (V.keep i) m r) :
    V.FNI m init ↔ NIOverwrite .weak V.F V.keep m init :=
  NI_iff_NIOverwrite V.keep_tau hr

end View

/-! ## 5. TNI with cycle-accurate

In the cycle-accurate semantics the labels are the lists of calls of each cycle, and a view is
lifted to cycles (`View.cycle`): an observer sees, of a cycle, the list of what it sees of each call
(`Observer.cycle`), so it sees every cycle happen, even one with no call it sees; a cycle is kept at
an index when all its calls are (`keepCycle`). Definition 4: the TNI of `M` for the schedule `S` is
`NI` of `⟦M⟧_{S,CA}` for strong bisimulation and the timing observer lifted to cycles,
`V.TNI sched m init`: for every `i`, `⟦M⟧^P_{S,CA} ∼ ⟦M⟧^{P_i}_{S,CA}`, the labels
`ℓ↓T` (the arguments the observer does not see and the return values removed), the transitions
kept at `i` those with `low(l) ∨ idx(l) = i` for every `l ∈ ℓ`. -/

/-! ### Strong bisimulations of cycles, transition by transition

A cycle is a sequence of transitions in the order of the schedule (file 4's `Cyc`). A relation that
matches every transition by a transition of the same name (`StepBisim`: a rule by the same rule
both ways, a call by a call of the same method with the same observation, kept) matches every cycle
by a cycle with the same observations, kept (`StepBisim.cyc_left`, `StepBisim.cyc_right`): it is a
strong bisimulation of `⟦M⟧_{S,CA}` seen through the observer lifted to cycles and its cycles kept
at the index (`StepBisim.ca_isStrongEquivalence`), for every schedule. So it gives non-interference
on `⟦M⟧_{S,CA}` for strong bisimulation (`NI_ca_of_stepBisim`), hence NTI (Definition 4). -/

section StepBisim

variable {R M : Type} {O I : Type*}

/-- `rel` matches every transition of `m` by a transition of the same name: a rule by the same rule
(both ways); a call of `n` by a call of `n` with the same observation through `ob` that passes
`keep` (from the left); a call that passes `keep` by a call of the same method with the same
observation (from the right).

Arguments:
* `m`: the module.
* `ob`: the observer of calls.
* `keep`: the filter on calls.
* `rel`: the relation between the states of the left and of the right. -/
structure StepBisim (m : Module R M) (ob : Observer (Label M) O) (keep : LTSLabel (Label M) → Prop)
    (rel : m.State → m.State → Prop) : Prop where
  /-- A rule on the left is the same rule on the right. -/
  rule_left : ∀ {s₀ s₁ s₀' : m.State} {r : R}, rel s₀ s₁ → m.getRule r s₀ s₀' →
    ∃ s₁', m.getRule r s₁ s₁' ∧ rel s₀' s₁'
  /-- A rule on the right is the same rule on the left. -/
  rule_right : ∀ {s₀ s₁ s₁' : m.State} {r : R}, rel s₀ s₁ → m.getRule r s₁ s₁' →
    ∃ s₀', m.getRule r s₀ s₀' ∧ rel s₀' s₁'
  /-- A call on the left is a call of the same method on the right, seen the same and kept. -/
  meth_left : ∀ {s₀ s₁ s₀' : m.State} {n : M} {fp : Footprint}, rel s₀ s₁ → m.methods n fp s₀ s₀' →
    ∃ fp' s₁', m.methods n fp' s₁ s₁' ∧ ob ⟨n, fp'⟩ = ob ⟨n, fp⟩ ∧ keep (.vis ⟨n, fp'⟩) ∧
      rel s₀' s₁'
  /-- A kept call on the right is a call of the same method on the left, seen the same. -/
  meth_right : ∀ {s₀ s₁ s₁' : m.State} {n : M} {fp : Footprint}, rel s₀ s₁ →
    m.methods n fp s₁ s₁' → keep (.vis ⟨n, fp⟩) →
    ∃ fp' s₀', m.methods n fp' s₀ s₀' ∧ ob ⟨n, fp'⟩ = ob ⟨n, fp⟩ ∧ rel s₀' s₁'

variable {m : Module R M} {ob : Observer (Label M) O} {keep : LTSLabel (Label M) → Prop}
  {rel : m.State → m.State → Prop}

/-- A cycle on the left is matched by a cycle on the right with the same observations, all its
calls kept, ending in related states.

Arguments:
* `h`: `rel` matches every transition.
* `hc`: the cycle on the left.

Proof: By induction on the cycle, transition by transition. A rule that cannot fire on the left
cannot fire on the right either (`rule_right`). -/
theorem StepBisim.cyc_left (h : StepBisim m ob keep rel) {S : Schedule R M} {s₀ s₀' : m.State}
    {ℓ : List (Label M)} (hc : Cyc m S s₀ ℓ s₀') :
    ∀ {s₁ : m.State}, rel s₀ s₁ → ∃ ℓ' s₁', Cyc m S s₁ ℓ' s₁' ∧
      ℓ'.filterMap ob = ℓ.filterMap ob ∧ (∀ e ∈ ℓ', keep (.vis e)) ∧ rel s₀' s₁' := by
  induction hc with
  | nil s => exact fun hR => ⟨[], _, Cyc.nil _, rfl, fun _ he => absurd he List.not_mem_nil, hR⟩
  | rule hr _ ih =>
    intro s₁ hR
    obtain ⟨s₁', hr', hR'⟩ := h.rule_left hR hr
    obtain ⟨ℓ', s₂', hc', hf, hk, hR''⟩ := ih hR'
    exact ⟨ℓ', s₂', Cyc.rule hr' hc', hf, hk, hR''⟩
  | skipRule hr _ ih =>
    intro s₁ hR
    have hr' : ∀ s₁', ¬ m.getRule _ s₁ s₁' := fun s₁' h₁ => by
      obtain ⟨s₀', h₀, -⟩ := h.rule_right hR h₁
      exact hr s₀' h₀
    obtain ⟨ℓ', s₂', hc', hf, hk, hR''⟩ := ih hR
    exact ⟨ℓ', s₂', Cyc.skipRule hr' hc', hf, hk, hR''⟩
  | meth hm _ ih =>
    intro s₁ hR
    obtain ⟨fp', s₁', hm', hob, hk₀, hR'⟩ := h.meth_left hR hm
    obtain ⟨ℓ', s₂', hc', hf, hk, hR''⟩ := ih hR'
    refine ⟨_ :: ℓ', s₂', Cyc.meth hm' hc', ?_, ?_, hR''⟩
    · simp only [List.filterMap_cons, hob, hf]
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact hk₀
      · exact hk e he
  | skipMeth _ ih =>
    intro s₁ hR
    obtain ⟨ℓ', s₂', hc', hf, hk, hR''⟩ := ih hR
    exact ⟨ℓ', s₂', Cyc.skipMeth hc', hf, hk, hR''⟩

/-- A cycle on the right whose calls are all kept is matched by a cycle on the left with the same
observations, ending in related states.

Arguments:
* `h`: `rel` matches every transition.
* `hc`: the cycle on the right.

Proof: By induction on the cycle, transition by transition. A rule that cannot fire on the right
cannot fire on the left either (`rule_left`). -/
theorem StepBisim.cyc_right (h : StepBisim m ob keep rel) {S : Schedule R M} {s₁ s₁' : m.State}
    {ℓ : List (Label M)} (hc : Cyc m S s₁ ℓ s₁') :
    ∀ {s₀ : m.State}, rel s₀ s₁ → (∀ e ∈ ℓ, keep (.vis e)) → ∃ ℓ' s₀', Cyc m S s₀ ℓ' s₀' ∧
      ℓ'.filterMap ob = ℓ.filterMap ob ∧ rel s₀' s₁' := by
  induction hc with
  | nil s => exact fun hR _ => ⟨[], _, Cyc.nil _, rfl, hR⟩
  | rule hr _ ih =>
    intro s₀ hR hk
    obtain ⟨s₀', hr', hR'⟩ := h.rule_right hR hr
    obtain ⟨ℓ', s₂', hc', hf, hR''⟩ := ih hR' hk
    exact ⟨ℓ', s₂', Cyc.rule hr' hc', hf, hR''⟩
  | skipRule hr _ ih =>
    intro s₀ hR hk
    have hr' : ∀ s₀', ¬ m.getRule _ s₀ s₀' := fun s₀' h₀ => by
      obtain ⟨s₁', h₁, -⟩ := h.rule_left hR h₀
      exact hr s₁' h₁
    obtain ⟨ℓ', s₂', hc', hf, hR''⟩ := ih hR hk
    exact ⟨ℓ', s₂', Cyc.skipRule hr' hc', hf, hR''⟩
  | meth hm _ ih =>
    intro s₀ hR hk
    obtain ⟨fp', s₀', hm', hob, hR'⟩ := h.meth_right hR hm (hk _ List.mem_cons_self)
    obtain ⟨ℓ', s₂', hc', hf, hR''⟩ := ih hR' (fun e he => hk e (List.mem_cons_of_mem _ he))
    refine ⟨_ :: ℓ', s₂', Cyc.meth hm' hc', ?_, hR''⟩
    simp only [List.filterMap_cons, hob, hf]
  | skipMeth _ ih =>
    intro s₀ hR hk
    obtain ⟨ℓ', s₂', hc', hf, hR''⟩ := ih hR hk
    exact ⟨ℓ', s₂', Cyc.skipMeth hc', hf, hR''⟩

/-- A relation that matches every transition is a strong bisimulation of `⟦M⟧_{S,CA}` seen through
`ob` lifted to cycles and its cycles kept by `keep`, for every schedule.

Arguments:
* `h`: `rel` matches every transition.
* `sched`: the schedule.
* `init`: the initial state.

Proof: A step of either side is a cycle (`Module.ca_vis_iff`, `cycleStep_iff_cyc`; there is no `τ`
step, `Module.ca_tauFree`); `cyc_left` or `cyc_right` matches it, with the same observation
(`Observer.cycle_observe`). -/
theorem StepBisim.ca_isStrongEquivalence (h : StepBisim m ob keep rel) (sched : Schedule R M)
    (init : m.State) :
    LTS.IsStrongEquivalence ((m.ca sched init).observed (Observer.cycle ob))
      ((m.ca sched init).observedKeep (Observer.cycle ob) (keepCycle keep)) rel := by
  intro s₀ s₁ hR l
  constructor
  · intro s₀' hs
    obtain ⟨l₀, hl, hca⟩ := LTS.observed_inv hs
    subst hl
    cases l₀ with
    | τ => exact absurd hca (Module.ca_tauFree _ _)
    | vis es =>
      have hc := cycleStep_iff_cyc.mp (Module.ca_vis_iff.mp hca)
      obtain ⟨ℓ', s₁', hc', hf, hk, hR'⟩ := h.cyc_left hc hR
      have heq : LTSLabel.observe (Observer.cycle ob) (.vis ℓ') =
          LTSLabel.observe (Observer.cycle ob) (.vis es) := by
        rw [Observer.cycle_observe, Observer.cycle_observe, hf]
      refine ⟨s₁', ?_, hR'⟩
      rw [← heq]
      exact LTS.observedKeep_mk (Module.ca_vis_iff.mpr (cycleStep_iff_cyc.mpr hc')) hk
  · intro s₁' hs
    obtain ⟨l₀, hl, hca, hk⟩ := LTS.observedKeep_inv hs
    subst hl
    cases l₀ with
    | τ => exact absurd hca (Module.ca_tauFree _ _)
    | vis es =>
      have hc := cycleStep_iff_cyc.mp (Module.ca_vis_iff.mp hca)
      obtain ⟨ℓ', s₀', hc', hf, hR'⟩ := h.cyc_right hc hR hk
      have heq : LTSLabel.observe (Observer.cycle ob) (.vis ℓ') =
          LTSLabel.observe (Observer.cycle ob) (.vis es) := by
        rw [Observer.cycle_observe, Observer.cycle_observe, hf]
      refine ⟨s₀', ?_, hR'⟩
      rw [← heq]
      exact LTS.observed_mk (Module.ca_vis_iff.mpr (cycleStep_iff_cyc.mpr hc'))

/-- Non-interference on `⟦M⟧_{S,CA}` for strong bisimulation, from a relation that matches every
transition at every index and relates the initial state to itself.

Arguments:
* `h`: at every index, `rel` matches every transition.
* `hI`: `rel` relates the initial state to itself.

Proof: `StepBisim.ca_isStrongEquivalence` at every index. -/
theorem NI_ca_of_stepBisim {keep : I → LTSLabel (Label M) → Prop} {sched : Schedule R M}
    {init : m.State} (h : ∀ i, StepBisim m ob (keep i) rel) (hI : rel init init) :
    NI .strong (Observer.cycle ob) (fun i => keepCycle (keep i)) (m.ca sched init) :=
  fun i => ⟨rel, (h i).ca_isStrongEquivalence sched init, hI⟩

/-- TNI (Definition 4) of a view, from a relation that matches every transition through `↓T` at
every index.

Arguments:
* `h`: at every index, `rel` matches every transition through `V.T`.
* `hI`: `rel` relates the initial state to itself.

Proof: `NI_ca_of_stepBisim`. -/
theorem View.TNI_of_stepBisim {V : View (Label M) I O} {sched : Schedule R M}
    {init : m.State} (h : ∀ i, StepBisim m V.T (V.keep i) rel) (hI : rel init init) :
    V.TNI sched m init :=
  NI_ca_of_stepBisim h hI

end StepBisim


/-! ## 6. NI with both NTI and NFI

The two parts together: FNI of `⟦M⟧_ORAAT` (what values the observer sees, whatever the number of
internal steps between them) and NTI of `⟦M⟧_{S,CA}` (in which cycles the calls it sees happen). With the functional part by overwriting it is NFI and NTI
(`View.FullNFI`); the two agree when every index has an overwriting (`View.FullNI_iff_FullNFI`). -/

namespace View

variable {R M : Type} {I O : Type*} {V : View (Label M) I O} {m : Module R M} {sched : Schedule R M}
  {init : m.State}

/-- Non-interference with both parts, for the view `V`: FNI in the ORAAT semantics and NTI (TI of
the view lifted to cycles) in the cycle-accurate semantics with schedule `sched`.

Arguments:
* `V`: the view on calls.
* `sched`: the schedule: the rules and methods, in the order they are tried in a cycle.
* `m`: the module.
* `init`: the initial state. -/
def FullNI (V : View (Label M) I O) (sched : Schedule R M) (m : Module R M) (init : m.State) :
    Prop :=
  V.FNI m init ∧ V.TNI sched m init

/-- Non-interference with both parts, the functional part by overwriting: NFI in the ORAAT semantics
and NTI in the cycle-accurate semantics.

Arguments:
* `V`: the view on calls.
* `sched`: the schedule: the rules and methods, in the order they are tried in a cycle.
* `m`: the module.
* `init`: the initial state. -/
def FullNFI (V : View (Label M) I O) (sched : Schedule R M) (m : Module R M) (init : m.State) :
    Prop :=
  NIOverwrite .weak V.F V.keep m init ∧ V.TNI sched m init

/-- `FullNI` is FNI on `⟦M⟧_ORAAT` and TI of the lifted view on `⟦M⟧_CA`.

Proof: By definition. -/
theorem FullNI_iff :
    V.FullNI sched m init ↔ V.FNI m init ∧ V.TNI sched m init :=
  Iff.rfl

/-- The functional part of `FullNI`.

Proof: The first component. -/
theorem FullNI.toFNI (h : V.FullNI sched m init) : V.FNI m init :=
  h.1

/-- The functional part of `FullNI`, up to Milner's equivalence.

Proof: `FNI.toHat` on the first component. -/
theorem FullNI.toFNIHat (h : V.FullNI sched m init) : V.FNIHat m init :=
  View.FNI.toHat h.1

/-- The timing part of `FullNI`: NTI in the cycle-accurate semantics.

Proof: The second component. -/
theorem FullNI.toNTI (h : V.FullNI sched m init) : V.TNI sched m init :=
  h.2

/-- `FullNI` and `FullNFI` agree when every index has a well-behaved overwriting.

Arguments:
* `hr`: every index `i` has an overwriting.

Proof: `View.FNI_iff_NFI` on the functional part; the timing part is the same. -/
theorem FullNI_iff_FullNFI (hr : ∀ i, ∃ r, IsOverwrite V.F (V.keep i) m r) :
    V.FullNI sched m init ↔ V.FullNFI sched m init :=
  ⟨fun h => ⟨(View.FNI_iff_NFI (init := init) hr).mp h.1, h.2⟩,
   fun h => ⟨(View.FNI_iff_NFI (init := init) hr).mpr h.1, h.2⟩⟩

/-- FNTI and TNI give both parts.

Arguments:
* `hF`: FNTI.
* `hT`: TNI.

Proof: `TFNI.toFNI` for the functional part. -/
theorem FullNI_of_TFNI (hF : V.TFNI m init) (hT : V.TNI sched m init) : V.FullNI sched m init :=
  ⟨View.TFNI.toFNI hF, hT⟩

end View

/-! ## 7. Low equivalence on states

Two states are low-equivalent for the observer `o` when they agree on every register whose level
`o` sees (`lowEquiv regs lv o`). It is an equivalence (`lowEquiv_refl`, `lowEquiv_symm`,
`lowEquiv_trans`); a lower observer, or higher register levels, relate more states
(`lowEquiv_mono`, `lowEquiv_anti`). File 7 gives the levels of the registers by taints. -/

section LowEquivalence

variable {S ι L : Type} {τ : ι → Type}

/-- `s ≈_{lv,o} s'`: the states agree on every register whose level `o` sees.

Arguments:
* `regs`: the registers of a state, register `x` of type `τ x`.
* `lv`: the level of each register.
* `o`: the level of the observer.
* `s`, `s'`: the two states. -/
def lowEquiv [LE L] (regs : S → (x : ι) → τ x) (lv : ι → L) (o : L) (s s' : S) : Prop :=
  ∀ x, lv x ≤ o → regs s x = regs s' x

variable {regs : S → (x : ι) → τ x} {lv lv' : ι → L} {o o' : L} {s s' s'' : S}

/-- Low equivalence is reflexive.

Proof: Every register equals itself. -/
theorem lowEquiv_refl [LE L] : lowEquiv regs lv o s s :=
  fun _ _ => rfl

/-- Low equivalence is symmetric.

Arguments:
* `h`: `s ≈ s'`.

Proof: Register by register. -/
theorem lowEquiv_symm [LE L] (h : lowEquiv regs lv o s s') : lowEquiv regs lv o s' s :=
  fun x hx => (h x hx).symm

/-- Low equivalence is transitive.

Arguments:
* `h₁`: `s ≈ s'`.
* `h₂`: `s' ≈ s''`.

Proof: Register by register. -/
theorem lowEquiv_trans [LE L] (h₁ : lowEquiv regs lv o s s') (h₂ : lowEquiv regs lv o s' s'') :
    lowEquiv regs lv o s s'' :=
  fun x hx => (h₁ x hx).trans (h₂ x hx)

/-- A lower observer distinguishes fewer states.

Arguments:
* `ho`: `o ≤ o'`.
* `h`: `s` and `s'` are low-equivalent for `o'`.

Proof: A register `o` sees is one `o'` sees. -/
theorem lowEquiv_mono [Preorder L] (ho : o ≤ o') (h : lowEquiv regs lv o' s s') :
    lowEquiv regs lv o s s' :=
  fun x hx => h x (le_trans hx ho)

/-- Raising the levels of the registers can only make more states low-equivalent.

Arguments:
* `hl`: every level of `lv` is below the one of `lv'`.
* `h`: `s` and `s'` are low-equivalent under `lv`.

Proof: A register `o` sees under `lv'` is one it sees under `lv`. -/
theorem lowEquiv_anti [Preorder L] (hl : ∀ x, lv x ≤ lv' x) (h : lowEquiv regs lv o s s') :
    lowEquiv regs lv' o s s' :=
  fun x hx => h x (le_trans (hl x) hx)

/-- Low equivalence of states is low equivalence of their register files.

Proof: By definition. -/
theorem lowEquiv_iff_regs [LE L] :
    lowEquiv regs lv o s s' ↔ lowEquiv (fun r : (x : ι) → τ x => r) lv o (regs s) (regs s') :=
  Iff.rfl

end LowEquivalence

/-! ## 8. Unwinding: a preserved relation is FNTI


A relation unwinds (`Unwinds`) when related states make matching steps, with the same observation,
into related states. A relation that unwinds and relates the initial state to itself is exactly a
strong bisimulation of the two LTSs (`isStrongEquivalence_iff_unwinds`), so the module is FNTI
(on ORAAT, `View.TFNI_iff_unwinds`) or TNI (on cycle-accurate, `View.TNI_iff_unwinds`). File 7 uses
it with low equivalence. -/

section Unwinding

variable {S E O : Type*}

/-- The unwinding conditions of `Rel` in the semantics `A`, through the observer `ob` and the
filter `keep`: a step from the left state is matched by a kept step from the right state with the
same observation, a kept step from the right state by a step from the left state with the same
observation, and `Rel` relates the two new states.

Arguments:
* `ob`: the observer.
* `keep`: the filter of one index.
* `A`: the semantics.
* `Rel`: the relation, typically a low equivalence. -/
def Unwinds (ob : Observer E O) (keep : LTSLabel E → Prop) (A : LTS S (LTSLabel E))
    (Rel : S → S → Prop) : Prop :=
  ∀ s s', Rel s s' →
    (∀ l₀ s₁, A.Step s l₀ s₁ →
      ∃ l₀' s₁', A.Step s' l₀' s₁' ∧ keep l₀' ∧
        LTSLabel.observe ob l₀' = LTSLabel.observe ob l₀ ∧ Rel s₁ s₁') ∧
    (∀ l₀' s₁', A.Step s' l₀' s₁' → keep l₀' →
      ∃ l₀ s₁, A.Step s l₀ s₁ ∧
        LTSLabel.observe ob l₀ = LTSLabel.observe ob l₀' ∧ Rel s₁ s₁')

variable {ob : Observer E O} {keep : LTSLabel E → Prop} {A : LTS S (LTSLabel E)}
  {Rel : S → S → Prop}

/-- A relation is a strong bisimulation of `A.observed ob` and `A.observedKeep ob keep` exactly
when it unwinds.

Proof: A step of `A.observed ob` is a step of `A` seen through `ob` (`LTS.observed_inv`,
`LTS.observed_mk`), and a step of `A.observedKeep` is one that passes the filter
(`LTS.observedKeep_inv`, `LTS.observedKeep_mk`); unfold each clause. -/
theorem isStrongEquivalence_iff_unwinds :
    LTS.IsStrongEquivalence (A.observed ob) (A.observedKeep ob keep) Rel ↔
      Unwinds ob keep A Rel := by
  constructor
  · intro h s s' hR
    constructor
    · intro l₀ s₁ hs
      obtain ⟨s₁', hs₁', hR₁⟩ :=
        (h s s' hR (LTSLabel.observe ob l₀)).1 s₁ (LTS.observed_mk hs)
      obtain ⟨l₀', hl, hs', hk⟩ := LTS.observedKeep_inv hs₁'
      exact ⟨l₀', s₁', hs', hk, hl, hR₁⟩
    · intro l₀' s₁' hs' hk
      obtain ⟨s₁, hs₁, hR₁⟩ :=
        (h s s' hR (LTSLabel.observe ob l₀')).2 s₁' (LTS.observedKeep_mk hs' hk)
      obtain ⟨l₀, hl, hs⟩ := LTS.observed_inv hs₁
      exact ⟨l₀, s₁, hs, hl, hR₁⟩
  · intro h s s' hR l
    constructor
    · intro s₁ hs₁
      obtain ⟨l₀, hl, hs⟩ := LTS.observed_inv hs₁
      obtain ⟨l₀', s₁', hs', hk, hobs, hR₁⟩ := (h s s' hR).1 l₀ s₁ hs
      refine ⟨s₁', ?_, hR₁⟩
      rw [← hl, ← hobs]
      exact LTS.observedKeep_mk hs' hk
    · intro s₁' hs₁'
      obtain ⟨l₀', hl, hs', hk⟩ := LTS.observedKeep_inv hs₁'
      obtain ⟨l₀, s₁, hs, hobs, hR₁⟩ := (h s s' hR).2 l₀' s₁' hs' hk
      refine ⟨s₁, ?_, hR₁⟩
      rw [← hl, ← hobs]
      exact LTS.observed_mk hs

/-- Strong non-interference in `A` is unwinding: at every index, some relation relates the initial
state to itself and unwinds.

Proof: `isStrongEquivalence_iff_unwinds` at every index. -/
theorem NI_strong_iff_unwinds {I : Type*} {keep : I → LTSLabel E → Prop} :
    NI .strong ob keep A ↔ ∀ i, ∃ Rel, Unwinds ob (keep i) A Rel ∧ Rel A.I A.I := by
  refine forall_congr' fun i => ?_
  show LTS.strongEquivalence (A.observed ob) (A.observedKeep ob (keep i)) ↔ _
  constructor
  · rintro ⟨Rel, hR, hI⟩
    exact ⟨Rel, isStrongEquivalence_iff_unwinds.mp hR, hI⟩
  · rintro ⟨Rel, hR, hI⟩
    exact ⟨Rel, isStrongEquivalence_iff_unwinds.mpr hR, hI⟩

/-- FNTI is unwinding on `⟦M⟧_ORAAT` through `F`.

Proof: `NI_strong_iff_unwinds`. -/
theorem View.TFNI_iff_unwinds {R M : Type} {I : Type*} {V : View (Label M) I O} {m : Module R M}
    {init : m.State} :
    V.TFNI m init ↔ ∀ i, ∃ Rel, Unwinds V.F (V.keep i) (m.oraat init) Rel ∧ Rel init init :=
  NI_strong_iff_unwinds

/-- TNI is unwinding on `⟦M⟧_{S,CA}` through `T` lifted to cycles.

Proof: `NI_strong_iff_unwinds`. -/
theorem View.TNI_iff_unwinds {R M : Type} {I : Type*} {V : View (Label M) I O} {m : Module R M}
    {sched : Schedule R M} {init : m.State} :
    V.TNI sched m init ↔
      ∀ i, ∃ Rel, Unwinds V.cycle.T (V.cycle.keep i) (m.ca sched init) Rel ∧ Rel init init :=
  NI_strong_iff_unwinds

end Unwinding

end ReachingStar.Security
