import Star.Bluespec.Basic
import Star.Bluespec.Lib.BluespecPrelude
import Star.Bluespec.Lib.BluespecVerification
import Mathlib.Logic.Relation
import Mathlib.Logic.Equiv.Defs
import ReachingStar.SecurityLattice

/-!
# File 2: labelled transition systems and the relations between them

Built on Star's Bluespec modules (`lean-star`, `Star.Bluespec.Basic`): a label is Star's `Event`
(`(id, σ)`, a method name and a footprint) and a module is Star's `Module`. An LTS is defined here,
`(S, L, T, I)`, with `τ*` paths as Mathlib's `Relation.ReflTransGen`. Star's `simulation` and
`equivalence` of modules are kept alongside (section 6). The semantics of a module (ORAAT,
cycle-accurate) are in file 4, built from the module's rules and methods.

1. **LTS: definitions.** Labels `Label ID = 𝓘𝓓 × 𝓕` (Star's `Event`), the labels of an LTS
   (`LTSLabel`: a label or `τ`), `LTS` (`(S, L, T, I)`), steps, `τ*` paths, LTSs with no `τ` step
   (`LTS.TauFree`), reachable states (`LTS.Reachable`), relabelling (`LTS.relabel`, `LTS.map`: a
   filter on the labels, which file 4 uses to define a semantics) and runs (`LTS.Trace`).
2. **One generic relation.** How a step is answered (`LTS.StepRel`: an answer for every LTS) is a
   parameter. `LTS.IsBisim ans A B R` is the one bisimulation: the same answer `ans` used twice,
   both ways, with one relation `R`; `LTS.IsSimBy ans` is its one-way half
   (`LTS.isBisim_iff_isSimBy`). The equivalence takes the answer, the two LTSs and the two initial
   states: `LTS.Equiv ans A iA B iB` (with the relation: `LTS.EquivBy ans R A iA B iB`).
   Strong, weak and Milner bisimulation are `IsBisim` with the answers `stepStrong` (the same step),
   `stepWeak` (`τ* l τ*`) and `stepMilner` (Milner's weak step): `IsStrongEquivalence`
   (Definition 1), `IsEquivalence` (Definition 2), `IsEquivalenceHat`. Strong simulation, the one-way
   half of strong bisimulation, is `IsSimBy stepStrong` (`LTS.IsStrongSimulation`).
3. **strong → weak → Milner, with Lean's order.** Answers are a `Preorder` (`ans₁ ≤ ans₂`: whatever
   `ans₁` answers, `ans₂` answers), `stepStrong ≤ stepWeak ≤ stepMilner`, and the generic relation is
   monotone in the answer (`IsBisim.mono`, `isBisim_monotone`, `Equiv.mono`, `equiv_monotone`); the
   three implications are instances of it. The converses fail. Without `τ` steps the three coincide
   (`LTS.equivalenceHat.toStrong`, `EquivalenceKind.rel_iff_strong_of_tauFree`).
4. **The three as one parameter.** The order between them is a relation built with Mathlib's
   `Relation`: `StrongerThan := Relation.ReflTransGen Implies`, the reflexive transitive closure of
   strong → weak and weak → Milner. It is Lean's `≤` on `EquivalenceKind`, a partial order
   (`IsPartialOrder`), along which every relation of a stronger kind is one of a weaker kind
   (`IsRel.of_strongerThan`, `exists_order`). `EquivalenceKind` is a partial order (`strong ≤ weak ≤ milner`)
   and `stepRel k` is its answer, monotone (`stepRel_mono`, `stepRel_monotone`); `k.IsRel` is
   `IsBisim k.stepRel`, `k.IsSim` is `IsSimBy k.stepRel`, `k.rel` is `Equiv k.stepRel` from the
   initial states. In Lean's order on predicates and propositions:
   `LTS.isStrongEquivalence_le_isEquivalence`, `LTS.isEquivalence_le_isEquivalenceHat`, chained by
   `le_trans`, and the same for `strongEquivalence ≤ equivalence ≤ equivalenceHat`.
5. **Equivalence of each kind** (`LTS.EquivalentVia k R A iA B iB`): `EquivBy k.stepRel`.
6. **Star's relations between modules**: `equivalence` (a simulation each way) is symmetric and
   transitive (`equiv_symm`, `equiv_trans`); a relation kept by every step relates every reachable
   state (`reach_related`).
-/

open BluespecPrelude
open BluespecVerification

/-! ## 1. LTS: definitions -/

namespace ReachingStar.Bluespec

/-! ### Labels of a module -/

/-- A label `t = (id, σ) ∈ 𝓛 = 𝓘𝓓 × 𝓕`: a method name and a footprint. It is Star's `Event`, with
`id = t.name` and `σ = t.footprint`. `τ` is not a label: the labels of an LTS are
`LTSLabel (Label ID)`.

Arguments:
* `ID`: the identifiers `𝓘𝓓`. -/
abbrev Label (ID : Type _) := Event ID

/-- The identity `𝓛 = 𝓘𝓓 × 𝓕`: a label is exactly a pair `(id, σ)`.

Arguments:
* `ID`: the identifiers `𝓘𝓓`.

Proof: Both round trips hold by definition. -/
def Label.equivProd (ID : Type _) : Label ID ≃ ID × Footprint where
  toFun t := (t.name, t.footprint)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

end ReachingStar.Bluespec

namespace ReachingStar.Security

open ReachingStar.Bluespec

/-! ### Labels of an LTS, LTSs, steps -/

/-- The labels of an LTS: a visible label `e` or the internal label `τ`.

Arguments:
* `E`: the type of visible labels. -/
inductive LTSLabel (E : Type _) where
  /-- A visible label.

  Arguments:
  * `e`: the label. -/
  | vis (e : E)
  /-- The internal label. -/
  | τ

/-- A labelled transition system `(S, L, T, I)`.

Arguments:
* `S`: the set of states.
* `L`: the set of labels, which may contain the silent label `τ` as `LTSLabel E` does. -/
structure LTS (S L : Type _) where
  /-- The transition relation, `T ⊆ S × L × S`. -/
  T : Set (S × L × S)
  /-- The initial state, `I ∈ S`. -/
  I : S

namespace LTS

variable {S Sa Sb L : Type _} {E E' : Type _}

/-- `s -l→ s'`: `(s, l, s') ∈ T`.

Arguments:
* `A`: the LTS.
* `s`, `s'`: the start and end states.
* `l`: the label. -/
abbrev Step (A : LTS S L) (s : S) (l : L) (s' : S) : Prop :=
  (s, l, s') ∈ A.T

/-- Zero or more `τ` steps.

Arguments:
* `A`: the LTS.
* the arguments: the start and end states. -/
def TauStar (A : LTS S (LTSLabel E)) : S → S → Prop :=
  Relation.ReflTransGen (fun s s' => A.Step s .τ s')

/-- `A` has no `τ` step: every step is visible, as in the cycle-accurate semantics.

Arguments:
* `A`: the LTS. -/
def TauFree (A : LTS S (LTSLabel E)) : Prop :=
  ∀ s s', ¬ A.Step s .τ s'

/-- Without `τ` steps, a `τ*` path stays where it is.

Arguments:
* `hA`: `A` has no `τ` step.
* `h`: the path.

Proof: By induction: the first step of a non-empty path would be a `τ` step. -/
theorem TauFree.tauStar_eq {A : LTS S (LTSLabel E)} (hA : A.TauFree) {a a' : S}
    (h : A.TauStar a a') : a = a' := by
  induction h with
  | refl => rfl
  | tail _ hs _ => exact absurd hs (hA _ _)

end LTS

/-! ### Reachable states, relabelling, runs -/

namespace LTS

variable {S L : Type _} {E E' : Type _}

/-- `s'` is reachable from `s` in `A`: zero or more steps, whatever their labels.

Arguments:
* `A`: the LTS.
* the start and the end state. -/
def Reachable (A : LTS S L) : S → S → Prop :=
  Relation.ReflTransGen fun s s' => ∃ l, A.Step s l s'

/-- A filter on the labels of `A`: every label `l` becomes `f l`,
`(S, L, T, I) ↦ (S, f(L), {(s, f l, s') | (s, l, s') ∈ T}, I)`. With `f` into `LTSLabel E`, a
label may become `τ` (hidden) or a visible label; file 4 defines every semantics of a module this
way.

Arguments:
* `A`: the LTS.
* `f`: the filter on labels. -/
def relabel {L' : Type _} (A : LTS S L) (f : L → L') : LTS S L' where
  T := {t | ∃ l, f l = t.2.1 ∧ A.Step t.1 l t.2.2}
  I := A.I

/-- A step of the relabelled LTS is a step of `A` with the label it filters to.

Proof: By definition. -/
theorem relabel_step_iff {L' : Type _} {A : LTS S L} {f : L → L'} {s s' : S} {l' : L'} :
    (A.relabel f).Step s l' s' ↔ ∃ l, f l = l' ∧ A.Step s l s' :=
  Iff.rfl

/-- A step of `A` is a step of the relabelled LTS, labelled `f l`.

Arguments:
* `h`: the step of `A`.

Proof: By definition. -/
theorem relabel_step {L' : Type _} {A : LTS S L} {f : L → L'} {s s' : S} {l : L}
    (h : A.Step s l s') : (A.relabel f).Step s (f l) s' :=
  ⟨l, rfl, h⟩

end LTS

namespace LTS

variable {S : Type _} {E E' : Type _}

/-- Relabelling: `(S, L, T, I) ↦ (S, f(L), {(s, f l, s') | (s, l, s') ∈ T}, I)`.

Arguments:
* `A`: the LTS to relabel.
* `f`: the function applied to every label, such as what an observer sees. -/
def map (A : LTS S (LTSLabel E)) (f : LTSLabel E → LTSLabel E') : LTS S (LTSLabel E') where
  T := {t | ∃ l, f l = t.2.1 ∧ A.Step t.1 l t.2.2}
  I := A.I

/-- Every step of `A` gives a step of `A.map f`, with label `f l`.

Arguments:
* `h`: the step of `A`.

Proof: By the definition of `map`. -/
theorem map_step {A : LTS S (LTSLabel E)} {f : LTSLabel E → LTSLabel E'} {s s' : S}
    {l : LTSLabel E} (h : A.Step s l s') : (A.map f).Step s (f l) s' :=
  ⟨l, rfl, h⟩

/-- An invariant of `A` is an invariant of any relabelling of `A`.

Arguments:
* `hInv`: every step of `A` preserves `Inv`.

Proof: A step of `A.map f` comes from a step of `A`. -/
theorem map_invariant {A : LTS S (LTSLabel E)} {f : LTSLabel E → LTSLabel E'} {Inv : S → Prop}
    (hInv : ∀ s l s', Inv s → A.Step s l s' → Inv s') :
    ∀ s l s', Inv s → (A.map f).Step s l s' → Inv s' :=
  fun _ _ _ hs ⟨_, _, h⟩ => hInv _ _ _ hs h

end LTS

namespace LTS

variable {S : Type _} {E E' : Type _}

/-- `map` is `relabel` on the labels of an LTS.

Proof: By definition. -/
theorem map_eq_relabel (A : LTS S (LTSLabel E)) (f : LTSLabel E → LTSLabel E') :
    A.map f = A.relabel f :=
  rfl

end LTS

/-- `s =es⇒ s'`: a run with the visible labels `es`, with `τ*` paths before and between them.

Arguments:
* `A`: the LTS.
* the start state, the visible labels and the end state. -/
inductive LTS.Trace {S E : Type _} (A : LTS S (LTSLabel E)) : S → List E → S → Prop
  /-- Only `τ` steps. -/
  | nil {s s' : S} : A.TauStar s s' → LTS.Trace A s [] s'
  /-- `τ*`, a visible step, and the rest. -/
  | cons {s s₁ s₂ s' : S} {e : E} {es : List E} :
      A.TauStar s s₁ → A.Step s₁ (.vis e) s₂ → LTS.Trace A s₂ es s' → LTS.Trace A s (e :: es) s'

/-! ## 2. Relations between LTSs: one generic relation

A relation between two LTSs is given by how a step is answered (`LTS.StepRel`): by the same step, by
a weak step `τ* l τ*`, or by Milner's weak step. There is one generic definition: `LTS.IsBisim ans`
uses the same answer `ans` in both directions, a step of `A` answered by `B` and a step of `B` by
`A`, with one relation `R`. Strong, weak and Milner bisimulation are `IsBisim` with the three answers
(`stepStrong`, `stepWeak`, `stepMilner`), and strong simulation is the one-way `IsSimBy stepStrong`.
The equivalence of `(A, iA)` and `(B, iB)` (`LTS.Equiv ans A iA B iB`) takes the answer, the two LTSs
and the two initial states. -/

universe u v

namespace LTS

/-! ### 2.1 The generic relation -/

/-- How an LTS answers a step: `ans.rel A s l s'` says that `A` can go from `s` to `s'` in answer
to a step labelled `l`. It is the same for every LTS, so a relation uses it on both sides.

Arguments:
* `L`: the labels. -/
structure StepRel.{uS, uL} (L : Type uL) where
  /-- `A` goes from `s` to `s'` in answer to a step labelled `l`. -/
  rel : ∀ {S : Type uS}, LTS S L → S → L → S → Prop

section Generic

variable {L : Type v} {Sa Sb : Type u}

/-- Lean's order on answers: `ans₁ ≤ ans₂` when everything `ans₁` answers, `ans₂` answers too. A
stronger equivalence has a smaller answer. -/
instance : Preorder (StepRel.{u, v} L) where
  le ans₁ ans₂ := ∀ {S : Type u} (A : LTS S L) s l s', ans₁.rel A s l s' → ans₂.rel A s l s'
  le_refl _ := by
    intro S A s l s' h
    exact h
  le_trans _ _ _ h₁ h₂ := by
    intro S A s l s' h
    exact h₂ A s l s' (h₁ A s l s' h)

/-- `R` is an `ans`-simulation of `A` by `B`: every step of `A` from a state related to `b` is
answered by `B` from `b`, into related states. One direction only.

Arguments:
* `ans`: how a step is answered.
* `A`: the simulated LTS.
* `B`: the simulating LTS.
* `R`: the relation. -/
def IsSimBy (ans : StepRel.{u, v} L) (A : LTS Sa L) (B : LTS Sb L) (R : Sa → Sb → Prop) : Prop :=
  ∀ a b, R a b → ∀ l a', A.Step a l a' → ∃ b', ans.rel B b l b' ∧ R a' b'

/-- The generic relation: `R` is an `ans`-bisimulation of `A` and `B`. The answer `ans` is used
twice, the same, in both directions: a step of `A` is answered by `B`, and a step of `B` by `A`,
into related states.

Arguments:
* `ans`: how a step is answered (strong, weak, Milner, or any other).
* `A`, `B`: the two LTSs, over the same labels.
* `R`: the relation between their states. -/
def IsBisim (ans : StepRel.{u, v} L) (A : LTS Sa L) (B : LTS Sb L) (R : Sa → Sb → Prop) : Prop :=
  ∀ a b, R a b → ∀ l : L,
    (∀ a', A.Step a l a' → ∃ b', ans.rel B b l b' ∧ R a' b') ∧
    (∀ b', B.Step b l b' → ∃ a', ans.rel A a l a' ∧ R a' b')

/-- The generic equivalence through a relation: `R` is an `ans`-bisimulation of `A` and `B` relating
the two initial states.

Arguments:
* `ans`: how a step is answered.
* `R`: the relation, used both ways.
* `A`, `iA`: the first LTS and its initial state.
* `B`, `iB`: the second LTS and its initial state. -/
def EquivBy (ans : StepRel.{u, v} L) (R : Sa → Sb → Prop) (A : LTS Sa L) (iA : Sa) (B : LTS Sb L)
    (iB : Sb) : Prop :=
  IsBisim ans A B R ∧ R iA iB

/-- The generic equivalence: `(A, iA)` and `(B, iB)` are equivalent for the answer `ans` when some
relation makes them so. It takes the answer, the two LTSs and the two initial states.

Arguments:
* `ans`: how a step is answered.
* `A`, `iA`: the first LTS and its initial state.
* `B`, `iB`: the second LTS and its initial state. -/
def Equiv (ans : StepRel.{u, v} L) (A : LTS Sa L) (iA : Sa) (B : LTS Sb L) (iB : Sb) : Prop :=
  ∃ R, EquivBy ans R A iA B iB

variable {ans ans₁ ans₂ : StepRel.{u, v} L} {A : LTS Sa L} {B : LTS Sb L} {R : Sa → Sb → Prop}
  {iA : Sa} {iB : Sb}

/-- A bisimulation is one relation that is a simulation both ways: of `A` by `B`, and, read
backwards, of `B` by `A`.

Proof: The two clauses of the bisimulation are the two simulations. -/
theorem isBisim_iff_isSimBy :
    IsBisim ans A B R ↔ IsSimBy ans A B R ∧ IsSimBy ans B A (fun b a => R a b) :=
  ⟨fun h => ⟨fun a b hab l a' hs => (h a b hab l).1 a' hs,
      fun b a hab l b' hs => (h a b hab l).2 b' hs⟩,
    fun h a b hab l => ⟨fun a' hs => h.1 a b hab l a' hs, fun b' hs => h.2 b a hab l b' hs⟩⟩

/-- A simulation for a smaller answer is one for a larger answer.

Arguments:
* `hans`: `ans₁ ≤ ans₂`.
* `h`: the `ans₁`-simulation.

Proof: Every answer of `ans₁` is one of `ans₂`. -/
theorem IsSimBy.mono (hans : ans₁ ≤ ans₂) (h : IsSimBy ans₁ A B R) : IsSimBy ans₂ A B R := by
  intro a b hab l a' hs
  obtain ⟨b', hb, hR⟩ := h a b hab l a' hs
  exact ⟨b', hans B b l b' hb, hR⟩

/-- A bisimulation for a smaller answer is one for a larger answer: the generic form of
strong → weak → Milner.

Arguments:
* `hans`: `ans₁ ≤ ans₂`.
* `h`: the `ans₁`-bisimulation.

Proof: Every answer of `ans₁`, on either side, is one of `ans₂`. -/
theorem IsBisim.mono (hans : ans₁ ≤ ans₂) (h : IsBisim ans₁ A B R) : IsBisim ans₂ A B R := by
  intro a b hab l
  obtain ⟨h₁, h₂⟩ := h a b hab l
  refine ⟨fun a' ha => ?_, fun b' hb => ?_⟩
  · obtain ⟨b', hb, hr⟩ := h₁ a' ha
    exact ⟨b', hans B b l b' hb, hr⟩
  · obtain ⟨a', ha, hr⟩ := h₂ b' hb
    exact ⟨a', hans A a l a' ha, hr⟩

/-- `ans ↦ IsBisim ans A B R` is monotone for Lean's order.

Proof: `IsBisim.mono`. -/
theorem isBisim_monotone : Monotone fun ans : StepRel.{u, v} L => IsBisim ans A B R := by
  intro ans₁ ans₂ hans h
  exact IsBisim.mono hans h

/-- `ans ↦ IsSimBy ans A B R` is monotone for Lean's order.

Proof: `IsSimBy.mono`. -/
theorem isSimBy_monotone : Monotone fun ans : StepRel.{u, v} L => IsSimBy ans A B R := by
  intro ans₁ ans₂ hans h
  exact IsSimBy.mono hans h

/-- Equivalence through `R` for a smaller answer is equivalence for a larger answer.

Arguments:
* `hans`: `ans₁ ≤ ans₂`.
* `h`: the equivalence for `ans₁`.

Proof: `IsBisim.mono`; the initial states stay related. -/
theorem EquivBy.mono (hans : ans₁ ≤ ans₂) (h : EquivBy ans₁ R A iA B iB) :
    EquivBy ans₂ R A iA B iB :=
  ⟨IsBisim.mono hans h.1, h.2⟩

/-- Equivalence for a smaller answer is equivalence for a larger answer.

Arguments:
* `hans`: `ans₁ ≤ ans₂`.
* `h`: the equivalence for `ans₁`.

Proof: The same relation, by `EquivBy.mono`. -/
theorem Equiv.mono (hans : ans₁ ≤ ans₂) (h : Equiv ans₁ A iA B iB) : Equiv ans₂ A iA B iB := by
  obtain ⟨R, hR⟩ := h
  exact ⟨R, EquivBy.mono hans hR⟩

/-- `ans ↦ Equiv ans A iA B iB` is monotone for Lean's order.

Proof: `Equiv.mono`. -/
theorem equiv_monotone : Monotone fun ans : StepRel.{u, v} L => Equiv ans A iA B iB := by
  intro ans₁ ans₂ hans h
  exact Equiv.mono hans h

/-- Read backwards, the same relation makes `(B, iB)` and `(A, iA)` equivalent.

Arguments:
* `h`: `R` makes `(A, iA)` and `(B, iB)` equivalent.

Proof: Swap the two clauses. -/
theorem EquivBy.symm (h : EquivBy ans R A iA B iB) : EquivBy ans (fun b a => R a b) B iB A iA :=
  ⟨fun b a hab l => ⟨(h.1 a b hab l).2, (h.1 a b hab l).1⟩, h.2⟩

/-- The generic equivalence is symmetric.

Arguments:
* `h`: `(A, iA)` and `(B, iB)` are equivalent.

Proof: `EquivBy.symm`. -/
theorem Equiv.symm (h : Equiv ans A iA B iB) : Equiv ans B iB A iA := by
  obtain ⟨R, hR⟩ := h
  exact ⟨_, EquivBy.symm hR⟩

end Generic

/-! ### 2.2 The three answers: a step, a weak step, Milner's weak step -/

variable {S Sa Sb : Type u} {L : Type v} {E : Type v}

/-- `a =l⇒ a'`: zero or more `τ` steps before and after the `l` step.

Arguments:
* `A`: the LTS.
* `a`, `a'`: the start and end states.
* `l`: the label. -/
def WeakStep (A : LTS S (LTSLabel E)) (a : S) (l : LTSLabel E) (a' : S) : Prop :=
  ∃ a₁ a₂, A.TauStar a a₁ ∧ A.Step a₁ l a₂ ∧ A.TauStar a₂ a'

/-- Milner's weak step: `τ` is matched by `τ*`, possibly empty; a visible label by `τ* l τ*`.

Arguments:
* `A`: the LTS.
* `a`: the start state.
* the label and the end state. -/
def WeakStepHat (A : LTS S (LTSLabel E)) (a : S) : LTSLabel E → S → Prop
  | .τ, a' => A.TauStar a a'
  | .vis e, a' => A.WeakStep a (.vis e) a'

/-- The strong answer: the same step. -/
def stepStrong : StepRel.{u, v} L := ⟨fun A => A.Step⟩

/-- The weak answer: `τ* l τ*`, with at least the one step `l`. -/
def stepWeak : StepRel.{u, v} (LTSLabel E) := ⟨fun A => A.WeakStep⟩

/-- Milner's answer: `τ*` for `τ`, `τ* l τ*` for a visible label. -/
def stepMilner : StepRel.{u, v} (LTSLabel E) := ⟨fun A => A.WeakStepHat⟩

/-! ### 2.3 Strong, weak and Milner bisimulation: the generic relation with each answer -/

/-- Definition 1: `R` is a (strong) bisimulation relation for `A` and `B`: the generic relation with
the strong answer.

Arguments:
* `A`, `B`: the two LTSs, over the same labels.
* `R`: the candidate relation between states of `A` and states of `B`. -/
def IsStrongEquivalence (A : LTS Sa L) (B : LTS Sb L) (R : Sa → Sb → Prop) : Prop :=
  IsBisim stepStrong A B R

/-- `A ∼ B`, strong bisimilarity: some bisimulation relation relates `I_A` and `I_B`.

Arguments:
* `A`, `B`: the two LTSs, compared from their initial states. -/
def strongEquivalence (A : LTS Sa L) (B : LTS Sb L) : Prop :=
  ∃ R : Sa → Sb → Prop, IsStrongEquivalence A B R ∧ R A.I B.I

/-- Definition 2: `R` is a weak bisimulation relation for `A` and `B`: the generic relation with the
weak answer. A `τ` step is matched by `τ* τ τ*`, at least one `τ`.

Arguments:
* `A`, `B`: the two LTSs, over the same labels.
* `R`: the candidate relation between states of `A` and states of `B`. -/
def IsEquivalence (A : LTS Sa (LTSLabel E)) (B : LTS Sb (LTSLabel E))
    (R : Sa → Sb → Prop) : Prop :=
  IsBisim stepWeak A B R

/-- `A ≈ B`, weak bisimilarity: some weak bisimulation relation relates `I_A` and `I_B`.

Arguments:
* `A`, `B`: the two LTSs, compared from their initial states. -/
def equivalence (A : LTS Sa (LTSLabel E)) (B : LTS Sb (LTSLabel E)) : Prop :=
  ∃ R : Sa → Sb → Prop, IsEquivalence A B R ∧ R A.I B.I

/-- Milner's weak bisimulation relations: the generic relation with Milner's answer.

Arguments:
* `A`, `B`: the two LTSs.
* `R`: the relation. -/
def IsEquivalenceHat (A : LTS Sa (LTSLabel E)) (B : LTS Sb (LTSLabel E))
    (R : Sa → Sb → Prop) : Prop :=
  IsBisim stepMilner A B R

/-- `A ≈̂ B`, Milner's weak bisimilarity.

Arguments:
* `A`, `B`: the two LTSs. -/
def equivalenceHat (A : LTS Sa (LTSLabel E)) (B : LTS Sb (LTSLabel E)) : Prop :=
  ∃ R : Sa → Sb → Prop, IsEquivalenceHat A B R ∧ R A.I B.I

/-- Strong bisimilarity is the generic equivalence with the strong answer, from the initial states.

Proof: By definition. -/
theorem strongEquivalence_iff_equiv {A : LTS Sa L} {B : LTS Sb L} :
    strongEquivalence A B ↔ Equiv stepStrong A A.I B B.I :=
  Iff.rfl

/-- Weak bisimilarity is the generic equivalence with the weak answer.

Proof: By definition. -/
theorem equivalence_iff_equiv {A : LTS Sa (LTSLabel E)} {B : LTS Sb (LTSLabel E)} :
    equivalence A B ↔ Equiv stepWeak A A.I B B.I :=
  Iff.rfl

/-- Milner's bisimilarity is the generic equivalence with Milner's answer.

Proof: By definition. -/
theorem equivalenceHat_iff_equiv {A : LTS Sa (LTSLabel E)} {B : LTS Sb (LTSLabel E)} :
    equivalenceHat A B ↔ Equiv stepMilner A A.I B B.I :=
  Iff.rfl

end LTS

/-! ### 2.4 Strong simulation: the generic simulation with the strong answer -/

/-- `R` is a strong simulation of `A` by `B`: every step of `A` is matched by the same step of `B`.
It is the generic one-way simulation `IsSimBy` with the strong answer.

Arguments:
* `A`, `B`: the two LTSs, over the same labels.
* `R`: the relation. -/
def LTS.IsStrongSimulation {Sa Sb : Type u} {L : Type v} (A : LTS Sa L) (B : LTS Sb L)
    (R : Sa → Sb → Prop) : Prop :=
  LTS.IsSimBy LTS.stepStrong A B R

/-- A strong bisimulation is a strong simulation.

Arguments:
* `h`: the strong bisimulation.

Proof: Its first clause. -/
theorem LTS.IsStrongEquivalence.toSimulation {Sa Sb : Type u} {L : Type v} {A : LTS Sa L}
    {B : LTS Sb L} {R : Sa → Sb → Prop} (h : LTS.IsStrongEquivalence A B R) :
    LTS.IsStrongSimulation A B R :=
  fun a b hab l a' hs => (h a b hab l).1 a' hs

/-! ## 3. strong → weak → Milner

The three answers are ordered, `stepStrong ≤ stepWeak ≤ stepMilner` (a step is a weak step, a weak
step is a Milner weak step), and the generic `IsBisim.mono` turns this into strong → weak → Milner
for the relations. -/

namespace LTS

variable {S Sa Sb : Type u} {L : Type v} {E : Type v}

/-! ### 3.1 strong → weak -/

/-- A step is a weak step.

Arguments:
* `h`: the step.

Proof: With no `τ` before or after. -/
theorem WeakStep.of_step {A : LTS S (LTSLabel E)} {s s' : S} {l : LTSLabel E}
    (h : A.Step s l s') : A.WeakStep s l s' :=
  ⟨s, s', Relation.ReflTransGen.refl, h, Relation.ReflTransGen.refl⟩

/-- The strong answer is below the weak one.

Proof: `WeakStep.of_step`. -/
theorem stepStrong_le_stepWeak : (stepStrong : StepRel.{u, v} (LTSLabel E)) ≤ stepWeak := by
  intro S A s l s' h
  exact WeakStep.of_step h

/-- A strong bisimulation relation is a weak bisimulation relation.

Arguments:
* `h`: the strong bisimulation relation.

Proof: `IsBisim.mono` with `stepStrong_le_stepWeak`. -/
theorem IsStrongEquivalence.toEquivalence {A : LTS Sa (LTSLabel E)} {B : LTS Sb (LTSLabel E)}
    {R : Sa → Sb → Prop} (h : IsStrongEquivalence A B R) : IsEquivalence A B R :=
  IsBisim.mono stepStrong_le_stepWeak h

/-- `A ∼ B → A ≈ B`.

Arguments:
* `h`: `A ∼ B`.

Proof: The same relation, by `IsStrongEquivalence.toEquivalence`. -/
theorem strongEquivalence.toEquivalence {A : LTS Sa (LTSLabel E)} {B : LTS Sb (LTSLabel E)}
    (h : strongEquivalence A B) : equivalence A B := by
  obtain ⟨R, hR, hI⟩ := h
  exact ⟨R, hR.toEquivalence, hI⟩

/-! ### 3.2 weak → Milner -/

/-- A weak step is a weak step in Milner's sense.

Arguments:
* `h`: the weak step.

Proof: For `τ`, `τ* τ τ*` is a `τ*` path. -/
theorem WeakStep.toHat {A : LTS S (LTSLabel E)} {a a' : S} {l : LTSLabel E}
    (h : A.WeakStep a l a') : A.WeakStepHat a l a' := by
  cases l with
  | vis e => exact h
  | τ =>
    obtain ⟨a₁, a₂, h₁, h₂, h₃⟩ := h
    exact Relation.ReflTransGen.trans h₁ (Relation.ReflTransGen.head h₂ h₃)

/-- The weak answer is below Milner's.

Proof: `WeakStep.toHat`. -/
theorem stepWeak_le_stepMilner : (stepWeak : StepRel.{u, v} (LTSLabel E)) ≤ stepMilner := by
  intro S A s l s' h
  exact WeakStep.toHat h

/-- The strong answer is below Milner's.

Proof: A step is a weak step, which is a Milner weak step. -/
theorem stepStrong_le_stepMilner : (stepStrong : StepRel.{u, v} (LTSLabel E)) ≤ stepMilner := by
  intro S A s l s' h
  exact WeakStep.toHat (WeakStep.of_step h)

/-- A weak bisimulation relation is a Milner weak bisimulation relation.

Arguments:
* `h`: the weak bisimulation relation.

Proof: `IsBisim.mono` with `stepWeak_le_stepMilner`. -/
theorem IsEquivalence.toHat {A : LTS Sa (LTSLabel E)} {B : LTS Sb (LTSLabel E)}
    {R : Sa → Sb → Prop} (h : IsEquivalence A B R) : IsEquivalenceHat A B R :=
  IsBisim.mono stepWeak_le_stepMilner h

/-- `A ≈ B → A ≈̂ B`: weak bisimilarity implies Milner's weak bisimilarity.

Arguments:
* `h`: `A ≈ B`.

Proof: The same relation, by `IsEquivalence.toHat`. -/
theorem equivalence.toHat {A : LTS Sa (LTSLabel E)} {B : LTS Sb (LTSLabel E)}
    (h : equivalence A B) : equivalenceHat A B := by
  obtain ⟨R, hR, hI⟩ := h
  exact ⟨R, hR.toHat, hI⟩

/-! ### 3.3 strong → Milner -/

/-- A strong bisimulation relation is a Milner weak bisimulation relation.

Arguments:
* `h`: the strong bisimulation relation.

Proof: `IsBisim.mono` with `stepStrong_le_stepMilner`. -/
theorem IsStrongEquivalence.toEquivalenceHat {A : LTS Sa (LTSLabel E)} {B : LTS Sb (LTSLabel E)}
    {R : Sa → Sb → Prop} (h : IsStrongEquivalence A B R) : IsEquivalenceHat A B R :=
  IsBisim.mono stepStrong_le_stepMilner h

/-- `A ∼ B → A ≈̂ B`: strong bisimilarity implies Milner's weak bisimilarity.

Arguments:
* `h`: `A ∼ B`.

Proof: `strongEquivalence.toEquivalence`, then `equivalence.toHat`. -/
theorem strongEquivalence.toHat {A : LTS Sa (LTSLabel E)} {B : LTS Sb (LTSLabel E)}
    (h : strongEquivalence A B) : equivalenceHat A B :=
  h.toEquivalence.toHat

end LTS

/-! ### 3.4 The converses fail

Milner does not imply weak. `WeakStep A a τ a'` needs at least one `τ` step, so a `τ` step can
never be matched by staying put, and `equivalence` still counts a missing `τ`: the chain `0 →τ 1`
is not equivalent to `0 →τ 1 →τ 2` (`tau_plus`), although it is in Milner's sense (`chain_hat`). -/

/-- The chain `0 →τ 1 →τ … →τ n`.

Arguments:
* `n`: the last state. -/
def chain (n : Nat) : LTS Nat (LTSLabel Unit) where
  T := {t | t.2.1 = .τ ∧ t.2.2 = t.1 + 1 ∧ t.2.2 ≤ n}
  I := 0

/-- A step of the chain.

Proof: By definition. -/
theorem chain_step {n s s' : Nat} {l : LTSLabel Unit} (h : (chain n).Step s l s') :
    l = .τ ∧ s' = s + 1 ∧ s' ≤ n :=
  h

/-- `τ*` paths of the chain go up.

Proof: By induction. -/
theorem chain_tauStar_mono {n s s' : Nat} (h : (chain n).TauStar s s') : s ≤ s' := by
  induction h with
  | refl => exact Nat.le_refl _
  | tail _ hst ih =>
    have := (chain_step hst).2.1
    omega

/-- Weak steps of the chain go up by at least one.

Proof: They contain one step. -/
theorem chain_weakStep_mono {n s s' : Nat} {l : LTSLabel Unit} (h : (chain n).WeakStep s l s') :
    s + 1 ≤ s' := by
  obtain ⟨a₁, a₂, h₁, h₂, h₃⟩ := h
  have e₁ := chain_tauStar_mono h₁
  obtain ⟨-, e₂, -⟩ := chain_step h₂
  have e₃ := chain_tauStar_mono h₃
  omega

/-- From the end of the chain there is no weak step.

Proof: A weak step contains a step past the end. -/
theorem chain_no_weak {n s s' : Nat} {l : LTSLabel Unit} (hs : n ≤ s)
    (h : (chain n).WeakStep s l s') : False := by
  obtain ⟨a₁, a₂, h₁, h₂, -⟩ := h
  have e₁ := chain_tauStar_mono h₁
  obtain ⟨-, e₂, e₃⟩ := chain_step h₂
  omega

/-- One internal step is not equivalent to two.

Proof: Answer `0 →τ 1` on the right by a weak step on the left: it ends in `1`, the end. Then
`1 →τ 2` on the right needs a weak step from `1`, which needs a step: there is none. -/
theorem tau_plus : ¬ LTS.equivalence (chain 1) (chain 2) := by
  rintro ⟨R, hR, h00⟩
  have hb₁ : (chain 2).Step 0 .τ 1 := ⟨rfl, rfl, by decide⟩
  obtain ⟨a', ha', hR₁⟩ := (hR _ _ h00 .τ).2 1 hb₁
  have ha'1 : 1 ≤ a' := by
    have := chain_weakStep_mono ha'
    omega
  have hb₂ : (chain 2).Step 1 .τ 2 := ⟨rfl, rfl, by decide⟩
  obtain ⟨a'', ha'', -⟩ := (hR _ _ hR₁ .τ).2 2 hb₂
  exact chain_no_weak ha'1 ha''

/-- In Milner's sense, the two chains are equivalent: every `τ` is matched by staying put.

Proof: Relate all states. -/
theorem chain_hat : LTS.equivalenceHat (chain 1) (chain 2) := by
  refine ⟨fun _ _ => True, ?_, trivial⟩
  intro a b _ l
  refine ⟨fun a' ha => ⟨b, ?_, trivial⟩, fun b' hb => ⟨a, ?_, trivial⟩⟩
  · obtain ⟨rfl, -, -⟩ := chain_step ha
    exact Relation.ReflTransGen.refl
  · obtain ⟨rfl, -, -⟩ := chain_step hb
    exact Relation.ReflTransGen.refl

/-! Weak does not imply strong: `spinAfter` (`0 →τ 1`, `1 →τ 1`, `1 →a 2`) and `spin` (`0 →τ 0`,
`0 →a 1`). `spin` can do `a` at once, `spinAfter` only after a `τ`: no strong bisimulation, but a
weak one, since `spin`'s `τ` loop answers every `τ` of `spinAfter` and the other way round. -/

/-- `0 →τ 1`, `1 →τ 1`, `1 →a 2`, with `a` the visible label `()`. -/
def spinAfter : LTS Nat (LTSLabel Unit) where
  T := {t | t = (0, .τ, 1) ∨ t = (1, .τ, 1) ∨ t = (1, .vis (), 2)}
  I := 0

/-- `0 →τ 0`, `0 →a 1`, with `a` the visible label `()`. -/
def spin : LTS Nat (LTSLabel Unit) where
  T := {t | t = (0, .τ, 0) ∨ t = (0, .vis (), 1)}
  I := 0

/-- `spinAfter ≈ spin`.

Proof: Relate `(0, 0)`, `(1, 0)` and `(2, 1)`. From `(0, 0)`: `spinAfter`'s `0 →τ 1` is answered
by `spin`'s `τ` loop; `spin`'s `τ` loop by `0 →τ 1`; `spin`'s `a` by `0 →τ 1 →a 2`. From `(1, 0)`
the two LTSs match step for step. From `(2, 1)` neither moves. -/
theorem spin_equivalence : LTS.equivalence spinAfter spin := by
  refine ⟨fun a b => (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 1), ?_, .inl ⟨rfl, rfl⟩⟩
  rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) l
  · refine ⟨fun a' h => ?_, fun b' h => ?_⟩
    · rcases h with h | h | h <;> cases h
      exact ⟨0, LTS.WeakStep.of_step (Or.inl rfl), .inr (.inl ⟨rfl, rfl⟩)⟩
    · rcases h with h | h <;> cases h
      · exact ⟨1, LTS.WeakStep.of_step (Or.inl rfl), .inr (.inl ⟨rfl, rfl⟩)⟩
      · exact ⟨2, ⟨1, 2, Relation.ReflTransGen.single (Or.inl rfl), Or.inr (Or.inr rfl),
          Relation.ReflTransGen.refl⟩, .inr (.inr ⟨rfl, rfl⟩)⟩
  · refine ⟨fun a' h => ?_, fun b' h => ?_⟩
    · rcases h with h | h | h <;> cases h
      · exact ⟨0, LTS.WeakStep.of_step (Or.inl rfl), .inr (.inl ⟨rfl, rfl⟩)⟩
      · exact ⟨1, LTS.WeakStep.of_step (Or.inr rfl), .inr (.inr ⟨rfl, rfl⟩)⟩
    · rcases h with h | h <;> cases h
      · exact ⟨1, LTS.WeakStep.of_step (Or.inr (Or.inl rfl)), .inr (.inl ⟨rfl, rfl⟩)⟩
      · exact ⟨2, LTS.WeakStep.of_step (Or.inr (Or.inr rfl)), .inr (.inr ⟨rfl, rfl⟩)⟩
  · refine ⟨fun a' h => ?_, fun b' h => ?_⟩
    · rcases h with h | h | h <;> cases h
    · rcases h with h | h <;> cases h

/-- `spinAfter` and `spin` are not strongly equivalent.

Proof: `spin` does `a` from `0`; `spinAfter` cannot do `a` from `0`. -/
theorem spin_not_strong : ¬ LTS.strongEquivalence spinAfter spin := by
  rintro ⟨R, hR, h00⟩
  have h0 : R 0 0 := h00
  obtain ⟨a', ha, -⟩ := (hR 0 0 h0 (.vis ())).2 1 (Or.inr rfl)
  rcases ha with h | h | h <;> cases h

/-! ### 3.5 Tools: invariants and matching `τ*` paths -/

namespace LTS

variable {S Sa Sb : Type u} {L : Type v} {E : Type v}

/-- A Milner weak step with a visible label is a weak step.

Arguments:
* `hl`: the label is not `τ`.
* `h`: the Milner weak step.

Proof: For a visible label the two definitions coincide. -/
theorem WeakStepHat.toWeakStep {A : LTS S (LTSLabel E)} {a a' : S} {l : LTSLabel E}
    (hl : l ≠ .τ) (h : A.WeakStepHat a l a') : A.WeakStep a l a' := by
  cases l with
  | τ => exact absurd rfl hl
  | vis e => exact h

/-- An invariant preserved by every step holds along `τ*` paths.

Arguments:
* `hInv`: every step preserves `Inv`.
* `h`: the path.
* `ha`: `Inv` holds at the start.

Proof: By induction on the path. -/
theorem TauStar.invariant {A : LTS S (LTSLabel E)} {Inv : S → Prop}
    (hInv : ∀ s l s', Inv s → A.Step s l s' → Inv s')
    {a a' : S} (h : A.TauStar a a') (ha : Inv a) : Inv a' := by
  induction h with
  | refl => exact ha
  | tail _ hst ih => exact hInv _ _ _ ih hst

/-- An invariant preserved by every step holds after a weak step.

Arguments:
* `hInv`: every step preserves `Inv`.
* `h`: the weak step.
* `ha`: `Inv` holds at the start.

Proof: `TauStar.invariant` before and after the `l` step. -/
theorem WeakStep.invariant {A : LTS S (LTSLabel E)} {Inv : S → Prop}
    (hInv : ∀ s l s', Inv s → A.Step s l s' → Inv s')
    {a a' : S} {l : LTSLabel E} (h : A.WeakStep a l a') (ha : Inv a) : Inv a' := by
  obtain ⟨a₁, a₂, h₁, h₂, h₃⟩ := h
  exact TauStar.invariant hInv h₃ (hInv _ _ _ (TauStar.invariant hInv h₁ ha) h₂)

/-- A `τ*` path on the left of a weak bisimulation is matched by a `τ*` path on the right.

Arguments:
* `hR`: the weak bisimulation.
* `hab`: the start states are related.
* `h`: the path on the left.

Proof: By induction on the path, matching each `τ` step with a weak `τ` step. -/
theorem IsEquivalence.tauStar_left {A : LTS Sa (LTSLabel E)} {B : LTS Sb (LTSLabel E)}
    {R : Sa → Sb → Prop} (hR : IsEquivalence A B R) {a a' : Sa} {b : Sb}
    (hab : R a b) (h : A.TauStar a a') :
    ∃ b', B.TauStar b b' ∧ R a' b' := by
  induction h with
  | refl => exact ⟨b, Relation.ReflTransGen.refl, hab⟩
  | tail _ hst ih =>
      obtain ⟨b₁, hb₁, hr₁⟩ := ih
      obtain ⟨b₂, ⟨u, v, hp, hm, hq⟩, hr₂⟩ := (hR _ _ hr₁ .τ).1 _ hst
      exact ⟨b₂, Relation.ReflTransGen.trans hb₁
        (Relation.ReflTransGen.trans hp (Relation.ReflTransGen.head hm hq)), hr₂⟩

/-- A `τ*` path on the left of a Milner weak bisimulation is matched by a `τ*` path on the right.

Arguments:
* `hR`: the Milner weak bisimulation.
* `hab`: the start states are related.
* `h`: the path on the left.

Proof: By induction on the path; a `τ` step is matched by a `τ*` path. -/
theorem IsEquivalenceHat.tauStar_left {A : LTS Sa (LTSLabel E)} {B : LTS Sb (LTSLabel E)}
    {R : Sa → Sb → Prop} (hR : IsEquivalenceHat A B R) {a a' : Sa} {b : Sb}
    (hab : R a b) (h : A.TauStar a a') :
    ∃ b', B.TauStar b b' ∧ R a' b' := by
  induction h with
  | refl => exact ⟨b, Relation.ReflTransGen.refl, hab⟩
  | tail _ hst ih =>
      obtain ⟨b₁, hb₁, hr₁⟩ := ih
      obtain ⟨b₂, hb₂, hr₂⟩ := (hR _ _ hr₁ .τ).1 _ hst
      exact ⟨b₂, Relation.ReflTransGen.trans hb₁ hb₂, hr₂⟩

end LTS

/-! ### 3.6 Without internal steps the three coincide -/

namespace LTS

variable {S Sa Sb : Type u} {E : Type v}

/-- Without `τ` steps, a weak step is a step.

Arguments:
* `hA`: `A` has no `τ` step.
* `h`: the weak step.

Proof: Its two `τ*` paths are empty (`TauFree.tauStar_eq`). -/
theorem TauFree.step_of_weakStep {A : LTS S (LTSLabel E)} (hA : A.TauFree) {a a' : S}
    {l : LTSLabel E} (h : A.WeakStep a l a') : A.Step a l a' := by
  obtain ⟨a₁, a₂, h₁, hs, h₂⟩ := h
  obtain rfl := hA.tauStar_eq h₁
  obtain rfl := hA.tauStar_eq h₂
  exact hs

/-- Without `τ` steps on either side, a Milner weak bisimulation is a strong bisimulation.

Arguments:
* `hA`, `hB`: neither LTS has a `τ` step.
* `h`: the Milner weak bisimulation.

Proof: A `τ` step does not exist on either side. A visible step is answered by a Milner weak step,
which is a weak step for a visible label, hence a step (`TauFree.step_of_weakStep`). -/
theorem IsEquivalenceHat.toStrong {A : LTS Sa (LTSLabel E)} {B : LTS Sb (LTSLabel E)}
    {R : Sa → Sb → Prop} (hA : A.TauFree) (hB : B.TauFree) (h : IsEquivalenceHat A B R) :
    IsStrongEquivalence A B R := by
  intro a b hab l
  obtain ⟨h₁, h₂⟩ := h a b hab l
  cases l with
  | τ => exact ⟨fun a' hs => absurd hs (hA _ _), fun b' hs => absurd hs (hB _ _)⟩
  | vis e =>
    refine ⟨fun a' hs => ?_, fun b' hs => ?_⟩
    · obtain ⟨b', hw, hR⟩ := h₁ a' hs
      exact ⟨b', hB.step_of_weakStep hw, hR⟩
    · obtain ⟨a', hw, hR⟩ := h₂ b' hs
      exact ⟨a', hA.step_of_weakStep hw, hR⟩

/-- Without `τ` steps on either side, Milner's equivalence is strong equivalence.

Arguments:
* `hA`, `hB`: neither LTS has a `τ` step.
* `h`: the LTSs are Milner-equivalent.

Proof: The same relation, by `IsEquivalenceHat.toStrong`. -/
theorem equivalenceHat.toStrong {A : LTS Sa (LTSLabel E)} {B : LTS Sb (LTSLabel E)}
    (hA : A.TauFree) (hB : B.TauFree) (h : equivalenceHat A B) : strongEquivalence A B := by
  obtain ⟨R, hR, hI⟩ := h
  exact ⟨R, hR.toStrong hA hB, hI⟩

end LTS

/-! ## 4. The three equivalences as one parameter, in Lean's order -/

/-- Which equivalence to use: strong (`∼`), weak (`≈`) or Milner's (`≈̂`). They are ordered by
strength: `strong ≤ weak ≤ milner`, and a stronger one implies a weaker one (`IsRel.mono`). -/
inductive EquivalenceKind where
  /-- Strong bisimilarity, `LTS.strongEquivalence`. -/
  | strong
  /-- Weak bisimilarity, `LTS.equivalence`. -/
  | weak
  /-- Milner's weak bisimilarity, `LTS.equivalenceHat`. -/
  | milner

namespace EquivalenceKind

variable {S Sa Sb : Type u} {E : Type v}

/-- The position of an equivalence in the order `strong ≤ weak ≤ milner`. -/
def rank : EquivalenceKind → Nat
  | .strong => 0
  | .weak   => 1
  | .milner => 2

/-! ### The order, from Mathlib's `Relation`

The direct implications are strong → weak and weak → Milner (`Implies`). The order on the three
equivalences is their reflexive transitive closure, Mathlib's `Relation.ReflTransGen Implies`
(`StrongerThan`). It is a partial order (`IsPartialOrder`, and Lean's `≤` on `EquivalenceKind` is
this relation), and every implication of the order holds for the relations (`IsRel.of_stronger`, by
induction on `Relation.ReflTransGen`). So there is an order relation between strong, weak and
Milner bisimulation (`exists_order`). -/

/-- The direct implications between the three equivalences: strong → weak, weak → Milner.

Arguments:
* the stronger and the weaker equivalence. -/
inductive Implies : EquivalenceKind → EquivalenceKind → Prop where
  /-- Strong bisimulation implies weak bisimulation. -/
  | strong_weak : Implies .strong .weak
  /-- Weak bisimulation implies Milner's. -/
  | weak_milner : Implies .weak .milner

/-- `StrongerThan k k'`: `k` is at least as strong as `k'`, Mathlib's reflexive transitive closure
`Relation.ReflTransGen` of the direct implications.

Arguments:
* `k`, `k'`: the two equivalences. -/
def StrongerThan : EquivalenceKind → EquivalenceKind → Prop :=
  Relation.ReflTransGen Implies

/-- Along the order, the rank does not decrease.

Arguments:
* `h`: `k` is at least as strong as `k'`.

Proof: By induction on `Relation.ReflTransGen`; each direct implication raises the rank by one. -/
theorem rank_le_of_strongerThan {k k' : EquivalenceKind} (h : StrongerThan k k') :
    k.rank ≤ k'.rank := by
  induction h with
  | refl => exact Nat.le_refl _
  | tail _ h ih =>
    cases h
    · exact Nat.le_trans ih (by decide)
    · exact Nat.le_trans ih (by decide)

/-- The order is the order of the ranks.

Proof: One way, `rank_le_of_strongerThan`; the other way by cases, with `Relation.ReflTransGen`'s
`refl`, `single` and `tail`. -/
theorem strongerThan_iff_rank {k k' : EquivalenceKind} : StrongerThan k k' ↔ k.rank ≤ k'.rank := by
  refine ⟨rank_le_of_strongerThan, fun h => ?_⟩
  cases k <;> cases k'
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single Implies.strong_weak
  · exact (Relation.ReflTransGen.single Implies.strong_weak).tail Implies.weak_milner
  · exact absurd h (by decide)
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single Implies.weak_milner
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact Relation.ReflTransGen.refl

/-- Lean's order on `EquivalenceKind` is the relation `StrongerThan`: reflexive and transitive as
Mathlib's `Relation.ReflTransGen`, antisymmetric because the rank is. -/
instance : PartialOrder EquivalenceKind where
  le := StrongerThan
  le_refl _ := Relation.ReflTransGen.refl
  le_trans _ _ _ := Relation.ReflTransGen.trans
  le_antisymm a b h₁ h₂ := by
    have h := Nat.le_antisymm (rank_le_of_strongerThan h₁) (rank_le_of_strongerThan h₂)
    cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- `k ≤ k'` is `StrongerThan k k'`.

Proof: By definition. -/
theorem le_iff_strongerThan {k k' : EquivalenceKind} : k ≤ k' ↔ StrongerThan k k' :=
  Iff.rfl

/-- `StrongerThan` is a partial order in the sense of Mathlib's relation classes.

Proof: It is `≤` of the partial order. -/
instance : IsPartialOrder EquivalenceKind StrongerThan :=
  inferInstanceAs (IsPartialOrder EquivalenceKind (· ≤ ·))

/-- `k ≤ k'` is `rank k ≤ rank k'`.

Proof: `strongerThan_iff_rank`. -/
theorem le_iff_rank {k k' : EquivalenceKind} : k ≤ k' ↔ k.rank ≤ k'.rank :=
  strongerThan_iff_rank

/-- The order is decidable. -/
instance (k k' : EquivalenceKind) : Decidable (k ≤ k') :=
  decidable_of_iff _ le_iff_rank.symm

/-- The answer of each equivalence: the strong, weak or Milner answer of file 2's generic relation.

Arguments:
* `k`: the equivalence. -/
def stepRel : EquivalenceKind → LTS.StepRel.{u, v} (LTSLabel E)
  | .strong => LTS.stepStrong
  | .weak   => LTS.stepWeak
  | .milner => LTS.stepMilner

/-- `R` is a `k`-equivalence relation between `A` and `B`: the generic relation `LTS.IsBisim` with
the answer of `k`.

Arguments:
* `k`: the equivalence.
* `A`, `B`: the two LTSs.
* `R`: the relation. -/
def IsRel (k : EquivalenceKind) (A : LTS Sa (LTSLabel E)) (B : LTS Sb (LTSLabel E))
    (R : Sa → Sb → Prop) : Prop :=
  LTS.IsBisim k.stepRel A B R

/-- `A` and `B` are `k`-equivalent: some `k`-equivalence relation relates their initial states.

Arguments:
* `k`: the equivalence.
* `A`, `B`: the two LTSs. -/
def rel (k : EquivalenceKind) (A : LTS Sa (LTSLabel E)) (B : LTS Sb (LTSLabel E)) : Prop :=
  ∃ R, k.IsRel A B R ∧ R A.I B.I

/-- `A` and `B` are `k`-equivalent iff some `k`-equivalence relation relates their initial states.

Proof: By definition. -/
theorem rel_iff {k : EquivalenceKind} {A : LTS Sa (LTSLabel E)} {B : LTS Sb (LTSLabel E)} :
    k.rel A B ↔ ∃ R, k.IsRel A B R ∧ R A.I B.I :=
  Iff.rfl

/-- `k.rel` is the generic equivalence with the answer of `k`, from the initial states.

Proof: By definition. -/
theorem rel_iff_equiv {k : EquivalenceKind} {A : LTS Sa (LTSLabel E)} {B : LTS Sb (LTSLabel E)} :
    k.rel A B ↔ LTS.Equiv k.stepRel A A.I B B.I :=
  Iff.rfl

/-- The strong, weak and Milner relations of `k` are those of file 2.

Proof: By definition. -/
theorem isRel_strong {A : LTS Sa (LTSLabel E)} {B : LTS Sb (LTSLabel E)} {R : Sa → Sb → Prop} :
    EquivalenceKind.strong.IsRel A B R ↔ LTS.IsStrongEquivalence A B R :=
  Iff.rfl

/-- The weak relation of `k`.

Proof: By definition. -/
theorem isRel_weak {A : LTS Sa (LTSLabel E)} {B : LTS Sb (LTSLabel E)} {R : Sa → Sb → Prop} :
    EquivalenceKind.weak.IsRel A B R ↔ LTS.IsEquivalence A B R :=
  Iff.rfl

/-- Milner's relation of `k`.

Proof: By definition. -/
theorem isRel_milner {A : LTS Sa (LTSLabel E)} {B : LTS Sb (LTSLabel E)} {R : Sa → Sb → Prop} :
    EquivalenceKind.milner.IsRel A B R ↔ LTS.IsEquivalenceHat A B R :=
  Iff.rfl

/-- Strong is the strongest.

Proof: `0 ≤ rank k`. -/
theorem strong_le (k : EquivalenceKind) : EquivalenceKind.strong ≤ k :=
  le_iff_rank.mpr (Nat.zero_le k.rank)

/-- Milner's is the weakest.

Proof: By cases. -/
theorem le_milner (k : EquivalenceKind) : k ≤ EquivalenceKind.milner := by
  cases k <;> decide

/-- The answers are monotone: a weaker equivalence has a larger answer (Lean's order on both
sides).

Arguments:
* `hk`: `k ≤ k'`.

Proof: By cases: `stepStrong_le_stepWeak`, `stepWeak_le_stepMilner`, `stepStrong_le_stepMilner`;
the other cases contradict `hk`. -/
theorem stepRel_mono {k k' : EquivalenceKind} (hk : k ≤ k') :
    (k.stepRel : LTS.StepRel.{u, v} (LTSLabel E)) ≤ k'.stepRel := by
  cases k <;> cases k'
  · exact fun _ _ _ _ h => h
  · exact LTS.stepStrong_le_stepWeak
  · exact LTS.stepStrong_le_stepMilner
  · exact absurd hk (by decide)
  · exact fun _ _ _ _ h => h
  · exact LTS.stepWeak_le_stepMilner
  · exact absurd hk (by decide)
  · exact absurd hk (by decide)
  · exact fun _ _ _ _ h => h

/-- `stepRel` is monotone for Lean's order.

Proof: `stepRel_mono`. -/
theorem stepRel_monotone :
    Monotone (stepRel : EquivalenceKind → LTS.StepRel.{u, v} (LTSLabel E)) :=
  fun _ _ hk => stepRel_mono hk

/-- A `k`-equivalence relation is a `k'`-equivalence relation for every weaker `k'`: strong → weak
→ Milner.

Arguments:
* `hk`: `k ≤ k'`.
* `h`: `R` is a `k`-equivalence relation.

Proof: The generic `LTS.IsBisim.mono`, with `stepRel_mono`. -/
theorem IsRel.mono {A : LTS Sa (LTSLabel E)} {B : LTS Sb (LTSLabel E)} {R : Sa → Sb → Prop}
    {k k' : EquivalenceKind} (hk : k ≤ k') (h : k.IsRel A B R) : k'.IsRel A B R :=
  LTS.IsBisim.mono (stepRel_mono hk) h

/-- Every implication of the order holds for the relations: if `k` is at least as strong as `k'`,
a `k`-equivalence relation is a `k'`-equivalence relation.

Arguments:
* `h`: `StrongerThan k k'`.
* `hR`: `R` is a `k`-equivalence relation.

Proof: By induction on Mathlib's `Relation.ReflTransGen`: the reflexive case is `hR`, and each
direct implication is `IsStrongEquivalence.toEquivalence` or `IsEquivalence.toHat`. -/
theorem IsRel.of_strongerThan {A : LTS Sa (LTSLabel E)} {B : LTS Sb (LTSLabel E)}
    {R : Sa → Sb → Prop} {k k' : EquivalenceKind} (h : StrongerThan k k') (hR : k.IsRel A B R) :
    k'.IsRel A B R := by
  induction h with
  | refl => exact hR
  | tail _ h ih =>
    cases h
    · exact LTS.IsStrongEquivalence.toEquivalence ih
    · exact LTS.IsEquivalence.toHat ih

/-- There is an order relation between strong, weak and Milner bisimulation: a partial order (in
the sense of Mathlib's `IsPartialOrder`) with strong below weak below Milner, along which every
relation of the stronger kind is one of the weaker kind.

Proof: `StrongerThan`, Mathlib's `Relation.ReflTransGen` of the direct implications, with
`IsRel.of_strongerThan`. -/
theorem exists_order :
    ∃ r : EquivalenceKind → EquivalenceKind → Prop, IsPartialOrder EquivalenceKind r ∧
      r .strong .weak ∧ r .weak .milner ∧ r .strong .milner ∧
      ∀ k k', r k k' → ∀ {Sa Sb : Type u} {E : Type v} (A : LTS Sa (LTSLabel E))
        (B : LTS Sb (LTSLabel E)) (R : Sa → Sb → Prop), k.IsRel A B R → k'.IsRel A B R :=
  ⟨StrongerThan, inferInstance, Relation.ReflTransGen.single Implies.strong_weak,
    Relation.ReflTransGen.single Implies.weak_milner,
    (Relation.ReflTransGen.single Implies.strong_weak).tail Implies.weak_milner,
    fun _ _ h _ _ _ _ _ _ hR => IsRel.of_strongerThan h hR⟩

/-- `k`-equivalent LTSs are `k'`-equivalent for every weaker `k'`.

Arguments:
* `hk`: `k ≤ k'`.
* `h`: `A` and `B` are `k`-equivalent.

Proof: The same relation, by `IsRel.mono`. -/
theorem rel.mono {k k' : EquivalenceKind} {A : LTS Sa (LTSLabel E)} {B : LTS Sb (LTSLabel E)}
    (hk : k ≤ k') (h : k.rel A B) : k'.rel A B := by
  obtain ⟨R, hR, hI⟩ := rel_iff.mp h
  exact rel_iff.mpr ⟨R, hR.mono hk, hI⟩

/-- Without `τ` steps on either side, the three equivalences are the same.

Arguments:
* `hA`, `hB`: neither LTS has a `τ` step.
* `k`: the equivalence.

Proof: `k` implies Milner's (`rel.mono`, `le_milner`), which is strong here
(`LTS.equivalenceHat.toStrong`); strong implies `k` (`rel.mono`, `strong_le`). -/
theorem rel_iff_strong_of_tauFree {A : LTS Sa (LTSLabel E)} {B : LTS Sb (LTSLabel E)}
    (hA : A.TauFree) (hB : B.TauFree) (k : EquivalenceKind) :
    k.rel A B ↔ EquivalenceKind.strong.rel A B :=
  ⟨fun h => LTS.equivalenceHat.toStrong hA hB (h.mono (le_milner k)),
   fun h => h.mono (strong_le k)⟩

/-- Strong is below weak.

Proof: `0 ≤ 1`. -/
theorem strong_le_weak : EquivalenceKind.strong ≤ EquivalenceKind.weak := by
  decide

/-- Weak is below Milner.

Proof: `1 ≤ 2`. -/
theorem weak_le_milner : EquivalenceKind.weak ≤ EquivalenceKind.milner := by
  decide

/-- Strong → weak → Milner as monotonicity: `k ↦ k.IsRel A B R` is monotone from Lean's order on
`EquivalenceKind` to Lean's order on `Prop` (implication).

Proof: `IsRel.mono`. -/
theorem isRel_monotone {A : LTS Sa (LTSLabel E)} {B : LTS Sb (LTSLabel E)} {R : Sa → Sb → Prop} :
    Monotone fun k : EquivalenceKind => k.IsRel A B R := by
  intro k k' hk h
  exact IsRel.mono hk h

/-- Strong → weak → Milner for bisimilarity, as monotonicity.

Proof: `rel.mono`. -/
theorem rel_monotone {A : LTS Sa (LTSLabel E)} {B : LTS Sb (LTSLabel E)} :
    Monotone fun k : EquivalenceKind => k.rel A B := by
  intro k k' hk h
  exact rel.mono hk h

/-! ### Simulations, one way

A `k`-simulation answers every step of one LTS in the other: by the same step (strong), by
`τ* l τ*` (weak), or in Milner's way, `τ` by `τ*` (Milner). A `k`-bisimulation is one relation
that is a `k`-simulation in both directions (`isRel_iff_isSim`). -/

/-- How a `k`-equivalence answers a step labelled `l`: the answer of `k` (`stepRel k`), the same
step (strong), a weak step `τ* l τ*` (weak), or Milner's weak step (Milner).

Arguments:
* `k`: the equivalence.
* `A`: the LTS that answers.
* the start state, the label and the end state. -/
def stepOf (k : EquivalenceKind) (A : LTS S (LTSLabel E)) : S → LTSLabel E → S → Prop :=
  k.stepRel.rel A

/-- An answer for a stronger equivalence is one for a weaker one.

Arguments:
* `hk`: `k ≤ k'`.
* `h`: the answer for `k`.

Proof: `stepRel_mono`. -/
theorem stepOf_mono {A : LTS S (LTSLabel E)} {s s' : S} {l : LTSLabel E} {k k' : EquivalenceKind}
    (hk : k ≤ k') (h : k.stepOf A s l s') : k'.stepOf A s l s' :=
  stepRel_mono hk A s l s' h

/-- `R` is a `k`-simulation of `A` by `B`: the generic one-way simulation `LTS.IsSimBy` with the
answer of `k`.

Arguments:
* `k`: the equivalence.
* `A`: the simulated LTS.
* `B`: the simulating LTS.
* `R`: the relation. -/
def IsSim (k : EquivalenceKind) (A : LTS Sa (LTSLabel E)) (B : LTS Sb (LTSLabel E))
    (R : Sa → Sb → Prop) : Prop :=
  LTS.IsSimBy k.stepRel A B R

/-- A strong simulation in this sense is `LTS.IsStrongSimulation`.

Proof: By definition. -/
theorem isSim_strong_iff {A : LTS Sa (LTSLabel E)} {B : LTS Sb (LTSLabel E)}
    {R : Sa → Sb → Prop} : IsSim .strong A B R ↔ LTS.IsStrongSimulation A B R :=
  Iff.rfl

/-- A `k`-simulation is a `k'`-simulation for every weaker `k'`.

Arguments:
* `hk`: `k ≤ k'`.
* `h`: the `k`-simulation.

Proof: The generic `LTS.IsSimBy.mono`, with `stepRel_mono`. -/
theorem IsSim.mono {A : LTS Sa (LTSLabel E)} {B : LTS Sb (LTSLabel E)} {R : Sa → Sb → Prop}
    {k k' : EquivalenceKind} (hk : k ≤ k') (h : k.IsSim A B R) : k'.IsSim A B R :=
  LTS.IsSimBy.mono (stepRel_mono hk) h

/-- Simulations are monotone in `k` for Lean's order.

Proof: `IsSim.mono`. -/
theorem isSim_monotone {A : LTS Sa (LTSLabel E)} {B : LTS Sb (LTSLabel E)} {R : Sa → Sb → Prop} :
    Monotone fun k : EquivalenceKind => k.IsSim A B R := by
  intro k k' hk h
  exact IsSim.mono hk h

/-- A `k`-bisimulation is one relation that is a `k`-simulation both ways: of `A` by `B`, and, read
backwards, of `B` by `A`.

Proof: The generic `LTS.isBisim_iff_isSimBy`. -/
theorem isRel_iff_isSim {k : EquivalenceKind} {A : LTS Sa (LTSLabel E)} {B : LTS Sb (LTSLabel E)}
    {R : Sa → Sb → Prop} : k.IsRel A B R ↔ k.IsSim A B R ∧ k.IsSim B A (fun b a => R a b) :=
  LTS.isBisim_iff_isSimBy

end EquivalenceKind


/-! ### 4.1 strong → weak → Milner in Lean's order on predicates and propositions

`≤` on `Prop` is implication, and on predicates it is pointwise, so "every strong bisimulation
relation is a weak one" is `IsStrongEquivalence A B ≤ IsEquivalence A B`, and the chain
strong → weak → Milner is `le_trans`. -/

namespace LTS

variable {Sa Sb : Type u} {E : Type v} {A : LTS Sa (LTSLabel E)} {B : LTS Sb (LTSLabel E)}

/-- Strong → weak, as `≤` of predicates on relations.

Proof: `IsStrongEquivalence.toEquivalence`. -/
theorem isStrongEquivalence_le_isEquivalence : IsStrongEquivalence A B ≤ IsEquivalence A B := by
  intro R h
  exact h.toEquivalence

/-- Weak → Milner, as `≤` of predicates on relations.

Proof: `IsEquivalence.toHat`. -/
theorem isEquivalence_le_isEquivalenceHat : IsEquivalence A B ≤ IsEquivalenceHat A B := by
  intro R h
  exact h.toHat

/-- Strong → Milner, by transitivity of Lean's order.

Proof: `le_trans` of the two steps. -/
theorem isStrongEquivalence_le_isEquivalenceHat : IsStrongEquivalence A B ≤ IsEquivalenceHat A B :=
  le_trans isStrongEquivalence_le_isEquivalence isEquivalence_le_isEquivalenceHat

/-- `A ∼ B ≤ A ≈ B` in `Prop`.

Proof: `strongEquivalence.toEquivalence`. -/
theorem strongEquivalence_le_equivalence : strongEquivalence A B ≤ equivalence A B := by
  intro h
  exact h.toEquivalence

/-- `A ≈ B ≤ A ≈̂ B` in `Prop`.

Proof: `equivalence.toHat`. -/
theorem equivalence_le_equivalenceHat : equivalence A B ≤ equivalenceHat A B := by
  intro h
  exact h.toHat

/-- `A ∼ B ≤ A ≈̂ B` in `Prop`, by transitivity of Lean's order.

Proof: `le_trans` of the two steps. -/
theorem strongEquivalence_le_equivalenceHat : strongEquivalence A B ≤ equivalenceHat A B :=
  le_trans strongEquivalence_le_equivalence equivalence_le_equivalenceHat

end LTS

/-! ## 5. Equivalence of each kind: the generic equivalence with its answer

`LTS.EquivalentVia k R A iA B iB` is the generic `LTS.EquivBy` of file 2 with the answer of `k`: one
relation `R` used both ways, the two LTSs and their two initial states. -/

section EquivalentVia

variable {Sa Sb : Type u} {E : Type v}

/-- `(A, iA)` and `(B, iB)` are `k`-equivalent through the relation `R`: the generic `LTS.EquivBy`
with the answer of `k`. The relation is used twice, the same, in both directions, and relates the
two initial states.

Arguments:
* `k`: the equivalence (strong, weak or Milner).
* `R`: the relation between the states of `A` and those of `B`.
* `A`, `iA`: the first LTS and its initial state.
* `B`, `iB`: the second LTS and its initial state. -/
def LTS.EquivalentVia (k : EquivalenceKind) (R : Sa → Sb → Prop) (A : LTS Sa (LTSLabel E))
    (iA : Sa) (B : LTS Sb (LTSLabel E)) (iB : Sb) : Prop :=
  LTS.EquivBy k.stepRel R A iA B iB

variable {k k' : EquivalenceKind} {R : Sa → Sb → Prop} {A : LTS Sa (LTSLabel E)} {iA : Sa}
  {B : LTS Sb (LTSLabel E)} {iB : Sb}

/-- `R` makes `(A, iA)` and `(B, iB)` `k`-equivalent iff it is a `k`-bisimulation relating `iA` and
`iB`.

Proof: By definition. -/
theorem LTS.equivalentVia_iff : LTS.EquivalentVia k R A iA B iB ↔ k.IsRel A B R ∧ R iA iB :=
  Iff.rfl

/-- `A` and `B` are `k`-equivalent iff some relation makes them equivalent from their initial
states.

Proof: By definition. -/
theorem EquivalenceKind.rel_iff_equivalentVia :
    k.rel A B ↔ ∃ R, LTS.EquivalentVia k R A A.I B B.I :=
  Iff.rfl

/-- Strong → weak → Milner for `EquivalentVia`, with the same relation and initial states.

Arguments:
* `hk`: `k ≤ k'`.
* `h`: `R` makes them `k`-equivalent.

Proof: The generic `LTS.EquivBy.mono`, with `stepRel_mono`. -/
theorem LTS.EquivalentVia.mono (hk : k ≤ k') (h : LTS.EquivalentVia k R A iA B iB) :
    LTS.EquivalentVia k' R A iA B iB :=
  LTS.EquivBy.mono (EquivalenceKind.stepRel_mono hk) h

/-- `EquivalentVia` is monotone in `k` for Lean's order.

Proof: `LTS.EquivalentVia.mono`. -/
theorem LTS.equivalentVia_monotone :
    Monotone fun k : EquivalenceKind => LTS.EquivalentVia k R A iA B iB := by
  intro k k' hk h
  exact LTS.EquivalentVia.mono hk h

/-- Read backwards, the same relation makes `(B, iB)` and `(A, iA)` equivalent.

Arguments:
* `h`: `R` makes `(A, iA)` and `(B, iB)` `k`-equivalent.

Proof: The generic `LTS.EquivBy.symm`. -/
theorem LTS.EquivalentVia.symm (h : LTS.EquivalentVia k R A iA B iB) :
    LTS.EquivalentVia k (fun b a => R a b) B iB A iA :=
  LTS.EquivBy.symm h

end EquivalentVia

/-! ## 6. Star's relations between modules -/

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
  | refl => exact ⟨s, Relation.ReflTransGen.refl, hφ⟩
  | tail _ hr ih =>
    obtain ⟨s₁, h₁, hφ₁⟩ := ih
    obtain ⟨s₂, h₂, hφ₂⟩ := hrule _ _ s₁ hr hφ₁
    exact ⟨s₂, Relation.ReflTransGen.trans h₁ h₂, hφ₂⟩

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
    exact ⟨c₁, c₃, hc₁, Relation.ReflTransGen.trans hcc hcc', b₂, hab', hbc₂⟩

/-- Star's `equivalence` of modules is symmetric.

Arguments:
* `h`: `A` and `B` are equivalent.

Proof: Swap the two simulations. -/
theorem equiv_symm {R₁ R₂ M : Type} {A : Bluespec.Module R₁ M} {B : Bluespec.Module R₂ M}
    (h : equivalence A B) : equivalence B A := by
  obtain ⟨h₁, h₂⟩ := h
  exact ⟨h₂, h₁⟩

/-- Star's `equivalence` of modules is transitive.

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

/-- A relation that every step of `stepA` keeps, up to steps of `stepB`, relates every state
reachable from a related state to something. `sim_rules_star` without the path on the right.

Arguments:
* `stepA`, `stepB`: the two step relations.
* `φ`: the relation.
* `hint`: every step of `stepA` keeps the relation.
* `h`: the path of `stepA` steps.
* `hφ`: its start is related.

Proof: By induction on the path. -/
theorem reach_related {S T : Type}
    (stepA : S → S → Prop) (stepB : T → T → Prop) (φ : S → T → Prop)
    (hint : ∀ i i' s, stepA i i' → φ i s →
      ∃ s', Relation.ReflTransGen stepB s s' ∧ φ i' s')
    {i i' : S} {s : T} (h : Relation.ReflTransGen stepA i i') (hφ : φ i s) :
    ∃ s', φ i' s' := by
  induction h with
  | refl => exact ⟨s, hφ⟩
  | tail _ hr ih =>
      obtain ⟨s₁, h₁⟩ := ih
      obtain ⟨s₂, -, h₂⟩ := hint _ _ s₁ hr h₁
      exact ⟨s₂, h₂⟩

end ReachingStar.Security
