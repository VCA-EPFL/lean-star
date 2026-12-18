import ReachingStar.NonInterference
import ReachingStar.SecurityPolicy

/-!
# File 8: the observer with a level

The observer at level `o` of the n-level lattice (file 1) sees, of each label `(id, σ)`, exactly what
the policy (file 3) gives a level `≤ o`.

1. **The observers at level `o`**, of type `Observer` (file 5):
   - `↓F` (`observerF`): nothing when `o` does not see the transition, otherwise the label masked
     on the seen side, return value included;
   - `↓T` (`observerT`): the same, but never the return value.
2. **The ORAAT semantics seen at level `o`**: through an observer and an index (`semAtWith`), and
   through `↓F` (`semF`, `semFAt`), for FNI. The timing view of TNI is on cycle-accurate (section
   3.1).
3. **The properties at level `o`**, each file 5's `NI` for the view `NPolicy.view Q o` (`F = ↓F`,
   `T = ↓T`, and the index `i` keeps the labels `l` with `low(l) ∨ idx(l) = i`). FNI is ORAAT with
   weak bisimulation through `↓F` (Definition 3); TNI is cycle-accurate with strong bisimulation
   through `↓T` lifted to cycles (Definition 4). Also on ORAAT through `↓F`: `FNIHat` (FI, Milner)
   and `TFNI` (FNTI, strong). For one observer and for all (`FNIN`, `TNIN`, …), with `NFI` (by
   overwriting) and `TFNI → FNI → FNIHat`. NI with both parts at level `o`: `FullNI` (FNI and TNI)
   and `FullNFI` (NFI and TNI), which agree when every index has an overwriting
   (`FullNI_iff_FullNFI`), and are file 5's `View.FullNI` of the view of `o` (`FullNI_iff_view`).
-/

open BluespecPrelude
open BluespecVerification

namespace ReachingStar.Security

open ReachingStar.Bluespec

/-! ## 1. The observers `↓F` and `↓T` at level `o` -/

namespace SecurityPolicy

variable {L M : Type} [LE L] [DecidableLE L]

/-- `↓F_{P,o}`, the functional observer at level `o`: nothing when `o` does not see the
transition; otherwise the label masked on the seen side, return value included.

Arguments:
* `P`: the policy.
* `o`: the level of the observer.
* the result: what the observer sees of a label. -/
def observerF (P : SecurityPolicy L M) (o : L) : Observer (Label M) (Label M) :=
  fun e => if (P e).trans ≤ o then some (P.mask .seen o true e) else none

/-- `↓T_{P,o}`, the timing observer at level `o`: nothing when `o` does not see the transition;
otherwise the label masked on the seen side, and never the return value. It sees which methods
are called, when, and with which visible arguments.

Arguments:
* `P`: the policy.
* `o`: the level of the observer.
* the result: what the observer sees of a label. -/
def observerT (P : SecurityPolicy L M) (o : L) : Observer (Label M) (Label M) :=
  fun e => if (P e).trans ≤ o then some (P.mask .seen o false e) else none

/-- `↓F_{P,o}` on LTS labels: what `observerF` sees of a label, `τ` when it sees nothing.

Arguments:
* `P`: the policy.
* `o`: the level of the observer.
* the result: maps a label to its projection. -/
def projectF (P : SecurityPolicy L M) (o : L) : LTSLabel (Label M) → LTSLabel (Label M) :=
  LTSLabel.observe (P.observerF o)

/-- `↓T_{P,o}` on LTS labels: what `observerT` sees of a label, `τ` when it sees nothing.

Arguments:
* `P`: the policy.
* `o`: the level of the observer.
* the result: maps a label to its projection. -/
def projectT (P : SecurityPolicy L M) (o : L) : LTSLabel (Label M) → LTSLabel (Label M) :=
  LTSLabel.observe (P.observerT o)

/-- `↓F` keeps `τ`.

Proof: By definition. -/
@[simp] theorem projectF_tau (P : SecurityPolicy L M) (o : L) : P.projectF o .τ = .τ := rfl

/-- `↓T` keeps `τ`.

Proof: By definition. -/
@[simp] theorem projectT_tau (P : SecurityPolicy L M) (o : L) : P.projectT o .τ = .τ := rfl

variable {P : SecurityPolicy L M} {o : L} {e : Label M}

/-- What `↓F` sees of a label whose transition `o` sees.

Arguments:
* `h`: `o` sees the transition.

Proof: The condition holds. -/
theorem observerF_of_trans_le (h : (P e).trans ≤ o) :
    P.observerF o e = some (P.mask .seen o true e) := by
  unfold observerF
  exact if_pos h

/-- `↓F` sees nothing of a label whose transition `o` does not see.

Arguments:
* `h`: `o` does not see the transition.

Proof: The condition fails. -/
theorem observerF_of_not (h : ¬ (P e).trans ≤ o) : P.observerF o e = none := by
  unfold observerF
  exact if_neg h

/-- What `↓T` sees of a label whose transition `o` sees.

Arguments:
* `h`: `o` sees the transition.

Proof: The condition holds. -/
theorem observerT_of_trans_le (h : (P e).trans ≤ o) :
    P.observerT o e = some (P.mask .seen o false e) := by
  unfold observerT
  exact if_pos h

/-- `↓T` sees nothing of a label whose transition `o` does not see.

Arguments:
* `h`: `o` does not see the transition.

Proof: The condition fails. -/
theorem observerT_of_not (h : ¬ (P e).trans ≤ o) : P.observerT o e = none := by
  unfold observerT
  exact if_neg h

/-- The projection `↓F` of a label whose transition `o` sees.

Proof: `observerF_of_trans_le`. -/
theorem projectF_of_trans_le (h : (P e).trans ≤ o) :
    P.projectF o (.vis e) = .vis (P.mask .seen o true e) :=
  congrArg LTSLabel.ofOption (observerF_of_trans_le h)

/-- A label whose transition `o` does not see projects to `τ` through `↓F`.

Proof: `observerF_of_not`. -/
theorem projectF_of_not (h : ¬ (P e).trans ≤ o) : P.projectF o (.vis e) = .τ :=
  congrArg LTSLabel.ofOption (observerF_of_not h)

/-- The projection `↓T` of a label whose transition `o` sees.

Proof: `observerT_of_trans_le`. -/
theorem projectT_of_trans_le (h : (P e).trans ≤ o) :
    P.projectT o (.vis e) = .vis (P.mask .seen o false e) :=
  congrArg LTSLabel.ofOption (observerT_of_trans_le h)

/-- A label whose transition `o` does not see projects to `τ` through `↓T`.

Proof: `observerT_of_not`. -/
theorem projectT_of_not (h : ¬ (P e).trans ≤ o) : P.projectT o (.vis e) = .τ :=
  congrArg LTSLabel.ofOption (observerT_of_not h)

/-- A label whose transition `o` sees is not hidden by `↓F`.

Arguments:
* `h`: `o` sees the transition.

Proof: Its projection is a visible label (`projectF_of_trans_le`). -/
theorem projectF_ne_tau (h : (P e).trans ≤ o) : P.projectF o (.vis e) ≠ .τ := by
  rw [projectF_of_trans_le h]
  intro h'
  cases h'

/-- A label whose transition `o` sees is not hidden by `↓T`.

Arguments:
* `h`: `o` sees the transition.

Proof: Its projection is a visible label (`projectT_of_trans_le`). -/
theorem projectT_ne_tau (h : (P e).trans ≤ o) : P.projectT o (.vis e) ≠ .τ := by
  rw [projectT_of_trans_le h]
  intro h'
  cases h'

end SecurityPolicy

/-! ## 2. The semantics seen at level `o` -/

section Semantics

variable {L R M : Type} {O I : Type*} [LE L] [DecidableLE L] [Zero I]

/-- `⟦M⟧^{P_i}_ORAAT` seen through `ob`: the transitions of `⟦M⟧_ORAAT` that are low for `o` or
whose hidden inputs have index `i` (`semKeep` with that filter).

Arguments:
* `P`: the policy, for the filter.
* `o`: the level of the observer.
* `ob`: the observer.
* `g`: the encoding of hidden inputs.
* `i`: the index.
* `m`: the module.
* `init`: the initial state. -/
noncomputable def semAtWith (P : SecurityPolicy L M) (o : L) (ob : Observer (Label M) O)
    (g : Label M → I) (i : I) (m : Module R M) (init : m.State) : LTS m.State (LTSLabel O) :=
  semKeep ob (fun l => P.low o l ∨ P.idxL o g l = i) m init

variable {P : SecurityPolicy L M} {o : L} {ob : Observer (Label M) O} {g : Label M → I} {i : I}
  {m : Module R M} {init s s' : m.State}

/-- A step of `semAtWith` comes from a step of `⟦M⟧_ORAAT` that passes the filter.

Proof: By definition. -/
theorem semAtWith_inv {l : LTSLabel O} (h : (semAtWith P o ob g i m init).Step s l s') :
    ∃ l₀, LTSLabel.observe ob l₀ = l ∧ (m.oraat init).Step s l₀ s' ∧
      (P.low o l₀ ∨ P.idxL o g l₀ = i) :=
  h

/-- A step of `⟦M⟧_ORAAT` that passes the filter is a step of `semAtWith`.

Proof: By definition. -/
theorem semAtWith_mk {l₀ : LTSLabel (Label M)} (h : (m.oraat init).Step s l₀ s')
    (hk : P.low o l₀ ∨ P.idxL o g l₀ = i) :
    (semAtWith P o ob g i m init).Step s (LTSLabel.observe ob l₀) s' :=
  ⟨l₀, rfl, h, hk⟩

/-- A rule step is a `τ` step of `semAtWith`: `τ` passes every filter.

Proof: `semAtWith_mk` with `low_P(τ)`. -/
theorem semAtWith_rule (h : m.getARule s s') : (semAtWith P o ob g i m init).Step s .τ s' :=
  semAtWith_mk (Module.oraat_tau_iff.mpr h) (Or.inl trivial)

/-- A method call that passes the filter is a step of `semAtWith`.

Proof: `semAtWith_mk`. -/
theorem semAtWith_vis {e : Label M} (h : m.getMethod s e s')
    (hk : P.low o (.vis e) ∨ P.idxL o g (.vis e) = i) :
    (semAtWith P o ob g i m init).Step s (LTSLabel.observe ob (.vis e)) s' :=
  semAtWith_mk (Module.oraat_vis_iff.mpr h) hk

/-- When `ob` sees something of every method call, a `τ` step of `semAtWith` is a rule step.

Arguments:
* `hP`: no method label looks internal to `ob`.
* `h`: the `τ` step.

Proof: `semKeep_tau_rule`. -/
theorem semAtWith_tau_rule (hP : ∀ e, LTSLabel.observe ob (.vis e) ≠ .τ)
    (h : (semAtWith P o ob g i m init).Step s .τ s') : m.getARule s s' :=
  semKeep_tau_rule hP h

/-- When `ob` sees something of every method call, a `τ*` path of `semAtWith` is a sequence of
rule steps.

Proof: `semKeep_tauStar_rules`. -/
theorem semAtWith_tauStar_rules (hP : ∀ e, LTSLabel.observe ob (.vis e) ≠ .τ)
    (h : (semAtWith P o ob g i m init).TauStar s s') : Relation.ReflTransGen m.getARule s s' :=
  semKeep_tauStar_rules hP h

end Semantics

/-! ### Through `↓F` -/

section Functional

variable {L R M : Type} [LE L] [DecidableLE L]

/-- `⟦M⟧^{P,o}_ORAAT`: the ORAAT semantics seen by `o` through `↓F`.

Arguments:
* `P`: the policy.
* `o`: the level of the observer.
* `m`: the module.
* `init`: the initial state. -/
noncomputable def semF (P : SecurityPolicy L M) (o : L) (m : Module R M)
    (init : m.State) : LTS m.State (LTSLabel (Label M)) :=
  semWith (P.observerF o) m init

/-- `⟦M⟧^{P,o}_{ORAAT,i}`: the transitions that are low for `o` or whose hidden inputs have index
`i`, through `↓F`.

Arguments:
* `P`: the policy.
* `o`: the level of the observer.
* `g`: the encoding of hidden inputs.
* `i`: the index.
* `m`: the module.
* `init`: the initial state. -/
noncomputable def semFAt {I : Type*} [Zero I] (P : SecurityPolicy L M) (o : L) (g : Label M → I)
    (i : I) (m : Module R M) (init : m.State) : LTS m.State (LTSLabel (Label M)) :=
  semAtWith P o (P.observerF o) g i m init

variable {P : SecurityPolicy L M} {o : L} {m : Module R M} {init s s' : m.State}

/-- A method call is a step of `⟦M⟧^{P,o}`.

Proof: `semWith_vis`. -/
theorem semF_vis {e : Label M} (h : m.getMethod s e s') :
    (semF P o m init).Step s (P.projectF o (.vis e)) s' :=
  semWith_vis h

/-- A rule step is a `τ` step of `⟦M⟧^{P,o}`.

Proof: `semWith_rule`. -/
theorem semF_tau (h : m.getARule s s') : (semF P o m init).Step s .τ s' :=
  semWith_rule (ob := P.observerF o) h

/-- Rule steps are `τ*` paths of `⟦M⟧^{P,o}`.

Proof: `semWith_tauStar`. -/
theorem semF_tauStar (h : Relation.ReflTransGen m.getARule s s') :
    (semF P o m init).TauStar s s' :=
  semWith_tauStar (ob := P.observerF o) h

/-- A rule step is a `τ` step of `⟦M⟧^{P,o}_i`.

Proof: `semAtWith_rule`. -/
theorem semFAt_tau {I : Type*} [Zero I] {g : Label M → I} {i : I} (h : m.getARule s s') :
    (semFAt P o g i m init).Step s .τ s' :=
  semAtWith_rule (ob := P.observerF o) h

/-- A method call that passes the filter is a step of `⟦M⟧^{P,o}_i`.

Proof: `semAtWith_vis`. -/
theorem semFAt_vis {I : Type*} [Zero I] {g : Label M → I} {i : I} {e : Label M}
    (h : m.getMethod s e s') (hk : P.low o (.vis e) ∨ P.idxL o g (.vis e) = i) :
    (semFAt P o g i m init).Step s (P.projectF o (.vis e)) s' :=
  semAtWith_vis h hk

/-- A step of `⟦M⟧^{P,o}` comes from a step of `⟦M⟧_ORAAT`.

Proof: By definition. -/
theorem semF_inv {l : LTSLabel (Label M)} (h : (semF P o m init).Step s l s') :
    ∃ l₀, P.projectF o l₀ = l ∧ (m.oraat init).Step s l₀ s' :=
  h

/-- A step of `⟦M⟧^{P,o}_i` comes from a step of `⟦M⟧_ORAAT` that passes the filter.

Proof: By definition. -/
theorem semFAt_inv {I : Type*} [Zero I] {g : Label M → I} {i : I} {l : LTSLabel (Label M)}
    (h : (semFAt P o g i m init).Step s l s') :
    ∃ l₀, P.projectF o l₀ = l ∧ (m.oraat init).Step s l₀ s' ∧ (P.low o l₀ ∨ P.idxL o g l₀ = i) :=
  h

/-- When `↓F` hides no method, a `τ*` path of `⟦M⟧^{P,o}_i` is a sequence of rule steps.

Arguments:
* `hP`: no method label projects to `τ`.
* `h`: the path.

Proof: `semAtWith_tauStar_rules`. -/
theorem semFAt_tauStar_rules {I : Type*} [Zero I] {g : Label M → I} {i : I}
    (hP : ∀ e, P.projectF o (.vis e) ≠ .τ) (h : (semFAt P o g i m init).TauStar s s') :
    Relation.ReflTransGen m.getARule s s' :=
  semAtWith_tauStar_rules (P := P) (o := o) (ob := P.observerF o) hP h

/-- `⟦M⟧^{P,o}` is `semWith` through `↓F`.

Proof: By definition. -/
theorem semF_eq_semWith (P : SecurityPolicy L M) (o : L) (m : Module R M) (init : m.State) :
    semF P o m init = semWith (P.observerF o) m init :=
  rfl

/-- `⟦M⟧^{P,o}_i` is `semAtWith` through `↓F`.

Proof: By definition. -/
theorem semFAt_eq_semAtWith {I : Type*} [Zero I] (P : SecurityPolicy L M) (o : L)
    (g : Label M → I) (i : I) (m : Module R M) (init : m.State) :
    semFAt P o g i m init = semAtWith P o (P.observerF o) g i m init :=
  rfl

/-- A step of `⟦M⟧_ORAAT` that passes the filter of `i` is a step of `⟦M⟧^{P,o}_i`, with its
projection.

Arguments:
* `h`: the step.
* `hk`: its label passes the filter.

Proof: `semAtWith_mk`. -/
theorem semFAt_step {I : Type*} [Zero I] {g : Label M → I} {i : I} {l : LTSLabel (Label M)}
    (h : (m.oraat init).Step s l s') (hk : P.low o l ∨ P.idxL o g l = i) :
    (semFAt P o g i m init).Step s (P.projectF o l) s' :=
  semAtWith_mk h hk

/-- Every step of `⟦M⟧^{P,o}_i` is a step of `⟦M⟧^{P,o}`.

Arguments:
* `h`: the step.

Proof: It comes from a step of `⟦M⟧_ORAAT` (`semFAt_inv`), which is a step of `⟦M⟧^{P,o}`
(`semWith_mk`). -/
theorem semFAt_sub {I : Type*} [Zero I] {g : Label M → I} {i : I} {l : LTSLabel (Label M)}
    (h : (semFAt P o g i m init).Step s l s') : (semF P o m init).Step s l s' := by
  obtain ⟨l₀, hl, hs, -⟩ := semFAt_inv h
  rw [← hl]
  exact semWith_mk (ob := P.observerF o) hs

/-- When `↓F` hides no method, a `τ` step of `⟦M⟧^{P,o}_i` is a rule step.

Arguments:
* `hP`: no method label projects to `τ`.
* `h`: the `τ` step.

Proof: `semKeep_tau_rule`. -/
theorem semFAt_tau_rule {I : Type*} [Zero I] {g : Label M → I} {i : I}
    (hP : ∀ e, P.projectF o (.vis e) ≠ .τ) (h : (semFAt P o g i m init).Step s .τ s') :
    m.getARule s s' :=
  semKeep_tau_rule (ob := P.observerF o) hP h

/-- The concretization `M_i`: the methods of `m` that pass the filter of index `i`, with the same
states and rules (`Module.restrict`).

Arguments:
* `P`: the policy.
* `o`: the level of the observer.
* `g`: the encoding of hidden inputs.
* `i`: the index.
* `m`: the module. -/
def concretize {I : Type*} [Zero I] (P : SecurityPolicy L M) (o : L) (g : Label M → I) (i : I)
    (m : Module R M) : Module R M :=
  m.restrict (fun l => P.low o l ∨ P.idxL o g l = i)

/-- `⟦M_i⟧^{P,o} = ⟦M⟧^{P,o}_i`.

Proof: `sem_restrict`; the filter keeps `τ`. -/
theorem semF_concretize {I : Type*} [Zero I] (P : SecurityPolicy L M) (o : L) (g : Label M → I)
    (i : I) (m : Module R M) (init : m.State) :
    semF P o (concretize P o g i m) init = semFAt P o g i m init :=
  sem_restrict (ob := P.observerF o) (m := m) (init := init)
    (kp := fun l => P.low o l ∨ P.idxL o g l = i) (Or.inl trivial)

/-- A step of the concretization `M_i` is a step of `M` that passes the filter of `i`.

Proof: `restrict_step`; the filter keeps `τ`. -/
theorem concretize_step {I : Type*} [Zero I] {g : Label M → I} {i : I} {l : LTSLabel (Label M)} :
    ((concretize P o g i m).oraat init).Step s l s' ↔
      (m.oraat init).Step s l s' ∧ (P.low o l ∨ P.idxL o g l = i) :=
  restrict_step (m := m) (init := init) (kp := fun l => P.low o l ∨ P.idxL o g l = i)
    (Or.inl trivial)

/-- `r` overwrites the hidden inputs of a label with those of index `i`, in a well-behaved way
(`IsOverwrite` for `↓F` and the filter of `i`).

Arguments:
* `P`: the policy.
* `o`: the level of the observer.
* `g`: the encoding of hidden inputs.
* `i`: the index.
* `m`: the module.
* `r`: the overwriting, a relation between labels. -/
def Fixes {I : Type*} [Zero I] (P : SecurityPolicy L M) (o : L) (g : Label M → I) (i : I)
    (m : Module R M) (r : Label M → Label M → Prop) : Prop :=
  IsOverwrite (P.observerF o) (fun l => P.low o l ∨ P.idxL o g l = i) m r

/-- Overwriting the hidden inputs gives `⟦M⟧^{P,o}_i`.

Arguments:
* `h`: `r` is a well-behaved overwriting at index `i`.
* `init`: the initial state.

Proof: `sem_overwrite`; the filter keeps `τ`. -/
theorem semF_overwrite {I : Type*} [Zero I] {g : Label M → I} {i : I}
    {r : Label M → Label M → Prop} (h : Fixes P o g i m r) (init : m.State) :
    semF P o (overwrite r m) init = semFAt P o g i m init :=
  sem_overwrite (ob := P.observerF o) (kp := fun l => P.low o l ∨ P.idxL o g l = i)
    (Or.inl trivial) h init

end Functional

/-! ## 3. The properties at level `o` -/

/-- The view of the observer `o`: `F = ↓F`, `T = ↓T`, and the index `i` keeps the labels that are
low for `o` or whose hidden inputs have index `i`.

Arguments:
* `Q`: the policy with its encoding of hidden inputs.
* `o`: the level of the observer. -/
@[reducible] def NPolicy.view {L M : Type} [LE L] [DecidableLE L] {I : L → Type*}
    [∀ o, Zero (I o)] (Q : NPolicy L I M) (o : L) : View (Label M) (I o) (Label M) where
  F := Q.P.observerF o
  T := Q.P.observerT o
  keep i l := Q.P.low o l ∨ Q.P.idxL o (Q.g o) l = i
  keep_tau _ := Or.inl trivial

section Properties

variable {L R M : Type} [LE L] [DecidableLE L] {I : L → Type*} [∀ o, Zero (I o)]

/-- FNI for the observer `o` (Definition 3): `FNI_P(M) ≜ ∀ i, ⟦M⟧^P_ORAAT ≈ ⟦M⟧^{P_i}_ORAAT`, file
5's `NI` of `⟦M⟧_ORAAT` for weak bisimulation, the labels `l↓F` and the transitions kept at `i`
(`low(l) ∨ idx(l) = i`).

Arguments:
* `Q`: the policy, with its encoding of hidden inputs.
* `o`: the level of the observer.
* `m`: the module.
* `init`: the initial state of both LTSs. -/
def FNI (Q : NPolicy L I M) (o : L) (m : Module R M) (init : m.State) : Prop :=
  NI .weak (Q.view o).F (Q.view o).keep (m.oraat init)

/-- n-level FNI: `FNI` for every observer.

Arguments:
* `Q`: the policy.
* `m`: the module.
* `init`: the initial state. -/
def FNIN (Q : NPolicy L I M) (m : Module R M) (init : m.State) : Prop :=
  ∀ o : L, FNI Q o m init

/-- FI (`FNIHat`) for `o`: `∀ i, ⟦M⟧^P_ORAAT ≈̂ ⟦M⟧^{P_i}_ORAAT`, file 5's `NI` of `⟦M⟧_ORAAT` for
Milner's equivalence and `↓F`; the number of internal steps is not observed at all.

Arguments:
* `Q`: the policy.
* `o`: the level of the observer.
* `m`: the module.
* `init`: the initial state. -/
def FNIHat (Q : NPolicy L I M) (o : L) (m : Module R M) (init : m.State) : Prop :=
  NI .milner (Q.view o).F (Q.view o).keep (m.oraat init)

/-- `FNIHat` for every observer.

Arguments:
* `Q`: the policy.
* `m`: the module.
* `init`: the initial state. -/
def FNIHatN (Q : NPolicy L I M) (m : Module R M) (init : m.State) : Prop :=
  ∀ o : L, FNIHat Q o m init

/-- FNTI (`TFNI`) for `o`: `∀ i, ⟦M⟧^P_ORAAT ∼ ⟦M⟧^{P_i}_ORAAT`, file 5's `NI` of `⟦M⟧_ORAAT`
for strong bisimulation and `↓F`: results seen and every rule step counted.

Arguments:
* `Q`: the policy.
* `o`: the level of the observer.
* `m`: the module.
* `init`: the initial state. -/
def TFNI (Q : NPolicy L I M) (o : L) (m : Module R M) (init : m.State) : Prop :=
  NI .strong (Q.view o).F (Q.view o).keep (m.oraat init)

/-- `TFNI` for every observer.

Arguments:
* `Q`: the policy.
* `m`: the module.
* `init`: the initial state. -/
def TFNIN (Q : NPolicy L I M) (m : Module R M) (init : m.State) : Prop :=
  ∀ o : L, TFNI Q o m init

/-- Non-interference by overwriting, for `o`: overwriting the hidden inputs with those of any index
cannot be told apart through `↓F`.

Arguments:
* `Q`: the policy.
* `o`: the level of the observer.
* `m`: the module.
* `init`: the initial state. -/
def NFI (Q : NPolicy L I M) (o : L) (m : Module R M) (init : m.State) : Prop :=
  ∀ (i : I o) (r : Label M → Label M → Prop), Fixes Q.P o (Q.g o) i m r →
    LTS.equivalence (semF Q.P o m init) (semF Q.P o (overwrite r m) init)

/-- `NFI` for every observer.

Arguments:
* `Q`: the policy.
* `m`: the module.
* `init`: the initial state. -/
def NFIN (Q : NPolicy L I M) (m : Module R M) (init : m.State) : Prop :=
  ∀ o : L, NFI Q o m init

/-- FNI through concretization: `M` is equivalent, through `↓F`, to each of its concretizations.

Proof: Rewrite with `semF_concretize`. -/
theorem FNI_iff_concretize (Q : NPolicy L I M) (o : L) (m : Module R M) (init : m.State) :
    FNI Q o m init ↔
      ∀ i : I o, LTS.equivalence (semF Q.P o m init)
        (semF Q.P o (concretize Q.P o (Q.g o) i m) init) := by
  constructor
  · intro h i
    rw [semF_concretize]
    exact h i
  · intro h i
    have hi := h i
    rw [semF_concretize] at hi
    exact hi

/-- FNI and NFI agree for `o` when every index has a well-behaved overwriting.

Arguments:
* `hr`: every index `i` has an overwriting.

Proof: By `semF_overwrite`, the LTS of an overwriting at `i` is `⟦M⟧^{P,o}_i`. -/
theorem FNI_iff_NFI (Q : NPolicy L I M) (o : L) (m : Module R M) (init : m.State)
    (hr : ∀ i, ∃ r, Fixes Q.P o (Q.g o) i m r) :
    FNI Q o m init ↔ NFI Q o m init := by
  constructor
  · intro h i r hf
    rw [semF_overwrite hf]
    exact h i
  · intro h i
    obtain ⟨r, hf⟩ := hr i
    have hi := h i r hf
    rw [semF_overwrite hf] at hi
    exact hi

/-- `FNIN` and `NFIN` agree when every observer and index has a well-behaved overwriting.

Proof: `FNI_iff_NFI` for every observer. -/
theorem FNIN_iff_NFIN (Q : NPolicy L I M) (m : Module R M) (init : m.State)
    (hr : ∀ o (i : I o), ∃ r, Fixes Q.P o (Q.g o) i m r) :
    FNIN Q m init ↔ NFIN Q m init :=
  ⟨fun h o => (FNI_iff_NFI Q o m init (hr o)).mp (h o),
   fun h o => (FNI_iff_NFI Q o m init (hr o)).mpr (h o)⟩

variable {Q : NPolicy L I M} {o : L} {m : Module R M} {init : m.State}

/-- `FNI` implies `FNIHat`.

Proof: `View.FNI.toHat`. -/
theorem FNI.toHat (h : FNI Q o m init) : FNIHat Q o m init :=
  View.FNI.toHat (V := Q.view o) (m := m) (init := init) h

/-- `TFNI` implies `FNI`.

Proof: `View.TFNI.toFNI`. -/
theorem TFNI.toFNI (h : TFNI Q o m init) : FNI Q o m init :=
  View.TFNI.toFNI (V := Q.view o) (m := m) (init := init) h

/-- `TFNIN` implies `FNIN`.

Proof: `TFNI.toFNI` for every observer. -/
theorem TFNIN.toFNIN (h : TFNIN Q m init) : FNIN Q m init :=
  fun o => (h o).toFNI

/-- A module whose every step is low for `o` is `TFNI` for `o`: every step passes every filter.

Arguments:
* `hlow`: every step of `⟦M⟧_ORAAT` is low for `o`.

Proof: `View.TFNI_of_keep`. -/
theorem TFNI_of_low (hlow : ∀ {s s' : m.State} {l : LTSLabel (Label M)},
      (m.oraat init).Step s l s' → Q.P.low o l) :
    TFNI Q o m init :=
  View.TFNI_of_keep (V := Q.view o) (m := m) (init := init) (fun hs _ => Or.inl (hlow hs))

/-- FNI is preserved by equality of modules and of their initial states.

Proof: Substitute. -/
theorem FNI_transport {m' : Module R M} (h : m = m') {init' : m'.State} (hi : HEq init init')
    (hF : FNI Q o m init) : FNI Q o m' init' := by
  subst h
  have he := eq_of_heq hi
  subst he
  exact hF

/-- A label that is low for `o` is kept at every index.

Arguments:
* `i`: the index.
* `h`: the label is low.

Proof: The first disjunct of the filter. -/
theorem NPolicy.keep_of_isLow (Q : NPolicy L I M) {o : L} {e : Label M} (i : I o)
    (h : Q.P.IsLow o e) : (Q.view o).keep i (.vis e) :=
  Or.inl h

/-- A label whose inputs `o` all sees is kept at the index `0`.

Arguments:
* `h`: `o` sees every input of the label.

Proof: Its index is `0` (`idx_of_not_hasHighInput`). -/
theorem NPolicy.keep_zero_of_not_hasHighInput (Q : NPolicy L I M) {o : L} {e : Label M}
    (h : ¬ Q.P.HasHighInput o e) : (Q.view o).keep 0 (.vis e) :=
  Or.inr (SecurityPolicy.idx_of_not_hasHighInput Q.P o (Q.g o) h)

end Properties

/-! ### `↓F` determines `↓T`

`↓T` sees part of what `↓F` sees: the same label with the return value masked. So two labels that
`↓F` sees the same of, `↓T` sees the same of, when labels of the same method have the same return
type (`SecurityPolicy.projectT_congr`). -/

section Together

variable {L R M : Type} [LE L] [DecidableLE L] {I : L → Type*} [∀ o, Zero (I o)]

/-- `↓T` is determined by `↓F`: two labels that `↓F` sees the same of, `↓T` sees the same of, when
two visible labels with the same name have the same return type.

Arguments:
* `hV`: if `l₀` and `l₁` are visible labels with the same name, they have the same return type.
* `h`: `↓F` sees the same of `l₁` and `l₀`.

Proof: By cases on the labels and on whether `o` sees their transitions.
* `τ` and unseen transitions are `τ` in both views, and a seen transition is visible in both, so
  `↓F` never confuses the two kinds.
* Two seen transitions: `↓F` gives the same mask; masking the return value as well keeps them
  equal (`SecurityPolicy.mask_hide_ret`). -/
theorem SecurityPolicy.projectT_congr {P : SecurityPolicy L M} {o : L}
    {l₀ l₁ : LTSLabel (Label M)}
    (hV : ∀ e₀ e₁, l₀ = .vis e₀ → l₁ = .vis e₁ → e₁.name = e₀.name →
      e₁.footprint.V = e₀.footprint.V)
    (h : P.projectF o l₁ = P.projectF o l₀) : P.projectT o l₁ = P.projectT o l₀ := by
  cases l₀ with
  | τ =>
    cases l₁ with
    | τ => rfl
    | vis e₁ =>
      by_cases h₁ : (P e₁).trans ≤ o
      · rw [SecurityPolicy.projectF_tau, SecurityPolicy.projectF_of_trans_le h₁] at h
        cases h
      · rw [SecurityPolicy.projectT_tau, SecurityPolicy.projectT_of_not h₁]
  | vis e₀ =>
    cases l₁ with
    | τ =>
      by_cases h₀ : (P e₀).trans ≤ o
      · rw [SecurityPolicy.projectF_tau, SecurityPolicy.projectF_of_trans_le h₀] at h
        cases h
      · rw [SecurityPolicy.projectT_tau, SecurityPolicy.projectT_of_not h₀]
    | vis e₁ =>
      by_cases h₀ : (P e₀).trans ≤ o <;> by_cases h₁ : (P e₁).trans ≤ o
      · rw [SecurityPolicy.projectF_of_trans_le h₀, SecurityPolicy.projectF_of_trans_le h₁] at h
        rw [SecurityPolicy.projectT_of_trans_le h₀, SecurityPolicy.projectT_of_trans_le h₁]
        have hm := LTSLabel.vis.inj h
        exact congrArg LTSLabel.vis
          (SecurityPolicy.mask_hide_ret (hV e₀ e₁ rfl rfl (congrArg Event.name hm :)) hm)
      · rw [SecurityPolicy.projectF_of_trans_le h₀, SecurityPolicy.projectF_of_not h₁] at h
        cases h
      · rw [SecurityPolicy.projectF_of_not h₀, SecurityPolicy.projectF_of_trans_le h₁] at h
        cases h
      · rw [SecurityPolicy.projectT_of_not h₀, SecurityPolicy.projectT_of_not h₁]

end Together

/-! ### 3.1 TNI: the cycle-accurate semantics

TNI at `o` (Definition 4) is file 5's `NI` of `⟦M⟧_{S,CA}` for strong bisimulation and the view of
`o` lifted to cycles (`View.cycle`, file 5): of each cycle `↓T` sees the list of what it sees of
the calls, and a cycle `ℓ` is kept at `i` when `low(l) ∨ idx(l) = i` for every `l ∈ ℓ`. -/

section CycleAccurate

variable {L R M : Type} [LE L] [DecidableLE L] {I : L → Type*} [∀ o, Zero (I o)]

/-- TNI for the observer `o` and the schedule `S` (Definition 4):
`TNI_{P,S}(M) ≜ ∀ i, ⟦M⟧^P_{S,CA} ∼ ⟦M⟧^{P_i}_{S,CA}`, file 5's `NI` of `⟦M⟧_{S,CA}` for strong
bisimulation, the labels `ℓ↓T` (hidden inputs and return values removed) and the transitions kept at
`i` (`∀ l ∈ ℓ, low(l) ∨ idx(l) = i`): every cycle, and what `↓T` sees of its calls, must match.

Arguments:
* `Q`: the policy.
* `o`: the level of the observer.
* `sched`: the schedule.
* `m`: the module.
* `init`: the initial state. -/
def TNI (Q : NPolicy L I M) (o : L) (sched : Schedule R M) (m : Module R M) (init : m.State) :
    Prop :=
  NI .strong (Q.view o).cycle.T (Q.view o).cycle.keep (m.ca sched init)

/-- `TNI` for every observer.

Arguments:
* `Q`: the policy.
* `sched`: the schedule.
* `m`: the module.
* `init`: the initial state. -/
def TNIN (Q : NPolicy L I M) (sched : Schedule R M) (m : Module R M) (init : m.State) : Prop :=
  ∀ o : L, TNI Q o sched m init

variable {Q : NPolicy L I M} {o : L} {sched : Schedule R M} {m : Module R M} {init : m.State}

/-- `TNI` from a relation that matches every transition through `↓T` at every index (file 5's
`StepBisim`), for every schedule.

Arguments:
* `h`: at every index `i`, `rel` matches every transition through `↓T`, kept at `i`.
* `hI`: `rel` relates the initial state to itself.

Proof: File 5's `NI_ca_of_stepBisim`. -/
theorem TNI_of_stepBisim {rel : m.State → m.State → Prop}
    (h : ∀ i, StepBisim m (Q.view o).T ((Q.view o).keep i) rel) (hI : rel init init) :
    TNI Q o sched m init :=
  NI_ca_of_stepBisim h hI

/-- `TNI` is preserved by equality of modules and of their initial states.

Proof: Substitute. -/
theorem TNI_transport {m' : Module R M} (h : m = m') {init' : m'.State} (hi : HEq init init')
    (hT : TNI Q o sched m init) : TNI Q o sched m' init' := by
  subst h
  have he := eq_of_heq hi
  subst he
  exact hT

end CycleAccurate

/-! ### 3.2 NI with both parts at level `o`: NFI and NTI

FNI (ORAAT, weak, Definition 3) and TNI (cycle-accurate, strong, Definition 4) for the observer
`o`, and the same with NFI for the functional part. -/

section Both

variable {L R M : Type} [LE L] [DecidableLE L] {I : L → Type*} [∀ o, Zero (I o)]

/-- NI with both parts for the observer `o`: FNI in the ORAAT semantics and NTI in the
cycle-accurate semantics with schedule `sched`.

Arguments:
* `Q`: the policy, with its encoding of hidden inputs.
* `o`: the level of the observer.
* `sched`: the schedule: the rules and methods, in the order they are tried in a cycle.
* `m`: the module.
* `init`: the initial state. -/
def FullNI (Q : NPolicy L I M) (o : L) (sched : Schedule R M) (m : Module R M) (init : m.State) : Prop :=
  FNI Q o m init ∧ TNI Q o sched m init

/-- NI with both parts for the observer `o`, the functional part by overwriting: NFI and NTI.

Arguments:
* `Q`: the policy.
* `o`: the level of the observer.
* `sched`: the schedule.
* `m`: the module.
* `init`: the initial state. -/
def FullNFI (Q : NPolicy L I M) (o : L) (sched : Schedule R M) (m : Module R M) (init : m.State) :
    Prop :=
  NFI Q o m init ∧ TNI Q o sched m init

/-- `FullNI` for every observer.

Arguments:
* `Q`: the policy.
* `sched`: the schedule.
* `m`: the module.
* `init`: the initial state. -/
def FullNIN (Q : NPolicy L I M) (sched : Schedule R M) (m : Module R M) (init : m.State) : Prop :=
  ∀ o : L, FullNI Q o sched m init

variable {Q : NPolicy L I M} {o : L} {sched : Schedule R M} {m : Module R M} {init : m.State}

/-- `FullNI` at level `o` is file 5's `View.FullNI` of the view of `o`.

Proof: By definition. -/
theorem FullNI_iff_view : FullNI Q o sched m init ↔ (Q.view o).FullNI sched m init :=
  Iff.rfl

/-- `FullNI` and `FullNFI` agree for `o` when every index has a well-behaved overwriting.

Arguments:
* `hr`: every index `i` has an overwriting.

Proof: `FNI_iff_NFI` on the functional part; the timing part is the same. -/
theorem FullNI_iff_FullNFI (hr : ∀ i, ∃ r, Fixes Q.P o (Q.g o) i m r) :
    FullNI Q o sched m init ↔ FullNFI Q o sched m init :=
  ⟨fun h => ⟨(FNI_iff_NFI Q o m init hr).mp h.1, h.2⟩,
   fun h => ⟨(FNI_iff_NFI Q o m init hr).mpr h.1, h.2⟩⟩

/-- The functional part of `FullNI`.

Proof: The first component. -/
theorem FullNI.toFNI (h : FullNI Q o sched m init) : FNI Q o m init :=
  h.1

/-- The functional part of `FullNI`, up to Milner's equivalence.

Proof: `FNI.toHat` on the first component. -/
theorem FullNI.toFNIHat (h : FullNI Q o sched m init) : FNIHat Q o m init :=
  FNI.toHat h.1

/-- The timing part of `FullNI`: NTI.

Proof: The second component. -/
theorem FullNI.toTNI (h : FullNI Q o sched m init) : TNI Q o sched m init :=
  h.2

/-- FNTI in the ORAAT semantics and NTI in the cycle-accurate one give `FullNI`.

Arguments:
* `hF`: FNTI in the ORAAT semantics.
* `hT`: NTI in the cycle-accurate semantics.

Proof: `TFNI.toFNI` for the functional part. -/
theorem FullNI_of_TFNI (hF : TFNI Q o m init) (hT : TNI Q o sched m init) :
    FullNI Q o sched m init :=
  ⟨TFNI.toFNI hF, hT⟩

end Both

end ReachingStar.Security
