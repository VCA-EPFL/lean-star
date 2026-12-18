import ReachingStar.LTS

/-!
# File 4: the semantics of a module

A semantics turns a module into an LTS: it takes the LTS of the module's own steps and applies a
**filter on the labels**, which decides what each step shows (a visible label) and what it hides
(`τ`). ORAAT and cycle-accurate are two examples.

1. **The steps of a module**, before any filter: a step fires a rule `r` of the module, or calls
   a method `n` with a footprint `fp` (labels `MethodOrRule`, from `Star.Bluespec.Basic`), from an
   initial state (`Module.rawLTS`).
2. **A semantics** (`Semantics R M`): the raw labels `Raw`, the LTS of every module and initial state
   on them (`base`), the visible labels `Λ`, and the filter `filter : Raw → LTSLabel Λ`. Its LTS is
   the base LTS relabelled by the filter (`Semantics.lts`, file 2's `LTS.relabel`).
   `Semantics.TauFree`: no internal step.
3. **ORAAT** (`Semantics.oraat`): the base is `Module.rawLTS` (one rule or one method at a time), and
   the filter hides every rule (`τ`) and shows every call (`oraatFilter`). Its LTS is `⟦M⟧_ORAAT`
   (`Module.oraat`, `(S, L, T_M ∪ T_R, I)`: `Module.oraat_T`), with `Module.oraat_tau_iff` and
   `Module.oraat_vis_iff`. With action methods, value methods and rules (`MethodKind`,
   `⟨M⟩.AMs`, `⟨M⟩.VMs`, `⟨M⟩.Rs`): `⟦M⟧_ORAAT ≜ (⟨M⟩.St, L_AM ∪ L_VM ∪ {τ}, T_AM ∪ T_VM ∪ T_R,
   ⟨M⟩.Init)` (`Module.oraatOfKinds`, `Module.oraatLabels`, `Module.transAM`, `Module.transVM`,
   `Module.transR`), a value method going from `st` to `st`; it is `Module.oraat` when the value
   methods keep the state (`Module.oraat_eq_oraatOfKinds`).
4. **Cycle-accurate** (`Semantics.ca sched`), parameterized by a schedule (`Schedule`: a list of
   transition identifiers, `TransId`: rules and methods). The evaluation relation `Log` is a
   five-way relation: the state at the beginning of the cycle, the transitions taken in the cycle,
   the rules and methods of the schedule that remain, the labels of the taken transitions, and the
   resulting state. `Step_S st ℓ st'` is `Log_S st ℓ⁺ [] ℓ st'` (`Module.cycleStep`). The base is
   one clock cycle a step (`Module.cycle sched`, labelled with the labels of the cycle); the filter
   shows every cycle (`LTSLabel.vis`), so there is no `τ` step (`Semantics.ca_tauFree`). Every cycle
   is a run of `⟦M⟧_ORAAT` with the same calls (`log_trace`, `Module.cycle_trace`,
   `Module.ca_trace`), and a schedule of rules only runs them in order (`runRules_cycleStep`).
5. **Relations between two modules**, on their ORAAT semantics (file 2's relations): each takes the
   equivalence, the two modules and their initial states (`Module.IsEquivalence k m₁ i₁ m₂ i₂ R`,
   `Module.equivalent k m₁ i₁ m₂ i₂`, `Module.equivalent_iff_equivalentVia`).

Non-interference (file 5) is defined for any semantics.
-/

open BluespecPrelude
open BluespecVerification

namespace ReachingStar.Security

open ReachingStar.Bluespec

/-! ## 1. The steps of a module, before any filter -/

/-- The step of `m` a label stands for: the rule `r` fires, or the method `n` runs with the
footprint `fp`.

Arguments:
* `m`: the module.
* the label, the start state and the end state. -/
def _root_.ReachingStar.Bluespec.Module.stepOf {R M : Type} (m : Module R M) :
    MethodOrRule R M → m.State → m.State → Prop
  | .rule r => m.rules r
  | .method n fp => m.methods n fp

/-- The LTS of the steps of `m`, directly from its rules and methods: the rule `r` fires, or the
method `n` runs with the footprint `fp`, from the initial state `init`. A `Module` has no single
initial state of its own, so `init` is an argument.

Arguments:
* `m`: the module.
* `init`: the initial state. -/
def _root_.ReachingStar.Bluespec.Module.rawLTS {R M : Type} (m : Module R M) (init : m.State) :
    LTS m.State (MethodOrRule R M) where
  T := {t | m.stepOf t.2.1 t.1 t.2.2}
  I := init

/-- A rule step of `Module.rawLTS` is a firing of the rule.

Proof: By definition. -/
theorem _root_.ReachingStar.Bluespec.Module.rawLTS_rule {R M : Type} {m : Module R M}
    {init s s' : m.State} {r : R} :
    (m.rawLTS init).Step s (MethodOrRule.rule r) s' ↔ m.getRule r s s' :=
  Iff.rfl

/-- A method step of `Module.rawLTS` is a call of the method.

Proof: By definition. -/
theorem _root_.ReachingStar.Bluespec.Module.rawLTS_method {R M : Type} {m : Module R M}
    {init s s' : m.State} {e : Label M} :
    (m.rawLTS init).Step s (MethodOrRule.method e.name e.footprint) s' ↔ m.getMethod s e s' :=
  Iff.rfl

/-! ## 2. A semantics: the LTS of a module with a filter on its labels -/

/-- A semantics of the modules with rule names `R` and method names `M`: for every module and
initial state an LTS with labels `Raw`, and a filter that shows a raw label as a visible label of
`Λ` or hides it as `τ`. The LTS of the semantics is the base LTS relabelled by the filter
(`Semantics.lts`).

Arguments:
* `R`, `M`: the rule names and method names. -/
structure Semantics.{u, v} (R M : Type) where
  /-- The labels of the base LTS, before the filter. -/
  Raw : Type u
  /-- The base LTS of a module from an initial state, on the module's states. -/
  base : (m : Module R M) → m.State → LTS m.State Raw
  /-- The visible labels. -/
  Λ : Type v
  /-- The filter on labels: what a raw label shows, `τ` when it is hidden. -/
  filter : Raw → LTSLabel Λ

/-- The LTS of the semantics `σ` for the module `m` from `init`: its base LTS, relabelled by the
filter.

Arguments:
* `σ`: the semantics.
* `m`: the module.
* `init`: the initial state. -/
def Semantics.lts {R M : Type} (σ : Semantics R M) (m : Module R M) (init : m.State) :
    LTS m.State (LTSLabel σ.Λ) :=
  (σ.base m init).relabel σ.filter

/-- A step of the semantics is a step of the base LTS whose label the filter turns into `l`.

Proof: By definition. -/
theorem Semantics.lts_step {R M : Type} {σ : Semantics R M} {m : Module R M} {init s s' : m.State}
    {l : LTSLabel σ.Λ} :
    (σ.lts m init).Step s l s' ↔ ∃ r, σ.filter r = l ∧ (σ.base m init).Step s r s' :=
  Iff.rfl

/-- A semantics has no internal step: every step of every module is visible.

Arguments:
* `σ`: the semantics. -/
def Semantics.TauFree {R M : Type} (σ : Semantics R M) : Prop :=
  ∀ (m : Module R M) (init : m.State), (σ.lts m init).TauFree

/-- A filter that hides nothing gives a semantics with no internal step.

Arguments:
* `h`: the filter never gives `τ`.

Proof: A `τ` step would come from a raw label the filter hides. -/
theorem Semantics.tauFree_of_filter {R M : Type} {σ : Semantics R M}
    (h : ∀ r, σ.filter r ≠ .τ) : σ.TauFree := by
  intro m init s s' hs
  obtain ⟨r, hr, -⟩ := Semantics.lts_step.mp hs
  exact h r hr

/-! ## 3. ORAAT: rules hidden, calls shown -/

/-- The ORAAT filter: the firing of a rule is hidden (`τ`), a call is shown as its label.

Arguments:
* the event. -/
def oraatFilter {R M : Type} : MethodOrRule R M → LTSLabel (Label M)
  | .rule _ => .τ
  | .method n fp => .vis ⟨n, fp⟩

/-- The ORAAT semantics: the steps of the module, one rule or one method at a time, through the
ORAAT filter.

Arguments:
* `R`, `M`: the rule names and method names. -/
def Semantics.oraat {R M : Type} : Semantics R M where
  Raw := MethodOrRule R M
  base m init := m.rawLTS init
  Λ := Label M
  filter := oraatFilter

/-- `⟦M⟧_ORAAT ≜ (S, L, T_M ∪ T_R, I)`: the LTS of the ORAAT semantics, one rule or one method at a
time (`Module.oraat_T`). A `Module` has no initial state of its own, so `init` is an argument.

Arguments:
* `R`, `M`: the rule names and method names of the module.
* `m`: the module.
* `init`: the initial state `I`. -/
def _root_.ReachingStar.Bluespec.Module.oraat {R M : Type} (m : Module R M)
    (init : m.State) : LTS m.State (LTSLabel (Label M)) :=
  (Semantics.oraat : Semantics R M).lts m init

/-- The LTS of `Semantics.oraat` is `⟦M⟧_ORAAT`.

Proof: By definition. -/
theorem Semantics.oraat_lts {R M : Type} {m : Module R M} {init : m.State} :
    (Semantics.oraat : Semantics R M).lts m init = m.oraat init :=
  rfl

/-- `T_M`: a method call `(id, σ)` of `m` is a visible transition.

Arguments:
* `R`, `M`: the rule names and method names of the module.
* `m`: the module. -/
def _root_.ReachingStar.Bluespec.Module.methodTransitions {R M : Type} (m : Module R M) :
    Set (m.State × LTSLabel (Label M) × m.State) :=
  {t | ∃ s e s', m.getMethod s e s' ∧ t = (s, .vis e, s')}

/-- `T_R`: firing a rule of `m` is a `τ` transition.

Arguments:
* `R`, `M`: the rule names and method names of the module.
* `m`: the module. -/
def _root_.ReachingStar.Bluespec.Module.ruleTransitions {R M : Type} (m : Module R M) :
    Set (m.State × LTSLabel (Label M) × m.State) :=
  {t | ∃ s s', m.getARule s s' ∧ t = (s, .τ, s')}

/-- A `τ` step of `⟦M⟧_ORAAT` is exactly the firing of a rule of `M`.

Arguments:
* `m`: the module.
* `init`: the initial state.
* `s`, `s'`: the start and end states.

Proof: The filter hides exactly the rules. -/
theorem _root_.ReachingStar.Bluespec.Module.oraat_tau_iff {R M : Type} {m : Module R M}
    {init s s' : m.State} :
    (m.oraat init).Step s .τ s' ↔ m.getARule s s' := by
  constructor
  · rintro ⟨ev, hl, hs⟩
    cases ev with
    | rule r => exact ⟨r, hs⟩
    | method n fp => cases hl
  · rintro ⟨r, hr⟩
    exact ⟨MethodOrRule.rule r, rfl, hr⟩

/-- A visible step of `⟦M⟧_ORAAT` is exactly a call of the method of `M` with that label.

Arguments:
* `m`: the module.
* `init`: the initial state.
* `s`, `s'`: the start and end states.
* `e`: the label.

Proof: The filter shows exactly the calls, each as its own label. -/
theorem _root_.ReachingStar.Bluespec.Module.oraat_vis_iff {R M : Type} {m : Module R M}
    {init s s' : m.State} {e : Label M} :
    (m.oraat init).Step s (.vis e) s' ↔ m.getMethod s e s' := by
  constructor
  · rintro ⟨ev, hl, hs⟩
    cases ev with
    | rule r => cases hl
    | method n fp =>
      cases hl
      exact hs
  · intro h
    exact ⟨MethodOrRule.method e.name e.footprint, rfl, h⟩

/-- The transitions of `⟦M⟧_ORAAT` are `T_M ∪ T_R`.

Proof: By cases on the label, with `Module.oraat_tau_iff` and `Module.oraat_vis_iff`. -/
theorem _root_.ReachingStar.Bluespec.Module.oraat_T {R M : Type} {m : Module R M}
    {init : m.State} : (m.oraat init).T = m.methodTransitions ∪ m.ruleTransitions := by
  ext ⟨s, l, s'⟩
  cases l with
  | τ =>
    constructor
    · intro h
      exact Or.inr ⟨s, s', Module.oraat_tau_iff.mp h, rfl⟩
    · rintro (⟨_, _, _, -, h⟩ | ⟨_, _, hr, h⟩)
      · cases h
      · cases h
        exact Module.oraat_tau_iff.mpr hr
  | vis e =>
    constructor
    · intro h
      exact Or.inl ⟨s, e, s', Module.oraat_vis_iff.mp h, rfl⟩
    · rintro (⟨_, _, _, hm, h⟩ | ⟨_, _, -, h⟩)
      · cases h
        exact Module.oraat_vis_iff.mpr hm
      · cases h

/-! ### `⟦M⟧_ORAAT` with action methods, value methods and rules

The module as `⟨M⟩`: its states, its action methods `⟨M⟩.AMs` (`(st, am, arg, st')`: the method
changes the state and returns `()`), its value methods `⟨M⟩.VMs` (`(st, vm, arg, ret)`: the method
returns `ret` and keeps the state) and its rules `⟨M⟩.Rs` (`(st, r, st')`). Which method is an action
method and which a value method is given by `κ : M → MethodKind`. A label `(id, arg, ret)` is a
label of file 2 (`Label M`: the method name, and the footprint with the arguments and the return
value; an action method returns `()`). Then

  `⟦M⟧_ORAAT ≜ (⟨M⟩.St, L_AM ∪ L_VM ∪ {τ}, T_AM ∪ T_VM ∪ T_R, ⟨M⟩.Init)`

with `L_AM`, `L_VM` (`Module.labelsAM`, `Module.labelsVM`, `Module.oraatLabels`) and `T_AM`, `T_VM`,
`T_R` (`Module.transAM`, `Module.transVM`, `Module.transR`) as in the definition: a value method is
a step from `st` to `st` itself. `Module.oraatOfKinds κ init` is this LTS; its labels are in
`L_AM ∪ L_VM ∪ {τ}` (`Module.oraatOfKinds_label_mem`). When the value methods keep the state
(`Module.KeepsState κ`), it is `Module.oraat` (`Module.oraat_eq_oraatOfKinds`), so every result on
`⟦M⟧_ORAAT` holds for it. -/

/-- The kind of a method: an action method changes the state and returns `()`; a value method
returns a value and keeps the state. -/
inductive MethodKind where
  /-- An action method. -/
  | action
  /-- A value method. -/
  | value
  deriving DecidableEq

/-- `⟨M⟩.AMs`: the steps `(st, am, arg, st')` of the action methods; the label holds `am`, the
arguments and the return value `()`.

Arguments:
* `m`: the module.
* `κ`: the kind of each method. -/
def _root_.ReachingStar.Bluespec.Module.AMs {R M : Type} (m : Module R M) (κ : M → MethodKind) :
    Set (m.State × Label M × m.State) :=
  {t | κ t.2.1.name = .action ∧ m.getMethod t.1 t.2.1 t.2.2}

/-- `⟨M⟩.VMs`: the steps `(st, vm, arg, ret)` of the value methods; the label holds `vm`, the
arguments and `ret`.

Arguments:
* `m`: the module.
* `κ`: the kind of each method. -/
def _root_.ReachingStar.Bluespec.Module.VMs {R M : Type} (m : Module R M) (κ : M → MethodKind) :
    Set (m.State × Label M) :=
  {t | κ t.2.name = .value ∧ m.getMethod t.1 t.2 t.1}

/-- `⟨M⟩.Rs`: the steps `(st, r, st')` of the rules.

Arguments:
* `m`: the module. -/
def _root_.ReachingStar.Bluespec.Module.Rs {R M : Type} (m : Module R M) :
    Set (m.State × R × m.State) :=
  {t | m.getRule t.2.1 t.1 t.2.2}

/-- `L_AM = {(am, arg, ()) | (st, am, arg, st') ∈ ⟨M⟩.AMs}`.

Arguments:
* `m`: the module.
* `κ`: the kind of each method. -/
def _root_.ReachingStar.Bluespec.Module.labelsAM {R M : Type} (m : Module R M) (κ : M → MethodKind) :
    Set (LTSLabel (Label M)) :=
  {l | ∃ st e st', (st, e, st') ∈ m.AMs κ ∧ l = .vis e}

/-- `L_VM = {(vm, arg, ret) | (st, vm, arg, ret) ∈ ⟨M⟩.VMs}`.

Arguments:
* `m`: the module.
* `κ`: the kind of each method. -/
def _root_.ReachingStar.Bluespec.Module.labelsVM {R M : Type} (m : Module R M) (κ : M → MethodKind) :
    Set (LTSLabel (Label M)) :=
  {l | ∃ st e, (st, e) ∈ m.VMs κ ∧ l = .vis e}

/-- The labels of `⟦M⟧_ORAAT`: `L_AM ∪ L_VM ∪ {τ}`.

Arguments:
* `m`: the module.
* `κ`: the kind of each method. -/
def _root_.ReachingStar.Bluespec.Module.oraatLabels {R M : Type} (m : Module R M)
    (κ : M → MethodKind) : Set (LTSLabel (Label M)) :=
  m.labelsAM κ ∪ m.labelsVM κ ∪ {.τ}

/-- `T_AM = {(st, (am, arg, ()), st') | (st, am, arg, st') ∈ ⟨M⟩.AMs}`.

Arguments:
* `m`: the module.
* `κ`: the kind of each method. -/
def _root_.ReachingStar.Bluespec.Module.transAM {R M : Type} (m : Module R M) (κ : M → MethodKind) :
    Set (m.State × LTSLabel (Label M) × m.State) :=
  {t | ∃ st e st', (st, e, st') ∈ m.AMs κ ∧ t = (st, .vis e, st')}

/-- `T_VM = {(st, (vm, arg, ret), st) | (st, vm, arg, ret) ∈ ⟨M⟩.VMs}`: a value method keeps the
state.

Arguments:
* `m`: the module.
* `κ`: the kind of each method. -/
def _root_.ReachingStar.Bluespec.Module.transVM {R M : Type} (m : Module R M) (κ : M → MethodKind) :
    Set (m.State × LTSLabel (Label M) × m.State) :=
  {t | ∃ st e, (st, e) ∈ m.VMs κ ∧ t = (st, .vis e, st)}

/-- `T_R = {(st, τ, st') | (st, r, st') ∈ ⟨M⟩.Rs}`.

Arguments:
* `m`: the module. -/
def _root_.ReachingStar.Bluespec.Module.transR {R M : Type} (m : Module R M) :
    Set (m.State × LTSLabel (Label M) × m.State) :=
  {t | ∃ st r st', (st, r, st') ∈ m.Rs ∧ t = (st, .τ, st')}

/-- `⟦M⟧_ORAAT ≜ (⟨M⟩.St, L_AM ∪ L_VM ∪ {τ}, T_AM ∪ T_VM ∪ T_R, ⟨M⟩.Init)`: the ORAAT semantics
with action methods, value methods and rules. A `Module` has no single initial state of its own,
so `init` is an argument.

Arguments:
* `m`: the module.
* `κ`: the kind of each method.
* `init`: the initial state. -/
def _root_.ReachingStar.Bluespec.Module.oraatOfKinds {R M : Type} (m : Module R M)
    (κ : M → MethodKind) (init : m.State) : LTS m.State (LTSLabel (Label M)) where
  T := m.transAM κ ∪ m.transVM κ ∪ m.transR
  I := init

/-- Every label of `⟦M⟧_ORAAT` is in `L_AM ∪ L_VM ∪ {τ}`.

Arguments:
* `h`: a step.

Proof: By cases on the set of the step. -/
theorem _root_.ReachingStar.Bluespec.Module.oraatOfKinds_label_mem {R M : Type} {m : Module R M}
    {κ : M → MethodKind} {init s s' : m.State} {l : LTSLabel (Label M)}
    (h : (m.oraatOfKinds κ init).Step s l s') : l ∈ m.oraatLabels κ := by
  rcases h with (⟨st, e, st', he, ht⟩ | ⟨st, e, he, ht⟩) | ⟨st, r, st', -, ht⟩
  · simp only [Prod.mk.injEq] at ht
    obtain ⟨-, rfl, -⟩ := ht
    exact Or.inl (Or.inl ⟨_, e, _, he, rfl⟩)
  · simp only [Prod.mk.injEq] at ht
    obtain ⟨-, rfl, -⟩ := ht
    exact Or.inl (Or.inr ⟨_, e, he, rfl⟩)
  · simp only [Prod.mk.injEq] at ht
    obtain ⟨-, rfl, -⟩ := ht
    exact Or.inr rfl

/-- The value methods of `m` keep the state.

Arguments:
* `m`: the module.
* `κ`: the kind of each method. -/
def _root_.ReachingStar.Bluespec.Module.KeepsState {R M : Type} (m : Module R M)
    (κ : M → MethodKind) : Prop :=
  ∀ s e s', κ e.name = .value → m.getMethod s e s' → s' = s

/-- When the value methods keep the state, `T_M = T_AM ∪ T_VM`.

Arguments:
* `h`: the value methods keep the state.

Proof: A call is an action method (`T_AM`) or a value method, which then goes from `st` to `st`
(`T_VM`); and both are calls. -/
theorem _root_.ReachingStar.Bluespec.Module.methodTransitions_eq {R M : Type} {m : Module R M}
    {κ : M → MethodKind} (h : m.KeepsState κ) :
    m.methodTransitions = m.transAM κ ∪ m.transVM κ := by
  ext t
  constructor
  · rintro ⟨s, e, s', hm, rfl⟩
    cases hk : κ e.name with
    | action => exact Or.inl ⟨s, e, s', ⟨hk, hm⟩, rfl⟩
    | value =>
      have hs := h s e s' hk hm
      subst hs
      exact Or.inr ⟨s', e, ⟨hk, hm⟩, rfl⟩
  · rintro (⟨s, e, s', ⟨-, hm⟩, rfl⟩ | ⟨s, e, ⟨-, hm⟩, rfl⟩)
    · exact ⟨s, e, s', hm, rfl⟩
    · exact ⟨s, e, s, hm, rfl⟩

/-- `T_R` is the set of rule transitions.

Proof: A rule step is a step of some rule. -/
theorem _root_.ReachingStar.Bluespec.Module.ruleTransitions_eq {R M : Type} {m : Module R M} :
    m.ruleTransitions = m.transR := by
  ext t
  constructor
  · rintro ⟨s, s', ⟨r, hr⟩, rfl⟩
    exact ⟨s, r, s', hr, rfl⟩
  · rintro ⟨s, r, s', hr, rfl⟩
    exact ⟨s, s', ⟨r, hr⟩, rfl⟩

/-- When the value methods keep the state, `Module.oraat` is `⟦M⟧_ORAAT` with action methods, value
methods and rules.

Arguments:
* `h`: the value methods keep the state.

Proof: The transitions: `Module.oraat_T`, `methodTransitions_eq` and `ruleTransitions_eq`; the
initial state is `init` in both. -/
theorem _root_.ReachingStar.Bluespec.Module.oraat_eq_oraatOfKinds {R M : Type} {m : Module R M}
    {κ : M → MethodKind} (h : m.KeepsState κ) (init : m.State) :
    m.oraat init = m.oraatOfKinds κ init := by
  have hT : (m.oraat init).T = m.transAM κ ∪ m.transVM κ ∪ m.transR := by
    rw [Module.oraat_T, Module.methodTransitions_eq h, Module.ruleTransitions_eq]
  show (LTS.mk (m.oraat init).T init : LTS m.State (LTSLabel (Label M))) = LTS.mk _ init
  rw [hT]

/-- A path of rule steps of `M` is a `τ*` path of `⟦M⟧_ORAAT`.

Arguments:
* `h`: the path of rule steps.

Proof: By induction on the path, with `oraat_tau_iff`. -/
theorem _root_.ReachingStar.Bluespec.Module.oraat_tauStar {R M : Type} {m : Module R M}
    {init s s' : m.State} (h : Relation.ReflTransGen m.getARule s s') :
    (m.oraat init).TauStar s s' := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hr ih => exact Relation.ReflTransGen.tail ih (Module.oraat_tau_iff.mpr hr)

/-- `φ` is a realizable footprint of method `n` in `x`: some pair of states fires it.

Arguments:
* `x`: the module.
* `n`: the method.
* `φ`: the footprint. -/
def _root_.ReachingStar.Bluespec.Module.Real {R M : Type} (x : Module R M) (n : M)
    (φ : Footprint) : Prop :=
  ∃ s s', x.methods n φ s s'

/-! ## 4. Cycle-accurate: every cycle shown

The cycle-accurate semantics is parameterized by a schedule: a list of transition identifiers
(`TransId`: a rule or a method, by name; `Schedule`). It is defined through the evaluation relation
`Log`, a five-way relation for the schedule `S` relating

1. the state at the beginning of the cycle,
2. the list of the transitions taken within the cycle,
3. the list of the rules and methods of the schedule that remain,
4. the list of the labels of the taken transitions,
5. the state after the taken transitions.

At the start of the cycle nothing is taken and the whole schedule remains (`Log.start`). The next
transition of the schedule is then taken or not: a rule is taken when it can fire, and is skipped
only when it cannot (`Log.rule`, `Log.skipRule`); a method is taken when it is called in this cycle,
with its label (`Log.meth`), and is skipped otherwise (`Log.skipMeth`). A rule is a `τ` step: it adds
no label. `Step_S st ℓ st'` (`Module.cycleStep`) holds when the whole schedule has been gone through:
`Log_S st ℓ⁺ [] ℓ st'` for the taken transitions `ℓ⁺`. The base LTS has one step per cycle
(`Module.cycle`), labelled with the labels of the cycle, and the filter shows every cycle, so every
cycle is visible and the number of cycles between two calls is observed.

`RunRules` and `RunMethods` are the rules of a schedule and the calls of a cycle on their own; a
schedule of rules only is `RunRules` (`runRules_cycleStep`). -/

/-- The rules of a schedule, in order, in one cycle: each fires if it can, and is skipped otherwise.

Arguments:
* `m`: the module.
* the schedule, the state before and the state after. -/
inductive RunRules {R M : Type} (m : Module R M) : List R → m.State → m.State → Prop
  /-- No rule left. -/
  | nil (s : m.State) : RunRules m [] s s
  /-- The first rule fires. -/
  | fire {r : R} {rs : List R} {s s₁ s₂ : m.State} :
      m.getRule r s s₁ → RunRules m rs s₁ s₂ → RunRules m (r :: rs) s s₂
  /-- The first rule cannot fire and is skipped. -/
  | skip {r : R} {rs : List R} {s s₂ : m.State} :
      (∀ s₁, ¬ m.getRule r s s₁) → RunRules m rs s s₂ → RunRules m (r :: rs) s s₂

/-- The calls of one cycle, in order.

Arguments:
* `m`: the module.
* the calls, the state before and the state after. -/
inductive RunMethods {R M : Type} (m : Module R M) : List (Label M) → m.State → m.State → Prop
  /-- No call left. -/
  | nil (s : m.State) : RunMethods m [] s s
  /-- The first call runs. -/
  | cons {e : Label M} {es : List (Label M)} {s s₁ s₂ : m.State} :
      m.getMethod s e s₁ → RunMethods m es s₁ s₂ → RunMethods m (e :: es) s s₂

/-- A transition identifier: a rule or a method, by name.

Arguments:
* `R`, `M`: the rule names and method names. -/
inductive TransId (R M : Type) where
  /-- The rule `r`. -/
  | rule (r : R)
  /-- The method `n`. -/
  | meth (n : M)

/-- A schedule: a list of transition identifiers, in the order they are tried within a cycle.

Arguments:
* `R`, `M`: the rule names and method names. -/
abbrev Schedule (R M : Type) : Type := List (TransId R M)

/-- `Log_S`: the evaluation of a cycle of `m` along the schedule `S`. `Log m S st taken rest ℓ st'`:
from the state `st` at the beginning of the cycle, the transitions `taken` have been taken, the
transitions `rest` of the schedule remain, `ℓ` are the labels of the taken transitions, and `st'` is
the state after them.

Arguments:
* `m`: the module.
* `S`: the schedule. -/
inductive Log {R M : Type} (m : Module R M) (S : Schedule R M) :
    m.State → List (TransId R M) → Schedule R M → List (Label M) → m.State → Prop
  /-- The start of the cycle: nothing taken, the whole schedule remains. -/
  | start (st : m.State) : Log m S st [] S [] st
  /-- The next transition is a rule that can fire: it is taken, as a `τ` step (no label). -/
  | rule {st : m.State} {taken : List (TransId R M)} {r : R} {rest : Schedule R M}
      {ℓ : List (Label M)} {s₁ s₂ : m.State} :
      Log m S st taken (.rule r :: rest) ℓ s₁ → m.getRule r s₁ s₂ →
        Log m S st (taken ++ [.rule r]) rest ℓ s₂
  /-- The next transition is a rule that cannot fire: it is not taken. -/
  | skipRule {st : m.State} {taken : List (TransId R M)} {r : R} {rest : Schedule R M}
      {ℓ : List (Label M)} {s₁ : m.State} :
      Log m S st taken (.rule r :: rest) ℓ s₁ → (∀ s₂, ¬ m.getRule r s₁ s₂) →
        Log m S st taken rest ℓ s₁
  /-- The next transition is a method called in this cycle with the footprint `fp`: it is taken,
  with its label `(n, fp)`. -/
  | meth {st : m.State} {taken : List (TransId R M)} {n : M} {fp : Footprint} {rest : Schedule R M}
      {ℓ : List (Label M)} {s₁ s₂ : m.State} :
      Log m S st taken (.meth n :: rest) ℓ s₁ → m.methods n fp s₁ s₂ →
        Log m S st (taken ++ [.meth n]) rest (ℓ ++ [⟨n, fp⟩]) s₂
  /-- The next transition is a method not called in this cycle: it is not taken. -/
  | skipMeth {st : m.State} {taken : List (TransId R M)} {n : M} {rest : Schedule R M}
      {ℓ : List (Label M)} {s₁ : m.State} :
      Log m S st taken (.meth n :: rest) ℓ s₁ → Log m S st taken rest ℓ s₁

/-- `Step_S st ℓ st'`: one cycle of `m` along the schedule `S`, `Log_S st ℓ⁺ [] ℓ st'` for the
transitions `ℓ⁺` taken: the whole schedule has been gone through.

Arguments:
* `m`: the module.
* `S`: the schedule.
* `st`, `st'`: the states at the beginning and at the end of the cycle.
* `ℓ`: the labels of the cycle. -/
def _root_.ReachingStar.Bluespec.Module.cycleStep {R M : Type} (m : Module R M) (S : Schedule R M)
    (st : m.State) (ℓ : List (Label M)) (st' : m.State) : Prop :=
  ∃ taken, Log m S st taken [] ℓ st'

/-- `⟦M⟧_cycle`: the cycle-accurate steps of `m` for the schedule `sched`. A step is one cycle
(`Module.cycleStep`); its label is the list of the labels of the cycle.

Arguments:
* `m`: the module.
* `sched`: the schedule.
* `init`: the initial state. -/
def _root_.ReachingStar.Bluespec.Module.cycle {R M : Type} (m : Module R M) (sched : Schedule R M)
    (init : m.State) : LTS m.State (List (Label M)) where
  T := {t | m.cycleStep sched t.1 t.2.1 t.2.2}
  I := init

/-- A step of `⟦M⟧_cycle` is a cycle along the schedule: `Log_S st ℓ⁺ [] ℓ st'`.

Proof: By definition. -/
theorem _root_.ReachingStar.Bluespec.Module.cycle_step_iff {R M : Type} {m : Module R M}
    {sched : Schedule R M} {init s s' : m.State} {es : List (Label M)} :
    (m.cycle sched init).Step s es s' ↔ ∃ taken, Log m sched s taken [] es s' :=
  Iff.rfl

/-- The rules `rs` run from a point of the cycle where they are what remains of the schedule: the
cycle ends where they end.

Arguments:
* `hr`: the rules run.

Proof: By induction on `RunRules`: a rule that fires is `Log.rule`, a skipped one `Log.skipRule`. -/
theorem log_runRules {R M : Type} {m : Module R M} {S : Schedule R M} {st : m.State}
    {rs : List R} {s₁ s₂ : m.State} (hr : RunRules m rs s₁ s₂) :
    ∀ {taken : List (TransId R M)} {ℓ : List (Label M)},
      Log m S st taken (rs.map TransId.rule) ℓ s₁ → ∃ taken', Log m S st taken' [] ℓ s₂ := by
  induction hr with
  | nil s => exact fun hl => ⟨_, hl⟩
  | fire h _ ih => exact fun hl => ih (Log.rule hl h)
  | skip h _ ih => exact fun hl => ih (Log.skipRule hl h)

/-- A schedule of rules only: a cycle is the rules of the schedule, in order, each firing if it can.

Arguments:
* `h`: the rules of the cycle.

Proof: `log_runRules` from `Log.start`. -/
theorem runRules_cycleStep {R M : Type} {m : Module R M} {rs : List R} {s s' : m.State}
    (h : RunRules m rs s s') : m.cycleStep (rs.map TransId.rule) s [] s' :=
  log_runRules h (Log.start s)

/-- The cycle read from the front: the schedule `S`, from the state `s`, gives the labels `ℓ` and
ends in `s'`. The first transition of the schedule is taken or not as in `Log` (a rule when it can
fire, a method when it is called), then the rest of the schedule runs. A cycle of `Log` is one of
these (`cycleStep_iff_cyc`).

Arguments:
* `m`: the module.
* the schedule, the state before, the labels and the state after. -/
inductive Cyc {R M : Type} (m : Module R M) : Schedule R M → m.State → List (Label M) → m.State → Prop
  /-- Nothing left in the schedule. -/
  | nil (s : m.State) : Cyc m [] s [] s
  /-- The first transition is a rule that can fire: it is taken. -/
  | rule {r : R} {rest : Schedule R M} {s s₁ s₂ : m.State} {ℓ : List (Label M)} :
      m.getRule r s s₁ → Cyc m rest s₁ ℓ s₂ → Cyc m (.rule r :: rest) s ℓ s₂
  /-- The first transition is a rule that cannot fire: it is not taken. -/
  | skipRule {r : R} {rest : Schedule R M} {s s₂ : m.State} {ℓ : List (Label M)} :
      (∀ s₁, ¬ m.getRule r s s₁) → Cyc m rest s ℓ s₂ → Cyc m (.rule r :: rest) s ℓ s₂
  /-- The first transition is a method called with the footprint `fp`: it is taken, with its
  label. -/
  | meth {n : M} {fp : Footprint} {rest : Schedule R M} {s s₁ s₂ : m.State} {ℓ : List (Label M)} :
      m.methods n fp s s₁ → Cyc m rest s₁ ℓ s₂ → Cyc m (.meth n :: rest) s (⟨n, fp⟩ :: ℓ) s₂
  /-- The first transition is a method not called: it is not taken. -/
  | skipMeth {n : M} {rest : Schedule R M} {s s₂ : m.State} {ℓ : List (Label M)} :
      Cyc m rest s ℓ s₂ → Cyc m (.meth n :: rest) s ℓ s₂

/-- A cycle so far followed by the rest of the schedule read from the front is a whole cycle.

Arguments:
* `h`: the cycle so far, with `rest` remaining.

Proof: By induction on `Log`, moving one transition from the cycle so far to the front of the
rest. -/
theorem log_cyc {R M : Type} {m : Module R M} {S : Schedule R M} {st : m.State}
    {taken : List (TransId R M)} {rest : Schedule R M} {ℓ : List (Label M)} {s : m.State}
    (h : Log m S st taken rest ℓ s) :
    ∀ {ℓ' : List (Label M)} {s' : m.State}, Cyc m rest s ℓ' s' → Cyc m S st (ℓ ++ ℓ') s' := by
  induction h with
  | start => exact fun hc => hc
  | rule _ hr ih => exact fun hc => ih (Cyc.rule hr hc)
  | skipRule _ hr ih => exact fun hc => ih (Cyc.skipRule hr hc)
  | meth _ hm ih =>
    intro ℓ' s' hc
    have := ih (Cyc.meth hm hc)
    rwa [List.append_assoc]
  | skipMeth _ ih => exact fun hc => ih (Cyc.skipMeth hc)

/-- The rest of the schedule read from the front continues a cycle so far to a whole cycle.

Arguments:
* `h`: the rest of the schedule, read from the front.

Proof: By induction on `Cyc`, one `Log` step for each transition. -/
theorem cyc_log {R M : Type} {m : Module R M} {S : Schedule R M} {st : m.State}
    {rest : Schedule R M} {s s' : m.State} {ℓ' : List (Label M)} (h : Cyc m rest s ℓ' s') :
    ∀ {taken : List (TransId R M)} {ℓ : List (Label M)}, Log m S st taken rest ℓ s →
      ∃ taken', Log m S st taken' [] (ℓ ++ ℓ') s' := by
  induction h with
  | nil s => exact fun hl => ⟨_, by rwa [List.append_nil]⟩
  | rule hr _ ih => exact fun hl => ih (Log.rule hl hr)
  | skipRule hr _ ih => exact fun hl => ih (Log.skipRule hl hr)
  | meth hm _ ih =>
    intro taken ℓ hl
    obtain ⟨taken', h'⟩ := ih (Log.meth hl hm)
    exact ⟨taken', by rwa [List.append_assoc] at h'⟩
  | skipMeth _ ih => exact fun hl => ih (Log.skipMeth hl)

/-- `Step_S st ℓ st'` is the cycle read from the front.

Proof: `log_cyc` with `Cyc.nil` one way, `cyc_log` from `Log.start` the other. -/
theorem cycleStep_iff_cyc {R M : Type} {m : Module R M} {S : Schedule R M} {s s' : m.State}
    {ℓ : List (Label M)} : m.cycleStep S s ℓ s' ↔ Cyc m S s ℓ s' := by
  constructor
  · rintro ⟨_, h⟩
    have := log_cyc h (Cyc.nil s')
    rwa [List.append_nil] at this
  · intro h
    obtain ⟨taken, h'⟩ := cyc_log h (Log.start s)
    exact ⟨taken, by rwa [List.nil_append] at h'⟩

/-- The rules of a cycle are a sequence of rule steps.

Arguments:
* `h`: the rules of the cycle.

Proof: By induction: a rule that fires is a rule step, a skipped rule is no step. -/
theorem runRules_rules {R M : Type} {m : Module R M} {sched : List R} {s s' : m.State}
    (h : RunRules m sched s s') : Relation.ReflTransGen m.getARule s s' := by
  induction h with
  | nil s => exact Relation.ReflTransGen.refl
  | fire hr _ ih => exact Relation.ReflTransGen.head ⟨_, hr⟩ ih
  | skip _ _ ih => exact ih

/-- The rules of a cycle are a `τ*` path of `⟦M⟧_ORAAT`.

Arguments:
* `h`: the rules of the cycle.

Proof: `runRules_rules`, then `Module.oraat_tauStar`. -/
theorem runRules_tauStar {R M : Type} {m : Module R M} {sched : List R} {init s s' : m.State}
    (h : RunRules m sched s s') : (m.oraat init).TauStar s s' :=
  Module.oraat_tauStar (runRules_rules h)

/-- A run followed by `τ` steps is a run with the same labels.

Arguments:
* `h`: the run.
* `h'`: the `τ` steps after it.

Proof: By induction on the run: the `τ` steps go to its last part. -/
theorem trace_tauStar {S E : Type _} {A : LTS S (LTSLabel E)} {s s₁ s₂ : S} {es : List E}
    (h : A.Trace s es s₁) (h' : A.TauStar s₁ s₂) : A.Trace s es s₂ := by
  induction h with
  | nil h₀ => exact .nil (h₀.trans h')
  | cons h₀ hs _ ih => exact .cons h₀ hs (ih h')

/-- A run followed by a visible step is a run with one more label at the end.

Arguments:
* `h`: the run.
* `hs`: the visible step after it.

Proof: By induction on the run. -/
theorem trace_snoc {S E : Type _} {A : LTS S (LTSLabel E)} {s s₁ s₂ : S} {es : List E} {e : E}
    (h : A.Trace s es s₁) (hs : A.Step s₁ (.vis e) s₂) : A.Trace s (es ++ [e]) s₂ := by
  induction h with
  | nil h₀ => exact .cons h₀ hs (.nil Relation.ReflTransGen.refl)
  | cons h₀ hs' _ ih => exact .cons h₀ hs' (ih hs)

/-- The cycle so far is a run of `⟦M⟧_ORAAT` with its labels: the taken rules are `τ` steps, the
taken methods visible steps.

Arguments:
* `h`: the cycle so far.

Proof: By induction on `Log`, with `trace_tauStar` for a rule and `trace_snoc` for a method. -/
theorem log_trace {R M : Type} {m : Module R M} {S : Schedule R M} {init st : m.State}
    {taken : List (TransId R M)} {rest : Schedule R M} {ℓ : List (Label M)} {s : m.State}
    (h : Log m S st taken rest ℓ s) : (m.oraat init).Trace st ℓ s := by
  induction h with
  | start => exact .nil Relation.ReflTransGen.refl
  | rule _ hr ih =>
    exact trace_tauStar ih (Relation.ReflTransGen.single (Module.oraat_tau_iff.mpr ⟨_, hr⟩))
  | skipRule _ _ ih => exact ih
  | meth _ hm ih => exact trace_snoc ih (Module.oraat_vis_iff.mpr hm)
  | skipMeth _ ih => exact ih

/-- A cycle of `⟦M⟧_cycle` is a run of `⟦M⟧_ORAAT` with the same calls: its transitions, in the order
of the schedule, the rules as `τ` steps and the calls as visible steps.

Arguments:
* `h`: the cycle.

Proof: `log_trace`. -/
theorem _root_.ReachingStar.Bluespec.Module.cycle_trace {R M : Type} {m : Module R M}
    {sched : Schedule R M} {init s s' : m.State} {es : List (Label M)}
    (h : (m.cycle sched init).Step s es s') : (m.oraat init).Trace s es s' := by
  obtain ⟨_, hl⟩ := Module.cycle_step_iff.mp h
  exact log_trace hl

/-- The cycle-accurate semantics: one cycle a step (`Module.cycle sched`), and the filter shows
every cycle, labelled with its calls.

Arguments:
* `sched`: the schedule. -/
def Semantics.ca {R M : Type} (sched : Schedule R M) : Semantics R M where
  Raw := List (Label M)
  base m init := m.cycle sched init
  Λ := List (Label M)
  filter := LTSLabel.vis

/-- `⟦M⟧_CA`, the LTS of the cycle-accurate semantics: its steps are the cycles, each a visible
step labelled with its calls. There is no `τ` step: every cycle is seen.

Arguments:
* `m`: the module.
* `sched`: the schedule.
* `init`: the initial state. -/
def _root_.ReachingStar.Bluespec.Module.ca {R M : Type} (m : Module R M) (sched : Schedule R M)
    (init : m.State) : LTS m.State (LTSLabel (List (Label M))) :=
  (Semantics.ca sched : Semantics R M).lts m init

/-- The LTS of `Semantics.ca sched` is `⟦M⟧_CA`.

Proof: By definition. -/
theorem Semantics.ca_lts {R M : Type} {sched : Schedule R M} {m : Module R M} {init : m.State} :
    (Semantics.ca sched : Semantics R M).lts m init = m.ca sched init :=
  rfl

/-- A step of `⟦M⟧_CA` is a cycle.

Proof: The filter is `vis`, which is injective. -/
theorem _root_.ReachingStar.Bluespec.Module.ca_vis_iff {R M : Type} {m : Module R M}
    {sched : Schedule R M} {init s s' : m.State} {es : List (Label M)} :
    (m.ca sched init).Step s (.vis es) s' ↔ (m.cycle sched init).Step s es s' := by
  constructor
  · rintro ⟨es', h, hs⟩
    cases h
    exact hs
  · intro h
    exact ⟨es, rfl, h⟩

/-- `⟦M⟧_CA` has no `τ` step.

Proof: The filter is `vis`, never `τ`. -/
theorem _root_.ReachingStar.Bluespec.Module.ca_tauFree {R M : Type} {m : Module R M}
    {sched : Schedule R M} {init : m.State} : (m.ca sched init).TauFree := by
  rintro s s' ⟨es, h, -⟩
  cases h

/-- A step of `⟦M⟧_CA` is a run of `⟦M⟧_ORAAT` with the same calls.

Proof: `Module.ca_vis_iff`, then `Module.cycle_trace`. -/
theorem _root_.ReachingStar.Bluespec.Module.ca_trace {R M : Type} {m : Module R M}
    {sched : Schedule R M} {init s s' : m.State} {es : List (Label M)}
    (h : (m.ca sched init).Step s (.vis es) s') : (m.oraat init).Trace s es s' :=
  Module.cycle_trace (Module.ca_vis_iff.mp h)

/-- The cycle-accurate semantics has no internal step.

Proof: `Module.ca_tauFree` for every module and initial state. -/
theorem Semantics.ca_tauFree {R M : Type} (sched : Schedule R M) :
    (Semantics.ca sched : Semantics R M).TauFree :=
  fun _ _ => Module.ca_tauFree

/-! ## 5. Relations between two modules, on their ORAAT semantics -/

/-- `R` is a `k`-equivalence relation between the modules `m₁` (from `i₁`) and `m₂` (from `i₂`):
between their ORAAT semantics.

Arguments:
* `k`: the equivalence.
* `m₁`, `m₂`: the two modules, with the same method names.
* `i₁`, `i₂`: their initial states.
* `R`: the relation between their states. -/
def _root_.ReachingStar.Bluespec.Module.IsEquivalence (k : EquivalenceKind) {R₁ R₂ M : Type}
    (m₁ : Module R₁ M) (i₁ : m₁.State) (m₂ : Module R₂ M) (i₂ : m₂.State)
    (R : m₁.State → m₂.State → Prop) : Prop :=
  k.IsRel (m₁.oraat i₁) (m₂.oraat i₂) R

/-- The modules `m₁` (from `i₁`) and `m₂` (from `i₂`) are `k`-equivalent: their ORAAT semantics
are.

Arguments:
* `k`: the equivalence.
* `m₁`, `m₂`: the two modules, with the same method names.
* `i₁`, `i₂`: their initial states. -/
def _root_.ReachingStar.Bluespec.Module.equivalent (k : EquivalenceKind) {R₁ R₂ M : Type}
    (m₁ : Module R₁ M) (i₁ : m₁.State) (m₂ : Module R₂ M) (i₂ : m₂.State) : Prop :=
  k.rel (m₁.oraat i₁) (m₂.oraat i₂)

/-- Two modules are `k`-equivalent iff a `k`-equivalence relation relates their initial states.

Proof: `EquivalenceKind.rel_iff`. -/
theorem _root_.ReachingStar.Bluespec.Module.equivalent_iff {k : EquivalenceKind}
    {R₁ R₂ M : Type} {m₁ : Module R₁ M} {i₁ : m₁.State} {m₂ : Module R₂ M} {i₂ : m₂.State} :
    Module.equivalent k m₁ i₁ m₂ i₂ ↔ ∃ R, Module.IsEquivalence k m₁ i₁ m₂ i₂ R ∧ R i₁ i₂ :=
  EquivalenceKind.rel_iff

/-- Strong → weak → Milner, for modules.

Arguments:
* `hk`: `k ≤ k'`.
* `h`: the modules are `k`-equivalent.

Proof: `EquivalenceKind.rel.mono`. -/
theorem _root_.ReachingStar.Bluespec.Module.equivalent.mono {k k' : EquivalenceKind}
    {R₁ R₂ M : Type} {m₁ : Module R₁ M} {i₁ : m₁.State} {m₂ : Module R₂ M} {i₂ : m₂.State}
    (hk : k ≤ k') (h : Module.equivalent k m₁ i₁ m₂ i₂) : Module.equivalent k' m₁ i₁ m₂ i₂ :=
  EquivalenceKind.rel.mono hk h

/-- Two modules are `k`-equivalent iff one relation, used both ways, makes their ORAAT LTSs
equivalent from the two initial states (file 2's `LTS.EquivalentVia`).

Proof: `EquivalenceKind.rel_iff_equivalentVia`; the initial state of `m.oraat init` is `init`. -/
theorem _root_.ReachingStar.Bluespec.Module.equivalent_iff_equivalentVia {k : EquivalenceKind}
    {R₁ R₂ M : Type} {m₁ : Module R₁ M} {i₁ : m₁.State} {m₂ : Module R₂ M} {i₂ : m₂.State} :
    Module.equivalent k m₁ i₁ m₂ i₂ ↔
      ∃ R, LTS.EquivalentVia k R (m₁.oraat i₁) i₁ (m₂.oraat i₂) i₂ :=
  EquivalenceKind.rel_iff_equivalentVia

end ReachingStar.Security
