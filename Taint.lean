import Multiplier
import Batteries.Tactic.OpenPrivate

open BluespecPrelude
open BluespecVerification
open ReachingStar.Security
open ReachingStar.MultiplierImpl

namespace ReachingStar.Bluespec.Multiplier.Taint

open private mulInv mulInv_initial mulInv_done mulInv_reaches_done mulInv_step
  rule_measure_decreases from Multiplier

abbrev Shadow := State_Security_Level

abbrev Config := State × Shadow

abbrev Word := BitVec width

def taint_mulStep (t : Shadow) : Shadow :=
  let g := t.busy_S ⊔ t.a_S ⊔ t.step_S
  { t with
      b_S     := t.b_S ⊔ g
      prod_S  := t.a_S ⊔ t.b_S ⊔ t.carry_S ⊔ t.prod_S ⊔ g
      carry_S := t.a_S ⊔ t.b_S ⊔ t.carry_S ⊔ g
      step_S  := t.step_S ⊔ g }

def taint_mulStepFast (t : Shadow) : Shadow :=
  let g := t.busy_S ⊔ t.a_S ⊔ t.step_S
  { t with prod_S := t.a_S ⊔ g, step_S := g }

def taintRule : Rule → Shadow → Shadow
  | .mulStep     => taint_mulStep
  | .mulStepFast => taint_mulStepFast

def taint_getA (t : Shadow) : TwoLevel × Shadow :=
  let g := t.busy_S ⊔ t.step_S
  (g, { t with busy_S := g })

def taint_getV (t : Shadow) : TwoLevel × Shadow :=
  let g := t.busy_S ⊔ t.step_S
  (t.prod_S ⊔ g, t)

def runRule : Rule → Config → Config
  | .mulStep, c =>
      let (fired, s') := rule_mulStep c.1
      ite_bsv fired (s', taintRule .mulStep c.2) c
  | .mulStepFast, c =>
      let (fired, s') := rule_mulStepFast c.1
      ite_bsv fired (s', taintRule .mulStepFast c.2) c

def lowShadow : Shadow :=
  { a_S := .low, b_S := .low, prod_S := .low, carry_S := .low, step_S := .low, busy_S := .low }

/-- The idle state, `busy = false`: the initial state of `ImplModule`. -/
def idleI : ImplModule.State := ReachingStar.MultiplierImpl.idle_state

def initConfig : Config := (idleI, lowShadow)

def ow : TwoLevel → Word → Word → Word
  | .low,  _, v => v
  | .high, d, _ => d

section Levels

variable (lv : List TwoLevel)

def ruleAt : Method → Option (List TwoLevel × TwoLevel)
  | .put  => some (lv, .low)
  | .getA => some ([], .low)
  | .getV => some ([], .low)

def argLevel (m : Method) (k : Nat) : TwoLevel :=
  (((ruleAt lv m).map Prod.fst).getD []).getD k .low

def taint_put (t : Shadow) : TwoLevel × Shadow :=
  let g := t.busy_S
  (g, { a_S := argLevel lv .put 0 ⊔ g, b_S := argLevel lv .put 1 ⊔ g,
        prod_S := g, carry_S := g, step_S := g, busy_S := g })
def guardLevel : Method → Shadow → TwoLevel
  | .put,  t => t.busy_S
  | .getA, t => t.busy_S ⊔ t.step_S
  | .getV, t => t.busy_S ⊔ t.step_S

def taintMethod : Method → Shadow → TwoLevel × Shadow
  | .put  => taint_put lv
  | .getA => taint_getA
  | .getV => taint_getV

def rdy : Method → State → t_bool
  | .put  => meth_RDY_put
  | .getA => meth_RDY_getA
  | .getV => meth_RDY_getV

def exec : Method → List Word → State → Nat × State
  | .put,  vs, s => (0, (meth_put s (vs.getD 0 0) (vs.getD 1 0)).avAction_)
  | .getA, _,  s => (0, (meth_getA s).avAction_)
  | .getV, _,  s => ((meth_getV s).avValue_, (meth_getV s).avAction_)



def runMethod (m : Method) (vs : List Word) (c : Config) : (Nat × TwoLevel) × Config :=
  let (v, s') := exec m vs c.1
  let (l, t) := taintMethod lv m c.2
  ite_bsv (rdy m c.1) ((v, l), (s', t)) ((0, guardLevel m c.2), c)

def fix (d1 d2 : Word) (e e' : Label Method) : Prop :=
  (∃ (v1 v2 : Word) (v : unit_), e = ⟨.put, Footprint.arg2 v1 v2 v⟩ ∧
    e' = ⟨.put, Footprint.arg2 (ow (argLevel lv .put 0) d1 v1)
                               (ow (argLevel lv .put 1) d2 v2) v⟩) ∨
  (e.name ≠ .put ∧ e' = e)

abbrev M0 (d1 d2 : Word) : Bluespec.Module Rule Method :=
  overwrite (fix lv d1 d2) ImplModule

def norm : List TwoLevel := [argLevel lv .put 0, argLevel lv .put 1]

theorem taintMethod_norm : taintMethod lv = taintMethod (norm lv) := by
  funext m t
  cases m <;> rfl

theorem runMethod_norm : runMethod lv = runMethod (norm lv) := by
  funext m vs c
  cases m <;> (unfold runMethod; rw [taintMethod_norm lv])

end Levels

/-! ## Two-level arithmetic -/

/-- A join is low only if its left side is low.

Proof: By cases on the two levels. -/
theorem low_of_sup_left {x y : TwoLevel} (h : x ⊔ y = .low) : x = .low := by
  revert h
  cases x <;> cases y <;> decide

/-- A join is low only if its right side is low.

Proof: By cases on the two levels. -/
theorem low_of_sup_right {x y : TwoLevel} (h : x ⊔ y = .low) : y = .low := by
  revert h
  cases x <;> cases y <;> decide

/-- The join of two low levels is low.

Proof: Both are `low`. -/
theorem sup_low {x y : TwoLevel} (hx : x = .low) (hy : y = .low) : x ⊔ y = .low := by
  subst hx
  subst hy
  decide

/-! ## Low-equivalence -/

/-- `lowEq t s s'`: the states `s` and `s'` agree on every field that the shadow `t` marks low.

Arguments:
* `t`: the shadow.
* `s`, `s'`: the two states. -/
def lowEq (t : Shadow) (s s' : State) : Prop :=
  (t.a_S = .low → s.a = s'.a) ∧ (t.b_S = .low → s.b = s'.b) ∧
  (t.prod_S = .low → s.prod = s'.prod) ∧ (t.carry_S = .low → s.carry = s'.carry) ∧
  (t.step_S = .low → s.step = s'.step) ∧ (t.busy_S = .low → s.busy = s'.busy)

/-- Every state is low-equivalent to itself.

Proof: Each field is equal to itself. -/
theorem lowEq_refl {t : Shadow} {s : State} : lowEq t s s :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- Low-equivalent states agree on `busy` when it is low.

Proof: The last conjunct. -/
theorem lowEq_busy {t : Shadow} {s s' : State} (h : lowEq t s s') (hb : t.busy_S = .low) :
    s.busy = s'.busy := by
  obtain ⟨-, -, -, -, -, h⟩ := h
  exact h hb

/-- Low-equivalent states agree on `step` when it is low.

Proof: The fifth conjunct. -/
theorem lowEq_step {t : Shadow} {s s' : State} (h : lowEq t s s') (hs : t.step_S = .low) :
    s.step = s'.step := by
  obtain ⟨-, -, -, -, h, -⟩ := h
  exact h hs

/-- The control level: the level of everything that decides which rule fires (`busy`, `a` and
`step`). It is the `g` of `taint_mulStep` and `taint_mulStepFast`.

Arguments:
* `t`: the shadow. -/
def ctrl (t : Shadow) : TwoLevel := t.busy_S ⊔ t.a_S ⊔ t.step_S

/-- A low control level means `busy`, `a` and `step` are low.

Proof: Split the joins. -/
theorem ctrl_parts {t : Shadow} (h : ctrl t = .low) :
    t.busy_S = .low ∧ t.a_S = .low ∧ t.step_S = .low := by
  have h' : t.busy_S ⊔ t.a_S ⊔ t.step_S = .low := h
  exact ⟨low_of_sup_left (low_of_sup_left h'), low_of_sup_right (low_of_sup_left h'),
    low_of_sup_right h'⟩

/-- `stepSum` only reads `a`, `b` and `carry`.

Proof: Unfold and rewrite. -/
theorem stepSum_eq {s s' : State} (ha : s.a = s'.a) (hb : s.b = s'.b) (hc : s.carry = s'.carry) :
    stepSum s = stepSum s' := by
  unfold stepSum selected unit_place
  rw [ha, hb, hc]

/-! ## Unwinding: one step keeps low-equivalence -/

/-- `mulStep` from two low-equivalent states, with a low control level: both fire, and the results
are low-equivalent under the new shadow.

Proof: The guard reads only `busy`, `a` and `step`, which are low. Each new field is low only if
everything it is computed from is low. -/
theorem unwind_mulStep {t : Shadow} {s s' s₁ : State} (hc : ctrl t = .low) (h : lowEq t s s')
    (hr : rule_mulStep s = (BTrue Unit_, s₁)) :
    ∃ s₁', rule_mulStep s' = (BTrue Unit_, s₁') ∧ lowEq (taint_mulStep t) s₁ s₁' := by
  obtain ⟨hb, ha, hst⟩ := ctrl_parts hc
  obtain ⟨eA, eB, eP, eC, eS, eU⟩ := h
  have ea : s.a = s'.a := eA ha
  have es : s.step = s'.step := eS hst
  have eu : s.busy = s'.busy := eU hb
  unfold rule_mulStep at hr
  split at hr
  · rename_i hcond
    injection hr with _ hs₁
    subst hs₁
    have hcond' : s'.busy = true ∧ s'.a ≠ 0 ∧ s'.step < width := by
      rw [← ea, ← es, ← eu]
      exact hcond
    refine ⟨_, by unfold rule_mulStep; exact if_pos hcond', ?_⟩
    refine ⟨fun _ => ea, fun hh => ?_, fun hh => ?_, fun hh => ?_, fun _ => ?_, fun _ => eu⟩
    · -- b
      have hh' : t.b_S ⊔ ctrl t = .low := hh
      show s.b / base = s'.b / base
      rw [eB (low_of_sup_left hh')]
    · -- prod
      have hh' : t.a_S ⊔ t.b_S ⊔ t.carry_S ⊔ t.prod_S ⊔ ctrl t = .low := hh
      have h1 := low_of_sup_left hh'
      have h2 := low_of_sup_left h1
      have hp : t.prod_S = .low := low_of_sup_right h1
      have hcar : t.carry_S = .low := low_of_sup_right h2
      have hbb : t.b_S = .low := low_of_sup_right (low_of_sup_left h2)
      show (stepSum s % base) * topPlace + s.prod / base =
        (stepSum s' % base) * topPlace + s'.prod / base
      rw [stepSum_eq ea (eB hbb) (eC hcar), eP hp]
    · -- carry
      have hh' : t.a_S ⊔ t.b_S ⊔ t.carry_S ⊔ ctrl t = .low := hh
      have h1 := low_of_sup_left hh'
      have hcar : t.carry_S = .low := low_of_sup_right h1
      have hbb : t.b_S = .low := low_of_sup_right (low_of_sup_left h1)
      show stepSum s / base = stepSum s' / base
      rw [stepSum_eq ea (eB hbb) (eC hcar)]
    · -- step
      show s.step + 1 = s'.step + 1
      rw [es]
  · simp at hr

/-- `mulStepFast` from two low-equivalent states, with a low control level: both fire, and the
results are low-equivalent under the new shadow.

Proof: As for `unwind_mulStep`; the new `prod` is `a` and the new `step` is `width`. -/
theorem unwind_mulStepFast {t : Shadow} {s s' s₁ : State} (hc : ctrl t = .low)
    (h : lowEq t s s') (hr : rule_mulStepFast s = (BTrue Unit_, s₁)) :
    ∃ s₁', rule_mulStepFast s' = (BTrue Unit_, s₁') ∧ lowEq (taint_mulStepFast t) s₁ s₁' := by
  obtain ⟨hb, ha, hst⟩ := ctrl_parts hc
  obtain ⟨eA, eB, eP, eC, eS, eU⟩ := h
  have ea : s.a = s'.a := eA ha
  have es : s.step = s'.step := eS hst
  have eu : s.busy = s'.busy := eU hb
  unfold rule_mulStepFast at hr
  split at hr
  · rename_i hcond
    injection hr with _ hs₁
    subst hs₁
    have hcond' : s'.busy = true ∧ s'.a = 0 ∧ s'.step < width := by
      rw [← ea, ← es, ← eu]
      exact hcond
    refine ⟨_, by unfold rule_mulStepFast; exact if_pos hcond', ?_⟩
    exact ⟨fun _ => ea, eB, fun _ => ea, eC, fun _ => rfl, fun _ => eu⟩
  · simp at hr

/-- `put` from any state: the new states are low-equivalent under the new shadow as soon as the
arguments agree where the policy marks them low.

Proof: `a` and `b` get the level of their argument; every other field gets a constant. -/
theorem unwind_put {lv : List TwoLevel} {t : Shadow} {x1 x2 y1 y2 : Word}
    (h1 : argLevel lv .put 0 = .low → x1 = y1) (h2 : argLevel lv .put 1 = .low → x2 = y2) :
    lowEq (taint_put lv t).2 (init_state x1 x2) (init_state y1 y2) := by
  refine ⟨fun hh => ?_, fun hh => ?_, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  · have hh' : argLevel lv .put 0 ⊔ t.busy_S = .low := hh
    show x1.toNat = y1.toNat
    rw [h1 (low_of_sup_left hh')]
  · have hh' : argLevel lv .put 1 ⊔ t.busy_S = .low := hh
    show x2.toNat = y2.toNat
    rw [h2 (low_of_sup_left hh')]

/-- `put` is ready in both states or in neither when `busy` agrees.

Proof: The guard only reads `busy`. -/
theorem rdy_put_transfer {s s' : State} (hb : s.busy = s'.busy)
    (h : meth_RDY_put s = BTrue Unit_) : meth_RDY_put s' = BTrue Unit_ := by
  unfold meth_RDY_put at h ⊢
  rw [← hb]
  exact h

/-! ## Multipliers with any `getV`

`ImplOf val` is `ImplModule` with `getV` returning `val s`: `ImplOf (·.prod)` is the multiplier,
and `ImplOf (fun _ => 0)` is `ConstantModule`. -/

/-- `getV` returning `val s` and keeping the state.

Arguments:
* `val`: the value returned.
* `s`: the current state. -/
def getVWith (val : State → Nat) (s : State) : t_actionvalue_ Nat State :=
  { avValue_ := val s, avAction_ := s }

/-- `ImplModule`, except that `getV` returns `val s`.

Arguments:
* `val`: the value `getV` returns. -/
def ImplOf (val : State → Nat) : Bluespec.Module Rule Method where
  State := ReachingStar.MultiplierImpl.State
  methods
    | .put  => ofAVMethod2 meth_put meth_RDY_put
    | .getA => ofAVMethod0 meth_getA meth_RDY_getA
    | .getV => ofAVMethod0 (getVWith val) meth_RDY_getV
  rules
    | .mulStep => ofRule rule_mulStep
    | .mulStepFast => ofRule rule_mulStepFast
  init := ImplModule.init

/-- `ImplModule` is `ImplOf (·.prod)`.

Proof: The two definitions unfold to the same module. -/
theorem implOf_prod : ImplOf (fun s => s.prod) = ImplModule := by
  first
    | rfl
    | (unfold ImplOf ImplModule
       congr 1 <;> funext x <;> cases x <;> rfl)

/-- `M0` for `ImplOf val`: `put` runs with its high arguments replaced by `d1`, `d2`.

Arguments:
* `val`: the value `getV` returns.
* `lv`: the levels of the arguments of `put`.
* `d1`, `d2`: the values that replace high arguments. -/
abbrev M0Of (val : State → Nat) (lv : List TwoLevel) (d1 d2 : Word) :
    Bluespec.Module Rule Method :=
  overwrite (fix lv d1 d2) (ImplOf val)

/-- A rule step from two low-equivalent states, with a low control level: the other state takes
the same rule, and the results are low-equivalent under the new shadow.

Proof: `unwind_mulStep` or `unwind_mulStepFast`. -/
theorem unwind_rule {val : State → Nat} {t : Shadow} {s s' s₁ : State}
    (hc : ctrl t = .low) (h : lowEq t s s') (hr : (ImplOf val).getARule s s₁) :
    ∃ r s₁', (ImplOf val).getARule s' s₁' ∧ lowEq (taintRule r t) s₁ s₁' := by
  obtain ⟨r, hr⟩ := hr
  cases r
  · obtain ⟨s₁', h₁, h₂⟩ := unwind_mulStep hc h hr
    exact ⟨.mulStep, s₁', ⟨.mulStep, h₁⟩, h₂⟩
  · obtain ⟨s₁', h₁, h₂⟩ := unwind_mulStepFast hc h hr
    exact ⟨.mulStepFast, s₁', ⟨.mulStepFast, h₁⟩, h₂⟩

/-- `getA` from two low-equivalent states with low `busy` and `step`: the other state takes `getA`
too, and the results are low-equivalent under the new shadow.

Proof: The guard reads `busy` and `step`; `getA` only clears `busy`. -/
theorem unwind_getA {val : State → Nat} {t : Shadow} {s s' s₁ : State} {fp : Footprint}
    (hb : t.busy_S = .low) (hs : t.step_S = .low) (h : lowEq t s s')
    (hm : (ImplOf val).getMethod s ⟨.getA, fp⟩ s₁) :
    ∃ s₁', (ImplOf val).getMethod s' ⟨.getA, fp⟩ s₁' ∧ lowEq (taint_getA t).2 s₁ s₁' := by
  obtain ⟨v, hact, rfl, hrdy⟩ := hm
  have hs₁ : s₁ = { s with busy := false } := (congrArg (fun r => r.avAction_) hact).symm
  subst hs₁
  have eu := lowEq_busy h hb
  have es := lowEq_step h hs
  obtain ⟨eA, eB, eP, eC, eS, -⟩ := h
  cases v
  refine ⟨{ s' with busy := false }, ⟨Unit_, rfl, rfl, ?_⟩, ⟨eA, eB, eP, eC, eS, fun _ => rfl⟩⟩
  unfold meth_RDY_getA at hrdy ⊢
  rw [← eu, ← es]
  exact hrdy

/-- The value-level contract: `vLevel t` is the level of the value `getV` returns, so `val` must
agree on low-equivalent states whenever that level is low.

Arguments:
* `val`: the value `getV` returns.
* `vLevel`: its level. -/
def ValSound (val : State → Nat) (vLevel : Shadow → TwoLevel) : Prop :=
  ∀ t s s', ctrl t = .low → lowEq t s s' → vLevel t = .low → val s = val s'

/-- `getV` from two low-equivalent states, with low control and value levels: the other state
returns the same value, and the states stay low-equivalent.

Proof: `hval` gives the same value; the guard reads `busy` and `step`. -/
theorem unwind_getV {val : State → Nat} {vLevel : Shadow → TwoLevel} {t : Shadow}
    {s s' s₁ : State} {fp : Footprint} (hval : ValSound val vLevel) (hc : ctrl t = .low)
    (hv : vLevel t = .low) (h : lowEq t s s')
    (hm : (ImplOf val).getMethod s ⟨.getV, fp⟩ s₁) :
    ∃ s₁', (ImplOf val).getMethod s' ⟨.getV, fp⟩ s₁' ∧ lowEq t s₁ s₁' := by
  obtain ⟨v, hact, rfl, hrdy⟩ := hm
  have hval_s : val s = v := congrArg (fun r => r.avValue_) hact
  have hs₁ : s₁ = s := (congrArg (fun r => r.avAction_) hact).symm
  subst hs₁
  have heq : val s = val s' := hval t s s' hc h hv
  obtain ⟨hb, -, hst⟩ := ctrl_parts hc
  have eu := lowEq_busy h hb
  have es := lowEq_step h hst
  refine ⟨s', ⟨v, ?_, rfl, ?_⟩, h⟩
  · unfold getVWith
    rw [← heq, hval_s]
  · unfold meth_RDY_getV at hrdy ⊢
    rw [← eu, ← es]
    exact hrdy

/-! ## What the observer sees, and when the taint reports a leak -/

/-- Shadows the taint can reach: from all-low, through any rule or method, whether or not its guard
holds. This over-approximates the shadows of reachable configurations, and it is finite, so
properties of it can be checked case by case.

Arguments:
* `lv`: the levels of the arguments of `put`. -/
inductive ShadowReach (lv : List TwoLevel) : Shadow → Prop where
  | init : ShadowReach lv lowShadow
  | rule (r : Rule) {t : Shadow} : ShadowReach lv t → ShadowReach lv (taintRule r t)
  | meth (m : Method) {t : Shadow} : ShadowReach lv t → ShadowReach lv (taintMethod lv m t).2

/-- No observable leak at shadow `t`: every method guard is low (so the observer cannot learn
anything from when a method is ready), and the value `getV` returns is low.

Arguments:
* `vLevel`: the level of the value `getV` returns.
* `t`: the shadow. -/
def NoLeak (vLevel : Shadow → TwoLevel) (t : Shadow) : Prop :=
  (∀ m, guardLevel m t = .low) ∧ vLevel t = .low

/-- A configuration is tainted when the observer could see a high value: a method guard is high,
or `getV` returns a high value. This replaces the earlier `prod_S = .high`, which ignored the
guards and what `getV` actually returns.

Arguments:
* `vLevel`: the level of the value `getV` returns.
* `c`: the configuration. -/
def tainted (vLevel : Shadow → TwoLevel) (c : Config) : Prop := ¬ NoLeak vLevel c.2

/-- No leak means `busy`, `step` and the returned value are low.

Proof: The `put` guard is `busy`; the `getV` guard is `busy ⊔ step`. -/
theorem noLeak_parts {vLevel : Shadow → TwoLevel} {t : Shadow} (h : NoLeak vLevel t) :
    t.busy_S = .low ∧ t.step_S = .low ∧ vLevel t = .low := by
  obtain ⟨hg, hv⟩ := h
  have hput : t.busy_S = .low := hg .put
  have hgetV : t.busy_S ⊔ t.step_S = .low := hg .getV
  exact ⟨hput, low_of_sup_right hgetV, hv⟩

/-- If no reachable shadow leaks, the control level stays low.

Proof: One `mulStep` joins the control level into `step`, which the `getV` guard reads. -/
theorem ctrl_low {lv : List TwoLevel} {vLevel : Shadow → TwoLevel}
    (hsafe : ∀ t, ShadowReach lv t → NoLeak vLevel t) {t : Shadow} (ht : ShadowReach lv t) :
    ctrl t = .low := by
  have h := (noLeak_parts (hsafe _ (ShadowReach.rule .mulStep ht))).2.1
  have h' : t.step_S ⊔ ctrl t = .low := h
  exact low_of_sup_right h'

/-! ## Taint soundness -/

/-- Taint soundness: if no shadow the taint can reach leaks, `ImplOf val` is FNI for the policy
`lv`. The proof follows the two runs in lock-step, keeping them low-equivalent under the shadow;
it never looks at the policy except through the taint.

Proof: Each simulation relates states that are low-equivalent under some reachable shadow. A rule
step is matched by the same rule (`unwind_rule`); `put` by `put` with the other arguments
(`unwind_put`); `getA` and `getV` by themselves (`unwind_getA`, `unwind_getV`). -/
theorem taint_implies_FNI (lv : List TwoLevel) (val : State → Nat)
    (vLevel : Shadow → TwoLevel) (hval : ValSound val vLevel)
    (hsafe : ∀ t, ShadowReach lv t → NoLeak vLevel t) (d1 d2 : Word) :
    equivalence (ImplOf val) (overwrite (fix lv d1 d2) (ImplOf val)) := by
  constructor
  -- `ImplOf val` is simulated by `M0Of val lv d1 d2`
  · unfold simulation
    refine ⟨fun i j => ∃ t, ShadowReach lv t ∧ lowEq t i j, ?_, ?_, ?_⟩
    · intro i h
      exact ⟨i, h, lowShadow, .init, lowEq_refl⟩
    · rintro i i' j hr ⟨t, ht, hlow⟩
      obtain ⟨r, j', hj, hlow'⟩ := unwind_rule (ctrl_low hsafe ht) hlow hr
      exact ⟨j', .single hj, taintRule r t, .rule r ht, hlow'⟩
    · rintro i ⟨name, fp⟩ i' j hm ⟨t, ht, hlow⟩
      have hc := ctrl_low hsafe ht
      obtain ⟨hgb, hgs, hgv⟩ := noLeak_parts (hsafe t ht)
      cases name
      · -- put: `M0` runs `put` with the high arguments replaced
        obtain ⟨v1, v2, v, hact, rfl, hrdy⟩ := hm
        have hi' : i' = init_state v1 v2 := (congrArg (fun r => r.avAction_) hact).symm
        subst hi'
        cases v
        refine ⟨init_state (ow (argLevel lv .put 0) d1 v1) (ow (argLevel lv .put 1) d2 v2),
          init_state (ow (argLevel lv .put 0) d1 v1) (ow (argLevel lv .put 1) d2 v2),
          ⟨⟨.put, Footprint.arg2 (ow (argLevel lv .put 0) d1 v1)
              (ow (argLevel lv .put 1) d2 v2) Unit_⟩,
            .inl ⟨v1, v2, Unit_, rfl, rfl⟩,
            ⟨ow (argLevel lv .put 0) d1 v1, ow (argLevel lv .put 1) d2 v2, Unit_, rfl, rfl,
              rdy_put_transfer (lowEq_busy hlow hgb) hrdy⟩⟩,
          .refl, (taint_put lv t).2, .meth .put ht,
          unwind_put (fun hl => by simp only [hl, ow]) (fun hl => by simp only [hl, ow])⟩
      · -- getA
        obtain ⟨j', hj, hlow'⟩ := unwind_getA hgb hgs hlow hm
        exact ⟨j', j', ⟨⟨.getA, fp⟩, .inr ⟨fun h => by cases h, rfl⟩, hj⟩, .refl,
          (taint_getA t).2, .meth .getA ht, hlow'⟩
      · -- getV
        obtain ⟨j', hj, hlow'⟩ := unwind_getV hval hc hgv hlow hm
        exact ⟨j', j', ⟨⟨.getV, fp⟩, .inr ⟨fun h => by cases h, rfl⟩, hj⟩, .refl,
          t, ht, hlow'⟩
  -- `M0Of val lv d1 d2` is simulated by `ImplOf val`
  · unfold simulation
    refine ⟨fun j i => ∃ t, ShadowReach lv t ∧ lowEq t j i, ?_, ?_, ?_⟩
    · intro j h
      exact ⟨j, h, lowShadow, .init, lowEq_refl⟩
    · rintro j j' i hr ⟨t, ht, hlow⟩
      obtain ⟨r, i', hi, hlow'⟩ := unwind_rule (val := val) (ctrl_low hsafe ht) hlow hr
      exact ⟨i', .single hi, taintRule r t, .rule r ht, hlow'⟩
    · rintro j ⟨name, fp⟩ j' i ⟨e', hfix, hm⟩ ⟨t, ht, hlow⟩
      have hc := ctrl_low hsafe ht
      obtain ⟨hgb, hgs, hgv⟩ := noLeak_parts (hsafe t ht)
      cases name
      · -- put: `M0` ran `put` with the high arguments replaced; `ImplOf val` runs the original
        rcases hfix with ⟨v1, v2, v, he, rfl⟩ | ⟨hne, -⟩
        · cases he
          cases v
          obtain ⟨w1, w2, w, hact, hfp, hrdy⟩ := hm
          cases hfp
          have hj' : j' = init_state (ow (argLevel lv .put 0) d1 v1)
              (ow (argLevel lv .put 1) d2 v2) :=
            (congrArg (fun r => r.avAction_) hact).symm
          subst hj'
          refine ⟨init_state v1 v2, init_state v1 v2,
            ⟨v1, v2, Unit_, rfl, rfl, rdy_put_transfer (lowEq_busy hlow hgb) hrdy⟩,
            .refl, (taint_put lv t).2, .meth .put ht,
            unwind_put (fun hl => by simp only [hl, ow]) (fun hl => by simp only [hl, ow])⟩
        · exact (hne rfl).elim
      · -- getA: `fix` leaves the label unchanged
        rcases hfix with ⟨v1, v2, v, he, -⟩ | ⟨-, rfl⟩
        · cases he
        · obtain ⟨i', hi, hlow'⟩ := unwind_getA hgb hgs hlow hm
          exact ⟨i', i', hi, .refl, (taint_getA t).2, .meth .getA ht, hlow'⟩
      · -- getV: `fix` leaves the label unchanged
        rcases hfix with ⟨v1, v2, v, he, -⟩ | ⟨-, rfl⟩
        · cases he
        · obtain ⟨i', hi, hlow'⟩ := unwind_getV hval hc hgv hlow hm
          exact ⟨i', i', hi, .refl, t, ht, hlow'⟩

/-! ## The multiplier -/

/-- The level of the value `ImplModule`'s `getV` returns: `prod`, joined with the guard level, as
in `taint_getV`.

Arguments:
* `t`: the shadow. -/
def prodLevel (t : Shadow) : TwoLevel := t.prod_S ⊔ (t.busy_S ⊔ t.step_S)

/-- `prodLevel` is a sound level for `prod`.

Proof: A low `prodLevel` makes `prod_S` low. -/
theorem prod_sound : ValSound (fun s => s.prod) prodLevel := by
  intro t s s' _ h hv
  have hv' : t.prod_S ⊔ (t.busy_S ⊔ t.step_S) = .low := hv
  obtain ⟨-, -, eP, -, -, -⟩ := h
  exact eP (low_of_sup_left hv')

/-- Taint soundness for the multiplier: if no shadow the taint can reach leaks, `ImplModule` is
FNI for `lv`.

Proof: `taint_implies_FNI` for `ImplOf (·.prod)`, which is `ImplModule`. -/
theorem taint_implies_FNI_mult (lv : List TwoLevel)
    (hsafe : ∀ t, ShadowReach lv t → NoLeak prodLevel t) (d1 d2 : Word) :
    equivalence ImplModule (M0 lv d1 d2) := by
  show equivalence ImplModule (overwrite (fix lv d1 d2) ImplModule)
  rw [← implOf_prod]
  exact taint_implies_FNI lv (fun s => s.prod) prodLevel prod_sound hsafe d1 d2

/-- Contrapositive: if the multiplier is not FNI for `lv`, the taint reports a leak.

Proof: By contradiction with `taint_implies_FNI_mult`. -/
theorem leak_of_not_FNI (lv : List TwoLevel) (d1 d2 : Word)
    (h : ¬ equivalence ImplModule (M0 lv d1 d2)) :
    ∃ t, ShadowReach lv t ∧ ¬ NoLeak prodLevel t :=
  Classical.byContradiction fun hall =>
    h (taint_implies_FNI_mult lv
      (fun t ht => Classical.byContradiction fun hn => hall ⟨t, ht, hn⟩) d1 d2)

/-- With `b` secret, the taint rejects the multiplier: after `put` and one `mulStep`, `prod` is
high, so `getV` would return a high value. This is right: `getV` returns `a * b`.

Proof: Compute the shadow. -/
theorem mult_secret_b_leaks : ∃ t, ShadowReach [.low, .high] t ∧ ¬ NoLeak prodLevel t :=
  ⟨_, .rule .mulStep (.meth .put .init), fun h => absurd (noLeak_parts h).2.2 (by decide)⟩

/-! ## `ConstantModule`: secure, and the taint now says so

`ConstantModule`'s `getV` always returns `0`. With `b` secret it is FNI, and the taint proves it:
the returned value has only the guard's level, and `b` never reaches the guards. -/

/-- `ConstantModule`: `ImplModule` whose `getV` always returns `0`. -/
abbrev ConstImpl : Bluespec.Module Rule Method := ImplOf (fun _ => 0)

/-- The level of the value `ConstantModule`'s `getV` returns: only the guard level.

Arguments:
* `t`: the shadow. -/
def constLevel (t : Shadow) : TwoLevel := t.busy_S ⊔ t.step_S

/-- `constLevel` is a sound level for the constant `0`.

Proof: `0 = 0`. -/
theorem const_sound : ValSound (fun _ => 0) constLevel := fun _ _ _ _ _ _ => rfl

/-- The control fields stay low.

Arguments:
* `t`: the shadow. -/
def ctrlLowInv (t : Shadow) : Prop := t.busy_S = .low ∧ t.a_S = .low ∧ t.step_S = .low

/-- `mulStep` keeps the control fields low.

Proof: The new `step_S` is `step_S ⊔ ctrl`, all low. -/
theorem inv_mulStep {t : Shadow} (h : ctrlLowInv t) : ctrlLowInv (taint_mulStep t) := by
  obtain ⟨hb, ha, hs⟩ := h
  refine ⟨hb, ha, ?_⟩
  show t.step_S ⊔ (t.busy_S ⊔ t.a_S ⊔ t.step_S) = .low
  exact sup_low hs (sup_low (sup_low hb ha) hs)

/-- `mulStepFast` keeps the control fields low.

Proof: The new `step_S` is `ctrl`, low. -/
theorem inv_mulStepFast {t : Shadow} (h : ctrlLowInv t) : ctrlLowInv (taint_mulStepFast t) := by
  obtain ⟨hb, ha, hs⟩ := h
  refine ⟨hb, ha, ?_⟩
  show t.busy_S ⊔ t.a_S ⊔ t.step_S = .low
  exact sup_low (sup_low hb ha) hs

/-- `put` with `a` public keeps the control fields low.

Proof: Every field becomes `busy_S`, except `a_S` (`low ⊔ busy_S`) and `b_S`. -/
theorem inv_put {t : Shadow} (h : ctrlLowInv t) :
    ctrlLowInv (taint_put [.low, .high] t).2 := by
  obtain ⟨hb, -, -⟩ := h
  refine ⟨hb, ?_, hb⟩
  show argLevel [.low, .high] .put 0 ⊔ t.busy_S = .low
  exact sup_low rfl hb

/-- `getA` keeps the control fields low.

Proof: The new `busy_S` is `busy_S ⊔ step_S`, low. -/
theorem inv_getA {t : Shadow} (h : ctrlLowInv t) : ctrlLowInv (taint_getA t).2 := by
  obtain ⟨hb, ha, hs⟩ := h
  refine ⟨?_, ha, hs⟩
  show t.busy_S ⊔ t.step_S = .low
  exact sup_low hb hs

/-- With `a` public and `b` secret, every reachable shadow keeps the control fields low.

Proof: By induction on `ShadowReach`, with the `inv_*` lemmas. -/
theorem inv_secret_b {t : Shadow} (h : ShadowReach [.low, .high] t) : ctrlLowInv t := by
  induction h with
  | init => exact ⟨rfl, rfl, rfl⟩
  | rule r _ ih =>
    cases r
    · exact inv_mulStep ih
    · exact inv_mulStepFast ih
  | meth m _ ih =>
    cases m
    · exact inv_put ih
    · exact inv_getA ih
    · exact ih

/-- Low control fields mean no leak for `ConstantModule`.

Proof: The guards and `constLevel` only read `busy` and `step`. -/
theorem noLeak_of_inv {t : Shadow} (h : ctrlLowInv t) : NoLeak constLevel t := by
  obtain ⟨hb, -, hs⟩ := h
  refine ⟨fun m => ?_, sup_low hb hs⟩
  cases m
  · exact hb
  · exact sup_low hb hs
  · exact sup_low hb hs

/-- `ConstantModule` is FNI with `b` secret, and the taint proves it. This is the non-vacuous
instance: the policy has a high input, yet the taint reports no leak.

Proof: `taint_implies_FNI` with `inv_secret_b` and `noLeak_of_inv`. -/
theorem const_FNI_secret_b (d1 d2 : Word) :
    equivalence ConstImpl (overwrite (fix [.low, .high] d1 d2) ConstImpl) :=
  taint_implies_FNI [.low, .high] (fun _ => 0) constLevel const_sound
    (fun _ ht => noLeak_of_inv (inv_secret_b ht)) d1 d2

/-! ## Reachable configurations (dynamic view) -/

inductive Reachable (lv : List TwoLevel) : Config → Prop where
  | init : Reachable lv initConfig
  | rule (r : Rule) {c : Config} : Reachable lv c → Reachable lv (runRule r c)
  | call (m : Method) (vs : List Word) {c : Config} :
      Reachable lv c → Reachable lv (runMethod lv m vs c).2

theorem reach_norm {lv : List TwoLevel} {c : Config} :
    Reachable lv c ↔ Reachable (norm lv) c := by
  constructor
  · intro h
    induction h with
    | init => exact .init
    | rule r _ ih => exact .rule r ih
    | call m vs _ ih =>
        rw [runMethod_norm lv]
        exact .call m vs ih
  · intro h
    induction h with
    | init => exact .init
    | rule r _ ih => exact .rule r ih
    | call m vs _ ih =>
        rw [← runMethod_norm lv]
        exact .call m vs ih

def bad (lv : List TwoLevel) : Config :=
  runRule .mulStep (runMethod lv .put [3, 4] initConfig).2

theorem reach_bad (lv : List TwoLevel) : Reachable lv (bad lv) :=
  .rule .mulStep (.call .put [3, 4] .init)

example : (bad [.high, .low]).2.prod_S = .high := by native_decide

example : (bad [.low, .low]).2.prod_S = .low := by native_decide

/-- With `a` secret, `getV` would return a high value in `bad`. -/
example : prodLevel (bad [.high, .low]).2 = .high := by native_decide

/-! ## All-low policies (no secret input)

`equivalence_low` is the policy-level fact that a policy without secrets is trivially FNI: `fix` is
then the identity. It does not involve the taint. -/

section Low

variable {lv : List TwoLevel} (h0 : argLevel lv .put 0 = .low) (h1 : argLevel lv .put 1 = .low)
include h0 h1

theorem fix_self {d1 d2 : Word} {s s' : ImplModule.State} {e : Label Method}
    (h : ImplModule.getMethod s e s') : fix lv d1 d2 e e := by
  obtain ⟨name, fp⟩ := e
  cases name with
  | put =>
      obtain ⟨v1, v2, v, -, rfl, -⟩ := h
      refine .inl ⟨v1, v2, v, rfl, ?_⟩
      rw [h0, h1]
      rfl
  | getA => exact .inr ⟨(fun h => by cases h), rfl⟩
  | getV => exact .inr ⟨(fun h => by cases h), rfl⟩

theorem fix_low_eq {d1 d2 : Word} {e e' : Label Method} (h : fix lv d1 d2 e e') :
    e' = e := by
  rcases h with ⟨v1, v2, v, rfl, rfl⟩ | ⟨-, rfl⟩
  · rw [h0, h1]
    rfl
  · rfl

theorem equivalence_low (d1 d2 : Word) : equivalence ImplModule (M0 lv d1 d2) := by
  constructor
  · unfold simulation
    refine ⟨fun i s => i = s, ?_, ?_, ?_⟩
    · intro i h
      exact ⟨i, h, rfl⟩
    · rintro i i' s h rfl
      exact ⟨i', .single h, rfl⟩
    · rintro i m i' s h rfl
      exact ⟨i', i', ⟨m, fix_self h0 h1 h, h⟩, .refl, rfl⟩
  · unfold simulation
    refine ⟨fun s i => s = i, ?_, ?_, ?_⟩
    · intro s h
      exact ⟨s, h, rfl⟩
    · rintro s s' i h rfl
      exact ⟨s', .single h, rfl⟩
    · rintro s m s' i ⟨e', hf, h⟩ rfl
      have he := fix_low_eq h0 h1 hf
      subst he
      exact ⟨s', s', h, .refl, rfl⟩

end Low

end ReachingStar.Bluespec.Multiplier.Taint
