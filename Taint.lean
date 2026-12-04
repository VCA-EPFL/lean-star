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

def idleI : ImplModule.State :=
  { a := 0, b := 0, prod := 0, carry := 0, step := 0, busy := false }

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

def tainted (c : Config) : Prop := c.2.prod_S = .high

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

theorem untainted_forces_low {lv : List TwoLevel}
    (h : ∀ c, Reachable lv c → ¬ tainted c) :
    argLevel lv .put 0 = .low ∧ argLevel lv .put 1 = .low := by
  have hn : ∀ c, Reachable [argLevel lv .put 0, argLevel lv .put 1] c → ¬ tainted c :=
    fun c hc => h c ((reach_norm (lv := lv)).mpr hc)
  generalize argLevel lv .put 0 = x at hn ⊢
  generalize argLevel lv .put 1 = y at hn ⊢
  cases x <;> cases y
  · exact ⟨rfl, rfl⟩
  all_goals exact (hn _ (reach_bad _) (by unfold tainted; native_decide)).elim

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

theorem untainted_implies_NFI (lv : List TwoLevel) (d1 d2 : Word)
    (h : ∀ c, Reachable lv c → ¬ tainted c) :
    equivalence ImplModule (M0 lv d1 d2) := by
  obtain ⟨h0, h1⟩ := untainted_forces_low h
  exact equivalence_low h0 h1 d1 d2

theorem not_NFI_implies_tainted (lv : List TwoLevel) (d1 d2 : Word) :
    ¬ equivalence ImplModule (M0 lv d1 d2) → ∃ c, Reachable lv c ∧ tainted c :=
  fun hn => Classical.byContradiction fun hall =>
    hn (untainted_implies_NFI lv d1 d2 fun c hc ht => hall ⟨c, hc, ht⟩)


