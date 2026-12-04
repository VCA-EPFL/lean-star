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

inductive Instr where
  | rule (r : Rule)
  | call (m : Method) (vs : List Word)

abbrev Program := List Instr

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

def runInstr : Instr → Config → List (Nat × TwoLevel) × Config
  | .rule r, c => ([], runRule r c)
  | .call m vs, c =>
      let (o, c') := runMethod lv m vs c
      ([o], c')




def stepAcc (acc : List (Nat × TwoLevel) × Config) (a : Instr) :
    List (Nat × TwoLevel) × Config :=
  (acc.1 ++ (runInstr lv a acc.2).1, (runInstr lv a acc.2).2)

def runProgram (p : Program) (c : Config) : List (Nat × TwoLevel) :=
  (p.foldl (stepAcc lv) ([], c)).1

def untainted (p : Program) : Prop :=
  ∀ o ∈ runProgram lv p initConfig, o.2 = .low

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

theorem runInstr_norm : runInstr lv = runInstr (norm lv) := by
  funext a c
  cases a with
  | rule r => rfl
  | call m vs =>
      unfold runInstr
      rw [runMethod_norm lv]

theorem stepAcc_norm : stepAcc lv = stepAcc (norm lv) := by
  funext acc a
  unfold stepAcc
  rw [runInstr_norm lv]

theorem runProgram_norm (p : Program) (c : Config) :
    runProgram lv p c = runProgram (norm lv) p c := by
  unfold runProgram
  rw [stepAcc_norm lv]

end Levels

def settleProg : Nat → Program
  | 0 => []
  | n + 1 => .rule .mulStepFast :: .rule .mulStep :: settleProg n

def witness : Program :=
  [.call .put [3, 4]] ++ settleProg (width + 1) ++ [.call .getV []]

example : runProgram [.high, .low] witness initConfig = [(0, .low), (12, .high)] := by
  native_decide

example : runProgram [.low, .low] witness initConfig = [(0, .low), (12, .low)] := by
  native_decide

theorem untainted_forces_low {lv : List TwoLevel} (h : ∀ p, untainted lv p) :
    argLevel lv .put 0 = .low ∧ argLevel lv .put 1 = .low := by
  have hn : ∀ p, untainted [argLevel lv .put 0, argLevel lv .put 1] p :=
    fun p o ho => h p o (by rw [runProgram_norm]; exact ho)
  generalize argLevel lv .put 0 = x at hn ⊢
  generalize argLevel lv .put 1 = y at hn ⊢
  cases x <;> cases y
  · exact ⟨rfl, rfl⟩
  all_goals exact absurd (hn witness (12, .high) (by native_decide)) (by decide)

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
    (h : ∀ p, untainted lv p) :
    equivalence ImplModule (M0 lv d1 d2) := by
  obtain ⟨h0, h1⟩ := untainted_forces_low h
  exact equivalence_low h0 h1 d1 d2

theorem not_NFI_implies_tainted (lv : List TwoLevel) (d1 d2 : Word) :
    ¬ equivalence ImplModule (M0 lv d1 d2) → ∃ p, ¬ untainted lv p :=
  fun hn => Classical.byContradiction fun hall =>
    hn (untainted_implies_NFI lv d1 d2 fun p =>
      Classical.byContradiction fun hp => hall ⟨p, hp⟩)

theorem ite_bsv_rec {α : Type} {P : α → Prop} (b : t_bool) (x y : α) (hx : P x) (hy : P y) :
    P (ite_bsv b x y) := by
  unfold ite_bsv
  split <;> assumption

theorem taintRule_low (r : Rule) : taintRule r lowShadow = lowShadow := by
  cases r <;> rfl

theorem taintMethod_low (m : Method) : taintMethod [.low, .low] m lowShadow = (.low, lowShadow) := by
  cases m <;> rfl

theorem runRule_low (r : Rule) (c : Config) (hc : c.2 = lowShadow) :
    (runRule r c).2 = lowShadow := by
  cases r <;> simp only [runRule] <;>
    exact ite_bsv_rec (P := fun c' : Config => c'.2 = lowShadow) _ _ _
      (by rw [hc, taintRule_low]) hc

theorem runMethod_low (m : Method) (vs : List Word) (c : Config) (hc : c.2 = lowShadow) :
    (runMethod [.low, .low] m vs c).1.2 = .low ∧ (runMethod [.low, .low] m vs c).2.2 = lowShadow := by
  cases m <;> simp only [runMethod, hc, taintMethod_low] <;>
    exact ite_bsv_rec (P := fun x : (Nat × TwoLevel) × Config => x.1.2 = .low ∧ x.2.2 = lowShadow)
      _ _ _ ⟨rfl, rfl⟩ ⟨rfl, hc⟩

theorem runInstr_low (a : Instr) (c : Config) (hc : c.2 = lowShadow) :
    (∀ o ∈ (runInstr [.low, .low] a c).1, o.2 = .low) ∧
      (runInstr [.low, .low] a c).2.2 = lowShadow := by
  cases a with
  | rule r => exact ⟨(fun o ho => by simp [runInstr] at ho), runRule_low r c hc⟩
  | call m vs =>
      obtain ⟨h1, h2⟩ := runMethod_low m vs c hc
      rcases hr : runMethod [.low, .low] m vs c with ⟨o', c'⟩
      rw [hr] at h1 h2
      simp only [runInstr, hr]
      exact ⟨(fun o ho => by rw [List.mem_singleton] at ho; rw [ho]; exact h1), h2⟩

theorem foldl_low (p : Program) (acc : List (Nat × TwoLevel) × Config)
    (h1 : ∀ o ∈ acc.1, o.2 = .low) (h2 : acc.2.2 = lowShadow) :
    ∀ o ∈ (p.foldl (stepAcc [.low, .low]) acc).1, o.2 = .low := by
  induction p generalizing acc with
  | nil => exact h1
  | cons a p ih =>
      obtain ⟨g1, g2⟩ := runInstr_low a acc.2 h2
      rw [List.foldl_cons]
      apply ih
      · intro o ho
        rcases List.mem_append.mp ho with ho | ho
        · exact h1 o ho
        · exact g1 o ho
      · exact g2

theorem untainted_low (p : Program) : untainted [.low, .low] p := by
  intro o ho
  exact foldl_low p ([], initConfig) (by simp) rfl o ho

theorem NFI_low (d1 d2 : Word) : equivalence ImplModule (M0 [.low, .low] d1 d2) :=
  untainted_implies_NFI [.low, .low] d1 d2 untainted_low

theorem rule_det {s s1 s2 : ImplModule.State} (h1 : ImplModule.getARule s s1)
    (h2 : ImplModule.getARule s s2) : s1 = s2 := by
  obtain ⟨r1, h1⟩ := h1
  obtain ⟨r2, h2⟩ := h2
  cases r1 <;> cases r2 <;>
    dsimp [ImplModule, Module.getRule, ofRule, ReachingStar.MultiplierImpl.rule_mulStep,
      ReachingStar.MultiplierImpl.rule_mulStepFast] at h1 h2 <;>
    split at h1 <;> split at h2 <;> simp_all

theorem mulInv_rule {r : Nat} {s s' : ImplModule.State} (h : ImplModule.getARule s s')
    (hi : mulInv r s) : mulInv r s' := by
  have hlt : s.step < ReachingStar.MultiplierImpl.width := by
    have := rule_measure_decreases h
    omega
  obtain ⟨s'', h'', hi''⟩ := mulInv_step hi hlt
  rw [rule_det h h'']
  exact hi''

theorem M0_put {d1 d2 x y : Word} {s s' : ImplModule.State}
    (h : (M0 [.high, .low] d1 d2).getMethod s ⟨.put, Footprint.arg2 x y Unit_⟩ s') :
    s' = { a := d1.toNat, b := y.toNat, prod := 0, carry := 0, step := 0, busy := true } := by
  obtain ⟨e', hfix, hm⟩ := h
  rcases hfix with ⟨v1, v2, v, he, rfl⟩ | ⟨hn, -⟩
  · injection he with _ hfp
    injection hfp with _ _ _ _ hargs _
    injection hargs with _ _ _ ht
    injection ht with _ _ hy _
    have ey : y = v2 := hy
    subst ey
    dsimp [ImplModule, Module.getMethod, ofAVMethod2,
      ReachingStar.MultiplierImpl.meth_put] at hm
    obtain ⟨a1, a2, w, hact, hfp2, -⟩ := hm
    injection hfp2 with _ _ _ _ hargs2 _
    injection hargs2 with _ _ h0 ht2
    injection ht2 with _ _ h1 _
    have e0 : d1 = a1 := h0
    have e1 : y = a2 := h1
    subst e0 e1
    injection hact with _ hact
    exact hact.symm
  · exact absurd rfl hn

theorem mod_word (z : Word) :
    z.toNat * (1 : Word).toNat % ReachingStar.MultiplierImpl.modulus = z.toNat := by
  have h1 : (1 : Word).toNat = 1 := rfl
  rw [h1, Nat.mul_one]
  exact Nat.mod_eq_of_lt z.isLt

theorem rtc_inv {T : Type} {step : T → T → Prop} {Inv : T → Prop}
    (hInv : ∀ s s', step s s' → Inv s → Inv s') {s s' : T}
    (h : Relation.ReflTransGen step s s') (hs : Inv s) : Inv s' := by
  induction h with
  | refl => exact hs
  | tail _ hb ih => exact hInv _ _ hb ih

theorem reach_related_inv {S T : Type}
    (stepA : S → S → Prop) (stepB : T → T → Prop) (φ : S → T → Prop) (Inv : T → Prop)
    (hInv : ∀ s s', stepB s s' → Inv s → Inv s')
    (hint : ∀ i i' s, stepA i i' → φ i s →
      ∃ s', Relation.ReflTransGen stepB s s' ∧ φ i' s')
    {i i' : S} {s : T} (h : Relation.ReflTransGen stepA i i') (hφ : φ i s) (hs : Inv s) :
    ∃ s', φ i' s' ∧ Inv s' := by
  induction h with
  | refl => exact ⟨s, hφ, hs⟩
  | tail _ hr ih =>
      obtain ⟨s₁, h₁, hs₁⟩ := ih
      obtain ⟨s₂, hrtc, h₂⟩ := hint _ _ s₁ hr h₁
      exact ⟨s₂, h₂, rtc_inv hInv hrtc hs₁⟩

theorem not_NFI (d1 d2 : Word) : ¬ equivalence ImplModule (M0 [.high, .low] d1 d2) := by
  rintro ⟨⟨φ, hinit, hint, hext⟩, -⟩
  obtain ⟨x, hx⟩ : ∃ x : Word, x ≠ d1 := by
    by_cases hd : d1 = 0
    · exact ⟨1, by rw [hd]; decide⟩
    · exact ⟨0, fun h => hd h.symm⟩
  let rd := d1.toNat * (1 : Word).toNat % ReachingStar.MultiplierImpl.modulus
  have hInv : ∀ s s', (M0 [.high, .low] d1 d2).getARule s s' → mulInv rd s → mulInv rd s' :=
    fun _ _ h hi => mulInv_rule h hi
  obtain ⟨t0, ht0, hφ0⟩ := hinit _ rfl
  obtain rfl : t0 = ReachingStar.MultiplierImpl.def_state := ht0
  have hfast : Relation.ReflTransGen ImplModule.getARule ReachingStar.MultiplierImpl.def_state
      { ReachingStar.MultiplierImpl.def_state with step := ReachingStar.MultiplierImpl.width } :=
    .single ⟨.mulStepFast, by rfl⟩
  obtain ⟨s1, hφ1, -⟩ :=
    reach_related_inv _ _ φ (fun _ => True) (fun _ _ _ _ => trivial) hint hfast hφ0 trivial
  obtain ⟨_, s2, _, _, hφ2⟩ :=
    hext _ ⟨.getA, Footprint.arg0 Unit_⟩ _ s1 ⟨Unit_, rfl, rfl, rfl⟩ hφ1
  obtain ⟨s3', s3, hm3, hr3, hφ3⟩ :=
    hext _ ⟨.put, Footprint.arg2 x (1 : Word) Unit_⟩ _ s2 ⟨x, 1, Unit_, rfl, rfl, rfl⟩ hφ2
  have hI3' : mulInv rd s3' := by
    rw [M0_put hm3]
    exact mulInv_initial _ _
  have hI3 : mulInv rd s3 := rtc_inv hInv hr3 hI3'
  obtain ⟨t, hrun, hstep, hinv⟩ := mulInv_reaches_done (mulInv_initial x.toNat (1 : Word).toNat)
  obtain ⟨s4, hφ4, hI4⟩ := reach_related_inv _ _ φ (mulInv rd) hInv hint hrun hφ3 hI3
  have hbusy : t.busy = true := hinv.choose_spec.1
  have hgetV : ImplModule.getMethod t ⟨.getV, Footprint.arg0 t.prod⟩ t :=
    ⟨t.prod, rfl, rfl, by simp [ReachingStar.MultiplierImpl.meth_RDY_getV, hbusy, hstep]⟩
  obtain ⟨s', _, hm, _, _⟩ := hext t _ t s4 hgetV hφ4
  obtain ⟨e', hfix, hm'⟩ := hm
  rcases hfix with ⟨_, _, _, he, _⟩ | ⟨-, rfl⟩
  · cases he
  · obtain ⟨v, hact, hfp, hrdy⟩ := hm'
    simp only [ReachingStar.MultiplierImpl.meth_getV, t_actionvalue_.mk.injEq] at hact
    simp only [Footprint.arg0, Footprint.mk.injEq, heq_eq_eq, true_and] at hfp
    have hc : s4.busy = true ∧ s4.step = ReachingStar.MultiplierImpl.width := by
      unfold ReachingStar.MultiplierImpl.meth_RDY_getV at hrdy
      split at hrdy
      · assumption
      · simp at hrdy
    have h1 : t.prod = s4.prod := hfp.trans hact.1.symm
    have hrd : rd = d1.toNat := mod_word d1
    rw [mulInv_done hinv hstep, mulInv_done hI4 hc.2, mod_word, hrd] at h1
    exact hx (BitVec.eq_of_toNat_eq h1)

theorem tainted : ¬ untainted [.high, .low] witness :=
  fun h => absurd (h (12, .high) (by native_decide)) (by decide)

end ReachingStar.Bluespec.Multiplier.Taint
