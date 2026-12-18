/-
Shared pieces for steps 3, 4 and 6, built on the definitions of `NFI.lean` and
`SecurityPolicy.lean` (`semF`, `semFAt`, `FNI`, `projectF`, `idx`, `highInputs`).

* Steps of `⟦M⟧^P` and `⟦M⟧^{P_i}`: how to build them and how to take them apart.
* Footprints: equality of masked `put` and `getV` footprints.
* `pol l0 l1`: the multiplier's policy, with the levels `l0`, `l1` of the two arguments of `put` and
  the encoding `g` of their high values. Its indices are `Canon l0 l1`, the pairs of words that are
  `0` at low positions: there is exactly one index per combination of high inputs, so every index is
  used by some `put`. With a larger index type (say all of `Word × Word`), an index that no `put`
  uses would remove `put` from `⟦M⟧^{P_i}`, and FNI would fail for every module.
* `multPolicy = polF .high .low`: the policy of `Multiplier.lean` is the case `a` secret, `b` public.
-/
import Taint

open BluespecPrelude
open BluespecVerification
open ReachingStar.Security
open ReachingStar.MultiplierImpl

/-! ## Steps of the projected LTSs -/

namespace ReachingStar.Security

open ReachingStar.Bluespec

section Steps

variable {R M I : Type} [Zero I] {P : TwoLevelPolicy M} {m : Bluespec.Module R M} {init s s' : m.State}

/-- A step of `⟦M⟧^P` comes from a step of `⟦M⟧_ORAAT`.

Arguments:
* `h`: the step.

Proof: By the definition of `LTS.map`. -/
theorem semF_inv {l : LTSLabel (Label M)} (h : (P.semF m init).Step s l s') :
    ∃ l₀, P.projectF l₀ = l ∧ (m.oraat init).Step s l₀ s' :=
  h

/-- A step of `⟦M⟧^{P_i}` comes from a step of `⟦M⟧_ORAAT` that passes the filter.

Arguments:
* `h`: the step.

Proof: By the definition of `semFAt`. -/
theorem semFAt_inv {g : Label M → I} {i : I} {l : LTSLabel (Label M)}
    (h : (P.semFAt g i m init).Step s l s') :
    ∃ l₀, P.projectF l₀ = l ∧ (m.oraat init).Step s l₀ s' ∧ (P.low l₀ ∨ P.idxL g l₀ = i) :=
  h

/-- A method call is a step of `⟦M⟧^P`, labelled with its projection.

Arguments:
* `h`: the method call.

Proof: `oraat_vis_iff`, then `LTS.map_step`. -/
theorem semF_vis {e : Label M} (h : m.getMethod s e s') :
    (P.semF m init).Step s (P.projectF (.vis e)) s' :=
  LTS.map_step (A := m.oraat init) (f := P.projectF) (l := .vis e) (Module.oraat_vis_iff.mpr h)

/-- A rule step is a `τ` step of `⟦M⟧^P`.

Arguments:
* `h`: the rule step.

Proof: `oraat_tau_iff`, then `LTS.map_step`; `↓F_P` keeps `τ`. -/
theorem semF_tau (h : m.getARule s s') : (P.semF m init).Step s .τ s' :=
  LTS.map_step (A := m.oraat init) (f := P.projectF) (l := .τ) (Module.oraat_tau_iff.mpr h)

/-- Rule steps are `τ*` paths of `⟦M⟧^P`.

Arguments:
* `h`: the rule steps.

Proof: By induction, with `semF_tau`. -/
theorem semF_tauStar (h : Relation.ReflTransGen m.getARule s s') :
    (P.semF m init).TauStar s s' := by
  induction h with
  | refl => exact .refl
  | tail _ hr ih => exact ih.tail (semF_tau hr)

/-- A rule step is a `τ` step of `⟦M⟧^{P_i}`: `τ` passes every filter.

Arguments:
* `h`: the rule step.

Proof: `semFAt_step` with `low_P(τ)`. -/
theorem semFAt_tau {g : Label M → I} {i : I} (h : m.getARule s s') :
    (P.semFAt g i m init).Step s .τ s' :=
  TwoLevelPolicy.semFAt_step (l := .τ) (Module.oraat_tau_iff.mpr h) (.inl trivial)

/-- A method call that passes the filter is a step of `⟦M⟧^{P_i}`.

Arguments:
* `h`: the method call.
* `hk`: it passes the filter.

Proof: `semFAt_step`. -/
theorem semFAt_vis {g : Label M → I} {i : I} {e : Label M} (h : m.getMethod s e s')
    (hk : P.low (.vis e) ∨ P.idxL g (.vis e) = i) :
    (P.semFAt g i m init).Step s (P.projectF (.vis e)) s' :=
  TwoLevelPolicy.semFAt_step (Module.oraat_vis_iff.mpr h) hk

/-- No method label is hidden as `τ` by `P`: every method call is visible.

Arguments:
* `P`: the policy. -/
def NoHigh (P : TwoLevelPolicy M) : Prop := ∀ e : Label M, P.projectF (.vis e) ≠ .τ

/-- When no method is hidden, a `τ` step of `⟦M⟧^{P_i}` is a rule step.

Arguments:
* `hP`: no method is hidden.
* `h`: the `τ` step.

Proof: A `τ` label comes from `τ`, which is a rule step, or from a hidden method, which `hP`
excludes. -/
theorem semFAt_tau_rule {g : Label M → I} {i : I} (hP : NoHigh P)
    (h : (P.semFAt g i m init).Step s .τ s') : m.getARule s s' := by
  obtain ⟨l₀, hl, hs, -⟩ := semFAt_inv h
  cases l₀ with
  | τ => exact Module.oraat_tau_iff.mp hs
  | vis e => exact absurd hl (hP e)

/-- When no method is hidden, a `τ*` path of `⟦M⟧^{P_i}` is a sequence of rule steps.

Arguments:
* `hP`: no method is hidden.
* `h`: the path.

Proof: By induction, with `semFAt_tau_rule`. -/
theorem semFAt_tauStar_rules {g : Label M → I} {i : I} (hP : NoHigh P)
    (h : (P.semFAt g i m init).TauStar s s') : Relation.ReflTransGen m.getARule s s' := by
  induction h with
  | refl => exact .refl
  | tail _ hst ih => exact ih.tail (semFAt_tau_rule hP hst)

end Steps

/-- In a low label, every argument is low.

Arguments:
* `h`: the label is low.
* `k`: an argument position.

Proof: `IsLow` gives the levels, all low. -/
theorem argLevel_low_of_isLow {M : Type} {P : TwoLevelPolicy M} {e : Label M} (h : P.IsLow e)
    (k : e.footprint.α) : P.argLevel e k = .low := by
  obtain ⟨lv, hP, hargs, -⟩ := h
  simp only [TwoLevelPolicy.argLevel, hP]
  exact hargs k

/-! ## Footprints -/

/-- Equal footprints have equal arguments.

Arguments:
* `h`: the footprints are equal.

Proof: Substitute. -/
theorem fp_args_heq {fp fp' : Footprint} (h : fp = fp') : HEq fp.args fp'.args := by
  subst h
  exact HEq.rfl

/-- Equal footprints have equal return values.

Arguments:
* `h`: the footprints are equal.

Proof: Substitute. -/
theorem fp_ret_heq {fp fp' : Footprint} (h : fp = fp') : HEq fp.ret fp'.ret := by
  subst h
  exact HEq.rfl

/-- Footprints that differ only in their arguments are equal when the arguments are.

Arguments:
* `h`: the arguments are equal.

Proof: Substitute. -/
theorem fp_mk_congr {V α : Type} {f : α → Type} {l : List α} {x y : HVector f l} {r : V}
    (h : x = y) : Footprint.mk V α f l x r = Footprint.mk V α f l y r := by
  subst h
  rfl

/-- Two-element vectors are equal only if their elements are.

Arguments:
* `h`: the vectors are equal.

Proof: Injectivity of `cons`. -/
theorem hv2_inj {α : Type} {f : α → Type} {i j : α} {x x' : f i} {y y' : f j}
    (h : (HVector.cons x (HVector.cons y HVector.nil) : HVector f [i, j]) =
      HVector.cons x' (HVector.cons y' HVector.nil)) : x = x' ∧ y = y' := by
  first
    | (cases h; exact ⟨rfl, rfl⟩)
    | (injection h with h1 h2
       injection h2 with h3 h4
       first | exact ⟨h1, h3⟩ | exact ⟨eq_of_heq h1, eq_of_heq h3⟩)

/-- Mapping over two-element vectors gives equal results when it does on each element.

Arguments:
* `g`: the function mapped.
* `hx`, `hy`: it agrees on each element.

Proof: Unfold `map` and rewrite. -/
theorem hv2_map_congr {α : Type} {f B : α → Type} (g : ∀ k, f k → B k) {i j : α}
    {x x' : f i} {y y' : f j} (hx : g i x = g i x') (hy : g j y = g j y') :
    HVector.map g (HVector.cons x (HVector.cons y HVector.nil) : HVector f [i, j]) =
      HVector.map g (HVector.cons x' (HVector.cons y' HVector.nil) : HVector f [i, j]) := by
  first
    | (simp only [HVector.map, hx, hy]; done)
    | (simp only [HVector.map]; rw [hx, hy])

/-- Masking two-argument footprints gives the same footprint when the masked arguments agree.

Arguments:
* `v`: the return value.
* `L`: the argument levels.
* `r`: the return level.
* `ha`, `hb`: the masked arguments agree.

Proof: Only the arguments differ; `hv2_map_congr` and `fp_mk_congr`. -/
theorem mask_arg2_congr {A1 A2 V : Type} {a a' : A1} {b b' : A2} (v : V) (L : Fin 2 → TwoLevel)
    (r : TwoLevel) (ha : maskOpt (L 0) a = maskOpt (L 0) a')
    (hb : maskOpt (L 1) b = maskOpt (L 1) b') :
    maskFootprint (Footprint.arg2 a b v) L r = maskFootprint (Footprint.arg2 a' b' v) L r := by
  unfold maskFootprint
  have key := hv2_map_congr (f := (Footprint.arg2 a b v).f) (i := (0 : Fin 2)) (j := (1 : Fin 2))
    (fun k x => maskOpt (L k) x) ha hb
  exact fp_mk_congr key

/-- Equal masked two-argument footprints have equal masked arguments.

Arguments:
* `h`: the masked footprints are equal.

Proof: Their argument vectors are equal (`fp_args_heq`); then `hv2_inj`. -/
theorem mask_arg2_inj {A1 A2 V : Type} {a a' : A1} {b b' : A2} {v v' : V}
    {L L' : Fin 2 → TwoLevel} {r r' : TwoLevel}
    (h : maskFootprint (Footprint.arg2 a b v) L r = maskFootprint (Footprint.arg2 a' b' v') L' r') :
    maskOpt (L 0) a = maskOpt (L' 0) a' ∧ maskOpt (L 1) b = maskOpt (L' 1) b' := by
  have hargs := eq_of_heq (fp_args_heq h)
  have key := hv2_inj (f := fun k => Option ((Footprint.arg2 a b v).f k)) (i := (0 : Fin 2))
    (j := (1 : Fin 2)) hargs
  exact key

end ReachingStar.Security

/-! ## The multiplier's policy -/

namespace ReachingStar.Bluespec.Multiplier.Taint

/-- A `Fin 2` is `0` or `1`.

Arguments:
* `k`: the position.

Proof: By cases. -/
theorem fin2 (k : Fin 2) : k = 0 ∨ k = 1 := by
  match k with
  | ⟨0, _⟩ => exact .inl rfl
  | ⟨1, _⟩ => exact .inr rfl
  | ⟨n + 2, h⟩ => exact absurd h (by omega)

/-- Keeps a value at a high position and zeroes it at a low one.

Arguments:
* the level of the position.
* the value. -/
def keep : TwoLevel → Word → Word
  | .low,  _ => 0
  | .high, x => x

/-- `keep` fixes `0`.

Proof: By cases on the level. -/
theorem keep_zero (l : TwoLevel) : keep l 0 = 0 := by
  cases l <;> rfl

/-- `keep` is idempotent.

Proof: By cases on the level. -/
theorem keep_keep (l : TwoLevel) (x : Word) : keep l (keep l x) = keep l x := by
  cases l <;> rfl

/-- `keep` after overwriting gives the kept overwrite value.

Proof: By cases on the level. -/
theorem keep_ow (l : TwoLevel) (d x : Word) : keep l (ow l d x) = keep l d := by
  cases l <;> rfl

/-- The indices: one per combination of high inputs of `put`, as a pair of words that is `0` at low
positions.

Arguments:
* `l0`, `l1`: the levels of the arguments of `put`. -/
abbrev Canon (l0 l1 : TwoLevel) : Type :=
  {d : Word × Word // keep l0 d.1 = d.1 ∧ keep l1 d.2 = d.2}

/-- The default index: both words `0`. -/
instance (l0 l1 : TwoLevel) : Zero (Canon l0 l1) := ⟨⟨(0, 0), keep_zero l0, keep_zero l1⟩⟩

/-- The index of the high inputs of `put a b`.

Arguments:
* `l0`, `l1`: the levels.
* `a`, `b`: the arguments. -/
def canon (l0 l1 : TwoLevel) (a b : Word) : Canon l0 l1 :=
  ⟨(keep l0 a, keep l1 b), keep_keep l0 a, keep_keep l1 b⟩

/-- The two-level policy: `put`'s arguments have levels `l0`, `l1`; every return value is low.
This is `Module.twoLevelPolicy` with the classification `ruleAt` of the taint.

Arguments:
* `l0`, `l1`: the levels of the arguments of `put`. -/
noncomputable def polF (l0 l1 : TwoLevel) : TwoLevelPolicy Method :=
  ImplModule.twoLevelPolicy (ruleAt [l0, l1])

open Classical in
/-- The encoding of high inputs: the index of the `put` whose high inputs these are, or `0`.

Arguments:
* `l0`, `l1`: the levels.
* `e`: a `highInputs` label. -/
noncomputable def gIdx (l0 l1 : TwoLevel) (e : Label Method) : Canon l0 l1 :=
  if h : ∃ (a b : Word) (v : unit_), e = (polF l0 l1).highInputs ⟨.put, Footprint.arg2 a b v⟩ then
    canon l0 l1 (Classical.choose h) (Classical.choose (Classical.choose_spec h))
  else 0

/-- The multiplier's indexed policy.

Arguments:
* `l0`, `l1`: the levels of the arguments of `put`. -/
noncomputable abbrev pol (l0 l1 : TwoLevel) : IndexedPolicy (Canon l0 l1) Method :=
  { toTwoLevelPolicy := polF l0 l1, g := gIdx l0 l1 }

/-- `multPolicy` of `Multiplier.lean` is `polF .high .low`: `a` secret, `b` public.

Proof: The two classifications agree on every method. -/
theorem multPolicy_eq : multPolicy = polF .high .low := by
  unfold multPolicy polF
  congr 1
  funext n
  cases n <;> rfl

section Lemmas

variable {l0 l1 : TwoLevel}

/-- The levels of a `put` label.

Proof: By definition. -/
theorem polF_put (a b : Word) (v : unit_) :
    polF l0 l1 ⟨.put, Footprint.arg2 a b v⟩ =
      some (EventLevels.ofList (Footprint.arg2 a b v) [l0, l1] .low .low) :=
  rfl

/-- The levels of a `getA` label.

Proof: By definition. -/
theorem polF_getA (fp : Footprint) :
    polF l0 l1 ⟨.getA, fp⟩ = some (EventLevels.ofList fp [] .low .low) :=
  rfl

/-- The levels of a `getV` label.

Proof: By definition. -/
theorem polF_getV (fp : Footprint) :
    polF l0 l1 ⟨.getV, fp⟩ = some (EventLevels.ofList fp [] .low .low) :=
  rfl

/-- The first argument of `put` has level `l0`.

Proof: `ofList_arg2_fst`. -/
theorem argLevel_put0 (a b : Word) (v : unit_) :
    (polF l0 l1).argLevel ⟨.put, Footprint.arg2 a b v⟩ (0 : Fin 2) = l0 := by
  first
    | exact EventLevels.ofList_arg2_fst a b v l0 l1 .low .low
    | (simp only [TwoLevelPolicy.argLevel, polF_put]
       exact EventLevels.ofList_arg2_fst a b v l0 l1 .low .low)

/-- The second argument of `put` has level `l1`.

Proof: `ofList_arg2_snd`. -/
theorem argLevel_put1 (a b : Word) (v : unit_) :
    (polF l0 l1).argLevel ⟨.put, Footprint.arg2 a b v⟩ (1 : Fin 2) = l1 := by
  first
    | exact EventLevels.ofList_arg2_snd a b v l0 l1 .low .low
    | (simp only [TwoLevelPolicy.argLevel, polF_put]
       exact EventLevels.ofList_arg2_snd a b v l0 l1 .low .low)

/-- `put` has a high input when one of its levels is high.

Proof: That argument is high. -/
theorem hasHigh_put (hh : l0 = .high ∨ l1 = .high) (a b : Word) (v : unit_) :
    (polF l0 l1).HasHighInput ⟨.put, Footprint.arg2 a b v⟩ := by
  rcases hh with h | h
  · exact ⟨(0 : Fin 2), (argLevel_put0 a b v).trans h⟩
  · exact ⟨(1 : Fin 2), (argLevel_put1 a b v).trans h⟩

/-- `put` is not low when one of its levels is high.

Proof: A low label has only low arguments. -/
theorem not_isLow_put (hh : l0 = .high ∨ l1 = .high) (a b : Word) (v : unit_) :
    ¬ (polF l0 l1).IsLow ⟨.put, Footprint.arg2 a b v⟩ := by
  intro h
  rcases hh with hh | hh
  · have h0 := argLevel_low_of_isLow h (0 : Fin 2)
    rw [argLevel_put0, hh] at h0
    exact absurd h0 (by decide)
  · have h1 := argLevel_low_of_isLow h (1 : Fin 2)
    rw [argLevel_put1, hh] at h1
    exact absurd h1 (by decide)

/-- With both levels low, `put` is low.

Proof: Both arguments and the return value are low. -/
theorem isLow_put_low (a b : Word) (v : unit_) :
    (polF .low .low).IsLow ⟨.put, Footprint.arg2 a b v⟩ := by
  refine ⟨_, polF_put a b v, fun k => ?_, rfl⟩
  rcases fin2 k with rfl | rfl
  · exact EventLevels.ofList_arg2_fst a b v .low .low .low .low
  · exact EventLevels.ofList_arg2_snd a b v .low .low .low .low

/-- `getA` is low: it has no argument and a low return value.

Proof: The level list is empty. -/
theorem isLow_getA (fp : Footprint) : (polF l0 l1).IsLow ⟨.getA, fp⟩ :=
  ⟨_, polF_getA fp, fun _ => by simp [EventLevels.ofList], rfl⟩

/-- `getV` is low: it has no argument and a low return value.

Proof: The level list is empty. -/
theorem isLow_getV (fp : Footprint) : (polF l0 l1).IsLow ⟨.getV, fp⟩ :=
  ⟨_, polF_getV fp, fun _ => by simp [EventLevels.ofList], rfl⟩

/-- Every method label projects to a visible label with the same name.

Proof: Every method is classified `some`. -/
theorem projectF_eq (e : Label Method) :
    ∃ fp, (polF l0 l1).projectF (.vis e) = .vis ⟨e.name, fp⟩ := by
  obtain ⟨n, fp⟩ := e
  cases n <;> exact ⟨_, rfl⟩

/-- The multiplier's policy hides no method.

Proof: `projectF_eq`. -/
theorem polF_noHigh : NoHigh (polF l0 l1) := by
  intro e h
  obtain ⟨fp, hfp⟩ := projectF_eq (l0 := l0) (l1 := l1) e
  rw [hfp] at h
  cases h

/-- Labels with equal projections have the same method name.

Arguments:
* `h`: the projections are equal.

Proof: `projectF_eq` on both sides. -/
theorem name_eq_of_projectF {e e' : Label Method}
    (h : (polF l0 l1).projectF (.vis e) = (polF l0 l1).projectF (.vis e')) :
    e.name = e'.name := by
  obtain ⟨fp, hfp⟩ := projectF_eq (l0 := l0) (l1 := l1) e
  obtain ⟨fp', hfp'⟩ := projectF_eq (l0 := l0) (l1 := l1) e'
  rw [hfp, hfp'] at h
  exact congrArg Event.name (LTSLabel.vis.inj h)

/-- The projection of a `put` label.

Proof: By definition. -/
theorem projectF_put (a b : Word) (v : unit_) :
    (polF l0 l1).projectF (.vis ⟨.put, Footprint.arg2 a b v⟩) =
      .vis ⟨.put, maskFootprint (Footprint.arg2 a b v)
        (EventLevels.ofList (Footprint.arg2 a b v) [l0, l1] .low .low).args .low⟩ :=
  rfl

/-- The projection of a `getV` label: the value is visible.

Proof: By definition. -/
theorem projectF_getV (v : Nat) :
    (polF l0 l1).projectF (.vis ⟨.getV, Footprint.arg0 v⟩) =
      .vis ⟨.getV, maskFootprint (Footprint.arg0 v)
        (EventLevels.ofList (Footprint.arg0 v) [] .low .low).args .low⟩ :=
  rfl

/-- Masking two `put` footprints with the policy's levels gives the same footprint when their low
arguments agree, whatever the level `r` of the return value.

Arguments:
* `v`: the return value.
* `r`: the level of the return value.
* `ha`, `hb`: the arguments agree where they are low.

Proof: The masked arguments agree (`ofList_arg2_fst`, `ofList_arg2_snd`); `mask_arg2_congr`. -/
theorem maskPut_congr {a b a' b' : Word} (v : unit_) (r : TwoLevel) (ha : l0 = .low → a = a')
    (hb : l1 = .low → b = b') :
    maskFootprint (Footprint.arg2 a b v)
        (EventLevels.ofList (Footprint.arg2 a b v) [l0, l1] .low .low).args r =
      maskFootprint (Footprint.arg2 a' b' v)
        (EventLevels.ofList (Footprint.arg2 a' b' v) [l0, l1] .low .low).args r := by
  have hL0 : (EventLevels.ofList (Footprint.arg2 a b v) [l0, l1] .low .low).args (0 : Fin 2) = l0 :=
    EventLevels.ofList_arg2_fst a b v l0 l1 .low .low
  have hL1 : (EventLevels.ofList (Footprint.arg2 a b v) [l0, l1] .low .low).args (1 : Fin 2) = l1 :=
    EventLevels.ofList_arg2_snd a b v l0 l1 .low .low
  have e0 : maskOpt ((EventLevels.ofList (Footprint.arg2 a b v) [l0, l1] .low .low).args (0 : Fin 2)) a =
      maskOpt ((EventLevels.ofList (Footprint.arg2 a b v) [l0, l1] .low .low).args (0 : Fin 2)) a' := by
    rw [hL0]
    cases l0
    · rw [ha rfl]
    · exact (maskOpt_high a).trans (maskOpt_high a').symm
  have e1 : maskOpt ((EventLevels.ofList (Footprint.arg2 a b v) [l0, l1] .low .low).args (1 : Fin 2)) b =
      maskOpt ((EventLevels.ofList (Footprint.arg2 a b v) [l0, l1] .low .low).args (1 : Fin 2)) b' := by
    rw [hL1]
    cases l1
    · rw [hb rfl]
    · exact (maskOpt_high b).trans (maskOpt_high b').symm
  exact mask_arg2_congr v (EventLevels.ofList (Footprint.arg2 a b v) [l0, l1] .low .low).args r
    e0 e1

/-- Two `put` labels project to the same label when their low arguments agree.

Arguments:
* `v`: the return value.
* `ha`, `hb`: the arguments agree where they are low.

Proof: `projectF_put` on both sides, then `maskPut_congr`. -/
theorem projectF_put_congr {a b a' b' : Word} (v : unit_) (ha : l0 = .low → a = a')
    (hb : l1 = .low → b = b') :
    (polF l0 l1).projectF (.vis ⟨.put, Footprint.arg2 a b v⟩) =
      (polF l0 l1).projectF (.vis ⟨.put, Footprint.arg2 a' b' v⟩) := by
  rw [projectF_put, projectF_put]
  exact congrArg (fun fp => LTSLabel.vis (⟨Method.put, fp⟩ : Label Method))
    (maskPut_congr v .low ha hb)

/-- The timing projection of a `put` label: as `projectF_put`, with the return value hidden.

Proof: By definition. -/
theorem projectT_put (a b : Word) (v : unit_) :
    (polF l0 l1).projectT (.vis ⟨.put, Footprint.arg2 a b v⟩) =
      .vis ⟨.put, maskFootprint (Footprint.arg2 a b v)
        (EventLevels.ofList (Footprint.arg2 a b v) [l0, l1] .low .low).args .high⟩ :=
  rfl

/-- Two `put` labels have the same timing projection when their low arguments agree.

Arguments:
* `v`: the return value.
* `ha`, `hb`: the arguments agree where they are low.

Proof: `projectT_put` on both sides, then `maskPut_congr`. -/
theorem projectT_put_congr {a b a' b' : Word} (v : unit_) (ha : l0 = .low → a = a')
    (hb : l1 = .low → b = b') :
    (polF l0 l1).projectT (.vis ⟨.put, Footprint.arg2 a b v⟩) =
      (polF l0 l1).projectT (.vis ⟨.put, Footprint.arg2 a' b' v⟩) := by
  rw [projectT_put, projectT_put]
  exact congrArg (fun fp => LTSLabel.vis (⟨Method.put, fp⟩ : Label Method))
    (maskPut_congr v .high ha hb)

/-- Every method label has a visible timing projection with the same name.

Proof: Every method is classified `some`. -/
theorem projectT_eq (e : Label Method) :
    ∃ fp, (polF l0 l1).projectT (.vis e) = .vis ⟨e.name, fp⟩ := by
  obtain ⟨n, fp⟩ := e
  cases n <;> exact ⟨_, rfl⟩

/-- Labels with equal timing projections have the same method name.

Arguments:
* `h`: the projections are equal.

Proof: `projectT_eq` on both sides. -/
theorem name_eq_of_projectT {e e' : Label Method}
    (h : (polF l0 l1).projectT (.vis e) = (polF l0 l1).projectT (.vis e')) :
    e.name = e'.name := by
  obtain ⟨fp, hfp⟩ := projectT_eq (l0 := l0) (l1 := l1) e
  obtain ⟨fp', hfp'⟩ := projectT_eq (l0 := l0) (l1 := l1) e'
  rw [hfp, hfp'] at h
  exact congrArg Event.name (LTSLabel.vis.inj h)

/-- No method has a hidden timing projection.

Proof: `projectT_eq`. -/
theorem projectT_ne_tau (e : Label Method) : (polF l0 l1).projectT (.vis e) ≠ .τ := by
  intro h
  obtain ⟨fp, hfp⟩ := projectT_eq (l0 := l0) (l1 := l1) e
  rw [hfp] at h
  cases h

/-- Two `getV` labels with the same projection return the same value.

Arguments:
* `h`: the projections are equal.

Proof: The return values are low, so the masked footprints show them. -/
theorem getV_inj {v v' : Nat}
    (h : (polF l0 l1).projectF (.vis ⟨.getV, Footprint.arg0 v⟩) =
      (polF l0 l1).projectF (.vis ⟨.getV, Footprint.arg0 v'⟩)) : v = v' := by
  rw [projectF_getV, projectF_getV] at h
  have h1 := (Event.mk.inj (LTSLabel.vis.inj h)).2
  have h2 : maskOpt TwoLevel.low v = maskOpt TwoLevel.low v' := eq_of_heq (fp_ret_heq h1)
  simpa using h2

/-- The high inputs of a `put` label.

Proof: By definition. -/
theorem highInputs_put (a b : Word) (v : unit_) :
    (polF l0 l1).highInputs ⟨.put, Footprint.arg2 a b v⟩ =
      ⟨.put, maskFootprint (Footprint.arg2 a b v)
        (fun (k : Fin 2) => ((polF l0 l1).argLevel ⟨.put, Footprint.arg2 a b v⟩ k).flip) .high⟩ :=
  rfl

/-- `put` labels with the same high inputs agree on their high arguments.

Arguments:
* `h`: the high inputs are equal.

Proof: `highInputs` shows exactly the high arguments (`flip` makes them low); `mask_arg2_inj`. -/
theorem hi_inj {a₁ b₁ a₂ b₂ : Word} {v₁ v₂ : unit_}
    (h : (polF l0 l1).highInputs ⟨.put, Footprint.arg2 a₁ b₁ v₁⟩ =
      (polF l0 l1).highInputs ⟨.put, Footprint.arg2 a₂ b₂ v₂⟩) :
    (l0 = .high → a₁ = a₂) ∧ (l1 = .high → b₁ = b₂) := by
  rw [highInputs_put, highInputs_put] at h
  obtain ⟨h0, h1⟩ := mask_arg2_inj (Event.mk.inj h).2
  refine ⟨fun hl => ?_, fun hl => ?_⟩
  · simpa [argLevel_put0, hl, TwoLevel.flip] using h0
  · simpa [argLevel_put1, hl, TwoLevel.flip] using h1

/-- `canon` only depends on the high arguments.

Arguments:
* `ha`, `hb`: the arguments agree where they are high.

Proof: `keep` zeroes the low ones. -/
theorem canon_congr {a₁ b₁ a₂ b₂ : Word} (ha : l0 = .high → a₁ = a₂) (hb : l1 = .high → b₁ = b₂) :
    canon l0 l1 a₁ b₁ = canon l0 l1 a₂ b₂ := by
  have e0 : keep l0 a₁ = keep l0 a₂ := by
    cases l0
    · rfl
    · exact ha rfl
  have e1 : keep l1 b₁ = keep l1 b₂ := by
    cases l1
    · rfl
    · exact hb rfl
  apply Subtype.ext
  show (keep l0 a₁, keep l1 b₁) = (keep l0 a₂, keep l1 b₂)
  rw [e0, e1]

/-- Overwriting the high arguments with an index gives that index.

Arguments:
* `i`: the index.
* `a`, `b`: the original arguments.

Proof: `keep_ow`, and `i` is fixed by `keep`. -/
theorem canon_ow (i : Canon l0 l1) (a b : Word) :
    canon l0 l1 (ow l0 i.val.1 a) (ow l1 i.val.2 b) = i := by
  obtain ⟨⟨d1, d2⟩, h1, h2⟩ := i
  have h1' : keep l0 d1 = d1 := h1
  have h2' : keep l1 d2 = d2 := h2
  apply Subtype.ext
  show (keep l0 (ow l0 d1 a), keep l1 (ow l1 d2 b)) = (d1, d2)
  rw [keep_ow, keep_ow, h1', h2']

/-- `g` decodes the high inputs of `put a b` to `canon a b`.

Proof: `gIdx` picks some `put a' b'` with the same high inputs; by `hi_inj` it has the same high
arguments, so `canon_congr` applies. -/
theorem g_put (a b : Word) (v : unit_) :
    gIdx l0 l1 ((polF l0 l1).highInputs ⟨.put, Footprint.arg2 a b v⟩) = canon l0 l1 a b := by
  have h : ∃ (a' b' : Word) (v' : unit_), (polF l0 l1).highInputs ⟨.put, Footprint.arg2 a b v⟩ =
      (polF l0 l1).highInputs ⟨.put, Footprint.arg2 a' b' v'⟩ := ⟨a, b, v, rfl⟩
  rw [gIdx, dif_pos h]
  obtain ⟨v₀, hv₀⟩ := Classical.choose_spec (Classical.choose_spec h)
  obtain ⟨ha, hb⟩ := hi_inj hv₀
  exact canon_congr (fun hl => (ha hl).symm) (fun hl => (hb hl).symm)

/-- The index of a `put` with a high input is `canon a b`.

Proof: `idx_of_hasHighInput`, then `g_put`. -/
theorem idx_put (hh : l0 = .high ∨ l1 = .high) (a b : Word) (v : unit_) :
    (pol l0 l1).idx (pol l0 l1).g ⟨.put, Footprint.arg2 a b v⟩ = canon l0 l1 a b := by
  rw [TwoLevelPolicy.idx_of_hasHighInput (pol l0 l1).toTwoLevelPolicy (pol l0 l1).g
    (hasHigh_put hh a b v)]
  exact g_put a b v

/-- A `put` with its high arguments overwritten by index `i` passes the filter of `T^{P_i}`.

Arguments:
* `i`: the index.
* `a`, `b`: the original arguments.
* `v`: the return value.

Proof: With no high level, `put` is low. Otherwise its index is `canon`, which is `i` by
`canon_ow`. -/
theorem filter_put_ow (i : Canon l0 l1) (a b : Word) (v : unit_) :
    (pol l0 l1).low (.vis ⟨.put, Footprint.arg2 (ow l0 i.val.1 a) (ow l1 i.val.2 b) v⟩) ∨
      (pol l0 l1).idxL (pol l0 l1).g
        (.vis ⟨.put, Footprint.arg2 (ow l0 i.val.1 a) (ow l1 i.val.2 b) v⟩) = i := by
  by_cases hh : l0 = .high ∨ l1 = .high
  · right
    show (pol l0 l1).idx (pol l0 l1).g
      ⟨.put, Footprint.arg2 (ow l0 i.val.1 a) (ow l1 i.val.2 b) v⟩ = i
    rw [idx_put hh]
    exact canon_ow i a b
  · left
    have h0 : l0 = .low := by
      cases l0
      · rfl
      · exact absurd (.inl rfl) hh
    have h1 : l1 = .low := by
      cases l1
      · rfl
      · exact absurd (.inr rfl) hh
    subst h0
    subst h1
    exact isLow_put_low _ _ v

end Lemmas

end ReachingStar.Bluespec.Multiplier.Taint
