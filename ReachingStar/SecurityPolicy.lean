import ReachingStar.LTS
import Mathlib.Data.Fintype.Basic

/-!
# File 3: security policies

A policy maps every event, a label `(id, σ)`, to levels of the lattice of file 1: the transition
itself (whether the call happens at all), each argument of the footprint, and the return value.

1. **Levels of an event** (`EventLevels`): `trans` (the transition), `args` (one level per argument
   of the footprint, for any arity) and `ret` (the return value). `MethodLevels` gives them method
   by method.
2. **Policies**: `SecurityPolicy L M` (total: every label has levels), `SecurityPolicy.ofRule` (built
   method by method), and `NPolicy` (a policy with an index function for each observer).
3. **One mask, for what is seen and what is hidden** (`SecurityPolicy.mask side o withRet e`): it
   keeps the values of `e` on one side of the observer `o` and replaces the others by `()`.
   `Side.seen` keeps what `o` sees, `Side.hidden` what it does not see; the two sides are
   complementary (`Side.hidden_keeps`), so masking and hiding are one function: the hidden inputs
   of a label (`highInputs`) are its mask on the hidden side (`highInputs_eq_mask`), and the hidden
   side keeps exactly the hidden positions (`hidden_keeps_iff`). An argument (or the result) is seen
   when `o` sees the transition and the argument (`seenArg`, `seenRet`).
4. **Low labels and indices**: `IsLow`, `HasHighInput`, `highInputs`, `idx` (the index of the hidden
   inputs, `0` when there is none), and their versions on the labels of an LTS (`low`, `idxL`).
5. **Index functions, generically.** The hidden positions of a label are a subset of its argument
   positions (`hiddenPos`, an element of their power set); a label has a hidden input when that
   subset is not empty (`hasHighInput_iff_hiddenPos`). The finest index is the combination of hidden
   values itself (`HiddenIdx`, `canonIdx`). An index function is defined generically by any
   function `f` of the finest index with `f 0 = 0` (`NPolicy.ofCanonical`): the index of a label is
   then `f` of its finest index (`idx_ofCanonical`, `NPolicy.ofCanonical_idx`). Every index function
   is of this form (`idx_eq_elim_canonIdx`), so labels with the same hidden combination get the same
   index under every encoding (`idx_eq_of_canonIdx_eq`). `NPolicy.canonical` is the policy indexed
   by the finest index itself.

The observers built from a policy are in file 8.
-/

open BluespecPrelude
open BluespecVerification

namespace ReachingStar.Security

open ReachingStar.Bluespec

/-! ## 1. Levels of an event -/

/-- The levels of one event `(id, σ)` with `σ = (arg₁, …, argₙ; ret)`: a level for the transition,
one per argument of the footprint, for any arity, and one for the return value.

Arguments:
* `L`: the type of security levels.
* `fp`: the footprint being classified. -/
structure EventLevels (L : Type) (fp : Footprint) where
  /-- The level of the transition itself: an observer below it does not see the call happen. -/
  trans : L
  /-- The level of each argument, indexed by the argument positions `fp.α`. -/
  args  : fp.α → L
  /-- The level of the return value. -/
  ret   : L

/-- The levels of a method, for every call of it: the transition, the arguments by position, and
the return value.

Arguments:
* `L`: the type of security levels. -/
structure MethodLevels (L : Type) where
  /-- The level of the transition. -/
  trans : L
  /-- The level of the `k`-th argument is `args[k]`. -/
  args  : List L
  /-- The level of the return value. -/
  ret   : L

open Classical in
/-- The levels of a footprint, its arguments given by position in `fp.l`.

Arguments:
* `L`: the type of security levels.
* `fp`: the footprint whose arguments get levels.
* `trans`: the level of the transition.
* `levels`: the level of the `k`-th argument of `fp.l` is `levels[k]`.
* `dflt`: the level of an argument with no entry in `levels`.
* `ret`: the level of the return value. -/
noncomputable def EventLevels.ofList {L : Type} (fp : Footprint) (trans : L)
    (levels : List L) (dflt ret : L) : EventLevels L fp where
  trans := trans
  args  := fun a => levels.getD (fp.l.idxOf a) dflt
  ret   := ret

/-- The first element of a two-element list sits at position `0`.

Arguments:
* `a`, `b`: the elements of the list.

Proof: By the definition of `idxOf` on a cons. -/
private theorem idxOf_pair_fst {α : Type _} [DecidableEq α] (a b : α) : [a, b].idxOf a = 0 :=
  List.idxOf_cons_self

/-- The second element of a two-element list with distinct elements sits at position `1`.

Arguments:
* `a`, `b`: the elements of the list.
* `h`: the two elements differ.

Proof: The first comparison fails because `a ≠ b`, and the search then stops on `b`. -/
private theorem idxOf_pair_snd {α : Type _} [DecidableEq α] (a b : α) (h : a ≠ b) :
    [a, b].idxOf b = 1 := by
  rw [List.idxOf_cons]
  have hab : (a == b) = false := by simp [h]
  rw [hab]
  show List.idxOf b [b] + 1 = 1
  rw [List.idxOf_cons_self]

/-- `ofList` on a two-argument footprint gives the first argument the first level.

Arguments:
* `a1`, `a2`, `v`: the arguments and return value of the footprint.
* `t`: the level of the transition.
* `x`, `y`: the levels of the two arguments.
* `d`, `r`: the default level and the return level.

Proof: The position of the first argument is `0` by `idxOf_pair_fst`. -/
theorem EventLevels.ofList_arg2_fst {L A1 A2 V : Type} (a1 : A1) (a2 : A2) (v : V)
    (t x y d r : L) :
    (EventLevels.ofList (Footprint.arg2 a1 a2 v) t [x, y] d r).args (0 : Fin 2) = x := by
  show [x, y].getD (@List.idxOf (Fin 2)
    (@instBEqOfDecidableEq _ fun a b => Classical.propDecidable (a = b)) 0 [0, 1]) d = x
  rw [@idxOf_pair_fst (Fin 2) (fun a b => Classical.propDecidable (a = b))]
  rfl

/-- `ofList` on a two-argument footprint gives the second argument the second level.

Arguments:
* `a1`, `a2`, `v`: the arguments and return value of the footprint.
* `t`: the level of the transition.
* `x`, `y`: the levels of the two arguments.
* `d`, `r`: the default level and the return level.

Proof: The position of the second argument is `1` by `idxOf_pair_snd`. -/
theorem EventLevels.ofList_arg2_snd {L A1 A2 V : Type} (a1 : A1) (a2 : A2) (v : V)
    (t x y d r : L) :
    (EventLevels.ofList (Footprint.arg2 a1 a2 v) t [x, y] d r).args (1 : Fin 2) = y := by
  show [x, y].getD (@List.idxOf (Fin 2)
    (@instBEqOfDecidableEq _ fun a b => Classical.propDecidable (a = b)) 1 [0, 1]) d = y
  rw [@idxOf_pair_snd (Fin 2) (fun a b => Classical.propDecidable (a = b)) 0 1 (by decide)]
  rfl

/-- With no levels listed, every argument has the default level.

Arguments:
* `fp`: the footprint.
* `t`, `d`, `r`: the transition, default and return levels.
* `a`: an argument position.

Proof: `getD` of the empty list. -/
theorem EventLevels.ofList_nil_args {L : Type} (fp : Footprint) (t d r : L) (a : fp.α) :
    (EventLevels.ofList fp t [] d r).args a = d := by
  simp [EventLevels.ofList]

/-! ## 2. Policies -/

/-- An n-level security policy: the levels of every part of every label.

Arguments:
* `L`: the security levels.
* `M`: the method names. -/
structure SecurityPolicy (L : Type) (M : Type) where
  /-- The levels of a label.

  Arguments:
  * `e`: the label. -/
  levels : (e : Label M) → EventLevels L e.footprint

/-- `P e` stands for `P.levels e`. -/
instance {L M : Type} :
    CoeFun (SecurityPolicy L M) (fun _ => (e : Label M) → EventLevels L e.footprint) :=
  ⟨SecurityPolicy.levels⟩

/-- The policy of a module given method by method: every call of `n` has the levels `rule n`, and
an argument position with no entry in the list gets `dflt`. The module only fixes the method
names.

Arguments:
* `R`, `M`: the rule names and method names of the module.
* `m`: the module.
* `rule`: the levels of each method.
* `dflt`: the level of argument positions with no entry in the list. -/
noncomputable def SecurityPolicy.ofRule {L R M : Type} (_m : Module R M)
    (rule : M → MethodLevels L) (dflt : L) : SecurityPolicy L M where
  levels e := EventLevels.ofList e.footprint (rule e.name).trans (rule e.name).args dflt
    (rule e.name).ret

/-- An n-level policy with, for every observer `o`, an encoding `g o` of the inputs `o` does not
see, as an index of type `I o`.

Arguments:
* `L`: the levels.
* `I`: the index type of each observer.
* `M`: the method names. -/
structure NPolicy (L : Type) (I : L → Type*) (M : Type) where
  /-- The policy. -/
  P : SecurityPolicy L M
  /-- The encoding of the hidden inputs, for each observer. -/
  g : (o : L) → Label M → I o

/-! ## 3. One mask -/

/-- Masks a value: kept as `some x`, or replaced by `none` (the paper's `()`).

Arguments:
* `kept`: whether the value is kept.
* `x`: the value. -/
def maskOpt (kept : Bool) {α : Type} (x : α) : Option α :=
  if kept then some x else none

/-- A kept value stays.

Proof: By definition. -/
@[simp] theorem maskOpt_true {α : Type} (x : α) : maskOpt true x = some x := rfl

/-- A value that is not kept is replaced by `()`.

Proof: By definition. -/
@[simp] theorem maskOpt_false {α : Type} (x : α) : maskOpt false x = none := rfl

/-- Masking by whether `o` sees `ℓ`: the value is kept exactly when `ℓ ≤ o`.

Arguments:
* `o`: the level of the observer.
* `ℓ`: the level of the value.
* `x`: the value.

Proof: By cases on `ℓ ≤ o`. -/
theorem maskOpt_sees {L : Type} [LE L] [DecidableLE L] (o ℓ : L) {α : Type} (x : α) :
    maskOpt (sees o ℓ) x = if ℓ ≤ o then some x else none := by
  by_cases h : ℓ ≤ o
  · rw [sees_of_le h, if_pos h, maskOpt_true]
  · rw [sees_eq_false.mpr h, if_neg h, maskOpt_false]

/-- Masks the arguments and the return value of a footprint that are not kept. Positions are
preserved; every type becomes optional.

Arguments:
* `fp`: the footprint to mask.
* `args`: whether each argument is kept.
* `ret`: whether the return value is kept. -/
def maskFootprint (fp : Footprint) (args : fp.α → Bool) (ret : Bool) : Footprint where
  V    := Option fp.V
  α    := fp.α
  f    := fun i => Option (fp.f i)
  l    := fp.l
  args := fp.args.map (B := fun i => Option (fp.f i)) (fun i x => maskOpt (args i) x)
  ret  := maskOpt ret fp.ret

/-- Which side of the observer a mask keeps. -/
inductive Side where
  /-- The values the observer sees. -/
  | seen
  /-- The values the observer does not see. -/
  | hidden

/-- Whether a mask on side `s` keeps a value, given whether the observer sees it.

Arguments:
* the side.
* whether the observer sees the value. -/
def Side.keeps : Side → Bool → Bool
  | .seen,   b => b
  | .hidden, b => !b

/-- The two sides are complementary: the hidden side keeps exactly what the seen side drops, so one
mask serves both.

Proof: By definition. -/
theorem Side.hidden_keeps (b : Bool) : Side.hidden.keeps b = !Side.seen.keeps b :=
  rfl

namespace SecurityPolicy

variable {L M : Type} [LE L] [DecidableLE L]

/-- Whether the observer `o` sees the argument `a` of `e`: it sees the transition and the argument.

Arguments:
* `P`: the policy.
* `o`: the level of the observer.
* `e`: the label.
* `a`: an argument position of `e`. -/
def seenArg (P : SecurityPolicy L M) (o : L) (e : Label M) (a : e.footprint.α) : Bool :=
  sees o (P e).trans && sees o ((P e).args a)

/-- Whether the observer `o` sees the return value of `e`: it sees the transition and the value.

Arguments:
* `P`: the policy.
* `o`: the level of the observer.
* `e`: the label. -/
def seenRet (P : SecurityPolicy L M) (o : L) (e : Label M) : Bool :=
  sees o (P e).trans && sees o (P e).ret

/-- The mask of `e` on one side of the observer `o`: the arguments on that side are kept, the
others replaced by `()`; the return value is kept when `withRet` holds and it is on that side.

Arguments:
* `P`: the policy.
* `side`: `Side.seen` keeps what `o` sees, `Side.hidden` what it does not see.
* `o`: the level of the observer.
* `withRet`: whether the return value may be kept.
* `e`: the label. -/
def mask (P : SecurityPolicy L M) (side : Side) (o : L) (withRet : Bool) (e : Label M) :
    Label M :=
  ⟨e.name, maskFootprint e.footprint (fun a => side.keeps (P.seenArg o e a))
    (withRet && side.keeps (P.seenRet o e))⟩

/-- When `o` sees the transition, it sees an argument iff it sees its level.

Arguments:
* `h`: `o` sees the transition.
* `a`: the argument.

Proof: `sees_of_le`, then `true && b = b`. -/
theorem seenArg_of_trans_le {P : SecurityPolicy L M} {o : L} {e : Label M}
    (h : (P e).trans ≤ o) (a : e.footprint.α) : P.seenArg o e a = sees o ((P e).args a) := by
  unfold seenArg
  rw [sees_of_le h, Bool.true_and]

/-- When `o` sees the transition, it sees the return value iff it sees its level.

Arguments:
* `h`: `o` sees the transition.

Proof: `sees_of_le`, then `true && b = b`. -/
theorem seenRet_of_trans_le {P : SecurityPolicy L M} {o : L} {e : Label M}
    (h : (P e).trans ≤ o) : P.seenRet o e = sees o (P e).ret := by
  unfold seenRet
  rw [sees_of_le h, Bool.true_and]

/-- A mask keeps the name of the label.

Proof: By definition. -/
@[simp] theorem mask_name (P : SecurityPolicy L M) (side : Side) (o : L) (withRet : Bool)
    (e : Label M) : (P.mask side o withRet e).name = e.name := rfl

end SecurityPolicy

/-! ### Footprint equalities -/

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
* `S`: whether each argument is kept.
* `r`: whether the return value is kept.
* `ha`, `hb`: the masked arguments agree.

Proof: Only the arguments differ; `hv2_map_congr` and `fp_mk_congr`. -/
theorem mask_arg2_congr {A1 A2 V : Type} {a a' : A1} {b b' : A2} (v : V) (S : Fin 2 → Bool)
    (r : Bool) (ha : maskOpt (S 0) a = maskOpt (S 0) a')
    (hb : maskOpt (S 1) b = maskOpt (S 1) b') :
    maskFootprint (Footprint.arg2 a b v) S r = maskFootprint (Footprint.arg2 a' b' v) S r := by
  unfold maskFootprint
  have key := hv2_map_congr (f := (Footprint.arg2 a b v).f) (i := (0 : Fin 2)) (j := (1 : Fin 2))
    (fun k x => maskOpt (S k) x) ha hb
  exact fp_mk_congr key

/-- Equal masked two-argument footprints have equal masked arguments.

Arguments:
* `h`: the masked footprints are equal.

Proof: Their argument vectors are equal (`fp_args_heq`); then `hv2_inj`. -/
theorem mask_arg2_inj {A1 A2 V : Type} {a a' : A1} {b b' : A2} {v v' : V}
    {S S' : Fin 2 → Bool} {r r' : Bool}
    (h : maskFootprint (Footprint.arg2 a b v) S r = maskFootprint (Footprint.arg2 a' b' v') S' r') :
    maskOpt (S 0) a = maskOpt (S' 0) a' ∧ maskOpt (S 1) b = maskOpt (S' 1) b' := by
  have hh := fp_args_heq h
  have hargs := eq_of_heq hh
  exact hv2_inj (f := fun k => Option ((Footprint.arg2 a b v).f k)) (i := (0 : Fin 2))
    (j := (1 : Fin 2)) hargs

/-- Equal footprints have equal argument types, argument lists and arguments.

Arguments:
* `h`: the footprints are equal.

Proof: Substitute. -/
theorem fp_eq_parts {fp fp' : Footprint} (h : fp = fp') :
    fp.α = fp'.α ∧ HEq fp.f fp'.f ∧ HEq fp.l fp'.l ∧ HEq fp.args fp'.args := by
  subst h
  exact ⟨rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩

/-- Two footprints whose return value is `()` are equal when their return types and all their
other parts are.

Arguments:
* `hV`, `hα`, `hF`, `hl`, `hg`: the parts are equal.

Proof: Substitute each equality. -/
theorem fp_mk_none_congr {V₁ V₀ α₁ α₀ : Type} {F₁ : α₁ → Type} {F₀ : α₀ → Type}
    {l₁ : List α₁} {l₀ : List α₀} {g₁ : HVector F₁ l₁} {g₀ : HVector F₀ l₀}
    (hV : V₁ = V₀) (hα : α₁ = α₀) (hF : HEq F₁ F₀) (hl : HEq l₁ l₀) (hg : HEq g₁ g₀) :
    Footprint.mk (Option V₁) α₁ F₁ l₁ g₁ none = Footprint.mk (Option V₀) α₀ F₀ l₀ g₀ none := by
  subst hV
  subst hα
  cases hF
  cases hl
  cases hg
  rfl

/-- Equal masked footprints stay equal when their return values are masked, if the original
footprints have the same return type.

Arguments:
* `hV`: the original return types are equal.
* `h`: the masked footprints are equal.

Proof: Every part but the return value is equal (`fp_eq_parts`), and the masked return value is
`none` on both sides (`fp_mk_none_congr`). -/
theorem maskFootprint_hide_ret {fp₁ fp₀ : Footprint} {A₁ : fp₁.α → Bool} {A₀ : fp₀.α → Bool}
    {r₁ r₀ : Bool} (hV : fp₁.V = fp₀.V)
    (h : maskFootprint fp₁ A₁ r₁ = maskFootprint fp₀ A₀ r₀) :
    maskFootprint fp₁ A₁ false = maskFootprint fp₀ A₀ false := by
  obtain ⟨hα, hF, hl, hg⟩ := fp_eq_parts h
  exact fp_mk_none_congr hV hα hF hl hg

/-- Two labels with the same mask of what `o` sees, return value included, have the same mask
without the return value, if their footprints have the same return type.

Arguments:
* `hV`: the footprints have the same return type.
* `h`: the masks with the return value are equal.

Proof: The names are equal, and `maskFootprint_hide_ret` on the footprints. -/
theorem SecurityPolicy.mask_hide_ret {L M : Type} [LE L] [DecidableLE L]
    {P : SecurityPolicy L M} {o : L} {e₀ e₁ : Label M}
    (hV : e₁.footprint.V = e₀.footprint.V)
    (h : P.mask .seen o true e₁ = P.mask .seen o true e₀) :
    P.mask .seen o false e₁ = P.mask .seen o false e₀ := by
  have hn : e₁.name = e₀.name := (congrArg Event.name h :)
  have hT := maskFootprint_hide_ret hV (congrArg Event.footprint h)
  unfold SecurityPolicy.mask
  rw [hn]
  exact congrArg (Event.mk e₀.name) hT

/-! ## 4. Low labels and indices -/

namespace SecurityPolicy

variable {L M : Type} [LE L] [DecidableLE L]

/-- `low_P(e)` for `o`: `o` sees the transition, all the arguments and the return value of `e`.

Arguments:
* `P`: the policy.
* `o`: the level of the observer.
* `e`: the label. -/
def IsLow (P : SecurityPolicy L M) (o : L) (e : Label M) : Prop :=
  (P e).trans ≤ o ∧ (∀ a, (P e).args a ≤ o) ∧ (P e).ret ≤ o

/-- `e` has an argument that `o` does not see.

Arguments:
* `P`: the policy.
* `o`: the level of the observer.
* `e`: the label. -/
def HasHighInput (P : SecurityPolicy L M) (o : L) (e : Label M) : Prop :=
  ∃ a, P.seenArg o e a = false

/-- The inputs of `e` that `o` does not see: the mask of `e` on the hidden side, without the
return value. Every argument of a transition `o` does not see is hidden.

Arguments:
* `P`: the policy.
* `o`: the level of the observer.
* `e`: the label. -/
def highInputs (P : SecurityPolicy L M) (o : L) (e : Label M) : Label M :=
  P.mask .hidden o false e

/-- The hidden inputs are the one mask, on the hidden side, without the return value.

Proof: By definition. -/
theorem highInputs_eq_mask (P : SecurityPolicy L M) (o : L) (e : Label M) :
    P.highInputs o e = P.mask .hidden o false e :=
  rfl

open Classical in
/-- `idx_P(e)` for `o`: the index of the inputs of `e` that `o` does not see, or `0` when `o` sees
all of them.

Arguments:
* `I`: the type of indices, with `0` as the default index.
* `P`: the policy.
* `o`: the level of the observer.
* `g`: the encoding of hidden inputs as an index.
* `e`: the label. -/
noncomputable def idx {I : Type _} [Zero I] (P : SecurityPolicy L M) (o : L) (g : Label M → I)
    (e : Label M) : I :=
  if P.HasHighInput o e then g (P.highInputs o e) else 0

/-- A label whose inputs `o` all sees has index `0`.

Proof: By the definition of `idx`. -/
theorem idx_of_not_hasHighInput {I : Type _} [Zero I] (P : SecurityPolicy L M) (o : L)
    (g : Label M → I) {e : Label M} (h : ¬ P.HasHighInput o e) : P.idx o g e = 0 := by
  simp [idx, h]

/-- A label with an input `o` does not see has the index of those inputs.

Proof: By the definition of `idx`. -/
theorem idx_of_hasHighInput {I : Type _} [Zero I] (P : SecurityPolicy L M) (o : L)
    (g : Label M → I) {e : Label M} (h : P.HasHighInput o e) :
    P.idx o g e = g (P.highInputs o e) := by
  simp [idx, h]

/-- `low_P` on the labels of an LTS: `τ` carries nothing hidden.

Arguments:
* `P`: the policy.
* `o`: the level of the observer.
* the argument: the label. -/
def low (P : SecurityPolicy L M) (o : L) : LTSLabel (Label M) → Prop
  | .vis e => P.IsLow o e
  | .τ     => True

/-- `idx_P` on the labels of an LTS: `τ` has the index `0`.

Arguments:
* `P`: the policy.
* `o`: the level of the observer.
* `g`: the encoding of hidden inputs.
* the argument: the label. -/
noncomputable def idxL {I : Type _} [Zero I] (P : SecurityPolicy L M) (o : L) (g : Label M → I) :
    LTSLabel (Label M) → I
  | .vis e => P.idx o g e
  | .τ     => 0

/-- In a low label, the observer sees every argument.

Arguments:
* `h`: the label is low.
* `a`: an argument position.

Proof: `o` sees the transition (`seenArg_of_trans_le`) and the argument. -/
theorem seenArg_of_isLow {P : SecurityPolicy L M} {o : L} {e : Label M} (h : P.IsLow o e)
    (a : e.footprint.α) : P.seenArg o e a = true := by
  obtain ⟨ht, hargs, -⟩ := h
  rw [seenArg_of_trans_le ht]
  exact sees_of_le (hargs a)

/-- A low label has no input hidden from the observer.

Proof: Every argument is seen (`seenArg_of_isLow`). -/
theorem not_hasHighInput_of_isLow {P : SecurityPolicy L M} {o : L} {e : Label M}
    (h : P.IsLow o e) : ¬ P.HasHighInput o e := by
  rintro ⟨a, ha⟩
  rw [seenArg_of_isLow h a] at ha
  exact absurd ha (by decide)

end SecurityPolicy

/-! ## 5. Index functions, generically

An index function `g : Label M → I` encodes the inputs an observer does not see, and `idx` applies
it to the hidden inputs of a label. Here: the hidden positions as an element of the power set of the
argument positions, the finest index (the combination of hidden values itself), and the fact that
every index function factors through the finest one. -/

namespace SecurityPolicy

variable {L M : Type} [LE L] [DecidableLE L]

/-- The argument positions of `e` that `o` does not see: an element of the power set of the
positions of its footprint.

Arguments:
* `P`: the policy.
* `o`: the level of the observer.
* `e`: the label. -/
def hiddenPos (P : SecurityPolicy L M) (o : L) (e : Label M) : Set e.footprint.α :=
  {a | P.seenArg o e a = false}

/-- `e` has a hidden input exactly when its set of hidden positions is not empty.

Proof: By definition. -/
theorem hasHighInput_iff_hiddenPos {P : SecurityPolicy L M} {o : L} {e : Label M} :
    P.HasHighInput o e ↔ (P.hiddenPos o e).Nonempty :=
  Iff.rfl

/-- The mask on the hidden side keeps an argument exactly when its position is hidden.

Arguments:
* `a`: an argument position of `e`.

Proof: The hidden side keeps `!(seenArg)`; by cases on `seenArg`. -/
theorem hidden_keeps_iff {P : SecurityPolicy L M} {o : L} {e : Label M} {a : e.footprint.α} :
    Side.hidden.keeps (P.seenArg o e a) = true ↔ a ∈ P.hiddenPos o e := by
  show (!P.seenArg o e a) = true ↔ P.seenArg o e a = false
  cases P.seenArg o e a <;> decide

end SecurityPolicy

/-- The finest index: the combination of hidden inputs itself (`some`), or `none` (the index `0`)
for a label with no hidden input.

Arguments:
* `M`: the method names. -/
def HiddenIdx (M : Type) := Option (Label M)

/-- `0` is `none`: no hidden input. -/
instance {M : Type} : Zero (HiddenIdx M) := ⟨(none : Option (Label M))⟩

/-- `0` is `none`.

Proof: By definition. -/
theorem HiddenIdx.zero_def {M : Type} : (0 : HiddenIdx M) = (none : Option (Label M)) := rfl

namespace SecurityPolicy

variable {L M : Type} [LE L] [DecidableLE L]

/-- The finest index function: every combination of hidden inputs is an index of its own.

Arguments:
* `e`: the hidden inputs. -/
def canonG (e : Label M) : HiddenIdx M := (some e : Option (Label M))

/-- The finest index of `e` for `o`: its hidden inputs, or `0` when it has none.

Arguments:
* `P`: the policy.
* `o`: the level of the observer.
* `e`: the label. -/
noncomputable def canonIdx (P : SecurityPolicy L M) (o : L) (e : Label M) : HiddenIdx M :=
  P.idx o canonG e

/-- Every index function factors through the finest index: `idx_g(e)` is `g` of the hidden inputs
when there are some, and `0` otherwise.

Arguments:
* `P`: the policy.
* `o`: the level of the observer.
* `g`: any index function.
* `e`: the label.

Proof: By cases on whether `e` has a hidden input (`idx_of_hasHighInput`,
`idx_of_not_hasHighInput`), on both sides. -/
theorem idx_eq_elim_canonIdx {I : Type _} [Zero I] (P : SecurityPolicy L M) (o : L)
    (g : Label M → I) (e : Label M) :
    P.idx o g e = Option.elim (P.canonIdx o e) 0 g := by
  show P.idx o g e = Option.elim (P.idx (I := HiddenIdx M) o canonG e) 0 g
  by_cases h : P.HasHighInput o e
  · rw [idx_of_hasHighInput P o g h, idx_of_hasHighInput P o canonG h]
    rfl
  · rw [idx_of_not_hasHighInput P o g h, idx_of_not_hasHighInput P o canonG h]
    rfl

/-- Two labels with the same hidden combination have the same index, under every index function.

Arguments:
* `g`: any index function.
* `h`: the finest indices agree.

Proof: `idx_eq_elim_canonIdx` on both sides. -/
theorem idx_eq_of_canonIdx_eq {I : Type _} [Zero I] {P : SecurityPolicy L M} {o : L}
    (g : Label M → I) {e e' : Label M} (h : P.canonIdx o e = P.canonIdx o e') :
    P.idx o g e = P.idx o g e' := by
  rw [idx_eq_elim_canonIdx P o g e, idx_eq_elim_canonIdx P o g e', h]

/-- The finest index on the labels of an LTS: `τ` has index `0`.

Arguments:
* `P`: the policy.
* `o`: the level of the observer.
* the argument: the label. -/
noncomputable def canonIdxL (P : SecurityPolicy L M) (o : L) : LTSLabel (Label M) → HiddenIdx M :=
  P.idxL o canonG

/-- `idxL` factors through the finest index on the labels of an LTS too.

Arguments:
* `g`: any index function.
* `l`: the label.

Proof: `idx_eq_elim_canonIdx` for a visible label; `τ` has index `0` on both sides. -/
theorem idxL_eq_elim_canonIdxL {I : Type _} [Zero I] (P : SecurityPolicy L M) (o : L)
    (g : Label M → I) (l : LTSLabel (Label M)) :
    P.idxL o g l = Option.elim (P.canonIdxL o l) 0 g := by
  cases l with
  | vis e => exact idx_eq_elim_canonIdx P o g e
  | τ => rfl

end SecurityPolicy

/-- The policy `P` indexed by the finest index, the same for every observer.

Arguments:
* `P`: the policy. -/
def NPolicy.canonical {L M : Type} (P : SecurityPolicy L M) : NPolicy L (fun _ => HiddenIdx M) M :=
  ⟨P, fun _ => SecurityPolicy.canonG⟩

/-! ### A generic way to define an index function

An index function is given by any function `f` of the finest index, with `f 0 = 0`: it maps a
combination of hidden inputs `e` to `f (canonG e)`, and the index of a label is `f` of its finest
index. Every index function arises this way (`idx_eq_elim_canonIdx`, with `f = Option.elim · 0 g`). -/

namespace SecurityPolicy

variable {L M : Type} [LE L] [DecidableLE L]

/-- With the index function `e ↦ f (canonG e)`, the index of a label is `f` of its finest index.

Arguments:
* `P`: the policy.
* `o`: the level of the observer.
* `f`: a function of the finest index.
* `hf`: `f` maps "no hidden input" to `0`.
* `e`: the label.

Proof: `idx_eq_elim_canonIdx`, then by cases on the finest index. -/
theorem idx_ofCanonical {I : Type _} [Zero I] (P : SecurityPolicy L M) (o : L)
    (f : HiddenIdx M → I) (hf : f 0 = 0) (e : Label M) :
    P.idx o (fun e' => f (canonG e')) e = f (P.canonIdx o e) := by
  rw [idx_eq_elim_canonIdx P o (fun e' => f (canonG e')) e]
  cases P.canonIdx o e with
  | none => exact hf.symm
  | some e' => rfl

end SecurityPolicy

/-- The policy `P` with, for every observer `o`, the index function given by `f o`, a function of
the finest index.

Arguments:
* `P`: the policy.
* `f`: for every observer, a function of the finest index. -/
def NPolicy.ofCanonical {L M : Type} {I : L → Type*} (P : SecurityPolicy L M)
    (f : (o : L) → HiddenIdx M → I o) : NPolicy L I M :=
  ⟨P, fun o e => f o (SecurityPolicy.canonG e)⟩

/-- In `NPolicy.ofCanonical P f`, the index of a label for `o` is `f o` of its finest index.

Arguments:
* `hf`: every `f o` maps "no hidden input" to `0`.

Proof: `SecurityPolicy.idx_ofCanonical`. -/
theorem NPolicy.ofCanonical_idx {L M : Type} [LE L] [DecidableLE L] {I : L → Type*}
    [∀ o, Zero (I o)] (P : SecurityPolicy L M) (f : (o : L) → HiddenIdx M → I o)
    (hf : ∀ o, f o 0 = 0) (o : L) (e : Label M) :
    (NPolicy.ofCanonical P f).P.idx o ((NPolicy.ofCanonical P f).g o) e = f o (P.canonIdx o e) :=
  SecurityPolicy.idx_ofCanonical P o (f o) (hf o) e


end ReachingStar.Security
