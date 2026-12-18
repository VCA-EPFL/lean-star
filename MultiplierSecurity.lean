import Star.Bluespec.Basic
import Star.Bluespec.Lib.BluespecPrelude
import Star.Bluespec.Lib.BluespecVerification
import Mathlib.Order.Basic
import Mathlib.Order.Lattice
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Logic.Relation
/-!
# Security of the Bluespec multiplier: all files in one

The plan, one part of this file per step:
1. Formalise multiply in Lean.
2. Prove that adding (functional) taint does not affect correctness.
3. Formalise FNI and prove that multiply is not FNI.
4. Prove that functional taint implies FNI.
5. Prove on processor?
6. Move on to timing taint?

## n-level security policies

The security policy is n-level: the levels form a finite lattice `L` (`n = Fintype.card L`) with a
least level `⊥`, and an observer at level `obs` sees exactly the values whose level is `≤ obs`.
Every security property is required for every observer: `FNIN`, `NFIN`, `TFNIN`, `TNIN`,
`FNIHatN` for modules, and `vanillaSandboxedN`, `vanillaCTN`, `SNIN`, ... for µASM programs.

One observer only distinguishes "I see it" from "I do not", so it sees an n-level policy as a policy
over the two values `low` (`≤ obs`) and `high`: `lower obs`, `SecurityPolicy.view`,
`NPolicy.view`, `ShadowN.seenBy`, `PolicyN.view`. These views preserve `⊥` and `⊔`
(`lower_bot`, `lower_sup`), so every n-level definition is, for one observer, the corresponding
definition of the parts below, and the n-level theorems follow observer by observer from their
proofs. The parts named `…N` hold the n-level definitions and theorems; the type `TwoLevel` is only
what one observer sees, and the lattice with two levels used by the concrete computations.

Every original file is one `section File_<name>`, in dependency order:

* Preliminaries: `SecurityPolicy.lean` (policies over any finite set of levels, observers' views),
  `NFI.lean` (LTSs, bisimulations, `⟦M⟧_ORAAT`, `FNI` = Definition 3 for one observer, `NFI`),
  then `NLevel` (n-level policies, `FNIN`, `NFIN`).
* Step 1: `Multiplier.lean`, `Multiplier_mechanization.lean`, then `MultiplierN` (`multPolicyN`).
* Step 2: `Taint.lean`, first half (the taint shadow), `TaintCorrect.lean`, then `TaintN` (the
  n-level shadow, `TaintModuleN`, `taint_erasureN`, `taint_correctN`).
* Step 3: `FNI.lean` (the view-based formulation; `FNIMulti` is its n-level form),
  `MultPolicy.lean`, `MultNotFNI.lean`, then `MultPolicyN` (`multNPolicy`, `mult_not_FNIN`).
* Step 4: `Taint.lean`, second half (taint soundness), `TaintFNI.lean`, `FixScratch.lean`, then
  `TaintSoundN` (`lowEqN`, `ShadowReachN`, `NoLeakN`, `TFNIN`, `taint_FNIN`, `taint_NFIN`,
  `mult_not_NFIN`, `mult_leaksN`, `const_TFNIN`).
* Step 5: `MuAsm.lean`, `Runs.lean`, `ContractFramework.lean`, `Programming.lean`, `Processor.lean`,
  `OoO.lean`, `SeqProof.lean`, `Countermeasures.lean`, then `ProgrammingN` (n-level memory
  policies).
* Step 6: `Timing.lean`, then `TimingN` (`TNIN`, `taint_TNIN`, `const_TNIN`, `const_not_TNIN`),
  `MultContract.lean`, then `MultContractN` (n-level input policies).

Changes made by the merge:
* The imports of all files are gathered above; the imports between the files are gone.
* `open private … from Multiplier` is removed (in Taint, MultNotFNI and Multiplier_mechanization): in
  one file, the private declarations of `Multiplier` are visible by their names.
* `Taint.lean` is split at `## Low-equivalence`, so that its soundness half sits in step 4.
* `FNI.lean`: `FNI`, `TFNI`, `TNI` and `TFNI.toFNI` are renamed `FNIView`, `TFNIView`, `TNIView` and
  `TFNIView.toFNIView`, since `FNI` is Definition 3 of `NFI.lean`, `TFNI` is defined in `TaintFNI.lean`
  and `TNI` in `Timing.lean`.
* `Processor.lean`: its copy of `MuAsm.observe_of_some` is removed; the identical theorem of
  `Runs.lean` is used.
* `Multiplier_mechanization.lean`: the missing `end ReachingStar.MultiplierParams` is added.
* `FixScratch.lean`: `mulPolicy` and `mul_not_NFI` did not exist; they are now `pol .high .low` and
  `mult_not_NFI`.
* The µASM files (step 5) were written for Lean core only; here they are compiled with Mathlib in
  scope, so a `simp` call there sees a larger simp set.
-/

-- =================================================================================================
/-! # Preliminaries: security policies, LTSs and the definition of FNI -/
-- =================================================================================================

/-! ## From SecurityPolicy.lean -/

section File_SecurityPolicy

namespace ReachingStar.Bluespec

/-! ## Labels -/

/-- A label `t = (id, σ) ∈ 𝓛 = 𝓘𝓓 × 𝓕`: an identifier and a footprint. It is Star's `Event`, with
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

/-! ## Levels of an event -/

/-- The levels of one event `(arg₁, …, argₙ, ret)`: a level per argument of the footprint, for any
arity, and a level for the return value.

Arguments:
* `L`: the type of security levels.
* `fp`: the footprint being classified. -/
structure EventLevels (L : Type) (fp : Footprint) where
  /-- The level of each argument, indexed by the argument positions `fp.α`. -/
  args : fp.α → L
  /-- The level of the return value. -/
  ret  : L

open Classical in
/-- The levels of a footprint, given by position in `fp.l`.

Arguments:
* `L`: the type of security levels.
* `fp`: the footprint whose arguments get levels.
* `levels`: the level of the `k`-th argument of `fp.l` is `levels[k]`.
* `dflt`: the level of an argument with no entry in `levels`.
* `ret`: the level of the return value. -/
noncomputable def EventLevels.ofList {L : Type} (fp : Footprint)
    (levels : List L) (dflt ret : L) : EventLevels L fp where
  args := fun a => levels.getD (fp.l.idxOf a) dflt
  ret  := ret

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
* `x`, `y`: the levels of the two arguments.
* `d`, `r`: the default level and the return level.

Proof: The position of the first argument is `0` by `idxOf_pair_fst`. -/
theorem EventLevels.ofList_arg2_fst {L A1 A2 V : Type} (a1 : A1) (a2 : A2) (v : V)
    (x y d r : L) :
    (EventLevels.ofList (Footprint.arg2 a1 a2 v) [x, y] d r).args (0 : Fin 2) = x := by
  show [x, y].getD (@List.idxOf (Fin 2)
    (@instBEqOfDecidableEq _ fun a b => Classical.propDecidable (a = b)) 0 [0, 1]) d = x
  rw [@idxOf_pair_fst (Fin 2) (fun a b => Classical.propDecidable (a = b))]
  rfl

/-- `ofList` on a two-argument footprint gives the second argument the second level.

Arguments:
* `a1`, `a2`, `v`: the arguments and return value of the footprint.
* `x`, `y`: the levels of the two arguments.
* `d`, `r`: the default level and the return level.

Proof: The position of the second argument is `1` by `idxOf_pair_snd`. -/
theorem EventLevels.ofList_arg2_snd {L A1 A2 V : Type} (a1 : A1) (a2 : A2) (v : V)
    (x y d r : L) :
    (EventLevels.ofList (Footprint.arg2 a1 a2 v) [x, y] d r).args (1 : Fin 2) = y := by
  show [x, y].getD (@List.idxOf (Fin 2)
    (@instBEqOfDecidableEq _ fun a b => Classical.propDecidable (a = b)) 1 [0, 1]) d = y
  rw [@idxOf_pair_snd (Fin 2) (fun a b => Classical.propDecidable (a = b)) 0 1 (by decide)]
  rfl

/-- The two security levels `SL = {low, high}`. -/
inductive TwoLevel where
  /-- Public, observable. -/
  | low
  /-- Secret. -/
  | high
  deriving DecidableEq, Repr, Fintype

/-- The order on levels: `low ≤ high`.

Arguments:
* the two arguments: the levels being compared. -/
def TwoLevel.le : TwoLevel → TwoLevel → Prop
  | .low,  _     => True
  | .high, .high => True
  | .high, .low  => False

/-- `≤` on levels is `TwoLevel.le`. -/
instance : LE TwoLevel := ⟨TwoLevel.le⟩

/-- `a ≤ b` is decidable.

Arguments:
* the two arguments: the levels `a` and `b`.

Proof: By cases on the two levels. -/
instance : DecidableLE TwoLevel
  | .low,  _     => isTrue trivial
  | .high, .high => isTrue trivial
  | .high, .low  => isFalse id

/-- The join `⊔` of two levels: the least upper bound, i.e. `high` if either level is `high`. This
is Denning's class-combining operator `⊕` on this two-point lattice.

Arguments:
* the two arguments: the levels to join. -/
def TwoLevel.sup : TwoLevel → TwoLevel → TwoLevel
  | .high, _     => .high
  | _,     .high => .high
  | .low,  .low  => .low

/-- The meet `⊓` of two levels: the greatest lower bound, i.e. `low` if either level is `low`. This
is Denning's `⊗` on this two-point lattice.

Arguments:
* the two arguments: the levels to meet. -/
def TwoLevel.inf : TwoLevel → TwoLevel → TwoLevel
  | .low,  _     => .low
  | _,     .low  => .low
  | .high, .high => .high

/-- `({low, high}, ≤, ⊔, ⊓)` is a lattice with `low ≤ high`. This packages Denning's structure: a
partial order (the reflexive, transitive, antisymmetric `can-flow` relation) carrying the join `⊔`
(`SemilatticeSup`, the least upper bound `⊕`) and the meet `⊓` (`SemilatticeInf`, the greatest lower
bound `⊗`). `low` is the bottom `L` and `high` the top `H`.

Proof: Every obligation is settled by cases on the (at most three) levels involved. -/
instance : Lattice TwoLevel where
  le               := TwoLevel.le
  le_refl a        := by cases a <;> trivial
  le_trans a b c   := by cases a <;> cases b <;> cases c <;> simp [TwoLevel.le]
  le_antisymm a b hab hba := by cases a <;> cases b <;> simp_all [TwoLevel.le]
  sup              := TwoLevel.sup
  le_sup_left a b  := by cases a <;> cases b <;> simp [TwoLevel.le, TwoLevel.sup]
  le_sup_right a b := by cases a <;> cases b <;> simp [TwoLevel.le, TwoLevel.sup]
  sup_le a b c hac hbc := by
    cases a <;> cases b <;> cases c <;> simp_all [TwoLevel.le, TwoLevel.sup]
  inf              := TwoLevel.inf
  inf_le_left a b  := by cases a <;> cases b <;> simp [TwoLevel.le, TwoLevel.inf]
  inf_le_right a b := by cases a <;> cases b <;> simp [TwoLevel.le, TwoLevel.inf]
  le_inf a b c hab hac := by
    cases a <;> cases b <;> cases c <;> simp_all [TwoLevel.le, TwoLevel.inf]

/-- Swaps `low` and `high`.

Arguments:
* the argument: the level to swap. -/
def TwoLevel.flip : TwoLevel → TwoLevel
  | .low  => .high
  | .high => .low

/-- Masks a value: a `high` value becomes `none` (the paper's `()`), a `low` value `x` becomes
`some x`. The type does not depend on the level.

Arguments:
* `level`: the level of `x`.
* `α`: the type of `x`.
* `x`: the value to mask. -/
def maskOpt (level : TwoLevel) {α : Type} (x : α) : Option α :=
  if level = .low then some x else none

/-- Masking a `low` value keeps it.

Arguments:
* `x`: the value.

Proof: By definition. -/
@[simp] theorem maskOpt_low {α : Type} (x : α) : maskOpt .low x = some x := rfl

/-- Masking a `high` value hides it.

Arguments:
* `x`: the value.

Proof: By definition. -/
@[simp] theorem maskOpt_high {α : Type} (x : α) : maskOpt .high x = none := rfl

/-- Masks every `high` argument and a `high` return value of a footprint. Positions are preserved.

Arguments:
* `fp`: the footprint to mask.
* `args`: the level of each argument of `fp`.
* `ret`: the level of the return value of `fp`. -/
def maskFootprint (fp : Footprint) (args : fp.α → TwoLevel) (ret : TwoLevel) : Footprint where
  V    := Option fp.V
  α    := fp.α
  f    := fun i => Option (fp.f i)
  l    := fp.l
  args := fp.args.map (B := fun i => Option (fp.f i)) (fun i x => maskOpt (args i) x)
  ret  := maskOpt ret fp.ret

/-! ## LTS labels -/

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

/-! ## Two-level policies -/

/-- A two-level security policy `P`: a label is either `H`, a high transition, or `(arg_l, ret_l)`,
a low transition with a level per argument and a level for the return value.

Arguments:
* `M`: the method names. -/
structure TwoLevelPolicy (M : Type) where
  /-- The classification of a label: `none` for `H`, `some lv` for a low transition.

  Arguments:
  * `e`: the label. -/
  levels : (e : Label M) → Option (EventLevels TwoLevel e.footprint)

/-- `P e` stands for `P.levels e`.

Arguments:
* `M`: the method names. -/
instance {M : Type} :
    CoeFun (TwoLevelPolicy M)
      (fun _ => (e : Label M) → Option (EventLevels TwoLevel e.footprint)) :=
  ⟨TwoLevelPolicy.levels⟩

namespace TwoLevelPolicy

variable {M : Type}

/-- `↓F_P`: a high transition becomes `τ`, and a low transition has its high arguments and high
return value masked.

Arguments:
* `P`: the policy.
* the result: maps a label to its projection. -/
def projectF (P : TwoLevelPolicy M) : LTSLabel (Label M) → LTSLabel (Label M)
  | .τ     => .τ
  | .vis e =>
      match P e with
      | none    => .τ
      | some lv => .vis ⟨e.name, maskFootprint e.footprint lv.args lv.ret⟩

/-- `↓T_P`: as `↓F_P`, but the return value is removed from every label.

Arguments:
* `P`: the policy.
* the result: maps a label to its projection. -/
def projectT (P : TwoLevelPolicy M) : LTSLabel (Label M) → LTSLabel (Label M)
  | .τ     => .τ
  | .vis e =>
      match P e with
      | none    => .τ
      | some lv => .vis ⟨e.name, maskFootprint e.footprint lv.args .high⟩

/-- `↓F_P` keeps `τ` as `τ`.

Arguments:
* `P`: the policy.

Proof: By definition. -/
@[simp] theorem projectF_tau (P : TwoLevelPolicy M) : P.projectF .τ = .τ := rfl

/-- `↓T_P` keeps `τ` as `τ`.

Arguments:
* `P`: the policy.

Proof: By definition. -/
@[simp] theorem projectT_tau (P : TwoLevelPolicy M) : P.projectT .τ = .τ := rfl

/-- `low_P(l)`: `l` is a low transition whose arguments and return value are all `low`.

Arguments:
* `P`: the policy.
* `e`: the label `l`. -/
def IsLow (P : TwoLevelPolicy M) (e : Label M) : Prop :=
  ∃ lv, P e = some lv ∧ (∀ a, lv.args a = .low) ∧ lv.ret = .low

/-- The level of an argument of a label. Every argument of a high transition is `high`.

Arguments:
* `P`: the policy.
* `e`: the label.
* `a`: an argument position of `e`. -/
def argLevel (P : TwoLevelPolicy M) (e : Label M) (a : e.footprint.α) : TwoLevel :=
  match P e with
  | none    => .high
  | some lv => lv.args a

/-- `l` carries at least one high input.

Arguments:
* `P`: the policy.
* `e`: the label `l`. -/
def HasHighInput (P : TwoLevelPolicy M) (e : Label M) : Prop :=
  ∃ a, P.argLevel e a = .high

/-- The high inputs of a label: its low arguments and return value are replaced by `()`.

Arguments:
* `P`: the policy.
* `e`: the label. -/
def highInputs (P : TwoLevelPolicy M) (e : Label M) : Label M :=
  ⟨e.name, maskFootprint e.footprint (fun a => (P.argLevel e a).flip) .high⟩

open Classical in
/-- `idx_P`: the index of the combination of high inputs of `l`, or the default `0` when `l` has no
high input. It only depends on the high inputs of `l`.

Arguments:
* `I`: the type of indices, with `0` as the default index.
* `P`: the policy.
* `g`: the encoding of a combination of high inputs as an index.
* `e`: the label `l`. -/
noncomputable def idx {I : Type _} [Zero I] (P : TwoLevelPolicy M) (g : Label M → I)
    (e : Label M) : I :=
  if P.HasHighInput e then g (P.highInputs e) else 0

/-- A label without high input has index `0`.

Arguments:
* `P`: the policy.
* `g`: the encoding of high inputs.
* `h`: `e` has no high input.

Proof: By the definition of `idx`. -/
theorem idx_of_not_hasHighInput {I : Type _} [Zero I] (P : TwoLevelPolicy M)
    (g : Label M → I) {e : Label M} (h : ¬ P.HasHighInput e) : P.idx g e = 0 := by
  simp [idx, h]

/-- A label with a high input has index `g` of its high inputs.

Arguments:
* `P`: the policy.
* `g`: the encoding of high inputs.
* `h`: `e` has a high input.

Proof: By the definition of `idx`. -/
theorem idx_of_hasHighInput {I : Type _} [Zero I] (P : TwoLevelPolicy M)
    (g : Label M → I) {e : Label M} (h : P.HasHighInput e) :
    P.idx g e = g (P.highInputs e) := by
  simp [idx, h]

/-- `low_P` on the labels of an LTS: `IsLow` on a visible label, and always true on `τ`, which
carries no high data.

Arguments:
* `P`: the policy.
* the argument: the label. -/
def low (P : TwoLevelPolicy M) : LTSLabel (Label M) → Prop
  | .vis e => P.IsLow e
  | .τ     => True

/-- `idx_P` on the labels of an LTS: `τ` has no high input, so it has the default index `0`.

Arguments:
* `I`: the type of indices, with `0` as the default index.
* `P`: the policy.
* `g`: the encoding of high inputs.
* the argument: the label. -/
noncomputable def idxL {I : Type _} [Zero I] (P : TwoLevelPolicy M) (g : Label M → I) :
    LTSLabel (Label M) → I
  | .vis e => P.idx g e
  | .τ     => 0

end TwoLevelPolicy

/-- Build a two-level policy for a module from a per-method classification. For each method name,
`rule` returns either `none` (a fully `high` transition `H`) or `some (argLevels, retLevel)`: the
`k`-th argument gets `argLevels[k]` (positions past the list, and any ill-formed footprint, get
`dflt`), and the return value gets `retLevel`. Each footprint is read by `EventLevels.ofList`, so the
policy is total over all labels. The module argument only fixes the method-name type `M`.

Arguments:
* `R`, `M`: the rule names and method names of the module.
* `m`: the module, which only fixes `M`.
* `rule`: the per-method classification.
* `dflt`: the level of argument positions with no entry in the list. -/
noncomputable def _root_.ReachingStar.Bluespec.Module.twoLevelPolicy {R M : Type} (_m : Module R M)
    (rule : M → Option (List TwoLevel × TwoLevel)) (dflt : TwoLevel := .low) :
    TwoLevelPolicy M where
  levels e := (rule e.name).map fun p => EventLevels.ofList e.footprint p.1 dflt p.2

/-- A two-level policy with its encoding of high inputs, so that `idx_P` is determined by `P`.

Arguments:
* `I`: the type of indices.
* `M`: the method names. -/
structure IndexedPolicy (I M : Type) extends TwoLevelPolicy M where
  /-- The encoding of a combination of high inputs (a `highInputs` label) as an index. -/
  g : Label M → I

/-! ## Multi-level policies and observers -/

/-- A security policy over any finite set of levels: `none` for a high transition, `some lv` for a
low one with a level per argument and for the return value.

Arguments:
* `L`: the security levels.
* `M`: the method names. -/
structure SecurityPolicy (L : Type) [Fintype L] (M : Type) where
  /-- The classification of a label: `none` for `H`, `some lv` for a low transition.

  Arguments:
  * `e`: the label. -/
  levels : (e : Label M) → Option (EventLevels L e.footprint)

section Observers
variable {L : Type} [Fintype L] [Preorder L] [DecidableLE L] {M : Type}

/-- What an observer sees of a value: it sees the value iff its level is `≤ obs`.

Arguments:
* `obs`: the level of the observer.
* `l`: the level of the value. -/
def lower (obs l : L) : TwoLevel := if l ≤ obs then .low else .high

/-- An observer at `obs` sees a value of level `l` iff `l ≤ obs`.

Arguments:
* `obs`: the level of the observer.
* `l`: the level of the value.

Proof: By cases on `l ≤ obs`. -/
theorem lower_eq_low {obs l : L} : lower obs l = .low ↔ l ≤ obs := by
  unfold lower; split_ifs with h <;> simp [h]

/-- A stronger observer sees at least as much.

Arguments:
* `obs`, `obs'`: the two observers.
* `l`: the level of the value.
* `h`: `obs ≤ obs'`.

Proof: By transitivity of `≤`. -/
theorem lower_mono {obs obs' l : L} (h : obs ≤ obs') :
    lower obs l = .low → lower obs' l = .low := by
  rw [lower_eq_low, lower_eq_low]; exact fun hl => le_trans hl h

/-- The two-level policy that `P` induces for an observer: levels `≤ obs` become `low`, all others
`high`, and high transitions stay high.

Arguments:
* `P`: the multi-level policy.
* `obs`: the level of the observer. -/
def SecurityPolicy.view (P : SecurityPolicy L M) (obs : L) : TwoLevelPolicy M :=
  ⟨fun e => (P.levels e).map fun lv =>
    { args := fun i => lower obs (lv.args i)
      ret  := lower obs lv.ret }⟩

/-- `P obs` is the two-level policy of the observer `obs`. -/
instance : CoeFun (SecurityPolicy L M) (fun _ => L → TwoLevelPolicy M) :=
  ⟨SecurityPolicy.view⟩

/-- For two levels, the `low` observer sees exactly the levels of the policy.

Arguments:
* `l`: the level.

Proof: By cases on `l`. -/
theorem lower_low (l : TwoLevel) : lower .low l = l := by
  cases l <;> rfl

/-- The `high` observer sees everything.

Arguments:
* `l`: the level.

Proof: By cases on `l`. -/
theorem lower_high (l : TwoLevel) : lower .high l = .low := by
  cases l <;> rfl

end Observers

end ReachingStar.Security

end File_SecurityPolicy

/-! ## From NFI.lean -/

section File_NFI

/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


/-!
# Generic non-interference definitions

LTSs and their weak bisimilarity, the ORAAT semantics of a module, its projections `⟦M⟧^P` and
`⟦M⟧^{P_i}` by a policy, functional non-interference (Definition 3), and `NFI`, which overwrites
high inputs and is equivalent to it. The policies themselves are in `SecurityPolicy.lean`.
-/

open BluespecPrelude
open BluespecVerification

namespace ReachingStar.Security

open ReachingStar.Bluespec

/-! ## Labelled transition systems -/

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

/-- The paper's `s -l→ s'`: `(s, l, s') ∈ T`.

Arguments:
* `A`: the LTS.
* `s`, `s'`: the start and end states.
* `l`: the label. -/
abbrev Step (A : LTS S L) (s : S) (l : L) (s' : S) : Prop :=
  (s, l, s') ∈ A.T

/-- Notation for `s -l→ s'` in the LTS `A`.

Arguments:
* `s`, `s'`: the start and end states.
* `A`: the LTS.
* `l`: the label. -/
scoped notation:50 s " ⟶[" A ", " l "] " s' => LTS.Step A s l s'

/-- Definition 1: `R` is a bisimulation relation for `A` and `B`.

Arguments:
* `A`, `B`: the two LTSs, over the same labels.
* `R`: the candidate relation between states of `A` and states of `B`. -/
def IsBisimRel (A : LTS Sa L) (B : LTS Sb L) (R : Sa → Sb → Prop) : Prop :=
  ∀ a b, R a b → ∀ l : L,
    (∀ a', (a ⟶[A, l] a') → ∃ b', (b ⟶[B, l] b') ∧ R a' b') ∧
    (∀ b', (b ⟶[B, l] b') → ∃ a', (a ⟶[A, l] a') ∧ R a' b')

/-- `A ∼ B`: some bisimulation relation relates `I_A` and `I_B`.

Arguments:
* `A`, `B`: the two LTSs, compared from their initial states. -/
def StronglyBisimilar (A : LTS Sa L) (B : LTS Sb L) : Prop :=
  ∃ R : Sa → Sb → Prop, IsBisimRel A B R ∧ R A.I B.I

/-- Notation for strong bisimilarity. -/
scoped infix:50 " ∼ " => LTS.StronglyBisimilar

/-- Zero or more `τ` steps.

Arguments:
* `A`: the LTS.
* the arguments: the start and end states. -/
def TauStar (A : LTS S (LTSLabel E)) : S → S → Prop :=
  Relation.ReflTransGen (fun s s' => A.Step s .τ s')

/-- The paper's `a =l⇒ a'`: zero or more silent transitions `τ` before and after the `l`-transition.

Arguments:
* `A`: the LTS.
* `a`, `a'`: the start and end states.
* `l`: the label. -/
def WeakStep (A : LTS S (LTSLabel E)) (a : S) (l : LTSLabel E) (a' : S) : Prop :=
  ∃ a₁ a₂, A.TauStar a a₁ ∧ A.Step a₁ l a₂ ∧ A.TauStar a₂ a'

/-- Definition 2: `R` is a weak bisimulation relation for `A` and `B`.

Arguments:
* `A`, `B`: the two LTSs, over the same labels.
* `R`: the candidate relation between states of `A` and states of `B`. -/
def IsWeakBisimRel (A : LTS Sa (LTSLabel E)) (B : LTS Sb (LTSLabel E))
    (R : Sa → Sb → Prop) : Prop :=
  ∀ a b, R a b → ∀ l : LTSLabel E,
    (∀ a', A.Step a l a' → ∃ b', B.WeakStep b l b' ∧ R a' b') ∧
    (∀ b', B.Step b l b' → ∃ a', A.WeakStep a l a' ∧ R a' b')

/-- `A ≈ B`: some weak bisimulation relation relates `I_A` and `I_B`.

Arguments:
* `A`, `B`: the two LTSs, compared from their initial states. -/
def WeaklyBisimilar (A : LTS Sa (LTSLabel E)) (B : LTS Sb (LTSLabel E)) : Prop :=
  ∃ R : Sa → Sb → Prop, IsWeakBisimRel A B R ∧ R A.I B.I

/-- Notation for `s =l⇒ s'` in the LTS `A`.

Arguments:
* `s`, `s'`: the start and end states.
* `A`: the LTS.
* `l`: the label. -/
scoped notation:50 s " ⟹[" A ", " l "] " s' => LTS.WeakStep A s l s'

/-- Notation for weak bisimilarity. -/
scoped infix:50 " ≈ " => LTS.WeaklyBisimilar

/-- A step is a weak step.

Arguments:
* `h`: the step.

Proof: With no `τ` before or after. -/
theorem WeakStep.of_step {A : LTS S (LTSLabel E)} {s s' : S} {l : LTSLabel E}
    (h : s ⟶[A, l] s') : s ⟹[A, l] s' :=
  ⟨s, s', .refl, h, .refl⟩

/-- Relabelling: `(S, L, T, I) ↦ (S, f(L), {(s, f l, s') | (s, l, s') ∈ T}, I)`.

Arguments:
* `A`: the LTS to relabel.
* `f`: the function applied to every label, such as a projection `↓F_P`. -/
def map (A : LTS S (LTSLabel E)) (f : LTSLabel E → LTSLabel E') : LTS S (LTSLabel E') where
  T := {t | ∃ l, f l = t.2.1 ∧ A.Step t.1 l t.2.2}
  I := A.I

/-- Every step of `A` gives a step of `A.map f`, with label `f l`.

Arguments:
* `h`: the step of `A`.

Proof: By the definition of `map`. -/
theorem map_step {A : LTS S (LTSLabel E)} {f : LTSLabel E → LTSLabel E'} {s s' : S} {l : LTSLabel E}
    (h : A.Step s l s') : (A.map f).Step s (f l) s' :=
  ⟨l, rfl, h⟩

/-- A `τ*` path on the left of a weak bisimulation is matched by a `τ*` path on the right.

Arguments:
* `hR`: the weak bisimulation.
* `hab`: the start states are related.
* `h`: the path on the left.

Proof: By induction on the path, matching each `τ` step with a weak `τ` step. -/
theorem IsWeakBisimRel.tauStar_left {A : LTS Sa (LTSLabel E)} {B : LTS Sb (LTSLabel E)}
    {R : Sa → Sb → Prop}
    (hR : IsWeakBisimRel A B R) {a a' : Sa} {b : Sb}
    (hab : R a b) (h : A.TauStar a a') :
    ∃ b', B.TauStar b b' ∧ R a' b' := by
  induction h with
  | refl => exact ⟨b, .refl, hab⟩
  | tail _ hst ih =>
      obtain ⟨b₁, hb₁, hr₁⟩ := ih
      obtain ⟨b₂, ⟨u, v, hp, hm, hq⟩, hr₂⟩ := (hR _ _ hr₁ .τ).1 _ hst
      exact ⟨b₂, hb₁.trans (hp.trans (.head hm hq)), hr₂⟩

/-- An invariant preserved by every step holds along `τ*` paths.

Arguments:
* `Inv`: the invariant.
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
* `Inv`: the invariant.
* `hInv`: every step preserves `Inv`.
* `h`: the weak step.
* `ha`: `Inv` holds at the start.

Proof: Apply `TauStar.invariant` before and after the `l`-transition. -/
theorem WeakStep.invariant {A : LTS S (LTSLabel E)} {Inv : S → Prop}
    (hInv : ∀ s l s', Inv s → A.Step s l s' → Inv s')
    {a a' : S} {l : LTSLabel E} (h : A.WeakStep a l a') (ha : Inv a) : Inv a' := by
  obtain ⟨a₁, a₂, h₁, h₂, h₃⟩ := h
  exact TauStar.invariant hInv h₃ (hInv _ _ _ (TauStar.invariant hInv h₁ ha) h₂)

/-- An invariant of `A` is an invariant of any relabelling of `A`.

Arguments:
* `Inv`: the invariant.
* `hInv`: every step of `A` preserves `Inv`.

Proof: A step of `A.map f` comes from a step of `A`. -/
theorem map_invariant {A : LTS S (LTSLabel E)} {f : LTSLabel E → LTSLabel E'} {Inv : S → Prop}
    (hInv : ∀ s l s', Inv s → A.Step s l s' → Inv s') :
    ∀ s l s', Inv s → (A.map f).Step s l s' → Inv s' :=
  fun _ _ _ hs ⟨_, _, h⟩ => hInv _ _ _ hs h

end LTS

/-! ## ORAAT semantics of a module

Helper functions to convert a module into an LTS. -/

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

/-- The LTS of a module: `⟦M⟧_ORAAT ≜ (S, L, T, I)` with `T = T_M ∪ T_R`. A `Module` has no initial
state of its own, so `init` is an argument.

Arguments:
* `R`, `M`: the rule names and method names of the module.
* `m`: the module.
* `init`: the initial state `I`. -/
def _root_.ReachingStar.Bluespec.Module.oraat {R M : Type} (m : Module R M)
    (init : m.State) : LTS m.State (LTSLabel (Label M)) where
  T := m.methodTransitions ∪ m.ruleTransitions
  I := init

/-- A `τ` step of `⟦M⟧_ORAAT` is exactly the firing of a rule of `M`.

Arguments:
* `m`: the module.
* `init`: the initial state.
* `s`, `s'`: the start and end states.

Proof: A `τ` label can only come from `T_R`. -/
theorem _root_.ReachingStar.Bluespec.Module.oraat_tau_iff {R M : Type} {m : Module R M}
    {init s s' : m.State} :
    (m.oraat init).Step s .τ s' ↔ m.getARule s s' := by
  constructor
  · rintro (⟨_, _, _, -, h⟩ | ⟨_, _, hr, h⟩)
    · cases h
    · cases h
      exact hr
  · exact fun h => .inr ⟨s, s', h, rfl⟩

/-- A visible step of `⟦M⟧_ORAAT` is exactly a call of the method of `M` with that label.

Arguments:
* `m`: the module.
* `init`: the initial state.
* `s`, `s'`: the start and end states.
* `e`: the label.

Proof: A visible label can only come from `T_M`. -/
theorem _root_.ReachingStar.Bluespec.Module.oraat_vis_iff {R M : Type} {m : Module R M}
    {init s s' : m.State} {e : Label M} :
    (m.oraat init).Step s (.vis e) s' ↔ m.getMethod s e s' := by
  constructor
  · rintro (⟨_, _, _, hm, h⟩ | ⟨_, _, -, h⟩)
    · cases h
      exact hm
    · cases h
  · exact fun h => .inl ⟨s, e, s', h, rfl⟩

/-! ## Projected semantics -/

namespace TwoLevelPolicy

variable {M : Type}

/-- `⟦M⟧^P_ORAAT`: the ORAAT semantics of `m` with labels projected by `↓F_P`.

Arguments:
* `R`: the rule names of the module.
* `P`: the policy.
* `m`: the module.
* `init`: the initial state. -/
def semF {R : Type} (P : TwoLevelPolicy M) (m : Module R M) (init : m.State) :
    LTS m.State (LTSLabel (Label M)) :=
  (m.oraat init).map P.projectF

/-- The timing view of `⟦M⟧^P_ORAAT`, with labels projected by `↓T_P`.

Arguments:
* `R`: the rule names of the module.
* `P`: the policy.
* `m`: the module.
* `init`: the initial state. -/
def semT {R : Type} (P : TwoLevelPolicy M) (m : Module R M) (init : m.State) :
    LTS m.State (LTSLabel (Label M)) :=
  (m.oraat init).map P.projectT

/-- `⟦M⟧^{P_i}_ORAAT = (S, L^P, T^{P_i}, I)` with
`T^{P_i} = {(s, l ↓F_P, s') | (s, l, s') ∈ T, low_P(l) ∨ idx_P(l) = i}`.

Arguments:
* `R`: the rule names of the module.
* `I`: the type of indices.
* `P`: the policy.
* `g`: the encoding of high inputs used by `idx_P`.
* `i`: the index of the combination of high inputs to keep.
* `m`: the module.
* `init`: the initial state. -/
noncomputable def semFAt {R I : Type _} [Zero I] (P : TwoLevelPolicy M) (g : Label M → I) (i : I)
    (m : Module R M) (init : m.State) : LTS m.State (LTSLabel (Label M)) where
  T := {t | ∃ l, P.projectF l = t.2.1 ∧ (m.oraat init).Step t.1 l t.2.2 ∧
    (P.low l ∨ P.idxL g l = i)}
  I := init

/-- A transition of `⟦M⟧_ORAAT` passing the filter is a transition of `⟦M⟧^{P_i}`.

Arguments:
* `h`: the transition.
* `hk`: it passes the filter.

Proof: By the definition of `semFAt`. -/
theorem semFAt_step {R I : Type _} [Zero I] {P : TwoLevelPolicy M} {g : Label M → I} {i : I}
    {m : Module R M} {init s s' : m.State} {l : LTSLabel (Label M)}
    (h : (m.oraat init).Step s l s') (hk : P.low l ∨ P.idxL g l = i) :
    (P.semFAt g i m init).Step s (P.projectF l) s' :=
  ⟨l, rfl, h, hk⟩

/-- Every transition of `⟦M⟧^{P_i}` is a transition of `⟦M⟧^P`: `T^{P_i} ⊆ T^P`.

Arguments:
* `P`: the policy.
* `g`: the encoding of high inputs used by `idx_P`.
* `i`: the index.
* `h`: the transition.

Proof: Forget the filter. -/
theorem semFAt_sub {R I : Type _} [Zero I] (P : TwoLevelPolicy M) (g : Label M → I)
    (i : I) {m : Module R M} {init s s' : m.State} {l : LTSLabel (Label M)}
    (h : (P.semFAt g i m init).Step s l s') : (P.semF m init).Step s l s' :=
  let ⟨l₀, hl, h, _⟩ := h
  ⟨l₀, hl, h⟩

/-- The concretization `M_i`: a module whose methods are the transitions of `m` passing the filter
of `T^{P_i}`, with the same states and rules. It is a proof tool: FNI is defined on the LTS by
`semFAt`, and `semF_concretize` shows that the two agree.

Arguments:
* `R`: the rule names of the module.
* `I`: the type of indices.
* `P`: the policy.
* `g`: the encoding of high inputs used by `idx_P`.
* `i`: the index of the combination of high inputs to keep.
* `m`: the module to concretize. -/
noncomputable def concretize {R I : Type _} [Zero I] (P : TwoLevelPolicy M) (g : Label M → I)
    (i : I) (m : Module R M) : Module R M where
  State   := m.State
  rules   := m.rules
  methods := fun n fp s s' => m.methods n fp s s' ∧ (P.IsLow ⟨n, fp⟩ ∨ P.idx g ⟨n, fp⟩ = i)
  init    := m.init
/-- A transition of `⟦M_i⟧_ORAAT` is a transition of `⟦M⟧_ORAAT` passing the filter.

Arguments:
* `m`: the module.
* `init`: the initial state.
* `s`, `s'`: the start and end states.
* `l`: the label.

Proof: By cases on the label: rules are unchanged, and a method of `M_i` is a method of `m` with
the filter. -/
theorem concretize_step {R I : Type _} [Zero I] {P : TwoLevelPolicy M} {g : Label M → I} {i : I}
    {m : Module R M} {init s s' : m.State} {l : LTSLabel (Label M)} :
    ((P.concretize g i m).oraat init).Step s l s' ↔
      (m.oraat init).Step s l s' ∧ (P.low l ∨ P.idxL g l = i) := by
  cases l with
  | τ =>
      constructor
      · intro h
        exact ⟨Module.oraat_tau_iff.mpr ((Module.oraat_tau_iff (m := P.concretize g i m)).mp h),
          .inl trivial⟩
      · rintro ⟨h, -⟩
        exact (Module.oraat_tau_iff (m := P.concretize g i m)).mpr
          ((Module.oraat_tau_iff (m := m)).mp h)
  | vis e =>
      constructor
      · intro h
        obtain ⟨hm, hk⟩ := (Module.oraat_vis_iff (m := P.concretize g i m)).mp h
        exact ⟨Module.oraat_vis_iff.mpr hm, hk⟩
      · rintro ⟨h, hk⟩
        exact (Module.oraat_vis_iff (m := P.concretize g i m)).mpr
          ⟨(Module.oraat_vis_iff (m := m)).mp h, hk⟩

/-- The projection of the concretization is `⟦M⟧^{P_i}`: `⟦M_i⟧^P = ⟦M⟧^{P_i}`.

Arguments:
* `P`: the policy.
* `g`: the encoding of high inputs used by `idx_P`.
* `i`: the index.
* `m`: the module.
* `init`: the initial state.

Proof: The two sets of transitions are equal by `concretize_step`. -/
theorem semF_concretize {R I : Type _} [Zero I] (P : TwoLevelPolicy M) (g : Label M → I) (i : I)
    (m : Module R M) (init : m.State) :
    P.semF (P.concretize g i m) init = P.semFAt g i m init := by
  have hT : (P.semF (P.concretize g i m) init).T = (P.semFAt g i m init).T := by
    ext ⟨s, l, s'⟩
    constructor
    · rintro ⟨l₀, hl, h⟩
      obtain ⟨h₁, h₂⟩ := concretize_step.mp h
      exact ⟨l₀, hl, h₁, h₂⟩
    · rintro ⟨l₀, hl, h, hk⟩
      exact ⟨l₀, hl, concretize_step.mpr ⟨h, hk⟩⟩
  exact congrArg (fun T => LTS.mk T init) hT

end TwoLevelPolicy

section Observers
variable {L : Type} [Fintype L] [Preorder L] [DecidableLE L] {M : Type}

/-- `⟦M⟧^{P obs}_ORAAT`: the ORAAT semantics as seen by an observer.

Arguments:
* `R`: the rule names of the module.
* `P`: the multi-level policy.
* `obs`: the level of the observer.
* `m`: the module.
* `init`: the initial state. -/
def observe {R : Type} (P : SecurityPolicy L M) (obs : L) (m : Module R M)
    (init : m.State) : LTS m.State (LTSLabel (Label M)) :=
  (P obs).semF m init

end Observers

/-! ## Functional non-interference -/

/-- Definition 3, functional non-interference: `FNI_P(M) ≜ ∀ i, ⟦M⟧^P_ORAAT ≈ ⟦M⟧^{P_i}_ORAAT`.

Arguments:
* `R`, `M`: the rule names and method names of the module.
* `I`: the type of indices, with `0` as the default index.
* `P`: the policy, which carries the encoding of high inputs.
* `m`: the module.
* `init`: the initial state of both LTSs. -/
noncomputable def FNI {R I M : Type} [Zero I] (P : IndexedPolicy I M)
    (m : Module R M) (init : m.State) : Prop :=
  ∀ i : I, LTS.WeaklyBisimilar (P.semF m init) (P.semFAt P.g i m init)

/-- FNI through concretization: `FNI_P(M)` iff `M` is weakly bisimilar to each of its
concretizations `M_i`, all seen through the policy.

Arguments:
* `P`: the policy.
* `m`: the module.
* `init`: the initial state.

Proof: Rewrite with `semF_concretize` in both directions. -/
theorem FNI_iff_concretize {R I M : Type} [Zero I] (P : IndexedPolicy I M)
    (m : Module R M) (init : m.State) :
    FNI P m init ↔
      ∀ i : I, LTS.WeaklyBisimilar (P.semF m init) (P.semF (P.concretize P.g i m) init) := by
  constructor
  · intro h i
    rw [TwoLevelPolicy.semF_concretize]
    exact h i
  · intro h i
    rw [← TwoLevelPolicy.semF_concretize]
    exact h i

end ReachingStar.Security

namespace ReachingStar.Bluespec

/-! ## Realizable footprints -/

/-- `φ` is a realizable footprint of method `n` in `x`: some state pair fires it.

Arguments:
* `x`: the module.
* `n`: the method.
* `φ`: the footprint. -/
def Module.Real (x : Module R M) (n : M) (φ : Footprint) : Prop :=
  ∃ s s', x.methods n φ s s'

end ReachingStar.Bluespec

/-! ## Non-interference by overwriting high inputs -/

namespace ReachingStar.Security

open ReachingStar.Bluespec

/-- `r` overwrites the high inputs of a label to the values of index `i`, in a well-behaved way:
`r e e'` means that `e` runs as `e'`. The policy cannot see the overwriting, the label that runs
is one `T^{P_i}` keeps, and a real label that `T^{P_i}` keeps runs as itself.

Arguments:
* `P`: the policy.
* `i`: the index.
* `m`: the module.
* `r`: the overwriting, a relation between labels. -/
def Fixes {R I M : Type} [Zero I] (P : IndexedPolicy I M) (i : I)
    (m : Module R M) (r : Label M → Label M → Prop) : Prop :=
  (∀ e e', r e e' → P.projectF (.vis e') = P.projectF (.vis e)) ∧
  (∀ e e', r e e' → P.IsLow e' ∨ P.idx P.g e' = i) ∧
  (∀ e, m.Real e.name e.footprint → (P.IsLow e ∨ P.idx P.g e = i) → r e e)

/-- `m` where a call labelled `e` runs as any `e'` with `r e e'`. The event stays the caller's `e`.

Arguments:
* `r`: the overwriting.
* `m`: the module. -/
def overwrite {R M : Type} (r : Label M → Label M → Prop) (m : Module R M) : Module R M where
  State   := m.State
  rules   := m.rules
  methods := fun n fp s s' => ∃ e', r ⟨n, fp⟩ e' ∧ m.getMethod s e' s'
  init    := m.init
/-- `NFI_P(M)`: overwriting the high inputs of `M` to the values of any index cannot be told apart
from `M`, once labels are hidden by the policy.

Arguments:
* `P`: the policy.
* `m`: the module.
* `init`: the initial state. -/
def NFI {R I M : Type} [Zero I] (P : IndexedPolicy I M) (m : Module R M)
    (init : m.State) : Prop :=
  ∀ (i : I) (r : Label M → Label M → Prop), Fixes P i m r →
    LTS.WeaklyBisimilar (P.semF m init) (P.semF (overwrite r m) init)

/-- Overwriting the high inputs gives `⟦M⟧^{P_i}`.

Arguments:
* `h`: `r` is a well-behaved overwriting at index `i`.
* `init`: the initial state.

Proof: The two sets of transitions are equal. A call `e` running as `e'` has the label of `e'`
and passes the filter, and a kept label runs as itself. -/
theorem semF_overwrite {R I M : Type} [Zero I] {P : IndexedPolicy I M} {i : I}
    {m : Module R M} {r : Label M → Label M → Prop} (h : Fixes P i m r) (init : m.State) :
    P.semF (overwrite r m) init = P.semFAt P.g i m init := by
  have hT : (P.semF (overwrite r m) init).T = (P.semFAt P.g i m init).T := by
    ext ⟨s, l, s'⟩
    constructor
    · rintro ⟨l₀, hl, hs⟩
      cases l₀ with
      | τ =>
          exact ⟨.τ, hl, (Module.oraat_tau_iff (m := m)).mpr
            ((Module.oraat_tau_iff (m := overwrite r m)).mp hs), .inl trivial⟩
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

/-- FNI and NFI are equivalent when every index has a well-behaved overwriting.

Arguments:
* `P`: the policy.
* `m`: the module.
* `init`: the initial state.
* `hr`: every index `i` has an overwriting.

Proof: By `semF_overwrite`, the LTS of an overwriting at `i` is `⟦M⟧^{P_i}`. -/
theorem FNI_iff_NFI {R I M : Type} [Zero I] (P : IndexedPolicy I M)
    (m : Module R M) (init : m.State) (hr : ∀ i, ∃ r, Fixes P i m r) :
    FNI P m init ↔ NFI P m init := by
  constructor
  · intro h i r hf
    rw [semF_overwrite hf]
    exact h i
  · intro h i
    obtain ⟨r, hf⟩ := hr i
    rw [← semF_overwrite hf]
    exact h i r hf

end ReachingStar.Security

end File_NFI

/-! ## From n-level policies -/

section File_NLevel

/-
n-level security policies.

The levels form a finite lattice `L` with `n = Fintype.card L` levels and a least level `⊥`. An
observer has a level `obs` and sees exactly the values whose level is `≤ obs`. A security property
of an n-level policy is the property for every observer.

`SecurityPolicy L M` (in the SecurityPolicy part) is the n-level policy. For one observer,
`lower obs ℓ` says whether `obs` sees a value of level `ℓ` (`low`) or not (`high`), and
`P.view obs` is the policy as `obs` sees it. The n-level definitions below are built from these
views, so every n-level theorem reduces, observer by observer, to the proofs of the other parts.

* `maskOpt_lower`: `obs` sees a value of level `ℓ` iff `ℓ ≤ obs`.
* `lower_bot`, `lower_sup`, `lower_getD`: the view of an observer preserves `⊥` and `⊔`.
* `NPolicy`: an n-level policy with, for every observer, an encoding of the inputs it does not see.
* `NPolicy.view`: the indexed policy of one observer.
* `FNIN`, `NFIN`: FNI (Definition 3) and NFI for every observer; `FNIN_iff_NFIN`.
-/

namespace ReachingStar.Security

open ReachingStar.Bluespec

/-- An n-level indexed policy: a policy over the levels `L`, and for every observer `obs` an
encoding `g obs` of the inputs that `obs` does not see, as an index of type `I obs`.

Arguments:
* `L`: the levels.
* `I`: the index type of each observer.
* `M`: the method names. -/
structure NPolicy (L : Type) [Fintype L] (I : L → Type) (M : Type) where
  /-- The policy: the level of every argument and return value of every label. -/
  P : SecurityPolicy L M
  /-- The encoding of the hidden inputs, for each observer. -/
  g : (obs : L) → Label M → I obs

section NLevel

variable {L : Type} [Fintype L] [Lattice L] [OrderBot L] [DecidableLE L] {M : Type}

/-- What the observer `obs` sees of a value of level `ℓ`: the value when `ℓ ≤ obs`, `()` otherwise.

Arguments:
* `obs`: the observer.
* `ℓ`: the level of the value.
* `x`: the value.

Proof: By cases on `ℓ ≤ obs`. -/
theorem maskOpt_lower (obs ℓ : L) {α : Type} (x : α) :
    maskOpt (lower obs ℓ) x = if ℓ ≤ obs then some x else none := by
  unfold lower
  split_ifs <;> rfl

/-- Every observer sees the least level.

Proof: `⊥ ≤ obs`. -/
theorem lower_bot (obs : L) : lower obs (⊥ : L) = .low :=
  lower_eq_low.mpr bot_le

/-- An observer sees `ℓ ⊔ ℓ'` iff it sees both: its view preserves joins.

Proof: By cases on `ℓ ≤ obs` and `ℓ' ≤ obs`, with `sup_le_iff`. -/
theorem lower_sup (obs ℓ ℓ' : L) : lower obs (ℓ ⊔ ℓ') = lower obs ℓ ⊔ lower obs ℓ' := by
  unfold lower
  by_cases h : ℓ ≤ obs <;> by_cases h' : ℓ' ≤ obs <;> simp [h, h', sup_le_iff] <;> rfl

/-- Looking up a level in a list with default `⊥` and then taking the view of `obs` is looking up
in the list of views with default `low`.

Proof: By induction on the list. -/
theorem lower_getD (obs : L) (l : List L) (k : Nat) :
    lower obs (l.getD k ⊥) = (l.map (lower obs)).getD k .low := by
  induction l generalizing k with
  | nil => simpa using lower_bot obs
  | cons a l ih =>
    cases k with
    | zero => simp
    | succ k => simpa using ih k

/-- The policy of the observer `obs`: the levels `obs` sees become `low`, the others `high`, with
the encoding `g obs` of the inputs `obs` does not see.

Arguments:
* `Q`: the n-level policy.
* `obs`: the observer. -/
def NPolicy.view {I : L → Type} (Q : NPolicy L I M) (obs : L) : IndexedPolicy (I obs) M :=
  { toTwoLevelPolicy := Q.P.view obs, g := Q.g obs }

/-- n-level functional non-interference: for every observer `obs` and every combination `i` of the
inputs `obs` does not see, `⟦M⟧^{P,obs} ≈ ⟦M⟧^{P,obs}_i` (Definition 3 for every observer).

Arguments:
* `Q`: the n-level policy.
* `m`: the module.
* `init`: the initial state. -/
noncomputable def FNIN {I : L → Type} [∀ obs, Zero (I obs)] {R : Type} (Q : NPolicy L I M)
    (m : Bluespec.Module R M) (init : m.State) : Prop :=
  ∀ obs : L, FNI (Q.view obs) m init

/-- n-level non-interference by overwriting: `NFI` for every observer.

Arguments:
* `Q`: the n-level policy.
* `m`: the module.
* `init`: the initial state. -/
noncomputable def NFIN {I : L → Type} [∀ obs, Zero (I obs)] {R : Type} (Q : NPolicy L I M)
    (m : Bluespec.Module R M) (init : m.State) : Prop :=
  ∀ obs : L, NFI (Q.view obs) m init

/-- The two n-level formulations agree when every observer and index has a well-behaved
overwriting.

Arguments:
* `Q`: the n-level policy.
* `m`: the module.
* `init`: the initial state.
* `hr`: an overwriting `Fixes` every index of every observer.

Proof: `FNI_iff_NFI` for every observer. -/
theorem FNIN_iff_NFIN {I : L → Type} [∀ obs, Zero (I obs)] {R : Type} (Q : NPolicy L I M)
    (m : Bluespec.Module R M) (init : m.State)
    (hr : ∀ obs (i : I obs), ∃ r, Fixes (Q.view obs) i m r) :
    FNIN Q m init ↔ NFIN Q m init :=
  ⟨fun h obs => (FNI_iff_NFI (Q.view obs) m init (hr obs)).mp (h obs),
   fun h obs => (FNI_iff_NFI (Q.view obs) m init (hr obs)).mpr (h obs)⟩

end NLevel

end ReachingStar.Security

end File_NLevel

-- =================================================================================================
/-! # Step 1. Formalise multiply in Lean -/
-- =================================================================================================

/-! ## From Multiplier.lean -/

section File_Multiplier

/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

open BluespecPrelude
open BluespecVerification
open ReachingStar.Security

namespace ReachingStar.MultiplierParams
/-! ## Parameters -/

/-- The base the multiplier counts in. -/
def base  : Nat := 2

/-- The number of digits of the operands, here bits. -/
def width : Nat := 8






end ReachingStar.MultiplierParams

namespace ReachingStar.MultiplierSpec

/-- The externally observable state of the specification. -/
structure State where
  /-- The result of the multiplication. -/
  result : Nat
  /-- Whether a computation is in progress. -/
  busy   : Bool


/-- The initial state of the specification: no result yet and no computation in progress
(`busy = false`). It is the state `SpecModule.init` names. -/
def init_state : ReachingStar.MultiplierSpec.State :=
      { result := 0
      , busy := false }

def def_state : ReachingStar.MultiplierSpec.State :=
    init_state

/-- The operand width of the specification. -/
def width   : Nat := ReachingStar.MultiplierParams.width

/-- The base of the specification. -/
def base    : Nat := ReachingStar.MultiplierParams.base

/-- The modulus: the computation is done in `ℤ/(base^width)ℤ`. -/
def modulus : Nat := base ^ width

/-- Specification of `put`: stores the product of the operands and sets `busy`.

Arguments:
* `_`: the current state, ignored.
* `v1`: the first operand.
* `v2`: the second operand. -/
def meth_put (_ : State) (v1 v2 : BitVec width) : t_actionvalue_ unit_ State :=
  { avValue_ := Unit_
  , avAction_ := { result := (v1.toNat * v2.toNat) % modulus, busy := true } }

/-- Guard of `put`: ready when not busy.

Arguments:
* `s`: the current state. -/
def meth_RDY_put (s : State) : t_bool :=
  if s.busy then BFalse Unit_ else BTrue Unit_

/-- Specification of `getV`: returns the result and keeps the state.

Arguments:
* `s`: the current state. -/
def meth_getV (s : State) : t_actionvalue_ Nat State :=
  { avValue_ := s.result
  , avAction_ := s }

/-- Guard of `getV`: ready when busy.

Arguments:
* `s`: the current state. -/
def meth_RDY_getV (s : State) : t_bool :=
  if s.busy then BTrue Unit_ else BFalse Unit_

/-- Specification of `getA`: acknowledges the result and clears `busy`.

Arguments:
* `s`: the current state. -/
def meth_getA (s : State) : t_actionvalue_ unit_ State :=
  { avValue_ := Unit_
  , avAction_ := { s with busy := false } }

/-- Guard of `getA`: ready when busy.

Arguments:
* `s`: the current state. -/
def meth_RDY_getA (s : State) : t_bool :=
  if s.busy then BTrue Unit_ else BFalse Unit_

end ReachingStar.MultiplierSpec

namespace ReachingStar.MultiplierImpl

/-- The internal state of the iterative implementation. -/
structure State where
  /-- The first operand. -/
  a     : Nat
  /-- The second operand, consumed digit by digit. -/
  b     : Nat
  /-- The intermediate product. -/
  prod  : Nat
  /-- The intermediate carry. -/
  carry : Nat
  /-- The step counter. -/
  step  : Nat
  /-- Whether a computation is in progress. -/
  busy  : Bool


structure State_Security_Level where
  /-- The first operand. -/
  a_S     : TwoLevel
  /-- The second operand, consumed digit by digit. -/
  b_S     : TwoLevel
  /-- The intermediate product. -/
  prod_S  : TwoLevel
  /-- The intermediate carry. -/
  carry_S : TwoLevel
  /-- The step counter. -/
  step_S : TwoLevel
  /-- Whether a computation is in progress. -/
  busy_S  : TwoLevel


def init_state (v1 v2 : BitVec width) : ReachingStar.MultiplierImpl.State :=
      { a := v1.toNat
      , b := v2.toNat
      , prod := 0
      , carry := 0
      , step := 0
      , busy := true }


/-- The busy state right after `put 0 0`. It is no longer the initial state of `ImplModule`: see
`idle_state`. -/
def def_state : ReachingStar.MultiplierImpl.State :=
  init_state (width := ReachingStar.MultiplierParams.width) 0 0

/-- The idle state: every register is zero and no computation is in progress (`busy = false`).
`ImplModule` starts here, as do `SpecModule` (`{ result := 0, busy := false }`),
`Taint.idleI` and `ConstantModule`. -/
def idle_state : ReachingStar.MultiplierImpl.State :=
  { a := 0, b := 0, prod := 0, carry := 0, step := 0, busy := false }

/-- The operand width of the implementation. -/
def width    : Nat := ReachingStar.MultiplierParams.width

/-- The base of the implementation. -/
def base     : Nat := ReachingStar.MultiplierParams.base

/-- The modulus: the computation is done in `ℤ/(base^width)ℤ`. -/
def modulus  : Nat := base ^ width

/-- The weight of the most significant digit. -/
def topPlace : Nat := modulus / base

/-- The lowest digit of a number.

Arguments:
* `x`: the number. -/
def unit_place (x : Nat) : Nat := x % base

/-- The first operand multiplied by the lowest digit of `b`.

Arguments:
* `s`: the current state. -/
def selected (s : State) : Nat := s.a * unit_place s.b

/-- `selected` plus the carry of the previous step.

Arguments:
* `s`: the current state. -/
def stepSum (s : State) : Nat := selected s + s.carry

/-! ## Methods -/

/-- Implementation of `put`: stores the operands and starts the computation.

Arguments:
* `_`: the current state, ignored.
* `v1`: the first operand.
* `v2`: the second operand. -/
def meth_put (_ : State) (v1 v2 : BitVec width) : t_actionvalue_ unit_ State :=
  { avValue_  := Unit_
  , avAction_ := init_state v1 v2 }
/-- Guard of `put`: ready when not busy.
Arguments:
* `s`: the current state. -/
def meth_RDY_put (s : State) : t_bool :=
  if s.busy then BFalse Unit_ else BTrue Unit_

/-- Implementation of `getV`: returns the product and keeps the state.

Arguments:
* `s`: the current state. -/
def meth_getV (s : State) : t_actionvalue_ Nat State :=
  { avValue_ := s.prod
  , avAction_ := s }

/-- Guard of `getV`: ready when the computation is finished.

Arguments:
* `s`: the current state. -/
def meth_RDY_getV (s : State) : t_bool :=
  if s.busy ∧ s.step = width then BTrue Unit_ else BFalse Unit_

/-- Implementation of `getA`: clears `busy`.

Arguments:
* `s`: the current state. -/
def meth_getA (s : State) : t_actionvalue_ unit_ State :=
  { avValue_ := Unit_
  , avAction_ := { s with busy := false } }

/-- Guard of `getA`: ready when the computation is finished.

Arguments:
* `s`: the current state. -/
def meth_RDY_getA (s : State) : t_bool :=
  if s.busy ∧ s.step = width then BTrue Unit_ else BFalse Unit_

/-! ## Rules -/

/-- One step of the iterative multiplication, when `a ≠ 0`. It returns whether the rule fires and
the next state.

Arguments:
* `s`: the current state. -/
def rule_mulStep (s : State) : t_bool × State :=
  if s.busy ∧ s.a ≠ 0 ∧ s.step < width then
    (BTrue Unit_,
      { s with
        b := s.b / base
        prod := (stepSum s % base) * topPlace + s.prod / base
        carry := stepSum s / base
        step := s.step + 1 })
  else (BFalse Unit_, s)

/-- The shortcut when `a = 0`: it finishes the computation at once. It returns whether the rule
fires and the next state.

Arguments:
* `s`: the current state. -/
def rule_mulStepFast (s : State) : t_bool × State :=
  if s.busy ∧ s.a = 0 ∧ s.step < width then
    (BTrue Unit_, { s with prod := s.a, step := width })
  else (BFalse Unit_, s)

end ReachingStar.MultiplierImpl

namespace ReachingStar.Bluespec.Multiplier

/-- The operand width is positive.

Proof: By computation. -/
private theorem width_pos : 0 < ReachingStar.MultiplierImpl.width := by
  simp [ReachingStar.MultiplierImpl.width, ReachingStar.MultiplierParams.width]

/-- The method names of the multiplier. -/
@[grind cases]
inductive Method : Type where
/-- Starts a multiplication. -/
| put
/-- Acknowledges the result. -/
| getA
/-- Returns the result. -/
| getV

/-- The rule names of the implementation. -/
@[grind cases]
inductive Rule : Type where
/-- One step of the iteration. -/
| mulStep
/-- The shortcut when `a = 0`. -/
| mulStepFast

/-- The specification of the multiplier: its methods compute the product in one step, and it has no
rules. -/
def SpecModule : Bluespec.Module Empty Method where
  State := ReachingStar.MultiplierSpec.State
  methods
    | .put  => ofAVMethod2 ReachingStar.MultiplierSpec.meth_put
        ReachingStar.MultiplierSpec.meth_RDY_put
    | .getA => ofAVMethod0 ReachingStar.MultiplierSpec.meth_getA
        ReachingStar.MultiplierSpec.meth_RDY_getA
    | .getV => ofAVMethod0 ReachingStar.MultiplierSpec.meth_getV
        ReachingStar.MultiplierSpec.meth_RDY_getV
  rules := Empty.casesOn _
  init := fun s => s = { result := 0, busy := false }

/-- The implementation of the multiplier: `put` starts an iteration that the rules run. It starts
idle (`busy = false`), like `SpecModule`. -/
def ImplModule : Bluespec.Module Rule Method where
  State := ReachingStar.MultiplierImpl.State
  methods
    | .put  => ofAVMethod2 ReachingStar.MultiplierImpl.meth_put
        ReachingStar.MultiplierImpl.meth_RDY_put
    | .getA => ofAVMethod0 ReachingStar.MultiplierImpl.meth_getA
        ReachingStar.MultiplierImpl.meth_RDY_getA
    | .getV => ofAVMethod0 ReachingStar.MultiplierImpl.meth_getV
        ReachingStar.MultiplierImpl.meth_RDY_getV
  rules
    | .mulStep => ofRule ReachingStar.MultiplierImpl.rule_mulStep
    | .mulStepFast => ofRule ReachingStar.MultiplierImpl.rule_mulStepFast
  init := fun s => s = ReachingStar.MultiplierImpl.idle_state

noncomputable def multPolicy : TwoLevelPolicy Method :=
  ImplModule.twoLevelPolicy fun
    | .put  => some ([.high, .low], .low)  
    | .getA => some ([], .low)             
    | .getV => some ([], .low)



 /-- Inversion on methods: a method step is a `put` with two arguments, a `getA` or a `getV`.

Arguments:
* `i`, `i'`: the start and end states.
* `e`: the label.

Proof: By cases on the method name. -/
@[local grind →] theorem ImplModule.get_method_cases :
  ImplModule.getMethod i e i' →
  (∃ (v1 v2 : BitVec ReachingStar.MultiplierImpl.width) (v : unit_),
      e.1 = .put ∧ e.2 = Footprint.arg2 v1 v2 v) ∨
    (∃ (v : unit_), e.1 = .getA ∧ e.2 = Footprint.arg0 v) ∨
    (∃ (v : Nat), e.1 = .getV ∧ e.2 = Footprint.arg0 v) := by
  intro h
  obtain ⟨name, footprint⟩ := e
  cases name <;>
    (dsimp [ImplModule, Module.getMethod, ofAVMethod0, ofAVMethod2] at *; grind)

/-- Inversion on rules: a rule step fires `mulStep` or `mulStepFast`.

Arguments:
* `i`, `i'`: the start and end states.

Proof: By cases on the rule name. -/
@[local grind →] theorem ImplModule.get_rule_cases :
  ImplModule.getARule i i' →
  ImplModule.getRule .mulStep i i' ∨ ImplModule.getRule .mulStepFast i i' := by
  intro h
  obtain ⟨r, hr⟩ := h
  cases r
  · exact Or.inl hr
  · exact Or.inr hr

/-! ## Local confluence: two rule firings can always be rejoined -/

/-- Two `mulStep` steps from one state rejoin.

Arguments:
* `a`: the common start state.
* `b`, `c`: the two end states.

Proof: The rule is deterministic, so `b = c`. -/
@[local grind →] theorem commutes_mulStep_mulStep {a b c : ImplModule.State} :
  ImplModule.getRule .mulStep a c →
  ImplModule.getRule .mulStep a b →
  ∃ d, Relation.ReflTransGen ImplModule.getARule c d ∧
    Relation.ReflTransGen ImplModule.getARule b d := by
  intro hc hb
  have hcb : c = b := by
    dsimp [ImplModule, Module.getRule, ofRule,
      ReachingStar.MultiplierImpl.rule_mulStep] at hc hb
    split at hc
    · split at hb
      · injection hc with _ hc'
        injection hb with _ hb'
        rw [← hc', ← hb']
      · contradiction
    · simp at hc
  subst b
  exact ⟨c, Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩

/-- Two `mulStepFast` steps from one state rejoin.

Arguments:
* `a`: the common start state.
* `b`, `c`: the two end states.

Proof: The rule is deterministic, so `b = c`. -/
@[local grind →] theorem commutes_mulStepFast_mulStepFast {a b c : ImplModule.State} :
  ImplModule.getRule .mulStepFast a c →
  ImplModule.getRule .mulStepFast a b →
  ∃ d, Relation.ReflTransGen ImplModule.getARule c d ∧
    Relation.ReflTransGen ImplModule.getARule b d := by
  intro hc hb
  have hcb : c = b := by
    dsimp [ImplModule, Module.getRule, ofRule,
      ReachingStar.MultiplierImpl.rule_mulStepFast] at hc hb
    split at hc
    · split at hb
      · injection hc with _ hc'
        injection hb with _ hb'
        rw [← hc', ← hb']
      · contradiction
    · simp at hc
  subst b
  exact ⟨c, Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩

/-- `mulStep` and `mulStepFast` from one state rejoin.

Arguments:
* `a`: the common start state.
* `b`, `c`: the two end states.

Proof: Their guards need `a ≠ 0` and `a = 0`, so they are never both enabled. -/
@[local grind →] theorem commutes_mulStep_mulStepFast {a b c : ImplModule.State} :
  ImplModule.getRule .mulStep a c →
  ImplModule.getRule .mulStepFast a b →
  ∃ d, Relation.ReflTransGen ImplModule.getARule c d ∧
    Relation.ReflTransGen ImplModule.getARule b d := by
  intro hc hb
  dsimp [ImplModule, Module.getRule, ofRule,
    ReachingStar.MultiplierImpl.rule_mulStep,
    ReachingStar.MultiplierImpl.rule_mulStepFast] at hc hb
  split at hc
  · rename_i hn
    split at hb
    · rename_i hf
      exact (hn.2.1 hf.2.1).elim
    · simp_all
  · simp_all

/-- `mulStepFast` and `mulStep` from one state rejoin.

Arguments:
* `a`: the common start state.
* `b`, `c`: the two end states.

Proof: Their guards need `a = 0` and `a ≠ 0`, so they are never both enabled. -/
@[local grind →] theorem commutes_mulStepFast_mulStep {a b c : ImplModule.State} :
  ImplModule.getRule .mulStepFast a c →
  ImplModule.getRule .mulStep a b →
  ∃ d, Relation.ReflTransGen ImplModule.getARule c d ∧
    Relation.ReflTransGen ImplModule.getARule b d := by
  intro hc hb
  dsimp [ImplModule, Module.getRule, ofRule,
    ReachingStar.MultiplierImpl.rule_mulStepFast,
    ReachingStar.MultiplierImpl.rule_mulStep] at hc hb
  split at hc
  · rename_i hf
    split at hb
    · rename_i hn
      exact (hn.2.1 hf.2.1).elim
    · simp_all
  · simp_all

/-! ## Reconvergence: the order of a rule and a method does not matter -/

/-- `mulStep` and `put` from one state commute.

Arguments:
* `s`: the common start state.
* `s'`: the end state of the rule.
* `s''`: the end state of the method.
* `v1`, `v2`: the operands of `put`.
* `v`: its return value.

Proof: A rule needs `busy` and `put` needs not `busy`, so they are never both enabled. -/
@[local grind →] theorem reconverge_mulStep_put
    (s s' s'' : ImplModule.State)
    (v1 v2 : BitVec ReachingStar.MultiplierImpl.width) (v : unit_) :
  ImplModule.getRule .mulStep s s' →
  ImplModule.getMethod s ⟨.put, Footprint.arg2 v1 v2 v⟩ s'' →
  ∃ s''', ImplModule.getMethod s' ⟨.put, Footprint.arg2 v1 v2 v⟩ s''' ∧
    ImplModule.getRule .mulStep s'' s''' := by
  intro hr hm
  dsimp [ImplModule, Module.getRule, Module.getMethod, ofRule, ofAVMethod2,
    ReachingStar.MultiplierImpl.rule_mulStep,
    ReachingStar.MultiplierImpl.meth_put,
    ReachingStar.MultiplierImpl.meth_RDY_put] at hr hm
  split at hr
  · rename_i hcond
    obtain ⟨-, -, -, -, -, hready⟩ := hm
    simp [hcond.1] at hready
  · simp_all

/-- `mulStep` and `getA` from one state commute.

Arguments:
* `s`: the common start state.
* `s'`: the end state of the rule.
* `s''`: the end state of the method.
* `v`: the return value of the method.

Proof: A rule needs `step < width` and `getA` needs `step = width`, so they are never both
enabled. -/
@[local grind →] theorem reconverge_mulStep_getA
    (s s' s'' : ImplModule.State) (v : unit_) :
  ImplModule.getRule .mulStep s s' →
  ImplModule.getMethod s ⟨.getA, Footprint.arg0 v⟩ s'' →
  ∃ s''', ImplModule.getMethod s' ⟨.getA, Footprint.arg0 v⟩ s''' ∧
    ImplModule.getRule .mulStep s'' s''' := by
  intro hr hm
  dsimp [ImplModule, Module.getRule, Module.getMethod, ofRule, ofAVMethod0,
    ReachingStar.MultiplierImpl.rule_mulStep,
    ReachingStar.MultiplierImpl.meth_getA,
    ReachingStar.MultiplierImpl.meth_RDY_getA] at hr hm
  split at hr
  · rename_i hcond
    obtain ⟨-, -, -, hready⟩ := hm
    have hne : s.step ≠ ReachingStar.MultiplierImpl.width := by omega
    simp [hcond.1, hne] at hready
  · simp_all

/-- `mulStep` and `getV` from one state commute.

Arguments:
* `s`: the common start state.
* `s'`: the end state of the rule.
* `s''`: the end state of the method.
* `v`: the return value of the method.

Proof: A rule needs `step < width` and `getV` needs `step = width`, so they are never both
enabled. -/
@[local grind →] theorem reconverge_mulStep_getV
    (s s' s'' : ImplModule.State) (v : Nat) :
  ImplModule.getRule .mulStep s s' →
  ImplModule.getMethod s ⟨.getV, Footprint.arg0 v⟩ s'' →
  ∃ s''', ImplModule.getMethod s' ⟨.getV, Footprint.arg0 v⟩ s''' ∧
    ImplModule.getRule .mulStep s'' s''' := by
  intro hr hm
  dsimp [ImplModule, Module.getRule, Module.getMethod, ofRule, ofAVMethod0,
    ReachingStar.MultiplierImpl.rule_mulStep,
    ReachingStar.MultiplierImpl.meth_getV,
    ReachingStar.MultiplierImpl.meth_RDY_getV] at hr hm
  split at hr
  · rename_i hcond
    obtain ⟨-, -, -, hready⟩ := hm
    have hne : s.step ≠ ReachingStar.MultiplierImpl.width := by omega
    simp [hcond.1, hne] at hready
  · simp_all

/-- `mulStepFast` and `put` from one state commute.

Arguments:
* `s`: the common start state.
* `s'`: the end state of the rule.
* `s''`: the end state of the method.
* `v1`, `v2`: the operands of `put`.
* `v`: its return value.

Proof: A rule needs `busy` and `put` needs not `busy`, so they are never both enabled. -/
@[local grind →] theorem reconverge_mulStepFast_put
    (s s' s'' : ImplModule.State)
    (v1 v2 : BitVec ReachingStar.MultiplierImpl.width) (v : unit_) :
  ImplModule.getRule .mulStepFast s s' →
  ImplModule.getMethod s ⟨.put, Footprint.arg2 v1 v2 v⟩ s'' →
  ∃ s''', ImplModule.getMethod s' ⟨.put, Footprint.arg2 v1 v2 v⟩ s''' ∧
    ImplModule.getRule .mulStepFast s'' s''' := by
  intro hr hm
  dsimp [ImplModule, Module.getRule, Module.getMethod, ofRule, ofAVMethod2,
    ReachingStar.MultiplierImpl.rule_mulStepFast,
    ReachingStar.MultiplierImpl.meth_put,
    ReachingStar.MultiplierImpl.meth_RDY_put] at hr hm
  split at hr
  · rename_i hcond
    obtain ⟨-, -, -, -, -, hready⟩ := hm
    simp [hcond.1] at hready
  · simp_all

/-- `mulStepFast` and `getA` from one state commute.

Arguments:
* `s`: the common start state.
* `s'`: the end state of the rule.
* `s''`: the end state of the method.
* `v`: the return value of the method.

Proof: A rule needs `step < width` and `getA` needs `step = width`, so they are never both
enabled. -/
@[local grind →] theorem reconverge_mulStepFast_getA
    (s s' s'' : ImplModule.State) (v : unit_) :
  ImplModule.getRule .mulStepFast s s' →
  ImplModule.getMethod s ⟨.getA, Footprint.arg0 v⟩ s'' →
  ∃ s''', ImplModule.getMethod s' ⟨.getA, Footprint.arg0 v⟩ s''' ∧
    ImplModule.getRule .mulStepFast s'' s''' := by
  intro hr hm
  dsimp [ImplModule, Module.getRule, Module.getMethod, ofRule, ofAVMethod0,
    ReachingStar.MultiplierImpl.rule_mulStepFast,
    ReachingStar.MultiplierImpl.meth_getA,
    ReachingStar.MultiplierImpl.meth_RDY_getA] at hr hm
  split at hr
  · rename_i hcond
    obtain ⟨-, -, -, hready⟩ := hm
    have hne : s.step ≠ ReachingStar.MultiplierImpl.width := by omega
    simp [hcond.1, hne] at hready
  · simp_all

/-- `mulStepFast` and `getV` from one state commute.

Arguments:
* `s`: the common start state.
* `s'`: the end state of the rule.
* `s''`: the end state of the method.
* `v`: the return value of the method.

Proof: A rule needs `step < width` and `getV` needs `step = width`, so they are never both
enabled. -/
@[local grind →] theorem reconverge_mulStepFast_getV
    (s s' s'' : ImplModule.State) (v : Nat) :
  ImplModule.getRule .mulStepFast s s' →
  ImplModule.getMethod s ⟨.getV, Footprint.arg0 v⟩ s'' →
  ∃ s''', ImplModule.getMethod s' ⟨.getV, Footprint.arg0 v⟩ s''' ∧
    ImplModule.getRule .mulStepFast s'' s''' := by
  intro hr hm
  dsimp [ImplModule, Module.getRule, Module.getMethod, ofRule, ofAVMethod0,
    ReachingStar.MultiplierImpl.rule_mulStepFast,
    ReachingStar.MultiplierImpl.meth_getV,
    ReachingStar.MultiplierImpl.meth_RDY_getV] at hr hm
  split at hr
  · rename_i hcond
    obtain ⟨-, -, -, hready⟩ := hm
    have hne : s.step ≠ ReachingStar.MultiplierImpl.width := by omega
    simp [hcond.1, hne] at hready
  · simp_all

/-- The refinement relation: an implementation state corresponds to a specification state when, once
busy, it has finished its computation and `prod` is the result.

Arguments:
* first argument: the implementation state.
* second argument: the specification state. -/
inductive flush : ImplModule.State → SpecModule.State → Prop where
/-- Relates a finished implementation state to the specification state with `result := prod` and the
same `busy`.

Arguments:
* `a`, `b`, `prod`, `carry`, `step`, `busy`: the fields of the implementation state. -/
| intro {a b prod carry step busy} :
    (busy = true → step = ReachingStar.MultiplierImpl.width) →
    flush
      { a := a, b := b, prod := prod, carry := carry, step := step, busy := busy }
      { result := prod, busy := busy }

/-! ## Indistinguishability -/

/-- From related states, a `put` of the implementation is a `put` of the specification.

Arguments:
* `i`, `i'`: the implementation states.
* `s`: the specification state.
* `v1`, `v2`: the operands.
* `v`: the return value.

Proof: The two guards agree on `busy`. -/
@[local grind →] theorem flush_indistinguishable_put
    (i i' : ImplModule.State) (s : SpecModule.State)
    (v1 v2 : BitVec ReachingStar.MultiplierImpl.width) (v : unit_) :
  flush i s →
  ImplModule.getMethod i ⟨.put, Footprint.arg2 v1 v2 v⟩ i' →
  ∃ s', SpecModule.getMethod s ⟨.put, Footprint.arg2 v1 v2 v⟩ s' := by
  intro hf hm
  cases hf
  dsimp [SpecModule, ImplModule, Module.getMethod, ofAVMethod2,
    ReachingStar.MultiplierSpec.meth_put,
    ReachingStar.MultiplierSpec.meth_RDY_put,
    ReachingStar.MultiplierImpl.meth_put,
    ReachingStar.MultiplierImpl.meth_RDY_put] at hm ⊢
  cases v
  first
    | (obtain ⟨-, -, -, -, -, hrdy⟩ := hm
       exact ⟨_, v1, v2, Unit_, rfl, rfl, hrdy⟩)
    | grind

/-- From related states, a `getA` of the implementation is a `getA` of the specification.

Arguments:
* `i`, `i'`: the implementation states.
* `s`: the specification state.
* `v`: the return value.

Proof: The guards agree, because a busy flushed state is finished. -/
@[local grind →] theorem flush_indistinguishable_getA
    (i i' : ImplModule.State) (s : SpecModule.State) (v : unit_) :
  flush i s →
  ImplModule.getMethod i ⟨.getA, Footprint.arg0 v⟩ i' →
  ∃ s', SpecModule.getMethod s ⟨.getA, Footprint.arg0 v⟩ s' := by
  intro hf hm
  cases hf
  dsimp [SpecModule, ImplModule, Module.getMethod, ofAVMethod0,
    ReachingStar.MultiplierSpec.meth_getA,
    ReachingStar.MultiplierSpec.meth_RDY_getA,
    ReachingStar.MultiplierImpl.meth_getA,
    ReachingStar.MultiplierImpl.meth_RDY_getA] at hm ⊢
  cases v
  grind

/-- From related states, a `getV` of the implementation is a `getV` of the specification.

Arguments:
* `i`, `i'`: the implementation states.
* `s`: the specification state.
* `v`: the return value.

Proof: The guards agree and `prod` is the result. -/
@[local grind →] theorem flush_indistinguishable_getV
    (i i' : ImplModule.State) (s : SpecModule.State) (v : Nat) :
  flush i s →
  ImplModule.getMethod i ⟨.getV, Footprint.arg0 v⟩ i' →
  ∃ s', SpecModule.getMethod s ⟨.getV, Footprint.arg0 v⟩ s' := by
  intro hf hm
  cases hf
  dsimp [SpecModule, ImplModule, Module.getMethod, ofAVMethod0,
    ReachingStar.MultiplierSpec.meth_getV,
    ReachingStar.MultiplierSpec.meth_RDY_getV,
    ReachingStar.MultiplierImpl.meth_getV,
    ReachingStar.MultiplierImpl.meth_RDY_getV] at hm ⊢
  grind

/-- The loop invariant of the iteration: `prod` holds the low part `lo` already computed, and `lo`
with what is left gives the result.

Arguments:
* `result`: the expected final product.
* `s`: the current implementation state. -/
private def mulInv (result : Nat) (s : ImplModule.State) : Prop :=
  ∃ lo,
    s.busy = true ∧
    s.step ≤ ReachingStar.MultiplierImpl.width ∧
    s.prod = lo * ReachingStar.MultiplierImpl.base ^
      (ReachingStar.MultiplierImpl.width - s.step) ∧
    lo < ReachingStar.MultiplierImpl.base ^ s.step ∧
    result =
      (lo + ReachingStar.MultiplierImpl.base ^ s.step *
        (s.carry + s.a * s.b)) % ReachingStar.MultiplierImpl.modulus ∧
    (s.a = 0 → lo = 0 ∧ s.carry = 0)

/-- `topPlace` is the weight `base ^ (width - 1)` of the most significant digit.

Proof: By computation. -/
private theorem topPlace_eq_pow :
    ReachingStar.MultiplierImpl.topPlace =
      ReachingStar.MultiplierImpl.base ^
        (ReachingStar.MultiplierImpl.width - 1) := by
  rfl

/-- One `mulStep` preserves the value `lo + base^k * (carry + a * b)` still to be accumulated.

Arguments:
* `a`, `b`, `carry`: the fields of the state.
* `lo`: the low part already computed.
* `k`: the current step.

Proof: Split `a * b` and the carry into their digit and quotient, then rearrange. -/
private theorem radix_value_step (a b carry lo k : Nat) :
    lo + (a * (b % ReachingStar.MultiplierImpl.base) + carry) %
          ReachingStar.MultiplierImpl.base *
          ReachingStar.MultiplierImpl.base ^ k +
        ReachingStar.MultiplierImpl.base ^ (k + 1) *
          ((a * (b % ReachingStar.MultiplierImpl.base) + carry) /
              ReachingStar.MultiplierImpl.base +
            a * (b / ReachingStar.MultiplierImpl.base)) =
      lo + ReachingStar.MultiplierImpl.base ^ k * (carry + a * b) := by
  calc
    _ = lo + ReachingStar.MultiplierImpl.base ^ k *
        ((a * (b % ReachingStar.MultiplierImpl.base) + carry) %
            ReachingStar.MultiplierImpl.base +
          ReachingStar.MultiplierImpl.base *
            ((a * (b % ReachingStar.MultiplierImpl.base) + carry) /
              ReachingStar.MultiplierImpl.base) +
          ReachingStar.MultiplierImpl.base * a *
            (b / ReachingStar.MultiplierImpl.base)) := by
          rw [pow_succ]
          ring
    _ = lo + ReachingStar.MultiplierImpl.base ^ k *
        (a * (b % ReachingStar.MultiplierImpl.base) + carry +
          ReachingStar.MultiplierImpl.base * a *
            (b / ReachingStar.MultiplierImpl.base)) := by
          rw [Nat.mod_add_div]
    _ = lo + ReachingStar.MultiplierImpl.base ^ k *
        (carry + a *
          (b % ReachingStar.MultiplierImpl.base +
            ReachingStar.MultiplierImpl.base *
              (b / ReachingStar.MultiplierImpl.base))) := by
          ring
    _ = lo + ReachingStar.MultiplierImpl.base ^ k * (carry + a * b) := by
          rw [Nat.mod_add_div]

/-- Shifting `prod` right and adding the new top digit keeps `prod = lo * base^(width - k)`.

Arguments:
* `lo`: the low part.
* `digit`: the new digit.
* `k`: the current step.
* `hk`: `k < width`.

Proof: Rewrite the powers of `base`, cancel the division by `base`, and rearrange. -/
private theorem radix_prod_step (lo digit k : Nat)
    (hk : k < ReachingStar.MultiplierImpl.width) :
    digit * ReachingStar.MultiplierImpl.topPlace +
        (lo * ReachingStar.MultiplierImpl.base ^
          (ReachingStar.MultiplierImpl.width - k)) /
          ReachingStar.MultiplierImpl.base =
      (lo + digit * ReachingStar.MultiplierImpl.base ^ k) *
        ReachingStar.MultiplierImpl.base ^
          (ReachingStar.MultiplierImpl.width - (k + 1)) := by
  have h₁ : ReachingStar.MultiplierImpl.width - k =
      (ReachingStar.MultiplierImpl.width - (k + 1)) + 1 := by omega
  have h₂ : ReachingStar.MultiplierImpl.width - 1 =
      k + (ReachingStar.MultiplierImpl.width - (k + 1)) := by omega
  rw [topPlace_eq_pow, h₁, h₂, pow_add, pow_succ]
  rw [show lo *
      (ReachingStar.MultiplierImpl.base ^
          (ReachingStar.MultiplierImpl.width - (k + 1)) *
        ReachingStar.MultiplierImpl.base) =
      (lo * ReachingStar.MultiplierImpl.base ^
          (ReachingStar.MultiplierImpl.width - (k + 1))) *
        ReachingStar.MultiplierImpl.base by
        simp [mul_assoc]]
  have hcancel :
      (lo * ReachingStar.MultiplierImpl.base ^
          (ReachingStar.MultiplierImpl.width - (k + 1))) *
          ReachingStar.MultiplierImpl.base /
          ReachingStar.MultiplierImpl.base =
        lo * ReachingStar.MultiplierImpl.base ^
          (ReachingStar.MultiplierImpl.width - (k + 1)) := by
    simp [ReachingStar.MultiplierImpl.base,
      ReachingStar.MultiplierParams.base]
  rw [hcancel]
  ring

/-- Adding a digit at position `k` keeps the low part below `base^(k + 1)`.

Arguments:
* `lo`: the low part.
* `digit`: the new digit.
* `k`: the position.
* `hlo`: `lo < base^k`.
* `hdigit`: `digit < base`.

Proof: By cases on the digit. -/
private theorem radix_lo_bound (lo digit k : Nat)
    (hlo : lo < ReachingStar.MultiplierImpl.base ^ k)
    (hdigit : digit < ReachingStar.MultiplierImpl.base) :
    lo + digit * ReachingStar.MultiplierImpl.base ^ k <
      ReachingStar.MultiplierImpl.base ^ (k + 1) := by
  simp only [ReachingStar.MultiplierImpl.base,
    ReachingStar.MultiplierParams.base] at hlo hdigit ⊢
  interval_cases digit <;> simp_all [pow_succ] <;> omega

/-- The loop invariant holds right after `put(v1, v2)`, for the result `v1 * v2 mod base^width`.

Arguments:
* `v1`, `v2`: the operands, as numbers.

Proof: Take `lo = 0`. -/
private theorem mulInv_initial (v1 v2 : Nat) :
    mulInv ((v1 * v2) % ReachingStar.MultiplierImpl.modulus)
      { a := v1, b := v2, prod := 0, carry := 0, step := 0, busy := true } := by
  refine ⟨0, rfl, by simp, ?_, by simp [ReachingStar.MultiplierImpl.base], ?_, ?_⟩
  · simp
  · simp [ReachingStar.MultiplierImpl.base]
  · intro h
    exact ⟨rfl, rfl⟩

/-- When the loop is done, the invariant gives `prod = result`.

Arguments:
* `hi`: the invariant.
* `hdone`: `step = width`.

Proof: At `step = width` the invariant reduces to `prod = lo = result`. -/
private theorem mulInv_done {result : Nat} {s : ImplModule.State}
    (hi : mulInv result s)
    (hdone : s.step = ReachingStar.MultiplierImpl.width) :
    s.prod = result := by
  obtain ⟨lo, -, -, hprod, hlo, hresult, -⟩ := hi
  rw [hdone] at hprod hlo hresult
  simp only [Nat.sub_self, pow_zero, mul_one] at hprod
  rw [hprod]
  have hresult' : result = lo := by
    simpa [ReachingStar.MultiplierImpl.modulus,
      Nat.mod_eq_of_lt hlo, Nat.add_mul_mod_self_left] using hresult
  exact hresult'.symm

/-- While the loop is not done, some rule fires and preserves the invariant.

Arguments:
* `hi`: the invariant.
* `hlt`: `step < width`.

Proof: If `a = 0` then `mulStepFast` fires and everything stays `0`; otherwise `mulStep` fires,
and the `radix_*` lemmas give the invariant for the next state. -/
private theorem mulInv_step {result : Nat} {s : ImplModule.State}
    (hi : mulInv result s)
    (hlt : s.step < ReachingStar.MultiplierImpl.width) :
    ∃ s', ImplModule.getARule s s' ∧ mulInv result s' := by
  obtain ⟨lo, hbusy, hle, hprod, hlo, hresult, hzero⟩ := hi
  by_cases ha : s.a = 0

  · let s' : ImplModule.State :=
      (ReachingStar.MultiplierImpl.rule_mulStepFast s).2

    have hs_a : s'.a = s.a := by
      simp [s', ReachingStar.MultiplierImpl.rule_mulStepFast,
        hbusy, ha, hlt]
    have hs_prod : s'.prod = s.a := by
      simp [s', ReachingStar.MultiplierImpl.rule_mulStepFast,
        hbusy, ha, hlt]
    have hs_carry : s'.carry = s.carry := by
      simp [s', ReachingStar.MultiplierImpl.rule_mulStepFast,
        hbusy, ha, hlt]
    have hs_step : s'.step = ReachingStar.MultiplierImpl.width := by
      simp [s', ReachingStar.MultiplierImpl.rule_mulStepFast,
        hbusy, ha, hlt]
    have hs_busy : s'.busy = s.busy := by
      simp [s', ReachingStar.MultiplierImpl.rule_mulStepFast,
        hbusy, ha, hlt]

    refine ⟨s', ?_, ?_⟩

    · refine ⟨.mulStepFast, ?_⟩
      dsimp [ImplModule, Module.getRule, ofRule, s']
      simp [ReachingStar.MultiplierImpl.rule_mulStepFast,
        hbusy, ha, hlt]

    · obtain ⟨hlo0, hcarry0⟩ := hzero ha
      have hresult0 : result = 0 := by
        simpa [ha, hlo0, hcarry0] using hresult

      refine ⟨0, ?_, ?_, ?_, ?_, ?_, ?_⟩

      · rw [hs_busy]
        exact hbusy
      · rw [hs_step]
      · rw [hs_prod, hs_step, ha]
        simp
      · rw [hs_step]
        norm_num [ReachingStar.MultiplierImpl.base,
          ReachingStar.MultiplierImpl.width,
          ReachingStar.MultiplierParams.base,
          ReachingStar.MultiplierParams.width]
      · rw [hresult0, hs_step, hs_carry, hs_a, ha]
        simp [hcarry0]
      · intro _
        constructor
        · rfl
        · rw [hs_carry]
          exact hcarry0

  · let digit := ReachingStar.MultiplierImpl.stepSum s %
      ReachingStar.MultiplierImpl.base
    let lo' := lo + digit * ReachingStar.MultiplierImpl.base ^ s.step
    let s' : ImplModule.State :=
      (ReachingStar.MultiplierImpl.rule_mulStep s).2

    have hs_a : s'.a = s.a := by
      simp [s', ReachingStar.MultiplierImpl.rule_mulStep,
        hbusy, ha, hlt]
    have hs_b : s'.b = s.b / ReachingStar.MultiplierImpl.base := by
      simp [s', ReachingStar.MultiplierImpl.rule_mulStep,
        hbusy, ha, hlt]
    have hs_prod :
        s'.prod =
          (ReachingStar.MultiplierImpl.stepSum s %
              ReachingStar.MultiplierImpl.base) *
              ReachingStar.MultiplierImpl.topPlace +
            s.prod / ReachingStar.MultiplierImpl.base := by
      simp [s', ReachingStar.MultiplierImpl.rule_mulStep,
        hbusy, ha, hlt]
    have hs_carry :
        s'.carry = ReachingStar.MultiplierImpl.stepSum s /
          ReachingStar.MultiplierImpl.base := by
      simp [s', ReachingStar.MultiplierImpl.rule_mulStep,
        hbusy, ha, hlt]
    have hs_step : s'.step = s.step + 1 := by
      simp [s', ReachingStar.MultiplierImpl.rule_mulStep,
        hbusy, ha, hlt]
    have hs_busy : s'.busy = s.busy := by
      simp [s', ReachingStar.MultiplierImpl.rule_mulStep,
        hbusy, ha, hlt]

    refine ⟨s', ?_, ?_⟩

    · refine ⟨.mulStep, ?_⟩
      dsimp [ImplModule, Module.getRule, ofRule, s']
      simp [ReachingStar.MultiplierImpl.rule_mulStep,
        hbusy, ha, hlt]

    · refine ⟨lo', ?_, ?_, ?_, ?_, ?_, ?_⟩

      · rw [hs_busy]
        exact hbusy
      · rw [hs_step]
        omega
      · rw [hs_prod, hs_step]
        dsimp [lo', digit]
        rw [hprod]
        exact radix_prod_step lo
          (ReachingStar.MultiplierImpl.stepSum s %
            ReachingStar.MultiplierImpl.base)
          s.step hlt
      · rw [hs_step]
        dsimp [lo', digit]
        exact radix_lo_bound lo
          (ReachingStar.MultiplierImpl.stepSum s %
            ReachingStar.MultiplierImpl.base)
          s.step hlo
          (Nat.mod_lt _ (by
            norm_num [ReachingStar.MultiplierImpl.base,
              ReachingStar.MultiplierParams.base]))
      · rw [hs_a, hs_b, hs_carry, hs_step]
        dsimp [lo', digit]
        rw [hresult]
        apply congrArg
          (fun x => x % ReachingStar.MultiplierImpl.modulus)
        simpa [ReachingStar.MultiplierImpl.stepSum,
          ReachingStar.MultiplierImpl.selected,
          ReachingStar.MultiplierImpl.topPlace] using
          (radix_value_step s.a s.b s.carry lo s.step).symm
      · intro ha'
        rw [hs_a] at ha'
        exact (ha ha').elim

/-- Every rule strictly decreases `width - step`.

Arguments:
* `hr`: the rule step.

Proof: By cases on the rule, using its guard `step < width`. -/
private theorem rule_measure_decreases {s s' : ImplModule.State}
    (hr : ImplModule.getARule s s') :
    ReachingStar.MultiplierImpl.width - s'.step <
      ReachingStar.MultiplierImpl.width - s.step := by
  rcases ImplModule.get_rule_cases hr with hr | hr
  · dsimp [ImplModule, Module.getRule, ofRule,
      ReachingStar.MultiplierImpl.rule_mulStep] at hr
    split at hr
    · rename_i hcond
      obtain ⟨-, -, hlt⟩ := hcond
      injection hr with _ hstate
      subst s'
      dsimp
      omega
    · simp_all
  · dsimp [ImplModule, Module.getRule, ofRule,
      ReachingStar.MultiplierImpl.rule_mulStepFast] at hr
    split at hr
    · rename_i hcond
      obtain ⟨-, -, hlt⟩ := hcond
      injection hr with _ hstate
      subst s'
      dsimp
      omega
    · simp_all

/-- From a state with the invariant, rules reach a finished state that still has it.

Arguments:
* `hi`: the invariant.

Proof: By strong induction on `width - step`, firing `mulInv_step` until `step = width`. -/
private theorem mulInv_reaches_done {result : Nat} {s : ImplModule.State}
    (hi : mulInv result s) :
    ∃ t, Relation.ReflTransGen ImplModule.getARule s t ∧
      t.step = ReachingStar.MultiplierImpl.width ∧ mulInv result t := by
  let P : Nat → Prop := fun n =>
    ∀ u : ImplModule.State,
      ReachingStar.MultiplierImpl.width - u.step = n →
      mulInv result u →
      ∃ t, Relation.ReflTransGen ImplModule.getARule u t ∧
        t.step = ReachingStar.MultiplierImpl.width ∧ mulInv result t
  have hP : ∀ n, P n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        dsimp [P]
        intro u hmeasure hiu
        have hiu_copy := hiu
        obtain ⟨-, -, hle, -, -, -, -⟩ := hiu_copy
        by_cases hdone : u.step = ReachingStar.MultiplierImpl.width
        · exact ⟨u, Relation.ReflTransGen.refl, hdone, hiu⟩
        · have hlt : u.step < ReachingStar.MultiplierImpl.width := by omega
          obtain ⟨u₁, hu₁, hi₁⟩ := mulInv_step hiu hlt
          have hdec : ReachingStar.MultiplierImpl.width - u₁.step < n := by
            rw [← hmeasure]
            exact rule_measure_decreases hu₁
          obtain ⟨t, hstar, ht, hit⟩ :=
            ih (ReachingStar.MultiplierImpl.width - u₁.step) hdec u₁ rfl hi₁
          exact ⟨t, Relation.ReflTransGen.head hu₁ hstar, ht, hit⟩
  exact hP (ReachingStar.MultiplierImpl.width - s.step) s rfl hi

/-! ## Reaching a flushed state again -/

/-- After a matched `put`, the implementation reaches a flushed state related to the new
specification state.

Arguments:
* `i`, `i'`: the implementation states.
* `s`, `s'`: the specification states.
* `v1`, `v2`: the operands.
* `v`: the return value.

Proof: Run the rules from the state after `put` with `mulInv_initial` and `mulInv_reaches_done`;
`mulInv_done` shows that `prod` is the product. -/
@[local grind →] theorem reach_flush_again_put
    (i i' : ImplModule.State) (s s' : SpecModule.State)
    (v1 v2 : BitVec ReachingStar.MultiplierImpl.width) (v : unit_) :
  flush i s →
  ImplModule.getMethod i ⟨.put, Footprint.arg2 v1 v2 v⟩ i' →
  SpecModule.getMethod s ⟨.put, Footprint.arg2 v1 v2 v⟩ s' →
  ∃ i'', Relation.ReflTransGen ImplModule.getARule i' i'' ∧ flush i'' s' := by
  intro hf hm hs
  dsimp [SpecModule, ImplModule, Module.getMethod, ofAVMethod2,
    ReachingStar.MultiplierSpec.meth_put,
    ReachingStar.MultiplierSpec.meth_RDY_put,
    ReachingStar.MultiplierImpl.meth_put,
    ReachingStar.MultiplierImpl.meth_RDY_put] at hm hs
  have key : ∀ x y : Nat, ∃ t,
      Relation.ReflTransGen ImplModule.getARule
        ({ a := x, b := y, prod := 0, carry := 0, step := 0, busy := true } :
          ReachingStar.MultiplierImpl.State) t ∧
      flush t
        ({ result := (x * y) % ReachingStar.MultiplierSpec.modulus, busy := true } :
          ReachingStar.MultiplierSpec.State) := by
    intro x y
    obtain ⟨t, hstar, hstep, hinv⟩ := mulInv_reaches_done (mulInv_initial x y)
    have hprod := mulInv_done hinv hstep
    refine ⟨t, hstar, ?_⟩
    have hbusy : t.busy = true := by
      obtain ⟨-, hb, -⟩ := hinv
      exact hb
    rw [show ReachingStar.MultiplierSpec.modulus =
      ReachingStar.MultiplierImpl.modulus by rfl]
    rw [← hprod, ← hbusy]
    exact flush.intro (by intro; exact hstep)
  obtain ⟨iw1, iw2, iv, hm_action, hm_fp, -⟩ := hm
  cases iv
  cases v
  cases hm_fp
  obtain ⟨sw1, sw2, sv, hs_action, hs_fp, -⟩ := hs
  cases sv
  cases hs_fp
  injection hm_action with _ hm_state
  injection hs_action with _ hs_state
  rw [← hm_state, ← hs_state]
  exact key _ _

/-- After a matched `getA`, the implementation is flushed again, related to the new specification
state.

Arguments:
* `i`, `i'`: the implementation states.
* `s`, `s'`: the specification states.
* `v`: the return value.

Proof: `getA` clears `busy` on both sides, so no rule is needed. -/
@[local grind →] theorem reach_flush_again_getA
    (i i' : ImplModule.State) (s s' : SpecModule.State) (v : unit_) :
  flush i s →
  ImplModule.getMethod i ⟨.getA, Footprint.arg0 v⟩ i' →
  SpecModule.getMethod s ⟨.getA, Footprint.arg0 v⟩ s' →
  ∃ i'', Relation.ReflTransGen ImplModule.getARule i' i'' ∧ flush i'' s' := by
  intro hf hm hs
  cases hf with
  | intro hcond =>
      dsimp [SpecModule, ImplModule, Module.getMethod, ofAVMethod0,
        ReachingStar.MultiplierSpec.meth_getA,
        ReachingStar.MultiplierSpec.meth_RDY_getA,
        ReachingStar.MultiplierImpl.meth_getA,
        ReachingStar.MultiplierImpl.meth_RDY_getA] at hm hs
      obtain ⟨iv, hm_action, hm_fp, -⟩ := hm
      obtain ⟨sv, hs_action, hs_fp, -⟩ := hs
      cases iv
      cases sv
      cases v
      cases hm_fp
      cases hs_fp
      injection hm_action with _ hm_state
      injection hs_action with _ hs_state
      refine ⟨i', Relation.ReflTransGen.refl, ?_⟩
      rw [← hm_state, ← hs_state]
      exact flush.intro (by simp)

/-- After a matched `getV`, the implementation is flushed again, related to the new specification
state.

Arguments:
* `i`, `i'`: the implementation states.
* `s`, `s'`: the specification states.
* `v`: the return value.

Proof: `getV` changes neither state. -/
@[local grind →] theorem reach_flush_again_getV
    (i i' : ImplModule.State) (s s' : SpecModule.State) (v : Nat) :
  flush i s →
  ImplModule.getMethod i ⟨.getV, Footprint.arg0 v⟩ i' →
  SpecModule.getMethod s ⟨.getV, Footprint.arg0 v⟩ s' →
  ∃ i'', Relation.ReflTransGen ImplModule.getARule i' i'' ∧ flush i'' s' := by
  intro hf hm hs
  cases hf with
  | intro hcond =>
      dsimp [SpecModule, ImplModule, Module.getMethod, ofAVMethod0,
        ReachingStar.MultiplierSpec.meth_getV,
        ReachingStar.MultiplierSpec.meth_RDY_getV,
        ReachingStar.MultiplierImpl.meth_getV,
        ReachingStar.MultiplierImpl.meth_RDY_getV] at hm hs
      obtain ⟨wm, hm_action, hm_fp, -⟩ := hm
      obtain ⟨ws, hs_action, hs_fp, -⟩ := hs
      cases hm_fp
      cases hs_fp
      injection hm_action with _ hm_state
      injection hs_action with _ hs_state
      refine ⟨i', Relation.ReflTransGen.refl, ?_⟩
      rw [← hm_state, ← hs_state]
      exact flush.intro hcond

/-- From a flushed state `mulStep` cannot fire, so `flush` is preserved.

Arguments:
* `i`, `i'`: the implementation states.
* `s`: the specification state.

Proof: A busy flushed state has `step = width`, against the guard. -/
@[local grind →] theorem flush_reaches_flush_mulStep
    (i i' : ImplModule.State) (s : SpecModule.State) :
  flush i s → ImplModule.getRule .mulStep i i' → flush i' s := by
  intro hf hr
  cases hf with
  | intro hdone =>
      dsimp [ImplModule, Module.getRule, ofRule,
        ReachingStar.MultiplierImpl.rule_mulStep] at hr
      split at hr
      · rename_i hcond
        have := hdone hcond.1
        omega
      · simp_all

/-- From a flushed state `mulStepFast` cannot fire, so `flush` is preserved.

Arguments:
* `i`, `i'`: the implementation states.
* `s`: the specification state.

Proof: A busy flushed state has `step = width`, against the guard. -/
@[local grind →] theorem flush_reaches_flush_mulStepFast
    (i i' : ImplModule.State) (s : SpecModule.State) :
  flush i s → ImplModule.getRule .mulStepFast i i' → flush i' s := by
  intro hf hr
  cases hf with
  | intro hdone =>
      dsimp [ImplModule, Module.getRule, ofRule,
        ReachingStar.MultiplierImpl.rule_mulStepFast] at hr
      split at hr
      · rename_i hcond
        have := hdone hcond.1
        omega
      · simp_all

/-- The rules of the implementation always terminate.

Proof: By strong induction on `width - step`, which every rule decreases. -/
theorem rules_strongly_normalising : strongly_normalising ImplModule.getARule := by
  intro s
  let P : Nat → Prop := fun n =>
    ∀ u : ImplModule.State,
      ReachingStar.MultiplierImpl.width - u.step = n →
      strongly_normalising' ImplModule.getARule u
  have hP : ∀ n, P n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        dsimp [P]
        intro u hmeasure
        apply strongly_normalising'.step
        intro u' hr
        have hdec : ReachingStar.MultiplierImpl.width - u'.step < n := by
          rw [← hmeasure]
          exact rule_measure_decreases hr
        exact ih (ReachingStar.MultiplierImpl.width - u'.step) hdec u' rfl
  exact hP (ReachingStar.MultiplierImpl.width - s.step) s rfl

attribute [local grind →] commutes_weakly' Module.getARule relation_method relation_flush_method'
attribute [grind cases] Event

/-- The multiplier as a structured refinement of `SpecModule` by `ImplModule`. -/
def multiplier_refinement : StructuredRefinement where
  Method := Method
  Rule := Rule
  spec := SpecModule
  impl := ImplModule
  flushed := flush
  rules_strongly_normalising := rules_strongly_normalising

/-! ## Initial states

`StructuredRefinement` has no obligation about initial states: Star checks them separately, with
`initial_refinement`, which asks every initial implementation state to be related by
`φ_ind flushed impl.getARule` to some initial specification state. With both modules idle, the two
initial states are directly flushed: no rule step is needed. -/

/-- The initial states of `ImplModule` and `SpecModule` are related by `φ_ind flush`. This is the
statement of Star's `initial_refinement` for `multiplier_refinement`.

Proof: The idle implementation state is flushed with `{ result := 0, busy := false }`: it is not
busy, so `flush.intro` has nothing to check. -/
theorem multiplier_initial_refinement :
    ∀ i, ImplModule.init i →
      ∃ s, SpecModule.init s ∧ φ_ind flush ImplModule.getARule i s := by
  intro i h
  have hi : i = ReachingStar.MultiplierImpl.idle_state := h
  subst hi
  exact ⟨{ result := 0, busy := false }, rfl,
    φ_ind.base _ _ (flush.intro (by intro hb; cases hb))⟩

/- With the public `lean-star` API (`initial_refinement sr implInit specInit` and
`trace_inclusion_of_initial_refinement` in `Star/Evaluation/Allocator/Basic.lean`), trace inclusion
follows in one line. Uncomment it if your version of Star has the same signatures:

theorem multiplier_trace_inclusion :
    trace_inclusion multiplier_refinement ImplModule.init SpecModule.init :=
  trace_inclusion_of_initial_refinement multiplier_refinement multiplier_initial_refinement
-/

/-! ## Equivalence from the idle initial state

Both modules start idle (`busy = false`). The proof is a weak bisimulation built from two
simulations, one per direction, in the style of `weakBisimu`. -/

/-- The rules are deterministic: two rule steps from one state end in the same state.

Arguments:
* `h₁`, `h₂`: the two rule steps from `s`.

Proof: The same rule is deterministic; `mulStep` and `mulStepFast` are never both enabled, because
their guards need `a ≠ 0` and `a = 0`. -/
private theorem getARule_deterministic {s s₁ s₂ : ImplModule.State}
    (h₁ : ImplModule.getARule s s₁) (h₂ : ImplModule.getARule s s₂) : s₁ = s₂ := by
  rcases ImplModule.get_rule_cases h₁ with hr₁ | hr₁ <;>
    rcases ImplModule.get_rule_cases h₂ with hr₂ | hr₂
  · -- mulStep, mulStep
    dsimp [ImplModule, Module.getRule, ofRule,
      ReachingStar.MultiplierImpl.rule_mulStep] at hr₁ hr₂
    split at hr₁
    · split at hr₂
      · injection hr₁ with _ hs₁
        injection hr₂ with _ hs₂
        rw [← hs₁, ← hs₂]
      · contradiction
    · simp at hr₁
  · -- mulStep, mulStepFast
    dsimp [ImplModule, Module.getRule, ofRule,
      ReachingStar.MultiplierImpl.rule_mulStep,
      ReachingStar.MultiplierImpl.rule_mulStepFast] at hr₁ hr₂
    split at hr₁
    · rename_i hn
      split at hr₂
      · rename_i hf
        exact (hn.2.1 hf.2.1).elim
      · simp at hr₂
    · simp at hr₁
  · -- mulStepFast, mulStep
    dsimp [ImplModule, Module.getRule, ofRule,
      ReachingStar.MultiplierImpl.rule_mulStepFast,
      ReachingStar.MultiplierImpl.rule_mulStep] at hr₁ hr₂
    split at hr₁
    · rename_i hf
      split at hr₂
      · rename_i hn
        exact (hn.2.1 hf.2.1).elim
      · simp at hr₂
    · simp at hr₁
  · -- mulStepFast, mulStepFast
    dsimp [ImplModule, Module.getRule, ofRule,
      ReachingStar.MultiplierImpl.rule_mulStepFast] at hr₁ hr₂
    split at hr₁
    · split at hr₂
      · injection hr₁ with _ hs₁
        injection hr₂ with _ hs₂
        rw [← hs₁, ← hs₂]
      · contradiction
    · simp at hr₁

/-- A rule only fires in a busy state.

Arguments:
* `hr`: the rule step.

Proof: Both guards start with `busy`. -/
private theorem rule_needs_busy {i i' : ImplModule.State}
    (hr : ImplModule.getARule i i') : i.busy = true := by
  rcases ImplModule.get_rule_cases hr with hr | hr
  · dsimp [ImplModule, Module.getRule, ofRule,
      ReachingStar.MultiplierImpl.rule_mulStep] at hr
    split at hr
    · rename_i hcond
      exact hcond.1
    · simp_all
  · dsimp [ImplModule, Module.getRule, ofRule,
      ReachingStar.MultiplierImpl.rule_mulStepFast] at hr
    split at hr
    · rename_i hcond
      exact hcond.1
    · simp_all

/-- Every rule step preserves the loop invariant.

Arguments:
* `hi`: the invariant before the step.
* `hr`: the rule step.

Proof: The step needs `step < width`, so `mulInv_step` gives a rule step that keeps the invariant;
by determinism it is this step. -/
private theorem mulInv_rule_preserved {result : Nat} {s s' : ImplModule.State}
    (hi : mulInv result s) (hr : ImplModule.getARule s s') : mulInv result s' := by
  have hlt : s.step < ReachingStar.MultiplierImpl.width := by
    have := rule_measure_decreases hr
    omega
  obtain ⟨s'', hr'', hi''⟩ := mulInv_step hi hlt
  rw [getARule_deterministic hr hr'']
  exact hi''

/-- The forward relation, for `ImplModule` simulated by `SpecModule`: `busy` agrees, and while busy
the implementation satisfies the loop invariant for the specification's result.

Arguments:
* `i`: the implementation state.
* `s`: the specification state. -/
private def implSpecRel (i : ImplModule.State) (s : SpecModule.State) : Prop :=
  i.busy = s.busy ∧ (i.busy = true → mulInv s.result i)

/-- The backward relation, for `SpecModule` simulated by `ImplModule`: `busy` agrees, and while busy
the implementation has finished and holds the specification's result.

Arguments:
* `s`: the specification state.
* `i`: the implementation state. -/
private def specImplRel (s : SpecModule.State) (i : ImplModule.State) : Prop :=
  i.busy = s.busy ∧
    (i.busy = true → i.step = ReachingStar.MultiplierImpl.width ∧ i.prod = s.result)

/-- `ImplModule` and `SpecModule` are equivalent, both starting idle.

Proof:
* Forward (`implSpecRel`): a rule step needs `busy` and keeps `mulInv` (`mulInv_rule_preserved`),
  and the specification stays put. `put` starts the invariant (`mulInv_initial`). `getV` is ready
  only at `step = width`, where `mulInv_done` gives `prod = result`.
* Backward (`specImplRel`): the specification has no rules. After `put`, the implementation runs
  its rules to the end (`mulInv_reaches_done`), so it is finished with `prod = result`. `getA` and
  `getV` are then ready on both sides. -/
theorem multiplier_equivalence : equivalence ImplModule SpecModule := by
  constructor
  -- ImplModule is simulated by SpecModule
  · unfold simulation
    refine ⟨implSpecRel, ?_, ?_, ?_⟩
    -- initial states: both idle
    · intro i h
      refine ⟨{ result := 0, busy := false }, rfl, ?_⟩
      have hi : i = ReachingStar.MultiplierImpl.idle_state := h
      subst hi
      exact ⟨rfl, fun h => by simp [ReachingStar.MultiplierImpl.idle_state] at h⟩
    -- rule steps: the specification does not move
    · rintro i i' s hr ⟨hbusy, hinv⟩
      have hib : i.busy = true := rule_needs_busy hr
      have hinv' : mulInv s.result i' := mulInv_rule_preserved (hinv hib) hr
      have hb' : i'.busy = true := by
        obtain ⟨_, hb', -⟩ := hinv'
        exact hb'
      exact ⟨s, Relation.ReflTransGen.refl, hb'.trans (hib.symm.trans hbusy), fun _ => hinv'⟩
    -- method steps
    · rintro i ⟨name, fp⟩ i' s hm ⟨hbusy, hinv⟩
      cases name
      · -- put
        obtain ⟨v1, v2, v, hact, rfl, hrdy⟩ := hm
        have hi' : i' = ReachingStar.MultiplierImpl.init_state v1 v2 :=
          (congrArg (fun r => r.avAction_) hact).symm
        have hnb : i.busy = false := by
          cases h : i.busy
          · rfl
          · simp [ReachingStar.MultiplierImpl.meth_RDY_put, h] at hrdy
        subst hi'
        cases v
        refine ⟨{ result := (v1.toNat * v2.toNat) % ReachingStar.MultiplierSpec.modulus,
                  busy := true },
                { result := (v1.toNat * v2.toNat) % ReachingStar.MultiplierSpec.modulus,
                  busy := true },
                ⟨v1, v2, Unit_, rfl, rfl, ?_⟩, Relation.ReflTransGen.refl,
                rfl, fun _ => mulInv_initial v1.toNat v2.toNat⟩
        simp [ReachingStar.MultiplierSpec.meth_RDY_put, ← hbusy, hnb]
      · -- getA
        obtain ⟨v, hact, rfl, hrdy⟩ := hm
        have hi' : i' = { i with busy := false } :=
          (congrArg (fun r => r.avAction_) hact).symm
        have hib : i.busy = true := by
          cases h : i.busy
          · simp [ReachingStar.MultiplierImpl.meth_RDY_getA, h] at hrdy
          · rfl
        subst hi'
        cases v
        refine ⟨{ s with busy := false }, { s with busy := false },
                ⟨Unit_, rfl, rfl, ?_⟩, Relation.ReflTransGen.refl,
                rfl, fun h => by simp at h⟩
        simp [ReachingStar.MultiplierSpec.meth_RDY_getA, ← hbusy, hib]
      · -- getV
        obtain ⟨v, hact, rfl, hrdy⟩ := hm
        have hv : i.prod = v := congrArg (fun r => r.avValue_) hact
        have hi' : i' = i := (congrArg (fun r => r.avAction_) hact).symm
        rw [hi']
        have hib : i.busy = true ∧ i.step = ReachingStar.MultiplierImpl.width := by
          unfold ReachingStar.MultiplierImpl.meth_RDY_getV at hrdy
          split at hrdy
          · assumption
          · simp at hrdy
        have hprod : i.prod = s.result := mulInv_done (hinv hib.1) hib.2
        refine ⟨s, s, ⟨v, ?_, rfl, ?_⟩, Relation.ReflTransGen.refl, hbusy, hinv⟩
        · simp only [ReachingStar.MultiplierSpec.meth_getV, ← hv, hprod]
        · simp [ReachingStar.MultiplierSpec.meth_RDY_getV, ← hbusy, hib.1]
  -- SpecModule is simulated by ImplModule
  · unfold simulation
    refine ⟨specImplRel, ?_, ?_, ?_⟩
    -- initial states: both idle
    · intro s h
      have hs : s = { result := 0, busy := false } := h
      subst hs
      exact ⟨ReachingStar.MultiplierImpl.idle_state, rfl, rfl,
        fun h => by simp [ReachingStar.MultiplierImpl.idle_state] at h⟩
    -- the specification has no rules
    · intro s s' i hs _
      rcases hs with ⟨r, _⟩
      cases r
    -- method steps
    · rintro s ⟨name, fp⟩ s' i hm ⟨hbusy, hfin⟩
      cases name
      · -- put: the implementation runs its rules to the end after `put`
        obtain ⟨v1, v2, v, hact, rfl, hrdy⟩ := hm
        have hs' : s' = { result := (v1.toNat * v2.toNat) % ReachingStar.MultiplierSpec.modulus,
                          busy := true } :=
          (congrArg (fun r => r.avAction_) hact).symm
        have hsb : s.busy = false := by
          cases h : s.busy
          · rfl
          · simp [ReachingStar.MultiplierSpec.meth_RDY_put, h] at hrdy
        subst hs'
        cases v
        obtain ⟨t, hrun, hdone, hinv⟩ := mulInv_reaches_done (mulInv_initial v1.toNat v2.toNat)
        refine ⟨ReachingStar.MultiplierImpl.init_state v1 v2, t,
                ⟨v1, v2, Unit_, rfl, rfl, ?_⟩, hrun,
                ?_, fun _ => ⟨hdone, mulInv_done hinv hdone⟩⟩
        · simp [ReachingStar.MultiplierImpl.meth_RDY_put, hbusy, hsb]
        · obtain ⟨_, hb, -⟩ := hinv
          exact hb
      · -- getA
        obtain ⟨v, hact, rfl, hrdy⟩ := hm
        have hs' : s' = { s with busy := false } :=
          (congrArg (fun r => r.avAction_) hact).symm
        have hsb : s.busy = true := by
          cases h : s.busy
          · simp [ReachingStar.MultiplierSpec.meth_RDY_getA, h] at hrdy
          · rfl
        subst hs'
        cases v
        have hib : i.busy = true := hbusy.trans hsb
        have hdone : i.step = ReachingStar.MultiplierImpl.width := (hfin hib).1
        refine ⟨{ i with busy := false }, { i with busy := false },
                ⟨Unit_, rfl, rfl, ?_⟩, Relation.ReflTransGen.refl,
                rfl, fun h => by simp at h⟩
        simp [ReachingStar.MultiplierImpl.meth_RDY_getA, hib, hdone]
      · -- getV
        obtain ⟨v, hact, rfl, hrdy⟩ := hm
        have hv : s.result = v := congrArg (fun r => r.avValue_) hact
        have hs' : s' = s := (congrArg (fun r => r.avAction_) hact).symm
        rw [hs']
        have hsb : s.busy = true := by
          cases h : s.busy
          · simp [ReachingStar.MultiplierSpec.meth_RDY_getV, h] at hrdy
          · rfl
        have hib : i.busy = true := hbusy.trans hsb
        obtain ⟨hdone, hprod⟩ := hfin hib
        refine ⟨i, i, ⟨v, ?_, rfl, ?_⟩, Relation.ReflTransGen.refl, hbusy, hfin⟩
        · simp only [ReachingStar.MultiplierImpl.meth_getV, hprod, hv]
        · simp [ReachingStar.MultiplierImpl.meth_RDY_getV, hib, hdone]

------------OKAY UNTIL HERE-------------------------

end ReachingStar.Bluespec.Multiplier

end File_Multiplier

/-! ## From Multiplier_mechanization.lean -/

section File_Multiplier_mechanization

/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

open BluespecPrelude
open BluespecVerification
open ReachingStar.Security
open ReachingStar.Bluespec
open ReachingStar.Bluespec.Multiplier

namespace ReachingStar.MultiplierParams


-- declare a constant method returnign always 0
def meth_getV (s : ReachingStar.MultiplierImpl.State) :
    t_actionvalue_ Nat ReachingStar.MultiplierImpl.State :=
  { avValue_ := 0
  , avAction_ := s }

def meth_getV_app (s : State) : t_actionvalue_ Nat State :=

  { avValue_ := 0
  , avAction_ := s }

def SpecModule : Bluespec.Module Empty ReachingStar.Bluespec.Multiplier.Method where
  State := ReachingStar.MultiplierSpec.State
  methods
    | .put  => ofAVMethod2 ReachingStar.MultiplierSpec.meth_put
        ReachingStar.MultiplierSpec.meth_RDY_put
    | .getA => ofAVMethod0 ReachingStar.MultiplierSpec.meth_getA
        ReachingStar.MultiplierSpec.meth_RDY_getA
    | .getV => ofAVMethod0  meth_getV_app
        ReachingStar.MultiplierSpec.meth_RDY_getV
  rules := Empty.casesOn _
  init := fun s => s = { result := 0, busy := false }
-- constant module


def ConstantModule : Bluespec.Module ReachingStar.Bluespec.Multiplier.Rule ReachingStar.Bluespec.Multiplier.Method where
  State := ReachingStar.MultiplierImpl.State
  methods
    | .put  => ofAVMethod2 ReachingStar.MultiplierImpl.meth_put
        ReachingStar.MultiplierImpl.meth_RDY_put
    | .getA => ofAVMethod0 ReachingStar.MultiplierImpl.meth_getA
        ReachingStar.MultiplierImpl.meth_RDY_getA
    | .getV => ofAVMethod0 meth_getV
        ReachingStar.MultiplierImpl.meth_RDY_getV
  rules
    | .mulStep => ofRule ReachingStar.MultiplierImpl.rule_mulStep
    | .mulStepFast => ofRule ReachingStar.MultiplierImpl.rule_mulStepFast
  init := fun s => s = { a := 0, b := 0, prod := 0, carry := 0, step := 0, busy := false }

def rel (i:ReachingStar.MultiplierImpl.State) (s : ReachingStar.MultiplierSpec.State) : Prop :=
  i.busy = s.busy

def backRel (s : ReachingStar.MultiplierSpec.State) (i:ReachingStar.MultiplierImpl.State) :  Prop :=
  i.busy = s.busy ∧ ( i.busy = true → i.step = ReachingStar.MultiplierImpl.width )

def init_state : ReachingStar.MultiplierSpec.State :=
  { result := 0, busy := false }



-- proof that any state i that is busy and has exactly n steps left before step reaches width
theorem drain : ∀ n (i : ReachingStar.MultiplierImpl.State), i.busy = true →
    i.step + n = ReachingStar.MultiplierImpl.width →
    ∃ i'', Relation.ReflTransGen ConstantModule.getARule i i'' ∧ i''.busy = true ∧
      i''.step = ReachingStar.MultiplierImpl.width := by
  intro n
  -- proof by induction 
  induction n with
  -- base case 
  | zero =>
    intros i hb hs
    exists i
  -- induction step 
  | succ n ih =>
    intros i hb hs
    by_cases ha : i.a = 0
    -- mulStepFast case 
    · exists { i with prod := i.a, step := ReachingStar.MultiplierImpl.width }
      constructor
      · apply Relation.ReflTransGen.single
        exists .mulStepFast
        unfold ConstantModule Module.getRule ofRule MultiplierImpl.rule_mulStepFast
        simp_all
        omega
      · simp_all
    -- mulstep  case 
    · have hnext := ih
        { i with b := i.b / MultiplierImpl.base
                 prod := (MultiplierImpl.stepSum i % MultiplierImpl.base)
                   * MultiplierImpl.topPlace + i.prod / MultiplierImpl.base
                 carry := MultiplierImpl.stepSum i / MultiplierImpl.base
                 step := i.step + 1 } hb (by simp; omega)
      rcases hnext with ⟨i'', hr, hb'', hs''⟩
      exists i''
      constructor
      · apply Relation.ReflTransGen.head _ hr
        exists .mulStep
        unfold ConstantModule Module.getRule ofRule MultiplierImpl.rule_mulStep
        simp_all
        omega
      · exact ⟨hb'', hs''⟩

theorem weakBisimu :
    equivalence ConstantModule SpecModule := by
  -- equivalence is two ways implication
  constructor

  -- Breaking simulation into both directions 
  · unfold simulation
     -- introducing the relation 
    exists rel   
    constructor
    --proving the three properties of simulation
    -- starting states must be related
    · intros i h
      -- there exists a init state 
      exists init_state
      constructor 
      constructor
      unfold ConstantModule  at h 
      simp at h
      rw [ h]
      unfold rel init_state
      simp_all

    -- internal cases :  pairs of intenal states going through a rule should still be connected 
    · intros i i' s hi R 
      rcases hi with  ⟨ r,h⟩ 
      cases r
      -- rule is mulStep
      · unfold ConstantModule at h
        unfold Module.getRule  at h
        simp_all
        unfold ofRule at h
        unfold MultiplierImpl.rule_mulStep at h
        simp_all
        unfold rel 
        exists s
        constructor 
        · exact Relation.ReflTransGen.refl
        · split at h 
          · simp_all
            rw [← h ]
            unfold rel at R
            simp_all
          · simp at h
      -- rule is mulStepFast
      · unfold ConstantModule at h
        unfold Module.getRule  at h
        simp_all
        unfold ofRule at h
        unfold MultiplierImpl.rule_mulStepFast at h
        simp_all
        exists s
        constructor
        · exact Relation.ReflTransGen.refl
        · split at h
          · simp at h
            rw [← h]
            unfold rel at R
            unfold rel
            simp_all
          · simp at  h
    -- external cases 
    · intros i m i' s hm R
      rcases m with ⟨name, fp⟩
      cases name
      -- methods (externals rules), the follow the following sturcture
      -- Unfolding the ConstantModule def 
      -- isntantiating the two linked states
      -- unfolding wih the proposed relation 
      -- proving the relative transitive closure and the relation between the two starting, linked states
      · -- put
        unfold ConstantModule Module.getMethod ofAVMethod2 at hm
        simp at hm
        rcases hm with ⟨v1, v2, v, hput, hfp, hrdy⟩
        exists { result := (v1.toNat * v2.toNat) % MultiplierSpec.modulus, busy := true }
        exists { result := (v1.toNat * v2.toNat) % MultiplierSpec.modulus, busy := true }
        constructor
        · unfold SpecModule Module.getMethod ofAVMethod2
          exists v1, v2, v
          unfold rel at R
          simp_all [MultiplierImpl.meth_RDY_put, MultiplierSpec.meth_RDY_put, MultiplierSpec.meth_put]
          exact ⟨rfl, rfl⟩
        · constructor
          · exact Relation.ReflTransGen.refl
          · unfold MultiplierImpl.meth_put at hput
            simp at hput
            rw [← hput]
            unfold rel
            rfl
      · -- getA 
        unfold ConstantModule Module.getMethod ofAVMethod0 at hm
        simp at hm
        rcases hm with ⟨v, hgetA, hfp, hrdy⟩
        exists { s with busy := false }
        exists { s with busy := false }
        constructor
        · unfold SpecModule Module.getMethod ofAVMethod0
          exists v
          unfold rel at R
          simp_all [MultiplierImpl.meth_RDY_getA, MultiplierSpec.meth_RDY_getA, MultiplierSpec.meth_getA]
        · constructor
          · exact Relation.ReflTransGen.refl
          · unfold MultiplierImpl.meth_getA at hgetA
            simp at hgetA
            rw [← hgetA]
            unfold rel
            rfl
      · --getV
        unfold ConstantModule Module.getMethod ofAVMethod0 at hm
        simp at hm
        rcases hm with ⟨v, hgetV, hfp, hrdy⟩
        exists s
        exists s
        constructor
        · unfold SpecModule Module.getMethod ofAVMethod0
          exists v
          unfold rel at R
          unfold meth_getV at hgetV
          simp_all [meth_getV_app, MultiplierImpl.meth_RDY_getV, MultiplierSpec.meth_RDY_getV]
        · constructor
          · exact Relation.ReflTransGen.refl
          · unfold meth_getV at hgetV
            simp at hgetV
            rw [← hgetV.2]
            exact R
    -- Second implication
  · unfold simulation
    exists backRel
    constructor
    -- startign state     
    · intros s h
      exists { a := 0, b := 0, prod := 0, carry := 0, step := 0, busy := false }
      constructor
      · rfl
      · unfold SpecModule at h
        simp at h
        rw [h]
        unfold backRel
        simp_all
    -- internal state 
    · intros s s' i hs R
      rcases hs with ⟨r, h⟩
      cases r
    -- external states
    -- mainly follow the logic from the first implication except for the put function with the special drain function   
    · intros s m s' i hm R
      rcases m with ⟨name, fp⟩
      cases name
      -- put 
      ·
        unfold SpecModule Module.getMethod ofAVMethod2 at hm
        simp at hm
        rcases hm with ⟨v1, v2, v, hput, hfp, hrdy⟩
        have hdrain := drain MultiplierImpl.width (MultiplierImpl.init_state v1 v2) rfl
          (by unfold MultiplierImpl.init_state; simp)
        rcases hdrain with ⟨i'', hr, hb'', hs''⟩
        exists MultiplierImpl.init_state v1 v2
        exists i''
        constructor
        · unfold ConstantModule Module.getMethod ofAVMethod2
          exists v1, v2, v
          unfold backRel at R
          simp_all [MultiplierImpl.meth_RDY_put, MultiplierSpec.meth_RDY_put, MultiplierImpl.meth_put]
          exact ⟨rfl, rfl⟩
        · constructor
          · exact hr
          · unfold MultiplierSpec.meth_put at hput
            simp at hput
            rw [← hput]
            unfold backRel
            simp_all
      -- getA
      ·
        unfold SpecModule Module.getMethod ofAVMethod0 at hm
        simp at hm
        rcases hm with ⟨v, hgetA, hfp, hrdy⟩
        exists { i with busy := false }
        exists { i with busy := false }
        constructor
        · unfold ConstantModule Module.getMethod ofAVMethod0
          exists v
          unfold backRel at R
          simp_all [MultiplierImpl.meth_RDY_getA, MultiplierSpec.meth_RDY_getA, MultiplierImpl.meth_getA]
        · constructor
          · exact Relation.ReflTransGen.refl
          · unfold MultiplierSpec.meth_getA at hgetA
            simp at hgetA
            rw [← hgetA]
            unfold backRel
            simp
      -- getV 
      ·
        unfold SpecModule Module.getMethod ofAVMethod0 at hm
        simp at hm
        rcases hm with ⟨v, hgetV, hfp, hrdy⟩
        exists i
        exists i
        constructor
        · unfold ConstantModule Module.getMethod ofAVMethod0
          exists v
          unfold backRel at R
          unfold meth_getV_app at hgetV
          simp_all [meth_getV, MultiplierImpl.meth_RDY_getV, MultiplierSpec.meth_RDY_getV]
        · constructor
          · exact Relation.ReflTransGen.refl
          · unfold meth_getV_app at hgetV
            simp at hgetV
            rw [← hgetV.2]
            exact R



def meth_getV_with (c : Nat) (s : ReachingStar.MultiplierImpl.State) :
    t_actionvalue_ Nat ReachingStar.MultiplierImpl.State :=
  { avValue_ := c
  , avAction_ := s }


-- hardcoded implementation with a returned hardcoded constant value of c
-- It only differs from `ImplModule` in the value returned by `getV`: the initial state is the same
-- (`MultiplierImpl.idle_state`, which is not busy), so the two modules can only be told apart by
-- `getV`.

def ImplWith (c : Nat) :
    Bluespec.Module ReachingStar.Bluespec.Multiplier.Rule ReachingStar.Bluespec.Multiplier.Method where
  State := ReachingStar.MultiplierImpl.State
  methods
    | .put  => ofAVMethod2 ReachingStar.MultiplierImpl.meth_put
        ReachingStar.MultiplierImpl.meth_RDY_put
    | .getA => ofAVMethod0 ReachingStar.MultiplierImpl.meth_getA
        ReachingStar.MultiplierImpl.meth_RDY_getA
    | .getV => ofAVMethod0 (meth_getV_with c)
        ReachingStar.MultiplierImpl.meth_RDY_getV
  rules
    | .mulStep => ofRule ReachingStar.MultiplierImpl.rule_mulStep
    | .mulStepFast => ofRule ReachingStar.MultiplierImpl.rule_mulStepFast
  init := fun s => s = ReachingStar.MultiplierImpl.idle_state



-- proof by contradiction  implModule will not be equivalent with imlwith d because when get v return the actual product then impl with d will return d
-- (merged file: `open private … from Multiplier` removed; private names of the same file are visible)

/-- `ImplModule` is not equivalent to `ImplWith d`.
Proof: Only the simulation `ImplModule → ImplWith d` is used. Its relation `φ` follows every run of
`ImplModule`, and at every related state where `getV` is ready, `ImplWith d` must return the same
value as `ImplModule`, so `prod = d`. From the idle start, running `0 * 0` gives `d = 0` and
running `2 * 1` gives `d = 2`. -/
theorem reach_related {S T : Type}
    (stepA : S → S → Prop) (stepB : T → T → Prop) (φ : S → T → Prop)
    (hint : ∀ i i' s, stepA i i' → φ i s →
      ∃ s', Relation.ReflTransGen stepB s s' ∧ φ i' s')
    {i i' s : _} (h : Relation.ReflTransGen stepA i i') (hφ : φ i s) :
    ∃ s', φ i' s' := by
  induction h with
  | refl => exact ⟨s, hφ⟩
  | tail _ hr ih =>
      obtain ⟨s₁, h₁⟩ := ih
      obtain ⟨s₂, -, h₂⟩ := hint _ _ s₁ hr h₁
      exact ⟨s₂, h₂⟩

theorem implModule_not_equivalence_implWith (d : Nat) :
    ¬ equivalence ImplModule (ImplWith d) := by

  -- tkae only one side of the equivalence
  rintro ⟨⟨φ, hinit, hint, hext⟩, -⟩
  -- two related states keep being related,i.e. if a i->* i', R i s then R i's' 
  --
  -- TODO s is not related to s' 
  have hrules : ∀ {i i' s}, Relation.ReflTransGen ImplModule.getARule i i' → φ i s →
      ∃ s', φ i' s' :=
    fun h hφ => reach_related _ _ φ hint h hφ
   
  -- two related states (a,e )∈ R and getV is ready to fire then the a.prod is equla to d
  have hforced : ∀ {a e}, φ a e → MultiplierImpl.meth_RDY_getV a = BTrue Unit_ →
      a.prod = d := by
    intro a e hφ hrdy
    obtain ⟨_, _, ⟨v, hv, he, -⟩, -⟩ :=
      hext a ⟨.getV, Footprint.arg0 a.prod⟩ a e ⟨a.prod, rfl, rfl, hrdy⟩ hφ
    simp only [meth_getV_with, t_actionvalue_.mk.injEq] at hv
    simp only [Footprint.arg0, Footprint.mk.injEq, heq_eq_eq, true_and] at he
    exact he.trans hv.1.symm
 
  -- the idle initial state of ImplModule is related to some initial state t0 of ImplWith d
  obtain ⟨t0, -, h_init_related⟩ := hinit MultiplierImpl.idle_state rfl

  -- for every input pair: from the idle state, `put x y` and run the rules to the end. This gives
  -- a related state where getV is ready and prod is the product
  have results_existence : ∀ x y : BitVec MultiplierImpl.width, ∃ a' e', φ a' e' ∧
      MultiplierImpl.meth_RDY_getV a' = BTrue Unit_ ∧
      a'.prod = x.toNat * y.toNat % MultiplierImpl.modulus := by
    intro x y
    -- `put` is ready in the idle state, since it is not busy
    obtain ⟨_, e1, -, -, h1⟩ :=
      hext MultiplierImpl.idle_state ⟨.put, Footprint.arg2 x y Unit_⟩ _ t0
        ⟨x, y, Unit_, rfl, rfl, rfl⟩ h_init_related
    obtain ⟨t, hrun, hdone, hinv⟩ := mulInv_reaches_done (mulInv_initial x.toNat y.toNat)
    obtain ⟨e', hφ'⟩ := hrules hrun h1
    exact ⟨t, e', hφ',
      by simp [MultiplierImpl.meth_RDY_getV, hinv.choose_spec.1, hdone],
      mulInv_done hinv hdone⟩

  -- `0 * 0` forces `d = 0` and `2 * 1` forces `d = 2`: contradiction
  obtain ⟨a₀, e₀, hφ₀, hrdy₀, hprod₀⟩ := results_existence 0 0
  obtain ⟨a₂, e₂, hφ₂, hrdy₂, hprod₂⟩ := results_existence 2 1
  have h := (hforced hφ₀ hrdy₀).trans (hforced hφ₂ hrdy₂).symm
  rw [hprod₀, hprod₂] at h
  exact absurd h (by decide)


end ReachingStar.MultiplierParams

end File_Multiplier_mechanization

/-! ## From the n-level multiplier policy -/

section File_MultiplierN

/-
The multiplier's n-level policy.

`put`'s two operands have levels `la` and `lb` in the lattice `L`. The calls themselves and every
return value are at `⊥`, so every observer sees them. An observer `obs` with `la ≤ obs` sees the
first operand; one with `la ≰ obs` does not.
-/

open ReachingStar.Security

namespace ReachingStar.Bluespec.Multiplier

section NLevel

variable {L : Type} [Fintype L] [Lattice L] [OrderBot L]

/-- The multiplier's classification over `L`: `put(a, b)` has the levels `[la, lb]`, and every
call and return value is at `⊥`.

Arguments:
* `la`, `lb`: the levels of `put`'s operands.
* `m`: the method. -/
def ruleN (la lb : L) : Method → Option (List L × L)
  | .put  => some ([la, lb], ⊥)
  | .getA => some ([], ⊥)
  | .getV => some ([], ⊥)

/-- The multiplier's n-level policy: `ruleN la lb`, with the levels of `put`'s operands by position.

Arguments:
* `la`, `lb`: the levels of `put`'s operands. -/
noncomputable def multPolicyN (la lb : L) : SecurityPolicy L Method where
  levels e := (ruleN la lb e.name).map fun p => EventLevels.ofList e.footprint p.1 ⊥ p.2

end NLevel

end ReachingStar.Bluespec.Multiplier

end File_MultiplierN

-- =================================================================================================
/-! # Step 2. Adding (functional) taint does not affect correctness -/
-- =================================================================================================

/-! ## From Taint.lean, first half: the taint shadow -/

section File_TaintDefs

open BluespecPrelude
open BluespecVerification
open ReachingStar.Security
open ReachingStar.MultiplierImpl

namespace ReachingStar.Bluespec.Multiplier.Taint

-- (merged file: `open private … from Multiplier` removed; private names of the same file are visible)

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

end ReachingStar.Bluespec.Multiplier.Taint

end File_TaintDefs

/-! ## From TaintCorrect.lean -/

section File_TaintCorrect

/-
Step 2: adding the functional taint does not change what the multiplier computes.

`TaintModule lv` runs `ImplModule` on the state and the taint on the shadow, in the same steps.
* `taint_erasure`: forgetting the shadow, `TaintModule lv` and `ImplModule` are equivalent.
* `taint_correct`: `TaintModule lv` is equivalent to the specification `SpecModule`.

`sim_trans` and `equiv_trans` compose simulations; they only use the shape of `simulation` that the
multiplier proofs already rely on.
-/

open BluespecPrelude
open BluespecVerification
open ReachingStar.Security
open ReachingStar.MultiplierImpl

namespace ReachingStar.Bluespec.Multiplier.Taint

/-! ## Composing simulations -/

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
  | refl => exact ⟨s, .refl, hφ⟩
  | tail _ hr ih =>
    obtain ⟨s₁, h₁, hφ₁⟩ := ih
    obtain ⟨s₂, h₂, hφ₂⟩ := hrule _ _ s₁ hr hφ₁
    exact ⟨s₂, h₁.trans h₂, hφ₂⟩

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
    exact ⟨c₁, c₃, hc₁, hcc.trans hcc', b₂, hab', hbc₂⟩

/-- Equivalence is symmetric.

Arguments:
* `h`: `A` and `B` are equivalent.

Proof: Swap the two simulations. -/
theorem equiv_symm {R₁ R₂ M : Type} {A : Bluespec.Module R₁ M} {B : Bluespec.Module R₂ M}
    (h : equivalence A B) : equivalence B A := by
  obtain ⟨h₁, h₂⟩ := h
  exact ⟨h₂, h₁⟩

/-- Equivalence is transitive.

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

/-! ## The tainted multiplier -/

/-- The multiplier with its functional taint, on configurations `(state, shadow)`. A rule or method
fires exactly when it fires in `ImplModule`, and then updates the shadow with the taint. It starts
in `ImplModule`'s initial state with an all-low shadow.

Arguments:
* `lv`: the levels of the arguments of `put`. -/
def TaintModule (lv : List TwoLevel) : Bluespec.Module Rule Method where
  State := Config
  methods n fp c c' :=
    ImplModule.getMethod c.1 ⟨n, fp⟩ c'.1 ∧ c'.2 = (taintMethod lv n c.2).2
  rules r c c' := ImplModule.getRule r c.1 c'.1 ∧ c'.2 = taintRule r c.2
  init c := ImplModule.init c.1 ∧ c.2 = lowShadow

/-- Forgetting the shadow, the tainted multiplier is the multiplier.

Proof: Relate a state to every configuration that carries it. Each step of one side is the same
step on the other; the shadow is always defined. -/
theorem taint_erasure (lv : List TwoLevel) : equivalence ImplModule (TaintModule lv) := by
  constructor
  · unfold simulation
    refine ⟨fun i c => c.1 = i, ?_, ?_, ?_⟩
    · intro i h
      exact ⟨(i, lowShadow), ⟨h, rfl⟩, rfl⟩
    · rintro _ i' c ⟨r, hr⟩ rfl
      exact ⟨(i', taintRule r c.2), .single ⟨r, hr, rfl⟩, rfl⟩
    · rintro _ ⟨n, fp⟩ i' c hm rfl
      exact ⟨(i', (taintMethod lv n c.2).2), (i', (taintMethod lv n c.2).2), ⟨hm, rfl⟩, .refl,
        rfl⟩
  · unfold simulation
    refine ⟨fun c i => c.1 = i, ?_, ?_, ?_⟩
    · intro c h
      exact ⟨c.1, h.1, rfl⟩
    · rintro c c' _ ⟨r, hr, -⟩ rfl
      exact ⟨c'.1, .single ⟨r, hr⟩, rfl⟩
    · rintro c ⟨n, fp⟩ c' _ ⟨hm, -⟩ rfl
      exact ⟨c'.1, c'.1, hm, .refl, rfl⟩

/-- Step 2: the tainted multiplier is equivalent to the specification, for every taint policy.

Proof: `taint_erasure`, then `multiplier_equivalence`. -/
theorem taint_correct (lv : List TwoLevel) : equivalence (TaintModule lv) SpecModule :=
  equiv_trans (equiv_symm (taint_erasure lv)) multiplier_equivalence

end ReachingStar.Bluespec.Multiplier.Taint

end File_TaintCorrect

/-! ## From the n-level taint shadow -/

section File_TaintN

/-
The n-level taint shadow.

The shadow has one level of the lattice `L` per register. The transformers are those of the taint
part, with `⊔` in `L`; the first put operand gets `la`, the second `lb`, and the initial shadow is
all `⊥`. What an observer `obs` sees of a shadow (`ShadowN.seenBy`) is the shadow of the taint part
for the levels `obs` sees, and every transformer commutes with it (`seenBy_taintRule`,
`seenBy_taintMethod`, `seenBy_guardLevel`).

* `TaintModuleN`: the multiplier with its n-level taint, a Bluespec module.
* `taint_erasureN`, `taint_correctN`: step 2 for n levels; the taint changes nothing.
-/

open BluespecPrelude
open BluespecVerification
open ReachingStar.Security
open ReachingStar.MultiplierImpl

namespace ReachingStar.Bluespec.Multiplier.Taint

/-- The n-level shadow: one level per register of the implementation.

Arguments:
* `L`: the levels. -/
structure ShadowN (L : Type) where
  /-- The level of `a`. -/
  a_S : L
  /-- The level of `b`. -/
  b_S : L
  /-- The level of `prod`. -/
  prod_S : L
  /-- The level of `carry`. -/
  carry_S : L
  /-- The level of `step`. -/
  step_S : L
  /-- The level of `busy`. -/
  busy_S : L

section NLevel

variable {L : Type} [Fintype L] [Lattice L] [OrderBot L] [DecidableLE L]

/-- The all-`⊥` shadow: nothing is secret yet. -/
def botShadow : ShadowN L := ⟨⊥, ⊥, ⊥, ⊥, ⊥, ⊥⟩

/-- The taint of `mulStep`; `g` is the level of everything its guard reads. -/
def taint_mulStepN (t : ShadowN L) : ShadowN L :=
  let g := t.busy_S ⊔ t.a_S ⊔ t.step_S
  { t with
      b_S     := t.b_S ⊔ g
      prod_S  := t.a_S ⊔ t.b_S ⊔ t.carry_S ⊔ t.prod_S ⊔ g
      carry_S := t.a_S ⊔ t.b_S ⊔ t.carry_S ⊔ g
      step_S  := t.step_S ⊔ g }

/-- The taint of `mulStepFast`. -/
def taint_mulStepFastN (t : ShadowN L) : ShadowN L :=
  let g := t.busy_S ⊔ t.a_S ⊔ t.step_S
  { t with prod_S := t.a_S ⊔ g, step_S := g }

/-- The taint of a rule. -/
def taintRuleN : Rule → ShadowN L → ShadowN L
  | .mulStep     => taint_mulStepN
  | .mulStepFast => taint_mulStepFastN

/-- The level of the decision whether a method is ready. -/
def guardLevelN : Method → ShadowN L → L
  | .put,  t => t.busy_S
  | .getA, t => t.busy_S ⊔ t.step_S
  | .getV, t => t.busy_S ⊔ t.step_S

/-- The level of `put`'s `k`-th operand, `⊥` when the list has none. -/
def argLevelN (lv : List L) (k : Nat) : L := lv.getD k ⊥

/-- The taint of `put`, with the operand levels `lv`: the level of its result and the new shadow. -/
def taint_putN (lv : List L) (t : ShadowN L) : L × ShadowN L :=
  let g := t.busy_S
  (g, { a_S := argLevelN lv 0 ⊔ g, b_S := argLevelN lv 1 ⊔ g,
        prod_S := g, carry_S := g, step_S := g, busy_S := g })

/-- The taint of `getA`. -/
def taint_getAN (t : ShadowN L) : L × ShadowN L :=
  let g := t.busy_S ⊔ t.step_S
  (g, { t with busy_S := g })

/-- The taint of `getV`: its result has the level of `prod` joined with the guard level. -/
def taint_getVN (t : ShadowN L) : L × ShadowN L :=
  let g := t.busy_S ⊔ t.step_S
  (t.prod_S ⊔ g, t)

/-- The taint of a method. -/
def taintMethodN (lv : List L) : Method → ShadowN L → L × ShadowN L
  | .put  => taint_putN lv
  | .getA => taint_getAN
  | .getV => taint_getVN

/-- What the observer `obs` sees of an n-level shadow: a register is `low` iff `obs` sees its level.

Arguments:
* `obs`: the observer.
* `t`: the shadow. -/
def ShadowN.seenBy (obs : L) (t : ShadowN L) : Shadow :=
  { a_S := lower obs t.a_S, b_S := lower obs t.b_S, prod_S := lower obs t.prod_S,
    carry_S := lower obs t.carry_S, step_S := lower obs t.step_S, busy_S := lower obs t.busy_S }

variable (obs : L)

/-- Every observer sees the all-`⊥` shadow as the all-low shadow.

Proof: `lower_bot`. -/
theorem seenBy_bot : (botShadow : ShadowN L).seenBy obs = lowShadow := by
  simp [botShadow, ShadowN.seenBy, lowShadow, lower_bot]

/-- The view of `obs` commutes with the taint of a rule.

Proof: By cases on the rule; `lower_sup`. -/
theorem seenBy_taintRule (r : Rule) (t : ShadowN L) :
    (taintRuleN r t).seenBy obs = taintRule r (t.seenBy obs) := by
  cases r <;> simp [taintRuleN, taintRule, taint_mulStepN, taint_mulStepFastN, taint_mulStep,
    taint_mulStepFast, ShadowN.seenBy, lower_sup]

/-- The view of `obs` commutes with the guard levels.

Proof: By cases on the method; `lower_sup`. -/
theorem seenBy_guardLevel (m : Method) (t : ShadowN L) :
    lower obs (guardLevelN m t) = guardLevel m (t.seenBy obs) := by
  cases m <;> simp [guardLevelN, guardLevel, ShadowN.seenBy, lower_sup]

/-- The view of `obs` of an operand level is the operand level of the lowered list.

Proof: `lower_getD`; `argLevel` on `put` is a lookup with default `low`. -/
theorem lower_argLevelN (lv : List L) (k : Nat) :
    lower obs (argLevelN lv k) = argLevel (lv.map (lower obs)) .put k :=
  lower_getD obs lv k

/-- The view of `obs` commutes with the taint of a method, on its result level and on the shadow.

Proof: By cases on the method; `lower_sup` and `lower_argLevelN`. -/
theorem seenBy_taintMethod (lv : List L) (m : Method) (t : ShadowN L) :
    lower obs (taintMethodN lv m t).1 = (taintMethod (lv.map (lower obs)) m (t.seenBy obs)).1 ∧
    (taintMethodN lv m t).2.seenBy obs =
      (taintMethod (lv.map (lower obs)) m (t.seenBy obs)).2 := by
  cases m <;> simp [taintMethodN, taintMethod, taint_putN, taint_put, taint_getAN, taint_getA,
    taint_getVN, taint_getV, ShadowN.seenBy, lower_sup, lower_argLevelN]

/-- The multiplier with its n-level taint: configurations `(state, shadow)`; a rule or method steps
the state as `ImplModule` and the shadow by its transformer.

Arguments:
* `lv`: the levels of `put`'s operands. -/
def TaintModuleN (lv : List L) : Bluespec.Module Rule Method where
  State := State × ShadowN L
  methods n fp c c' :=
    ImplModule.getMethod c.1 ⟨n, fp⟩ c'.1 ∧ c'.2 = (taintMethodN lv n c.2).2
  rules r c c' := ImplModule.getRule r c.1 c'.1 ∧ c'.2 = taintRuleN r c.2
  init c := ImplModule.init c.1 ∧ c.2 = botShadow

/-- Step 2 for n levels: adding the taint changes nothing, `ImplModule` and `TaintModuleN lv` are
equivalent for every list of levels.

Proof: As `taint_erasure`: the relation `c.1 = i` in both directions; each step is matched by the
same step, with the shadow updated alongside. -/
theorem taint_erasureN (lv : List L) : equivalence ImplModule (TaintModuleN lv) := by
  constructor
  · unfold simulation
    refine ⟨fun i c => c.1 = i, ?_, ?_, ?_⟩
    · intro i h
      exact ⟨(i, botShadow), ⟨h, rfl⟩, rfl⟩
    · rintro _ i' c ⟨r, hr⟩ rfl
      exact ⟨(i', taintRuleN r c.2), .single ⟨r, hr, rfl⟩, rfl⟩
    · rintro _ ⟨n, fp⟩ i' c hm rfl
      exact ⟨(i', (taintMethodN lv n c.2).2), (i', (taintMethodN lv n c.2).2), ⟨hm, rfl⟩, .refl,
        rfl⟩
  · unfold simulation
    refine ⟨fun c i => c.1 = i, ?_, ?_, ?_⟩
    · intro c h
      exact ⟨c.1, h.1, rfl⟩
    · rintro c c' _ ⟨r, hr, -⟩ rfl
      exact ⟨c'.1, .single ⟨r, hr⟩, rfl⟩
    · rintro c ⟨n, fp⟩ c' _ ⟨hm, -⟩ rfl
      exact ⟨c'.1, c'.1, hm, .refl, rfl⟩

/-- Step 2 for n levels: the tainted multiplier is still equivalent to the specification.

Proof: `taint_erasureN` and `multiplier_equivalence`, by transitivity. -/
theorem taint_correctN (lv : List L) : equivalence (TaintModuleN lv) SpecModule :=
  equiv_trans (equiv_symm (taint_erasureN lv)) multiplier_equivalence

end NLevel

end ReachingStar.Bluespec.Multiplier.Taint

end File_TaintN

-- =================================================================================================
/-! # Step 3. Formalise FNI and prove that multiply is not FNI -/
-- =================================================================================================

/-! ## From FNI.lean (view-based formulation; names with `View`) -/

section File_FNI

/-
Non-interference for Bluespec modules, defined with the security policies of `SecurityPolicy.lean`.

Merged file: this is the *view-based* formulation. Its `FNI`, `TFNI` and `TNI` are renamed `FNIView`,
`TFNIView` and `TNIView`, since `FNI` (Definition 3, the LTS formulation) is defined in the NFI part,
`TFNI` in the TaintFNI part and `TNI` in the Timing part.

A policy `P` classifies every label: high (`P e = none`), or low with a level per argument and for
the return value. An `IndexedPolicy` adds `g`, which encodes the high inputs of a label as an index
(`idx_P`; labels without high input get the default index `0`).

The idea: fix the high inputs to one combination `i`, keep only the transitions that agree with it
(`m|i`), and look at the result through the policy (`↓F_P` or `↓T_P`). The module is
non-interferent if the views for any two combinations `i`, `j` are equivalent: a low observer
cannot tell which high inputs were used.

* `FNIView`: functional. The view `↓F_P` shows low arguments and low return values; internal steps
  are invisible (weak `equivalence`, the same notion as in the multiplier proofs).
* `TFNIView`: functional and timing-sensitive. The same view, compared in lock-step, so the number of
  internal steps is observable too.
* `TNIView`: timing only. The view `↓T_P` hides return values; compared in lock-step.
* `FNIMulti`: a multi-level policy is `FNIView` if it is FNI for every observer level.

Adjust the imports to your project: this needs the Bluespec `Module` (`init`, `rules`, `getARule`,
`getMethod`), `simulation` and `equivalence`, and `SecurityPolicy.lean`.
-/

namespace ReachingStar.Security

open ReachingStar.Bluespec
open BluespecVerification

variable {R R' M I : Type}

/-! ## Restricting to one combination of high inputs -/

/-- `P.keeps i e`: the label `e` has no high input (index `0`), or its high inputs are the
combination `i`.

Arguments:
* `P`: the policy, with its encoding of high inputs.
* `i`: the combination of high inputs.
* `e`: the label. -/
noncomputable def IndexedPolicy.keeps [Zero I] (P : IndexedPolicy I M) (i : I)
    (e : Label M) : Prop :=
  P.toTwoLevelPolicy.idx P.g e = 0 ∨ P.toTwoLevelPolicy.idx P.g e = i

/-- A label without high input is kept for every combination.

Arguments:
* `P`: the policy.
* `i`: the combination.
* `h`: `e` has no high input.

Proof: Its index is the default `0`. -/
theorem IndexedPolicy.keeps_of_not_hasHighInput [Zero I] (P : IndexedPolicy I M) (i : I)
    {e : Label M} (h : ¬ P.toTwoLevelPolicy.HasHighInput e) : P.keeps i e :=
  Or.inl (P.toTwoLevelPolicy.idx_of_not_hasHighInput P.g h)

/-- A fully low label (`low_P`) has no high input.

Arguments:
* `h`: `e` is low, with all arguments and its return value low.

Proof: Every argument has the level `low`. -/
theorem TwoLevelPolicy.not_hasHighInput_of_isLow {P : TwoLevelPolicy M} {e : Label M}
    (h : P.IsLow e) : ¬ P.HasHighInput e := by
  obtain ⟨lv, hP, hargs, -⟩ := h
  rintro ⟨a, ha⟩
  simp [TwoLevelPolicy.argLevel, hP, hargs] at ha

/-- Fully low labels are kept for every combination: restricting never removes low behaviour.

Arguments:
* `P`: the policy.
* `i`: the combination.
* `h`: `e` is low.

Proof: `not_hasHighInput_of_isLow`, then `keeps_of_not_hasHighInput`. -/
theorem IndexedPolicy.keeps_of_isLow [Zero I] (P : IndexedPolicy I M) (i : I) {e : Label M}
    (h : P.toTwoLevelPolicy.IsLow e) : P.keeps i e :=
  P.keeps_of_not_hasHighInput i (TwoLevelPolicy.not_hasHighInput_of_isLow h)

/-! ## Views of a module -/

/-- `↓F_P(m|i)`: the module `m` with its high inputs fixed to `i`, seen through `↓F_P`.
* A kept method call whose label is low shows as a method call with the masked label: low
  arguments and, if low, the return value.
* A kept method call whose label is high becomes an internal step (rule `none`).
* Rules stay internal steps (rule `some r`).
* Method calls with other high inputs are removed.

Arguments:
* `m`: the module.
* `P`: the policy, with its encoding of high inputs.
* `i`: the combination of high inputs. -/
noncomputable def _root_.ReachingStar.Bluespec.Module.viewF [Zero I]
    (m : Bluespec.Module R M) (P : IndexedPolicy I M) (i : I) :
    Bluespec.Module (Option R) M where
  State := m.State
  methods name fp s s' :=
    ∃ e, m.getMethod s e s' ∧ P.keeps i e ∧
      P.toTwoLevelPolicy.projectF (.vis e) = .vis ⟨name, fp⟩
  rules
    | some r => m.rules r
    | none => fun s s' =>
      ∃ e, m.getMethod s e s' ∧ P.keeps i e ∧ P.toTwoLevelPolicy.projectF (.vis e) = .τ
  init := m.init

/-- `↓T_P(m|i)`: as `viewF`, but through `↓T_P`, which also hides return values: the view shows
which methods are called, when, and with which low arguments.

Arguments:
* `m`: the module.
* `P`: the policy, with its encoding of high inputs.
* `i`: the combination of high inputs. -/
noncomputable def _root_.ReachingStar.Bluespec.Module.viewT [Zero I]
    (m : Bluespec.Module R M) (P : IndexedPolicy I M) (i : I) :
    Bluespec.Module (Option R) M where
  State := m.State
  methods name fp s s' :=
    ∃ e, m.getMethod s e s' ∧ P.keeps i e ∧
      P.toTwoLevelPolicy.projectT (.vis e) = .vis ⟨name, fp⟩
  rules
    | some r => m.rules r
    | none => fun s s' =>
      ∃ e, m.getMethod s e s' ∧ P.keeps i e ∧ P.toTwoLevelPolicy.projectT (.vis e) = .τ
  init := m.init

/-! ## Lock-step equivalence (timing-sensitive) -/

/-- Lock-step simulation: as `simulation`, but every rule step is matched by exactly one rule step,
and every method call by the same call with no rule step around it.

Arguments:
* `A`: the simulated module.
* `B`: the simulating module. -/
def lockSim (A : Bluespec.Module R M) (B : Bluespec.Module R' M) : Prop :=
  ∃ φ : A.State → B.State → Prop,
    (∀ i, A.init i → ∃ s, B.init s ∧ φ i s) ∧
    (∀ i i' s, A.getARule i i' → φ i s → ∃ s', B.getARule s s' ∧ φ i' s') ∧
    (∀ i e i' s, A.getMethod i e i' → φ i s → ∃ s', B.getMethod s e s' ∧ φ i' s')

/-- Lock-step equivalence: lock-step simulation both ways.

Arguments:
* `A`, `B`: the two modules. -/
def lockEquivalence (A : Bluespec.Module R M) (B : Bluespec.Module R' M) : Prop :=
  lockSim A B ∧ lockSim B A

/-- A lock-step simulation is a simulation.

Proof: One rule step is a sequence of rule steps; a method call is followed by no rule step. -/
theorem simulation_of_lockSim {A : Bluespec.Module R M} {B : Bluespec.Module R' M}
    (h : lockSim A B) : simulation A B := by
  obtain ⟨φ, hinit, hrule, hmeth⟩ := h
  unfold simulation
  refine ⟨φ, hinit, ?_, ?_⟩
  · intro i i' s hr hφ
    obtain ⟨s', hs, hφ'⟩ := hrule i i' s hr hφ
    exact ⟨s', .single hs, hφ'⟩
  · intro i e i' s hm hφ
    obtain ⟨s', hs, hφ'⟩ := hmeth i e i' s hm hφ
    exact ⟨s', s', hs, .refl, hφ'⟩

/-! ## Non-interference -/

/-- Functional non-interference: for any two combinations of high inputs, the views `↓F_P(m|i)`
and `↓F_P(m|j)` are equivalent. A low observer sees the same low arguments and low return values,
whatever the high inputs; internal steps are not observed.

Arguments:
* `m`: the module.
* `P`: the policy, with its encoding of high inputs. -/
noncomputable def FNIView [Zero I] (m : Bluespec.Module R M) (P : IndexedPolicy I M) : Prop :=
  ∀ i j : I, equivalence (m.viewF P i) (m.viewF P j)

/-- Timing-sensitive functional non-interference: as `FNI`, compared in lock-step, so the number
of internal steps between method calls is observed too.

Arguments:
* `m`: the module.
* `P`: the policy, with its encoding of high inputs. -/
noncomputable def TFNIView [Zero I] (m : Bluespec.Module R M) (P : IndexedPolicy I M) : Prop :=
  ∀ i j : I, lockEquivalence (m.viewF P i) (m.viewF P j)

/-- Timing non-interference: the views `↓T_P(m|i)` and `↓T_P(m|j)` are lock-step equivalent. The
observer sees when methods can be called and with which low arguments, but no return value.

Arguments:
* `m`: the module.
* `P`: the policy, with its encoding of high inputs. -/
noncomputable def TNIView [Zero I] (m : Bluespec.Module R M) (P : IndexedPolicy I M) : Prop :=
  ∀ i j : I, lockEquivalence (m.viewT P i) (m.viewT P j)

/-- Timing-sensitive FNI implies FNI.

Proof: `simulation_of_lockSim` in both directions. -/
theorem TFNIView.toFNIView [Zero I] {m : Bluespec.Module R M} {P : IndexedPolicy I M}
    (h : TFNIView m P) : FNIView m P := fun i j => by
  obtain ⟨h₁, h₂⟩ := h i j
  exact ⟨simulation_of_lockSim h₁, simulation_of_lockSim h₂⟩

/-! ## Multi-level policies -/

/-- FNI for a multi-level policy: FNI for the two-level view of every observer level `obs`
(levels `≤ obs` are low for that observer).

Arguments:
* `m`: the module.
* `P`: the multi-level policy.
* `g`: the encoding of high inputs, shared by all observers. -/
noncomputable def FNIMulti {L : Type} [Fintype L] [Preorder L] [DecidableLE L] [Zero I]
    (m : Bluespec.Module R M) (P : SecurityPolicy L M) (g : Label M → I) : Prop :=
  ∀ obs : L, FNIView m ⟨P obs, g⟩

/-! ## Using it for the multiplier

* Policy: `multPolicy` (in `Multiplier.lean`), with `put`'s first argument high.
* Encoding: `g` maps a label to the value of its high argument, e.g. `I := Nat` with `g e` the
  value of `a` in `put`; labels without a high input get `0` from `idx` anyway.
* Then `↓F_P(ImplModule|i)` only accepts `put` with `a = i`, and shows `put(_, b)` and `getV`'s
  result. `¬ FNIView ImplModule ⟨multPolicy, g⟩` follows from `i = 1`, `j = 0` and `put(·, 1)`:
  `getV` returns `1` in one view and `0` in the other.
* `M0 = overwrite (fix lv d1 d2) ImplModule` is the substitution form of the same comparison, and
  `Taint.taint_implies_FNI` builds the lock-step relation that `TFNIView` asks for. -/

end ReachingStar.Security

end File_FNI

/-! ## From MultPolicy.lean -/

section File_MultPolicy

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

end File_MultPolicy

/-! ## From MultNotFNI.lean -/

section File_MultNotFNI

/-
Step 3: the multiplier is not FNI when its first operand is secret, for the definition of FNI in
`NFI.lean` (Definition 3: `∀ i, ⟦M⟧^P_ORAAT ≈ ⟦M⟧^{P_i}_ORAAT`).

The policy is `pol .high .low` (`a` secret, `b` public, every return value public), which is
`multPolicy` of `Multiplier.lean` with the encoding `gIdx` of high inputs.

The witness is the index `i = 0`, that is `a = 0`:
* `⟦M⟧^P` runs `put(1, 1)`, its rules, then `getV`, which returns `1`.
* `⟦M⟧^{P_0}` must answer `put(1, 1)` with a `put` whose projection is the same and whose index is
  `0`: so `a = 0`, and every `getV` after it returns `0`.
The two `getV` labels differ, so no weak bisimulation relates the initial states.
-/

open BluespecPrelude
open BluespecVerification
open ReachingStar.Security
open ReachingStar.MultiplierImpl

namespace ReachingStar.Bluespec.Multiplier.Taint

-- (merged file: `open private … from Multiplier` removed; private names of the same file are visible)

/-- Rules cannot fire in the idle state, so rule paths from it stay there.

Arguments:
* `h`: the rule path.

Proof: A rule needs `busy` (`rule_needs_busy`), and the idle state is not busy. -/
theorem idle_rules {s : ImplModule.State}
    (h : Relation.ReflTransGen ImplModule.getARule idleI s) : s = idleI := by
  induction h with
  | refl => rfl
  | tail _ hr ih =>
    subst ih
    exact absurd (rule_needs_busy hr) (by decide)

/-- Rule paths keep the loop invariant.

Arguments:
* `h`: the rule path.
* `hi`: the invariant at its start.

Proof: By induction, with `mulInv_rule_preserved`. -/
theorem mulInv_star {r : Nat} {s s' : ImplModule.State}
    (h : Relation.ReflTransGen ImplModule.getARule s s') (hi : mulInv r s) : mulInv r s' := by
  induction h with
  | refl => exact hi
  | tail _ hr ih => exact mulInv_rule_preserved ih hr

/-- `1 * 1` is `1` modulo `2^8`. -/
theorem one_mul_one_mod :
    ((1 : Word).toNat * (1 : Word).toNat) % ReachingStar.MultiplierImpl.modulus = 1 := by
  first
    | decide
    | rfl
    | simp [ReachingStar.MultiplierImpl.modulus, ReachingStar.MultiplierImpl.base,
        ReachingStar.MultiplierImpl.width, ReachingStar.MultiplierParams.base,
        ReachingStar.MultiplierParams.width]

/-- `0 * b` is not `1` modulo `2^8`. -/
theorem zero_mul_mod_ne_one (b : Word) :
    ((0 : Word).toNat * b.toNat) % ReachingStar.MultiplierImpl.modulus ≠ 1 := by
  first
    | simp
    | (rw [show (0 : Word).toNat = 0 from rfl, Nat.zero_mul, Nat.zero_mod]; decide)

/-- Step 3: with `a` secret, the multiplier is not FNI.

Proof: Suppose a weak bisimulation `R` relates `⟦M⟧^P` and `⟦M⟧^{P_0}` from the idle state.
1. `⟦M⟧^P` runs `put(1, 1)`. `⟦M⟧^{P_0}` must answer with `τ*`, a `put` with the same projection,
   and `τ*`. From the idle state no rule fires (`idle_rules`), and the `put` must have index `0`
   (`idx_put`), so its `a` is `0`. Its rules keep `mulInv r` with `r = 0 * b ≠ 1` (`mulInv_star`).
2. `⟦M⟧^P` runs its rules to the end (`mulInv_reaches_done`); `⟦M⟧^{P_0}` answers with rules
   (`tauStar_left`), keeping `mulInv r`.
3. `⟦M⟧^P` calls `getV`, which returns `1`. `⟦M⟧^{P_0}` must answer with a `getV` with the same
   projection (`name_eq_of_projectF`), after rules. That `getV` is ready, so it returns `r`
   (`mulInv_done`), and the projections show `r = 1` (`getV_inj`): a contradiction. -/
theorem mult_not_FNI : ¬ FNI (pol .high .low) ImplModule idleI := by
  intro hFNI
  obtain ⟨R, hR, hinit⟩ := hFNI 0
  have hRI : R idleI idleI := hinit
  -- 1. `put(1, 1)` on the left
  have hput : ImplModule.getMethod idleI ⟨.put, Footprint.arg2 (1 : Word) (1 : Word) Unit_⟩
      (init_state 1 1) :=
    ⟨1, 1, Unit_, rfl, rfl, rfl⟩
  have hstep₁ := semF_vis (P := (pol .high .low).toTwoLevelPolicy) (init := idleI) hput
  obtain ⟨b₁, hb₁, hR₁⟩ := (hR _ _ hRI _).1 _ hstep₁
  -- the answer on the right has `a = 0`
  have hInv₁ : ∃ r, r ≠ 1 ∧ mulInv r b₁ := by
    obtain ⟨c₁, c₂, hτ₁, hs, hτ₂⟩ := hb₁
    have hc₁ : c₁ = idleI := idle_rules (semFAt_tauStar_rules polF_noHigh hτ₁)
    subst hc₁
    obtain ⟨l₀, hl, hs', hk⟩ := semFAt_inv hs
    cases l₀ with
    | τ => exact absurd hl.symm (polF_noHigh _)
    | vis e =>
      have hm := Module.oraat_vis_iff.mp hs'
      have hn := name_eq_of_projectF hl
      obtain ⟨n, fp⟩ := e
      cases n with
      | getA => cases hn
      | getV => cases hn
      | put =>
        obtain ⟨a', b', v', hact, rfl, -⟩ := hm
        have hc₂ : c₂ = init_state a' b' := (congrArg (fun r => r.avAction_) hact).symm
        subst hc₂
        rcases hk with hlow | hidx
        · exact absurd hlow (not_isLow_put (.inl rfl) a' b' v')
        · have hidx' : (pol .high .low).idx (pol .high .low).g
              ⟨.put, Footprint.arg2 a' b' v'⟩ = 0 := hidx
          rw [idx_put (.inl rfl)] at hidx'
          have ha' : a' = 0 := congrArg (fun c : Canon .high .low => c.val.1) hidx'
          subst ha'
          exact ⟨_, zero_mul_mod_ne_one b',
            mulInv_star (semFAt_tauStar_rules polF_noHigh hτ₂) (mulInv_initial _ _)⟩
  -- 2. the rules on the left, matched by rules on the right
  obtain ⟨t, hrun, hdone, hinvt⟩ :=
    mulInv_reaches_done (mulInv_initial (1 : Word).toNat (1 : Word).toNat)
  obtain ⟨b₂, hb₂, hR₂⟩ := hR.tauStar_left hR₁ (semF_tauStar hrun)
  have hInv₂ : ∃ r, r ≠ 1 ∧ mulInv r b₂ := by
    obtain ⟨r, hr, hi⟩ := hInv₁
    exact ⟨r, hr, mulInv_star (semFAt_tauStar_rules polF_noHigh hb₂) hi⟩
  -- 3. `getV` on the left returns `1`
  have hbusy : t.busy = true := by
    obtain ⟨_, hb, -⟩ := hinvt
    exact hb
  have hprod : t.prod = 1 := (mulInv_done hinvt hdone).trans one_mul_one_mod
  have hget : ImplModule.getMethod t ⟨.getV, Footprint.arg0 t.prod⟩ t := by
    refine ⟨t.prod, rfl, rfl, ?_⟩
    simp [ReachingStar.MultiplierImpl.meth_RDY_getV, hbusy, hdone]
  have hstepV := semF_vis (P := (pol .high .low).toTwoLevelPolicy) (init := idleI) hget
  obtain ⟨b₃, ⟨c₃, c₄, hτ₃, hs₃, -⟩, -⟩ := (hR _ _ hR₂ _).1 _ hstepV
  obtain ⟨r, hr1, hir⟩ : ∃ r, r ≠ 1 ∧ mulInv r c₃ := by
    obtain ⟨r, hr, hi⟩ := hInv₂
    exact ⟨r, hr, mulInv_star (semFAt_tauStar_rules polF_noHigh hτ₃) hi⟩
  -- the answer on the right returns `r`
  obtain ⟨l₀, hl, hs', -⟩ := semFAt_inv hs₃
  cases l₀ with
  | τ => exact absurd hl.symm (polF_noHigh _)
  | vis e =>
    have hm := Module.oraat_vis_iff.mp hs'
    have hn := name_eq_of_projectF hl
    obtain ⟨n, fp⟩ := e
    cases n with
    | put => cases hn
    | getA => cases hn
    | getV =>
      obtain ⟨v, hact, rfl, hrdy⟩ := hm
      have hv : c₃.prod = v := congrArg (fun r => r.avValue_) hact
      have hready : c₃.busy = true ∧ c₃.step = ReachingStar.MultiplierImpl.width := by
        unfold ReachingStar.MultiplierImpl.meth_RDY_getV at hrdy
        split at hrdy
        · assumption
        · simp at hrdy
      have hvr : v = r := hv.symm.trans (mulInv_done hir hready.2)
      have hv1 : v = 1 := (getV_inj hl).trans hprod
      exact hr1 (hvr.symm.trans hv1)

/-- Step 3 for `multPolicy` itself.

Proof: `multPolicy_eq`, then `mult_not_FNI`. -/
theorem mult_not_FNI_multPolicy :
    ¬ FNI ({ toTwoLevelPolicy := multPolicy, g := gIdx .high .low } :
      IndexedPolicy (Canon .high .low) Method) ImplModule idleI := by
  rw [multPolicy_eq]
  exact mult_not_FNI

end ReachingStar.Bluespec.Multiplier.Taint

end File_MultNotFNI

/-! ## From n levels: the multiplier is not FNI -/

section File_MultPolicyN

/-
Step 3 for n levels: the multiplier's n-level indexed policy, and the multiplier is not FNI.

For an observer `obs`, the multiplier's n-level policy is the policy `pol` of the MultPolicy part
with the levels `lower obs la`, `lower obs lb` (`multNPolicy_view`). So an observer that sees `b`
but not `a` is in the situation of `mult_not_FNI`.

* `MultIdx`, `multNPolicy`: the index types and the n-level indexed policy.
* `multPolicyN_view`, `multNPolicy_view`: what one observer sees.
* `mult_not_FNI_at`, `mult_not_FNIN`: not FNI as soon as one observer sees `b` but not `a`.
-/

open BluespecPrelude
open BluespecVerification
open ReachingStar.Security
open ReachingStar.MultiplierImpl

namespace ReachingStar.Bluespec.Multiplier.Taint

section NLevel

variable {L : Type} [Fintype L] [Lattice L] [OrderBot L] [DecidableLE L]

/-- The view of `obs` of the levels of a footprint given by position.

Arguments:
* `obs`: the observer.
* `fp`: the footprint.
* `l`: the levels by position.
* `r`: the level of the return value.

Proof: Componentwise; `lower_getD` on the arguments. -/
theorem ofList_lower (obs : L) (fp : Footprint) (l : List L) (r : L) :
    (⟨fun i => lower obs ((EventLevels.ofList fp l ⊥ r).args i),
      lower obs (EventLevels.ofList fp l ⊥ r).ret⟩ : EventLevels TwoLevel fp) =
      EventLevels.ofList fp (l.map (lower obs)) .low (lower obs r) := by
  show EventLevels.mk _ _ = EventLevels.mk _ _
  refine congrArg₂ EventLevels.mk ?_ rfl
  funext i
  exact lower_getD obs l _

/-- What `obs` sees of the multiplier's n-level policy is the two-level policy with the levels
`obs` sees.

Proof: By cases on the method; `ofList_lower` and `lower_bot`. -/
theorem multPolicyN_view (la lb obs : L) :
    (multPolicyN la lb).view obs = polF (lower obs la) (lower obs lb) := by
  show TwoLevelPolicy.mk _ = TwoLevelPolicy.mk _
  congr 1
  funext e
  obtain ⟨n, fp⟩ := e
  cases n
  · exact congrArg some ((ofList_lower obs fp [la, lb] ⊥).trans (by rw [lower_bot]; rfl))
  · exact congrArg some ((ofList_lower obs fp [] ⊥).trans (by rw [lower_bot]; rfl))
  · exact congrArg some ((ofList_lower obs fp [] ⊥).trans (by rw [lower_bot]; rfl))

/-- The indices of the observer `obs`: the pairs of operands that are `0` at the positions `obs`
sees.

Arguments:
* `la`, `lb`: the levels of `put`'s operands.
* `obs`: the observer. -/
abbrev MultIdx (la lb obs : L) : Type := Canon (lower obs la) (lower obs lb)

instance (la lb obs : L) : Zero (MultIdx la lb obs) :=
  inferInstanceAs (Zero (Canon (lower obs la) (lower obs lb)))

/-- The multiplier's n-level indexed policy: `multPolicyN la lb`, and for each observer the
encoding of the operands it does not see.

Arguments:
* `la`, `lb`: the levels of `put`'s operands. -/
noncomputable def multNPolicy (la lb : L) : NPolicy L (MultIdx la lb) Method where
  P := multPolicyN la lb
  g := fun obs => gIdx (lower obs la) (lower obs lb)

/-- What `obs` sees of the multiplier's n-level indexed policy is `pol` with the levels `obs` sees.

Proof: `multPolicyN_view`; the encodings are equal by definition. -/
theorem multNPolicy_view (la lb obs : L) :
    (multNPolicy la lb).view obs = pol (lower obs la) (lower obs lb) :=
  congrArg₂ IndexedPolicy.mk (multPolicyN_view la lb obs) rfl

/-- `obs` sees `b` but not `a` exactly when its view of the levels is `(high, low)`.

Proof: `lower_eq_low`. -/
theorem lower_high_low {la lb obs : L} (ha : ¬ la ≤ obs) (hb : lb ≤ obs) :
    lower obs la = .high ∧ lower obs lb = .low := by
  refine ⟨?_, lower_eq_low.mpr hb⟩
  unfold lower
  simp [ha]

/-- Step 3, one observer: an observer that sees `b` but not `a` tells two values of `a` apart.

Proof: Its view is `pol .high .low` (`multNPolicy_view`, `lower_high_low`); `mult_not_FNI`. -/
theorem mult_not_FNI_at (la lb obs : L) (ha : ¬ la ≤ obs) (hb : lb ≤ obs) :
    ¬ FNI ((multNPolicy la lb).view obs) ImplModule idleI := by
  rw [multNPolicy_view]
  have key : ∀ l0 l1 : TwoLevel, l0 = .high → l1 = .low → ¬ FNI (pol l0 l1) ImplModule idleI := by
    rintro l0 l1 rfl rfl
    exact mult_not_FNI
  exact key _ _ (lower_high_low ha hb).1 (lower_high_low ha hb).2

/-- Step 3 for n levels: if some observer sees `b` but not `a`, the multiplier is not FNI.

Proof: `mult_not_FNI_at` for that observer. -/
theorem mult_not_FNIN (la lb obs : L) (ha : ¬ la ≤ obs) (hb : lb ≤ obs) :
    ¬ FNIN (multNPolicy la lb) ImplModule idleI :=
  fun h => mult_not_FNI_at la lb obs ha hb (h obs)

end NLevel

end ReachingStar.Bluespec.Multiplier.Taint

end File_MultPolicyN

-- =================================================================================================
/-! # Step 4. Functional taint implies FNI -/
-- =================================================================================================

/-! ## From Taint.lean, second half: taint soundness -/

section File_TaintSound

open BluespecPrelude
open BluespecVerification
open ReachingStar.Security
open ReachingStar.MultiplierImpl

namespace ReachingStar.Bluespec.Multiplier.Taint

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

end File_TaintSound

/-! ## From TaintFNI.lean -/

section File_TaintFNI

/-
Step 4: the taint implies FNI, for the definitions of `NFI.lean`.

`Taint.taint_implies_FNI` compares `ImplOf val` with `overwrite (fix lv d1 d2) (ImplOf val)` by two
module simulations. Two simulations do not make a bisimulation, so this file goes to the LTSs of
`NFI.lean` directly. The relation is the same as in `Taint.lean`:

  `taintRel lv s s' := ∃ t, ShadowReach lv t ∧ lowEq t s s'`.

It is a strong bisimulation between `⟦M⟧^P` and `⟦M⟧^{P_i}` (every step is matched by exactly one
step with the same label), for every index `i`. Hence:
* `taint_TFNI`: timing-sensitive FNI (`TFNI`, strong bisimilarity), the property of step 6;
* `taint_FNI`: FNI of `NFI.lean` (Definition 3), since strong bisimilarity implies weak;
* `taint_NFI`: `NFI` of `NFI.lean`, through `FNI_iff_NFI` with the overwriting `fix`.

The proof is written once for any projection `pr` of the labels that only looks at the low
arguments of `put` (`taint_bisim_with`). Step 4 uses `pr = ↓F_P`; step 6 uses `pr = ↓T_P`.
-/

open BluespecPrelude
open BluespecVerification
open ReachingStar.Security
open ReachingStar.MultiplierImpl

namespace ReachingStar.Security

open ReachingStar.Bluespec

/-! ## Projected semantics for any projection -/

section With

variable {R M I : Type} [Zero I]

/-- `⟦M⟧_ORAAT` with every label passed through `pr`. `semF` and `semT` are the cases `↓F_P` and
`↓T_P`.

Arguments:
* `pr`: the projection of labels.
* `m`: the module.
* `init`: the initial state. -/
noncomputable def semWith (pr : LTSLabel (Label M) → LTSLabel (Label M)) (m : Bluespec.Module R M)
    (init : m.State) : LTS m.State (LTSLabel (Label M)) :=
  (m.oraat init).map pr

/-- `⟦M⟧^{P_i}_ORAAT` with labels passed through `pr`: the transitions of `⟦M⟧_ORAAT` that pass the
filter of index `i`. `semFAt` is the case `↓F_P`.

Arguments:
* `P`: the policy, for the filter.
* `pr`: the projection of labels.
* `g`: the encoding of high inputs.
* `i`: the index.
* `m`: the module.
* `init`: the initial state. -/
noncomputable def semAtWith (P : TwoLevelPolicy M) (pr : LTSLabel (Label M) → LTSLabel (Label M))
    (g : Label M → I) (i : I) (m : Bluespec.Module R M) (init : m.State) :
    LTS m.State (LTSLabel (Label M)) where
  T := {t | ∃ l, pr l = t.2.1 ∧ (m.oraat init).Step t.1 l t.2.2 ∧ (P.low l ∨ P.idxL g l = i)}
  I := init

/-- `semF` is `semWith ↓F_P`.

Proof: By definition. -/
theorem semF_eq_semWith (P : TwoLevelPolicy M) (m : Bluespec.Module R M) (init : m.State) :
    P.semF m init = semWith P.projectF m init :=
  rfl

/-- `semFAt` is `semAtWith ↓F_P`.

Proof: By definition. -/
theorem semFAt_eq_semAtWith (P : TwoLevelPolicy M) (g : Label M → I) (i : I) (m : Bluespec.Module R M)
    (init : m.State) : P.semFAt g i m init = semAtWith P P.projectF g i m init :=
  rfl

variable {P : TwoLevelPolicy M} {pr : LTSLabel (Label M) → LTSLabel (Label M)} {m : Bluespec.Module R M}
  {init s s' : m.State}

/-- A step of `semWith pr` comes from a step of `⟦M⟧_ORAAT`.

Proof: By definition. -/
theorem semWith_inv {l : LTSLabel (Label M)} (h : (semWith pr m init).Step s l s') :
    ∃ l₀, pr l₀ = l ∧ (m.oraat init).Step s l₀ s' :=
  h

/-- A step of `⟦M⟧_ORAAT` is a step of `semWith pr`.

Proof: By definition. -/
theorem semWith_mk {l₀ : LTSLabel (Label M)} (h : (m.oraat init).Step s l₀ s') :
    (semWith pr m init).Step s (pr l₀) s' :=
  ⟨l₀, rfl, h⟩

/-- A step of `semAtWith` comes from a step of `⟦M⟧_ORAAT` that passes the filter.

Proof: By definition. -/
theorem semAtWith_inv {g : Label M → I} {i : I} {l : LTSLabel (Label M)}
    (h : (semAtWith P pr g i m init).Step s l s') :
    ∃ l₀, pr l₀ = l ∧ (m.oraat init).Step s l₀ s' ∧ (P.low l₀ ∨ P.idxL g l₀ = i) :=
  h

/-- A step of `⟦M⟧_ORAAT` that passes the filter is a step of `semAtWith`.

Proof: By definition. -/
theorem semAtWith_mk {g : Label M → I} {i : I} {l₀ : LTSLabel (Label M)}
    (h : (m.oraat init).Step s l₀ s') (hk : P.low l₀ ∨ P.idxL g l₀ = i) :
    (semAtWith P pr g i m init).Step s (pr l₀) s' :=
  ⟨l₀, rfl, h, hk⟩

end With

/-! ## Strong and weak bisimilarity -/

/-- A bisimulation relation is a weak bisimulation relation.

Arguments:
* `h`: the bisimulation relation.

Proof: A step is a weak step (`WeakStep.of_step`). -/
theorem LTS.IsBisimRel.toWeak {Sa Sb E : Type _} {A : LTS Sa (LTSLabel E)}
    {B : LTS Sb (LTSLabel E)} {R : Sa → Sb → Prop} (h : LTS.IsBisimRel A B R) :
    LTS.IsWeakBisimRel A B R := by
  intro a b hab l
  obtain ⟨h₁, h₂⟩ := h a b hab l
  refine ⟨fun a' ha => ?_, fun b' hb => ?_⟩
  · obtain ⟨b', hb, hr⟩ := h₁ a' ha
    exact ⟨b', LTS.WeakStep.of_step hb, hr⟩
  · obtain ⟨a', ha, hr⟩ := h₂ b' hb
    exact ⟨a', LTS.WeakStep.of_step ha, hr⟩

/-- Strongly bisimilar LTSs are weakly bisimilar: `A ∼ B → A ≈ B`.

Arguments:
* `h`: `A ∼ B`.

Proof: The same relation, by `IsBisimRel.toWeak`. -/
theorem LTS.StronglyBisimilar.toWeak {Sa Sb E : Type _} {A : LTS Sa (LTSLabel E)}
    {B : LTS Sb (LTSLabel E)} (h : LTS.StronglyBisimilar A B) : LTS.WeaklyBisimilar A B := by
  obtain ⟨R, hR, hI⟩ := h
  exact ⟨R, hR.toWeak, hI⟩

/-! ## Timing-sensitive FNI -/

/-- Timing-sensitive functional non-interference: as `FNI`, with strong bisimilarity, so every
rule step must be matched by exactly one rule step.

Arguments:
* `P`: the policy, with its encoding of high inputs.
* `m`: the module.
* `init`: the initial state. -/
noncomputable def TFNI {R I M : Type} [Zero I] (P : IndexedPolicy I M) (m : Bluespec.Module R M)
    (init : m.State) : Prop :=
  ∀ i : I, LTS.StronglyBisimilar (P.semF m init) (P.semFAt P.g i m init)

/-- `TFNI` implies `FNI`.

Arguments:
* `h`: `TFNI`.

Proof: `StronglyBisimilar.toWeak` for every index. -/
theorem TFNI.toFNI {R I M : Type} [Zero I] {P : IndexedPolicy I M} {m : Bluespec.Module R M}
    {init : m.State} (h : TFNI P m init) : FNI P m init :=
  fun i => (h i).toWeak

/-- FNI is preserved by equality of modules (and of their initial states).

Arguments:
* `h`: the modules are equal.
* `hi`: the initial states are equal.
* `hF`: FNI of the first.

Proof: Substitute. -/
theorem FNI_transport {R I M : Type} [Zero I] {P : IndexedPolicy I M} {m m' : Bluespec.Module R M}
    (h : m = m') {init : m.State} {init' : m'.State} (hi : HEq init init')
    (hF : FNI P m init) : FNI P m' init' := by
  subst h
  have he := eq_of_heq hi
  subst he
  exact hF

end ReachingStar.Security

namespace ReachingStar.Bluespec.Multiplier.Taint

/-! ## The lock-step relation is a bisimulation -/

/-- Low-equivalence is symmetric.

Arguments:
* `h`: `s` and `s'` are low-equivalent.

Proof: Each field equation is symmetric. -/
theorem lowEq_symm {t : Shadow} {s s' : State} (h : lowEq t s s') : lowEq t s' s := by
  obtain ⟨eA, eB, eP, eC, eS, eU⟩ := h
  exact ⟨fun h => (eA h).symm, fun h => (eB h).symm, fun h => (eP h).symm,
    fun h => (eC h).symm, fun h => (eS h).symm, fun h => (eU h).symm⟩

/-- The relation of the proof: the two states are low-equivalent under some shadow the taint can
reach.

Arguments:
* `lv`: the levels of the arguments of `put`.
* `s`, `s'`: the two states. -/
def taintRel (lv : List TwoLevel) (s s' : State) : Prop :=
  ∃ t, ShadowReach lv t ∧ lowEq t s s'

/-- `put` with its high arguments overwritten by any index is `put` with arguments that agree on
the low positions.

Proof: `ow` keeps the argument at a low position. -/
theorem ow_low {l : TwoLevel} {d x : Word} (h : l = .low) : x = ow l d x := by
  subst h
  rfl

/-- If no shadow the taint can reach leaks, `taintRel` is a strong bisimulation between
`⟦ImplOf val⟧` and `⟦ImplOf val⟧_i` for every index `i`, with labels projected by any `pr` that
only depends on the low arguments of `put`.

Arguments:
* `pr`: the projection of labels.
* `hput`: `pr` only depends on the low arguments of `put`.
* `hval`: `vLevel` is a sound level for the value `getV` returns.
* `hsafe`: no reachable shadow leaks.
* `i`: the index.

Proof: Take states `s`, `s'` low-equivalent under a reachable shadow `t`.
* A rule step of either side is matched by the same rule on the other (`unwind_rule`).
* A `put` of `⟦M⟧` is matched by `put` with its high arguments replaced by those of `i`, which
  passes the filter (`filter_put_ow`) and has the same projection (`hput`); the new states are
  low-equivalent (`unwind_put`). A `put` of `⟦M⟧_i` is matched by the same `put`.
* `getA` and `getV` are matched by themselves (`unwind_getA`, `unwind_getV`); they are low, so they
  pass the filter. -/
theorem taint_bisim_with {l0 l1 : TwoLevel} (pr : LTSLabel (Label Method) → LTSLabel (Label Method))
    (hput : ∀ (a b a' b' : Word) (v : unit_), (l0 = .low → a = a') → (l1 = .low → b = b') →
      pr (.vis ⟨.put, Footprint.arg2 a b v⟩) = pr (.vis ⟨.put, Footprint.arg2 a' b' v⟩))
    {val : State → Nat} {vLevel : Shadow → TwoLevel} (hval : ValSound val vLevel)
    (hsafe : ∀ t, ShadowReach [l0, l1] t → NoLeak vLevel t) (i : Canon l0 l1) :
    LTS.IsBisimRel (semWith pr (ImplOf val) idleI)
      (semAtWith (pol l0 l1).toTwoLevelPolicy pr (pol l0 l1).g i (ImplOf val) idleI)
      (taintRel [l0, l1]) := by
  rintro s s' ⟨t, ht, hlow⟩ l
  have hc := ctrl_low hsafe ht
  obtain ⟨hgb, hgs, hgv⟩ := noLeak_parts (hsafe t ht)
  constructor
  -- a step of `⟦M⟧`
  · intro s₁ hst
    obtain ⟨l₀, hl, hs⟩ := semWith_inv hst
    subst hl
    cases l₀ with
    | τ =>
      obtain ⟨r, s₁', hr', hlow'⟩ := unwind_rule hc hlow (Module.oraat_tau_iff.mp hs)
      exact ⟨s₁', semAtWith_mk (Module.oraat_tau_iff.mpr hr') (.inl trivial),
        taintRule r t, .rule r ht, hlow'⟩
    | vis e =>
      have hm := Module.oraat_vis_iff.mp hs
      obtain ⟨n, fp⟩ := e
      cases n with
      | put =>
        obtain ⟨a, b, v, hact, rfl, hrdy⟩ := hm
        have hs₁ : s₁ = init_state a b := (congrArg (fun r => r.avAction_) hact).symm
        subst hs₁
        cases v
        have hm' : (ImplOf val).getMethod s'
            ⟨.put, Footprint.arg2 (ow l0 i.val.1 a) (ow l1 i.val.2 b) Unit_⟩
            (init_state (ow l0 i.val.1 a) (ow l1 i.val.2 b)) :=
          ⟨ow l0 i.val.1 a, ow l1 i.val.2 b, Unit_, rfl, rfl,
            rdy_put_transfer (lowEq_busy hlow hgb) hrdy⟩
        refine ⟨init_state (ow l0 i.val.1 a) (ow l1 i.val.2 b), ?_,
          (taint_put [l0, l1] t).2, .meth .put ht, ?_⟩
        · rw [hput a b (ow l0 i.val.1 a) (ow l1 i.val.2 b) Unit_ ow_low ow_low]
          exact semAtWith_mk (Module.oraat_vis_iff.mpr hm') (filter_put_ow i a b Unit_)
        · exact unwind_put (fun hl => ow_low (l := l0) hl) (fun hl => ow_low (l := l1) hl)
      | getA =>
        obtain ⟨s₁', hj, hlow'⟩ := unwind_getA hgb hgs hlow hm
        exact ⟨s₁', semAtWith_mk (Module.oraat_vis_iff.mpr hj) (.inl (isLow_getA fp)),
          (taint_getA t).2, .meth .getA ht, hlow'⟩
      | getV =>
        obtain ⟨s₁', hj, hlow'⟩ := unwind_getV hval hc hgv hlow hm
        exact ⟨s₁', semAtWith_mk (Module.oraat_vis_iff.mpr hj) (.inl (isLow_getV fp)),
          t, ht, hlow'⟩
  -- a step of `⟦M⟧_i`
  · intro s₁' hst
    obtain ⟨l₀, hl, hs, -⟩ := semAtWith_inv hst
    subst hl
    cases l₀ with
    | τ =>
      obtain ⟨r, s₁, hr', hlow'⟩ :=
        unwind_rule (val := val) hc (lowEq_symm hlow) (Module.oraat_tau_iff.mp hs)
      exact ⟨s₁, semWith_mk (Module.oraat_tau_iff.mpr hr'), taintRule r t, .rule r ht,
        lowEq_symm hlow'⟩
    | vis e =>
      have hm := Module.oraat_vis_iff.mp hs
      obtain ⟨n, fp⟩ := e
      cases n with
      | put =>
        obtain ⟨a, b, v, hact, rfl, hrdy⟩ := hm
        have hs₁ : s₁' = init_state a b := (congrArg (fun r => r.avAction_) hact).symm
        subst hs₁
        cases v
        have hm' : (ImplOf val).getMethod s ⟨.put, Footprint.arg2 a b Unit_⟩ (init_state a b) :=
          ⟨a, b, Unit_, rfl, rfl, rdy_put_transfer (lowEq_busy hlow hgb).symm hrdy⟩
        exact ⟨init_state a b, semWith_mk (Module.oraat_vis_iff.mpr hm'),
          (taint_put [l0, l1] t).2, .meth .put ht, lowEq_refl⟩
      | getA =>
        obtain ⟨s₁, hj, hlow'⟩ := unwind_getA hgb hgs (lowEq_symm hlow) hm
        exact ⟨s₁, semWith_mk (Module.oraat_vis_iff.mpr hj), (taint_getA t).2, .meth .getA ht,
          lowEq_symm hlow'⟩
      | getV =>
        obtain ⟨s₁, hj, hlow'⟩ := unwind_getV hval hc hgv (lowEq_symm hlow) hm
        exact ⟨s₁, semWith_mk (Module.oraat_vis_iff.mpr hj), t, ht, lowEq_symm hlow'⟩

/-! ## Step 4 -/

/-- If no shadow the taint can reach leaks, `ImplOf val` is timing-sensitive FNI.

Proof: `taint_bisim_with` with `↓F_P` (`projectF_put_congr`); the initial states are related by
the all-low shadow. -/
theorem taint_TFNI (l0 l1 : TwoLevel) (val : State → Nat) (vLevel : Shadow → TwoLevel)
    (hval : ValSound val vLevel) (hsafe : ∀ t, ShadowReach [l0, l1] t → NoLeak vLevel t) :
    TFNI (pol l0 l1) (ImplOf val) idleI := fun i =>
  ⟨taintRel [l0, l1],
    taint_bisim_with (pol l0 l1).toTwoLevelPolicy.projectF
      (fun _ _ _ _ v ha hb => projectF_put_congr v ha hb) hval hsafe i,
    lowShadow, .init, lowEq_refl⟩

/-- Step 4: if no shadow the taint can reach leaks, `ImplOf val` is FNI (Definition 3 of
`NFI.lean`).

Proof: `taint_TFNI`, then `TFNI.toFNI`. -/
theorem taint_FNI (l0 l1 : TwoLevel) (val : State → Nat) (vLevel : Shadow → TwoLevel)
    (hval : ValSound val vLevel) (hsafe : ∀ t, ShadowReach [l0, l1] t → NoLeak vLevel t) :
    FNI (pol l0 l1) (ImplOf val) idleI :=
  (taint_TFNI l0 l1 val vLevel hval hsafe).toFNI

/-- Step 4 for the multiplier.

Proof: `taint_FNI` for `ImplOf (·.prod)`, which is `ImplModule` (`implOf_prod`). -/
theorem taint_FNI_mult (l0 l1 : TwoLevel)
    (hsafe : ∀ t, ShadowReach [l0, l1] t → NoLeak prodLevel t) :
    FNI (pol l0 l1) ImplModule idleI :=
  FNI_transport implOf_prod HEq.rfl (taint_FNI l0 l1 (fun s => s.prod) prodLevel prod_sound hsafe)

/-- Contrapositive: if the multiplier is not FNI, the taint reports a leak.

Proof: By contradiction with `taint_FNI_mult`. -/
theorem leak_of_not_FNI_LTS (l0 l1 : TwoLevel) (h : ¬ FNI (pol l0 l1) ImplModule idleI) :
    ∃ t, ShadowReach [l0, l1] t ∧ ¬ NoLeak prodLevel t :=
  Classical.byContradiction fun hall =>
    h (taint_FNI_mult l0 l1 (fun t ht => Classical.byContradiction fun hn => hall ⟨t, ht, hn⟩))

/-- Steps 3 and 4 together: with `a` secret, the taint must report a leak, since the multiplier is
not FNI.

Proof: `leak_of_not_FNI_LTS` with `mult_not_FNI`. -/
theorem mult_secret_a_leaks : ∃ t, ShadowReach [.high, .low] t ∧ ¬ NoLeak prodLevel t :=
  leak_of_not_FNI_LTS .high .low mult_not_FNI

/-- The leak, computed: after `put` and one `mulStep`, `step_S` is high, so the guard of `getV`
depends on `a` (the number of steps is `a`-dependent: `mulStepFast` when `a = 0`).

Proof: Compute the shadow. -/
theorem mult_secret_a_leaks' : ∃ t, ShadowReach [.high, .low] t ∧ ¬ NoLeak prodLevel t :=
  ⟨_, .rule .mulStep (.meth .put .init), fun h => absurd (noLeak_parts h).2.1 (by decide)⟩

/-- `ConstantModule` with `b` secret is FNI and timing-sensitive FNI, and the taint proves it.

Proof: `taint_TFNI` with `inv_secret_b` and `noLeak_of_inv`. -/
theorem const_TFNI_secret_b : TFNI (pol .low .high) ConstImpl idleI :=
  taint_TFNI .low .high (fun _ => 0) constLevel const_sound
    (fun _ ht => noLeak_of_inv (inv_secret_b ht))

/-- `ConstantModule` with `b` secret is FNI.

Proof: `const_TFNI_secret_b`. -/
theorem const_FNI_secret_b_LTS : FNI (pol .low .high) ConstImpl idleI :=
  const_TFNI_secret_b.toFNI

/-! ## NFI, through `FNI_iff_NFI` -/

/-- Overwriting the high argument by the index of the same high argument changes nothing.

Proof: By cases on the level. -/
theorem ow_keep (l : TwoLevel) (x : Word) : ow l (keep l x) x = x := by
  cases l <;> rfl

/-- `fix` with the words of index `i` is a well-behaved overwriting at `i` (`Fixes` of `NFI.lean`).

Arguments:
* `val`: the value `getV` returns.
* `i`: the index.

Proof:
* The overwritten `put` has the same projection (`projectF_put_congr`) and passes the filter
  (`filter_put_ow`); other labels are unchanged and low.
* A real `put` that passes the filter already has the high arguments of `i` (`idx_put`), so it runs
  as itself (`ow_keep`); with no high level, `ow` is the identity. -/
theorem fixes_fix {l0 l1 : TwoLevel} (val : State → Nat) (i : Canon l0 l1) :
    Fixes (pol l0 l1) i (ImplOf val) (fix [l0, l1] i.val.1 i.val.2) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro e e' (⟨a, b, v, rfl, rfl⟩ | ⟨-, rfl⟩)
    · exact (projectF_put_congr v ow_low ow_low).symm
    · rfl
  · rintro e e' (⟨a, b, v, rfl, rfl⟩ | ⟨hne, rfl⟩)
    · exact filter_put_ow i a b v
    · obtain ⟨n, fp⟩ := e
      cases n with
      | put => exact absurd rfl hne
      | getA => exact .inl (isLow_getA fp)
      | getV => exact .inl (isLow_getV fp)
  · rintro ⟨n, fp⟩ hreal hk
    cases n with
    | put =>
      obtain ⟨s, s', a, b, v, -, rfl, -⟩ := hreal
      refine .inl ⟨a, b, v, rfl, ?_⟩
      by_cases hh : l0 = .high ∨ l1 = .high
      · rcases hk with hlow | hidx
        · exact absurd hlow (not_isLow_put hh a b v)
        · rw [idx_put hh] at hidx
          subst hidx
          show (⟨.put, Footprint.arg2 a b v⟩ : Label Method) =
            ⟨.put, Footprint.arg2 (ow l0 (keep l0 a) a) (ow l1 (keep l1 b) b) v⟩
          rw [ow_keep, ow_keep]
      · have h0 : l0 = .low := by
          cases l0
          · rfl
          · exact absurd (.inl rfl) hh
        have h1 : l1 = .low := by
          cases l1
          · rfl
          · exact absurd (.inr rfl) hh
        subst h0
        subst h1
        rfl
    | getA => exact .inr ⟨fun h => by cases h, rfl⟩
    | getV => exact .inr ⟨fun h => by cases h, rfl⟩

/-- Step 4 for `NFI` of `NFI.lean`: if no shadow the taint can reach leaks, overwriting the high
inputs of `ImplOf val` cannot be seen through the policy.

Proof: `FNI_iff_NFI`, with `fixes_fix` at every index, and `taint_FNI`. -/
theorem taint_NFI (l0 l1 : TwoLevel) (val : State → Nat) (vLevel : Shadow → TwoLevel)
    (hval : ValSound val vLevel) (hsafe : ∀ t, ShadowReach [l0, l1] t → NoLeak vLevel t) :
    NFI (pol l0 l1) (ImplOf val) idleI :=
  (FNI_iff_NFI (pol l0 l1) (ImplOf val) idleI (fun i => ⟨_, fixes_fix val i⟩)).mp
    (taint_FNI l0 l1 val vLevel hval hsafe)

/-- Step 3 for `NFI`: with `a` secret, the multiplier is not NFI either.

Proof: `FNI_iff_NFI` (with `fixes_fix` for `ImplOf (·.prod)`, which is `ImplModule`) and
`mult_not_FNI`. -/
theorem mult_not_NFI : ¬ NFI (pol .high .low) ImplModule idleI := by
  intro h
  have hr : ∀ i, ∃ r, Fixes (pol .high .low) i ImplModule r := by
    intro i
    refine ⟨fix [.high, .low] i.val.1 i.val.2, ?_⟩
    rw [← implOf_prod]
    exact fixes_fix (fun s => s.prod) i
  exact mult_not_FNI ((FNI_iff_NFI (pol .high .low) ImplModule idleI hr).mpr h)

end ReachingStar.Bluespec.Multiplier.Taint

end File_TaintFNI

/-! ## From FixScratch.lean -/

section File_FixScratch

open ReachingStar.Security
open BluespecPrelude
open ReachingStar.MultiplierImpl
open ReachingStar.Bluespec.Multiplier (ImplModule)

namespace ReachingStar.Security.FixScratch

/-- A shadow State  one security level per field. -/
structure State_Security_Level where
  a_L : TwoLevel
  b_L : TwoLevel
  prod_L : TwoLevel
  carry_L : TwoLevel
  step_L : TwoLevel
  busy_L : TwoLevel


def rule_mulStepFast_State (s : State_Security_Level) : State_Security_Level :=
  let guard_L := s.busy_L ⊔ s.a_L ⊔ s.step_L
  { s with prod_L := s.a_L ⊔ guard_L, step_L := guard_L }

def rule_mulStep_State (s : State_Security_Level) : State_Security_Level :=
  let guard_L := s.busy_L ⊔ s.a_L ⊔ s.step_L
  { s with
      b_L     := s.b_L ⊔ guard_L
      prod_L  := s.a_L ⊔ s.b_L ⊔ s.carry_L ⊔ s.prod_L ⊔ guard_L
      carry_L := s.a_L ⊔ s.b_L ⊔ s.carry_L ⊔ guard_L
      step_L  := s.step_L ⊔ guard_L }

def meth_put_State (s : State_Security_Level) (v1_L v2_L : TwoLevel) : State_Security_Level :=
  let guard_L := s.busy_L
  { a_L := v1_L ⊔ guard_L, b_L := v2_L ⊔ guard_L,
    prod_L := guard_L, carry_L := guard_L, step_L := guard_L, busy_L := guard_L }

def meth_getV_State (s : State_Security_Level) : TwoLevel × State_Security_Level :=
  let guard_L := s.busy_L ⊔ s.step_L
  (s.prod_L ⊔ guard_L, s)

def meth_getA_State (s : State_Security_Level) : State_Security_Level :=
  let guard_L := s.busy_L ⊔ s.step_L
  { s with busy_L := guard_L }

-- A config is a State combined with a State_Security_Level 
abbrev Config := State × State_Security_Level

def call_mulStep (c : Config) : Config :=
  let (fired, s') := rule_mulStep c.1
  ite_bsv fired (s', rule_mulStep_State c.2) c

def call_mulStepFast (c : Config) : Config :=
  let (fired, s') := rule_mulStepFast c.1
  ite_bsv fired (s', rule_mulStepFast_State c.2) c

def call : ReachingStar.Bluespec.Multiplier.Rule → Config → Config
  | .mulStep     => call_mulStep
  | .mulStepFast => call_mulStepFast

def call_put (c : Config) (v1 v2 : BitVec width) (v1_L v2_L : TwoLevel) : Config :=
  ((meth_put c.1 v1 v2).avAction_, meth_put_State c.2 v1_L v2_L)

def call_getA (c : Config) : Config :=
  ((meth_getA c.1).avAction_, meth_getA_State c.2)

def getV_obs (c : Config) : Nat × TwoLevel :=
  ((meth_getV c.1).avValue_, (meth_getV_State c.2).1)


def init_State_level : State_Security_Level :=
  { a_L := .low, b_L := .low, prod_L := .low, carry_L := .low, step_L := .low, busy_L := .low }

def start : Config :=
  (def_state, init_State_level)

def callEnabled (c : Config) : Config := call_mulStep (call_mulStepFast c)

/-- hacky way to run the rules mutliples times  -/
def settle (c : Config) : Config := (callEnabled)^[width + 1] c



def multRule : ReachingStar.Bluespec.Multiplier.Method → Option (List TwoLevel × TwoLevel)
  | .put  => some ([.high, .low], .high)   -- put's result is high, but should still be low
  | .getA => some ([], .low)
  | .getV => some ([], .low)

noncomputable def multPolicy : TwoLevelPolicy ReachingStar.Bluespec.Multiplier.Method :=
  ImplModule.twoLevelPolicy multRule


-- helper to prevent copypaste and have the security policy directly wired into the taint tracking logic
def putArgLevels : List TwoLevel := ((multRule .put).getD ([], .low)).1

/-- The session, with `put`'s operand levels taken from the policy instead of hardcoded. -/
def programP (v1 v2 : BitVec width) : (Nat × TwoLevel) × Config :=
  let c   := call_put start v1 v2 (putArgLevels.getD 0 .low) (putArgLevels.getD 1 .low)
  let c   := settle c
  let out := getV_obs c
  (out, call_getA c)


--according to the previous policy the output is always tainted 
example : (programP (3 : BitVec width) 4).1 = (12, .high) := by native_decide
example : (programP (3 : BitVec width) 0).1 = (0,  .high) := by native_decide
example : (programP (0 : BitVec width) 3).1 = (0,  .high) := by native_decide


/-! ## NFI implies untainted -/

/-- The idle state, the initial state of `mult_not_NFI` (`idleI` is private in `Multiplier`). -/
def idle : State :=
  { a := 0, b := 0, prod := 0, carry := 0, step := 0, busy := false }

/-- The taint tracking says the `getV` result is low for every operands of `put`. -/
def untainted : Prop := ∀ v1 v2 : BitVec width, (programP v1 v2).1.2 = .low

open ReachingStar.Bluespec.Multiplier.Taint (pol mult_not_NFI) in
/-- NFI implies untainted.

Proof: the multiplier is not NFI (`mult_not_NFI`), so the implication holds vacuously. -/
theorem NFI_implies_untainted : NFI (pol .high .low) ImplModule idle → untainted :=
  fun h => absurd h mult_not_NFI

/-- The multiplier is tainted: `put(3, 4)` gives a high `getV`. -/
theorem not_untainted : ¬ untainted := fun h => by
  have h34 := h 3 4
  have : (programP (3 : BitVec width) 4).1.2 = .high := by native_decide
  rw [this] at h34
  exact absurd h34 (by decide)

open ReachingStar.Bluespec.Multiplier.Taint (pol) in
/-- The converse also holds, again vacuously, since the multiplier is tainted. -/
theorem untainted_implies_NFI : untainted → NFI (pol .high .low) ImplModule idle :=
  fun h => absurd h not_untainted

/-! ## Not FNI implies tainted -/

open ReachingStar.Bluespec.Multiplier.Taint (pol) in
/-- Not FNI implies tainted (the contrapositive of "untainted implies FNI").

Proof: the multiplier is tainted (`not_untainted`), so the hypothesis is not needed. -/
theorem not_FNI_implies_tainted : ¬ FNI (pol .high .low) ImplModule idle → ¬ untainted :=
  fun _ => not_untainted

end ReachingStar.Security.FixScratch

end File_FixScratch

/-! ## From n levels: the taint implies FNI -/

section File_TaintSoundN

/-
Step 4 for n levels: the n-level taint implies FNI, for every observer.

For an observer `obs`, two runs sharing an n-level shadow `t` agree on every register whose level
`obs` sees (`lowEqN`). No leak for `obs` means every guard level and the level of the returned value
are `≤ obs` (`NoLeakN`). Every shadow the two-level taint reaches for `obs` is what `obs` sees of a
shadow the n-level taint reaches (`shadowReach_lift`), so the soundness proof of the TaintFNI part
applies to each observer.

* `TFNIN`: timing-sensitive FNI for every observer; `TFNIN.toFNIN`.
* `taint_TFNI_at`, `taint_TFNIN`, `taint_FNIN`, `taint_NFIN`: the taint implies FNI.
* `mult_not_NFIN`, `mult_leaksN`: with an observer that sees `b` but not `a`, the multiplier is not
  NFI, and the taint reports a leak to that observer.
* `ctrl_botN`, `const_safeN`, `const_TFNIN`: with `a` at `⊥`, `ConstantModule` is FNI whatever the
  level of `b`, and the taint proves it.
-/

open BluespecPrelude
open BluespecVerification
open ReachingStar.Security
open ReachingStar.MultiplierImpl

namespace ReachingStar.Security

open ReachingStar.Bluespec

section NLevel

variable {L : Type} [Fintype L] [Lattice L] [OrderBot L] [DecidableLE L]

/-- n-level timing-sensitive FNI: `TFNI` (strong bisimilarity) for every observer.

Arguments:
* `Q`: the n-level policy.
* `m`: the module.
* `init`: the initial state. -/
noncomputable def TFNIN {I : L → Type} [∀ obs, Zero (I obs)] {R M : Type} (Q : NPolicy L I M)
    (m : Bluespec.Module R M) (init : m.State) : Prop :=
  ∀ obs : L, TFNI (Q.view obs) m init

/-- `TFNIN` implies `FNIN`.

Proof: `TFNI.toFNI` for every observer. -/
theorem TFNIN.toFNIN {I : L → Type} [∀ obs, Zero (I obs)] {R M : Type} {Q : NPolicy L I M}
    {m : Bluespec.Module R M} {init : m.State} (h : TFNIN Q m init) : FNIN Q m init :=
  fun obs => (h obs).toFNI

end NLevel

end ReachingStar.Security

namespace ReachingStar.Bluespec.Multiplier.Taint

section NLevel

variable {L : Type} [Fintype L] [Lattice L] [OrderBot L] [DecidableLE L]

/-- `s ≈_{t,obs} s'`: the states agree on every register whose level in `t` the observer `obs`
sees.

Arguments:
* `obs`: the observer.
* `t`: the n-level shadow.
* `s`, `s'`: the two states. -/
def lowEqN (obs : L) (t : ShadowN L) (s s' : State) : Prop :=
  (t.a_S ≤ obs → s.a = s'.a) ∧ (t.b_S ≤ obs → s.b = s'.b) ∧
  (t.prod_S ≤ obs → s.prod = s'.prod) ∧ (t.carry_S ≤ obs → s.carry = s'.carry) ∧
  (t.step_S ≤ obs → s.step = s'.step) ∧ (t.busy_S ≤ obs → s.busy = s'.busy)

/-- `lowEqN` is `lowEq` on the shadow that `obs` sees.

Proof: `lower_eq_low` on every register. -/
theorem lowEqN_iff (obs : L) (t : ShadowN L) (s s' : State) :
    lowEqN obs t s s' ↔ lowEq (t.seenBy obs) s s' := by
  simp only [lowEqN, lowEq, ShadowN.seenBy, lower_eq_low]

/-- The control level: the level of everything that decides which rule fires. -/
def ctrlN (t : ShadowN L) : L := t.busy_S ⊔ t.a_S ⊔ t.step_S

/-- The view of `obs` of the control level is the control level of its view.

Proof: `lower_sup`. -/
theorem seenBy_ctrl (obs : L) (t : ShadowN L) : lower obs (ctrlN t) = ctrl (t.seenBy obs) := by
  simp [ctrlN, ctrl, ShadowN.seenBy, lower_sup]

/-- The n-level shadows the taint can reach, from all-`⊥`, through any rule or method, whether or
not its guard holds. -/
inductive ShadowReachN (lv : List L) : ShadowN L → Prop where
  | init : ShadowReachN lv botShadow
  | rule (r : Rule) {t : ShadowN L} : ShadowReachN lv t → ShadowReachN lv (taintRuleN r t)
  | meth (m : Method) {t : ShadowN L} : ShadowReachN lv t → ShadowReachN lv (taintMethodN lv m t).2

/-- No leak to the observer `obs` at shadow `t`: every method guard and the level `vl t` of the
returned value are `≤ obs`.

Arguments:
* `obs`: the observer.
* `vl`: the level of the value `getV` returns.
* `t`: the shadow. -/
def NoLeakN (obs : L) (vl : ShadowN L → L) (t : ShadowN L) : Prop :=
  (∀ m, guardLevelN m t ≤ obs) ∧ vl t ≤ obs

/-- The level of what `ImplModule`'s `getV` returns. -/
def prodLevelN (t : ShadowN L) : L := t.prod_S ⊔ (t.busy_S ⊔ t.step_S)

/-- The level of what `ConstantModule`'s `getV` returns: only the guard level. -/
def constLevelN (t : ShadowN L) : L := t.busy_S ⊔ t.step_S

/-- The view of `obs` of `prodLevelN` is `prodLevel`.

Proof: `lower_sup`. -/
theorem prodLevelN_seenBy (obs : L) (t : ShadowN L) :
    lower obs (prodLevelN t) = prodLevel (t.seenBy obs) := by
  simp [prodLevelN, prodLevel, ShadowN.seenBy, lower_sup]

/-- The view of `obs` of `constLevelN` is `constLevel`.

Proof: `lower_sup`. -/
theorem constLevelN_seenBy (obs : L) (t : ShadowN L) :
    lower obs (constLevelN t) = constLevel (t.seenBy obs) := by
  simp [constLevelN, constLevel, ShadowN.seenBy, lower_sup]

/-- Every shadow the two-level taint reaches for the levels `obs` sees is what `obs` sees of a
shadow the n-level taint reaches.

Arguments:
* `obs`: the observer.
* `lv`: the n-level operand levels.
* `h`: the two-level shadow is reachable.

Proof: By induction on `ShadowReach`, with `seenBy_bot`, `seenBy_taintRule` and
`seenBy_taintMethod`. -/
theorem shadowReach_lift (obs : L) (lv : List L) {t₂ : Shadow}
    (h : ShadowReach (lv.map (lower obs)) t₂) : ∃ t, ShadowReachN lv t ∧ t.seenBy obs = t₂ := by
  induction h with
  | init => exact ⟨botShadow, .init, seenBy_bot obs⟩
  | rule r _ ih =>
    obtain ⟨t, ht, rfl⟩ := ih
    exact ⟨taintRuleN r t, .rule r ht, seenBy_taintRule obs r t⟩
  | meth m _ ih =>
    obtain ⟨t, ht, rfl⟩ := ih
    exact ⟨(taintMethodN lv m t).2, .meth m ht, (seenBy_taintMethod obs lv m t).2⟩

/-- No leak to `obs` is no leak in the shadow `obs` sees, when the value levels correspond.

Arguments:
* `obs`: the observer.
* `vlN`, `vl`: the n-level and two-level value levels.
* `hvl`: `obs`'s view of `vlN` is `vl`.
* `t`: the shadow.

Proof: `seenBy_guardLevel`, `hvl` and `lower_eq_low`. -/
theorem noLeakN_iff (obs : L) (vlN : ShadowN L → L) (vl : Shadow → TwoLevel)
    (hvl : ∀ t, lower obs (vlN t) = vl (t.seenBy obs)) (t : ShadowN L) :
    NoLeakN obs vlN t ↔ NoLeak vl (t.seenBy obs) := by
  unfold NoLeakN NoLeak
  simp only [← seenBy_guardLevel, ← hvl, lower_eq_low]

/-- Step 4, one observer: if no shadow the n-level taint reaches leaks to `obs`, `obs` cannot tell
the inputs it does not see apart, even by counting rule steps.

Arguments:
* `la`, `lb`: the levels of `put`'s operands.
* `obs`: the observer.
* `val`: the value `getV` returns.
* `vlN`, `vl`: its n-level and two-level levels, with `hvl` relating them for `obs`.
* `hval`: `vl` is a sound level for `val`.
* `hsafe`: no reachable shadow leaks to `obs`.

Proof: `taint_TFNI` for `obs`'s view (`multNPolicy_view`); its reachable shadows lift
(`shadowReach_lift`) and do not leak (`noLeakN_iff`). -/
theorem taint_TFNI_at (la lb obs : L) (val : State → Nat) (vlN : ShadowN L → L)
    (vl : Shadow → TwoLevel) (hvl : ∀ t, lower obs (vlN t) = vl (t.seenBy obs))
    (hval : ValSound val vl) (hsafe : ∀ t, ShadowReachN [la, lb] t → NoLeakN obs vlN t) :
    TFNI ((multNPolicy la lb).view obs) (ImplOf val) idleI := by
  rw [multNPolicy_view]
  refine taint_TFNI (lower obs la) (lower obs lb) val vl hval fun t₂ h₂ => ?_
  obtain ⟨t, ht, rfl⟩ := shadowReach_lift obs [la, lb] h₂
  exact (noLeakN_iff obs vlN vl hvl t).mp (hsafe t ht)

/-- Step 4 for n levels: if no reachable shadow leaks to any observer, `ImplOf val` is
timing-sensitive FNI for every observer.

Proof: `taint_TFNI_at` for every observer. -/
theorem taint_TFNIN (la lb : L) (val : State → Nat) (vlN : ShadowN L → L)
    (vl : Shadow → TwoLevel) (hvl : ∀ obs t, lower obs (vlN t) = vl (t.seenBy obs))
    (hval : ValSound val vl) (hsafe : ∀ obs t, ShadowReachN [la, lb] t → NoLeakN obs vlN t) :
    TFNIN (multNPolicy la lb) (ImplOf val) idleI :=
  fun obs => taint_TFNI_at la lb obs val vlN vl (hvl obs) hval (hsafe obs)

/-- Step 4 for n levels: the taint implies FNI (Definition 3) for every observer.

Proof: `taint_TFNIN`, then `TFNIN.toFNIN`. -/
theorem taint_FNIN (la lb : L) (val : State → Nat) (vlN : ShadowN L → L)
    (vl : Shadow → TwoLevel) (hvl : ∀ obs t, lower obs (vlN t) = vl (t.seenBy obs))
    (hval : ValSound val vl) (hsafe : ∀ obs t, ShadowReachN [la, lb] t → NoLeakN obs vlN t) :
    FNIN (multNPolicy la lb) (ImplOf val) idleI :=
  (taint_TFNIN la lb val vlN vl hvl hval hsafe).toFNIN

/-- Step 4 for n levels, as `NFI`: overwriting the operands an observer does not see changes
nothing it sees.

Proof: `FNIN_iff_NFIN`, with `fixes_fix` for every observer and index, and `taint_FNIN`. -/
theorem taint_NFIN (la lb : L) (val : State → Nat) (vlN : ShadowN L → L)
    (vl : Shadow → TwoLevel) (hvl : ∀ obs t, lower obs (vlN t) = vl (t.seenBy obs))
    (hval : ValSound val vl) (hsafe : ∀ obs t, ShadowReachN [la, lb] t → NoLeakN obs vlN t) :
    NFIN (multNPolicy la lb) (ImplOf val) idleI :=
  (FNIN_iff_NFIN (multNPolicy la lb) (ImplOf val) idleI
    (fun obs i => by rw [multNPolicy_view]; exact ⟨_, fixes_fix val i⟩)).mp
    (taint_FNIN la lb val vlN vl hvl hval hsafe)

/-- Step 4 for the multiplier and n levels.

Proof: `taint_FNIN` for `ImplOf (·.prod)`, which is `ImplModule` (`implOf_prod`). -/
theorem taint_FNIN_mult (la lb : L)
    (hsafe : ∀ obs t, ShadowReachN [la, lb] t → NoLeakN obs prodLevelN t) :
    FNIN (multNPolicy la lb) ImplModule idleI := fun obs =>
  FNI_transport implOf_prod HEq.rfl
    (taint_FNIN la lb (fun s => s.prod) prodLevelN prodLevel prodLevelN_seenBy prod_sound
      hsafe obs)

/-- Step 3 for `NFI` and n levels: an observer that sees `b` but not `a` can tell overwritten
operands apart.

Proof: Its view is `pol .high .low` (`multNPolicy_view`, `lower_high_low`); `mult_not_NFI`. -/
theorem mult_not_NFIN (la lb obs : L) (ha : ¬ la ≤ obs) (hb : lb ≤ obs) :
    ¬ NFIN (multNPolicy la lb) ImplModule idleI := by
  intro h
  have hN := h obs
  rw [multNPolicy_view] at hN
  have key : ∀ l0 l1 : TwoLevel, l0 = .high → l1 = .low → ¬ NFI (pol l0 l1) ImplModule idleI := by
    rintro l0 l1 rfl rfl
    exact mult_not_NFI
  exact key _ _ (lower_high_low ha hb).1 (lower_high_low ha hb).2 hN

/-- Steps 3 and 4 together, n levels: for an observer that sees `b` but not `a`, the taint reports a
leak.

Proof: Otherwise `taint_TFNI_at` makes that observer's view FNI, against `mult_not_FNI_at`. -/
theorem mult_leaksN (la lb obs : L) (ha : ¬ la ≤ obs) (hb : lb ≤ obs) :
    ∃ t, ShadowReachN [la, lb] t ∧ ¬ NoLeakN obs prodLevelN t := by
  refine Classical.byContradiction fun hall => mult_not_FNI_at la lb obs ha hb ?_
  have hsafe : ∀ t, ShadowReachN [la, lb] t → NoLeakN obs prodLevelN t :=
    fun t ht => Classical.byContradiction fun hn => hall ⟨t, ht, hn⟩
  exact FNI_transport implOf_prod HEq.rfl
    (taint_TFNI_at la lb obs (fun s => s.prod) prodLevelN prodLevel (prodLevelN_seenBy obs)
      prod_sound hsafe).toFNI

/-- With `a` at `⊥`, the control registers stay at `⊥`, whatever the level of `b`.

Proof: By induction on `ShadowReachN`: every transformer joins only control levels and `⊥` into
`busy`, `a` and `step`. -/
theorem ctrl_botN {lb : L} {t : ShadowN L} (h : ShadowReachN [⊥, lb] t) :
    t.busy_S = ⊥ ∧ t.a_S = ⊥ ∧ t.step_S = ⊥ := by
  induction h with
  | init => exact ⟨rfl, rfl, rfl⟩
  | rule r _ ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    cases r <;> simp [taintRuleN, taint_mulStepN, taint_mulStepFastN, h1, h2, h3]
  | meth m _ ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    cases m <;> simp [taintMethodN, taint_putN, taint_getAN, taint_getVN, argLevelN, h1, h2, h3]

/-- With `a` at `⊥`, no reachable shadow leaks `ConstantModule`'s result to any observer.

Proof: `ctrl_botN`: the guards and `constLevelN` only read `busy` and `step`, which are `⊥`. -/
theorem const_safeN (lb : L) :
    ∀ obs (t : ShadowN L), ShadowReachN [⊥, lb] t → NoLeakN obs constLevelN t := by
  intro obs t ht
  obtain ⟨h1, -, h3⟩ := ctrl_botN ht
  refine ⟨fun m => ?_, ?_⟩
  · cases m <;> simp [guardLevelN, h1, h3]
  · simp [constLevelN, h1, h3]

/-- `ConstantModule` with `a` at `⊥` is timing-sensitive FNI for every level of `b`, and the
n-level taint proves it. This generalises `const_TFNI_secret_b` to n levels.

Proof: `taint_TFNIN` with `const_safeN`. -/
theorem const_TFNIN (lb : L) : TFNIN (multNPolicy (⊥ : L) lb) ConstImpl idleI :=
  taint_TFNIN ⊥ lb (fun _ => 0) constLevelN constLevel constLevelN_seenBy const_sound
    (const_safeN lb)

end NLevel

end ReachingStar.Bluespec.Multiplier.Taint

end File_TaintSoundN

-- =================================================================================================
/-! # Step 5. On a processor: µASM and hardware-software contracts -/
-- =================================================================================================

/-! ## From MuAsm.lean -/

section File_MuAsm

/-
µASM: the ISA language of Guarnieri, Köpf, Reineke and Vila, "Hardware-Software Contracts for
Secure Speculation" (IEEE S&P 2021, arXiv 2006.03841): syntax (§II-A), architectural semantics
(§II-B), and the four contracts ⟦·⟧^seq_ct, ⟦·⟧^seq_arch, ⟦·⟧^spec_ct, ⟦·⟧^spec_arch (§III-B,
Figures 2 and 3), with Definitions 1 and 2 and Proposition 1.

Lean 4 core only: no Mathlib.

Design choices, where the paper leaves room:
* `pc` is a field of the state, not a register name. Only `jmp` and `beqz` change it, which is what
  the paper's side conditions `x ≠ pc` enforce.
* Data values are natural numbers. `⊥` is only used for code locations (`Loc := Option Nat`):
  `pc = none` means the program has terminated.
* Running past the last instruction terminates the program (`pc := ⊥`), without an observation.
* Booleans are `0` and `1`; `ite c e₁ e₂` is `e₁` when `c ≠ 0`.
* Always-mispredict (`spec`) mode: a speculative path that terminates is rolled back, as in
  Spectector; `spbarr` outside speculation behaves like `skip`.
* Traces are given by the relation `Run`, for terminating runs only, as in the paper. `runN` computes
  traces with a step bound, for tests; `runN_sound` turns its result into a `Run`.
-/

namespace MuAsm

/-! ## Syntax -/

/-- Register names. The program counter is not a register name: see `Arch.pc`. -/
abbrev Reg := Nat

/-- Code locations. `none` is `⊥`: jumping there terminates the program. -/
abbrev Loc := Option Nat

/-- Unary operators `⊖`. -/
inductive UnOp where
  /-- Logical not: `1` if the operand is `0`, else `0`. -/
  | lnot
  deriving DecidableEq, Repr

/-- Binary operators `⊗`. Comparisons return `1` (true) or `0` (false). -/
inductive BinOp where
  | add | sub | mul | div | mod
  | and | or | xor | shl | shr
  | lt | le | eq
  deriving DecidableEq, Repr

/-- Expressions `e := n | x | ⊖e | e₁ ⊗ e₂ | ite(e₁, e₂, e₃)`. -/
inductive Expr where
  | const (n : Nat)
  | reg (x : Reg)
  | un (op : UnOp) (e : Expr)
  | bin (op : BinOp) (e₁ e₂ : Expr)
  | ite (c e₁ e₂ : Expr)
  deriving DecidableEq, Repr

/-- Instructions `i := skip | x ← e | load x, e | store x, e | jmp e | beqz x, ℓ | spbarr`. -/
inductive Instr where
  | skip
  /-- `x ← e`. -/
  | assign (x : Reg) (e : Expr)
  /-- `load x, e`: `x ← m(e)`. -/
  | load (x : Reg) (e : Expr)
  /-- `store x, e`: `m(e) ← x`. -/
  | store (x : Reg) (e : Expr)
  /-- `jmp e`: indirect jump to `e`. -/
  | jmp (e : Expr)
  /-- `beqz x, ℓ`: jump to `ℓ` if `x = 0`, else fall through. -/
  | beqz (x : Reg) (ℓ : Loc)
  /-- Speculation barrier. -/
  | spbarr
  deriving DecidableEq, Repr

/-- Programs are sequences of instructions; the instruction at location `ℓ` is `p[ℓ]`. -/
abbrev Prog := List Instr

/-- The instruction at location `ℓ`, if any. -/
def fetch (p : Prog) (ℓ : Nat) : Option Instr := p[ℓ]?

/-! ## Architectural states -/

/-- Memories map addresses to values. -/
abbrev Mem := Nat → Nat

/-- Register assignments. -/
abbrev Regs := Reg → Nat

/-- Architectural states `σ = ⟨m, a⟩`, with the program counter kept apart. -/
structure Arch where
  mem : Mem
  regs : Regs
  pc : Loc

/-- The initial state for a memory `m`: all registers, `pc` included, are `0`. -/
def Arch.init (m : Mem) : Arch := ⟨m, fun _ => 0, some 0⟩

/-- `f[k ↦ v]`. -/
def update (f : Nat → Nat) (k v : Nat) : Nat → Nat := fun j => if j = k then v else f j

/-- Unary operators on values. -/
def UnOp.eval : UnOp → Nat → Nat
  | .lnot, a => if a = 0 then 1 else 0

/-- Binary operators on values. -/
def BinOp.eval : BinOp → Nat → Nat → Nat
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .div, a, b => a / b
  | .mod, a, b => a % b
  | .and, a, b => a &&& b
  | .or,  a, b => a ||| b
  | .xor, a, b => a ^^^ b
  | .shl, a, b => a <<< b
  | .shr, a, b => a >>> b
  | .lt,  a, b => if a < b then 1 else 0
  | .le,  a, b => if a ≤ b then 1 else 0
  | .eq,  a, b => if a = b then 1 else 0

/-- `(|e|)(a)`: the value of `e` under the register assignment `a`. -/
def evalExpr (a : Regs) : Expr → Nat
  | .const n => n
  | .reg x => a x
  | .un op e => op.eval (evalExpr a e)
  | .bin op e₁ e₂ => op.eval (evalExpr a e₁) (evalExpr a e₂)
  | .ite c e₁ e₂ => if evalExpr a c = 0 then evalExpr a e₂ else evalExpr a e₁

/-! ## Leaks and observer modes -/

/-- Everything one architectural step can reveal. Observer modes choose what is visible. -/
inductive Leak where
  /-- The new program counter, after `jmp` or `beqz`. -/
  | pc (ℓ : Loc)
  /-- A load from address `n`, which read the value `v`. -/
  | load (n v : Nat)
  /-- A store to address `n`. -/
  | store (n : Nat)
  deriving DecidableEq, Repr

/-- Contract observations (labels). -/
inductive Obs where
  /-- `pc ℓ`. -/
  | pc (ℓ : Loc)
  /-- `load n` (the `ct` observer). -/
  | load (n : Nat)
  /-- `load n = v` (the `arch` observer). -/
  | loadv (n v : Nat)
  /-- `store n`. -/
  | store (n : Nat)
  deriving DecidableEq, Repr

/-- Observer modes. -/
inductive Observer where
  /-- Program counter and addresses of loads and stores. -/
  | ct
  /-- `ct`, plus the values read by loads. -/
  | arch
  deriving DecidableEq, Repr

/-- What an observer mode sees of a leak. -/
def Observer.view : Observer → Leak → Obs
  | .ct,   .pc ℓ     => .pc ℓ
  | .ct,   .load n _ => .load n
  | .ct,   .store n  => .store n
  | .arch, .pc ℓ     => .pc ℓ
  | .arch, .load n v => .loadv n v
  | .arch, .store n  => .store n

/-- Forget loaded values: turns an `arch` observation into the `ct` one. -/
def Obs.erase : Obs → Obs
  | .loadv n _ => .load n
  | o => o

/-- The `ct` observer sees exactly the `arch` observation with loaded values erased. -/
theorem view_ct_eq : Observer.view .ct = Obs.erase ∘ Observer.view .arch := by
  funext l
  cases l <;> rfl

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

/-- A step on leaks, seen through an observer mode. -/
def observe {S : Type} (o : Observer) (step : LStep S Leak) (s : S) : Option (List Obs × S) :=
  (step s).map (fun r => (r.1.map o.view, r.2))

/-- The `ct` view of a step is its `arch` view with loaded values erased.

Proof: By cases on the step, then `view_ct_eq`. -/
theorem observe_ct {S : Type} (step : LStep S Leak) (s : S) :
    observe .ct step s = (observe .arch step s).map (fun r => (r.1.map Obs.erase, r.2)) := by
  unfold observe
  cases step s with
  | none => rfl
  | some r =>
    show some (r.1.map (Observer.view .ct), r.2) =
      some ((r.1.map (Observer.view .arch)).map Obs.erase, r.2)
    rw [List.map_map, view_ct_eq]

/-! ## Architectural semantics `σ → σ'` (§II-B) -/

/-- One architectural step, with what it leaks; `none` once the program has terminated. With the
leaks seen through an observer mode, this is the sequential contract step (Figure 2). -/
def archStep (p : Prog) (σ : Arch) : Option (List Leak × Arch) :=
  match σ.pc with
  | none => none
  | some ℓ =>
    let next : Loc := some (ℓ + 1)
    match fetch p ℓ with
    | none => some ([], { σ with pc := none })
    | some .skip => some ([], { σ with pc := next })
    | some .spbarr => some ([], { σ with pc := next })
    | some (.assign x e) =>
      some ([], { σ with regs := update σ.regs x (evalExpr σ.regs e), pc := next })
    | some (.load x e) =>
      let n := evalExpr σ.regs e
      some ([.load n (σ.mem n)], { σ with regs := update σ.regs x (σ.mem n), pc := next })
    | some (.store x e) =>
      let n := evalExpr σ.regs e
      some ([.store n], { σ with mem := update σ.mem n (σ.regs x), pc := next })
    | some (.jmp e) =>
      let t : Loc := some (evalExpr σ.regs e)
      some ([.pc t], { σ with pc := t })
    | some (.beqz x t) =>
      let t' : Loc := if σ.regs x = 0 then t else next
      some ([.pc t'], { σ with pc := t' })

/-- A terminated state takes no step. -/
theorem archStep_halted {p : Prog} {σ : Arch} (h : σ.pc = none) : archStep p σ = none := by
  simp [archStep, h]

/-! ## Always-mispredict semantics (Figure 3) -/

/-- Speculative windows: `none` is `∞`, the window of non-speculative execution. -/
abbrev Window := Option Nat

/-- Configurations of the always-mispredict semantics: stacks of states with their windows. The
initial configuration is `[(σ, ∞)]`. -/
abbrev SpecConf := List (Arch × Window)

/-- Rule ROLLBACK: drop the top of the stack and resume the state below it, exposing its program
counter. -/
def rollback : SpecConf → Option (List Leak × SpecConf)
  | [] => none
  | (σ', ω') :: s' => some ([.pc σ'.pc], (σ', ω') :: s')

/-- One step of the always-mispredict semantics with speculative window `w` (Figure 3). -/
def specStep (w : Nat) (p : Prog) (c : SpecConf) : Option (List Leak × SpecConf) :=
  match c with
  | [] => none
  | (σ, ω) :: s =>
    if ω = some 0 then
      -- ROLLBACK: the window is used up
      rollback s
    else
      -- the window after one more step (`∞` stays `∞`)
      let ω' : Window := ω.map (· - 1)
      match σ.pc with
      | none =>
        -- the path terminated: roll back if it was speculative, otherwise stop
        rollback s
      | some ℓ =>
        match fetch p ℓ with
        | some (.beqz x t) =>
          -- BRANCH: run the mispredicted target first, remember the correct one below it
          let correct : Loc := if σ.regs x = 0 then t else some (ℓ + 1)
          let mispred : Loc := if σ.regs x = 0 then some (ℓ + 1) else t
          let ωm : Window := if ω = none then some w else ω'
          some ([.pc mispred],
            ({ σ with pc := mispred }, ωm) :: ({ σ with pc := correct }, ω') :: s)
        | some .spbarr =>
          -- BARRIER: end the current speculation (no effect outside speculation)
          some ([], ({ σ with pc := some (ℓ + 1) }, if ω = none then none else some 0) :: s)
        | _ =>
          -- STEP: one architectural step
          match archStep p σ with
          | none => none
          | some (ls, σ') => some (ls, (σ', ω') :: s)

/-! ## Contracts (§III) -/

/-- Execution modes. -/
inductive Mode where
  /-- Sequential, in-order execution. -/
  | seq
  /-- Always-mispredict execution with speculative window `w`. -/
  | spec (w : Nat)

/-- A contract (or any trace semantics): `c p m t` says that the run of `p` from the initial state
with memory `m` terminates with trace `t`. -/
abbrev Contract := Prog → Mem → List Obs → Prop

/-- The contract `⟦·⟧^mode_observer`. -/
def contract : Mode → Observer → Contract
  | .seq,    o => fun p m t => Run (observe o (archStep p)) (Arch.init m) t
  | .spec w, o => fun p m t => Run (observe o (specStep w p)) [(Arch.init m, none)] t

/-- Definition 1, `{|·|} ⊢ ⟦·⟧`: if two initial states have the same contract trace, they have the
same hardware trace. `hw p m h` says that the hardware run of `p` from memory `m` has trace `h`, of
any observation type `α`. As in the paper, only terminating runs count. -/
def Satisfies {α : Type} (hw : Prog → Mem → List α → Prop) (c : Contract) : Prop :=
  ∀ p m m' t h h', c p m t → c p m' t → hw p m h → hw p m' h' → h = h'

/-- Definition 2, `⟦·⟧₁ ⊒ ⟦·⟧₂`: `⟦·⟧₁` is stronger, since its traces are equal whenever those of
`⟦·⟧₂` are. -/
def Stronger (c₁ c₂ : Contract) : Prop :=
  ∀ p m m' t t₁ t₁', c₂ p m t → c₂ p m' t → c₁ p m t₁ → c₁ p m' t₁' → t₁ = t₁'

@[inherit_doc] scoped infix:50 " ⊒ " => Stronger

/-- Contract traces are unique.

Proof: `Run.det`. -/
theorem contract_det {md : Mode} {o : Observer} {p : Prog} {m : Mem} {t₁ t₂ : List Obs}
    (h₁ : contract md o p m t₁) (h₂ : contract md o p m t₂) : t₁ = t₂ := by
  cases md <;> exact Run.det h₁ h₂

/-- Proposition 1: hardware that satisfies a contract satisfies every weaker contract. Since traces
only exist for terminating runs, the stronger contract must terminate whenever the weaker one does.

Proof: Both stronger traces exist and are equal, so `hsat` applies. -/
theorem satisfies_of_stronger {α : Type} {hw : Prog → Mem → List α → Prop} {c₁ c₂ : Contract}
    (hsat : Satisfies hw c₁) (hstr : c₁ ⊒ c₂)
    (htot : ∀ p m t, c₂ p m t → ∃ t₁, c₁ p m t₁) : Satisfies hw c₂ := by
  intro p m m' t h h' hc hc' hh hh'
  obtain ⟨t₁, h₁⟩ := htot p m t hc
  obtain ⟨t₁', h₁'⟩ := htot p m' t hc'
  have heq : t₁ = t₁' := hstr p m m' t t₁ t₁' hc hc' h₁ h₁'
  rw [← heq] at h₁'
  exact hsat p m m' t₁ h h' h₁ h₁' hh hh'

/-- The `ct` trace is the `arch` trace with loaded values erased.

Proof: `Run.map` with `observe_ct`. -/
theorem ct_of_arch (md : Mode) {p : Prog} {m : Mem} {t : List Obs}
    (h : contract md .arch p m t) : contract md .ct p m (t.map Obs.erase) := by
  cases md with
  | seq => exact Run.map Obs.erase (observe_ct (archStep p)) h
  | spec w => exact Run.map Obs.erase (observe_ct (specStep w p)) h

/-- `⟦·⟧^mode_ct ⊒ ⟦·⟧^mode_arch`, for both execution modes (an edge of Figure 4).

Proof: Both `ct` traces are the common `arch` trace with loaded values erased. -/
theorem ct_stronger_arch (md : Mode) : contract md .ct ⊒ contract md .arch := by
  intro p m m' t t₁ t₁' h h' h₁ h₁'
  rw [contract_det h₁ (ct_of_arch md h), contract_det h₁' (ct_of_arch md h')]

/-- Hardware that satisfies `⟦·⟧^mode_ct` satisfies `⟦·⟧^mode_arch`.

Proof: Proposition 1 with `ct_stronger_arch`. -/
theorem satisfies_arch_of_ct {α : Type} {hw : Prog → Mem → List α → Prop} (md : Mode)
    (h : Satisfies hw (contract md .ct)) : Satisfies hw (contract md .arch) :=
  satisfies_of_stronger h (ct_stronger_arch md) (fun _ _ _ hc => ⟨_, ct_of_arch md hc⟩)

/-! ## Example 1: Spectre v1

The program of Example 1, with the index `y` read from address `100` (registers start at `0`),
`size_A = 4`, `A` at address `200` and `B` at address `300`:

```
0  load y, 100
1  x ← y < 4          // checking y < size_A
2  beqz x, ⊥
3  load z, 200 + y    // accessing A[y]
4  z ← z * 64
5  load w, 300 + z    // accessing B[A[y] * 64]
```

With `y = 10`, the bounds check fails. The memories `mem₀` and `mem₁` differ only at `A + 10 = 210`,
which is out of bounds. `⟦·⟧^seq_ct` cannot tell them apart; `⟦·⟧^spec_ct` can, through the address
of the speculative load from `B`. -/

namespace Example1

def regX : Reg := 0
def regY : Reg := 1
def regZ : Reg := 2
def regW : Reg := 3

def prog : Prog :=
  [ .load regY (.const 100),
    .assign regX (.bin .lt (.reg regY) (.const 4)),
    .beqz regX none,
    .load regZ (.bin .add (.const 200) (.reg regY)),
    .assign regZ (.bin .mul (.reg regZ) (.const 64)),
    .load regW (.bin .add (.const 300) (.reg regZ)) ]

/-- `y = 10` and `A[10] = 0`. -/
def mem₀ : Mem := fun n => if n = 100 then 10 else 0

/-- `y = 10` and `A[10] = 1`. -/
def mem₁ : Mem := fun n => if n = 100 then 10 else if n = 210 then 1 else 0

/-- Both memories have the same `⟦·⟧^seq_ct` trace: the load of `y`, then the jump to `⊥`. -/
theorem seq_ct_same :
    contract .seq .ct prog mem₀ [.load 100, .pc none] ∧
    contract .seq .ct prog mem₁ [.load 100, .pc none] :=
  ⟨runN_sound (n := 20) (by decide), runN_sound (n := 20) (by decide)⟩

/-- They even have the same `⟦·⟧^seq_arch` trace: `A[10]` is never read architecturally. -/
theorem seq_arch_same :
    contract .seq .arch prog mem₀ [.loadv 100 10, .pc none] ∧
    contract .seq .arch prog mem₁ [.loadv 100 10, .pc none] :=
  ⟨runN_sound (n := 20) (by decide), runN_sound (n := 20) (by decide)⟩

/-- Under `⟦·⟧^spec_ct`, the mispredicted path loads `B + A[10] * 64`: address `300` or `364`. -/
theorem spec_ct_differ :
    contract (.spec 10) .ct prog mem₀
      [.load 100, .pc (some 3), .load 210, .load 300, .pc none] ∧
    contract (.spec 10) .ct prog mem₁
      [.load 100, .pc (some 3), .load 210, .load 364, .pc none] :=
  ⟨runN_sound (n := 20) (by decide), runN_sound (n := 20) (by decide)⟩

/-- Example 1: `⟦·⟧^seq_ct` cannot distinguish `mem₀` from `mem₁`, but `⟦·⟧^spec_ct` can. -/
theorem example1 :
    (∃ t, contract .seq .ct prog mem₀ t ∧ contract .seq .ct prog mem₁ t) ∧
    (∃ t₀ t₁, contract (.spec 10) .ct prog mem₀ t₀ ∧
      contract (.spec 10) .ct prog mem₁ t₁ ∧ t₀ ≠ t₁) :=
  ⟨⟨_, seq_ct_same.1, seq_ct_same.2⟩,
   ⟨_, _, spec_ct_differ.1, spec_ct_differ.2, by decide⟩⟩

#eval runN (observe .ct (archStep prog)) 20 (Arch.init mem₀)
#eval runN (observe .ct (specStep 10 prog)) 20 [(Arch.init mem₀, none)]
#eval runN (observe .ct (specStep 10 prog)) 20 [(Arch.init mem₁, none)]

end Example1

end MuAsm

end File_MuAsm

/-! ## From Runs.lean -/

section File_Runs

/-
Facts about the runs of deterministic labelled systems (`Run` of `MuAsm.lean`), shared by the proof
of Theorem 2 (`SeqProof.lean`) and the multiplier (`MultContract.lean`).

* `run_lockstep`: two related states, whose steps keep the relation and show the same labels, have
  the same trace. This is the induction of Appendix A of the paper.
* `run_cons`: a run starts with the first step.
* `append_split`: splitting equal concatenations at equal lengths.
* `observe_of_some`: a step seen through an observer.

Lean 4 core only.
-/

namespace MuAsm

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

/-- A step seen through an observer.

Proof: By definition. -/
theorem observe_of_some {S : Type} {o : Observer} {step : LStep S Leak} {s s₁ : S}
    {ls : List Leak} (h : step s = some (ls, s₁)) :
    observe o step s = some (ls.map o.view, s₁) := by
  first
    | exact congrArg (Option.map (fun r => (r.1.map o.view, r.2))) h
    | simp [observe, h]

end MuAsm

end File_Runs

/-! ## From ContractFramework.lean -/

section File_ContractFramework

/-
The framework of "Hardware-Software Contracts for Secure Speculation" (Guarnieri, Köpf, Reineke,
Vila), §III and §IV, for any machine.

A trace semantics `sem p i t` says that program `p`, run from input `i` (the initial architectural
state), terminates with trace `t`. Contracts and hardware semantics are both trace semantics; they
differ in what they observe. The definitions below only depend on that shape, so the same
framework serves the µASM processor (`Programming.lean`, `OoO.lean`) and the multiplier
(`MultContract.lean`).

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

Lean 4 core only.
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

/-! ## Programming against contracts (§IV) -/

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

end File_ContractFramework

/-! ## From Programming.lean -/

section File_Programming

/-
§III-B5 and §IV of the paper on µASM: more contracts, and programming against contracts.

* `ctpc w`: `⟦·⟧^{seq-spec}_{ct-pc}`, which exposes `ct` observations on sequential paths and only
  the program counter on speculative ones (the contract of `loadDelay`, Theorem 3).
* `topC`: `⟦·⟧^⊤`, no observations.
* Policies `π : addresses → {L, H}`, low-equivalence of memories (registers start at `0`, so
  initial states differ only in memory), and the instances of `ContractFramework.lean`:
  vanilla/general sandboxing, vanilla/general constant-time, wSNI (Definition 4),
  SNI (Definition 5), and Propositions 2, 3 and 4.
* Tables I and II, on µASM versions of the programs `P1`, `P1'`, `P2`, `P2'` (Figures 1 and 5)
  and their fenced versions. The entries "Y, ⊒" are proved for every program
  (`rel_of_stronger`); the entries "N" are refuted by computing two runs. The entries "Y, wSNI"
  and "Y, SNI" were checked with Spectector in the paper; here they are only checked on the same
  pair of memories (`…_agrees`), which is evidence, not a proof.

Lean 4 core only.
-/

namespace MuAsm

open HSContract (NI RelNI Det)

/-! ## The framework, instantiated -/

/-- `Satisfies` of `MuAsm.lean` is Definition 1 of the framework.

Proof: Both unfold to the same statement. -/
theorem satisfies_iff {α : Type} (hw : Prog → Mem → List α → Prop) (c : Contract) :
    Satisfies hw c ↔ HSContract.Satisfies hw c :=
  Iff.rfl

/-- `⊒` of `MuAsm.lean` is Definition 2 of the framework.

Proof: Both unfold to the same statement. -/
theorem stronger_iff (c₁ c₂ : Contract) : (c₁ ⊒ c₂) ↔ HSContract.Stronger c₁ c₂ :=
  Iff.rfl

/-- The contracts of `MuAsm.lean` are deterministic.

Proof: `contract_det`. -/
theorem contract_det' (md : Mode) (o : Observer) : Det (contract md o) :=
  fun _ _ _ _ h h' => contract_det h h'

/-! ## More contracts (§III-B5) -/

/-- Whether the top of the stack is a speculative path (its window is not `∞`). -/
def speculating : SpecConf → Bool
  | (_, some _) :: _ => true
  | _ => false

/-- The program counter part of a leak. -/
def Leak.pcOnly : Leak → Option Obs
  | .pc ℓ => some (.pc ℓ)
  | _ => none

/-- One step of `⟦·⟧^{seq-spec}_{ct-pc}`: the always-mispredict step, observed through `ct` on
sequential paths and through the program counter only on speculative ones.

Arguments:
* `w`: the speculative window.
* `p`: the program. -/
def ctpcStep (w : Nat) (p : Prog) : LStep SpecConf Obs := fun c =>
  (specStep w p c).map fun r =>
    (if speculating c then r.1.filterMap Leak.pcOnly else r.1.map (Observer.view .ct), r.2)

/-- `⟦·⟧^{seq-spec}_{ct-pc}` with speculative window `w`.

Arguments:
* `w`: the speculative window. -/
def ctpc (w : Nat) : Contract :=
  fun p m t => Run (ctpcStep w p) [(Arch.init m, none)] t

/-- `⟦·⟧^{seq-spec}_{ct-pc}` is deterministic.

Proof: `Run.det`. -/
theorem ctpc_det (w : Nat) : Det (ctpc w) :=
  fun _ _ _ _ h h' => Run.det h h'

/-- `⟦·⟧^⊤`: the runs of `⟦·⟧^seq_ct`, observing nothing. -/
def topC : Contract := HSContract.top (contract .seq .ct)

/-! ## Policies and secure programming (§IV) -/

/-- Security levels. -/
inductive Level where
  | L
  | H
  deriving DecidableEq, Repr

/-- A policy labels every memory address low or high. -/
abbrev Policy := Nat → Level

/-- `σ ≃π σ'`: the initial states agree on every low address (their registers are all `0`).

Arguments:
* `π`: the policy.
* `m`, `m'`: the two memories. -/
def lowEq (π : Policy) (m m' : Mem) : Prop :=
  ∀ n, π n = .L → m n = m' n

/-- Memories that differ only at a high address are low-equivalent.

Arguments:
* `a`: the address.
* `ha`: it is high.
* `h`: the memories agree elsewhere.

Proof: By cases on the address. -/
theorem lowEq_of_agree {π : Policy} {m m' : Mem} (a : Nat) (ha : π a = .H)
    (h : ∀ n, n ≠ a → m n = m' n) : lowEq π m m' := by
  intro n hn
  by_cases e : n = a
  · subst e
    rw [ha] at hn
    cases hn
  · exact h n e

/-- Vanilla sandboxing: `p` never reads a high address architecturally, that is
`p ⊢ NI(π, ⟦·⟧^seq_arch)`.

Arguments:
* `π`: the policy (high outside the sandbox).
* `p`: the program. -/
def vanillaSandboxed (π : Policy) (p : Prog) : Prop :=
  NI (lowEq π) (contract .seq .arch) p

/-- General sandboxing w.r.t. a contract: vanilla-sandboxed and NI w.r.t. the contract.

Arguments:
* `π`: the policy.
* `c`: the contract.
* `p`: the program. -/
def generallySandboxed (π : Policy) (c : Contract) (p : Prog) : Prop :=
  vanillaSandboxed π p ∧ NI (lowEq π) c p

/-- Definition 4, weak speculative non-interference w.r.t. a contract: what `⟦·⟧^seq_arch` hides,
the contract hides.

Arguments:
* `c`: the contract.
* `p`: the program. -/
def wSNI (c : Contract) (p : Prog) : Prop :=
  RelNI (fun _ _ => True) (contract .seq .arch) c p

/-- Vanilla constant-time: `p ⊢ NI(π, ⟦·⟧^seq_ct)`.

Arguments:
* `π`: the policy.
* `p`: the program. -/
def vanillaCT (π : Policy) (p : Prog) : Prop :=
  NI (lowEq π) (contract .seq .ct) p

/-- General constant-time w.r.t. a contract: `p ⊢ NI(π, ⟦·⟧)`.

Arguments:
* `π`: the policy.
* `c`: the contract.
* `p`: the program. -/
def generallyCT (π : Policy) (c : Contract) (p : Prog) : Prop :=
  NI (lowEq π) c p

/-- Definition 5, speculative non-interference w.r.t. a policy and a contract: on low-equivalent
memories, what `⟦·⟧^seq_ct` hides, the contract hides.

Arguments:
* `π`: the policy.
* `c`: the contract.
* `p`: the program. -/
def SNI (π : Policy) (c : Contract) (p : Prog) : Prop :=
  RelNI (lowEq π) (contract .seq .ct) c p

/-- Proposition 2 on µASM: a program NI w.r.t. a contract is NI w.r.t. every hardware that
satisfies it.

Arguments:
* `hni`: `p ⊢ NI(π, ⟦·⟧)`.
* `hsat`: `{|·|} ⊢ ⟦·⟧`.
* `ht`: the contract terminates whenever the hardware does.

Proof: `HSContract.ni_hw`. -/
theorem prop2 {α : Type} {hw : Prog → Mem → List α → Prop} {π : Policy} {c : Contract}
    {p : Prog} (hni : NI (lowEq π) c p) (hsat : Satisfies hw c)
    (ht : ∀ m h, hw p m h → ∃ t, c p m t) : NI (lowEq π) hw p :=
  HSContract.ni_hw hni hsat ht

/-- Proposition 3: vanilla-sandboxed and wSNI give generally-sandboxed.

Arguments:
* `hv`: vanilla-sandboxed.
* `hw`: wSNI.
* `ht`: `⟦·⟧^seq_arch` terminates whenever the contract does.

Proof: `HSContract.ni_of_rel`. -/
theorem prop3 {π : Policy} {c : Contract} {p : Prog} (hv : vanillaSandboxed π p) (hw : wSNI c p)
    (ht : ∀ m t₂, c p m t₂ → ∃ t, contract .seq .arch p m t) : generallySandboxed π c p :=
  ⟨hv, HSContract.ni_of_rel hv
    (fun m m' t t₂ t₂' _ hb hb' hc hc' => hw m m' t t₂ t₂' trivial hb hb' hc hc') ht⟩

/-- Proposition 4: vanilla-constant-time and SNI give generally-constant-time.

Arguments:
* `hv`: vanilla-constant-time.
* `hs`: SNI.
* `ht`: `⟦·⟧^seq_ct` terminates whenever the contract does.

Proof: `HSContract.ni_of_rel`. -/
theorem prop4 {π : Policy} {c : Contract} {p : Prog} (hv : vanillaCT π p) (hs : SNI π c p)
    (ht : ∀ m t₂, c p m t₂ → ∃ t, contract .seq .ct p m t) : generallyCT π c p :=
  HSContract.ni_of_rel hv hs ht

/-- Entries "Y, ⊒" of Table I: every program is wSNI w.r.t. `⟦·⟧^seq_ct` and `⟦·⟧^seq_arch`.

Proof: `⟦·⟧^seq_ct ⊒ ⟦·⟧^seq_arch` (`ct_stronger_arch`) and reflexivity. -/
theorem wSNI_seq (p : Prog) : wSNI (contract .seq .ct) p ∧ wSNI (contract .seq .arch) p :=
  ⟨HSContract.rel_of_stronger (ct_stronger_arch .seq),
    HSContract.rel_refl (contract_det' .seq .arch)⟩

/-- Entries "Y, ⊒" of Table II: every program is SNI w.r.t. `⟦·⟧^seq_ct`.

Proof: Reflexivity. -/
theorem SNI_seq (π : Policy) (p : Prog) : SNI π (contract .seq .ct) p :=
  HSContract.rel_refl (contract_det' .seq .ct)

/-- Vanilla-constant-time programs are generally-constant-time w.r.t. `⟦·⟧^seq_ct`.

Proof: The definitions coincide. -/
theorem generallyCT_seq {π : Policy} {p : Prog} (h : vanillaCT π p) :
    generallyCT π (contract .seq .ct) p :=
  h

/-! ## Running contracts -/

/-- The trace of `⟦p⟧^mode_o` from memory `m`, if the run ends within `n` steps.

Arguments:
* `md`, `o`: the contract.
* `p`: the program.
* `m`: the memory.
* `n`: the step bound. -/
def runC (md : Mode) (o : Observer) (p : Prog) (m : Mem) (n : Nat) : Option (List Obs) :=
  match md with
  | .seq => runN (observe o (archStep p)) n (Arch.init m)
  | .spec w => runN (observe o (specStep w p)) n [(Arch.init m, none)]

/-- A computed trace is the contract trace.

Proof: `runN_sound`. -/
theorem contract_of_runC {md : Mode} {o : Observer} {p : Prog} {m : Mem} {n : Nat}
    {t : List Obs} (h : runC md o p m n = some t) : contract md o p m t := by
  cases md with
  | seq => exact runN_sound h
  | spec w => exact runN_sound h

/-- The trace of `⟦p⟧^{seq-spec}_{ct-pc}` from memory `m`, if the run ends within `n` steps.

Arguments:
* `w`: the speculative window.
* `p`: the program.
* `m`: the memory.
* `n`: the step bound. -/
def runCtpc (w : Nat) (p : Prog) (m : Mem) (n : Nat) : Option (List Obs) :=
  runN (ctpcStep w p) n [(Arch.init m, none)]

/-- A computed trace is the contract trace.

Proof: `runN_sound`. -/
theorem ctpc_of_run {w : Nat} {p : Prog} {m : Mem} {n : Nat} {t : List Obs}
    (h : runCtpc w p m n = some t) : ctpc w p m t :=
  runN_sound h

/-- A computed counterexample to relative non-interference: two low-equivalent memories with the
same base trace and different target traces.

Arguments:
* `rb`, `rc`: runners for the base and target contracts.
* `hrb`, `hrc`: they compute contract traces.
* `hl`: the memories are low-equivalent.
* `h`: the computed facts.

Proof: Relative NI would make the target traces equal. -/
theorem not_rel_by {low : Mem → Mem → Prop} {base c : Contract} {p : Prog} {m m' : Mem}
    (rb rc : Mem → Option (List Obs)) (hrb : ∀ m t, rb m = some t → base p m t)
    (hrc : ∀ m t, rc m = some t → c p m t) (hl : low m m')
    (h : (rb m).isSome = true ∧ rb m = rb m' ∧ (rc m).isSome = true ∧ (rc m').isSome = true ∧
      rc m ≠ rc m') : ¬ RelNI low base c p := by
  intro hrel
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  obtain ⟨tb, eb⟩ := Option.isSome_iff_exists.mp h₁
  obtain ⟨tc, ec⟩ := Option.isSome_iff_exists.mp h₃
  obtain ⟨tc', ec'⟩ := Option.isSome_iff_exists.mp h₄
  have e := hrel m m' tb tc tc' hl (hrb m tb eb) (hrb m' tb (h₂.symm.trans eb)) (hrc m tc ec)
    (hrc m' tc' ec')
  apply h₅
  rw [ec, ec', e]

/-- A computed counterexample to non-interference: two low-equivalent memories with different
traces.

Arguments:
* `rc`: a runner for the contract.
* `hrc`: it computes contract traces.
* `hl`: the memories are low-equivalent.
* `h`: the computed facts.

Proof: NI would make the traces equal. -/
theorem not_ni_by {low : Mem → Mem → Prop} {c : Contract} {p : Prog} {m m' : Mem}
    (rc : Mem → Option (List Obs)) (hrc : ∀ m t, rc m = some t → c p m t) (hl : low m m')
    (h : (rc m).isSome = true ∧ (rc m').isSome = true ∧ rc m ≠ rc m') : ¬ NI low c p := by
  intro hni
  obtain ⟨h₁, h₂, h₃⟩ := h
  obtain ⟨tc, ec⟩ := Option.isSome_iff_exists.mp h₁
  obtain ⟨tc', ec'⟩ := Option.isSome_iff_exists.mp h₂
  have e := hni m m' tc tc' hl (hrc m tc ec) (hrc m' tc' ec')
  apply h₃
  rw [ec, ec', e]

/-! ## Tables I and II

Registers: `x = 0`, `y = 1`, `z = 2`, `w = 3`. The index `y` is read from address `100`,
`size_A = 4`, `A` is at `200` and `B` at `300`. The policy `πA` makes `A[i]` high for `i` out of
bounds (addresses `204 … 299`) and every other address low. The memories `memA₀` and `memA₁` set
`y = 10` and differ only at `A[10] = 210`. -/

namespace Tables

def X : Reg := 0
def Y : Reg := 1
def Z : Reg := 2
def W : Reg := 3

/-- `load y, 100`. -/
def ldY : Instr := .load Y (.const 100)
/-- `x ← y < size_A`. -/
def chk : Instr := .assign X (.bin .lt (.reg Y) (.const 4))
/-- `load z, A + y`. -/
def ldA : Instr := .load Z (.bin .add (.const 200) (.reg Y))
/-- `z ← z * 64`. -/
def mul64 : Instr := .assign Z (.bin .mul (.reg Z) (.const 64))
/-- `load w, B + z`. -/
def ldB : Instr := .load W (.bin .add (.const 300) (.reg Z))
/-- `load w, B[0]`. -/
def ldB0 : Instr := .load W (.const 300)

/-- `P1` (Figure 1a, Example 1): the bounds check before the access to `A`. -/
def P1 : Prog := [ldY, chk, .beqz X none, ldA, mul64, ldB]
/-- `P1` with a fence after the branch. -/
def P1f : Prog := [ldY, chk, .beqz X none, .spbarr, ldA, mul64, ldB]
/-- `P1'` (Figure 5a): the leak goes through a branch on `A[y]`. -/
def P1' : Prog := [ldY, chk, .beqz X none, ldA, .beqz Z none, ldB0]
/-- `P1'` with fences after the branches. -/
def P1'f : Prog := [ldY, chk, .beqz X none, .spbarr, ldA, .beqz Z none, .spbarr, ldB0]
/-- `P2` (Figure 1b): `A[y]` read before the bounds check. -/
def P2 : Prog := [ldY, ldA, chk, .beqz X none, mul64, ldB]
/-- `P2` with a fence after the branch. -/
def P2f : Prog := [ldY, ldA, chk, .beqz X none, .spbarr, mul64, ldB]
/-- `P2'` (Figure 5b). -/
def P2' : Prog := [ldY, ldA, chk, .beqz X none, .beqz Z none, ldB0]
/-- `P2'` with fences after the branches. -/
def P2'f : Prog := [ldY, ldA, chk, .beqz X none, .spbarr, .beqz Z none, .spbarr, ldB0]

/-- `A[i]` is high out of bounds, everything else low. -/
def πA : Policy := fun n => if 204 ≤ n ∧ n < 300 then .H else .L

/-- `y = 10`, `A[10] = 0`. -/
def memA₀ : Mem := fun n => if n = 100 then 10 else 0
/-- `y = 10`, `A[10] = 1`. -/
def memA₁ : Mem := fun n => if n = 210 then 1 else memA₀ n

/-- The two memories are low-equivalent.

Proof: They differ only at `210`, which is high. -/
theorem memA_low : lowEq πA memA₀ memA₁ :=
  lowEq_of_agree 210 rfl (fun n hn => by simp [memA₁, hn])

/-- Speculative window of the contracts. -/
def win : Nat := 10
/-- Step bound for the runs. -/
def fuel : Nat := 60

/-- Runner for `⟦·⟧^seq_arch`. -/
def rArch (p : Prog) (m : Mem) : Option (List Obs) := runC .seq .arch p m fuel
/-- Runner for `⟦·⟧^seq_ct`. -/
def rCt (p : Prog) (m : Mem) : Option (List Obs) := runC .seq .ct p m fuel
/-- Runner for `⟦·⟧^spec_ct`. -/
def rSpec (p : Prog) (m : Mem) : Option (List Obs) := runC (.spec win) .ct p m fuel
/-- Runner for `⟦·⟧^{seq-spec}_{ct-pc}`. -/
def rCtpc (p : Prog) (m : Mem) : Option (List Obs) := runCtpc win p m fuel

/-! ### Table I: sandboxing (wSNI) -/

/-- Table I, `P1` w.r.t. `⟦·⟧^spec_ct`: N. The speculative load from `B` shows `A[10]`.

Proof: By computation. -/
theorem P1_not_wSNI_spec : ¬ wSNI (contract (.spec win) .ct) P1 :=
  not_rel_by (m := memA₀) (m' := memA₁) (rArch P1) (rSpec P1)
    (fun _ _ h => contract_of_runC h) (fun _ _ h => contract_of_runC h) trivial (by decide)

/-- Table I, `P1'` w.r.t. `⟦·⟧^spec_ct`: N. The speculative branch on `A[10]` shows it.

Proof: By computation. -/
theorem P1'_not_wSNI_spec : ¬ wSNI (contract (.spec win) .ct) P1' :=
  not_rel_by (m := memA₀) (m' := memA₁) (rArch P1') (rSpec P1')
    (fun _ _ h => contract_of_runC h) (fun _ _ h => contract_of_runC h) trivial (by decide)

/-- Table I, `P1'` w.r.t. `⟦·⟧^{seq-spec}_{ct-pc}`: N. The speculative program counter shows
`A[10]`.

Proof: By computation. -/
theorem P1'_not_wSNI_ctpc : ¬ wSNI (ctpc win) P1' :=
  not_rel_by (m := memA₀) (m' := memA₁) (rArch P1') (rCtpc P1')
    (fun _ _ h => contract_of_runC h) (fun _ _ h => ctpc_of_run h) trivial (by decide)

/-- Table I, the entries "Y, wSNI" on the pair `memA₀`, `memA₁`: `P1` w.r.t. `⟦·⟧^{seq-spec}_{ct-pc}`,
and the fenced programs w.r.t. both speculative contracts, give equal traces.

Proof: By computation. -/
theorem tableI_agrees :
    rCtpc P1 memA₀ = rCtpc P1 memA₁ ∧
    rSpec P1f memA₀ = rSpec P1f memA₁ ∧ rCtpc P1f memA₀ = rCtpc P1f memA₁ ∧
    rSpec P1'f memA₀ = rSpec P1'f memA₁ ∧ rCtpc P1'f memA₀ = rCtpc P1'f memA₁ := by
  decide

/-! ### Table II: constant-time (SNI) -/

/-- Table II, `⟦·⟧^seq_arch` column: N for all four programs. They load `A[10]`
architecturally, and `⟦·⟧^seq_arch` exposes the value.

Proof: By computation. -/
theorem tableII_not_CT_arch :
    ¬ generallyCT πA (contract .seq .arch) P2 ∧ ¬ generallyCT πA (contract .seq .arch) P2f ∧
    ¬ generallyCT πA (contract .seq .arch) P2' ∧ ¬ generallyCT πA (contract .seq .arch) P2'f :=
  ⟨not_ni_by (rArch P2) (fun _ _ h => contract_of_runC h) memA_low (by decide),
   not_ni_by (rArch P2f) (fun _ _ h => contract_of_runC h) memA_low (by decide),
   not_ni_by (rArch P2') (fun _ _ h => contract_of_runC h) memA_low (by decide),
   not_ni_by (rArch P2'f) (fun _ _ h => contract_of_runC h) memA_low (by decide)⟩

/-- Table II, `P2` w.r.t. `⟦·⟧^spec_ct`: N. The speculative load from `B` shows `A[10]`.

Proof: By computation. -/
theorem P2_not_SNI_spec : ¬ SNI πA (contract (.spec win) .ct) P2 :=
  not_rel_by (rCt P2) (rSpec P2) (fun _ _ h => contract_of_runC h)
    (fun _ _ h => contract_of_runC h) memA_low (by decide)

/-- Table II, `P2'` w.r.t. `⟦·⟧^spec_ct`: N.

Proof: By computation. -/
theorem P2'_not_SNI_spec : ¬ SNI πA (contract (.spec win) .ct) P2' :=
  not_rel_by (rCt P2') (rSpec P2') (fun _ _ h => contract_of_runC h)
    (fun _ _ h => contract_of_runC h) memA_low (by decide)

/-- Table II, `P2'` w.r.t. `⟦·⟧^{seq-spec}_{ct-pc}`: N.

Proof: By computation. -/
theorem P2'_not_SNI_ctpc : ¬ SNI πA (ctpc win) P2' :=
  not_rel_by (rCt P2') (rCtpc P2') (fun _ _ h => contract_of_runC h)
    (fun _ _ h => ctpc_of_run h) memA_low (by decide)

/-- Table II, the entries "Y, SNI" on the pair `memA₀`, `memA₁`.

Proof: By computation. -/
theorem tableII_agrees :
    rCtpc P2 memA₀ = rCtpc P2 memA₁ ∧
    rSpec P2f memA₀ = rSpec P2f memA₁ ∧ rCtpc P2f memA₀ = rCtpc P2f memA₁ ∧
    rSpec P2'f memA₀ = rSpec P2'f memA₁ ∧ rCtpc P2'f memA₀ = rCtpc P2'f memA₁ := by
  decide

end Tables

end MuAsm

end File_Programming

/-! ## From Processor.lean -/

section File_Processor

/-
Step 5: processors for µASM, and the contracts they satisfy (§V and §VI of the paper).

Hardware model. The paper's hardware semantics is parametric in the cache, the branch predictor and
the scheduler, and the adversary sees `A(µ) = ⟨buf↓, cs, bp, sc⟩`. This file keeps that structure
at the granularity of one instruction:
* `Cache`: the paper's cache interface (`access`, `update`; Table III), for any model.
* A processor is a leak-producing step function on its own states, a data-independent `shape` of
  the in-flight work (the analogue of `buf↓`: which instructions are in flight and where) and the
  address of the instruction fetch.
* `hwStep`: one hardware step. The cache is updated with the fetched instruction's address and with
  every data address the step touches; the adversary observes the shape and the new cache.

Processors:
* `seqHw`: in-order, no speculation (`seq`, §VI-A). One hardware step per instruction, which is the
  `fetch`, `execute 1`, `retire` round of the sequential scheduler.
* `specHw`: always mispredicts and runs the wrong path for `w` steps before rolling back, with the
  cache keeping what the wrong path touched (the effect of Spectre v1).

Results:
* `hw_lockstep`: the general argument. If two configurations with the same contract trace stay in
  lock-step (same shape, same number of leaks per step, and the same next shape when the leaks look
  the same), their hardware traces are equal.
* `seq_satisfies`: `{|·|}_seq ⊢ ⟦·⟧^seq_o` for both observers, any cache (Theorem 2).
* `spec_satisfies`: `{|·|}_spec ⊢ ⟦·⟧^spec_o` for both observers, any cache (Theorem 1, for this
  processor).
* `spec_not_seq_ct`: `{|·|}_spec ⊬ ⟦·⟧^seq_ct`, on Example 1.

Lean 4 core only, like `MuAsm.lean`.
-/

namespace MuAsm

/-! ## Microarchitectural components -/

/-- A cache model (Table III): states, the initial state, whether an access hits, and the update
on an access. States only track addresses. -/
structure Cache where
  /-- Cache states. -/
  St : Type
  /-- The initial state (invalidated cache). -/
  init : St
  /-- `access cs n`: whether accessing `n` in `cs` hits. -/
  access : St → Nat → Bool
  /-- `update cs n`: the state after accessing `n`. -/
  update : St → Nat → St

/-- The cache after accessing the addresses `as` in order.

Arguments:
* `C`: the cache model.
* `cs`: the current state.
* `as`: the addresses. -/
def touch (C : Cache) (cs : C.St) (as : List Nat) : C.St :=
  as.foldl C.update cs

/-- The data address a leak touches, if any. -/
def Leak.addr : Leak → Option Nat
  | .pc _ => none
  | .load n _ => some n
  | .store n => some n

/-- Both observers see a `pc` leak as it is.

Proof: By cases on the observer. -/
theorem view_pc (o : Observer) (ℓ : Loc) : o.view (.pc ℓ) = .pc ℓ := by
  cases o <;> rfl

/-- Leaks that look the same to an observer touch the same address.

Arguments:
* `o`: the observer.
* `h`: the leaks look the same.

Proof: Both observers show the address of loads and stores. -/
theorem view_addr (o : Observer) {l l' : Leak} (h : o.view l = o.view l') : l.addr = l'.addr := by
  cases o <;> cases l <;> cases l' <;> simp_all [Observer.view, Leak.addr]

/-- Leak lists that look the same touch the same addresses.

Arguments:
* `o`: the observer.
* the hypothesis: the lists look the same.

Proof: By induction, with `view_addr`. -/
theorem filterMap_addr_eq (o : Observer) :
    ∀ {ls ls' : List Leak}, ls.map o.view = ls'.map o.view →
      ls.filterMap Leak.addr = ls'.filterMap Leak.addr
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | l :: ls, l' :: ls', h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [List.filterMap_cons, List.filterMap_cons, view_addr o h.1, filterMap_addr_eq o h.2]

/-! ## Hardware steps and traces -/

/-- One hardware step on top of a leak-producing step: the cache is updated with the fetch address
and the data addresses touched; the adversary observes the shape before the step and the new cache.

Arguments:
* `C`: the cache model.
* `step`: the processor's step.
* `shape`: the data-independent view of the in-flight work.
* `fetchAddr`: the address of the instruction fetch. -/
def hwStep {S Sh : Type} (C : Cache) (step : LStep S Leak) (shape : S → Sh)
    (fetchAddr : S → Option Nat) : LStep (S × C.St) (Sh × C.St) := fun c =>
  (step c.1).map fun r =>
    let cs₁ := touch C c.2 ((fetchAddr c.1).toList ++ r.1.filterMap Leak.addr)
    ([(shape c.1, cs₁)], (r.2, cs₁))

section Steps

variable {S Sh : Type} (C : Cache) (step : LStep S Leak) (shape : S → Sh)
  (fetchAddr : S → Option Nat)

/-- A final configuration is final for the hardware.

Proof: By definition. -/
theorem hwStep_none {s : S} {cs : C.St} (h : step s = none) :
    hwStep C step shape fetchAddr (s, cs) = none := by
  first
    | exact congrArg (Option.map _) h
    | simp [hwStep, h]

/-- A step of the processor is a hardware step.

Proof: By definition. -/
theorem hwStep_some {s s₁ : S} {cs : C.St} {ls : List Leak} (h : step s = some (ls, s₁)) :
    hwStep C step shape fetchAddr (s, cs) =
      some ([(shape s, touch C cs ((fetchAddr s).toList ++ ls.filterMap Leak.addr))],
        (s₁, touch C cs ((fetchAddr s).toList ++ ls.filterMap Leak.addr))) := by
  first
    | exact congrArg (Option.map _) h
    | simp [hwStep, h]

end Steps

-- `observe_of_some` (a step seen through an observer) is the theorem of the same name in the
-- Runs part above: this file had an identical copy, removed in the merged file.

/-- A final observed step is final.

Proof: Otherwise the observed step is `some`. -/
theorem step_none_of_observe {S : Type} {o : Observer} {step : LStep S Leak} {s : S}
    (h : observe o step s = none) : step s = none := by
  cases hs : step s with
  | none => rfl
  | some r =>
    obtain ⟨ls, s₁⟩ := r
    rw [observe_of_some hs] at h
    cases h

/-- An observed step comes from a step with those leaks.

Proof: By cases on the step. -/
theorem step_some_of_observe {S : Type} {o : Observer} {step : LStep S Leak} {s s₁ : S}
    {obs : List Obs} (h : observe o step s = some (obs, s₁)) :
    ∃ ls, step s = some (ls, s₁) ∧ obs = ls.map o.view := by
  cases hs : step s with
  | none =>
    have h' : observe o step s = none := by
      first
        | exact congrArg (Option.map _) hs
        | simp [observe, hs]
    rw [h'] at h
    cases h
  | some r =>
    obtain ⟨ls, s₂⟩ := r
    rw [observe_of_some hs] at h
    injection h with h'
    injection h' with h1 h2
    subst h2
    exact ⟨ls, rfl, h1.symm⟩

/-! ## The general argument -/

/-- Lock-step contract satisfaction. Let `Same` relate configurations whose in-flight work has the
same shape. If
* `Same` configurations are final together (`hnone`),
* their steps have the same number of leaks (`hlen`),
* their next configurations are `Same` when the leaks look the same to `o` (`hnext`),
* and they have the same shape and fetch address (`hshape`),
then two `Same` configurations with the same observed trace have the same hardware trace.

Arguments:
* `C`, `step`, `shape`, `fetchAddr`: the hardware.
* `o`: the observer of the contract.
* `Same`: the lock-step relation.
* `hr`, `hr'`: the two runs have the same observed trace.
* `hS`: the start configurations are `Same`.
* `hw`, `hw'`: the hardware runs, from the same cache.

Proof: By induction on the first run. Each step has as many leaks on both sides (`hlen`), so the
common trace splits at the same point and the leaks of the step look the same; then the next
configurations are `Same` (`hnext`), the shapes agree (`hshape`), and the caches touched the same
addresses (`filterMap_addr_eq`). -/
theorem hw_lockstep {S Sh : Type} (C : Cache) (step : LStep S Leak) (shape : S → Sh)
    (fetchAddr : S → Option Nat) (o : Observer) (Same : S → S → Prop)
    (hnone : ∀ s s', Same s s' → (step s = none ↔ step s' = none))
    (hlen : ∀ s s' ls ls' s₁ s₁', Same s s' → step s = some (ls, s₁) →
      step s' = some (ls', s₁') → ls.length = ls'.length)
    (hnext : ∀ s s' ls ls' s₁ s₁', Same s s' → step s = some (ls, s₁) →
      step s' = some (ls', s₁') → ls.map o.view = ls'.map o.view → Same s₁ s₁')
    (hshape : ∀ s s', Same s s' → shape s = shape s' ∧ fetchAddr s = fetchAddr s')
    {s s' : S} {t : List Obs} {cs : C.St} {w w' : List (Sh × C.St)}
    (hr : Run (observe o step) s t) (hr' : Run (observe o step) s' t) (hS : Same s s')
    (hw : Run (hwStep C step shape fetchAddr) (s, cs) w)
    (hw' : Run (hwStep C step shape fetchAddr) (s', cs) w') : w = w' := by
  induction hr generalizing s' cs w w' with
  | halt hs =>
    have h₀ := step_none_of_observe hs
    have h₀' := (hnone _ _ hS).mp h₀
    cases hw with
    | halt _ =>
      cases hw' with
      | halt _ => rfl
      | next hx _ =>
        rw [hwStep_none C step shape fetchAddr h₀'] at hx
        cases hx
    | next hx _ =>
      rw [hwStep_none C step shape fetchAddr h₀] at hx
      cases hx
  | @next s s₁ obs t₁ hs hrun ih =>
    obtain ⟨ls, hls, rfl⟩ := step_some_of_observe hs
    cases hs' : step s' with
    | none =>
      rw [(hnone _ _ hS).mpr hs'] at hls
      cases hls
    | some r =>
      obtain ⟨ls', s₁'⟩ := r
      have hobs' : observe o step s' = some (ls'.map o.view, s₁') := observe_of_some hs'
      generalize hT : ls.map o.view ++ t₁ = T at hr'
      cases hr' with
      | halt hx =>
        rw [hobs'] at hx
        cases hx
      | @next _ s₂ obs' t₂ hx hrun' =>
        rw [hobs'] at hx
        injection hx with hx'
        injection hx' with e1 e2
        subst e1
        subst e2
        have hl := hlen _ _ _ _ _ _ hS hls hs'
        obtain ⟨hobs, rfl⟩ := List.append_inj hT (by simp [hl])
        have hS₁ := hnext _ _ _ _ _ _ hS hls hs' hobs
        obtain ⟨hsh, hf⟩ := hshape _ _ hS
        cases hw with
        | halt hx =>
          rw [hwStep_some C step shape fetchAddr hls] at hx
          cases hx
        | @next _ c₁ wo w₁ hx hw₁ =>
          cases hw' with
          | halt hx' =>
            rw [hwStep_some C step shape fetchAddr hs'] at hx'
            cases hx'
          | @next _ c₁' wo' w₁' hx' hw₁' =>
            rw [hwStep_some C step shape fetchAddr hls] at hx
            rw [hwStep_some C step shape fetchAddr hs'] at hx'
            injection hx with hx₁
            injection hx₁ with ewo ec
            injection hx' with hx₁'
            injection hx₁' with ewo' ec'
            subst ewo
            subst ec
            subst ewo'
            subst ec'
            have hcs : touch C cs ((fetchAddr s').toList ++ ls'.filterMap Leak.addr) =
                touch C cs ((fetchAddr s).toList ++ ls.filterMap Leak.addr) := by
              rw [← hf, ← filterMap_addr_eq o hobs]
            rw [hcs] at hw₁'
            rw [hsh, hcs, ih hrun' hS₁ hw₁ hw₁']

/-! ## The in-order processor (`seq`) -/

/-- The number of leaks of an instruction. -/
def leakCount : Option Instr → Nat
  | none => 0
  | some .skip => 0
  | some (.assign _ _) => 0
  | some (.load _ _) => 1
  | some (.store _ _) => 1
  | some (.jmp _) => 1
  | some (.beqz _ _) => 1
  | some .spbarr => 0

/-- The program counter an observation shows, if it is a `pc` observation. -/
def Obs.pcOf : Obs → Loc
  | .pc ℓ => ℓ
  | _ => none

/-- The next program counter after the instruction at `ℓ`, from what the step showed: jumps and
branches show it, other instructions go to `ℓ + 1`.

Arguments:
* `p`: the program.
* `ℓ`: the current program counter.
* `obs`: what the step showed. -/
def nextPc (p : Prog) (ℓ : Nat) (obs : List Obs) : Loc :=
  match fetch p ℓ with
  | none => none
  | some .skip => some (ℓ + 1)
  | some (.assign _ _) => some (ℓ + 1)
  | some (.load _ _) => some (ℓ + 1)
  | some (.store _ _) => some (ℓ + 1)
  | some (.jmp _) => (obs.headD (.pc none)).pcOf
  | some (.beqz _ _) => (obs.headD (.pc none)).pcOf
  | some .spbarr => some (ℓ + 1)

/-- An architectural step from a running state is not final.

Proof: Every instruction (and running past the end) takes a step. -/
theorem archStep_ne_none {p : Prog} {σ : Arch} {ℓ : Nat} (hpc : σ.pc = some ℓ) :
    archStep p σ ≠ none := by
  unfold archStep
  rw [hpc]
  cases hf : fetch p ℓ with
  | none => simp [hf]
  | some i => cases i <;> simp [hf]

/-- An architectural step is final exactly when the program has terminated.

Proof: `archStep_halted` and `archStep_ne_none`. -/
theorem archStep_none_iff {p : Prog} {σ : Arch} : archStep p σ = none ↔ σ.pc = none := by
  constructor
  · intro h
    cases hpc : σ.pc with
    | none => rfl
    | some ℓ => exact absurd h (archStep_ne_none hpc)
  · exact archStep_halted

/-- The shape of an architectural step: its number of leaks only depends on the instruction, and
its next program counter on the instruction and on what the step showed.

Arguments:
* `o`: the observer.
* `hpc`: the program counter.
* `h`: the step.

Proof: By cases on the instruction. -/
theorem archStep_shape (o : Observer) {p : Prog} {σ σ₁ : Arch} {ℓ : Nat} {ls : List Leak}
    (hpc : σ.pc = some ℓ) (h : archStep p σ = some (ls, σ₁)) :
    ls.length = leakCount (fetch p ℓ) ∧ σ₁.pc = nextPc p ℓ (ls.map o.view) := by
  unfold archStep at h
  rw [hpc] at h
  cases hf : fetch p ℓ with
  | none =>
    simp only [hf] at h
    injection h with h'
    injection h' with e1 e2
    subst e1
    subst e2
    simp [leakCount, nextPc, hf]
  | some i =>
    cases i <;>
      (simp only [hf] at h
       injection h with h'
       injection h' with e1 e2
       subst e1
       subst e2
       simp [leakCount, nextPc, hf, view_pc, Obs.pcOf])

/-- The data-independent view of the in-order processor: the program counter and the instruction
there. -/
def seqShape (p : Prog) (σ : Arch) : Loc × Option Instr := (σ.pc, σ.pc.bind (fetch p))

/-- `{|·|}_seq`: the hardware trace of the in-order processor with cache `C`.

Arguments:
* `C`: the cache model. -/
def seqHw (C : Cache) : Prog → Mem → List ((Loc × Option Instr) × C.St) → Prop :=
  fun p m w => Run (hwStep C (archStep p) (seqShape p) Arch.pc) (Arch.init m, C.init) w

/-- Theorem 2: the in-order processor satisfies `⟦·⟧^seq_o`, for both observers and any cache.

Proof: `hw_lockstep` with `Same σ σ' := σ.pc = σ'.pc`: the instruction, hence the number of leaks
and the shape, only depends on `pc` (`archStep_shape`), and the next `pc` is shown by jumps and
branches. -/
theorem seq_satisfies (C : Cache) (o : Observer) : Satisfies (seqHw C) (contract .seq o) := by
  intro p m m' t w w' hc hc' hw hw'
  refine hw_lockstep C (archStep p) (seqShape p) Arch.pc o (fun σ σ' => σ.pc = σ'.pc)
    ?_ ?_ ?_ ?_ hc hc' rfl hw hw'
  · intro σ σ' hS
    rw [archStep_none_iff, archStep_none_iff, hS]
  · intro σ σ' ls ls' σ₁ σ₁' hS h h'
    cases hpc : σ.pc with
    | none =>
      rw [archStep_halted hpc] at h
      cases h
    | some ℓ =>
      rw [(archStep_shape o hpc h).1, (archStep_shape o (hS.symm.trans hpc) h').1]
  · intro σ σ' ls ls' σ₁ σ₁' hS h h' hv
    cases hpc : σ.pc with
    | none =>
      rw [archStep_halted hpc] at h
      cases h
    | some ℓ =>
      show σ₁.pc = σ₁'.pc
      rw [(archStep_shape o hpc h).2, (archStep_shape o (hS.symm.trans hpc) h').2, hv]
  · intro σ σ' hS
    refine ⟨?_, hS⟩
    unfold seqShape
    rw [hS]

/-- Theorem 2 for `ct`. -/
theorem seq_satisfies_ct (C : Cache) : Satisfies (seqHw C) (contract .seq .ct) :=
  seq_satisfies C .ct

/-! ## The always-mispredicting processor (`spec`) -/

/-- The shape of one entry of the stack: its program counter and window. -/
def shp (x : Arch × Window) : Loc × Window := (x.1.pc, x.2)

/-- The data-independent view of the speculating processor: the program counter and window of
every path in flight. -/
def specShape (c : SpecConf) : List (Loc × Window) := c.map shp

/-- The address of the instruction fetch: the program counter of the current path. -/
def specFetch (c : SpecConf) : Option Nat := ((specShape c).head?).bind Prod.fst

/-- `{|·|}_spec`: the hardware trace of the speculating processor with window `w` and cache `C`.

Arguments:
* `C`: the cache model.
* `w`: the speculative window. -/
def specHw (C : Cache) (w : Nat) : Prog → Mem → List (List (Loc × Window) × C.St) → Prop :=
  fun p m h => Run (hwStep C (specStep w p) specShape specFetch) ([(Arch.init m, none)], C.init) h

/-- The shapes from which the speculating processor stops: nothing in flight, or a single path that
is used up or terminated. -/
def haltShape : List (Loc × Window) → Prop
  | [] => True
  | (pc, ω) :: rest => rest = [] ∧ (ω = some 0 ∨ pc = none)

/-- The number of leaks of a step of the speculating processor, from its shape. -/
def specLen (p : Prog) : List (Loc × Window) → Nat
  | [] => 0
  | (pc, ω) :: _ =>
    if ω = some 0 then 1
    else
      match pc with
      | none => 1
      | some ℓ =>
        match fetch p ℓ with
        | some (.beqz _ _) => 1
        | some .spbarr => 0
        | i => leakCount i

/-- The shape after a step of the speculating processor, from the shape before and what the step
showed. For a branch, the step shows the mispredicted target; the correct one is the other target. -/
def specNext (w : Nat) (p : Prog) : List (Loc × Window) → List Obs → List (Loc × Window)
  | [], _ => []
  | (pc, ω) :: rest, obs =>
    if ω = some 0 then rest
    else
      match pc with
      | none => rest
      | some ℓ =>
        match fetch p ℓ with
        | some (.beqz _ t) =>
          ((obs.headD (.pc none)).pcOf, if ω = none then some w else ω.map (· - 1)) ::
            ((if (obs.headD (.pc none)).pcOf = some (ℓ + 1) then t else some (ℓ + 1)),
              ω.map (· - 1)) :: rest
        | some .spbarr => (some (ℓ + 1), if ω = none then none else some 0) :: rest
        | _ => (nextPc p ℓ obs, ω.map (· - 1)) :: rest

/-- The speculating processor stops exactly at the halting shapes.

Proof: By cases on the top of the stack; a running path always steps (`archStep_ne_none`). -/
theorem specStep_none_iff (w : Nat) (p : Prog) (c : SpecConf) :
    specStep w p c = none ↔ haltShape (c.map shp) := by
  cases c with
  | nil => simp [specStep, haltShape]
  | cons x s =>
    obtain ⟨σ, ω⟩ := x
    by_cases hω : ω = some 0
    · subst hω
      cases s with
      | nil => simp [specStep, rollback, haltShape, shp]
      | cons y s₂ =>
        obtain ⟨σ₂, ω₂⟩ := y
        simp [specStep, rollback, haltShape, shp]
    · cases hpc : σ.pc with
      | none =>
        cases s with
        | nil => simp [specStep, rollback, haltShape, shp, hω, hpc]
        | cons y s₂ =>
          obtain ⟨σ₂, ω₂⟩ := y
          simp [specStep, rollback, haltShape, shp, hω, hpc]
      | some ℓ =>
        have hne : specStep w p ((σ, ω) :: s) ≠ none := by
          cases ha : archStep p σ with
          | none => exact absurd ha (archStep_ne_none hpc)
          | some r =>
            cases hf : fetch p ℓ with
            | none => simp [specStep, hω, hpc, hf, ha]
            | some i => cases i <;> simp [specStep, hω, hpc, hf, ha]
        simp only [hne, false_iff]
        simp [haltShape, shp, hω, hpc]

/-- The shape of a step of the speculating processor: its number of leaks only depends on the
shape, and the next shape on the shape and on what the step showed.

Arguments:
* `o`: the observer.
* `h`: the step.

Proof: By cases on the top of the stack and on the instruction (ROLLBACK, BRANCH, BARRIER, STEP).
For BRANCH, the correct target is determined by the mispredicted one; for STEP,
`archStep_shape`. -/
theorem specStep_shape (o : Observer) {w : Nat} {p : Prog} {c c₁ : SpecConf} {ls : List Leak}
    (h : specStep w p c = some (ls, c₁)) :
    ls.length = specLen p (c.map shp) ∧ c₁.map shp = specNext w p (c.map shp) (ls.map o.view) := by
  cases c with
  | nil => simp [specStep] at h
  | cons x s =>
    obtain ⟨σ, ω⟩ := x
    by_cases hω : ω = some 0
    · -- ROLLBACK: the window is used up
      subst hω
      cases s with
      | nil => simp [specStep, rollback] at h
      | cons y s₂ =>
        obtain ⟨σ₂, ω₂⟩ := y
        simp [specStep, rollback] at h
        obtain ⟨rfl, rfl⟩ := h
        simp [specLen, specNext, shp, view_pc]
    · cases hpc : σ.pc with
      | none =>
        -- ROLLBACK: the path terminated
        cases s with
        | nil => simp [specStep, rollback, hω, hpc] at h
        | cons y s₂ =>
          obtain ⟨σ₂, ω₂⟩ := y
          simp [specStep, rollback, hω, hpc] at h
          obtain ⟨rfl, rfl⟩ := h
          simp [specLen, specNext, shp, hω, hpc, view_pc]
      | some ℓ =>
        cases ha : archStep p σ with
        | none => exact absurd ha (archStep_ne_none hpc)
        | some r =>
          obtain ⟨ls₀, σ₀⟩ := r
          have hsh := archStep_shape o hpc ha
          cases hf : fetch p ℓ with
          | none =>
            -- STEP past the end of the program
            simp [specStep, hω, hpc, hf, ha] at h
            obtain ⟨rfl, rfl⟩ := h
            rw [hf] at hsh
            exact ⟨by simp [specLen, shp, hω, hpc, hf, hsh.1],
              by simp [specNext, shp, hω, hpc, hf, hsh.2]⟩
          | some i =>
            cases i with
            | beqz x t =>
              -- BRANCH
              simp [specStep, hω, hpc, hf] at h
              obtain ⟨rfl, rfl⟩ := h
              refine ⟨by simp [specLen, shp, hω, hpc, hf], ?_⟩
              by_cases hx : σ.regs x = 0
              · simp [specNext, shp, hω, hpc, hf, hx, view_pc, Obs.pcOf]
              · by_cases ht : t = some (ℓ + 1)
                · simp [specNext, shp, hω, hpc, hf, hx, ht, view_pc, Obs.pcOf]
                · simp [specNext, shp, hω, hpc, hf, hx, ht, view_pc, Obs.pcOf]
            | spbarr =>
              -- BARRIER
              simp [specStep, hω, hpc, hf] at h
              obtain ⟨rfl, rfl⟩ := h
              exact ⟨by simp [specLen, shp, hω, hpc, hf], by simp [specNext, shp, hω, hpc, hf]⟩
            | skip =>
              simp [specStep, hω, hpc, hf, ha] at h
              obtain ⟨rfl, rfl⟩ := h
              rw [hf] at hsh
              exact ⟨by simp [specLen, shp, hω, hpc, hf, hsh.1],
                by simp [specNext, shp, hω, hpc, hf, hsh.2]⟩
            | assign x e =>
              simp [specStep, hω, hpc, hf, ha] at h
              obtain ⟨rfl, rfl⟩ := h
              rw [hf] at hsh
              exact ⟨by simp [specLen, shp, hω, hpc, hf, hsh.1],
                by simp [specNext, shp, hω, hpc, hf, hsh.2]⟩
            | load x e =>
              simp [specStep, hω, hpc, hf, ha] at h
              obtain ⟨rfl, rfl⟩ := h
              rw [hf] at hsh
              exact ⟨by simp [specLen, shp, hω, hpc, hf, hsh.1],
                by simp [specNext, shp, hω, hpc, hf, hsh.2]⟩
            | store x e =>
              simp [specStep, hω, hpc, hf, ha] at h
              obtain ⟨rfl, rfl⟩ := h
              rw [hf] at hsh
              exact ⟨by simp [specLen, shp, hω, hpc, hf, hsh.1],
                by simp [specNext, shp, hω, hpc, hf, hsh.2]⟩
            | jmp e =>
              simp [specStep, hω, hpc, hf, ha] at h
              obtain ⟨rfl, rfl⟩ := h
              rw [hf] at hsh
              exact ⟨by simp [specLen, shp, hω, hpc, hf, hsh.1],
                by simp [specNext, shp, hω, hpc, hf, hsh.2]⟩

/-- Theorem 1, for the speculating processor: it satisfies `⟦·⟧^spec_o`, for both observers and
any cache.

Proof: `hw_lockstep` with `Same c c' := c.map shp = c'.map shp` and `specStep_none_iff`,
`specStep_shape`. -/
theorem spec_satisfies (C : Cache) (w : Nat) (o : Observer) :
    Satisfies (specHw C w) (contract (.spec w) o) := by
  intro p m m' t h h' hc hc' hw hw'
  refine hw_lockstep C (specStep w p) specShape specFetch o (fun c c' => c.map shp = c'.map shp)
    ?_ ?_ ?_ ?_ hc hc' rfl hw hw'
  · intro c c' hS
    rw [specStep_none_iff, specStep_none_iff, hS]
  · intro c c' ls ls' c₁ c₁' hS h₁ h₁'
    rw [(specStep_shape o h₁).1, (specStep_shape o h₁').1, hS]
  · intro c c' ls ls' c₁ c₁' hS h₁ h₁' hv
    show c₁.map shp = c₁'.map shp
    rw [(specStep_shape o h₁).2, (specStep_shape o h₁').2, hS, hv]
  · intro c c' hS
    refine ⟨hS, ?_⟩
    unfold specFetch specShape
    rw [hS]

/-! ## Speculation breaks the sequential contract (Example 1) -/

/-- A concrete cache: the list of accessed addresses, most recent first. -/
abbrev listCache : Cache where
  St := List Nat
  init := []
  access cs n := cs.contains n
  update cs n := n :: cs

/-- The hardware run of Example 1 on the speculating processor, with window `10`, from memory `m`.

Arguments:
* `m`: the memory. -/
def example1Hw (m : Mem) : Option (List (List (Loc × Window) × List Nat)) :=
  runN (hwStep listCache (specStep 10 Example1.prog) specShape specFetch) 30
    ([(Arch.init m, none)], listCache.init)

/-- Both runs terminate, and their hardware traces differ: the wrong path loads from `300` or
`364`, and the cache keeps it.

Proof: By computation. -/
theorem example1Hw_differ :
    (example1Hw Example1.mem₀).isSome ∧ (example1Hw Example1.mem₁).isSome ∧
      example1Hw Example1.mem₀ ≠ example1Hw Example1.mem₁ := by
  decide

/-- The speculating processor does not satisfy `⟦·⟧^seq_ct`: in Example 1, `mem₀` and `mem₁` have
the same `⟦·⟧^seq_ct` trace (`seq_ct_same`) but different hardware traces.

Proof: `example1Hw_differ` and `Example1.seq_ct_same`. -/
theorem spec_not_seq_ct : ¬ Satisfies (specHw listCache 10) (contract .seq .ct) := by
  intro hsat
  obtain ⟨h₀, h₁, hne⟩ := example1Hw_differ
  obtain ⟨w₀, e₀⟩ := Option.isSome_iff_exists.mp h₀
  obtain ⟨w₁, e₁⟩ := Option.isSome_iff_exists.mp h₁
  have heq := hsat Example1.prog Example1.mem₀ Example1.mem₁ _ w₀ w₁
    Example1.seq_ct_same.1 Example1.seq_ct_same.2 (runN_sound e₀) (runN_sound e₁)
  rw [e₀, e₁, heq] at hne
  exact hne rfl

/-- The in-order processor satisfies `⟦·⟧^seq_ct` with the same cache, so on Example 1 its hardware
traces agree. -/
example : Satisfies (seqHw listCache) (contract .seq .ct) := seq_satisfies_ct listCache

#eval example1Hw Example1.mem₀
#eval example1Hw Example1.mem₁

end MuAsm

end File_Processor

/-! ## From OoO.lean -/

section File_OoO

/-
§V of the paper: the out-of-order processor, parametric in the cache, the branch predictor and the
pipeline scheduler (Table III), and the adversary that observes the data-independent projection
of the reorder buffer, the cache, the predictor and the scheduler (§V-C).

Hardware states `⟨m, a, buf, cs, bp, sc⟩` (`Hw`):
* `buf`, the reorder buffer: commands `i@T`, where `T` is `ε` (`none`) or the address of the
  branch whose prediction produced the command. Commands are µASM instructions whose expressions
  may be resolved to values (`Cmd`), plus `pc ← e` / `pc ← ℓ`.
* `cs`, `bp`, `sc`: the states of the cache, the predictor and the scheduler.

Steps (rule STEP): the scheduler chooses a directive `d = next(sc)`; one pipeline step `⇒d` runs
(`fetch`, `execute i`, `retire`); then `sc' = update(sc, buf'↓)`. If the chosen pipeline step
cannot run (a full buffer, an unresolved operand, …), the step stalls: nothing changes but the
scheduler. Choices made where the paper defers to its technical report:
* fetching an address with no instruction appends `pc ← ⊥` (the program terminates, as in the
  architectural semantics of `MuAsm.lean`);
* a load waits for every earlier store and barrier (EXECUTE-LOAD-HIT has `store ∉ buf`,
  `spbarr ∉ buf`); a load miss only updates the cache, like FETCH-MISS;
* a branch resolves when its condition register is known: if the prediction was right the tag is
  removed, otherwise later commands are squashed (EXECUTE-BRANCH-ROLLBACK); both update the
  predictor with the outcome.

`gate` restricts which loads may execute: `noGate` for the baseline, and the eager-delay of
`loadDelay` in `Countermeasures.lean`.

Hardware traces: `{|p|}(σ) = A(µ₀) · … · A(µₙ)` (`hwSem`), with `A(µ) = ⟨buf↓, cs, bp, sc⟩`.

Lean 4 core only.
-/

namespace MuAsm.OoO

/-! ## Components (Table III) -/

/-- Caches: states only track addresses; `access` says whether an access hits. -/
structure Cache where
  /-- Cache states. -/
  St : Type
  /-- The initial (invalidated) state. -/
  init : St
  /-- `access cs ℓ`: whether accessing `ℓ` hits. -/
  access : St → Nat → Bool
  /-- `update cs ℓ`: the state after accessing `ℓ`. -/
  update : St → Nat → St

/-- Branch predictors. -/
structure Predictor where
  /-- Predictor states. -/
  St : Type
  /-- The initial state. -/
  init : St
  /-- `predict bp ℓ`: the predicted target of the branch at `ℓ`. -/
  predict : St → Nat → Loc
  /-- `update bp ℓ t`: record that the branch at `ℓ` went to `t`. -/
  update : St → Nat → Loc → St

/-- Scheduler directives. -/
inductive Dir where
  /-- Fetch the instruction at the program counter. -/
  | fetch
  /-- Execute the `i`-th command of the buffer (from `1`). -/
  | execute (i : Nat)
  /-- Retire the first command of the buffer. -/
  | retire
  deriving DecidableEq, Repr

/-! ## The reorder buffer -/

/-- Commands of the reorder buffer. -/
inductive Cmd where
  | skip
  | spbarr
  /-- `x ← e`, not yet evaluated. -/
  | assign (x : Reg) (e : Expr)
  /-- `x ← v`, resolved; `v = none` is `⊥`. -/
  | value (x : Reg) (v : Option Nat)
  /-- `load x, e`, not yet performed. -/
  | load (x : Reg) (e : Expr)
  /-- `store x, e`, not yet resolved. -/
  | store (x : Reg) (e : Expr)
  /-- `store v, n`, resolved: write `v` at `n` on retirement. -/
  | storeR (v n : Nat)
  /-- `pc ← e`, not yet evaluated (indirect jump). -/
  | jump (e : Expr)
  /-- `pc ← ℓ`, resolved; `ℓ = none` is `⊥`. -/
  | setPc (t : Loc)
  deriving DecidableEq, Repr

/-- Buffer entries `i@T`: `T = none` is `ε`, `T = some ℓ` marks a prediction for the branch at
`ℓ`. -/
structure Entry where
  cmd : Cmd
  tag : Option Nat
  deriving DecidableEq, Repr

/-- Reorder buffers. -/
abbrev Buf := List Entry

/-- Resolved (`R`) or unresolved (`UR`) parts in `buf↓`. -/
inductive Res where
  | R
  | UR
  deriving DecidableEq, Repr

/-- The data-independent projection of a command: expressions and values become `R` or `UR`. -/
inductive CmdShape where
  | skip
  | spbarr
  | assign (x : Reg) (r : Res)
  | load (x : Reg)
  | store (r : Res)
  | pc (r : Res)
  deriving DecidableEq, Repr

/-- Projected entries. -/
abbrev EntryShape := CmdShape × Option Nat

/-- The projection of a command. -/
def Cmd.shape : Cmd → CmdShape
  | .skip => .skip
  | .spbarr => .spbarr
  | .assign x _ => .assign x .UR
  | .value x _ => .assign x .R
  | .load x _ => .load x
  | .store _ _ => .store .UR
  | .storeR _ _ => .store .R
  | .jump _ => .pc .UR
  | .setPc _ => .pc .R

/-- The projection of an entry. -/
def Entry.shape (e : Entry) : EntryShape := (e.cmd.shape, e.tag)

/-- `buf↓`. -/
def shapes (b : Buf) : List EntryShape := b.map Entry.shape

/-- Pipeline schedulers: they see only `buf↓`. -/
structure Scheduler where
  /-- Scheduler states. -/
  St : Type
  /-- The initial state. -/
  init : St
  /-- The next directive. -/
  next : St → Dir
  /-- The new state, from `buf'↓`. -/
  update : St → List EntryShape → St

/-! ## Partial assignments and `apl` -/

/-- Register assignments with unknown values (`⊥`). -/
abbrev PRegs := Reg → Option Nat

/-- `a[x ↦ v]` on partial assignments. -/
def pupd (a : PRegs) (x : Reg) (v : Option Nat) : PRegs := fun y => if y = x then v else a y

/-- `(|e|)(a)` on a partial assignment: `⊥` if a register it reads is `⊥`. -/
def evalP (a : PRegs) : Expr → Option Nat
  | .const n => some n
  | .reg x => a x
  | .un op e => (evalP a e).map op.eval
  | .bin op e₁ e₂ => (evalP a e₁).bind fun v₁ => (evalP a e₂).map (op.eval v₁)
  | .ite c e₁ e₂ => (evalP a c).bind fun v => if v = 0 then evalP a e₂ else evalP a e₁

/-- On a total assignment, partial evaluation is evaluation.

Proof: By induction on the expression. -/
theorem evalP_total (a : Regs) (e : Expr) : evalP (fun x => some (a x)) e = some (evalExpr a e) := by
  induction e with
  | const n => rfl
  | reg x => rfl
  | un op e ih => simp [evalP, evalExpr, ih]
  | bin op e₁ e₂ ih₁ ih₂ => simp [evalP, evalExpr, ih₁, ih₂]
  | ite c e₁ e₂ ihc ih₁ ih₂ =>
    by_cases h : evalExpr a c = 0 <;> simp [evalP, evalExpr, ihc, ih₁, ih₂, h]

/-- Whether an entry is a barrier. -/
def isBar (e : Entry) : Bool :=
  match e.cmd with
  | .spbarr => true
  | _ => false

/-- Whether an entry is a store. -/
def isStoreE (e : Entry) : Bool :=
  match e.cmd with
  | .store _ _ => true
  | .storeR _ _ => true
  | _ => false

/-- The effect of one in-flight command on the registers and the program counter. -/
def aplStep (st : PRegs × Loc) (e : Entry) : PRegs × Loc :=
  match e.cmd with
  | .assign x _ => (pupd st.1 x none, st.2)
  | .value x v => (pupd st.1 x v, st.2)
  | .load x _ => (pupd st.1 x none, st.2)
  | .jump _ => (st.1, none)
  | .setPc t => (st.1, t)
  | _ => st

/-- `apl(buf, a)`: the registers and program counter after the pending changes of `buf`, with `⊥`
for unresolved values; everything is `⊥` behind a barrier.

Arguments:
* `b`: the buffer.
* `a`: the committed registers.
* `pc`: the committed program counter. -/
def apl (b : Buf) (a : Regs) (pc : Loc) : PRegs × Loc :=
  if b.any isBar then (fun _ => none, none) else b.foldl aplStep (fun x => some (a x), pc)

/-- With nothing in flight, `apl` is the committed state.

Proof: By definition. -/
theorem apl_nil (a : Regs) (pc : Loc) : apl [] a pc = (fun x => some (a x), pc) := by
  simp [apl]

/-- `(|e|)(apl(pre, a))`, the value of an operand for the command after `pre`. With nothing in
flight the value is computed directly, which is the same thing (`evalPre_eq`) and lets in-order
execution compute by definition.

Arguments:
* `pre`: the commands before the executed one.
* `a`, `pc`: the committed registers and program counter.
* `e`: the expression. -/
def evalPre (pre : Buf) (a : Regs) (pc : Loc) (e : Expr) : Option Nat :=
  match pre with
  | [] => some (evalExpr a e)
  | _ => evalP (apl pre a pc).1 e

/-- `evalPre` is evaluation under `apl`.

Proof: With nothing in flight, `evalP_total`; otherwise by definition. -/
theorem evalPre_eq (pre : Buf) (a : Regs) (pc : Loc) (e : Expr) :
    evalPre pre a pc e = evalP (apl pre a pc).1 e := by
  cases pre with
  | nil => exact (evalP_total a e).symm
  | cons _ _ => rfl

/-- The target of the branch at `ℓ` to `t`, when its condition register holds `v`. -/
def brTarget (ℓ : Nat) (t : Loc) (v : Nat) : Loc := if v = 0 then t else some (ℓ + 1)

/-- The commands younger than a resolved branch: kept if the prediction was right (`ok`),
squashed otherwise. -/
def keepIf (ok : Bool) (post : Buf) : Buf := post.filter fun _ => ok

/-! ## Hardware states and steps -/

/-- Hardware states `⟨m, a, buf, cs, bp, sc⟩`. -/
structure Hw (C : Cache) (B : Predictor) (S : Scheduler) where
  arch : Arch
  buf : Buf
  cs : C.St
  bp : B.St
  sc : S.St

section Steps

variable {C : Cache} {B : Predictor} {S : Scheduler}

/-- The commands appended when fetching the instruction `i` at `ℓ` (FETCH rules): a predicted
`pc ← ℓ'@ℓ` for branches, `pc ← e` for jumps, `i · pc ← ℓ + 1` otherwise, and `pc ← ⊥` past the
end of the program (`i = none`).

Arguments:
* `B`: the predictor.
* `bp`: the predictor state.
* `ℓ`: the address.
* `i`: the instruction there. -/
def fetchCmdsOf (B : Predictor) (bp : B.St) (ℓ : Nat) : Option Instr → Buf
  | none => [⟨.setPc none, none⟩]
  | some .skip => [⟨.skip, none⟩, ⟨.setPc (some (ℓ + 1)), none⟩]
  | some .spbarr => [⟨.spbarr, none⟩, ⟨.setPc (some (ℓ + 1)), none⟩]
  | some (.assign x e) => [⟨.assign x e, none⟩, ⟨.setPc (some (ℓ + 1)), none⟩]
  | some (.load x e) => [⟨.load x e, none⟩, ⟨.setPc (some (ℓ + 1)), none⟩]
  | some (.store x e) => [⟨.store x e, none⟩, ⟨.setPc (some (ℓ + 1)), none⟩]
  | some (.jmp e) => [⟨.jump e, none⟩]
  | some (.beqz _ _) => [⟨.setPc (B.predict bp ℓ), some ℓ⟩]

/-- The commands appended when fetching at `ℓ` in program `p`. -/
def fetchCmds (B : Predictor) (p : Prog) (bp : B.St) (ℓ : Nat) : Buf :=
  fetchCmdsOf B bp ℓ (fetch p ℓ)

/-- `⇒fetch`: if the buffer is not full and the next program counter is known, access the cache
there; on a hit, append the fetched commands (FETCH-…-HIT), on a miss only update the cache
(FETCH-MISS).

Arguments:
* `p`: the program.
* `w`: the size of the reorder buffer.
* `h`: the state. -/
def fetchStep (p : Prog) (w : Nat) (h : Hw C B S) : Hw C B S :=
  if h.buf.length < w then
    match (apl h.buf h.arch.regs h.arch.pc).2 with
    | none => h
    | some ℓ =>
      if C.access h.cs ℓ then
        { h with cs := C.update h.cs ℓ, buf := h.buf ++ fetchCmds B p h.bp ℓ }
      else
        { h with cs := C.update h.cs ℓ }
  else h

/-- `⇒execute i` on the entry `e` with the buffer `pre · e · post`.

Arguments:
* `p`: the program.
* `gate`: whether a load with this prefix may execute.
* `pre`, `e`, `post`: the buffer around the entry.
* `h`: the state. -/
def execEntry (p : Prog) (gate : Buf → Bool) (pre : Buf) (e : Entry) (post : Buf)
    (h : Hw C B S) : Hw C B S :=
  let a' := (apl pre h.arch.regs h.arch.pc).1
  let ev := evalPre pre h.arch.regs h.arch.pc
  let bar := pre.any isBar
  match e.cmd with
  | .assign x ex =>
    match ev ex with
    | some v => { h with buf := pre ++ ⟨.value x (some v), e.tag⟩ :: post }
    | none => h
  | .load x ex =>
    if bar || pre.any isStoreE || !gate pre then h
    else
      match ev ex with
      | some n =>
        if C.access h.cs n then
          { h with buf := pre ++ ⟨.value x (some (h.arch.mem n)), e.tag⟩ :: post,
                   cs := C.update h.cs n }
        else
          { h with cs := C.update h.cs n }
      | none => h
  | .store x ex =>
    match a' x, ev ex with
    | some v, some n => { h with buf := pre ++ ⟨.storeR v n, e.tag⟩ :: post }
    | _, _ => h
  | .jump ex =>
    match ev ex with
    | some n => { h with buf := pre ++ ⟨.setPc (some n), e.tag⟩ :: post }
    | none => h
  | .setPc t =>
    match e.tag with
    | none => h
    | some ℓ₀ =>
      if bar then h
      else
        match fetch p ℓ₀ with
        | some (.beqz x ℓ'') =>
          match a' x with
          | some v =>
            -- EXECUTE-BRANCH-COMMIT if the prediction `t` was right (the younger commands stay),
            -- EXECUTE-BRANCH-ROLLBACK otherwise (they are squashed); either way the entry becomes
            -- `pc ← ℓ'@ε` with the correct target and the predictor learns it
            { h with buf := pre ++ ⟨.setPc (brTarget ℓ₀ ℓ'' v), none⟩ ::
                              keepIf (decide (brTarget ℓ₀ ℓ'' v = t)) post,
                     bp := B.update h.bp ℓ₀ (brTarget ℓ₀ ℓ'' v) }
          | none => h
        | _ => h
  | _ => h

/-- `⇒execute i`: execute the `i`-th command (from `1`).

Arguments:
* `p`: the program.
* `gate`: the load gate.
* `i`: the index.
* `h`: the state. -/
def executeStep (p : Prog) (gate : Buf → Bool) (i : Nat) (h : Hw C B S) : Hw C B S :=
  match h.buf.drop (i - 1) with
  | [] => h
  | e :: post => execEntry p gate (h.buf.take (i - 1)) e post h

/-- `⇒retire`: retire the first command if it is resolved and not predicted (RETIRE-…).

Arguments:
* `h`: the state. -/
def retireStep (h : Hw C B S) : Hw C B S :=
  match h.buf with
  | ⟨.skip, none⟩ :: rest => { h with buf := rest }
  | ⟨.spbarr, none⟩ :: rest => { h with buf := rest }
  | ⟨.value x (some v), none⟩ :: rest =>
    { h with arch := { h.arch with regs := update h.arch.regs x v }, buf := rest }
  | ⟨.storeR v n, none⟩ :: rest =>
    { h with arch := { h.arch with mem := update h.arch.mem n v }, buf := rest,
             cs := C.update h.cs n }
  | ⟨.setPc t, none⟩ :: rest => { h with arch := { h.arch with pc := t }, buf := rest }
  | _ => h

/-- `⇒d`.

Arguments:
* `p`: the program.
* `w`: the size of the reorder buffer.
* `gate`: the load gate.
* the directive and the state. -/
def coreStep (p : Prog) (w : Nat) (gate : Buf → Bool) : Dir → Hw C B S → Hw C B S
  | .fetch, h => fetchStep p w h
  | .execute i, h => executeStep p gate i h
  | .retire, h => retireStep h

/-- Final states: nothing in flight and the program has terminated. -/
def Hw.final (h : Hw C B S) : Bool := h.buf.isEmpty && h.arch.pc.isNone

/-- Rule STEP.

Arguments:
* `p`: the program.
* `w`: the size of the reorder buffer.
* `gate`: the load gate.
* `h`: the state. -/
def hwStep (p : Prog) (w : Nat) (gate : Buf → Bool) (h : Hw C B S) : Option (Hw C B S) :=
  if h.final then none
  else
    let h' := coreStep p w gate (S.next h.sc) h
    some { h' with sc := S.update h.sc (shapes h'.buf) }

end Steps

/-! ## The adversary and hardware traces -/

/-- Observations of the adversary: `⟨buf↓, cs, bp, sc⟩`. -/
abbrev AObs (C : Cache) (B : Predictor) (S : Scheduler) :=
  List EntryShape × C.St × B.St × S.St

/-- `A(⟨m, a, buf, cs, bp, sc⟩) = ⟨buf↓, cs, bp, sc⟩` (§V-C). -/
def adv {C : Cache} {B : Predictor} {S : Scheduler} (h : Hw C B S) : AObs C B S :=
  (shapes h.buf, h.cs, h.bp, h.sc)

/-- Hardware steps, labelled with what the adversary sees after them.

Arguments:
* `p`: the program.
* `w`: the size of the reorder buffer.
* `gate`: the load gate. -/
def hwL {C : Cache} {B : Predictor} {S : Scheduler} (p : Prog) (w : Nat) (gate : Buf → Bool)
    (h : Hw C B S) : Option (List (AObs C B S) × Hw C B S) :=
  (hwStep p w gate h).map fun h' => ([adv h'], h')

/-- The initial hardware state for memory `m`: registers and program counter `0`, an empty buffer
and initial components.

Arguments:
* `C`, `B`, `S`: the components.
* `m`: the memory. -/
def initHw (C : Cache) (B : Predictor) (S : Scheduler) (m : Mem) : Hw C B S :=
  ⟨Arch.init m, [], C.init, B.init, S.init⟩

/-- `{|p|}(σ) = A(µ₀) · … · A(µₙ)`: the hardware trace semantics.

Arguments:
* `C`, `B`, `S`: the components.
* `w`: the size of the reorder buffer.
* `gate`: the load gate. -/
def hwSem (C : Cache) (B : Predictor) (S : Scheduler) (w : Nat) (gate : Buf → Bool) :
    Prog → Mem → List (AObs C B S) → Prop :=
  fun p m h => ∃ t, Run (hwL p w gate) (initHw C B S m) t ∧ h = adv (initHw C B S m) :: t

/-- No restriction on loads: the baseline processor. -/
def noGate : Buf → Bool := fun _ => true

/-- `{|·|}`: the baseline out-of-order processor.

Arguments:
* `C`, `B`, `S`: the components.
* `w`: the size of the reorder buffer. -/
abbrev baseHw (C : Cache) (B : Predictor) (S : Scheduler) (w : Nat) :
    Prog → Mem → List (AObs C B S) → Prop :=
  hwSem C B S w noGate

/-! ## Schedulers -/

/-- Whether a projected head can retire. -/
def retirable : CmdShape → Option Nat → Bool
  | .skip, none => true
  | .spbarr, none => true
  | .assign _ .R, none => true
  | .store .R, none => true
  | .pc .R, none => true
  | _, _ => false

/-- The directive of the sequential scheduler (§VI-A): `fetch` on an empty buffer, `retire` if
the first command is resolved, `execute 1` otherwise. -/
def seqDir : List EntryShape → Dir
  | [] => .fetch
  | (c, tag) :: _ => if retirable c tag then .retire else .execute 1

/-- The sequential scheduler: its state is its next directive. -/
abbrev seqSched : Scheduler where
  St := Dir
  init := .fetch
  next d := d
  update _ sh := seqDir sh

/-- A scheduler that follows a script of directives, then behaves like the sequential one. -/
abbrev scriptSched (script : List Dir) : Scheduler where
  St := List Dir × Dir
  init := (script, .fetch)
  next st :=
    match st.1 with
    | d :: _ => d
    | [] => st.2
  update st sh := (st.1.drop 1, seqDir sh)

/-- `{|·|}_seq`: the processor with the sequential scheduler (`seq`, §VI-A).

Arguments:
* `C`, `B`: the cache and the predictor.
* `w`: the size of the reorder buffer. -/
abbrev seqHw (C : Cache) (B : Predictor) (w : Nat) :
    Prog → Mem → List (AObs C B seqSched) → Prop :=
  hwSem C B seqSched w noGate

/-! ## Concrete components, for counterexamples -/

/-- A cache that always hits and logs every accessed address, most recent first. The log is what
a trace-based adversary probing the cache learns. -/
abbrev logCache : Cache where
  St := List Nat
  init := []
  access _ _ := true
  update cs n := n :: cs

/-- A predictor that always predicts that branches fall through. -/
abbrev fallthrough : Predictor where
  St := Unit
  init := ()
  predict _ ℓ := some (ℓ + 1)
  update _ _ _ := ()

/-! ## Contract satisfaction and its refutation -/

/-- A computed counterexample to `{|·|} ⊢ ⟦·⟧`: two memories with the same contract trace whose
hardware runs end within `n` steps with different traces.

Arguments:
* `n`: the step bound.
* `hc`, `hc'`: the contract traces.
* `h`: the computed facts about the hardware runs.

Proof: Satisfaction would make the hardware traces equal. -/
theorem not_satisfies_by {C : Cache} {B : Predictor} {S : Scheduler} {w : Nat}
    {gate : Buf → Bool} {c : Contract} {p : Prog} {m m' : Mem} {t : List Obs} (n : Nat)
    (hc : c p m t) (hc' : c p m' t)
    (h : (runN (hwL p w gate) n (initHw C B S m)).isSome = true ∧
      (runN (hwL p w gate) n (initHw C B S m')).isSome = true ∧
      runN (hwL p w gate) n (initHw C B S m) ≠ runN (hwL p w gate) n (initHw C B S m')) :
    ¬ Satisfies (hwSem C B S w gate) c := by
  intro hsat
  obtain ⟨h₁, h₂, h₃⟩ := h
  obtain ⟨t₁, e₁⟩ := Option.isSome_iff_exists.mp h₁
  obtain ⟨t₂, e₂⟩ := Option.isSome_iff_exists.mp h₂
  have e := hsat p m m' t _ _ hc hc' ⟨t₁, runN_sound e₁, rfl⟩ ⟨t₂, runN_sound e₂, rfl⟩
  apply h₃
  rw [e₁, e₂, (List.cons.inj e).2]

/-! ## Example 1 on the baseline processor

The processor fetches the whole program of Example 1, predicting that the bounds check falls
through, and executes the three loads before resolving the branch. The load from `B` touches
`300 + A[10] * 64`, which the cache keeps after the rollback. -/

namespace Example1HW

/-- Fetch the six instructions (eleven entries), then execute `load y`, `load z, A + y`,
`z ← z * 64` and `load w, B + z`; the branch is entry `5`. -/
def script : List Dir :=
  [.fetch, .fetch, .fetch, .fetch, .fetch, .fetch, .execute 1, .execute 6, .execute 8,
    .execute 10]

/-- The hardware run of Example 1 from memory `m`, on the baseline processor. -/
def run (m : Mem) : Option (List (AObs logCache fallthrough (scriptSched script))) :=
  runN (hwL (C := logCache) (B := fallthrough) (S := scriptSched script) Example1.prog 16 noGate)
    100 (initHw logCache fallthrough (scriptSched script) m)

/-- Both runs end, with different traces.

Proof: By computation. -/
theorem differ :
    (run Example1.mem₀).isSome = true ∧ (run Example1.mem₁).isSome = true ∧
      run Example1.mem₀ ≠ run Example1.mem₁ := by
  decide

/-- The baseline processor does not satisfy `⟦·⟧^seq_ct`.

Proof: `differ`, with the common `⟦·⟧^seq_ct` trace of `Example1.seq_ct_same`. -/
theorem base_not_seq_ct :
    ¬ Satisfies (baseHw logCache fallthrough (scriptSched script) 16) (contract .seq .ct) :=
  not_satisfies_by 100 Example1.seq_ct_same.1 Example1.seq_ct_same.2 differ

end Example1HW

end MuAsm.OoO

end File_OoO

/-! ## From SeqProof.lean -/

section File_SeqProof

/-
Theorem 2 of the paper: the out-of-order processor of `OoO.lean` with the sequential scheduler
satisfies the sequential constant-time contract, for every cache, every branch predictor and every
reorder buffer with room for one instruction:

  {|·|}_seq ⊢ ⟦·⟧^seq_ct            (`theorem2`)

and therefore also `⟦·⟧^seq_arch` (`theorem2_arch`).

The proof follows Appendix A of the paper, specialised to the sequential scheduler.
* Phases. Under `seq` the buffer only ever holds the commands of one instruction, in one of six
  phases (`Phase`): nothing in flight (`bnd`), fetched (`issued`), executed (`resolved`), a fetched
  jump (`jmp`), a fetched branch with its prediction (`br t`), and only `pc ← ℓ'` left (`after`).
  `hstate σ ℓ i k cs bp` is the hardware state in phase `k` of the instruction `i` at `ℓ`, started
  from the architectural state `σ`, with cache `cs` and predictor `bp`. This plays the role of the
  paper's relation `≡ⱼ` between contract and hardware states.
* Steps (`hwStep_halt`, `hwStep_fetch`, `step_mid`). One hardware step moves to the next phase, and
  from `after` to the next instruction, whose architectural state is the one the contract step
  produces (`archOut`). Where a step goes depends only on `ℓ`, the instruction, the cache, the
  predictor, and what the contract step shows (`ctObs`): the address of a load or a store, the
  target of a jump or a branch.
* Indistinguishability (`Pair`, the paper's `≈`): two hardware states in the same phase of the same
  instruction, with the same cache and predictor, from architectural states that have the same
  contract trace. Paired states look the same to the adversary (`adv_hstate`), and their steps lead
  to paired states (`pair_step`), because the contract steps of paired states show the same thing
  (`split_common`). This is the paper's indistinguishability lemma.
* `run_lockstep` (`Runs.lean`): paired states have the same hardware trace.

Most step computations hold by definition (`rfl`); case splits are only needed on cache hits and
on the instruction at a branch's address.

Lean 4 core only.
-/

namespace MuAsm.OoO

/-! ## The contract step in closed form -/

/-- What the architectural step from `σ` at `ℓ` does, for the instruction `i` there: its leaks and
the next architectural state (`archStep_eq`). -/
def archOut (σ : Arch) (ℓ : Nat) : Option Instr → List Leak × Arch
  | none => ([], { σ with pc := none })
  | some .skip => ([], { σ with pc := some (ℓ + 1) })
  | some .spbarr => ([], { σ with pc := some (ℓ + 1) })
  | some (.assign x e) =>
    ([], { σ with regs := update σ.regs x (evalExpr σ.regs e), pc := some (ℓ + 1) })
  | some (.load x e) =>
    ([.load (evalExpr σ.regs e) (σ.mem (evalExpr σ.regs e))],
      { σ with regs := update σ.regs x (σ.mem (evalExpr σ.regs e)), pc := some (ℓ + 1) })
  | some (.store x e) =>
    ([.store (evalExpr σ.regs e)],
      { σ with mem := update σ.mem (evalExpr σ.regs e) (σ.regs x), pc := some (ℓ + 1) })
  | some (.jmp e) =>
    ([.pc (some (evalExpr σ.regs e))], { σ with pc := some (evalExpr σ.regs e) })
  | some (.beqz x t) =>
    ([.pc (brTarget ℓ t (σ.regs x))], { σ with pc := brTarget ℓ t (σ.regs x) })

/-- The architectural step from a running state is `archOut`.

Arguments:
* `p`: the program.
* `hpc`: the program counter.

Proof: Unfold the step at `ℓ`, then by cases on the instruction. -/
theorem archStep_eq (p : Prog) {σ : Arch} {ℓ : Nat} (hpc : σ.pc = some ℓ) :
    archStep p σ = some ((archOut σ ℓ (fetch p ℓ)).1, (archOut σ ℓ (fetch p ℓ)).2) := by
  first
    | (obtain ⟨m, a, pc⟩ := σ
       obtain rfl : pc = some ℓ := hpc
       unfold archStep
       dsimp only
       cases hf : fetch p ℓ with
       | none => rfl
       | some i => cases i <;> rfl)
    | (simp only [archStep, hpc]
       cases hf : fetch p ℓ with
       | none => rfl
       | some i => cases i <;> rfl)
    | (cases hf : fetch p ℓ with
       | none => simp [archStep, hpc, hf, archOut]
       | some i => cases i <;> simp [archStep, hpc, hf, archOut, brTarget])

/-- The number of leaks of an instruction. -/
def leakCount : Option Instr → Nat
  | some (.load _ _) | some (.store _ _) | some (.jmp _) | some (.beqz _ _) => 1
  | _ => 0

/-- The program counter that a `pc` observation shows. -/
def pcOfObs : List Obs → Loc
  | [.pc t] => t
  | _ => none

/-- The address that a load or store observation shows. -/
def addrOf : List Obs → Nat
  | [.load n] => n
  | [.store n] => n
  | _ => 0

/-- The next program counter after the instruction `i` at `ℓ`, from what its step showed. -/
def nextPcOf (ℓ : Nat) (i : Option Instr) (obs : List Obs) : Loc :=
  match i with
  | none => none
  | some (.jmp _) | some (.beqz _ _) => pcOfObs obs
  | some _ => some (ℓ + 1)

/-- Runs of the contract `⟦·⟧^seq_ct` from an architectural state. -/
abbrev CtRun (p : Prog) (σ : Arch) (t : List Obs) : Prop :=
  Run (observe .ct (archStep p)) σ t

/-- What the contract step of `i` at `ℓ` from `σ` shows. -/
def ctObs (σ : Arch) (ℓ : Nat) (i : Option Instr) : List Obs :=
  (archOut σ ℓ i).1.map (Observer.view .ct)

/-- The number of leaks only depends on the instruction.

Proof: By cases on the instruction. -/
theorem out_len (σ : Arch) (ℓ : Nat) (i : Option Instr) :
    (archOut σ ℓ i).1.length = leakCount i := by
  rcases i with _ | i
  · rfl
  · cases i <;> rfl

/-- The next program counter is determined by what the step shows.

Proof: By cases on the instruction. -/
theorem out_pc (σ : Arch) (ℓ : Nat) (i : Option Instr) :
    (archOut σ ℓ i).2.pc = nextPcOf ℓ i (ctObs σ ℓ i) := by
  rcases i with _ | i
  · rfl
  · cases i <;> rfl

/-- Two states at the same program counter with the same contract trace: their next steps show
the same thing, lead to the same program counter, and the rest of the trace is common.

Arguments:
* `hpc`, `hpc'`: the program counters.
* `hr`, `hr'`: the contract runs.

Proof: Both runs start with the step of `archStep_eq`. The two steps have as many observations
(`out_len`), so the common trace splits at the same place; then `out_pc` gives the program
counters. -/
theorem split_common {p : Prog} {σ σ' : Arch} {ℓ : Nat} {t : List Obs}
    (hpc : σ.pc = some ℓ) (hpc' : σ'.pc = some ℓ) (hr : CtRun p σ t) (hr' : CtRun p σ' t) :
    ctObs σ ℓ (fetch p ℓ) = ctObs σ' ℓ (fetch p ℓ) ∧
      (archOut σ ℓ (fetch p ℓ)).2.pc = (archOut σ' ℓ (fetch p ℓ)).2.pc ∧
      ∃ t₁, CtRun p (archOut σ ℓ (fetch p ℓ)).2 t₁ ∧ CtRun p (archOut σ' ℓ (fetch p ℓ)).2 t₁ := by
  obtain ⟨t₁, e₁, r₁⟩ :=
    run_cons (step := observe .ct (archStep p)) (observe_of_some (archStep_eq p hpc)) hr
  obtain ⟨t₂, e₂, r₂⟩ :=
    run_cons (step := observe .ct (archStep p)) (observe_of_some (archStep_eq p hpc')) hr'
  have hlen : (ctObs σ ℓ (fetch p ℓ)).length = (ctObs σ' ℓ (fetch p ℓ)).length := by
    first
      | (unfold ctObs
         rw [List.length_map, List.length_map, out_len, out_len])
      | simp [ctObs, out_len]
  obtain ⟨h1, h2⟩ := append_split (e₁.symm.trans e₂) hlen
  have hobs : ctObs σ ℓ (fetch p ℓ) = ctObs σ' ℓ (fetch p ℓ) := h1
  refine ⟨hobs, ?_, t₁, r₁, ?_⟩
  · rw [out_pc, out_pc, hobs]
  · rw [h2]
    exact r₂

/-! ## Phases of one instruction -/

/-- The phases of one instruction in the sequential pipeline. -/
inductive Phase where
  /-- Nothing in flight: the next step fetches. -/
  | bnd
  /-- `i · pc ← ℓ + 1` fetched, `i` not yet executed (non-control instructions). -/
  | issued
  /-- `i` executed, waiting to retire. -/
  | resolved
  /-- `pc ← e` fetched (jumps). -/
  | jmp
  /-- `pc ← t@ℓ` fetched with the prediction `t` (branches). -/
  | br (t : Loc)
  /-- Only `pc ← ℓ'` left: the next step completes the instruction. -/
  | after
  deriving DecidableEq

/-- The command of a fetched non-control instruction. -/
def instCmd : Option Instr → Cmd
  | some .skip => .skip
  | some .spbarr => .spbarr
  | some (.assign x e) => .assign x e
  | some (.load x e) => .load x e
  | some (.store x e) => .store x e
  | _ => .skip

/-- The command of an executed instruction, from the state before it. -/
def resCmd (σ : Arch) : Option Instr → Cmd
  | some (.assign x e) => .value x (some (evalExpr σ.regs e))
  | some (.load x e) => .value x (some (σ.mem (evalExpr σ.regs e)))
  | some (.store x e) => .storeR (σ.regs x) (evalExpr σ.regs e)
  | _ => .skip

/-- The target expression of a jump. -/
def jmpExpr : Option Instr → Expr
  | some (.jmp e) => e
  | _ => .const 0

/-- The buffer in each phase of the instruction `i` at `ℓ`, started from `σ`. -/
def phaseBuf (σ : Arch) (ℓ : Nat) (i : Option Instr) : Phase → Buf
  | .bnd => []
  | .issued => [⟨instCmd i, none⟩, ⟨.setPc (some (ℓ + 1)), none⟩]
  | .resolved => [⟨resCmd σ i, none⟩, ⟨.setPc (some (ℓ + 1)), none⟩]
  | .jmp => [⟨.jump (jmpExpr i), none⟩]
  | .br t => [⟨.setPc t, some ℓ⟩]
  | .after => [⟨.setPc (archOut σ ℓ i).2.pc, none⟩]

/-- The committed architectural state in each phase: `σ` until the effect of the instruction has
retired, then the state after it, except for the program counter. -/
def phaseArch (σ : Arch) (ℓ : Nat) (i : Option Instr) : Phase → Arch
  | .after => { (archOut σ ℓ i).2 with pc := σ.pc }
  | _ => σ

/-- The projection of a fetched command. -/
def instShape : Option Instr → CmdShape
  | some .skip => .skip
  | some .spbarr => .spbarr
  | some (.assign x _) => .assign x .UR
  | some (.load x _) => .load x
  | some (.store _ _) => .store .UR
  | _ => .skip

/-- The projection of an executed command. -/
def resShape : Option Instr → CmdShape
  | some (.assign x _) => .assign x .R
  | some (.load x _) => .assign x .R
  | some (.store _ _) => .store .R
  | _ => .skip

/-- `buf↓` in each phase: it does not depend on the architectural state. -/
def phaseShape (ℓ : Nat) (i : Option Instr) : Phase → List EntryShape
  | .bnd => []
  | .issued => [(instShape i, none), (.pc .R, none)]
  | .resolved => [(resShape i, none), (.pc .R, none)]
  | .jmp => [(.pc .UR, none)]
  | .br _ => [(.pc .R, some ℓ)]
  | .after => [(.pc .R, none)]

/-- `buf↓` of a phase buffer is `phaseShape`.

Proof: By cases on the phase and the instruction. -/
theorem shapes_phaseBuf (σ : Arch) (ℓ : Nat) (i : Option Instr) (k : Phase) :
    shapes (phaseBuf σ ℓ i k) = phaseShape ℓ i k := by
  cases k <;> (rcases i with _ | i) <;> (try cases i) <;> rfl

section Seq

variable {C : Cache} {B : Predictor}

/-- The state of the sequential processor with this architectural state, buffer, cache and
predictor; the scheduler state is the directive for the buffer. -/
def mkHw (a : Arch) (b : Buf) (cs : C.St) (bp : B.St) : Hw C B seqSched :=
  ⟨a, b, cs, bp, seqDir (shapes b)⟩

/-- Recompute the scheduler state, as rule STEP does. -/
def fixHw (h : Hw C B seqSched) : Hw C B seqSched := mkHw h.arch h.buf h.cs h.bp

/-- The hardware state in phase `k` of the instruction `i` at `ℓ`, started from `σ`. -/
def hstate (σ : Arch) (ℓ : Nat) (i : Option Instr) (k : Phase) (cs : C.St) (bp : B.St) :
    Hw C B seqSched :=
  mkHw (phaseArch σ ℓ i k) (phaseBuf σ ℓ i k) cs bp

/-- The adversary cannot tell two states in the same phase apart.

Proof: Both views are `phaseShape` with the same cache and predictor (`shapes_phaseBuf`). -/
theorem adv_hstate (σ σ' : Arch) (ℓ : Nat) (i : Option Instr) (k : Phase) (cs : C.St)
    (bp : B.St) : adv (hstate σ ℓ i k cs bp) = adv (hstate σ' ℓ i k cs bp) := by
  show (shapes (phaseBuf σ ℓ i k), cs, bp, seqDir (shapes (phaseBuf σ ℓ i k))) =
    (shapes (phaseBuf σ' ℓ i k), cs, bp, seqDir (shapes (phaseBuf σ' ℓ i k)))
  rw [shapes_phaseBuf, shapes_phaseBuf]

/-- The phase reached by fetching `i` at `ℓ`. -/
def fetchPhase (bp : B.St) (ℓ : Nat) : Option Instr → Phase
  | none => .after
  | some (.jmp _) => .jmp
  | some (.beqz _ _) => .br (B.predict bp ℓ)
  | some _ => .issued

/-- Fetching gives the state of `fetchPhase`.

Proof: By cases on the instruction; the state past the end of the program is `σ` with its own
program counter. -/
theorem fetch_hstate (σ : Arch) (ℓ : Nat) (i : Option Instr) (cs : C.St) (bp : B.St) :
    mkHw σ (fetchCmdsOf B bp ℓ i) cs bp = hstate σ ℓ i (fetchPhase bp ℓ i) cs bp := by
  rcases i with _ | i
  · rfl
  · cases i <;> rfl

/-- The phases that an instruction goes through. -/
def Valid (i : Option Instr) : Phase → Prop
  | .bnd => False
  | .after => True
  | .issued =>
    match i with
    | some .skip | some .spbarr | some (.assign _ _) | some (.load _ _) | some (.store _ _) => True
    | _ => False
  | .resolved =>
    match i with
    | some (.assign _ _) | some (.load _ _) | some (.store _ _) => True
    | _ => False
  | .jmp =>
    match i with
    | some (.jmp _) => True
    | _ => False
  | .br _ =>
    match i with
    | some (.beqz _ _) => True
    | _ => False

/-- Fetching reaches a phase of the instruction.

Proof: By cases on the instruction. -/
theorem valid_fetch (bp : B.St) (ℓ : Nat) (i : Option Instr) : Valid i (fetchPhase bp ℓ i) := by
  rcases i with _ | i
  · exact True.intro
  · cases i <;> exact True.intro

/-- The next phase, cache and predictor within an instruction, from what its contract step shows:
loads and stores touch the address `addrOf obs`, a load may miss and retry, and a branch teaches
the predictor its target `pcOfObs obs`. -/
def inner (ℓ : Nat) (i : Option Instr) (k : Phase) (cs : C.St) (bp : B.St) (obs : List Obs) :
    Phase × C.St × B.St :=
  match k, i with
  | .issued, some (.assign _ _) => (.resolved, cs, bp)
  | .issued, some (.load _ _) =>
    (if C.access cs (addrOf obs) then .resolved else .issued, C.update cs (addrOf obs), bp)
  | .issued, some (.store _ _) => (.resolved, cs, bp)
  | .issued, _ => (.after, cs, bp)
  | .resolved, some (.store _ _) => (.after, C.update cs (addrOf obs), bp)
  | .resolved, _ => (.after, cs, bp)
  | .jmp, _ => (.after, cs, bp)
  | .br _, _ => (.after, cs, B.update bp ℓ (pcOfObs obs))
  | k, _ => (k, cs, bp)

/-- The state after one step in phase `k`: the next phase of the same instruction, or after
`after` the next instruction, from the state the contract step produces. -/
def phaseNext (σ : Arch) (ℓ : Nat) (i : Option Instr) (k : Phase) (cs : C.St) (bp : B.St)
    (obs : List Obs) : Hw C B seqSched :=
  match k with
  | .after => mkHw (archOut σ ℓ i).2 [] cs bp
  | k => hstate σ ℓ i (inner ℓ i k cs bp obs).1 (inner ℓ i k cs bp obs).2.1
    (inner ℓ i k cs bp obs).2.2

/-- Steps within an instruction stay in its phases.

Proof: By cases on the phase and the instruction. -/
theorem valid_inner {ℓ : Nat} {i : Option Instr} {k : Phase} (cs : C.St) (bp : B.St)
    (obs : List Obs) (hv : Valid i k) : Valid i (inner ℓ i k cs bp obs).1 := by
  cases k with
  | bnd => exact False.elim hv
  | after => exact True.intro
  | jmp => exact True.intro
  | br _ => exact True.intro
  | resolved =>
    rcases i with _ | i
    · exact True.intro
    · cases i <;> exact True.intro
  | issued =>
    rcases i with _ | i
    · exact True.intro
    · cases i <;> first
        | exact True.intro
        | (show Valid _ (if C.access cs (addrOf obs) then Phase.resolved else Phase.issued)
           cases C.access cs (addrOf obs) <;> exact True.intro)

/-- The adversary cannot tell the next states apart.

Proof: After `after` both buffers are empty; otherwise `adv_hstate`. -/
theorem adv_next (σ σ' : Arch) (ℓ : Nat) (i : Option Instr) (k : Phase) (cs : C.St) (bp : B.St)
    (obs : List Obs) : adv (phaseNext σ ℓ i k cs bp obs) = adv (phaseNext σ' ℓ i k cs bp obs) := by
  cases k <;> first | exact adv_hstate σ σ' ℓ i _ _ _ | rfl

/-! ## Hardware steps of the sequential processor -/

/-- With nothing in flight and the program terminated, the processor stops.

Proof: The state is final. -/
theorem hwStep_halt (p : Prog) (w : Nat) {σ : Arch} (hpc : σ.pc = none) (cs : C.St) (bp : B.St) :
    hwStep p w noGate (mkHw (B := B) σ [] cs bp) = none := by
  obtain ⟨m, a, pc⟩ := σ
  obtain rfl : pc = none := hpc
  rfl

/-- A fetch, computed.

Proof: By definition. -/
theorem fetch_raw (p : Prog) (w : Nat) (m : Mem) (a : Regs) (ℓ : Nat) (cs : C.St) (bp : B.St) :
    hwStep p (w + 1) noGate (mkHw (B := B) ⟨m, a, some ℓ⟩ [] cs bp) =
      some (fixHw (if C.access cs ℓ then
        (⟨⟨m, a, some ℓ⟩, fetchCmds B p bp ℓ, C.update cs ℓ, bp, Dir.fetch⟩ : Hw C B seqSched)
      else ⟨⟨m, a, some ℓ⟩, [], C.update cs ℓ, bp, Dir.fetch⟩)) := by
  first
    | rfl
    | (cases h : C.access cs ℓ <;>
        simp [hwStep, Hw.final, coreStep, fetchStep, mkHw, fixHw, apl, seqDir, shapes, h])

/-- With nothing in flight and the program running, the processor fetches at `ℓ`: on a hit it
appends the fetched commands, on a miss it only touches the cache.

Arguments:
* `p`: the program.
* `hw`: the buffer has room.
* `hpc`: the program counter.
* `cs`, `bp`: the cache and the predictor.

Proof: `fetch_raw`, then by cases on the cache access. -/
theorem hwStep_fetch (p : Prog) {w : Nat} (hw : 0 < w) {σ : Arch} {ℓ : Nat}
    (hpc : σ.pc = some ℓ) (cs : C.St) (bp : B.St) :
    hwStep p w noGate (mkHw σ [] cs bp) =
      some (if C.access cs ℓ then mkHw σ (fetchCmds B p bp ℓ) (C.update cs ℓ) bp
        else mkHw σ [] (C.update cs ℓ) bp) := by
  obtain ⟨w', rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
  obtain ⟨m, a, pc⟩ := σ
  obtain rfl : pc = some ℓ := hpc
  rw [fetch_raw]
  cases C.access cs ℓ <;> rfl

/-- Executing a fetched load, computed.

Proof: By definition. -/
theorem load_raw (p : Prog) (w : Nat) (σ : Arch) (ℓ : Nat) (x : Reg) (e : Expr) (cs : C.St)
    (bp : B.St) :
    hwStep p w noGate (hstate σ ℓ (some (.load x e)) .issued cs bp) =
      some (fixHw (if C.access cs (evalExpr σ.regs e) then
        (⟨σ, [⟨.value x (some (σ.mem (evalExpr σ.regs e))), none⟩, ⟨.setPc (some (ℓ + 1)), none⟩],
          C.update cs (evalExpr σ.regs e), bp, Dir.execute 1⟩ : Hw C B seqSched)
      else ⟨σ, [⟨.load x e, none⟩, ⟨.setPc (some (ℓ + 1)), none⟩],
          C.update cs (evalExpr σ.regs e), bp, Dir.execute 1⟩)) := by
  first
    | rfl
    | (cases h : C.access cs (evalExpr σ.regs e) <;>
        simp [hwStep, Hw.final, coreStep, executeStep, execEntry, hstate, phaseArch, phaseBuf,
          instCmd, mkHw, fixHw, evalPre, noGate, seqDir, shapes, Entry.shape, Cmd.shape,
          retirable, h])

/-- Executing a fetched load: on a hit it is resolved, on a miss it stays and the cache is
touched.

Proof: `load_raw`, then by cases on the cache access. -/
theorem step_issued_load (p : Prog) (w : Nat) (σ : Arch) (ℓ : Nat) (x : Reg) (e : Expr)
    (cs : C.St) (bp : B.St) :
    hwStep p w noGate (hstate σ ℓ (some (.load x e)) .issued cs bp) =
      some (hstate σ ℓ (some (.load x e))
        (if C.access cs (evalExpr σ.regs e) then .resolved else .issued)
        (C.update cs (evalExpr σ.regs e)) bp) := by
  rw [load_raw]
  cases C.access cs (evalExpr σ.regs e) <;> rfl

/-- Executing a fetched branch, up to the branch's own execution.

Proof: By definition. -/
theorem br_raw (p : Prog) (w : Nat) (σ : Arch) (ℓ : Nat) (x : Reg) (t tp : Loc) (cs : C.St)
    (bp : B.St) :
    hwStep p w noGate (hstate σ ℓ (some (.beqz x t)) (.br tp) cs bp) =
      some (fixHw (execEntry p noGate [] ⟨.setPc tp, some ℓ⟩ []
        (mkHw σ [⟨.setPc tp, some ℓ⟩] cs bp))) := by
  rfl

/-- Executing a branch with nothing before it: the entry becomes `pc ← t'@ε` with the correct
target `t'`, whatever the prediction, and the predictor learns `t'`.

Arguments:
* `p`: the program.
* `σ`: the architectural state.
* `hf`: the instruction at the branch's address.
* `tp`: the prediction.
* `b`, `cs`, `bp`: the rest of the state.

Proof: Unfold `execEntry` and rewrite the instruction with `hf`; nothing comes after the branch,
so commit and rollback agree. -/
theorem exec_branch (p : Prog) (σ : Arch) {ℓ : Nat} {x : Reg} {t : Loc}
    (hf : fetch p ℓ = some (.beqz x t)) (tp : Loc) (b : Buf) (cs : C.St) (bp : B.St) :
    execEntry p noGate [] ⟨.setPc tp, some ℓ⟩ [] (mkHw σ b cs bp) =
      ⟨σ, [⟨.setPc (brTarget ℓ t (σ.regs x)), none⟩], cs,
        B.update bp ℓ (brTarget ℓ t (σ.regs x)), seqDir (shapes b)⟩ := by
  first
    | (unfold execEntry
       simp only [hf]
       rfl)
    | (simp [execEntry, hf, mkHw, apl, keepIf]; done)
    | simp [execEntry, hf, mkHw, apl, keepIf, List.filter, evalPre]

/-- Executing a fetched branch completes its execution.

Arguments:
* `hf`: the instruction at `ℓ`.

Proof: `br_raw` and `exec_branch`. -/
theorem step_br (p : Prog) (w : Nat) (σ : Arch) {ℓ : Nat} {x : Reg} {t : Loc}
    (hf : fetch p ℓ = some (.beqz x t)) (tp : Loc) (cs : C.St) (bp : B.St) :
    hwStep p w noGate (hstate σ ℓ (some (.beqz x t)) (.br tp) cs bp) =
      some (hstate σ ℓ (some (.beqz x t)) .after cs (B.update bp ℓ (brTarget ℓ t (σ.regs x)))) := by
  rw [br_raw, exec_branch p σ hf] <;> rfl

/-- One step in a phase of an instruction goes to `phaseNext`, with what the contract step shows.

Arguments:
* `p`, `w`: the program and the buffer size.
* `cs`, `bp`: the cache and the predictor.
* `hf`: the instruction at `ℓ`.
* `hv`: `k` is a phase of `i`.

Proof: By cases on the phase and the instruction. Every case holds by definition, except loads
(`step_issued_load`, a cache hit or miss) and branches (`step_br`, which looks up the program). -/
theorem step_mid (p : Prog) (w : Nat) {σ : Arch} {ℓ : Nat} {i : Option Instr} {k : Phase}
    (cs : C.St) (bp : B.St) (hf : fetch p ℓ = i) (hv : Valid i k) :
    hwStep p w noGate (hstate σ ℓ i k cs bp) = some (phaseNext σ ℓ i k cs bp (ctObs σ ℓ i)) := by
  cases k with
  | bnd => exact False.elim hv
  | after => rfl
  | issued =>
    rcases i with _ | i
    · exact False.elim hv
    · cases i with
      | skip => rfl
      | spbarr => rfl
      | assign x e => rfl
      | load x e => exact step_issued_load p w σ ℓ x e cs bp
      | store x e => rfl
      | jmp e => exact False.elim hv
      | beqz x t => exact False.elim hv
  | resolved =>
    rcases i with _ | i
    · exact False.elim hv
    · cases i <;> first | exact False.elim hv | rfl
  | jmp =>
    rcases i with _ | i
    · exact False.elim hv
    · cases i <;> first | exact False.elim hv | rfl
  | br tp =>
    rcases i with _ | i
    · exact False.elim hv
    · cases i <;> first | exact False.elim hv | exact step_br p w σ hf tp cs bp

/-! ## Indistinguishability -/

/-- `≈` for the sequential processor: two states in the same phase of the same instruction, with
the same cache and predictor, from architectural states with the same contract trace. -/
inductive Pair (p : Prog) : Hw C B seqSched → Hw C B seqSched → Prop where
  /-- Between instructions. -/
  | bnd {σ σ' : Arch} {cs : C.St} {bp : B.St} {t : List Obs} :
      CtRun p σ t → CtRun p σ' t → σ.pc = σ'.pc → Pair p (mkHw σ [] cs bp) (mkHw σ' [] cs bp)
  /-- Within the instruction at `ℓ`. -/
  | mid {σ σ' : Arch} {ℓ : Nat} {k : Phase} {cs : C.St} {bp : B.St} {t : List Obs} :
      CtRun p σ t → CtRun p σ' t → σ.pc = some ℓ → σ'.pc = some ℓ → Valid (fetch p ℓ) k →
      Pair p (hstate σ ℓ (fetch p ℓ) k cs bp) (hstate σ' ℓ (fetch p ℓ) k cs bp)

/-- A final hardware step has no labelled step.

Proof: By definition of `hwL`. -/
theorem hwL_none {p : Prog} {w : Nat} {h : Hw C B seqSched} (e : hwStep p w noGate h = none) :
    hwL p w noGate h = none := by
  unfold hwL
  rw [e] <;> rfl

/-- A hardware step is labelled with what the adversary sees after it.

Proof: By definition of `hwL`. -/
theorem hwL_some {p : Prog} {w : Nat} {h h' : Hw C B seqSched}
    (e : hwStep p w noGate h = some h') : hwL p w noGate h = some ([adv h'], h') := by
  unfold hwL
  rw [e] <;> rfl

/-- Two steps to paired states that look the same.

Proof: Both labels are the adversary's view of the new states. -/
theorem pair_of_steps {p : Prog} {w : Nat} {h₁ h₂ h₁' h₂' : Hw C B seqSched}
    (e₁ : hwStep p w noGate h₁ = some h₁') (e₂ : hwStep p w noGate h₂ = some h₂')
    (ha : adv h₁' = adv h₂') (hp : Pair p h₁' h₂') :
    (hwL p w noGate h₁ = none ∧ hwL p w noGate h₂ = none) ∨
      ∃ ls h₁'' h₂'', hwL p w noGate h₁ = some (ls, h₁'') ∧
        hwL p w noGate h₂ = some (ls, h₂'') ∧ Pair p h₁'' h₂'' :=
  .inr ⟨[adv h₁'], h₁', h₂', hwL_some e₁, by rw [hwL_some e₂, ha], hp⟩

/-- The next states of paired states are paired.

Arguments:
* `r`, `r'`, `hpc`, `hpc'`: the contract runs and program counters before the instruction.
* `r₁`, `r₁'`, `hpc₁`: the same after it (from `split_common`).
* `hv`: `k` is a phase of the instruction.
* `obs`: what the contract step shows.

Proof: After `after`, the states are between instructions; otherwise they are in the next phase
(`valid_inner`). -/
theorem pair_next {p : Prog} {σ σ' : Arch} {ℓ : Nat} {k : Phase} {cs : C.St} {bp : B.St}
    {t t₁ : List Obs} (r : CtRun p σ t) (r' : CtRun p σ' t) (hpc : σ.pc = some ℓ)
    (hpc' : σ'.pc = some ℓ) (r₁ : CtRun p (archOut σ ℓ (fetch p ℓ)).2 t₁)
    (r₁' : CtRun p (archOut σ' ℓ (fetch p ℓ)).2 t₁)
    (hpc₁ : (archOut σ ℓ (fetch p ℓ)).2.pc = (archOut σ' ℓ (fetch p ℓ)).2.pc)
    (hv : Valid (fetch p ℓ) k) (obs : List Obs) :
    Pair p (phaseNext σ ℓ (fetch p ℓ) k cs bp obs) (phaseNext σ' ℓ (fetch p ℓ) k cs bp obs) := by
  cases k with
  | bnd => exact False.elim hv
  | after => exact Pair.bnd r₁ r₁' hpc₁
  | issued => exact Pair.mid r r' hpc hpc' (valid_inner cs bp obs hv)
  | resolved => exact Pair.mid r r' hpc hpc' (valid_inner cs bp obs hv)
  | jmp => exact Pair.mid r r' hpc hpc' (valid_inner cs bp obs hv)
  | br _ => exact Pair.mid r r' hpc hpc' (valid_inner cs bp obs hv)

/-- The indistinguishability lemma for `seq`: paired states are final together, or step to paired
states that look the same to the adversary.

Arguments:
* `p`: the program.
* `hw`: the buffer has room.
* `hp`: the states are paired.

Proof. Between instructions: if the program has terminated, both states are final; otherwise both
fetch at the same program counter with the same cache, so both hit or both miss (`hwStep_fetch`).
Within an instruction: the contract steps show the same thing (`split_common`), so `step_mid`
gives next states built from the same phase, cache and predictor. -/
theorem pair_step (p : Prog) {w : Nat} (hw : 0 < w) {h₁ h₂ : Hw C B seqSched}
    (hp : Pair p h₁ h₂) :
    (hwL p w noGate h₁ = none ∧ hwL p w noGate h₂ = none) ∨
      ∃ ls h₁' h₂', hwL p w noGate h₁ = some (ls, h₁') ∧
        hwL p w noGate h₂ = some (ls, h₂') ∧ Pair p h₁' h₂' := by
  cases hp with
  | @bnd σ σ' cs bp t r r' hpc =>
    cases hσ : σ.pc with
    | none =>
      have hσ' : σ'.pc = none := hpc.symm.trans hσ
      exact .inl ⟨hwL_none (hwStep_halt p w hσ cs bp), hwL_none (hwStep_halt p w hσ' cs bp)⟩
    | some ℓ =>
      have hσ' : σ'.pc = some ℓ := hpc.symm.trans hσ
      cases hacc : C.access cs ℓ with
      | true =>
        have e₁ : hwStep p w noGate (mkHw σ [] cs bp) =
            some (hstate σ ℓ (fetch p ℓ) (fetchPhase bp ℓ (fetch p ℓ)) (C.update cs ℓ) bp) := by
          rw [hwStep_fetch p hw hσ cs bp, hacc]
          exact congrArg some (fetch_hstate σ ℓ (fetch p ℓ) (C.update cs ℓ) bp)
        have e₂ : hwStep p w noGate (mkHw σ' [] cs bp) =
            some (hstate σ' ℓ (fetch p ℓ) (fetchPhase bp ℓ (fetch p ℓ)) (C.update cs ℓ) bp) := by
          rw [hwStep_fetch p hw hσ' cs bp, hacc]
          exact congrArg some (fetch_hstate σ' ℓ (fetch p ℓ) (C.update cs ℓ) bp)
        exact pair_of_steps e₁ e₂ (adv_hstate σ σ' ℓ _ _ _ _)
          (Pair.mid r r' hσ hσ' (valid_fetch bp ℓ (fetch p ℓ)))
      | false =>
        have e₁ : hwStep p w noGate (mkHw σ [] cs bp) = some (mkHw σ [] (C.update cs ℓ) bp) := by
          rw [hwStep_fetch p hw hσ cs bp, hacc] <;> rfl
        have e₂ : hwStep p w noGate (mkHw σ' [] cs bp) =
            some (mkHw σ' [] (C.update cs ℓ) bp) := by
          rw [hwStep_fetch p hw hσ' cs bp, hacc] <;> rfl
        exact pair_of_steps e₁ e₂ rfl (Pair.bnd r r' hpc)
  | @mid σ σ' ℓ k cs bp t r r' hpc hpc' hv =>
    obtain ⟨hobs, hpc₁, t₁, r₁, r₁'⟩ := split_common hpc hpc' r r'
    have e₁ := step_mid p w (σ := σ) cs bp (rfl : fetch p ℓ = fetch p ℓ) hv
    have e₂ := step_mid p w (σ := σ') cs bp (rfl : fetch p ℓ = fetch p ℓ) hv
    rw [← hobs] at e₂
    exact pair_of_steps e₁ e₂ (adv_next σ σ' ℓ _ k cs bp _)
      (pair_next r r' hpc hpc' r₁ r₁' hpc₁ hv _)

end Seq

/-! ## Theorem 2 -/

/-- **Theorem 2.** `{|·|}_seq ⊢ ⟦·⟧^seq_ct`, for every cache, every branch predictor and every
reorder buffer with room for an instruction.

Arguments:
* `C`, `B`: the cache and the predictor.
* `hw`: the buffer has room.

Proof: The initial hardware states of two memories with the same contract trace are paired
(`Pair.bnd`); `run_lockstep` with `pair_step` gives equal hardware traces, and the first
observations agree since the initial states only differ in memory. -/
theorem theorem2 (C : Cache) (B : Predictor) {w : Nat} (hw : 0 < w) :
    Satisfies (seqHw C B w) (contract .seq .ct) := by
  intro p m m' t h h' hc hc' hh hh'
  obtain ⟨T, rT, rfl⟩ := hh
  obtain ⟨T', rT', rfl⟩ := hh'
  have hp : Pair p (mkHw (Arch.init m) [] C.init B.init) (mkHw (Arch.init m') [] C.init B.init) :=
    Pair.bnd hc hc' rfl
  have hT : T = T' :=
    run_lockstep (step := hwL (C := C) (B := B) (S := seqSched) p w noGate) (Pair p)
      (fun _ _ hq => pair_step p hw hq) hp rT rT'
  subst hT
  rfl

/-- `{|·|}_seq ⊢ ⟦·⟧^seq_arch`.

Proof: Proposition 1 with `⟦·⟧^seq_ct ⊒ ⟦·⟧^seq_arch` (`satisfies_arch_of_ct`). -/
theorem theorem2_arch (C : Cache) (B : Predictor) {w : Nat} (hw : 0 < w) :
    Satisfies (seqHw C B w) (contract .seq .arch) :=
  satisfies_arch_of_ct .seq (theorem2 C B hw)

end MuAsm.OoO

end File_SeqProof

/-! ## From Countermeasures.lean -/

section File_Countermeasures

/-
§VI of the paper: countermeasures on the processor of `OoO.lean`, and the contracts they satisfy.

* `seq` (§VI-A): the sequential scheduler. Theorem 2 is proved in `SeqProof.lean`.
* `loadDelay` (§VI-B): a load waits until every earlier branch is resolved (`delayGate`).
* `tt` (§VI-C): speculative taint tracking in the style of STT. Buffer entries carry labels (sets of
  buffer indexes). Before a step that fetches or executes a transmit instruction, labelled
  assignments are masked to `x ← ⊥` (`unlbl`, Figure 7); after the step, what masking hid is put
  back (`restore`) and the labels are updated (`relabel`).

Results.
* Counterexamples, computed: `loadDelay_not_seq_ct` (Example 2) and `tt_not_seq_ct` (Example 3).
  With `base_not_seq_ct` (Example 1, `OoO.lean`) and `base_not_seq_arch` they are the negative
  edges of Figure 8.
* Theorems 1 and 3–6 of the paper are stated as propositions (`Theorem1`, `Theorem3` …
  `Theorem6`) and not proved here: their proofs need the speculative correspondence of Appendix A.
  The `consistent_*` facts test them on the examples: where a countermeasure leaks, the contract it
  is claimed to satisfy also tells the two memories apart; where the contract cannot, the
  countermeasure does not leak.

The scheduler of the counterexamples is a script followed by the sequential scheduler; the paper's
results hold for every scheduler, so one script is enough to refute a claim.

Lean 4 core only.
-/

namespace MuAsm.OoO

/-! ## loadDelay -/

/-- loadDelay (rule STEP-EAGER-DELAY): a load may execute only if every earlier `pc` entry is
resolved, `∀ pc ← ℓ@T ∈ buf[0..i−1]. T = ε`. -/
def delayGate (pre : Buf) : Bool := pre.all fun e => e.tag.isNone

/-- `{|·|}_loadDelay`.

Arguments:
* `C`, `B`, `S`: the components.
* `w`: the size of the reorder buffer. -/
abbrev loadDelayHw (C : Cache) (B : Predictor) (S : Scheduler) (w : Nat) :
    Prog → Mem → List (AObs C B S) → Prop :=
  hwSem C B S w delayGate

/-! ## tt: speculative taint tracking -/

/-- A label: the indexes (from `1`) of the buffer entries a command may depend on. -/
abbrev Label := List Nat

/-- Transmit instructions: loads, stores and assignments to the program counter. -/
def isTransmit (e : Entry) : Bool :=
  match e.cmd with
  | .load _ _ | .store _ _ | .storeR _ _ | .jump _ | .setPc _ => true
  | _ => false

/-- `mask` on one entry (Figure 7): a labelled assignment becomes `x ← ⊥`. -/
def maskEntry (e : Entry) (L : Label) : Entry :=
  if L.isEmpty then e
  else
    match e.cmd with
    | .assign x _ | .value x _ => ⟨.value x none, e.tag⟩
    | _ => e

/-- `mask(buf)`, with one label per entry. -/
def mask : Buf → List Label → Buf
  | [], _ => []
  | e :: b, [] => e :: mask b []
  | e :: b, L :: ls => maskEntry e L :: mask b ls

/-- `unlbl(buf, d)` (Figure 7): masked for `fetch` and for executing a transmit instruction,
unchanged otherwise. -/
def unlbl (b : Buf) (ls : List Label) : Dir → Buf
  | .fetch => mask b ls
  | .retire => b
  | .execute i =>
    match b.drop (i - 1) with
    | e :: _ => if isTransmit e then mask b ls else b
    | [] => b

/-- Undo masking after a step: an entry that the step left as it was gets its original command
back; changed and new entries stay.

Arguments: the original buffer, the masked one, and the buffer after the step. -/
def restore : Buf → Buf → Buf → Buf
  | o :: os, m :: ms, n :: ns => (if n = m then o else n) :: restore os ms ns
  | _, _, ns => ns

/-- The register an entry writes. -/
def writes (e : Entry) : Option Reg :=
  match e.cmd with
  | .assign x _ | .value x _ | .load x _ => some x
  | _ => none

/-- The registers an expression reads. -/
def exprRegs : Expr → List Reg
  | .const _ => []
  | .reg x => [x]
  | .un _ e => exprRegs e
  | .bin _ e₁ e₂ => exprRegs e₁ ++ exprRegs e₂
  | .ite c e₁ e₂ => exprRegs c ++ exprRegs e₁ ++ exprRegs e₂

/-- The label of register `x` after the buffer: that of the youngest entry that writes `x`, or `∅`
if none does. -/
def regLabel (b : Buf) (ls : List Label) (x : Reg) : Label :=
  (b.zip ls).foldl (fun acc q => if writes q.1 = some x then q.2 else acc) []

/-- The indexes, counted from `j`, of the predicted (unresolved) branches in the buffer. -/
def branchIdx : Buf → Nat → List Nat
  | [], _ => []
  | e :: b, j => (if e.tag.isSome then [j] else []) ++ branchIdx b (j + 1)

/-- The label of a newly fetched command (§VI-C3): a load gets the indexes of the unresolved
branches, an assignment the labels of the registers it reads, anything else `∅`. -/
def newLabel (b : Buf) (ls : List Label) (e : Entry) : Label :=
  match e.cmd with
  | .load _ _ => branchIdx b 1
  | .assign _ ex => (exprRegs ex).foldr (fun x acc => regLabel b ls x ++ acc) []
  | _ => []

/-- Retirement moves indexes down by one; indexes that reach `0` are dropped. -/
def shiftLabel (L : Label) : Label := (L.map (· - 1)).filter (· ≠ 0)

/-- `lbl(buf', buf, d)` for STT (§VI-C3):
* `fetch`: new commands get `newLabel`;
* `retire`: the retired command's label goes and indexes shift;
* `execute i`: labels of squashed commands go, and resolving the branch at index `i` removes `i`
  from every label.

Arguments:
* `old`, `ls`: the buffer and labels before the step.
* `d`: the directive.
* `new`: the buffer after the step. -/
def relabel (old : Buf) (ls : List Label) (d : Dir) (new : Buf) : List Label :=
  match d with
  | .fetch => ls ++ (new.drop old.length).map (newLabel old ls)
  | .retire => if new.length < old.length then (ls.drop 1).map shiftLabel else ls
  | .execute i =>
    let ls' := ls.take new.length
    match old.drop (i - 1), new.drop (i - 1) with
    | ⟨.setPc _, some _⟩ :: _, ⟨.setPc _, none⟩ :: _ => ls'.map fun L => L.filter (· ≠ i)
    | _, _ => ls'

/-- Hardware states of `tt`: a hardware state and one label per buffer entry. -/
structure HwT (C : Cache) (B : Predictor) (S : Scheduler) where
  hw : Hw C B S
  lbl : List Label

section TT

variable {C : Cache} {B : Predictor} {S : Scheduler}

/-- Rule STEP of `tt`: `buf_ul = unlbl(buf, d)`, one pipeline step on `buf_ul`, then
`buf' = lbl(buf'_ul, buf, d)` and `sc' = update(sc, buf'↓)`.

Arguments:
* `p`: the program.
* `w`: the size of the reorder buffer.
* `h`: the state. -/
def ttStep (p : Prog) (w : Nat) (h : HwT C B S) : Option (HwT C B S) :=
  if h.hw.final then none
  else
    let d := S.next h.hw.sc
    let bul := unlbl h.hw.buf h.lbl d
    let h' := coreStep p w noGate d { h.hw with buf := bul }
    let buf' := restore h.hw.buf bul h'.buf
    some ⟨{ h' with buf := buf', sc := S.update h.hw.sc (shapes buf') },
      relabel h.hw.buf h.lbl d buf'⟩

/-- `tt` steps, labelled with what the adversary sees after them (labels are not observed). -/
def ttL (p : Prog) (w : Nat) (h : HwT C B S) : Option (List (AObs C B S) × HwT C B S) :=
  (ttStep p w h).map fun h' => ([adv h'.hw], h')

end TT

/-- The initial `tt` state: nothing in flight, no labels. -/
def ttInit (C : Cache) (B : Predictor) (S : Scheduler) (m : Mem) : HwT C B S :=
  ⟨initHw C B S m, []⟩

/-- `{|·|}_tt`.

Arguments:
* `C`, `B`, `S`: the components.
* `w`: the size of the reorder buffer. -/
def ttSem (C : Cache) (B : Predictor) (S : Scheduler) (w : Nat) :
    Prog → Mem → List (AObs C B S) → Prop :=
  fun p m h => ∃ t, Run (ttL p w) (ttInit C B S m) t ∧ h = adv (initHw C B S m) :: t

/-- A computed counterexample to `{|·|}_tt ⊢ ⟦·⟧`.

Arguments:
* `n`: the step bound.
* `hc`, `hc'`: the common contract trace.
* `h`: the computed facts about the `tt` runs.

Proof: Satisfaction would make the hardware traces equal. -/
theorem tt_not_satisfies_by {C : Cache} {B : Predictor} {S : Scheduler} {w : Nat} {c : Contract}
    {p : Prog} {m m' : Mem} {t : List Obs} (n : Nat) (hc : c p m t) (hc' : c p m' t)
    (h : (runN (ttL p w) n (ttInit C B S m)).isSome = true ∧
      (runN (ttL p w) n (ttInit C B S m')).isSome = true ∧
      runN (ttL p w) n (ttInit C B S m) ≠ runN (ttL p w) n (ttInit C B S m')) :
    ¬ Satisfies (ttSem C B S w) c := by
  intro hsat
  obtain ⟨h₁, h₂, h₃⟩ := h
  obtain ⟨t₁, e₁⟩ := Option.isSome_iff_exists.mp h₁
  obtain ⟨t₂, e₂⟩ := Option.isSome_iff_exists.mp h₂
  have e := hsat p m m' t _ _ hc hc' ⟨t₁, runN_sound e₁, rfl⟩ ⟨t₂, runN_sound e₂, rfl⟩
  apply h₃
  rw [e₁, e₂, (List.cons.inj e).2]

/-! ## Theorems 1 and 3–6, stated

The speculative window of the contracts is the size of the reorder buffer. -/

/-- Theorem 1: `{|·|} ⊢ ⟦·⟧^spec_ct`, for every cache, predictor and scheduler. -/
def Theorem1 : Prop :=
  ∀ (C : Cache) (B : Predictor) (S : Scheduler) (w : Nat),
    Satisfies (baseHw C B S w) (contract (.spec w) .ct)

/-- Theorem 3: `{|·|}_loadDelay ⊢ ⟦·⟧^{seq-spec}_{ct-pc}`. -/
def Theorem3 : Prop :=
  ∀ (C : Cache) (B : Predictor) (S : Scheduler) (w : Nat), Satisfies (loadDelayHw C B S w) (ctpc w)

/-- Theorem 4: `{|·|}_loadDelay ⊢ ⟦·⟧^seq_arch`. -/
def Theorem4 : Prop :=
  ∀ (C : Cache) (B : Predictor) (S : Scheduler) (w : Nat),
    Satisfies (loadDelayHw C B S w) (contract .seq .arch)

/-- Theorem 5: `{|·|}_tt ⊢ ⟦·⟧^spec_ct`. -/
def Theorem5 : Prop :=
  ∀ (C : Cache) (B : Predictor) (S : Scheduler) (w : Nat),
    Satisfies (ttSem C B S w) (contract (.spec w) .ct)

/-- Theorem 6: `{|·|}_tt ⊢ ⟦·⟧^seq_arch`. -/
def Theorem6 : Prop :=
  ∀ (C : Cache) (B : Predictor) (S : Scheduler) (w : Nat),
    Satisfies (ttSem C B S w) (contract .seq .arch)

/-! ## Runners for the examples

A cache that always hits and logs the accessed addresses (instruction and data), the fall-through
predictor, a reorder buffer of `16` entries, and a scripted scheduler. -/

/-- The buffer size of the examples. -/
def bufSize : Nat := 16

/-- The step bound of the examples (every run below ends within it). -/
def hwFuel : Nat := 30

/-- The adversary's trace of `{|p|}_loadDelay`, if the run ends within `hwFuel` steps. -/
def runLD (p : Prog) (script : List Dir) (m : Mem) :
    Option (List (AObs logCache fallthrough (scriptSched script))) :=
  runN (hwL (C := logCache) (B := fallthrough) (S := scriptSched script) p bufSize delayGate)
    hwFuel (initHw logCache fallthrough (scriptSched script) m)

/-- The adversary's trace of `{|p|}_tt`, if the run ends within `hwFuel` steps. -/
def runTT (p : Prog) (script : List Dir) (m : Mem) :
    Option (List (AObs logCache fallthrough (scriptSched script))) :=
  runN (ttL (C := logCache) (B := fallthrough) (S := scriptSched script) p bufSize)
    hwFuel (ttInit logCache fallthrough (scriptSched script) m)

/-- The adversary's trace of the baseline `{|p|}`, if the run ends within `hwFuel` steps. -/
def runBase (p : Prog) (script : List Dir) (m : Mem) :
    Option (List (AObs logCache fallthrough (scriptSched script))) :=
  runN (hwL (C := logCache) (B := fallthrough) (S := scriptSched script) p bufSize noGate)
    hwFuel (initHw logCache fallthrough (scriptSched script) m)

/-! ## Example 1 on the baseline: `⟦·⟧^seq_arch` fails too -/

/-- The baseline processor does not satisfy `⟦·⟧^seq_arch`: Example 1 never reads `A[10]`
architecturally.

Proof: `Example1HW.differ`, with the common `⟦·⟧^seq_arch` trace of `Example1.seq_arch_same`. -/
theorem base_not_seq_arch :
    ¬ Satisfies (baseHw logCache fallthrough (scriptSched Example1HW.script) 16)
      (contract .seq .arch) :=
  not_satisfies_by 100 Example1.seq_arch_same.1 Example1.seq_arch_same.2 Example1HW.differ

/-! ## Example 2: loadDelay leaks through nested branches

```
0  load x, 210            // x = A[10]
1  load t, 220            // t = A[20]
2  y ← lnot (t | 1)       // y = 0
3  beqz y, 6              // always taken; predicted to fall through
4  beqz x, 6              // reached only speculatively
5  skip
```

The memories differ at `A[10]`. Under `⟦·⟧^seq_ct` both runs show `load 210 · load 220 · pc 6`.
The processor fetches through both branches (predicting fall-through), loads `x` (no branch before
it), and resolves the inner branch while the outer one is unresolved: with `x = 0` it rolls back
and squashes the `skip`, with `x = 1` it keeps it, and the buffer shows the difference. -/

namespace Example2

def regX : Reg := 0
def regT : Reg := 1
def regY : Reg := 2

def prog : Prog :=
  [ .load regX (.const 210),
    .load regT (.const 220),
    .assign regY (.un .lnot (.bin .or (.reg regT) (.const 1))),
    .beqz regY (some 6),
    .beqz regX (some 6),
    .skip ]

/-- `A[10] = 0`. -/
def mem₀ : Mem := fun _ => 0

/-- `A[10] = 1`. -/
def mem₁ : Mem := fun n => if n = 210 then 1 else 0

/-- Both memories have the same `⟦·⟧^seq_ct` trace.

Proof: By computation. -/
theorem seq_ct_same :
    contract .seq .ct prog mem₀ [.load 210, .load 220, .pc (some 6)] ∧
    contract .seq .ct prog mem₁ [.load 210, .load 220, .pc (some 6)] :=
  ⟨runN_sound (n := 20) (by decide), runN_sound (n := 20) (by decide)⟩

/-- Fetch the six instructions (ten entries), execute `load x`, then the inner branch (entry 8). -/
def script : List Dir :=
  [.fetch, .fetch, .fetch, .fetch, .fetch, .fetch, .execute 1, .execute 8]

/-- Both `loadDelay` runs end, with different traces.

Proof: By computation. -/
theorem differ :
    (runLD prog script mem₀).isSome = true ∧ (runLD prog script mem₁).isSome = true ∧
      runLD prog script mem₀ ≠ runLD prog script mem₁ := by
  decide

/-- **Example 2.** `{|·|}_loadDelay ⊬ ⟦·⟧^seq_ct`.

Proof: `differ`, with the common trace of `seq_ct_same`. -/
theorem loadDelay_not_seq_ct :
    ¬ Satisfies (loadDelayHw logCache fallthrough (scriptSched script) bufSize)
      (contract .seq .ct) :=
  not_satisfies_by hwFuel seq_ct_same.1 seq_ct_same.2 differ

/-- Consistency with Theorems 3 and 4: the contracts that loadDelay is claimed to satisfy tell the
memories apart (`⟦·⟧^{seq-spec}_{ct-pc}` through the speculative program counter at the inner
branch, `⟦·⟧^seq_arch` through the loaded value).

Proof: By computation. -/
theorem consistent :
    (runCtpc bufSize prog mem₀ 40).isSome = true ∧ (runCtpc bufSize prog mem₁ 40).isSome = true ∧
      runCtpc bufSize prog mem₀ 40 ≠ runCtpc bufSize prog mem₁ 40 ∧
    runC .seq .arch prog mem₀ 20 ≠ runC .seq .arch prog mem₁ 20 := by
  decide

end Example2

/-! ## Example 3: tt leaks non-transiently loaded data

```
0  load y, 100            // y = 10
1  load z, 200 + y        // z = A[y], before the bounds check
2  x ← y < 4
3  beqz x, ⊥              // bounds check; predicted to fall through
4  z ← z * 64
5  load w, 300 + z        // B[A[y] * 64], only speculatively
```

The memories are those of Example 1 and differ at `A[10]`. Under `⟦·⟧^seq_ct` both runs show
`load 100 · load 210 · pc ⊥`. `z` comes from a load with an empty label (no branch before it), so
`z ← z * 64` has an empty label too, and `tt` lets the speculative load of `B + z` run: the cache
logs `300` or `364`. -/

namespace Example3

open Example1 (regX regY regZ regW)

def prog : Prog :=
  [ .load regY (.const 100),
    .load regZ (.bin .add (.const 200) (.reg regY)),
    .assign regX (.bin .lt (.reg regY) (.const 4)),
    .beqz regX none,
    .assign regZ (.bin .mul (.reg regZ) (.const 64)),
    .load regW (.bin .add (.const 300) (.reg regZ)) ]

/-- Both memories have the same `⟦·⟧^seq_ct` trace.

Proof: By computation. -/
theorem seq_ct_same :
    contract .seq .ct prog Example1.mem₀ [.load 100, .load 210, .pc none] ∧
    contract .seq .ct prog Example1.mem₁ [.load 100, .load 210, .pc none] :=
  ⟨runN_sound (n := 20) (by decide), runN_sound (n := 20) (by decide)⟩

/-- Fetch the six instructions (eleven entries), execute both loads, the bounds check, the
multiplication and the load from `B` (entry 10), then the branch (entry 7). -/
def script : List Dir :=
  [.fetch, .fetch, .fetch, .fetch, .fetch, .fetch,
    .execute 1, .execute 3, .execute 5, .execute 8, .execute 10, .execute 7]

/-- Both `tt` runs end, with different traces.

Proof: By computation. -/
theorem differ :
    (runTT prog script Example1.mem₀).isSome = true ∧
      (runTT prog script Example1.mem₁).isSome = true ∧
      runTT prog script Example1.mem₀ ≠ runTT prog script Example1.mem₁ := by
  decide

/-- **Example 3.** `{|·|}_tt ⊬ ⟦·⟧^seq_ct`.

Proof: `differ`, with the common trace of `seq_ct_same`. -/
theorem tt_not_seq_ct :
    ¬ Satisfies (ttSem logCache fallthrough (scriptSched script) bufSize) (contract .seq .ct) :=
  tt_not_satisfies_by hwFuel seq_ct_same.1 seq_ct_same.2 differ

/-- Consistency with Theorems 5 and 6: `⟦·⟧^spec_ct` and `⟦·⟧^seq_arch` tell the memories apart.

Proof: By computation. -/
theorem consistent :
    runC (.spec bufSize) .ct prog Example1.mem₀ 40 ≠ runC (.spec bufSize) .ct prog Example1.mem₁ 40 ∧
    runC .seq .arch prog Example1.mem₀ 20 ≠ runC .seq .arch prog Example1.mem₁ 20 := by
  decide

/-- loadDelay does not leak on Example 3: the load from `B` waits for the bounds check.

Proof: By computation. -/
theorem loadDelay_same :
    (runLD prog script Example1.mem₀).isSome = true ∧
      runLD prog script Example1.mem₀ = runLD prog script Example1.mem₁ := by
  decide

end Example3

/-! ## Example 1 under the countermeasures

Both countermeasures stop Spectre v1, with the schedule that makes the baseline leak:
`loadDelay` delays the load of `A[y]`, and under `tt` the value of `A[y]` is labelled with the
unresolved branch, so the load from `B` sees `z = ⊥` and waits. -/

/-- With the schedule of `Example1HW`, neither countermeasure leaks on Example 1, while the
baseline does.

Proof: By computation. -/
theorem consistent_example1 :
    (runLD Example1.prog Example1HW.script Example1.mem₀).isSome = true ∧
      runLD Example1.prog Example1HW.script Example1.mem₀ =
        runLD Example1.prog Example1HW.script Example1.mem₁ ∧
    (runTT Example1.prog Example1HW.script Example1.mem₀).isSome = true ∧
      runTT Example1.prog Example1HW.script Example1.mem₀ =
        runTT Example1.prog Example1HW.script Example1.mem₁ ∧
    runBase Example1.prog Example1HW.script Example1.mem₀ ≠
      runBase Example1.prog Example1HW.script Example1.mem₁ := by
  decide

end MuAsm.OoO

end File_Countermeasures

/-! ## From n-level memory policies -/

section File_ProgrammingN

/-
n-level memory policies for µASM programs.

Every address has a level in `L`; an observer `obs` sees the addresses whose level is `≤ obs`. The
program-level properties of the Programming part hold for an n-level policy when they hold for
every observer. `PolicyN.view` is the policy as one observer sees it, and `lowEqN_iff` relates the
two.
-/

namespace MuAsm

open HSContract (NI RelNI)

/-- An n-level memory policy: every address has a level in `L`.

Arguments:
* `L`: the levels. -/
abbrev PolicyN (L : Type) := Nat → L

section NLevel

variable {L : Type} [Preorder L] [DecidableLE L]

/-- `m ≃_{π,obs} m'`: the memories agree on every address whose level `obs` sees.

Arguments:
* `π`: the policy.
* `obs`: the observer.
* `m`, `m'`: the memories. -/
def lowEqN (π : PolicyN L) (obs : L) (m m' : Mem) : Prop :=
  ∀ n, π n ≤ obs → m n = m' n

/-- The policy as `obs` sees it: the addresses it sees are `L`, the others `H`.

Arguments:
* `π`: the policy.
* `obs`: the observer. -/
def PolicyN.view (π : PolicyN L) (obs : L) : Policy :=
  fun n => if π n ≤ obs then .L else .H

/-- `lowEqN` is `lowEq` for the policy `obs` sees.

Proof: By cases on `π n ≤ obs` for every address. -/
theorem lowEqN_iff (π : PolicyN L) (obs : L) (m m' : Mem) :
    lowEqN π obs m m' ↔ lowEq (PolicyN.view π obs) m m' := by
  unfold lowEqN lowEq PolicyN.view
  constructor
  · intro h n hn
    by_cases hl : π n ≤ obs
    · exact h n hl
    · simp [hl] at hn
  · intro h n hn
    exact h n (by simp [hn])

/-- `lowEqN π obs` is `lowEq` of the view, as relations.

Proof: `lowEqN_iff`. -/
theorem lowEqN_eq (π : PolicyN L) (obs : L) : lowEqN π obs = lowEq (PolicyN.view π obs) := by
  funext m m'
  exact propext (lowEqN_iff π obs m m')

/-- Vanilla sandboxing for every observer: `p` never reads, architecturally, an address that some
observer does not see in a way that observer can tell.

Arguments:
* `π`: the policy.
* `p`: the program. -/
def vanillaSandboxedN (π : PolicyN L) (p : Prog) : Prop :=
  ∀ obs, NI (lowEqN π obs) (contract .seq .arch) p

/-- General sandboxing with respect to a contract, for every observer.

Arguments:
* `π`: the policy.
* `c`: the contract.
* `p`: the program. -/
def generallySandboxedN (π : PolicyN L) (c : Contract) (p : Prog) : Prop :=
  vanillaSandboxedN π p ∧ ∀ obs, NI (lowEqN π obs) c p

/-- Vanilla constant time for every observer: `p ⊢ NI(≃_{π,obs}, ⟦·⟧^seq_ct)`.

Arguments:
* `π`: the policy.
* `p`: the program. -/
def vanillaCTN (π : PolicyN L) (p : Prog) : Prop :=
  ∀ obs, NI (lowEqN π obs) (contract .seq .ct) p

/-- General constant time with respect to a contract, for every observer.

Arguments:
* `π`: the policy.
* `c`: the contract.
* `p`: the program. -/
def generallyCTN (π : PolicyN L) (c : Contract) (p : Prog) : Prop :=
  ∀ obs, NI (lowEqN π obs) c p

/-- Speculative non-interference (Definition 5) for every observer.

Arguments:
* `π`: the policy.
* `c`: the contract.
* `p`: the program. -/
def SNIN (π : PolicyN L) (c : Contract) (p : Prog) : Prop :=
  ∀ obs, RelNI (lowEqN π obs) (contract .seq .ct) c p

/-- n-level vanilla sandboxing is vanilla sandboxing for every observer's view.

Proof: `lowEqN_eq`. -/
theorem vanillaSandboxedN_iff (π : PolicyN L) (p : Prog) :
    vanillaSandboxedN π p ↔ ∀ obs, vanillaSandboxed (PolicyN.view π obs) p := by
  simp only [vanillaSandboxedN, vanillaSandboxed, lowEqN_eq]

/-- n-level vanilla constant time is vanilla constant time for every observer's view.

Proof: `lowEqN_eq`. -/
theorem vanillaCTN_iff (π : PolicyN L) (p : Prog) :
    vanillaCTN π p ↔ ∀ obs, vanillaCT (PolicyN.view π obs) p := by
  simp only [vanillaCTN, vanillaCT, lowEqN_eq]

/-- n-level SNI is SNI for every observer's view.

Proof: `lowEqN_eq`. -/
theorem SNIN_iff (π : PolicyN L) (c : Contract) (p : Prog) :
    SNIN π c p ↔ ∀ obs, SNI (PolicyN.view π obs) c p := by
  simp only [SNIN, SNI, lowEqN_eq]

end NLevel

end MuAsm

end File_ProgrammingN

-- =================================================================================================
/-! # Step 6. Timing taint -/
-- =================================================================================================

/-! ## From Timing.lean -/

section File_Timing

/-
Step 6: timing.

* `TNI`: timing non-interference. Labels go through `↓T_P` (return values hidden), and the LTSs
  are compared with strong bisimilarity `∼`, so every rule step (one clock cycle) must be matched by
  exactly one rule step. `TFNI` (in `TaintFNI.lean`) is the same with `↓F_P`.
* The taint of `Taint.lean` is already a timing taint: it tracks the control fields (`busy`, `a`,
  `step`) that decide which rule fires and when a guard holds. Its lock-step relation is a strong
  bisimulation (`taint_bisim_with`), so it gives `TFNI` and `TNI`, not only `FNI`.
* `ConstantModule` with `a` secret is not `TNI`: with `a = 0`, `mulStepFast` finishes in one cycle;
  with `a = 1`, `mulStep` needs eight, so `getV` is ready at different times. The taint rejects it.
* A remark on `≈` in `NFI.lean`: `WeakStep A a τ a'` needs at least one `τ` step, so a `τ` step can
  never be matched by staying put. Then `≈` sees some timing: the chain `0 →τ 1` is not weakly
  bisimilar to `0 →τ 1 →τ 2` (`tau_plus`), although they are in Milner's sense (`chain_hat`), where
  `τ` may be matched by `τ*`. `WeakStepHat` and `FNIHat` give that variant.
-/

open BluespecPrelude
open BluespecVerification
open ReachingStar.Security
open ReachingStar.MultiplierImpl

namespace ReachingStar.Security

open ReachingStar.Bluespec

/-! ## Timing non-interference -/

/-- `⟦M⟧^{P_i}` seen through `↓T_P`.

Arguments:
* `P`: the policy.
* `g`: the encoding of high inputs.
* `i`: the index.
* `m`: the module.
* `init`: the initial state. -/
noncomputable def TwoLevelPolicy.semTAt {R I M : Type} [Zero I] (P : TwoLevelPolicy M)
    (g : Label M → I) (i : I) (m : Bluespec.Module R M) (init : m.State) :
    LTS m.State (LTSLabel (Label M)) :=
  semAtWith P P.projectT g i m init

/-- Timing non-interference: `∀ i, ⟦M⟧^P_T ∼ ⟦M⟧^{P_i}_T`. The observer sees which methods are
called, when, and with which low arguments, but no return value.

Arguments:
* `P`: the policy, with its encoding of high inputs.
* `m`: the module.
* `init`: the initial state. -/
noncomputable def TNI {R I M : Type} [Zero I] (P : IndexedPolicy I M) (m : Bluespec.Module R M)
    (init : m.State) : Prop :=
  ∀ i : I, LTS.StronglyBisimilar (P.semT m init) (P.semTAt P.g i m init)

section Steps

variable {R M : Type} {P : TwoLevelPolicy M} {m : Bluespec.Module R M} {init s s' : m.State}

/-- A method call is a step of `⟦M⟧^P_T`.

Proof: `oraat_vis_iff`, then `LTS.map_step`. -/
theorem semT_vis {e : Label M} (h : m.getMethod s e s') :
    (P.semT m init).Step s (P.projectT (.vis e)) s' :=
  LTS.map_step (A := m.oraat init) (f := P.projectT) (l := .vis e) (Module.oraat_vis_iff.mpr h)

/-- A rule step is a `τ` step of `⟦M⟧^P_T`.

Proof: `oraat_tau_iff`, then `LTS.map_step`. -/
theorem semT_tau (h : m.getARule s s') : (P.semT m init).Step s .τ s' :=
  LTS.map_step (A := m.oraat init) (f := P.projectT) (l := .τ) (Module.oraat_tau_iff.mpr h)

/-- When no method is hidden, a `τ` step of `semAtWith` is a rule step.

Arguments:
* `hP`: no method label projects to `τ`.
* `h`: the `τ` step.

Proof: A `τ` label comes from a rule. -/
theorem semAtWith_tau_rule {I : Type} [Zero I] {pr : LTSLabel (Label M) → LTSLabel (Label M)}
    {g : Label M → I} {i : I} (hP : ∀ e, pr (.vis e) ≠ .τ)
    (h : (semAtWith P pr g i m init).Step s .τ s') : m.getARule s s' := by
  obtain ⟨l₀, hl, hs, -⟩ := semAtWith_inv h
  cases l₀ with
  | τ => exact Module.oraat_tau_iff.mp hs
  | vis e => exact absurd hl (hP e)

end Steps

/-! ## A remark on `≈` -/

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

/-- With `≈` of `NFI.lean`, one internal step is not weakly bisimilar to two.

Proof: Answer `0 →τ 1` on the right by a weak step on the left: it ends in `1`, the end. Then
`1 →τ 2` on the right needs a weak step from `1`, which needs a step: there is none. -/
theorem tau_plus : ¬ LTS.WeaklyBisimilar (chain 1) (chain 2) := by
  rintro ⟨R, hR, h00⟩
  have hb₁ : (chain 2).Step 0 .τ 1 := ⟨rfl, rfl, by decide⟩
  obtain ⟨a', ha', hR₁⟩ := (hR _ _ h00 .τ).2 1 hb₁
  have ha'1 : 1 ≤ a' := by
    have := chain_weakStep_mono ha'
    omega
  have hb₂ : (chain 2).Step 1 .τ 2 := ⟨rfl, rfl, by decide⟩
  obtain ⟨a'', ha'', -⟩ := (hR _ _ hR₁ .τ).2 2 hb₂
  exact chain_no_weak ha'1 ha''

/-- Milner's weak transitions: `τ` may be matched by `τ*`, possibly empty; a visible label by
`τ* l τ*`.

Arguments:
* `A`: the LTS.
* `a`: the start state.
* the label and the end state. -/
def LTS.WeakStepHat {S E : Type _} (A : LTS S (LTSLabel E)) (a : S) : LTSLabel E → S → Prop
  | .τ, a' => A.TauStar a a'
  | .vis e, a' => A.WeakStep a (.vis e) a'

/-- Milner's weak bisimulation relations.

Arguments:
* `A`, `B`: the two LTSs.
* `R`: the relation. -/
def LTS.IsWeakBisimRelHat {Sa Sb E : Type _} (A : LTS Sa (LTSLabel E)) (B : LTS Sb (LTSLabel E))
    (R : Sa → Sb → Prop) : Prop :=
  ∀ a b, R a b → ∀ l : LTSLabel E,
    (∀ a', A.Step a l a' → ∃ b', B.WeakStepHat b l b' ∧ R a' b') ∧
    (∀ b', B.Step b l b' → ∃ a', A.WeakStepHat a l a' ∧ R a' b')

/-- Milner's weak bisimilarity.

Arguments:
* `A`, `B`: the two LTSs. -/
def LTS.WeaklyBisimilarHat {Sa Sb E : Type _} (A : LTS Sa (LTSLabel E))
    (B : LTS Sb (LTSLabel E)) : Prop :=
  ∃ R : Sa → Sb → Prop, LTS.IsWeakBisimRelHat A B R ∧ R A.I B.I

/-- A weak step of `NFI.lean` is a weak step in Milner's sense.

Proof: For `τ`, `τ* τ τ*` is a `τ*` path. -/
theorem LTS.WeakStep.toHat {S E : Type _} {A : LTS S (LTSLabel E)} {a a' : S} {l : LTSLabel E}
    (h : A.WeakStep a l a') : A.WeakStepHat a l a' := by
  cases l with
  | vis e => exact h
  | τ =>
    obtain ⟨a₁, a₂, h₁, h₂, h₃⟩ := h
    exact h₁.trans (Relation.ReflTransGen.head h₂ h₃)

/-- `≈` of `NFI.lean` implies Milner's weak bisimilarity.

Proof: The same relation, with `WeakStep.toHat`. -/
theorem LTS.WeaklyBisimilar.toHat {Sa Sb E : Type _} {A : LTS Sa (LTSLabel E)}
    {B : LTS Sb (LTSLabel E)} (h : LTS.WeaklyBisimilar A B) : LTS.WeaklyBisimilarHat A B := by
  obtain ⟨R, hR, hI⟩ := h
  refine ⟨R, fun a b hab l => ?_, hI⟩
  obtain ⟨h₁, h₂⟩ := hR a b hab l
  refine ⟨fun a' ha => ?_, fun b' hb => ?_⟩
  · obtain ⟨b', hb, hr⟩ := h₁ a' ha
    exact ⟨b', hb.toHat, hr⟩
  · obtain ⟨a', ha, hr⟩ := h₂ b' hb
    exact ⟨a', ha.toHat, hr⟩

/-- In Milner's sense, the two chains are weakly bisimilar: every `τ` is matched by staying put.

Proof: Relate all states. -/
theorem chain_hat : LTS.WeaklyBisimilarHat (chain 1) (chain 2) := by
  refine ⟨fun _ _ => True, ?_, trivial⟩
  intro a b _ l
  refine ⟨fun a' ha => ⟨b, ?_, trivial⟩, fun b' hb => ⟨a, ?_, trivial⟩⟩
  · obtain ⟨rfl, -, -⟩ := chain_step ha
    exact Relation.ReflTransGen.refl
  · obtain ⟨rfl, -, -⟩ := chain_step hb
    exact Relation.ReflTransGen.refl

/-- FNI with Milner's weak bisimilarity: the number of internal steps is not observed at all.

Arguments:
* `P`: the policy.
* `m`: the module.
* `init`: the initial state. -/
noncomputable def FNIHat {R I M : Type} [Zero I] (P : IndexedPolicy I M) (m : Bluespec.Module R M)
    (init : m.State) : Prop :=
  ∀ i : I, LTS.WeaklyBisimilarHat (P.semF m init) (P.semFAt P.g i m init)

/-- `FNI` implies `FNIHat`.

Proof: `WeaklyBisimilar.toHat` for every index. -/
theorem FNI.toHat {R I M : Type} [Zero I] {P : IndexedPolicy I M} {m : Bluespec.Module R M}
    {init : m.State} (h : FNI P m init) : FNIHat P m init :=
  fun i => (h i).toHat

end ReachingStar.Security

namespace ReachingStar.Bluespec.Multiplier.Taint

/-! ## The taint gives timing non-interference -/

/-- If no shadow the taint can reach leaks, `ImplOf val` is `TNI`.

Proof: `taint_bisim_with` with `↓T_P` (`projectT_put_congr`). -/
theorem taint_TNI (l0 l1 : TwoLevel) (val : State → Nat) (vLevel : Shadow → TwoLevel)
    (hval : ValSound val vLevel) (hsafe : ∀ t, ShadowReach [l0, l1] t → NoLeak vLevel t) :
    TNI (pol l0 l1) (ImplOf val) idleI := fun i =>
  ⟨taintRel [l0, l1],
    taint_bisim_with (pol l0 l1).toTwoLevelPolicy.projectT
      (fun _ _ _ _ v ha hb => projectT_put_congr v ha hb) hval hsafe i,
    lowShadow, .init, lowEq_refl⟩

/-- `ConstantModule` with `b` secret is `TNI`.

Proof: `taint_TNI` with `inv_secret_b` and `noLeak_of_inv`. -/
theorem const_TNI_secret_b : TNI (pol .low .high) ConstImpl idleI :=
  taint_TNI .low .high (fun _ => 0) constLevel const_sound
    (fun _ ht => noLeak_of_inv (inv_secret_b ht))

/-- With `a` secret, the taint rejects `ConstantModule`: after `put` and one `mulStep`, `step_S`
is high, so the guard of `getV` depends on `a`.

Proof: Compute the shadow. -/
theorem const_secret_a_rejected : ∃ t, ShadowReach [.high, .low] t ∧ ¬ NoLeak constLevel t :=
  ⟨_, .rule .mulStep (.meth .put .init), fun h => absurd (noLeak_parts h).2.1 (by decide)⟩

/-! ## `ConstantModule` with `a` secret is not `TNI` -/

/-- The state after `put(0, 0)` and `mulStepFast`: finished. -/
def doneFast : State :=
  { a := 0, b := 0, prod := 0, carry := 0, step := ReachingStar.MultiplierImpl.width, busy := true }

/-- A rule step after `put(1, b)` is `mulStep`, which counts one step.

Arguments:
* `hr`: the rule step.

Proof: `mulStepFast` needs `a = 0`; `mulStep` sets `step` to `0 + 1`. -/
theorem rule_from_one {b' : Word} {s : State} (hr : ConstImpl.getARule (init_state 1 b') s) :
    s.step = 1 := by
  obtain ⟨r, hr⟩ := hr
  cases r with
  | mulStep =>
    have h : rule_mulStep (init_state 1 b') = (BTrue Unit_, s) := hr
    unfold rule_mulStep at h
    split at h
    · injection h with _ hs
      subst hs
      rfl
    · simp at h
  | mulStepFast =>
    have h : rule_mulStepFast (init_state 1 b') = (BTrue Unit_, s) := hr
    unfold rule_mulStepFast at h
    split at h
    · rename_i hcond
      exact absurd hcond.2.1 (show (1 : Word).toNat ≠ 0 by decide)
    · simp at h

/-- `ConstantModule` with `a` secret is not `TNI`, although `getV` always returns `0`.

Proof: Suppose a strong bisimulation `R` for the index of `a = 1`.
1. The left runs `put(0, 0)`. The right must answer with one `put` with the same projection and
   index `a = 1` (`idx_put`).
2. The left runs `mulStepFast` and is finished (`doneFast`). The right must answer with one rule
   step, which is `mulStep` and leaves `step = 1` (`rule_from_one`).
3. The left calls `getV`. The right must answer with `getV`, whose guard needs `step = 8`. -/
theorem const_not_TNI_secret_a : ¬ TNI (pol .high .low) ConstImpl idleI := by
  intro hT
  obtain ⟨R, hR, hinit⟩ := hT (canon .high .low 1 0)
  have hRI : R idleI idleI := hinit
  -- 1. `put(0, 0)` on the left
  have hput : ConstImpl.getMethod idleI ⟨.put, Footprint.arg2 (0 : Word) (0 : Word) Unit_⟩
      (init_state 0 0) :=
    ⟨0, 0, Unit_, rfl, rfl, rfl⟩
  have hs₁ := semT_vis (P := (pol .high .low).toTwoLevelPolicy) (init := idleI) hput
  obtain ⟨b₁, hb₁, hR₁⟩ := (hR _ _ hRI _).1 _ hs₁
  obtain ⟨b', rfl⟩ : ∃ b', b₁ = init_state 1 b' := by
    obtain ⟨l₀, hl, hs, hk⟩ := semAtWith_inv hb₁
    cases l₀ with
    | τ => exact absurd hl.symm (projectT_ne_tau _)
    | vis e =>
      have hm := Module.oraat_vis_iff.mp hs
      have hn := name_eq_of_projectT hl
      obtain ⟨n, fp⟩ := e
      cases n with
      | getA => cases hn
      | getV => cases hn
      | put =>
        obtain ⟨a', b', v', hact, rfl, -⟩ := hm
        have hc : b₁ = init_state a' b' := (congrArg (fun r => r.avAction_) hact).symm
        rcases hk with hlow | hidx
        · exact absurd hlow (not_isLow_put (.inl rfl) a' b' v')
        · have hidx' : (pol .high .low).idx (pol .high .low).g
              ⟨.put, Footprint.arg2 a' b' v'⟩ = canon .high .low 1 0 := hidx
          rw [idx_put (.inl rfl)] at hidx'
          have ha' : a' = 1 := congrArg (fun c : Canon .high .low => c.val.1) hidx'
          subst ha'
          exact ⟨b', hc⟩
  -- 2. `mulStepFast` on the left, one rule step on the right
  have hr₂ : ConstImpl.getARule (init_state 0 0) doneFast := ⟨.mulStepFast, rfl⟩
  have hτ₂ := semT_tau (P := (pol .high .low).toTwoLevelPolicy) (init := idleI) hr₂
  obtain ⟨b₂, hb₂, hR₂⟩ := (hR _ _ hR₁ _).1 _ hτ₂
  have hstep₂ : b₂.step = 1 :=
    rule_from_one (semAtWith_tau_rule (fun e => projectT_ne_tau e) hb₂)
  -- 3. `getV` on the left; the right is not ready
  have hget : ConstImpl.getMethod doneFast ⟨.getV, Footprint.arg0 0⟩ doneFast :=
    ⟨0, rfl, rfl, rfl⟩
  have hsV := semT_vis (P := (pol .high .low).toTwoLevelPolicy) (init := idleI) hget
  obtain ⟨b₃, hb₃, -⟩ := (hR _ _ hR₂ _).1 _ hsV
  obtain ⟨l₀, hl, hs, -⟩ := semAtWith_inv hb₃
  cases l₀ with
  | τ => exact absurd hl.symm (projectT_ne_tau _)
  | vis e =>
    have hm := Module.oraat_vis_iff.mp hs
    have hn := name_eq_of_projectT hl
    obtain ⟨n, fp⟩ := e
    cases n with
    | put => cases hn
    | getA => cases hn
    | getV =>
      obtain ⟨v, -, -, hrdy⟩ := hm
      have hready : b₂.busy = true ∧ b₂.step = ReachingStar.MultiplierImpl.width := by
        unfold ReachingStar.MultiplierImpl.meth_RDY_getV at hrdy
        split at hrdy
        · assumption
        · simp at hrdy
      rw [hstep₂] at hready
      exact absurd hready.2 (by decide)

end ReachingStar.Bluespec.Multiplier.Taint

end File_Timing

/-! ## From n levels: timing non-interference -/

section File_TimingN

/-
Step 6 for n levels: timing non-interference for every observer.

* `TNIN`: `TNI` (strong bisimilarity of the `↓T` views) for every observer.
* `FNIHatN`: FNI with Milner's weak bisimilarity, for every observer.
* `taint_TNIN`: the n-level taint implies `TNIN`.
* `const_TNIN`: `ConstantModule` with `a` at `⊥` is `TNIN` for every level of `b`.
* `const_not_TNIN`: if some observer sees `b` but not `a`, `ConstantModule` is not `TNIN`: the
  number of rule steps depends on `a`.
-/

open BluespecPrelude
open BluespecVerification
open ReachingStar.Security
open ReachingStar.MultiplierImpl

namespace ReachingStar.Security

open ReachingStar.Bluespec

section NLevel

variable {L : Type} [Fintype L] [Lattice L] [OrderBot L] [DecidableLE L]

/-- n-level timing non-interference: `TNI` for every observer. An observer sees which methods are
called, when, and with which arguments it sees, but no return value.

Arguments:
* `Q`: the n-level policy.
* `m`: the module.
* `init`: the initial state. -/
noncomputable def TNIN {I : L → Type} [∀ obs, Zero (I obs)] {R M : Type} (Q : NPolicy L I M)
    (m : Bluespec.Module R M) (init : m.State) : Prop :=
  ∀ obs : L, TNI (Q.view obs) m init

/-- n-level FNI with Milner's weak bisimilarity: `FNIHat` for every observer.

Arguments:
* `Q`: the n-level policy.
* `m`: the module.
* `init`: the initial state. -/
noncomputable def FNIHatN {I : L → Type} [∀ obs, Zero (I obs)] {R M : Type} (Q : NPolicy L I M)
    (m : Bluespec.Module R M) (init : m.State) : Prop :=
  ∀ obs : L, FNIHat (Q.view obs) m init

end NLevel

end ReachingStar.Security

namespace ReachingStar.Bluespec.Multiplier.Taint

section NLevel

variable {L : Type} [Fintype L] [Lattice L] [OrderBot L] [DecidableLE L]

/-- Step 6 for n levels: if no reachable shadow leaks to any observer, `ImplOf val` is `TNIN`.

Proof: `taint_TNI` for every observer's view (`multNPolicy_view`); its reachable shadows lift
(`shadowReach_lift`) and do not leak (`noLeakN_iff`). -/
theorem taint_TNIN (la lb : L) (val : State → Nat) (vlN : ShadowN L → L)
    (vl : Shadow → TwoLevel) (hvl : ∀ obs t, lower obs (vlN t) = vl (t.seenBy obs))
    (hval : ValSound val vl) (hsafe : ∀ obs t, ShadowReachN [la, lb] t → NoLeakN obs vlN t) :
    TNIN (multNPolicy la lb) (ImplOf val) idleI := fun obs => by
  rw [multNPolicy_view]
  refine taint_TNI (lower obs la) (lower obs lb) val vl hval fun t₂ h₂ => ?_
  obtain ⟨t, ht, rfl⟩ := shadowReach_lift obs [la, lb] h₂
  exact (noLeakN_iff obs vlN vl (hvl obs) t).mp (hsafe obs t ht)

/-- `ConstantModule` with `a` at `⊥` is `TNIN` for every level of `b`.

Proof: `taint_TNIN` with `const_safeN`. -/
theorem const_TNIN (lb : L) : TNIN (multNPolicy (⊥ : L) lb) ConstImpl idleI :=
  taint_TNIN ⊥ lb (fun _ => 0) constLevelN constLevel constLevelN_seenBy const_sound
    (const_safeN lb)

/-- If some observer sees `b` but not `a`, `ConstantModule` is not `TNIN`: that observer counts
the rule steps, and `put(0, b)` takes one where `put(1, b)` takes eight.

Proof: The observer's view is `pol .high .low` (`multNPolicy_view`, `lower_high_low`);
`const_not_TNI_secret_a`. -/
theorem const_not_TNIN (la lb obs : L) (ha : ¬ la ≤ obs) (hb : lb ≤ obs) :
    ¬ TNIN (multNPolicy la lb) ConstImpl idleI := by
  intro h
  have hT := h obs
  rw [multNPolicy_view] at hT
  have key : ∀ l0 l1 : TwoLevel, l0 = .high → l1 = .low → ¬ TNI (pol l0 l1) ConstImpl idleI := by
    rintro l0 l1 rfl rfl
    exact const_not_TNI_secret_a
  exact key _ _ (lower_high_low ha hb).1 (lower_high_low ha hb).2 hT

end NLevel

end ReachingStar.Bluespec.Multiplier.Taint

end File_TimingN

/-! ## From MultContract.lean -/

section File_MultContract

/-
Steps 3 and 4 in the framework of hardware-software contracts.

The multiplier of `Multiplier.lean` becomes an instance of the framework of `ContractFramework.lean`:
* Programs are the sequences of calls that software makes (`MProg`); inputs are the operands of the
  successive `put`s (`MIn`).
* Hardware (`implT`): the implementation, run by the program from the idle state. A call whose
  guard holds completes; otherwise a rule fires, taking one clock cycle (`mulStepFast` if `a = 0`,
  `mulStep` otherwise). The adversary sees the calls and the cycles: the timing channel of Step 6.
  Returned values are data the program receives, not side-channel observations.
* Contracts: the specification, run by the same program, observed through its labels:
  * `cCalls`: which method is called;
  * `cFun`: the calls and the values `getV` returns, the specification's interface (the labels
    that FNI compares, `↓F`);
  * `cZero`: the calls and, for each `put`, whether the first operand is `0`.

Results.
* Step 3 recast. `impl_not_cFun`, `impl_not_cCalls`: the implementation leaks more than the
  specification. `put(0, 0)` and `put(1, 0)` have the same product, but the shortcut `mulStepFast`
  finishes the first in one cycle and the second takes eight. With `a` secret the timing is not
  non-interferent (`impl_not_NI_aSecret`), and the implementation does not satisfy the contract
  that exposes only `b` (`impl_not_lowC_b`).
* Step 4 recast. `impl_cZero`: `{|·|}_impl ⊢ ⟦·⟧_zero`, the timing reveals exactly whether `a = 0`,
  which is what the taint of Steps 4 and 6 tracks (the guards of the rules read `a = 0`, `busy` and
  `step`). With `a` public every program is NI w.r.t. `⟦·⟧_zero` (`cZero_NI`), hence, by
  Proposition 2, its timing is NI on the implementation (`impl_NI_aPublic`).
* FNI as contract satisfaction (`satisfies_lowC_iff`): NI for every program is satisfaction of the
  contract `lowC lo` that exposes exactly the low part `lo` of the input. So `impl_lowC_a`: the
  implementation satisfies the contract that exposes the first operands.

The step functions are those `ImplModule` and `SpecModule` are built from (`meth_*`, `rule_*`);
the guards `meth_RDY_*` and the rule conditions are restated as `iReady`, `sReady` and `iTick`.

Lean 4 core, on top of `Multiplier.lean`.
-/

namespace ReachingStar.Bluespec.Multiplier.Contracts

/-! ## Programs, inputs, events -/

/-- The words the multiplier takes. -/
abbrev MWord := BitVec ReachingStar.MultiplierImpl.width

/-- The calls software makes. -/
inductive Call where
  | put
  | getV
  | getA
  deriving DecidableEq, Repr

/-- Programs: a sequence of calls. -/
abbrev MProg := List Call

/-- Inputs: the operands of the successive `put`s. -/
abbrev MIn := List (MWord × MWord)

/-- Events of a run. -/
inductive Ev where
  /-- A call completes. -/
  | call (c : Call)
  /-- `getV` returns `v`. -/
  | ret (v : Nat)
  /-- Whether the first operand of a `put` is `0`. -/
  | zero (z : Bool)
  /-- A clock cycle in which a rule fires. -/
  | tick
  deriving DecidableEq, Repr

/-- Configurations: the calls left, the operands left, and the module state. -/
structure Cfg (St : Type) where
  prog : MProg
  ins : MIn
  st : St

/-- A step seen through an observer `f`, which keeps or drops events.

Arguments:
* `f`: the observer.
* `step`: the step.
* `c`: the configuration. -/
def obs {St : Type} (f : Ev → Option Ev) (step : Cfg St → Option (List Ev × Cfg St))
    (c : Cfg St) : Option (List Ev × Cfg St) :=
  (step c).map fun r => (r.1.filterMap f, r.2)

/-- An observed step.

Proof: By definition. -/
theorem obs_some {St : Type} {f : Ev → Option Ev} {step : Cfg St → Option (List Ev × Cfg St)}
    {c c' : Cfg St} {ls : List Ev} (h : step c = some (ls, c')) :
    obs f step c = some (ls.filterMap f, c') := by
  first
    | exact congrArg (Option.map (fun r => (r.1.filterMap f, r.2))) h
    | simp [obs, h]

/-! ## The implementation -/

/-- Implementation states. -/
abbrev IState := ReachingStar.MultiplierImpl.State

/-- Specification states. -/
abbrev SState := ReachingStar.MultiplierSpec.State

/-- The guards of the implementation's methods (`meth_RDY_*`). -/
def iReady (s : IState) : Call → Bool
  | .put => decide (s.busy = false)
  | .getV | .getA => decide (s.busy = true ∧ s.step = ReachingStar.MultiplierImpl.width)

/-- One clock cycle: the rule whose guard holds fires, `mulStepFast` if `a = 0` and `mulStep`
otherwise; `none` if neither guard holds. -/
def iTick (s : IState) : Option IState :=
  if s.busy = true ∧ s.step < ReachingStar.MultiplierImpl.width then
    if s.a = 0 then some (ReachingStar.MultiplierImpl.rule_mulStepFast s).2
    else some (ReachingStar.MultiplierImpl.rule_mulStep s).2
  else none

/-- The implementation run by a program. A call whose guard holds completes; otherwise a rule fires;
if neither can happen the configuration is stuck and steps to itself, so the run never ends. -/
def iStep (c : Cfg IState) : Option (List Ev × Cfg IState) :=
  match c.prog with
  | [] => none
  | k :: p =>
    if iReady c.st k then
      match k with
      | .put =>
        some ([.call .put],
          ⟨p, c.ins.tail, (ReachingStar.MultiplierImpl.meth_put c.st (c.ins.headD (0, 0)).1
            (c.ins.headD (0, 0)).2).avAction_⟩)
      | .getV =>
        some ([.call .getV, .ret (ReachingStar.MultiplierImpl.meth_getV c.st).avValue_],
          ⟨p, c.ins, (ReachingStar.MultiplierImpl.meth_getV c.st).avAction_⟩)
      | .getA =>
        some ([.call .getA], ⟨p, c.ins, (ReachingStar.MultiplierImpl.meth_getA c.st).avAction_⟩)
    else
      match iTick c.st with
      | some s' => some ([.tick], ⟨k :: p, c.ins, s'⟩)
      | none => some ([], ⟨k :: p, c.ins, c.st⟩)

/-! ## The specification -/

/-- The guards of the specification's methods (`meth_RDY_*`). -/
def sReady (σ : SState) : Call → Bool
  | .put => decide (σ.busy = false)
  | .getV | .getA => decide (σ.busy = true)

/-- The specification run by a program. Each call completes at once; a `put` also shows whether
its first operand is `0` (only `⟦·⟧_zero` keeps that event). A call whose guard is false is stuck. -/
def sStep (c : Cfg SState) : Option (List Ev × Cfg SState) :=
  match c.prog with
  | [] => none
  | k :: p =>
    if sReady c.st k then
      match k with
      | .put =>
        some ([.call .put, .zero (decide ((c.ins.headD (0, 0)).1.toNat = 0))],
          ⟨p, c.ins.tail, (ReachingStar.MultiplierSpec.meth_put c.st (c.ins.headD (0, 0)).1
            (c.ins.headD (0, 0)).2).avAction_⟩)
      | .getV =>
        some ([.call .getV, .ret (ReachingStar.MultiplierSpec.meth_getV c.st).avValue_],
          ⟨p, c.ins, (ReachingStar.MultiplierSpec.meth_getV c.st).avAction_⟩)
      | .getA =>
        some ([.call .getA], ⟨p, c.ins, (ReachingStar.MultiplierSpec.meth_getA c.st).avAction_⟩)
    else some ([], c)

/-! ## Observers, hardware and contracts -/

/-- The timing adversary: calls and cycles. -/
def tView : Ev → Option Ev
  | .call c => some (.call c)
  | .tick => some .tick
  | _ => none

/-- `⟦·⟧_calls`: calls only. -/
def callsView : Ev → Option Ev
  | .call c => some (.call c)
  | _ => none

/-- `⟦·⟧_fun`: calls and returned values. -/
def funView : Ev → Option Ev
  | .call c => some (.call c)
  | .ret v => some (.ret v)
  | _ => none

/-- `⟦·⟧_zero`: calls and whether the first operand of each `put` is `0`. -/
def zeroView : Ev → Option Ev
  | .call c => some (.call c)
  | .zero z => some (.zero z)
  | _ => none

/-- `{|·|}_impl`: the timing of the implementation, from the idle state. -/
def implT : HSContract.TraceSem MProg MIn Ev := fun p i t =>
  MuAsm.Run (obs tView iStep) ⟨p, i, ReachingStar.MultiplierImpl.idle_state⟩ t

/-- The contract that observes the specification through `f`, from its initial state. -/
def specC (f : Ev → Option Ev) : HSContract.TraceSem MProg MIn Ev := fun p i t =>
  MuAsm.Run (obs f sStep) ⟨p, i, ReachingStar.MultiplierSpec.init_state⟩ t

/-- `⟦·⟧_calls`. -/
abbrev cCalls : HSContract.TraceSem MProg MIn Ev := specC callsView

/-- `⟦·⟧_fun`. -/
abbrev cFun : HSContract.TraceSem MProg MIn Ev := specC funView

/-- `⟦·⟧_zero`. -/
abbrev cZero : HSContract.TraceSem MProg MIn Ev := specC zeroView

/-! ## Step 3 recast: the timing leaks beyond the specification -/

/-- `put` then `getV`. -/
def prog₁ : MProg := [.put, .getV]

/-- `put(0, 0)`. -/
def in₀ : MIn := [(0, 0)]

/-- `put(1, 0)`. -/
def in₁ : MIn := [(1, 0)]

/-- The hardware trace of `p` from `i`, if the run ends within `30` steps. -/
def runImpl (p : MProg) (i : MIn) : Option (List Ev) :=
  MuAsm.runN (obs tView iStep) 30 ⟨p, i, ReachingStar.MultiplierImpl.idle_state⟩

/-- Both inputs have the same `⟦·⟧_fun` trace: the product is `0`.

Proof: By computation. -/
theorem fun_same :
    cFun prog₁ in₀ [.call .put, .call .getV, .ret 0] ∧
    cFun prog₁ in₁ [.call .put, .call .getV, .ret 0] :=
  ⟨MuAsm.runN_sound (n := 10) (by decide), MuAsm.runN_sound (n := 10) (by decide)⟩

/-- Both inputs have the same `⟦·⟧_calls` trace.

Proof: By computation. -/
theorem calls_same :
    cCalls prog₁ in₀ [.call .put, .call .getV] ∧ cCalls prog₁ in₁ [.call .put, .call .getV] :=
  ⟨MuAsm.runN_sound (n := 10) (by decide), MuAsm.runN_sound (n := 10) (by decide)⟩

/-- The implementation takes one cycle for `put(0, 0)` and eight for `put(1, 0)`.

Proof: By computation. -/
theorem impl_differ :
    (runImpl prog₁ in₀).isSome = true ∧ (runImpl prog₁ in₁).isSome = true ∧
      runImpl prog₁ in₀ ≠ runImpl prog₁ in₁ := by
  decide

/-- A computed counterexample to `{|·|}_impl ⊢ c` on `prog₁`.

Arguments:
* `hc`, `hc'`: the common contract trace of `in₀` and `in₁`.

Proof: Satisfaction would make the hardware traces of `impl_differ` equal. -/
theorem not_satisfies_of {O : Type} {c : HSContract.TraceSem MProg MIn O} {t : List O}
    (hc : c prog₁ in₀ t) (hc' : c prog₁ in₁ t) : ¬ HSContract.Satisfies implT c := by
  intro hsat
  obtain ⟨h₁, h₂, h₃⟩ := impl_differ
  obtain ⟨T₁, e₁⟩ := Option.isSome_iff_exists.mp h₁
  obtain ⟨T₂, e₂⟩ := Option.isSome_iff_exists.mp h₂
  apply h₃
  rw [e₁, e₂, hsat prog₁ in₀ in₁ t T₁ T₂ hc hc' (MuAsm.runN_sound e₁) (MuAsm.runN_sound e₂)]

/-- `{|·|}_impl ⊬ ⟦·⟧_fun`: the timing leaks beyond the specification's interface.

Proof: `not_satisfies_of` with `fun_same`. -/
theorem impl_not_cFun : ¬ HSContract.Satisfies implT cFun :=
  not_satisfies_of fun_same.1 fun_same.2

/-- `{|·|}_impl ⊬ ⟦·⟧_calls`.

Proof: `not_satisfies_of` with `calls_same`. -/
theorem impl_not_cCalls : ¬ HSContract.Satisfies implT cCalls :=
  not_satisfies_of calls_same.1 calls_same.2

/-- `b` public, `a` secret: the inputs agree on the second operands. -/
def lowB (i i' : MIn) : Prop := i.map Prod.snd = i'.map Prod.snd

/-- With `a` secret, `put; getV` is not non-interferent on the implementation.

Proof: `in₀` and `in₁` agree on `b`, and their timing differs (`impl_differ`). -/
theorem impl_not_NI_aSecret : ¬ HSContract.NI lowB implT prog₁ := by
  intro hni
  obtain ⟨h₁, h₂, h₃⟩ := impl_differ
  obtain ⟨T₁, e₁⟩ := Option.isSome_iff_exists.mp h₁
  obtain ⟨T₂, e₂⟩ := Option.isSome_iff_exists.mp h₂
  apply h₃
  rw [e₁, e₂, hni in₀ in₁ T₁ T₂ rfl (MuAsm.runN_sound e₁) (MuAsm.runN_sound e₂)]

/-! ## The timing abstraction -/

/-- What the timing of the implementation depends on: `busy`, `step`, and whether `a = 0`. -/
structure TAbs where
  busy : Bool
  step : Nat
  zero : Bool
  deriving DecidableEq

/-- The timing abstraction of a state. -/
def tabs (s : IState) : TAbs := ⟨s.busy, s.step, decide (s.a = 0)⟩

/-- One clock cycle on the abstraction. -/
def tabsTick (t : TAbs) : Option TAbs :=
  if t.busy = true ∧ t.step < ReachingStar.MultiplierImpl.width then
    some ⟨t.busy, if t.zero = true then ReachingStar.MultiplierImpl.width else t.step + 1, t.zero⟩
  else none

/-- `mulStepFast`, when it fires, keeps `busy` and `a` and sets `step` to `width`.

Proof: Unfold the rule; its guard holds. -/
theorem tabs_fast {s : IState}
    (h : s.busy = true ∧ s.a = 0 ∧ s.step < ReachingStar.MultiplierImpl.width) :
    tabs (ReachingStar.MultiplierImpl.rule_mulStepFast s).2 =
      ⟨s.busy, ReachingStar.MultiplierImpl.width, decide (s.a = 0)⟩ := by
  first
    | (unfold ReachingStar.MultiplierImpl.rule_mulStepFast
       rw [if_pos h] <;> rfl)
    | simp [ReachingStar.MultiplierImpl.rule_mulStepFast, h, tabs]

/-- `mulStep`, when it fires, keeps `busy` and `a` and increments `step`.

Proof: Unfold the rule; its guard holds. -/
theorem tabs_mul {s : IState}
    (h : s.busy = true ∧ s.a ≠ 0 ∧ s.step < ReachingStar.MultiplierImpl.width) :
    tabs (ReachingStar.MultiplierImpl.rule_mulStep s).2 =
      ⟨s.busy, s.step + 1, decide (s.a = 0)⟩ := by
  first
    | (unfold ReachingStar.MultiplierImpl.rule_mulStep
       rw [if_pos h] <;> rfl)
    | simp [ReachingStar.MultiplierImpl.rule_mulStep, h, tabs]

/-- A clock cycle commutes with the abstraction.

Proof: By cases on the guards. -/
theorem tick_tabs (s : IState) : (iTick s).map tabs = tabsTick (tabs s) := by
  unfold iTick tabsTick
  by_cases hc : s.busy = true ∧ s.step < ReachingStar.MultiplierImpl.width
  · have hc' : (tabs s).busy = true ∧ (tabs s).step < ReachingStar.MultiplierImpl.width := hc
    rw [if_pos hc, if_pos hc']
    by_cases ha : s.a = 0
    · have hz : (tabs s).zero = true := decide_eq_true ha
      rw [if_pos ha, if_pos hz]
      exact congrArg some (tabs_fast ⟨hc.1, ha, hc.2⟩)
    · have hz : ¬ (tabs s).zero = true := fun h => ha (of_decide_eq_true h)
      rw [if_neg ha, if_neg hz]
      exact congrArg some (tabs_mul ⟨hc.1, ha, hc.2⟩)
  · have hc' : ¬ ((tabs s).busy = true ∧ (tabs s).step < ReachingStar.MultiplierImpl.width) := hc
    rw [if_neg hc, if_neg hc'] <;> rfl

/-- A clock cycle keeps `busy`.

Proof: `tick_tabs`: the abstract cycle keeps `busy`. -/
theorem tick_busy {s s' : IState} (h : iTick s = some s') : s'.busy = s.busy := by
  have e := tick_tabs s
  rw [h] at e
  unfold tabsTick at e
  by_cases hc : (tabs s).busy = true ∧ (tabs s).step < ReachingStar.MultiplierImpl.width
  · rw [if_pos hc] at e
    exact congrArg TAbs.busy (Option.some.inj e)
  · rw [if_neg hc] at e
    first | exact Option.noConfusion e | simp at e

/-- The guards only depend on the abstraction.

Proof: They read `busy` and `step`. -/
theorem ready_tabs {s₁ s₂ : IState} (h : tabs s₁ = tabs s₂) (k : Call) :
    iReady s₁ k = iReady s₂ k := by
  have hb : s₁.busy = s₂.busy := congrArg TAbs.busy h
  have hs : s₁.step = s₂.step := congrArg TAbs.step h
  cases k <;> simp only [iReady, hb, hs]

/-- A ready implementation call is ready in a specification state with the same `busy`.

Proof: The specification's guards only read `busy`. -/
theorem sReady_of {σ : SState} {s : IState} {k : Call} (hb : σ.busy = s.busy)
    (hk : iReady s k = true) : sReady σ k = true := by
  cases k with
  | put =>
    have h : s.busy = false := of_decide_eq_true hk
    exact decide_eq_true (hb.trans h)
  | getV =>
    have h : s.busy = true ∧ s.step = ReachingStar.MultiplierImpl.width := of_decide_eq_true hk
    exact decide_eq_true (hb.trans h.1)
  | getA =>
    have h : s.busy = true ∧ s.step = ReachingStar.MultiplierImpl.width := of_decide_eq_true hk
    exact decide_eq_true (hb.trans h.1)

/-! ## Steps, computed -/

section Steps

variable {p : MProg} {i : MIn} {s : IState} {σ : SState} {k : Call}

theorem iStep_put (hk : iReady s .put = true) :
    iStep ⟨.put :: p, i, s⟩ = some ([.call .put],
      ⟨p, i.tail, (ReachingStar.MultiplierImpl.meth_put s (i.headD (0, 0)).1
        (i.headD (0, 0)).2).avAction_⟩) := by
  simp [iStep, hk]

theorem iStep_getV (hk : iReady s .getV = true) :
    iStep ⟨.getV :: p, i, s⟩ = some ([.call .getV,
      .ret (ReachingStar.MultiplierImpl.meth_getV s).avValue_],
      ⟨p, i, (ReachingStar.MultiplierImpl.meth_getV s).avAction_⟩) := by
  simp [iStep, hk]

theorem iStep_getA (hk : iReady s .getA = true) :
    iStep ⟨.getA :: p, i, s⟩ = some ([.call .getA],
      ⟨p, i, (ReachingStar.MultiplierImpl.meth_getA s).avAction_⟩) := by
  simp [iStep, hk]

theorem iStep_tick {s' : IState} (hk : iReady s k = false) (ht : iTick s = some s') :
    iStep ⟨k :: p, i, s⟩ = some ([.tick], ⟨k :: p, i, s'⟩) := by
  simp [iStep, hk, ht]

theorem iStep_stuck (hk : iReady s k = false) (ht : iTick s = none) :
    iStep ⟨k :: p, i, s⟩ = some ([], ⟨k :: p, i, s⟩) := by
  simp [iStep, hk, ht]

theorem sStep_put (hk : sReady σ .put = true) :
    sStep ⟨.put :: p, i, σ⟩ = some ([.call .put, .zero (decide ((i.headD (0, 0)).1.toNat = 0))],
      ⟨p, i.tail, (ReachingStar.MultiplierSpec.meth_put σ (i.headD (0, 0)).1
        (i.headD (0, 0)).2).avAction_⟩) := by
  simp [sStep, hk]

theorem sStep_getV (hk : sReady σ .getV = true) :
    sStep ⟨.getV :: p, i, σ⟩ = some ([.call .getV,
      .ret (ReachingStar.MultiplierSpec.meth_getV σ).avValue_],
      ⟨p, i, (ReachingStar.MultiplierSpec.meth_getV σ).avAction_⟩) := by
  simp [sStep, hk]

theorem sStep_getA (hk : sReady σ .getA = true) :
    sStep ⟨.getA :: p, i, σ⟩ = some ([.call .getA],
      ⟨p, i, (ReachingStar.MultiplierSpec.meth_getA σ).avAction_⟩) := by
  simp [sStep, hk]

theorem sStep_wait (hk : sReady σ k = false) : sStep ⟨k :: p, i, σ⟩ = some ([], ⟨k :: p, i, σ⟩) := by
  simp [sStep, hk]

/-- A running implementation configuration always steps.

Proof: By cases on the guard and on the rules. -/
theorem iStep_ne_none (k : Call) (p : MProg) (i : MIn) (s : IState) :
    iStep ⟨k :: p, i, s⟩ ≠ none := by
  intro h
  cases hk : iReady s k with
  | true =>
    cases k with
    | put => rw [iStep_put hk] at h; cases h
    | getV => rw [iStep_getV hk] at h; cases h
    | getA => rw [iStep_getA hk] at h; cases h
  | false =>
    cases ht : iTick s with
    | none => rw [iStep_stuck hk ht] at h; cases h
    | some s' => rw [iStep_tick hk ht] at h; cases h

end Steps

/-! ## Step 4 recast: `{|·|}_impl ⊢ ⟦·⟧_zero` -/

/-- Indistinguishability (`≈`) for the timing adversary: same calls left, same timing abstraction,
and specification configurations with the same `busy` flags and the same `⟦·⟧_zero` future. -/
def TRel : Cfg IState → Cfg IState → Prop
  | ⟨p₁, i₁, s₁⟩, ⟨p₂, i₂, s₂⟩ =>
    p₁ = p₂ ∧ tabs s₁ = tabs s₂ ∧
      ∃ (σ₁ σ₂ : SState) (t : List Ev),
        MuAsm.Run (obs zeroView sStep) ⟨p₁, i₁, σ₁⟩ t ∧
        MuAsm.Run (obs zeroView sStep) ⟨p₂, i₂, σ₂⟩ t ∧
        σ₁.busy = s₁.busy ∧ σ₂.busy = s₂.busy

/-- The indistinguishability lemma: related configurations are final together, or show the same
events and stay related.

Proof. A call completes on both sides or on neither (`ready_tabs`). If it completes, the
specification completes it too (`sReady_of`); for a `put`, the common `⟦·⟧_zero` trace shows the
same zero flag on both sides, so the new abstractions agree. Otherwise both fire a rule or both are
stuck (`tick_tabs`), and the specification waits. -/
theorem trel_step (c₁ c₂ : Cfg IState) (hr : TRel c₁ c₂) :
    (obs tView iStep c₁ = none ∧ obs tView iStep c₂ = none) ∨
      ∃ ls c₁' c₂', obs tView iStep c₁ = some (ls, c₁') ∧ obs tView iStep c₂ = some (ls, c₂') ∧
        TRel c₁' c₂' := by
  obtain ⟨p₁, i₁, s₁⟩ := c₁
  obtain ⟨p₂, i₂, s₂⟩ := c₂
  obtain ⟨hp, ht, σ₁, σ₂, t, r₁, r₂, hb₁, hb₂⟩ := hr
  subst hp
  cases p₁ with
  | nil => exact .inl ⟨rfl, rfl⟩
  | cons k p =>
    have hrdy := ready_tabs ht k
    cases hk : iReady s₁ k with
    | false =>
      have hk₂ : iReady s₂ k = false := hrdy.symm.trans hk
      have hmap : (iTick s₁).map tabs = (iTick s₂).map tabs := by
        rw [tick_tabs, tick_tabs, ht]
      cases h₁ : iTick s₁ with
      | none =>
        cases h₂ : iTick s₂ with
        | none =>
          exact .inr ⟨[], _, _, obs_some (iStep_stuck hk h₁), obs_some (iStep_stuck hk₂ h₂),
            rfl, ht, σ₁, σ₂, t, r₁, r₂, hb₁, hb₂⟩
        | some s₂' =>
          rw [h₁, h₂] at hmap
          first | exact Option.noConfusion hmap | simp at hmap
      | some s₁' =>
        cases h₂ : iTick s₂ with
        | none =>
          rw [h₁, h₂] at hmap
          first | exact Option.noConfusion hmap | simp at hmap
        | some s₂' =>
          rw [h₁, h₂] at hmap
          have hts : tabs s₁' = tabs s₂' := Option.some.inj hmap
          exact .inr ⟨[.tick], _, _, obs_some (iStep_tick hk h₁), obs_some (iStep_tick hk₂ h₂),
            rfl, hts, σ₁, σ₂, t, r₁, r₂, hb₁.trans (tick_busy h₁).symm,
            hb₂.trans (tick_busy h₂).symm⟩
    | true =>
      have hk₂ : iReady s₂ k = true := hrdy.symm.trans hk
      have hs₁ := sReady_of hb₁ hk
      have hs₂ := sReady_of hb₂ hk₂
      cases k with
      | put =>
        obtain ⟨t₁, et₁, r₁'⟩ := MuAsm.run_cons (step := obs zeroView sStep)
          (obs_some (f := zeroView) (sStep_put hs₁)) r₁
        obtain ⟨t₂, et₂, r₂'⟩ := MuAsm.run_cons (step := obs zeroView sStep)
          (obs_some (f := zeroView) (sStep_put hs₂)) r₂
        obtain ⟨hz, htt⟩ := MuAsm.append_split (et₁.symm.trans et₂) rfl
        subst htt
        have hz₁ : Ev.zero (decide ((i₁.headD (0, 0)).1.toNat = 0)) =
            Ev.zero (decide ((i₂.headD (0, 0)).1.toNat = 0)) := by
          first
            | exact (List.cons.inj (List.cons.inj hz).2).1
            | exact congrArg (fun l => l.getD 1 Ev.tick) hz
        have hzz := Ev.zero.inj hz₁
        refine .inr ⟨[.call .put], _, _, obs_some (iStep_put hk), obs_some (iStep_put hk₂), rfl,
          ?_, _, _, _, r₁', r₂', rfl, rfl⟩
        show (⟨true, 0, decide ((i₁.headD (0, 0)).1.toNat = 0)⟩ : TAbs) =
          ⟨true, 0, decide ((i₂.headD (0, 0)).1.toNat = 0)⟩
        rw [hzz]
      | getV =>
        obtain ⟨t₁, et₁, r₁'⟩ := MuAsm.run_cons (step := obs zeroView sStep)
          (obs_some (f := zeroView) (sStep_getV hs₁)) r₁
        obtain ⟨t₂, et₂, r₂'⟩ := MuAsm.run_cons (step := obs zeroView sStep)
          (obs_some (f := zeroView) (sStep_getV hs₂)) r₂
        obtain ⟨_, htt⟩ := MuAsm.append_split (et₁.symm.trans et₂) rfl
        subst htt
        exact .inr ⟨[.call .getV], _, _, obs_some (iStep_getV hk), obs_some (iStep_getV hk₂),
          rfl, ht, _, _, _, r₁', r₂', hb₁, hb₂⟩
      | getA =>
        obtain ⟨t₁, et₁, r₁'⟩ := MuAsm.run_cons (step := obs zeroView sStep)
          (obs_some (f := zeroView) (sStep_getA hs₁)) r₁
        obtain ⟨t₂, et₂, r₂'⟩ := MuAsm.run_cons (step := obs zeroView sStep)
          (obs_some (f := zeroView) (sStep_getA hs₂)) r₂
        obtain ⟨_, htt⟩ := MuAsm.append_split (et₁.symm.trans et₂) rfl
        subst htt
        have hs : s₁.step = s₂.step := congrArg TAbs.step ht
        have ha : decide (s₁.a = 0) = decide (s₂.a = 0) := congrArg TAbs.zero ht
        refine .inr ⟨[.call .getA], _, _, obs_some (iStep_getA hk), obs_some (iStep_getA hk₂),
          rfl, ?_, _, _, _, r₁', r₂', rfl, rfl⟩
        show (⟨false, s₁.step, decide (s₁.a = 0)⟩ : TAbs) = ⟨false, s₂.step, decide (s₂.a = 0)⟩
        rw [hs, ha]

/-- **Step 4 recast.** `{|·|}_impl ⊢ ⟦·⟧_zero`: inputs that agree on the calls and on whether each
first operand is `0` have the same timing.

Proof: The idle states are related (`TRel`); `run_lockstep` with `trel_step`. -/
theorem impl_cZero : HSContract.Satisfies implT cZero := by
  intro p i i' t h h' hc hc' hh hh'
  have hr : TRel ⟨p, i, ReachingStar.MultiplierImpl.idle_state⟩
      ⟨p, i', ReachingStar.MultiplierImpl.idle_state⟩ :=
    ⟨rfl, rfl, _, _, t, hc, hc', rfl, rfl⟩
  exact MuAsm.run_lockstep (step := obs tView iStep) TRel trel_step hr hh hh'

/-! ## Programming against `⟦·⟧_zero` -/

/-- `a` public, `b` secret: the inputs agree on the first operands. -/
def lowA (i i' : MIn) : Prop := i.map Prod.fst = i'.map Prod.fst

/-- Inputs that agree on the first operands agree on the next one.

Proof: By cases on the inputs. -/
theorem lowA_head {i i' : MIn} (h : lowA i i') : (i.headD (0, 0)).1 = (i'.headD (0, 0)).1 := by
  cases i with
  | nil =>
    cases i' with
    | nil => rfl
    | cons _ _ => first | exact List.noConfusion h | exact absurd h (by simp [lowA])
  | cons x xs =>
    cases i' with
    | nil => first | exact List.noConfusion h | exact absurd h (by simp [lowA])
    | cons y ys => exact (List.cons.inj h).1

/-- … and on the rest.

Proof: By cases on the inputs. -/
theorem lowA_tail {i i' : MIn} (h : lowA i i') : lowA i.tail i'.tail := by
  cases i with
  | nil =>
    cases i' with
    | nil => exact rfl
    | cons _ _ => first | exact List.noConfusion h | exact absurd h (by simp [lowA])
  | cons x xs =>
    cases i' with
    | nil => first | exact List.noConfusion h | exact absurd h (by simp [lowA])
    | cons y ys => exact (List.cons.inj h).2

/-- Specification configurations with the same calls left, the same `busy`, and inputs that agree
on the first operands. -/
def SRel : Cfg SState → Cfg SState → Prop
  | ⟨p₁, i₁, σ₁⟩, ⟨p₂, i₂, σ₂⟩ => p₁ = p₂ ∧ σ₁.busy = σ₂.busy ∧ lowA i₁ i₂

/-- Related specification configurations show the same `⟦·⟧_zero` events and stay related.

Proof: The guards read `busy`; a `put` shows the zero flag of the first operand, which agrees
(`lowA_head`); `getV`'s value is not observed. -/
theorem srel_step (d₁ d₂ : Cfg SState) (hr : SRel d₁ d₂) :
    (obs zeroView sStep d₁ = none ∧ obs zeroView sStep d₂ = none) ∨
      ∃ ls d₁' d₂', obs zeroView sStep d₁ = some (ls, d₁') ∧
        obs zeroView sStep d₂ = some (ls, d₂') ∧ SRel d₁' d₂' := by
  obtain ⟨p₁, i₁, σ₁⟩ := d₁
  obtain ⟨p₂, i₂, σ₂⟩ := d₂
  obtain ⟨hp, hb, hl⟩ := hr
  subst hp
  cases p₁ with
  | nil => exact .inl ⟨rfl, rfl⟩
  | cons k p =>
    have hrdy : sReady σ₁ k = sReady σ₂ k := by
      cases k <;> simp only [sReady, hb]
    cases hk : sReady σ₁ k with
    | false =>
      have hk₂ : sReady σ₂ k = false := hrdy.symm.trans hk
      exact .inr ⟨[], _, _, obs_some (sStep_wait hk), obs_some (sStep_wait hk₂), rfl, hb, hl⟩
    | true =>
      have hk₂ : sReady σ₂ k = true := hrdy.symm.trans hk
      cases k with
      | put =>
        have e₂ := obs_some (f := zeroView) (sStep_put (p := p) (i := i₂) hk₂)
        rw [← lowA_head hl] at e₂
        exact .inr ⟨_, _, _, obs_some (sStep_put hk), e₂, rfl, rfl, lowA_tail hl⟩
      | getV =>
        exact .inr ⟨[.call .getV], _, _, obs_some (sStep_getV hk), obs_some (sStep_getV hk₂),
          rfl, hb, hl⟩
      | getA =>
        exact .inr ⟨[.call .getA], _, _, obs_some (sStep_getA hk), obs_some (sStep_getA hk₂),
          rfl, rfl, hl⟩

/-- With `a` public, every program is NI w.r.t. `⟦·⟧_zero`.

Proof: `run_lockstep` with `srel_step`. -/
theorem cZero_NI (p : MProg) : HSContract.NI lowA cZero p := by
  intro i i' t t' hl hc hc'
  have hr : SRel ⟨p, i, ReachingStar.MultiplierSpec.init_state⟩
      ⟨p, i', ReachingStar.MultiplierSpec.init_state⟩ := ⟨rfl, rfl, hl⟩
  exact MuAsm.run_lockstep (step := obs zeroView sStep) SRel srel_step hr hc hc'

/-- Whenever the implementation's run ends, so does the specification's, from any state with the
same `busy`.

Proof: By induction on the implementation's run. A completed call is completed by the
specification; a cycle or a stuck step leaves the specification where it is. -/
theorem total_aux {c : Cfg IState} {T : List Ev} (r : MuAsm.Run (obs tView iStep) c T) :
    ∀ σ : SState, σ.busy = c.st.busy →
      ∃ t, MuAsm.Run (obs zeroView sStep) ⟨c.prog, c.ins, σ⟩ t := by
  induction r with
  | @halt c hn =>
    intro σ _
    obtain ⟨p, i, s⟩ := c
    cases p with
    | nil => exact ⟨[], MuAsm.Run.halt rfl⟩
    | cons k p =>
      exfalso
      cases e : iStep ⟨k :: p, i, s⟩ with
      | none => exact iStep_ne_none k p i s e
      | some r =>
        obtain ⟨ls, c'⟩ := r
        rw [obs_some e] at hn
        cases hn
  | @next c c' ls T' hs _ ih =>
    intro σ hσ
    obtain ⟨p, i, s⟩ := c
    cases p with
    | nil => first | cases hs | exact absurd hs (by simp [obs, iStep])
    | cons k p =>
      cases hk : iReady s k with
      | false =>
        cases ht : iTick s with
        | none =>
          rw [obs_some (iStep_stuck hk ht)] at hs
          cases hs
          exact ih σ hσ
        | some s' =>
          rw [obs_some (iStep_tick hk ht)] at hs
          cases hs
          exact ih σ (hσ.trans (tick_busy ht).symm)
      | true =>
        have hsr := sReady_of hσ hk
        cases k with
        | put =>
          rw [obs_some (iStep_put hk)] at hs
          cases hs
          obtain ⟨t, rt⟩ := ih (ReachingStar.MultiplierSpec.meth_put σ (i.headD (0, 0)).1
            (i.headD (0, 0)).2).avAction_ rfl
          exact ⟨_, MuAsm.Run.next (obs_some (sStep_put hsr)) rt⟩
        | getV =>
          rw [obs_some (iStep_getV hk)] at hs
          cases hs
          obtain ⟨t, rt⟩ := ih (ReachingStar.MultiplierSpec.meth_getV σ).avAction_ hσ
          exact ⟨_, MuAsm.Run.next (obs_some (sStep_getV hsr)) rt⟩
        | getA =>
          rw [obs_some (iStep_getA hk)] at hs
          cases hs
          obtain ⟨t, rt⟩ := ih (ReachingStar.MultiplierSpec.meth_getA σ).avAction_ rfl
          exact ⟨_, MuAsm.Run.next (obs_some (sStep_getA hsr)) rt⟩

/-- `⟦·⟧_zero` terminates whenever the implementation does.

Proof: `total_aux` from the initial states, which are both idle. -/
theorem impl_total (p : MProg) (i : MIn) (h : List Ev) (hh : implT p i h) : ∃ t, cZero p i t :=
  total_aux hh ReachingStar.MultiplierSpec.init_state rfl

/-- With `a` public, every program has NI timing on the implementation.

Proof: Proposition 2 (`HSContract.ni_hw`) with `cZero_NI`, `impl_cZero` and `impl_total`. -/
theorem impl_NI_aPublic (p : MProg) : HSContract.NI lowA implT p :=
  HSContract.ni_hw (cZero_NI p) impl_cZero (impl_total p)

/-! ## FNI as contract satisfaction -/

/-- The contract that exposes exactly the low part `lo i` of the input. -/
def lowC {X : Type} (lo : MIn → X) : HSContract.TraceSem MProg MIn X := fun _ i t => t = [lo i]

/-- NI for every program, with the policy "`lo` is public", is satisfaction of `lowC lo`.

Arguments:
* `lo`: the low part of inputs.
* `hw`: a hardware semantics.

Proof: Two inputs have the same `lowC lo` trace exactly when they agree on `lo`. -/
theorem satisfies_lowC_iff {X H : Type} (lo : MIn → X) (hw : HSContract.TraceSem MProg MIn H) :
    HSContract.Satisfies hw (lowC lo) ↔ ∀ p, HSContract.NI (fun i i' => lo i = lo i') hw p := by
  constructor
  · intro hsat p i i' h h' hl hh hh'
    have hl' : lo i = lo i' := hl
    exact hsat p i i' [lo i] h h' rfl (show [lo i] = [lo i'] by rw [hl']) hh hh'
  · intro hni p i i' t h h' hc hc' hh hh'
    have e₁ : t = [lo i] := hc
    have e₂ : t = [lo i'] := hc'
    exact hni p i i' h h' (List.cons.inj (e₁.symm.trans e₂)).1 hh hh'

/-- The implementation satisfies the contract that exposes the first operands: with `b` secret its
timing is FNI.

Proof: `satisfies_lowC_iff` and `impl_NI_aPublic`. -/
theorem impl_lowC_a : HSContract.Satisfies implT (lowC fun i => i.map Prod.fst) :=
  (satisfies_lowC_iff _ implT).mpr impl_NI_aPublic

/-- The implementation does not satisfy the contract that exposes the second operands: with `a`
secret its timing is not FNI.

Proof: `satisfies_lowC_iff` and `impl_not_NI_aSecret`. -/
theorem impl_not_lowC_b : ¬ HSContract.Satisfies implT (lowC fun i => i.map Prod.snd) :=
  fun h => impl_not_NI_aSecret ((satisfies_lowC_iff _ implT).mp h prog₁)

end ReachingStar.Bluespec.Multiplier.Contracts

end File_MultContract

/-! ## From n-level input policies -/

section File_MultContractN

/-
n-level input policies for the multiplier contracts.

The operands of each `put` have levels `la` and `lb`; an observer `obs` sees the operands whose
level is `≤ obs` (`lowInN`). `lowB` and `lowA` of the MultContract part are the observers that see
only `b`, or only `a`.
-/

namespace ReachingStar.Bluespec.Multiplier.Contracts

section NLevel

variable {L : Type} [Preorder L] [DecidableLE L]

/-- What `obs` sees of a pair of operands with levels `la` and `lb`.

Arguments:
* `la`, `lb`: the levels of the operands.
* `obs`: the observer.
* `x`: the operands. -/
def seenIn (la lb obs : L) (x : MWord × MWord) : Option MWord × Option MWord :=
  (if la ≤ obs then some x.1 else none, if lb ≤ obs then some x.2 else none)

/-- `i ≃_{la,lb,obs} i'`: the observer `obs` sees the same operands in both inputs.

Arguments:
* `la`, `lb`: the levels of the operands.
* `obs`: the observer.
* `i`, `i'`: the inputs. -/
def lowInN (la lb obs : L) (i i' : MIn) : Prop :=
  i.map (seenIn la lb obs) = i'.map (seenIn la lb obs)

/-- For an observer that sees `b` but not `a`, `lowInN` is `lowB`.

Proof: What the observer sees is an injective image of the second operands. -/
theorem lowInN_iff_lowB {la lb obs : L} (ha : ¬ la ≤ obs) (hb : lb ≤ obs) (i i' : MIn) :
    lowInN la lb obs i i' ↔ lowB i i' := by
  have hs : seenIn la lb obs = (fun y => ((none : Option MWord), some y)) ∘ Prod.snd := by
    funext x
    simp [seenIn, ha, hb]
  have hinj : Function.Injective (fun y : MWord => ((none : Option MWord), some y)) := by
    intro y y' h
    simpa using h
  unfold lowInN lowB
  rw [hs, ← List.map_map, ← List.map_map]
  exact (List.map_injective_iff.mpr hinj).eq_iff

/-- For an observer that sees `a` but not `b`, `lowInN` is `lowA`.

Proof: What the observer sees is an injective image of the first operands. -/
theorem lowInN_iff_lowA {la lb obs : L} (ha : la ≤ obs) (hb : ¬ lb ≤ obs) (i i' : MIn) :
    lowInN la lb obs i i' ↔ lowA i i' := by
  have hs : seenIn la lb obs = (fun y => (some y, (none : Option MWord))) ∘ Prod.fst := by
    funext x
    simp [seenIn, ha, hb]
  have hinj : Function.Injective (fun y : MWord => (some y, (none : Option MWord))) := by
    intro y y' h
    simpa using h
  unfold lowInN lowA
  rw [hs, ← List.map_map, ← List.map_map]
  exact (List.map_injective_iff.mpr hinj).eq_iff

end NLevel

end ReachingStar.Bluespec.Multiplier.Contracts

end File_MultContractN
