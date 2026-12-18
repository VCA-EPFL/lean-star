import Mathlib.Order.Lattice
import Mathlib.Order.Fin.Basic
import Mathlib.Data.Fintype.Card

/-!
# File 1: the n-level security lattice

The security levels are any type `L` with Mathlib's lattice classes. Nothing is redefined: each
operation of the lattice is Mathlib's, read as follows.

| Mathlib                | security reading                                                     |
|------------------------|----------------------------------------------------------------------|
| `ℓ ≤ ℓ'` (`Lattice`)   | information of level `ℓ` may flow to level `ℓ'`                      |
| `ℓ ⊔ ℓ'` (join)        | the level of data computed from data of levels `ℓ` and `ℓ'`          |
| `ℓ ⊓ ℓ'` (meet)        | the most a reader cleared for both `ℓ` and `ℓ'` may see              |
| `⊥` (`OrderBot`)       | the least level: public data, seen by every observer                 |
| `⊤` (`OrderTop`)       | the greatest level: seen only by the observer at `⊤`, who sees all   |
| `DecidableLE L`        | an observer can decide whether it sees a level                       |

So an n-level security lattice is `[Lattice L] [BoundedOrder L] [DecidableLE L]` with `n` elements
(`HasLevels L n`): a chain of `n` levels is `Fin n` (`fin_hasLevels`), and compartments are a
powerset. Results that only need `⊥` ask for `OrderBot L`
rather than `BoundedOrder L`, so that they hold for every bounded lattice.

An observer is a level `o`; it sees the levels below it:

* `sees o ℓ`: the Boolean `ℓ ≤ o`, used to mask values (file 3);
* order: an observer higher up sees more (`sees_mono`), and sees every lower level (`sees_anti`);
* join: `o` sees `ℓ ⊔ ℓ'` iff it sees both (`sees_sup_iff`); `joinAll` joins a list of levels;
* meet: `o ⊓ o'` sees `ℓ` iff both observers do (`sees_inf_iff`);
* `⊥` is seen by every observer (`sees_bot`), `⊤` only by the observer at `⊤` (`sees_top_iff`),
  and the observer at `⊤` sees every level (`top_sees`).

There is no separate two-level theory: every file works with an n-level lattice.
-/

namespace ReachingStar.Security

/-! ## Number of levels -/

/-- `L` has `n` levels.

Arguments:
* `L`: the security levels, a finite type.
* `n`: the number of levels. -/
def HasLevels (L : Type) [Fintype L] (n : Nat) : Prop :=
  Fintype.card L = n

/-- The chain `0 < 1 < … < n - 1` has `n` levels.

Arguments:
* `n`: the number of levels.

Proof: `Fintype.card_fin`. -/
theorem fin_hasLevels (n : Nat) : HasLevels (Fin n) n :=
  Fintype.card_fin n

/-! ## Order: what an observer sees -/

section Order

variable {L : Type} [LE L] [DecidableLE L]

/-- Whether the observer at level `o` sees a value of level `ℓ`: `ℓ ≤ o`, as a Boolean.

Arguments:
* `o`: the level of the observer.
* `ℓ`: the level of the value. -/
def sees (o ℓ : L) : Bool :=
  decide (ℓ ≤ o)

/-- `o` sees `ℓ` exactly when `ℓ ≤ o`.

Proof: `decide` reflects the order. -/
theorem sees_eq_true {o ℓ : L} : sees o ℓ = true ↔ ℓ ≤ o :=
  ⟨of_decide_eq_true, decide_eq_true⟩

/-- `o` does not see `ℓ` exactly when `ℓ ≰ o`.

Proof: `decide` reflects the order. -/
theorem sees_eq_false {o ℓ : L} : sees o ℓ = false ↔ ¬ ℓ ≤ o :=
  ⟨of_decide_eq_false, decide_eq_false⟩

/-- A level below the observer is seen.

Arguments:
* `h`: `ℓ ≤ o`.

Proof: `decide_eq_true`. -/
theorem sees_of_le {o ℓ : L} (h : ℓ ≤ o) : sees o ℓ = true :=
  decide_eq_true h

end Order

section Monotone

variable {L : Type} [Lattice L] [DecidableLE L]

/-- A higher observer sees more.

Arguments:
* `ho`: `o ≤ o'`.
* `h`: `o` sees `ℓ`.

Proof: Transitivity of `≤`. -/
theorem sees_mono {o o' ℓ : L} (ho : o ≤ o') (h : sees o ℓ = true) : sees o' ℓ = true :=
  decide_eq_true (le_trans (of_decide_eq_true h) ho)

/-- An observer that sees a level sees every lower level.

Arguments:
* `hℓ`: `ℓ' ≤ ℓ`.
* `h`: `o` sees `ℓ`.

Proof: Transitivity of `≤`. -/
theorem sees_anti {o ℓ ℓ' : L} (hℓ : ℓ' ≤ ℓ) (h : sees o ℓ = true) : sees o ℓ' = true :=
  decide_eq_true (le_trans hℓ (of_decide_eq_true h))

end Monotone

/-! ## Join and meet -/

section JoinMeet

variable {L : Type} [Lattice L] [DecidableLE L]

/-- Join: `o` sees data computed from levels `ℓ` and `ℓ'` iff it sees both.

Proof: `sup_le_iff`. -/
theorem sees_sup_iff {o ℓ ℓ' : L} :
    sees o (ℓ ⊔ ℓ') = true ↔ sees o ℓ = true ∧ sees o ℓ' = true := by
  rw [sees_eq_true, sees_eq_true, sees_eq_true]
  exact sup_le_iff

/-- Meet: the observer `o ⊓ o'` sees `ℓ` iff both `o` and `o'` see it.

Proof: `le_inf_iff`. -/
theorem sees_inf_iff {o o' ℓ : L} :
    sees (o ⊓ o') ℓ = true ↔ sees o ℓ = true ∧ sees o' ℓ = true := by
  rw [sees_eq_true, sees_eq_true, sees_eq_true]
  exact le_inf_iff

/-- Join of observers: `o ⊔ o'` sees what `o` sees.

Proof: `sees_mono` with `le_sup_left`. -/
theorem sees_sup_left {o o' ℓ : L} (h : sees o ℓ = true) : sees (o ⊔ o') ℓ = true :=
  sees_mono le_sup_left h

end JoinMeet

/-! ## Least and greatest levels -/

section Bounds

variable {L : Type} [Lattice L] [DecidableLE L]

/-- The least level `⊥` is seen by every observer.

Arguments:
* `o`: the observer.

Proof: `bot_le`. -/
theorem sees_bot [OrderBot L] (o : L) : sees o ⊥ = true :=
  decide_eq_true bot_le

/-- The observer at the greatest level sees every level.

Arguments:
* `ℓ`: the level.

Proof: `le_top`. -/
theorem top_sees [OrderTop L] (ℓ : L) : sees ⊤ ℓ = true :=
  decide_eq_true le_top

/-- The greatest level is seen only by the observer at `⊤`.

Proof: `top_le_iff`. -/
theorem sees_top_iff [OrderTop L] {o : L} : sees o ⊤ = true ↔ o = ⊤ := by
  rw [sees_eq_true]
  exact top_le_iff

/-- The join of a list of levels: the level of data computed from all of them, `⊥` for none.

Arguments:
* `ls`: the levels. -/
def joinAll [OrderBot L] (ls : List L) : L :=
  ls.foldr (· ⊔ ·) ⊥

/-- `o` may receive the join of a list of levels iff it may receive each of them.

Proof: By induction on the list, with `sup_le_iff`. -/
theorem joinAll_le_iff [OrderBot L] {ls : List L} {o : L} :
    joinAll ls ≤ o ↔ ∀ ℓ ∈ ls, ℓ ≤ o := by
  induction ls with
  | nil => exact ⟨fun _ _ h => (by cases h), fun _ => bot_le⟩
  | cons a ls ih =>
    show a ⊔ joinAll ls ≤ o ↔ ∀ ℓ ∈ a :: ls, ℓ ≤ o
    rw [sup_le_iff, ih, List.forall_mem_cons]

/-- A join is `⊥` only if its left side is.

Arguments:
* `h`: `x ⊔ y = ⊥`.

Proof: `x ≤ x ⊔ y = ⊥`. -/
theorem low_of_sup_left [OrderBot L] {x y : L} (h : x ⊔ y = ⊥) : x = ⊥ :=
  le_bot_iff.mp (le_of_le_of_eq le_sup_left h)

/-- A join is `⊥` only if its right side is.

Arguments:
* `h`: `x ⊔ y = ⊥`.

Proof: `y ≤ x ⊔ y = ⊥`. -/
theorem low_of_sup_right [OrderBot L] {x y : L} (h : x ⊔ y = ⊥) : y = ⊥ :=
  le_bot_iff.mp (le_of_le_of_eq le_sup_right h)

/-- The join of two `⊥` levels is `⊥`.

Arguments:
* `hx`, `hy`: both sides are `⊥`.

Proof: Rewrite, then `x ⊔ x = x`. -/
theorem sup_low [OrderBot L] {x y : L} (hx : x = ⊥) (hy : y = ⊥) : x ⊔ y = ⊥ := by
  rw [hx, hy, sup_idem]

end Bounds

end ReachingStar.Security
