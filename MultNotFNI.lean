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
import MultPolicy

open BluespecPrelude
open BluespecVerification
open ReachingStar.Security
open ReachingStar.MultiplierImpl

namespace ReachingStar.Bluespec.Multiplier.Taint

open private mulInv mulInv_initial mulInv_done mulInv_reaches_done mulInv_rule_preserved
  rule_needs_busy from Multiplier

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
