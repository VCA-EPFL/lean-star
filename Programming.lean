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
import MuAsm
import ContractFramework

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
