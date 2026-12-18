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
import MuAsm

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

/-- A step seen through an observer.

Proof: By definition. -/
theorem observe_of_some {S : Type} {o : Observer} {step : LStep S Leak} {s s₁ : S}
    {ls : List Leak} (h : step s = some (ls, s₁)) :
    observe o step s = some (ls.map o.view, s₁) := by
  first
    | exact congrArg (Option.map (fun r => (r.1.map o.view, r.2))) h
    | simp [observe, h]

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
