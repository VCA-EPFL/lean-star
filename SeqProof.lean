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
import OoO
import Runs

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
