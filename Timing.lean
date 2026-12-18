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
import MuAsm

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
