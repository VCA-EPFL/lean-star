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
import OoO
import Programming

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
