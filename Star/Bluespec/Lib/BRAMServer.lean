-- BRAMServer.lean - model of the Bluespec library BRAM servers
-- (BRAM.bsv: mkBRAM1Server, mkBRAM2Server), the common ground of the
-- hand-written models of the user wrappers built on them (mkSimpleBRAM.lean,
-- mkSimpleBRAM2.lean).
--
-- What a server port does, as BRAM.bsv implements it (mkBRAMAdapter):
--   * `request.put` takes a `BRAMRequest { write, responseOnWrite, address,
--     datain }`.  A read owes a response, the word stored at `address`.  A
--     write stores `datain` and owes a response ONLY IF THAT REQUEST sets
--     `responseOnWrite`; the response is then the word just written.  So
--     whether writes are answered is chosen per request, not per memory.
--   * `response.get` hands out the owed responses in request order.
--   * A port can owe up to `outFIFODepth` responses at once (3 in the default
--     configuration); `request.put` is ready while it owes fewer.
--
-- What this model does NOT capture:
--   * Timing.  In hardware a response becomes available one or two clocks
--     after its request (`latency`); here it is available at once.  The order
--     of responses and the readiness of `put` are unaffected.
--   * Two ports touching the SAME address in ONE clock, one of them writing.
--     The hardware's reader then gets the OLD word, whichever port it is; the
--     library nevertheless declares the ports conflict-free.  Here requests
--     are applied one after the other, so a read applied after the write sees
--     the new word.  A design must not rely on that case.
--   * The words of an unloaded memory are unspecified in hardware.  The reset
--     predicate of the wrapper models leaves the memory unconstrained.
--   * `allowWriteResponseBypass`, `loadFormat`, and the clear methods.
--
-- Checked against the library in simulation by LeanTests (SemBram).

import Star.Bluespec.Lib.BluespecPrelude
open BluespecPrelude

namespace BRAMServer

/-- `outFIFODepth` of the default `BRAM_Configure`: how many responses a port
can owe at once. -/
def defaultDepth : Nat := 3

/-- One `request.put` (`BRAMRequest` in BRAM.bsv). -/
structure Request (α : Type) where
  write : Bool
  responseOnWrite : Bool
  address : Nat
  datain : α

/-- The memory after writing `d` at address `a`.  A memory is a total function
from addresses, so there is no size to get wrong: every address a request can
name is a word of its own. -/
def write {α : Type} (m : Nat → α) (a : Nat) (d : α) : Nat → α :=
  fun i => if i = a then d else m i

@[simp] theorem write_same {α : Type} (m : Nat → α) (a : Nat) (d : α) :
    write m a d a = d := by simp [write]

@[simp] theorem write_other {α : Type} (m : Nat → α) (a i : Nat) (d : α) (h : i ≠ a) :
    write m a d i = m i := by simp [write, h]

/-- The memory after a request. -/
def memAfter {α : Type} (m : Nat → α) (r : Request α) : Nat → α :=
  if r.write then write m r.address r.datain else m

/-- The response a request owes, if any. -/
def response {α : Type} (m : Nat → α) (r : Request α) : Option α :=
  if r.write then (if r.responseOnWrite then some r.datain else none)
  else some (m r.address)

/-- A port's owed responses (oldest first) after a request. -/
def respAfter {α : Type} (m : Nat → α) (q : List α) (r : Request α) : List α :=
  match response m r with
  | some d => q ++ [d]
  | none   => q

/-- A request adds at most one owed response. -/
theorem length_respAfter_le {α : Type} (m : Nat → α) (q : List α) (r : Request α) :
    (respAfter m q r).length ≤ q.length + 1 := by
  unfold respAfter; split <;> simp

/-- A read adds exactly its word. -/
theorem respAfter_read {α : Type} (m : Nat → α) (q : List α) (r : Request α)
    (h : r.write = false) : respAfter m q r = q ++ [m r.address] := by
  simp [respAfter, response, h]

/-- An answered write adds exactly the word written. -/
theorem respAfter_write {α : Type} (m : Nat → α) (q : List α) (r : Request α)
    (h : r.write = true) (hr : r.responseOnWrite = true) :
    respAfter m q r = q ++ [r.datain] := by
  simp [respAfter, response, h, hr]

/-- An unanswered write adds nothing. -/
theorem respAfter_write_silent {α : Type} (m : Nat → α) (q : List α) (r : Request α)
    (h : r.write = true) (hr : r.responseOnWrite = false) :
    respAfter m q r = q := by
  simp [respAfter, response, h, hr]

end BRAMServer
