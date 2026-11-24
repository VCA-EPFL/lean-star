-- mkSimpleBRAM2.lean - hand-written model of the dual-port BRAM wrapper
-- `mkSimpleBRAM2` of Memory.bsv (ProcessorExploration/bsv, LeanTests/src/bsv).
--
-- `mkSimpleBRAM2` is a USER module, a thin wrapper around the library's
-- `mkBRAM2Server(defaultValue)`; the Lean backend cannot translate the library
-- server, so it takes this file as the wrapper's model.  The model is the
-- library server (BRAMServer.lean) with the requests exactly as the wrapper
-- builds them:
--
--     method Action putA(Bool write, addr address, data datain);
--        bram.portA.request.put(BRAMRequest{
--           write: write, responseOnWrite: True, address: address, datain: datain });
--
-- so THIS wrapper's writes are answered (see `request` below).  A wrapper that
-- builds its requests differently (`responseOnWrite: False`, say) is a
-- different module and needs its own copy of this file with `request`
-- changed: nothing checks that a model matches the BSV it stands for.
--
-- Port protocol (per port, here A):
--   * `putA` is ready while port A owes fewer than `cap` (3) responses;
--   * a read owes the stored word, a write owes the word written;
--   * `readA` is ready when a response is owed, and hands out the oldest one.
--
-- Limits of the model: see BRAMServer.lean (timing; two ports on one address
-- in one clock; unloaded memory contents).
--
-- Checked against the library in simulation by LeanTests (SemBram).

import Star.Bluespec.Lib.BluespecPrelude
import Star.Bluespec.Lib.BRAMServer
open BluespecPrelude

namespace M_mkSimpleBRAM2

structure state (α : Type) [Inhabited α] where
  memory : Nat → α := fun _ => default   -- one word per address
  respA  : List α := []                  -- responses port A owes, oldest first
  respB  : List α := []                  -- responses port B owes, oldest first
deriving Inhabited

/-- The request `putA`/`putB` passes to the server: Memory.bsv sets
`responseOnWrite: True`. -/
def request {α : Type} {n : Nat} (write : t_bool) (address : BitVec n) (datain : α) :
    BRAMServer.Request α :=
  { write := (match write with | BTrue _ => true | BFalse _ => false),
    responseOnWrite := true,
    address := address.toNat,
    datain := datain }

-- Action methods

def meth_putA [Inhabited α] (s : state α) (write : t_bool) (address : BitVec n)
    (datain : α) : t_actionvalue_ unit_ (state α) :=
  { avValue_ := Unit_,
    avAction_ := { s with memory := BRAMServer.memAfter s.memory (request write address datain),
                          respA  := BRAMServer.respAfter s.memory s.respA (request write address datain) } }

def meth_readA [Inhabited α] (s : state α) : t_actionvalue_ α (state α) :=
  { avValue_ := s.respA.headD default,
    avAction_ := { s with respA := s.respA.tail } }

def meth_putB [Inhabited α] (s : state α) (write : t_bool) (address : BitVec n)
    (datain : α) : t_actionvalue_ unit_ (state α) :=
  { avValue_ := Unit_,
    avAction_ := { s with memory := BRAMServer.memAfter s.memory (request write address datain),
                          respB  := BRAMServer.respAfter s.memory s.respB (request write address datain) } }

def meth_readB [Inhabited α] (s : state α) : t_actionvalue_ α (state α) :=
  { avValue_ := s.respB.headD default,
    avAction_ := { s with respB := s.respB.tail } }

/-- How many responses a port can owe at once (`outFIFODepth` of the default
configuration, which the wrapper uses). -/
def cap : Nat := BRAMServer.defaultDepth

-- Ready signals

def meth_RDY_putA [Inhabited α] (s : state α) : t_bool :=
  if s.respA.length < cap then BTrue Unit_ else BFalse Unit_

def meth_RDY_readA [Inhabited α] (s : state α) : t_bool :=
  if s.respA.isEmpty then BFalse Unit_ else BTrue Unit_

def meth_RDY_putB [Inhabited α] (s : state α) : t_bool :=
  if s.respB.length < cap then BTrue Unit_ else BFalse Unit_

def meth_RDY_readB [Inhabited α] (s : state α) : t_bool :=
  if s.respB.isEmpty then BFalse Unit_ else BTrue Unit_

-- Reset: no response is owed.  The memory contents are unconstrained (the
-- hardware does not reset them).  (Every module the backend translates has an
-- `is_reset`; a parent's reset predicate refers to this one.)

def is_reset [Inhabited α] (s : state α) : Prop :=
  s.respA = [] ∧ s.respB = []

-- ---------------------------------------------------------------------------
-- Representation-independent view: how many responses each port owes, and
-- what each method does to that number.  A termination or occupancy argument
-- can be written against these without looking inside the model.
-- ---------------------------------------------------------------------------

/-- Responses port A owes. -/
def pendingA [Inhabited α] (s : state α) : Nat := s.respA.length
/-- Responses port B owes. -/
def pendingB [Inhabited α] (s : state α) : Nat := s.respB.length

theorem cap_pos : 0 < cap := by decide

theorem RDY_putA_iff [Inhabited α] (s : state α) :
    meth_RDY_putA s = BTrue Unit_ ↔ pendingA s < cap := by
  unfold meth_RDY_putA pendingA; split <;> simp_all

theorem RDY_putB_iff [Inhabited α] (s : state α) :
    meth_RDY_putB s = BTrue Unit_ ↔ pendingB s < cap := by
  unfold meth_RDY_putB pendingB; split <;> simp_all

theorem RDY_readA_iff [Inhabited α] (s : state α) :
    meth_RDY_readA s = BTrue Unit_ ↔ 0 < pendingA s := by
  unfold meth_RDY_readA pendingA; cases h : s.respA <;> simp

theorem RDY_readB_iff [Inhabited α] (s : state α) :
    meth_RDY_readB s = BTrue Unit_ ↔ 0 < pendingB s := by
  unfold meth_RDY_readB pendingB; cases h : s.respB <;> simp

/-- A request on port A adds at most one response there ... -/
theorem pendingA_putA_le [Inhabited α] (s : state α) (w : t_bool) (a : BitVec n) (d : α) :
    pendingA (meth_putA s w a d).avAction_ ≤ pendingA s + 1 := by
  simp only [pendingA, meth_putA]; exact BRAMServer.length_respAfter_le _ _ _

/-- ... and leaves port B's alone. -/
theorem pendingB_putA [Inhabited α] (s : state α) (w : t_bool) (a : BitVec n) (d : α) :
    pendingB (meth_putA s w a d).avAction_ = pendingB s := rfl

theorem pendingB_putB_le [Inhabited α] (s : state α) (w : t_bool) (a : BitVec n) (d : α) :
    pendingB (meth_putB s w a d).avAction_ ≤ pendingB s + 1 := by
  simp only [pendingB, meth_putB]; exact BRAMServer.length_respAfter_le _ _ _

theorem pendingA_putB [Inhabited α] (s : state α) (w : t_bool) (a : BitVec n) (d : α) :
    pendingA (meth_putB s w a d).avAction_ = pendingA s := rfl

/-- Taking a response removes one from that port ... -/
theorem pendingA_readA [Inhabited α] (s : state α) (_ : 0 < pendingA s) :
    pendingA (meth_readA s).avAction_ = pendingA s - 1 := by
  simp [pendingA, meth_readA]

/-- ... and leaves the other port's alone. -/
theorem pendingB_readA [Inhabited α] (s : state α) :
    pendingB (meth_readA s).avAction_ = pendingB s := rfl

theorem pendingB_readB [Inhabited α] (s : state α) (_ : 0 < pendingB s) :
    pendingB (meth_readB s).avAction_ = pendingB s - 1 := by
  simp [pendingB, meth_readB]

theorem pendingA_readB [Inhabited α] (s : state α) :
    pendingA (meth_readB s).avAction_ = pendingA s := rfl

/-- Taking a response does not change the memory. -/
theorem memory_readA [Inhabited α] (s : state α) :
    (meth_readA s).avAction_.memory = s.memory := rfl

theorem memory_readB [Inhabited α] (s : state α) :
    (meth_readB s).avAction_.memory = s.memory := rfl

/-- A BRAM in its reset state owes nothing on either port. -/
theorem pendingA_of_is_reset [Inhabited α] {s : state α} (h : is_reset s) : pendingA s = 0 := by
  simp [pendingA, h.1]

theorem pendingB_of_is_reset [Inhabited α] {s : state α} (h : is_reset s) : pendingB s = 0 := by
  simp [pendingB, h.2]

end M_mkSimpleBRAM2
