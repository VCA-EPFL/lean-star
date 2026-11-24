-- mkSimpleBRAM.lean - hand-written model of the single-port BRAM wrapper
-- `mkSimpleBRAM` of Memory.bsv (ProcessorExploration/bsv, LeanTests/src/bsv).
--
-- `mkSimpleBRAM` is a USER module, a thin wrapper around the library's
-- `mkBRAM1Server(defaultValue)`; the Lean backend cannot translate the library
-- server, so it takes this file as the wrapper's model.  The model is the
-- library server (BRAMServer.lean) with the requests exactly as the wrapper
-- builds them:
--
--     method Action put(Bool write, addr address, data datain);
--        bram.portA.request.put(BRAMRequest{
--           write: write, responseOnWrite: False, address: address, datain: datain });
--
-- so THIS wrapper's writes are NOT answered (see `request` below): only a
-- read owes a response.  A wrapper that builds its requests differently is a
-- different module and needs its own copy of this file.
--
-- Limits of the model: see BRAMServer.lean.
--
-- Checked against the library in simulation by LeanTests (SemBram).

import Star.Bluespec.Lib.BluespecPrelude
import Star.Bluespec.Lib.BRAMServer
open BluespecPrelude

namespace M_mkSimpleBRAM

structure state (α : Type) [Inhabited α] where
  memory : Nat → α := fun _ => default   -- one word per address
  resp   : List α := []                  -- responses owed, oldest first
deriving Inhabited

/-- The request `put` passes to the server: Memory.bsv sets
`responseOnWrite: False`. -/
def request {α : Type} {n : Nat} (write : t_bool) (address : BitVec n) (datain : α) :
    BRAMServer.Request α :=
  { write := (match write with | BTrue _ => true | BFalse _ => false),
    responseOnWrite := false,
    address := address.toNat,
    datain := datain }

-- Action methods

def meth_put [Inhabited α] (s : state α) (write : t_bool) (address : BitVec n)
    (datain : α) : t_actionvalue_ unit_ (state α) :=
  { avValue_ := Unit_,
    avAction_ := { memory := BRAMServer.memAfter s.memory (request write address datain),
                   resp   := BRAMServer.respAfter s.memory s.resp (request write address datain) } }

def meth_read [Inhabited α] (s : state α) : t_actionvalue_ α (state α) :=
  { avValue_ := s.resp.headD default,
    avAction_ := { s with resp := s.resp.tail } }

/-- How many responses can be owed at once (`outFIFODepth` of the default
configuration, which the wrapper uses). -/
def cap : Nat := BRAMServer.defaultDepth

-- Ready signals

def meth_RDY_put [Inhabited α] (s : state α) : t_bool :=
  if s.resp.length < cap then BTrue Unit_ else BFalse Unit_

def meth_RDY_read [Inhabited α] (s : state α) : t_bool :=
  if s.resp.isEmpty then BFalse Unit_ else BTrue Unit_

-- Reset: no response is owed; the memory contents are unconstrained.

def is_reset [Inhabited α] (s : state α) : Prop :=
  s.resp = []

-- Representation-independent view (see mkSimpleBRAM2.lean).

/-- Responses owed. -/
def pending [Inhabited α] (s : state α) : Nat := s.resp.length

theorem cap_pos : 0 < cap := by decide

theorem RDY_put_iff [Inhabited α] (s : state α) :
    meth_RDY_put s = BTrue Unit_ ↔ pending s < cap := by
  unfold meth_RDY_put pending; split <;> simp_all

theorem RDY_read_iff [Inhabited α] (s : state α) :
    meth_RDY_read s = BTrue Unit_ ↔ 0 < pending s := by
  unfold meth_RDY_read pending; cases h : s.resp <;> simp

theorem pending_put_le [Inhabited α] (s : state α) (w : t_bool) (a : BitVec n) (d : α) :
    pending (meth_put s w a d).avAction_ ≤ pending s + 1 := by
  simp only [pending, meth_put]; exact BRAMServer.length_respAfter_le _ _ _

theorem pending_read [Inhabited α] (s : state α) (_ : 0 < pending s) :
    pending (meth_read s).avAction_ = pending s - 1 := by
  simp [pending, meth_read]

theorem memory_read [Inhabited α] (s : state α) :
    (meth_read s).avAction_.memory = s.memory := rfl

/-- A BRAM in its reset state owes nothing. -/
theorem pending_of_is_reset [Inhabited α] {s : state α} (h : is_reset s) : pending s = 0 := by
  unfold is_reset at h; simp [pending, h]

end M_mkSimpleBRAM
