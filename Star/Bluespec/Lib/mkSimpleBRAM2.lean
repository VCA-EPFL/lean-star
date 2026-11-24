-- mkSimpleBRAM2.lean - Formal spec for dual-port BRAM wrapper
-- Thin wrapper around mkBRAM2Server with flat putA/readA/putB/readB interface.
-- This is a hand-written opaque spec; the compiler treats mkSimpleBRAM2
-- as a black box and references this module.
--
-- WHICH WRAPPER: `mkSimpleBRAM2` is a user module, not a Bluespec library
-- one, and designs configure it differently.  This model follows the wrapper
-- that ANSWERS WRITES (`responseOnWrite: True`, the processor's Memory.bsv
-- in bsc-lean): a write latches the written value as its response.  A design
-- whose wrapper does not answer writes (the Bluealloc allocator) needs its
-- own model next to its generated files — a local `mkSimpleBRAM2.lean` takes
-- precedence over this one (see bsc-lean/LeanProofs/mkSimpleBRAM2.lean and
-- Star/Evaluation/Allocator/Lib/mkSimpleBRAM2.lean).
--
-- ═══ Semantics ═══
-- Memory is a fixed-size 65536-slot array so that every `BitVec 16` address is
-- in bounds (matches BSV's typical 16-bit-addressed BRAM instantiation).
-- There is no explicit width parameter on `state`; clients pass a default-
-- initialized state and bounds are guaranteed structurally.
--
-- readResultA/B are `Option α` latches:
--   - `none` = no pending response
--   - `some v` = previous port access latched value `v` (the word read, or
--     the word written)
--
-- Port-access protocol:
--   - `meth_putA` requires `readResultA = none` (RDY_putA) — the latch must
--     be empty so the new response has somewhere to land.
--   - `meth_readA` requires `readResultA = some _` (RDY_readA) — there must
--     be something to read; it returns the latched value and clears the latch.
--   - Symmetric for B.
--
-- This enforces the BSV BRAM "one outstanding request per port" discipline.

import Star.Bluespec.Lib.BluespecPrelude
open BluespecPrelude

namespace M_mkSimpleBRAM2

-- Fixed-size 65536-slot dual-port BRAM. `readResultA/B` are Option latches
-- tracking whether a pending read is outstanding; RDY signals gate the
-- single-outstanding-read-per-port discipline.
structure state (α : Type) [Inhabited α] where
  memory : Array α := .mk (List.replicate 65536 default)
  readResultA : Option α := none
  readResultB : Option α := none
deriving Inhabited

-- putA: single-cycle port-A operation. With `write = BTrue`, performs a write
-- (memory[addr] := datain) and latches the written value as the response.
-- With `write = BFalse`, issues a read and latches memory[addr].  Either way
-- the response is consumed via meth_readA.
--
-- Precondition (RDY_putA): readResultA must be `none` — we can't issue a new
-- request while an unconsumed response is pending (writes also populate the
-- latch: responseOnWrite).
def meth_putA [Inhabited α] (s : state α) (write : t_bool) (address : BitVec n)
    (datain : α) : t_actionvalue_ unit_ (state α) :=
  let idx := address.toNat
  match write with
  | BTrue _ =>
    -- Write: update memory AND latch the written value (responseOnWrite —
    -- the BSV wrapper responds on writes so a store's writeback can consume
    -- a D-response like a load's; without this the closed processor system
    -- deadlocks on its first store).
    { avValue_ := Unit_,
      avAction_ := { s with memory := s.memory.setIfInBounds idx datain,
                            readResultA := some datain } }
  | BFalse _ =>
    -- Read: latch memory[idx] into readResultA; memory unchanged.
    { avValue_ := Unit_,
      avAction_ := { s with readResultA := some (s.memory.getD idx default) } }

-- readA: return the latched port A value; clear the latch.
-- Precondition (encoded via RDY_readA): readResultA must be `some _`.
def meth_readA [Inhabited α] (s : state α) : t_actionvalue_ α (state α) :=
  { avValue_ := s.readResultA.getD default,
    avAction_ := { s with readResultA := none } }

-- putB: symmetric to putA.
def meth_putB [Inhabited α] (s : state α) (write : t_bool) (address : BitVec n)
    (datain : α) : t_actionvalue_ unit_ (state α) :=
  let idx := address.toNat
  match write with
  | BTrue _ =>
    -- responseOnWrite: latch the written value (see putA)
    { avValue_ := Unit_,
      avAction_ := { s with memory := s.memory.setIfInBounds idx datain,
                            readResultB := some datain } }
  | BFalse _ =>
    { avValue_ := Unit_,
      avAction_ := { s with readResultB := some (s.memory.getD idx default) } }

-- readB: symmetric to readA.
def meth_readB [Inhabited α] (s : state α) : t_actionvalue_ α (state α) :=
  { avValue_ := s.readResultB.getD default,
    avAction_ := { s with readResultB := none } }

-- RDY signals encode the latch discipline.
def meth_RDY_putA [Inhabited α] (s : state α) : t_bool :=
  match s.readResultA with | none => BTrue Unit_ | some _ => BFalse Unit_

def meth_RDY_readA [Inhabited α] (s : state α) : t_bool :=
  match s.readResultA with | some _ => BTrue Unit_ | none => BFalse Unit_

def meth_RDY_putB [Inhabited α] (s : state α) : t_bool :=
  match s.readResultB with | none => BTrue Unit_ | some _ => BFalse Unit_

def meth_RDY_readB [Inhabited α] (s : state α) : t_bool :=
  match s.readResultB with | some _ => BTrue Unit_ | none => BFalse Unit_

-- Reset: the memory has its full size and no read is pending; the memory
-- contents are unconstrained (the hardware does not reset them).  (Every module the bsc Lean backend translates has an
-- `is_reset`; a parent's reset predicate refers to this one.)
def is_reset [Inhabited α] (s : state α) : Prop :=
  s.memory.size = 65536 ∧ s.readResultA = none ∧ s.readResultB = none

end M_mkSimpleBRAM2
