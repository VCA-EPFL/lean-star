-- mkFIFO1.lean - hand-written model of the Bluespec library `mkFIFO1`.
--
-- `mkFIFO1` is the ONE-element FIFO (Verilog FIFO1): `enq` when empty,
-- `first`/`deq` when full.  (The default two-element FIFO is `mkFIFO`; see
-- mkFIFO.lean.)
--
-- The compiler treats mkFIFO1 as a black box and references this module
-- (`M_mkFIFO1.meth_*`, `M_mkFIFO1.state`).  Place it next to the generated
-- files so that `import mkFIFO1` resolves here.
--
-- Readiness is judged on the state BEFORE the action, as in the hardware: a
-- full mkFIFO1 cannot be enqueued in the clock in which it is dequeued.
-- `first` on an empty FIFO is unspecified in hardware; here it is whatever
-- was last stored (initially `default`).
--
-- Checked against the library FIFO in simulation by LeanTests (SemFifoDepth).

import Star.Bluespec.Lib.BluespecPrelude
open BluespecPrelude

namespace M_mkFIFO1

structure state (α : Type) [Inhabited α] where
  hasElement : Bool := false
  element : α := default
deriving Inhabited

-- Action methods

def meth_enq [Inhabited α] (s : state α) (x : α) : t_actionvalue_ unit_ (state α) :=
  { avValue_ := Unit_, avAction_ := { hasElement := true, element := x } }

def meth_deq [Inhabited α] (s : state α) : t_actionvalue_ unit_ (state α) :=
  { avValue_ := Unit_, avAction_ := { s with hasElement := false } }

def meth_clear [Inhabited α] (_ : state α) : t_actionvalue_ unit_ (state α) :=
  { avValue_ := Unit_, avAction_ := default }

-- Value method

def meth_first [Inhabited α] (s : state α) : α :=
  s.element

-- Reset: the FIFO is empty.  (Every module the backend translates has an
-- `is_reset`; a parent's reset predicate refers to this one.)

def is_reset [Inhabited α] (s : state α) : Prop :=
  s.hasElement = false

-- Ready signals

def meth_RDY_enq [Inhabited α] (s : state α) : t_bool :=
  if s.hasElement then BFalse Unit_ else BTrue Unit_

def meth_RDY_deq [Inhabited α] (s : state α) : t_bool :=
  if s.hasElement then BTrue Unit_ else BFalse Unit_

def meth_RDY_first [Inhabited α] (s : state α) : t_bool :=
  if s.hasElement then BTrue Unit_ else BFalse Unit_

def meth_RDY_clear [Inhabited α] (_ : state α) : t_bool :=
  BTrue Unit_

-- ---------------------------------------------------------------------------
-- Depth-independent view.  `count`/`cap` and the lemmas below have the SAME
-- names and statements in mkFIFO.lean and mkFIFO1.lean, so a proof written
-- against them does not depend on how many slots the FIFO has (and need not
-- enumerate the slots).
-- ---------------------------------------------------------------------------

/-- Capacity. -/
def cap : Nat := 1

/-- Number of elements held. -/
def count [Inhabited α] (s : state α) : Nat := if s.hasElement then 1 else 0

theorem RDY_enq_iff [Inhabited α] (s : state α) :
    meth_RDY_enq s = BTrue Unit_ ↔ count s < cap := by
  unfold meth_RDY_enq count cap; cases s.hasElement <;> simp

theorem RDY_deq_iff [Inhabited α] (s : state α) :
    meth_RDY_deq s = BTrue Unit_ ↔ 0 < count s := by
  unfold meth_RDY_deq count; cases s.hasElement <;> simp

theorem RDY_first_iff [Inhabited α] (s : state α) :
    meth_RDY_first s = BTrue Unit_ ↔ 0 < count s := by
  unfold meth_RDY_first count; cases s.hasElement <;> simp

theorem count_enq [Inhabited α] (s : state α) (x : α) (h : count s < cap) :
    count (meth_enq s x).avAction_ = count s + 1 := by
  unfold count cap at h; unfold count meth_enq
  cases hs : s.hasElement <;> simp_all

theorem count_deq [Inhabited α] (s : state α) (h : 0 < count s) :
    count (meth_deq s).avAction_ = count s - 1 := by
  unfold count at h; unfold count meth_deq
  cases hs : s.hasElement <;> simp_all

theorem count_clear [Inhabited α] (s : state α) :
    count (meth_clear s).avAction_ = 0 := by
  simp [meth_clear, count]; rfl

theorem count_default [Inhabited α] : count (default : state α) = 0 := rfl

/-- The capacity is positive: an empty FIFO can always be enqueued. -/
theorem cap_pos : 0 < cap := by decide

/-- `enq` adds at most one element, whether or not it was ready. -/
theorem count_enq_le [Inhabited α] (s : state α) (x : α) :
    count (meth_enq s x).avAction_ ≤ count s + 1 := by
  unfold count meth_enq; cases s.hasElement <;> simp

/-- `deq` never adds an element, whether or not it was ready. -/
theorem count_deq_le [Inhabited α] (s : state α) :
    count (meth_deq s).avAction_ ≤ count s := by
  unfold count meth_deq; cases s.hasElement <;> simp

/-- A FIFO in its reset state holds nothing. -/
theorem count_of_is_reset [Inhabited α] {s : state α} (h : is_reset s) : count s = 0 := by
  unfold is_reset at h; simp [count, h]

end M_mkFIFO1
