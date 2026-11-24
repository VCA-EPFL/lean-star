-- mkFIFO.lean - hand-written model of the Bluespec library `mkFIFO`.
--
-- `mkFIFO` is the DEPTH-2 FIFO (Verilog FIFO2): it can hold two elements.
-- (The one-element FIFO is `mkFIFO1`; see mkFIFO1.lean.)
--
-- The compiler treats mkFIFO as a black box and references this module
-- (`M_mkFIFO.meth_*`, `M_mkFIFO.state`).  Place it next to the generated files
-- so that `import mkFIFO` resolves here.
--
-- What the model captures:
--   * contents are a queue: `enq` appends, `first` is the head, `deq` drops it;
--   * `enq` is ready while fewer than 2 elements are held, `deq`/`first` while
--     at least one is.  Readiness is judged on the state BEFORE the action,
--     as in the hardware: a full FIFO cannot be enqueued in the clock in
--     which it is dequeued.
-- What it does not capture:
--   * `first` on an empty FIFO is unspecified in hardware; here it is `default`;
--   * `clear` together with `enq`/`deq` in ONE action: the hardware applies
--     `clear` last, the generated code composes calls in textual order.
--   * states with more than 2 elements are representable; they are not
--     reachable from an empty FIFO through these methods.
--
-- Checked against the library FIFO in simulation by LeanTests (SemFifoDepth).

import Star.Bluespec.Lib.BluespecPrelude
open BluespecPrelude

namespace M_mkFIFO

structure state (α : Type) [Inhabited α] where
  items : List α := []
deriving Inhabited

-- Action methods

def meth_enq [Inhabited α] (s : state α) (x : α) : t_actionvalue_ unit_ (state α) :=
  { avValue_ := Unit_, avAction_ := { items := s.items ++ [x] } }

def meth_deq [Inhabited α] (s : state α) : t_actionvalue_ unit_ (state α) :=
  { avValue_ := Unit_, avAction_ := { items := s.items.tail } }

def meth_clear [Inhabited α] (_ : state α) : t_actionvalue_ unit_ (state α) :=
  { avValue_ := Unit_, avAction_ := { items := [] } }

-- Value method

def meth_first [Inhabited α] (s : state α) : α :=
  s.items.headD default

-- Reset: the FIFO is empty.  (Every module the backend translates has an
-- `is_reset`; a parent's reset predicate refers to this one.)

def is_reset [Inhabited α] (s : state α) : Prop :=
  s.items = []

-- Ready signals

def meth_RDY_enq [Inhabited α] (s : state α) : t_bool :=
  if s.items.length < 2 then BTrue Unit_ else BFalse Unit_

def meth_RDY_deq [Inhabited α] (s : state α) : t_bool :=
  if s.items.isEmpty then BFalse Unit_ else BTrue Unit_

def meth_RDY_first [Inhabited α] (s : state α) : t_bool :=
  if s.items.isEmpty then BFalse Unit_ else BTrue Unit_

def meth_RDY_clear [Inhabited α] (_ : state α) : t_bool :=
  BTrue Unit_

-- ---------------------------------------------------------------------------
-- Depth-independent view.  `count`/`cap` and the lemmas below have the SAME
-- names and statements in mkFIFO.lean and mkFIFO1.lean, so a proof written
-- against them does not depend on how many slots the FIFO has (and need not
-- enumerate the slots).
-- ---------------------------------------------------------------------------

/-- Capacity. -/
def cap : Nat := 2

/-- Number of elements held. -/
def count [Inhabited α] (s : state α) : Nat := s.items.length

theorem RDY_enq_iff [Inhabited α] (s : state α) :
    meth_RDY_enq s = BTrue Unit_ ↔ count s < cap := by
  unfold meth_RDY_enq count cap; split <;> simp_all

theorem RDY_deq_iff [Inhabited α] (s : state α) :
    meth_RDY_deq s = BTrue Unit_ ↔ 0 < count s := by
  unfold meth_RDY_deq count; cases h : s.items <;> simp

theorem RDY_first_iff [Inhabited α] (s : state α) :
    meth_RDY_first s = BTrue Unit_ ↔ 0 < count s := by
  unfold meth_RDY_first count; cases h : s.items <;> simp

theorem count_enq [Inhabited α] (s : state α) (x : α) (_ : count s < cap) :
    count (meth_enq s x).avAction_ = count s + 1 := by
  simp [meth_enq, count]

theorem count_deq [Inhabited α] (s : state α) (_ : 0 < count s) :
    count (meth_deq s).avAction_ = count s - 1 := by
  simp [meth_deq, count]

theorem count_clear [Inhabited α] (s : state α) :
    count (meth_clear s).avAction_ = 0 := by
  simp [meth_clear, count]

theorem count_default [Inhabited α] : count (default : state α) = 0 := rfl

/-- The capacity is positive: an empty FIFO can always be enqueued. -/
theorem cap_pos : 0 < cap := by decide

/-- `enq` adds at most one element, whether or not it was ready. -/
theorem count_enq_le [Inhabited α] (s : state α) (x : α) :
    count (meth_enq s x).avAction_ ≤ count s + 1 := by
  simp [meth_enq, count]

/-- `deq` never adds an element, whether or not it was ready. -/
theorem count_deq_le [Inhabited α] (s : state α) :
    count (meth_deq s).avAction_ ≤ count s := by
  simp [meth_deq, count]

/-- A FIFO in its reset state holds nothing. -/
theorem count_of_is_reset [Inhabited α] {s : state α} (h : is_reset s) : count s = 0 := by
  unfold is_reset at h; simp [count, h]

end M_mkFIFO
