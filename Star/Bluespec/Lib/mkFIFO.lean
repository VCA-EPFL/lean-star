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

-- Ready signals

def meth_RDY_enq [Inhabited α] (s : state α) : t_bool :=
  if s.items.length < 2 then BTrue Unit_ else BFalse Unit_

def meth_RDY_deq [Inhabited α] (s : state α) : t_bool :=
  if s.items.isEmpty then BFalse Unit_ else BTrue Unit_

def meth_RDY_first [Inhabited α] (s : state α) : t_bool :=
  if s.items.isEmpty then BFalse Unit_ else BTrue Unit_

def meth_RDY_clear [Inhabited α] (_ : state α) : t_bool :=
  BTrue Unit_

end M_mkFIFO
