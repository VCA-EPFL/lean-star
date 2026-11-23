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

-- Ready signals

def meth_RDY_enq [Inhabited α] (s : state α) : t_bool :=
  if s.hasElement then BFalse Unit_ else BTrue Unit_

def meth_RDY_deq [Inhabited α] (s : state α) : t_bool :=
  if s.hasElement then BTrue Unit_ else BFalse Unit_

def meth_RDY_first [Inhabited α] (s : state α) : t_bool :=
  if s.hasElement then BTrue Unit_ else BFalse Unit_

def meth_RDY_clear [Inhabited α] (_ : state α) : t_bool :=
  BTrue Unit_

end M_mkFIFO1
