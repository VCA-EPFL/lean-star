import ReachingStar.SecurityLattice
import ReachingStar.LTS
import ReachingStar.SecurityPolicy
import ReachingStar.Semantics
import ReachingStar.NonInterference
import ReachingStar.EphemeralRegister
import ReachingStar.TaintLogic
import ReachingStar.Observer
import ReachingStar.Contract
import ReachingStar.MuAsm
import ReachingStar.Multiplier

/-!
# Security of the Bluespec multiplier

1. `SecurityLattice`: the n-level security lattice, Mathlib's `Lattice` and `BoundedOrder`
   (order `≤`, join `⊔`, meet `⊓`, least level `⊥`, greatest level `⊤`); what an observer at a
   level sees (`sees`).
2. `LTS`: LTS definitions on Star (labels `id × footprint`, Star's `Event`); strong, weak and
   Milner bisimulation, one generic relation (`LTS.IsBisim ans`);
   strong → weak → Milner as an order relation from Mathlib's `Relation`: `StrongerThan` is
   `Relation.ReflTransGen` of the direct implications, Lean's `≤` on `EquivalenceKind`, a partial
   order, and every relation of a stronger kind is one of a weaker kind (`IsRel.of_strongerThan`,
   `exists_order`); equivalence with one relation used both ways, two initial states and two LTSs
   (`LTS.EquivalentVia k R A iA B iB`); Star's relations between modules.
3. `SecurityPolicy`: every event (transition, arguments, return value) mapped to levels; one mask
   for what is seen and what is hidden; index functions, generically (`NPolicy.ofCanonical`).
4. `Semantics`: a semantics is the LTS of a module with a filter on its labels (`Semantics`:
   `base`, `filter`); ORAAT (`Semantics.oraat`) and cycle-accurate (`Semantics.ca sched`) are two
   examples; the relations between two modules on their ORAAT semantics.
5. `NonInterference`: non-interference of an LTS (`NI`); FNI is ORAAT with weak bisimulation
   (Definition 3), TNI is cycle-accurate with strong bisimulation (Definition 4), FI and FNTI are
   ORAAT with Milner's and strong equivalence; NI with both (`View.FullNI`, `View.FullNFI`), low
   equivalence on states (`lowEquiv`), unwinding.
6. `EphemeralRegister`: Bluespec's `Ehr#(n, α)`.
7. `TaintLogic`: the general state of a tainted LTS (registers and taints in ephemeral
   registers), taint propagation in the order `collect_e < e < propagate_e` (`Propagation`,
   `TaintLogic.Ordered`), taints carrying levels, the taint logic of a module and its tainted LTS, the policy's
   sinks, pushing taint, untainted → low equivalence preserved → FNTI, and a stronger policy
   respects a weaker one.
8. `Observer`: the observer at a level of the n-level lattice, FNI (ORAAT, weak) and TNI
   (cycle-accurate, strong) at a level, with FI and FNTI, NI with both parts at a level (`FullNI`,
   `FullNFI`).
10. `Contract`: hardware-software contracts and their theorems.
11. `MuAsm` (example): µASM, its processors and contracts.
12. `Multiplier` (example): the multiplier's state, labels, correctness (kept as verified up to
    `OKAY UNTIL HERE`) and properties, with the Milner equivalence of the specification and the
    implementation (`multiplier_equivalenceHat`, `multiplier_equivalentVia`,
    `multiplier_milnerSim_impl_spec`, `multiplier_milnerSim_spec_impl`).

The numbering follows the requested layout, which has no file 9. Import order:
1 → 2 → 3, 4 → 5 → 7 (with 6) and 8 (with 3) → 10 → 11; 7, 8, 10 → 12.
-/
