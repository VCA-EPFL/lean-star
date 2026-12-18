# Multiplier security in Lean: file layout

`MultiplierSecurity.lean` imports the files below. The modules are named `ReachingStar.<File>`, so
the `lean_lib` of the lakefile needs `ReachingStar` among its roots (for example
`globs := #[.submodules `ReachingStar, .one `MultiplierSecurity]`). The numbering follows the
requested layout, which has no file 9.

| # | File | Contents |
|---|---|---|
| 1 | `SecurityLattice.lean` | the n-level security lattice with Mathlib's `Lattice` and `BoundedOrder`: order `≤`, join `⊔`, meet `⊓`, least level `⊥`, greatest level `⊤`, `DecidableLE`; `sees o ℓ`; `HasLevels L n`; `joinAll` |
| 2 | `LTS.lean` | LTS definitions on Star (`Label = Event`, `id × footprint`; `LTSLabel`, `LTS`, `τ*`, `TauFree`, `Reachable`, relabelling `relabel`/`map`, `Trace`); the relations: strong, weak and Milner bisimulation; strong → weak → Milner as an order relation built with Mathlib's `Relation.ReflTransGen`; equivalence with one relation used both ways, two initial states and two LTSs (`LTS.EquivalentVia`); Star's relations between modules |
| 3 | `SecurityPolicy.lean` | every event (transition, arguments, return value) mapped to levels (`EventLevels`, `SecurityPolicy`, `NPolicy`); one mask for what is seen and what is hidden; low labels and indices; index functions defined generically (`NPolicy.ofCanonical`) |
| 4 | `Semantics.lean` | a semantics = the LTS of a module with a filter on its labels (`Semantics`: `base`, `filter`, `Semantics.lts`); ORAAT (`⟦M⟧_ORAAT ≜ (⟨M⟩.St, L_AM ∪ L_VM ∪ {τ}, T_AM ∪ T_VM ∪ T_R, ⟨M⟩.Init)`) and cycle-accurate (a schedule of rules and methods, the relation `Log`, `Step_S`) as two examples; relations between two modules on their ORAAT semantics |
| 5 | `NonInterference.lean` | NI of an LTS; the four properties of a view; FNI with ORAAT; NTI with cycle-accurate; NI with both NTI and NFI (`View.FullNI`, `View.FullNFI`); low equivalence on states; unwinding |
| 6 | `EphemeralRegister.lean` | `EphemeralRegister α n`, Bluespec's `Ehr#(n, α)`; with two ports, port `1` reads what port `0` wrote in the cycle |
| 7 | `TaintLogic.lean` | the general state of a tainted LTS (`n` registers of types `τ` and their taints in ephemeral registers: `TaintPair`, `TaintStore`, `TaintedState`); taint propagation in the order `collect_e < e < propagate_e` for every step (`Propagation`, `TaintLogic.Ordered`, `TaintLogic.Ordered.lts`); taints carry levels; the taint logic of a module and its tainted LTS; the policy's sinks; pushing taint; untainted → low equivalence preserved → FNTI; a stronger policy respects a weaker one |
| 8 | `Observer.lean` | the observer at a level of the n-level lattice (`↓F`, `↓T`), the semantics it sees, the four properties at a level, NI with both parts at a level (`FullNI`, `FullNFI`) |
| 10 | `Contract.lean` | hardware-software contracts and their theorems (Definitions 1–5, Propositions 1–4, runs, `observeWith`) |
| 11 | `MuAsm.lean` | example: µASM, the processors, Theorem 2, countermeasures, n-level programming |
| 12 | `Multiplier.lean` | example: state, labels, taint propagation `collect_e < e < propagate_e` (`collect_mulStep < mulStep < propagate_mulStep`, …, `TaintModuleOrdered`), correctness kept as verified up to `OKAY UNTIL HERE`, properties, with the Milner equivalence and simulations of specification and implementation |

Import order: 1 → 2 → 3 and 4; 4 → 5; 5, 6 → 7; 3, 5 → 8; 5 → 10 → 11; 7, 8, 10 → 12. The
numbers now follow the import order.

## What each requested point became

**File 1.** Mathlib's lattice classes give the order, join, meet, `⊥` and `⊤`. The two-level
instance (`TwoLevel`, `lower`) is gone: everything is n-level.

**File 2.**
* LTS definitions: labels are Star's `Event` and modules Star's `Module`; the LTS itself is
  defined here (`LTS`: `(S, L, T, I)`), with `τ*` as Mathlib's `Relation.ReflTransGen` (no use of
  Star's `ARS`); `LTS.Reachable`,
  `LTS.relabel` (a filter on labels; `LTS.map` is `relabel`).
* One generic relation. How a step is answered is a parameter, `LTS.StepRel` (an answer for every
  LTS). `LTS.IsBisim ans A B R` is the one bisimulation: the same answer used twice, both ways, with
  one relation `R`; `LTS.IsSimBy ans` is its one-way half (`LTS.isBisim_iff_isSimBy`).
* Equivalence: `LTS.Equiv ans A iA B iB` takes the relation (the answer), the two LTSs and the two
  initial states; `LTS.EquivBy ans R A iA B iB` names the state relation too (`.mono`, `.symm`).
* Strong, weak and Milner are the generic relation with three answers: `IsStrongEquivalence =
  IsBisim stepStrong`, `IsEquivalence = IsBisim stepWeak`, `IsEquivalenceHat = IsBisim stepMilner`
  (and `strongEquivalence_iff_equiv`, …). Strong simulation is `IsSimBy stepStrong`
  (`LTS.IsStrongSimulation`). Lock-step simulation is removed.
* strong → weak → Milner with Lean's order: answers form a `Preorder`, `stepStrong_le_stepWeak`,
  `stepWeak_le_stepMilner`, and the generic relation is monotone in the answer (`IsBisim.mono`,
  `isBisim_monotone`, `Equiv.mono`, `equiv_monotone`); `IsStrongEquivalence.toEquivalence`,
  `IsEquivalence.toHat`, … are now one-line instances of `IsBisim.mono`. `EquivalenceKind` is a
  `PartialOrder` with `stepRel k` its answer (`stepRel_mono`, `stepRel_monotone`), `k.IsRel =
  IsBisim k.stepRel`, `k.IsSim = IsSimBy k.stepRel`, `LTS.EquivalentVia k = EquivBy k.stepRel`.
* The order relation between strong, weak and Milner comes from Mathlib's `Relation`:
  `EquivalenceKind.Implies` has the two direct implications (strong → weak, weak → Milner), and
  `StrongerThan := Relation.ReflTransGen Implies` is their reflexive transitive closure. It is
  Lean's `≤` on `EquivalenceKind` (`le_iff_strongerThan`; reflexivity and transitivity are
  `ReflTransGen.refl` and `ReflTransGen.trans`, antisymmetry by the rank), an `IsPartialOrder`, and
  the order of the ranks (`strongerThan_iff_rank`). Along it, every relation of the stronger kind is
  one of the weaker kind (`IsRel.of_strongerThan`, by induction on `ReflTransGen`), and
  `exists_order` states that such an order relation exists, with strong ≤ weak ≤ Milner.

**File 3.** Event levels (transition, arguments, return value). The mask was already one function
with a side; now explicit: `Side.hidden_keeps` (the hidden side is the complement of the seen one),
`highInputs_eq_mask`, `hidden_keeps_iff` (the hidden side keeps exactly `hiddenPos`). Generic index
functions: `NPolicy.ofCanonical P f` (any function `f o` of the finest index), with
`idx_ofCanonical` and `NPolicy.ofCanonical_idx`; every index function has this form
(`idx_eq_elim_canonIdx`). The two-level policy of a level (`seenBy`) is gone.

**File 4.** `Semantics R M` now has `Raw`, `base` (the module's LTS on raw labels), `Λ` and
`filter : Raw → LTSLabel Λ`; `Semantics.lts` is `base` relabelled by `filter`. ORAAT:
`base = Module.rawLTS` (built directly from the module's rules and methods, `Module.stepOf`, with an
initial state; labels `MethodOrRule` from `Star.Bluespec.Basic`), `filter = oraatFilter`
(rules hidden, calls shown); `Module.oraat` is defined from it and `Module.oraat_T` gives back
`T_M ∪ T_R`. `Semantics.oraat_lts` and `Semantics.ca_lts` are still `rfl`.

ORAAT as defined with action methods, value methods and rules:
`⟦M⟧_ORAAT ≜ (⟨M⟩.St, L_AM ∪ L_VM ∪ {τ}, T_AM ∪ T_VM ∪ T_R, ⟨M⟩.Init)`. Which method is an action
method and which a value method is `κ : M → MethodKind`; `⟨M⟩.AMs`, `⟨M⟩.VMs`, `⟨M⟩.Rs` are
`Module.AMs κ`, `Module.VMs κ`, `Module.Rs`; `L_AM`, `L_VM` are `Module.labelsAM κ`,
`Module.labelsVM κ` (`Module.oraatLabels κ` is `L_AM ∪ L_VM ∪ {τ}`); `T_AM`, `T_VM`, `T_R` are
`Module.transAM κ`, `Module.transVM κ` (a value method goes from `st` to `st`), `Module.transR`; the
LTS is `Module.oraatOfKinds κ init`, whose labels are in `L_AM ∪ L_VM ∪ {τ}`
(`Module.oraatOfKinds_label_mem`). When the value methods keep the state (`Module.KeepsState κ`),
`T_M = T_AM ∪ T_VM` (`Module.methodTransitions_eq`), `T_R` is the rule transitions
(`Module.ruleTransitions_eq`), and `Module.oraat init = Module.oraatOfKinds κ init`
(`Module.oraat_eq_oraatOfKinds`), so every result on `Module.oraat` holds for it. A label
`(id, arg, ret)` is a Star `Event` (the method name and a footprint with the arguments and the
return value); an action method's return value is the `()` its footprint carries. For the
multiplier, `put` and `getA` are action methods and `getV` a value method (`methodKind`); `getV`
keeps the state (`impl_keepsState`, `spec_keepsState`), so `impl_oraat_eq` and `spec_oraat_eq`.

Cycle-accurate, parameterized by a schedule: a list of transition identifiers (`TransId`: a rule or
a method, by name; `Schedule R M`), no longer a list of rules. The evaluation relation
`Log m S st taken rest ℓ st'` is five-way: the state at the beginning of the cycle, the taken
transitions, the remaining rules and methods of the schedule, the labels of the taken transitions,
and the resulting state. `Log.start`: nothing taken, the whole schedule remains. Then the next
transition of the schedule: a rule that can fire is taken (`Log.rule`, a `τ` step, no label), one
that cannot is skipped (`Log.skipRule`); a method called in this cycle is taken with its label
(`Log.meth`), one not called is skipped (`Log.skipMeth`). `Step_S st ℓ st'` is
`Log_S st ℓ⁺ [] ℓ st'` (`Module.cycleStep`), and `Module.cycle sched` has one such step per cycle
(`Module.cycle_step_iff`); `base = Module.cycle sched`, `filter = vis`. A cycle is a run of ORAAT with
the same calls (`log_trace`, `Module.cycle_trace`); a schedule of rules only runs them in order
(`runRules_cycleStep`, from `RunRules`).

**File 5.** Non-interference is defined once, on an LTS: `NI k ob keep A` = for every `i`,
`A.observed ob` (labels `l↓`, transitions `(s, l↓, s')`) is `k`-equivalent to `A.observedKeep ob
(keep i)` (the transitions kept at `i`). There is no second definition on semantics: a semantics is
an LTS. **FNI is ORAAT with weak bisimulation, TNI is cycle-accurate with strong bisimulation**:
`View.FNI V m init := NI .weak V.F V.keep (m.oraat init)` (Definition 3) and
`View.TNI V sched m init := NI .strong V.cycle.T V.cycle.keep (m.ca sched init)` (Definition 4, `↓T`
lifted to cycles, a cycle kept at `i` when all its labels are; `View.cycle`, `keepCycle`). The other
functional properties are on ORAAT too, through `↓F`: FI (`View.FNIHat`, Milner) and FNTI
(`View.TFNI`, strong). There is no functional property on cycle-accurate and no timing property on
ORAAT. FNI with ORAAT (section 4: `semWith`, restriction, NFI by overwriting), TNI with
cycle-accurate (section 5), NI with both (section 6: `View.FullNI` = FNI ∧ TNI, `View.FullNFI` =
NFI ∧ TNI, `FullNI_iff_FullNFI`, `FullNI_of_TFNI`); low equivalence (section 7); unwinding
(section 8: FNTI on ORAAT, TNI on cycle-accurate). In file 8, at level `o`, the same with the view
of `o`: `FNI Q o m init`, `FNIHat`, `TFNI` on ORAAT and `TNI Q o sched m init` on cycle-accurate.
In file 7 the chain is the same: untainted → FNTI on ORAAT (`TaintLogic.TFNI_of_untainted`), and
TNI for a logic sound on cycle-accurate (`TaintLogic.TNI_of_untainted`). A relation that matches every transition by a
transition of the same name (`StepBisim`: rule by the same rule, call by a call of the same method
seen the same and kept) is a strong bisimulation of the cycles for every schedule
(`StepBisim.ca_isStrongEquivalence`, through file 4's front-read cycle `Cyc` and
`cycleStep_iff_cyc`), hence `TNI` (`NI_ca_of_stepBisim`, `TNI_of_stepBisim`).

**File 6.** The ephemeral register alone, plus what the propagation order needs:
`commit_of_fresh`, `read_one_write_zero`, `commit_write_zero_one`.

**File 7.** Taint propagates, in general, in the order `collect_e < e < propagate_e`, in one clock
cycle, for every step `e` (rule or method):
* `collect_e` reads on port `q` the taints of what `e` reads (sources and guard) and writes what it
  gathers on port `0` of the collect register (an ephemeral register with two ports);
* `e` computes the values and touches no taint;
* `propagate_e` reads the collect register on port `1` (so it sees `collect_e`'s write of this
  cycle), writes on port `q` the taints of the registers `e` writes (`TaintStore.writeSome`), and
  clears the collect register.

`Propagation L ι C` is the pair `collect`/`propagate`; `Propagation.cycle` and `TaintedState.cycle`
are the cycle. From a store with no pending write and an empty collect register, the cycle is the
atomic action of the transformer `Propagation.trans` (`cycle_of_fresh`, `cycle_eq_act`,
`TaintedState.cycle_of_fresh`), and every transformer is a propagation (`Propagation.ofTrans`). For
a taint logic, `TaintLogic.Ordered` gives the propagation of each rule and method (every logic has
one: `Ordered.ofTrans`); `Ordered.lts` is the tainted LTS in this order, whose reachable states hold
a reachable taint and an empty collect register (`Ordered.lts_reach`) and whose steps are those of
`taintedLTS` (`Ordered.lts_step_iff`).

Also: the general state (`TaintedState`, `TaintStore`, `TaintPair`), taints with levels
(`RegTaint.level`, `level_mono`, `lowEquiv_of_le`), the logic of a module with its tainted LTS
(`TaintLogic.taintedLTS`: the module's steps with the taint store moved by the logic's transformer;
`taintedLTS_reach`: every reachable store holds a reachable taint), sinks (`CleanAt`, `Untainted`),
pushing taint (`RegTaint.push`, `RegTaint.soundUpdate_push`, `TaintedState.push`,
`TaintedState.push_levels`), untainted → low equivalence → FNTI, and stronger → weaker
(`untainted_of_stronger`, `TFNI_of_stronger`).

**File 8.** As before, plus `FullNI`, `FullNFI`, `FullNIN`, `FullNI_iff_view`,
`FullNI_iff_FullNFI`, `FullNI_of_TFNI` at a level. The two-level view of a level is gone.

**Files 10, 11.** Contracts and µASM, unchanged except the fixes below.

**File 12.** Kept as verified up to `OKAY UNTIL HERE`. The Milner equivalence proof is now the
lemma `implSpecRel_isEquivalenceHat` (the relation is a Milner bisimulation of the two ORAAT LTSs);
`multiplier_equivalenceHat` keeps its statement, and `multiplier_equivalentVia` states it with
file 2's `LTS.EquivalentVia` (one relation, two LTSs, two idle states), with the Milner simulation
each way (`multiplier_milnerSim_impl_spec`, `multiplier_milnerSim_spec_impl`). Every step propagates
taint in the order `collect_e < e < propagate_e`: `collect_mulStep`, `collect_mulStepFast`,
`collect_put`, `collect_getA`, `collect_getV` gather the new taints of the registers the step
writes (`Collected`), `propagate_mulStep`, … write them (all `propagate`), and the transformers are
defined as `taint_mulStep t = propagate_mulStep (collect_mulStep t) t`, … (`taintRule_eq_propagate`,
`taintMethod_eq_propagate`; `taint_mulStep_eq`, … give the taints written, and the proofs use them).
As file 7's propagations (`ruleProp`, `methodProp`, `ruleProp_trans`, `methodProp_trans`), a cycle
is the step of `TaintModule` (`cycle_rule`, `cycle_method`); `TaintModuleOrdered` runs every rule
(port `0`) and method (port `1`) as one cycle with the collect register, with the steps of
`TaintModule` (`ordered_rules_iff`, `ordered_methods_iff`). The two-level
parts are gone (the `seenBy` taints and section 5.8, whose results were the n-level ones at
`L = TwoLevel`); the executable runs of section 5.9 now compute in the three-level chain `Fin 3`.
Every other property is where it was.

## Theorems

Every declaration of the previous version is still here, except the groups below, removed on
request: 1306 checked, 1164 kept under the same name, 142 removed; no duplicates, no `sorry`; 239
are new.

FNI is ORAAT with weak bisimulation and TNI cycle-accurate with strong bisimulation; the variants on
the other semantics are removed (24 declarations of the previous version): the functional
properties on cycle-accurate (file 8's `FNI_CA`, `FNIHat_CA`, `TFNI_CA`, `FNI_CA_iff_TFNI_CA`,
`FNIHat_CA_iff_TFNI_CA`; file 5's `View.cycle_FNIHat_toTFNI`, `View.cycle_FNIHat_iff_TFNI`,
`View.cycle_FNI_iff_TFNI`, `View.FNIHat.toTFNI_of_tauFree`); timing non-interference on ORAAT
(the former `TNI`, `TNIN`, `TNI_transport` of file 8 and its timing views `semT`, `semTAt`,
`semT_vis`, `semT_tau`, `semT_inv`, `semTAt_tau`, `semTAt_inv`, `semTAt_tau_rule`; `View.TFNI.toTNI`,
`TFNI.toTNI`, `TFNI.toTNI_of_retTyped`, `TFNIN.toTNIN_of_retTyped`, `RetTyped`; in file 12 the
ORAAT timing results `TNI_implOf`, `const_TNI_of_timing`, `semT_implOf`, `semTAt_implOf`,
`oraat_T_transfer`, `rule_from_one`, `implOf_retTyped`, `mult_TNI_of_TFNI`, `mult_TNIN_of_TFNIN`).
The names `taint_TNI`, `taint_TNIN`, `mult_TNI`, `mult_TNIN`, `const_TNIN`, `const_not_TNI`,
`const_not_TNIN`, `mult_not_TNI`, `mult_classification` and `mult_classificationN` hold the results
for TNI on cycle-accurate (section 5.6.1): the positive ones for every schedule, the negative ones
and the classification for the schedule `multSched` (the methods, then the rules).

Lock-step simulation (7 declarations of the previous version, removed on request): file 2's `lockSim`, `lockEquivalence`,
`simulation_of_lockSim`, `lockEquivalence.toEquivalence` (and the new `LTS.IsLockStepSimulation`,
`LTS.isStrongEquivalence_iff_lockStep`); file 4's `lockSim_iff`; file 12's `multiplier_not_lockSim`,
`multiplier_not_lockEquivalence`. Strong simulation (`LTS.IsStrongSimulation`, the one-way half of
strong bisimulation) stays. `HSContract.run_lockstep` (file 10) and `MuAsm.hw_lockstep` (file 11)
are proof lemmas about runs that step together, not this relation, and stay.

The non-interference defined a second time on semantics (35 declarations): file 5's
`Semantics.NI`, `Semantics.oraat_NI`, `Semantics.ca_NI`, the structure `ViewSemantics` with its
`FNI`, `FNIHat`, `TNI`, `TFNI`, `FNI_iff`, `TFNI_iff`, `TFNI.toFNI`, `FNI.toHat`, `TFNI.toFNIHat`,
`FNIHat_iff_TFNI_of_tauFree`, `FNI_iff_TFNI_of_tauFree`, `oraat`, `oraat_FNI`, `oraat_FNIHat`,
`oraat_TNI`, `oraat_TFNI`, `ca`, `ca_FNI`, `ca_FNIHat`, `ca_TNI`, `ca_TFNI`, `ca_FNIHat_iff_TFNI`,
`ca_FNI_iff_TFNI`; file 8's `FNIIn`, `FNIHatIn`, `TNIIn`, `TFNIIn`, `TFNIIn.toFNIIn`,
`FNIIn.toHat`, `TFNIIn.toFNIHatIn`; file 7's `TaintLogic.TFNI_in_of_untainted`. Each said that the
NI of a semantics is the NI of its LTS; the properties are now defined on the LTS directly
(`FNI`, `TNI`, `TFNI`, `FNIHat`, `View.FullNI`), and their theorems (`FNI.toHat`, `TFNI.toFNI`,
`FullNI.toNTI`, …) are proved from file 5's theorems (`View.FNI.toHat`, `NI.mono`, …).

The two-level policy (68 declarations): Removed: in file 1 `TwoLevel`, `lower` and its 11 lemmas,
`two_top_not_le_bot`; in file 3 `SecurityPolicy.seenBy` and its 10 lemmas; in file 8
`NPolicy.seenBy` and the 17 `…_seenBy` lemmas; in file 12 `Taint.seenBy`, its lemmas
(`seenBy_*`, `lower_argLevel`, `shadowReach_seenBy`, `shadowReach_lift`, `noLeak*_seenBy`,
`prodVal_seenBy`, `constVal_seenBy`) and the instances at two levels (`mult_secret_a_leaks`,
`mult_secret_b_leaks`, `const_FNI_secret_b`, `const_NFI_secret_b`, `const_TFNI_secret_b`,
`const_TNI_secret_b`, `const_not_TNI_secret_a`, `const_secret_a_rejected`,
`mult_not_FNI_multPolicy`). The general n-level theorems they instantiated remain. µASM's own
memory `Policy` (public addresses) is not this policy and stays. Moved between files (same names):

| From (old file) | To | What |
|---|---|---|
| `LTS.lean` (2) | `Semantics.lean` (4) | `Semantics`, `Semantics.TauFree`, ORAAT (`Module.oraat`, `methodTransitions`, `ruleTransitions`, `oraat_tau_iff`, `oraat_vis_iff`, `oraat_tauStar`, `Module.Real`, `Semantics.oraat`, `oraat_lts`), cycle-accurate (`RunRules`, `RunMethods`, `Module.cycle`, `cycle_step_iff`, `runRules_rules`, `runRules_tauStar`, `cycle_trace`, `Module.ca`, `ca_vis_iff`, `ca_tauFree`, `ca_trace`, `Semantics.ca`, `ca_lts`, `Semantics.ca_tauFree`), `Module.IsEquivalence`, `Module.equivalent`, `equivalent_iff`, `equivalent.mono` |
| `NonInterference.lean` (old 3) | `LTS.lean` (2) | `LTS.map`, `LTS.map_step`, `LTS.map_invariant` |
| `TaintedState.lean` (old 4) | `EphemeralRegister.lean` (6) | `EphemeralRegister` and its lemmas |
| `TaintedState.lean` (old 4) | `TaintLogic.lean` (7) | `TaintPair`, `TaintReg`, `TaintStore` and its lemmas, `TaintedState`, `TaintedStateN`, `step`, `init`, `step_levels`, `step_fresh` |
| old 3, 5, 6, 7, 8, 9, 10 | 5, 7, 8, 3, 10, 11, 12 | the whole file |

Statements that changed, as adaptations: the schedule of the cycle-accurate semantics is a
`Schedule R M` (rules and methods) instead of a `List R` (rules), in file 4 (`Module.cycle`,
`Semantics.ca`, `Module.ca` and their lemmas) and in files 5 and 8 (`View.FullNI`, `TNI`, `FullNI`,
…); `Module.cycle_step_iff` now gives `Log`. `View.FNI`, `View.FNIHat`, `View.TFNI` take a module
and an initial state (ORAAT) instead of an LTS, `View.TNI` a schedule, a module and an initial
state (cycle-accurate); file 5's `View.TFNI_of_keep`, `View.FNI_iff_restrict`, `View.FNI_iff_NFI`,
`View.TFNI_iff_unwinds`, `View.TNI_iff_unwinds`, `View.FullNI*` and file 7's
`View.TFNI_of_lowEquiv`, `View.TNI_of_lowEquiv`, `TaintLogic.TFNI_of_untainted`,
`FNI_of_untainted`, `FNIHat_of_untainted`, `TNI_of_untainted`, `TFNI_of_stronger` follow. `TNI`
(file 8) is Definition 4 (it was `TNI_CA`; `FullNI.toTNI_CA` is `FullNI.toTNI`). Label, observation and
index types are universe polymorphic (`Type*` instead of `Type`) in `Observer`, `View`, `NPolicy`,
`HiddenIdx` and the lemmas over them. The reason: Star's `Footprint` holds types, so it
and `Label M` live in `Type 1`, and every place that asked for `Type` could not take a label.

## Compilation

Checked against `lean-star` (https://github.com/VCA-EPFL/lean-star), branch `taint-tracking`: the
branch with `Star/Bluespec/Basic.lean` (`Module` with `init`, `simulation`, `equivalence`) that these
files import. Lean 4.29.0, Mathlib v4.29.0, as pinned by that branch. To avoid building all of
Mathlib, `import Mathlib` in `Star/Commute/ARS.lean` was replaced locally by
`Mathlib.Logic.Relation`, `Mathlib.Tactic.Use` and `Mathlib.Tactic.Common`; Star itself is unchanged.

* Files 1–8 and 10 compile, with the ORAAT and cycle-accurate semantics as defined (file 4), the
  generic relation and the `Relation`-based order of file 2, the
  propagation order `collect_e < e < propagate_e` of file 7, and
  without the two-level policy.
* File 12 (`Multiplier.lean`) has 3 errors left (37 before the fixes below). Steps 1–4 and the
  timing results compile with no `sorry`: `#print axioms` gives only `propext`, `Classical.choice`
  and `Quot.sound` for `multiplier_equivalence`, `multiplier_equivalenceHat`, `taint_correct`,
  `mult_not_FNI`, `mult_not_NFI`, `mult_not_FNIN`, `mult_not_NFIN`, `mult_not_FNIHat`,
  `taint_TFNI`, `taint_FNI`, `taint_FNI_mult`, `leak_of_not_FNI`, `mult_TNI`, `mult_not_TNI` and
  `mult_classification`. The 3 errors leave five declarations depending on `sorry`, none used by
  steps 1–4: `name_eq_of_projectT` (line 1727, elaboration order of `congrArg`),
  `const_equivalence` (line 3472, unsolved goals) and `impl_not_equivalenceHat_implOf`,
  `impl_not_strongEquivalence_implOf`, `impl_not_weakEquivalence_implOf` (line 3967, at the
  `TODO`).
* Fixed in file 12:
  * the file now imports `Mathlib.Tactic.Ring`, `Mathlib.Tactic.IntervalCases` and
    `Mathlib.Tactic.NormNum`, which it used (with `pow_succ`, `pow_add`, …) only through Star's
    `import Mathlib`; without them `mulInv_step` and `mulInv_done` failed;
  * `name_eq_of_projectF`: elaboration order of `congrArg`;
  * `mult_not_FNI`, `mult_not_FNIHat`: `tauStar_left` is now reached through
    `EquivalenceKind.isRel_weak` / `isRel_milner`;
  * `fixes_fix`, `fix_self`: `by cases h, rfl` swallowed the next component; `fixes_fix` also
    substituted away a variable it still used;
  * `unwind_getV`: `subst` removed `s` instead of `s₁`;
  * `taint_unwinds`: `rw` could not see `State` as `(ImplOf val).State`; it now rewrites the result
    instead of the goal.
* File 11 (`MuAsm.lean`) compiled with Lean 4.22 (with a stand-in for Star) except the five
  computations of `consistent_example1`, still unchecked; it has not been rebuilt with 4.29.

Errors found by compiling and fixed (they were in the previous version too):
* universe levels of `Label` (see above);
* `SecurityLattice.joinAll_le_iff`: `by cases h, …` swallowed the next component;
* `Module.cycle_trace`: induction on an index that was not a variable;
* `mask_arg2_inj`, `SecurityPolicy.mask_hide_ret` (file 3) and `SecurityPolicy.projectT_congr`
  (file 8): elaboration order of `eq_of_heq`/`congrArg`;
* `idx_eq_elim_canonIdx`: `Option.elim` made the index type `Option (Label M)`;
* µASM: five computed examples needed a larger instance size, and `consistent_example1` was split
  into five computations (`consistent_example1_ld_ends`, …).
