/-
  Q-CDTT — graded directed type theory.

  * `Bidegree`       — bidegrees, shift, mass, `deltaMin`
  * `Syntax`         — terms, including Hom cells, `transport`, `dirJ`, `Step`, `RedWitness`
  * `Typing`         — closed fragment `HasType` (no dependent motives); kept as a sub-fragment and as the base of the legacy cube modules
  * `DTyping`        — `DHasType`, dependent core, open cubes, and open Hom rules
  * `DSubstLemmas`   — commutations for the dependent substitution proof
  * `DSubst`         — dependent substitution (`dsubst_typing_open_at`)
  * `ParallelSubst`  — graded open substitution
  * `Reduction`      — mass, Lyapunov, confluence, subject migration
  * `DReduction`     — dependent subject migration (β, transport, dirJ)
  * `DReductionRules` — dependent SM: app congruence, let, iBeta, comp/inv/whisker
  * `DExamples`      — dependent-motive transport and `dirJ`
  * `DStress`        — T1 / T2 / T3, nested ticks, open redex, Hom layer in `DHasType`
  * `DStressCubes`   — T1 diamond as `DTermCube`, internal cubes, Kan fill, reification
  * `DInternalInterval`, `DDirectedCubical`, `DDerived`, `DCategory` — dependent cube/derived/model layer
  * `DirectedCubical`, `InternalInterval` — phase cubes and the internal interval
  * `DerivedCells`   — Kan fill, reification, degree-level coherence
  * `Examples`       — stress tests T1 / T2 / T3
  * `Category`       — `CellEq` and the closed fragment `ClosedSyntacticModel` (the dependent one is `QCDTT_SyntacticModel` in `DCategory`)
  * `DReductionCong` — SM for the remaining congruences; multi-step `BSteps` (length ≤ d⁺, budget, mass)
  * `DInversion`     — zero-witness, iLam inversion, tick-spine stripping, icube2 bounds, vertex formula (iv), tensor-atomic witness
  * `DStressMore`    — T2 CbV chain typed in `DHasType`, general T3 cancellation
  * `Limits/*`       — machine-checked boundaries: stuck positive normal forms, backward cells, SM counterexamples, iCube2 untypeability
  * `DWeakenAt`, `DWeakenMain` — mid-context zero-weakening (`weakenAt`, all 27 `DHasType` constructors) and lam-body inversion (`lam_inversion`)
  * `DSMRedex` — redex subject migration (paper `thm:sm-typing` (i)): `app_inv_gen`, `DHasType.redex_subject_migration` (`r ≥ 1`, `Δ₀ = 0`), `DHasType.redex_subject_migration_zero` (`r = 0`, unconditional)
  * `DTypeForm` — type formation `DIsType` (universe levels, `def:pi-level`, `Hom-Type`, `I-Path-Type`): scoping, inversion, weakening/substitution stability, typed unitors from `Hom-Type`, `DHasType.no_self_app` (`lem:no-omega`)
  * `DGpsModel` — `def:aux-gps-model` / `thm:gps` over `DHasType`: (D1)–(D6) carrier, (5a)/(5b) `CellEq` closures, `GPSModel` / `gpsModel`
  * `ArgonCounterex` — stub; the refl-insulation statement is not recorded in this tree
-/
import LeanProof.QCDTT.Bidegree
import LeanProof.QCDTT.Syntax
import LeanProof.QCDTT.Scoped
import LeanProof.QCDTT.Typing
import LeanProof.QCDTT.DTyping
import LeanProof.QCDTT.DSubstLemmas
import LeanProof.QCDTT.DSubst
import LeanProof.QCDTT.ParallelSubst
import LeanProof.QCDTT.Reduction
import LeanProof.QCDTT.DReduction
import LeanProof.QCDTT.DReductionRules
import LeanProof.QCDTT.DExamples
import LeanProof.QCDTT.DStress
import LeanProof.QCDTT.DInternalInterval
import LeanProof.QCDTT.DDirectedCubical
import LeanProof.QCDTT.DDerived
import LeanProof.QCDTT.DCategory
import LeanProof.QCDTT.DStressCubes
import LeanProof.QCDTT.DirectedCubical
import LeanProof.QCDTT.InternalInterval
import LeanProof.QCDTT.Examples
import LeanProof.QCDTT.Category
import LeanProof.QCDTT.DerivedCells
import LeanProof.QCDTT.ArgonCounterex
import LeanProof.QCDTT.DReductionCong
import LeanProof.QCDTT.DInversion
import LeanProof.QCDTT.DStressMore
import LeanProof.QCDTT.Limits.StuckAndBackward
import LeanProof.QCDTT.Limits.SmBoundary
import LeanProof.QCDTT.Limits.ICube2AndNF
import LeanProof.QCDTT.Limits.ReifyAndKan
import LeanProof.QCDTT.Limits.GpsEndpoints
import LeanProof.QCDTT.Limits.BidegreeFacts
import LeanProof.QCDTT.DWeakenAt
import LeanProof.QCDTT.DWeakenMain
import LeanProof.QCDTT.DSMRedex
import LeanProof.QCDTT.DTypeForm
import LeanProof.QCDTT.DGpsModel
