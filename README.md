# Q-CDTT (Lean 4 Mechanisation)

Lean 4 formalisation accompanying the paper:

> **Quantitative Conjugate Directed Type Theory with Internal Directed Cubical Syntax and Graded Confluence**  
> Buğra Acemoğlu (2026)

The formalisation is written in pure Lean 4 (zero external dependencies, zero `sorry`, zero custom axioms; 46 files, ~23,200 lines, 1,127 theorems and lemmas).

## Building

Requires [elan](https://github.com/leanprover/elan) with the toolchain specified in `lean-toolchain` (`leanprover/lean4:v4.34.1`).

```bash
lake build
```

Because the project has no external dependencies (including no Mathlib dependency), a clean build compiles directly from source.

## Module Overview

| Paper Section / Topic | Lean Modules (`LeanProof/QCDTT/`) |
|---|---|
| Sec. 2: Bidegree arithmetic, shift laws, `r̂`, `Δ_β`, `Δ_min` | `Bidegree.lean` |
| Sec. 3.1–3.3: Syntax, scoping, typing, dependent type formation (`DIsType`, `no_self_app`) | `Syntax.lean`, `Scoped.lean`, `Typing.lean`, `DTyping.lean`, `DTypeForm.lean` |
| Sec. 3.4: Internal directed cubical syntax, Kan fill, internal interval, Directed FunExt | `DirectedCubical.lean`, `DDirectedCubical.lean`, `InternalInterval.lean`, `DInternalInterval.lean`, `DerivedCells.lean`, `DDerived.lean` |
| Sec. 5.1: Weakening, graded telescope substitution, inversion, subject migration | `DWeakenAt.lean`, `DWeakenMain.lean`, `DSubstLemmas.lean`, `DSubst.lean`, `ParallelSubst.lean`, `DInversion.lean`, `DReduction.lean`, `DReductionRules.lean`, `DReductionCong.lean`, `DSMRedex.lean` |
| Sec. 5.2–5.3: Mass conservation, Lyapunov potential, strong normalisation, bidegree confluence | `Reduction.lean`, `DReductionCong.lean` |
| Sec. 5.6: Cell equivalence and 0-anchored GPS/DHTT syntactic telemetry model | `Category.lean`, `DCategory.lean`, `DGpsModel.lean` |
| Sec. 6: Stress tests (T1 duplication, T2 erasure, T3 k=4 groupoid collapse) | `Examples.lean`, `DExamples.lean`, `DStress.lean`, `DStressCubes.lean`, `DStressMore.lean` |
| Machine-checked boundary results & counterexamples (stuck positive normal forms, SM boundary, untypeability of nested `iLam` 2-cubes) | `Limits/StuckAndBackward.lean`, `Limits/SmBoundary.lean`, `Limits/ICube2AndNF.lean`, `Limits/ReifyAndKan.lean`, `Limits/GpsEndpoints.lean`, `Limits/BidegreeFacts.lean` |
| Additional gap checks and top-level import | `Gap/*.lean`, `GapAll.lean`, `LeanProof/QCDTT.lean` |

## License

MIT License (see `LICENSE`).
