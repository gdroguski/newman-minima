# Lean 4 Verification of Newman Polynomial Minima

[![Lean](https://img.shields.io/badge/Lean-4.35.0-355070)](lean-toolchain) [![Mathlib](https://img.shields.io/badge/Mathlib-v4.35.0-355070)](lake-manifest.json) [![Palomar Verification](https://img.shields.io/badge/Palomar_Verification-con--ron_%2B_nanoda_%2B_Comparator_passed-2ea44f)](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/51590961409)

**Paper** · [Newman polynomials with nearly maximal minimum modulus](../paper/newman_minima.pdf) · [Zenodo PDF edition](https://doi.org/10.5281/zenodo.25601684)\
**Proofs** · [Challenge](Challenge.lean) · [Solution](Solution.lean) · [Comparator configuration](comparator.json) · [Formalization metadata](formalization.yaml)\
**Verification** · [Palomar run](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/51590961409) · [135 module replays](../verification/logs/leanchecker-135.log) · [Axiom lists](../verification/logs/module-solution.log) · [Repository overview](../README.md)

---

## Overview

All twelve public results in the namespace `NewmanMinima` are unconditional. They include the sharp limit, linear degree at each fixed accuracy, the exact degree criterion, equality and attainment for real frequencies, and the five-term maximum.

The main theorem [`linear_degree`](Solution.lean#L15-L34) chooses the degree multiplier before the length and chooses the support before the point on the unit circle. The [degree criterion](Solution.lean#L54-L61) allows any function on natural numbers. The [five-term theorem](Solution.lean#L104-L110) gives a root of unity where two terms cancel.

## Build

The package uses Lean `4.35.0` and [Mathlib at commit `56a0058`](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679). With [Elan](https://github.com/leanprover/elan) and Git installed, run the following in `lean-standalone/`.

```bash
lake exe cache get
lake build Challenge Solution
```

For the sequential build and kernel replay, use `bash verify.sh` after the dependencies are present. To reuse an existing matching package tree use `bash verify.sh /path/to/.lake/packages`. The [script](verify.sh) uses a separate output directory and checks each module before exporting the selected proofs.

---

## What Lean Checks

| File | Role |
| :--- | :--- |
| [`Challenge.lean`](Challenge.lean) | Twelve Mathlib statements for Comparator. This file alone contains intentional `sorry` placeholders. |
| [`Solution.lean`](Solution.lean) | Twelve proofs independent of the Challenge, with [standard axioms only](../verification/logs/module-solution.log). |
| [`Statements.lean`](Statements.lean) | The proposition definitions from the original release, also checked by `example` declarations in Solution. |
| [`theorems.txt`](theorems.txt) | The twelve public names selected by [`comparator.json`](comparator.json). |

[Palomar’s mechanical check](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/51590961409) passed at [`df30db2`](https://github.com/gdroguski/newman-minima/tree/df30db290ac14000775de8dc1b3bef7385546f6f/lean-standalone). [Section 10](../paper/newman_minima.pdf#page=18) describes the earlier [v1.0.0 snapshot](https://github.com/gdroguski/newman-minima/tree/v1.0.0/lean-standalone). The [module conversion](../verification/module_port.py) preserves its proof bodies. See the [verification record](../verification/README.md) for the exact correspondence.

The [source metadata](formalization.yaml) credits Zhong and Chen for the finite degree inequality formalized in [`finite_obstruction`](Solution.lean#L63-L70). See [the comparison of the two formulations](../RELATED.md#the-finite-degree-inequality).

## Dependency Map

| Mathematical step | Files to start with |
|---|---|
| Attainment, integer approximation, and dominant supports | [General](General.lean), [Algorithm](Algorithm.lean), [Growth](Growth.lean), [ArcOptimum](ArcOptimum.lean) |
| The cosine seed | [SeedBuild](SeedBuild.lean), [SeedEnergy](SeedEnergy.lean), [SeedLimit](SeedLimit.lean) |
| Placement and arithmetic phases | [Congruences](Congruences.lean), [Slots](Slots.lean), [Width](Width.lean), [Allocation](Allocation.lean), [CyclicFlat](CyclicFlat.lean), [Waves](Waves.lean) |
| Stationary phase and the exterior estimate | [ArcFresnel](ArcFresnel.lean), [ArcStationary](ArcStationary.lean), [ArcIBP](ArcIBP.lean), [ArcRealize](ArcRealize.lean) |
| The main arcs, gap construction and projection | [ArcTile](ArcTile.lean), [ArcGap](ArcGap.lean), [ArcChain](ArcChain.lean), [ArcCircle](ArcCircle.lean), [ArcClose](ArcClose.lean), [CircleTail](CircleTail.lean) |
| Discrepancy, coefficient defect and rounding | [VerifiedColor](VerifiedColor.lean), [CoefficientEnergy](CoefficientEnergy.lean), [Rare](Rare.lean), [RoundingLimit](RoundingLimit.lean), [OptimalRatio](OptimalRatio.lean) |
| Prescribed support size and degree | [BiasLaw](BiasLaw.lean), [LinearScales](LinearScales.lean), [LinearTransfer](LinearTransfer.lean), [DegreeObstruction](DegreeObstruction.lean), [DegreeLimit](DegreeLimit.lean) |
| Discharge of the remaining hypotheses | [Packing](Packing.lean), [ArcBounds](ArcBounds.lean), [Endpoint](Endpoint.lean), [SharpNewman](SharpNewman.lean) |
| The five-term theorem | [Cyclic](Five/Cyclic.lean), [Reduction](Five/Reduction.lean), [Finite](Five/Finite.lean), [Cases](Five/Cases.lean), [Integer](Five/Integer.lean), [Newman](Five/Newman.lean), [Extras](Five/Extras.lean) |

The order in [modules.txt](modules.txt) is a topological ordering of all project modules. The `Five.` prefix distinguishes the short-length package from the general theory. The original namespaces of its theorems are preserved.

Some internal files state implications. For example, [Endpoint](Endpoint.lean) takes `ArcBounds`, [ArcClose](ArcClose.lean) proves `NewmanGeneral.Osc.arc_bounds`, and [SharpNewman](SharpNewman.lean) applies the former to the latter. The public theorems discharge the wave, discrepancy and coloring hypotheses. The [signed formalization](../verification/PORT.md) is shipped as proof source.

---

## Comparator

For a trusted local checkout on macOS, run `bash compare-local.sh --trusted-local` in this directory. The [script](compare-local.sh) exports the Challenge and Solution separately. It checks Solution with `con-ron --verified` and invokes Comparator with the Lean kernel and NanoDa. The [local transcript](../verification/logs/comparison.log) preserves the warning about the disabled Linux sandbox.

The [Palomar workflow](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/51590961409) checked the public commit in its own verification environment. The full [verification guide](../verification/README.md) includes the supported tools, resource settings and release transcripts.
