# Lean 4 proof package

[Statement file](Challenge.lean) · [Proof entry point](Solution.lean) · [Formalization metadata](formalization.yaml) · [Reproduction and logs](../verification/README.md) · [Companion paper](../paper/newman_minima.pdf)

## What is proved

The public namespace is `NewmanMinima`. The 12 declarations in [theorems.txt](theorems.txt) include an eventual **linear degree bound** for every fixed constant below one. In `linear_degree` the support is chosen after the length and before the circle point. The proof of `degree_criterion` allows an arbitrary function on natural numbers. The proof of `same_maximum` gives a greatest element in both formulations for every length.

[Challenge.lean](Challenge.lean) imports only `Mathlib.Analysis.SpecialFunctions.Complex.Arg`. It uses proposition definitions rather than unproved theorem stubs. Each public theorem in [Solution.lean](Solution.lean) has a type written out in ordinary Mathlib notation. An adjacent `example` checks it against the separately defined proposition. The file prints the axioms of every public theorem. No external comparator result is claimed.

## Dependency map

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

Some internal files state implications. For example, [Endpoint](Endpoint.lean) takes `ArcBounds`, [ArcClose](ArcClose.lean) proves `NewmanGeneral.Osc.arc_bounds`, and [SharpNewman](SharpNewman.lean) applies the former to the latter. The public theorems expose no synthetic wave, discrepancy, or coloring hypothesis. The [signed formalization](../verification/PORT.md) is shipped as proof source.

## Building

This directory contains a Lake package pinned to Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. In a new checkout with Elan and Git available, prepare the dependencies with `lake exe cache get`. To build the public library with Lake use `lake build Solution`. The memory-conscious verification route is [verify.sh](verify.sh), which uses the installed dependencies and a separate output directory. The supplied run record uses the latter style of direct Lean invocation, in batches.

```sh
# From lean-standalone, after the dependencies are present
bash verify.sh
# Or point directly to an existing matching package tree
bash verify.sh /path/to/.lake/packages
```

The replay needs `leanchecker`, `leanexport` and `con-ron` from the Lean toolchain, Python 3 and `shasum`. See the [verification notes](../verification/README.md) for what the independent proof export covers.
