# Verification of Newman Polynomial Minima

[![Palomar Verification](https://img.shields.io/badge/Palomar_Verification-con--ron_%2B_nanoda_%2B_Comparator_passed-2ea44f)](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/51590961409) [![Repository checks](https://img.shields.io/github/actions/workflow/status/gdroguski/newman-minima/checks.yml?branch=master&label=Checks)](https://github.com/gdroguski/newman-minima/actions/workflows/checks.yml)

**Paper** · [PDF](../paper/newman_minima.pdf) · [Section 10](../paper/newman_minima.pdf#page=18) · [Repository overview](../README.md)\
**Lean 4** · [Statements](../lean-standalone/Challenge.lean) · [Proofs](../lean-standalone/Solution.lean) · [Module guide](../lean-standalone/README.md)\
**Evidence** · [Mechanical report](palomar.json) · [Kernel replay](logs/leanchecker-135.log) · [Comparator](logs/comparison.log) · [PDF review](logs/pdf.log)

---

## Overview

| What was checked | Result | Record |
| :--- | :--- | :--- |
| Palomar mechanical verification at [`df30db2`](https://github.com/gdroguski/newman-minima/commit/df30db290ac14000775de8dc1b3bef7385546f6f) | 12 declarations passed, zero errors and zero warnings | [Official run](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/51590961409) |
| Local kernel replay at the same commit | All 135 module digests and replay names match the submitted sources | [Full transcript](logs/leanchecker-135.log) |
| Module-system solution export | 56,710 declarations accepted by `con-ron --verified` | [Comparison](logs/comparison.log) |
| Original v1.0.0 release | 134 module digests and replays matched in batches | [Source audit](logs/audit.log) |
| Finite part of the five-term proof | All 23 rows of Table 1 agree with exact integer certificates | [Witness data](logs/five.log) |

## Palomar Mechanical Verification

[Palomar's public workflow](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/51590961409) checked [commit `df30db2`](https://github.com/gdroguski/newman-minima/commit/df30db290ac14000775de8dc1b3bef7385546f6f) on December 24, 2026. The mechanical report records `pass`, zero errors and zero warnings. Comparator checked all twelve targets. The Lean kernel, con-ron and NanoDa accepted the solution. This is a technical check of the specified commit. It establishes neither research priority nor peer review.

[palomar.json](palomar.json) is a local extract of the public mechanical report with the input digests, the exact declarations and the original report SHA-256. The submission commit introduces module-system support after [the v1.0.0 release](https://github.com/gdroguski/newman-minima/tree/v1.0.0). The portable source audit links these two snapshots.

## Current Lean Package

The [independent Challenge](../lean-standalone/Challenge.lean) is a statement file for [Comparator](../lean-standalone/comparator.json). It contains twelve deliberate placeholders, one per question. [Solution](../lean-standalone/Solution.lean) does not import it. Solution and its transitive project imports have no proof holes. The original proposition checks remain in [Statements](../lean-standalone/Statements.lean) and Solution.

All 135 modules compiled on Lean 4.35.0 and passed a [sequential kernel replay](logs/leanchecker-135.log). The replay log lists the exact SHA-256 digest of each Lean file in [dependency order](../lean-standalone/modules.txt). The [source inventory](logs/module-build.log) collects the SHA-256 lines from the per-module compilation logs in dependency order. [Solution axiom reports](logs/module-solution.log) and [Challenge warnings](logs/module-challenge.log) are separate. [The source audit](audit.py) checks imports, module headers, file bounds, targets and digests. It reverses the documented [visibility changes](module_port.py) to compare the original sources to the v1.0.0 replay transcripts.

The [local comparison](logs/comparison.log) checks the twelve public results in the module-system edition. The transitive export for this selection contained 56,710 declarations. It passed `con-ron --verified` and Comparator with NanoDa and the Lean kernel. The local run used trusted project sources on macOS, where the Linux sandbox was disabled. The warning is preserved verbatim. This local result is distinct from any official registry verification.

---

## Archived v1.0.0 Release

The following records refer to the [published release](https://github.com/gdroguski/newman-minima/tree/v1.0.0). Their original path names refer to that snapshot.

The [toolchain and Lake configuration check](logs/toolchain.log) records Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, with Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The release contains 134 Lean modules. [The audit](logs/audit.log) checks the source digests, local imports, replay coverage and the public theorem names in the combined export. It also checks the manuscript table against all 23 exact certificates.

| Evidence | What it covers |
|---|---|
| [Core logs](logs/core/) | 121 unchanged modules compiled and replayed during development in multiple batches, with SHA-256 digests |
| [Five-term run](logs/five-lean.log) | Fresh compilation and kernel replay of 11 modules with `Five.` import paths |
| [Public statements and proofs](logs/solution.log) | Fresh compilation and replay of `Challenge` and `Solution`, with 12 axiom reports |
| [Combined export](logs/export.log) | Fresh export of 20 named proofs, including all 12 public results, and their transitive dependencies |
| [Source and record audit](audit.py) | Checks the stored evidence offline. This is separate from performing a new Lean build. |

The release run reused the compiled core modules built from the matching sources. There was no second single uninterrupted rebuild of all 134 files. Earlier transcripts preserve some historical script names and intermediate conditional results. In [one early batch](logs/core/finite/fourier-first.log), `Endpoint` hit a 5,000 MB limit after three successful module replays. The [successful retry](logs/core/finite/endpoint.log) used a higher cap. This failure is retained to make the accounting transparent. The four upstream `Flat` modules have compatibility or style warnings. The sequential script treats warnings as errors for the other proof modules.

### Axioms and Proof Export

Every public result reports only `propext`, `Classical.choice` and `Quot.sound`. A lexical scan of all project modules also checks for `sorry`, `admit`, `native_decide` and additional axiom declarations. The Lean proof terms and their independent recheck provide the substantive evidence.

[check-export.sh](../lean-standalone/check-export.sh) streams the declarations from `leanexport Solution` through [audit_export.py](../lean-standalone/audit_export.py) into `con-ron --verified --jobs=1`. The audit requires one theorem record with both a type and a proof body for every selected name and rejects additional axiom records. Quotient primitives have a separate record type. The combined checker accepted **56,759 declarations** in an export of 8,480,532 records. Expression nodes account for much of the difference. Only the transcript and stream digest are stored. The selected closure need not contain every unused auxiliary lemma.

---

## Reproducing the Verification

From the repository root, the quick check uses only Python 3.11 or newer and Bash.

```sh
bash verification/check.sh
```

For the full sequential build with an already populated, matching package directory, use

```sh
bash lean-standalone/verify.sh /absolute/path/to/.lake/packages
```

Alternatively, in a fresh checkout use Elan with the pinned toolchain and let Lake download the dependencies. These commands require network access on the first run.

```sh
cd lean-standalone
lake exe cache get
bash verify.sh
```

The script checks the toolchain and verifies the Mathlib revision when Git metadata is available. It builds project modules in a fresh temporary directory, prints that directory, and calls `leanchecker --verbose` for each module before running the combined export. The compiler uses at most two threads per invocation and a 6,200 MB Lean memory setting. The memory flag applies to the compiler, and the independent checker is a separate process. The script reads package build products and leaves the new project build directory available for inspection.

The present sequential script includes the standalone Challenge, for which the expected placeholder warnings are allowed. Its final export uses Solution. To compare the independent statement and solution on a trusted local machine run `bash compare-local.sh --trusted-local` in `lean-standalone`. After an ordinary Lake build one may instead repeat only the final export with `lake env bash check-export.sh` from `lean-standalone`.

## Arithmetic and Examples

- [five/check.py](five/check.py) runs two enumerations and compares the generated cases to [Five/Cases.lean](../lean-standalone/Five/Cases.lean). The unrestricted argument uses the 23-row list. The separate 359-case computation and sampling through modulus 101 are diagnostic. [Transcript](logs/five.log)
- [five/positive.py](five/positive.py) and [five/extras.py](five/extras.py) reconstruct the interval and global positivity certificates. [Interval log](logs/five_positive.log) · [Global log](logs/five_extras.log)
- [nineteen.py](nineteen.py) checks an auxiliary nineteen-term certificate used in the development. The historical source comment calls this generator `six.py`. [Transcript](logs/nineteen.log)
- [checks.py](checks.py), [stress.py](stress.py) and [profile_check.py](profile_check.py) test seed, congruence, placement and stationary identities on examples. The universal claims are proved in Lean. [Seed tests](logs/checks.log) · [Placement tests](logs/stress.log) · [Profile tests](logs/profile_check.log)
- [PORT.md](PORT.md) documents the signed-polynomial source and the optional upstream comparison.

## Typesetting and PDF Review

The paper uses `amsart` and Latin Modern Math with Unicode support. Tectonic 0.17.0 ran twice offline with `SOURCE_DATE_EPOCH` set to the manuscript date. The two PDFs had the same SHA-256 digest. The [typesetting log](logs/typesetting.log) replaces temporary directory names by `<build>`. There were no missing glyphs, unresolved references, undefined citations or overfull or underfull boxes.

```sh
bash paper/build.sh
# Once the TeX resources are cached
bash paper/build.sh --offline
python3 verification/check_pdf.py
```

The last command needs Poppler utilities, `pypdf` and `pdfplumber`. The [PDF log](logs/pdf.log) records the source and artifact hashes, page numbering, text bounds, embedded fonts, bookmarks, reference count and internal destinations. Every page was also rendered with Poppler and inspected, with extra attention to the title, displayed equations, witness table, final proof map and bibliography. The link check validates internal destinations and HTTPS syntax. It does not certify external server availability.

A successful formal check applies to the Lean statements. It gives no independent certification of priority, the manuscript's prose or bibliographic interpretations.

## Snapshot Integrity

[SHA256SUMS](../SHA256SUMS) covers all files in this snapshot except itself and local Git internals. Verify with `shasum -a 256 -c SHA256SUMS` from the repository root. Rebuilding the document with different TeX resources can change its digest. The [quick workflow](../.github/workflows/checks.yml) verifies the package records. The [optional Palomar workflow](../.github/workflows/palomar-preflight.yml) invokes the pinned mechanical preflight separately. Official submission uses the Palomar portal.
