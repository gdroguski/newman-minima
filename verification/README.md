# Verification record

[Public statements](../lean-standalone/Challenge.lean) · [Proofs](../lean-standalone/Solution.lean) · [Axiom lists](logs/solution.log) · [Export](logs/export.log) · [PDF checks](logs/pdf.log)

## Evidence in this edition

The [toolchain and Lake configuration check](logs/toolchain.log) records Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, with Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The public package has 134 Lean modules. [The audit](logs/audit.log) checks the source digests, local imports, replay coverage and the public theorem names in the combined export. It also checks the manuscript table against all 23 exact certificates.

| Evidence | What it covers |
|---|---|
| [Core logs](logs/core/) | 121 unchanged modules compiled and replayed during development in multiple batches, with SHA-256 digests |
| [Five-term run](logs/five-lean.log) | Fresh compilation and kernel replay of 11 modules with `Five.` import paths |
| [Public statements and proofs](logs/solution.log) | Fresh compilation and replay of `Challenge` and `Solution`, with 12 axiom reports |
| [Combined export](logs/export.log) | Fresh export of 20 named proofs, including all 12 public results, and their transitive dependencies |
| [Source and record audit](audit.py) | Checks the stored evidence offline. This is separate from performing a new Lean build. |

The combined run reused the compiled core modules built from the matching sources. There was no second single uninterrupted rebuild of all 134 files. Earlier transcripts preserve some historical script names and intermediate conditional results. In [one early batch](logs/core/finite/fourier-first.log), `Endpoint` hit a 5,000 MB limit after three successful module replays. The [successful retry](logs/core/finite/endpoint.log) used a higher cap. This failure is retained to make the accounting transparent. The four upstream `Flat` modules have compatibility or style warnings. The local proof modules use warnings as errors in the sequential script.

### Axioms and proof export

Every public result reports only `propext`, `Classical.choice` and `Quot.sound`. A lexical scan of all project modules also checks for `sorry`, `admit`, `native_decide` and additional axiom declarations. The Lean proof terms and their independent recheck provide the substantive evidence.

[check-export.sh](../lean-standalone/check-export.sh) streams the declarations from `leanexport Solution` through [audit_export.py](../lean-standalone/audit_export.py) into `con-ron --verified --jobs=1`. The audit requires one theorem record with both a type and a proof body for every selected name and rejects additional axiom records. Quotient primitives have a separate record type. The combined checker accepted **56,759 declarations** in an export of 8,480,532 records. Expression nodes account for much of the difference. Only the transcript and stream digest are stored. The selected closure need not contain every unused auxiliary lemma.

## Reproduce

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

After an ordinary Lake build one may instead repeat only the final export with `lake env bash check-export.sh` from `lean-standalone`.

## Arithmetic and examples

- [five/check.py](five/check.py) runs two enumerations and compares the generated cases to [Five/Cases.lean](../lean-standalone/Five/Cases.lean). The unrestricted argument uses the 23-row list. The separate 359-case computation and sampling through modulus 101 are diagnostic. [Transcript](logs/five.log)
- [five/positive.py](five/positive.py) and [five/extras.py](five/extras.py) reconstruct the interval and global positivity certificates. [Interval log](logs/five_positive.log) · [Global log](logs/five_extras.log)
- [nineteen.py](nineteen.py) checks an auxiliary nineteen-term certificate used in the development. The historical source comment calls this generator `six.py`. [Transcript](logs/nineteen.log)
- [checks.py](checks.py), [stress.py](stress.py) and [profile_check.py](profile_check.py) test seed, congruence, placement and stationary identities on examples. The universal claims are proved in Lean. [Seed tests](logs/checks.log) · [Placement tests](logs/stress.log) · [Profile tests](logs/profile_check.log)
- [PORT.md](PORT.md) documents the signed-polynomial source and the optional upstream comparison.

## Typesetting and PDF review

The paper uses `amsart` and Latin Modern Math with Unicode support. Tectonic 0.17.0 ran twice offline with `SOURCE_DATE_EPOCH` set to the manuscript date. The two PDFs had the same SHA-256 digest. The [typesetting log](logs/typesetting.log) replaces temporary directory names by `<build>`. There were no missing glyphs, unresolved references, undefined citations or overfull or underfull boxes.

```sh
bash paper/build.sh
# Once the TeX resources are cached
bash paper/build.sh --offline
python3 verification/check_pdf.py
```

The last command needs Poppler utilities, `pypdf` and `pdfplumber`. The [PDF log](logs/pdf.log) records the source and artifact hashes, page numbering, text bounds, embedded fonts, bookmarks, reference count and internal destinations. Every page was also rendered with Poppler and inspected, with extra attention to the title, displayed equations, witness table, final proof map and bibliography. The link check validates internal destinations and HTTPS syntax. It does not certify external server availability.

A successful formal check applies to the Lean statements. It gives no independent certification of priority, the manuscript's prose or bibliographic interpretations.

## Snapshot integrity

[SHA256SUMS](../SHA256SUMS) covers all files in this snapshot except itself and local Git internals. Verify with `shasum -a 256 -c SHA256SUMS` from the repository root. Rebuilding the document with different TeX resources can change its digest. The local manual workflow definition runs only the quick checks and checksums when invoked. It does not submit to a registry.
