# Newman Polynomials with Nearly Maximal Minimum Modulus

[![DOI](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.25601626-007ec6)](https://doi.org/10.5281/zenodo.25601626) [![ORCID](https://img.shields.io/badge/ORCID-0009--0005--8544--3373-A6CE39?logo=orcid&logoColor=white)](https://orcid.org/0009-0005-8544-3373) [![Palomar Verification](https://img.shields.io/badge/Palomar_Verification-con--ron_%2B_nanoda_%2B_Comparator_passed-2ea44f)](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/51590961409)

**Author** · Grzegorz Roguski ([ORCID `0009-0005-8544-3373`](https://orcid.org/0009-0005-8544-3373) · [`g.d.roguski@gmail.com`](mailto:g.d.roguski@gmail.com))\
**Paper** · [`paper/newman_minima.pdf`](paper/newman_minima.pdf) ([LaTeX source](paper/newman_minima.tex)) · [Release v1.0.0](https://github.com/gdroguski/newman-minima/releases/tag/v1.0.0) · [Zenodo PDF edition](https://doi.org/10.5281/zenodo.25601684)\
**Lean 4 Formalization** · [`lean-standalone/`](lean-standalone/) (Mathlib v4.35.0) · [Palomar run](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/51590961409) · [Proof scope](#what-lean-checks) · [Reproduce](#reproducing-the-verification)

---

## Overview

Rudolfer and Hayman asked how large a sum of $n$ exponentials with distinct real frequencies can stay for **every** real phase. The question appears as [Problem 7.33 in Hayman and Lingham](https://arxiv.org/pdf/1809.07200#page=171). The same optimum is attained by a Newman polynomial, a sum of distinct nonnegative integer powers of $z$ with all coefficients equal to one.

For an $n$-element set $A$ of nonnegative integers, write $P_A(z)=\sum_{j\in A} z^j$. The main result is

$$
\mu(n)=\max_{\lvert A\rvert=n}\ \min_{\lvert z\rvert=1}\lvert P_A(z)\rvert,
\qquad \boxed{\displaystyle\lim_{n\to\infty}\frac{\mu(n)}{\sqrt n}=1}.
$$

Orthogonality gives a mean square of $n$, so $\sqrt n$ is the largest possible scale. **Every fixed fraction of this bound below one is attainable at every sufficiently large length.** More precisely, for each $0<c<1$ there is an integer $C_c$ such that one can choose exactly $n$ exponents in $[0,C_c n]$ and have $\lvert P_A(z)\rvert\ge c\sqrt n$ on the entire circle.

The degree multiplier must grow as $c$ approaches one. A degree bound $D(n)$ allows all such fixed constants eventually if and only if $D(n)/n\to\infty$. A separate finite argument gives **$\mu(5)=1$**.

---

## Summary of Main Results

| Reference | Result | Lean 4 status |
| :--- | :--- | :--- |
| [Theorem 1.1](paper/newman_minima.pdf#page=1) | Sharp constant one, exact term count and a linear degree bound at each fixed accuracy | [Proved](lean-standalone/Solution.lean#L15-L52) |
| [Corollary 1.2](paper/newman_minima.pdf#page=1) | Necessary and sufficient growth of the degree budget, with no monotonicity assumption | [Proved](lean-standalone/Solution.lean#L54-L70) |
| [Proposition 2.1](paper/newman_minima.pdf#page=3) | Equality and attainment of the integer and real-frequency maxima at every length | [Proved](lean-standalone/Solution.lean#L81-L102) |
| [Theorem 1.3](paper/newman_minima.pdf#page=15) | A root of unity where two of five terms cancel and the sum has modulus at most one | [Proved](lean-standalone/Solution.lean#L104-L134) |

The five-term example $1+z+z^2+z^6+z^9$ has minimum one only at $z=-1$. The upper bound applies to **all** five-element supports. [Table 1](paper/newman_minima.pdf#page=17) lists the 23 witnesses needed after the unrestricted reduction.

### The Construction in Five Steps

1. **Choose two coefficient values.** The values $-1$ and $2q-1$ in proportions $1-1/(2q)$ and $1/(2q)$ give mean zero and variance $2q-1$. The resulting target constant $\sqrt{1-1/(2q)}$ tends to one. [Section 3](paper/newman_minima.pdf#page=3)
2. **Place the arcs.** A second-moment argument finds separated sites for the frequencies of a bounded cosine polynomial. Each site can be reused a controlled number of times. [Section 4](paper/newman_minima.pdf#page=5)
3. **Match the phases.** A common quadratic phase turns a finite Fourier expansion into an exact identity at the required integer samples. [Section 5](paper/newman_minima.pdf#page=6)
4. **Control the whole circle.** Uniform stationary phase handles the endpoints of the arcs. The gaps are arranged so at most one can contribute a large error at any frequency. [Section 6](paper/newman_minima.pdf#page=7)
5. **Obtain exactly $n$ ones.** Discrepancy rounding gives the two prescribed values. A tapered background, an imaginary correction and a final count adjustment produce a Newman polynomial within the degree bound. [Sections 7–8](paper/newman_minima.pdf#page=11)

### Related Work

[Zhong and Chen, Theorem 1.1](https://github.com/ChenDuan01/newman-polynomials/releases/tag/v1.0.0) give a fixed positive square-root lower constant. Our Lean theorem [`finite_obstruction`](lean-standalone/Solution.lean#L63-L70) formalizes the unconditional degree inequality in their [proof of Corollary 3.1, p. 5](https://raw.githubusercontent.com/ChenDuan01/newman-polynomials/4688154e4088ac07c3680a85bced13330aa54e02/Newman-EN.pdf#page=5). In our notation this gives $n-1\le d(1-c^2)$ when the degree is at most $d$ and the minimum is at least $c\sqrt n$ with $c\ge0$. This is the necessary direction of the degree criterion. The construction above proves sufficiency.

A [draft curated by Paata Ivanisvili](https://paatai.github.io/ai-proofs/bourgain-l1-exponential-sums/bourgain_negative_answer.pdf) gives the sharp average-modulus asymptotic and the same asymmetric cosine recursion after rescaling. The result here controls the **minimum** for every fixed $c<1$. See [Related Work and Scope](RELATED.md) for the five-term literature, the sources of the construction and the limits of the priority assessment.

---

## What Lean Checks

[![Lean](https://img.shields.io/badge/Lean-4.35.0-355070)](lean-standalone/lean-toolchain) [![Mathlib](https://img.shields.io/badge/Mathlib-v4.35.0-355070)](lean-standalone/lake-manifest.json) [![Repository checks](https://img.shields.io/github/actions/workflow/status/gdroguski/newman-minima/checks.yml?branch=master&label=Checks)](https://github.com/gdroguski/newman-minima/actions/workflows/checks.yml)

**All 12 public results have unconditional proofs.** The [Comparator challenge](lean-standalone/Challenge.lean) contains the twelve questions in standard Mathlib notation. Only this file uses intentional `sorry` placeholders. The independent [solution](lean-standalone/Solution.lean) never imports it. The entire solution uses only `propext`, `Classical.choice` and `Quot.sound`, with zero proof holes, custom axioms or `native_decide` calls.

| Check | Evidence |
| :--- | :--- |
| Palomar mechanical verification of the twelve statements at [`df30db2`](https://github.com/gdroguski/newman-minima/commit/df30db290ac14000775de8dc1b3bef7385546f6f) | [Passed workflow](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/51590961409) · [Report summary](verification/palomar.json) |
| Lean, `con-ron` and NanoDa on the solution, with Comparator checking the statement types | [Local comparison](verification/logs/comparison.log) · [Axiom lists](verification/logs/module-solution.log) |
| Local kernel replay of all 135 modules in the submitted revision | [`leanchecker` transcript](verification/logs/leanchecker-135.log) |
| Exact arithmetic and manuscript certificates | [Five-term witnesses](verification/logs/five.log) · [Source audit](verification/logs/audit.log) · [PDF checks](verification/logs/pdf.log) |

The Palomar badge links to the mechanical check of the pinned commit. The repository checks badge covers recorded proof evidence, exact arithmetic and file checksums. [Section 10](paper/newman_minima.pdf#page=18) explains the differences between the written and formal arguments.

### Key Lean Declarations

All twelve declarations are in the namespace `NewmanMinima`. The links go to the corresponding proofs in [`Solution.lean`](lean-standalone/Solution.lean).

| Mathematical claim | Declarations |
| :--- | :--- |
| Linear degree, sharp limit and exact length | [`linear_degree`](lean-standalone/Solution.lean#L15) · [`newman_limit`](lean-standalone/Solution.lean#L36) · [`exact_length`](lean-standalone/Solution.lean#L46) |
| Degree criterion and optimal constant | [`degree_criterion`](lean-standalone/Solution.lean#L54) · [`finite_obstruction`](lean-standalone/Solution.lean#L63) · [`optimal_constant`](lean-standalone/Solution.lean#L72) |
| Real frequencies | [`same_maximum`](lean-standalone/Solution.lean#L81) · [`real_frequency_limit`](lean-standalone/Solution.lean#L94) |
| Five-term witnesses and extrema | [`five_witness`](lean-standalone/Solution.lean#L104) · [`five_maximum`](lean-standalone/Solution.lean#L112) · [`five_real`](lean-standalone/Solution.lean#L120) · [`five_example`](lean-standalone/Solution.lean#L128) |

---

## Repository Layout

```text
paper/
  newman_minima.pdf       19-page preprint
  newman_minima.tex       LaTeX source and bibliography
  build.sh                Reproducible Tectonic build
lean-standalone/
  Challenge.lean          Independent Comparator statements
  Solution.lean           Proofs of all twelve results
  Statements.lean         Original proposition definitions from v1.0.0
  Five/                   Five-term reduction and exact certificates
  comparator.json         Compared declarations and permitted axioms
  formalization.yaml      Scope, sources, provenance and alignment
verification/
  five/                   Witness search and positivity certificates
  logs/                   Kernel replays, proof exports and checks
  palomar.json            Summary of the public verification report
  check.sh                Offline source and arithmetic checks
```

The [Lean guide](lean-standalone/README.md) maps the construction to its modules. The [verification guide](verification/README.md) distinguishes the original release from the subsequent module conversion. The proposition definitions called `Challenge.lean` in the published paper are preserved in [`Statements.lean`](lean-standalone/Statements.lean).

---

## Reproducing the Verification

### Standalone Lean 4.35.0 Package

With [Elan](https://github.com/leanprover/elan) and Git installed, run the following from the repository root.

```bash
cd lean-standalone
lake exe cache get
lake build Challenge Solution
```

For the sequential rebuild, kernel replays and checked proof export, use `bash verify.sh` inside `lean-standalone/`. The [Comparator instructions](lean-standalone/README.md#comparator) describe the separate local comparison and its sandbox requirements.

### Paper and Arithmetic Checks

From the repository root, the quick checks require Python 3.11 or later and Bash. The paper build uses Tectonic.

```bash
bash verification/check.sh
bash paper/build.sh
```

The [PDF checks](verification/README.md#typesetting-and-pdf-review) additionally require Poppler, `pypdf` and `pdfplumber`.

---

## Citation

The [PDF edition](https://doi.org/10.5281/zenodo.25601684) includes the paper and the original source archive. The [concept DOI](https://doi.org/10.5281/zenodo.25601626) tracks all versions. The [source-only deposit](https://doi.org/10.5281/zenodo.25601627) corresponds to the original [GitHub release](https://github.com/gdroguski/newman-minima/releases/tag/v1.0.0).

```bibtex
@misc{roguski2026newmanminima,
  author       = {Roguski, Grzegorz},
  title        = {{Newman} polynomials with nearly maximal minimum modulus},
  version      = {v1.0.0 (PDF edition)},
  year         = {2026},
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.25601684},
  url          = {https://doi.org/10.5281/zenodo.25601684}
}
```

For the precise formal verification, cite [commit `df30db2`](https://github.com/gdroguski/newman-minima/tree/df30db290ac14000775de8dc1b3bef7385546f6f) alongside the paper. GitHub's citation dialog uses [`CITATION.cff`](CITATION.cff).

---

## License & Attribution

Licensed under the [Apache License 2.0](LICENSE). Grzegorz Roguski selected the problem and directed the investigation. OpenAI Codex contributed extensively to the arguments, literature review, manuscript, software and Lean proofs. The [signed-polynomial formalization](verification/PORT.md) credits Boris Alexeev, OpenAI Codex and the upstream maintainers. The repository includes the adapted proof sources and [copyright notices](NOTICE).

The paper is a preprint. Mechanical verification establishes the formal claims at the specified commit. Peer review and priority are separate questions.
