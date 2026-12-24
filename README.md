# Newman polynomials with nearly maximal minimum modulus

[![DOI](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.25601626-007ec6)](https://doi.org/10.5281/zenodo.25601626) [![ORCID](https://img.shields.io/badge/ORCID-0009--0005--8544--3373-A6CE39?logo=orcid&logoColor=white)](https://orcid.org/0009-0005-8544-3373) [![Lean](https://img.shields.io/badge/Lean-4.35.0-355070)](lean-standalone/Solution.lean) [![Palomar Verification](https://img.shields.io/badge/Palomar_Verification-con--ron_%2B_nanoda_%2B_Comparator_passed-2ea44f)](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/51590961409)

**Grzegorz Roguski** · [ORCID 0009-0005-8544-3373](https://orcid.org/0009-0005-8544-3373) · [Email](mailto:g.d.roguski@gmail.com)

[Read the paper](paper/newman_minima.pdf) · [Release v1.0.0](https://github.com/gdroguski/newman-minima/releases/tag/v1.0.0) · [Zenodo PDF edition](https://doi.org/10.5281/zenodo.25601684) · [LaTeX](paper/newman_minima.tex) · [Challenge](lean-standalone/Challenge.lean) · [Lean proofs](lean-standalone/Solution.lean) · [Verification](verification/README.md)

**Lean 4 verification** · [Palomar mechanical check passed](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/51590961409) · [12 declarations at `df30db2`](https://github.com/gdroguski/newman-minima/tree/df30db290ac14000775de8dc1b3bef7385546f6f/lean-standalone) · [Repository checks](https://github.com/gdroguski/newman-minima/actions/runs/51590455239)

**Preprint · December 24, 2026.** The main conclusion is $\mu(n)/\sqrt n\to1$ through all integer term counts. There is also an exact characterization of the admissible degree budgets and a separate proof that $\mu(5)=1$.

**Cite the paper** with the [PDF edition DOI](https://doi.org/10.5281/zenodo.25601684). The [concept DOI](https://doi.org/10.5281/zenodo.25601626) tracks all versions. The [GitHub deposit](https://doi.org/10.5281/zenodo.25601627) archives the v1.0.0 source.

## The question

How large can a sum of $n$ distinct powers of $z$ stay **everywhere** on the unit circle? Write

$$
\mu(n)=\sup_{\substack{A\subseteq\mathbb Z_{\ge0}\\ |A|=n}}
\ \min_{|z|=1}\left|\sum_{j\in A}z^j\right|.
$$

The square mean is $n$, so $\sqrt n$ is the natural ceiling. In the formulation of Rudolfer and Hayman recorded in [Hayman and Lingham, Problem 7.33](https://arxiv.org/pdf/1809.07200#page=171), one can also take distinct real frequencies and an infimum over all real phases. Both outer suprema are attained and have the same value.

## Results

| Claim | Paper | Lean declaration in `NewmanMinima` |
|---|---|---|
| For each $0<c<1$, all sufficiently large $n$ admit one support of exactly $n$ exponents in $[0,C_c n]$ with minimum at least $c\sqrt n$ | [Theorem 1.1](paper/newman_minima.pdf#page=1) | `linear_degree` |
| The limit is one and the eventual lower constants are precisely $c<1$ | [Sections 1–2](paper/newman_minima.pdf#page=1) | `newman_limit`, `exact_length`, `optimal_constant` |
| A degree budget $D(n)$ permits every fixed $c<1$ eventually exactly when $D(n)/n\to\infty$ | [Corollary 1.2](paper/newman_minima.pdf#page=1) | `degree_criterion`, `finite_obstruction` |
| Integer and real-frequency maxima agree at every length | [Proposition 2.1](paper/newman_minima.pdf#page=3) | `same_maximum`, `real_frequency_limit` |
| For five terms the maximum is one and a pair can be made to cancel at a witnessing root of unity | [Theorem 1.3 and Section 9](paper/newman_minima.pdf#page=15) | `five_witness`, `five_maximum`, `five_real`, `five_example` |

The multiplier $C_c$ may depend on the requested accuracy. In fact the finite obstruction $n-1\le d(1-c^2)$ forces it to grow as $c$ approaches one. The example $1+z+z^2+z^6+z^9$ has its minimum only at $-1$. Neither the main result nor the five-term theorem gives a classification of all finite extremizers.

## Reading the construction

1. **Choose the alphabet.** Two coefficient values $-1$ and $2q-1$ allow a centered distribution of variance $2q-1$. After division by $2q$, the possible leading constant is close to $\sqrt{1-1/(2q)}$. [Section 3](paper/newman_minima.pdf#page=3)
2. **Control individual coefficients.** A bounded cosine polynomial on a torus, finite site placement and a common quadratic phase give an exact identity at the required integer frequencies. [Sections 4–5](paper/newman_minima.pdf#page=5)
3. **Control the whole circle.** Assemble waves on disjoint arcs. Estimate their Fourier coefficients uniformly, including the endpoints, and arrange the gaps so at most one contributes a large error at any frequency. [Section 6](paper/newman_minima.pdf#page=7)
4. **Round twice.** Use the small energy defect to obtain the prescribed two values. Add a tapered background and an imaginary correction, then reach exactly $n$ ones within linear degree. [Sections 7–8](paper/newman_minima.pdf#page=11)
5. **For five terms**, the separate argument uses finite differences in odd cyclic groups and reduces all remaining supports to [23 exact witnesses](paper/newman_minima.pdf#page=17).

## Verification

The [Comparator Challenge](lean-standalone/Challenge.lean) contains twelve theorem statements using only Lean and Mathlib vocabulary. Its twelve intentional `sorry` placeholders are confined to that file. [Solution.lean](lean-standalone/Solution.lean) proves each theorem independently and does not import the Challenge. **The complete Solution dependency tree has zero proof holes, zero custom axioms and no `native_decide`.**

The [v1.0.0 preprint](https://doi.org/10.5281/zenodo.25601684) describes the proposition definitions then named `Challenge.lean`. These are preserved in [Statements.lean](lean-standalone/Statements.lean). The subsequent conversion to the Lean module system added the separate Comparator challenge. [The module guide](lean-standalone/README.md) maps the proof files to the paper.

| Check | Evidence |
|---|---|
| Lean 4.35.0 and Mathlib `56a0058` | [Pinned dependencies](lean-standalone/lake-manifest.json) |
| Module conversion and match to the archived v1.0.0 proofs | [Source audit](verification/logs/audit.log) |
| Only `propext`, `Classical.choice` and `Quot.sound` for all 12 results | [Axiom reports](verification/logs/module-solution.log) |
| Palomar mechanical check of all 12 results at [`df30db2`](https://github.com/gdroguski/newman-minima/commit/df30db290ac14000775de8dc1b3bef7385546f6f), including Lean, con-ron and NanoDa | [Verification run](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/51590961409) · [Report summary](verification/palomar.json) |
| Local Comparator, Lean kernel, NanoDa and `con-ron --verified` on the twelve public results | [Local comparison](verification/logs/comparison.log) · [Scope](verification/README.md) |
| Earlier v1.0.0 export of 20 selected proofs and their dependencies | [Release export](verification/logs/export.log) |
| All 23 manuscript witnesses checked against exact arithmetic | [Witness data](verification/logs/five.log) |
| PDF layout, fonts, destinations and references | [PDF report](verification/logs/pdf.log) |

For a quick offline check of the records and the finite certificates, use Python 3.11 or later.

```sh
bash verification/check.sh
```

For the full sequential Lean rebuild with a prebuilt Mathlib package tree, use

```sh
bash lean-standalone/verify.sh /path/to/.lake/packages
```

See [verification instructions](verification/README.md) for a fresh environment, a breakdown of the original runs and PDF reproduction. The [paper](paper/newman_minima.pdf#page=18) identifies the differences between the exposition and the formal proof.

## Context and credit

[Zhong and Chen](https://github.com/ChenDuan01/newman-polynomials/releases/tag/v1.0.0) give a fixed positive square-root lower constant and record the finite degree obstruction. A [draft curated by Paata Ivanisvili](https://paatai.github.io/ai-proofs/bourgain-l1-exponential-sums/bourgain_negative_answer.pdf) gives the sharp average-modulus asymptotic and the same asymmetric seed after rescaling. The present construction gives a lower bound at every point with any fixed constant below one. See the [literature notes](RELATED.md) for the other overlaps, methodological debts and limits of the priority assessment.

Grzegorz Roguski chose the problem and directed the investigation. OpenAI Codex contributed extensively to the mathematical arguments, literature review, writing, software and Lean proofs. The [signed-polynomial port](verification/PORT.md) credits Boris Alexeev, OpenAI Codex and the upstream maintainers. Its proof terms are included. The formal proof assumes no unverified preprint result.

This preprint has not been peer reviewed. The verification reports concern the exact formal statements.

[Apache 2.0](LICENSE) · [Attribution](NOTICE) · [Citation](CITATION.cff) · [Formalization metadata](lean-standalone/formalization.yaml)
