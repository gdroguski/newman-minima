# Related Work and Scope

[Repository overview](README.md) · [Paper](paper/newman_minima.pdf#page=2) · [Bibliography](paper/newman_minima.pdf#page=19) · [Code attribution](verification/PORT.md)

---

## Literature Comparison

**Scope of the December 24, 2026 assessment.** The strongest statement in this manuscript is the uniform lower bound $c\sqrt n$ with degree at most $C_c n$, for every fixed $0<c<1$ and every sufficiently large integer $n$. The comparison below separates this from results on a fixed positive constant, average modulus, or a prescribed degree with a varying number of terms. Priority remains unconfirmed.

| Question | Earlier work and the distinction relevant here |
|---|---|
| Real and integer frequencies | [Hayman and Lingham, Problem 7.33](https://arxiv.org/pdf/1809.07200#page=171) records the real-frequency question. [Campbell, Ferguson and Forcade (1983)](https://doi.org/10.1512/iumj.1983.32.32037) give an earlier connection with integer exponents. Section 2 supplies a proof of equality and attainment. |
| Square-root growth at every sufficiently large length | [Zhong and Chen, v1.0.0](https://github.com/ChenDuan01/newman-polynomials/releases/tag/v1.0.0) state a positive fixed constant with degree at most $2n+O(n^{0.9})$ and a separate strict result for every $n\ge6$. The release is dated December 23 UTC, and the manuscript is dated December 24. Treat square-root order as prior work. |
| Degree obstruction | The [appendix of el Abdalaoui and Nadkarni, Corollary 5.2](https://arxiv.org/pdf/1606.05852v1#page=13) gives the vanishing-density condition. The [Zhong–Chen paper, p. 5](https://raw.githubusercontent.com/ChenDuan01/newman-polynomials/4688154e4088ac07c3680a85bced13330aa54e02/Newman-EN.pdf#page=5) gives the finite obstruction. Here sufficiency follows from an independent construction at every fixed accuracy. |
| Average modulus | The [November draft curated by Paata Ivanisvili](https://paatai.github.io/ai-proofs/bourgain-l1-exponential-sums/bourgain_negative_answer.pdf) gives the sharp normalized average for all large term counts. Its Lemma 4.1 agrees with the cosine recursion after $U=(v+a)/(a+b)$. The average alone permits low values on a short arc. |
| Five terms | [Goddard, Section 5](https://westcoastnumbertheory.org/wp-content/uploads/2016/12/bart-newman.pdf#page=8) records the example $0,1,2,6,9$ and attributes it also to Boyd. [Mercer, Theorem 1.2 and Section 6](https://math.colgate.edu/~integers/t4/t4.pdf) gives the upper estimate $1+\pi/6$ and discusses equality at one. [Toledo](https://carlostoledo.co/reports/mercer-program.html) reports $1+\pi/20$. Section 9 proves a universal cancellation statement and the sharp upper bound. |

The review found no earlier proof of the sharp **minimum** limit through all term counts, sufficiency for every superlinear degree allowance, or the universal upper bound one at length five. A negative search result cannot establish precedence. The dates of local verification runs document development only.

### The Finite Degree Inequality

The declaration [`NewmanMinima.finite_obstruction`](lean-standalone/Solution.lean#L63-L70) formalizes an estimate from [Zhong and Chen, proof of Corollary 3.1, p. 5](https://raw.githubusercontent.com/ChenDuan01/newman-polynomials/4688154e4088ac07c3680a85bced13330aa54e02/Newman-EN.pdf#page=5). The inequality itself is unconditional. Their corollary separately discusses conditional limits. Their fixed-constant lower bound in Theorem 1.1 is background for the sharp asymptotic.

For an $n$-term polynomial of degree at most $d\ge 1$, summing over the $(d+1)$st roots gives $(d+1)n$. The value at one contributes $n^2$. The remaining $d$ terms contribute at least $d\,m(Q)^2$. Hence

$$
m(Q)^2\le \frac{n(d+1-n)}{d}.
$$

If $m(Q)\ge c\sqrt n$ with $c\ge 0$, cancellation of $n>0$ yields $n-1\le d(1-c^2)$. The same conclusion holds when $d=0$ because then $n=1$. The formal proof in [`DegreeObstruction.lean`](lean-standalone/DegreeObstruction.lean) handles the degree bound directly.

## Method and Software

The method was influenced by [Asymptotically minimal maxima of real Littlewood polynomials](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Asymptotically-minimal-maxima-of-real-Littlewood-polynomials-September-23-2026), [Ultraflat real Littlewood polynomials](https://doi.org/10.83295/d4hs-beha) and [Nearly minimal maxima and positive minima of Littlewood polynomials](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Nearly-minimal-maxima-and-positive-minima-of-Littlewood-polynomials-October-5-2026). In particular, coordinated phase derivatives, reflection, curvature profiles near endpoints, gap filling and signed site placement have antecedents there.

The present proof coordinates repeated coarse sites with finite Fourier periods. Its common integer quadratic phase gives an exact identity at the required integer samples. The analytic estimates and finite allocation have local proofs. No theorem or code from those preprints is imported as an assumption.

The formal discrepancy argument uses an adapted proof from the development of [Balister, Bollobás, Morris, Sahasrabudhe and Tiba](https://doi.org/10.4007/annals.2020.192.3.6), documented in [PORT.md](verification/PORT.md). The written proof includes the entropy argument for the rounding bound it needs. These are separate routes to the same mathematical conclusion.
