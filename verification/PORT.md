# Provenance of the Signed-Polynomial Formalization

[Repository overview](../README.md) · [Verification record](README.md) · [License](../LICENSE) · [Attribution](../NOTICE)

---

## Upstream Sources

The public record [Left to Solve, Green84.green_84.variants.bbmst](https://lefttosolve.com/p/Green84.green_84.variants.bbmst) led to [open-math-agents PR 3834](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/3834). The version here is based on [the single-file proof at merge commit 22725d2](https://github.com/GuillaumeBAUD-coder/open-math-agents/blob/22725d2606ffd73f0208ed4d1039dbb8217b7358/proofs/Green84.green_84.variants.bbmst.lean).

The source credits Boris Alexeev and OpenAI Codex, [plby/lean-proofs](https://github.com/plby/lean-proofs), and a [single-file assembly of the large-degree proof](https://github.com/Jayyhk/erdos-lean/blob/aaf98282ccdf700e0422c2ccbc0a131ec6180732/problems/228/Erdos228.lean). The finite-degree extension and port were present in the open-math-agents source. The upstream copyright and license statements are retained in the four adapted files. See [the Apache 2.0 license](../LICENSE).

The original file has Git blob identifier `d7b93d0a4816dabbb16bc7539825bbc70a7bb3e2` and SHA-256 `37e7cee6e7ccbd9e2b56636062598f932a05492e75b744fcdf67641f35bd0fbb`. The downloaded bytes matched the pull request's blob ID. The adapted proof can be compared with the upstream file using [check_port.py](check_port.py).

The local port drops the FormalConjectures dependency, defines the sign sum directly, exposes the bounds definition and spells out the type of the theorem called `OMA.bbmst`. It uses current names for several Lean 4.35 lemmas and splits the file across [FlatCore](../lean-standalone/FlatCore.lean), [FlatCosine](../lean-standalone/FlatCosine.lean), [FlatKernel](../lean-standalone/FlatKernel.lean) and [FlatSigns](../lean-standalone/FlatSigns.lean) to bound peak memory. Some declarations now have module-visible names. No theorem about the Newman construction is assumed in this dependency. The public Lean development for [OpenAI's Littlewood maximum theorem](https://github.com/openai/math/blob/main/lean/docs/076.md) was not used. Its documented maximum and finite-exponent conclusions alone do not provide the pointwise lower bound used here.

## Lean Module Conversion for Comparator

The v1.0.0 release preserves the original adapted sources. In the subsequent module conversion, all imports are public and each file exposes the definitions used by its clients. In FlatSigns, fifteen formerly private helper declarations used by exposed definitions are made visible. The exact names are in [module_port.py](module_port.py). The same script records the change of visibility of the local `third_root` helper in FourTest. The mathematical expressions and proof bodies are unchanged. The source audit reconstructs the earlier text and compares its digest with each archived replay.
