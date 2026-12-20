# The Poonen–Voloch (2010) Conjecture Proven over Global Function Fields

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v2` (December 20, 2026 UTC — added Lean 4 formalization, mathematics unchanged; first version December 20, 2026)  
**Preprint:** [Zenodo (`v2`): 10.5281/zenodo.25460241](https://doi.org/10.5281/zenodo.25460241) · [Latest version (Zenodo): 10.5281/zenodo.25454767](https://doi.org/10.5281/zenodo.25454767)  
**GitHub release tag:** [`v2`](https://github.com/david44hello/paper_poonen-voloch-conjecture-global-function-fields/tree/v2) · **Cryptographic timestamp proofs:** [`timestamps/` on `main`](https://github.com/david44hello/paper_poonen-voloch-conjecture-global-function-fields/tree/main/timestamps)

[Read the `v2` paper](paper/poonen_voloch_conjecture_global_function_fields_v2.pdf) · [`v2` LaTeX source](paper/poonen_voloch_conjecture_global_function_fields_v2.tex)

## Summary

For every closed subscheme `X` of a torsor `T` under an abelian variety over a global function field `K`, the Brauer–Manin set of `X` equals the adelic closure of `X(K)` and is cut out by the Brauer group of `T` alone. This resolves Conjecture C of Poonen and Voloch (2010) over global function fields, including arbitrary mixtures of constant and varying factors. We also prove a quantitative density dichotomy showing that exact local membership on a set of places of upper Dirichlet density one suffices (and for a constant ambient abelian variety, even a positive proportion along a sequence of degrees eventually divisible by every positive integer suffices). These results are verified in Lean.

## Lean 4 Verification Scope

These results are verified in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) given the stated hypotheses described below, checked with `lake comparator` using `nanoda 0.4.32` (`21` declarations across `lean/`, zero custom axioms — only `propext`, `Classical.choice`, `Quot.sound`):
- The formalization proves Theorem `1.1`, Corollary `1.2`, the constant-ambient positive-proportion corollary, Lemma `2.1`, Proposition `3.1`, Theorem `4.1`, Lemma `4.2`, and Lemma `4.3` (plus `6` source-level companion deductions) from explicit external algebraic-geometry hypotheses stated in the Lean definitions: vanishing of divisible Tate–Shafarevich elements (OpenAI, *Divisors*, Theorem `1.2`), Brauer–Manin equality for torsors under abelian varieties and local constancy (Creutz, Theorem `6.4` and pp. `4`, `15`), Weil bounds, Mordell–Weil finite generation, Poincaré complete reducibility and isogeny inversion, Hilbert-scheme representability and faithfully flat quotient existence, Pink–Rössler structure, Rössler–Creutz exceptional loci, and geometric Chebotarev density (`14` conditional declarations), together with `7` unconditional auxiliary core and non-vacuity declarations.

See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem cross-references.

## Repository Contents

- `paper/poonen_voloch_conjecture_global_function_fields_v2.pdf` — Preprint PDF (`v2`, 12 pages, US Letter; MD5 `6526aa8b85a59c4d9465eddef920c43d`)
- `paper/poonen_voloch_conjecture_global_function_fields_v2.tex` — Complete standalone LaTeX source (`v2`, `amsart`; MD5 `413060ce806c6ac342711441390e7eb4`)
- `lean/` — Lean 4 (`v4.35.0`) formalization with explicit mathematical hypotheses where indicated (`21` declarations, `0` custom axioms)
- `comparator/` — Sandboxed `lake comparator` challenge (`Challenge.lean`), configuration (`comparator.json`), and guide (`nanoda 0.4.32`)
- `CITATION.cff` — Citation metadata
- `SHA256SUMS` — SHA-256 checksums for the `v2` release files (excluding `timestamps/`)

## How to Verify

From the repository root:

```bash
(cd lean && bash scripts/check.sh)
```

For the sandboxed comparator check, see [`comparator/README.md`](comparator/README.md).

## Rights

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–present. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–present. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE), [`LICENSE-APACHE`](LICENSE-APACHE), and [`NOTICE`](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release (archived on `main` under [`timestamps/`](https://github.com/david44hello/paper_poonen-voloch-conjecture-global-function-fields/tree/main/timestamps)):

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_poonen-voloch-conjecture-global-function-fields/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_poonen-voloch-conjecture-global-function-fields/blob/main/timestamps/v1/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-20 14:54:40 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980942** (`2026-12-20 15:12:16 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
