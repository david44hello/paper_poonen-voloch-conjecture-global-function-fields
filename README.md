# The Poonen–Voloch (2010) Conjecture Proven over Global Function Fields

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))
**Version:** v4
**Permanent record:** https://mathpreprints.org/ZERMA.CYQMC
**Zenodo DOI (v4):** https://doi.org/10.5281/zenodo.25549020
**Zenodo Concept DOI (all versions):** https://doi.org/10.5281/zenodo.25454767
**Hexagon preprint:** https://hexagonmath.org/2612.05104
**Timestamp proofs:** https://github.com/david44hello/paper_poonen-voloch-conjecture-global-function-fields/tree/main/timestamps

[Read the v4 paper](paper/poonen_voloch_conjecture_global_function_fields_v4.pdf) · [v4 LaTeX source](paper/poonen_voloch_conjecture_global_function_fields_v4.tex)

## Abstract

Let K be a global function field with constant field of order q. For every closed subscheme X of a torsor T under an abelian variety over K, we prove that the Brauer-Manin set of X equals the adelic closure of X(K) and is cut out by Br T alone. This settles the Poonen-Voloch conjecture over global function fields, including mixtures of constant and varying factors. We also prove a density dichotomy: every point of T(A_K)^{Br T} outside the closure of X(K) misses X(K_v) at >= c q^n / n places v of degree n, for some c > 0, d >= 1, and all large multiples n of d. Thus local membership on a set of places of upper Dirichlet density one suffices. For a constant ambient variety, a positive proportion of degree-n places along a sequence eventually divisible by every positive integer suffices. Tate-Shafarevich finiteness enters only in passing to the Brauer-Manin set.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_poonen-voloch-conjecture-global-function-fields/tree/v3/lean (checked with `lake comparator` using `nanoda` 0.4.32). Of 21 checked statements, five are general auxiliary lemmas, two are consistency witnesses, and 14 are conditional deductions (covering Theorem 1.1, Corollary 1.2, the constant-ambient corollary, Lemmas 2.1, 4.2, and 4.3, Proposition 3.1, Theorem 4.1, and six source-level companions) proved from cited results, standard facts, and parts of this paper's own arguments (including interpolation, constant descent, avoidance, product-cover, and splitting steps in `PoonenVoloch/Defs/`) passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). General geometric instances and their applicability to the paper's setting are not formalized in Lean.

## License

- **Manuscript and LaTeX source (`paper/`):** All rights reserved.
- **Lean 4 formalization (`lean/`):** Licensed under the Apache License, Version 2.0 (see `LICENSE`).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (39 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 19:09:52 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980972** (`2026-12-20 19:27:35 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-22 15:29:15 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981189** (`2026-12-22 15:48:42 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](timestamps/v4/SHA256SUMS.txt) (2 files: PDF, TeX source) | RFC 3161 (DigiCert): `2026-12-23 02:04:05 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981263** (`2026-12-23 02:36:44 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
