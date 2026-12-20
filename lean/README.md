# Lean 4 Formalization: Conditional Interpolation and Supporting Poonen–Voloch Library

This folder contains the Lean 4 formalization of *The Poonen–Voloch (2010) Conjecture Proven over Global Function Fields* ([v2, Zenodo 25460241](https://doi.org/10.5281/zenodo.25460241); Concept DOI `10.5281/zenodo.25454767`), reusing the published `PoonenVoloch` proof library byte-identically from release `v2` (`commit 7dfee28103b5d245d7242b367a0db34ed675d3dd`) together with a standalone single-theorem comparison for `PoonenVoloch.Paper.lemma_2_1_from_sources`.

## Standalone comparison (`comparator.json`)

The standalone comparison selects **`PoonenVoloch.Paper.lemma_2_1_from_sources` alone** (Section 2, Lemma 2.1 conditional interpolation from nonconcentrated hits with explicit lower bound `eta * q^n` and explicit input premise `Z_trivial_stab`):

- `RegistryChallenge.lean`: standalone Mathlib-only statement module (one intentional `sorry` placeholder).
- `RegistrySolution.lean`: zero-`sorry` solution reusing `PoonenVoloch.Proofs.exists_finite_tuple_reduced_fiber`, `PoonenVoloch.Proofs.buildInterpolationContext`, and `PoonenVoloch.Proofs.lemma_2_1_interpolation` with only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- `comparator.json` and `formalization.yaml`: Comparator configuration and structured metadata for this single declaration.

Note on `CLAIM_MAP.tsv` line 16: the signed library's `CLAIM_MAP.tsv` is retained byte-identical to release `v2`. While its summary note on line 16 mentions geometric-point stabilizer triviality alongside the source companion, in `lemma_2_1_from_sources` itself `Z_trivial_stab` (`PoonenVoloch/Defs/SourcePrimitives.lean` line 101) is an explicit input field of `Lemma21SourceInputs`; deriving `Z_trivial_stab` from `stabZ = reducedOrigin` occurs separately in `Lemma21PreStabInputs.toLemma21SourceInputs` (`PoonenVoloch/Defs/SourcePrimitives.lean` lines 436–451) for the Section 3 companion outside this comparison.

## Full supporting library

Outside `comparator.json`, `PoonenVoloch/` retains the full 21-declaration library from release `v2` (Theorem 1.1, Corollary 1.2, the constant-ambient corollary, Lemma 2.1, Proposition 3.1, Theorem 4.1, Lemma 4.2, Lemma 4.3, five unconditional Mathlib cores, six source-level companion constructions, and two non-vacuity witnesses). See [WHAT_TO_READ.md](WHAT_TO_READ.md) and [AUDIT_NOTES.md](AUDIT_NOTES.md) for the full library guide.

## How to verify

Install Lean 4 via `elan` (matching `lean-toolchain`) and run from this `lean/` directory:

1. **Standalone single-theorem comparison (`PoonenVoloch.Paper.lemma_2_1_from_sources`):**

   ```sh
   lake build RegistryChallenge RegistrySolution
   lake comparator --config=comparator.json
   ```

2. **Full 21-declaration library build and axiom audit:**

   ```sh
   bash scripts/check.sh
   ```

   Expected final lines:

   ```text
   Audited 21 distinct declarations across 21 mapped rows (0 unmapped).
   PASS Published AUDIT.md matches the permitted axiom reports.
   PASS Build, source scan and mapped declaration audit.
   ```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
