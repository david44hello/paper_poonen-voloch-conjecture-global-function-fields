# What to Read: Lean 4 Formalization Guide

This directory contains the Lean 4 formalization of *The Poonen–Voloch (2010) Conjecture Proven over Global Function Fields*.

## Reading Order

1. **[PoonenVoloch/Paper/Statements.lean](PoonenVoloch/Paper/Statements.lean)** — All 21 mapped public declarations:
   - the paper's 7 numbered claims (`Theorem 1.1`, `Corollary 1.2`, `Lemma 2.1`, `Proposition 3.1`, `Theorem 4.1`, `Lemma 4.2`, `Lemma 4.3`) and the Abstract / Section 1.2 constant-ambient positive-proportion corollary;
   - the 5 unconditional Mathlib algebraic/analytic cores (`lemma_2_1_power_subfield_stabilization`, `lemma_2_1_torus_pigeonhole`, `proposition_3_1_laurent_fixed_field`, `lemma_4_2_galois_cocycle_core`, `profinite_lifting_fg`);
   - 2 explicit non-vacuity witness theorems (`non_vacuity_all_contexts` for all 8 original contexts and `non_vacuity_source_inputs` for all 9 source-level bundles, including countably infinite source `M = ℤ` and infinite target `QuotCVal = ℤ` in `Lemma43SourceInputs`);
   - 6 source-level companion theorems (`lemma_2_1_from_sources`, `proposition_3_1_from_sources`, `lemma_4_2_from_sources`, `lemma_4_3_and_split_from_sources` including algebraic Goursat stabilizer splitting, `theorem_4_1_from_sources`, and `theorem_1_1_and_cor_1_2_from_sources` wiring all four companions through Theorem 4.1 up to Theorem 1.1, Corollary 1.2, and the constant-ambient corollary on the same translated instance).
2. **[PoonenVoloch/Defs/](PoonenVoloch/Defs/)** — All explicit structure interfaces modeling the external algebraic-geometry inputs cited from the literature:
   - `Defs/Density.lean`: `WeilPlaceData`, `DivisibleSeq`, `HasUpperDirichletDensityOne` (Milne *Jacobian Varieties* Thm. 11.1; Dirichlet series).
   - `Defs/Profinite.lean`: `ProfiniteElem`, `InProfiniteClosure`, `mapProfinite`, `toProfinite` (concrete inverse limit over `ℕ+`).
   - `Defs/Interpolation.lean`: `PowerSubfieldSpec`, `EuclideanFrobeniusLattice`, `GenericTensorStepData`, `InterpolationContext` (Section 2).
   - `Defs/ConstantDescent.lean`: `FormalLaurent`, `ConstantDescentContext` (Section 3).
   - `Defs/MixedCase.lean`: `AvoidanceContext`, `ProductCoverContext`, `ClosureContext` (Section 4).
   - `Defs/MainTheorem.lean`: `MainTheoremContext`, `ConstantAmbientContext` (Section 1; local constancy of each Brauer pairing restricted to `X(A_K)` per Creutz, arXiv:2510.25931v2 (2026), pp. 4 and 15).
   - `Defs/SourcePrimitives.lean`: source-level input bundles (`Lemma21SourceInputs`, `TaylorOrbitSourceData`, `Prop31SourceInputs`, `FiniteLevelQuotientData`, `Lemma42SourceInputs`, `Lemma43SourceInputs`, `MilneAVSplitSourceInputs`, `SourceClosureInputs`, `SourceMainTheoremContext`, `SourceConstantAmbientContext`, `TateModule`).
3. **[PoonenVoloch/Proofs/](PoonenVoloch/Proofs/)** — Complete Lean 4 proofs (zero `sorry`, zero custom axioms):
   - `Proofs/InterpolationCore.lean`, `Proofs/Interpolation.lean` (Lemma 2.1).
   - `Proofs/ConstantDescentCore.lean`, `Proofs/ConstantDescent.lean` (Proposition 3.1).
   - `Proofs/Profinite.lean` (residual finiteness, exactness of profinite completion / coset lifting, finite-index lifting, and profinite division for finitely generated abelian groups).
   - `Proofs/Density.lean` (Weil bounds, one-sided logarithmic Dirichlet-series estimates sufficient for Corollary 1.2, and degree-`n` place lower bounds).
   - `Proofs/MixedCase.lean` (Lemma 4.2, Lemma 4.3, Theorem 4.1).
   - `Proofs/MainTheorem.lean` (Theorem 1.1, Corollary 1.2, and constant-ambient positive-proportion corollary).
   - `Proofs/SourceConstructions.lean` (end-to-end derivations from `Defs/SourcePrimitives.lean` feeding directly into `lemma_2_1_interpolation`, `proposition_3_1_constant_descent`, `lemma_4_2_avoidance`, `lemma_4_3_product_cover`, and `theorem_4_1_closure_of`, plus unconditional Goursat stabilizer splitting).
   - `Proofs/NonVacuity.lean` (explicit concrete inhabited models built on `ℙ¹ / 𝔽_2` via Lyndon binary words witnessing syntactic consistency of every original context and every source-level bundle; not an assertion about arbitrary geometric varieties).
4. **[CLAIM_MAP.tsv](CLAIM_MAP.tsv)** and **[AUDIT.md](AUDIT.md)** — Exact claim-to-declaration map and machine-checked axiom audit (`propext`, `Classical.choice`, `Quot.sound` only).
5. **[AUDIT_NOTES.md](AUDIT_NOTES.md)** — Complete accounting of external cited hypotheses vs. theorems proved in Lean.

## Scope Statement

All results in the paper are verified in Lean 4 from the explicit stated external algebraic-geometry hypotheses in `PoonenVoloch/Defs/` (zero custom axioms; only Lean's standard three foundations `propext`, `Classical.choice`, `Quot.sound`).

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
