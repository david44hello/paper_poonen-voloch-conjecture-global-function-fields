# Conditional interpolation from nonconcentrated hits

This Apache-2.0 repository packages a standalone single-theorem Lean 4 comparison for `PoonenVoloch.Paper.lemma_2_1_from_sources`, corresponding to the conditional interpolation deduction in Section 2 (Lemma 2.1, lines 223–243; proof lines 251–412) of Dave Goel, *The Poonen–Voloch (2010) Conjecture Proven over Global Function Fields* ([v2, Zenodo 25460241](https://doi.org/10.5281/zenodo.25460241); Concept DOI `10.5281/zenodo.25454767`).

## Statement and scope

Fix the abstract point sets, additive groups, evaluation maps, Euclidean Frobenius lattice, well-founded ordered subobject system, and geometric bounds declared in `Lemma21SourceInputs`. Let `psi` be the eventual pointwise limit of the specified maps `approx`. Suppose that along a divisible sequence `seq` of positive degrees, at each index `j` at least `eta * q ^ (seq j)` points of `D_k (seq j)` hit `Z` (with `eta > 0`; normalized strictly against `q^n`, with no upper cardinality bound on `D_k n`), and only `o(q ^ (seq j))` of those hits lie in each fixed designated proper subset `Z'`. Assume both point-level translation stabilizer triviality (`Z_trivial_stab`) and the ordered intersection stabilizer identity (`stabZ = reducedOrigin`), together with the remaining explicit fields of `Lemma21SourceInputs`.

Then:

1. some finite `(k + 1)`-tuple (`k >= 1`) in `Z` realizes `reducedOrigin` as the iterated translate intersection `finiteInterTrans`;
2. every value `psi P` lies in `Z`; and
3. along a strictly increasing subsequence `sub`, there exist maps `f k` into `Z` of normalized degree `degMorph (f k) / q ^ (seq (sub k)) -> 0`, shifts `0 <= e k <= seq (sub k) / 2`, and a single positive integer `R : ℕ+` killing every error `evalMorph (f k) P - frobE^[e k] (psi P)` on `D_k (seq (sub k))`, with exact equality `evalMorph (f k) P = frobE^[e k] (psi P)` eventually at each fixed point `P` (with the threshold allowed to depend on `P`).

This comparison certifies only this abstract conditional implication:

- **Explicit `Z_trivial_stab` premise (clarifying `lean/CLAIM_MAP.tsv` line 16):** In `lemma_2_1_from_sources`, point-level stabilizer triviality `Z_trivial_stab` (`lean/PoonenVoloch/Defs/SourcePrimitives.lean` line 101) is an explicit input field of `Lemma21SourceInputs`. The separate derivation of `Z_trivial_stab` from `stabZ = reducedOrigin` occurs in `Lemma21PreStabInputs.toLemma21SourceInputs` (`lean/PoonenVoloch/Defs/SourcePrimitives.lean` lines 436–451) for the library's Section 3 application outside this comparison. The underlying signed library files (including `lean/CLAIM_MAP.tsv`) are retained byte-identical to release `v2`.
- **Strict exclusions:** No concrete geometric realization on a curve, Jacobian, or abelian variety is constructed or certified here (the library's `lemma21SourceInputsWitness` in `Proofs/NonVacuity.lean` witnesses syntactic consistency only, with `DBar = ℕ`, `genus = 0`, and trivial groups). No Section 3 descent, Section 1 or Corollary 1.2 density, or full Poonen–Voloch conclusion is asserted. The isolated field lemma and the other 20 library declarations remain outside this comparison.

## What to read

- **[lean/RegistryChallenge.lean](lean/RegistryChallenge.lean)** — Standalone Mathlib-only Challenge stating `PoonenVoloch.Paper.lemma_2_1_from_sources` and all definitions it uses (one deliberate `sorry` placeholder).
- **[lean/RegistrySolution.lean](lean/RegistrySolution.lean)** — Exact zero-`sorry` Solution proving `PoonenVoloch.Paper.lemma_2_1_from_sources` from the unchanged `PoonenVoloch` proof library.
- **[lean/comparator.json](lean/comparator.json)** and **[lean/formalization.yaml](lean/formalization.yaml)** — Comparator configuration and structured metadata for this single-theorem comparison.
- **[lean/README.md](lean/README.md)** — Build and verification commands for both this standalone comparison and the full 21-declaration library.

## Proof architecture

1. **[lean/PoonenVoloch/Proofs/SourceConstructions.lean](lean/PoonenVoloch/Proofs/SourceConstructions.lean)** (`exists_finite_tuple_reduced_fiber`, `buildInterpolationContext`): selects a minimal finite translate intersection in the well-founded order `ClosedSubE`, applies `stab_char` and `stabZ_eq_origin` to identify it with `reducedOrigin`, invokes `zmt_nakayama_generic_iso` to obtain `(W0, invFirst)`, and combines `bezout_factors_WOf` with `extend_invFirstOf` to build `InterpolationContext`.
2. **[lean/PoonenVoloch/Proofs/InterpolationCore.lean](lean/PoonenVoloch/Proofs/InterpolationCore.lean)**: proves unconditionally in Mathlib rank stabilization over decreasing power subfields `M^{q^a}`, simultaneous Frobenius-exponent nonvanishing, and general Euclidean-lattice torus covering and pigeonhole small-degree difference bounds.
3. **[lean/PoonenVoloch/Proofs/Interpolation.lean](lean/PoonenVoloch/Proofs/Interpolation.lean)** (`lemma_2_1_interpolation`): chooses admissible Frobenius exponents from the tensor step data, applies the torus pigeonhole bound and inverse-map pullback to reconstruct maps into `Z` of normalized degree `o(q^n)` agreeing with Frobenius shifts of `psi` on large subsets, compares `rr_fiber_lower` against `jacobian_card_bound` to obtain a uniform bound on the error homomorphism image whose factorial supplies a single `R : ℕ+`, removes the linear error at each fixed point by divisibility (`mul_surjective_JBar`) and eventual divisibility of `seq`, and eliminates the remaining constant translation error using nonconcentration (`hits_proper_little_o`, `translate_proper_or_stab`) and the input premise `Z_trivial_stab`. The `genus = 0` branch uses constant maps via `genus_zero_const`.

## License

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE).
