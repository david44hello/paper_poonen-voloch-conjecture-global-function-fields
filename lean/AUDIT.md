# Kernel axiom audit

Lean reported dependencies for 21 distinct declarations in 21 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `PoonenVoloch.Paper.corollary_1_2_constant_ambient` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `PoonenVoloch.Paper.corollary_1_2_density` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `PoonenVoloch.Paper.lemma_2_1_from_sources` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `PoonenVoloch.Paper.lemma_2_1_interpolation` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `PoonenVoloch.Paper.lemma_2_1_power_subfield_stabilization` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `PoonenVoloch.Paper.lemma_2_1_torus_pigeonhole` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `PoonenVoloch.Paper.lemma_4_2_avoidance` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `PoonenVoloch.Paper.lemma_4_2_from_sources` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `PoonenVoloch.Paper.lemma_4_2_galois_cocycle_core` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `PoonenVoloch.Paper.lemma_4_3_and_split_from_sources` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `PoonenVoloch.Paper.lemma_4_3_product_cover` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `PoonenVoloch.Paper.non_vacuity_all_contexts` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `PoonenVoloch.Paper.non_vacuity_source_inputs` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `PoonenVoloch.Paper.profinite_lifting_fg` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `PoonenVoloch.Paper.proposition_3_1_constant_descent` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `PoonenVoloch.Paper.proposition_3_1_from_sources` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `PoonenVoloch.Paper.proposition_3_1_laurent_fixed_field` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `PoonenVoloch.Paper.theorem_1_1_and_cor_1_2_from_sources` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `PoonenVoloch.Paper.theorem_1_1_main` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `PoonenVoloch.Paper.theorem_4_1_closure` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `PoonenVoloch.Paper.theorem_4_1_from_sources` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
