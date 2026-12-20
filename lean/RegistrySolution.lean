-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PoonenVoloch.Defs.SourcePrimitives
import PoonenVoloch.Proofs.Interpolation
import PoonenVoloch.Proofs.SourceConstructions

public section

namespace PoonenVoloch.Paper

/-- Solution for `PoonenVoloch.Paper.lemma_2_1_from_sources`, reusing the verified proofs
`PoonenVoloch.Proofs.exists_finite_tuple_reduced_fiber`,
`PoonenVoloch.Proofs.buildInterpolationContext`, and
`PoonenVoloch.Proofs.lemma_2_1_interpolation` from the frozen `PoonenVoloch` library. -/
theorem lemma_2_1_from_sources (S : Lemma21SourceInputs) :
    (∃ (k : ℕ) (_ : 1 ≤ k) (z : Fin (k + 1) → S.EBar),
      (∀ i, z i ∈ S.Z) ∧
      finiteInterTrans S.interSub S.translateSub S.Z_sub z = S.reducedOrigin) ∧
    (∀ P : S.DBar, S.psi P ∈ S.Z) ∧
    ∃ (sub : ℕ → ℕ) (f : ℕ → S.Morphism) (e : ℕ → ℕ) (R : ℕ+),
      StrictMono sub ∧
      (∀ k P, S.evalMorph (f k) P ∈ S.Z) ∧
      Filter.Tendsto (fun k => S.degMorph (f k) / (S.q : ℝ) ^ (S.seq (sub k)))
        Filter.atTop (nhds 0) ∧
      (∀ k, e k ≤ S.seq (sub k) / 2) ∧
      (∀ k, ∀ P ∈ S.D_k (S.seq (sub k)),
        (R : ℕ) • (S.evalMorph (f k) P - (S.frobE^[e k]) (S.psi P)) = 0) ∧
      (∀ P : S.DBar, ∀ᶠ k in Filter.atTop,
        S.evalMorph (f k) P = (S.frobE^[e k]) (S.psi P)) :=
  ⟨PoonenVoloch.Proofs.exists_finite_tuple_reduced_fiber S,
   PoonenVoloch.Proofs.lemma_2_1_interpolation
     (PoonenVoloch.Proofs.buildInterpolationContext S)⟩

end PoonenVoloch.Paper
