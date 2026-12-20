-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Separation.Hausdorff
public import PoonenVoloch.Defs.MainTheorem
public import PoonenVoloch.Proofs.Density

/-!
# Section 1: Proofs of Theorem 1.1, Corollary 1.2, and Constant-Ambient Density

Proves:
- `theorem_1_1_main_of`: full proof of Theorem 1.1 (Eq. (1) four-way Brauer--Manin /
  adelic closure equality and Eq. (2) density dichotomy) from Theorem 4.1, explicitly
  combining OpenAI Divisors Theorem 1.2, Creutz Theorem 6.4(3) (with the empty-set case
  proved in Lean), Gabber / de Jong Theorem 1.1, and Poonen--Voloch Proposition 4.1.
- `corollary_1_2_density_of`: full proof of Corollary 1.2 (Part (a) via Dirichlet series
  asymptotics from `Proofs/Density.lean`, Part (b) via compact Hausdorff projection).
- `corollary_1_2_constant_ambient_of`: full proof of BOTH forms of the constant-ambient
  positive-proportion corollary (`η q^n / n` and `η #(places of degree n)`) from
  Proposition 3.1, `positive_proportion_places_to_geom`, and `placesOfDeg_card_lower`.
-/

public section

namespace PoonenVoloch.Proofs

/-- Deduce `T(A_K)^{Br T} = \overline{T(K)}` from OpenAI Divisors Theorem 1.2 and
Creutz Theorem 6.4(3), handling the empty case directly. -/
lemma T_BM_eq_closure_TK_proof (M : MainTheoremContext) : M.T_BM = closure M.TK := by
  by_cases hne : M.T_BM.Nonempty
  · exact (M.creutz_thm_6_4 M.openai_divisors_thm_1_2 hne).2
  · have hTBM_empty : M.T_BM = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have hTK_empty : M.TK = ∅ := Set.subset_empty_iff.mp (hTBM_empty ▸ M.TK_sub_TBM)
    rw [hTBM_empty, hTK_empty, closure_empty]

/-- **Proof of Theorem 1.1**, hypothesis-parametrized on Theorem 4.1. -/
theorem theorem_1_1_main_of
    (hThm41 : ∀ {AK : Type} [AddCommGroup AK] [Module.Finite ℤ AK] {onX : Set AK}
      {x : ProfiniteElem AK} {curveK : WeilPlaceData} {seq : ℕ → ℕ}
      {hitsX : ∀ {n : ℕ}, curveK.GeomPt n → Prop} [∀ n, DecidablePred (@hitsX n)],
      ClosureContext AK onX x curveK seq hitsX → InProfiniteClosure onX x)
    (M : MainTheoremContext) :
    (closure M.XK = M.X_BM ∧
      M.X_BM = M.XA ∩ M.T_BM ∧
      M.XA ∩ M.T_BM = M.XA ∩ closure M.TK) ∧
    (∀ x ∈ M.T_BM \ closure M.XK,
      ∃ (c : ℝ) (d : ℕ) (N₀ : ℕ), 0 < c ∧ 1 ≤ d ∧
        ∀ n ≥ N₀, d ∣ n →
          c * (M.curve.q : ℝ) ^ n / (n : ℝ) ≤
            (((M.curve.placesOfDeg n).filter (fun v => x v ∉ M.Xv v)).card : ℝ)) := by
  have hTBM_eq : M.T_BM = closure M.TK := T_BM_eq_closure_TK_proof M
  -- First prove Part (b), the density dichotomy Eq. (2).
  have hpart2 : ∀ x ∈ M.T_BM \ closure M.XK,
      ∃ (c : ℝ) (d : ℕ) (N₀ : ℕ), 0 < c ∧ 1 ≤ d ∧
        ∀ n ≥ N₀, d ∣ n →
          c * (M.curve.q : ℝ) ^ n / (n : ℝ) ≤
            (((M.curve.placesOfDeg n).filter (fun v => x v ∉ M.Xv v)).card : ℝ) := by
    intro x hx
    by_contra hnot
    obtain ⟨seq, hseq, hneg⟩ :=
      negligible_failures_of_not_dichotomy M.curve (fun v => x v ∉ M.Xv v) hnot
    obtain ⟨⟨t₀, ht₀⟩, _⟩ := M.creutz_thm_6_4 M.openai_divisors_thm_1_2 ⟨x, hx.1⟩
    have hxCl : x ∈ closure M.TK := hTBM_eq ▸ hx.1
    let cc := M.mkClosureCtx t₀ ht₀ x hxCl seq hseq hneg
    have hcl_hat : InProfiniteClosure (M.onX_A t₀ ht₀) (M.toHat t₀ ht₀ x hxCl) := hThm41 cc
    exact hx.2 ((M.pv_prop_4_1_closure_iff t₀ ht₀ x hxCl).mp hcl_hat)
  -- Now deduce the four-way equality Eq. (1).
  have h1 : M.XA ∩ M.T_BM ⊆ closure M.XK := by
    intro x ⟨hxA, hxBM⟩
    by_contra hnotcl
    obtain ⟨c, d, N₀, hc, hd, hmany⟩ := hpart2 x ⟨hxBM, hnotcl⟩
    let n := max N₀ 1 * d
    have hn_ge : N₀ ≤ n := le_trans (le_max_left _ _) (Nat.le_mul_of_pos_right _ hd)
    have hn_pos : 1 ≤ n := Nat.mul_pos (lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)) hd
    have hm := hmany n hn_ge (dvd_mul_left d _)
    have hemp : (M.curve.placesOfDeg n).filter (fun v => x v ∉ M.Xv v) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro v _
      exact not_not.mpr (hxA v)
    rw [hemp, Finset.card_empty, Nat.cast_zero] at hm
    have hq_pos : (0 : ℝ) < (M.curve.q : ℝ) := by
      have : (2 : ℝ) ≤ (M.curve.q : ℝ) := by exact_mod_cast M.curve.hq
      linarith
    have hpos : 0 < c * (M.curve.q : ℝ) ^ n / (n : ℝ) := by
      have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
      positivity
    linarith
  have hXA_closed : IsClosed M.XA := by
    have heq : M.XA = ⋂ v : M.curve.Place, (fun y : ∀ w, M.Tv w => y v) ⁻¹' M.Xv v := by
      ext y; simp [MainTheoremContext.XA]
    rw [heq]
    exact isClosed_iInter fun v => (M.isClosed_Xv v).preimage (continuous_apply v)
  have hXBM_closed : IsClosed M.X_BM := by
    have hsub_closed : IsClosed (⋂ α : M.BrClassX,
        { x : { y : ∀ v, M.Tv v // ∀ v, y v ∈ M.Xv v } | M.bmSumX α x.1 = 0 }) :=
      isClosed_iInter M.bm_ortho_closed
    have himg : IsClosed (Subtype.val '' ⋂ α : M.BrClassX,
        { x : { y : ∀ v, M.Tv v // ∀ v, y v ∈ M.Xv v } | M.bmSumX α x.1 = 0 }) :=
      hXA_closed.isClosedMap_subtype_val _ hsub_closed
    have heq : M.X_BM = Subtype.val '' ⋂ α : M.BrClassX,
        { x : { y : ∀ v, M.Tv v // ∀ v, y v ∈ M.Xv v } | M.bmSumX α x.1 = 0 } := by
      rw [M.X_BM_eq]; ext x
      simp only [Set.mem_image, Set.mem_iInter, Subtype.exists]
      constructor
      · rintro ⟨hxA, hbm⟩; exact ⟨x, hxA, hbm, rfl⟩
      · rintro ⟨y, hyA, hbm, rfl⟩; exact ⟨hyA, hbm⟩
    rw [heq]
    exact himg
  have hXK_sub_XBM : M.XK ⊆ M.X_BM := by
    intro x hx
    rw [M.X_BM_eq]
    exact ⟨hx.2, M.bm_reciprocity x hx⟩
  have hXBM_sub : M.X_BM ⊆ M.XA ∩ M.T_BM := fun x hx =>
    ⟨(M.X_BM_eq ▸ hx).1, M.bm_restriction hx⟩
  have hcl_sub_XBM : closure M.XK ⊆ M.X_BM := closure_minimal hXK_sub_XBM hXBM_closed
  have heq1 : closure M.XK = M.X_BM :=
    Set.Subset.antisymm hcl_sub_XBM (Set.Subset.trans hXBM_sub h1)
  have heq2 : M.X_BM = M.XA ∩ M.T_BM :=
    Set.Subset.antisymm hXBM_sub (heq1 ▸ h1)
  have heq3 : M.XA ∩ M.T_BM = M.XA ∩ closure M.TK := by rw [hTBM_eq]
  exact ⟨⟨heq1, heq2, heq3⟩, hpart2⟩

/-- **Proof of Corollary 1.2**, hypothesis-parametrized on Theorem 4.1. -/
theorem corollary_1_2_density_of
    (hThm41 : ∀ {AK : Type} [AddCommGroup AK] [Module.Finite ℤ AK] {onX : Set AK}
      {x : ProfiniteElem AK} {curveK : WeilPlaceData} {seq : ℕ → ℕ}
      {hitsX : ∀ {n : ℕ}, curveK.GeomPt n → Prop} [∀ n, DecidablePred (@hitsX n)],
      ClosureContext AK onX x curveK seq hitsX → InProfiniteClosure onX x)
    (M : MainTheoremContext) :
    (∀ x ∈ M.T_BM,
      HasUpperDirichletDensityOne M.curve {v : M.curve.Place | x v ∈ M.Xv v} →
        x ∈ closure M.XK) ∧
    (∀ Ω : Set M.curve.Place,
      HasUpperDirichletDensityOne M.curve Ω →
        {y : ∀ v : Ω, M.Tv v.1 | ∀ v : Ω, y v ∈ M.Xv v.1} ∩
          closure (M.projOmega Ω '' M.TK) =
        closure (M.projOmega Ω '' M.XK)) := by
  have hTBM_eq : M.T_BM = closure M.TK := T_BM_eq_closure_TK_proof M
  obtain ⟨_, hpart2⟩ := theorem_1_1_main_of hThm41 M
  -- Part (a): upper Dirichlet density one forces x ∈ closure X(K).
  have hpartA : ∀ x ∈ M.T_BM,
      HasUpperDirichletDensityOne M.curve {v : M.curve.Place | x v ∈ M.Xv v} →
        x ∈ closure M.XK := by
    intro x hxBM hdens
    by_contra hnotcl
    obtain ⟨c, d, N₀, hc, hd, hmany⟩ := hpart2 x ⟨hxBM, hnotcl⟩
    have hnotdens := not_upper_dirichlet_density_one_of_many_failures M.curve
      {v : M.curve.Place | x v ∈ M.Xv v} c d N₀ hc hd (by
        intro n hn hdn
        exact le_trans (hmany n hn hdn) (le_of_eq (congrArg Nat.cast (by
          congr 1; ext v; simp))) )
    exact hnotdens hdens
  -- Part (b): compact Hausdorff projection onto Ω.
  have hpartB : ∀ Ω : Set M.curve.Place,
      HasUpperDirichletDensityOne M.curve Ω →
        {y : ∀ v : Ω, M.Tv v.1 | ∀ v : Ω, y v ∈ M.Xv v.1} ∩
          closure (M.projOmega Ω '' M.TK) =
        closure (M.projOmega Ω '' M.XK) := by
    intro Ω hΩ
    have hcont : Continuous (M.projOmega Ω) :=
      continuous_pi fun v => continuous_apply v.1
    apply Set.Subset.antisymm
    · intro y ⟨hyX, hyCl⟩
      have hcomp_img : IsCompact (M.projOmega Ω '' closure M.TK) :=
        M.isCompact_closure_TK.image hcont
      have hclosed_img : IsClosed (M.projOmega Ω '' closure M.TK) := hcomp_img.isClosed
      have hsub_img : M.projOmega Ω '' M.TK ⊆ M.projOmega Ω '' closure M.TK :=
        Set.image_mono subset_closure
      have hy_in_img : y ∈ M.projOmega Ω '' closure M.TK :=
        closure_minimal hsub_img hclosed_img hyCl
      rcases hy_in_img with ⟨x, hxClTK, rfl⟩
      have hxBM : x ∈ M.T_BM := hTBM_eq.symm ▸ hxClTK
      have hΩ_sub : Ω ⊆ {v : M.curve.Place | x v ∈ M.Xv v} := fun v hv => hyX ⟨v, hv⟩
      have hdens_x : HasUpperDirichletDensityOne M.curve {v : M.curve.Place | x v ∈ M.Xv v} := by
        intro ε hε δ hδ
        obtain ⟨s, hs1, hsδ, hr⟩ := hΩ ε hε δ hδ
        refine ⟨s, hs1, hsδ, le_trans hr ?_⟩
        classical
        unfold dirichletRatio
        have hle_num : dirichletSeries M.curve Ω s ≤
            dirichletSeries M.curve {v : M.curve.Place | x v ∈ M.Xv v} s := by
          have h1 := (dirichletSeries_eq_tsum_deg M.curve Ω s hs1).1
          have h2 := (dirichletSeries_eq_tsum_deg M.curve {v : M.curve.Place | x v ∈ M.Xv v} s hs1).1
          have heq1 : dirichletSeries M.curve Ω s =
              ∑' v : M.curve.Place, if v ∈ Ω then (M.curve.q : ℝ) ^ (-(s * (M.curve.deg v : ℝ))) else 0 := by
            unfold dirichletSeries; apply tsum_congr; intro v; by_cases hv : v ∈ Ω <;> simp [hv]
          have heq2 : dirichletSeries M.curve {v : M.curve.Place | x v ∈ M.Xv v} s =
              ∑' v : M.curve.Place,
                if v ∈ {v : M.curve.Place | x v ∈ M.Xv v}
                then (M.curve.q : ℝ) ^ (-(s * (M.curve.deg v : ℝ))) else 0 := by
            unfold dirichletSeries; apply tsum_congr; intro v
            by_cases hv : v ∈ {v : M.curve.Place | x v ∈ M.Xv v} <;> simp [hv]
          rw [heq1, heq2]
          apply h1.tsum_le_tsum _ h2
          intro v
          by_cases hv : v ∈ Ω
          · have hv2 : v ∈ {v : M.curve.Place | x v ∈ M.Xv v} := hΩ_sub hv
            simp [hv, hv2]
          · simp only [hv, ↓reduceIte]
            split_ifs <;> positivity
        have hdenom_nn : 0 ≤ dirichletSeries M.curve Set.univ s := by
          unfold dirichletSeries
          exact tsum_nonneg fun v => by split_ifs <;> positivity
        exact div_le_div_of_nonneg_right hle_num hdenom_nn
      have hx_clXK : x ∈ closure M.XK := hpartA x hxBM hdens_x
      exact image_closure_subset_closure_image hcont ⟨x, hx_clXK, rfl⟩
    · have hX_closed : IsClosed {y : ∀ v : Ω, M.Tv v.1 | ∀ v : Ω, y v ∈ M.Xv v.1} := by
        have heq : {y : ∀ v : Ω, M.Tv v.1 | ∀ v : Ω, y v ∈ M.Xv v.1} =
            ⋂ v : Ω, (fun y : ∀ w : Ω, M.Tv w.1 => y v) ⁻¹' M.Xv v.1 := by
          ext y; simp
        rw [heq]
        exact isClosed_iInter fun v => (M.isClosed_Xv v.1).preimage (continuous_apply v)
      have hsub1 : M.projOmega Ω '' M.XK ⊆ {y : ∀ v : Ω, M.Tv v.1 | ∀ v : Ω, y v ∈ M.Xv v.1} := by
        rintro _ ⟨x, ⟨_, hxA⟩, rfl⟩ v
        exact hxA v.1
      have hsub2 : M.projOmega Ω '' M.XK ⊆ M.projOmega Ω '' M.TK :=
        Set.image_mono Set.inter_subset_left
      exact Set.subset_inter (closure_minimal hsub1 hX_closed) (closure_mono hsub2)
  exact ⟨hpartA, hpartB⟩

/-- **Proof of Constant-Ambient Positive-Proportion Corollary** (Abstract & Section 1.2),
covering BOTH `η q^n / n` and `η #(places of degree n)` forms, hypothesis-parametrized
on Proposition 3.1. -/
theorem corollary_1_2_constant_ambient_of
    (hProp31 : ∀ {BK : Type} [AddCommGroup BK] {u : ProfiniteElem BK}
      {curveD : WeilPlaceData} {seq : ℕ → ℕ} {onY₀ : Set BK}
      {hitY₀ : ∀ n : ℕ, curveD.GeomPt n → Prop} [∀ n, DecidablePred (hitY₀ n)]
      (_cdc : ConstantDescentContext BK u curveD seq onY₀ hitY₀), InProfiniteClosure onY₀ u)
    (M : ConstantAmbientContext)
    (x : ∀ v, M.Tv v) (seq : ℕ → ℕ) (η : ℝ)
    (hx : x ∈ M.T_BM) (hseq : DivisibleSeq seq) (hη : 0 < η) :
    ((∀ j : ℕ,
      η * (M.curve.q : ℝ) ^ (seq j) / (seq j : ℝ) ≤
        (((M.curve.placesOfDeg (seq j)).filter (fun v => x v ∈ M.Xv v)).card : ℝ)) →
      x ∈ closure M.XK) ∧
    ((∀ j : ℕ,
      η * ((M.curve.placesOfDeg (seq j)).card : ℝ) ≤
        (((M.curve.placesOfDeg (seq j)).filter (fun v => x v ∈ M.Xv v)).card : ℝ)) →
      x ∈ closure M.XK) := by
  have hpart1 : ∀ (seq' : ℕ → ℕ) (η' : ℝ), DivisibleSeq seq' → 0 < η' →
      (∀ j : ℕ,
        η' * (M.curve.q : ℝ) ^ (seq' j) / (seq' j : ℝ) ≤
          (((M.curve.placesOfDeg (seq' j)).filter (fun v => x v ∈ M.Xv v)).card : ℝ)) →
      x ∈ closure M.XK := by
    intro seq' η' hseq' hη' hpos'
    obtain ⟨⟨t₀, ht₀⟩, hTBM_eq⟩ := M.creutz_thm_6_4 M.openai_divisors_thm_1_2 ⟨x, hx⟩
    have hxCl : x ∈ closure M.TK := hTBM_eq ▸ hx
    have hgeom : ∀ j : ℕ, η' * (M.curve.q : ℝ) ^ (seq' j) ≤
        ((Finset.univ.filter (fun P : M.curve.GeomPt (seq' j) =>
          x (M.curve.placeOf P) ∈ M.Xv (M.curve.placeOf P))).card : ℝ) := fun j =>
      positive_proportion_places_to_geom M.curve (fun v => x v ∈ M.Xv v) (seq' j) (hseq'.1 j) η' (hpos' j)
    let cdc := M.mkConstantDescentCtx t₀ ht₀ x hxCl seq' η' hseq' hη' hgeom
    have hcl : InProfiniteClosure (M.onX_A t₀ ht₀) (M.toHat t₀ ht₀ x hxCl) := hProp31 cdc
    exact (M.pv_prop_4_1_closure_iff t₀ ht₀ x hxCl).mp hcl
  refine ⟨hpart1 seq η hseq hη, fun hfrac => ?_⟩
  obtain ⟨N₀, hN₀⟩ := placesOfDeg_card_lower M.curve
  have hev : ∀ᶠ j in Filter.atTop, N₀ ≤ seq j :=
    hseq.2.1.eventually (Filter.eventually_ge_atTop N₀)
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨J₀, hJ₀⟩
  let seq' : ℕ → ℕ := fun k => seq (J₀ + k)
  have hshift : StrictMono (fun k : ℕ => J₀ + k) := fun a b hab => Nat.add_lt_add_left hab J₀
  have hseq'_div : DivisibleSeq seq' :=
    ⟨fun k => hseq.1 (J₀ + k), hseq.2.1.comp hshift.tendsto_atTop,
     fun d hd => hshift.tendsto_atTop.eventually (hseq.2.2 d hd)⟩
  apply hpart1 seq' (η / 2) hseq'_div (by linarith)
  intro k
  have hnN₀ : N₀ ≤ seq' k := hJ₀ (J₀ + k) (Nat.le_add_right J₀ k)
  have hlow := hN₀ (seq' k) hnN₀
  have h1 : (η / 2) * (M.curve.q : ℝ) ^ (seq' k) / (seq' k : ℝ) =
      η * ((1 / 2 : ℝ) * (M.curve.q : ℝ) ^ (seq' k) / (seq' k : ℝ)) := by ring
  have h2 : η * ((1 / 2 : ℝ) * (M.curve.q : ℝ) ^ (seq' k) / (seq' k : ℝ)) ≤
      η * ((M.curve.placesOfDeg (seq' k)).card : ℝ) :=
    mul_le_mul_of_nonneg_left hlow (le_of_lt hη)
  exact le_trans (h1 ▸ h2) (hfrac (J₀ + k))

end PoonenVoloch.Proofs
