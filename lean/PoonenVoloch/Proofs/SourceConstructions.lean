-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Data.Fintype.Card
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import PoonenVoloch.Defs.SourcePrimitives
public import PoonenVoloch.Proofs.Interpolation
public import PoonenVoloch.Proofs.MixedCase

/-!
# Source-Level Companion Constructions for Sections 2–4

Discharges all four companion-construction groups from verified primary-source inputs
(`PoonenVoloch.Defs.SourcePrimitives`) and feeds them directly into the proved theorems:

1. **Group 1 (`buildInterpolationContext` / `lemma_2_1_from_sources_of`):**
   Constructs `InterpolationContext` from `Lemma21SourceInputs` by proving the exact
   Frobenius-lattice agreement `β(P) = diffMap (F^{b_j} ψ P)` on `D(k_n)`, applying
   general Bézout factoring and smooth-curve inverse extension to derive
   `bezout_inverse_morph` in Lean, and feeding it into Lemma 2.1.
2. **Group 2 (`proposition_3_1_taylor_orbit_core`):**
   From `TaylorOrbitSourceData`, proves in Lean:
   (a) common Taylor increments `Δ_h = τ_h(u') - u'` across all places `w`,
   (b) all-orders Taylor invariance `τ_h(α_w) = incl_h(α_w)` of `α_w = π(u_w) - b`,
   (c) Galois equivariance `σ(α_w) + δ_σ = α_{σ w}` with `δ_σ = σ(b) - b`.
3. **Group 3 (`buildAvoidanceContext` / `lemma_4_2_from_sources_of`):**
   From `Lemma42SourceInputs`, defines the concrete Kummer cocycles into `T_{ℓ_i}`,
   proves infinite order in `H¹` and local coboundary at zero places, derives finite
   levels `a_i` with kernel index `> r` (`ker_index_gt`) from infinite image on `N`,
   derives `local_zero_gives_ker` from coboundary vanishing on trivial-action `NQuot`,
   constructs `AvoidanceContext`, and feeds it directly into `lemma_4_2_avoidance_proof`.
4. **Group 4 (`buildProductCoverContext` / `lemma_4_3_from_sources_of` & `split_from_isogInv`):**
   From `Lemma43SourceInputs`, proves `pink_rossler_traceless` (from Pink--Rössler 3.6(b)
   + tracelessness) and `rossler_creutz_exc` (from uniform Rössler 3.1 level `a` +
   profinite representative `R mod p^a` + Creutz 5.4), constructs `ProductCoverContext`,
   and feeds it directly into `lemma_4_3_product_cover_proof`; and proves `φ ∘ ρ = [mSplit]`
   from `Thm41SplitInputs`.
-/

public section

namespace PoonenVoloch.Proofs

/-! ## Group 1: Lemma 2.1 Companion Construction -/

private lemma homOfLat_T_int_iter (S : Lemma21SourceInputs) (m : ℕ)
    (v : Fin S.latRank → ℤ) (x : S.JBar) :
    S.homOfLat ((S.T_int^[m]) v) x = (S.frobE^[m]) (S.homOfLat v x) := by
  induction m generalizing v with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    rw [ih (S.T_int v), S.homOfLat_frob]

private lemma latticeEmbed_T_int_iter (S : Lemma21SourceInputs) (m : ℕ)
    (v : Fin S.latRank → ℤ) :
    latticeEmbed S.lattice ((S.T_int^[m]) v) = (S.lattice.T^[m]) (latticeEmbed S.lattice v) := by
  induction m generalizing v with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih (S.T_int v), S.T_int_compat]

private lemma frobE_iter_fixed_Ek1 (S : Lemma21SourceInputs) (m : ℕ)
    (x : S.EBar) (hx : x ∈ S.E_k 1) : (S.frobE^[m]) x = x := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, S.frobE_fixed_Ek1 x hx]

private lemma frobE_iter_add (S : Lemma21SourceInputs) (m : ℕ) (x y : S.EBar) :
    (S.frobE^[m]) (x + y) = (S.frobE^[m]) x + (S.frobE^[m]) y := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih, map_add]

/-- **Section 2.1 Finite-Tuple Reduced-Fiber Extraction (PROVED IN LEAN):**
From Noetherian well-foundedness (`WellFoundedLT ClosedSubE`), `stab_char`, and trivial
scheme-theoretic stabilizer `stabZ = reducedOrigin`, proves there exists a finite
`(k + 1)`-tuple (`k ≥ 1`, i.e., `m = k + 1 ≥ 2`) of points in `Z` whose scheme-theoretic
difference fiber `⋂_{i=0}^k (Z - z_i)` equals `reducedOrigin`! -/
theorem exists_finite_tuple_reduced_fiber (S : Lemma21SourceInputs) :
    ∃ (k : ℕ) (_ : 1 ≤ k) (z : Fin (k + 1) → S.EBar),
      (∀ i, z i ∈ S.Z) ∧
      finiteInterTrans S.interSub S.translateSub S.Z_sub z = S.reducedOrigin := by
  let ℱ : Set S.ClosedSubE :=
    { I | ∃ (k : ℕ) (_ : 1 ≤ k) (z : Fin (k + 1) → S.EBar),
      (∀ i, z i ∈ S.Z) ∧ finiteInterTrans S.interSub S.translateSub S.Z_sub z = I }
  have hℱ_ne : ℱ.Nonempty := by
    obtain ⟨z₀, hz₀⟩ := S.Z_nonempty
    exact ⟨finiteInterTrans S.interSub S.translateSub S.Z_sub (fun _ : Fin 2 => z₀),
      1, le_rfl, (fun _ => z₀), (fun _ => hz₀), rfl⟩
  let wf : WellFounded (fun a b : S.ClosedSubE => a < b) := wellFounded_lt
  obtain ⟨I_min, hI_mem, hI_min⟩ := wf.has_min ℱ hℱ_ne
  rcases hI_mem with ⟨k, hk, z, hz, hIz⟩
  -- For every w ∈ Z, appending w gives a finite intersection I' = interSub I_min (Z - w) ∈ ℱ,
  -- so minimality forces I_min ≤ Z - w!
  have hle_all : ∀ w ∈ S.Z, I_min ≤ S.translateSub S.Z_sub w := by
    intro w hw
    let z' : Fin (k + 1 + 1) → S.EBar := Fin.snoc z w
    have hz' : ∀ i : Fin (k + 1 + 1), z' i ∈ S.Z := by
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa [z'] using hw
      · simpa [z'] using hz j
    have hsnoc_eq : finiteInterTrans S.interSub S.translateSub S.Z_sub z' =
        S.interSub I_min (S.translateSub S.Z_sub w) := by
      simp only [finiteInterTrans, ← hIz]
      congr 1
      · congr 1
        funext i
        simp [z']
      · simp [z']
    have hmem' : S.interSub I_min (S.translateSub S.Z_sub w) ∈ ℱ :=
      ⟨k + 1, Nat.le_succ_of_le hk, z', hz', hsnoc_eq⟩
    have hle : S.interSub I_min (S.translateSub S.Z_sub w) ≤ I_min :=
      S.interSub_le_left I_min (S.translateSub S.Z_sub w)
    have hnotlt : ¬ S.interSub I_min (S.translateSub S.Z_sub w) < I_min := hI_min _ hmem'
    have heq : S.interSub I_min (S.translateSub S.Z_sub w) = I_min := by
      by_contra hne
      exact hnotlt (lt_of_le_of_ne hle hne)
    rw [← heq]
    exact S.interSub_le_right I_min (S.translateSub S.Z_sub w)
  have hI_le_origin : I_min ≤ S.reducedOrigin := by
    rw [← S.stabZ_eq_origin]
    exact S.stab_char I_min hle_all
  have horigin_le : ∀ {m : ℕ} (y : Fin (m + 1) → S.EBar), (∀ i, y i ∈ S.Z) →
      S.reducedOrigin ≤ finiteInterTrans S.interSub S.translateSub S.Z_sub y := by
    intro m
    induction m with
    | zero => intro y hy; exact S.origin_le_translate (y 0) (hy 0)
    | succ m ih =>
      intro y hy
      exact S.le_interSub _ _ _
        (ih (fun i => y i.castSucc) (fun i => hy i.castSucc))
        (S.origin_le_translate (y (Fin.last _)) (hy (Fin.last _)))
  have hI_eq_origin : I_min = S.reducedOrigin :=
    le_antisymm hI_le_origin (hIz ▸ horigin_le z hz)
  exact ⟨k, hk, z, hz, hIz.trans hI_eq_origin⟩

/-- Construct an `InterpolationContext` from `Lemma21SourceInputs`:
1. Proves existence of a finite `(k + 1)`-tuple (`k ≥ 1`) with reduced single-point scheme
   fiber `⋂ (Z - z_i) = reducedOrigin` (`exists_finite_tuple_reduced_fiber`);
2. Invokes general textbook `zmt_nakayama_generic_iso` to obtain `W⁰ ⊆ W_k` and `invFirst`;
3. Proves `bezout_inverse_morph` completely in Lean from `diffMap`, `isNonemptyOpenIso_inv`,
   lattice Frobenius agreement on `D(k_n)`, `bezout_factors_WOf`, and `extend_invFirstOf`! -/
@[expose] noncomputable def buildInterpolationContext (S : Lemma21SourceInputs) : InterpolationContext := by
  have hfib := exists_finite_tuple_reduced_fiber S
  let k : ℕ := Classical.choose hfib
  have hfib1 := Classical.choose_spec hfib
  have hk : 1 ≤ k := Classical.choose hfib1
  have hz_ex : ∃ z : Fin (k + 1) → S.EBar, (∀ i, z i ∈ S.Z) ∧
      finiteInterTrans S.interSub S.translateSub S.Z_sub z = S.reducedOrigin :=
    Classical.choose_spec hfib1
  have hiso_ex := S.zmt_nakayama_generic_iso k hk hz_ex
  let W0 : Set (Fin k → S.EBar) := Classical.choose hiso_ex
  have hiso1 := Classical.choose_spec hiso_ex
  let invFirst : (Fin k → S.EBar) → S.EBar := Classical.choose hiso1
  have hiso : S.IsNonemptyOpenIso k W0 invFirst := Classical.choose_spec hiso1
  exact {
    q := S.q
    hq := S.hq
    genus := S.genus
    DBar := S.DBar
    EBar := S.EBar
    JBar := S.JBar
    frobE := S.frobE
    Z := S.Z
    Z_frob_iff := S.Z_frob_iff
    Z_trivial_stab := S.Z_trivial_stab
    D_k := S.D_k
    D_k_cover := S.D_k_cover
    J_k := S.J_k
    J_k_cover := S.J_k_cover
    E_k := S.E_k
    fintypeTorsion := S.fintypeTorsion
    frobE_maps_Ek := S.frobE_maps_Ek
    frobE_fixed_Ek1 := S.frobE_fixed_Ek1
    abel := S.abel
    abel_mem_Jk := S.abel_mem_Jk
    abel_diff_generate := S.abel_diff_generate
    Morphism := S.Morphism
    evalMorph := S.evalMorph
    degMorph := S.degMorph
    degMorph_nonneg := S.degMorph_nonneg
    constMorph := S.constMorph
    eval_constMorph := S.eval_constMorph
    deg_constMorph := S.deg_constMorph
    linPart := S.linPart
    transPart := S.transPart
    morph_decomp := S.morph_decomp
    linPart_maps_Jk := S.linPart_maps_Jk
    genus_zero_const := S.genus_zero_const
    psi := S.psi
    approx := S.approx
    approx_eventual_eq := S.approx_eventual_eq
    basePointD := S.basePointD
    seq := S.seq
    seq_div := S.seq_div
    eta := S.eta
    eta_pos := S.eta_pos
    hits := S.hits
    hits_sub_Dk := S.hits_sub_Dk
    hits_card := S.hits_card
    hits_in_Z := S.hits_in_Z
    ProperClosedZ := S.ProperClosedZ
    memProperZ := S.memProperZ
    hits_proper_little_o := S.hits_proper_little_o
    translate_proper_or_stab := S.translate_proper_or_stab
    latRank := S.latRank
    lattice := S.lattice
    lattice_q_eq := S.lattice_q_eq
    homOfLat := fun v => S.homOfLat v
    lam_n := S.lam_n
    lam_n_agrees_approx := S.lam_n_agrees_approx
    diffArity := k
    hdiffArity := hk
    h_eq := S.h_eq_of k hk W0 invFirst hiso
    h_eq_pos := S.h_eq_of_pos k hk W0 invFirst hiso
    C_inv := S.C_inv_of k hk W0 invFirst hiso
    C_inv_pos := S.C_inv_of_pos k hk W0 invFirst hiso
    FuncFieldZ := S.FuncFieldZ
    powerSpec := S.powerSpec
    tensorStep := S.tensorStepOf k hk W0 invFirst hiso
    excOfValid := fun {N} a ha_mono ha_val =>
      S.excOfValidOf k hk W0 invFirst hiso a ha_mono ha_val
    bezout_inverse_morph := fun {N} a ha_mono ha_val j idx γ hidx hbez => by
      let n := S.seq j
      have hn1 : 1 ≤ n := S.seq_div.1 j
      let Z_exc := S.excOfValidOf k hk W0 invFirst hiso a ha_mono ha_val
      let A := (S.hits j).filter (fun P => ¬ S.memProperZ (S.psi P) Z_exc)
      let α : Fin k → (Fin S.latRank → ℤ) := fun i =>
        ((S.T_int^[a (idx i.succ)]) (S.lam_n n) - (S.T_int^[a (idx 0)]) (S.lam_n n)) -
          ((S.T_int^[n]) (γ i) - γ i)
      have hα_embed : ∀ i : Fin k,
          latticeEmbed S.lattice (α i) =
            ((S.lattice.T^[a (idx i.succ)]) (latticeEmbed S.lattice (S.lam_n n)) -
              (S.lattice.T^[a (idx 0)]) (latticeEmbed S.lattice (S.lam_n n))) -
              ((S.lattice.T^[n]) (latticeEmbed S.lattice (γ i)) - latticeEmbed S.lattice (γ i)) := by
        intro i
        have hlin_sub : ∀ u v : Fin S.latRank → ℤ,
            latticeEmbed S.lattice (u - v) = latticeEmbed S.lattice u - latticeEmbed S.lattice v := by
          intro u v
          dsimp [latticeEmbed]
          rw [← map_sub]
          congr 1; ext l; simp
        dsimp only [α]
        rw [hlin_sub, hlin_sub, hlin_sub,
          latticeEmbed_T_int_iter, latticeEmbed_T_int_iter, latticeEmbed_T_int_iter]
      have hβ_eq_diff : ∀ P ∈ S.D_k n,
          (fun i : Fin k => S.homOfLat (α i) (S.abel P)) =
            diffMap (fun m : Fin (k + 1) => (S.frobE^[a (idx m)]) (S.psi P)) := by
        intro P hP
        have habel : S.abel P ∈ S.J_k n := S.abel_mem_Jk n P hP
        obtain ⟨t₁, ht₁⟩ := S.lam_n_agrees_approx n hn1
        have hevP := S.approx_eventual_eq P
        rw [Filter.eventually_atTop] at hevP
        rcases hevP with ⟨t₂, ht₂⟩
        let t := max t₁ t₂
        have hpsi_eq : S.psi P = S.homOfLat (S.lam_n n) (S.abel P) + (S.transPart (S.approx t)).1 := by
          rw [← ht₂ t (le_max_right _ _), S.morph_decomp, ← ht₁ t (le_max_left _ _) (S.abel P) habel]
        have htrans_mem : (S.transPart (S.approx t)).1 ∈ S.E_k 1 := (S.transPart (S.approx t)).2
        ext i
        dsimp only [α, diffMap]
        rw [map_sub, map_sub, map_sub]
        change (S.homOfLat ((S.T_int^[a (idx i.succ)]) (S.lam_n n)) (S.abel P) -
            S.homOfLat ((S.T_int^[a (idx 0)]) (S.lam_n n)) (S.abel P)) -
            (S.homOfLat ((S.T_int^[n]) (γ i)) (S.abel P) - S.homOfLat (γ i) (S.abel P)) =
          (S.frobE^[a (idx i.succ)]) (S.psi P) - (S.frobE^[a (idx 0)]) (S.psi P)
        rw [homOfLat_T_int_iter, homOfLat_T_int_iter, homOfLat_T_int_iter,
          S.homOfLat_frob_pow_eq_on_Jk (γ i) n (S.abel P) hn1 habel, sub_self, sub_zero,
          hpsi_eq, frobE_iter_add, frobE_iter_add,
          frobE_iter_fixed_Ek1 S _ _ htrans_mem, frobE_iter_fixed_Ek1 S _ _ htrans_mem]
        abel
      have hA_sub_Dk : A ⊆ S.D_k n := Finset.Subset.trans (Finset.filter_subset _ _) (S.hits_sub_Dk j)
      have hA_in_W0 : ∀ P ∈ A, (fun i => S.homOfLat (α i) (S.abel P)) ∈ W0 := by
        intro P hP
        rw [hβ_eq_diff P (hA_sub_Dk hP)]
        have hPhit : P ∈ S.hits j := (Finset.mem_filter.mp hP).1
        have hPnotExc : ¬ S.memProperZ (S.psi P) Z_exc := (Finset.mem_filter.mp hP).2
        exact S.good_tuple_in_W0Of k hk W0 invFirst hiso a ha_mono ha_val idx hidx
          (S.psi P) (S.hits_in_Z j P hPhit) hPnotExc
      have hA_in_W : ∀ P ∈ A, (fun i => S.homOfLat (α i) (S.abel P)) ∈ S.WOf k :=
        fun P hP => S.isNonemptyOpenIso_sub hiso (hA_in_W0 P hP)
      have hdeg_eq : (∑ i : Fin k, ‖latticeEmbed S.lattice (α i)‖ ^ 2) =
          ∑ i : Fin k,
            ‖((S.lattice.T^[a (idx i.succ)]) (latticeEmbed S.lattice (S.lam_n n)) -
              (S.lattice.T^[a (idx 0)]) (latticeEmbed S.lattice (S.lam_n n))) -
              ((S.lattice.T^[n]) (latticeEmbed S.lattice (γ i)) - latticeEmbed S.lattice (γ i))‖ ^ 2 := by
        apply Finset.sum_congr rfl; intro i _; rw [hα_embed i]
      have hbez' : S.h_eq_of k hk W0 invFirst hiso *
          (∑ i : Fin k, ‖latticeEmbed S.lattice (α i)‖ ^ 2) < (A.card : ℝ) := by
        rw [hdeg_eq]; exact hbez
      have hβ_in_W : ∀ P : S.DBar, (fun i => S.homOfLat (α i) (S.abel P)) ∈ S.WOf k :=
        S.bezout_factors_WOf k hk W0 invFirst hiso n α A hn1 hA_sub_Dk hA_in_W hbez'
      have hA_nonempty : A.Nonempty := by
        have hnn : 0 ≤ S.h_eq_of k hk W0 invFirst hiso *
            (∑ i : Fin k, ‖latticeEmbed S.lattice (α i)‖ ^ 2) :=
          mul_nonneg (le_of_lt (S.h_eq_of_pos k hk W0 invFirst hiso))
            (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        have hpos : (0 : ℝ) < (A.card : ℝ) := lt_of_le_of_lt hnn hbez'
        exact Finset.card_pos.mp (Nat.cast_pos.mp hpos)
      rcases hA_nonempty with ⟨P₀, hP₀⟩
      obtain ⟨f, hfZ, hfdeg, hfinv⟩ :=
        S.extend_invFirstOf k hk W0 invFirst hiso α hβ_in_W ⟨P₀, hA_in_W0 P₀ hP₀⟩
      refine ⟨f, hfZ, hdeg_eq ▸ hfdeg, fun P hP => ?_⟩
      rw [hfinv P (hA_in_W0 P hP), hβ_eq_diff P (hA_sub_Dk hP)]
      have hPhit : P ∈ S.hits j := (Finset.mem_filter.mp hP).1
      have hZ_iter : ∀ m : Fin (k + 1), (S.frobE^[a (idx m)]) (S.psi P) ∈ S.Z := by
        intro m
        have hiter : ∀ j' : ℕ, ∀ z ∈ S.Z, (S.frobE^[j']) z ∈ S.Z := by
          intro j'; induction j' with
          | zero => intro z hz; exact hz
          | succ j' ih => intro z hz; rw [Function.iterate_succ_apply']; exact (S.Z_frob_iff _).mpr (ih z hz)
        exact hiter (a (idx m)) (S.psi P) (S.hits_in_Z j P hPhit)
      exact S.isNonemptyOpenIso_inv hiso (fun m => (S.frobE^[a (idx m)]) (S.psi P)) hZ_iter
        (hβ_eq_diff P (hA_sub_Dk hP) ▸ hA_in_W0 P hP)
    jacobian_card_bound := S.jacobian_card_bound
    rr_const := S.rr_const
    rr_const_pos := S.rr_const_pos
    rr_threshold := S.rr_threshold
    rr_fiber_lower := S.rr_fiber_lower
    mul_surjective_JBar := S.mul_surjective_JBar
  }

/-! ## Group 2: Proposition 3.1 Taylor & Orbit Core Derivations (Eqs. (5)–(6)) -/

/-- **Unconditional RREF Pivot Uniqueness Theorem (Section 3, public lines 516–524):**
Over ANY commutative ring `R`, if two `m × n` matrices `M₁, M₂` are in reduced row echelon
form with the same pivot columns `piv` (`M₁ i (piv j) = δ_{ij}` and `M₂ l (piv j) = δ_{lj}`)
and every row of `M₁` lies in the `R`-row-space of `M₂` (`M₁ i c = ∑ l, C i l * M₂ l c`),
then `C` is the identity matrix (`C i j = δ_{ij}`) and `M₁ = M₂` entrywise! -/
theorem rref_pivot_unique {R : Type*} [CommRing R] {m n : ℕ}
    (M₁ M₂ : Fin m → Fin n → R) (piv : Fin m → Fin n)
    (hM₁ : ∀ i j : Fin m, M₁ i (piv j) = if i = j then 1 else 0)
    (hM₂ : ∀ i j : Fin m, M₂ i (piv j) = if i = j then 1 else 0)
    (C : Fin m → Fin m → R)
    (hrow : ∀ (i : Fin m) (c : Fin n), M₁ i c = ∑ l : Fin m, C i l * M₂ l c) :
    (∀ i j : Fin m, C i j = if i = j then 1 else 0) ∧
    (∀ (i : Fin m) (c : Fin n), M₁ i c = M₂ i c) := by
  have hC : ∀ i j : Fin m, C i j = if i = j then 1 else 0 := by
    intro i j
    have hev := hrow i (piv j)
    rw [hM₁ i j] at hev
    have hsum : ∑ l : Fin m, C i l * M₂ l (piv j) = C i j := by
      calc ∑ l : Fin m, C i l * M₂ l (piv j)
          = ∑ l : Fin m, if l = j then C i l else 0 := by
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [hM₂ l j]
            split_ifs <;> simp
        _ = C i j := by simp
    rw [hsum] at hev
    exact hev.symm
  refine ⟨hC, fun i c => ?_⟩
  rw [hrow i c]
  calc ∑ l : Fin m, C i l * M₂ l c
      = ∑ l : Fin m, if l = i then M₂ l c else 0 := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [hC i l]
        by_cases hli : l = i
        · subst hli; simp
        · have hil : i ≠ l := Ne.symm hli
          simp [hli, hil]
    _ = M₂ i c := by simp

/-- **Section 3 Complete Orbit Derivation (Eqs. (5)–(6), RREF Descent, Trivial Stabilizer,
Taylor Invariance, and Galois Equivariance)** — ALL PROVED IN LEAN from `TaylorOrbitSourceData`:
1. Common global Taylor increment `Δ_h = τ_h(u') - incl_h(u')` matching `τ_h(u_w) - u_w` at all `w`,
   together with **Eq. (5)**: `τ_h Y = Y_{R_h} + Δ_h` (from hitting points + schematic density +
   flatness/Nakayama over `R_h`) AND **Eq. (6b)**: `τ_h b_w - b_w = π(Δ_h)` (from orbit invariance
   `τ_h W = W_{R_h}` + `rref_pivot_unique` + `orbit_descent_coord`);
2. **RREF `k`-descent:** every entry of `rrefMat d` lies in `k` (`IsConstCoeff`);
3. **Trivial scheme stabilizer of `Z ⊂ E`:** `stabE_Z = originE` (from faithful flatness `preimagePi_inj`
   and `π⁻¹(Stab_E(Z)) = S = π⁻¹(0)`);
4. Exact all-orders Taylor invariance `τ_h(α_w) = incl_h(α_w)` for `α_w = π(u_w) - b_w`! -/
theorem proposition_3_1_taylor_orbit_core {BK : Type} [AddCommGroup BK] {u : ProfiniteElem BK}
    (T : TaylorOrbitSourceData BK u) :
    (∀ h : ℕ, ∃ u' : BK,
      (∀ w : T.PlaceL,
        T.tauH h w (T.uLoc w) - T.inclH h w (T.uLoc w) =
          T.tauH h w (T.locEval w u') - T.inclH h w (T.locEval w u')) ∧
      T.Y_tauRh h = T.transSubRh h (T.tauGlobal h u' - T.inclGlobal h u') (T.Y_baseRh h) ∧
      (∀ w : T.PlaceL,
        T.tauE h w (T.bLoc w) - T.inclE h w (T.bLoc w) =
          T.piRh h w (T.evalRhAt h w (T.tauGlobal h u' - T.inclGlobal h u')))) ∧
    (∀ (d : T.RrefDeg) (i : Fin (T.rrefRows d)) (c : Fin (T.rrefCols d)),
      T.IsConstCoeff (T.rrefMat d i c)) ∧
    T.stabE_Z = T.originE ∧
    (∀ (h : ℕ) (w : T.PlaceL),
      T.tauE h w (T.piLoc w (T.uLoc w) - T.bLoc w) =
        T.inclE h w (T.piLoc w (T.uLoc w) - T.bLoc w)) := by
  -- Step 1: Common Taylor increment u'_h from Frobenius kernel killing [p^a].
  have hcommon : ∀ h : ℕ, ∃ u' : BK, ∀ w : T.PlaceL,
      T.tauH h w (T.uLoc w) - T.inclH h w (T.uLoc w) =
        T.tauH h w (T.locEval w u') - T.inclH h w (T.locEval w u') := by
    intro h
    obtain ⟨a, ha⟩ := T.frob_kills_taylor_ker h
    let pa : ℕ+ := ⟨T.primeP ^ a, pow_pos T.hp.pos a⟩
    obtain ⟨u', hu'⟩ := QuotientAddGroup.mk_surjective (u.1 pa)
    refine ⟨u', fun w => ?_⟩
    obtain ⟨z, hz⟩ := T.uLoc_congr w pa u' hu'.symm
    have hkill : T.tauH h w (T.uLoc w - T.locEval w u') =
        T.inclH h w (T.uLoc w - T.locEval w u') := by
      rw [hz]; exact ha w z
    rw [map_sub, map_sub] at hkill
    exact sub_eq_sub_iff_sub_eq_sub.mpr hkill
  -- Step 2: PROVE Eq. (5) τ_h Y = Y_{R_h} + Δ_h from hitting points + schematic density + flatness/Nakayama!
  have heq5 : ∀ (h : ℕ) (u' : BK),
      (∀ w : T.PlaceL, T.tauH h w (T.uLoc w) - T.inclH h w (T.uLoc w) =
        T.tauH h w (T.locEval w u') - T.inclH h w (T.locEval w u')) →
      T.Y_tauRh h = T.transSubRh h (T.tauGlobal h u' - T.inclGlobal h u') (T.Y_baseRh h) := by
    intro h u' hu'
    let Δ := T.tauGlobal h u' - T.inclGlobal h u'
    have hmem_neg : ∀ w ∈ T.HitPlace,
        T.memSubRh h w (T.inclH h w (T.uLoc w)) (T.transSubRh h (-Δ) (T.Y_tauRh h)) := by
      intro w hw
      have hhit := T.mem_transSubRh h w (-Δ) (T.Y_tauRh h) (T.tauH h w (T.uLoc w))
        (T.hit_tau_mem_Y_tauRh h w hw)
      have heval : T.tauH h w (T.uLoc w) + T.evalRhAt h w (-Δ) = T.inclH h w (T.uLoc w) := by
        dsimp only [Δ]
        rw [map_neg, map_sub, T.evalRhAt_tauGlobal, T.evalRhAt_inclGlobal, ← hu' w]
        abel
      rwa [heval] at hhit
    have hsub : T.SubRh h (T.Y_baseRh h) (T.transSubRh h (-Δ) (T.Y_tauRh h)) :=
      T.density_inclusion_Rh h (T.transSubRh h (-Δ) (T.Y_tauRh h)) hmem_neg
    have hneg_eq : T.transSubRh h (-Δ) (T.Y_tauRh h) = T.Y_baseRh h :=
      T.flat_nakayama_eq_Rh h Δ (T.tau_sub_incl_zeroModT h u') hsub
    calc T.Y_tauRh h = T.transSubRh h 0 (T.Y_tauRh h) := (T.transSubRh_zero h _).symm
      _ = T.transSubRh h (Δ + -Δ) (T.Y_tauRh h) := by rw [add_neg_cancel]
      _ = T.transSubRh h Δ (T.transSubRh h (-Δ) (T.Y_tauRh h)) := T.transSubRh_add h Δ (-Δ) _
      _ = T.transSubRh h Δ (T.Y_baseRh h) := by rw [hneg_eq]
  -- Step 3: PROVE scheme-theoretic orbit invariance τ_h W = W_{R_h} AND RREF k-descent via rref_pivot_unique!
  have horbit_scheme : ∀ h : ℕ,
      T.orbitImageRh h (T.Y_tauRh h) = T.orbitImageRh h (T.Y_baseRh h) := by
    intro h
    obtain ⟨u', hu'⟩ := hcommon h
    rw [heq5 h u' hu', T.orbitImageRh_trans]
  have hrref_const : ∀ (d : T.RrefDeg) (i : Fin (T.rrefRows d)) (c : Fin (T.rrefCols d)),
      T.IsConstCoeff (T.rrefMat d i c) := by
    intro d i c
    apply T.laurent_fixed_const
    intro h
    obtain ⟨C, hC⟩ := T.rref_same_row_space h d (horbit_scheme h)
    have hM₁ : ∀ a b : Fin (T.rrefRows d),
        T.tauCoeff h (T.rrefMat d a (T.rrefPiv d b)) = if a = b then 1 else 0 := by
      intro a b
      rw [T.rref_is_pivot d a b]
      split_ifs <;> simp
    have hM₂ : ∀ a b : Fin (T.rrefRows d),
        T.inclCoeff h (T.rrefMat d a (T.rrefPiv d b)) = if a = b then 1 else 0 := by
      intro a b
      rw [T.rref_is_pivot d a b]
      split_ifs <;> simp
    exact (rref_pivot_unique (fun a col => T.tauCoeff h (T.rrefMat d a col))
      (fun a col => T.inclCoeff h (T.rrefMat d a col)) (T.rrefPiv d) hM₁ hM₂ C hC).2 i c
  -- Step 4: Descend the orbit coordinate STRICTLY on this orbit W_{R_h} and PROVE Eq. (6b)!
  obtain ⟨orbCoordRh, horb_trans, horb_tau, horb_base⟩ := T.orbit_descent_coord hrref_const
  have heq6b : ∀ (h : ℕ) (u' : BK),
      (∀ w : T.PlaceL, T.tauH h w (T.uLoc w) - T.inclH h w (T.uLoc w) =
        T.tauH h w (T.locEval w u') - T.inclH h w (T.locEval w u')) →
      ∀ w : T.PlaceL,
        T.tauE h w (T.bLoc w) - T.inclE h w (T.bLoc w) =
          T.piRh h w (T.evalRhAt h w (T.tauGlobal h u' - T.inclGlobal h u')) := by
    intro h u' hu' w
    let Δ := T.tauGlobal h u' - T.inclGlobal h u'
    have h5 : T.Y_tauRh h = T.transSubRh h Δ (T.Y_baseRh h) := heq5 h u' hu'
    have hpt_eq : T.hilbPtRh h (T.Y_tauRh h) = T.hilbTransRh h Δ (T.hilbPtRh h (T.Y_baseRh h)) := by
      rw [h5, T.hilbPtRh_trans]
    have htau_mem : ∃ a : T.BRhGlobal h,
        T.hilbPtRh h (T.Y_tauRh h) = T.hilbTransRh h a (T.hilbPtRh h (T.Y_baseRh h)) :=
      ⟨Δ, hpt_eq⟩
    have hbase_mem : ∃ a : T.BRhGlobal h,
        T.hilbPtRh h (T.Y_baseRh h) = T.hilbTransRh h a (T.hilbPtRh h (T.Y_baseRh h)) :=
      ⟨0, (T.hilbTransRh_zero h _).symm⟩
    have hshift_mem : ∃ a : T.BRhGlobal h,
        T.hilbTransRh h Δ (T.hilbPtRh h (T.Y_baseRh h)) =
          T.hilbTransRh h a (T.hilbPtRh h (T.Y_baseRh h)) :=
      ⟨Δ, rfl⟩
    have hsub_eq : (⟨T.hilbPtRh h (T.Y_tauRh h), htau_mem⟩ :
        { p : T.HilbPtRh h // ∃ a : T.BRhGlobal h, p = T.hilbTransRh h a (T.hilbPtRh h (T.Y_baseRh h)) }) =
        ⟨T.hilbTransRh h Δ (T.hilbPtRh h (T.Y_baseRh h)), hshift_mem⟩ :=
      Subtype.ext hpt_eq
    have hpt : orbCoordRh h w ⟨T.hilbPtRh h (T.Y_tauRh h), htau_mem⟩ =
        orbCoordRh h w ⟨T.hilbPtRh h (T.Y_baseRh h), hbase_mem⟩ + T.piRh h w (T.evalRhAt h w Δ) := by
      rw [hsub_eq]
      exact horb_trans h w Δ ⟨T.hilbPtRh h (T.Y_baseRh h), hbase_mem⟩ hshift_mem
    rw [horb_tau h w htau_mem, horb_base h w] at hpt
    exact sub_eq_of_eq_add' hpt
  -- Step 5: PROVE trivial scheme stabilizer Stab_E(Z) = 0 from faithful flatness!
  have hstab : T.stabE_Z = T.originE :=
    T.preimagePi_inj (T.preimage_stabE_Z.trans T.preimage_originE.symm)
  -- Step 6: Exact cancellation of π(Δ_h) proves τ_h(α_w) = incl_h(α_w) at all orders h!
  have hinv : ∀ (h : ℕ) (w : T.PlaceL),
      T.tauE h w (T.piLoc w (T.uLoc w) - T.bLoc w) =
        T.inclE h w (T.piLoc w (T.uLoc w) - T.bLoc w) := by
    intro h w
    obtain ⟨u', hu'⟩ := hcommon h
    have hb := heq6b h u' hu' w
    have hu_eq : T.tauE h w (T.piLoc w (T.uLoc w)) - T.inclE h w (T.piLoc w (T.uLoc w)) =
        T.piRh h w (T.evalRhAt h w (T.tauGlobal h u' - T.inclGlobal h u')) := by
      rw [map_sub, T.evalRhAt_tauGlobal, T.evalRhAt_inclGlobal, ← hu' w, map_sub,
        T.pi_comm_tau, T.pi_comm_incl]
    have hdiff : T.tauE h w (T.piLoc w (T.uLoc w)) - T.inclE h w (T.piLoc w (T.uLoc w)) =
        T.tauE h w (T.bLoc w) - T.inclE h w (T.bLoc w) := by
      rw [hu_eq, hb]
    rw [map_sub, map_sub]
    exact sub_eq_sub_iff_sub_eq_sub.mp hdiff
  exact ⟨fun h => let ⟨u', hu'⟩ := hcommon h; ⟨u', hu', heq5 h u' hu', heq6b h u' hu'⟩,
    hrref_const, hstab, hinv⟩

/-- **Section 3 Recovery of All Local Points on `Y` and Galois Invariance `σ Y = Y` (PROVED IN LEAN):**
1. Uses Lemma 2.1 (`lemma_2_1_interpolation`) on `buildInterpolationContext ((S.interpPre od).toLemma21SourceInputs hstab)`
   to obtain `hpsiZ : ∀ P, psi P ∈ Z`;
2. Uses Eq. (6a) (`memY_of_pi_sub_b_in_Z`) and `placeOfD_surj` to PROVE `∀ w, uLoc w ∈ Y_subL`;
3. Uses `uLoc_gal_inv`, intersection `Y ∩ σ Y`, schematic density `density_Y_of_all_uLoc`, and `σ⁻¹`
   to PROVE `∀ σ : Gal, galSubY σ Y_subL = Y_subL`! -/
theorem prop31_all_local_and_gal_inv_Y
    {BK : Type} [AddCommGroup BK] {u : ProfiniteElem BK}
    {curveD : WeilPlaceData} {seq : ℕ → ℕ}
    {onY₀ : Set BK} {hitY₀ : ∀ n : ℕ, curveD.GeomPt n → Prop}
    [∀ n, DecidablePred (hitY₀ n)]
    (S : Prop31SourceInputs BK u curveD seq onY₀ hitY₀)
    {Y sub η' hsub hη' hpos hlittleo}
    (od : S.MinimalOrbitData Y sub η' hsub hη' hpos hlittleo) :
    (∀ w : (S.taylorData od).PlaceL,
      (S.taylorData od).memSubBL w ((S.taylorData od).uLoc w) (S.taylorData od).Y_subL) ∧
    (∀ σ : (S.taylorData od).Gal,
      (S.taylorData od).galSubY σ (S.taylorData od).Y_subL = (S.taylorData od).Y_subL) := by
  let T := S.taylorData od
  obtain ⟨_, _, hstab, hinv⟩ := proposition_3_1_taylor_orbit_core T
  let L21 := (S.interpPre od).toLemma21SourceInputs hstab
  have hpsiZ : ∀ P : (S.interpPre od).DBar, (S.interpPre od).psi P ∈ (S.interpPre od).Z :=
    (lemma_2_1_interpolation (buildInterpolationContext L21)).1
  have hall_uLoc : ∀ w : T.PlaceL, T.memSubBL w (T.uLoc w) T.Y_subL := by
    intro w
    obtain ⟨P, rfl⟩ := S.placeOfD_surj od w
    have hconst : T.piLoc (S.placeOfD od P) (T.uLoc (S.placeOfD od P)) - T.bLoc (S.placeOfD od P) ∈
        taylorConstSubgroup T (S.placeOfD od P) := fun h => hinv h (S.placeOfD od P)
    have hmemZ : S.evalConstP od P ⟨_, hconst⟩ ∈ (S.interpPre od).Z := by
      rw [← S.psi_eq_evalConstP od P hconst]
      exact hpsiZ P
    exact S.memY_of_pi_sub_b_in_Z od P hconst hmemZ
  have hle_gal : ∀ σ : T.Gal, T.LeSubBL T.Y_subL (T.galSubY σ T.Y_subL) := by
    intro σ
    have hall_sig : ∀ w : T.PlaceL, T.memSubBL w (T.uLoc w) (T.galSubY σ T.Y_subL) := by
      intro w
      have hw' := T.galSubY_mem σ (T.galPlace σ⁻¹ w) (T.uLoc (T.galPlace σ⁻¹ w)) T.Y_subL
        (hall_uLoc (T.galPlace σ⁻¹ w))
      rw [T.uLoc_gal_inv σ (T.galPlace σ⁻¹ w), T.galPlace_inv σ w] at hw'
      exact hw'
    exact T.density_Y_of_all_uLoc (T.galSubY σ T.Y_subL) hall_sig
  have hgalY : ∀ σ : T.Gal, T.galSubY σ T.Y_subL = T.Y_subL := by
    intro σ
    have h1 : T.LeSubBL (T.galSubY σ T.Y_subL) T.Y_subL := by
      have h2 := T.galSubY_mono (σ := σ) (hle_gal σ⁻¹)
      rwa [T.galSubY_inv σ T.Y_subL] at h2
    exact T.leSubBL_antisymm h1 (hle_gal σ)
  exact ⟨hall_uLoc, hgalY⟩

/-- **Section 3 Transporter Frobenius Fixity (PROVED IN LEAN):**
From `Z_trivial_stab` (itself derived from `hstab : stabE_Z = originE`), `Z_frob_iff`,
`galActE_frob` (`Milne AV Cor. 20.4(b)`), `gal_transporter` (`σ Z + δ_σ = Z`), and
surjectivities of `frobE` & `galActE σ`, PROVES `frobE (galDelta σ) = galDelta σ`! -/
theorem galDelta_frob_of_transporter {EBar : Type} [AddCommGroup EBar]
    (frobE : EBar →+ EBar) (hfrob_surj : Function.Surjective frobE)
    (Z : Set EBar) (hZ_frob : ∀ z : EBar, frobE z ∈ Z ↔ z ∈ Z)
    (hZ_stab : ∀ c : EBar, (∀ z ∈ Z, z + c ∈ Z) → c = 0)
    (galActE : EBar →+ EBar) (hgal_surj : Function.Surjective galActE)
    (hgal_frob : ∀ x : EBar, galActE (frobE x) = frobE (galActE x))
    (delta : EBar) (htrans : ∀ z : EBar, z ∈ Z ↔ galActE z + delta ∈ Z) :
    frobE delta = delta := by
  have hstab_diff : ∀ z ∈ Z, z + (frobE delta - delta) ∈ Z := by
    intro z hz
    obtain ⟨w, hw⟩ := hgal_surj (z - delta)
    have hw_eq : galActE w + delta = z := by rw [hw]; abel
    have hwZ : w ∈ Z := (htrans w).mpr (hw_eq ▸ hz)
    obtain ⟨y, hy⟩ := hfrob_surj w
    have hyZ : y ∈ Z := (hZ_frob y).mp (hy ▸ hwZ)
    have hstep : z + (frobE delta - delta) = frobE (galActE y + delta) := by
      rw [map_add, ← hgal_frob y, hy, ← hw_eq]
      abel
    rw [hstep]
    exact (hZ_frob _).mpr ((htrans y).mp hyZ)
  have hzero : frobE delta - delta = 0 := hZ_stab (frobE delta - delta) hstab_diff
  exact sub_eq_zero.mp hzero

/-- Construct a `ConstantDescentContext` directly from `Prop31SourceInputs`:
1. Proves `hstab : stabE_Z = originE` and feeds it into `toLemma21SourceInputs` (proving BOTH
   `stabZ_eq_origin` and `Z_trivial_stab`);
2. Proves `hall_uLoc : ∀ w, uLoc w ∈ Y_subL` and `hgalY : ∀ σ, σ Y = Y` via Lemma 2.1 + Eq. (6a)
   + density + inverse (`prop31_all_local_and_gal_inv_Y`);
3. Invokes `galois_descent_ELoc hgalY` and `mkDescendedGalois` ONLY AFTER `σ Y = Y` is proved;
4. Proves `pi_uLoc_gal_inv`, `galDelta_frob` (`galDelta_frob_of_transporter`), `psi_equivariant`,
   and `descendedPoint_local_precision` completely in Lean! -/
@[expose] noncomputable def buildConstantDescentContext
    {BK : Type} [AddCommGroup BK] {u : ProfiniteElem BK}
    {curveD : WeilPlaceData} {seq : ℕ → ℕ}
    {onY₀ : Set BK} {hitY₀ : ∀ n : ℕ, curveD.GeomPt n → Prop}
    [∀ n, DecidablePred (hitY₀ n)]
    (S : Prop31SourceInputs BK u curveD seq onY₀ hitY₀) :
    ConstantDescentContext BK u curveD seq onY₀ hitY₀ := by
  let hgalYOf : ∀ {Y sub η' hsub hη' hpos hlittleo}
      (od : S.MinimalOrbitData Y sub η' hsub hη' hpos hlittleo),
      ∀ σ : (S.taylorData od).Gal,
        (S.taylorData od).galSubY σ (S.taylorData od).Y_subL = (S.taylorData od).Y_subL :=
    fun od => (prop31_all_local_and_gal_inv_Y S od).2
  let dgOf : ∀ {Y sub η' hsub hη' hpos hlittleo}
      (od : S.MinimalOrbitData Y sub η' hsub hη' hpos hlittleo),
      DescendedGaloisOrbitData (S.taylorData od) (S.interpPre od) (S.placeOfD od) (S.evalConstP od)
        (S.onLocus Y) :=
    fun od => S.mkDescendedGalois od (hgalYOf od)
  exact {
    seq_div := S.seq_div
    eta := S.eta
    eta_pos := S.eta_pos
    ClosedLocus := S.ClosedLocus
    wf_lt := S.wf_lt
    Y₀ := S.Y₀
    onLocus := S.onLocus
    onLocus_Y₀ := S.onLocus_Y₀
    onLocus_mono := S.onLocus_mono
    hitLocus := S.hitLocus
    hitLocus_Y₀ := S.hitLocus_Y₀
    hitLocus_mono := S.hitLocus_mono
    locus_le_Y₀ := S.locus_le_Y₀
    hits_Y₀ := S.hits_Y₀
    MinimalOrbitData := S.MinimalOrbitData
    mkOrbitData := S.mkOrbitData
    interpCtx := fun od =>
      buildInterpolationContext
        ((S.interpPre od).toLemma21SourceInputs
          (proposition_3_1_taylor_orbit_core (S.taylorData od)).2.2.1)
    cD := S.cD
    cD_pos := S.cD_pos
    nD := S.nD
    Dk_card_lower := S.Dk_card_lower
    Gal := fun od => (S.taylorData od).Gal
    galActD := fun od => (dgOf od).galActD
    galActE := fun od => (dgOf od).galActE
    galDelta := fun od => (dgOf od).galDelta
    galActE_frob := fun od => (dgOf od).galActE_frob
    galDelta_frob := fun od σ => by
      have hstab := (proposition_3_1_taylor_orbit_core (S.taylorData od)).2.2.1
      let L21 := (S.interpPre od).toLemma21SourceInputs hstab
      exact galDelta_frob_of_transporter (S.interpPre od).frobE (S.frobE_surj od)
        (S.interpPre od).Z (S.interpPre od).Z_frob_iff L21.Z_trivial_stab
        ((dgOf od).galActE σ) ((dgOf od).galActE_surj σ) ((dgOf od).galActE_frob σ)
        ((dgOf od).galDelta σ) ((dgOf od).gal_transporter σ)
    galActD_mem_Dk := fun od => (dgOf od).galActD_mem_Dk
    psi_equivariant := fun od _ σ P => by
      obtain ⟨_, _, _, hinv⟩ := proposition_3_1_taylor_orbit_core (S.taylorData od)
      let T := S.taylorData od
      let dg := dgOf od
      let gELoc := dg.galELoc
      have hpi_comm := dg.pi_comm_galBLoc
      have hpres := dg.galELoc_preserves_const
      have hpi_u_inv : ∀ (σ' : T.Gal) (w' : T.PlaceL),
          gELoc σ' w' (T.piLoc w' (T.uLoc w')) = T.piLoc (T.galPlace σ' w') (T.uLoc (T.galPlace σ' w')) := by
        intro σ' w'
        rw [hpi_comm σ' w' (T.uLoc w'), T.uLoc_gal_inv σ' w']
      have hequiv : ∀ (σ' : T.Gal) (w' : T.PlaceL),
          gELoc σ' w' (T.piLoc w' (T.uLoc w') - T.bLoc w') +
            (gELoc σ' w' (T.bLoc w') - T.bLoc (T.galPlace σ' w')) =
              T.piLoc (T.galPlace σ' w') (T.uLoc (T.galPlace σ' w')) - T.bLoc (T.galPlace σ' w') := by
        intro σ' w'
        rw [map_sub, hpi_u_inv σ' w']
        abel
      let w := S.placeOfD od P
      let w' := S.placeOfD od (dg.galActD σ P)
      have hgalw : w' = T.galPlace σ w := dg.placeOfD_gal σ P
      have hα_const : T.piLoc w (T.uLoc w) - T.bLoc w ∈ taylorConstSubgroup T w :=
        fun h => hinv h w
      have hα'_const : T.piLoc w' (T.uLoc w') - T.bLoc w' ∈ taylorConstSubgroup T w' :=
        fun h => hinv h w'
      have hδ_eq : gELoc σ w (T.bLoc w) - T.bLoc (T.galPlace σ w) =
          (T.piLoc (T.galPlace σ w) (T.uLoc (T.galPlace σ w)) - T.bLoc (T.galPlace σ w)) -
            gELoc σ w (T.piLoc w (T.uLoc w) - T.bLoc w) :=
        eq_sub_of_add_eq' (hequiv σ w)
      have hδ_const_gal : gELoc σ w (T.bLoc w) - T.bLoc (T.galPlace σ w) ∈
          taylorConstSubgroup T (T.galPlace σ w) := by
        rw [hδ_eq]
        exact (taylorConstSubgroup T (T.galPlace σ w)).sub_mem
          (fun h => hinv h (T.galPlace σ w))
          (hpres σ w _ hα_const)
      have htrans_add : ∀ {w₁ w₂ : T.PlaceL} (h : w₂ = w₁)
          (a b : taylorConstSubgroup T w₁) (c : taylorConstSubgroup T w₂),
          (∀ (h' : w₂ = w₁), a.1 + b.1 = h' ▸ c.1) →
          transportTaylorConst h a + transportTaylorConst h b = c := by
        rintro w₁ _ rfl a b c heq
        apply Subtype.ext
        exact heq rfl
      change dg.galActE σ ((S.interpPre od).psi P) + dg.galDelta σ =
        (S.interpPre od).psi (dg.galActD σ P)
      rw [S.psi_eq_evalConstP od P hα_const,
        S.psi_eq_evalConstP od (dg.galActD σ P) hα'_const,
        dg.evalConstP_gal σ P ⟨_, hα_const⟩,
        dg.galDelta_eq_evalConstP σ P hδ_const_gal,
        ← map_add]
      congr 1
      refine htrans_add hgalw
        ⟨gELoc σ w (T.piLoc w (T.uLoc w) - T.bLoc w), hpres σ w _ hα_const⟩
        ⟨gELoc σ w (T.bLoc w) - T.bLoc (T.galPlace σ w), hδ_const_gal⟩
        ⟨T.piLoc w' (T.uLoc w') - T.bLoc w', hα'_const⟩ ?_
      intro h'
      have h3 := hequiv σ w
      have haux : ∀ {w₂ : T.PlaceL} (h : w₂ = T.galPlace σ w),
          gELoc σ w (T.piLoc w (T.uLoc w) - T.bLoc w) +
            (gELoc σ w (T.bLoc w) - T.bLoc (T.galPlace σ w)) =
          h ▸ (T.piLoc w₂ (T.uLoc w₂) - T.bLoc w₂) := by
        rintro _ rfl; exact h3
      exact haux h'
    galDiffMorph := fun od => (dgOf od).galDiffMorph
    eval_galDiffMorph := fun od => (dgOf od).eval_galDiffMorph
    galDiffConst := fun od => (dgOf od).galDiffConst
    galDiffConst_pos := fun od => (dgOf od).galDiffConst_pos
    deg_galDiffMorph := fun od => (dgOf od).deg_galDiffMorph
    bezout_fiber_const := fun od => (dgOf od).bezout_fiber_const
    EK' := fun od => (dgOf od).EK'
    piHom := fun od => (dgOf od).piHom
    piHom_finiteIndex := fun od => (dgOf od).piHom_finiteIndex
    PlaceL := fun od => (dgOf od).PlaceL
    closeAtPlace := fun od => (dgOf od).closeAtPlace
    closeAtPlace_anti := fun od => (dgOf od).closeAtPlace_anti
    pointAbovePlace := fun od => (dgOf od).pointAbovePlace
    descendedPoint := fun od => (dgOf od).descendedPoint
    descendedPoint_lift_in_Y := fun od => (dgOf od).descendedPoint_lift_in_Y
    descendedPoint_local_precision := fun od f n e hfZ hgal w hn he hPw hfPw => by
      have hfPw' : (S.interpPre od).evalMorph f ((dgOf od).pointAbovePlace w) =
          ((S.interpPre od).frobE^[e]) ((S.interpPre od).psi ((dgOf od).pointAbovePlace w)) := hfPw
      have hPw' : (dgOf od).pointAbovePlace w ∈ (S.interpPre od).D_k n := hPw
      apply (dgOf od).frob_power_local_precision f n e hfZ hgal w
      rw [hfPw', ← Function.iterate_add_apply, Nat.sub_add_cancel he]
      exact (dgOf od).psi_frob_pow_fixed_Dk n ((dgOf od).pointAbovePlace w) hn hPw'
    adelic_to_profinite_conv := fun od => (dgOf od).adelic_to_profinite_conv
  }

/-! ## Group 3: Lemma 4.2 Concrete Kummer Cocycle & Avoidance Construction -/

/-- Concrete Kummer cocycle `c_i(σ) = (σ z_a - z_a)_a ∈ T_{ℓ_i}` constructed from `Lemma42SourceInputs`. -/
@[expose] def kummerCocycleOf {curve : WeilPlaceData} {r : ℕ} (S : Lemma42SourceInputs curve r)
    (i : Fin r) (hi : S.hasZeroPlace i) (σ : S.GalL) : TateModule (Vsep := S.Vsep) (S.ell i hi) :=
  ⟨fun a => S.actGL σ (S.za i hi a) - S.za i hi a, fun a => by
    refine ⟨?_, ?_⟩
    · rw [smul_sub, ← map_nsmul, S.za_step i hi a, map_add,
        (S.fixed_eq_VL _).mpr ⟨S.Sa i hi a, rfl⟩, add_sub_add_right_eq_sub]
    · rw [smul_sub, ← map_nsmul, S.za_pow i hi a,
        (S.fixed_eq_VL _).mpr ⟨S.Ra i hi a, rfl⟩, sub_self]⟩

/-- Deduce `Ra_inf_order` in Lean from `ys_ell_inf_order` and `Ra_compat_ys`. -/
lemma Ra_inf_order_of_ys {curve : WeilPlaceData} {r : ℕ}
    (S : Lemma42SourceInputs curve r) (i : Fin r) (hi : S.hasZeroPlace i)
    (b : ℕ) (hb : 1 ≤ b) :
    ∃ a : ℕ, b • S.Ra i hi a ∉ mulSubgroup S.VL (S.ell i hi ^ a) := by
  obtain ⟨a, ha⟩ := S.ys_ell_inf_order i hi b hb
  refine ⟨a, fun hmem => ha ?_⟩
  let m : ℕ+ := ⟨S.ell i hi ^ a, pow_pos (S.ell_prime i hi).pos a⟩
  have hcongr : (S.ys i).1 m = ((S.Ra i hi a : S.VL) : S.VL ⧸ mulSubgroup S.VL m) :=
    S.Ra_compat_ys i hi a
  change b • (S.ys i).1 m = 0
  rw [hcongr]
  change ((b • S.Ra i hi a : S.VL) : S.VL ⧸ mulSubgroup S.VL m) = 0
  exact (QuotientAddGroup.eq_zero_iff _).mpr hmem

/-- **Section 4.1 Infinite-Order Cocycle Proof:** No positive multiple `b • c_i` of
`kummerCocycleOf S i hi` is a coboundary on `G_L`! -/
theorem kummer_cocycle_infinite_order {curve : WeilPlaceData} {r : ℕ}
    (S : Lemma42SourceInputs curve r) (i : Fin r) (hi : S.hasZeroPlace i)
    (b : ℕ) (hb : 1 ≤ b) :
    ¬ ∃ t : TateModule (Vsep := S.Vsep) (S.ell i hi),
      ∀ (σ : S.GalL) (a : ℕ), b • (kummerCocycleOf S i hi σ).1 a = S.actGL σ (t.1 a) - t.1 a := by
  rintro ⟨t, ht⟩
  obtain ⟨a, ha⟩ := Ra_inf_order_of_ys S i hi b hb
  have hfixed : ∀ σ : S.GalL, S.actGL σ (b • S.za i hi a - t.1 a) = b • S.za i hi a - t.1 a := by
    intro σ
    have h1 := ht σ a
    dsimp [kummerCocycleOf] at h1
    rw [smul_sub, ← map_nsmul] at h1
    rw [map_sub]
    exact sub_eq_sub_iff_sub_eq_sub.mpr h1
  obtain ⟨v, hv⟩ := (S.fixed_eq_VL _).mp hfixed
  have hmul : S.iotaV ((S.ell i hi ^ a) • v) = S.iotaV (b • S.Ra i hi a) := by
    rw [map_nsmul, map_nsmul, hv, smul_sub, (t.2 a).2, sub_zero,
      ← mul_nsmul', mul_comm, mul_nsmul', S.za_pow i hi a]
  have hEq : (S.ell i hi ^ a) • v = b • S.Ra i hi a := S.iotaV_inj hmul
  exact ha ⟨v, hEq⟩

/-- **Section 4.1 Local Zero Coboundary Proof:** At any place `w` where `y_i` is locally
zero, `kummerCocycleOf S i hi` restricted to `Dw w` is a coboundary in `T_{ℓ_i}`! -/
theorem local_zero_is_coboundary {curve : WeilPlaceData} {r : ℕ}
    (S : Lemma42SourceInputs curve r) (i : Fin r) (hi : S.hasZeroPlace i)
    (w : curve.Place) (hzero : ¬ S.locallyNonzero i w) :
    ∃ t : TateModule (Vsep := S.Vsep) (S.ell i hi),
      ∀ σ ∈ S.Dw w, ∀ a : ℕ, (kummerCocycleOf S i hi σ).1 a = S.actGL σ (t.1 a) - t.1 a := by
  obtain ⟨zaw, hpow, hstep, hfix⟩ := S.local_zero_divisions i hi w hzero
  refine ⟨⟨fun a => S.za i hi a - zaw a, fun a => by
    refine ⟨?_, ?_⟩
    · rw [smul_sub, S.za_step i hi a, hstep a, add_sub_add_right_eq_sub]
    · rw [smul_sub, S.za_pow i hi a, hpow a, sub_self]⟩, fun σ hσ a => ?_⟩
  dsimp [kummerCocycleOf]
  rw [map_sub, hfix σ hσ a]
  abel

/-- **Section 4.1 Finite-Level Index Growth Proof:** If `f : α → TateModule ℓ` has
infinite range, then for every `r : ℕ` there exists a finite level `a : ℕ` such that
`x ↦ (f x).1 a` takes at least `r + 1` distinct values! -/
lemma exists_level_card_gt {Vsep : Type} [AddCommGroup Vsep] [DecidableEq Vsep]
    {ell : ℕ} {α : Type*} (f : α → TateModule (Vsep := Vsep) ell)
    (hinf : Set.Infinite (Set.range f)) (r : ℕ) :
    ∃ (a : ℕ) (pts : Finset α), r < (pts.image (fun x => (f x).1 a)).card := by
  classical
  -- Extract r + 1 elements of α with pairwise distinct images under f.
  have hex : ∀ m : ℕ, ∃ pts : Finset α, pts.card = m ∧ Set.InjOn f (pts : Set α) := by
    intro m
    induction m with
    | zero => exact ⟨∅, rfl, by simp⟩
    | succ k ih =>
      rcases ih with ⟨pts, hcard, hinj⟩
      have hfin : (f '' (pts : Set α)).Finite := (Finset.finite_toSet pts).image f
      have hdiff : (Set.range f \ f '' (pts : Set α)).Nonempty :=
        (hinf.sdiff hfin).nonempty
      rcases hdiff with ⟨y, ⟨x, rfl⟩, hx_not⟩
      have hx_not_pts : x ∉ pts := fun hx => hx_not ⟨x, hx, rfl⟩
      refine ⟨insert x pts, by rw [Finset.card_insert_of_notMem hx_not_pts, hcard], ?_⟩
      intro u hu v hv huv
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · rcases Finset.mem_insert.mp hv with rfl | hv'
        · rfl
        · exact False.elim (hx_not ⟨v, hv', huv.symm⟩)
      · rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact False.elim (hx_not ⟨u, hu', huv⟩)
        · exact hinj hu' hv' huv
  obtain ⟨pts, hcard, hinj⟩ := hex (r + 1)
  -- For each distinct pair (u, v) in pts, pick a level where (f u).1 a ≠ (f v).1 a,
  -- and take the maximum level A! Since ell • t (a+1) = t a, differing at a implies differing at A ≥ a!
  have hdiff_lvl : ∀ p ∈ pts.offDiag, ∃ a : ℕ, (f p.1).1 a ≠ (f p.2).1 a := by
    intro p hp
    have hu : p.1 ∈ pts := (Finset.mem_offDiag.mp hp).1
    have hv : p.2 ∈ pts := (Finset.mem_offDiag.mp hp).2.1
    have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
    have hfne : f p.1 ≠ f p.2 := fun heq => hne (hinj hu hv heq)
    by_contra hall
    push Not at hall
    exact hfne (Subtype.ext (funext hall))
  let lvl : (α × α) → ℕ := fun p =>
    if hp : p ∈ pts.offDiag then Classical.choose (hdiff_lvl p hp) else 0
  let A : ℕ := pts.offDiag.sup lvl
  have hmono : ∀ (t₁ t₂ : TateModule (Vsep := Vsep) ell) {a b : ℕ},
      a ≤ b → t₁.1 b = t₂.1 b → t₁.1 a = t₂.1 a := by
    intro t₁ t₂ a b hab
    induction hab with
    | refl => intro h; exact h
    | @step k hle ih =>
      intro hsucc
      apply ih
      rw [← (t₁.2 k).1, ← (t₂.2 k).1, hsucc]
  have hinjA : Set.InjOn (fun x => (f x).1 A) (pts : Set α) := by
    intro u hu v hv huv
    by_contra hne
    have hp : (u, v) ∈ pts.offDiag := Finset.mem_offDiag.mpr ⟨hu, hv, hne⟩
    have hle : lvl (u, v) ≤ A := Finset.le_sup hp
    have hlvl_eq : lvl (u, v) = Classical.choose (hdiff_lvl (u, v) hp) := by
      dsimp only [lvl]; simp only [hp, ↓reduceDIte]
    rw [hlvl_eq] at hle
    exact Classical.choose_spec (hdiff_lvl (u, v) hp) (hmono (f u) (f v) hle huv)
  refine ⟨A, pts, ?_⟩
  rw [Finset.card_image_of_injOn hinjA, hcard]
  omega

/-- Action of `GalL` on `TateModule (ell i hi)`. -/
def actTateOf {curve : WeilPlaceData} {r : ℕ} (S : Lemma42SourceInputs curve r)
    (i : Fin r) (hi : S.hasZeroPlace i) (σ : S.GalL) :
    TateModule (Vsep := S.Vsep) (S.ell i hi) →+ TateModule (Vsep := S.Vsep) (S.ell i hi) where
  toFun t := ⟨fun a => S.actGL σ (t.1 a), fun a =>
    ⟨by rw [← map_nsmul, (t.2 a).1], by rw [← map_nsmul, (t.2 a).2, map_zero]⟩⟩
  map_zero' := by apply Subtype.ext; funext a; exact map_zero (S.actGL σ)
  map_add' x y := by apply Subtype.ext; funext a; exact map_add (S.actGL σ) (x.1 a) (y.1 a)

/-- **Section 4.1 Infinite Image on `G_geom ∩ N_all` (PROVED IN LEAN):**
Chains: `Ra_inf_order_of_ys` → `kummer_cocycle_infinite_order` → Lagrange on a finite
subgroup → `geometric_kernel_persistence` → unconditional pro-other-prime `ℓ_i`-divisibility
vanishing into `TateModule (ell i hi)` → `Creutz, arXiv:2510.25931v2 (2026), Lemma 3.9` on
the INDIVIDUAL kernel `N_indiv i hi`! -/
theorem cocycle_inf_image_N_proof {curve : WeilPlaceData} {r : ℕ}
    (S : Lemma42SourceInputs curve r) (i : Fin r) (hi : S.hasZeroPlace i) :
    Set.Infinite (Set.range (fun σ : (S.G_geom ⊓ S.N_all : Subgroup S.GalL) =>
      kummerCocycleOf S i hi σ.1)) := by
  classical
  -- Step 1: On N_indiv i hi (hence on N_all), kummerCocycleOf is a GalL-equivariant homomorphism!
  have hhom_indiv : ∀ (σ₁ σ₂ : S.N_indiv i hi),
      kummerCocycleOf S i hi (σ₁.1 * σ₂.1) =
        kummerCocycleOf S i hi σ₁.1 + kummerCocycleOf S i hi σ₂.1 := by
    intro σ₁ σ₂
    apply Subtype.ext; funext a
    change S.actGL (σ₁.1 * σ₂.1) (S.za i hi a) - S.za i hi a =
      (S.actGL σ₁.1 (S.za i hi a) - S.za i hi a) + (S.actGL σ₂.1 (S.za i hi a) - S.za i hi a)
    have htriv := S.N_indiv_triv_tate i hi σ₁.1 σ₁.2 (kummerCocycleOf S i hi σ₂.1) a
    change S.actGL σ₁.1 (S.actGL σ₂.1 (S.za i hi a) - S.za i hi a) =
      S.actGL σ₂.1 (S.za i hi a) - S.za i hi a at htriv
    rw [S.actGL_mul]
    rw [map_sub] at htriv
    calc S.actGL σ₁.1 (S.actGL σ₂.1 (S.za i hi a)) - S.za i hi a
        = (S.actGL σ₁.1 (S.actGL σ₂.1 (S.za i hi a)) - S.actGL σ₁.1 (S.za i hi a)) +
            (S.actGL σ₁.1 (S.za i hi a) - S.za i hi a) := by abel
      _ = (S.actGL σ₂.1 (S.za i hi a) - S.za i hi a) +
            (S.actGL σ₁.1 (S.za i hi a) - S.za i hi a) := by rw [htriv]
      _ = (S.actGL σ₁.1 (S.za i hi a) - S.za i hi a) +
            (S.actGL σ₂.1 (S.za i hi a) - S.za i hi a) := by abel
  have hpow_indiv : ∀ (σ : S.N_indiv i hi) (k : ℕ),
      kummerCocycleOf S i hi (σ.1 ^ k) = k • kummerCocycleOf S i hi σ.1 := by
    intro σ k
    induction k with
    | zero =>
      apply Subtype.ext; funext a
      rw [pow_zero, zero_smul]
      change S.actGL 1 (S.za i hi a) - S.za i hi a = 0
      rw [S.actGL_one, sub_self]
    | succ n ih =>
      rw [pow_succ, add_nsmul, one_nsmul]
      have hpow_mem : σ.1 ^ n ∈ S.N_indiv i hi := Subgroup.pow_mem _ σ.2 n
      rw [hhom_indiv ⟨σ.1 ^ n, hpow_mem⟩ σ, ih]
  have hequiv_Nall : ∀ (g : S.GalL) (x : S.N_all),
      kummerCocycleOf S i hi (g * x.1 * g⁻¹) =
        actTateOf S i hi g (kummerCocycleOf S i hi x.1) := by
    intro g x
    apply Subtype.ext; funext a
    change S.actGL (g * x.1 * g⁻¹) (S.za i hi a) - S.za i hi a =
      S.actGL g (S.actGL x.1 (S.za i hi a) - S.za i hi a)
    have htriv := S.N_indiv_triv_tate i hi x.1 ((S.N_all_eq_inter x.1).mp x.2 i hi)
      (kummerCocycleOf S i hi g⁻¹) a
    change S.actGL x.1 (S.actGL g⁻¹ (S.za i hi a) - S.za i hi a) =
      S.actGL g⁻¹ (S.za i hi a) - S.za i hi a at htriv
    rw [map_sub] at htriv
    have hstep : S.actGL x.1 (S.actGL g⁻¹ (S.za i hi a)) =
        S.actGL x.1 (S.za i hi a) + (S.actGL g⁻¹ (S.za i hi a) - S.za i hi a) :=
      eq_add_of_sub_eq' htriv
    have hgg : S.actGL g (S.actGL g⁻¹ (S.za i hi a)) = S.za i hi a := by
      rw [← S.actGL_mul, mul_inv_cancel, S.actGL_one]
    rw [mul_assoc, S.actGL_mul, S.actGL_mul, hstep, map_add, map_sub, hgg, map_sub]
    abel
  -- Step 2: Suppose for contradiction the image on NSub = G_geom ⊓ N_all is finite!
  intro hfin
  let NSub : Subgroup S.GalL := S.G_geom ⊓ S.N_all
  let cNSub : NSub →* Multiplicative (TateModule (Vsep := S.Vsep) (S.ell i hi)) := {
    toFun := fun σ => Multiplicative.ofAdd (kummerCocycleOf S i hi σ.1)
    map_one' := by
      have h0 : kummerCocycleOf S i hi (1 : S.GalL) = 0 := by
        apply Subtype.ext; funext a; change S.actGL 1 _ - _ = 0; rw [S.actGL_one, sub_self]
      change Multiplicative.ofAdd (kummerCocycleOf S i hi 1) = 1
      rw [h0]; rfl
    map_mul' := fun σ₁ σ₂ => by
      have hm := hhom_indiv
        ⟨σ₁.1, (S.N_all_eq_inter σ₁.1).mp σ₁.2.2 i hi⟩
        ⟨σ₂.1, (S.N_all_eq_inter σ₂.1).mp σ₂.2.2 i hi⟩
      change Multiplicative.ofAdd (kummerCocycleOf S i hi (σ₁.1 * σ₂.1)) =
        Multiplicative.ofAdd (kummerCocycleOf S i hi σ₁.1) *
        Multiplicative.ofAdd (kummerCocycleOf S i hi σ₂.1)
      rw [← ofAdd_add, hm]
  }
  let Rng : Subgroup (Multiplicative (TateModule (Vsep := S.Vsep) (S.ell i hi))) := cNSub.range
  have hRng_fin : (Rng : Set (Multiplicative (TateModule (Vsep := S.Vsep) (S.ell i hi)))).Finite := by
    have hsub : (Rng : Set _) = Multiplicative.ofAdd '' Set.range (fun σ : NSub => kummerCocycleOf S i hi σ.1) := by
      ext y
      simp only [Rng, cNSub, MonoidHom.mem_range, SetLike.mem_coe, Set.mem_image, Set.mem_range]
      constructor
      · rintro ⟨σ, rfl⟩; exact ⟨kummerCocycleOf S i hi σ.1, ⟨σ, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨σ, rfl⟩, rfl⟩; exact ⟨σ, rfl⟩
    rw [hsub]
    exact hfin.image _
  have : Fintype Rng := hRng_fin.fintype
  let m : ℕ := Fintype.card Rng
  have hm_pos : 1 ≤ m := Fintype.card_pos
  have hkill_NSub : ∀ σ : NSub, m • kummerCocycleOf S i hi σ.1 = 0 := by
    intro σ
    let y : Rng := ⟨cNSub σ, ⟨σ, rfl⟩⟩
    have hpow : y ^ m = 1 := pow_card_eq_one
    have hpow_val : (cNSub σ) ^ m = 1 := congrArg Subtype.val hpow
    change Multiplicative.toAdd ((Multiplicative.ofAdd (kummerCocycleOf S i hi σ.1)) ^ m) = 0
    change (Multiplicative.ofAdd (kummerCocycleOf S i hi σ.1)) ^ m = 1 at hpow_val
    rw [hpow_val]; rfl
  -- Step 3: Apply geometric_kernel_persistence to φ(x) = m • c_i(x) on N_all!
  have hkill_Nall : ∀ x : S.N_all, m • kummerCocycleOf S i hi x.1 = 0 :=
    geometric_kernel_persistence S.GalL S.G_geom S.N_all S.normalG_geom S.normalN_all
      S.comm_in_G_geom (TateModule (Vsep := S.Vsep) (S.ell i hi))
      (actTateOf S i hi)
      (fun g h t => by apply Subtype.ext; funext a; exact S.actGL_mul g h (t.1 a))
      (fun t ht => S.tate_invariants_zero i hi t (fun g a => congrArg (fun u : TateModule _ => u.1 a) (ht g)))
      (fun x => m • kummerCocycleOf S i hi x.1)
      (fun x y => by
        rw [Subgroup.coe_mul,
          hhom_indiv ⟨x.1, (S.N_all_eq_inter x.1).mp x.2 i hi⟩
            ⟨y.1, (S.N_all_eq_inter y.1).mp y.2 i hi⟩, smul_add])
      (fun g x => by rw [hequiv_Nall g x, map_nsmul])
      (fun x hx => hkill_NSub ⟨x.1, ⟨hx, x.2⟩⟩)
  -- Step 4: UNCONDITIONAL pro-other-prime ℓ_i-divisibility vanishing into TateModule (ell i hi)!
  obtain ⟨P, D, hD, hpowD, hdivP⟩ := S.pro_other_prime_sub i hi
  have hkill_P : ∀ x ∈ P, m • kummerCocycleOf S i hi x.1 = 0 := by
    intro x hxP
    apply Subtype.ext; funext a
    obtain ⟨y, _hyP, z, hzNall, hxyz⟩ := hdivP x hxP a
    have hpow_mem : y.1 ^ (S.ell i hi ^ a) ∈ S.N_indiv i hi := Subgroup.pow_mem _ y.2 _
    have hz_indiv : z ∈ S.N_indiv i hi := (S.N_all_eq_inter z).mp hzNall i hi
    have hmul : kummerCocycleOf S i hi x.1 =
        (S.ell i hi ^ a) • kummerCocycleOf S i hi y.1 + kummerCocycleOf S i hi z := by
      rw [hxyz, hhom_indiv ⟨y.1 ^ (S.ell i hi ^ a), hpow_mem⟩ ⟨z, hz_indiv⟩, hpow_indiv y]
    have hsmul : m • kummerCocycleOf S i hi x.1 =
        (S.ell i hi ^ a) • (m • kummerCocycleOf S i hi y.1) + m • kummerCocycleOf S i hi z := by
      rw [hmul, smul_add, smul_comm]
    rw [hsmul, hkill_Nall ⟨z, hzNall⟩, add_zero]
    exact ((m • kummerCocycleOf S i hi y.1).2 a).2
  -- Step 5: Finite exponent D on N_indiv i hi / P kills (D * m) • c_i on ALL of N_indiv i hi!
  have hkill_indiv : ∀ σ ∈ S.N_indiv i hi, ∀ a : ℕ,
      (D * m) • (S.actGL σ (S.za i hi a) - S.za i hi a) = 0 := by
    intro σ hσ a
    have hpow_mem : (⟨σ, hσ⟩ : S.N_indiv i hi) ^ D ∈ P := hpowD ⟨σ, hσ⟩
    have h0 := hkill_P ((⟨σ, hσ⟩ : S.N_indiv i hi) ^ D) hpow_mem
    have hcoe : (((⟨σ, hσ⟩ : S.N_indiv i hi) ^ D : S.N_indiv i hi) : S.GalL) = σ ^ D := by
      simp
    rw [hcoe, hpow_indiv ⟨σ, hσ⟩ D, ← mul_nsmul', mul_comm m D] at h0
    exact congrArg (fun u : TateModule _ => u.1 a) h0
  -- Step 6: Apply Creutz Lemma 3.9 strictly on the INDIVIDUAL kernel N_indiv i hi -> contradiction!
  obtain ⟨B, hB, hcreutz⟩ := S.creutz_3_9_indiv i hi
  obtain ⟨t, ht⟩ := hcreutz (D * m) hkill_indiv
  exact kummer_cocycle_infinite_order S i hi (B * (D * m))
    (Nat.mul_pos hB (Nat.mul_pos hD hm_pos)) ⟨t, ht⟩

/-- Construct an `AvoidanceContext curve r` directly from `Lemma42SourceInputs`, PROVING
`Ra_inf_order`, `kummer_cocycle_infinite_order`, `cocycle_inf_image_N_proof` (via
`geometric_kernel_persistence` + pro-other-prime `ℓ_i`-divisibility + `creutz_3_9_indiv`),
`ker_index_gt` (via `exists_level_card_gt` + First Isomorphism Theorem), AND
`local_zero_gives_ker` (via `local_zero_is_coboundary` + `N_indiv_triv_tate` on `TateModule`
only) in Lean! -/
@[expose] noncomputable def buildAvoidanceContext {curve : WeilPlaceData} {r : ℕ}
    (S : Lemma42SourceInputs curve r) : AvoidanceContext curve r := by
  classical
  let NSub : Subgroup S.GalL := S.G_geom ⊓ S.N_all
  have hNSub_norm : NSub.Normal := Subgroup.normal_inf_normal S.G_geom S.N_all
  have hlevels : ∀ (i : Fin r) (hi : S.hasZeroPlace i),
      ∃ (a : ℕ) (pts : Finset NSub),
        r < (pts.image (fun σ : NSub => S.actGL σ.1 (S.za i hi a) - S.za i hi a)).card := fun i hi =>
    exists_level_card_gt (fun σ : NSub => kummerCocycleOf S i hi σ.1)
      (cocycle_inf_image_N_proof S i hi) r
  let levels : ∀ i : Fin r, S.hasZeroPlace i → ℕ := fun i hi => Classical.choose (hlevels i hi)
  let fq := S.finiteQuotientOfLevels levels
  let GalQuot := fq.GalQuot
  let qMap := fq.qMap
  have hSurj : Function.Surjective qMap := fq.qMap_surj
  let isUnram := fq.isUnramified
  let frobGL := fq.frobGL
  have hfrob_Dw := fq.frobGL_mem_Dw
  have hfactor := fq.factors_levels
  have hcheb := fq.geometric_chebotarev
  let NQuot : Subgroup GalQuot := NSub.map qMap
  have hNQuot_norm : NQuot.Normal := ⟨fun x hx g => by
    rcases hx with ⟨n, hn, rfl⟩
    rcases hSurj g with ⟨σ, rfl⟩
    exact ⟨σ * n * σ⁻¹, Subgroup.Normal.conj_mem hNSub_norm n hn σ, by simp⟩⟩
  haveI := hNQuot_norm
  have hcocycle_hom : ∀ (i : Fin r) (hi : S.hasZeroPlace i) (σ₁ σ₂ : NSub),
      S.actGL (σ₁.1 * σ₂.1) (S.za i hi (levels i hi)) - S.za i hi (levels i hi) =
      (S.actGL σ₁.1 (S.za i hi (levels i hi)) - S.za i hi (levels i hi)) +
      (S.actGL σ₂.1 (S.za i hi (levels i hi)) - S.za i hi (levels i hi)) := by
    intro i hi σ₁ σ₂
    have htriv := S.N_indiv_triv_tate i hi σ₁.1 ((S.N_all_eq_inter σ₁.1).mp σ₁.2.2 i hi)
      (kummerCocycleOf S i hi σ₂.1) (levels i hi)
    change S.actGL σ₁.1 (S.actGL σ₂.1 (S.za i hi (levels i hi)) - S.za i hi (levels i hi)) =
      S.actGL σ₂.1 (S.za i hi (levels i hi)) - S.za i hi (levels i hi) at htriv
    rw [S.actGL_mul]
    have hstep : S.actGL σ₁.1 (S.actGL σ₂.1 (S.za i hi (levels i hi))) -
        S.actGL σ₁.1 (S.za i hi (levels i hi)) =
        S.actGL σ₂.1 (S.za i hi (levels i hi)) - S.za i hi (levels i hi) := by
      rw [← map_sub]; exact htriv
    calc S.actGL σ₁.1 (S.actGL σ₂.1 (S.za i hi (levels i hi))) - S.za i hi (levels i hi)
        = (S.actGL σ₁.1 (S.actGL σ₂.1 (S.za i hi (levels i hi))) -
            S.actGL σ₁.1 (S.za i hi (levels i hi))) +
          (S.actGL σ₁.1 (S.za i hi (levels i hi)) - S.za i hi (levels i hi)) := by abel
      _ = (S.actGL σ₂.1 (S.za i hi (levels i hi)) - S.za i hi (levels i hi)) +
          (S.actGL σ₁.1 (S.za i hi (levels i hi)) - S.za i hi (levels i hi)) := by rw [hstep]
      _ = (S.actGL σ₁.1 (S.za i hi (levels i hi)) - S.za i hi (levels i hi)) +
          (S.actGL σ₂.1 (S.za i hi (levels i hi)) - S.za i hi (levels i hi)) := by abel
  let liftN : NQuot → NSub := fun g =>
    ⟨Classical.choose g.2, (Classical.choose_spec g.2).1⟩
  have hliftN_spec : ∀ g : NQuot, qMap (liftN g).1 = g.1 := fun g => (Classical.choose_spec g.2).2
  let cocycleMod : ∀ (i : Fin r) (hi : S.hasZeroPlace i), NQuot →* Multiplicative S.Vsep :=
    fun i hi => {
      toFun := fun g => Multiplicative.ofAdd
        (S.actGL (liftN g).1 (S.za i hi (levels i hi)) - S.za i hi (levels i hi))
      map_one' := by
        have h1 : qMap (liftN 1).1 = qMap (1 : S.GalL) := by rw [hliftN_spec, map_one]; rfl
        have hval := (hfactor i hi (liftN 1).1 1 h1).2
        rw [hval, S.actGL_one, sub_self]; rfl
      map_mul' := fun g₁ g₂ => by
        have hq : qMap (liftN (g₁ * g₂)).1 = qMap ((liftN g₁ * liftN g₂ : NSub)).1 := by
          rw [hliftN_spec]
          change g₁.1 * g₂.1 = qMap ((liftN g₁).1 * (liftN g₂).1)
          rw [map_mul, hliftN_spec, hliftN_spec]
        have hval := (hfactor i hi (liftN (g₁ * g₂)).1 (liftN g₁ * liftN g₂).1 hq).2
        rw [hval]
        change Multiplicative.ofAdd _ = Multiplicative.ofAdd _ * Multiplicative.ofAdd _
        rw [← ofAdd_add]
        congr 1
        exact hcocycle_hom i hi (liftN g₁) (liftN g₂)
    }
  exact {
    VL := S.VL
    ys := S.ys
    ys_ne_zero := S.ys_ne_zero
    locallyNonzero := S.locallyNonzero
    hasZeroPlace := S.hasZeroPlace
    nonzero_everywhere_of_not_hasZero := S.nonzero_everywhere_of_not_hasZero
    GalQuot := GalQuot
    NQuot := NQuot
    FiniteTorsion := fun _ _ => S.Vsep
    cocycleMod := cocycleMod
    ker_index_gt := fun i hi => by
      obtain ⟨pts, hpts⟩ := Classical.choose_spec (hlevels i hi)
      have hcard_le : (pts.image (fun σ : NSub =>
          S.actGL σ.1 (S.za i hi (levels i hi)) - S.za i hi (levels i hi))).card ≤
          (cocycleMod i hi).ker.index := by
        let fCoset : NQuot → (NQuot ⧸ (cocycleMod i hi).ker) := QuotientGroup.mk
        let toQ : NSub → NQuot := fun σ => ⟨qMap σ.1, ⟨σ.1, σ.2, rfl⟩⟩
        have hval_eq : ∀ σ : NSub,
            cocycleMod i hi (toQ σ) =
              Multiplicative.ofAdd (S.actGL σ.1 (S.za i hi (levels i hi)) - S.za i hi (levels i hi)) := by
          intro σ
          change Multiplicative.ofAdd (S.actGL (liftN (toQ σ)).1 (S.za i hi (levels i hi)) -
              S.za i hi (levels i hi)) =
            Multiplicative.ofAdd (S.actGL σ.1 (S.za i hi (levels i hi)) - S.za i hi (levels i hi))
          congr 1
          exact (hfactor i hi (liftN (toQ σ)).1 σ.1 (hliftN_spec (toQ σ))).2
        let imgCosets := pts.image (fun σ => fCoset (toQ σ))
        have h1 : (pts.image (fun σ : NSub =>
            S.actGL σ.1 (S.za i hi (levels i hi)) - S.za i hi (levels i hi))).card ≤ imgCosets.card := by
          let liftHom : (NQuot ⧸ (cocycleMod i hi).ker) →* Multiplicative S.Vsep :=
            QuotientGroup.lift (cocycleMod i hi).ker (cocycleMod i hi) (fun _ hg => hg)
          let liftImg : (NQuot ⧸ (cocycleMod i hi).ker) → S.Vsep :=
            fun q => Multiplicative.toAdd (liftHom q)
          have hsub : pts.image (fun σ : NSub =>
              S.actGL σ.1 (S.za i hi (levels i hi)) - S.za i hi (levels i hi)) ⊆
              imgCosets.image liftImg := by
            intro v hv
            rcases Finset.mem_image.mp hv with ⟨σ, hσ, rfl⟩
            refine Finset.mem_image.mpr ⟨fCoset (toQ σ), Finset.mem_image_of_mem _ hσ, ?_⟩
            change Multiplicative.toAdd (cocycleMod i hi (toQ σ)) = _
            rw [hval_eq σ]; rfl
          exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
        have h2 : imgCosets.card ≤ Nat.card (NQuot ⧸ (cocycleMod i hi).ker) := by
          rw [Nat.card_eq_fintype_card]
          exact Finset.card_le_univ _
        have h3 : Nat.card (NQuot ⧸ (cocycleMod i hi).ker) = (cocycleMod i hi).ker.index :=
          Subgroup.index_eq_card (cocycleMod i hi).ker |>.symm
        exact le_trans h1 (h3 ▸ h2)
      exact lt_of_lt_of_le hpts hcard_le
    conj_preserves_not_ker := fun i hi g h hnotker hconj => by
      obtain ⟨σh, rfl⟩ := hSurj h
      let σg := liftN g
      let σc : NSub := ⟨σh * σg.1 * σh⁻¹, Subgroup.Normal.conj_mem hNSub_norm σg.1 σg.2 σh⟩
      let gConj : NQuot := ⟨qMap σh * g.1 * (qMap σh)⁻¹,
        Subgroup.Normal.conj_mem hNQuot_norm g.1 g.2 (qMap σh)⟩
      have hqc : qMap (liftN gConj).1 = qMap σc.1 := by
        rw [hliftN_spec]; dsimp [σc, gConj]; rw [map_mul, map_mul, map_inv, hliftN_spec]
      have hc0 : S.actGL σc.1 (S.za i hi (levels i hi)) - S.za i hi (levels i hi) = 0 := by
        have h1 : cocycleMod i hi gConj = 1 := hconj
        have h2 : Multiplicative.toAdd (cocycleMod i hi gConj) = 0 := by rw [h1]; rfl
        have h3 := (hfactor i hi (liftN gConj).1 σc.1 hqc).2
        exact h3.symm.trans h2
      have hcomm : S.actGL σc.1 (S.za i hi (levels i hi)) - S.za i hi (levels i hi) =
          S.actGL σh (S.actGL σg.1 (S.za i hi (levels i hi)) - S.za i hi (levels i hi)) := by
        have hfix_dh := S.N_indiv_triv_tate i hi σg.1 ((S.N_all_eq_inter σg.1).mp σg.2.2 i hi)
          (kummerCocycleOf S i hi σh⁻¹) (levels i hi)
        change S.actGL σg.1 (S.actGL σh⁻¹ (S.za i hi (levels i hi)) - S.za i hi (levels i hi)) =
          S.actGL σh⁻¹ (S.za i hi (levels i hi)) - S.za i hi (levels i hi) at hfix_dh
        rw [map_sub] at hfix_dh
        have hstep : S.actGL σg.1 (S.actGL σh⁻¹ (S.za i hi (levels i hi))) =
            S.actGL σg.1 (S.za i hi (levels i hi)) +
            (S.actGL σh⁻¹ (S.za i hi (levels i hi)) - S.za i hi (levels i hi)) :=
          eq_add_of_sub_eq' hfix_dh
        have hhh : S.actGL σh (S.actGL σh⁻¹ (S.za i hi (levels i hi))) = S.za i hi (levels i hi) := by
          rw [← S.actGL_mul, mul_inv_cancel, S.actGL_one]
        change S.actGL (σh * σg.1 * σh⁻¹) (S.za i hi (levels i hi)) - S.za i hi (levels i hi) = _
        rw [mul_assoc, S.actGL_mul, S.actGL_mul, hstep, map_add, map_sub, hhh, map_sub]
        abel
      rw [hcomm] at hc0
      have hg0 : S.actGL σg.1 (S.za i hi (levels i hi)) - S.za i hi (levels i hi) = 0 := by
        have := congrArg (S.actGL σh⁻¹) hc0
        rw [← S.actGL_mul, inv_mul_cancel, S.actGL_one, map_zero] at this
        exact this
      apply hnotker
      change Multiplicative.ofAdd (S.actGL σg.1 (S.za i hi (levels i hi)) - S.za i hi (levels i hi)) = 1
      rw [hg0]; rfl
    isUnramified := isUnram
    frobAt := fun w => qMap (frobGL w)
    local_zero_gives_ker := fun i hi w hf hunram hzero => by
      obtain ⟨t, ht⟩ := local_zero_is_coboundary S i hi w hzero
      have hDw : frobGL w ∈ S.Dw w := hfrob_Dw w hunram
      have hcob := ht (frobGL w) hDw (levels i hi)
      let g : NQuot := ⟨qMap (frobGL w), hf⟩
      let σ : NSub := liftN g
      have hq : qMap σ.1 = qMap (frobGL w) := hliftN_spec g
      obtain ⟨hact_eq, hcoc_eq⟩ := hfactor i hi σ.1 (frobGL w) hq
      have htriv_frob : S.actGL (frobGL w) (t.1 (levels i hi)) = t.1 (levels i hi) := by
        rw [← hact_eq t]
        exact S.N_indiv_triv_tate i hi σ.1 ((S.N_all_eq_inter σ.1).mp σ.2.2 i hi) t (levels i hi)
      have hzero_coc : S.actGL σ.1 (S.za i hi (levels i hi)) - S.za i hi (levels i hi) = 0 := by
        rw [hcoc_eq]
        change (kummerCocycleOf S i hi (frobGL w)).1 (levels i hi) = 0
        rw [hcob, htriv_frob, sub_self]
      change Multiplicative.ofAdd (S.actGL σ.1 (S.za i hi (levels i hi)) - S.za i hi (levels i hi)) = 1
      rw [hzero_coc]; rfl
    geometric_chebotarev := hcheb
  }

/-- **Companion Theorem 3 (`lemma_4_2_from_sources_proof`):**
Feeds `buildAvoidanceContext S` directly into `lemma_4_2_avoidance_proof`! -/
theorem lemma_4_2_from_sources_proof {curve : WeilPlaceData} {r : ℕ}
    (S : Lemma42SourceInputs curve r) :
    (∀ (i : Fin r) (hi : S.hasZeroPlace i) (b : ℕ), 1 ≤ b →
      ¬ ∃ t : TateModule (Vsep := S.Vsep) (S.ell i hi),
        ∀ (σ : S.GalL) (a : ℕ), b • (S.actGL σ (S.za i hi a) - S.za i hi a) = S.actGL σ (t.1 a) - t.1 a) ∧
    (∃ (d : ℕ) (η : ℝ) (N₀ : ℕ), 1 ≤ d ∧ 0 < η ∧
      ∀ n ≥ N₀, d ∣ n →
        η * (curve.q : ℝ) ^ n / (n : ℝ) ≤
          (((curve.placesOfDeg n).filter (fun w => ∀ i : Fin r, S.locallyNonzero i w)).card : ℝ)) :=
  ⟨fun i hi b hb => kummer_cocycle_infinite_order S i hi b hb,
   lemma_4_2_avoidance_proof (buildAvoidanceContext S)⟩

/-! ## Group 4: Lemma 4.3 & Theorem 4.1 Companion Constructions -/

/-- **Unconditional Goursat Stabilizer Splitting (Section 4.2):**
If `H ≤ B × C` is an additive subgroup, `IsAlg` is a predicate on homomorphisms
`H.map fst →+ C ⧸ H_C` (modeling algebraic homomorphisms only, NOT abstract group
homomorphisms on torsion!), the Goursat graph map satisfies `IsAlg`, and every `IsAlg`
homomorphism vanishes, then `H` splits as `H_B × H_C`! -/
theorem stabilizer_splits_of_no_cross_hom {B C : Type*} [AddCommGroup B] [AddCommGroup C]
    (H : AddSubgroup (B × C))
    (H_B : AddSubgroup B) (H_C : AddSubgroup C)
    (hHB : ∀ b : B, b ∈ H_B ↔ (b, (0 : C)) ∈ H)
    (hHC : ∀ c : C, c ∈ H_C ↔ ((0 : B), c) ∈ H)
    (IsAlg : ((H.map (AddMonoidHom.fst B C)) →+ (C ⧸ H_C)) → Prop)
    (hgraph_alg : ∀ φ : (H.map (AddMonoidHom.fst B C)) →+ (C ⧸ H_C),
      (∀ (b : B) (c : C) (h : (b, c) ∈ H), φ ⟨b, ⟨(b, c), h, rfl⟩⟩ = (c : C ⧸ H_C)) → IsAlg φ)
    (hno_cross : ∀ (φ : (H.map (AddMonoidHom.fst B C)) →+ (C ⧸ H_C)), IsAlg φ → ∀ x, φ x = 0) :
    ∀ p : B × C, p ∈ H ↔ p.1 ∈ H_B ∧ p.2 ∈ H_C := by
  classical
  -- Construct the Goursat graph homomorphism φ : H.map fst →+ C ⧸ H_C.
  have hwell : ∀ (b : B) (c₁ c₂ : C), (b, c₁) ∈ H → (b, c₂) ∈ H →
      ((c₁ : C) : C ⧸ H_C) = ((c₂ : C) : C ⧸ H_C) := by
    intro b c₁ c₂ h1 h2
    rw [QuotientAddGroup.eq]
    have hdiff : (0, -c₁ + c₂) ∈ H := by
      have := H.add_mem (H.neg_mem h1) h2
      simpa using this
    exact (hHC _).mpr hdiff
  let pickC : (H.map (AddMonoidHom.fst B C)) → C := fun x =>
    (Classical.choose x.2).2
  have hpick_mem : ∀ x : (H.map (AddMonoidHom.fst B C)), (x.1, pickC x) ∈ H := by
    intro x
    have hspec := Classical.choose_spec x.2
    have hfst : (Classical.choose x.2).1 = x.1 := hspec.2
    have hm : ((Classical.choose x.2).1, (Classical.choose x.2).2) ∈ H := hspec.1
    rwa [hfst] at hm
  let φ : (H.map (AddMonoidHom.fst B C)) →+ (C ⧸ H_C) := {
    toFun := fun x => ((pickC x : C) : C ⧸ H_C)
    map_zero' := by
      have h0 := hwell 0 (pickC 0) 0 (hpick_mem 0) H.zero_mem
      exact h0
    map_add' := fun x y => by
      have hxy := hwell (x.1 + y.1) (pickC (x + y)) (pickC x + pickC y)
        (hpick_mem (x + y)) (H.add_mem (hpick_mem x) (hpick_mem y))
      exact hxy
  }
  have hφ_graph : ∀ (b : B) (c : C) (h : (b, c) ∈ H), φ ⟨b, ⟨(b, c), h, rfl⟩⟩ = (c : C ⧸ H_C) :=
    fun b c h => hwell b (pickC ⟨b, ⟨(b, c), h, rfl⟩⟩) c (hpick_mem ⟨b, ⟨(b, c), h, rfl⟩⟩) h
  have hφ_alg : IsAlg φ := hgraph_alg φ hφ_graph
  intro ⟨b, c⟩
  constructor
  · intro hbc
    let bx : (H.map (AddMonoidHom.fst B C)) := ⟨b, ⟨(b, c), hbc, rfl⟩⟩
    have hc_eq : ((c : C) : C ⧸ H_C) = φ bx := (hφ_graph b c hbc).symm
    have hc_zero : ((c : C) : C ⧸ H_C) = 0 := hc_eq.trans (hno_cross φ hφ_alg bx)
    have hc_mem : c ∈ H_C := (QuotientAddGroup.eq_zero_iff c).mp hc_zero
    have h0c : ((0 : B), c) ∈ H := (hHC c).mp hc_mem
    have hb0 : (b, (0 : C)) ∈ H := by
      have := H.sub_mem hbc h0c
      simpa using this
    exact ⟨(hHB b).mpr hb0, hc_mem⟩
  · rintro ⟨hb, hc⟩
    have := H.add_mem ((hHB b).mp hb) ((hHC c).mp hc)
    simpa using this

/-- Construct a `ProductCoverContext` from `Lemma43SourceInputs`, deriving BOTH
`pink_rossler_traceless` (from Pink--Rössler Theorem 3.6(b) + additive-homomorphism
tracelessness `traceless_hom_zero` + `memProduct_of_coords`) AND
`rossler_creutz_exc` (from uniform Rössler 3.1 level `a` + profinite representative
`R mod p^a` + Creutz 5.4) in Lean! -/
@[expose] noncomputable def buildProductCoverContext (S : Lemma43SourceInputs) : ProductCoverContext where
  Ext := S.Ext
  baseExt := S.baseExt
  LeExt := S.LeExt
  leExt_refl := S.leExt_refl
  leExt_trans := S.leExt_trans
  joinExt := S.joinExt
  le_joinExt_left := S.le_joinExt_left
  le_joinExt_right := S.le_joinExt_right
  ClosedSub := S.ClosedSub
  dim := S.dim
  SubScheme := S.SubScheme
  subScheme_refl := S.subScheme_refl
  subScheme_trans := S.subScheme_trans
  IsGeomIntegral := S.IsGeomIntegral
  HasDenseTorsionTranslate := S.HasDenseTorsionTranslate
  LocalVal := S.LocalVal
  memLocal := S.memLocal
  memLocal_of_subScheme := S.memLocal_of_subScheme
  W := S.W
  ClosedB := S.ClosedB
  CPts := S.CPts
  AbSubC := S.AbSubC
  bcClosedB := S.bcClosedB
  bcCPts := S.bcCPts
  bcAbSubC := S.bcAbSubC
  memProduct := S.memProduct
  productSubW := S.productSubW
  memProduct_bc := S.memProduct_bc
  productSubW_bc := S.productSubW_bc
  decompComponents := S.decompComponents
  pink_rossler_traceless := fun V hVint hVW htors => by
    obtain ⟨L, Y, c, H, M, hGrpM, hConstM, Z_M, phiC_const, geomBParam,
      hAlg, hBParam_iff, hGeom_iff, hLoc_imp⟩ :=
      S.pink_rossler_3_6_b V hVint hVW htors
    let := hGrpM
    have hzero : ∀ m : M, phiC_const m = 0 :=
      @S.traceless_hom_zero L H M hGrpM hConstM phiC_const hAlg
    have hsubW : S.productSubW Y c H := by
      apply S.productSubW_of_geom_sub_W
      intro p hpY hpC
      obtain ⟨m, hm, hpBm⟩ := (hBParam_iff p).mp hpY
      have hpV : S.memGeom p V :=
        (hGeom_iff p).mpr ⟨m, hm, hpBm, by rw [hzero m, add_zero]; exact hpC⟩
      exact S.memGeom_of_subScheme hVW hpV
    refine ⟨L, Y, c, H, hsubW, fun x hxV => ?_⟩
    obtain ⟨hxY, m, _hm, hxC⟩ := hLoc_imp x hxV
    rw [hzero m, add_zero] at hxC
    exact S.memProduct_of_coords hxY hxC
  rossler_creutz_exc := fun V hVint hVW hnot => by
    -- First obtain the UNIFORM integer a from Rössler Proposition 3.1 BEFORE choosing R!
    obtain ⟨a, ha⟩ := S.rossler_prop_3_1 V hVint hVW hnot
    -- Now choose R ∈ P(L) representing uv modulo p^a!
    let pa : ℕ+ := ⟨S.primeP ^ a, pow_pos S.hp.pos a⟩
    obtain ⟨R, hR⟩ := QuotientAddGroup.mk_surjective (S.uv.1 pa)
    obtain ⟨hsub, hdim⟩ := ha R
    exact ⟨S.excBack V a R, hsub, hdim, S.creutz_cor_5_4 V a R hR.symm⟩

/-- **Companion Theorem 4 (`lemma_4_3_from_sources_proof`):**
Derives the full Lemma 4.3 conclusion directly from `Lemma43SourceInputs`! -/
theorem lemma_4_3_from_sources_proof (S : Lemma43SourceInputs) :
    ∃ (L : S.Ext) (pieces : Finset (S.ClosedB L × S.CPts L × S.AbSubC L)),
      (∀ P ∈ pieces, S.productSubW P.1 P.2.1 P.2.2) ∧
      (∀ x : S.LocalVal, S.memLocal x S.W →
        ∃ P ∈ pieces, S.memProduct x P.1 P.2.1 P.2.2) := by
  classical
  obtain ⟨L, ps, hpsW, hpsCov⟩ := lemma_4_3_product_cover_proof (buildProductCoverContext S)
  refine ⟨L, ps.image (fun P => (P.Y, P.c, P.H)), ?_, ?_⟩
  · intro P hP
    rcases Finset.mem_image.mp hP with ⟨Q, hQ, rfl⟩
    exact hpsW Q hQ
  · intro x hx
    obtain ⟨Q, hQ, hxQ⟩ := hpsCov x hx
    exact ⟨(Q.Y, Q.c, Q.H), Finset.mem_image_of_mem _ hQ, hxQ⟩

/-- **Section 4.3 Initial Splitting Construction (`Milne AV §8 & Proposition 12.1`):**
From pure textbook `MilneAVSplitSourceInputs AK`, PROVES IN LEAN:
1. Existence of a maximal-dimension finite sum `V_max = sumConstImgs S F_max` of images of
   constant-AV homomorphisms into `A_{\bar K}`;
2. **Galois stability** `∀ σ : S.GalK, S.galActSub σ V_max = V_max` (from maximality!);
3. **Actual geometric tracelessness** `∀ f : S.ConstHomToA, S.LeSub (S.imConst f) C → S.dimSub (S.imConst f) = 0`
   of the Poincaré complement `C` to `V_max` (NO existential `Prop`!);
4. Construction of `(rhoB, rhoC, mSplit)` via second Poincaré complement `A'` to
   `(ker φ)⁰_red` + `Milne AV §8` isogeny inversion satisfying
   `∀ a : AK, phiB (rhoB a) + phiC (rhoC a) = (mSplit : ℕ) • a`! -/
theorem thm_4_1_split_from_sources {AK : Type} [AddCommGroup AK]
    (S : MilneAVSplitSourceInputs AK) :
    ∃ (F_max : List S.ConstHomToA)
      (hgal : ∀ σ : S.GalK, S.galActSub σ (sumConstImgs S F_max) = sumConstImgs S F_max)
      (C : S.AbSubA) (CK : Type)
      (_ : AddCommGroup CK) (_ : Module.Finite ℤ CK)
      (phiC : CK →+ AK)
      (mSplit : ℕ+) (rhoB : AK →+ S.BKOf F_max hgal) (rhoC : AK →+ CK),
      (∀ f : S.ConstHomToA,
        S.dimSub (S.sumSub (sumConstImgs S F_max) (S.imConst f)) ≤
          S.dimSub (sumConstImgs S F_max)) ∧
      S.FiniteInter (sumConstImgs S F_max) C ∧
      (∀ f : S.ConstHomToA, S.LeSub (S.imConst f) C → S.dimSub (S.imConst f) = 0) ∧
      (∀ a : AK, S.phiBOf F_max hgal (rhoB a) + phiC (rhoC a) = (mSplit : ℕ) • a) := by
  obtain ⟨F_max, hmax⟩ := exists_max_const_sum S
  have hgal : ∀ σ : S.GalK, S.galActSub σ (sumConstImgs S F_max) = sumConstImgs S F_max :=
    max_const_sum_galois_stable S F_max hmax
  have hmax_step : ∀ f : S.ConstHomToA,
      S.dimSub (S.sumSub (sumConstImgs S F_max) (S.imConst f)) ≤
        S.dimSub (sumConstImgs S F_max) := by
    intro f
    have hcons := hmax (f :: F_max)
    simpa [sumConstImgs, S.sumSub_comm] using hcons
  obtain ⟨C, CK, hGrpC, hFGC, phiC, hfinInt, hsurj⟩ :=
    S.poincare_complement_A F_max hgal
  let _ := hGrpC
  let _ := hFGC
  -- PROVE actual geometric tracelessness of C by maximality of F_max!
  have htraceless : ∀ f : S.ConstHomToA, S.LeSub (S.imConst f) C → S.dimSub (S.imConst f) = 0 := by
    intro f hfC
    by_contra hne
    have hpos : 0 < S.dimSub (S.imConst f) := Nat.pos_of_ne_zero hne
    have hnotle : ¬ S.LeSub (S.imConst f) (sumConstImgs S F_max) :=
      S.not_le_of_finiteInter hfinInt hfC hpos
    have hgt : S.dimSub (sumConstImgs S F_max) <
        S.dimSub (S.sumSub (sumConstImgs S F_max) (S.imConst f)) :=
      S.dim_sum_gt_of_not_le (sumConstImgs S F_max) (S.imConst f) hnotle
    exact not_lt_of_ge (hmax_step f) hgt
  -- Apply Milne AV Prop. 12.1 a second time to (ker φ)⁰_red and Milne AV §8 isogeny inversion!
  obtain ⟨A'K, hGrpA', inclA', hisog⟩ :=
    S.poincare_complement_ker (S.BKOf F_max hgal × CK)
      (AddMonoidHom.coprod (S.phiBOf F_max hgal) phiC) hsurj
  let _ := hGrpA'
  obtain ⟨mSplit, rho', hinv⟩ :=
    S.milne_av_isogeny_inversion A'K
      ((AddMonoidHom.coprod (S.phiBOf F_max hgal) phiC).comp inclA') hisog
  refine ⟨F_max, hgal, C, CK, hGrpC, hFGC, phiC, mSplit,
    (AddMonoidHom.fst (S.BKOf F_max hgal) CK).comp (inclA'.comp rho'),
    (AddMonoidHom.snd (S.BKOf F_max hgal) CK).comp (inclA'.comp rho'),
    hmax_step, hfinInt, htraceless, fun a => ?_⟩
  have h := hinv a
  simpa [AddMonoidHom.coprod_apply] using h

/-- **End-to-End `ClosureContext` Builder from `SourceClosureInputs`:**
Wires ALL FOUR source-level companions (`MilneAVSplitSourceInputs` → `buildSplitFromMilneAV`,
`buildProductCoverContext`, `buildAvoidanceContext`, and `buildConstantDescentContext` →
`buildInterpolationContext`) directly into a single `ClosureContext` on the SAME
`(AK, onX, x, curveK, seq, hitsX)`! -/
@[expose] noncomputable def buildClosureContext
    {AK : Type} [AddCommGroup AK] [Module.Finite ℤ AK] {onX : Set AK} {x : ProfiniteElem AK}
    {curveK : WeilPlaceData} {seq : ℕ → ℕ}
    {hitsX : ∀ {n : ℕ}, curveK.GeomPt n → Prop} [∀ n, DecidablePred (@hitsX n)]
    (S : SourceClosureInputs AK onX x curveK seq hitsX) :
    ClosureContext AK onX x curveK seq hitsX where
  seq_div := S.seq_div
  misses_little_o_K := S.misses_little_o_K
  BK := (buildSplitFromMilneAV S.milneSplit).BK
  CK := (buildSplitFromMilneAV S.milneSplit).CK
  phiB := (buildSplitFromMilneAV S.milneSplit).phiB
  phiC := (buildSplitFromMilneAV S.milneSplit).phiC
  rhoB := (AddMonoidHom.fst (buildSplitFromMilneAV S.milneSplit).BK
    (buildSplitFromMilneAV S.milneSplit).CK).comp (buildSplitFromMilneAV S.milneSplit).isogInv
  rhoC := (AddMonoidHom.snd (buildSplitFromMilneAV S.milneSplit).BK
    (buildSplitFromMilneAV S.milneSplit).CK).comp (buildSplitFromMilneAV S.milneSplit).isogInv
  mSplit := (buildSplitFromMilneAV S.milneSplit).mSplit
  phi_comp_rho := (buildSplitFromMilneAV S.milneSplit).isogInv_spec
  prodCoverOf := fun aShift u v hsplit =>
    buildProductCoverContext (S.prodCoverSources aShift u v hsplit (buildSplitFromMilneAV S.milneSplit).C_traceless)
  ExtensionData := S.ExtensionData
  mkExtData := S.mkExtData
  curveL := S.curveL
  constDegL := S.constDegL
  constDegL_pos := S.constDegL_pos
  curveL_q_eq := S.curveL_q_eq
  degCoverL := S.degCoverL
  degCoverL_pos := S.degCoverL_pos
  coverMap := S.coverMap
  coverMap_fiber_le := S.coverMap_fiber_le
  geomToLocal := S.geomToLocal
  hitsX_pulls_back_to_W := S.hitsX_pulls_back_to_W
  QuotC := S.QuotC
  addCommGroupQuotC := S.addCommGroupQuotC
  fgQuotC := S.fgQuotC
  piC := S.piC
  targetC := S.targetC
  onY := S.onY
  pair_in_X := S.pair_in_X
  localCZero := S.localCZero
  decLocalCZero := S.decLocalCZero
  localBHit := S.localBHit
  decLocalBHit := S.decLocalBHit
  memProduct_splits := S.memProduct_splits
  badAvoidance := fun ed r bad hbad => by
    obtain ⟨acS, proj, hproj, hloc⟩ :=
      S.badAvoidanceSources ed r (fun i => (bad i).Y) (fun i => (bad i).c) (fun i => (bad i).H) hbad
    exact ⟨buildAvoidanceContext acS, proj, hproj, hloc⟩
  constantDescentOfPosProp := fun ed Y seqL η hη hseqL hhits =>
    @buildConstantDescentContext (buildSplitFromMilneAV S.milneSplit).BK _ _ (S.curveL ed) seqL
      (S.onY ed Y) (fun _n Q => S.localBHit ed Y Q) (fun n => S.decLocalBHit ed Y n)
      (S.constantDescentSources ed Y seqL η hη hseqL hhits)

/-- **End-to-End `MainTheoremContext` Builder from `SourceMainTheoremContext`:**
Feeds `buildClosureContext` (which wires all four source-level companions) directly into
`MainTheoremContext` on the translated instance `(t₀, x, seq)`! -/
@[expose] noncomputable def buildMainTheoremContext (S : SourceMainTheoremContext) :
    MainTheoremContext where
  curve := S.curve
  Tv := S.Tv
  TK := S.TK
  Xv := S.Xv
  isClosed_Xv := S.isClosed_Xv
  T_BM := S.T_BM
  BrClassX := S.BrClassX
  InvGroup := S.InvGroup
  bmSumX := S.bmSumX
  X_BM := S.X_BM
  X_BM_eq := S.X_BM_eq
  bm_reciprocity := S.bm_reciprocity
  bm_ortho_closed := S.bm_ortho_closed
  bm_restriction := Set.Subset.trans S.bm_restriction Set.inter_subset_right
  ShaDivVanishes := S.ShaDivVanishes
  openai_divisors_thm_1_2 := S.openai_divisors_thm_1_2
  TK_sub_TBM := S.TK_sub_TBM
  creutz_thm_6_4 := S.creutz_thm_6_4
  isCompact_closure_TK := S.isCompact_closure_TK
  AK := S.AK
  onX_A := S.onX_A
  toHat := S.toHat
  pv_prop_4_1_closure_iff := S.pv_prop_4_1_closure_iff
  mkClosureCtx := fun t₀ ht₀ x hx seq hseq hneg =>
    buildClosureContext (S.mkClosureSources t₀ ht₀ x hx seq hseq hneg)

/-- **End-to-End `ConstantAmbientContext` Builder from `SourceConstantAmbientContext`:**
Feeds `buildConstantDescentContext` (containing `buildInterpolationContext`) directly into
`ConstantAmbientContext` on the translated instance! -/
@[expose] noncomputable def buildConstantAmbientContext (S : SourceConstantAmbientContext) :
    ConstantAmbientContext where
  toMainTheoremContext := buildMainTheoremContext S.toSourceMainTheoremContext
  mkConstantDescentCtx := fun t₀ ht₀ x hx seq η hseq hη hpos =>
    buildConstantDescentContext (S.mkConstantDescentSources t₀ ht₀ x hx seq η hseq hη hpos)

end PoonenVoloch.Proofs
