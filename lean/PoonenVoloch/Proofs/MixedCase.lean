-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.GroupTheory.Index
public import PoonenVoloch.Defs.MixedCase
public import PoonenVoloch.Proofs.Density
public import PoonenVoloch.Proofs.Profinite

/-!
# Section 4: Simultaneous Avoidance, Product Cover, and Full Adelic Closure

Proves:
- `geometric_kernel_persistence` & `subgroup_union_avoidance` (`lemma_4_2_galois_cocycle_core_proof`):
  100% unconditional Mathlib proofs of the Section 4.1 Galois-cocycle kernel persistence
  and simultaneous finite-group subgroup-union avoidance.
- `lemma_4_2_avoidance_proof`: full proof of Lemma 4.2 combining subgroup avoidance,
  local coboundary exclusion at unramified places, and pure geometric Chebotarev.
- `lemma_4_3_product_cover_proof`: full proof of Lemma 4.3 by well-founded induction on
  dimension (restricted to geometrically integral components) and folding common finite
  Galois splitting fields via `joinExt`.
- `theorem_4_1_closure_of`: full proof of Theorem 4.1 (zero Tate--Shafarevich finiteness)
  starting from the original curve `curveK`, proving profinite splitting `x = a + φ(u, v)`,
  bounded-fiber cover pullback of `o(q^n)` misses from `curveK` to `curveL`, and combining
  Lemma 4.3, Lemma 4.2, Proposition 3.1, and `profinite_coset_lifting_fg`.
-/

public section

namespace PoonenVoloch.Proofs

/-- **Unconditional Section 4.1 Geometric Kernel Persistence:**
If `G_geom ◁ G` has abelian quotient (commutators lie in `G_geom`), `N ◁ G`, `T^G = 0`,
and `φ : N → T` is a `G`-equivariant homomorphism vanishing on `N ∩ G_geom`, then `φ = 0`. -/
theorem geometric_kernel_persistence (G : Type) [Group G] (G_geom N : Subgroup G)
    (_ : G_geom.Normal) (hN : N.Normal)
    (hcomm : ∀ g h : G, g * h * g⁻¹ * h⁻¹ ∈ G_geom)
    (T : Type) [AddCommGroup T] (act : G → (T →+ T))
    (_ : ∀ g h t, act (g * h) t = act g (act h t))
    (hfix : ∀ t : T, (∀ g : G, act g t = t) → t = 0)
    (φ : N → T)
    (hφ_mul : ∀ x y : N, φ (x * y) = φ x + φ y)
    (hφ_equiv : ∀ (g : G) (x : N),
      φ ⟨g * x.1 * g⁻¹, Subgroup.Normal.conj_mem hN x.1 x.2 g⟩ = act g (φ x))
    (hφ_geom : ∀ x : N, x.1 ∈ G_geom → φ x = 0) :
    ∀ x : N, φ x = 0 := by
  have hφ_one : φ 1 = 0 := by
    have h := hφ_mul 1 1
    rw [mul_one] at h
    have h0 : φ 1 + 0 = φ 1 + φ 1 := by rw [add_zero]; exact h
    exact (add_left_cancel h0).symm
  have hφ_inv : ∀ x : N, φ x⁻¹ = -φ x := by
    intro x
    have h := hφ_mul x x⁻¹
    rw [mul_inv_cancel, hφ_one] at h
    exact eq_neg_of_add_eq_zero_right h.symm
  intro x
  apply hfix (φ x)
  intro g
  let gx : N := ⟨g * x.1 * g⁻¹, Subgroup.Normal.conj_mem hN x.1 x.2 g⟩
  have hcomm_mem : (gx * x⁻¹).1 ∈ G_geom := hcomm g x.1
  have h0 : φ (gx * x⁻¹) = 0 := hφ_geom (gx * x⁻¹) hcomm_mem
  rw [hφ_mul, hφ_inv, hφ_equiv g x] at h0
  exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h0)

/-- **Unconditional Finite-Group Avoidance Core (Lemma 4.2):**
In any finite group `G`, if a collection of at most `r` subgroups each has index `> r`,
then their union is a proper subset of `G`. -/
theorem subgroup_union_avoidance {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (r : ℕ) (P : Fin r → Prop) [DecidablePred P]
    (H : ∀ i : Fin r, P i → Subgroup G) [∀ i hi, DecidablePred (· ∈ H i hi)]
    (hidx : ∀ i hi, r < (H i hi).index) :
    ∃ g : G, ∀ i hi, g ∉ H i hi := by
  classical
  let active : Finset (Fin r) := Finset.univ.filter P
  let bad : Finset G := active.biUnion (fun i =>
    if hi : P i then Finset.univ.filter (fun g : G => g ∈ H i hi) else ∅)
  have hbad_lt : bad.card < Fintype.card G := by
    have hmul_le : ∀ i ∈ active,
        (if hi : P i then Finset.univ.filter (fun g : G => g ∈ H i hi) else ∅).card * (r + 1) ≤
          Fintype.card G := by
      intro i hi_mem
      have hi : P i := (Finset.mem_filter.mp hi_mem).2
      simp only [hi, ↓reduceDIte]
      have hcard_eq : (Finset.univ.filter (fun g : G => g ∈ H i hi)).card = Nat.card (H i hi) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hlag : Nat.card (H i hi) * (H i hi).index = Nat.card G :=
        Subgroup.card_mul_index (H i hi)
      have hG : Nat.card G = Fintype.card G := Nat.card_eq_fintype_card
      have hgt : r + 1 ≤ (H i hi).index := hidx i hi
      calc (Finset.univ.filter (fun g : G => g ∈ H i hi)).card * (r + 1)
          = Nat.card (H i hi) * (r + 1) := by rw [hcard_eq]
        _ ≤ Nat.card (H i hi) * (H i hi).index := Nat.mul_le_mul_left _ hgt
        _ = Fintype.card G := by rw [hlag, hG]
    have hsum_le : bad.card * (r + 1) ≤ active.card * Fintype.card G := by
      calc bad.card * (r + 1)
          ≤ (∑ i ∈ active,
              (if hi : P i then Finset.univ.filter (fun g : G => g ∈ H i hi) else ∅).card) * (r + 1) :=
            Nat.mul_le_mul_right _ Finset.card_biUnion_le
        _ = ∑ i ∈ active,
              (if hi : P i then Finset.univ.filter (fun g : G => g ∈ H i hi) else ∅).card * (r + 1) :=
            Finset.sum_mul _ _ _
        _ ≤ ∑ _i ∈ active, Fintype.card G := Finset.sum_le_sum hmul_le
        _ = active.card * Fintype.card G := by simp
    have hact_le : active.card ≤ r := by
      calc active.card ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_filter_le _ _
        _ = r := by simp
    have hposG : 0 < Fintype.card G := Fintype.card_pos
    have hstrict : active.card * Fintype.card G < (r + 1) * Fintype.card G := by
      have : active.card < r + 1 := Nat.lt_succ_of_le hact_le
      exact Nat.mul_lt_mul_of_pos_right this hposG
    have hlt_mul : bad.card * (r + 1) < Fintype.card G * (r + 1) := by
      calc bad.card * (r + 1) ≤ active.card * Fintype.card G := hsum_le
        _ < (r + 1) * Fintype.card G := hstrict
        _ = Fintype.card G * (r + 1) := Nat.mul_comm _ _
    exact Nat.lt_of_mul_lt_mul_right hlt_mul
  have hne : (Finset.univ \ bad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : Finset.univ ⊆ bad := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle : Fintype.card G ≤ bad.card := by
      simpa using Finset.card_le_card hsub
    omega
  rcases hne with ⟨g, hg⟩
  have hg_not : g ∉ bad := (Finset.mem_sdiff.mp hg).2
  refine ⟨g, fun i hi hgH => hg_not ?_⟩
  rw [Finset.mem_biUnion]
  refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, ?_⟩
  simp only [hi, ↓reduceDIte]
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ g, hgH⟩

/-- Combined unconditional proof for `PoonenVoloch.Paper.lemma_4_2_galois_cocycle_core`. -/
theorem lemma_4_2_galois_cocycle_core_proof :
    (∀ (G : Type) [Group G] (G_geom N : Subgroup G)
      (_ : G_geom.Normal) (hN : N.Normal)
      (_ : ∀ g h : G, g * h * g⁻¹ * h⁻¹ ∈ G_geom)
      (T : Type) [AddCommGroup T] (act : G → (T →+ T))
      (_ : ∀ g h t, act (g * h) t = act g (act h t))
      (_ : ∀ t : T, (∀ g : G, act g t = t) → t = 0)
      (φ : N → T)
      (_ : ∀ x y : N, φ (x * y) = φ x + φ y)
      (_ : ∀ (g : G) (x : N), φ ⟨g * x.1 * g⁻¹, Subgroup.Normal.conj_mem hN x.1 x.2 g⟩ = act g (φ x))
      (_ : ∀ x : N, x.1 ∈ G_geom → φ x = 0),
      ∀ x : N, φ x = 0) ∧
    (∀ (G : Type) [Group G] [Fintype G] [DecidableEq G]
      (r : ℕ) (P : Fin r → Prop) [DecidablePred P]
      (H : ∀ i : Fin r, P i → Subgroup G) [∀ i hi, DecidablePred (· ∈ H i hi)],
      (∀ i hi, r < (H i hi).index) →
      ∃ g : G, ∀ i hi, g ∉ H i hi) :=
  ⟨geometric_kernel_persistence, fun _G _ _ _ r P _ H _ hidx => subgroup_union_avoidance r P H hidx⟩

/-- **Proof of Lemma 4.2** (Simultaneous avoidance in specified degrees), explicitly
combining subgroup-union avoidance, local coboundary exclusion at unramified places,
and pure geometric Chebotarev counting a single Frobenius conjugacy class. -/
theorem lemma_4_2_avoidance_proof {curve : WeilPlaceData} {r : ℕ}
    (ctx : AvoidanceContext curve r) :
    ∃ (d : ℕ) (η : ℝ) (N₀ : ℕ), 1 ≤ d ∧ 0 < η ∧
      ∀ n ≥ N₀, d ∣ n →
        η * (curve.q : ℝ) ^ n / (n : ℝ) ≤
          (((curve.placesOfDeg n).filter (fun w => ∀ i : Fin r, ctx.locallyNonzero i w)).card : ℝ) := by
  classical
  obtain ⟨g, hg⟩ := subgroup_union_avoidance r ctx.hasZeroPlace
    (fun i hi => (ctx.cocycleMod i hi).ker) ctx.ker_index_gt
  obtain ⟨d, η, N₀, hd, hη, hcheb⟩ := ctx.geometric_chebotarev g
  refine ⟨d, η, N₀, hd, hη, fun n hn hdn => ?_⟩
  have hsub : (curve.placesOfDeg n).filter
      (fun w => ctx.isUnramified w ∧ ∃ h : ctx.GalQuot, h * g.1 * h⁻¹ = ctx.frobAt w) ⊆
      (curve.placesOfDeg n).filter (fun w => ∀ i : Fin r, ctx.locallyNonzero i w) := by
    intro w hw
    rcases Finset.mem_filter.mp hw with ⟨hw_deg, hw_unram, ⟨h, hh⟩⟩
    refine Finset.mem_filter.mpr ⟨hw_deg, fun i => ?_⟩
    by_cases hi : ctx.hasZeroPlace i
    · by_contra hzero
      have hfN : ctx.frobAt w ∈ ctx.NQuot := by
        rw [← hh]
        exact Subgroup.Normal.conj_mem ctx.normalNQuot g.1 g.2 h
      have hker : (⟨ctx.frobAt w, hfN⟩ : ctx.NQuot) ∈ (ctx.cocycleMod i hi).ker :=
        ctx.local_zero_gives_ker i hi w hfN hw_unram hzero
      have hnotker := ctx.conj_preserves_not_ker i hi g h (hg i hi)
      have heq_sub : (⟨h * g.1 * h⁻¹, Subgroup.Normal.conj_mem ctx.normalNQuot g.1 g.2 h⟩ : ctx.NQuot) =
          ⟨ctx.frobAt w, hfN⟩ := Subtype.ext hh
      rw [heq_sub] at hnotker
      exact hnotker hker
    · exact ctx.nonzero_everywhere_of_not_hasZero i hi w
  have hcard_le : (((curve.placesOfDeg n).filter
      (fun w => ctx.isUnramified w ∧ ∃ h : ctx.GalQuot, h * g.1 * h⁻¹ = ctx.frobAt w)).card : ℝ) ≤
      (((curve.placesOfDeg n).filter (fun w => ∀ i : Fin r, ctx.locallyNonzero i w)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hcheb' := hcheb n hn hdn
  have hcard_eq : (open Classical in ((curve.placesOfDeg n).filter
      (fun w => ctx.isUnramified w ∧ ∃ h : ctx.GalQuot, h * g.1 * h⁻¹ = ctx.frobAt w)).card) =
      ((curve.placesOfDeg n).filter
      (fun w => ctx.isUnramified w ∧ ∃ h : ctx.GalQuot, h * g.1 * h⁻¹ = ctx.frobAt w)).card := by
    congr 1
  exact le_trans (hcard_eq ▸ hcheb') hcard_le

/-- Base-change a typed product piece along `LeExt L₁ L₂`. -/
def baseChangePiece {ctx : ProductCoverContext} {L₁ L₂ : ctx.Ext} (h : ctx.LeExt L₁ L₂)
    (P : TypedProductPiece ctx L₁) : TypedProductPiece ctx L₂ :=
  ⟨ctx.bcClosedB h P.Y, ctx.bcCPts h P.c, ctx.bcAbSubC h P.H⟩

/-- **Proof of Lemma 4.3** (Finite union of typed products over a common finite Galois
splitting extension `L / K`), by well-founded induction on `dim U` (restricted to
geometrically integral components) and folding `joinExt`. -/
theorem lemma_4_3_product_cover_proof (ctx : ProductCoverContext) :
    ∃ (L : ctx.Ext) (pieces : Finset (TypedProductPiece ctx L)),
      (∀ P ∈ pieces, ctx.productSubW P.Y P.c P.H) ∧
      (∀ x : ctx.LocalVal, ctx.memLocal x ctx.W →
        ∃ P ∈ pieces, ctx.memProduct x P.Y P.c P.H) := by
  classical
  have hind : ∀ d : ℕ, ∀ U : ctx.ClosedSub, ctx.dim U ≤ d →
      ctx.SubScheme U ctx.W →
      ∃ (L : ctx.Ext) (pieces : Finset (TypedProductPiece ctx L)),
        (∀ P ∈ pieces, ctx.productSubW P.Y P.c P.H) ∧
        (∀ x : ctx.LocalVal, ctx.memLocal x U →
          ∃ P ∈ pieces, ctx.memProduct x P.Y P.c P.H) := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro U hU hUW
      obtain ⟨comps, hcomps_prop, hcomps_cov⟩ := ctx.decompComponents U hUW
      have hcomp_cover : ∀ V ∈ comps,
          ∃ (L : ctx.Ext) (pieces : Finset (TypedProductPiece ctx L)),
            (∀ P ∈ pieces, ctx.productSubW P.Y P.c P.H) ∧
            (∀ x : ctx.LocalVal, ctx.memLocal x V →
              ∃ P ∈ pieces, ctx.memProduct x P.Y P.c P.H) := by
        intro V hV
        obtain ⟨hV_int, hV_dim, hVU⟩ := hcomps_prop V hV
        have hVW : ctx.SubScheme V ctx.W := ctx.subScheme_trans hVU hUW
        by_cases htors : ctx.HasDenseTorsionTranslate V
        · obtain ⟨L, Y, c, H, hsubW, hcov⟩ := ctx.pink_rossler_traceless V hV_int hVW htors
          refine ⟨L, {⟨Y, c, H⟩}, ?_, ?_⟩
          · intro P hP; rw [Finset.mem_singleton.mp hP]; exact hsubW
          · intro x hx; exact ⟨⟨Y, c, H⟩, Finset.mem_singleton_self _, hcov x hx⟩
        · obtain ⟨V', hV'V, hlt, hVV'⟩ := ctx.rossler_creutz_exc V hV_int hVW htors
          have hV'lt : ctx.dim V' < d := lt_of_lt_of_le hlt (le_trans hV_dim hU)
          have hV'W : ctx.SubScheme V' ctx.W := ctx.subScheme_trans hV'V hVW
          obtain ⟨L, ps, hpsW, hpsCov⟩ := ih (ctx.dim V') hV'lt V' le_rfl hV'W
          exact ⟨L, ps, hpsW, fun x hx => hpsCov x (hVV' x hx)⟩
      -- Fold the finite family of covers over `comps` into one common finite Galois extension `L`.
      have hfold : ∀ (S : Finset ctx.ClosedSub), S ⊆ comps →
          ∃ (L : ctx.Ext) (pieces : Finset (TypedProductPiece ctx L)),
            (∀ P ∈ pieces, ctx.productSubW P.Y P.c P.H) ∧
            (∀ V ∈ S, ∀ x : ctx.LocalVal, ctx.memLocal x V →
              ∃ P ∈ pieces, ctx.memProduct x P.Y P.c P.H) := by
        intro S
        induction S using Finset.induction_on with
        | empty =>
          intro _
          exact ⟨ctx.baseExt, ∅, fun _ h => False.elim (Finset.notMem_empty _ h),
            fun _ h => False.elim (Finset.notMem_empty _ h)⟩
        | @insert V s hVs ihs =>
          intro hsub
          have hV_in : V ∈ comps := hsub (Finset.mem_insert_self V s)
          have hs_sub : s ⊆ comps := fun W hW => hsub (Finset.mem_insert_of_mem hW)
          obtain ⟨LV, psV, hpsVW, hpsVCov⟩ := hcomp_cover V hV_in
          obtain ⟨Ls, pss, hpssW, hpssCov⟩ := ihs hs_sub
          let L := ctx.joinExt LV Ls
          let hL1 := ctx.le_joinExt_left LV Ls
          let hL2 := ctx.le_joinExt_right LV Ls
          let ps := psV.image (baseChangePiece hL1) ∪ pss.image (baseChangePiece hL2)
          refine ⟨L, ps, ?_, ?_⟩
          · intro P hP
            rcases Finset.mem_union.mp hP with h1 | h2
            · rcases Finset.mem_image.mp h1 with ⟨Q, hQ, rfl⟩
              exact ctx.productSubW_bc hL1 (hpsVW Q hQ)
            · rcases Finset.mem_image.mp h2 with ⟨Q, hQ, rfl⟩
              exact ctx.productSubW_bc hL2 (hpssW Q hQ)
          · intro W hW x hx
            rcases Finset.mem_insert.mp hW with rfl | hWs
            · obtain ⟨Q, hQ, hxQ⟩ := hpsVCov x hx
              exact ⟨baseChangePiece hL1 Q,
                Finset.mem_union_left _ (Finset.mem_image_of_mem _ hQ),
                ctx.memProduct_bc hL1 hxQ⟩
            · obtain ⟨Q, hQ, hxQ⟩ := hpssCov W hWs x hx
              exact ⟨baseChangePiece hL2 Q,
                Finset.mem_union_right _ (Finset.mem_image_of_mem _ hQ),
                ctx.memProduct_bc hL2 hxQ⟩
      obtain ⟨L, pieces, hpiecesW, hpiecesCov⟩ := hfold comps Finset.Subset.rfl
      refine ⟨L, pieces, hpiecesW, fun x hx => ?_⟩
      obtain ⟨V, hV, hxV⟩ := hcomps_cov x hx
      exact hpiecesCov V hV x hxV
  exact hind (ctx.dim ctx.W) ctx.W le_rfl (ctx.subScheme_refl ctx.W)

/-- Helper: any strictly increasing subsequence of a `DivisibleSeq` is again a `DivisibleSeq`. -/
lemma divisibleSeq_comp_strictMono {seq sub : ℕ → ℕ}
    (hseq : DivisibleSeq seq) (hsub : StrictMono sub) :
    DivisibleSeq (fun k => seq (sub k)) :=
  ⟨fun k => hseq.1 (sub k),
   hseq.2.1.comp hsub.tendsto_atTop,
   fun d hd => hsub.tendsto_atTop.eventually (hseq.2.2 d hd)⟩

/-- Helper: infinite pigeonhole on a finite set `S : Finset α`. -/
lemma infinite_pigeonhole_finset {α : Type*} (S : Finset α) (f : ℕ → α) (J₀ : ℕ)
    (hf : ∀ j ≥ J₀, f j ∈ S) :
    ∃ (a₀ : α) (sub : ℕ → ℕ), a₀ ∈ S ∧ StrictMono sub ∧
      (∀ k, J₀ ≤ sub k) ∧ (∀ k, f (sub k) = a₀) := by
  classical
  have hinf : ∃ a₀ ∈ S, ∀ N : ℕ, ∃ j ≥ max N J₀, f j = a₀ := by
    by_contra hall
    push Not at hall
    choose B hB using hall
    let M : ℕ := max J₀ (S.sup (fun a => if ha : a ∈ S then B a ha else 0))
    have hM_ge : J₀ ≤ M := le_max_left _ _
    have hmem : f M ∈ S := hf M hM_ge
    have hB_le : B (f M) hmem ≤ M := by
      have h1 : (if ha : f M ∈ S then B (f M) ha else 0) ≤
          S.sup (fun a => if ha : a ∈ S then B a ha else 0) :=
        Finset.le_sup (f := fun a => if ha : a ∈ S then B a ha else 0) hmem
      simp only [hmem, ↓reduceDIte] at h1
      exact le_trans h1 (le_max_right _ _)
    exact hB (f M) hmem M (max_le hB_le hM_ge) rfl
  rcases hinf with ⟨a₀, ha₀, hfreq⟩
  let step : ℕ → ℕ := fun prev => Classical.choose (hfreq (prev + 1))
  let sub : ℕ → ℕ := Nat.rec (Classical.choose (hfreq J₀)) (fun _ acc => step acc)
  have hsub_ge : ∀ k, J₀ ≤ sub k ∧ f (sub k) = a₀ := by
    intro k
    cases k with
    | zero =>
      have h := Classical.choose_spec (hfreq J₀)
      exact ⟨le_trans (le_max_right _ _) h.1, h.2⟩
    | succ m =>
      have h := Classical.choose_spec (hfreq (sub m + 1))
      exact ⟨le_trans (le_max_right _ _) h.1, h.2⟩
  have hsub_strict : StrictMono sub := by
    apply strictMono_nat_of_lt_succ
    intro m
    have h := Classical.choose_spec (hfreq (sub m + 1))
    have : sub m + 1 ≤ sub (m + 1) := le_trans (le_max_left _ _) h.1
    omega
  exact ⟨a₀, sub, ha₀, hsub_strict, fun k => (hsub_ge k).1, fun k => (hsub_ge k).2⟩

/-- Helper: given a divisible sequence `seq` on `curveK` and constant-field degree `e ≥ 1`,
passing to a tail where `e ∣ seq j` and dividing by `e` yields a divisible sequence `seqL`
on `curveL` with `e * seqL k = seq (tail k)`, and bounded-fiber cover pullback preserves
`o(q^n)` missed geometric points! -/
lemma pullback_misses_little_o
    (curveK curveL : WeilPlaceData) (e degC : ℕ) (he : 1 ≤ e) (hdegC : 1 ≤ degC)
    (hqL : curveL.q = curveK.q ^ e)
    (coverMap : ∀ n : ℕ, curveL.GeomPt n → curveK.GeomPt (e * n))
    (hfiber : ∀ (n : ℕ) (P : curveK.GeomPt (e * n)),
      open Classical in
      (Finset.univ.filter (fun Q : curveL.GeomPt n => coverMap n Q = P)).card ≤ degC)
    (seq : ℕ → ℕ) (hseq : DivisibleSeq seq)
    (hitsX : ∀ {n : ℕ}, curveK.GeomPt n → Prop) [∀ n, DecidablePred (@hitsX n)]
    (hmissK : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in Filter.atTop,
      ((Finset.univ.filter (fun P : curveK.GeomPt (seq j) => ¬ hitsX P)).card : ℝ) <
        ε * (curveK.q : ℝ) ^ (seq j)) :
    ∃ (seqL : ℕ → ℕ), DivisibleSeq seqL ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ k in Filter.atTop,
        ((Finset.univ.filter (fun Q : curveL.GeomPt (seqL k) =>
          ¬ hitsX (coverMap (seqL k) Q))).card : ℝ) <
            ε * (curveL.q : ℝ) ^ (seqL k) := by
  classical
  have hev_e : ∀ᶠ j in Filter.atTop, e ∣ seq j := hseq.2.2 e (by omega)
  have hev_ge : ∀ᶠ j in Filter.atTop, e ≤ seq j :=
    hseq.2.1.eventually (Filter.eventually_ge_atTop e)
  have hev_both : ∀ᶠ j in Filter.atTop, e ∣ seq j ∧ e ≤ seq j := by
    filter_upwards [hev_e, hev_ge] with j h1 h2; exact ⟨h1, h2⟩
  rw [Filter.eventually_atTop] at hev_both
  rcases hev_both with ⟨J₁, hJ₁⟩
  let seqL : ℕ → ℕ := fun k => seq (J₁ + k) / e
  have hmul_eq : ∀ k : ℕ, e * seqL k = seq (J₁ + k) := fun k =>
    Nat.mul_div_cancel' (hJ₁ (J₁ + k) (Nat.le_add_right J₁ k)).1
  have hseqL_div : DivisibleSeq seqL := by
    refine ⟨?_, ?_, ?_⟩
    · intro k
      have hge := (hJ₁ (J₁ + k) (Nat.le_add_right J₁ k)).2
      exact Nat.div_pos hge (by omega)
    · rw [Filter.tendsto_atTop_atTop]
      intro b
      have hev_eb := hseq.2.1.eventually (Filter.eventually_ge_atTop (e * b))
      rw [Filter.eventually_atTop] at hev_eb
      rcases hev_eb with ⟨J₂, hJ₂⟩
      refine ⟨J₂, fun k hk => ?_⟩
      have h1 : e * b ≤ seq (J₁ + k) := hJ₂ (J₁ + k) (by omega)
      rw [← hmul_eq k] at h1
      exact Nat.le_of_mul_le_mul_left h1 (by omega)
    · intro d hd
      have hde : 0 < e * d := Nat.mul_pos (by omega) hd
      have hev_ed := hseq.2.2 (e * d) hde
      rw [Filter.eventually_atTop] at hev_ed
      rcases hev_ed with ⟨J₂, hJ₂⟩
      rw [Filter.eventually_atTop]
      refine ⟨J₂, fun k hk => ?_⟩
      have hdvd : e * d ∣ seq (J₁ + k) := hJ₂ (J₁ + k) (by omega)
      rw [← hmul_eq k] at hdvd
      exact (Nat.mul_dvd_mul_iff_left (by omega : 0 < e)).mp hdvd
  refine ⟨seqL, hseqL_div, fun ε hε => ?_⟩
  have hdegC_pos : (0 : ℝ) < (degC : ℝ) := Nat.cast_pos.mpr (by omega)
  have hev_m := hmissK (ε / (degC : ℝ)) (by positivity)
  rw [Filter.eventually_atTop] at hev_m
  rcases hev_m with ⟨J₂, hJ₂⟩
  rw [Filter.eventually_atTop]
  refine ⟨J₂, fun k hk => ?_⟩
  have hbound_K := hJ₂ (J₁ + k) (by omega)
  let nL := seqL k
  have hn_eq : e * nL = seq (J₁ + k) := hmul_eq k
  -- Pullback cardinality bound via bounded fibers of coverMap nL:
  have hcard_le_nat :
      (Finset.univ.filter (fun Q : curveL.GeomPt nL => ¬ hitsX (coverMap nL Q))).card ≤
      degC * (Finset.univ.filter (fun P : curveK.GeomPt (e * nL) => ¬ hitsX P)).card := by
    let SL := Finset.univ.filter (fun Q : curveL.GeomPt nL => ¬ hitsX (coverMap nL Q))
    let SK := Finset.univ.filter (fun P : curveK.GeomPt (e * nL) => ¬ hitsX P)
    have hmaps : ∀ Q ∈ SL, coverMap nL Q ∈ SK := by
      intro Q hQ
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hQ).2⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    calc ∑ P ∈ SK, (SL.filter (fun Q => coverMap nL Q = P)).card
        ≤ ∑ P ∈ SK, (Finset.univ.filter (fun Q : curveL.GeomPt nL => coverMap nL Q = P)).card := by
          apply Finset.sum_le_sum; intro P _
          exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
      _ ≤ ∑ _P ∈ SK, degC := Finset.sum_le_sum (fun P _ => by
          have h1 := hfiber nL P
          have h2 : (Finset.univ.filter (fun Q : curveL.GeomPt nL => coverMap nL Q = P)).card =
              (open Classical in (Finset.univ.filter (fun Q : curveL.GeomPt nL => coverMap nL Q = P)).card) := by
            congr 1
          exact h2 ▸ h1)
      _ = SK.card * degC := by simp
      _ = degC * SK.card := Nat.mul_comm _ _
  have hcard_K_eq :
      (Finset.univ.filter (fun P : curveK.GeomPt (e * nL) => ¬ hitsX P)).card =
      (Finset.univ.filter (fun P : curveK.GeomPt (seq (J₁ + k)) => ¬ hitsX P)).card := by
    have haux : ∀ (a b : ℕ) (h : a = b),
        (Finset.univ.filter (fun P : curveK.GeomPt a => ¬ hitsX P)).card =
        (Finset.univ.filter (fun P : curveK.GeomPt b => ¬ hitsX P)).card := by
      rintro a _ rfl; rfl
    exact haux (e * nL) (seq (J₁ + k)) hn_eq
  have hcard_real : ((Finset.univ.filter (fun Q : curveL.GeomPt nL =>
      ¬ hitsX (coverMap nL Q))).card : ℝ) ≤
      (degC : ℝ) * ((Finset.univ.filter (fun P : curveK.GeomPt (seq (J₁ + k)) => ¬ hitsX P)).card : ℝ) := by
    rw [← hcard_K_eq]
    exact_mod_cast hcard_le_nat
  have hpow_eq : (curveL.q : ℝ) ^ nL = (curveK.q : ℝ) ^ (seq (J₁ + k)) := by
    rw [hqL, Nat.cast_pow, ← pow_mul, hn_eq]
  have hmul : (degC : ℝ) * ((Finset.univ.filter (fun P : curveK.GeomPt (seq (J₁ + k)) => ¬ hitsX P)).card : ℝ) <
      (degC : ℝ) * ((ε / (degC : ℝ)) * (curveK.q : ℝ) ^ (seq (J₁ + k))) :=
    mul_lt_mul_of_pos_left hbound_K hdegC_pos
  have hsimpl : (degC : ℝ) * ((ε / (degC : ℝ)) * (curveK.q : ℝ) ^ (seq (J₁ + k))) =
      ε * (curveL.q : ℝ) ^ nL := by
    rw [hpow_eq, ← mul_assoc, mul_div_cancel₀ _ (ne_of_gt hdegC_pos)]
  exact lt_of_le_of_lt hcard_real (hsimpl ▸ hmul)

/-- **Proof of Theorem 4.1** (Full adelic closure for mixed abelian varieties — zero
Tate--Shafarevich finiteness), parameterized on Proposition 3.1 and profinite division
(supplied unconditionally by `profinite_div_split_fg` whenever `AK` is finitely generated). -/
theorem theorem_4_1_closure_of
    (hProp31 : ∀ {BK : Type} [AddCommGroup BK] {u : ProfiniteElem BK}
      {curveD : WeilPlaceData} {seq : ℕ → ℕ} {onY₀ : Set BK}
      {hitY₀ : ∀ n : ℕ, curveD.GeomPt n → Prop} [∀ n, DecidablePred (hitY₀ n)]
      ( _cdc : ConstantDescentContext BK u curveD seq onY₀ hitY₀), InProfiniteClosure onY₀ u)
    {AK : Type} [AddCommGroup AK] [Module.Finite ℤ AK] {onX : Set AK}
    {x : ProfiniteElem AK} {curveK : WeilPlaceData} {seq : ℕ → ℕ}
    {hitsX : ∀ {n : ℕ}, curveK.GeomPt n → Prop} [∀ n, DecidablePred (@hitsX n)]
    (ctx : ClosureContext AK onX x curveK seq hitsX) :
    InProfiniteClosure onX x := by
  classical
  -- Step 1: Split x = toProfinite aShift + mapProfinite phiB u + mapProfinite phiC v using φ ∘ ρ = [mSplit].
  obtain ⟨aShift, z, hxz⟩ := profinite_div_split_fg AK ctx.mSplit x
  let u : ProfiniteElem ctx.BK := mapProfinite ctx.rhoB z
  let v : ProfiniteElem ctx.CK := mapProfinite ctx.rhoC z
  have hsplit : x = toProfinite aShift + mapProfinite ctx.phiB u + mapProfinite ctx.phiC v := by
    refine hxz.trans ?_
    rw [add_assoc]
    congr 1
    apply Subtype.ext
    funext k
    obtain ⟨w, hw⟩ := QuotientAddGroup.mk_surjective (z.1 k)
    have h1 : (mapProfinite ctx.phiB u).1 k =
        ((ctx.phiB (ctx.rhoB w) : AK) : AK ⧸ mulSubgroup AK k) := by
      have hu : (ctx.rhoB w : ctx.BK ⧸ mulSubgroup ctx.BK k) = u.1 k :=
        (mapProfinite_apply_mk ctx.rhoB z k w hw).symm
      exact mapProfinite_apply_mk ctx.phiB u k (ctx.rhoB w) hu
    have h2 : (mapProfinite ctx.phiC v).1 k =
        ((ctx.phiC (ctx.rhoC w) : AK) : AK ⧸ mulSubgroup AK k) := by
      have hv : (ctx.rhoC w : ctx.CK ⧸ mulSubgroup ctx.CK k) = v.1 k :=
        (mapProfinite_apply_mk ctx.rhoC z k w hw).symm
      exact mapProfinite_apply_mk ctx.phiC v k (ctx.rhoC w) hv
    have h3 : ((ctx.mSplit : ℕ) • z).1 k =
        (((ctx.mSplit : ℕ) • w : AK) : AK ⧸ mulSubgroup AK k) := by
      change (ctx.mSplit : ℕ) • (z.1 k) = _
      rw [← hw]; rfl
    change ((ctx.mSplit : ℕ) • z).1 k = (mapProfinite ctx.phiB u).1 k + (mapProfinite ctx.phiC v).1 k
    rw [h1, h2, h3, ← ctx.phi_comp_rho w]
    rfl
  -- Step 2: Apply Lemma 4.3 to W = φ⁻¹(X - aShift), obtaining common splitting field L and typed products.
  let pc := ctx.prodCoverOf aShift u v hsplit
  obtain ⟨L, pieces, hpiecesW, hpiecesCov⟩ := lemma_4_3_product_cover_proof pc
  let ed := ctx.mkExtData aShift u v hsplit L
  -- Step 3: Pull back o(q^{seq j}) misses from curveK to curveL along the bounded-fiber cover.
  obtain ⟨seqL, hseqL_div, hmissL⟩ :=
    pullback_misses_little_o curveK (ctx.curveL ed) (ctx.constDegL ed) (ctx.degCoverL ed)
      (ctx.constDegL_pos ed) (ctx.degCoverL_pos ed) (ctx.curveL_q_eq ed)
      (ctx.coverMap ed) (ctx.coverMap_fiber_le ed) seq ctx.seq_div hitsX ctx.misses_little_o_K
  -- Step 4: Partition pieces into good and bad indices; apply Lemma 4.2 to all bad pieces.
  let isGood : TypedProductPiece pc L → Prop := fun P =>
    mapProfinite (ctx.piC ed P.H) v = toProfinite (ctx.targetC ed P.c P.H)
  let goodPieces : Finset (TypedProductPiece pc L) := pieces.filter isGood
  let badPieces : Finset (TypedProductPiece pc L) := pieces.filter (fun P => ¬ isGood P)
  let eBad : Fin badPieces.card ≃ { P : TypedProductPiece pc L // P ∈ badPieces } :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe badPieces)).symm
  let badFun : Fin badPieces.card → TypedProductPiece pc L := fun i => (eBad i).1
  have hbadNe : ∀ i : Fin badPieces.card,
      mapProfinite (ctx.piC ed (badFun i).H) v ≠ toProfinite (ctx.targetC ed (badFun i).c (badFun i).H) :=
    fun i => (Finset.mem_filter.mp (eBad i).2).2
  obtain ⟨ac, _proj, _hproj, hac⟩ := ctx.badAvoidance ed badPieces.card badFun hbadNe
  obtain ⟨d, η, N₀, hd, hη, havoid⟩ := lemma_4_2_avoidance_proof ac
  -- Step 5: Combine avoidance on curveL with o(q_L^{seqL k}) misses to isolate positive hits on goodPieces.
  have hev_ge : ∀ᶠ k in Filter.atTop, N₀ ≤ seqL k :=
    hseqL_div.2.1.eventually (Filter.eventually_ge_atTop N₀)
  have hev_dvd : ∀ᶠ k in Filter.atTop, d ∣ seqL k := hseqL_div.2.2 d hd
  have hev_miss := hmissL (η / 2) (half_pos hη)
  have hev_all : ∀ᶠ k in Filter.atTop,
      N₀ ≤ seqL k ∧ d ∣ seqL k ∧
      ((Finset.univ.filter (fun Q : (ctx.curveL ed).GeomPt (seqL k) =>
        ¬ hitsX (ctx.coverMap ed (seqL k) Q))).card : ℝ) <
          (η / 2) * ((ctx.curveL ed).q : ℝ) ^ (seqL k) := by
    filter_upwards [hev_ge, hev_dvd, hev_miss] with k h1 h2 h3
    exact ⟨h1, h2, h3⟩
  rw [Filter.eventually_atTop] at hev_all
  rcases hev_all with ⟨J₀, hJ₀⟩
  have hgood_hits : ∀ k ≥ J₀,
      ∃ P ∈ goodPieces,
        (η / (2 * (goodPieces.card : ℝ))) * ((ctx.curveL ed).q : ℝ) ^ (seqL k) ≤
          ((Finset.univ.filter (fun Q : (ctx.curveL ed).GeomPt (seqL k) =>
            ctx.localBHit ed P.Y Q)).card : ℝ) := by
    intro k hk
    obtain ⟨hnN₀, hdvd, hmiss⟩ := hJ₀ k hk
    have hn1 : 1 ≤ seqL k := hseqL_div.1 k
    have hplaces := havoid (seqL k) hnN₀ hdvd
    let avoidPlace : (ctx.curveL ed).Place → Prop := fun w => ∀ i : Fin badPieces.card, ac.locallyNonzero i w
    have hgeom_avoid : η * ((ctx.curveL ed).q : ℝ) ^ (seqL k) ≤
        ((Finset.univ.filter (fun Q : (ctx.curveL ed).GeomPt (seqL k) =>
          avoidPlace ((ctx.curveL ed).placeOf Q))).card : ℝ) :=
      positive_proportion_places_to_geom (ctx.curveL ed) avoidPlace (seqL k) hn1 η hplaces
    let S_avoid := Finset.univ.filter (fun Q : (ctx.curveL ed).GeomPt (seqL k) =>
      avoidPlace ((ctx.curveL ed).placeOf Q))
    let S_miss := Finset.univ.filter (fun Q : (ctx.curveL ed).GeomPt (seqL k) =>
      ¬ hitsX (ctx.coverMap ed (seqL k) Q))
    let S_both := Finset.univ.filter (fun Q : (ctx.curveL ed).GeomPt (seqL k) =>
      avoidPlace ((ctx.curveL ed).placeOf Q) ∧ hitsX (ctx.coverMap ed (seqL k) Q))
    have hsub_union : S_avoid ⊆ S_both ∪ S_miss := by
      intro Q hQ
      have ha : avoidPlace ((ctx.curveL ed).placeOf Q) := (Finset.mem_filter.mp hQ).2
      rw [Finset.mem_union]
      by_cases hw : hitsX (ctx.coverMap ed (seqL k) Q)
      · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ Q, ha, hw⟩
      · right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ Q, hw⟩
    have hcard_union : S_avoid.card ≤ S_both.card + S_miss.card :=
      le_trans (Finset.card_le_card hsub_union) (Finset.card_union_le _ _)
    have hboth_ge : (η / 2) * ((ctx.curveL ed).q : ℝ) ^ (seqL k) < (S_both.card : ℝ) := by
      have hreal : (S_avoid.card : ℝ) ≤ (S_both.card : ℝ) + (S_miss.card : ℝ) := by
        exact_mod_cast hcard_union
      have hhalf : (η / 2) * ((ctx.curveL ed).q : ℝ) ^ (seqL k) +
          (η / 2) * ((ctx.curveL ed).q : ℝ) ^ (seqL k) =
          η * ((ctx.curveL ed).q : ℝ) ^ (seqL k) := by ring
      have h1 : (η / 2) * ((ctx.curveL ed).q : ℝ) ^ (seqL k) + (S_miss.card : ℝ) <
          (S_both.card : ℝ) + (S_miss.card : ℝ) := by
        have hlt : (η / 2) * ((ctx.curveL ed).q : ℝ) ^ (seqL k) + (S_miss.card : ℝ) <
            (η / 2) * ((ctx.curveL ed).q : ℝ) ^ (seqL k) +
              (η / 2) * ((ctx.curveL ed).q : ℝ) ^ (seqL k) :=
          add_lt_add_right hmiss _
        rw [hhalf] at hlt
        exact lt_of_lt_of_le hlt (le_trans hgeom_avoid hreal)
      exact lt_of_add_lt_add_right h1
    have hboth_sub : S_both ⊆ goodPieces.biUnion (fun P =>
        Finset.univ.filter (fun Q : (ctx.curveL ed).GeomPt (seqL k) => ctx.localBHit ed P.Y Q)) := by
      intro Q hQ
      obtain ⟨havoid_Q, hhit_Q⟩ := (Finset.mem_filter.mp hQ).2
      obtain ⟨P, hP_mem, hQP⟩ := hpiecesCov (ctx.geomToLocal ed Q) (ctx.hitsX_pulls_back_to_W ed Q hhit_Q)
      obtain ⟨hBhit, hCzero⟩ := ctx.memProduct_splits ed P.Y P.c P.H Q hQP
      have hP_good : P ∈ goodPieces := by
        refine Finset.mem_filter.mpr ⟨hP_mem, ?_⟩
        by_contra hnotgood
        have hP_bad : P ∈ badPieces := Finset.mem_filter.mpr ⟨hP_mem, hnotgood⟩
        let i : Fin badPieces.card := eBad.symm ⟨P, hP_bad⟩
        have hbi : badFun i = P := congrArg Subtype.val (eBad.apply_symm_apply ⟨P, hP_bad⟩)
        have hnz : ac.locallyNonzero i ((ctx.curveL ed).placeOf Q) := havoid_Q i
        have hncz := hac i ((ctx.curveL ed).placeOf Q) hnz
        rw [hbi] at hncz
        exact hncz hCzero
      exact Finset.mem_biUnion.mpr ⟨P, hP_good, Finset.mem_filter.mpr ⟨Finset.mem_univ Q, hBhit⟩⟩
    have hsum_ge : (S_both.card : ℝ) ≤
        ∑ P ∈ goodPieces,
          ((Finset.univ.filter (fun Q : (ctx.curveL ed).GeomPt (seqL k) =>
            ctx.localBHit ed P.Y Q)).card : ℝ) := by
      have hnat : S_both.card ≤ ∑ P ∈ goodPieces,
          (Finset.univ.filter (fun Q : (ctx.curveL ed).GeomPt (seqL k) => ctx.localBHit ed P.Y Q)).card :=
        le_trans (Finset.card_le_card hboth_sub) Finset.card_biUnion_le
      exact_mod_cast hnat
    have hq_pos : (0 : ℝ) < ((ctx.curveL ed).q : ℝ) ^ (seqL k) := by
      have : (2 : ℝ) ≤ ((ctx.curveL ed).q : ℝ) := by exact_mod_cast (ctx.curveL ed).hq
      positivity
    have hgood_nonempty : goodPieces.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Finset.sum_empty] at hsum_ge
      have hpos : (0 : ℝ) < (η / 2) * ((ctx.curveL ed).q : ℝ) ^ (seqL k) :=
        mul_pos (half_pos hη) hq_pos
      exact not_lt_of_ge hsum_ge (lt_trans hpos hboth_ge)
    have hgood_pos : (0 : ℝ) < (goodPieces.card : ℝ) :=
      Nat.cast_pos.mpr hgood_nonempty.card_pos
    by_contra hnoP
    push Not at hnoP
    have hsum_lt : ∑ P ∈ goodPieces,
        ((Finset.univ.filter (fun Q : (ctx.curveL ed).GeomPt (seqL k) =>
          ctx.localBHit ed P.Y Q)).card : ℝ) <
        ∑ _P ∈ goodPieces,
          (η / (2 * (goodPieces.card : ℝ))) * ((ctx.curveL ed).q : ℝ) ^ (seqL k) :=
      Finset.sum_lt_sum_of_nonempty hgood_nonempty hnoP
    rw [Finset.sum_const, nsmul_eq_mul] at hsum_lt
    have hsimpl : (goodPieces.card : ℝ) *
        ((η / (2 * (goodPieces.card : ℝ))) * ((ctx.curveL ed).q : ℝ) ^ (seqL k)) =
        (η / 2) * ((ctx.curveL ed).q : ℝ) ^ (seqL k) := by
      have hgne : (goodPieces.card : ℝ) ≠ 0 := ne_of_gt hgood_pos
      calc (goodPieces.card : ℝ) * ((η / (2 * (goodPieces.card : ℝ))) * ((ctx.curveL ed).q : ℝ) ^ (seqL k))
          = ((goodPieces.card : ℝ) * (η / (2 * (goodPieces.card : ℝ)))) * ((ctx.curveL ed).q : ℝ) ^ (seqL k) :=
            (mul_assoc _ _ _).symm
        _ = (η / 2) * ((ctx.curveL ed).q : ℝ) ^ (seqL k) := by
          congr 1
          field_simp [hgne]
    rw [hsimpl] at hsum_lt
    exact not_lt_of_ge hsum_ge (lt_trans hsum_lt hboth_ge)
  -- Step 6: Infinite pigeonhole picks one fixed good piece P₀ along a divisible subsequence.
  have hgood_pos : (0 : ℝ) < (goodPieces.card : ℝ) := by
    obtain ⟨P, hP, _⟩ := hgood_hits J₀ le_rfl
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨P, hP⟩)
  choose pickP hpickP_mem hpickP_bound using
    fun k : ℕ => hgood_hits (J₀ + k) (Nat.le_add_right J₀ k)
  obtain ⟨P₀, sub0, hP₀_good, hsub0_strict, _, hsub0_eq⟩ :=
    infinite_pigeonhole_finset goodPieces pickP 0 (fun k _ => hpickP_mem k)
  let sub : ℕ → ℕ := fun k => J₀ + sub0 k
  have hsub_strict : StrictMono sub := fun a b hab => Nat.add_lt_add_left (hsub0_strict hab) J₀
  have hP₀_in_pieces : P₀ ∈ pieces := (Finset.mem_filter.mp hP₀_good).1
  have hP₀_isGood : mapProfinite (ctx.piC ed P₀.H) v = toProfinite (ctx.targetC ed P₀.c P₀.H) :=
    (Finset.mem_filter.mp hP₀_good).2
  have hP₀_subW : pc.productSubW P₀.Y P₀.c P₀.H := hpiecesW P₀ hP₀_in_pieces
  let η₁ : ℝ := η / (2 * (goodPieces.card : ℝ))
  have hη₁_pos : 0 < η₁ := div_pos hη (mul_pos two_pos hgood_pos)
  have hsub_div : DivisibleSeq (fun k => seqL (sub k)) :=
    divisibleSeq_comp_strictMono hseqL_div hsub_strict
  have hsub_hits : ∀ k, η₁ * ((ctx.curveL ed).q : ℝ) ^ (seqL (sub k)) ≤
      ((Finset.univ.filter (fun Q : (ctx.curveL ed).GeomPt (seqL (sub k)) =>
        ctx.localBHit ed P₀.Y Q)).card : ℝ) := fun k => by
    have h1 := hpickP_bound (sub0 k)
    have h2 : pickP (sub0 k) = P₀ := hsub0_eq k
    exact h2 ▸ h1
  -- Step 7: Apply Proposition 3.1 to u on Y_{P₀} and profinite_coset_lifting_fg to v on C_L / H_{P₀}.
  let cdc := ctx.constantDescentOfPosProp ed P₀.Y (fun k => seqL (sub k)) η₁ hη₁_pos hsub_div hsub_hits
  have hu_approx : InProfiniteClosure (ctx.onY ed P₀.Y) u := hProp31 cdc
  have hv_approx : InProfiniteClosure {cK : ctx.CK | ctx.piC ed P₀.H cK = ctx.targetC ed P₀.c P₀.H} v :=
    profinite_coset_lifting_fg ctx.CK (ctx.QuotC ed P₀.H) (ctx.piC ed P₀.H) v
      (ctx.targetC ed P₀.c P₀.H) hP₀_isGood
  -- Step 8: Pair (b, cK) and apply aShift + phiB b + phiC cK.
  intro m
  obtain ⟨b, hbY, hbu⟩ := hu_approx m
  obtain ⟨cK, hcT, hcv⟩ := hv_approx m
  refine ⟨aShift + ctx.phiB b + ctx.phiC cK, ?_, ?_⟩
  · exact ctx.pair_in_X ed P₀.Y P₀.c P₀.H hP₀_subW b cK hbY hcT
  · have hx_m : x.1 m = (toProfinite aShift + mapProfinite ctx.phiB u + mapProfinite ctx.phiC v).1 m :=
      congrArg (fun p : ProfiniteElem AK => p.1 m) hsplit
    change x.1 m = ((aShift + ctx.phiB b + ctx.phiC cK : AK) : AK ⧸ mulSubgroup AK m)
    rw [hx_m]
    have h1 : (mapProfinite ctx.phiB u).1 m = ((ctx.phiB b : AK) : AK ⧸ mulSubgroup AK m) :=
      mapProfinite_apply_mk ctx.phiB u m b hbu.symm
    have h2 : (mapProfinite ctx.phiC v).1 m = ((ctx.phiC cK : AK) : AK ⧸ mulSubgroup AK m) :=
      mapProfinite_apply_mk ctx.phiC v m cK hcv.symm
    change (toProfinite aShift).1 m + (mapProfinite ctx.phiB u).1 m +
        (mapProfinite ctx.phiC v).1 m = _
    rw [h1, h2]
    rfl

end PoonenVoloch.Proofs
