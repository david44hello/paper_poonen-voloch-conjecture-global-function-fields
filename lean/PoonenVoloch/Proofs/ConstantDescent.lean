-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PoonenVoloch.Defs.ConstantDescent
import PoonenVoloch.Proofs.Interpolation
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Nth
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Order.Basic

/-!
# Section 3: Proof of Proposition 3.1 (Descent of the Isotrivial Coordinate)

Proves `proposition_3_1_constant_descent` from `ConstantDescentContext`:
1. Select a minimal eligible closed locus `Y` via Noetherianity (`wf_lt.min`) and PROVE
   that every strictly smaller locus `Y' < Y` receives `o(q^{seq (sub₀ k)})` hits.
2. Invoke `lemma_2_1_interpolation` on the resulting orbit-quotient `InterpolationContext`.
3. For each `σ ∈ Gal(L/K)`, prove `(R : ℕ) • g_k(Q) = 0` on `D(k_{n_k})` via the bijective
   semilinear action `galActD`, apply pigeonhole over the finite torsion subgroup `E[R]` and
   the Weil lower bound on `|D(k_{n_k})|` to obtain a fiber larger than `deg g_k`, invoke
   `bezout_fiber_const`, and pin the constant to `0` at `galActD σ basePointD`.
4. Shift past `sup_{σ ∈ Gal} K_σ` so `f'_k` descends to `y_k ∈ E'_K(K)`, deduce arbitrary
   placewise precision `M ≤ q^{n_k - e_k}` via `descendedPoint_local_precision` (`1 ≤ n`,
   `e ≤ n`) and `closeAtPlace_anti`, and pass to profinite convergence via
   `adelic_to_profinite_conv`.
5. Lift `y_k` along the finite-index homomorphism `π : B(K) →+ E'_K(K)` modulo every `m ∈ ℕ+`.
-/

public section

namespace PoonenVoloch.Proofs

private lemma iterate_frobE_comm_gal {BK : Type} [AddCommGroup BK] {u : ProfiniteElem BK}
    {curveD : WeilPlaceData} {seq : ℕ → ℕ} {onY₀ : Set BK}
    {hitY₀ : ∀ n : ℕ, curveD.GeomPt n → Prop} [∀ n, DecidablePred (hitY₀ n)]
    (ctx : ConstantDescentContext BK u curveD seq onY₀ hitY₀) {Y sub η' hsub hη' hpos hlittleo}
    (od : ctx.MinimalOrbitData Y sub η' hsub hη' hpos hlittleo) (σ : ctx.Gal od) (e : ℕ)
    (x : (ctx.interpCtx od).EBar) :
    ctx.galActE od σ (((ctx.interpCtx od).frobE^[e]) x) =
      ((ctx.interpCtx od).frobE^[e]) (ctx.galActE od σ x) := by
  induction e generalizing x with
  | zero => rfl
  | succ e ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ctx.galActE_frob, ih]

private lemma iterate_frobE_galDelta {BK : Type} [AddCommGroup BK] {u : ProfiniteElem BK}
    {curveD : WeilPlaceData} {seq : ℕ → ℕ} {onY₀ : Set BK}
    {hitY₀ : ∀ n : ℕ, curveD.GeomPt n → Prop} [∀ n, DecidablePred (hitY₀ n)]
    (ctx : ConstantDescentContext BK u curveD seq onY₀ hitY₀) {Y sub η' hsub hη' hpos hlittleo}
    (od : ctx.MinimalOrbitData Y sub η' hsub hη' hpos hlittleo) (σ : ctx.Gal od) (e : ℕ) :
    ((ctx.interpCtx od).frobE^[e]) (ctx.galDelta od σ) = ctx.galDelta od σ := by
  induction e with
  | zero => rfl
  | succ e ih =>
    rw [Function.iterate_succ_apply', ih, ctx.galDelta_frob]

private lemma iterate_frobE_add_cd (ic : InterpolationContext) (e : ℕ) (x y : ic.EBar) :
    (ic.frobE^[e]) (x + y) = (ic.frobE^[e]) x + (ic.frobE^[e]) y := by
  induction e generalizing x y with
  | zero => rfl
  | succ e ih =>
    simp only [Function.iterate_succ_apply', ih, map_add]

private lemma finite_index_profinite_lift {B E' : Type*} [AddCommGroup B] [AddCommGroup E']
    (π : B →+ E') (hfin : Finite (E' ⧸ π.range))
    (u : ProfiniteElem B) (y : ℕ → E')
    (hconv : ∀ m : ℕ+, ∀ᶠ n in Filter.atTop, congrMod (mapProfinite π u) (y n) m) :
    ∀ m : ℕ+, ∀ᶠ n in Filter.atTop, ∃ b : B, π b = y n ∧ congrMod u b m := by
  classical
  have : Fintype (E' ⧸ π.range) := Fintype.ofFinite (E' ⧸ π.range)
  have hI_pos : 0 < Fintype.card (E' ⧸ π.range) := Fintype.card_pos
  let I : ℕ+ := ⟨Fintype.card (E' ⧸ π.range), hI_pos⟩
  intro m
  let M : ℕ+ := I * m
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (u.1 M)
  have hm_dvd_M : (m : ℕ) ∣ (M : ℕ) := dvd_mul_left (m : ℕ) (I : ℕ)
  have ha_m : congrMod u a m := (u.2 m M hm_dvd_M a ha).symm
  have hπa_M : congrMod (mapProfinite π u) (π a) M := by
    change QuotientAddGroup.lift (mulSubgroup B M)
      ((QuotientAddGroup.mk' (mulSubgroup E' M)).comp π) _ (u.1 M) =
      ((π a : E') : E' ⧸ mulSubgroup E' M)
    rw [← ha]
    rfl
  filter_upwards [hconv M] with n hn
  have heq_quot : ((π a : E') : E' ⧸ mulSubgroup E' M) = ((y n : E') : E' ⧸ mulSubgroup E' M) :=
    hπa_M.symm.trans hn
  have hdiff_mem : -(π a) + y n ∈ mulSubgroup E' M := QuotientAddGroup.eq.mp heq_quot
  rcases hdiff_mem with ⟨w, hw⟩
  have hw_eq : ((I : ℕ) * (m : ℕ)) • w = y n - π a := by
    change (M : ℕ) • w = -(π a) + y n at hw
    rw [sub_eq_neg_add]
    exact hw
  have hIw_mem : (I : ℕ) • w ∈ π.range := by
    have hq0 : ((I : ℕ) • w : E' ⧸ π.range) = 0 := by
      change (Fintype.card (E' ⧸ π.range)) • (w : E' ⧸ π.range) = 0
      obtain ⟨k₀, hk₀⟩ := addOrderOf_dvd_card (x := (w : E' ⧸ π.range))
      rw [hk₀, mul_nsmul, addOrderOf_nsmul_eq_zero, smul_zero]
    exact (QuotientAddGroup.eq_zero_iff _).mp hq0
  rcases hIw_mem with ⟨b₀, hb₀⟩
  refine ⟨a + (m : ℕ) • b₀, ?_, ?_⟩
  · rw [map_add, map_nsmul, hb₀, ← mul_nsmul', mul_comm, hw_eq]
    abel
  · unfold congrMod at ha_m ⊢
    rw [ha_m]
    apply QuotientAddGroup.eq.mpr
    have hmem : (m : ℕ) • b₀ ∈ mulSubgroup B m := ⟨b₀, rfl⟩
    have hsimp : -a + (a + (m : ℕ) • b₀) = (m : ℕ) • b₀ := by abel
    rw [hsimp]
    exact hmem

theorem proposition_3_1_constant_descent {BK : Type} [AddCommGroup BK] {u : ProfiniteElem BK}
    {curveD : WeilPlaceData} {seq : ℕ → ℕ} {onY₀ : Set BK}
    {hitY₀ : ∀ n : ℕ, curveD.GeomPt n → Prop} [∀ n, DecidablePred (hitY₀ n)]
    (ctx : ConstantDescentContext BK u curveD seq onY₀ hitY₀) :
    InProfiniteClosure onY₀ u := by
  classical
  -- Step 1: Select a minimal eligible closed locus `Y` via well-foundedness (`wf_lt`),
  -- and prove `o(q^{seq (sub₀ k)})` hits on every strictly smaller locus `Y' < Y`.
  let S_el : Set ctx.ClosedLocus := {Y | ctx.IsEligible Y}
  have hY₀_el : ctx.IsEligible ctx.Y₀ := by
    refine ⟨id, ctx.eta, strictMono_id, ctx.eta_pos, fun j => ?_⟩
    dsimp only [id_eq]
    have hfilt : Finset.univ.filter (fun P : curveD.GeomPt (seq j) => ctx.hitLocus ctx.Y₀ (seq j) P) =
        Finset.univ.filter (fun P : curveD.GeomPt (seq j) => hitY₀ (seq j) P) := by
      ext P
      simp [ctx.hitLocus_Y₀]
    rw [hfilt]
    exact ctx.hits_Y₀ j
  have hS_ne : S_el.Nonempty := ⟨ctx.Y₀, hY₀_el⟩
  let Y : ctx.ClosedLocus := ctx.wf_lt.min S_el hS_ne
  have hY : ctx.IsEligible Y := ctx.wf_lt.min_mem S_el hS_ne
  have hmin : ∀ Y' : ctx.ClosedLocus, Y' < Y → ¬ ctx.IsEligible Y' :=
    fun Y' hlt hel => ctx.wf_lt.not_lt_min S_el hel hlt
  have hY_sub_onY₀ : ctx.onLocus Y ⊆ onY₀ := by
    intro b hb
    have hb₀ : b ∈ ctx.onLocus ctx.Y₀ := by
      rcases ctx.locus_le_Y₀ Y with heq | hlt
      · exact (congrArg ctx.onLocus heq ▸ hb)
      · exact ctx.onLocus_mono hlt hb
    exact (Set.ext_iff.mp ctx.onLocus_Y₀ b).mp hb₀
  obtain ⟨sub₀, η', hsub₀, hη', hpos⟩ := hY
  have hlittleo : ∀ Y' : ctx.ClosedLocus, Y' < Y → ∀ δ : ℝ, 0 < δ → ∀ᶠ k in Filter.atTop,
      ((Finset.univ.filter (fun P : curveD.GeomPt (seq (sub₀ k)) =>
        ctx.hitLocus Y' (seq (sub₀ k)) P)).card : ℝ) <
        δ * (curveD.q : ℝ) ^ (seq (sub₀ k)) := by
    intro Y' hlt δ hδ
    by_contra hnot
    rw [Filter.eventually_atTop] at hnot
    push Not at hnot
    let S_bad : Set ℕ := {k : ℕ |
      δ * (curveD.q : ℝ) ^ (seq (sub₀ k)) ≤
        ((Finset.univ.filter (fun P : curveD.GeomPt (seq (sub₀ k)) =>
          ctx.hitLocus Y' (seq (sub₀ k)) P)).card : ℝ)}
    have hS_bad_inf : S_bad.Infinite := by
      apply Set.infinite_of_forall_exists_gt
      intro N
      obtain ⟨k, hk_ge, hk_mem⟩ := hnot (N + 1)
      exact ⟨k, hk_mem, by omega⟩
    let τ : ℕ → ℕ := Nat.nth (· ∈ S_bad)
    have hτ_mono : StrictMono τ := Nat.nth_strictMono hS_bad_inf
    have hY'_el : ctx.IsEligible Y' :=
      ⟨sub₀ ∘ τ, δ, hsub₀.comp hτ_mono, hδ, fun k => Nat.nth_mem_of_infinite hS_bad_inf k⟩
    exact hmin Y' hlt hY'_el
  -- Step 2: Construct the orbit-quotient data and invoke Lemma 2.1.
  let od := ctx.mkOrbitData Y sub₀ η' hsub₀ hη' hpos hlittleo
  let ic := ctx.interpCtx od
  obtain ⟨hpsiZ, sub, f, e, R, hsub, hfZ, hdeg, he, hfin_err, hev_eq⟩ :=
    lemma_2_1_interpolation ic
  have hpsi_equiv := ctx.psi_equivariant od hpsiZ
  have hq_pos : (0 : ℝ) < (ic.q : ℝ) := by
    have : 0 < ic.q := lt_of_lt_of_le (by norm_num) ic.hq
    exact_mod_cast this
  have hseq_sub_top : Filter.Tendsto (fun k => ic.seq (sub k)) Filter.atTop Filter.atTop :=
    ic.seq_div.2.1.comp hsub.tendsto_atTop
  -- Step 3: Prove eventual Galois invariance of `f k` for every `σ ∈ Gal(L/K)` via
  -- pigeonhole over `E[R]` and `bezout_fiber_const`.
  let TR : Type := {x : ic.EBar // (R : ℕ) • x = 0}
  have hTR_pos : 0 < Fintype.card TR := by
    have : Nonempty TR := ⟨⟨0, smul_zero _⟩⟩
    exact Fintype.card_pos
  have hTR_real_pos : (0 : ℝ) < (Fintype.card TR : ℝ) := by exact_mod_cast hTR_pos
  have hgal_ev : ∀ σ : ctx.Gal od, ∃ Kσ : ℕ, ∀ k ≥ Kσ, ∀ P : ic.DBar,
      ctx.galActE od σ (ic.evalMorph (f k) P) + ctx.galDelta od σ =
        ic.evalMorph (f k) (ctx.galActD od σ P) := by
    intro σ
    let εσ : ℝ := (ctx.cD od / (Fintype.card TR : ℝ)) / ctx.galDiffConst od σ
    have hεσ_pos : 0 < εσ := div_pos (div_pos (ctx.cD_pos od) hTR_real_pos) (ctx.galDiffConst_pos od σ)
    have hdeg_ev : ∀ᶠ k in Filter.atTop,
        ic.degMorph (f k) / (ic.q : ℝ) ^ (ic.seq (sub k)) < εσ :=
      hdeg.eventually (Iio_mem_nhds hεσ_pos)
    have hnD_ev : ∀ᶠ k in Filter.atTop, ctx.nD od ≤ ic.seq (sub k) :=
      hseq_sub_top.eventually (Filter.eventually_ge_atTop (ctx.nD od))
    let P₀ := ic.basePointD
    have hev_all : ∀ᶠ k in Filter.atTop,
        ic.degMorph (f k) / (ic.q : ℝ) ^ (ic.seq (sub k)) < εσ ∧
        ctx.nD od ≤ ic.seq (sub k) ∧
        ic.evalMorph (f k) P₀ = (ic.frobE^[e k]) (ic.psi P₀) ∧
        ic.evalMorph (f k) (ctx.galActD od σ P₀) =
          (ic.frobE^[e k]) (ic.psi (ctx.galActD od σ P₀)) :=
      hdeg_ev.and (hnD_ev.and ((hev_eq P₀).and (hev_eq (ctx.galActD od σ P₀))))
    obtain ⟨Kσ, hKσ⟩ := Filter.eventually_atTop.mp hev_all
    refine ⟨Kσ, fun k hk => ?_⟩
    obtain ⟨hdeg_k, hnD_k, hP₀_k, hσP₀_k⟩ := hKσ k hk
    set n := ic.seq (sub k)
    let g : ic.Morphism := ctx.galDiffMorph od σ (f k)
    have hR_on_Dk : ∀ Q ∈ ic.D_k n, (R : ℕ) • ic.evalMorph g Q = 0 := by
      intro Q hQ
      let P : ic.DBar := (ctx.galActD od σ).symm Q
      have hσP_eq : ctx.galActD od σ P = Q := (ctx.galActD od σ).apply_symm_apply Q
      have hP : P ∈ ic.D_k n := (ctx.galActD_mem_Dk od σ n P).mpr (hσP_eq.symm ▸ hQ)
      rw [← hσP_eq, ctx.eval_galDiffMorph od σ (f k) P]
      have h1 := hfin_err k P hP
      have h2 := hfin_err k (ctx.galActD od σ P) (hσP_eq.symm ▸ hQ)
      have hpsi_σ : (ic.frobE^[e k]) (ic.psi (ctx.galActD od σ P)) =
          ctx.galActE od σ ((ic.frobE^[e k]) (ic.psi P)) + ctx.galDelta od σ := by
        rw [← hpsi_equiv σ P, iterate_frobE_add_cd,
          iterate_frobE_comm_gal ctx od σ (e k), iterate_frobE_galDelta ctx od σ (e k)]
      have hdecomp : ctx.galActE od σ (ic.evalMorph (f k) P) + ctx.galDelta od σ -
          ic.evalMorph (f k) (ctx.galActD od σ P) =
          ctx.galActE od σ (ic.evalMorph (f k) P - (ic.frobE^[e k]) (ic.psi P)) -
            (ic.evalMorph (f k) (ctx.galActD od σ P) -
              (ic.frobE^[e k]) (ic.psi (ctx.galActD od σ P))) := by
        rw [map_sub, hpsi_σ]
        abel
      rw [hdecomp, smul_sub, ← map_nsmul, h1, map_zero, h2, sub_self]
    -- Pigeonhole over the finite torsion subgroup `TR = E[R]` on `D_k n`.
    let val : ic.DBar → TR := fun Q =>
      if h : (R : ℕ) • ic.evalMorph g Q = 0 then ⟨ic.evalMorph g Q, h⟩ else ⟨0, smul_zero _⟩
    have hfib_eq : ∀ c : TR,
        (ic.D_k n).filter (fun Q => val Q = c) =
          (ic.D_k n).filter (fun Q => ic.evalMorph g Q = c.1) := by
      intro c
      ext Q
      simp only [Finset.mem_filter, and_congr_right_iff]
      intro hQ
      have hR := hR_on_Dk Q hQ
      simp only [val, hR, ↓reduceDIte]
      exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
    have hTR_univ_ne : (Finset.univ : Finset TR).Nonempty := ⟨⟨0, smul_zero _⟩, Finset.mem_univ _⟩
    obtain ⟨c_max, _, hc_max⟩ := Finset.exists_max_image (Finset.univ : Finset TR)
      (fun c => ((ic.D_k n).filter (fun Q => ic.evalMorph g Q = c.1)).card) hTR_univ_ne
    have hcard_le : (ic.D_k n).card ≤
        Fintype.card TR * ((ic.D_k n).filter (fun Q => ic.evalMorph g Q = c_max.1)).card := by
      have hsum : (ic.D_k n).card =
          ∑ c ∈ (Finset.univ : Finset TR), ((ic.D_k n).filter (fun Q => val Q = c)).card :=
        Finset.card_eq_sum_card_fiberwise (f := val) (fun _ _ => Finset.mem_univ _)
      rw [hsum]
      calc
        ∑ c ∈ (Finset.univ : Finset TR), ((ic.D_k n).filter (fun Q => val Q = c)).card
            = ∑ c ∈ (Finset.univ : Finset TR), ((ic.D_k n).filter (fun Q => ic.evalMorph g Q = c.1)).card :=
              Finset.sum_congr rfl (fun c _ => by rw [hfib_eq c])
        _ ≤ ∑ _c ∈ (Finset.univ : Finset TR),
              ((ic.D_k n).filter (fun Q => ic.evalMorph g Q = c_max.1)).card :=
              Finset.sum_le_sum (fun c hc => hc_max c hc)
        _ = Fintype.card TR * ((ic.D_k n).filter (fun Q => ic.evalMorph g Q = c_max.1)).card := by
              simp [smul_eq_mul]
    have hqpow_pos : (0 : ℝ) < (ic.q : ℝ) ^ n := pow_pos hq_pos n
    have hdeg_g_lt : ic.degMorph g <
        (((ic.D_k n).filter (fun Q => ic.evalMorph g Q = c_max.1)).card : ℝ) := by
      have hfib_lb : (ctx.cD od / (Fintype.card TR : ℝ)) * (ic.q : ℝ) ^ n ≤
          (((ic.D_k n).filter (fun Q => ic.evalMorph g Q = c_max.1)).card : ℝ) := by
        have hDk := ctx.Dk_card_lower od n hnD_k
        have hcardR : ((ic.D_k n).card : ℝ) ≤
            (Fintype.card TR : ℝ) * (((ic.D_k n).filter (fun Q => ic.evalMorph g Q = c_max.1)).card : ℝ) := by
          exact_mod_cast hcard_le
        have h1 : ctx.cD od * (ic.q : ℝ) ^ n ≤
            (Fintype.card TR : ℝ) * (((ic.D_k n).filter (fun Q => ic.evalMorph g Q = c_max.1)).card : ℝ) :=
          hDk.trans hcardR
        rw [div_mul_eq_mul_div, div_le_iff₀ hTR_real_pos]
        linarith
      have hdeg_f_lt : ic.degMorph (f k) < εσ * (ic.q : ℝ) ^ n :=
        (div_lt_iff₀ hqpow_pos).mp hdeg_k
      have hdeg_g_ub : ic.degMorph g < (ctx.cD od / (Fintype.card TR : ℝ)) * (ic.q : ℝ) ^ n := by
        have h1 := ctx.deg_galDiffMorph od σ (f k)
        have h2 : ctx.galDiffConst od σ * ic.degMorph (f k) <
            ctx.galDiffConst od σ * (εσ * (ic.q : ℝ) ^ n) :=
          mul_lt_mul_of_pos_left hdeg_f_lt (ctx.galDiffConst_pos od σ)
        have h3 : ctx.galDiffConst od σ * (εσ * (ic.q : ℝ) ^ n) =
            (ctx.cD od / (Fintype.card TR : ℝ)) * (ic.q : ℝ) ^ n := by
          simp only [εσ]
          have hne : ctx.galDiffConst od σ ≠ 0 := ne_of_gt (ctx.galDiffConst_pos od σ)
          field_simp [hne]
        linarith
      exact lt_of_lt_of_le hdeg_g_ub hfib_lb
    have hg_const : ∀ Q : ic.DBar, ic.evalMorph g Q = c_max.1 :=
      ctx.bezout_fiber_const od n g c_max.1 hdeg_g_lt
    have hc0 : c_max.1 = 0 := by
      have hgP₀ := hg_const (ctx.galActD od σ P₀)
      rw [ctx.eval_galDiffMorph od σ (f k) P₀, hP₀_k, hσP₀_k, ← hpsi_equiv σ P₀,
        iterate_frobE_add_cd, iterate_frobE_comm_gal ctx od σ (e k),
        iterate_frobE_galDelta ctx od σ (e k), sub_self] at hgP₀
      exact hgP₀.symm
    intro P
    have hPeq := hg_const (ctx.galActD od σ P)
    rw [ctx.eval_galDiffMorph od σ (f k) P, hc0] at hPeq
    exact sub_eq_zero.mp hPeq
  choose Kσ hKσ using hgal_ev
  let K₀ : ℕ := Finset.univ.sup Kσ
  -- Step 4: Shift sequences past `K₀`, deduce arbitrary placewise precision via
  -- `descendedPoint_local_precision` (`1 ≤ n`, `e ≤ n`) and `closeAtPlace_anti`.
  let sub' : ℕ → ℕ := fun k => sub (k + K₀)
  let f' : ℕ → ic.Morphism := fun k => f (k + K₀)
  let e' : ℕ → ℕ := fun k => e (k + K₀)
  have hfZ' : ∀ k P, ic.evalMorph (f' k) P ∈ ic.Z := fun k P => hfZ (k + K₀) P
  have hgal' : ∀ k σ P,
      ctx.galActE od σ (ic.evalMorph (f' k) P) + ctx.galDelta od σ =
        ic.evalMorph (f' k) (ctx.galActD od σ P) := by
    intro k σ P
    have hle : Kσ σ ≤ k + K₀ := le_trans (Finset.le_sup (Finset.mem_univ σ)) (Nat.le_add_left K₀ k)
    exact hKσ σ (k + K₀) hle P
  have hsub'_mono : StrictMono sub' :=
    hsub.comp (fun a b hab => Nat.add_lt_add_right hab K₀)
  have hseq_sub'_top : Filter.Tendsto (fun k => ic.seq (sub' k)) Filter.atTop Filter.atTop :=
    ic.seq_div.2.1.comp hsub'_mono.tendsto_atTop
  have hdiff_top : Filter.Tendsto (fun k => ic.seq (sub' k) - e' k) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro M
    obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp hseq_sub'_top (2 * M)
    refine ⟨N, fun k hk => ?_⟩
    have h2M : 2 * M ≤ ic.seq (sub' k) := hN k hk
    have hek : e' k ≤ ic.seq (sub' k) / 2 := he (k + K₀)
    omega
  have hev_eq' : ∀ P : ic.DBar, ∀ᶠ k in Filter.atTop,
      ic.evalMorph (f' k) P = (ic.frobE^[e' k]) (ic.psi P) := by
    intro P
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hev_eq P)
    refine Filter.eventually_atTop.mpr ⟨N, fun k hk => hN (k + K₀) (le_trans hk (Nat.le_add_right k K₀))⟩
  let y : ℕ → ctx.EK' od := fun k =>
    ctx.descendedPoint od (f' k) (ic.seq (sub' k)) (e' k) (hfZ' k) (hgal' k)
  have hplace_conv : ∀ (w : ctx.PlaceL od) (M : ℕ), ∀ᶠ k in Filter.atTop,
      ctx.closeAtPlace od w M (y k) := by
    intro w M
    let Pw := ctx.pointAbovePlace od w
    obtain ⟨d, hd_ge1, hd_mem⟩ := ic.D_k_cover Pw
    have hd_pos : 0 < d := lt_of_lt_of_le Nat.zero_lt_one hd_ge1
    have hPw_ev : ∀ᶠ k in Filter.atTop, Pw ∈ ic.D_k (ic.seq (sub' k)) := by
      filter_upwards [hsub'_mono.tendsto_atTop.eventually (ic.seq_div.2.2 d hd_pos)] with k hk
      exact hd_mem (ic.seq (sub' k)) (ic.seq_div.1 (sub' k)) hk
    have hprec_ev : ∀ᶠ k in Filter.atTop, M ≤ ic.q ^ (ic.seq (sub' k) - e' k) := by
      filter_upwards [hdiff_top.eventually (Filter.eventually_ge_atTop M)] with k hk
      have h1 : M ≤ 2 ^ M := le_of_lt (Nat.lt_two_pow_self (n := M))
      have h2 : 2 ^ M ≤ ic.q ^ M := Nat.pow_le_pow_left ic.hq M
      have h3 : ic.q ^ M ≤ ic.q ^ (ic.seq (sub' k) - e' k) :=
        Nat.pow_le_pow_right (lt_of_lt_of_le (by norm_num) ic.hq) hk
      exact h1.trans (h2.trans h3)
    filter_upwards [hPw_ev, hev_eq' Pw, hprec_ev] with k hPw hag hMle
    have hn_ge1 : 1 ≤ ic.seq (sub' k) := ic.seq_div.1 (sub' k)
    have he_le_n : e' k ≤ ic.seq (sub' k) := (he (k + K₀)).trans (Nat.div_le_self _ 2)
    have hclose := ctx.descendedPoint_local_precision od (f' k) (ic.seq (sub' k)) (e' k)
      (hfZ' k) (hgal' k) w hn_ge1 he_le_n hPw hag
    exact ctx.closeAtPlace_anti od w (y k) hMle hclose
  have hconv : ∀ m : ℕ+, ∀ᶠ k in Filter.atTop,
      congrMod (mapProfinite (ctx.piHom od) u) (y k) m :=
    ctx.adelic_to_profinite_conv od y hplace_conv
  -- Step 5: Lift via finite-index image `π(B(K)) ≤ E'_K(K)`.
  have hlift := finite_index_profinite_lift (ctx.piHom od) (ctx.piHom_finiteIndex od) u y hconv
  intro m
  obtain ⟨k, b, hπb, hcongr⟩ := (hlift m).exists
  have hbY : b ∈ ctx.onLocus Y :=
    ctx.descendedPoint_lift_in_Y od (f' k) (ic.seq (sub' k)) (e' k) (hfZ' k) (hgal' k) b hπb
  exact ⟨b, hY_sub_onY₀ hbY, hcongr⟩

end PoonenVoloch.Proofs
