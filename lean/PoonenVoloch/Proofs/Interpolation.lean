-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PoonenVoloch.Defs.Interpolation
import PoonenVoloch.Proofs.InterpolationCore
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Nth
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.Basic

/-!
# Section 2: Proof of Lemma 2.1 (Interpolation on a Constant Subvariety)

Proves `lemma_2_1_interpolation` from the primitive inputs in `InterpolationContext`:
1. Derive `ψ = u ∘ i + b` with `u : J(k̄) →+ E(k̄)` and `b ∈ E(k)` from the pointwise
   approximants `approx` and generation of `J(k̄)` by Abel differences (`abel_diff_generate`).
2. Genus 0 case: `linPart` vanishes identically, so `ψ = b ∈ Z(k)` and `constMorph b` works.
3. Positive genus case:
   - Wire `lemma_2_1_torus_pigeonhole` + `good_exponents` + `hits_proper_little_o` + Bézout
     inequality `h_eq * degBeta < |A|` to construct small-degree maps `f : D → Z` for every `ε > 0`.
   - Diagonalize along `ε_k = 1 / (k + 1)` to obtain `deg f_k / q^{n_k} → 0` and `e_k ≤ n_k / 2`.
   - Bound `|im w_k|` uniformly by `4^g / c_RR` via the Riemann--Roch fiber lower bound and
     the Weil upper bound on `|J(k_n)|`; annihilate by `R = (max 1 ⌈4^g / c_RR⌉)!`.
   - Pass to a subsequence with constant translation part `d ∈ E(k)` via infinite pigeonhole.
   - Use divisibility-based `J_k_cover` along the divisible sequence and surjectivity of `[R]`
     on `J(k̄)` to get eventual equality `w_k(i(P)) = 0` at every fixed `P`.
   - Deduce `ψ(P) + c ∈ Z` for all `P`, eliminate `c ≠ 0` via `translate_proper_or_stab`,
     `hits_proper_little_o`, and `Z_trivial_stab`.
-/

public section

namespace PoonenVoloch.Proofs

private lemma iterate_frobE_add (ctx : InterpolationContext) (e : ℕ) (x y : ctx.EBar) :
    (ctx.frobE^[e]) (x + y) = (ctx.frobE^[e]) x + (ctx.frobE^[e]) y := by
  induction e generalizing x y with
  | zero => rfl
  | succ e ih =>
    simp only [Function.iterate_succ_apply', ih, map_add]

private lemma iterate_frobE_nsmul (ctx : InterpolationContext) (e : ℕ) (m : ℕ) (x : ctx.EBar) :
    (ctx.frobE^[e]) (m • x) = m • (ctx.frobE^[e]) x := by
  induction e generalizing x with
  | zero => rfl
  | succ e ih =>
    simp only [Function.iterate_succ_apply', ih, map_nsmul]

private lemma iterate_frobE_fixed (ctx : InterpolationContext) (e : ℕ) {x : ctx.EBar}
    (hx : ctx.frobE x = x) : (ctx.frobE^[e]) x = x := by
  induction e with
  | zero => rfl
  | succ e ih =>
    rw [Function.iterate_succ_apply', ih, hx]

private lemma iterate_frobE_maps_Ek (ctx : InterpolationContext) (n e : ℕ) {x : ctx.EBar}
    (hx : x ∈ ctx.E_k n) : (ctx.frobE^[e]) x ∈ ctx.E_k n := by
  induction e with
  | zero => exact hx
  | succ e ih =>
    rw [Function.iterate_succ_apply']
    exact ctx.frobE_maps_Ek n _ ih

private lemma iterate_Z_frob_iff (ctx : InterpolationContext) (e : ℕ) (z : ctx.EBar) :
    (ctx.frobE^[e]) z ∈ ctx.Z ↔ z ∈ ctx.Z := by
  induction e with
  | zero => rfl
  | succ e ih =>
    rw [Function.iterate_succ_apply', ctx.Z_frob_iff, ih]

private lemma tendsto_zero_of_bound {u : ℕ → ℝ} (h0 : ∀ k, 0 ≤ u k)
    (h1 : ∀ k, u k ≤ 1 / ((k : ℝ) + 1)) :
    Filter.Tendsto u Filter.atTop (nhds 0) := by
  refine Metric.tendsto_atTop.mpr ?_
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun k hk => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (h0 k)]
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hN_le : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlt : 1 / ε < (k : ℝ) + 1 := by linarith
  have hinv : 1 / ((k : ℝ) + 1) < ε := by
    rw [div_lt_iff₀ hk_pos]
    have := (div_lt_iff₀ hε).mp hlt
    linarith
  exact lt_of_le_of_lt (h1 k) hinv

/-- Step 1 of Lemma 2.1: deduce `ψ = uHom ∘ abel + bTrans` from the pointwise approximants
`ctx.approx` and `ctx.abel_diff_generate`. -/
private lemma derive_psi_decomp (ctx : InterpolationContext) :
    ∃ (uHom : ctx.JBar →+ ctx.EBar) (bTrans : ctx.E_k 1),
      (∀ P : ctx.DBar, ctx.psi P = uHom (ctx.abel P) + bTrans.1) ∧
      (∀ n x, x ∈ ctx.J_k n → uHom x ∈ ctx.E_k n) ∧
      (ctx.genus = 0 → ∀ x : ctx.JBar, uHom x = 0) := by
  classical
  have hdiff_ev : ∀ P Q : ctx.DBar, ∀ᶠ t in Filter.atTop,
      ctx.linPart (ctx.approx t) (ctx.abel P - ctx.abel Q) = ctx.psi P - ctx.psi Q := by
    intro P Q
    filter_upwards [ctx.approx_eventual_eq P, ctx.approx_eventual_eq Q] with t hP hQ
    rw [map_sub, ← hP, ← hQ, ctx.morph_decomp, ctx.morph_decomp]
    abel
  have hlist_ev : ∀ pairs : List (ctx.DBar × ctx.DBar), ∀ᶠ t in Filter.atTop,
      ctx.linPart (ctx.approx t) ((pairs.map (fun p => ctx.abel p.1 - ctx.abel p.2)).sum) =
        (pairs.map (fun p => ctx.psi p.1 - ctx.psi p.2)).sum := by
    intro pairs
    induction pairs with
    | nil =>
      exact Filter.Eventually.of_forall (fun t => by simp)
    | cons hd tl ih =>
      filter_upwards [hdiff_ev hd.1 hd.2, ih] with t hhd htl
      simp only [List.map_cons, List.sum_cons, map_add, hhd, htl]
  have hex_u : ∀ x : ctx.JBar, ∃ y : ctx.EBar, ∀ᶠ t in Filter.atTop,
      ctx.linPart (ctx.approx t) x = y := by
    intro x
    obtain ⟨pairs, rfl⟩ := ctx.abel_diff_generate x
    exact ⟨(pairs.map (fun p => ctx.psi p.1 - ctx.psi p.2)).sum, hlist_ev pairs⟩
  choose uFun huFun using hex_u
  let uHom : ctx.JBar →+ ctx.EBar :=
    { toFun := uFun
      map_zero' := by
        obtain ⟨t, ht⟩ := (huFun 0).exists
        rw [← ht, map_zero]
      map_add' := fun x y => by
        obtain ⟨t, hxy, hx, hy⟩ := ((huFun (x + y)).and ((huFun x).and (huFun y))).exists
        rw [← hxy, ← hx, ← hy, map_add] }
  have hu_maps : ∀ n x, x ∈ ctx.J_k n → uHom x ∈ ctx.E_k n := by
    intro n x hx
    obtain ⟨t, ht⟩ := (huFun x).exists
    change uFun x ∈ ctx.E_k n
    rw [← ht]
    exact ctx.linPart_maps_Jk (ctx.approx t) n x hx
  have hu_g0 : ctx.genus = 0 → ∀ x : ctx.JBar, uHom x = 0 := by
    intro hg0 x
    obtain ⟨t, ht⟩ := (huFun x).exists
    change uFun x = 0
    rw [← ht]
    exact ctx.genus_zero_const hg0 (ctx.approx t) x
  have hbase_ev : ∀ᶠ t in Filter.atTop,
      (ctx.transPart (ctx.approx t)).1 = ctx.psi ctx.basePointD - uHom (ctx.abel ctx.basePointD) := by
    filter_upwards [ctx.approx_eventual_eq ctx.basePointD, huFun (ctx.abel ctx.basePointD)] with t hP hu
    have hdec := ctx.morph_decomp (ctx.approx t) ctx.basePointD
    rw [hP, hu] at hdec
    exact eq_sub_of_add_eq' hdec.symm
  obtain ⟨t₀, ht₀⟩ := hbase_ev.exists
  let bTrans : ctx.E_k 1 := ctx.transPart (ctx.approx t₀)
  have hb_ev : ∀ᶠ t in Filter.atTop, (ctx.transPart (ctx.approx t)).1 = bTrans.1 := by
    filter_upwards [hbase_ev] with t ht
    exact ht.trans ht₀.symm
  have hpsi_dec : ∀ P : ctx.DBar, ctx.psi P = uHom (ctx.abel P) + bTrans.1 := by
    intro P
    obtain ⟨t, hP, hu, hb⟩ := ((ctx.approx_eventual_eq P).and ((huFun (ctx.abel P)).and hb_ev)).exists
    have hdec := ctx.morph_decomp (ctx.approx t) P
    rw [hP, hu, hb] at hdec
    exact hdec
  exact ⟨uHom, bTrans, hpsi_dec, hu_maps, hu_g0⟩

/-- Step 1.5 of Lemma 2.1: iteratively construct strictly increasing valid Frobenius
exponents `a : Fin N → ℕ` by invoking `lemma_2_1_power_subfield_stabilization` on
`ctx.tensorStep`. -/
private lemma build_valid_exponents (ctx : InterpolationContext) (N : ℕ) :
    ∃ (a : Fin N → ℕ), StrictMono a ∧ ctx.tensorStep.ValidPrefix a := by
  induction N with
  | zero =>
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, ctx.tensorStep.valid_empty⟩
  | succ L ih =>
    obtain ⟨a, ha_mono, ha_val⟩ := ih
    obtain ⟨a₀, ha₀⟩ := lemma_2_1_power_subfield_stabilization.2
      ctx.FuncFieldZ ctx.powerSpec (ctx.tensorStep.StepIdx a ha_val)
      (ctx.tensorStep.stepArity a ha_val) (ctx.tensorStep.stepG a ha_val)
      (ctx.tensorStep.stepG_indep a ha_val) (ctx.tensorStep.stepC a ha_val)
      (ctx.tensorStep.stepC_nonzero a ha_val)
    let x : ℕ := max a₀ (Finset.univ.sup a + 1)
    have hlt : ∀ i : Fin L, a i < x := fun i =>
      lt_of_le_of_lt (Finset.le_sup (Finset.mem_univ i))
        (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))
    have hnonvan : ∀ α : ctx.tensorStep.StepIdx a ha_val,
        (∑ j : Fin (ctx.tensorStep.stepArity a ha_val α),
          ctx.tensorStep.stepC a ha_val α j *
            (ctx.tensorStep.stepG a ha_val α j) ^ ((ctx.powerSpec.p ^ ctx.powerSpec.r) ^ x)) ≠ 0 :=
      ha₀ x (le_max_left _ _)
    have hsnoc_val : ctx.tensorStep.ValidPrefix (Fin.snoc a x) :=
      ctx.tensorStep.valid_snoc a ha_val x hlt hnonvan
    have hsnoc_mono : StrictMono (Fin.snoc a x) := by
      intro i j
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · intro hij
        exact False.elim (not_lt_of_ge (Fin.le_last j) hij)
      · refine Fin.lastCases ?_ (fun j' => ?_) j
        · intro _
          rw [Fin.snoc_castSucc, Fin.snoc_last]
          exact hlt i'
        · intro hij
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact ha_mono (Fin.castSucc_lt_castSucc_iff.mp hij)
    exact ⟨Fin.snoc a x, hsnoc_mono, hsnoc_val⟩

/-- Step 2 of Lemma 2.1: wire `lemma_2_1_power_subfield_stabilization` +
`lemma_2_1_torus_pigeonhole` + `bezout_inverse_morph` + `hits_proper_little_o` to
reconstruct small-degree maps `f : D → Z`. -/
private lemma reconstruct_from_pigeonhole (ctx : InterpolationContext) :
    ∀ ε : ℝ, 0 < ε → ∃ J₀ : ℕ, ∀ j ≥ J₀,
      ∃ (f : ctx.Morphism) (e : ℕ) (A : Finset ctx.DBar),
        (∀ P : ctx.DBar, ctx.evalMorph f P ∈ ctx.Z) ∧
        ctx.degMorph f ≤ ε * (ctx.q : ℝ) ^ (ctx.seq j) ∧
        e ≤ ctx.seq j / 2 ∧
        A ⊆ ctx.hits j ∧
        (ctx.eta / 2) * (ctx.q : ℝ) ^ (ctx.seq j) ≤ (A.card : ℝ) ∧
        (∀ P ∈ A, ctx.evalMorph f P = (ctx.frobE^[e]) (ctx.psi P)) := by
  classical
  intro ε hε
  let k := ctx.diffArity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one ctx.hdiffArity)
  let δsq : ℝ := min (ctx.eta / (16 * ctx.h_eq * (k : ℝ))) (ε / (4 * ctx.C_inv * (k : ℝ)))
  have hδsq_pos : 0 < δsq := by
    apply lt_min
    · exact div_pos ctx.eta_pos (by positivity [ctx.h_eq_pos])
    · exact div_pos hε (by positivity [ctx.C_inv_pos])
  let ε' : ℝ := Real.sqrt δsq
  have hε'_pos : 0 < ε' := Real.sqrt_pos.mpr hδsq_pos
  have hε'_sq : ε' ^ 2 = δsq := Real.sq_sqrt (le_of_lt hδsq_pos)
  have hbez_coeff : ctx.h_eq * (4 * (k : ℝ) * ε' ^ 2) < ctx.eta / 2 := by
    have h1 : δsq ≤ ctx.eta / (16 * ctx.h_eq * (k : ℝ)) := min_le_left _ _
    have hden : 0 < 16 * ctx.h_eq * (k : ℝ) := by positivity [ctx.h_eq_pos]
    have h2 : 16 * ctx.h_eq * (k : ℝ) * δsq ≤ ctx.eta := by
      have := (le_div_iff₀ hden).mp h1
      linarith
    rw [hε'_sq]
    linarith [ctx.eta_pos]
  have hdeg_coeff : ctx.C_inv * (4 * (k : ℝ) * ε' ^ 2) ≤ ε := by
    have h1 : δsq ≤ ε / (4 * ctx.C_inv * (k : ℝ)) := min_le_right _ _
    have hden : 0 < 4 * ctx.C_inv * (k : ℝ) := by positivity [ctx.C_inv_pos]
    have h2 : 4 * ctx.C_inv * (k : ℝ) * δsq ≤ ε := by
      have := (le_div_iff₀ hden).mp h1
      linarith
    rw [hε'_sq]
    linarith
  obtain ⟨s, _hs_pos, hpig⟩ := lemma_2_1_torus_pigeonhole ctx.lattice k ctx.hdiffArity ε' hε'_pos
  obtain ⟨a, ha_mono, ha_val⟩ := build_valid_exponents ctx (k * s + 1)
  let Z_exc : ctx.ProperClosedZ := ctx.excOfValid a ha_mono ha_val
  let M_exp : ℕ := Finset.univ.sup a
  have ha_le_M : ∀ i : Fin (k * s + 1), a i ≤ M_exp := fun i =>
    Finset.le_sup (Finset.mem_univ i)
  have hev_seq : ∀ᶠ j in Filter.atTop, max 1 (2 * M_exp) ≤ ctx.seq j :=
    ctx.seq_div.2.1.eventually (Filter.eventually_ge_atTop (max 1 (2 * M_exp)))
  have hev_exc : ∀ᶠ j in Filter.atTop,
      (((ctx.hits j).filter (fun P => ctx.memProperZ (ctx.psi P) Z_exc)).card : ℝ) <
        (ctx.eta / 2) * (ctx.q : ℝ) ^ (ctx.seq j) :=
    ctx.hits_proper_little_o Z_exc (ctx.eta / 2) (half_pos ctx.eta_pos)
  obtain ⟨J₀, hJ₀⟩ := Filter.eventually_atTop.mp (hev_seq.and hev_exc)
  refine ⟨J₀, fun j hj => ?_⟩
  obtain ⟨hseq_ge, hexc_lt⟩ := hJ₀ j hj
  have hseq_pos : 1 ≤ ctx.seq j := le_trans (le_max_left _ _) hseq_ge
  have hseq_2M : 2 * M_exp ≤ ctx.seq j := le_trans (le_max_right _ _) hseq_ge
  obtain ⟨idx, γ, hidx_mono, _, hsum_sq⟩ := hpig (ctx.seq j) hseq_pos (ctx.lam_n (ctx.seq j)) a ha_mono
  let A : Finset ctx.DBar := (ctx.hits j).filter (fun P => ¬ ctx.memProperZ (ctx.psi P) Z_exc)
  have hA_sub : A ⊆ ctx.hits j := Finset.filter_subset _ _
  have hA_card : (ctx.eta / 2) * (ctx.q : ℝ) ^ (ctx.seq j) ≤ (A.card : ℝ) := by
    have hsplit : ((ctx.hits j).filter (fun P => ctx.memProperZ (ctx.psi P) Z_exc)).card +
        A.card = (ctx.hits j).card :=
      Finset.card_filter_add_card_filter_not (fun P => ctx.memProperZ (ctx.psi P) Z_exc)
    have hsplitR : (((ctx.hits j).filter (fun P => ctx.memProperZ (ctx.psi P) Z_exc)).card : ℝ) +
        (A.card : ℝ) = ((ctx.hits j).card : ℝ) := by exact_mod_cast hsplit
    have htot := ctx.hits_card j
    linarith
  let degBeta : ℝ := ∑ i : Fin k,
    ‖((ctx.lattice.T^[a (idx i.succ)]) (latticeEmbed ctx.lattice (ctx.lam_n (ctx.seq j))) -
      (ctx.lattice.T^[a (idx 0)]) (latticeEmbed ctx.lattice (ctx.lam_n (ctx.seq j)))) -
      ((ctx.lattice.T^[ctx.seq j]) (latticeEmbed ctx.lattice (γ i)) -
        latticeEmbed ctx.lattice (γ i))‖ ^ 2
  have hdegBeta_le : degBeta ≤ 4 * (k : ℝ) * (ctx.q : ℝ) ^ (ctx.seq j) * ε' ^ 2 := by
    simpa [degBeta, ctx.lattice_q_eq] using hsum_sq
  have hq_pos : (0 : ℝ) < (ctx.q : ℝ) := by
    have : 0 < ctx.q := lt_of_lt_of_le (by norm_num) ctx.hq
    exact_mod_cast this
  have hqpow_pos : (0 : ℝ) < (ctx.q : ℝ) ^ (ctx.seq j) := pow_pos hq_pos _
  have hbez_lt : ctx.h_eq * degBeta < (A.card : ℝ) := by
    have h1 : ctx.h_eq * degBeta ≤ (ctx.h_eq * (4 * (k : ℝ) * ε' ^ 2)) * (ctx.q : ℝ) ^ (ctx.seq j) := by
      have := mul_le_mul_of_nonneg_left hdegBeta_le (le_of_lt ctx.h_eq_pos)
      linarith
    have h2 : (ctx.h_eq * (4 * (k : ℝ) * ε' ^ 2)) * (ctx.q : ℝ) ^ (ctx.seq j) <
        (ctx.eta / 2) * (ctx.q : ℝ) ^ (ctx.seq j) :=
      mul_lt_mul_of_pos_right hbez_coeff hqpow_pos
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 hA_card)
  obtain ⟨f, hfZ, hfdeg, hfagree⟩ := ctx.bezout_inverse_morph a ha_mono ha_val j idx γ hidx_mono hbez_lt
  have hfdeg' : ctx.degMorph f ≤ ε * (ctx.q : ℝ) ^ (ctx.seq j) := by
    have h1 : ctx.C_inv * degBeta ≤ (ctx.C_inv * (4 * (k : ℝ) * ε' ^ 2)) * (ctx.q : ℝ) ^ (ctx.seq j) := by
      have := mul_le_mul_of_nonneg_left hdegBeta_le (le_of_lt ctx.C_inv_pos)
      linarith
    have h2 : (ctx.C_inv * (4 * (k : ℝ) * ε' ^ 2)) * (ctx.q : ℝ) ^ (ctx.seq j) ≤
        ε * (ctx.q : ℝ) ^ (ctx.seq j) :=
      mul_le_mul_of_nonneg_right hdeg_coeff (le_of_lt hqpow_pos)
    exact hfdeg.trans (h1.trans h2)
  have he_le : a (idx 0) ≤ ctx.seq j / 2 := by
    have hM := ha_le_M (idx 0)
    omega
  exact ⟨f, a (idx 0), A, hfZ, hfdeg', he_le, hA_sub, hA_card, hfagree⟩

theorem lemma_2_1_interpolation (ctx : InterpolationContext) :
    (∀ P : ctx.DBar, ctx.psi P ∈ ctx.Z) ∧
    ∃ (sub : ℕ → ℕ) (f : ℕ → ctx.Morphism) (e : ℕ → ℕ) (R : ℕ+),
      StrictMono sub ∧
      (∀ k P, ctx.evalMorph (f k) P ∈ ctx.Z) ∧
      Filter.Tendsto (fun k => ctx.degMorph (f k) / (ctx.q : ℝ) ^ (ctx.seq (sub k)))
        Filter.atTop (nhds 0) ∧
      (∀ k, e k ≤ ctx.seq (sub k) / 2) ∧
      (∀ k, ∀ P ∈ ctx.D_k (ctx.seq (sub k)),
        (R : ℕ) • (ctx.evalMorph (f k) P - (ctx.frobE^[e k]) (ctx.psi P)) = 0) ∧
      (∀ P : ctx.DBar, ∀ᶠ k in Filter.atTop,
        ctx.evalMorph (f k) P = (ctx.frobE^[e k]) (ctx.psi P)) := by
  classical
  obtain ⟨uHom, bTrans, hpsi_decomp, huHom_maps_Jk, huHom_g0⟩ := derive_psi_decomp ctx
  have hbTrans_frob : ctx.frobE bTrans.1 = bTrans.1 := ctx.frobE_fixed_Ek1 bTrans.1 bTrans.2
  have hq_pos : (0 : ℝ) < (ctx.q : ℝ) := by
    have : 0 < ctx.q := lt_of_lt_of_le (by norm_num) ctx.hq
    exact_mod_cast this
  by_cases hg0 : ctx.genus = 0
  · -- Genus 0: `ψ` is constant with value `bTrans ∈ Z(k)` and `constMorph bTrans` suffices.
    have hpsi_const : ∀ P : ctx.DBar, ctx.psi P = bTrans.1 := by
      intro P
      rw [hpsi_decomp, huHom_g0 hg0, zero_add]
    have hhit0_ne : (ctx.hits 0).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hcard := ctx.hits_card 0
      rw [hemp, Finset.card_empty, Nat.cast_zero] at hcard
      have hpos : 0 < ctx.eta * (ctx.q : ℝ) ^ (ctx.seq 0) :=
        mul_pos ctx.eta_pos (pow_pos hq_pos _)
      linarith
    obtain ⟨P₀, hP₀⟩ := hhit0_ne
    have hbZ : bTrans.1 ∈ ctx.Z := by
      rw [← hpsi_const P₀]
      exact ctx.hits_in_Z 0 P₀ hP₀
    refine ⟨fun P => by rw [hpsi_const P]; exact hbZ,
      id, fun _ => ctx.constMorph bTrans, fun _ => 0, 1, strictMono_id, ?_, ?_, ?_, ?_, ?_⟩
    · intro k P
      rw [ctx.eval_constMorph]
      exact hbZ
    · have hzero : (fun k => ctx.degMorph ((fun _ => ctx.constMorph bTrans) k) /
          (ctx.q : ℝ) ^ (ctx.seq (id k))) = fun _ => (0 : ℝ) := by
        funext k
        simp only [id_eq, ctx.deg_constMorph, zero_div]
      rw [hzero]
      exact tendsto_const_nhds
    · intro k
      exact Nat.zero_le _
    · intro k P _
      rw [ctx.eval_constMorph, Function.iterate_zero_apply, hpsi_const P, sub_self, smul_zero]
    · intro P
      exact Filter.Eventually.of_forall (fun k => by
        rw [ctx.eval_constMorph, Function.iterate_zero_apply, hpsi_const P])
  · -- Positive genus case: `1 ≤ ctx.genus`.
    have hgenus : 1 ≤ ctx.genus := Nat.pos_of_ne_zero hg0
    have hthr_ev : ∀ᶠ j in Filter.atTop, max 1 ctx.rr_threshold ≤ ctx.seq j :=
      ctx.seq_div.2.1.eventually (Filter.eventually_ge_atTop (max 1 ctx.rr_threshold))
    obtain ⟨J_thr, hJ_thr⟩ := Filter.eventually_atTop.mp hthr_ev
    have hrec_all : ∀ k : ℕ, ∃ J₀ : ℕ, ∀ j ≥ J₀,
        ∃ (f : ctx.Morphism) (e : ℕ) (A : Finset ctx.DBar),
          (∀ P : ctx.DBar, ctx.evalMorph f P ∈ ctx.Z) ∧
          ctx.degMorph f ≤ (1 / ((k : ℝ) + 1)) * (ctx.q : ℝ) ^ (ctx.seq j) ∧
          e ≤ ctx.seq j / 2 ∧
          A ⊆ ctx.hits j ∧
          (ctx.eta / 2) * (ctx.q : ℝ) ^ (ctx.seq j) ≤ (A.card : ℝ) ∧
          (∀ P ∈ A, ctx.evalMorph f P = (ctx.frobE^[e]) (ctx.psi P)) := fun k =>
      reconstruct_from_pigeonhole ctx (1 / ((k : ℝ) + 1)) (by positivity)
    choose J_rec hJ_rec using hrec_all
    let sub₀ : ℕ → ℕ := Nat.rec (max J_thr (J_rec 0))
      (fun k prev => max (prev + 1) (max J_thr (J_rec (k + 1))))
    have hsub₀_step : ∀ k, sub₀ k < sub₀ (k + 1) := by
      intro k
      change sub₀ k < max (sub₀ k + 1) (max J_thr (J_rec (k + 1)))
      exact lt_of_lt_of_le (Nat.lt_succ_self (sub₀ k)) (le_max_left _ _)
    have hsub₀_mono : StrictMono sub₀ := strictMono_nat_of_lt_succ hsub₀_step
    have hsub₀_thr : ∀ k, J_thr ≤ sub₀ k := by
      intro k
      cases k with
      | zero => exact le_max_left _ _
      | succ k => exact le_trans (le_max_left _ _) (le_max_right _ _)
    have hsub₀_rec : ∀ k, J_rec k ≤ sub₀ k := by
      intro k
      cases k with
      | zero => exact le_max_right _ _
      | succ k => exact le_trans (le_max_right _ _) (le_max_right _ _)
    have hdata : ∀ k : ℕ, ∃ (f : ctx.Morphism) (e : ℕ) (A : Finset ctx.DBar),
        (∀ P : ctx.DBar, ctx.evalMorph f P ∈ ctx.Z) ∧
        ctx.degMorph f ≤ (1 / ((k : ℝ) + 1)) * (ctx.q : ℝ) ^ (ctx.seq (sub₀ k)) ∧
        e ≤ ctx.seq (sub₀ k) / 2 ∧
        A ⊆ ctx.hits (sub₀ k) ∧
        (ctx.eta / 2) * (ctx.q : ℝ) ^ (ctx.seq (sub₀ k)) ≤ (A.card : ℝ) ∧
        (∀ P ∈ A, ctx.evalMorph f P = (ctx.frobE^[e]) (ctx.psi P)) := fun k =>
      hJ_rec k (sub₀ k) (hsub₀_rec k)
    choose f₀ e₀ A₀ hf₀Z hf₀deg he₀ hA₀sub hA₀card hA₀agree using hdata
    let B : ℕ := Nat.ceil ((4 : ℝ) ^ ctx.genus / ctx.rr_const)
    let R : ℕ+ := ⟨Nat.factorial (max 1 B), Nat.factorial_pos _⟩
    have hR_kills : ∀ k : ℕ, ∀ x ∈ ctx.J_k (ctx.seq (sub₀ k)),
        (R : ℕ) • (ctx.linPart (f₀ k) x - (ctx.frobE^[e₀ k]) (uHom x)) = 0 := by
      intro k
      set n := ctx.seq (sub₀ k)
      have hn_max : max 1 ctx.rr_threshold ≤ n := hJ_thr (sub₀ k) (hsub₀_thr k)
      have hn_ge1 : 1 ≤ n := le_trans (le_max_left _ _) hn_max
      have hn_thr : ctx.rr_threshold ≤ n := le_trans (le_max_right _ _) hn_max
      let w : ctx.J_k n →+ ctx.E_k n :=
        { toFun := fun x =>
            ⟨ctx.linPart (f₀ k) x.1 - (ctx.frobE^[e₀ k]) (uHom x.1),
              sub_mem (ctx.linPart_maps_Jk (f₀ k) n x.1 x.2)
                (iterate_frobE_maps_Ek ctx n (e₀ k) (huHom_maps_Jk n x.1 x.2))⟩
          map_zero' := Subtype.ext (by
            change ctx.linPart (f₀ k) 0 - (ctx.frobE^[e₀ k]) (uHom 0) = 0
            rw [map_zero, map_zero]
            have h0 : (ctx.frobE^[e₀ k]) (0 : ctx.EBar) = 0 := by
              induction e₀ k with
              | zero => rfl
              | succ m ih => rw [Function.iterate_succ_apply', ih, map_zero]
            rw [h0, sub_zero])
          map_add' := fun x y => Subtype.ext (by
            change ctx.linPart (f₀ k) (x.1 + y.1) - (ctx.frobE^[e₀ k]) (uHom (x.1 + y.1)) =
              (ctx.linPart (f₀ k) x.1 - (ctx.frobE^[e₀ k]) (uHom x.1)) +
              (ctx.linPart (f₀ k) y.1 - (ctx.frobE^[e₀ k]) (uHom y.1))
            rw [map_add, map_add, iterate_frobE_add]
            abel) }
      have hA_sub_Dk : A₀ k ⊆ ctx.D_k n := (hA₀sub k).trans (ctx.hits_sub_Dk (sub₀ k))
      have hA_ne : (A₀ k).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hc := hA₀card k
        rw [hemp, Finset.card_empty, Nat.cast_zero] at hc
        have hpos : 0 < (ctx.eta / 2) * (ctx.q : ℝ) ^ n :=
          mul_pos (half_pos ctx.eta_pos) (pow_pos hq_pos n)
        linarith
      obtain ⟨P₀, hP₀⟩ := hA_ne
      let c₀ : ctx.E_k n := w ⟨ctx.abel P₀, ctx.abel_mem_Jk n P₀ (hA_sub_Dk hP₀)⟩
      have hw_val_on_A : ∀ P ∈ A₀ k,
          ctx.linPart (f₀ k) (ctx.abel P) - (ctx.frobE^[e₀ k]) (uHom (ctx.abel P)) =
            bTrans.1 - (ctx.transPart (f₀ k)).1 := by
        intro P hP
        have hag := hA₀agree k P hP
        rw [ctx.morph_decomp, hpsi_decomp, iterate_frobE_add,
          iterate_frobE_fixed ctx (e₀ k) hbTrans_frob] at hag
        exact sub_eq_sub_iff_add_eq_add.mpr (by rw [hag, add_comm])
      have hw_const : ∀ (P : ctx.DBar) (hP : P ∈ A₀ k),
          w ⟨ctx.abel P, ctx.abel_mem_Jk n P (hA_sub_Dk hP)⟩ = c₀ := by
        intro P hP
        apply Subtype.ext
        change ctx.linPart (f₀ k) (ctx.abel P) - (ctx.frobE^[e₀ k]) (uHom (ctx.abel P)) =
          ctx.linPart (f₀ k) (ctx.abel P₀) - (ctx.frobE^[e₀ k]) (uHom (ctx.abel P₀))
        rw [hw_val_on_A P hP, hw_val_on_A P₀ hP₀]
      have hker_lb : ctx.rr_const * ((ctx.q : ℝ) ^ n) ^ ctx.genus ≤ (Nat.card w.ker : ℝ) :=
        ctx.rr_fiber_lower n w (A₀ k) c₀ hgenus hn_thr hA_sub_Dk (hA₀card k) hw_const
      have hcard_mul : Nat.card w.ker * Nat.card w.range = Fintype.card (ctx.J_k n) := by
        have h1 : Nat.card (ctx.J_k n ⧸ w.ker) * Nat.card w.ker = Nat.card (ctx.J_k n) :=
          AddSubgroup.card_mul_index w.ker |> fun h => by
            rw [mul_comm, ← AddSubgroup.index_eq_card]
            exact h
        have heq : Nat.card (ctx.J_k n ⧸ w.ker) = Nat.card w.range :=
          Nat.card_congr (QuotientAddGroup.quotientKerEquivRange w).toEquiv
        rw [heq, mul_comm] at h1
        simpa [Nat.card_eq_fintype_card] using h1
      have hJ_ub : (Fintype.card (ctx.J_k n) : ℝ) ≤
          (4 : ℝ) ^ ctx.genus * ((ctx.q : ℝ) ^ n) ^ ctx.genus := by
        have hwb := ctx.jacobian_card_bound n hn_ge1
        have hqn_ge1 : (1 : ℝ) ≤ (ctx.q : ℝ) ^ n := by
          have hq1 : (1 : ℝ) ≤ (ctx.q : ℝ) := by exact_mod_cast (le_trans (by norm_num) ctx.hq)
          exact one_le_pow₀ hq1
        have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt ((ctx.q : ℝ) ^ n) := by
          rw [← Real.sqrt_one]
          exact Real.sqrt_le_sqrt hqn_ge1
        have h2sqrt : Real.sqrt ((ctx.q : ℝ) ^ n) + 1 ≤ 2 * Real.sqrt ((ctx.q : ℝ) ^ n) := by
          linarith
        have hpow : (Real.sqrt ((ctx.q : ℝ) ^ n) + 1) ^ (2 * ctx.genus) ≤
            (2 * Real.sqrt ((ctx.q : ℝ) ^ n)) ^ (2 * ctx.genus) :=
          pow_le_pow_left₀ (by linarith) h2sqrt (2 * ctx.genus)
        have heq_pow : (2 * Real.sqrt ((ctx.q : ℝ) ^ n)) ^ (2 * ctx.genus) =
            (4 : ℝ) ^ ctx.genus * ((ctx.q : ℝ) ^ n) ^ ctx.genus := by
          rw [mul_pow, pow_mul, pow_mul, Real.sq_sqrt (pow_nonneg (le_of_lt hq_pos) n)]
          norm_num
        exact hwb.trans (hpow.trans_eq heq_pow)
      have hrange_le_real : (Nat.card w.range : ℝ) ≤ (4 : ℝ) ^ ctx.genus / ctx.rr_const := by
        have hqn_g_pos : (0 : ℝ) < ((ctx.q : ℝ) ^ n) ^ ctx.genus :=
          pow_pos (pow_pos hq_pos n) ctx.genus
        have hprod : ctx.rr_const * ((ctx.q : ℝ) ^ n) ^ ctx.genus * (Nat.card w.range : ℝ) ≤
            (4 : ℝ) ^ ctx.genus * ((ctx.q : ℝ) ^ n) ^ ctx.genus := by
          calc
            ctx.rr_const * ((ctx.q : ℝ) ^ n) ^ ctx.genus * (Nat.card w.range : ℝ)
                ≤ (Nat.card w.ker : ℝ) * (Nat.card w.range : ℝ) :=
                  mul_le_mul_of_nonneg_right hker_lb (Nat.cast_nonneg _)
            _ = (Fintype.card (ctx.J_k n) : ℝ) := by exact_mod_cast hcard_mul
            _ ≤ (4 : ℝ) ^ ctx.genus * ((ctx.q : ℝ) ^ n) ^ ctx.genus := hJ_ub
        have hcancel : ctx.rr_const * (Nat.card w.range : ℝ) ≤ (4 : ℝ) ^ ctx.genus :=
          le_of_mul_le_mul_right (by linarith) hqn_g_pos
        exact (le_div_iff₀ ctx.rr_const_pos).mpr (by linarith)
      have hrange_le_B : Nat.card w.range ≤ B := by
        have h1 : (Nat.card w.range : ℝ) ≤ (B : ℝ) :=
          hrange_le_real.trans (Nat.le_ceil ((4 : ℝ) ^ ctx.genus / ctx.rr_const))
        exact_mod_cast h1
      have hrange_pos : 0 < Nat.card w.range := by
        have : Nonempty w.range := ⟨⟨0, AddSubgroup.zero_mem _⟩⟩
        exact Nat.card_pos
      have hdvd : Nat.card w.range ∣ (R : ℕ) :=
        Nat.dvd_factorial hrange_pos (hrange_le_B.trans (le_max_right 1 B))
      intro x hx
      let y : w.range := ⟨w ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩⟩
      have hcard_smul : (Nat.card w.range) • y = 0 := by
        have : Fintype w.range := Fintype.ofFinite w.range
        rw [Nat.card_eq_fintype_card]
        obtain ⟨k₀, hk₀⟩ := addOrderOf_dvd_card (x := y)
        rw [hk₀, mul_nsmul, addOrderOf_nsmul_eq_zero, smul_zero]
      rcases hdvd with ⟨t, ht⟩
      have hR_smul : (R : ℕ) • y = 0 := by
        rw [ht, mul_nsmul, hcard_smul, smul_zero]
      have hval : ((R : ℕ) • y).1.1 = 0 := by rw [hR_smul]; rfl
      exact hval
    -- Infinite pigeonhole on `transPart (f₀ k) : E_k 1`.
    let tp : ℕ → ctx.E_k 1 := fun k => ctx.transPart (f₀ k)
    obtain ⟨d₁, hd₁_inf⟩ := Finite.exists_infinite_fiber tp
    let S : Set ℕ := tp ⁻¹' {d₁}
    have hS_inf : S.Infinite := Set.infinite_coe_iff.mp hd₁_inf
    let τ : ℕ → ℕ := Nat.nth (· ∈ S)
    have hτ_mono : StrictMono τ := Nat.nth_strictMono hS_inf
    have hτ_mem : ∀ k, (ctx.transPart (f₀ (τ k))).1 = d₁.1 := fun k => by
      have hm : τ k ∈ S := Nat.nth_mem_of_infinite hS_inf k
      exact congrArg Subtype.val hm
    let sub : ℕ → ℕ := sub₀ ∘ τ
    let f : ℕ → ctx.Morphism := f₀ ∘ τ
    let e : ℕ → ℕ := e₀ ∘ τ
    have hf_tp : ∀ k, (ctx.transPart (f k)).1 = d₁.1 := hτ_mem
    have hsub_mono : StrictMono sub := hsub₀_mono.comp hτ_mono
    -- Prove eventual vanishing of `linPart (f k) x - F^{e k} (uHom x)` via divisibility `J_k_cover`.
    have hlin_ev : ∀ x : ctx.JBar, ∀ᶠ k in Filter.atTop,
        ctx.linPart (f k) x = (ctx.frobE^[e k]) (uHom x) := by
      intro x
      obtain ⟨y, hy⟩ := ctx.mul_surjective_JBar (R : ℕ) R.pos x
      obtain ⟨d, hd_ge1, hd_mem⟩ := ctx.J_k_cover y
      have hd_pos : 0 < d := lt_of_lt_of_le Nat.zero_lt_one hd_ge1
      have hd_ev : ∀ᶠ k in Filter.atTop, d ∣ ctx.seq (sub k) :=
        hsub_mono.tendsto_atTop.eventually (ctx.seq_div.2.2 d hd_pos)
      filter_upwards [hd_ev] with k hk
      have hy_mem : y ∈ ctx.J_k (ctx.seq (sub k)) :=
        hd_mem (ctx.seq (sub k)) (ctx.seq_div.1 (sub k)) hk
      have hkill := hR_kills (τ k) y hy_mem
      have hrew : (R : ℕ) • (ctx.linPart (f k) y - (ctx.frobE^[e k]) (uHom y)) =
          ctx.linPart (f k) x - (ctx.frobE^[e k]) (uHom x) := by
        rw [smul_sub, ← map_nsmul, ← iterate_frobE_nsmul, ← map_nsmul, hy]
      exact sub_eq_zero.mp (hrew.symm.trans hkill)
    -- Show `c := d₁ - bTrans = 0` via `translate_proper_or_stab` + `hits_proper_little_o` + `Z_trivial_stab`.
    let c : ctx.EBar := d₁.1 - bTrans.1
    have hc_mem : c ∈ ctx.E_k 1 := sub_mem d₁.2 bTrans.2
    have hc_frob : ctx.frobE c = c := ctx.frobE_fixed_Ek1 c hc_mem
    have hpsi_plus_c : ∀ P : ctx.DBar, ctx.psi P + c ∈ ctx.Z := by
      intro P
      obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hlin_ev (ctx.abel P))
      have heq := hK K (le_refl K)
      have hval : (ctx.frobE^[e K]) (ctx.psi P + c) = ctx.evalMorph (f K) P := by
        rw [iterate_frobE_add, hpsi_decomp, iterate_frobE_add,
          iterate_frobE_fixed ctx (e K) hbTrans_frob,
          iterate_frobE_fixed ctx (e K) hc_frob,
          ctx.morph_decomp, hf_tp K, heq]
        simp only [c]
        abel
      rw [← iterate_Z_frob_iff ctx (e K), hval]
      exact hf₀Z (τ K) P
    have hc_preserves_Z : ∀ z ∈ ctx.Z, z + c ∈ ctx.Z := by
      rcases ctx.translate_proper_or_stab c with hstab | ⟨Z', hZ'⟩
      · exact hstab
      · exfalso
        obtain ⟨j, hj⟩ := (ctx.hits_proper_little_o Z' ctx.eta ctx.eta_pos).exists
        have hfilt_eq : (ctx.hits j).filter (fun P => ctx.memProperZ (ctx.psi P) Z') = ctx.hits j := by
          rw [Finset.filter_eq_self]
          intro P hP
          exact hZ' (ctx.psi P) (ctx.hits_in_Z j P hP) (hpsi_plus_c P)
        rw [hfilt_eq] at hj
        linarith [ctx.hits_card j]
    have hc0 : c = 0 := ctx.Z_trivial_stab c hc_preserves_Z
    have hd₁_eq_b : d₁.1 = bTrans.1 := sub_eq_zero.mp hc0
    have hpsi_in_Z : ∀ P : ctx.DBar, ctx.psi P ∈ ctx.Z := by
      intro P
      simpa [hc0] using hpsi_plus_c P
    -- Assemble all conclusions.
    refine ⟨hpsi_in_Z, sub, f, e, R, hsub_mono, ?_, ?_, ?_, ?_, ?_⟩
    · intro k P
      exact hf₀Z (τ k) P
    · apply tendsto_zero_of_bound
      · intro k
        exact div_nonneg (ctx.degMorph_nonneg _) (pow_nonneg (le_of_lt hq_pos) _)
      · intro k
        have hqpow_pos : (0 : ℝ) < (ctx.q : ℝ) ^ (ctx.seq (sub k)) := pow_pos hq_pos _
        rw [div_le_iff₀ hqpow_pos]
        have hτk_ge : k ≤ τ k := hτ_mono.id_le k
        have hinv_le : (1 : ℝ) / ((τ k : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by
          apply one_div_le_one_div_of_le (by positivity)
          have : (k : ℝ) ≤ (τ k : ℝ) := by exact_mod_cast hτk_ge
          linarith
        exact (hf₀deg (τ k)).trans (mul_le_mul_of_nonneg_right hinv_le (le_of_lt hqpow_pos))
    · intro k
      exact he₀ (τ k)
    · intro k P hP
      have hdiff : ctx.evalMorph (f k) P - (ctx.frobE^[e k]) (ctx.psi P) =
          ctx.linPart (f k) (ctx.abel P) - (ctx.frobE^[e k]) (uHom (ctx.abel P)) := by
        rw [ctx.morph_decomp, hf_tp k, hd₁_eq_b, hpsi_decomp, iterate_frobE_add,
          iterate_frobE_fixed ctx (e k) hbTrans_frob]
        abel
      rw [hdiff]
      exact hR_kills (τ k) (ctx.abel P) (ctx.abel_mem_Jk _ P hP)
    · intro P
      filter_upwards [hlin_ev (ctx.abel P)] with k hk
      rw [ctx.morph_decomp, hf_tp k, hd₁_eq_b, hpsi_decomp, iterate_frobE_add,
        iterate_frobE_fixed ctx (e k) hbTrans_frob, hk]

end PoonenVoloch.Proofs
