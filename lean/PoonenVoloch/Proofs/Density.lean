-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import PoonenVoloch.Defs.Density

/-!
# Section 1: Weil Bound Point-Counting and Dirichlet Density Asymptotics

Proves from `WeilPlaceData` (Milne JV, Theorem 11.1) and Mathlib real analysis:
- `card_geomPt_filter_eq_sum_places`: exact decomposition of filtered geometric points
  `D(F_{q^n})` by place degrees `d ∣ n`.
- `positive_proportion_places_to_geom`: `≥ η q^n / n` places of degree `n` gives
  `≥ η q^n` geometric points in `D(F_{q^n})`.
- `smaller_deg_geom_bound`: geometric points of degree `< n` contribute `O(q^{n/2})`.
- `negligible_failures_of_not_dichotomy`: failure of Eq. (2) constructs a divisible
  sequence along which missed geometric points are `o(q^n)`.
- `not_upper_dirichlet_density_one_of_many_failures`: Eq. (2) implies lower Dirichlet
  density `≥ c / d > 0` for failures, ruling out upper Dirichlet density one.
-/

public section

namespace PoonenVoloch.Proofs

lemma card_geomPt_filter_eq_sum_places (D : WeilPlaceData) (P : D.Place → Prop)
    [DecidablePred P] (n : ℕ) (hn : 1 ≤ n) :
    (Finset.univ.filter (fun x : D.GeomPt n => P (D.placeOf x))).card =
      ∑ d ∈ n.divisors, d * ((D.placesOfDeg d).filter P).card := by
  have hdisj : Set.PairwiseDisjoint (n.divisors : Set ℕ)
      (fun d => (D.placesOfDeg d).filter P) := by
    intro d₁ _ d₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    have h1 : D.deg v = d₁ := (D.mem_placesOfDeg d₁ v).mp (Finset.mem_filter.mp hv₁).1
    have h2 : D.deg v = d₂ := (D.mem_placesOfDeg d₂ v).mp (Finset.mem_filter.mp hv₂).1
    exact hne (h1.symm.trans h2)
  let S : Finset D.Place := n.divisors.biUnion (fun d => (D.placesOfDeg d).filter P)
  have hmaps : ∀ x ∈ Finset.univ.filter (fun x : D.GeomPt n => P (D.placeOf x)),
      D.placeOf x ∈ S := by
    intro x hx
    have hPx : P (D.placeOf x) := (Finset.mem_filter.mp hx).2
    rw [Finset.mem_biUnion]
    refine ⟨D.deg (D.placeOf x), ?_, ?_⟩
    · exact Nat.mem_divisors.mpr ⟨D.deg_placeOf_dvd x hn, by omega⟩
    · exact Finset.mem_filter.mpr ⟨(D.mem_placesOfDeg _ _).mpr rfl, hPx⟩
  have hcard : (Finset.univ.filter (fun x : D.GeomPt n => P (D.placeOf x))).card =
      ∑ v ∈ S, (Finset.univ.filter (fun x : D.GeomPt n => D.placeOf x = v)).card := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    apply Finset.sum_congr rfl
    intro v hv
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    intro hxv
    rw [hxv]
    rcases Finset.mem_biUnion.mp hv with ⟨d, _, hvd⟩
    exact (Finset.mem_filter.mp hvd).2
  rw [hcard, Finset.sum_biUnion hdisj]
  apply Finset.sum_congr rfl
  intro d hd
  have hdvd : d ∣ n := (Nat.mem_divisors.mp hd).1
  have hsum : ∑ v ∈ (D.placesOfDeg d).filter P,
      (Finset.univ.filter (fun x : D.GeomPt n => D.placeOf x = v)).card =
      ∑ _v ∈ (D.placesOfDeg d).filter P, d := by
    apply Finset.sum_congr rfl
    intro v hv
    have hdv : D.deg v = d := (D.mem_placesOfDeg d v).mp (Finset.mem_filter.mp hv).1
    rw [D.fiber_card v hn (hdv ▸ hdvd), hdv]
  rw [hsum, Finset.sum_const, smul_eq_mul, mul_comm]

lemma card_geomPt_eq_sum_places (D : WeilPlaceData) (n : ℕ) (hn : 1 ≤ n) :
    Fintype.card (D.GeomPt n) = ∑ d ∈ n.divisors, d * (D.placesOfDeg d).card := by
  have h := card_geomPt_filter_eq_sum_places D (fun _ => True) n hn
  simpa using h

lemma positive_proportion_places_to_geom (D : WeilPlaceData) (P : D.Place → Prop)
    [DecidablePred P] (n : ℕ) (hn : 1 ≤ n) (η : ℝ)
    (hpos : η * (D.q : ℝ) ^ n / (n : ℝ) ≤ (((D.placesOfDeg n).filter P).card : ℝ)) :
    η * (D.q : ℝ) ^ n ≤
      ((Finset.univ.filter (fun x : D.GeomPt n => P (D.placeOf x))).card : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmem : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_refl n, by omega⟩
  have hle_nat : n * ((D.placesOfDeg n).filter P).card ≤
      (Finset.univ.filter (fun x : D.GeomPt n => P (D.placeOf x))).card := by
    rw [card_geomPt_filter_eq_sum_places D P n hn]
    exact Finset.single_le_sum (f := fun d => d * ((D.placesOfDeg d).filter P).card)
      (fun _ _ => Nat.zero_le _) hmem
  have hle_real : (n : ℝ) * (((D.placesOfDeg n).filter P).card : ℝ) ≤
      ((Finset.univ.filter (fun x : D.GeomPt n => P (D.placeOf x))).card : ℝ) := by
    exact_mod_cast hle_nat
  have hmul : η * (D.q : ℝ) ^ n ≤ (n : ℝ) * (((D.placesOfDeg n).filter P).card : ℝ) := by
    have := (div_le_iff₀ hn_pos).mp hpos
    linarith
  exact le_trans hmul hle_real

lemma geomPt_card_upper (D : WeilPlaceData) (n : ℕ) (hn : 1 ≤ n) :
    (Fintype.card (D.GeomPt n) : ℝ) ≤
      (D.q : ℝ) ^ n + 1 + 2 * (D.genus : ℝ) * (D.q : ℝ) ^ ((n : ℝ) / 2) := by
  have h := (abs_le.mp (D.weil_bound n hn)).2
  linarith

lemma geomPt_card_coarse_upper (D : WeilPlaceData) (n : ℕ) (hn : 1 ≤ n) :
    (Fintype.card (D.GeomPt n) : ℝ) ≤ (2 + 2 * (D.genus : ℝ)) * (D.q : ℝ) ^ n := by
  have h1 := geomPt_card_upper D n hn
  have hq1 : (1 : ℝ) ≤ (D.q : ℝ) := by
    have : 2 ≤ D.q := D.hq
    exact_mod_cast (by omega : 1 ≤ D.q)
  have hqpow : (1 : ℝ) ≤ (D.q : ℝ) ^ n := one_le_pow₀ hq1
  have hhalf : (D.q : ℝ) ^ ((n : ℝ) / 2) ≤ (D.q : ℝ) ^ n := by
    rw [← Real.rpow_natCast (D.q : ℝ) n]
    apply Real.rpow_le_rpow_of_exponent_le hq1
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hg : (0 : ℝ) ≤ (D.genus : ℝ) := Nat.cast_nonneg _
  nlinarith

lemma sum_pow_le_two_mul_pow (q : ℝ) (hq : 2 ≤ q) (M : ℕ) :
    (∑ d ∈ Finset.Icc 1 M, q ^ d) ≤ 2 * q ^ M := by
  induction M with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hpow : q ^ (k + 1) = q * q ^ k := by ring
    have hqk : 0 ≤ q ^ k := pow_nonneg (by linarith) k
    nlinarith

lemma smaller_deg_geom_bound (D : WeilPlaceData) (P : D.Place → Prop)
    [DecidablePred P] (n : ℕ) (hn : 1 ≤ n) :
    ((Finset.univ.filter (fun x : D.GeomPt n => P (D.placeOf x))).card : ℝ) ≤
      (n : ℝ) * (((D.placesOfDeg n).filter P).card : ℝ) +
        (4 + 4 * (D.genus : ℝ)) * (D.q : ℝ) ^ ((n : ℝ) / 2) := by
  rw [card_geomPt_filter_eq_sum_places D P n hn]
  have hmem : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_refl n, by omega⟩
  rw [← Finset.add_sum_erase _ _ hmem]
  push_cast
  have hrem_nat : ∑ d ∈ n.divisors.erase n, d * ((D.placesOfDeg d).filter P).card ≤
      ∑ d ∈ Finset.Icc 1 (n / 2), Fintype.card (D.GeomPt d) := by
    have hsub : n.divisors.erase n ⊆ Finset.Icc 1 (n / 2) := by
      intro d hd
      have hne : d ≠ n := (Finset.mem_erase.mp hd).1
      have hdvd : d ∣ n := (Nat.mem_divisors.mp (Finset.mem_erase.mp hd).2).1
      have hdpos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd (by omega)
      rcases hdvd with ⟨k, hk⟩
      have hk2 : 2 ≤ k := by
        rcases k with _ | _ | k
        · omega
        · simp at hk; exact absurd hk.symm hne
        · omega
      have h2d : d * 2 ≤ n := by rw [hk]; exact Nat.mul_le_mul_left d hk2
      exact Finset.mem_Icc.mpr ⟨hdpos, (Nat.le_div_iff_mul_le (by norm_num)).mpr h2d⟩
    calc ∑ d ∈ n.divisors.erase n, d * ((D.placesOfDeg d).filter P).card
        ≤ ∑ d ∈ n.divisors.erase n, Fintype.card (D.GeomPt d) := by
          apply Finset.sum_le_sum
          intro d hd
          have hdpos : 1 ≤ d := (Finset.mem_Icc.mp (hsub hd)).1
          have h1 : d * ((D.placesOfDeg d).filter P).card ≤ d * (D.placesOfDeg d).card :=
            Nat.mul_le_mul_left d (Finset.card_filter_le _ _)
          have h2 : d * (D.placesOfDeg d).card ≤ Fintype.card (D.GeomPt d) := by
            rw [card_geomPt_eq_sum_places D d hdpos]
            exact Finset.single_le_sum (f := fun r => r * (D.placesOfDeg r).card)
              (fun _ _ => Nat.zero_le _) (Nat.mem_divisors.mpr ⟨dvd_refl d, by omega⟩)
          exact le_trans h1 h2
      _ ≤ ∑ d ∈ Finset.Icc 1 (n / 2), Fintype.card (D.GeomPt d) :=
          Finset.sum_le_sum_of_subset hsub
  have hrem_real : (∑ d ∈ n.divisors.erase n, (d : ℝ) * (((D.placesOfDeg d).filter P).card : ℝ)) ≤
      (∑ d ∈ Finset.Icc 1 (n / 2), (Fintype.card (D.GeomPt d) : ℝ)) := by
    exact_mod_cast hrem_nat
  have hsum_coarse : (∑ d ∈ Finset.Icc 1 (n / 2), (Fintype.card (D.GeomPt d) : ℝ)) ≤
      (2 + 2 * (D.genus : ℝ)) * (∑ d ∈ Finset.Icc 1 (n / 2), (D.q : ℝ) ^ d) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro d hd
    exact geomPt_card_coarse_upper D d (Finset.mem_Icc.mp hd).1
  have hq2 : (2 : ℝ) ≤ (D.q : ℝ) := by exact_mod_cast D.hq
  have hgeom := sum_pow_le_two_mul_pow (D.q : ℝ) hq2 (n / 2)
  have hq1 : (1 : ℝ) ≤ (D.q : ℝ) := by linarith
  have hpow_le : (D.q : ℝ) ^ (n / 2) ≤ (D.q : ℝ) ^ ((n : ℝ) / 2) := by
    rw [← Real.rpow_natCast (D.q : ℝ) (n / 2)]
    apply Real.rpow_le_rpow_of_exponent_le hq1
    have hnat : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
    have hreal : 2 * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnat
    linarith
  have hg : (0 : ℝ) ≤ (D.genus : ℝ) := Nat.cast_nonneg _
  have htot : (∑ d ∈ n.divisors.erase n, (d : ℝ) * (((D.placesOfDeg d).filter P).card : ℝ)) ≤
      (4 + 4 * (D.genus : ℝ)) * (D.q : ℝ) ^ ((n : ℝ) / 2) := by
    calc (∑ d ∈ n.divisors.erase n, (d : ℝ) * (((D.placesOfDeg d).filter P).card : ℝ))
        ≤ (2 + 2 * (D.genus : ℝ)) * (∑ d ∈ Finset.Icc 1 (n / 2), (D.q : ℝ) ^ d) :=
          le_trans hrem_real hsum_coarse
      _ ≤ (2 + 2 * (D.genus : ℝ)) * (2 * (D.q : ℝ) ^ (n / 2)) :=
          mul_le_mul_of_nonneg_left hgeom (by linarith)
      _ = (4 + 4 * (D.genus : ℝ)) * (D.q : ℝ) ^ (n / 2) := by ring
      _ ≤ (4 + 4 * (D.genus : ℝ)) * (D.q : ℝ) ^ ((n : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hpow_le (by linarith)
  linarith

/-- If the density dichotomy lower bound Eq. (2) fails for a failure predicate `F`, then
there exists a divisible sequence `seq` along which the number of geometric points of
`D(F_{q^{seq j}})` satisfying `F` is `o(q^{seq j})`. -/
theorem negligible_failures_of_not_dichotomy (D : WeilPlaceData) (F : D.Place → Prop)
    [DecidablePred F]
    (hnot : ¬ ∃ (c : ℝ) (d : ℕ) (N₀ : ℕ), 0 < c ∧ 1 ≤ d ∧
      ∀ n ≥ N₀, d ∣ n →
        c * (D.q : ℝ) ^ n / (n : ℝ) ≤ (((D.placesOfDeg n).filter F).card : ℝ)) :
    ∃ seq : ℕ → ℕ, DivisibleSeq seq ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ j in Filter.atTop,
        ((Finset.univ.filter (fun P : D.GeomPt (seq j) => F (D.placeOf P))).card : ℝ) <
          ε * (D.q : ℝ) ^ (seq j) := by
  have hstep : ∀ (j : ℕ) (prev : ℕ),
      ∃ n : ℕ, max (prev + 1) 1 ≤ n ∧ (j + 1).factorial ∣ n ∧
        (((D.placesOfDeg n).filter F).card : ℝ) <
          (1 / ((j + 1 : ℕ) : ℝ)) * (D.q : ℝ) ^ n / (n : ℝ) := by
    intro j prev
    by_contra hcontra
    push Not at hcontra
    apply hnot
    refine ⟨1 / ((j + 1 : ℕ) : ℝ), (j + 1).factorial, max (prev + 1) 1,
      by positivity, Nat.factorial_pos (j + 1), hcontra⟩
  let next : ℕ → ℕ → ℕ := fun j prev => Classical.choose (hstep j prev)
  let seq : ℕ → ℕ := Nat.rec (next 0 0) (fun j acc => next (j + 1) acc)
  have hseq_prop : ∀ j : ℕ,
      1 ≤ seq j ∧ (j + 1).factorial ∣ seq j ∧
      (((D.placesOfDeg (seq j)).filter F).card : ℝ) <
        (1 / ((j + 1 : ℕ) : ℝ)) * (D.q : ℝ) ^ (seq j) / (Nat.cast (seq j)) := by
    intro j
    cases j with
    | zero =>
      have h := Classical.choose_spec (hstep 0 0)
      exact ⟨le_trans (le_max_right _ _) h.1, h.2.1, h.2.2⟩
    | succ k =>
      have h := Classical.choose_spec (hstep (k + 1) (seq k))
      exact ⟨le_trans (le_max_right _ _) h.1, h.2.1, h.2.2⟩
  have hseq_strict : StrictMono seq := by
    apply strictMono_nat_of_lt_succ
    intro k
    have h := Classical.choose_spec (hstep (k + 1) (seq k))
    have hle : seq k + 1 ≤ seq (k + 1) := le_trans (le_max_left _ _) h.1
    omega
  have hseq_ge : ∀ j : ℕ, j ≤ seq j := hseq_strict.id_le
  have hdiv : DivisibleSeq seq := by
    refine ⟨fun j => (hseq_prop j).1, hseq_strict.tendsto_atTop, ?_⟩
    intro d hd
    rw [Filter.eventually_atTop]
    refine ⟨d, fun j hj => ?_⟩
    have hd1 : d ∣ (j + 1).factorial := Nat.dvd_factorial hd (by omega)
    exact dvd_trans hd1 (hseq_prop j).2.1
  refine ⟨seq, hdiv, ?_⟩
  intro ε hε
  have hq2 : (2 : ℝ) ≤ (D.q : ℝ) := by exact_mod_cast D.hq
  have hq_pos : (0 : ℝ) < (D.q : ℝ) := by linarith
  have htend_inv : Filter.Tendsto (fun j : ℕ => 1 / ((j + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
    simpa [Nat.cast_add, Nat.cast_one] using (tendsto_one_div_add_atTop_nhds_zero_nat :
      Filter.Tendsto (fun j : ℕ => (1 : ℝ) / ((j : ℝ) + 1)) Filter.atTop (nhds 0))
  have htend_pow : Filter.Tendsto (fun j : ℕ => ((1 / 2 : ℝ) ^ j)) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hsmall1 : ∀ᶠ j in Filter.atTop, 1 / ((j + 1 : ℕ) : ℝ) < ε / 2 :=
    (htend_inv.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 2)))
  have hsmall2 : ∀ᶠ j in Filter.atTop,
      (4 + 4 * (D.genus : ℝ)) * ((1 / 2 : ℝ) ^ (j / 2)) < ε / 2 := by
    have hsub : Filter.Tendsto (fun j : ℕ => j / 2) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro b; refine ⟨2 * b, fun n hn => by omega⟩
    have ht : Filter.Tendsto (fun j : ℕ => (4 + 4 * (D.genus : ℝ)) * ((1 / 2 : ℝ) ^ (j / 2)))
        Filter.atTop (nhds ((4 + 4 * (D.genus : ℝ)) * 0)) :=
      (htend_pow.comp hsub).const_mul _
    rw [mul_zero] at ht
    exact ht.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 2))
  filter_upwards [hsmall1, hsmall2] with j hj1 hj2
  have hn1 : 1 ≤ seq j := (hseq_prop j).1
  have hbound := smaller_deg_geom_bound D F (seq j) hn1
  have hn_pos : (0 : ℝ) < (Nat.cast (seq j)) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn1)
  have hdeg_n : (Nat.cast (seq j) : ℝ) * (((D.placesOfDeg (seq j)).filter F).card : ℝ) <
      (1 / ((j + 1 : ℕ) : ℝ)) * (D.q : ℝ) ^ (seq j) := by
    have hlt := (hseq_prop j).2.2
    have h1 : (((D.placesOfDeg (seq j)).filter F).card : ℝ) * (Nat.cast (seq j) : ℝ) <
        (1 / ((j + 1 : ℕ) : ℝ)) * (D.q : ℝ) ^ (seq j) := (lt_div_iff₀ hn_pos).mp hlt
    linarith
  have hpow_ratio : (D.q : ℝ) ^ ((Nat.cast (seq j) : ℝ) / 2) ≤ ((1 / 2 : ℝ) ^ (j / 2)) * (D.q : ℝ) ^ (seq j) := by
    have hsplit : (D.q : ℝ) ^ (seq j) =
        (D.q : ℝ) ^ ((Nat.cast (seq j) : ℝ) / 2) * (D.q : ℝ) ^ ((Nat.cast (seq j) : ℝ) / 2) := by
      rw [← Real.rpow_add hq_pos, add_halves, Real.rpow_natCast]
    have hq_half_ge : (2 : ℝ) ^ (j / 2) ≤ (D.q : ℝ) ^ ((Nat.cast (seq j) : ℝ) / 2) := by
      have h1 : (2 : ℝ) ^ (j / 2) ≤ (D.q : ℝ) ^ (j / 2) := pow_le_pow_left₀ (by norm_num) hq2 _
      have h2 : (D.q : ℝ) ^ (j / 2) ≤ (D.q : ℝ) ^ ((Nat.cast (seq j) : ℝ) / 2) := by
        rw [← Real.rpow_natCast (D.q : ℝ) (j / 2)]
        apply Real.rpow_le_rpow_of_exponent_le (by linarith)
        have hle1 : 2 * (j / 2) ≤ j := Nat.mul_div_le j 2
        have hle2 : j ≤ seq j := hseq_ge j
        have hle3 : 2 * (j / 2) ≤ seq j := le_trans hle1 hle2
        have hreal : 2 * ((j / 2 : ℕ) : ℝ) ≤ (Nat.cast (seq j) : ℝ) := by exact_mod_cast hle3
        linarith
      exact le_trans h1 h2
    have hpos_half : 0 < (D.q : ℝ) ^ ((Nat.cast (seq j) : ℝ) / 2) := Real.rpow_pos_of_pos hq_pos _
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (j / 2) := by positivity
    rw [hsplit]
    have hinv : (1 : ℝ) ≤ ((1 / 2 : ℝ) ^ (j / 2)) * (D.q : ℝ) ^ ((Nat.cast (seq j) : ℝ) / 2) := by
      have : (1 / 2 : ℝ) ^ (j / 2) * (2 : ℝ) ^ (j / 2) = 1 := by
        rw [← mul_pow]; norm_num
      nlinarith [mul_le_mul_of_nonneg_left hq_half_ge (by positivity : 0 ≤ (1 / 2 : ℝ) ^ (j / 2))]
    nlinarith
  have hrem_bound : (4 + 4 * (D.genus : ℝ)) * (D.q : ℝ) ^ ((Nat.cast (seq j) : ℝ) / 2) <
      (ε / 2) * (D.q : ℝ) ^ (seq j) := by
    have hg : (0 : ℝ) ≤ (D.genus : ℝ) := Nat.cast_nonneg _
    have h1 : (4 + 4 * (D.genus : ℝ)) * (D.q : ℝ) ^ ((Nat.cast (seq j) : ℝ) / 2) ≤
        ((4 + 4 * (D.genus : ℝ)) * ((1 / 2 : ℝ) ^ (j / 2))) * (D.q : ℝ) ^ (seq j) := by
      have := mul_le_mul_of_nonneg_left hpow_ratio (by linarith : 0 ≤ 4 + 4 * (D.genus : ℝ))
      linarith
    have h2 : ((4 + 4 * (D.genus : ℝ)) * ((1 / 2 : ℝ) ^ (j / 2))) * (D.q : ℝ) ^ (seq j) <
        (ε / 2) * (D.q : ℝ) ^ (seq j) :=
      mul_lt_mul_of_pos_right hj2 (pow_pos hq_pos _)
    exact lt_of_le_of_lt h1 h2
  have h1_bound : (1 / ((j + 1 : ℕ) : ℝ)) * (D.q : ℝ) ^ (seq j) <
      (ε / 2) * (D.q : ℝ) ^ (seq j) :=
    mul_lt_mul_of_pos_right hj1 (pow_pos hq_pos _)
  linarith

/-- Helper: grouping `dirichletSeries D Ω s` by degree `n ≥ 1`. -/
private lemma summable_dirichlet_deg_term (D : WeilPlaceData) (s : ℝ) (hs : 1 < s) :
    Summable (fun n : ℕ => (((D.placesOfDeg (n + 1)).card : ℝ) *
      (D.q : ℝ) ^ (-(s * ((n + 1 : ℕ) : ℝ))))) := by
  have hq2 : (2 : ℝ) ≤ (D.q : ℝ) := by exact_mod_cast D.hq
  have hq_pos : (0 : ℝ) < (D.q : ℝ) := by linarith
  let x : ℝ := (D.q : ℝ) ^ (1 - s)
  have hx_pos : 0 < x := Real.rpow_pos_of_pos hq_pos _
  have hx_lt1 : x < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
  have hgeom : Summable (fun n : ℕ => (2 + 2 * (D.genus : ℝ)) * x ^ (n + 1)) := by
    have h1 : Summable (fun n : ℕ => x ^ n) := summable_geometric_of_lt_one (le_of_lt hx_pos) hx_lt1
    have h2 : Summable (fun n : ℕ => x * x ^ n) := h1.mul_left x
    have h3 : Summable (fun n : ℕ => (2 + 2 * (D.genus : ℝ)) * (x * x ^ n)) := h2.mul_left _
    simpa [pow_succ'] using h3
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hgeom
  have hn1 : 1 ≤ n + 1 := Nat.succ_pos n
  have hle_nat : (n + 1) * (D.placesOfDeg (n + 1)).card ≤ Fintype.card (D.GeomPt (n + 1)) := by
    rw [card_geomPt_eq_sum_places D (n + 1) hn1]
    exact Finset.single_le_sum (f := fun r => r * (D.placesOfDeg r).card)
      (fun _ _ => Nat.zero_le _) (Nat.mem_divisors.mpr ⟨dvd_refl _, by omega⟩)
  have hle_card : ((D.placesOfDeg (n + 1)).card : ℝ) ≤ (Fintype.card (D.GeomPt (n + 1)) : ℝ) := by
    have h1 : (D.placesOfDeg (n + 1)).card ≤ (n + 1) * (D.placesOfDeg (n + 1)).card :=
      Nat.le_mul_of_pos_left _ hn1
    exact_mod_cast le_trans h1 hle_nat
  have hcoarse := geomPt_card_coarse_upper D (n + 1) hn1
  have hpow : (D.q : ℝ) ^ (n + 1) * (D.q : ℝ) ^ (-(s * ((n + 1 : ℕ) : ℝ))) = x ^ (n + 1) := by
    rw [← Real.rpow_natCast (D.q : ℝ) (n + 1), ← Real.rpow_add hq_pos]
    rw [show x ^ (n + 1) = (D.q : ℝ) ^ ((1 - s) * ((n + 1 : ℕ) : ℝ)) by
      rw [← Real.rpow_mul_natCast (le_of_lt hq_pos)]]
    congr 1; ring
  have hmul : ((D.placesOfDeg (n + 1)).card : ℝ) * (D.q : ℝ) ^ (-(s * ((n + 1 : ℕ) : ℝ))) ≤
      ((2 + 2 * (D.genus : ℝ)) * (D.q : ℝ) ^ (n + 1)) * (D.q : ℝ) ^ (-(s * ((n + 1 : ℕ) : ℝ))) :=
    mul_le_mul_of_nonneg_right (le_trans hle_card hcoarse) (by positivity)
  calc ((D.placesOfDeg (n + 1)).card : ℝ) * (D.q : ℝ) ^ (-(s * ((n + 1 : ℕ) : ℝ)))
      ≤ (2 + 2 * (D.genus : ℝ)) * ((D.q : ℝ) ^ (n + 1) * (D.q : ℝ) ^ (-(s * ((n + 1 : ℕ) : ℝ)))) := by
        linarith
    _ = (2 + 2 * (D.genus : ℝ)) * x ^ (n + 1) := by rw [hpow]

lemma dirichletSeries_eq_tsum_deg (D : WeilPlaceData) (Ω : Set D.Place)
    [DecidablePred (· ∈ Ω)] (s : ℝ) (hs : 1 < s) :
    Summable (fun v : D.Place => if v ∈ Ω then (D.q : ℝ) ^ (-(s * (D.deg v : ℝ))) else 0) ∧
    dirichletSeries D Ω s =
      ∑' n : ℕ, (((D.placesOfDeg (n + 1)).filter (· ∈ Ω)).card : ℝ) *
        (D.q : ℝ) ^ (-(s * ((n + 1 : ℕ) : ℝ))) := by
  let f : D.Place → ℝ := fun v => if v ∈ Ω then (D.q : ℝ) ^ (-(s * (D.deg v : ℝ))) else 0
  let e : D.Place ≃ Σ n : ℕ, { v : D.Place // v ∈ D.placesOfDeg (n + 1) } :=
    { toFun := fun v => ⟨D.deg v - 1, ⟨v, (D.mem_placesOfDeg _ v).mpr (by have := D.deg_pos v; omega)⟩⟩
      invFun := fun p => p.2.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨n, ⟨v, hv⟩⟩ => by
        have hdv : D.deg v = n + 1 := (D.mem_placesOfDeg (n + 1) v).mp hv
        ext
        · simp [hdv]
        · simp }
  have hinner : ∀ n : ℕ,
      (∑' p : { v : D.Place // v ∈ D.placesOfDeg (n + 1) }, f p.1) =
        (((D.placesOfDeg (n + 1)).filter (· ∈ Ω)).card : ℝ) *
          (D.q : ℝ) ^ (-(s * ((n + 1 : ℕ) : ℝ))) := by
    intro n
    rw [tsum_fintype]
    have hsum : (∑ p : { v : D.Place // v ∈ D.placesOfDeg (n + 1) }, f p.1) =
        ∑ v ∈ D.placesOfDeg (n + 1), if v ∈ Ω then (D.q : ℝ) ^ (-(s * ((n + 1 : ℕ) : ℝ))) else 0 := by
      rw [← Finset.sum_attach (D.placesOfDeg (n + 1))]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hdv : D.deg p.1 = n + 1 := (D.mem_placesOfDeg (n + 1) p.1).mp p.2
      simp [f, hdv]
    rw [hsum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have houter_summ : Summable (fun n : ℕ =>
      (((D.placesOfDeg (n + 1)).filter (· ∈ Ω)).card : ℝ) *
        (D.q : ℝ) ^ (-(s * ((n + 1 : ℕ) : ℝ)))) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
      (summable_dirichlet_deg_term D s hs)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) (by positivity)
  have hsigma : Summable (fun p : Σ n : ℕ, { v : D.Place // v ∈ D.placesOfDeg (n + 1) } => f p.2.1) := by
    rw [summable_sigma_of_nonneg (fun p => by dsimp [f]; split_ifs <;> positivity)]
    refine ⟨fun n => (hasSum_fintype _).summable, ?_⟩
    have heq : (fun n : ℕ => ∑' p : { v : D.Place // v ∈ D.placesOfDeg (n + 1) }, f p.1) =
        (fun n : ℕ => (((D.placesOfDeg (n + 1)).filter (· ∈ Ω)).card : ℝ) *
          (D.q : ℝ) ^ (-(s * ((n + 1 : ℕ) : ℝ)))) := funext hinner
    rw [heq]
    exact houter_summ
  have hf_summ : Summable f := hsigma.comp_injective e.injective
  refine ⟨hf_summ, ?_⟩
  have hdir : dirichletSeries D Ω s = ∑' v : D.Place, f v := by
    unfold dirichletSeries
    congr 1; ext v; dsimp [f]; split_ifs <;> rfl
  rw [hdir, ← Equiv.tsum_eq e.symm]
  change (∑' p : Σ n : ℕ, { v : D.Place // v ∈ D.placesOfDeg (n + 1) }, f p.2.1) = _
  rw [hsigma.tsum_sigma' (fun n => (hasSum_fintype _).summable)]
  exact tsum_congr hinner

private lemma one_sub_pow_le_mul_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (d : ℕ) :
    1 - x ^ d ≤ (d : ℝ) * (1 - x) := by
  induction d with
  | zero => simp
  | succ k ih =>
    have h1 : 1 - x ^ (k + 1) = (1 - x ^ k) + x ^ k * (1 - x) := by ring
    have h2 : x ^ k ≤ 1 := pow_le_one₀ hx0 hx1
    have h3 : 0 ≤ 1 - x := by linarith
    push_cast
    nlinarith

/-- **Corollary 1.2(a) Real-Analytic Core:**
If `#{v : deg v = n, v ∉ Ω} ≥ c q^n / n` for all sufficiently large multiples `n` of
`d ≥ 1` (with `c > 0`), then `Ω` cannot have upper Dirichlet density one. -/
theorem not_upper_dirichlet_density_one_of_many_failures (D : WeilPlaceData) (Ω : Set D.Place)
    (c : ℝ) (d N₀ : ℕ) (hc : 0 < c) (hd : 1 ≤ d)
    (hmany : ∀ n ≥ N₀, d ∣ n →
      c * (D.q : ℝ) ^ n / (n : ℝ) ≤
        open Classical in (((D.placesOfDeg n).filter (fun v => v ∉ Ω)).card : ℝ)) :
    ¬ HasUpperDirichletDensityOne D Ω := by
  classical
  have hq2 : (2 : ℝ) ≤ (D.q : ℝ) := by exact_mod_cast D.hq
  have hq_pos : (0 : ℝ) < (D.q : ℝ) := by linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  let r₀ : ℝ := (D.q : ℝ) ^ (-(1 / 2 : ℝ))
  have hr₀_pos : 0 < r₀ := Real.rpow_pos_of_pos hq_pos _
  have hr₀_lt1 : r₀ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by norm_num)
  let C₁ : ℝ := (1 + 2 * (D.genus : ℝ)) * (1 / (1 - r₀))
  have hC₁_nonneg : 0 ≤ C₁ := by
    have : 0 < 1 - r₀ := by linarith
    positivity
  let K₀ : ℕ := max N₀ 1
  let C₂ : ℝ := Real.log (d : ℝ) + (K₀ : ℝ)
  -- For any s > 1, establish the upper bound on denominator and lower bound on failures.
  have hbounds : ∀ s : ℝ, 1 < s →
      let x := (D.q : ℝ) ^ (1 - s)
      let L := -Real.log (1 - x)
      0 < dirichletSeries D Set.univ s ∧
      dirichletSeries D Set.univ s ≤ L + C₁ ∧
      (c / (d : ℝ)) * (L - C₂) ≤ dirichletSeries D Ωᶜ s ∧
      dirichletSeries D Ω s + dirichletSeries D Ωᶜ s = dirichletSeries D Set.univ s := by
    intro s hs
    dsimp only
    let x : ℝ := (D.q : ℝ) ^ (1 - s)
    let L : ℝ := -Real.log (1 - x)
    have hx_pos : 0 < x := Real.rpow_pos_of_pos hq_pos _
    have hx_lt1 : x < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
    have hlog : HasSum (fun n : ℕ => x ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) L := by
      simpa [L] using Real.hasSum_pow_div_log_of_abs_lt_one (x := x)
        (by rw [abs_of_pos hx_pos]; exact hx_lt1)
    have huniv := dirichletSeries_eq_tsum_deg D Set.univ s hs
    have hOm := dirichletSeries_eq_tsum_deg D Ω s hs
    have hOmc := dirichletSeries_eq_tsum_deg D Ωᶜ s hs
    -- Sum split: dirichletSeries Ω + dirichletSeries Ωᶜ = dirichletSeries univ
    have hsplit : dirichletSeries D Ω s + dirichletSeries D Ωᶜ s = dirichletSeries D Set.univ s := by
      have hsum_add := hOm.1.tsum_add hOmc.1
      have heq_fn : (fun v : D.Place =>
          (if v ∈ Ω then (D.q : ℝ) ^ (-(s * (D.deg v : ℝ))) else 0) +
          (if v ∈ Ωᶜ then (D.q : ℝ) ^ (-(s * (D.deg v : ℝ))) else 0)) =
          (fun v : D.Place => if v ∈ (Set.univ : Set D.Place) then (D.q : ℝ) ^ (-(s * (D.deg v : ℝ))) else 0) := by
        ext v; by_cases hv : v ∈ Ω <;> simp [hv]
      have h1 : dirichletSeries D Ω s =
          ∑' v : D.Place, if v ∈ Ω then (D.q : ℝ) ^ (-(s * (D.deg v : ℝ))) else 0 := by
        unfold dirichletSeries; apply tsum_congr; intro v; by_cases hv : v ∈ Ω <;> simp [hv]
      have h2 : dirichletSeries D Ωᶜ s =
          ∑' v : D.Place, if v ∈ Ωᶜ then (D.q : ℝ) ^ (-(s * (D.deg v : ℝ))) else 0 := by
        unfold dirichletSeries; apply tsum_congr; intro v; by_cases hv : v ∈ Ωᶜ <;> simp [hv]
      have h3 : dirichletSeries D Set.univ s =
          ∑' v : D.Place, if v ∈ (Set.univ : Set D.Place) then (D.q : ℝ) ^ (-(s * (D.deg v : ℝ))) else 0 := by
        unfold dirichletSeries; apply tsum_congr; intro v; simp
      rw [h1, h2, h3, ← hsum_add, heq_fn]
    -- Denominator upper bound: dirichletSeries univ ≤ L + C₁
    have hdenom_le : dirichletSeries D Set.univ s ≤ L + C₁ := by
      rw [huniv.2]
      have hgeom_r₀ : HasSum (fun n : ℕ => (1 + 2 * (D.genus : ℝ)) * r₀ ^ n) C₁ := by
        have h0 := hasSum_geometric_of_lt_one (le_of_lt hr₀_pos) hr₀_lt1
        simpa [C₁, one_div] using h0.mul_left (1 + 2 * (D.genus : ℝ))
      have hcomb : HasSum (fun n : ℕ =>
          x ^ (n + 1) / ((n + 1 : ℕ) : ℝ) + (1 + 2 * (D.genus : ℝ)) * r₀ ^ n) (L + C₁) :=
        hlog.add hgeom_r₀
      rw [← hcomb.tsum_eq]
      have hsumm_lhs : Summable (fun n : ℕ =>
          (((D.placesOfDeg (n + 1)).filter (· ∈ (Set.univ : Set D.Place))).card : ℝ) *
            (D.q : ℝ) ^ (-(s * ((n + 1 : ℕ) : ℝ)))) := by
        simpa using summable_dirichlet_deg_term D s hs
      apply hsumm_lhs.tsum_le_tsum _ hcomb.summable
      intro n
      have hn1 : 1 ≤ n + 1 := Nat.succ_pos n
      have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hn1
      have hle_nat : (n + 1) * (D.placesOfDeg (n + 1)).card ≤ Fintype.card (D.GeomPt (n + 1)) := by
        rw [card_geomPt_eq_sum_places D (n + 1) hn1]
        exact Finset.single_le_sum (f := fun r => r * (D.placesOfDeg r).card)
          (fun _ _ => Nat.zero_le _) (Nat.mem_divisors.mpr ⟨dvd_refl _, by omega⟩)
      have hcard_le : ((D.placesOfDeg (n + 1)).card : ℝ) ≤
          ((D.q : ℝ) ^ (n + 1) + (1 + 2 * (D.genus : ℝ)) * (D.q : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2)) /
            ((n + 1 : ℕ) : ℝ) := by
        rw [le_div_iff₀ hn_pos]
        have h1 : ((D.placesOfDeg (n + 1)).card : ℝ) * ((n + 1 : ℕ) : ℝ) ≤
            (Fintype.card (D.GeomPt (n + 1)) : ℝ) := by
          have : (D.placesOfDeg (n + 1)).card * (n + 1) ≤ Fintype.card (D.GeomPt (n + 1)) := by
            simpa [mul_comm] using hle_nat
          exact_mod_cast this
        have h2 := geomPt_card_upper D (n + 1) hn1
        have hqhalf : (1 : ℝ) ≤ (D.q : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) :=
          Real.one_le_rpow (by linarith) (by positivity)
        linarith
      have hpow1 : (D.q : ℝ) ^ (n + 1) * (D.q : ℝ) ^ (-(s * ((n + 1 : ℕ) : ℝ))) = x ^ (n + 1) := by
        rw [← Real.rpow_natCast (D.q : ℝ) (n + 1), ← Real.rpow_add hq_pos]
        rw [show x ^ (n + 1) = (D.q : ℝ) ^ ((1 - s) * ((n + 1 : ℕ) : ℝ)) by
          rw [← Real.rpow_mul_natCast (le_of_lt hq_pos)]]
        congr 1; ring
      have hpow2 : (D.q : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) *
          (D.q : ℝ) ^ (-(s * ((n + 1 : ℕ) : ℝ))) ≤ r₀ ^ n := by
        rw [← Real.rpow_add hq_pos]
        rw [show r₀ ^ n = (D.q : ℝ) ^ ((-(1 / 2 : ℝ)) * (n : ℝ)) by
          rw [← Real.rpow_mul_natCast (le_of_lt hq_pos)]]
        apply Real.rpow_le_rpow_of_exponent_le (by linarith)
        push_cast; nlinarith
      have hfilter_eq : ((D.placesOfDeg (n + 1)).filter (· ∈ (Set.univ : Set D.Place))).card =
          (D.placesOfDeg (n + 1)).card := by simp
      rw [hfilter_eq]
      have hmul := mul_le_mul_of_nonneg_right hcard_le (by positivity : 0 ≤ (D.q : ℝ) ^ (-(s * ((n + 1 : ℕ) : ℝ))))
      have hdiv_ge1 : (1 + 2 * (D.genus : ℝ)) * (D.q : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) /
          ((n + 1 : ℕ) : ℝ) * (D.q : ℝ) ^ (-(s * ((n + 1 : ℕ) : ℝ))) ≤
          (1 + 2 * (D.genus : ℝ)) * r₀ ^ n := by
        have h1 : ((1 + 2 * (D.genus : ℝ)) * (D.q : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2)) / ((n + 1 : ℕ) : ℝ) ≤
            (1 + 2 * (D.genus : ℝ)) * (D.q : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) := by
          apply div_le_self (by positivity)
          exact_mod_cast hn1
        have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (D.q : ℝ) ^ (-(s * ((n + 1 : ℕ) : ℝ))))
        have h3 := mul_le_mul_of_nonneg_left hpow2 (by positivity : 0 ≤ 1 + 2 * (D.genus : ℝ))
        linarith
      calc ((D.placesOfDeg (n + 1)).card : ℝ) * (D.q : ℝ) ^ (-(s * ((n + 1 : ℕ) : ℝ)))
          ≤ ((D.q : ℝ) ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) * (D.q : ℝ) ^ (-(s * ((n + 1 : ℕ) : ℝ))) +
              ((1 + 2 * (D.genus : ℝ)) * (D.q : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) / ((n + 1 : ℕ) : ℝ)) *
                (D.q : ℝ) ^ (-(s * ((n + 1 : ℕ) : ℝ))) := by
            have : ((D.q : ℝ) ^ (n + 1) + (1 + 2 * (D.genus : ℝ)) * (D.q : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2)) /
                ((n + 1 : ℕ) : ℝ) * (D.q : ℝ) ^ (-(s * ((n + 1 : ℕ) : ℝ))) =
                ((D.q : ℝ) ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) * (D.q : ℝ) ^ (-(s * ((n + 1 : ℕ) : ℝ))) +
                ((1 + 2 * (D.genus : ℝ)) * (D.q : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) / ((n + 1 : ℕ) : ℝ)) *
                  (D.q : ℝ) ^ (-(s * ((n + 1 : ℕ) : ℝ))) := by ring
            linarith
        _ = x ^ (n + 1) / ((n + 1 : ℕ) : ℝ) +
              ((1 + 2 * (D.genus : ℝ)) * (D.q : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) / ((n + 1 : ℕ) : ℝ)) *
                (D.q : ℝ) ^ (-(s * ((n + 1 : ℕ) : ℝ))) := by
            rw [div_mul_eq_mul_div, hpow1]
        _ ≤ x ^ (n + 1) / ((n + 1 : ℕ) : ℝ) + (1 + 2 * (D.genus : ℝ)) * r₀ ^ n := by linarith
    -- Failure series lower bound: (c / d) * (L - C₂) ≤ dirichletSeries Ωᶜ s
    have hfail_ge : (c / (d : ℝ)) * (L - C₂) ≤ dirichletSeries D Ωᶜ s := by
      rw [hOmc.2]
      let xd : ℝ := x ^ d
      have hxd_pos : 0 < xd := pow_pos hx_pos d
      have hxd_lt1 : xd < 1 := pow_lt_one₀ (le_of_lt hx_pos) hx_lt1 (by omega)
      have hlogd : HasSum (fun k : ℕ => xd ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) (-Real.log (1 - xd)) := by
        simpa using Real.hasSum_pow_div_log_of_abs_lt_one (x := xd)
          (by rw [abs_of_pos hxd_pos]; exact hxd_lt1)
      have hlog_cmp : L - Real.log (d : ℝ) ≤ -Real.log (1 - xd) := by
        have h1 : 1 - xd ≤ (d : ℝ) * (1 - x) := one_sub_pow_le_mul_one_sub (le_of_lt hx_pos) (le_of_lt hx_lt1) d
        have h2 : Real.log (1 - xd) ≤ Real.log ((d : ℝ) * (1 - x)) :=
          Real.log_le_log (by linarith) h1
        rw [Real.log_mul (ne_of_gt hd_pos) (by linarith)] at h2
        dsimp only [L]; linarith
      -- Compare tail sum of (c/d) * xd^(k+1)/(k+1) for k ≥ K₀ against dirichletSeries Ωᶜ
      let tail : ℕ → ℝ := fun k =>
        if K₀ ≤ k then (c / (d : ℝ)) * (xd ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) else 0
      have hhead_le : (∑ k ∈ Finset.range K₀, xd ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) ≤ (K₀ : ℝ) := by
        calc (∑ k ∈ Finset.range K₀, xd ^ (k + 1) / ((k + 1 : ℕ) : ℝ))
            ≤ ∑ _k ∈ Finset.range K₀, (1 : ℝ) := by
              apply Finset.sum_le_sum; intro k _
              have hle1 : xd ^ (k + 1) ≤ 1 := pow_le_one₀ (le_of_lt hxd_pos) (le_of_lt hxd_lt1)
              have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
              exact (div_le_one (by linarith)).mpr (le_trans hle1 hk1)
          _ = (K₀ : ℝ) := by simp
      have htail_eq : ∑' k : ℕ, tail k =
          (c / (d : ℝ)) * (-Real.log (1 - xd) - ∑ k ∈ Finset.range K₀, xd ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) := by
        have hsumm_xd : Summable (fun k : ℕ => xd ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) := hlogd.summable
        have htsum_split := hsumm_xd.sum_add_tsum_nat_add K₀
        have htail_shift : ∑' k : ℕ, tail k =
            (c / (d : ℝ)) * ∑' k : ℕ, xd ^ (k + K₀ + 1) / (((k + K₀ + 1 : ℕ) : ℝ)) := by
          have h1 : Summable tail := by
            refine Summable.of_nonneg_of_le (fun k => by dsimp [tail]; split_ifs <;> positivity)
              (fun k => ?_) (hsumm_xd.mul_left (c / (d : ℝ)))
            dsimp [tail]; split_ifs
            · exact le_rfl
            · positivity
          rw [← h1.sum_add_tsum_nat_add K₀]
          have hzero : ∑ k ∈ Finset.range K₀, tail k = 0 := by
            apply Finset.sum_eq_zero; intro k hk
            have : ¬ K₀ ≤ k := by rw [Finset.mem_range] at hk; omega
            simp [tail, this]
          rw [hzero, zero_add, ← tsum_mul_left]
          apply tsum_congr; intro k
          have : K₀ ≤ k + K₀ := Nat.le_add_left K₀ k
          simp [tail, this]
        rw [htail_shift]
        congr 1
        have htsum_eq : ∑' k : ℕ, xd ^ (k + 1) / ((k + 1 : ℕ) : ℝ) = -Real.log (1 - xd) := hlogd.tsum_eq
        linarith
      have hlower_tail : (c / (d : ℝ)) * (L - C₂) ≤ ∑' k : ℕ, tail k := by
        rw [htail_eq]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        dsimp only [C₂]; linarith
      -- Now embed k ↦ (k + 1) * d - 1 into the degree sum for Ωᶜ.
      let idx : ℕ → ℕ := fun k => (k + 1) * d - 1
      have hidx_inj : Function.Injective idx := by
        intro k₁ k₂ heq
        have h1 : 1 ≤ (k₁ + 1) * d := Nat.mul_pos (Nat.succ_pos k₁) hd
        have h2 : 1 ≤ (k₂ + 1) * d := Nat.mul_pos (Nat.succ_pos k₂) hd
        have hmul : (k₁ + 1) * d = (k₂ + 1) * d := by dsimp [idx] at heq; omega
        have := Nat.eq_of_mul_eq_mul_right (by omega : 0 < d) hmul
        omega
      let g : ℕ → ℝ := fun n =>
        (((D.placesOfDeg (n + 1)).filter (· ∈ Ωᶜ)).card : ℝ) *
          (D.q : ℝ) ^ (-(s * ((n + 1 : ℕ) : ℝ)))
      have hg_summ : Summable g := by
        refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
          (summable_dirichlet_deg_term D s hs)
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) (by positivity)
      have htail_le_comp : ∀ k : ℕ, tail k ≤ g (idx k) := by
        intro k
        dsimp [tail]
        split_ifs with hk
        · have hpos_n : 1 ≤ (k + 1) * d := Nat.mul_pos (Nat.succ_pos k) hd
          have hidx_succ : idx k + 1 = (k + 1) * d := by dsimp [idx]; omega
          have hgeN₀ : N₀ ≤ (k + 1) * d := by
            have h1 : N₀ ≤ K₀ := le_max_left _ _
            have h2 : K₀ ≤ k + 1 := by omega
            have h3 : k + 1 ≤ (k + 1) * d := Nat.le_mul_of_pos_right _ hd
            omega
          have hm := hmany ((k + 1) * d) hgeN₀ (dvd_mul_left d (k + 1))
          have hfilt_eq : ((D.placesOfDeg ((k + 1) * d)).filter (fun v => v ∉ Ω)).card =
              ((D.placesOfDeg (idx k + 1)).filter (· ∈ Ωᶜ)).card := by
            rw [hidx_succ]; rfl
          have hpow_kd : (D.q : ℝ) ^ ((k + 1) * d) *
              (D.q : ℝ) ^ (-(s * (((k + 1) * d : ℕ) : ℝ))) = xd ^ (k + 1) := by
            rw [← Real.rpow_natCast (D.q : ℝ) ((k + 1) * d), ← Real.rpow_add hq_pos]
            have hxd_eq : xd ^ (k + 1) = (D.q : ℝ) ^ ((1 - s) * (((k + 1) * d : ℕ) : ℝ)) := by
              dsimp [xd]
              rw [← pow_mul, mul_comm d (k + 1), ← Real.rpow_mul_natCast (le_of_lt hq_pos)]
            rw [hxd_eq]; congr 1; ring
          have hmul := mul_le_mul_of_nonneg_right hm
            (by positivity : 0 ≤ (D.q : ℝ) ^ (-(s * (((k + 1) * d : ℕ) : ℝ))))
          have hlhs : c * (D.q : ℝ) ^ ((k + 1) * d) / (((k + 1) * d : ℕ) : ℝ) *
              (D.q : ℝ) ^ (-(s * (((k + 1) * d : ℕ) : ℝ))) =
              (c / (d : ℝ)) * (xd ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) := by
            have hcast : (((k + 1) * d : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) * (d : ℝ) := by push_cast; ring
            calc c * (D.q : ℝ) ^ ((k + 1) * d) / (((k + 1) * d : ℕ) : ℝ) *
                    (D.q : ℝ) ^ (-(s * (((k + 1) * d : ℕ) : ℝ)))
                = (c / (d : ℝ)) * (((D.q : ℝ) ^ ((k + 1) * d) *
                    (D.q : ℝ) ^ (-(s * (((k + 1) * d : ℕ) : ℝ)))) / ((k + 1 : ℕ) : ℝ)) := by
                  rw [hcast]; ring
              _ = (c / (d : ℝ)) * (xd ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) := by rw [hpow_kd]
          dsimp [g]
          rw [← hfilt_eq, hidx_succ]
          linarith
        · dsimp [g]; positivity
      let tailExt : ℕ → ℝ := Function.extend idx tail (0 : ℕ → ℝ)
      have htailExt_le : ∀ n : ℕ, tailExt n ≤ g n := by
        intro n
        by_cases hmem : ∃ k : ℕ, idx k = n
        · rcases hmem with ⟨k, rfl⟩
          rw [show tailExt (idx k) = tail k from hidx_inj.extend_apply tail (0 : ℕ → ℝ) k]
          exact htail_le_comp k
        · rw [show tailExt n = 0 from Function.extend_apply' tail (0 : ℕ → ℝ) n hmem]
          dsimp [g]; positivity
      have htailExt_nonneg : ∀ n : ℕ, 0 ≤ tailExt n := by
        intro n
        by_cases hmem : ∃ k : ℕ, idx k = n
        · rcases hmem with ⟨k, rfl⟩
          rw [show tailExt (idx k) = tail k from hidx_inj.extend_apply tail (0 : ℕ → ℝ) k]
          dsimp [tail]; split_ifs <;> positivity
        · rw [show tailExt n = 0 from Function.extend_apply' tail (0 : ℕ → ℝ) n hmem]
      have htailExt_summ : Summable tailExt :=
        Summable.of_nonneg_of_le htailExt_nonneg htailExt_le hg_summ
      have h1 : ∑' k : ℕ, tail k = ∑' n : ℕ, tailExt n :=
        (tsum_extend_zero hidx_inj tail).symm
      have h2 : ∑' n : ℕ, tailExt n ≤ ∑' n : ℕ, g n :=
        htailExt_summ.tsum_le_tsum htailExt_le hg_summ
      exact le_trans hlower_tail (by rw [h1]; exact h2)
    -- Denominator is strictly positive because some failure exists (for large n, c q^n / n > 0).
    have hdenom_pos : 0 < dirichletSeries D Set.univ s := by
      have h0 : 0 ≤ dirichletSeries D Ω s := by
        rw [hOm.2]; exact tsum_nonneg (fun _ => by positivity)
      have h1 : 0 < dirichletSeries D Ωᶜ s := by
        rw [hOmc.2]
        let n₀ : ℕ := (max N₀ 1) * d
        have hn₀_pos : 1 ≤ n₀ := Nat.mul_pos (lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)) hd
        have hm := hmany n₀ (le_trans (le_max_left _ _) (Nat.le_mul_of_pos_right _ hd))
          (dvd_mul_left d _)
        have hpos_card : (0 : ℝ) < (((D.placesOfDeg n₀).filter (· ∈ Ωᶜ)).card : ℝ) := by
          have hpos_lhs : (0 : ℝ) < c * (D.q : ℝ) ^ n₀ / (n₀ : ℝ) := by
            have : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr hn₀_pos
            positivity
          exact lt_of_lt_of_le hpos_lhs hm
        have hterm_pos : 0 < (((D.placesOfDeg (n₀ - 1 + 1)).filter (· ∈ Ωᶜ)).card : ℝ) *
            (D.q : ℝ) ^ (-(s * ((n₀ - 1 + 1 : ℕ) : ℝ))) := by
          have hsub : n₀ - 1 + 1 = n₀ := by omega
          rw [hsub]
          exact mul_pos hpos_card (Real.rpow_pos_of_pos hq_pos _)
        have hsumm_omc : Summable (fun n : ℕ =>
            (((D.placesOfDeg (n + 1)).filter (· ∈ Ωᶜ)).card : ℝ) *
              (D.q : ℝ) ^ (-(s * ((n + 1 : ℕ) : ℝ)))) := by
          refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
            (summable_dirichlet_deg_term D s hs)
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) (by positivity)
        exact lt_of_lt_of_le hterm_pos
          (Summable.le_tsum hsumm_omc (n₀ - 1) (fun _ _ => by positivity))
      linarith
    exact ⟨hdenom_pos, hdenom_le, hfail_ge, hsplit⟩
  -- Now contradict HasUpperDirichletDensityOne by picking δ > 0 so L is large on (1, 1 + δ).
  intro hdens
  let M : ℝ := max (2 * C₂ + C₁ + 1) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hexp_lt1 : Real.exp (-M) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1m_pos : 0 < 1 - Real.exp (-M) := by linarith
  have h1m_lt1 : 1 - Real.exp (-M) < 1 := by linarith [Real.exp_pos (-M)]
  have hlog_q_pos : 0 < Real.log (D.q : ℝ) := Real.log_pos (by linarith)
  let δ : ℝ := -Real.log (1 - Real.exp (-M)) / Real.log (D.q : ℝ)
  have hδ_pos : 0 < δ := by
    have hlog_neg : Real.log (1 - Real.exp (-M)) < 0 := Real.log_neg h1m_pos h1m_lt1
    exact div_pos (by linarith) hlog_q_pos
  let ε : ℝ := c / (4 * (d : ℝ))
  have hε_pos : 0 < ε := by positivity
  obtain ⟨s, hs1, hsδ, hratio⟩ := hdens ε hε_pos δ hδ_pos
  obtain ⟨hdenom_pos, hdenom_le, hfail_ge, hsplit⟩ := hbounds s hs1
  -- Show L ≥ M for s < 1 + δ.
  have hL_ge : M ≤ -Real.log (1 - (D.q : ℝ) ^ (1 - s)) := by
    have h1 : -(δ * Real.log (D.q : ℝ)) = Real.log (1 - Real.exp (-M)) := by
      dsimp only [δ]; field_simp
    have h2 : Real.log (1 - Real.exp (-M)) < (1 - s) * Real.log (D.q : ℝ) := by
      have : -δ < 1 - s := by linarith
      nlinarith
    have h3 : 1 - Real.exp (-M) < (D.q : ℝ) ^ (1 - s) := by
      rw [Real.rpow_def_of_pos hq_pos, mul_comm]
      calc 1 - Real.exp (-M) = Real.exp (Real.log (1 - Real.exp (-M))) := (Real.exp_log h1m_pos).symm
        _ < Real.exp ((1 - s) * Real.log (D.q : ℝ)) := Real.exp_lt_exp.mpr h2
    have h4 : 1 - (D.q : ℝ) ^ (1 - s) < Real.exp (-M) := by linarith
    have hx_lt1 : (D.q : ℝ) ^ (1 - s) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
    have h5 : Real.log (1 - (D.q : ℝ) ^ (1 - s)) < -M := by
      calc Real.log (1 - (D.q : ℝ) ^ (1 - s)) < Real.log (Real.exp (-M)) :=
            Real.log_lt_log (by linarith) h4
        _ = -M := Real.log_exp (-M)
    linarith
  let L : ℝ := -Real.log (1 - (D.q : ℝ) ^ (1 - s))
  have hL_ge_M : M ≤ L := hL_ge
  have h2C2 : 2 * C₂ + C₁ + 1 ≤ L := le_trans (le_max_left _ _) hL_ge_M
  have hL_half : (L + C₁) / 2 ≤ L - C₂ := by linarith
  have hfail_ratio : c / (2 * (d : ℝ)) ≤ dirichletSeries D Ωᶜ s / dirichletSeries D Set.univ s := by
    rw [le_div_iff₀ hdenom_pos]
    have h1 : (c / (2 * (d : ℝ))) * dirichletSeries D Set.univ s ≤ (c / (2 * (d : ℝ))) * (L + C₁) :=
      mul_le_mul_of_nonneg_left hdenom_le (by positivity)
    have h2 : (c / (2 * (d : ℝ))) * (L + C₁) = (c / (d : ℝ)) * ((L + C₁) / 2) := by ring
    have h3 : (c / (d : ℝ)) * ((L + C₁) / 2) ≤ (c / (d : ℝ)) * (L - C₂) :=
      mul_le_mul_of_nonneg_left hL_half (by positivity)
    linarith
  have hratio_eq : dirichletRatio D Ω s =
      1 - dirichletSeries D Ωᶜ s / dirichletSeries D Set.univ s := by
    unfold dirichletRatio
    have hne : dirichletSeries D Set.univ s ≠ 0 := ne_of_gt hdenom_pos
    field_simp [hne]
    linarith
  have hratio_le : dirichletRatio D Ω s ≤ 1 - c / (2 * (d : ℝ)) := by linarith
  have h1 : 1 - c / (4 * (d : ℝ)) ≤ 1 - c / (2 * (d : ℝ)) := le_trans hratio hratio_le
  have h2 : c / (2 * (d : ℝ)) = 2 * (c / (4 * (d : ℝ))) := by ring
  have hpos_cd : 0 < c / (4 * (d : ℝ)) := by positivity
  linarith

/-- Weil lower bound on `#(places of degree n)`: for all sufficiently large `n`,
`(D.placesOfDeg n).card ≥ (1 / 2) * q^n / n`. -/
theorem placesOfDeg_card_lower (D : WeilPlaceData) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      (1 / 2 : ℝ) * (D.q : ℝ) ^ n / (n : ℝ) ≤ ((D.placesOfDeg n).card : ℝ) := by
  have hq2 : (2 : ℝ) ≤ (D.q : ℝ) := by exact_mod_cast D.hq
  have hq_pos : (0 : ℝ) < (D.q : ℝ) := by linarith
  have htend : Filter.Tendsto (fun n : ℕ => ((1 / 2 : ℝ) ^ (n / 2))) Filter.atTop (nhds 0) := by
    have hsub : Filter.Tendsto (fun n : ℕ => n / 2) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro b; refine ⟨2 * b, fun n hn => by omega⟩
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp hsub
  have hC_pos : (0 : ℝ) < 4 + 6 * (D.genus : ℝ) := by positivity
  have hev := (htend.const_mul (4 + 6 * (D.genus : ℝ))).eventually
    (gt_mem_nhds (by norm_num : (4 + 6 * (D.genus : ℝ)) * 0 < (1 / 2 : ℝ)))
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨N₁, hN₁⟩
  refine ⟨max N₁ 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnN₁ : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hsmall : (4 + 6 * (D.genus : ℝ)) * (1 / 2 : ℝ) ^ (n / 2) < 1 / 2 := hN₁ n hnN₁
  have hweil_lo : (D.q : ℝ) ^ n + 1 - 2 * (D.genus : ℝ) * (D.q : ℝ) ^ ((n : ℝ) / 2) ≤
      (Fintype.card (D.GeomPt n) : ℝ) := by
    have h := (abs_le.mp (D.weil_bound n hn1)).1
    linarith
  have hgeom_up := smaller_deg_geom_bound D (fun _ => True) n hn1
  have hcard_univ : ((Finset.univ.filter (fun _ : D.GeomPt n => True)).card : ℝ) =
      (Fintype.card (D.GeomPt n) : ℝ) := by simp
  have hfilt_univ : (((D.placesOfDeg n).filter (fun _ => True)).card : ℝ) =
      ((D.placesOfDeg n).card : ℝ) := by simp
  rw [hcard_univ, hfilt_univ] at hgeom_up
  have hpow_ratio : (D.q : ℝ) ^ ((n : ℝ) / 2) ≤ (1 / 2 : ℝ) ^ (n / 2) * (D.q : ℝ) ^ n := by
    have hsplit : (D.q : ℝ) ^ n = (D.q : ℝ) ^ ((n : ℝ) / 2) * (D.q : ℝ) ^ ((n : ℝ) / 2) := by
      rw [← Real.rpow_add hq_pos, add_halves, Real.rpow_natCast]
    have hge : (2 : ℝ) ^ (n / 2) ≤ (D.q : ℝ) ^ ((n : ℝ) / 2) := by
      have h1 : (2 : ℝ) ^ (n / 2) ≤ (D.q : ℝ) ^ (n / 2) := pow_le_pow_left₀ (by norm_num) hq2 _
      have h2 : (D.q : ℝ) ^ (n / 2) ≤ (D.q : ℝ) ^ ((n : ℝ) / 2) := by
        rw [← Real.rpow_natCast (D.q : ℝ) (n / 2)]
        apply Real.rpow_le_rpow_of_exponent_le (by linarith)
        have : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
        have hreal : 2 * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
        linarith
      exact le_trans h1 h2
    have hpos_half : 0 < (D.q : ℝ) ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos hq_pos _
    have hinv : (1 : ℝ) ≤ (1 / 2 : ℝ) ^ (n / 2) * (D.q : ℝ) ^ ((n : ℝ) / 2) := by
      have : (1 / 2 : ℝ) ^ (n / 2) * (2 : ℝ) ^ (n / 2) = 1 := by rw [← mul_pow]; norm_num
      nlinarith [mul_le_mul_of_nonneg_left hge (by positivity : 0 ≤ (1 / 2 : ℝ) ^ (n / 2))]
    rw [hsplit]; nlinarith
  have hrem : (4 + 6 * (D.genus : ℝ)) * (D.q : ℝ) ^ ((n : ℝ) / 2) ≤ (1 / 2 : ℝ) * (D.q : ℝ) ^ n := by
    have h1 := mul_le_mul_of_nonneg_left hpow_ratio (le_of_lt hC_pos)
    have h2 : (4 + 6 * (D.genus : ℝ)) * ((1 / 2 : ℝ) ^ (n / 2) * (D.q : ℝ) ^ n) =
        ((4 + 6 * (D.genus : ℝ)) * (1 / 2 : ℝ) ^ (n / 2)) * (D.q : ℝ) ^ n := by ring
    have h3 : ((4 + 6 * (D.genus : ℝ)) * (1 / 2 : ℝ) ^ (n / 2)) * (D.q : ℝ) ^ n ≤
        (1 / 2 : ℝ) * (D.q : ℝ) ^ n :=
      mul_le_mul_of_nonneg_right (le_of_lt hsmall) (by positivity)
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  rw [div_le_iff₀ hn_pos]
  linarith

end PoonenVoloch.Proofs
