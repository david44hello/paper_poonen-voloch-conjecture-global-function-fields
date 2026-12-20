-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PoonenVoloch.Defs.ConstantDescent
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Section 3 Unconditional Core: Characteristic-`p` Binomial Taylor Coefficient and Formal Laurent Fixed Field

Proves `proposition_3_1_laurent_fixed_field` unconditionally from Mathlib:
1. Over any field `K` of prime characteristic `p`, `(Nat.choose (r * p^j) (p^j) : K) = (r : K)`,
   obtained directly from `(X + 1)^{r p^j} = (X^{p^j} + 1)^r` in `K[X]`.
2. Every nonconstant formal Laurent series `f : FormalLaurent K` attains a minimal `p`-adic
   valuation `j` among nonzero exponents with `f.coeff m ≠ 0`, and at every minimizer `m₀`
   the Taylor shift coefficient `laurentTaylorShiftCoeff p j f m₀` is nonzero.
3. Consequently, if all formal Taylor shift coefficients of `f` vanish at all orders, then
   `f` is constant (`∀ m ≠ 0, f.coeff m = 0`).
-/

public section

namespace PoonenVoloch.Proofs

private lemma choose_mul_prime_pow_charP {K : Type*} [Field K] {p : ℕ}
    (hp : Nat.Prime p) [CharP K p] (r j : ℕ) :
    ((Nat.choose (r * p ^ j) (p ^ j) : ℕ) : K) = (r : K) := by
  have hpow_pos : 0 < p ^ j := pow_pos hp.pos j
  by_cases hr0 : r = 0
  · subst hr0
    simp [Nat.choose_eq_zero_of_lt hpow_pos]
  · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
    have _ : Fact (Nat.Prime p) := ⟨hp⟩
    have hpoly : ((Polynomial.X + 1 : Polynomial K) ^ (r * p ^ j)) =
        ((Polynomial.X : Polynomial K) ^ (p ^ j) + 1) ^ r := by
      rw [mul_comm, pow_mul, add_pow_char_pow, one_pow]
    have hlhs : ((Polynomial.X + 1 : Polynomial K) ^ (r * p ^ j)).coeff (p ^ j) =
        ((Nat.choose (r * p ^ j) (p ^ j) : ℕ) : K) := by
      rw [add_pow]
      simp only [one_pow, mul_one, Polynomial.finsetSum_coeff, Polynomial.coeff_mul_natCast,
        Polynomial.coeff_X_pow]
      rw [Finset.sum_eq_single (p ^ j)]
      · simp
      · intro b _ hne
        simp [hne.symm]
      · intro hnot
        exfalso
        apply hnot
        rw [Finset.mem_range]
        have : p ^ j ≤ r * p ^ j := Nat.le_mul_of_pos_left (p ^ j) hr1
        omega
    have hrhs : (((Polynomial.X : Polynomial K) ^ (p ^ j) + 1) ^ r).coeff (p ^ j) = (r : K) := by
      rw [add_pow]
      simp only [one_pow, mul_one, ← pow_mul, Polynomial.finsetSum_coeff,
        Polynomial.coeff_mul_natCast, Polynomial.coeff_X_pow]
      rw [Finset.sum_eq_single 1]
      · simp [Nat.choose_one_right]
      · intro b _ hbne
        have hmul_ne : p ^ j * b ≠ p ^ j := by
          intro heq
          have : p ^ j * b = p ^ j * 1 := by simpa using heq
          exact hbne (Nat.eq_of_mul_eq_mul_left hpow_pos this)
        simp [hmul_ne.symm]
      · intro hnot
        exfalso
        apply hnot
        rw [Finset.mem_range]
        omega
    rw [← hlhs, hpoly, hrhs]

private lemma laurent_shift_ne_zero_of_fac_eq {K : Type*} [Field K] {p : ℕ}
    (hp : Nat.Prime p) [CharP K p] (f : FormalLaurent K) {j : ℕ} {m₀ : ℤ}
    (hm₀ : m₀ ≠ 0) (hcm₀ : f.coeff m₀ ≠ 0) (hfac : m₀.natAbs.factorization p = j) :
    laurentTaylorShiftCoeff p j f m₀ ≠ 0 := by
  unfold laurentTaylorShiftCoeff
  apply mul_ne_zero _ hcm₀
  intro hcast
  have hp_dvd_q : (p : ℤ) ∣ m₀ / ((p : ℤ) ^ j) := (CharP.intCast_eq_zero_iff K p _).mp hcast
  have hnat_ne : m₀.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hm₀
  have hpow_dvd_nat : p ^ j ∣ m₀.natAbs := by
    rw [← hfac]
    exact Nat.ordProj_dvd m₀.natAbs p
  have hpow_dvd_int : ((p : ℤ) ^ j) ∣ m₀ := by
    have : ((p ^ j : ℕ) : ℤ) ∣ m₀ := Int.natCast_dvd.mpr hpow_dvd_nat
    simpa using this
  have hsucc_dvd_int : ((p : ℤ) ^ (j + 1)) ∣ m₀ := by
    rcases hp_dvd_q with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hcancel := Int.ediv_mul_cancel hpow_dvd_int
    calc
      m₀ = (m₀ / ((p : ℤ) ^ j)) * ((p : ℤ) ^ j) := hcancel.symm
      _ = ((p : ℤ) * k) * ((p : ℤ) ^ j) := by rw [hk]
      _ = ((p : ℤ) ^ (j + 1)) * k := by
        rw [pow_succ']
        ring
  have hsucc_dvd_nat : p ^ (j + 1) ∣ m₀.natAbs := by
    have : ((p ^ (j + 1) : ℕ) : ℤ) ∣ m₀ := by simpa using hsucc_dvd_int
    exact Int.natCast_dvd.mp this
  have hle : j + 1 ≤ m₀.natAbs.factorization p :=
    (hp.pow_dvd_iff_le_factorization hnat_ne).mp hsucc_dvd_nat
  omega

private lemma unitOnePlusEps_pow_nat {K : Type*} [CommRing K] (n : ℕ) :
    ((unitOnePlusEps K ^ n : (DualNumber K)ˣ) : DualNumber K) =
      1 + (n : K) • DualNumber.eps := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Units.val_mul, ih]
    change (1 + (n : K) • DualNumber.eps) * (1 + DualNumber.eps) =
      1 + ((n + 1 : ℕ) : K) • DualNumber.eps
    ext
    · simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_one,
        TrivSqZeroExt.fst_smul, DualNumber.fst_eps, smul_zero, add_zero, mul_one]
    · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_one,
        TrivSqZeroExt.fst_smul, DualNumber.fst_eps, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_one,
        TrivSqZeroExt.snd_smul, DualNumber.snd_eps, smul_eq_mul, mul_zero, mul_one,
        zero_add, add_zero, Nat.cast_add, Nat.cast_one, MulOpposite.op_one, one_smul]
      ring

private lemma unitOnePlusEps_inv_pow_nat {K : Type*} [CommRing K] (n : ℕ) :
    (((unitOnePlusEps K)⁻¹ ^ n : (DualNumber K)ˣ) : DualNumber K) =
      1 - (n : K) • DualNumber.eps := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Units.val_mul, ih]
    change (1 - (n : K) • DualNumber.eps) * (1 - DualNumber.eps) =
      1 - ((n + 1 : ℕ) : K) • DualNumber.eps
    ext
    · simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_one,
        TrivSqZeroExt.fst_smul, DualNumber.fst_eps, smul_zero, sub_zero, mul_one]
    · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_one,
        TrivSqZeroExt.fst_smul, DualNumber.fst_eps, TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_one,
        TrivSqZeroExt.snd_smul, DualNumber.snd_eps, smul_eq_mul, mul_zero, mul_one,
        zero_sub, sub_zero, Nat.cast_add, Nat.cast_one, MulOpposite.op_one, one_smul]
      ring

private lemma unitOnePlusEps_zpow_snd {K : Type*} [CommRing K] (r : ℤ) :
    ((unitOnePlusEps K ^ r : (DualNumber K)ˣ) : DualNumber K).snd = (r : K) := by
  cases r with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, unitOnePlusEps_pow_nat]
    simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_one, TrivSqZeroExt.snd_smul,
      DualNumber.snd_eps, smul_eq_mul, mul_one, zero_add, Int.cast_natCast]
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow, unitOnePlusEps_inv_pow_nat]
    simp only [TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_one, TrivSqZeroExt.snd_smul,
      DualNumber.snd_eps, smul_eq_mul, mul_one, zero_sub, Int.cast_negSucc]

theorem proposition_3_1_laurent_fixed_field {K : Type*} [Field K] {p : ℕ}
    (hp : Nat.Prime p) [CharP K p] :
    (∀ r j : ℕ, ((Nat.choose (r * p ^ j) (p ^ j) : ℕ) : K) = (r : K)) ∧
    (∀ r : ℤ, ((unitOnePlusEps K ^ r : (DualNumber K)ˣ) : DualNumber K).snd = (r : K)) ∧
    (∀ f : FormalLaurent K, f.IsNonconstant →
      ∃ j : ℕ,
        (∃ m₀ : ℤ, m₀ ≠ 0 ∧ f.coeff m₀ ≠ 0 ∧ m₀.natAbs.factorization p = j) ∧
        (∀ m : ℤ, m ≠ 0 → f.coeff m ≠ 0 → j ≤ m.natAbs.factorization p) ∧
        (∀ m₀ : ℤ, m₀ ≠ 0 → f.coeff m₀ ≠ 0 → m₀.natAbs.factorization p = j →
          laurentTaylorShiftCoeff p j f m₀ ≠ 0)) ∧
    (∀ f : FormalLaurent K,
      (∀ (j : ℕ) (m : ℤ), m ≠ 0 → ((p ^ j : ℕ) : ℤ) ∣ m → laurentTaylorShiftCoeff p j f m = 0) →
      ∀ m : ℤ, m ≠ 0 → f.coeff m = 0) := by
  classical
  have hpart2 : ∀ f : FormalLaurent K, f.IsNonconstant →
      ∃ j : ℕ,
        (∃ m₀ : ℤ, m₀ ≠ 0 ∧ f.coeff m₀ ≠ 0 ∧ m₀.natAbs.factorization p = j) ∧
        (∀ m : ℤ, m ≠ 0 → f.coeff m ≠ 0 → j ≤ m.natAbs.factorization p) ∧
        (∀ m₀ : ℤ, m₀ ≠ 0 → f.coeff m₀ ≠ 0 → m₀.natAbs.factorization p = j →
          laurentTaylorShiftCoeff p j f m₀ ≠ 0) := by
    intro f hf
    have hEx : ∃ j : ℕ, ∃ m : ℤ, m ≠ 0 ∧ f.coeff m ≠ 0 ∧ m.natAbs.factorization p = j := by
      rcases hf with ⟨m, hm, hcm⟩
      exact ⟨m.natAbs.factorization p, m, hm, hcm, rfl⟩
    let j := Nat.find hEx
    refine ⟨j, Nat.find_spec hEx, ?_, ?_⟩
    · intro m hm hcm
      exact Nat.find_min' hEx ⟨m, hm, hcm, rfl⟩
    · intro m₀ hm₀ hcm₀ hfac
      exact laurent_shift_ne_zero_of_fac_eq hp f hm₀ hcm₀ hfac
  refine ⟨choose_mul_prime_pow_charP hp, unitOnePlusEps_zpow_snd, hpart2, ?_⟩
  intro f hall m hm
  by_contra hcm
  obtain ⟨j, ⟨m₀, hm₀, hcm₀, hfac⟩, _, hne⟩ := hpart2 f ⟨m, hm, hcm⟩
  have hpow_dvd_nat : p ^ j ∣ m₀.natAbs := by
    rw [← hfac]
    exact Nat.ordProj_dvd m₀.natAbs p
  have hpow_dvd_int : ((p ^ j : ℕ) : ℤ) ∣ m₀ := Int.natCast_dvd.mpr hpow_dvd_nat
  exact hne m₀ hm₀ hcm₀ hfac (hall j m₀ hm₀ hpow_dvd_int)

end PoonenVoloch.Proofs
