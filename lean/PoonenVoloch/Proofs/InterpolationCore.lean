-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PoonenVoloch.Defs.Interpolation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Section 2 Unconditional Cores: Power-Subfield Stabilization and Euclidean Torus Pigeonhole

Proves unconditionally from Mathlib:
1. `lemma_2_1_power_subfield_stabilization` (Section 2.1):
   rank stabilization over decreasing power subfields `M^{q^a}` with `⋂_a M^{q^a} = k`,
   and simultaneous Frobenius-exponent nonvanishing `∑_j c_α j * (g_α j)^{q^a} ≠ 0`.
2. `lemma_2_1_torus_pigeonhole` (Section 2.2):
   explicit grid covering of the Euclidean torus `V / Λ` and pigeonhole construction of
   small-norm difference vectors `α_j`.
-/

public section

namespace PoonenVoloch.Proofs

section PowerSubfield

private def powerSubfield {M : Type} [Field M] (S : PowerSubfieldSpec M) (a : ℕ) : Subfield M :=
  letI : CharP M S.p := S.charP
  haveI : Fact (Nat.Prime S.p) := ⟨S.hp⟩
  (iterateFrobenius M S.p (S.r * a)).fieldRange

private lemma mem_powerSubfield_iff {M : Type} [Field M] (S : PowerSubfieldSpec M) (a : ℕ) (x : M) :
    x ∈ powerSubfield S a ↔ ∃ y : M, y ^ ((S.p ^ S.r) ^ a) = x := by
  let _ : CharP M S.p := S.charP
  have _ : Fact (Nat.Prime S.p) := ⟨S.hp⟩
  change x ∈ (iterateFrobenius M S.p (S.r * a)).fieldRange ↔ _
  simp only [RingHom.mem_fieldRange, iterateFrobenius_def, pow_mul]

private lemma powerSubfield_antitone {M : Type} [Field M] (S : PowerSubfieldSpec M)
    {a b : ℕ} (hab : a ≤ b) : powerSubfield S b ≤ powerSubfield S a := by
  intro x hx
  rw [mem_powerSubfield_iff] at hx ⊢
  rcases hx with ⟨y, rfl⟩
  refine ⟨y ^ ((S.p ^ S.r) ^ (b - a)), ?_⟩
  rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hab]

private lemma mem_k_of_eventually_powerSubfield {M : Type} [Field M] (S : PowerSubfieldSpec M)
    (a₀ : ℕ) {x : M} (hx : ∀ a ≥ a₀, x ∈ powerSubfield S a) : x ∈ S.k := by
  apply S.inter_eq
  intro a
  have hmem : x ∈ powerSubfield S a :=
    powerSubfield_antitone S (le_max_left a a₀) (hx (max a a₀) (le_max_right a a₀))
  exact (mem_powerSubfield_iff S a x).mp hmem

private lemma linearIndependent_of_le_subfield {M : Type} [Field M] {K₁ K₂ : Subfield M}
    (hK : K₁ ≤ K₂) {ι : Type*} [Fintype ι] {v : ι → M}
    (hv : LinearIndependent K₂ v) : LinearIndependent K₁ v := by
  rw [Fintype.linearIndependent_iff] at hv ⊢
  intro g hg i
  let g' : ι → K₂ := fun j => ⟨(g j : M), hK (g j).2⟩
  have hg' : ∑ j, g' j • v j = 0 := hg
  have h0 : g' i = 0 := hv g' hg' i
  exact Subtype.ext (show (g i : M) = 0 from congrArg Subtype.val h0)

private lemma sum_insert_subtype {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    {s : Finset α} {j : α} (hj : j ∉ s) (f : ↥(insert j s) → β) :
    ∑ i : ↥(insert j s), f i =
      f ⟨j, Finset.mem_insert_self j s⟩ + ∑ i : ↥s, f ⟨i.1, Finset.mem_insert_of_mem i.2⟩ := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨j, Finset.mem_insert_self j s⟩)]
  congr 1
  refine Finset.sum_bij (fun (i : ↥(insert j s)) (hi : i ∈ Finset.univ.erase ⟨j, Finset.mem_insert_self j s⟩) =>
      ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left (fun heq => (Finset.mem_erase.mp hi).1 (Subtype.ext heq))⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun a _ b _ h => by
      have hval : a.1 = b.1 := congrArg (fun x : ↥s => x.1) h
      exact Subtype.ext hval)
    (fun b _ => ⟨⟨b.1, Finset.mem_insert_of_mem b.2⟩,
      Finset.mem_erase.mpr ⟨fun heq => by
        have hval : b.1 = j := congrArg (fun x : ↥(insert j s) => x.1) heq
        exact hj (hval ▸ b.2), Finset.mem_univ _⟩,
      Subtype.ext rfl⟩)
    (fun _ _ => rfl)

private lemma power_subfield_stabilization_single {M : Type} [Field M] (S : PowerSubfieldSpec M)
    (t : ℕ) (v : Fin t → M) (hv : LinearIndependent S.k v) :
    ∃ a₀ : ℕ, ∀ a ≥ a₀, ∀ c : Fin t → M,
      (∑ i : Fin t, (c i) ^ ((S.p ^ S.r) ^ a) * v i) = 0 → ∀ i : Fin t, c i = 0 := by
  classical
  let P : ℕ → Prop := fun m =>
    ∃ (a : ℕ) (I : Finset (Fin t)), I.card = m ∧
      LinearIndependent (powerSubfield S a) (fun i : I => v i)
  have hP0 : P 0 := ⟨0, ∅, Finset.card_empty, by
    rw [Fintype.linearIndependent_iff]
    intro g _ i
    exact False.elim (Finset.notMem_empty i.1 i.2)⟩
  have hPbd : ∀ m, P m → m ≤ t := by
    rintro m ⟨_, I, rfl, _⟩
    exact (Finset.card_le_univ I).trans_eq (Fintype.card_fin t)
  let Q : ℕ → Prop := fun d => d ≤ t ∧ P (t - d)
  have hQex : ∃ d, Q d := ⟨t, le_refl t, by simpa using hP0⟩
  let d₀ := Nat.find hQex
  have hd₀_spec : Q d₀ := Nat.find_spec hQex
  have hd₀_le : d₀ ≤ t := hd₀_spec.1
  obtain ⟨a₀, I₀, hI₀card, hI₀ind⟩ := hd₀_spec.2
  have hI₀max : ∀ (a : ℕ) (I : Finset (Fin t)),
      LinearIndependent (powerSubfield S a) (fun i : I => v i) → I.card ≤ I₀.card := by
    intro a I hI
    have hle_t : I.card ≤ t := (Finset.card_le_univ I).trans_eq (Fintype.card_fin t)
    have hQ : Q (t - I.card) := ⟨Nat.sub_le t I.card, by
      rw [Nat.sub_sub_self hle_t]
      exact ⟨a, I, rfl, hI⟩⟩
    have hmin : d₀ ≤ t - I.card := Nat.find_min' hQex hQ
    omega
  have hI₀univ : I₀ = Finset.univ := by
    by_contra hne
    have hss : I₀ ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr hne
    obtain ⟨j, _, hj⟩ := Finset.exists_of_ssubset hss
    let I₁ : Finset (Fin t) := insert j I₀
    have hI₁card : I₁.card = I₀.card + 1 := Finset.card_insert_of_notMem hj
    have hex_comb : ∀ a ≥ a₀, ∃ d : I₀ → powerSubfield S a,
        v j = ∑ i : I₀, (d i : M) * v i := by
      intro a ha
      have hnot : ¬ LinearIndependent (powerSubfield S a) (fun i : I₁ => v i) := by
        intro hind
        have hle := hI₀max a I₁ hind
        omega
      rw [Fintype.linearIndependent_iff] at hnot
      push Not at hnot
      obtain ⟨g, hsum, k₀, hk₀⟩ := hnot
      have hjI₁ : j ∈ I₁ := Finset.mem_insert_self j I₀
      have hgj : g ⟨j, hjI₁⟩ ≠ 0 := by
        intro hgj0
        have hI₀a : LinearIndependent (powerSubfield S a) (fun i : I₀ => v i) :=
          linearIndependent_of_le_subfield (powerSubfield_antitone S ha) hI₀ind
        rw [Fintype.linearIndependent_iff] at hI₀a
        let g₀ : I₀ → powerSubfield S a := fun i => g ⟨i.1, Finset.mem_insert_of_mem i.2⟩
        have hsum0 : ∑ i : I₀, g₀ i • v i.1 = 0 := by
          have hsplit : ∑ i : I₁, g i • v i.1 =
              g ⟨j, hjI₁⟩ • v j + ∑ i : I₀, g₀ i • v i.1 :=
            sum_insert_subtype hj (fun i => g i • v i.1)
          rw [hsplit, hgj0, zero_smul, zero_add] at hsum
          exact hsum
        have hall0 := hI₀a g₀ hsum0
        by_cases hkj : k₀.1 = j
        · apply hk₀
          have : k₀ = ⟨j, hjI₁⟩ := Subtype.ext hkj
          rw [this]
          exact hgj0
        · have hkI₀ : k₀.1 ∈ I₀ := (Finset.mem_insert.mp k₀.2).resolve_left hkj
          exact hk₀ (hall0 ⟨k₀.1, hkI₀⟩)
      have hsplit : ∑ i : I₁, (g i : M) * v i.1 =
          (g ⟨j, hjI₁⟩ : M) * v j + ∑ i : I₀, (g ⟨i.1, Finset.mem_insert_of_mem i.2⟩ : M) * v i.1 :=
        sum_insert_subtype hj (fun i => (g i : M) * v i.1)
      have hsumM : ∑ i : I₁, (g i : M) * v i.1 = 0 := hsum
      rw [hsplit] at hsumM
      refine ⟨fun i => -(g ⟨j, hjI₁⟩)⁻¹ * g ⟨i.1, Finset.mem_insert_of_mem i.2⟩, ?_⟩
      have hgjM : (g ⟨j, hjI₁⟩ : M) ≠ 0 := by
        intro h
        exact hgj (Subtype.ext h)
      have hvj : (g ⟨j, hjI₁⟩ : M) * v j =
          -(∑ i : I₀, (g ⟨i.1, Finset.mem_insert_of_mem i.2⟩ : M) * v i.1) :=
        eq_neg_of_add_eq_zero_left hsumM
      calc
        v j = (g ⟨j, hjI₁⟩ : M)⁻¹ * ((g ⟨j, hjI₁⟩ : M) * v j) := by
          rw [inv_mul_cancel_left₀ hgjM]
        _ = (g ⟨j, hjI₁⟩ : M)⁻¹ * (-(∑ i : I₀, (g ⟨i.1, Finset.mem_insert_of_mem i.2⟩ : M) * v i.1)) := by
          rw [hvj]
        _ = ∑ i : I₀, (-(g ⟨j, hjI₁⟩ : M)⁻¹ * (g ⟨i.1, Finset.mem_insert_of_mem i.2⟩ : M)) * v i.1 := by
          rw [mul_neg, ← neg_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          ring
        _ = ∑ i : I₀, ((-(g ⟨j, hjI₁⟩)⁻¹ * g ⟨i.1, Finset.mem_insert_of_mem i.2⟩ : powerSubfield S a) : M) * v i.1 := by
          rfl
    obtain ⟨d₀, hd₀⟩ := hex_comb a₀ (le_refl a₀)
    have hd₀_k : ∀ i : I₀, (d₀ i : M) ∈ S.k := by
      intro i
      apply mem_k_of_eventually_powerSubfield S a₀
      intro a ha
      obtain ⟨dₐ, hdₐ⟩ := hex_comb a ha
      have hdiff : ∑ u : I₀,
          (d₀ u - ⟨(dₐ u : M), powerSubfield_antitone S ha (dₐ u).2⟩ : powerSubfield S a₀) • v u.1 = 0 := by
        change ∑ u : I₀, ((d₀ u : M) - (dₐ u : M)) * v u.1 = 0
        simp_rw [sub_mul, Finset.sum_sub_distrib]
        rw [← hd₀, ← hdₐ, sub_self]
      have hzero := (Fintype.linearIndependent_iff.mp hI₀ind) _ hdiff i
      have heq : (d₀ i : M) = (dₐ i : M) := sub_eq_zero.mp (congrArg Subtype.val hzero)
      rw [heq]
      exact (dₐ i).2
    let coeff : Fin t → S.k := fun u =>
      if hu : u = j then (1 : S.k)
      else if hI : u ∈ I₀ then -⟨(d₀ ⟨u, hI⟩ : M), hd₀_k ⟨u, hI⟩⟩
      else 0
    have hcoeff_sum : ∑ u : Fin t, coeff u • v u = 0 := by
      change ∑ u : Fin t, (coeff u : M) * v u = 0
      have h1 : ∑ u : Fin t, (coeff u : M) * v u =
          (coeff j : M) * v j + ∑ u ∈ Finset.univ.erase j, (coeff u : M) * v u := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      rw [h1]
      have hcj : (coeff j : M) = 1 := by simp [coeff]
      rw [hcj, one_mul]
      have hI₀sub : I₀ ⊆ Finset.univ.erase j := by
        intro u hu
        exact Finset.mem_erase.mpr ⟨fun h => hj (h ▸ hu), Finset.mem_univ u⟩
      have h2 : ∑ u ∈ Finset.univ.erase j, (coeff u : M) * v u =
          ∑ u ∈ I₀, (coeff u : M) * v u := by
        symm
        apply Finset.sum_subset hI₀sub
        intro u hu huI₀
        have hne : u ≠ j := (Finset.mem_erase.mp hu).1
        simp [coeff, hne, huI₀]
      rw [h2, ← Finset.sum_coe_sort I₀]
      have h3 : ∑ u : I₀, (coeff u.1 : M) * v u.1 = -(∑ u : I₀, (d₀ u : M) * v u.1) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        have hne : u.1 ≠ j := fun h => hj (h ▸ u.2)
        simp [coeff, hne, u.2]
      rw [h3, ← hd₀, add_neg_cancel]
    have hcj0 : coeff j = 0 := (Fintype.linearIndependent_iff.mp hv) coeff hcoeff_sum j
    simp [coeff] at hcj0
  refine ⟨a₀, ?_⟩
  intro a ha c hsum i
  have hI₀a : LinearIndependent (powerSubfield S a) (fun u : I₀ => v u.1) :=
    linearIndependent_of_le_subfield (powerSubfield_antitone S ha) hI₀ind
  let c' : I₀ → powerSubfield S a := fun u =>
    ⟨(c u.1) ^ ((S.p ^ S.r) ^ a), (mem_powerSubfield_iff S a _).mpr ⟨c u.1, rfl⟩⟩
  have hsum' : ∑ u : I₀, c' u • v u.1 = 0 := by
    change ∑ u : I₀, (c u.1) ^ ((S.p ^ S.r) ^ a) * v u.1 = 0
    rw [Finset.sum_coe_sort I₀ (fun u => (c u) ^ ((S.p ^ S.r) ^ a) * v u), hI₀univ]
    exact hsum
  have hiI₀ : i ∈ I₀ := hI₀univ ▸ Finset.mem_univ i
  have h0 := (Fintype.linearIndependent_iff.mp hI₀a) c' hsum' ⟨i, hiI₀⟩
  have hpow0 : (c i) ^ ((S.p ^ S.r) ^ a) = 0 := congrArg Subtype.val h0
  exact eq_zero_of_pow_eq_zero hpow0

private lemma k_fixed_pow {M : Type} [Field M] (S : PowerSubfieldSpec M) (a : ℕ)
    {x : M} (hx : x ∈ S.k) : x ^ ((S.p ^ S.r) ^ a) = x := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ, pow_mul, ih, S.k_fixed_q x hx]

private lemma frobenius_nonvanishing_single {M : Type} [Field M] (S : PowerSubfieldSpec M)
    (t : ℕ) (g : Fin t → M) (hg : LinearIndependent S.k g)
    (c : Fin t → M) (hc : ∃ j : Fin t, c j ≠ 0) :
    ∃ a₀ : ℕ, ∀ a ≥ a₀, (∑ j : Fin t, c j * (g j) ^ ((S.p ^ S.r) ^ a)) ≠ 0 := by
  classical
  let _ : CharP M S.p := S.charP
  have _ : Fact (Nat.Prime S.p) := ⟨S.hp⟩
  let P : ℕ → Prop := fun m =>
    ∃ I : Finset (Fin t), I.card = m ∧ LinearIndependent S.k (fun i : I => c i)
  have hP0 : P 0 := ⟨∅, Finset.card_empty, by
    rw [Fintype.linearIndependent_iff]
    intro x _ i
    exact False.elim (Finset.notMem_empty i.1 i.2)⟩
  let Q : ℕ → Prop := fun d => d ≤ t ∧ P (t - d)
  have hQex : ∃ d, Q d := ⟨t, le_refl t, by simpa using hP0⟩
  let d₀ := Nat.find hQex
  have hd₀_spec : Q d₀ := Nat.find_spec hQex
  have hd₀_le : d₀ ≤ t := hd₀_spec.1
  obtain ⟨I₀, hI₀card, hI₀ind⟩ := hd₀_spec.2
  have hI₀max : ∀ I : Finset (Fin t), LinearIndependent S.k (fun i : I => c i) → I.card ≤ I₀.card := by
    intro I hI
    have hle_t : I.card ≤ t := (Finset.card_le_univ I).trans_eq (Fintype.card_fin t)
    have hQ : Q (t - I.card) := ⟨Nat.sub_le t I.card, by
      rw [Nat.sub_sub_self hle_t]
      exact ⟨I, rfl, hI⟩⟩
    have hmin : d₀ ≤ t - I.card := Nat.find_min' hQex hQ
    omega
  have hex_alpha : ∀ j : Fin t, ∃ α : I₀ → S.k, c j = ∑ i : I₀, (α i : M) * c i.1 := by
    intro j
    by_cases hj : j ∈ I₀
    · refine ⟨fun i => if i.1 = j then 1 else 0, ?_⟩
      symm
      have hcongr : ∑ i : I₀, (((if i.1 = j then (1 : S.k) else 0) : S.k) : M) * c i.1 =
          ∑ i : I₀, if i = ⟨j, hj⟩ then c i.1 else 0 := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        by_cases h : i.1 = j
        · have hi : i = ⟨j, hj⟩ := Subtype.ext h
          simp [hi]
        · have hi : i ≠ ⟨j, hj⟩ := fun heq => h (congrArg Subtype.val heq)
          simp [h, hi]
      rw [hcongr, Finset.sum_ite_eq']
      simp
    · let I₁ : Finset (Fin t) := insert j I₀
      have hI₁card : I₁.card = I₀.card + 1 := Finset.card_insert_of_notMem hj
      have hnot : ¬ LinearIndependent S.k (fun i : I₁ => c i.1) := by
        intro hind
        have hle := hI₀max I₁ hind
        omega
      rw [Fintype.linearIndependent_iff] at hnot
      push Not at hnot
      obtain ⟨β, hsum, k₀, hk₀⟩ := hnot
      have hjI₁ : j ∈ I₁ := Finset.mem_insert_self j I₀
      have hβj : β ⟨j, hjI₁⟩ ≠ 0 := by
        intro hβj0
        let β₀ : I₀ → S.k := fun i => β ⟨i.1, Finset.mem_insert_of_mem i.2⟩
        have hsum0 : ∑ i : I₀, β₀ i • c i.1 = 0 := by
          have hsplit : ∑ i : I₁, β i • c i.1 =
              β ⟨j, hjI₁⟩ • c j + ∑ i : I₀, β₀ i • c i.1 :=
            sum_insert_subtype hj (fun i => β i • c i.1)
          rw [hsplit, hβj0, zero_smul, zero_add] at hsum
          exact hsum
        have hall0 := (Fintype.linearIndependent_iff.mp hI₀ind) β₀ hsum0
        by_cases hkj : k₀.1 = j
        · exact hk₀ ((Subtype.ext hkj : k₀ = ⟨j, hjI₁⟩) ▸ hβj0)
        · exact hk₀ (hall0 ⟨k₀.1, (Finset.mem_insert.mp k₀.2).resolve_left hkj⟩)
      have hsplit : ∑ i : I₁, (β i : M) * c i.1 =
          (β ⟨j, hjI₁⟩ : M) * c j + ∑ i : I₀, (β ⟨i.1, Finset.mem_insert_of_mem i.2⟩ : M) * c i.1 :=
        sum_insert_subtype hj (fun i => (β i : M) * c i.1)
      have hsumM : ∑ i : I₁, (β i : M) * c i.1 = 0 := hsum
      rw [hsplit] at hsumM
      have hβjM : (β ⟨j, hjI₁⟩ : M) ≠ 0 := fun h => hβj (Subtype.ext h)
      refine ⟨fun i => -(β ⟨j, hjI₁⟩)⁻¹ * β ⟨i.1, Finset.mem_insert_of_mem i.2⟩, ?_⟩
      have hcj : (β ⟨j, hjI₁⟩ : M) * c j =
          -(∑ i : I₀, (β ⟨i.1, Finset.mem_insert_of_mem i.2⟩ : M) * c i.1) :=
        eq_neg_of_add_eq_zero_left hsumM
      calc
        c j = (β ⟨j, hjI₁⟩ : M)⁻¹ * ((β ⟨j, hjI₁⟩ : M) * c j) := by
          rw [inv_mul_cancel_left₀ hβjM]
        _ = (β ⟨j, hjI₁⟩ : M)⁻¹ * (-(∑ i : I₀, (β ⟨i.1, Finset.mem_insert_of_mem i.2⟩ : M) * c i.1)) := by
          rw [hcj]
        _ = ∑ i : I₀, (-(β ⟨j, hjI₁⟩ : M)⁻¹ * (β ⟨i.1, Finset.mem_insert_of_mem i.2⟩ : M)) * c i.1 := by
          rw [mul_neg, ← neg_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          ring
        _ = ∑ i : I₀, ((-(β ⟨j, hjI₁⟩)⁻¹ * β ⟨i.1, Finset.mem_insert_of_mem i.2⟩ : S.k) : M) * c i.1 := by
          rfl
  choose α hα using hex_alpha
  let e : I₀ ≃ Fin I₀.card := I₀.equivFin
  let v : Fin I₀.card → M := fun u => c (e.symm u).1
  have hv : LinearIndependent S.k v := by
    rw [Fintype.linearIndependent_iff] at hI₀ind ⊢
    intro coeff hsum u
    have hsum' : ∑ i : I₀, coeff (e i) • c i.1 = 0 := by
      rw [← Equiv.sum_comp e.symm]
      simpa [v] using hsum
    have h0 := hI₀ind (fun i => coeff (e i)) hsum' (e.symm u)
    simpa using h0
  obtain ⟨a₀, ha₀⟩ := power_subfield_stabilization_single S I₀.card v hv
  refine ⟨a₀, ?_⟩
  intro a ha hzero
  let hvec : Fin I₀.card → M := fun u => ∑ j : Fin t, (α j (e.symm u) : M) * g j
  have hrewrite : ∑ j : Fin t, c j * (g j) ^ ((S.p ^ S.r) ^ a) =
      ∑ u : Fin I₀.card, (hvec u) ^ ((S.p ^ S.r) ^ a) * v u := by
    calc
      ∑ j : Fin t, c j * (g j) ^ ((S.p ^ S.r) ^ a)
          = ∑ j : Fin t, (∑ i : I₀, (α j i : M) * c i.1) * (g j) ^ ((S.p ^ S.r) ^ a) := by
            refine Finset.sum_congr rfl (fun j _ => by rw [hα j])
      _ = ∑ j : Fin t, ∑ i : I₀, ((α j i : M) * (g j) ^ ((S.p ^ S.r) ^ a)) * c i.1 := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl (fun i _ => by ring)
      _ = ∑ i : I₀, (∑ j : Fin t, (α j i : M) * (g j) ^ ((S.p ^ S.r) ^ a)) * c i.1 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun i _ => by rw [Finset.sum_mul])
      _ = ∑ i : I₀, (∑ j : Fin t, (α j i : M) * g j) ^ ((S.p ^ S.r) ^ a) * c i.1 := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            congr 1
            have hhom := map_sum (iterateFrobenius M S.p (S.r * a)) (fun j => (α j i : M) * g j) Finset.univ
            simp only [iterateFrobenius_def, pow_mul] at hhom
            rw [hhom]
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [mul_pow, k_fixed_pow S a (α j i).2]
      _ = ∑ u : Fin I₀.card, (hvec u) ^ ((S.p ^ S.r) ^ a) * v u := by
            rw [← Equiv.sum_comp e.symm]
  rw [hrewrite] at hzero
  have hall_h0 := ha₀ a ha hvec hzero
  rcases hc with ⟨j₀, hj₀⟩
  have hex_i₀ : ∃ i₀ : I₀, α j₀ i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hj₀
    rw [hα j₀]
    exact Finset.sum_eq_zero (fun i _ => by simp [hall i])
  rcases hex_i₀ with ⟨i₀, hi₀⟩
  have hh0 : ∑ j : Fin t, α j i₀ • g j = 0 := by
    have hval : hvec (e i₀) = 0 := hall_h0 (e i₀)
    change ∑ j : Fin t, (α j i₀ : M) * g j = 0
    simpa [hvec] using hval
  have hα0 := (Fintype.linearIndependent_iff.mp hg) (fun j => α j i₀) hh0 j₀
  exact hi₀ hα0

theorem lemma_2_1_power_subfield_stabilization :
    (∀ (M : Type) [Field M] (S : PowerSubfieldSpec M) (t : ℕ) (v : Fin t → M),
      LinearIndependent S.k v →
      ∃ a₀ : ℕ, ∀ a ≥ a₀, ∀ c : Fin t → M,
        (∑ i : Fin t, (c i) ^ ((S.p ^ S.r) ^ a) * v i) = 0 → ∀ i : Fin t, c i = 0) ∧
    (∀ (M : Type) [Field M] (S : PowerSubfieldSpec M) (ι : Type) [Fintype ι]
      (t : ι → ℕ) (g : ∀ α : ι, Fin (t α) → M),
      (∀ α : ι, LinearIndependent S.k (g α)) →
      ∀ (c : ∀ α : ι, Fin (t α) → M),
      (∀ α : ι, ∃ j : Fin (t α), c α j ≠ 0) →
      ∃ a₀ : ℕ, ∀ a ≥ a₀, ∀ α : ι,
        (∑ j : Fin (t α), c α j * (g α j) ^ ((S.p ^ S.r) ^ a)) ≠ 0) := by
  refine ⟨?_, ?_⟩
  · intro M _ S t v hv
    exact power_subfield_stabilization_single S t v hv
  · intro M _ S ι _ t g hg c hc
    have hsingle : ∀ α : ι, ∃ a₀ : ℕ, ∀ a ≥ a₀,
        (∑ j : Fin (t α), c α j * (g α j) ^ ((S.p ^ S.r) ^ a)) ≠ 0 := fun α =>
      frobenius_nonvanishing_single S (t α) (g α) (hg α) (c α) (hc α)
    choose a₀ ha₀ using hsingle
    refine ⟨Finset.univ.sup a₀, ?_⟩
    intro a ha α
    exact ha₀ α a ((Finset.le_sup (Finset.mem_univ α)).trans ha)

end PowerSubfield

section TorusPigeonhole

private lemma iterate_T_norm {r : ℕ} (L : EuclideanFrobeniusLattice r) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin r)) :
    ‖(L.T^[n]) x‖ = Real.sqrt ((L.q : ℝ) ^ n) * ‖x‖ := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', L.T_norm, ih, pow_succ',
      Real.sqrt_mul (Nat.cast_nonneg L.q), mul_assoc]

private lemma iterate_T_sub {r : ℕ} (L : EuclideanFrobeniusLattice r) (n : ℕ)
    (x y : EuclideanSpace ℝ (Fin r)) :
    (L.T^[n]) (x - y) = (L.T^[n]) x - (L.T^[n]) y := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Function.iterate_succ_apply', ih, map_sub]

private lemma iterate_T_add {r : ℕ} (L : EuclideanFrobeniusLattice r) (n : ℕ)
    (x y : EuclideanSpace ℝ (Fin r)) :
    (L.T^[n]) (x + y) = (L.T^[n]) x + (L.T^[n]) y := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Function.iterate_succ_apply', ih, map_add]

private lemma iterate_T_smul {r : ℕ} (L : EuclideanFrobeniusLattice r) (n : ℕ)
    (c : ℝ) (x : EuclideanSpace ℝ (Fin r)) :
    (L.T^[n]) (c • x) = c • (L.T^[n]) x := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Function.iterate_succ_apply', ih, map_smul]

private def iterateTLinearMap {r : ℕ} (L : EuclideanFrobeniusLattice r) (n : ℕ) :
    EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r) where
  toFun := L.T^[n]
  map_add' := iterate_T_add L n
  map_smul' := iterate_T_smul L n

private lemma latticeEmbed_sub {r : ℕ} (L : EuclideanFrobeniusLattice r) (u v : Fin r → ℤ) :
    latticeEmbed L (u - v) = latticeEmbed L u - latticeEmbed L v := by
  unfold latticeEmbed
  rw [← map_sub]
  congr 1
  ext i
  simp

private lemma latticeEmbed_add {r : ℕ} (L : EuclideanFrobeniusLattice r) (u v : Fin r → ℤ) :
    latticeEmbed L (u + v) = latticeEmbed L u + latticeEmbed L v := by
  unfold latticeEmbed
  rw [← map_add]
  congr 1
  ext i
  simp

theorem lemma_2_1_torus_pigeonhole {r : ℕ} (L : EuclideanFrobeniusLattice r)
    (k : ℕ) (_hk : 1 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    ∃ s : ℕ, 1 ≤ s ∧
      ∀ (n : ℕ), 1 ≤ n →
      ∀ (lam : Fin r → ℤ) (a : Fin (k * s + 1) → ℕ), StrictMono a →
        ∃ (idx : Fin (k + 1) → Fin (k * s + 1)) (γ : Fin k → (Fin r → ℤ)),
          StrictMono idx ∧
          (∀ j : Fin k,
            ‖((L.T^[a (idx j.succ)]) (latticeEmbed L lam) -
              (L.T^[a (idx 0)]) (latticeEmbed L lam)) -
              ((L.T^[n]) (latticeEmbed L (γ j)) - latticeEmbed L (γ j))‖ ≤
                (Real.sqrt ((L.q : ℝ) ^ n) + 1) * ε) ∧
          (∑ j : Fin k,
            ‖((L.T^[a (idx j.succ)]) (latticeEmbed L lam) -
              (L.T^[a (idx 0)]) (latticeEmbed L lam)) -
              ((L.T^[n]) (latticeEmbed L (γ j)) - latticeEmbed L (γ j))‖ ^ 2 ≤
                4 * (k : ℝ) * (L.q : ℝ) ^ n * ε ^ 2) := by
  classical
  let C_emb : ℝ := ∑ l : Fin r, ‖L.basis (Pi.single l (1 : ℝ))‖
  have hC_nonneg : 0 ≤ C_emb := Finset.sum_nonneg (fun l _ => norm_nonneg _)
  let M : ℕ := Nat.ceil (C_emb / ε) + 1
  have hM_pos : 1 ≤ M := Nat.succ_le_succ (Nat.zero_le _)
  have hM_real_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hM_pos)
  have hM_bound : C_emb / (M : ℝ) ≤ ε := by
    have h1 : C_emb / ε ≤ (M : ℝ) := by
      have hc : C_emb / ε ≤ (Nat.ceil (C_emb / ε) : ℝ) := Nat.le_ceil _
      have : (Nat.ceil (C_emb / ε) : ℝ) ≤ (M : ℝ) := by
        simp only [M, Nat.cast_add, Nat.cast_one]
        linarith
      exact hc.trans this
    rw [div_le_iff₀ hM_real_pos]
    have h2 := (div_le_iff₀ hε).mp h1
    linarith
  let s : ℕ := M ^ r
  have hs_pos : 1 ≤ s := Nat.one_le_pow r M hM_pos
  refine ⟨s, hs_pos, ?_⟩
  intro n hn lam a _ha
  have hq_real : (2 : ℝ) ≤ (L.q : ℝ) := by exact_mod_cast L.hq
  have hqn_ge2 : (2 : ℝ) ≤ (L.q : ℝ) ^ n := by
    calc
      (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
      _ ≤ (L.q : ℝ) ^ n := pow_le_pow_left₀ (by norm_num) hq_real n
  have hsqrt_gt1 : (1 : ℝ) < Real.sqrt ((L.q : ℝ) ^ n) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  let Sn : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r) :=
    iterateTLinearMap L n - LinearMap.id
  have hSn_inj : Function.Injective Sn := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hnorm0 : ‖(L.T^[n]) x - x‖ = 0 := by
      change ‖Sn x‖ = 0
      rw [hx, norm_zero]
    have hsub : ‖(L.T^[n]) x‖ - ‖x‖ ≤ ‖(L.T^[n]) x - x‖ := norm_sub_norm_le _ _
    rw [iterate_T_norm L n x, hnorm0] at hsub
    have hmul : (Real.sqrt ((L.q : ℝ) ^ n) - 1) * ‖x‖ ≤ 0 := by linarith
    have hx0 : ‖x‖ = 0 := by
      nlinarith [norm_nonneg x]
    exact norm_eq_zero.mp hx0
  have hSn_surj : Function.Surjective Sn :=
    LinearMap.injective_iff_surjective.mp hSn_inj
  have hex_y : ∀ i : Fin (k * s + 1), ∃ y : EuclideanSpace ℝ (Fin r),
      Sn y = (L.T^[a i]) (latticeEmbed L lam) := fun i =>
    hSn_surj ((L.T^[a i]) (latticeEmbed L lam))
  choose y hy using hex_y
  let coord : Fin (k * s + 1) → (Fin r → ℝ) := fun i => L.basis.symm (y i)
  let m : Fin (k * s + 1) → (Fin r → ℤ) := fun i l => ⌊coord i l⌋
  let frac : Fin (k * s + 1) → (Fin r → ℝ) := fun i l => coord i l - (m i l : ℝ)
  let z : Fin (k * s + 1) → EuclideanSpace ℝ (Fin r) := fun i => L.basis (frac i)
  have hy_decomp : ∀ i, y i = latticeEmbed L (m i) + z i := by
    intro i
    unfold latticeEmbed z
    rw [← map_add]
    have hfun : (fun l => (m i l : ℝ)) + frac i = coord i := by
      ext l
      simp [frac]
    rw [hfun]
    exact (L.basis.apply_symm_apply (y i)).symm
  have hfrac_range : ∀ (i : Fin (k * s + 1)) (l : Fin r), 0 ≤ frac i l ∧ frac i l < 1 := by
    intro i l
    simp only [frac, m]
    exact ⟨sub_nonneg.mpr (Int.floor_le _), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)⟩
  let cell : Fin (k * s + 1) → (Fin r → Fin M) := fun i l =>
    ⟨Nat.floor ((M : ℝ) * frac i l), by
      have hlt : (M : ℝ) * frac i l < (M : ℝ) := by
        nlinarith [(hfrac_range i l).2]
      exact (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg M) (hfrac_range i l).1)).mpr hlt⟩
  have hex_fiber : ∃ c₀ : Fin r → Fin M,
      k < (Finset.univ.filter (fun i => cell i = c₀)).card := by
    by_contra hall
    push Not at hall
    have hsum : (Finset.univ : Finset (Fin (k * s + 1))).card =
        ∑ c ∈ (Finset.univ : Finset (Fin r → Fin M)),
          (Finset.univ.filter (fun i => cell i = c)).card :=
      Finset.card_eq_sum_card_fiberwise (f := cell) (fun _ _ => Finset.mem_univ _)
    have hle : ∑ c ∈ (Finset.univ : Finset (Fin r → Fin M)),
        (Finset.univ.filter (fun i => cell i = c)).card ≤
        ∑ _c ∈ (Finset.univ : Finset (Fin r → Fin M)), k :=
      Finset.sum_le_sum (fun c _ => hall c)
    simp only [Finset.card_univ, Fintype.card_fin, Finset.sum_const, smul_eq_mul,
      Fintype.card_fun] at hsum hle
    have hks : M ^ r * k = k * s := by simp [s, mul_comm]
    omega
  obtain ⟨c₀, hc₀⟩ := hex_fiber
  let F : Finset (Fin (k * s + 1)) := Finset.univ.filter (fun i => cell i = c₀)
  have hFcard : k + 1 ≤ F.card := hc₀
  let emb : Fin F.card ↪o Fin (k * s + 1) := F.orderEmbOfFin rfl
  let idx : Fin (k + 1) → Fin (k * s + 1) := fun t => emb (Fin.castLE hFcard t)
  have hidx_mono : StrictMono idx := fun t₁ t₂ ht => emb.strictMono ht
  have hidx_mem : ∀ t : Fin (k + 1), idx t ∈ F := fun t => F.orderEmbOfFin_mem rfl _
  have hcell_eq : ∀ t : Fin (k + 1), cell (idx t) = c₀ := fun t =>
    (Finset.mem_filter.mp (hidx_mem t)).2
  let γ : Fin k → (Fin r → ℤ) := fun j => m (idx j.succ) - m (idx 0)
  have hdiff_eq : ∀ j : Fin k,
      ((L.T^[a (idx j.succ)]) (latticeEmbed L lam) -
        (L.T^[a (idx 0)]) (latticeEmbed L lam)) -
        ((L.T^[n]) (latticeEmbed L (γ j)) - latticeEmbed L (γ j)) =
      Sn (z (idx j.succ) - z (idx 0)) := by
    intro j
    have h1 : (L.T^[a (idx j.succ)]) (latticeEmbed L lam) -
        (L.T^[a (idx 0)]) (latticeEmbed L lam) = Sn (y (idx j.succ) - y (idx 0)) := by
      rw [map_sub, hy (idx j.succ), hy (idx 0)]
    have h2 : (L.T^[n]) (latticeEmbed L (γ j)) - latticeEmbed L (γ j) =
        Sn (latticeEmbed L (γ j)) := rfl
    rw [h1, h2, ← map_sub]
    congr 1
    rw [hy_decomp (idx j.succ), hy_decomp (idx 0), latticeEmbed_sub]
    abel
  have hz_dist : ∀ j : Fin k, ‖z (idx j.succ) - z (idx 0)‖ ≤ ε := by
    intro j
    let d : Fin r → ℝ := frac (idx j.succ) - frac (idx 0)
    have hcoord : ∀ l : Fin r, |d l| ≤ 1 / (M : ℝ) := by
      intro l
      have hfl : Nat.floor ((M : ℝ) * frac (idx j.succ) l) =
          Nat.floor ((M : ℝ) * frac (idx 0) l) := by
        have := congrFun (hcell_eq j.succ) l
        have h0 := congrFun (hcell_eq 0) l
        have heq := this.trans h0.symm
        exact congrArg Fin.val heq
      have h1a : (Nat.floor ((M : ℝ) * frac (idx j.succ) l) : ℝ) ≤ (M : ℝ) * frac (idx j.succ) l :=
        Nat.floor_le (mul_nonneg (Nat.cast_nonneg M) (hfrac_range _ l).1)
      have h1b : (M : ℝ) * frac (idx j.succ) l < (Nat.floor ((M : ℝ) * frac (idx j.succ) l) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have h2a : (Nat.floor ((M : ℝ) * frac (idx 0) l) : ℝ) ≤ (M : ℝ) * frac (idx 0) l :=
        Nat.floor_le (mul_nonneg (Nat.cast_nonneg M) (hfrac_range _ l).1)
      have h2b : (M : ℝ) * frac (idx 0) l < (Nat.floor ((M : ℝ) * frac (idx 0) l) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      rw [hfl] at h1a h1b
      have habs : |(M : ℝ) * (frac (idx j.succ) l - frac (idx 0) l)| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith
      rw [abs_mul, abs_of_pos hM_real_pos] at habs
      have hdiv : |frac (idx j.succ) l - frac (idx 0) l| ≤ 1 / (M : ℝ) := by
        rw [le_div_iff₀ hM_real_pos]
        linarith
      exact hdiv
    have hd_expand : d = ∑ l : Fin r, (d l) • Pi.single l (1 : ℝ) := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    have hz_eq : z (idx j.succ) - z (idx 0) =
        ∑ l : Fin r, (d l) • L.basis (Pi.single l (1 : ℝ)) := by
      change L.basis (frac (idx j.succ)) - L.basis (frac (idx 0)) = _
      rw [← map_sub]
      change L.basis d = _
      conv_lhs => rw [hd_expand]
      rw [map_sum]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [map_smul]
    calc
      ‖z (idx j.succ) - z (idx 0)‖
          = ‖∑ l : Fin r, (d l) • L.basis (Pi.single l (1 : ℝ))‖ := by rw [hz_eq]
      _ ≤ ∑ l : Fin r, ‖(d l) • L.basis (Pi.single l (1 : ℝ))‖ := norm_sum_le _ _
      _ = ∑ l : Fin r, |d l| * ‖L.basis (Pi.single l (1 : ℝ))‖ := by
          refine Finset.sum_congr rfl (fun l _ => by rw [norm_smul, Real.norm_eq_abs])
      _ ≤ ∑ l : Fin r, (1 / (M : ℝ)) * ‖L.basis (Pi.single l (1 : ℝ))‖ := by
          refine Finset.sum_le_sum (fun l _ =>
            mul_le_mul_of_nonneg_right (hcoord l) (norm_nonneg _))
      _ = C_emb / (M : ℝ) := by
          rw [← Finset.mul_sum, one_div, inv_mul_eq_div]
      _ ≤ ε := hM_bound
  have hnorm_bound : ∀ j : Fin k,
      ‖((L.T^[a (idx j.succ)]) (latticeEmbed L lam) -
        (L.T^[a (idx 0)]) (latticeEmbed L lam)) -
        ((L.T^[n]) (latticeEmbed L (γ j)) - latticeEmbed L (γ j))‖ ≤
          (Real.sqrt ((L.q : ℝ) ^ n) + 1) * ε := by
    intro j
    rw [hdiff_eq j]
    let w := z (idx j.succ) - z (idx 0)
    calc
      ‖Sn w‖ = ‖(L.T^[n]) w - w‖ := rfl
      _ ≤ ‖(L.T^[n]) w‖ + ‖w‖ := norm_sub_le _ _
      _ = (Real.sqrt ((L.q : ℝ) ^ n) + 1) * ‖w‖ := by
        rw [iterate_T_norm L n w]
        ring
      _ ≤ (Real.sqrt ((L.q : ℝ) ^ n) + 1) * ε := by
        exact mul_le_mul_of_nonneg_left (hz_dist j) (by linarith [Real.sqrt_nonneg ((L.q : ℝ) ^ n)])
  refine ⟨idx, γ, hidx_mono, hnorm_bound, ?_⟩
  have hsq_each : ∀ j : Fin k,
      ‖((L.T^[a (idx j.succ)]) (latticeEmbed L lam) -
        (L.T^[a (idx 0)]) (latticeEmbed L lam)) -
        ((L.T^[n]) (latticeEmbed L (γ j)) - latticeEmbed L (γ j))‖ ^ 2 ≤
          4 * (L.q : ℝ) ^ n * ε ^ 2 := by
    intro j
    have hb := hnorm_bound j
    have h2 : (Real.sqrt ((L.q : ℝ) ^ n) + 1) * ε ≤ 2 * Real.sqrt ((L.q : ℝ) ^ n) * ε := by
      nlinarith
    have hcomb := hb.trans h2
    have hsq : ‖((L.T^[a (idx j.succ)]) (latticeEmbed L lam) -
        (L.T^[a (idx 0)]) (latticeEmbed L lam)) -
        ((L.T^[n]) (latticeEmbed L (γ j)) - latticeEmbed L (γ j))‖ ^ 2 ≤
          (2 * Real.sqrt ((L.q : ℝ) ^ n) * ε) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hcomb 2
    calc
      _ ≤ (2 * Real.sqrt ((L.q : ℝ) ^ n) * ε) ^ 2 := hsq
      _ = 4 * (Real.sqrt ((L.q : ℝ) ^ n) ^ 2) * ε ^ 2 := by ring
      _ = 4 * (L.q : ℝ) ^ n * ε ^ 2 := by
        rw [Real.sq_sqrt (pow_nonneg (Nat.cast_nonneg L.q) n)]
  calc
    ∑ j : Fin k,
        ‖((L.T^[a (idx j.succ)]) (latticeEmbed L lam) -
          (L.T^[a (idx 0)]) (latticeEmbed L lam)) -
          ((L.T^[n]) (latticeEmbed L (γ j)) - latticeEmbed L (γ j))‖ ^ 2
        ≤ ∑ _j : Fin k, (4 * (L.q : ℝ) ^ n * ε ^ 2) :=
          Finset.sum_le_sum (fun j _ => hsq_each j)
    _ = 4 * (k : ℝ) * (L.q : ℝ) ^ n * ε ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring

end TorusPigeonhole

end PoonenVoloch.Proofs
