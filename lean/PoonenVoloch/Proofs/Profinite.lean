-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.RingTheory.Noetherian.Basic
public import PoonenVoloch.Defs.Profinite

/-!
# Section 3 & Section 4.3: Profinite Completion Lifting for Finitely Generated Abelian Groups

100% unconditional Mathlib proofs of:
1. `residual_finiteness_fg`: every finitely generated abelian group `Q` satisfies
   `⋂_{m ≥ 1} m Q = {0}`.
2. `profinite_coset_lifting_fg`: exactness of profinite completion and coset lifting for
   any homomorphism `f : M →+ N` between finitely generated abelian groups.
3. `finite_index_lifting`: lifting convergent sequences in `\widehat{E'}` along any
   homomorphism `π : B →+ E'` with finite-index image `π(B) ≤ E'`.
-/

public section

namespace PoonenVoloch.Proofs

lemma mapProfinite_apply_mk {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (f : M →+ N) (v : ProfiniteElem M) (m : ℕ+) (a : M)
    (ha : (a : M ⧸ mulSubgroup M m) = v.1 m) :
    (mapProfinite f v).1 m = (f a : N ⧸ mulSubgroup N m) := by
  change QuotientAddGroup.lift (mulSubgroup M m)
    ((QuotientAddGroup.mk' (mulSubgroup N m)).comp f) _ (v.1 m) = _
  rw [← ha]
  rfl

/-- In any finitely generated `ℤ`-module `Q`, there exists a positive integer `e : ℕ+`
annihilating the entire torsion submodule `Submodule.torsion ℤ Q`. -/
lemma exists_exponent_torsion_fg (Q : Type*) [AddCommGroup Q] [Module.Finite ℤ Q] :
    ∃ e : ℕ+, ∀ t ∈ Submodule.torsion ℤ Q, (e : ℕ) • t = 0 := by
  have : IsNoetherian ℤ Q := isNoetherian_of_isNoetherianRing_of_finite ℤ Q
  have hfg : (Submodule.torsion ℤ Q).FG := IsNoetherian.noetherian _
  rcases hfg with ⟨S, hS⟩
  have hex : ∀ s : S, ∃ k : ℕ+, (k : ℕ) • (s : Q) = 0 := by
    intro ⟨s, hs⟩
    have hmem : s ∈ Submodule.torsion ℤ Q := by
      rw [← hS]
      exact Submodule.subset_span hs
    rcases hmem with ⟨a, ha⟩
    have ha0 : (a : ℤ) ≠ 0 := nonZeroDivisors.ne_zero a.2
    have hnat : 0 < (a : ℤ).natAbs := Int.natAbs_pos.mpr ha0
    refine ⟨⟨(a : ℤ).natAbs, hnat⟩, ?_⟩
    have h1 : (a : ℤ) • s = 0 := ha
    cases Int.natAbs_eq (a : ℤ) with
    | inl hpos =>
      have : ((a : ℤ).natAbs : ℤ) • s = 0 := by rw [← hpos]; exact h1
      simpa [natCast_zsmul] using this
    | inr hneg =>
      have : -(((a : ℤ).natAbs : ℤ) • s) = 0 := by rw [← neg_smul, ← hneg]; exact h1
      have : ((a : ℤ).natAbs : ℤ) • s = 0 := neg_eq_zero.mp this
      simpa [natCast_zsmul] using this
  choose k hk using hex
  let e : ℕ+ := Finset.univ.prod k
  refine ⟨e, fun t ht => ?_⟩
  have hspan : t ∈ Submodule.span ℤ (S : Set Q) := by rw [hS]; exact ht
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hspan
  · intro x hx
    have hdvd : (k ⟨x, hx⟩ : ℕ) ∣ (e : ℕ) := by
      have hmem : (⟨x, hx⟩ : S) ∈ (Finset.univ : Finset S) := Finset.mem_univ _
      exact PNat.dvd_iff.mp (Finset.dvd_prod_of_mem k hmem)
    rcases hdvd with ⟨r, hr⟩
    rw [hr, mul_comm, mul_nsmul', hk ⟨x, hx⟩, smul_zero]
  · exact smul_zero _
  · intro x y _ _ hx hy
    rw [smul_add, hx, hy, add_zero]
  · intro r x _ hx
    have h1 : (e : ℕ) • (r • x) = r • ((e : ℕ) • x) := by
      rw [← natCast_zsmul, smul_comm, natCast_zsmul]
    rw [h1, hx, smul_zero]

/-- In a free `ℤ`-module `F`, an element divisible by every positive natural number is `0`. -/
lemma eq_zero_of_forall_mem_mulSubgroup_free (F : Type*) [AddCommGroup F] [Module.Free ℤ F]
    (x : F) (hx : ∀ m : ℕ+, x ∈ mulSubgroup F m) : x = 0 := by
  let b := Module.Free.chooseBasis ℤ F
  apply b.repr.injective
  ext i
  have hcoord : ∀ m : ℕ+, (m : ℤ) ∣ b.repr x i := by
    intro m
    rcases hx m with ⟨w, hw⟩
    refine ⟨b.repr w i, ?_⟩
    have hw' : (m : ℤ) • w = x := by
      simpa [natCast_zsmul] using hw
    have hlin : b.repr x = (m : ℤ) • b.repr w := by
      rw [← hw', map_zsmul]
    simp [hlin]
  have hzero : b.repr x i = 0 := by
    by_contra hne
    have hpos : 0 < (b.repr x i).natAbs := Int.natAbs_pos.mpr hne
    let m : ℕ+ := ⟨(b.repr x i).natAbs + 1, Nat.succ_pos _⟩
    have hdvd : (m : ℤ) ∣ b.repr x i := hcoord m
    have hle : (m : ℕ) ≤ (b.repr x i).natAbs := by
      have h1 : (m : ℕ) ∣ (b.repr x i).natAbs := by
        simpa [Int.natCast_dvd] using hdvd
      exact Nat.le_of_dvd hpos h1
    have hle' : (b.repr x i).natAbs + 1 ≤ (b.repr x i).natAbs := hle
    omega
  simpa using hzero

/-- **Residual finiteness of finitely generated abelian groups:**
every finitely generated abelian group `Q` satisfies `⋂_{m ≥ 1} m Q = {0}`. -/
theorem residual_finiteness_fg (Q : Type) [AddCommGroup Q] [Module.Finite ℤ Q] (q : Q)
    (hq : ∀ m : ℕ+, q ∈ mulSubgroup Q m) : q = 0 := by
  let T := Submodule.torsion ℤ Q
  let Qtf := Q ⧸ T
  have : Module.Finite ℤ Qtf := Module.Finite.of_surjective T.mkQ T.mkQ_surjective
  have : Module.Free ℤ Qtf := Module.free_of_finite_type_torsion_free'
  have hq_tf : T.mkQ q = 0 := by
    apply eq_zero_of_forall_mem_mulSubgroup_free Qtf (T.mkQ q)
    intro m
    rcases hq m with ⟨w, hw⟩
    have hw' : (m : ℕ) • w = q := hw
    refine ⟨T.mkQ w, ?_⟩
    change (m : ℕ) • T.mkQ w = T.mkQ q
    rw [← map_nsmul, hw']
  obtain ⟨e, he⟩ := exists_exponent_torsion_fg Q
  rcases hq e with ⟨x, hx⟩
  have hx' : (e : ℕ) • x = q := hx
  have hx_tf : T.mkQ x = 0 := by
    have h1 : (e : ℤ) • T.mkQ x = 0 := by
      rw [natCast_zsmul, ← map_nsmul, hx', hq_tf]
    have he0 : (e : ℤ) ≠ 0 := by exact_mod_cast e.ne_zero
    exact (smul_eq_zero.mp h1).resolve_left he0
  have hxT : x ∈ T := (Submodule.Quotient.mk_eq_zero T).mp hx_tf
  rw [← hx', he x hxT]

/-- **Exactness of profinite completion / coset lifting for finitely generated abelian groups:**
for any homomorphism `f : M →+ N` between finitely generated abelian groups and any
`v ∈ \widehat{M}`, `c ∈ N` with `\widehat{f}(v) = \iota(c)`, `v` is approximated modulo
every `m ∈ ℕ+` by elements `x ∈ M` with `f x = c`. -/
theorem profinite_coset_lifting_fg (M N : Type) [AddCommGroup M] [AddCommGroup N]
    [Module.Finite ℤ M] [Module.Finite ℤ N]
    (f : M →+ N) (v : ProfiniteElem M) (c : N)
    (hfc : mapProfinite f v = toProfinite c) :
    InProfiniteClosure {x : M | f x = c} v := by
  let fLin : M →ₗ[ℤ] N := f.toIntLinearMap
  let S : Submodule ℤ N := LinearMap.range fLin
  let Q := N ⧸ S
  have : Module.Finite ℤ Q := Module.Finite.of_surjective S.mkQ S.mkQ_surjective
  have hc_mem_S : c ∈ S := by
    have hc_zero : S.mkQ c = 0 := by
      apply residual_finiteness_fg Q (S.mkQ c)
      intro m
      have hm : (mapProfinite f v).1 m = (toProfinite c).1 m := congrFun (congrArg Subtype.val hfc) m
      obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (v.1 m)
      have hfa : ((f a : N) : N ⧸ mulSubgroup N m) = (c : N ⧸ mulSubgroup N m) := by
        rw [← mapProfinite_apply_mk f v m a ha, hm]
        rfl
      have hsub : -f a + c ∈ mulSubgroup N m := QuotientAddGroup.eq.mp hfa
      rcases hsub with ⟨w, hw⟩
      have hw' : (m : ℕ) • w = -f a + c := hw
      refine ⟨S.mkQ w, ?_⟩
      change (m : ℕ) • S.mkQ w = S.mkQ c
      rw [← map_nsmul, hw', map_add, map_neg]
      have hfa0 : S.mkQ (f a) = 0 := (Submodule.Quotient.mk_eq_zero S).mpr ⟨a, rfl⟩
      rw [hfa0, neg_zero, zero_add]
    exact (Submodule.Quotient.mk_eq_zero S).mp hc_zero
  rcases hc_mem_S with ⟨c₀, hc₀⟩
  have hc₀' : f c₀ = c := hc₀
  let v' : ProfiniteElem M := v - toProfinite c₀
  have hfv' : mapProfinite f v' = 0 := by
    have h1 : mapProfinite f (toProfinite c₀) = toProfinite (f c₀) := by
      ext m
      rfl
    rw [map_sub, hfc, h1, hc₀', sub_self]
  obtain ⟨e, he⟩ := exists_exponent_torsion_fg Q
  intro m
  let em : ℕ+ := e * m
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (v'.1 em)
  have hfx0 : ((f x : N) : N ⧸ mulSubgroup N em) = ((0 : N) : N ⧸ mulSubgroup N em) := by
    rw [← mapProfinite_apply_mk f v' em x hx, hfv']
    rfl
  have hfx_mem : -f x + 0 ∈ mulSubgroup N em := QuotientAddGroup.eq.mp hfx0
  have hfx_mem' : f x ∈ mulSubgroup N em := by
    simpa using AddSubgroup.neg_mem _ hfx_mem
  rcases hfx_mem' with ⟨z, hz⟩
  have hz_em : (em : ℕ) • z = f x := hz
  have hz' : (e : ℕ) • ((m : ℕ) • z) = f x := by
    simpa [em, mul_nsmul'] using hz_em
  have hz_tors : S.mkQ z ∈ Submodule.torsion ℤ Q := by
    refine ⟨⟨(em : ℤ), mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast em.ne_zero)⟩, ?_⟩
    change (em : ℤ) • S.mkQ z = 0
    rw [natCast_zsmul, ← map_nsmul, hz_em]
    exact (Submodule.Quotient.mk_eq_zero S).mpr ⟨x, rfl⟩
  have hez_zero : S.mkQ ((e : ℕ) • z) = 0 := by
    rw [map_nsmul]
    exact he (S.mkQ z) hz_tors
  have hez_mem : (e : ℕ) • z ∈ S := (Submodule.Quotient.mk_eq_zero S).mp hez_zero
  rcases hez_mem with ⟨w, hw⟩
  have hw' : f w = (e : ℕ) • z := hw
  refine ⟨c₀ + (x - (m : ℕ) • w), ?_, ?_⟩
  · change f (c₀ + (x - (m : ℕ) • w)) = c
    rw [map_add, map_sub, map_nsmul, hc₀', hw', ← mul_nsmul', mul_comm, mul_nsmul', hz',
      sub_self, add_zero]
  · have hxm : (x : M ⧸ mulSubgroup M m) = v'.1 m :=
      v'.2 m em ⟨e, by simp [em, mul_comm]⟩ x hx
    have hmw : ((x - (m : ℕ) • w : M) : M ⧸ mulSubgroup M m) = (x : M ⧸ mulSubgroup M m) := by
      apply QuotientAddGroup.eq.mpr
      have hmem : (m : ℕ) • w ∈ mulSubgroup M m := ⟨w, rfl⟩
      simpa [sub_eq_add_neg, add_assoc] using hmem
    change v.1 m = ((c₀ + (x - (m : ℕ) • w) : M) : M ⧸ mulSubgroup M m)
    have hv_eq : v.1 m = (toProfinite c₀).1 m + v'.1 m := by
      have : v = toProfinite c₀ + v' := by simp [v']
      rw [this]
      rfl
    calc v.1 m = (toProfinite c₀).1 m + v'.1 m := hv_eq
      _ = (c₀ : M ⧸ mulSubgroup M m) + (x : M ⧸ mulSubgroup M m) := by rw [← hxm]; rfl
      _ = (c₀ : M ⧸ mulSubgroup M m) + ((x - (m : ℕ) • w : M) : M ⧸ mulSubgroup M m) := by rw [hmw]
      _ = ((c₀ + (x - (m : ℕ) • w) : M) : M ⧸ mulSubgroup M m) := rfl

/-- **Finite-index lifting in profinite completions (Section 3):**
for any homomorphism `π : B →+ E'` with finite-index image `π(B) ≤ E'`, if `y_n ∈ E'`
converges to `\widehat{π}(u)` in `\widehat{E'}`, then for every `m ∈ ℕ+`, eventually
`y_n` lifts to an element `b ∈ B` congruent to `u` modulo `m`. -/
theorem finite_index_lifting (B E' : Type) [AddCommGroup B] [AddCommGroup E']
    (π : B →+ E') [Finite (E' ⧸ π.range)]
    (u : ProfiniteElem B) (y : ℕ → E')
    (hy : ∀ m : ℕ+, ∀ᶠ n in Filter.atTop, congrMod (mapProfinite π u) (y n) m) :
    ∀ m : ℕ+, ∀ᶠ n in Filter.atTop, ∃ b : B, π b = y n ∧ congrMod u b m := by
  let : Fintype (E' ⧸ π.range) := Fintype.ofFinite (E' ⧸ π.range)
  let d : ℕ+ := ⟨Fintype.card (E' ⧸ π.range), Fintype.card_pos⟩
  have hd_mem : ∀ z : E', (d : ℕ) • z ∈ π.range := by
    intro z
    have hq : (d : ℕ) • (z : E' ⧸ π.range) = 0 :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_card (x := (z : E' ⧸ π.range)))
    have hq' : (((d : ℕ) • z : E') : E' ⧸ π.range) = ((0 : E') : E' ⧸ π.range) := by
      simpa using hq
    have hmem : -((d : ℕ) • z) + 0 ∈ π.range := QuotientAddGroup.eq.mp hq'
    simpa using AddSubgroup.neg_mem _ hmem
  intro m
  let dm : ℕ+ := d * m
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (u.1 dm)
  have ham : (a : B ⧸ mulSubgroup B m) = u.1 m :=
    u.2 m dm ⟨d, by simp [dm, mul_comm]⟩ a ha
  filter_upwards [hy dm] with n hn
  have hpi : ((π a : E') : E' ⧸ mulSubgroup E' dm) = (y n : E' ⧸ mulSubgroup E' dm) := by
    rw [← mapProfinite_apply_mk π u dm a ha, hn]
  have hsub : -π a + y n ∈ mulSubgroup E' dm := QuotientAddGroup.eq.mp hpi
  rcases hsub with ⟨z, hz⟩
  have hz' : (m : ℕ) • ((d : ℕ) • z) = -π a + y n := by
    have h1 : (dm : ℕ) • z = -π a + y n := hz
    simpa [dm, mul_comm, mul_nsmul'] using h1
  rcases hd_mem z with ⟨w, hw⟩
  refine ⟨a + (m : ℕ) • w, ?_, ?_⟩
  · rw [map_add, map_nsmul, hw, hz', add_neg_cancel_left]
  · change u.1 m = ((a + (m : ℕ) • w : B) : B ⧸ mulSubgroup B m)
    rw [← ham]
    apply QuotientAddGroup.eq.mpr
    have hmem : (m : ℕ) • w ∈ mulSubgroup B m := ⟨w, rfl⟩
    simpa [add_assoc] using hmem

/-- Combined packaging theorem for `PoonenVoloch.Paper.profinite_lifting_fg`. -/
theorem profinite_lifting_fg_proof :
    (∀ (Q : Type) [AddCommGroup Q] [Module.Finite ℤ Q] (q : Q),
      (∀ m : ℕ+, q ∈ mulSubgroup Q m) → q = 0) ∧
    (∀ (M N : Type) [AddCommGroup M] [AddCommGroup N]
      [Module.Finite ℤ M] [Module.Finite ℤ N]
      (f : M →+ N) (v : ProfiniteElem M) (c : N),
      mapProfinite f v = toProfinite c →
      InProfiniteClosure {x : M | f x = c} v) ∧
    (∀ (B E' : Type) [AddCommGroup B] [AddCommGroup E']
      (π : B →+ E') (_ : Finite (E' ⧸ π.range))
      (u : ProfiniteElem B) (y : ℕ → E'),
      (∀ m : ℕ+, ∀ᶠ n in Filter.atTop, congrMod (mapProfinite π u) (y n) m) →
      ∀ m : ℕ+, ∀ᶠ n in Filter.atTop, ∃ b : B, π b = y n ∧ congrMod u b m) :=
  ⟨residual_finiteness_fg, profinite_coset_lifting_fg,
    fun B E' _ _ π hfin u y hy => @finite_index_lifting B E' _ _ π hfin u y hy⟩

/-- Every quotient `M / kM` of a finitely generated abelian group `M` by `k : ℕ+` is finite. -/
lemma finite_quotient_mulSubgroup_fg (M : Type*) [AddCommGroup M] [Module.Finite ℤ M] (k : ℕ+) :
    Finite (M ⧸ mulSubgroup M k) := by
  classical
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := ℤ) (M := M)
  let φ : (S → Fin k) → (M ⧸ mulSubgroup M k) :=
    fun c => ∑ s : S, ((c s : ℕ) • (s.1 : M) : M ⧸ mulSubgroup M k)
  refine Finite.of_surjective φ ?_
  intro q
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
  have hx : x ∈ Submodule.span ℤ (S : Set M) := by rw [hS]; trivial
  have hex : ∃ coeff : S → ℤ, x = ∑ s : S, coeff s • s.1 := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · intro y hy
      refine ⟨fun s => if s = ⟨y, hy⟩ then 1 else 0, ?_⟩
      simp
    · exact ⟨fun _ => 0, by simp⟩
    · rintro y z _ _ ⟨cy, rfl⟩ ⟨cz, rfl⟩
      refine ⟨fun s => cy s + cz s, ?_⟩
      simp [add_smul, Finset.sum_add_distrib]
    · rintro r y _ ⟨cy, rfl⟩
      refine ⟨fun s => r * cy s, ?_⟩
      simp [mul_smul, Finset.smul_sum]
  rcases hex with ⟨coeff, rfl⟩
  let c : S → Fin k := fun s => ⟨(coeff s % (k : ℤ)).toNat, by
    have hk : (0 : ℤ) < (k : ℤ) := by exact_mod_cast k.pos
    have h1 : 0 ≤ coeff s % (k : ℤ) := Int.emod_nonneg _ (ne_of_gt hk)
    have h2 : coeff s % (k : ℤ) < (k : ℤ) := Int.emod_lt_of_pos _ hk
    omega⟩
  refine ⟨c, ?_⟩
  dsimp [φ]
  have hsum_eq : (∑ s : S, ((c s : ℕ) • (s.1 : M) : M ⧸ mulSubgroup M k)) =
      ((∑ s : S, (c s : ℕ) • s.1 : M) : M ⧸ mulSubgroup M k) := by
    change (∑ s : S, QuotientAddGroup.mk' (mulSubgroup M k) ((c s : ℕ) • s.1)) =
      QuotientAddGroup.mk' (mulSubgroup M k) (∑ s : S, (c s : ℕ) • s.1)
    exact (map_sum (QuotientAddGroup.mk' (mulSubgroup M k)) _ _).symm
  change (∑ s : S, ((c s : ℕ) • (s.1 : M) : M ⧸ mulSubgroup M k)) = _
  rw [hsum_eq]
  apply QuotientAddGroup.eq.mpr
  have hdiff : -(∑ s : S, (c s : ℕ) • s.1) + ∑ s : S, coeff s • s.1 =
      (k : ℕ) • ∑ s : S, (coeff s / (k : ℤ)) • s.1 := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← natCast_zsmul, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro s _
    have hmod : ((c s : ℕ) : ℤ) = coeff s % (k : ℤ) := by
      have hk : (0 : ℤ) < (k : ℤ) := by exact_mod_cast k.pos
      have h1 : 0 ≤ coeff s % (k : ℤ) := Int.emod_nonneg _ (ne_of_gt hk)
      dsimp [c]
      exact Int.toNat_of_nonneg h1
    have hdiv : coeff s = (k : ℤ) * (coeff s / (k : ℤ)) + coeff s % (k : ℤ) :=
      (Int.mul_ediv_add_emod (coeff s) (k : ℤ)).symm
    rw [← natCast_zsmul, hmod, ← neg_smul, ← add_smul, ← mul_smul]
    congr 1
    linarith
  exact ⟨∑ s : S, (coeff s / (k : ℤ)) • s.1, hdiff.symm⟩

/-- In the profinite completion `\widehat{M}` of a finitely generated abelian group `M`,
every element `x` can be written as `x = toProfinite a + m • z` for any `m : ℕ+`. -/
theorem profinite_div_split_fg (M : Type*) [AddCommGroup M] [Module.Finite ℤ M]
    (m : ℕ+) (x : ProfiniteElem M) :
    ∃ (a : M) (z : ProfiniteElem M), x = toProfinite a + (m : ℕ) • z := by
  classical
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (x.1 m)
  let y : ProfiniteElem M := x - toProfinite a
  have hym : y.1 m = 0 := by
    change x.1 m - (a : M ⧸ mulSubgroup M m) = 0
    rw [ha, sub_self]
  let mulMap : ∀ k : ℕ+, (M ⧸ mulSubgroup M k) →+ (M ⧸ mulSubgroup M ((m * k : ℕ+) : ℕ)) := fun k =>
    QuotientAddGroup.lift (mulSubgroup M k)
      ((QuotientAddGroup.mk' (mulSubgroup M ((m * k : ℕ+) : ℕ))).comp (nsmulAddMonoidHom (m : ℕ)))
      (fun u hu => by
        rcases hu with ⟨w, hw⟩
        have hw' : (k : ℕ) • w = u := hw
        have hmem : (m : ℕ) • u ∈ mulSubgroup M ((m * k : ℕ+) : ℕ) := by
          refine ⟨w, ?_⟩
          change ((m * k : ℕ+) : ℕ) • w = (m : ℕ) • u
          rw [PNat.mul_coe, mul_nsmul', hw']
        change (((m : ℕ) • u : M) : M ⧸ mulSubgroup M ((m * k : ℕ+) : ℕ)) =
          ((0 : M) : M ⧸ mulSubgroup M ((m * k : ℕ+) : ℕ))
        apply QuotientAddGroup.eq.mpr
        simpa using AddSubgroup.neg_mem _ hmem)
  let red : ∀ {k₁ k₂ : ℕ+}, (k₁ : ℕ) ∣ (k₂ : ℕ) →
      (M ⧸ mulSubgroup M k₂) →+ (M ⧸ mulSubgroup M k₁) := fun {k₁ k₂} h =>
    QuotientAddGroup.lift (mulSubgroup M k₂) (QuotientAddGroup.mk' (mulSubgroup M k₁))
      (fun u hu => by
        rcases h with ⟨t, ht⟩
        rcases hu with ⟨w, hw⟩
        have hw' : (k₂ : ℕ) • w = u := hw
        have hmem : u ∈ mulSubgroup M k₁ := ⟨t • w, by
          change (k₁ : ℕ) • (t • w) = u; rw [← mul_nsmul', ← ht, hw']⟩
        change (u : M ⧸ mulSubgroup M k₁) = ((0 : M) : M ⧸ mulSubgroup M k₁)
        apply QuotientAddGroup.eq.mpr
        simpa using AddSubgroup.neg_mem _ hmem)
  have hred_comp : ∀ {k₁ k₂ k₃ : ℕ+} (h12 : (k₁ : ℕ) ∣ k₂) (h23 : (k₂ : ℕ) ∣ k₃) (c),
      red h12 (red h23 c) = red (dvd_trans h12 h23) c := by
    intro k₁ k₂ k₃ h12 h23 c
    obtain ⟨w, rfl⟩ := QuotientAddGroup.mk_surjective c
    rfl
  let F : ∀ k : ℕ+, Set (M ⧸ mulSubgroup M k) := fun k => { c | mulMap k c = y.1 (m * k) }
  have hF_nonempty : ∀ k : ℕ+, (F k).Nonempty := by
    intro k
    obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective (y.1 (m * k))
    have hbm : (b : M ⧸ mulSubgroup M m) = y.1 m := y.2 m (m * k) (dvd_mul_right _ _) b hb
    rw [hym] at hbm
    have hb_mem : -b + 0 ∈ mulSubgroup M m := QuotientAddGroup.eq.mp hbm
    have hb_mem' : b ∈ mulSubgroup M m := by simpa using AddSubgroup.neg_mem _ hb_mem
    rcases hb_mem' with ⟨c, hc⟩
    refine ⟨(c : M ⧸ mulSubgroup M k), ?_⟩
    change (((m : ℕ) • c : M) : M ⧸ mulSubgroup M ((m * k : ℕ+) : ℕ)) = y.1 (m * k)
    have hc' : (m : ℕ) • c = b := hc
    rw [hc', hb]
  have hF_red : ∀ {k₁ k₂ : ℕ+} (h : (k₁ : ℕ) ∣ k₂) {c}, c ∈ F k₂ → red h c ∈ F k₁ := by
    intro k₁ k₂ h c hc
    obtain ⟨w, rfl⟩ := QuotientAddGroup.mk_surjective c
    have h1 : (((m : ℕ) • w : M) : M ⧸ mulSubgroup M (m * k₂)) = y.1 (m * k₂) := hc
    have hdvd : ((m * k₁ : ℕ+) : ℕ) ∣ ((m * k₂ : ℕ+) : ℕ) := by
      simp only [PNat.mul_coe]; exact Nat.mul_dvd_mul_left (m : ℕ) h
    exact y.2 (m * k₁) (m * k₂) hdvd ((m : ℕ) • w) h1
  let fn : ℕ → ℕ+ := fun n => ⟨(n + 1).factorial, Nat.factorial_pos _⟩
  have hfn_dvd : ∀ {n₁ n₂ : ℕ}, n₁ ≤ n₂ → (fn n₁ : ℕ) ∣ (fn n₂ : ℕ) :=
    fun h => Nat.factorial_dvd_factorial (Nat.add_le_add_right h 1)
  let Good : ∀ n : ℕ, Set (M ⧸ mulSubgroup M (fn n)) := fun n =>
    { c | c ∈ F (fn n) ∧ ∀ (N : ℕ) (h : n ≤ N), ∃ d ∈ F (fn N), red (hfn_dvd h) d = c }
  have hGood_nonempty : ∀ n : ℕ, (Good n).Nonempty := by
    intro n
    have hfin := finite_quotient_mulSubgroup_fg M (fn n)
    let : Fintype (M ⧸ mulSubgroup M (fn n)) := Fintype.ofFinite _
    by_contra hemp
    have hfail : ∀ c : M ⧸ mulSubgroup M (fn n), c ∈ F (fn n) →
        ∃ (N : ℕ) (h : n ≤ N), ∀ d ∈ F (fn N), red (hfn_dvd h) d ≠ c := by
      intro c hc
      by_contra hall
      push Not at hall
      exact hemp ⟨c, hc, hall⟩
    let B : (M ⧸ mulSubgroup M (fn n)) → ℕ := fun c =>
      if hc : c ∈ F (fn n) then Classical.choose (hfail c hc) else n
    let Nmax : ℕ := max n (Finset.univ.sup B)
    have hn_le : n ≤ Nmax := le_max_left _ _
    obtain ⟨d, hd⟩ := hF_nonempty (fn Nmax)
    let c := red (hfn_dvd hn_le) d
    have hc : c ∈ F (fn n) := hF_red (hfn_dvd hn_le) hd
    have hB_le : B c ≤ Nmax := le_trans (Finset.le_sup (Finset.mem_univ c)) (le_max_right _ _)
    have hN₀_le : Classical.choose (hfail c hc) ≤ Nmax := by
      have hBc : B c = Classical.choose (hfail c hc) := by simp [B, hc]
      rw [← hBc]; exact hB_le
    let N₀ := Classical.choose (hfail c hc)
    let d₀ := red (hfn_dvd hN₀_le) d
    have hd₀ : d₀ ∈ F (fn N₀) := hF_red (hfn_dvd hN₀_le) hd
    rcases Classical.choose_spec (hfail c hc) with ⟨hN₀_ge, hN₀_ne⟩
    have hred_eq : red (hfn_dvd hN₀_ge) d₀ = c := hred_comp (hfn_dvd hN₀_ge) (hfn_dvd hN₀_le) d
    exact hN₀_ne d₀ hd₀ hred_eq
  have hGood_step : ∀ (n : ℕ) (c : M ⧸ mulSubgroup M (fn n)), c ∈ Good n →
      ∃ c' ∈ Good (n + 1), red (hfn_dvd (Nat.le_succ n)) c' = c := by
    intro n c hc
    have hfin := finite_quotient_mulSubgroup_fg M (fn (n + 1))
    let : Fintype (M ⧸ mulSubgroup M (fn (n + 1))) := Fintype.ofFinite _
    by_contra hno
    have hfail : ∀ c' : M ⧸ mulSubgroup M (fn (n + 1)),
        c' ∈ F (fn (n + 1)) ∧ red (hfn_dvd (Nat.le_succ n)) c' = c →
        ∃ (N : ℕ) (h : n + 1 ≤ N), ∀ d ∈ F (fn N), red (hfn_dvd h) d ≠ c' := by
      intro c' ⟨hc'F, hc'red⟩
      by_contra hall
      push Not at hall
      exact hno ⟨c', ⟨hc'F, hall⟩, hc'red⟩
    let B : (M ⧸ mulSubgroup M (fn (n + 1))) → ℕ := fun c' =>
      if h : c' ∈ F (fn (n + 1)) ∧ red (hfn_dvd (Nat.le_succ n)) c' = c
      then Classical.choose (hfail c' h) else n + 1
    let Nmax : ℕ := max (n + 1) (Finset.univ.sup B)
    have hn_le : n ≤ Nmax := le_trans (Nat.le_succ n) (le_max_left _ _)
    obtain ⟨d, hdF, hdred⟩ := hc.2 Nmax hn_le
    let c' := red (hfn_dvd (le_max_left _ _)) d
    have hc'F : c' ∈ F (fn (n + 1)) := hF_red (hfn_dvd (le_max_left _ _)) hdF
    have hc'red : red (hfn_dvd (Nat.le_succ n)) c' = c := by
      rw [hred_comp (hfn_dvd (Nat.le_succ n)) (hfn_dvd (le_max_left _ _))]; exact hdred
    have hcond : c' ∈ F (fn (n + 1)) ∧ red (hfn_dvd (Nat.le_succ n)) c' = c := ⟨hc'F, hc'red⟩
    have hB_le : B c' ≤ Nmax := le_trans (Finset.le_sup (Finset.mem_univ c')) (le_max_right _ _)
    have hN₀_le : Classical.choose (hfail c' hcond) ≤ Nmax := by
      have hBc' : B c' = Classical.choose (hfail c' hcond) := by simp [B, hcond]
      rw [← hBc']; exact hB_le
    let N₀ := Classical.choose (hfail c' hcond)
    let d₀ := red (hfn_dvd hN₀_le) d
    have hd₀F : d₀ ∈ F (fn N₀) := hF_red (hfn_dvd hN₀_le) hdF
    rcases Classical.choose_spec (hfail c' hcond) with ⟨hN₀_ge, hN₀_ne⟩
    have hred_eq : red (hfn_dvd hN₀_ge) d₀ = c' := hred_comp (hfn_dvd hN₀_ge) (hfn_dvd hN₀_le) d
    exact hN₀_ne d₀ hd₀F hred_eq
  let chain : ∀ n : ℕ, { c : M ⧸ mulSubgroup M (fn n) // c ∈ Good n } :=
    Nat.rec ⟨Classical.choose (hGood_nonempty 0), Classical.choose_spec (hGood_nonempty 0)⟩
      (fun n acc => ⟨Classical.choose (hGood_step n acc.1 acc.2),
        (Classical.choose_spec (hGood_step n acc.1 acc.2)).1⟩)
  have hchain_step : ∀ n : ℕ, red (hfn_dvd (Nat.le_succ n)) (chain (n + 1)).1 = (chain n).1 :=
    fun n => (Classical.choose_spec (hGood_step n (chain n).1 (chain n).2)).2
  have hchain_le : ∀ {n₁ n₂ : ℕ} (h : n₁ ≤ n₂),
      red (hfn_dvd h) (chain n₂).1 = (chain n₁).1 := by
    intro n₁ n₂ h
    induction h with
    | refl =>
      obtain ⟨w, hw⟩ := QuotientAddGroup.mk_surjective (chain n₁).1
      rw [← hw]; rfl
    | @step k hle ih =>
      rw [← ih, ← hchain_step k, hred_comp (hfn_dvd hle) (hfn_dvd (Nat.le_succ k))]
  have hdvd_fn : ∀ k : ℕ+, (k : ℕ) ∣ (fn (k : ℕ) : ℕ) := fun k =>
    Nat.dvd_factorial k.pos (Nat.le_succ (k : ℕ))
  let zVal : ∀ k : ℕ+, M ⧸ mulSubgroup M k := fun k => red (hdvd_fn k) (chain (k : ℕ)).1
  have hzCompat : IsCompatibleSystem zVal := by
    intro k₁ k₂ h12 w hw
    let N := max (k₁ : ℕ) (k₂ : ℕ)
    have h1N : (k₁ : ℕ) ∣ (fn N : ℕ) := dvd_trans (hdvd_fn k₁) (hfn_dvd (le_max_left _ _))
    have h2N : (k₂ : ℕ) ∣ (fn N : ℕ) := dvd_trans (hdvd_fn k₂) (hfn_dvd (le_max_right _ _))
    have hz1 : zVal k₁ = red h1N (chain N).1 := by
      dsimp [zVal]; rw [← hchain_le (le_max_left (k₁ : ℕ) (k₂ : ℕ)),
        hred_comp (hdvd_fn k₁) (hfn_dvd (le_max_left (k₁ : ℕ) (k₂ : ℕ)))]
    have hz2 : zVal k₂ = red h2N (chain N).1 := by
      dsimp [zVal]; rw [← hchain_le (le_max_right (k₁ : ℕ) (k₂ : ℕ)),
        hred_comp (hdvd_fn k₂) (hfn_dvd (le_max_right (k₁ : ℕ) (k₂ : ℕ)))]
    have hred12 : red h12 (zVal k₂) = zVal k₁ := by
      rw [hz1, hz2, hred_comp h12 h2N]
    rw [← hred12, ← hw]
    rfl
  let z : ProfiniteElem M := ⟨zVal, hzCompat⟩
  refine ⟨a, z, ?_⟩
  apply Subtype.ext
  funext k
  have hmk : ((m : ℕ) • z).1 k = y.1 k := by
    have hF_k : (chain (k : ℕ)).1 ∈ F (fn (k : ℕ)) := (chain (k : ℕ)).2.1
    obtain ⟨w, hw⟩ := QuotientAddGroup.mk_surjective (chain (k : ℕ)).1
    have hzw : (w : M ⧸ mulSubgroup M k) = z.1 k := by
      change (w : M ⧸ mulSubgroup M k) = red (hdvd_fn k) (chain (k : ℕ)).1
      rw [← hw]; rfl
    have hmw_mk : (((m : ℕ) • w : M) : M ⧸ mulSubgroup M (m * fn (k : ℕ))) = y.1 (m * fn (k : ℕ)) := by
      rw [← hw] at hF_k; exact hF_k
    have hdvd_k : (k : ℕ) ∣ ((m * fn (k : ℕ) : ℕ+) : ℕ) := by
      rw [PNat.mul_coe]; exact dvd_trans (hdvd_fn k) (dvd_mul_left _ _)
    have hmw_k : (((m : ℕ) • w : M) : M ⧸ mulSubgroup M k) = y.1 k :=
      y.2 k (m * fn (k : ℕ)) hdvd_k ((m : ℕ) • w) hmw_mk
    have hns : ((m : ℕ) • z).1 k = (m : ℕ) • (z.1 k) := rfl
    rw [hns, ← hzw]
    exact hmw_k
  change x.1 k = (toProfinite a).1 k + ((m : ℕ) • z).1 k
  rw [hmk]
  change x.1 k = (toProfinite a).1 k + (x.1 k - (toProfinite a).1 k)
  abel

end PoonenVoloch.Proofs
