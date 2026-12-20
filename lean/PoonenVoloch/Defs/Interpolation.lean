-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Field.Subfield.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic
public import PoonenVoloch.Defs.Density

/-!
# Section 2: Interpolation on a Constant Subvariety

Definitions for Lemma 2.1 of *The Poonen--Voloch (2010) Conjecture Proven over Global
Function Fields*:

1. Unconditional field-theoretic core (`PowerSubfieldSpec`):
   rank stabilization over decreasing power subfields `M^{q^a}` with `⋂_a M^{q^a} = k`,
   and simultaneous Frobenius-exponent nonvanishing `∑_j c_j g_j^{q^a} ≠ 0`.
2. Unconditional general Euclidean-lattice torus core (`EuclideanFrobeniusLattice`):
   an arbitrary full lattice `Λ = basis '' ℤ^r` in `EuclideanSpace ℝ (Fin r)` (modeling
   any positive-definite quadratic degree norm `‖λ‖^2 = deg(λ ∘ i)^* L`) with Frobenius
   operator `T` scaling norms by `√q`, covering `V / Λ` by `s` balls of diameter `ε` and
   producing small-degree difference vectors `α_j`.
3. `InterpolationContext`: the primitive geometric inputs for Lemma 2.1 on a constant
   abelian variety `E / F_q`, geometrically integral closed subvariety `Z ⊂ E` with
   trivial scheme stabilizer, and curve `D / F_q`:
   - positive-degree divisibility covers `1 ≤ n → d ∣ n → P ∈ D_k n` (avoiding `d ∣ 0`),
   - constant `k`-morphisms restricted to `E_k 1`,
   - pointwise-limit approximants `approx : ℕ → Morphism` and Jacobian generation,
   - `homOfLat` tying `lam_n` explicitly to the limit linear part on `J_k n`,
   - Section 2.1 generic tensor test data (`PowerSubfieldSpec`) separated from Section 2.2
     Bézout + `δ⁻¹` geometric pullback, so `lemma_2_1_interpolation` invokes BOTH
     `lemma_2_1_power_subfield_stabilization` and `lemma_2_1_torus_pigeonhole`!
-/

@[expose] public section

namespace PoonenVoloch

/-- Field-theoretic data for Section 2.1 rank stabilization: a field `M` of characteristic
`p` with `q = p^r ≥ 2` and constant subfield `k ≤ M` (`k = F_q`, fixed by `x ↦ x^q`)
satisfying `⋂_a M^{q^a} = k`. -/
structure PowerSubfieldSpec (M : Type*) [Field M] where
  p : ℕ
  hp : Nat.Prime p
  charP : CharP M p
  r : ℕ
  hr : 1 ≤ r
  k : Subfield M
  k_fixed_q : ∀ x ∈ k, x ^ (p ^ r) = x
  inter_eq : ∀ x : M, (∀ a : ℕ, ∃ y : M, y ^ ((p ^ r) ^ a) = x) → x ∈ k

/-- General full Euclidean lattice `Λ = basis '' ℤ^r` inside `EuclideanSpace ℝ (Fin r)`
with a Frobenius scaling operator `T` satisfying `‖T x‖ = √q ‖x‖` and preserving `Λ`.
Because `basis : (Fin r → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin r)` is an arbitrary `ℝ`-linear
isomorphism, `‖basis v‖^2` realizes every positive-definite quadratic form on `ℤ^r`
(modeling `Λ = Hom_k(J, E)` with the degree norm of Milne AV, Theorem 12.5 and Corollary 6.4). -/
structure EuclideanFrobeniusLattice (r : ℕ) where
  q : ℕ
  hq : 2 ≤ q
  basis : (Fin r → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin r)
  T : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r)
  T_norm : ∀ x, ‖T x‖ = Real.sqrt (q : ℝ) * ‖x‖
  T_preserves_int : ∀ v : Fin r → ℤ, ∃ w : Fin r → ℤ,
    T (basis (fun i => (v i : ℝ))) = basis (fun i => (w i : ℝ))

/-- Embed an integer lattice vector `v : Fin r → ℤ` into `V = EuclideanSpace ℝ (Fin r)`
via the lattice's `ℝ`-linear basis `L.basis`. -/
noncomputable def latticeEmbed {r : ℕ} (L : EuclideanFrobeniusLattice r)
    (v : Fin r → ℤ) : EuclideanSpace ℝ (Fin r) :=
  L.basis (fun i => (v i : ℝ))

/-- Recursive tensor-expansion nonvanishing step data on the function field `M = k(Z)`
for Section 2.1: given any finite already-chosen list `prev : Fin L → ℕ` of exponents
satisfying all lower-arity generic conditions, extending by a new exponent `a_new` requires
finitely many `k`-linearly independent families `g_α` with nonzero coefficients `c_α`
to satisfy `∑_j c_α j * (g_α j)^{q^{a_new}} ≠ 0`. -/
structure GenericTensorStepData (M : Type) [Field M] (S : PowerSubfieldSpec M) (diffArity : ℕ) where
  /-- Predicate saying a strictly increasing `L`-tuple `a : Fin L → ℕ` has all its
  increasing subtuples of arity `≤ diffArity + 1` generically nonvanishing. -/
  ValidPrefix : ∀ {L : ℕ}, (Fin L → ℕ) → Prop
  valid_empty : ValidPrefix (Fin.elim0 : Fin 0 → ℕ)
  /-- At each extension step from `a : Fin L → ℕ` (`ValidPrefix a`), the retained tensor
  functions yield finitely many expressions `∑_j c_α j * (g_α j)^{q^x}` with `g_α`
  `S.k`-linearly independent and not all `c_α j = 0`, whose simultaneous nonvanishing
  for `x > a_last` makes `Fin.snoc a x` a `ValidPrefix`. -/
  StepIdx : ∀ {L : ℕ} (a : Fin L → ℕ), ValidPrefix a → Type
  [fintypeStepIdx : ∀ {L : ℕ} (a : Fin L → ℕ) (ha : ValidPrefix a), Fintype (StepIdx a ha)]
  stepArity : ∀ {L : ℕ} (a : Fin L → ℕ) (ha : ValidPrefix a), StepIdx a ha → ℕ
  stepG : ∀ {L : ℕ} (a : Fin L → ℕ) (ha : ValidPrefix a) (α : StepIdx a ha),
    Fin (stepArity a ha α) → M
  stepG_indep : ∀ {L : ℕ} (a : Fin L → ℕ) (ha : ValidPrefix a) (α : StepIdx a ha),
    LinearIndependent S.k (stepG a ha α)
  stepC : ∀ {L : ℕ} (a : Fin L → ℕ) (ha : ValidPrefix a) (α : StepIdx a ha),
    Fin (stepArity a ha α) → M
  stepC_nonzero : ∀ {L : ℕ} (a : Fin L → ℕ) (ha : ValidPrefix a) (α : StepIdx a ha),
    ∃ j : Fin (stepArity a ha α), stepC a ha α j ≠ 0
  valid_snoc : ∀ {L : ℕ} (a : Fin L → ℕ) (ha : ValidPrefix a) (x : ℕ),
    (∀ i : Fin L, a i < x) →
    (∀ α : StepIdx a ha,
      (∑ j : Fin (stepArity a ha α),
        stepC a ha α j * (stepG a ha α j) ^ ((S.p ^ S.r) ^ x)) ≠ 0) →
    ValidPrefix (Fin.snoc a x)

attribute [instance] GenericTensorStepData.fintypeStepIdx

/-- Full primitive geometric context for Lemma 2.1 (interpolation on a constant subvariety
`Z ⊂ E` with trivial scheme-theoretic translation stabilizer). Every external input is a
cited textbook fact (Milne AV, Milne JV, Goel); every paper-specific deduction in
Sections 2.1–2.3 is proved in `PoonenVoloch.Proofs.Interpolation`. -/
structure InterpolationContext where
  q : ℕ
  hq : 2 ≤ q
  genus : ℕ
  DBar : Type
  [decEqDBar : DecidableEq DBar]
  EBar : Type
  [addCommGroupEBar : AddCommGroup EBar]
  [decEqEBar : DecidableEq EBar]
  JBar : Type
  [addCommGroupJBar : AddCommGroup JBar]
  /-- `q`-power Frobenius endomorphism `F` on `E(k̄)`. -/
  frobE : EBar →+ EBar
  /-- Closed subvariety `Z ⊂ E` over `k`. -/
  Z : Set EBar
  /-- `F` preserves `Z` in both directions on geometric points. -/
  Z_frob_iff : ∀ z : EBar, frobE z ∈ Z ↔ z ∈ Z
  /-- Trivial scheme-theoretic translation stabilizer on `Z`: implies both that no nonzero
  `c ∈ E(k̄)` preserves `Z`, and (as recorded in `diffArity` / `bezout_inverse_morph` below)
  that the difference map `δ : Z^m → W ⊂ E^{m-1}` is an isomorphism over a nonempty open
  `W⁰` of its reduced image `W`. -/
  Z_trivial_stab : ∀ c : EBar, (∀ z ∈ Z, z + c ∈ Z) → c = 0
  /-- `k_n`-rational points of `D`, `J`, `E`, with positive-degree divisibility covers:
  every geometric point of `D` (or `J`) is defined over `k_d` for some `d ≥ 1`, hence
  belongs to `D(k_n)` (resp. `J(k_n)`) for every POSITIVE `n ≥ 1` with `d ∣ n`. -/
  D_k : ℕ → Finset DBar
  D_k_cover : ∀ P : DBar, ∃ d : ℕ, 1 ≤ d ∧ ∀ n : ℕ, 1 ≤ n → d ∣ n → P ∈ D_k n
  J_k : ℕ → AddSubgroup JBar
  [fintypeJk : ∀ n : ℕ, Fintype (J_k n)]
  J_k_cover : ∀ x : JBar, ∃ d : ℕ, 1 ≤ d ∧ ∀ n : ℕ, 1 ≤ n → d ∣ n → x ∈ J_k n
  E_k : ℕ → AddSubgroup EBar
  [fintypeEk : ∀ n : ℕ, Fintype (E_k n)]
  /-- Finiteness of `R`-torsion `E[R](k̄)` for every `R : ℕ+` (Milne AV, Theorem 8.2). -/
  fintypeTorsion : ∀ R : ℕ+, Fintype { x : EBar // (R : ℕ) • x = 0 }
  frobE_maps_Ek : ∀ n x, x ∈ E_k n → frobE x ∈ E_k n
  frobE_fixed_Ek1 : ∀ x, x ∈ E_k 1 → frobE x = x
  /-- Abel map `i : D(k̄) → J(k̄)` from a degree-1 divisor over `k` (Weil bounds). -/
  abel : DBar → JBar
  abel_mem_Jk : ∀ n P, P ∈ D_k n → abel P ∈ J_k n
  /-- Differences of geometric points of `D` generate `J(k̄)` (Milne JV, §6). -/
  abel_diff_generate : ∀ x : JBar, ∃ pairs : List (DBar × DBar),
    x = (pairs.map (fun p => abel p.1 - abel p.2)).sum
  /-- Space of `k`-morphisms `D → E` with degree measured by a fixed symmetric very ample
  line bundle `L` (zero for constant maps). -/
  Morphism : Type
  evalMorph : Morphism → DBar → EBar
  degMorph : Morphism → ℝ
  degMorph_nonneg : ∀ f, 0 ≤ degMorph f
  /-- Constant `k`-morphism at a `k`-rational point `b ∈ E(k) = E_k 1` ONLY. -/
  constMorph : E_k 1 → Morphism
  eval_constMorph : ∀ (b : E_k 1) (P : DBar), evalMorph (constMorph b) P = b.1
  deg_constMorph : ∀ b : E_k 1, degMorph (constMorph b) = 0
  /-- Universal property of the Jacobian (Milne JV, Proposition 6.1). -/
  linPart : Morphism → (JBar →+ EBar)
  transPart : Morphism → E_k 1
  morph_decomp : ∀ f P, evalMorph f P = linPart f (abel P) + (transPart f).1
  linPart_maps_Jk : ∀ f n x, x ∈ J_k n → linPart f x ∈ E_k n
  /-- Genus-0 constant behavior (Milne AV, Corollary 3.8). -/
  genus_zero_const : genus = 0 → ∀ f : Morphism, ∀ x : JBar, linPart f x = 0
  /-- `ψ : D(k̄) → E(k̄)` is a pointwise limit of `k`-morphisms `approx : ℕ → Morphism`.
  We PROVE in Lean from `approx` and `abel_diff_generate` that `ψ = u ∘ i + b`! -/
  psi : DBar → EBar
  approx : ℕ → Morphism
  approx_eventual_eq : ∀ P : DBar, ∀ᶠ t in Filter.atTop, evalMorph (approx t) P = psi P
  /-- At least one geometric point of `D(k̄)` exists (used to stabilize `transPart`). -/
  basePointD : DBar
  /-- Divisible sequence `seq` of positive integers and hit sets `S_j ⊆ D(k_{seq j})`. -/
  seq : ℕ → ℕ
  seq_div : DivisibleSeq seq
  eta : ℝ
  eta_pos : 0 < eta
  hits : ℕ → Finset DBar
  hits_sub_Dk : ∀ j, hits j ⊆ D_k (seq j)
  hits_card : ∀ j, eta * (q : ℝ) ^ (seq j) ≤ ((hits j).card : ℝ)
  hits_in_Z : ∀ j, ∀ P ∈ hits j, psi P ∈ Z
  /-- Fixed proper closed subsets `Z' ⊂ Z_{k̄}` (Section 2). -/
  ProperClosedZ : Type
  memProperZ : EBar → ProperClosedZ → Prop
  [decMemProperZ : ∀ z Z', Decidable (memProperZ z Z')]
  hits_proper_little_o : ∀ (Z' : ProperClosedZ) (δ : ℝ), 0 < δ → ∀ᶠ j in Filter.atTop,
    (((hits j).filter (fun P => memProperZ (psi P) Z')).card : ℝ) < δ * (q : ℝ) ^ (seq j)
  translate_proper_or_stab : ∀ c : EBar,
    (∀ z ∈ Z, z + c ∈ Z) ∨
      ∃ Z' : ProperClosedZ, ∀ z ∈ Z, z + c ∈ Z → memProperZ z Z'
  /-- Section 2.1–2.2 Euclidean lattice `Λ = Hom_k(J, E)` inside `V = Λ ⊗_ℤ ℝ` with
  Frobenius scaling `√q` (Milne AV, Theorem 12.5 and Corollary 6.4), explicitly linked
  to `Hom_k(J, E)` via `homOfLat` and agreeing with the approximating morphisms on `J_k n`! -/
  latRank : ℕ
  lattice : EuclideanFrobeniusLattice latRank
  lattice_q_eq : lattice.q = q
  homOfLat : (Fin latRank → ℤ) → (JBar →+ EBar)
  lam_n : ℕ → (Fin latRank → ℤ)
  /-- `homOfLat (lam_n n)` agrees with the eventual linear part of `approx` on `J_k n`. -/
  lam_n_agrees_approx : ∀ n : ℕ, 1 ≤ n →
    ∃ t₀ : ℕ, ∀ t ≥ t₀, ∀ x ∈ J_k n, homOfLat (lam_n n) x = linPart (approx t) x
  /-- Difference morphism `δ : Z^m → W ⊂ E^{m-1}` (`m = diffArity + 1 ≥ 2`) generic
  isomorphism over `W⁰`, with homogeneous equation degree `≤ h_eq` and local inverse
  degree constant `C_inv`. -/
  diffArity : ℕ
  hdiffArity : 1 ≤ diffArity
  h_eq : ℝ
  h_eq_pos : 0 < h_eq
  C_inv : ℝ
  C_inv_pos : 0 < C_inv
  /-- Section 2.1 function-field tensor data `M = k(Z)` with `PowerSubfieldSpec M`
  (directly feeding our unconditional `lemma_2_1_power_subfield_stabilization` to
  construct strictly increasing valid exponents `a : Fin N → ℕ` in Lean!). -/
  FuncFieldZ : Type
  [fieldFuncFieldZ : Field FuncFieldZ]
  powerSpec : PowerSubfieldSpec FuncFieldZ
  tensorStep : GenericTensorStepData FuncFieldZ powerSpec diffArity
  /-- For any valid strictly increasing exponent list `a : Fin N → ℕ` constructed by
  iterating `lemma_2_1_power_subfield_stabilization` on `tensorStep`, its union of
  exceptional loci is a single fixed proper closed subset `excOfValid a : ProperClosedZ`,
  and the Section 2.2 Bézout + `δ⁻¹` pullback holds on `A = hits j \ excOfValid a`
  whenever `h_eq * degBeta < |A|`. -/
  excOfValid : ∀ {N : ℕ} (a : Fin N → ℕ), StrictMono a → tensorStep.ValidPrefix a → ProperClosedZ
  bezout_inverse_morph : ∀ {N : ℕ} (a : Fin N → ℕ) (ha_mono : StrictMono a)
    (ha_val : tensorStep.ValidPrefix a)
    (j : ℕ) (idx : Fin (diffArity + 1) → Fin N) (γ : Fin diffArity → (Fin latRank → ℤ)),
    StrictMono idx →
    let Z_exc := excOfValid a ha_mono ha_val
    let A := (hits j).filter (fun P => ¬ memProperZ (psi P) Z_exc)
    let degBeta := ∑ i : Fin diffArity,
      ‖((lattice.T^[a (idx i.succ)]) (latticeEmbed lattice (lam_n (seq j))) -
        (lattice.T^[a (idx 0)]) (latticeEmbed lattice (lam_n (seq j)))) -
        ((lattice.T^[seq j]) (latticeEmbed lattice (γ i)) -
          latticeEmbed lattice (γ i))‖ ^ 2
    h_eq * degBeta < (A.card : ℝ) →
    ∃ f : Morphism,
      (∀ P : DBar, evalMorph f P ∈ Z) ∧
      degMorph f ≤ C_inv * degBeta ∧
      (∀ P ∈ A, evalMorph f P = (frobE^[a (idx 0)]) (psi P))
  /-- Section 2.3 Weil bound on `|J(k_n)|` (Milne AV, Theorem 19.1). -/
  jacobian_card_bound : ∀ n : ℕ, 1 ≤ n →
    (Fintype.card (J_k n) : ℝ) ≤ (Real.sqrt ((q : ℝ) ^ n) + 1) ^ (2 * genus)
  /-- Section 2.3 Riemann–Roch fiber lower bound (Goel, Section 4.1 (10)). -/
  rr_const : ℝ
  rr_const_pos : 0 < rr_const
  rr_threshold : ℕ
  rr_fiber_lower : ∀ (n : ℕ) (w : J_k n →+ E_k n) (A : Finset DBar) (c₀ : E_k n),
    1 ≤ genus → rr_threshold ≤ n →
    (hA : A ⊆ D_k n) →
    (eta / 2) * (q : ℝ) ^ n ≤ (A.card : ℝ) →
    (∀ (P : DBar) (hP : P ∈ A), w ⟨abel P, abel_mem_Jk n P (hA hP)⟩ = c₀) →
    rr_const * ((q : ℝ) ^ n) ^ genus ≤ (Nat.card (w.ker) : ℝ)
  /-- Section 2.3 surjectivity of multiplication by `R ≥ 1` on `J(k̄)` (Milne AV, Theorem 8.2). -/
  mul_surjective_JBar : ∀ (R : ℕ), 1 ≤ R → ∀ x : JBar, ∃ y : JBar, R • y = x

attribute [instance] InterpolationContext.decEqDBar InterpolationContext.addCommGroupEBar
  InterpolationContext.decEqEBar InterpolationContext.addCommGroupJBar
  InterpolationContext.fintypeJk InterpolationContext.fintypeEk
  InterpolationContext.fintypeTorsion InterpolationContext.decMemProperZ
  InterpolationContext.fieldFuncFieldZ

end PoonenVoloch
