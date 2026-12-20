-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Field.Subfield.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Conditional interpolation from nonconcentrated hits (lower bound `η · q^n`)

Conditional form of Lemma 2.1 of Dave Goel, *The Poonen–Voloch (2010) Conjecture Proven
over Global Function Fields* (v2, Zenodo 25460241; Concept DOI 10.5281/zenodo.25454767),
Section 2 (lines 223–243; proof lines 251–412).

The theorem `PoonenVoloch.Paper.lemma_2_1_from_sources` applies to every record
`S : Lemma21SourceInputs` satisfying the laws declared below:
- `DBar` is an abstract set of points, `JBar` and `EBar` are additive commutative groups,
  and `Z` is a subset of `EBar`.
- Along the divisible sequence `seq`, at each index `j` the hit set `hits j ⊆ D_k (seq j)`
  has cardinality at least `η * q ^ (seq j)` (`η > 0`), and hits landing in each fixed
  designated proper subset `Z'` satisfy `# {P ∈ hits j | psi P ∈ Z'} = o(q ^ (seq j))`.
  No upper cardinality bound on `D_k n` is assumed; the lower bound is normalized strictly
  against `q ^ n` (not as a fraction of all points of `D_k n`).
- Both point-level translation stabilizer triviality `Z_trivial_stab` (direct input premise
  at `PoonenVoloch/Defs/SourcePrimitives.lean` line 101) and the ordered closed-subscheme
  stabilizer identity `stabZ_eq_origin` are explicit fields of `Lemma21SourceInputs`.
  (The separate conversion `Lemma21PreStabInputs.toLemma21SourceInputs` at
  `SourcePrimitives.lean` lines 436–451 derives `Z_trivial_stab` from `stabZ = reducedOrigin`
  for the library's Section 3 application; that conversion is outside this comparison.)
- Generic tensor tests, the Zariski's Main Theorem / Nakayama generic isomorphism criterion,
  Bézout factoring, smooth-curve inverse extension, Jacobian point-count bounds, and
  large-fibre lower bounds enter explicitly as structure fields.
- No concrete realization by curves, Jacobians, or abelian varieties is supplied or
  certified here, and no Section 3 descent, Section 1/Corollary 1.2 density, or full
  Poonen–Voloch conclusion is asserted.
-/

@[expose] public section

namespace PoonenVoloch

/-- A sequence of positive integers is divisible if every term is positive, it tends to
infinity, and every fixed positive integer divides all sufficiently late terms. -/
def DivisibleSeq (seq : ℕ → ℕ) : Prop :=
  (∀ j : ℕ, 1 ≤ seq j) ∧
    Filter.Tendsto seq Filter.atTop Filter.atTop ∧
    ∀ d : ℕ, 0 < d → ∀ᶠ j in Filter.atTop, d ∣ seq j

/-- A characteristic-`p` field with a subfield `k` fixed by the `q`-power map (`q = p^r`)
containing every element that admits `q^a`-th roots for all `a : ℕ`. No assertion that `k`
has cardinality `q` is needed. -/
structure PowerSubfieldSpec (M : Type*) [Field M] where
  p : ℕ
  hp : Nat.Prime p
  charP : CharP M p
  r : ℕ
  hr : 1 ≤ r
  k : Subfield M
  k_fixed_q : ∀ x ∈ k, x ^ (p ^ r) = x
  inter_eq : ∀ x : M, (∀ a : ℕ, ∃ y : M, y ^ ((p ^ r) ^ a) = x) → x ∈ k

/-- Full Euclidean lattice `Λ = basis '' ℤ^r` inside `EuclideanSpace ℝ (Fin r)` equipped
with a linear scaling operator `T` satisfying `‖T x‖ = √q ‖x‖` and preserving `Λ`.
Because `basis` is an arbitrary `ℝ`-linear isomorphism, `‖basis v‖^2` realizes any
positive-definite quadratic form on `ℤ^r` (intended to model `Hom_k(J, E)` with the
degree norm of Milne, *Abelian Varieties*, Theorem 12.5 and Corollary 6.4). -/
structure EuclideanFrobeniusLattice (r : ℕ) where
  q : ℕ
  hq : 2 ≤ q
  basis : (Fin r → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin r)
  T : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r)
  T_norm : ∀ x, ‖T x‖ = Real.sqrt (q : ℝ) * ‖x‖
  T_preserves_int : ∀ v : Fin r → ℤ, ∃ w : Fin r → ℤ,
    T (basis (fun i => (v i : ℝ))) = basis (fun i => (w i : ℝ))

/-- Embed an integer vector `v : Fin r → ℤ` into `EuclideanSpace ℝ (Fin r)` via `L.basis`. -/
noncomputable def latticeEmbed {r : ℕ} (L : EuclideanFrobeniusLattice r)
    (v : Fin r → ℤ) : EuclideanSpace ℝ (Fin r) :=
  L.basis (fun i => (v i : ℝ))

/-- Recursive tensor-expansion nonvanishing step data on a field `M` with `PowerSubfieldSpec`:
extending any admissible prefix `a : Fin L → ℕ` by `x > a i` requires finitely many
`S.k`-linearly independent tuples `stepG` with not-all-zero coefficients `stepC` to satisfy
`∑_j c_α j * (g_α j)^{q^x} ≠ 0`. -/
structure GenericTensorStepData (M : Type) [Field M] (S : PowerSubfieldSpec M) (diffArity : ℕ) where
  /-- Abstract admissibility predicate on finite exponent tuples; strict monotonicity is
  enforced separately in the construction. -/
  ValidPrefix : ∀ {L : ℕ}, (Fin L → ℕ) → Prop
  valid_empty : ValidPrefix (Fin.elim0 : Fin 0 → ℕ)
  /-- Finite family of nonvanishing conditions governing extension from `a` by `x > a i`. -/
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

/-- Difference map `δ : E^{k+1} → E^k`, `(z_0, ..., z_k) ↦ (z_1 - z_0, ..., z_k - z_0)`. -/
def diffMap {EBar : Type} [AddCommGroup EBar] {k : ℕ}
    (z : Fin (k + 1) → EBar) : Fin k → EBar :=
  fun i => z i.succ - z 0

/-- Iterated translate intersection `⋂_{i=0}^k (Z - z_i)` in an abstract ordered system
`ClosedSubE` (intended to model the scheme-theoretic difference fiber over `δ(z)`). -/
def finiteInterTrans {ClosedSubE EBar : Type}
    (interSub : ClosedSubE → ClosedSubE → ClosedSubE)
    (translateSub : ClosedSubE → EBar → ClosedSubE)
    (Z_sub : ClosedSubE) : ∀ {k : ℕ}, (Fin (k + 1) → EBar) → ClosedSubE
  | 0, z => translateSub Z_sub (z 0)
  | _ + 1, z => interSub (finiteInterTrans interSub translateSub Z_sub (fun i => z i.castSucc))
      (translateSub Z_sub (z (Fin.last _)))

/-- Complete input record for the conditional interpolation theorem
`PoonenVoloch.Paper.lemma_2_1_from_sources`. All fields below are explicit hypotheses:
- `psi` is the eventual pointwise limit of `approx`.
- Along the divisible sequence `seq`, `hits j ⊆ D_k (seq j)` maps into `Z`, satisfies the
  explicit lower bound `eta * q ^ (seq j) ≤ (hits j).card` (`eta > 0`, normalized by `q^n`
  with no upper bound on `|D_k n|`), and has `o(q ^ (seq j))` hits in each fixed designated
  proper subset `Z' : ProperClosedZ`.
- Both point-level translation stabilizer triviality (`Z_trivial_stab`) and the ordered
  intersection stabilizer identity (`stabZ_eq_origin`) are assumed directly as fields here.
- Lattice, well-founded intersection, generic isomorphism (`zmt_nakayama_generic_iso`),
  tensor-step, Bézout, inverse-extension, Jacobian cardinality, large-fibre, and division
  laws are explicit assumptions on these abstract data. -/
structure Lemma21SourceInputs where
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
  frobE : EBar →+ EBar
  Z : Set EBar
  Z_frob_iff : ∀ z : EBar, frobE z ∈ Z ↔ z ∈ Z
  /-- Direct input premise: no nonzero translate preserves `Z` pointwise. -/
  Z_trivial_stab : ∀ c : EBar, (∀ z ∈ Z, z + c ∈ Z) → c = 0
  D_k : ℕ → Finset DBar
  D_k_cover : ∀ P : DBar, ∃ d : ℕ, 1 ≤ d ∧ ∀ n : ℕ, 1 ≤ n → d ∣ n → P ∈ D_k n
  J_k : ℕ → AddSubgroup JBar
  [fintypeJk : ∀ n : ℕ, Fintype (J_k n)]
  J_k_cover : ∀ x : JBar, ∃ d : ℕ, 1 ≤ d ∧ ∀ n : ℕ, 1 ≤ n → d ∣ n → x ∈ J_k n
  E_k : ℕ → AddSubgroup EBar
  [fintypeEk : ∀ n : ℕ, Fintype (E_k n)]
  fintypeTorsion : ∀ R : ℕ+, Fintype { x : EBar // (R : ℕ) • x = 0 }
  frobE_maps_Ek : ∀ n x, x ∈ E_k n → frobE x ∈ E_k n
  frobE_fixed_Ek1 : ∀ x, x ∈ E_k 1 → frobE x = x
  abel : DBar → JBar
  abel_mem_Jk : ∀ n P, P ∈ D_k n → abel P ∈ J_k n
  abel_diff_generate : ∀ x : JBar, ∃ pairs : List (DBar × DBar),
    x = (pairs.map (fun p => abel p.1 - abel p.2)).sum
  Morphism : Type
  evalMorph : Morphism → DBar → EBar
  degMorph : Morphism → ℝ
  degMorph_nonneg : ∀ f, 0 ≤ degMorph f
  constMorph : E_k 1 → Morphism
  eval_constMorph : ∀ (b : E_k 1) (P : DBar), evalMorph (constMorph b) P = b.1
  deg_constMorph : ∀ b : E_k 1, degMorph (constMorph b) = 0
  linPart : Morphism → (JBar →+ EBar)
  transPart : Morphism → E_k 1
  morph_decomp : ∀ f P, evalMorph f P = linPart f (abel P) + (transPart f).1
  linPart_maps_Jk : ∀ f n x, x ∈ J_k n → linPart f x ∈ E_k n
  genus_zero_const : genus = 0 → ∀ f : Morphism, ∀ x : JBar, linPart f x = 0
  psi : DBar → EBar
  approx : ℕ → Morphism
  approx_eventual_eq : ∀ P : DBar, ∀ᶠ t in Filter.atTop, evalMorph (approx t) P = psi P
  basePointD : DBar
  seq : ℕ → ℕ
  seq_div : DivisibleSeq seq
  eta : ℝ
  eta_pos : 0 < eta
  hits : ℕ → Finset DBar
  hits_sub_Dk : ∀ j, hits j ⊆ D_k (seq j)
  /-- Exact lower bound `η · q^(seq j) ≤ #(hits j)` (normalized against `q^n`, not `|D_k n|`). -/
  hits_card : ∀ j, eta * (q : ℝ) ^ (seq j) ≤ ((hits j).card : ℝ)
  hits_in_Z : ∀ j, ∀ P ∈ hits j, psi P ∈ Z
  ProperClosedZ : Type
  memProperZ : EBar → ProperClosedZ → Prop
  [decMemProperZ : ∀ z Z', Decidable (memProperZ z Z')]
  hits_proper_little_o : ∀ (Z' : ProperClosedZ) (δ : ℝ), 0 < δ → ∀ᶠ j in Filter.atTop,
    (((hits j).filter (fun P => memProperZ (psi P) Z')).card : ℝ) < δ * (q : ℝ) ^ (seq j)
  translate_proper_or_stab : ∀ c : EBar,
    (∀ z ∈ Z, z + c ∈ Z) ∨
      ∃ Z' : ProperClosedZ, ∀ z ∈ Z, z + c ∈ Z → memProperZ z Z'
  /-- Lattice `Λ` with additive realization `homOfLat` and integer Frobenius operator `T_int`. -/
  latRank : ℕ
  lattice : EuclideanFrobeniusLattice latRank
  lattice_q_eq : lattice.q = q
  T_int : (Fin latRank → ℤ) →+ (Fin latRank → ℤ)
  T_int_compat : ∀ v : Fin latRank → ℤ,
    latticeEmbed lattice (T_int v) = lattice.T (latticeEmbed lattice v)
  homOfLat : (Fin latRank → ℤ) →+ (JBar →+ EBar)
  homOfLat_frob : ∀ (v : Fin latRank → ℤ) (x : JBar),
    homOfLat (T_int v) x = frobE (homOfLat v x)
  /-- Every lattice homomorphism fixes `J_k n` under `frobE^[n]`. -/
  homOfLat_frob_pow_eq_on_Jk : ∀ (v : Fin latRank → ℤ) (n : ℕ) (x : JBar),
    1 ≤ n → x ∈ J_k n → (frobE^[n]) (homOfLat v x) = homOfLat v x
  lam_n : ℕ → (Fin latRank → ℤ)
  lam_n_agrees_approx : ∀ n : ℕ, 1 ≤ n →
    ∃ t₀ : ℕ, ∀ t ≥ t₀, ∀ x ∈ J_k n, homOfLat (lam_n n) x = linPart (approx t) x
  /-- Well-founded ordered system `ClosedSubE` with trivial stabilizer `stabZ = reducedOrigin`,
  from which the proof extracts a finite `(k + 1)`-tuple (`k ≥ 1`) in `Z` with
  `finiteInterTrans ... z = reducedOrigin`. -/
  Z_nonempty : Z.Nonempty
  ClosedSubE : Type
  [poClosedSubE : PartialOrder ClosedSubE]
  [wfClosedSubE : WellFoundedLT ClosedSubE]
  Z_sub : ClosedSubE
  reducedOrigin : ClosedSubE
  stabZ : ClosedSubE
  stabZ_eq_origin : stabZ = reducedOrigin
  interSub : ClosedSubE → ClosedSubE → ClosedSubE
  interSub_le_left : ∀ A B, interSub A B ≤ A
  interSub_le_right : ∀ A B, interSub A B ≤ B
  le_interSub : ∀ T A B, T ≤ A → T ≤ B → T ≤ interSub A B
  translateSub : ClosedSubE → EBar → ClosedSubE
  origin_le_translate : ∀ z ∈ Z, reducedOrigin ≤ translateSub Z_sub z
  /-- Characterization of `stabZ`: any element `T` below `translateSub Z_sub z` for all
  `z ∈ Z` satisfies `T ≤ stabZ`. -/
  stab_char : ∀ T : ClosedSubE, (∀ z ∈ Z, T ≤ translateSub Z_sub z) → T ≤ stabZ
  /-- Characteristic-`p` field with `p^r = q` for Section 2.1 power-subfield stabilization. -/
  FuncFieldZ : Type
  [fieldFuncFieldZ : Field FuncFieldZ]
  powerSpec : PowerSubfieldSpec FuncFieldZ
  power_q_eq : powerSpec.p ^ powerSpec.r = q
  /-- Difference image `WOf k ⊆ E^k` and predicate `IsNonemptyOpenIso` for an open locus
  `W0 ⊆ WOf k` with first-coordinate inverse `invFirst`. -/
  WOf : ∀ k : ℕ, Set (Fin k → EBar)
  diffMap_mem_WOf : ∀ (k : ℕ) (z : Fin (k + 1) → EBar), (∀ i, z i ∈ Z) → diffMap z ∈ WOf k
  IsNonemptyOpenIso : ∀ k : ℕ, Set (Fin k → EBar) → ((Fin k → EBar) → EBar) → Prop
  isNonemptyOpenIso_sub : ∀ {k W0 invFirst}, IsNonemptyOpenIso k W0 invFirst → W0 ⊆ WOf k
  isNonemptyOpenIso_inv : ∀ {k W0 invFirst}, IsNonemptyOpenIso k W0 invFirst →
    ∀ z : Fin (k + 1) → EBar, (∀ i, z i ∈ Z) → diffMap z ∈ W0 → invFirst (diffMap z) = z 0
  /-- Generic isomorphism criterion (modeling Zariski's Main Theorem + Nakayama):
  for `k ≥ 1`, a finite tuple in `Z` whose translate intersection equals `reducedOrigin`
  yields `(W0, invFirst)` satisfying `IsNonemptyOpenIso k W0 invFirst`. -/
  zmt_nakayama_generic_iso : ∀ (k : ℕ), 1 ≤ k →
    (∃ z : Fin (k + 1) → EBar, (∀ i, z i ∈ Z) ∧
      finiteInterTrans interSub translateSub Z_sub z = reducedOrigin) →
    ∃ (W0 : Set (Fin k → EBar)) (invFirst : (Fin k → EBar) → EBar),
      IsNonemptyOpenIso k W0 invFirst
  /-- For any `k ≥ 1` and `(W0, invFirst)` with `IsNonemptyOpenIso`: generic tensor-step data,
  exceptional locus `excOfValidOf`, Bézout constant `h_eq_of`, and extension constant `C_inv_of`. -/
  tensorStepOf : ∀ (k : ℕ) (_ : 1 ≤ k) (W0 : Set (Fin k → EBar)) (invFirst : (Fin k → EBar) → EBar),
    IsNonemptyOpenIso k W0 invFirst → GenericTensorStepData FuncFieldZ powerSpec k
  excOfValidOf : ∀ (k : ℕ) (hk : 1 ≤ k) (W0 : Set (Fin k → EBar)) (invFirst : (Fin k → EBar) → EBar)
    (hiso : IsNonemptyOpenIso k W0 invFirst) {N : ℕ} (a : Fin N → ℕ),
    StrictMono a → (tensorStepOf k hk W0 invFirst hiso).ValidPrefix a → ProperClosedZ
  good_tuple_in_W0Of : ∀ (k : ℕ) (hk : 1 ≤ k) (W0 : Set (Fin k → EBar)) (invFirst : (Fin k → EBar) → EBar)
    (hiso : IsNonemptyOpenIso k W0 invFirst) {N : ℕ} (a : Fin N → ℕ) (ha_mono : StrictMono a)
    (ha_val : (tensorStepOf k hk W0 invFirst hiso).ValidPrefix a) (idx : Fin (k + 1) → Fin N),
    StrictMono idx →
    ∀ z ∈ Z, ¬ memProperZ z (excOfValidOf k hk W0 invFirst hiso a ha_mono ha_val) →
      diffMap (fun i => (frobE^[a (idx i)]) z) ∈ W0
  h_eq_of : ∀ (k : ℕ) (_ : 1 ≤ k) (W0 : Set (Fin k → EBar)) (invFirst : (Fin k → EBar) → EBar),
    IsNonemptyOpenIso k W0 invFirst → ℝ
  h_eq_of_pos : ∀ k hk W0 invFirst hiso, 0 < h_eq_of k hk W0 invFirst hiso
  C_inv_of : ∀ (k : ℕ) (_ : 1 ≤ k) (W0 : Set (Fin k → EBar)) (invFirst : (Fin k → EBar) → EBar),
    IsNonemptyOpenIso k W0 invFirst → ℝ
  C_inv_of_pos : ∀ k hk W0 invFirst hiso, 0 < C_inv_of k hk W0 invFirst hiso
  /-- Bézout-type factoring law into `WOf k` from enough hits in `D_k n`. -/
  bezout_factors_WOf : ∀ (k : ℕ) (hk : 1 ≤ k) (W0 : Set (Fin k → EBar)) (invFirst : (Fin k → EBar) → EBar)
    (hiso : IsNonemptyOpenIso k W0 invFirst)
    (n : ℕ) (α : Fin k → (Fin latRank → ℤ)) (A : Finset DBar),
    1 ≤ n → A ⊆ D_k n →
    (∀ P ∈ A, (fun i => homOfLat (α i) (abel P)) ∈ WOf k) →
    h_eq_of k hk W0 invFirst hiso * (∑ i : Fin k, ‖latticeEmbed lattice (α i)‖ ^ 2) < (A.card : ℝ) →
    ∀ P : DBar, (fun i => homOfLat (α i) (abel P)) ∈ WOf k
  /-- Rational-map extension pulling back `invFirst` on `W0` to a morphism landing in `Z`. -/
  extend_invFirstOf : ∀ (k : ℕ) (hk : 1 ≤ k) (W0 : Set (Fin k → EBar)) (invFirst : (Fin k → EBar) → EBar)
    (hiso : IsNonemptyOpenIso k W0 invFirst)
    (α : Fin k → (Fin latRank → ℤ)),
    (∀ P : DBar, (fun i => homOfLat (α i) (abel P)) ∈ WOf k) →
    (∃ P₀ : DBar, (fun i => homOfLat (α i) (abel P₀)) ∈ W0) →
    ∃ f : Morphism,
      (∀ P : DBar, evalMorph f P ∈ Z) ∧
      degMorph f ≤ C_inv_of k hk W0 invFirst hiso * (∑ i : Fin k, ‖latticeEmbed lattice (α i)‖ ^ 2) ∧
      (∀ P : DBar, (fun i => homOfLat (α i) (abel P)) ∈ W0 →
        evalMorph f P = invFirst (fun i => homOfLat (α i) (abel P)))
  jacobian_card_bound : ∀ n : ℕ, 1 ≤ n →
    (Fintype.card (J_k n) : ℝ) ≤ (Real.sqrt ((q : ℝ) ^ n) + 1) ^ (2 * genus)
  rr_const : ℝ
  rr_const_pos : 0 < rr_const
  rr_threshold : ℕ
  rr_fiber_lower : ∀ (n : ℕ) (w : J_k n →+ E_k n) (A : Finset DBar) (c₀ : E_k n),
    1 ≤ genus → rr_threshold ≤ n →
    (hA : A ⊆ D_k n) →
    (eta / 2) * (q : ℝ) ^ n ≤ (A.card : ℝ) →
    (∀ (P : DBar) (hP : P ∈ A), w ⟨abel P, abel_mem_Jk n P (hA hP)⟩ = c₀) →
    rr_const * ((q : ℝ) ^ n) ^ genus ≤ (Nat.card (w.ker) : ℝ)
  mul_surjective_JBar : ∀ (R : ℕ), 1 ≤ R → ∀ x : JBar, ∃ y : JBar, R • y = x

attribute [instance] Lemma21SourceInputs.decEqDBar Lemma21SourceInputs.addCommGroupEBar
  Lemma21SourceInputs.decEqEBar Lemma21SourceInputs.addCommGroupJBar
  Lemma21SourceInputs.fintypeJk Lemma21SourceInputs.fintypeEk
  Lemma21SourceInputs.fintypeTorsion Lemma21SourceInputs.decMemProperZ
  Lemma21SourceInputs.poClosedSubE Lemma21SourceInputs.wfClosedSubE
  Lemma21SourceInputs.fieldFuncFieldZ

end PoonenVoloch

namespace PoonenVoloch.Paper

/-- Conditional interpolation from nonconcentrated hits (lower bound `η · q^n`):
given `S : Lemma21SourceInputs` (with `Z_trivial_stab` assumed directly as a field),
(1) some finite `(k + 1)`-tuple (`k ≥ 1`) in `Z` has translate intersection equal to
    `S.reducedOrigin`;
(2) every value `S.psi P` belongs to `S.Z`;
(3) along a strictly increasing subsequence `sub`, there exist maps `f k` into `Z` of
    normalized degree `degMorph (f k) / q ^ (seq (sub k)) → 0`, shifts
    `e k ≤ seq (sub k) / 2`, and a single positive integer `R : ℕ+` such that
    `(R : ℕ) • (evalMorph (f k) P - (frobE^[e k]) (psi P)) = 0` for all
    `P ∈ D_k (seq (sub k))`, and for each fixed `P : DBar` the equality
    `evalMorph (f k) P = (frobE^[e k]) (psi P)` holds eventually (with threshold allowed
    to depend on `P`). -/
theorem lemma_2_1_from_sources (S : Lemma21SourceInputs) :
    (∃ (k : ℕ) (_ : 1 ≤ k) (z : Fin (k + 1) → S.EBar),
      (∀ i, z i ∈ S.Z) ∧
      finiteInterTrans S.interSub S.translateSub S.Z_sub z = S.reducedOrigin) ∧
    (∀ P : S.DBar, S.psi P ∈ S.Z) ∧
    ∃ (sub : ℕ → ℕ) (f : ℕ → S.Morphism) (e : ℕ → ℕ) (R : ℕ+),
      StrictMono sub ∧
      (∀ k P, S.evalMorph (f k) P ∈ S.Z) ∧
      Filter.Tendsto (fun k => S.degMorph (f k) / (S.q : ℝ) ^ (S.seq (sub k)))
        Filter.atTop (nhds 0) ∧
      (∀ k, e k ≤ S.seq (sub k) / 2) ∧
      (∀ k, ∀ P ∈ S.D_k (S.seq (sub k)),
        (R : ℕ) • (S.evalMorph (f k) P - (S.frobE^[e k]) (S.psi P)) = 0) ∧
      (∀ P : S.DBar, ∀ᶠ k in Filter.atTop,
        S.evalMorph (f k) P = (S.frobE^[e k]) (S.psi P)) := by
  sorry

end PoonenVoloch.Paper
