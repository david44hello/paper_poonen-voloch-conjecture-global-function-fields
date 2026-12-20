-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Field.Subfield.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.Order.Filter.AtTopBot.Basic
public import PoonenVoloch.Defs.ConstantDescent
public import PoonenVoloch.Defs.Density
public import PoonenVoloch.Defs.Interpolation
public import PoonenVoloch.Defs.MainTheorem
public import PoonenVoloch.Defs.MixedCase
public import PoonenVoloch.Defs.Profinite

/-!
# Source-Level Companion Primitives for Sections 2–4

Records the four source-level input bundles matching the verified primary references
(`Milne AV`, `Milne JV`, `Nitsure 5.1`, `PV 3.1/4.1`, `Creutz 3.9/4.2/5.4/6.4/pp.4,15`,
`Rossler 3.1`, `Pink--Rossler 3.6(b)`, `Div 1.2`, `Goel`), from which
`PoonenVoloch.Proofs.SourceConstructions` proves the paper's internal deductions in Lean
and constructs the corresponding contexts feeding `lemma_2_1_interpolation`,
`proposition_3_1_constant_descent`, `lemma_4_2_avoidance`, `lemma_4_3_product_cover`,
and `theorem_4_1_closure`:

1. `Lemma21SourceInputs` (Section 2.1–2.2): `powerSpec.p ^ powerSpec.r = q`, Noetherian
   closed-subscheme lattice with trivial scheme stabilizer `Stab_E(Z) = {0}` (from which
   Lean PROVES finite-tuple extraction of a reduced single-point difference fiber),
   general textbook Zariski's Main Theorem + Nakayama + dominance/reducedness yielding
   `W⁰` and `invFirst`, lattice `k`-homomorphism laws (`(T^n - 1) γ = 0` on `J_k n`), and
   general Bézout + smooth-curve rational-map extension — proving BOTH the finite-tuple
   reduced-fiber theorem AND `bezout_inverse_morph` in Lean!
2. `Prop31SourceInputs` (Section 3): local evaluations and truncated Taylor rings `R_h`,
   Frobenius kernel killing `[p^a]`, schematic density + flatness/Nakayama over `R_h`,
   `Nitsure 5.1` projective Hilbert scheme `Hilb(B₀)` + RREF equation descent, and
   `Pink–Rössler §4.1` faithfully flat fppf quotient `π : B₀ → E = B₀ / S` — proving
   common Taylor increments `Δ_h`, Eq. (5) `τ_h Y = Y_{R_h} + Δ_h`, orbit invariance
   `τ_h W = W_{R_h}`, trivial stabilizer `Stab_E(Z) = 0`, Eq. (6b) `τ_h b = b + π(Δ_h)`,
   all-orders Taylor invariance of `α_w = π(u_w) - b`, and Galois equivariance
   `σ(α_w) + δ_σ = α_w` in Lean!
3. `Lemma42SourceInputs` (Section 4.1): actual compatible `ℓ`-division systems
   `(R_a, S_a, z_a)` (`PV 3.1`), concrete inverse-limit Tate module `T_ℓ`, `Creutz 3.9`
   and pro-`ℓ'` infinite image on `N` — proving `kummer_cocycle_infinite_order`,
   `local_zero_is_coboundary`, `exists_finite_level_index_gt` (discharging `ker_index_gt`),
   and `local_zero_gives_ker` in Lean!
4. `Lemma43SourceInputs` & `MilneAVSplitSourceInputs` (Section 4.2–4.3): `Pink–Rössler 3.6(b)`
   + algebraic Goursat stabilizer splitting + tracelessness (proving `pink_rossler_traceless`
   in Lean), uniform `Rossler 3.1` level `a` + choosing `R mod p^a` + `Creutz 5.4` (proving
   `rossler_creutz_exc` in Lean), and `Milne AV §8 & Proposition 12.1` (proving maximal
   constant-image sum `V_max`, geometric tracelessness of Poincaré complement `C`, second
   Poincaré complement `A'` to `(ker φ)⁰_red`, and `φ ∘ ρ = [mSplit]` in Lean)!
-/

@[expose] public section

namespace PoonenVoloch

/-! ## Group 1: Lemma 2.1 Source-Level Primitives (Section 2.1–2.2) -/

/-- The explicit difference map `δ : E^{k+1} → E^k`, `(z_0, ..., z_k) ↦ (z_1 - z_0, ..., z_k - z_0)`. -/
def diffMap {EBar : Type} [AddCommGroup EBar] {k : ℕ}
    (z : Fin (k + 1) → EBar) : Fin k → EBar :=
  fun i => z i.succ - z 0

/-- Finite closed-subscheme intersection `⋂_{i=0}^k (Z - z_i)` (the scheme-theoretic
difference fiber over `δ(z_0, ..., z_k)`). -/
def finiteInterTrans {ClosedSubE EBar : Type}
    (interSub : ClosedSubE → ClosedSubE → ClosedSubE)
    (translateSub : ClosedSubE → EBar → ClosedSubE)
    (Z_sub : ClosedSubE) : ∀ {k : ℕ}, (Fin (k + 1) → EBar) → ClosedSubE
  | 0, z => translateSub Z_sub (z 0)
  | _ + 1, z => interSub (finiteInterTrans interSub translateSub Z_sub (fun i => z i.castSucc))
      (translateSub Z_sub (z (Fin.last _)))

/-- Source-level inputs for Lemma 2.1 (Section 2.1–2.2): replaces BOTH the generic
difference inverse `(diffArity, W⁰, invFirst)` AND the monolithic `bezout_inverse_morph`
field of `InterpolationContext` by pure general textbook facts:
(a) Noetherian closed-subscheme lattice with `Stab_E(Z) = {0}` (Lean PROVES existence of a
    finite tuple with reduced single-point fiber `⋂ (Z - z_i) = reducedOrigin`);
(b) general textbook Zariski's Main Theorem + Nakayama + dominance/reducedness yielding
    a nonempty open isomorphism locus `W⁰ ⊆ W_k` and regular inverse `invFirst`;
(c) `powerSpec.p ^ powerSpec.r = q`, lattice `k`-homomorphism laws, general Bézout zero
    bound, and smooth-curve rational-map extension — proving `bezout_inverse_morph` in Lean! -/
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
  /-- Lattice `Λ = Hom_k(J, E)` with additive `homOfLat` and integer Frobenius action `T_int`. -/
  latRank : ℕ
  lattice : EuclideanFrobeniusLattice latRank
  lattice_q_eq : lattice.q = q
  T_int : (Fin latRank → ℤ) →+ (Fin latRank → ℤ)
  T_int_compat : ∀ v : Fin latRank → ℤ,
    latticeEmbed lattice (T_int v) = lattice.T (latticeEmbed lattice v)
  homOfLat : (Fin latRank → ℤ) →+ (JBar →+ EBar)
  homOfLat_frob : ∀ (v : Fin latRank → ℤ) (x : JBar),
    homOfLat (T_int v) x = frobE (homOfLat v x)
  /-- Every `k`-homomorphism `γ ∈ Hom_k(J, E)` fixes `J(k_n)` under `F^n` (`(F^n - 1) γ = 0` on `J_k n`). -/
  homOfLat_frob_pow_eq_on_Jk : ∀ (v : Fin latRank → ℤ) (n : ℕ) (x : JBar),
    1 ≤ n → x ∈ J_k n → (frobE^[n]) (homOfLat v x) = homOfLat v x
  lam_n : ℕ → (Fin latRank → ℤ)
  lam_n_agrees_approx : ∀ n : ℕ, 1 ≤ n →
    ∃ t₀ : ℕ, ∀ t ≥ t₀, ∀ x ∈ J_k n, homOfLat (lam_n n) x = linPart (approx t) x
  /-- Noetherian closed-subscheme lattice of `E_{\bar k}` with trivial scheme-theoretic
  stabilizer `Stab_E(Z) = {0}`: Lean PROVES by well-founded minimality that some finite
  `(k + 1)`-tuple (`k ≥ 1`) in `Z` has reduced single-point scheme fiber `⋂ (Z - z_i) = {0}`! -/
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
  /-- Schematic-density + Hilbert-polynomial + flatness/Nakayama characterization of the
  scheme-theoretic stabilizer `Stab_E(Z)`: any closed subscheme `T` contained in `Z - z`
  for every geometric point `z ∈ Z(k̄)` lies in `Stab_E(Z)`. -/
  stab_char : ∀ T : ClosedSubE, (∀ z ∈ Z, T ≤ translateSub Z_sub z) → T ≤ stabZ
  /-- Function field `k(Z)` with `p^r = q` for Section 2.1 power-subfield stabilization. -/
  FuncFieldZ : Type
  [fieldFuncFieldZ : Field FuncFieldZ]
  powerSpec : PowerSubfieldSpec FuncFieldZ
  power_q_eq : powerSpec.p ^ powerSpec.r = q
  /-- Reduced image `W_k ⊆ E^k` of `δ_k : Z^{k+1} → E^k`, and predicate identifying a
  nonempty Zariski-open `W⁰ ⊆ W_k` over which `δ_k` is an isomorphism with regular
  first-coordinate inverse `invFirst`. -/
  WOf : ∀ k : ℕ, Set (Fin k → EBar)
  diffMap_mem_WOf : ∀ (k : ℕ) (z : Fin (k + 1) → EBar), (∀ i, z i ∈ Z) → diffMap z ∈ WOf k
  IsNonemptyOpenIso : ∀ k : ℕ, Set (Fin k → EBar) → ((Fin k → EBar) → EBar) → Prop
  isNonemptyOpenIso_sub : ∀ {k W0 invFirst}, IsNonemptyOpenIso k W0 invFirst → W0 ⊆ WOf k
  isNonemptyOpenIso_inv : ∀ {k W0 invFirst}, IsNonemptyOpenIso k W0 invFirst →
    ∀ z : Fin (k + 1) → EBar, (∀ i, z i ∈ Z) → diffMap z ∈ W0 → invFirst (diffMap z) = z 0
  /-- **General textbook Zariski's Main Theorem + Nakayama + dominance/reducedness:**
  for ANY `k ≥ 1`, if `δ_k : Z^{k+1} → W_k` has some tuple `z` in `Z` whose scheme fiber
  `⋂_{i=0}^k (Z - z_i)` is the reduced origin `reducedOrigin`, then `δ_k` is an isomorphism
  over a nonempty open `W⁰ ⊆ W_k` (descended over `k`) with first-coordinate inverse `invFirst`. -/
  zmt_nakayama_generic_iso : ∀ (k : ℕ), 1 ≤ k →
    (∃ z : Fin (k + 1) → EBar, (∀ i, z i ∈ Z) ∧
      finiteInterTrans interSub translateSub Z_sub z = reducedOrigin) →
    ∃ (W0 : Set (Fin k → EBar)) (invFirst : (Fin k → EBar) → EBar),
      IsNonemptyOpenIso k W0 invFirst
  /-- For any `k ≥ 1` and nonempty open isomorphism locus `(W⁰, invFirst)` of `δ_k`:
  generic tensor-step data, exceptional closed subset `excOfValid`, general Bézout zero
  bound `h_eq`, and smooth-curve rational-map extension constant `C_inv`. -/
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
  /-- General Bézout zero bound for homogeneous equations of `W_k` of degree `≤ h_eq`. -/
  bezout_factors_WOf : ∀ (k : ℕ) (hk : 1 ≤ k) (W0 : Set (Fin k → EBar)) (invFirst : (Fin k → EBar) → EBar)
    (hiso : IsNonemptyOpenIso k W0 invFirst)
    (n : ℕ) (α : Fin k → (Fin latRank → ℤ)) (A : Finset DBar),
    1 ≤ n → A ⊆ D_k n →
    (∀ P ∈ A, (fun i => homOfLat (α i) (abel P)) ∈ WOf k) →
    h_eq_of k hk W0 invFirst hiso * (∑ i : Fin k, ‖latticeEmbed lattice (α i)‖ ^ 2) < (A.card : ℝ) →
    ∀ P : DBar, (fun i => homOfLat (α i) (abel P)) ∈ WOf k
  /-- Smooth-curve rational-map extension pulling back `invFirst` on `W⁰` to `f : D → Z`. -/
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

/-- Pre-stabilizer Group 1 source-level interpolation inputs parameterized explicitly on
`(ClosedSubE, stabZ, reducedOrigin)` WITHOUT assuming `stabZ = reducedOrigin`:
used inside `Prop31SourceInputs` so that `ClosedSubE`, `stabZ`, and `reducedOrigin` are
definitionally `(taylorData od).ClosedSubE`, `(taylorData od).stabE_Z`, and
`(taylorData od).originE`, and the proved trivial scheme stabilizer `T.stabE_Z = T.originE`
from `preimagePi_inj` (`Pink–Rössler §4.1`) directly discharges `stabZ_eq_origin`! -/
structure Lemma21PreStabInputs (ClosedSubE : Type) (stabZ reducedOrigin : ClosedSubE) where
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
  latRank : ℕ
  lattice : EuclideanFrobeniusLattice latRank
  lattice_q_eq : lattice.q = q
  T_int : (Fin latRank → ℤ) →+ (Fin latRank → ℤ)
  T_int_compat : ∀ v : Fin latRank → ℤ,
    latticeEmbed lattice (T_int v) = lattice.T (latticeEmbed lattice v)
  homOfLat : (Fin latRank → ℤ) →+ (JBar →+ EBar)
  homOfLat_frob : ∀ (v : Fin latRank → ℤ) (x : JBar),
    homOfLat (T_int v) x = frobE (homOfLat v x)
  homOfLat_frob_pow_eq_on_Jk : ∀ (v : Fin latRank → ℤ) (n : ℕ) (x : JBar),
    1 ≤ n → x ∈ J_k n → (frobE^[n]) (homOfLat v x) = homOfLat v x
  lam_n : ℕ → (Fin latRank → ℤ)
  lam_n_agrees_approx : ∀ n : ℕ, 1 ≤ n →
    ∃ t₀ : ℕ, ∀ t ≥ t₀, ∀ x ∈ J_k n, homOfLat (lam_n n) x = linPart (approx t) x
  Z_nonempty : Z.Nonempty
  [poClosedSubE : PartialOrder ClosedSubE]
  [wfClosedSubE : WellFoundedLT ClosedSubE]
  Z_sub : ClosedSubE
  interSub : ClosedSubE → ClosedSubE → ClosedSubE
  interSub_le_left : ∀ A B, interSub A B ≤ A
  interSub_le_right : ∀ A B, interSub A B ≤ B
  le_interSub : ∀ T A B, T ≤ A → T ≤ B → T ≤ interSub A B
  translateSub : ClosedSubE → EBar → ClosedSubE
  origin_le_translate : ∀ z ∈ Z, reducedOrigin ≤ translateSub Z_sub z
  stab_char : ∀ T : ClosedSubE, (∀ z ∈ Z, T ≤ translateSub Z_sub z) → T ≤ stabZ
  /-- Geometric-point closed subscheme `{c} ⊆ E_{\bar k}`: if `z + c ∈ Z` then
  `{c} ⊆ Z - z`, and `{c} ⊆ {0}` implies `c = 0`. Used to PROVE `Z_trivial_stab` directly
  from `hstab : stabZ = reducedOrigin` inside `toLemma21SourceInputs`! -/
  ptSub : EBar → ClosedSubE
  ptSub_le_translate : ∀ c z : EBar, z + c ∈ Z → ptSub c ≤ translateSub Z_sub z
  ptSub_le_origin : ∀ c : EBar, ptSub c ≤ reducedOrigin → c = 0
  FuncFieldZ : Type
  [fieldFuncFieldZ : Field FuncFieldZ]
  powerSpec : PowerSubfieldSpec FuncFieldZ
  power_q_eq : powerSpec.p ^ powerSpec.r = q
  WOf : ∀ k : ℕ, Set (Fin k → EBar)
  diffMap_mem_WOf : ∀ (k : ℕ) (z : Fin (k + 1) → EBar), (∀ i, z i ∈ Z) → diffMap z ∈ WOf k
  IsNonemptyOpenIso : ∀ k : ℕ, Set (Fin k → EBar) → ((Fin k → EBar) → EBar) → Prop
  isNonemptyOpenIso_sub : ∀ {k W0 invFirst}, IsNonemptyOpenIso k W0 invFirst → W0 ⊆ WOf k
  isNonemptyOpenIso_inv : ∀ {k W0 invFirst}, IsNonemptyOpenIso k W0 invFirst →
    ∀ z : Fin (k + 1) → EBar, (∀ i, z i ∈ Z) → diffMap z ∈ W0 → invFirst (diffMap z) = z 0
  zmt_nakayama_generic_iso : ∀ (k : ℕ), 1 ≤ k →
    (∃ z : Fin (k + 1) → EBar, (∀ i, z i ∈ Z) ∧
      finiteInterTrans interSub translateSub Z_sub z = reducedOrigin) →
    ∃ (W0 : Set (Fin k → EBar)) (invFirst : (Fin k → EBar) → EBar),
      IsNonemptyOpenIso k W0 invFirst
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
  bezout_factors_WOf : ∀ (k : ℕ) (hk : 1 ≤ k) (W0 : Set (Fin k → EBar)) (invFirst : (Fin k → EBar) → EBar)
    (hiso : IsNonemptyOpenIso k W0 invFirst)
    (n : ℕ) (α : Fin k → (Fin latRank → ℤ)) (A : Finset DBar),
    1 ≤ n → A ⊆ D_k n →
    (∀ P ∈ A, (fun i => homOfLat (α i) (abel P)) ∈ WOf k) →
    h_eq_of k hk W0 invFirst hiso * (∑ i : Fin k, ‖latticeEmbed lattice (α i)‖ ^ 2) < (A.card : ℝ) →
    ∀ P : DBar, (fun i => homOfLat (α i) (abel P)) ∈ WOf k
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

attribute [instance] Lemma21PreStabInputs.decEqDBar Lemma21PreStabInputs.addCommGroupEBar
  Lemma21PreStabInputs.decEqEBar Lemma21PreStabInputs.addCommGroupJBar
  Lemma21PreStabInputs.fintypeJk Lemma21PreStabInputs.fintypeEk
  Lemma21PreStabInputs.fintypeTorsion Lemma21PreStabInputs.decMemProperZ
  Lemma21PreStabInputs.fieldFuncFieldZ

/-- Equip `Lemma21PreStabInputs ClosedSubE stabZ reducedOrigin` with the proved trivial
scheme-stabilizer identity `stabZ = reducedOrigin` from the same orbit quotient to obtain
a full `Lemma21SourceInputs` (proving BOTH `stabZ_eq_origin` and `Z_trivial_stab` from
`hstab`, with definitionally identical `q`, `DBar`, `EBar`, `psi`, etc.). -/
def Lemma21PreStabInputs.toLemma21SourceInputs {ClosedSubE : Type}
    {stabZ reducedOrigin : ClosedSubE}
    (P : Lemma21PreStabInputs ClosedSubE stabZ reducedOrigin)
    (hstab : stabZ = reducedOrigin) : Lemma21SourceInputs :=
  letI : PartialOrder ClosedSubE := P.poClosedSubE
  letI : WellFoundedLT ClosedSubE := P.wfClosedSubE
  { q := P.q
    hq := P.hq
    genus := P.genus
    DBar := P.DBar
    EBar := P.EBar
    JBar := P.JBar
    frobE := P.frobE
    Z := P.Z
    Z_frob_iff := P.Z_frob_iff
    Z_trivial_stab := fun c hc =>
      P.ptSub_le_origin c (hstab ▸ P.stab_char (P.ptSub c) (fun z hz => P.ptSub_le_translate c z (hc z hz)))
    D_k := P.D_k
    D_k_cover := P.D_k_cover
    J_k := P.J_k
    J_k_cover := P.J_k_cover
    E_k := P.E_k
    fintypeTorsion := P.fintypeTorsion
    frobE_maps_Ek := P.frobE_maps_Ek
    frobE_fixed_Ek1 := P.frobE_fixed_Ek1
    abel := P.abel
    abel_mem_Jk := P.abel_mem_Jk
    abel_diff_generate := P.abel_diff_generate
    Morphism := P.Morphism
    evalMorph := P.evalMorph
    degMorph := P.degMorph
    degMorph_nonneg := P.degMorph_nonneg
    constMorph := P.constMorph
    eval_constMorph := P.eval_constMorph
    deg_constMorph := P.deg_constMorph
    linPart := P.linPart
    transPart := P.transPart
    morph_decomp := P.morph_decomp
    linPart_maps_Jk := P.linPart_maps_Jk
    genus_zero_const := P.genus_zero_const
    psi := P.psi
    approx := P.approx
    approx_eventual_eq := P.approx_eventual_eq
    basePointD := P.basePointD
    seq := P.seq
    seq_div := P.seq_div
    eta := P.eta
    eta_pos := P.eta_pos
    hits := P.hits
    hits_sub_Dk := P.hits_sub_Dk
    hits_card := P.hits_card
    hits_in_Z := P.hits_in_Z
    ProperClosedZ := P.ProperClosedZ
    memProperZ := P.memProperZ
    hits_proper_little_o := P.hits_proper_little_o
    translate_proper_or_stab := P.translate_proper_or_stab
    latRank := P.latRank
    lattice := P.lattice
    lattice_q_eq := P.lattice_q_eq
    T_int := P.T_int
    T_int_compat := P.T_int_compat
    homOfLat := P.homOfLat
    homOfLat_frob := P.homOfLat_frob
    homOfLat_frob_pow_eq_on_Jk := P.homOfLat_frob_pow_eq_on_Jk
    lam_n := P.lam_n
    lam_n_agrees_approx := P.lam_n_agrees_approx
    Z_nonempty := P.Z_nonempty
    ClosedSubE := ClosedSubE
    poClosedSubE := P.poClosedSubE
    wfClosedSubE := P.wfClosedSubE
    Z_sub := P.Z_sub
    reducedOrigin := reducedOrigin
    stabZ := stabZ
    stabZ_eq_origin := hstab
    interSub := P.interSub
    interSub_le_left := P.interSub_le_left
    interSub_le_right := P.interSub_le_right
    le_interSub := P.le_interSub
    translateSub := P.translateSub
    origin_le_translate := P.origin_le_translate
    stab_char := P.stab_char
    FuncFieldZ := P.FuncFieldZ
    powerSpec := P.powerSpec
    power_q_eq := P.power_q_eq
    WOf := P.WOf
    diffMap_mem_WOf := P.diffMap_mem_WOf
    IsNonemptyOpenIso := P.IsNonemptyOpenIso
    isNonemptyOpenIso_sub := P.isNonemptyOpenIso_sub
    isNonemptyOpenIso_inv := P.isNonemptyOpenIso_inv
    zmt_nakayama_generic_iso := P.zmt_nakayama_generic_iso
    tensorStepOf := P.tensorStepOf
    excOfValidOf := P.excOfValidOf
    good_tuple_in_W0Of := P.good_tuple_in_W0Of
    h_eq_of := P.h_eq_of
    h_eq_of_pos := P.h_eq_of_pos
    C_inv_of := P.C_inv_of
    C_inv_of_pos := P.C_inv_of_pos
    bezout_factors_WOf := P.bezout_factors_WOf
    extend_invFirstOf := P.extend_invFirstOf
    jacobian_card_bound := P.jacobian_card_bound
    rr_const := P.rr_const
    rr_const_pos := P.rr_const_pos
    rr_threshold := P.rr_threshold
    rr_fiber_lower := P.rr_fiber_lower
    mul_surjective_JBar := P.mul_surjective_JBar }

/-! ## Group 2: Proposition 3.1 Taylor & Orbit Primitives (Section 3) -/

/-- Source-level Taylor-increment and Hilbert-orbit data for Section 3:
explicitly models local evaluations `B(L_w)`, truncated Taylor rings `B(R_{h,w})` and global
`B(R_h)`, Frobenius kernel killing `[p^a]`, schematic density + flatness/Nakayama over `R_h`,
`Nitsure Theorem 5.1` projective Hilbert scheme `Hilb(B₀)` + RREF orbit descent, and
`Pink–Rössler §4.1` faithfully flat fppf quotient `π : B₀ → E = B₀ / S` (`π⁻¹(Stab_E(Z)) = S`),
so Lean PROVES ALL of the paper's Section 3 deductions:
1. Common global Taylor increments `Δ_h = τ_h(u') - u'` independent of `w`;
2. Eq. (5): `τ_h Y = Y_{R_h} + Δ_h` (from hitting points + schematic density + flatness/Nakayama);
3. Orbit invariance `τ_h W = W_{R_h}` for all `h` (reparametrizing the orbit by `Δ_h`);
4. Trivial scheme stabilizer `Stab_E(Z) = 0` (from faithful flatness `π⁻¹(Stab_E(Z)) = S = π⁻¹(0)`);
5. Eq. (6b): `τ_h b_w - b_w = π(Δ_h)` (by applying the descended equivariant orbit coordinate to Eq. (5));
6. All-orders Taylor invariance `τ_h(α_w) = incl_h(α_w)` of `α_w = π(u_w) - b_w` and
   Galois equivariance `σ(α_w) + δ_σ = α_{σ w}`! -/
structure TaylorOrbitSourceData (BK : Type) [AddCommGroup BK] (u : ProfiniteElem BK) where
  primeP : ℕ
  hp : Nat.Prime primeP
  PlaceL : Type
  BLoc : PlaceL → Type
  [addCommGroupBLoc : ∀ w, AddCommGroup (BLoc w)]
  locEval : ∀ w : PlaceL, BK →+ BLoc w
  uLoc : ∀ w : PlaceL, BLoc w
  /-- Compatibility of local values `uLoc w` with `u ∈ \widehat{B(K)}`: if `u ≡ b (mod m)`,
  then `uLoc w - locEval w b` is an `m`-multiple in `B(L_w)`. -/
  uLoc_congr : ∀ (w : PlaceL) (m : ℕ+) (b : BK),
    congrMod u b m → ∃ z : BLoc w, uLoc w - locEval w b = (m : ℕ) • z
  /-- Truncated Taylor rings `B(R_{h,w})` (`R_h = L[T]/(T^{h+1})`), Taylor map `tauH`,
  and constant inclusion `inclH`. -/
  BRh : ℕ → PlaceL → Type
  [addCommGroupBRh : ∀ h w, AddCommGroup (BRh h w)]
  tauH : ∀ (h : ℕ) (w : PlaceL), BLoc w →+ BRh h w
  inclH : ∀ (h : ℕ) (w : PlaceL), BLoc w →+ BRh h w
  /-- Frobenius factorization (`[p^a]` kills the kernel of `B(R_{h,w}) → B(L_w)` for `p^a > h`). -/
  frob_kills_taylor_ker : ∀ h : ℕ, ∃ a : ℕ, ∀ (w : PlaceL) (z : BLoc w),
    tauH h w ((primeP ^ a) • z) = inclH h w ((primeP ^ a) • z)
  /-- Global `R_h`-points `B(R_h)` with local evaluation `evalRhAt`, global Taylor map
  `tauGlobal`, constant inclusion `inclGlobal`, and modulo-`T` vanishing predicate `IsZeroModT`. -/
  BRhGlobal : ℕ → Type
  [addCommGroupBRhGlobal : ∀ h, AddCommGroup (BRhGlobal h)]
  evalRhAt : ∀ (h : ℕ) (w : PlaceL), BRhGlobal h →+ BRh h w
  tauGlobal : ∀ h : ℕ, BK →+ BRhGlobal h
  inclGlobal : ∀ h : ℕ, BK →+ BRhGlobal h
  evalRhAt_tauGlobal : ∀ h w x, evalRhAt h w (tauGlobal h x) = tauH h w (locEval w x)
  evalRhAt_inclGlobal : ∀ h w x, evalRhAt h w (inclGlobal h x) = inclH h w (locEval w x)
  IsZeroModT : ∀ h : ℕ, BRhGlobal h → Prop
  tau_sub_incl_zeroModT : ∀ (h : ℕ) (x : BK), IsZeroModT h (tauGlobal h x - inclGlobal h x)
  /-- Closed subschemes over `R_h` (`Y_{R_h}`, `τ_h Y`), translation action, hitting places,
  schematic density of hitting points on `Y_{R_h}`, and flatness + Nakayama over `R_h`. -/
  SubSchemeRh : ℕ → Type
  Y_baseRh : ∀ h : ℕ, SubSchemeRh h
  Y_tauRh : ∀ h : ℕ, SubSchemeRh h
  transSubRh : ∀ h : ℕ, BRhGlobal h → SubSchemeRh h → SubSchemeRh h
  transSubRh_add : ∀ h Δ₁ Δ₂ S, transSubRh h (Δ₁ + Δ₂) S = transSubRh h Δ₁ (transSubRh h Δ₂ S)
  transSubRh_zero : ∀ h S, transSubRh h 0 S = S
  SubRh : ∀ h : ℕ, SubSchemeRh h → SubSchemeRh h → Prop
  HitPlace : Set PlaceL
  memSubRh : ∀ (h : ℕ) (w : PlaceL), BRh h w → SubSchemeRh h → Prop
  hit_tau_mem_Y_tauRh : ∀ h w, w ∈ HitPlace → memSubRh h w (tauH h w (uLoc w)) (Y_tauRh h)
  mem_transSubRh : ∀ h w Δ S x,
    memSubRh h w x S → memSubRh h w (x + evalRhAt h w Δ) (transSubRh h Δ S)
  /-- Schematic density on `Y_{R_h}`: any closed subscheme `S` over `R_h` containing
  `incl_h(u_w)` for every hitting place `w` satisfies `Y_{R_h} ⊆ S`. -/
  density_inclusion_Rh : ∀ (h : ℕ) (S : SubSchemeRh h),
    (∀ w ∈ HitPlace, memSubRh h w (inclH h w (uLoc w)) S) → SubRh h (Y_baseRh h) S
  /-- Flatness + Nakayama over `R_h`: for any `Δ ≡ 0 (mod T)`, `Y_{R_h}` and `τ_h Y - Δ`
  are flat over `R_h` and agree modulo `T`, so `Y_{R_h} ⊆ τ_h Y - Δ` implies equality. -/
  flat_nakayama_eq_Rh : ∀ (h : ℕ) (Δ : BRhGlobal h),
    IsZeroModT h Δ →
    SubRh h (Y_baseRh h) (transSubRh h (-Δ) (Y_tauRh h)) →
    transSubRh h (-Δ) (Y_tauRh h) = Y_baseRh h
  /-- Quotient `E = B₀ / S` (`Nitsure Theorem 5.1` projective Hilbert scheme `Hilb(B₀)` +
  `Pink–Rössler §4.1` faithfully flat fppf quotient by full scheme stabilizer `S`), with
  local points `ELoc w`, truncated Taylor points `ERh h w`, quotient homomorphisms
  `piLoc w`, `piRh h w`, and orbit coordinate `bLoc w`. -/
  ELoc : PlaceL → Type
  [addCommGroupELoc : ∀ w, AddCommGroup (ELoc w)]
  ERh : ℕ → PlaceL → Type
  [addCommGroupERh : ∀ h w, AddCommGroup (ERh h w)]
  piLoc : ∀ w : PlaceL, BLoc w →+ ELoc w
  piRh : ∀ (h : ℕ) (w : PlaceL), BRh h w →+ ERh h w
  tauE : ∀ (h : ℕ) (w : PlaceL), ELoc w →+ ERh h w
  inclE : ∀ (h : ℕ) (w : PlaceL), ELoc w →+ ERh h w
  pi_comm_tau : ∀ h w x, piRh h w (tauH h w x) = tauE h w (piLoc w x)
  pi_comm_incl : ∀ h w x, piRh h w (inclH h w x) = inclE h w (piLoc w x)
  bLoc : ∀ w : PlaceL, ELoc w
  /-- Projective Hilbert scheme `Hilb(B₀)` (`Nitsure Theorem 5.1`):
  scheme-theoretic orbit image `orbitImageRh` with reparametrization invariance under
  translation of `B_{R_h}`, `R_h`-points `HilbPtRh`, and projective RREF normalized
  equation coefficients `rrefCoeffW` over `L` (preserved by flat base change to `R_h`). -/
  ClosedSubHilbRh : ℕ → Type
  orbitImageRh : ∀ h : ℕ, SubSchemeRh h → ClosedSubHilbRh h
  /-- Scheme-theoretic image reparametrization law: translating the source `a ↦ a + Δ` of
  `B_{R_h} → Hilb(B₀)_{R_h}` leaves the scheme-theoretic orbit image unchanged. -/
  orbitImageRh_trans : ∀ (h : ℕ) (Δ : BRhGlobal h) (S : SubSchemeRh h),
    orbitImageRh h (transSubRh h Δ S) = orbitImageRh h S
  /-- Graded projective RREF equation matrices of `W ⊂ Hilb(B₀)_L` over `CoeffL` (`L`),
  with ring homomorphisms `tauCoeff h`, `inclCoeff h : CoeffL →+* CoeffRh h` (`R_h`),
  pivot columns `rrefPiv d` (`rrefMat d i (rrefPiv d j) = δ_{ij}`), flat base-change
  same-row-space compatibility whenever `τ_h W = W_{R_h}`, and the Laurent fixed-field
  descent criterion. Lean PROVES unconditional `rref_pivot_unique` (`C i j = δ_{ij}`) and
  deduces `∀ d i c, IsConstCoeff (rrefMat d i c)`! -/
  CoeffL : Type
  [commRingCoeffL : CommRing CoeffL]
  CoeffRh : ℕ → Type
  [commRingCoeffRh : ∀ h : ℕ, CommRing (CoeffRh h)]
  tauCoeff : ∀ h : ℕ, CoeffL →+* CoeffRh h
  inclCoeff : ∀ h : ℕ, CoeffL →+* CoeffRh h
  IsConstCoeff : CoeffL → Prop
  laurent_fixed_const : ∀ c : CoeffL,
    (∀ h : ℕ, tauCoeff h c = inclCoeff h c) → IsConstCoeff c
  RrefDeg : Type
  rrefRows : RrefDeg → ℕ
  rrefCols : RrefDeg → ℕ
  rrefMat : ∀ d : RrefDeg, Fin (rrefRows d) → Fin (rrefCols d) → CoeffL
  rrefPiv : ∀ d : RrefDeg, Fin (rrefRows d) → Fin (rrefCols d)
  rref_is_pivot : ∀ (d : RrefDeg) (i j : Fin (rrefRows d)),
    rrefMat d i (rrefPiv d j) = if i = j then 1 else 0
  /-- Flat base change of graded equation spaces (`Hilb(B₀)_{R_h}`): whenever
  `τ_h W = W_{R_h}` as closed subschemes, the `τ_h`-pulled-back rows of `rrefMat d` lie
  in the `R_h`-row-space of the `incl_h`-pulled-back rows of `rrefMat d`. -/
  rref_same_row_space : ∀ (h : ℕ) (d : RrefDeg),
    orbitImageRh h (Y_tauRh h) = orbitImageRh h (Y_baseRh h) →
    ∃ C : Fin (rrefRows d) → Fin (rrefRows d) → CoeffRh h,
      ∀ (i : Fin (rrefRows d)) (c : Fin (rrefCols d)),
        tauCoeff h (rrefMat d i c) =
          ∑ l : Fin (rrefRows d), C i l * inclCoeff h (rrefMat d l c)
  HilbPtRh : ℕ → Type
  hilbPtRh : ∀ h : ℕ, SubSchemeRh h → HilbPtRh h
  hilbTransRh : ∀ h : ℕ, BRhGlobal h → HilbPtRh h → HilbPtRh h
  hilbPtRh_trans : ∀ h Δ S, hilbPtRh h (transSubRh h Δ S) = hilbTransRh h Δ (hilbPtRh h S)
  hilbTransRh_zero : ∀ h p, hilbTransRh h 0 p = p
  hilbTransRh_add : ∀ h Δ₁ Δ₂ p,
    hilbTransRh h (Δ₁ + Δ₂) p = hilbTransRh h Δ₁ (hilbTransRh h Δ₂ p)
  /-- Faithfully flat fppf quotient `π : B₀ → E = B₀ / S` (`Pink–Rössler §4.1`):
  pullback of closed subschemes along `π` is injective, with `π⁻¹(0) = S = π⁻¹(Stab_E(Z))`. -/
  ClosedSubB0 : Type
  ClosedSubE : Type
  preimagePi : ClosedSubE → ClosedSubB0
  preimagePi_inj : Function.Injective preimagePi
  stabB0_U : ClosedSubB0
  stabE_Z : ClosedSubE
  originE : ClosedSubE
  preimage_originE : preimagePi originE = stabB0_U
  preimage_stabE_Z : preimagePi stabE_Z = stabB0_U
  /-- Descended orbit coordinate (`Stacks Project §29.16 Tag 01T9` closed-point existence +
  `Milne, Algebraic Groups (2022), Propositions 7.4, 7.11, 7.17` faithfully flat fppf quotient
  `π : B₀ → E = B₀ / S` + `Pink–Rössler §4.1`) defined STRICTLY on `B(R_h)`-translates of
  `[Y_{R_h}]` (`{ p : HilbPtRh h // ∃ a : BRhGlobal h, p = hilbTransRh h a [Y_{R_h}] }`, NOT
  on arbitrary points of `Hilb(B₀)` or arbitrary `R_h`-points of `W`): once every RREF
  equation coefficient `rrefMat d i c` lies in `k` (proved in Lean via `rref_pivot_unique`),
  `W` descends over `k`, admits a `k`-point `[U]`, and the fppf quotient supplies an
  equivariant coordinate `orbCoordRh` on those translates evaluating `[τ_h Y]` to
  `tauE (bLoc w)` and `[Y_{R_h}]` to `inclE (bLoc w)`. -/
  orbit_descent_coord :
    (∀ (d : RrefDeg) (i : Fin (rrefRows d)) (c : Fin (rrefCols d)), IsConstCoeff (rrefMat d i c)) →
    ∃ (orbCoordRh : ∀ (h : ℕ) (w : PlaceL),
        { p : HilbPtRh h // ∃ a : BRhGlobal h, p = hilbTransRh h a (hilbPtRh h (Y_baseRh h)) } →
        ERh h w),
      (∀ (h : ℕ) (w : PlaceL) (Δ : BRhGlobal h)
          (p : { p : HilbPtRh h // ∃ a : BRhGlobal h, p = hilbTransRh h a (hilbPtRh h (Y_baseRh h)) })
          (hpΔ : ∃ a : BRhGlobal h, hilbTransRh h Δ p.1 = hilbTransRh h a (hilbPtRh h (Y_baseRh h))),
        orbCoordRh h w ⟨hilbTransRh h Δ p.1, hpΔ⟩ =
          orbCoordRh h w p + piRh h w (evalRhAt h w Δ)) ∧
      (∀ (h : ℕ) (w : PlaceL)
          (htau : ∃ a : BRhGlobal h, hilbPtRh h (Y_tauRh h) = hilbTransRh h a (hilbPtRh h (Y_baseRh h))),
        orbCoordRh h w ⟨hilbPtRh h (Y_tauRh h), htau⟩ = tauE h w (bLoc w)) ∧
      (∀ (h : ℕ) (w : PlaceL),
        orbCoordRh h w ⟨hilbPtRh h (Y_baseRh h), ⟨0, (hilbTransRh_zero h _).symm⟩⟩ =
          inclE h w (bLoc w))
  /-- Pre-descent Galois group `Gal = Gal(L/K)` acting on `PlaceL`, `BLoc`, and closed
  subschemes `ClosedSubBL` of `B_L`, with `u` Galois-invariant (`σ(u_w) = u_{σ w}`),
  schematic density of the full local tuple on `Y`, and general textbook Galois descent of
  `(Y, S_L, π : B_L → E_L)` ONLY ONCE `∀ σ, σ Y = Y` is proved! -/
  Gal : Type
  [groupGal : Group Gal]
  galPlace : Gal → Equiv.Perm PlaceL
  galPlace_inv : ∀ (σ : Gal) (w : PlaceL), galPlace σ (galPlace σ⁻¹ w) = w
  galBLoc : ∀ (σ : Gal) (w : PlaceL), BLoc w →+ BLoc (galPlace σ w)
  uLoc_gal_inv : ∀ (σ : Gal) (w : PlaceL),
    galBLoc σ w (uLoc w) = uLoc (galPlace σ w)
  ClosedSubBL : Type
  Y_subL : ClosedSubBL
  LeSubBL : ClosedSubBL → ClosedSubBL → Prop
  leSubBL_antisymm : ∀ {S₁ S₂ : ClosedSubBL}, LeSubBL S₁ S₂ → LeSubBL S₂ S₁ → S₁ = S₂
  interSubBL : ClosedSubBL → ClosedSubBL → ClosedSubBL
  interSubBL_le_left : ∀ S₁ S₂, LeSubBL (interSubBL S₁ S₂) S₁
  interSubBL_le_right : ∀ S₁ S₂, LeSubBL (interSubBL S₁ S₂) S₂
  memSubBL : ∀ w : PlaceL, BLoc w → ClosedSubBL → Prop
  mem_interSubBL : ∀ {w x S₁ S₂},
    memSubBL w x S₁ → memSubBL w x S₂ → memSubBL w x (interSubBL S₁ S₂)
  galSubY : Gal → ClosedSubBL → ClosedSubBL
  galSubY_inv : ∀ (σ : Gal) (S : ClosedSubBL), galSubY σ (galSubY σ⁻¹ S) = S
  galSubY_mono : ∀ {σ : Gal} {S₁ S₂ : ClosedSubBL},
    LeSubBL S₁ S₂ → LeSubBL (galSubY σ S₁) (galSubY σ S₂)
  galSubY_mem : ∀ (σ : Gal) (w : PlaceL) (x : BLoc w) (S : ClosedSubBL),
    memSubBL w x S → memSubBL (galPlace σ w) (galBLoc σ w x) (galSubY σ S)
  /-- Schematic density of the full local tuple `(u_w)_w` on `Y_L`: any closed subscheme
  `S ⊆ B_L` containing `u_w` at every place `w` satisfies `Y_L ⊆ S`. -/
  density_Y_of_all_uLoc : ∀ S : ClosedSubBL,
    (∀ w : PlaceL, memSubBL w (uLoc w) S) → LeSubBL Y_subL S

attribute [instance] TaylorOrbitSourceData.addCommGroupBLoc TaylorOrbitSourceData.addCommGroupBRh
  TaylorOrbitSourceData.addCommGroupBRhGlobal
  TaylorOrbitSourceData.addCommGroupELoc TaylorOrbitSourceData.addCommGroupERh
  TaylorOrbitSourceData.commRingCoeffL TaylorOrbitSourceData.commRingCoeffRh
  TaylorOrbitSourceData.groupGal

/-- Subgroup of all-orders Taylor-fixed local points `E(k(w)) ⊆ E(L_w)` at place `w`. -/
def taylorConstSubgroup {BK : Type} [AddCommGroup BK] {u : ProfiniteElem BK}
    (T : TaylorOrbitSourceData BK u) (w : T.PlaceL) : AddSubgroup (T.ELoc w) where
  carrier := { z | ∀ h : ℕ, T.tauE h w z = T.inclE h w z }
  zero_mem' h := by rw [map_zero, map_zero]
  add_mem' {x y} hx hy h := by rw [map_add, map_add, hx h, hy h]
  neg_mem' {x} hx h := by rw [map_neg, map_neg, hx h]

/-- Transport an element of `taylorConstSubgroup T w₁` along an equality of places `w₂ = w₁`. -/
def transportTaylorConst {BK : Type} [AddCommGroup BK] {u : ProfiniteElem BK}
    {T : TaylorOrbitSourceData BK u} {w₁ w₂ : T.PlaceL} (h : w₂ = w₁)
    (z : taylorConstSubgroup T w₁) : taylorConstSubgroup T w₂ :=
  h ▸ z

/-- Post-descent Galois-quotient data for Section 3 (`E_K'` descended from `σ Y = Y` +
`Milne AV Corollary 20.4(b)` semilinearity of `galActE` + transporter `σ(Z) + δ_σ = Z`):
ONLY constructed AFTER Lean proves `∀ σ, galSubY σ Y_subL = Y_subL` (from `hpsiZ` + Eq. (6a)
+ density + inverse), bundling the actual geometric descended local action `galELoc` together
with its compatible geometric action `galActE` (so no arbitrary non-geometric local action is
quantified over!).
Note: BOTH `pi_uLoc_gal_inv` AND `galDelta_frob : frobE (galDelta σ) = galDelta σ` are NOT
assumed here — Lean PROVES both! -/
structure DescendedGaloisOrbitData {BK : Type} [AddCommGroup BK] {u : ProfiniteElem BK}
    (T : TaylorOrbitSourceData BK u)
    (P : Lemma21PreStabInputs T.ClosedSubE T.stabE_Z T.originE)
    (placeOfD : P.DBar → T.PlaceL)
    (evalConstP : ∀ pt : P.DBar, taylorConstSubgroup T (placeOfD pt) →+ P.EBar)
    (onY : Set BK) where
  /-- Actual geometric descended Galois action on `E(L_w)` induced by `σ Y = Y`, commuting
  with `piLoc` and `galBLoc` and preserving the all-orders Taylor-fixed subgroup `E(k(w))`. -/
  galELoc : ∀ (σ : T.Gal) (w : T.PlaceL), T.ELoc w →+ T.ELoc (T.galPlace σ w)
  pi_comm_galBLoc : ∀ (σ : T.Gal) (w : T.PlaceL) (x : T.BLoc w),
    galELoc σ w (T.piLoc w x) = T.piLoc (T.galPlace σ w) (T.galBLoc σ w x)
  galELoc_preserves_const : ∀ (σ : T.Gal) (w : T.PlaceL) (z : T.ELoc w),
    (∀ h : ℕ, T.tauE h w z = T.inclE h w z) →
    ∀ h : ℕ, T.tauE h (T.galPlace σ w) (galELoc σ w z) =
      T.inclE h (T.galPlace σ w) (galELoc σ w z)
  galActD : T.Gal → Equiv.Perm P.DBar
  galActE : T.Gal → P.EBar →+ P.EBar
  galActE_surj : ∀ σ : T.Gal, Function.Surjective (galActE σ)
  galDelta : T.Gal → P.EBar
  /-- `Milne AV Corollary 20.4(b)`: the descended action on `E` is defined over `k`. -/
  galActE_frob : ∀ (σ : T.Gal) (x : P.EBar), galActE σ (P.frobE x) = P.frobE (galActE σ x)
  /-- Transporter property: `δ_σ = σ b - b` translates `σ Z` onto `Z`. -/
  gal_transporter : ∀ (σ : T.Gal) (z : P.EBar), z ∈ P.Z ↔ galActE σ z + galDelta σ ∈ P.Z
  galActD_mem_Dk : ∀ (σ : T.Gal) (n : ℕ) (pt : P.DBar), pt ∈ P.D_k n ↔ galActD σ pt ∈ P.D_k n
  placeOfD_gal : ∀ (σ : T.Gal) (pt : P.DBar), placeOfD (galActD σ pt) = T.galPlace σ (placeOfD pt)
  evalConstP_gal : ∀ (σ : T.Gal) (pt : P.DBar) (z : taylorConstSubgroup T (placeOfD pt)),
    galActE σ (evalConstP pt z) =
      evalConstP (galActD σ pt)
        (transportTaylorConst (placeOfD_gal σ pt)
          ⟨galELoc σ (placeOfD pt) z.1, galELoc_preserves_const σ (placeOfD pt) z.1 z.2⟩)
  galDelta_eq_evalConstP : ∀ (σ : T.Gal) (pt : P.DBar)
    (hmem : galELoc σ (placeOfD pt) (T.bLoc (placeOfD pt)) -
        T.bLoc (T.galPlace σ (placeOfD pt)) ∈
        taylorConstSubgroup T (T.galPlace σ (placeOfD pt))),
    galDelta σ =
      evalConstP (galActD σ pt)
        (transportTaylorConst (placeOfD_gal σ pt)
          ⟨galELoc σ (placeOfD pt) (T.bLoc (placeOfD pt)) -
            T.bLoc (T.galPlace σ (placeOfD pt)), hmem⟩)
  galDiffMorph : T.Gal → P.Morphism → P.Morphism
  eval_galDiffMorph : ∀ (σ : T.Gal) (f : P.Morphism) (pt : P.DBar),
    P.evalMorph (galDiffMorph σ f) (galActD σ pt) =
      galActE σ (P.evalMorph f pt) + galDelta σ - P.evalMorph f (galActD σ pt)
  galDiffConst : T.Gal → ℝ
  galDiffConst_pos : ∀ σ : T.Gal, 0 < galDiffConst σ
  deg_galDiffMorph : ∀ (σ : T.Gal) (f : P.Morphism),
    P.degMorph (galDiffMorph σ f) ≤ galDiffConst σ * P.degMorph f
  bezout_fiber_const : ∀ (n : ℕ) (g : P.Morphism) (c : P.EBar),
    P.degMorph g < ((P.D_k n).filter (fun pt => P.evalMorph g pt = c)).card →
    ∀ pt : P.DBar, P.evalMorph g pt = c
  EK' : Type
  [addCommGroupEK' : AddCommGroup EK']
  piHom : BK →+ EK'
  piHom_finiteIndex : Finite (EK' ⧸ piHom.range)
  PlaceL : Type
  closeAtPlace : PlaceL → ℕ → EK' → Prop
  closeAtPlace_anti : ∀ (w : PlaceL) {M₁ M₂ : ℕ} (y : EK'),
    M₁ ≤ M₂ → closeAtPlace w M₂ y → closeAtPlace w M₁ y
  pointAbovePlace : PlaceL → P.DBar
  descendedPoint : (f : P.Morphism) → (n e : ℕ) →
    (∀ pt, P.evalMorph f pt ∈ P.Z) →
    (∀ σ : T.Gal, ∀ pt : P.DBar,
      galActE σ (P.evalMorph f pt) + galDelta σ = P.evalMorph f (galActD σ pt)) →
    EK'
  descendedPoint_lift_in_Y : ∀ (f : P.Morphism) (n e : ℕ) (hfZ) (hgal) (b : BK),
    piHom b = descendedPoint f n e hfZ hgal → b ∈ onY
  psi_frob_pow_fixed_Dk : ∀ (n : ℕ) (pt : P.DBar), 1 ≤ n → pt ∈ P.D_k n →
    (P.frobE^[n]) (P.psi pt) = P.psi pt
  frob_power_local_precision : ∀ (f : P.Morphism) (n e : ℕ) (hfZ) (hgal) (w : PlaceL),
    (P.frobE^[n - e]) (P.evalMorph f (pointAbovePlace w)) = P.psi (pointAbovePlace w) →
    closeAtPlace w (P.q ^ (n - e)) (descendedPoint f n e hfZ hgal)
  adelic_to_profinite_conv : ∀ (y : ℕ → EK'),
    (∀ (w : PlaceL) (M : ℕ), ∀ᶠ k in Filter.atTop, closeAtPlace w M (y k)) →
    ∀ m : ℕ+, ∀ᶠ k in Filter.atTop, congrMod (mapProfinite piHom u) (y k) m

attribute [instance] DescendedGaloisOrbitData.addCommGroupEK'

/-- Full Section 3 source-level bundle feeding directly into `proposition_3_1_constant_descent`:
for each minimal eligible locus `Y`, attaches `TaylorOrbitSourceData BK u` AND
`Lemma21PreStabInputs` (receiving the quotient's proved trivial stabilizer `hstab`),
plus Eq. (6a) (`memY_of_pi_sub_b_in_Z`) and post-descent `mkDescendedGalois` guarded by
`∀ σ, galSubY σ Y_subL = Y_subL` — so Lean PROVES IN ORDER:
1. `hstab : stabE_Z = originE` and `Z_trivial_stab`;
2. `hpsiZ : ∀ P, psi P ∈ Z` via `lemma_2_1_interpolation`;
3. `∀ w, uLoc w ∈ Y_subL` (recovering ALL local points via Eq. (6a));
4. `∀ σ, σ Y = Y` (by `uLoc_gal_inv` + density + inverse);
5. `galELoc` via Galois descent + `pi_uLoc_gal_inv` + `galDelta_frob` (from `Z_trivial_stab`!)
   + `psi_equivariant`! -/
structure Prop31SourceInputs
    (BK : Type) [AddCommGroup BK] (u : ProfiniteElem BK)
    (curveD : WeilPlaceData) (seq : ℕ → ℕ)
    (onY₀ : Set BK) (hitY₀ : ∀ n : ℕ, curveD.GeomPt n → Prop)
    [∀ n, DecidablePred (hitY₀ n)] where
  seq_div : DivisibleSeq seq
  eta : ℝ
  eta_pos : 0 < eta
  ClosedLocus : Type
  [ltClosed : LT ClosedLocus]
  wf_lt : WellFounded (fun Y₁ Y₂ : ClosedLocus => Y₁ < Y₂)
  Y₀ : ClosedLocus
  onLocus : ClosedLocus → Set BK
  onLocus_Y₀ : onLocus Y₀ = onY₀
  onLocus_mono : ∀ {Y₁ Y₂ : ClosedLocus}, Y₁ < Y₂ → onLocus Y₁ ⊆ onLocus Y₂
  hitLocus : ClosedLocus → ∀ n : ℕ, curveD.GeomPt n → Prop
  [decHitLocus : ∀ Y n, DecidablePred (hitLocus Y n)]
  hitLocus_Y₀ : ∀ n P, hitLocus Y₀ n P ↔ hitY₀ n P
  hitLocus_mono : ∀ {Y₁ Y₂ : ClosedLocus} {n : ℕ} {P : curveD.GeomPt n},
    Y₁ < Y₂ → hitLocus Y₁ n P → hitLocus Y₂ n P
  locus_le_Y₀ : ∀ Y : ClosedLocus, Y = Y₀ ∨ Y < Y₀
  hits_Y₀ : ∀ j : ℕ,
    eta * (curveD.q : ℝ) ^ (seq j) ≤
      ((Finset.univ.filter (fun P : curveD.GeomPt (seq j) => hitY₀ (seq j) P)).card : ℝ)
  MinimalOrbitData : (Y : ClosedLocus) → (sub : ℕ → ℕ) → (η' : ℝ) →
    StrictMono sub → 0 < η' →
    (∀ k : ℕ, η' * (curveD.q : ℝ) ^ (seq (sub k)) ≤
      ((Finset.univ.filter (fun P : curveD.GeomPt (seq (sub k)) => hitLocus Y (seq (sub k)) P)).card : ℝ)) →
    (∀ Y' : ClosedLocus, Y' < Y → ∀ δ : ℝ, 0 < δ → ∀ᶠ k in Filter.atTop,
      ((Finset.univ.filter (fun P : curveD.GeomPt (seq (sub k)) => hitLocus Y' (seq (sub k)) P)).card : ℝ) <
        δ * (curveD.q : ℝ) ^ (seq (sub k))) → Type
  mkOrbitData : ∀ (Y : ClosedLocus) (sub : ℕ → ℕ) (η' : ℝ)
    (hsub : StrictMono sub) (hη' : 0 < η')
    (hpos : ∀ k : ℕ, η' * (curveD.q : ℝ) ^ (seq (sub k)) ≤
      ((Finset.univ.filter (fun P : curveD.GeomPt (seq (sub k)) => hitLocus Y (seq (sub k)) P)).card : ℝ))
    (hlittleo : ∀ Y' : ClosedLocus, Y' < Y → ∀ δ : ℝ, 0 < δ → ∀ᶠ k in Filter.atTop,
      ((Finset.univ.filter (fun P : curveD.GeomPt (seq (sub k)) => hitLocus Y' (seq (sub k)) P)).card : ℝ) <
        δ * (curveD.q : ℝ) ^ (seq (sub k))),
    MinimalOrbitData Y sub η' hsub hη' hpos hlittleo
  taylorData : ∀ {Y sub η' hsub hη' hpos hlittleo},
    MinimalOrbitData Y sub η' hsub hη' hpos hlittleo → TaylorOrbitSourceData BK u
  [fintypeGal : ∀ {Y sub η' hsub hη' hpos hlittleo}
    (od : MinimalOrbitData Y sub η' hsub hη' hpos hlittleo), Fintype (taylorData od).Gal]
  interpPre : ∀ {Y sub η' hsub hη' hpos hlittleo}
    (od : MinimalOrbitData Y sub η' hsub hη' hpos hlittleo),
    Lemma21PreStabInputs (taylorData od).ClosedSubE (taylorData od).stabE_Z (taylorData od).originE
  frobE_surj : ∀ {Y sub η' hsub hη' hpos hlittleo}
    (od : MinimalOrbitData Y sub η' hsub hη' hpos hlittleo),
    Function.Surjective (interpPre od).frobE
  cD : ∀ {Y sub η' hsub hη' hpos hlittleo}, MinimalOrbitData Y sub η' hsub hη' hpos hlittleo → ℝ
  cD_pos : ∀ {Y sub η' hsub hη' hpos hlittleo} (od : MinimalOrbitData Y sub η' hsub hη' hpos hlittleo),
    0 < cD od
  nD : ∀ {Y sub η' hsub hη' hpos hlittleo}, MinimalOrbitData Y sub η' hsub hη' hpos hlittleo → ℕ
  Dk_card_lower : ∀ {Y sub η' hsub hη' hpos hlittleo} (od : MinimalOrbitData Y sub η' hsub hη' hpos hlittleo)
    (n : ℕ), nD od ≤ n →
    cD od * ((interpPre od).q : ℝ) ^ n ≤ (((interpPre od).D_k n).card : ℝ)
  /-- Pre-descent geometric-point residue evaluation `evalConstP : E(k(w)) →+ E(k̄)` and
  Eq. (6a) (`Y = π⁻¹(b + Z_L)`): `α_w = π(u_w) - b ∈ Z` implies `u_w ∈ Y(L_w)`. -/
  placeOfD : ∀ {Y sub η' hsub hη' hpos hlittleo}
    (od : MinimalOrbitData Y sub η' hsub hη' hpos hlittleo),
    (interpPre od).DBar → (taylorData od).PlaceL
  placeOfD_surj : ∀ {Y sub η' hsub hη' hpos hlittleo}
    (od : MinimalOrbitData Y sub η' hsub hη' hpos hlittleo),
    Function.Surjective (placeOfD od)
  evalConstP : ∀ {Y sub η' hsub hη' hpos hlittleo}
    (od : MinimalOrbitData Y sub η' hsub hη' hpos hlittleo) (P : (interpPre od).DBar),
    taylorConstSubgroup (taylorData od) (placeOfD od P) →+ (interpPre od).EBar
  psi_eq_evalConstP : ∀ {Y sub η' hsub hη' hpos hlittleo}
    (od : MinimalOrbitData Y sub η' hsub hη' hpos hlittleo) (P : (interpPre od).DBar)
    (hmem : (taylorData od).piLoc (placeOfD od P) ((taylorData od).uLoc (placeOfD od P)) -
        (taylorData od).bLoc (placeOfD od P) ∈ taylorConstSubgroup (taylorData od) (placeOfD od P)),
    (interpPre od).psi P =
      evalConstP od P ⟨(taylorData od).piLoc (placeOfD od P) ((taylorData od).uLoc (placeOfD od P)) -
        (taylorData od).bLoc (placeOfD od P), hmem⟩
  /-- Eq. (6a) preimage membership (`Y = π⁻¹(b + Z_L)`): once `ψ(P) ∈ Z` for a geometric
  point `P` over `w`, the local point `u_w` lies on `Y(L_w)`. -/
  memY_of_pi_sub_b_in_Z : ∀ {Y sub η' hsub hη' hpos hlittleo}
    (od : MinimalOrbitData Y sub η' hsub hη' hpos hlittleo) (P : (interpPre od).DBar)
    (hmem : (taylorData od).piLoc (placeOfD od P) ((taylorData od).uLoc (placeOfD od P)) -
        (taylorData od).bLoc (placeOfD od P) ∈ taylorConstSubgroup (taylorData od) (placeOfD od P)),
    evalConstP od P ⟨(taylorData od).piLoc (placeOfD od P) ((taylorData od).uLoc (placeOfD od P)) -
        (taylorData od).bLoc (placeOfD od P), hmem⟩ ∈ (interpPre od).Z →
    (taylorData od).memSubBL (placeOfD od P) ((taylorData od).uLoc (placeOfD od P))
      (taylorData od).Y_subL
  /-- Post-descent Galois-quotient data constructed ONLY AFTER Lean proves `σ Y = Y`!
  Returns the actual geometric descended action `galELoc` bundled with its compatible `galActE`
  and `EK'` (no arbitrary non-geometric local action quantified over). -/
  mkDescendedGalois : ∀ {Y sub η' hsub hη' hpos hlittleo}
    (od : MinimalOrbitData Y sub η' hsub hη' hpos hlittleo),
    (∀ σ : (taylorData od).Gal,
      (taylorData od).galSubY σ (taylorData od).Y_subL = (taylorData od).Y_subL) →
    DescendedGaloisOrbitData (taylorData od) (interpPre od) (placeOfD od) (evalConstP od)
      (onLocus Y)

attribute [instance] Prop31SourceInputs.ltClosed Prop31SourceInputs.decHitLocus
  Prop31SourceInputs.fintypeGal

/-! ## Group 3: Lemma 4.2 Concrete Kummer Cocycle & Tate-Module Primitives (Section 4.1) -/

/-- Concrete inverse-limit `ℓ`-adic Tate module `T_ℓ(V) = \varprojlim_a V[ℓ^a](L^{sep})`
as an additive subgroup of `ℕ → Vsep`. -/
def tateModuleSubgroup {Vsep : Type} [AddCommGroup Vsep] (ell : ℕ) : AddSubgroup (ℕ → Vsep) where
  carrier := { t | ∀ a : ℕ, ell • t (a + 1) = t a ∧ (ell ^ a) • t a = 0 }
  zero_mem' _ := ⟨smul_zero _, smul_zero _⟩
  add_mem' {x y} hx hy a :=
    ⟨by rw [Pi.add_apply, smul_add, (hx a).1, (hy a).1]; rfl,
     by rw [Pi.add_apply, smul_add, (hx a).2, (hy a).2, add_zero]⟩
  neg_mem' {x} hx a :=
    ⟨by rw [Pi.neg_apply, smul_neg, (hx a).1]; rfl,
     by rw [Pi.neg_apply, smul_neg, (hx a).2, neg_zero]⟩

/-- The `ℓ`-adic Tate module `T_ℓ(V)`. -/
abbrev TateModule {Vsep : Type} [AddCommGroup Vsep] (ell : ℕ) : Type :=
  tateModuleSubgroup (Vsep := Vsep) ell

/-- Finite Galois quotient factoring the finite-level Tate-module actions and Kummer
cocycles at chosen levels `levels`, equipped with pure geometric Chebotarev on
`NQuot = (G_geom ⊓ N_all).map qMap`. -/
structure FiniteLevelQuotientData {curve : WeilPlaceData} {r : ℕ}
    (GalL : Type) [Group GalL] (Vsep : Type) [AddCommGroup Vsep]
    (actGL : GalL → (Vsep →+ Vsep))
    (hasZeroPlace : Fin r → Prop)
    (ell : ∀ i : Fin r, hasZeroPlace i → ℕ)
    (za : ∀ i, hasZeroPlace i → ℕ → Vsep)
    (Dw : curve.Place → Subgroup GalL)
    (NSub : Subgroup GalL)
    (levels : ∀ i : Fin r, hasZeroPlace i → ℕ) where
  GalQuot : Type
  [groupGalQuot : Group GalQuot]
  [fintypeGalQuot : Fintype GalQuot]
  [decEqGalQuot : DecidableEq GalQuot]
  qMap : GalL →* GalQuot
  qMap_surj : Function.Surjective qMap
  isUnramified : curve.Place → Prop
  [decUnramified : DecidablePred isUnramified]
  frobGL : curve.Place → GalL
  frobGL_mem_Dw : ∀ w, isUnramified w → frobGL w ∈ Dw w
  factors_levels : ∀ i hi (σ₁ σ₂ : GalL), qMap σ₁ = qMap σ₂ →
    (∀ t : TateModule (Vsep := Vsep) (ell i hi),
      actGL σ₁ (t.1 (levels i hi)) = actGL σ₂ (t.1 (levels i hi))) ∧
    actGL σ₁ (za i hi (levels i hi)) - za i hi (levels i hi) =
      actGL σ₂ (za i hi (levels i hi)) - za i hi (levels i hi)
  geometric_chebotarev : ∀ g : NSub.map qMap,
    ∃ (d : ℕ) (η : ℝ) (N₀ : ℕ), 1 ≤ d ∧ 0 < η ∧
      ∀ n ≥ N₀, d ∣ n →
        η * (curve.q : ℝ) ^ n / (n : ℝ) ≤
          open Classical in
          (((curve.placesOfDeg n).filter (fun w =>
            isUnramified w ∧ ∃ h : GalQuot, h * g.1 * h⁻¹ = qMap (frobGL w))).card : ℝ)

attribute [instance] FiniteLevelQuotientData.groupGalQuot
  FiniteLevelQuotientData.fintypeGalQuot FiniteLevelQuotientData.decEqGalQuot
  FiniteLevelQuotientData.decUnramified

/-- Source-level Kummer-cocycle data for Section 4.1 (Lemma 4.2):
constructs the cocycles `c_i(σ) = (σ z_a - z_a)_a ∈ T_{ℓ_i}` directly from compatible
separable division systems `(R_a, S_a, z_a)` (`PV 3.1`), proves infinite order in `H¹`
and local coboundary at zero places, uses `Creutz 3.9` + `geometric_kernel_persistence` +
pro-`ℓ'` persistence to obtain infinite image on `N`, and PROVES both `ker_index_gt` (at
a chosen finite level `a_i`) and `local_zero_gives_ker`! -/
structure Lemma42SourceInputs (curve : WeilPlaceData) (r : ℕ) where
  VL : Type
  [addCommGroupVL : AddCommGroup VL]
  ys : Fin r → ProfiniteElem VL
  ys_ne_zero : ∀ i : Fin r, ys i ≠ 0
  Vsep : Type
  [addCommGroupVsep : AddCommGroup Vsep]
  [decEqVsep : DecidableEq Vsep]
  iotaV : VL →+ Vsep
  iotaV_inj : Function.Injective iotaV
  /-- Absolute Galois group `G_L` acting on `V(L^{sep})` with `G_L`-fixed points equal to `V(L)`. -/
  GalL : Type
  [groupGalL : Group GalL]
  actGL : GalL → (Vsep →+ Vsep)
  actGL_one : ∀ x, actGL 1 x = x
  actGL_mul : ∀ σ τ x, actGL (σ * τ) x = actGL σ (actGL τ x)
  fixed_eq_VL : ∀ x : Vsep, (∀ σ : GalL, actGL σ x = x) ↔ ∃ v : VL, iotaV v = x
  /-- Local nonvanishing and active indices (those with a zero place). -/
  locallyNonzero : Fin r → curve.Place → Prop
  [decLocallyNonzero : ∀ i w, Decidable (locallyNonzero i w)]
  hasZeroPlace : Fin r → Prop
  [decHasZeroPlace : DecidablePred hasZeroPlace]
  nonzero_everywhere_of_not_hasZero : ∀ i, ¬ hasZeroPlace i → ∀ w, locallyNonzero i w
  /-- For each active index `i`: prime `ℓ_i`, compatible sequence `(R_a, S_a)` in `V(L)`
  representing the EXACT completed element `ys i` modulo `ℓ_i^a` (with `ys i` of infinite
  order in the `ℓ_i`-adic completion), and compatible separable divisions `z_a` (`PV Lemma 3.1`). -/
  ell : ∀ i : Fin r, hasZeroPlace i → ℕ
  ell_prime : ∀ i hi, Nat.Prime (ell i hi)
  Ra : ∀ i, hasZeroPlace i → ℕ → VL
  Sa : ∀ i, hasZeroPlace i → ℕ → VL
  Ra_step : ∀ i hi a, Ra i hi (a + 1) = Ra i hi a + (ell i hi ^ a) • Sa i hi a
  /-- Congruence tying `Ra i hi a` directly to `ys i` modulo `ℓ_i^a`. -/
  Ra_compat_ys : ∀ i hi a, congrMod (ys i) (Ra i hi a) ⟨ell i hi ^ a, pow_pos (ell_prime i hi).pos a⟩
  /-- `ys i` has infinite order in the `ℓ_i`-adic completion (implies `Ra_inf_order` in Lean!). -/
  ys_ell_inf_order : ∀ i hi (b : ℕ), 1 ≤ b →
    ∃ a : ℕ, (b • ys i).1 ⟨ell i hi ^ a, pow_pos (ell_prime i hi).pos a⟩ ≠ 0
  za : ∀ i, hasZeroPlace i → ℕ → Vsep
  za_pow : ∀ i hi a, (ell i hi ^ a) • za i hi a = iotaV (Ra i hi a)
  za_step : ∀ i hi a, ell i hi • za i hi (a + 1) = za i hi a + iotaV (Sa i hi a)
  /-- Local zero at place `w` gives a decomposition group `Dw w ≤ G_L` and compatible local
  division sequence `z_{a,w}` fixed by `Dw w` (compactness + `PV Lemma 3.1`). -/
  Dw : curve.Place → Subgroup GalL
  local_zero_divisions : ∀ (i : Fin r) (hi : hasZeroPlace i) (w : curve.Place),
    ¬ locallyNonzero i w →
    ∃ zaw : ℕ → Vsep,
      (∀ a, (ell i hi ^ a) • zaw a = iotaV (Ra i hi a)) ∧
      (∀ a, ell i hi • zaw (a + 1) = zaw a + iotaV (Sa i hi a)) ∧
      (∀ σ ∈ Dw w, ∀ a, actGL σ (zaw a) = zaw a)
  /-- Geometric Galois subgroup `G_geom ◁ GalL` (abelian quotient `GalL / G_geom`),
  INDIVIDUAL Tate-module action kernels `N_indiv i hi ◁ GalL` (for `Creutz, arXiv:2510.25931v2 (2026),
  Lemma 3.9`), and common kernel `N_all ◁ GalL` (`N_all ≤ N_indiv i hi`), acting trivially ONLY
  on actual compatible inverse-limit systems `TateModule (ell i hi)` (valid at all primes including `p`).
  Infinite image on `G_geom ⊓ N_all` is PROVED in Lean by chaining:
  `Ra_inf_order` → `kummer_cocycle_infinite_order` → Lagrange → `geometric_kernel_persistence` →
  pro-other-prime `ℓ_i`-divisibility into `TateModule (ell i hi)` → `creutz_3_9_indiv`! -/
  G_geom : Subgroup GalL
  [normalG_geom : G_geom.Normal]
  comm_in_G_geom : ∀ g h : GalL, g * h * g⁻¹ * h⁻¹ ∈ G_geom
  N_indiv : ∀ i : Fin r, hasZeroPlace i → Subgroup GalL
  [normalN_indiv : ∀ i hi, (N_indiv i hi).Normal]
  N_indiv_triv_tate : ∀ (i : Fin r) (hi : hasZeroPlace i) (σ : GalL), σ ∈ N_indiv i hi →
    ∀ (t : TateModule (Vsep := Vsep) (ell i hi)) (a : ℕ), actGL σ (t.1 a) = t.1 a
  N_all : Subgroup GalL
  [normalN_all : N_all.Normal]
  /-- Exact identification of `N_all` as the intersection `⋂_i N_indiv i hi`. -/
  N_all_eq_inter : ∀ σ : GalL, σ ∈ N_all ↔ ∀ (i : Fin r) (hi : hasZeroPlace i), σ ∈ N_indiv i hi
  /-- Pro-other-prime congruence structure of `N_indiv i hi / N_all`: there is a finite-exponent
  quotient (`D ≥ 1`, `σ^D ∈ P`) by a subgroup `P ≤ N_indiv i hi` whose image modulo `N_all` is
  `ℓ_i`-divisible (coming from the pro-`ℓ_j` congruence subgroups `1 + ℓ_j M_{2g}(ℤ_{ℓ_j})` for
  `ℓ_j ≠ ℓ_i`). Lean PROVES unconditionally that every homomorphism `P → TateModule (ell i hi)`
  vanishing on `N_all` vanishes on `P`, hence `D • φ = 0` on `N_indiv i hi`! -/
  pro_other_prime_sub : ∀ (i : Fin r) (hi : hasZeroPlace i),
    ∃ (P : Subgroup (N_indiv i hi)) (D : ℕ), 1 ≤ D ∧
      (∀ σ : N_indiv i hi, σ ^ D ∈ P) ∧
      (∀ x ∈ P, ∀ a : ℕ, ∃ y ∈ P, ∃ z ∈ N_all, x.1 = y.1 ^ (ell i hi ^ a) * z)
  /-- `T_{ℓ_i}^{G_L} = 0` (finiteness of `V(L)[ℓ_i^∞]`, Section 4.1). -/
  tate_invariants_zero : ∀ (i : Fin r) (hi : hasZeroPlace i)
    (t : TateModule (Vsep := Vsep) (ell i hi)),
    (∀ (σ : GalL) (a : ℕ), actGL σ (t.1 a) = t.1 a) → t = 0
  /-- **`Creutz, arXiv:2510.25931v2 (2026), Lemma 3.9`** on the INDIVIDUAL kernel `N_indiv i hi`:
  `H¹(G_L / N_indiv i hi, T_{ℓ_i})` is finite, hence killed by some `B ≥ 1`. -/
  creutz_3_9_indiv : ∀ (i : Fin r) (hi : hasZeroPlace i),
    ∃ B : ℕ, 1 ≤ B ∧ ∀ (m : ℕ),
      (∀ σ ∈ N_indiv i hi, ∀ a : ℕ, m • (actGL σ (za i hi a) - za i hi a) = 0) →
      ∃ t : TateModule (Vsep := Vsep) (ell i hi),
        ∀ (σ : GalL) (a : ℕ), (B * m) • (actGL σ (za i hi a) - za i hi a) = actGL σ (t.1 a) - t.1 a
  /-- Finite Galois quotient `GalQuot` factoring BOTH the action on actual Tate-module
  coordinates `t.1 (levels i hi)` AND the finite-level cocycles `σ ↦ σ(z_{a_i}) - z_{a_i}`,
  with geometric Chebotarev on `NQuot = (G_geom ⊓ N_all).map qMap`. -/
  finiteQuotientOfLevels : (levels : ∀ i : Fin r, hasZeroPlace i → ℕ) →
    FiniteLevelQuotientData GalL Vsep actGL hasZeroPlace ell za Dw (G_geom ⊓ N_all) levels

attribute [instance] Lemma42SourceInputs.addCommGroupVL Lemma42SourceInputs.addCommGroupVsep
  Lemma42SourceInputs.decEqVsep Lemma42SourceInputs.groupGalL
  Lemma42SourceInputs.decLocallyNonzero Lemma42SourceInputs.decHasZeroPlace
  Lemma42SourceInputs.normalG_geom Lemma42SourceInputs.normalN_indiv Lemma42SourceInputs.normalN_all

/-! ## Group 4: Lemma 4.3 & Theorem 4.1 Source-Level Primitives (Section 4.2–4.3) -/

/-- Source-level inputs for Lemma 4.3 (Section 4.2): derives BOTH `pink_rossler_traceless`
(from Pink--Rössler Theorem 3.6(b) + stabilizer splitting + tracelessness of `C`) AND
`rossler_creutz_exc` (from uniform Rössler Proposition 3.1 level `a` + choosing `R mod p^a`
+ Creutz Corollary 5.4) in Lean! -/
structure Lemma43SourceInputs where
  Ext : Type
  baseExt : Ext
  LeExt : Ext → Ext → Prop
  leExt_refl : ∀ L, LeExt L L
  leExt_trans : ∀ {L₁ L₂ L₃}, LeExt L₁ L₂ → LeExt L₂ L₃ → LeExt L₁ L₃
  joinExt : Ext → Ext → Ext
  le_joinExt_left : ∀ L₁ L₂, LeExt L₁ (joinExt L₁ L₂)
  le_joinExt_right : ∀ L₁ L₂, LeExt L₂ (joinExt L₁ L₂)
  ClosedSub : Type
  dim : ClosedSub → ℕ
  SubScheme : ClosedSub → ClosedSub → Prop
  subScheme_refl : ∀ U, SubScheme U U
  subScheme_trans : ∀ {U V Z}, SubScheme U V → SubScheme V Z → SubScheme U Z
  IsGeomIntegral : ClosedSub → Prop
  HasDenseTorsionTranslate : ClosedSub → Prop
  LocalVal : Type
  memLocal : LocalVal → ClosedSub → Prop
  memLocal_of_subScheme : ∀ {U V : ClosedSub} {x : LocalVal},
    SubScheme U V → memLocal x U → memLocal x V
  W : ClosedSub
  ClosedB : Ext → Type
  CPts : Ext → Type
  AbSubC : Ext → Type
  bcClosedB : ∀ {L₁ L₂}, LeExt L₁ L₂ → ClosedB L₁ → ClosedB L₂
  bcCPts : ∀ {L₁ L₂}, LeExt L₁ L₂ → CPts L₁ → CPts L₂
  bcAbSubC : ∀ {L₁ L₂}, LeExt L₁ L₂ → AbSubC L₁ → AbSubC L₂
  memProduct : ∀ {L : Ext}, LocalVal → ClosedB L → CPts L → AbSubC L → Prop
  productSubW : ∀ {L : Ext}, ClosedB L → CPts L → AbSubC L → Prop
  memProduct_bc : ∀ {L₁ L₂} (h : LeExt L₁ L₂) {x Y c H},
    memProduct x Y c H → memProduct x (bcClosedB h Y) (bcCPts h c) (bcAbSubC h H)
  productSubW_bc : ∀ {L₁ L₂} (h : LeExt L₁ L₂) {Y c H},
    productSubW Y c H → productSubW (bcClosedB h Y) (bcCPts h c) (bcAbSubC h H)
  decompComponents : ∀ U : ClosedSub, SubScheme U W →
    ∃ (comps : Finset ClosedSub),
      (∀ V ∈ comps, IsGeomIntegral V ∧ dim V ≤ dim U ∧ SubScheme V U) ∧
      (∀ x : LocalVal, memLocal x U → ∃ V ∈ comps, memLocal x V)
  /-- **Branch 1 primitives (`Pink--Rossler Theorem 3.6(b)` + algebraic-homomorphism
  tracelessness) using an independent geometric-point type `GeomPt` separated from the
  fixed-tuple `LocalVal`:**
  For a geometrically integral `V ⊂ W` with a dense-torsion translate:
  (a) `GeomPt` ranges over ALL geometric points of `(B × C)(L̄)` (independent of the fixed
      tuple's local values `LocalVal` used in Branch 2's `creutz_cor_5_4`!);
  (b) `Pink--Rossler Theorem 3.6(b)` characterizes `V` on ALL geometric points `GeomPt`
      (and restricts on `LocalVal`) via an **algebraic** homomorphism
      `phiC_const : M →+ QuotCVal L H` (`IsAlgHom L H M phiC_const`);
  (c) Geometric tracelessness of `C` (`traceless_hom_zero`) applies ONLY to designated
      **algebraic homomorphisms** (`IsAlgHom L H M φ`) on `(M, hGrpM)`;
  (d) Lean PROVES BOTH `productSubW Y c H` (over ALL geometric points `GeomPt` via `V ⊆ W`
      + `productSubW_of_geom_sub_W`!) AND `∀ x ∈ V, memProduct x Y c H`!
  `IsConstAb` depends on BOTH the carrier type `M` AND its actual additive group structure. -/
  GeomPt : Type
  memGeom : GeomPt → ClosedSub → Prop
  memGeom_of_subScheme : ∀ {U V : ClosedSub} {p : GeomPt},
    SubScheme U V → memGeom p U → memGeom p V
  IsConstAb : ∀ (_L : Ext) (M : Type), AddCommGroup M → Prop
  QuotCVal : ∀ (L : Ext), AbSubC L → Type
  [addCommGroupQuotCVal : ∀ L H, AddCommGroup (QuotCVal L H)]
  /-- Designated predicate identifying **algebraic** homomorphisms `M →+ C_L / H` (not
  arbitrary abstract group homomorphisms on geometric points). -/
  IsAlgHom : ∀ (L : Ext) (H : AbSubC L) (M : Type) [AddCommGroup M], (M →+ QuotCVal L H) → Prop
  geomBIn : ∀ {L : Ext}, GeomPt → ClosedB L → Prop
  geomCProj : ∀ {L : Ext} (H : AbSubC L), GeomPt → QuotCVal L H
  locBIn : ∀ {L : Ext}, LocalVal → ClosedB L → Prop
  locCProj : ∀ {L : Ext} (H : AbSubC L), LocalVal → QuotCVal L H
  evalCPt : ∀ {L : Ext} (H : AbSubC L), CPts L → QuotCVal L H
  memProduct_of_coords : ∀ {L : Ext} {x : LocalVal} {Y : ClosedB L} {c : CPts L} {H : AbSubC L},
    locBIn x Y → locCProj H x = evalCPt H c → memProduct x Y c H
  /-- Scheme-inclusion criterion for a reduced product `Y × (c + H) ⊆ W` tested over ALL
  geometric points `p : GeomPt` (NOT merely the fixed tuple's `LocalVal`!). -/
  productSubW_of_geom_sub_W : ∀ {L : Ext} {Y : ClosedB L} {c : CPts L} {H : AbSubC L},
    (∀ p : GeomPt, geomBIn p Y → geomCProj H p = evalCPt H c → memGeom p W) →
    productSubW Y c H
  pink_rossler_3_6_b : ∀ V : ClosedSub,
    IsGeomIntegral V → SubScheme V W → HasDenseTorsionTranslate V →
    ∃ (L : Ext) (Y : ClosedB L) (c : CPts L) (H : AbSubC L)
      (M : Type) (hGrpM : AddCommGroup M),
      IsConstAb L M hGrpM ∧
      ∃ (Z_M : Set M) (phiC_const : M →+ QuotCVal L H)
        (geomBParam : GeomPt → M → Prop),
        IsAlgHom L H M phiC_const ∧
        (∀ p : GeomPt, geomBIn p Y ↔ ∃ m ∈ Z_M, geomBParam p m) ∧
        (∀ p : GeomPt, memGeom p V ↔
          ∃ m ∈ Z_M, geomBParam p m ∧ geomCProj H p = evalCPt H c + phiC_const m) ∧
        (∀ x : LocalVal, memLocal x V →
          locBIn x Y ∧ ∃ m ∈ Z_M, locCProj H x = evalCPt H c + phiC_const m)
  /-- Geometric tracelessness of `C`: every **algebraic** homomorphism (`IsAlgHom`) from a
  constant abelian variety `(M, hGrpM)` into any quotient `C_L / H` is identically zero. -/
  traceless_hom_zero : ∀ (L : Ext) (H : AbSubC L)
    (M : Type) [hGrpM : AddCommGroup M], IsConstAb L M hGrpM →
    ∀ (φ : M →+ QuotCVal L H), IsAlgHom L H M φ → ∀ (m : M), φ m = 0
  /-- **Branch 2 primitives (uniform `Rossler 3.1` + profinite representative `R mod p^a`
  + `Creutz 5.4`):**
  `PL` is the finitely generated group `(B × C)(L)` with completed point `uv : ProfiniteElem PL`
  and prime `primeP ≥ 2`. `rossler_3_1` supplies a **uniform** `a : ℕ` BEFORE choosing `R`,
  such that for EVERY `R : PL`, the translated exceptional locus `R + Exc_a(P, V - R)` is
  a proper closed subscheme of `V` (`dim < dim V`); choosing `R` representing `uv mod p^a`,
  `creutz_5_4` gives local containment! -/
  primeP : ℕ
  hp : Nat.Prime primeP
  PL : Type
  [addCommGroupPL : AddCommGroup PL]
  uv : ProfiniteElem PL
  excBack : ClosedSub → ℕ → PL → ClosedSub
  rossler_prop_3_1 : ∀ V : ClosedSub,
    IsGeomIntegral V → SubScheme V W → ¬ HasDenseTorsionTranslate V →
    ∃ a : ℕ, ∀ R : PL, SubScheme (excBack V a R) V ∧ dim (excBack V a R) < dim V
  creutz_cor_5_4 : ∀ (V : ClosedSub) (a : ℕ) (R : PL),
    congrMod uv R ⟨primeP ^ a, pow_pos hp.pos a⟩ →
    ∀ x : LocalVal, memLocal x V → memLocal x (excBack V a R)

attribute [instance] Lemma43SourceInputs.addCommGroupQuotCVal Lemma43SourceInputs.addCommGroupPL

/-- General textbook `Milne AV §8 & Proposition 12.1` (with separable descent and Weil
restriction lemmas) interface for the Section 4.3 initial splitting of `A / K`:
exposes ONLY the abelian-subvariety lattice of `A_{\bar K}` with bounded dimension `≤ dimA`,
Galois action on abelian subvarieties and constant-AV homomorphisms, separable descent +
Weil restriction and Poincaré complete reducibility (`Milne AV Prop. 12.1`) restricted
strictly to **Galois-stable** sums, and isogeny inversion (`Milne AV §8`).
From these pure textbook facts, Lean PROVES:
1. Existence of a maximal-dimension finite sum `V_max` of images of constant-AV homomorphisms;
2. Galois stability of `V_max` (from maximality + `GalK` action on `ConstHomToA`!);
3. Actual geometric tracelessness `∀ f : ConstHomToA, LeSub (imConst f) C → dimSub (imConst f) = 0`
   of the Poincaré complement `C` to `V_max` (with ZERO existential `Prop`!), carried
   directly into `Thm41SplitInputs` and `prodCoverSources`;
4. Construction of `A' ⊆ B × C` complementary to `(ker φ)⁰_red`, inversion of `φ|_{A'}` up
   to `[mSplit]`, and `phiB (rhoB a) + phiC (rhoC a) = mSplit • a`! -/
structure MilneAVSplitSourceInputs (AK : Type) [AddCommGroup AK] where
  AbSubA : Type
  dimA : ℕ
  dimSub : AbSubA → ℕ
  dimSub_le : ∀ V : AbSubA, dimSub V ≤ dimA
  zeroSub : AbSubA
  dim_zeroSub : dimSub zeroSub = 0
  LeSub : AbSubA → AbSubA → Prop
  leSub_refl : ∀ V, LeSub V V
  leSub_zero : ∀ V, LeSub zeroSub V
  sumSub : AbSubA → AbSubA → AbSubA
  sumSub_comm : ∀ V W, sumSub V W = sumSub W V
  le_sumSub_left : ∀ V W, LeSub V (sumSub V W)
  le_sumSub_right : ∀ V W, LeSub W (sumSub V W)
  leSub_sum_of_le : ∀ {U V W : AbSubA}, LeSub U W → LeSub V W → LeSub (sumSub U V) W
  eq_of_leSub_of_dim_eq : ∀ {U V : AbSubA}, LeSub U V → dimSub U = dimSub V → U = V
  /-- Textbook dimension growth: if `W ⊄ V`, then `dim(V + W) > dim V`. -/
  dim_sum_gt_of_not_le : ∀ V W : AbSubA, ¬ LeSub W V → dimSub V < dimSub (sumSub V W)
  /-- Finite intersection (`dim(V ∩ C) = 0`): no positive-dimensional abelian subvariety
  `W ⊆ C` lies in `V`. -/
  FiniteInter : AbSubA → AbSubA → Prop
  not_le_of_finiteInter : ∀ {V C W : AbSubA},
    FiniteInter V C → LeSub W C → 0 < dimSub W → ¬ LeSub W V
  /-- Algebraic homomorphisms from constant abelian varieties over `\bar K` into `A_{\bar K}`,
  and absolute Galois action `GalK` preserving dimension, zero, and sums. -/
  ConstHomToA : Type
  imConst : ConstHomToA → AbSubA
  GalK : Type
  galActSub : GalK → AbSubA → AbSubA
  galActConst : GalK → ConstHomToA → ConstHomToA
  imConst_gal : ∀ (σ : GalK) (f : ConstHomToA), imConst (galActConst σ f) = galActSub σ (imConst f)
  galActSub_zero : ∀ σ : GalK, galActSub σ zeroSub = zeroSub
  galActSub_sum : ∀ (σ : GalK) (U V : AbSubA),
    galActSub σ (sumSub U V) = sumSub (galActSub σ U) (galActSub σ V)
  galActSub_dim : ∀ (σ : GalK) (V : AbSubA), dimSub (galActSub σ V) = dimSub V
  /-- Separable descent for abelian subvarieties + Weil restriction (`Milne AV`, lemmas
  following Prop. 12.1), restricted strictly to **Galois-stable** finite sums! -/
  BKOf : (F : List ConstHomToA) →
    (∀ σ : GalK, galActSub σ (F.foldr (fun f acc => sumSub (imConst f) acc) zeroSub) =
      F.foldr (fun f acc => sumSub (imConst f) acc) zeroSub) → Type
  [addCommGroupBKOf : ∀ F hgal, AddCommGroup (BKOf F hgal)]
  phiBOf : ∀ (F : List ConstHomToA)
    (hgal : ∀ σ : GalK, galActSub σ (F.foldr (fun f acc => sumSub (imConst f) acc) zeroSub) =
      F.foldr (fun f acc => sumSub (imConst f) acc) zeroSub),
    BKOf F hgal →+ AK
  /-- Designated predicates identifying surjective homomorphisms `P → A` and isogenies `A' → A`. -/
  IsSurjToA : ∀ (P : Type) [AddCommGroup P], (P →+ AK) → Prop
  IsIsogenyToA : ∀ (A' : Type) [AddCommGroup A'], (A' →+ AK) → Prop
  /-- **`Milne AV Proposition 12.1` (Poincaré complete reducibility in `A`):**
  for any **Galois-stable** finite-sum subvariety `V = sumImgs F` (hence defined over `K`!),
  there is a complementary abelian subvariety `C / K` (`CK`, finitely generated by
  Mordell--Weil) with `FiniteInter V C` and surjection `φ = (phiB, phiC) : B × C → A`.
  (NO existential `Prop` — tracelessness `∀ f, LeSub (imConst f) C → dimSub (imConst f) = 0`
  is PROVED IN LEAN directly from `FiniteInter V_max C` and maximality of `V_max`!) -/
  poincare_complement_A : ∀ (F : List ConstHomToA)
    (hgal : ∀ σ : GalK, galActSub σ (F.foldr (fun f acc => sumSub (imConst f) acc) zeroSub) =
      F.foldr (fun f acc => sumSub (imConst f) acc) zeroSub),
    ∃ (C : AbSubA) (CK : Type) (_ : AddCommGroup CK) (_ : Module.Finite ℤ CK)
      (phiC : CK →+ AK),
      FiniteInter (F.foldr (fun f acc => sumSub (imConst f) acc) zeroSub) C ∧
      @IsSurjToA (BKOf F hgal × CK) inferInstance (AddMonoidHom.coprod (phiBOf F hgal) phiC)
  /-- **`Milne AV Proposition 12.1` applied to `(ker φ)⁰_red ⊆ P`:**
  for any surjective homomorphism `φ : P → A`, a Poincaré complement `A' ⊆ P` to
  `(ker φ)⁰_red` restricts `φ` to an isogeny `φ|_{A'} : A' → A`. -/
  poincare_complement_ker : ∀ (P : Type) [AddCommGroup P] (φ : P →+ AK),
    IsSurjToA P φ →
    ∃ (A'K : Type) (_ : AddCommGroup A'K) (inclA' : A'K →+ P),
      IsIsogenyToA A'K (φ.comp inclA')
  /-- **`Milne AV §8` (isogeny inversion):**
  any isogeny `ψ : A' → A` admits `m : ℕ+` and `ρ' : A → A'` with `ψ ∘ ρ' = [m]`. -/
  milne_av_isogeny_inversion : ∀ (A'K : Type) [AddCommGroup A'K] (ψ : A'K →+ AK),
    IsIsogenyToA A'K ψ →
    ∃ (m : ℕ+) (rho' : AK →+ A'K), ∀ a : AK, ψ (rho' a) = (m : ℕ) • a

attribute [instance] MilneAVSplitSourceInputs.addCommGroupBKOf

/-- Sum of images of a finite list of constant-AV homomorphisms into `A_{\bar K}`. -/
abbrev sumConstImgs {AK : Type} [AddCommGroup AK] (S : MilneAVSplitSourceInputs AK)
    (F : List S.ConstHomToA) : S.AbSubA :=
  F.foldr (fun f acc => S.sumSub (S.imConst f) acc) S.zeroSub

/-- Derived splitting output constructed in Lean from `MilneAVSplitSourceInputs`:
records `BK`, `CK`, `CSub`, `phiB`, `phiC`, `mSplit`, `isogInv` with `φ ∘ ρ = [mSplit]`,
AND the proved actual tracelessness predicate `∀ f, LeSub (imConst f) CSub → dimSub (imConst f) = 0`! -/
structure Thm41SplitInputs {AK : Type} [AddCommGroup AK] (S : MilneAVSplitSourceInputs AK) where
  BK : Type
  [addCommGroupBK : AddCommGroup BK]
  CK : Type
  [addCommGroupCK : AddCommGroup CK]
  [fgCK : Module.Finite ℤ CK]
  CSub : S.AbSubA
  C_traceless : ∀ f : S.ConstHomToA, S.LeSub (S.imConst f) CSub → S.dimSub (S.imConst f) = 0
  phiB : BK →+ AK
  phiC : CK →+ AK
  mSplit : ℕ+
  isogInv : AK →+ BK × CK
  isogInv_spec : ∀ a : AK, phiB (isogInv a).1 + phiC (isogInv a).2 = (mSplit : ℕ) • a

attribute [instance] Thm41SplitInputs.addCommGroupBK Thm41SplitInputs.addCommGroupCK
  Thm41SplitInputs.fgCK

/-- **Section 4.3 Maximality Lemma (PROVED IN LEAN):**
Among all finite lists of constant-AV homomorphisms into `A_{\bar K}`, there exists one
whose sum of images attains the maximum possible dimension (`≤ dimA`). -/
lemma exists_max_const_sum {AK : Type} [AddCommGroup AK] (S : MilneAVSplitSourceInputs AK) :
    ∃ F_max : List S.ConstHomToA,
      ∀ F : List S.ConstHomToA, S.dimSub (sumConstImgs S F) ≤ S.dimSub (sumConstImgs S F_max) := by
  have haux : ∀ n : ℕ,
      (∀ F : List S.ConstHomToA, S.dimSub (sumConstImgs S F) ≤ n) →
      ∃ F_max : List S.ConstHomToA,
        ∀ F : List S.ConstHomToA, S.dimSub (sumConstImgs S F) ≤ S.dimSub (sumConstImgs S F_max) := by
    intro n
    induction n with
    | zero =>
      intro hle
      exact ⟨[], fun F => by have := hle F; omega⟩
    | succ k ih =>
      intro hle
      by_cases hhit : ∃ F : List S.ConstHomToA, S.dimSub (sumConstImgs S F) = k + 1
      · rcases hhit with ⟨F_max, hF⟩
        exact ⟨F_max, fun F => hF ▸ hle F⟩
      · push Not at hhit
        exact ih fun F => Nat.le_of_lt_succ (lt_of_le_of_ne (hle F) (hhit F))
  exact haux S.dimA (fun F => S.dimSub_le (sumConstImgs S F))

/-- **Section 4.3 Galois Stability of the Maximal Constant-Image Sum (PROVED IN LEAN):**
Any maximal-dimension finite sum `V_max = sumConstImgs S F_max` contains every `imConst f`,
hence contains every Galois conjugate `galActSub σ V_max` of the same dimension, hence is
Galois-stable (`∀ σ : S.GalK, S.galActSub σ V_max = V_max`)! -/
lemma max_const_sum_galois_stable {AK : Type} [AddCommGroup AK]
    (S : MilneAVSplitSourceInputs AK) (F_max : List S.ConstHomToA)
    (hmax : ∀ F : List S.ConstHomToA,
      S.dimSub (sumConstImgs S F) ≤ S.dimSub (sumConstImgs S F_max)) :
    ∀ σ : S.GalK, S.galActSub σ (sumConstImgs S F_max) = sumConstImgs S F_max := by
  have hcontains : ∀ f : S.ConstHomToA, S.LeSub (S.imConst f) (sumConstImgs S F_max) := by
    intro f
    by_contra hnot
    have hgt := S.dim_sum_gt_of_not_le (sumConstImgs S F_max) (S.imConst f) hnot
    have hle : S.dimSub (S.sumSub (sumConstImgs S F_max) (S.imConst f)) ≤
        S.dimSub (sumConstImgs S F_max) := by
      have hcons := hmax (f :: F_max)
      simpa [sumConstImgs, S.sumSub_comm] using hcons
    exact not_lt_of_ge hle hgt
  intro σ
  have hle_gal : ∀ L : List S.ConstHomToA,
      S.LeSub (S.galActSub σ (sumConstImgs S L)) (sumConstImgs S F_max) := by
    intro L
    induction L with
    | nil =>
      change S.LeSub (S.galActSub σ S.zeroSub) (sumConstImgs S F_max)
      rw [S.galActSub_zero]
      exact S.leSub_zero _
    | cons f rest ih =>
      change S.LeSub (S.galActSub σ (S.sumSub (S.imConst f) (sumConstImgs S rest))) _
      rw [S.galActSub_sum, ← S.imConst_gal σ f]
      exact S.leSub_sum_of_le (hcontains (S.galActConst σ f)) ih
  exact S.eq_of_leSub_of_dim_eq (hle_gal F_max) (S.galActSub_dim σ (sumConstImgs S F_max))

/-- **Section 4.3 Initial Splitting Builder (PROVED IN LEAN from `MilneAVSplitSourceInputs`):**
1. Extracts a maximal-dimension constant-image sum `F_max` (`exists_max_const_sum`);
2. PROVES Galois stability `hgal` of `V_max` (`max_const_sum_galois_stable`);
3. Applies `Milne AV Prop. 12.1` strictly on the Galois-stable `V_max` to get Poincaré
   complement `C` (`FiniteInter V_max C`) and PROVES actual geometric tracelessness
   `∀ f, LeSub (imConst f) C → dimSub (imConst f) = 0`;
4. Applies `Milne AV Prop. 12.1` to `(ker φ)⁰_red ⊆ B × C` + `Milne AV §8` isogeny inversion,
   constructing `Thm41SplitInputs S` (carrying `C_traceless` into `SourceClosureInputs`)! -/
noncomputable def buildSplitFromMilneAV {AK : Type} [AddCommGroup AK]
    (S : MilneAVSplitSourceInputs AK) : Thm41SplitInputs S := by
  let F_max : List S.ConstHomToA := Classical.choose (exists_max_const_sum S)
  have hmax : ∀ F : List S.ConstHomToA,
      S.dimSub (sumConstImgs S F) ≤ S.dimSub (sumConstImgs S F_max) :=
    Classical.choose_spec (exists_max_const_sum S)
  have hgal : ∀ σ : S.GalK, S.galActSub σ (sumConstImgs S F_max) = sumConstImgs S F_max :=
    max_const_sum_galois_stable S F_max hmax
  have hC := S.poincare_complement_A F_max hgal
  let C : S.AbSubA := Classical.choose hC
  let h1 := Classical.choose_spec hC
  let CK : Type := Classical.choose h1
  let h2 := Classical.choose_spec h1
  let hGrpC : AddCommGroup CK := Classical.choose h2
  let h3 := Classical.choose_spec h2
  let hFGC : Module.Finite ℤ CK := Classical.choose h3
  let h4 := Classical.choose_spec h3
  let phiC : CK →+ AK := Classical.choose h4
  have hspec := Classical.choose_spec h4
  have hfinInt : S.FiniteInter (sumConstImgs S F_max) C := hspec.1
  have hC_traceless : ∀ f : S.ConstHomToA, S.LeSub (S.imConst f) C → S.dimSub (S.imConst f) = 0 := by
    intro f hfC
    by_contra hne
    have hpos : 0 < S.dimSub (S.imConst f) := Nat.pos_of_ne_zero hne
    have hnotle : ¬ S.LeSub (S.imConst f) (sumConstImgs S F_max) :=
      S.not_le_of_finiteInter hfinInt hfC hpos
    have hgt := S.dim_sum_gt_of_not_le (sumConstImgs S F_max) (S.imConst f) hnotle
    have hle : S.dimSub (S.sumSub (sumConstImgs S F_max) (S.imConst f)) ≤
        S.dimSub (sumConstImgs S F_max) := by
      have hcons := hmax (f :: F_max)
      simpa [sumConstImgs, S.sumSub_comm] using hcons
    exact not_lt_of_ge hle hgt
  letI := S.addCommGroupBKOf F_max hgal
  letI := hGrpC
  letI := hFGC
  have hsurj : S.IsSurjToA (S.BKOf F_max hgal × CK) (AddMonoidHom.coprod (S.phiBOf F_max hgal) phiC) :=
    hspec.2
  have hA' := S.poincare_complement_ker (S.BKOf F_max hgal × CK)
    (AddMonoidHom.coprod (S.phiBOf F_max hgal) phiC) hsurj
  let A'K : Type := Classical.choose hA'
  let hA'1 := Classical.choose_spec hA'
  let hGrpA' : AddCommGroup A'K := Classical.choose hA'1
  let hA'2 := Classical.choose_spec hA'1
  let inclA' : A'K →+ S.BKOf F_max hgal × CK := Classical.choose hA'2
  have hisog : @S.IsIsogenyToA A'K hGrpA'
      ((AddMonoidHom.coprod (S.phiBOf F_max hgal) phiC).comp inclA') := Classical.choose_spec hA'2
  letI := hGrpA'
  have hinv := S.milne_av_isogeny_inversion A'K
    ((AddMonoidHom.coprod (S.phiBOf F_max hgal) phiC).comp inclA') hisog
  let mSplit : ℕ+ := Classical.choose hinv
  let hinv1 := Classical.choose_spec hinv
  let rho' : AK →+ A'K := Classical.choose hinv1
  have hinv_spec : ∀ a : AK,
      (AddMonoidHom.coprod (S.phiBOf F_max hgal) phiC) (inclA' (rho' a)) = (mSplit : ℕ) • a :=
    Classical.choose_spec hinv1
  exact {
    BK := S.BKOf F_max hgal
    addCommGroupBK := S.addCommGroupBKOf F_max hgal
    CK := CK
    addCommGroupCK := hGrpC
    fgCK := hFGC
    CSub := C
    C_traceless := hC_traceless
    phiB := S.phiBOf F_max hgal
    phiC := phiC
    mSplit := mSplit
    isogInv := inclA'.comp rho'
    isogInv_spec := fun a => by
      have h := hinv_spec a
      simpa [AddMonoidHom.coprod_apply] using h
  }

/-- **End-to-End Source-Level Bundle for Theorem 4.1:**
Wires ALL FOUR source-level companion bundles (`MilneAVSplitSourceInputs` with proved
tracelessness `C_traceless` passed directly to `prodCoverSources`, `Lemma43SourceInputs`,
`Lemma42SourceInputs`, and `Prop31SourceInputs` containing `Lemma21SourceInputs`) directly
on the SAME `(AK, onX, x, curveK, seq, hitsX)` instance, feeding `buildClosureContext`
straight into `theorem_4_1_closure`! -/
structure SourceClosureInputs
    (AK : Type) [AddCommGroup AK] [Module.Finite ℤ AK] (onX : Set AK) (x : ProfiniteElem AK)
    (curveK : WeilPlaceData) (seq : ℕ → ℕ)
    (hitsX : ∀ {n : ℕ}, curveK.GeomPt n → Prop)
    [∀ n, DecidablePred (@hitsX n)] where
  seq_div : DivisibleSeq seq
  misses_little_o_K : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in Filter.atTop,
    ((Finset.univ.filter (fun P : curveK.GeomPt (seq j) => ¬ hitsX P)).card : ℝ) <
      ε * (curveK.q : ℝ) ^ (seq j)
  milneSplit : MilneAVSplitSourceInputs AK
  prodCoverSources : (aShift : AK) →
    (u : ProfiniteElem (buildSplitFromMilneAV milneSplit).BK) →
    (v : ProfiniteElem (buildSplitFromMilneAV milneSplit).CK) →
    x = toProfinite aShift + mapProfinite (buildSplitFromMilneAV milneSplit).phiB u +
      mapProfinite (buildSplitFromMilneAV milneSplit).phiC v →
    (∀ f : milneSplit.ConstHomToA,
      milneSplit.LeSub (milneSplit.imConst f) (buildSplitFromMilneAV milneSplit).CSub →
      milneSplit.dimSub (milneSplit.imConst f) = 0) →
    Lemma43SourceInputs
  ExtensionData : ∀ (aShift : AK)
    (u : ProfiniteElem (buildSplitFromMilneAV milneSplit).BK)
    (v : ProfiniteElem (buildSplitFromMilneAV milneSplit).CK)
    (hsplit : x = toProfinite aShift + mapProfinite (buildSplitFromMilneAV milneSplit).phiB u +
      mapProfinite (buildSplitFromMilneAV milneSplit).phiC v)
    (_L : (prodCoverSources aShift u v hsplit (buildSplitFromMilneAV milneSplit).C_traceless).Ext), Type
  mkExtData : ∀ (aShift : AK)
    (u : ProfiniteElem (buildSplitFromMilneAV milneSplit).BK)
    (v : ProfiniteElem (buildSplitFromMilneAV milneSplit).CK)
    (hsplit : x = toProfinite aShift + mapProfinite (buildSplitFromMilneAV milneSplit).phiB u +
      mapProfinite (buildSplitFromMilneAV milneSplit).phiC v)
    (L : (prodCoverSources aShift u v hsplit (buildSplitFromMilneAV milneSplit).C_traceless).Ext),
    ExtensionData aShift u v hsplit L
  curveL : ∀ {aShift u v hsplit L}, ExtensionData aShift u v hsplit L → WeilPlaceData
  constDegL : ∀ {aShift u v hsplit L}, ExtensionData aShift u v hsplit L → ℕ
  constDegL_pos : ∀ {aShift u v hsplit L} (ed : ExtensionData aShift u v hsplit L),
    1 ≤ constDegL ed
  curveL_q_eq : ∀ {aShift u v hsplit L} (ed : ExtensionData aShift u v hsplit L),
    (curveL ed).q = curveK.q ^ (constDegL ed)
  degCoverL : ∀ {aShift u v hsplit L}, ExtensionData aShift u v hsplit L → ℕ
  degCoverL_pos : ∀ {aShift u v hsplit L} (ed : ExtensionData aShift u v hsplit L),
    1 ≤ degCoverL ed
  coverMap : ∀ {aShift u v hsplit L} (ed : ExtensionData aShift u v hsplit L) (n : ℕ),
    (curveL ed).GeomPt n → curveK.GeomPt (constDegL ed * n)
  coverMap_fiber_le : ∀ {aShift u v hsplit L} (ed : ExtensionData aShift u v hsplit L)
    (n : ℕ) (P : curveK.GeomPt (constDegL ed * n)),
    open Classical in
    (Finset.univ.filter (fun Q : (curveL ed).GeomPt n => coverMap ed n Q = P)).card ≤ degCoverL ed
  geomToLocal : ∀ {aShift u v hsplit L} (ed : ExtensionData aShift u v hsplit L) {n : ℕ},
    (curveL ed).GeomPt n → (prodCoverSources aShift u v hsplit (buildSplitFromMilneAV milneSplit).C_traceless).LocalVal
  hitsX_pulls_back_to_W : ∀ {aShift u v hsplit L} (ed : ExtensionData aShift u v hsplit L)
    {n : ℕ} (Q : (curveL ed).GeomPt n),
    hitsX (coverMap ed n Q) →
      (prodCoverSources aShift u v hsplit (buildSplitFromMilneAV milneSplit).C_traceless).memLocal (geomToLocal ed Q)
        (prodCoverSources aShift u v hsplit (buildSplitFromMilneAV milneSplit).C_traceless).W
  QuotC : ∀ {aShift u v hsplit L} (_ed : ExtensionData aShift u v hsplit L),
    (prodCoverSources aShift u v hsplit (buildSplitFromMilneAV milneSplit).C_traceless).AbSubC L → Type
  [addCommGroupQuotC : ∀ {aShift u v hsplit L} (ed : ExtensionData aShift u v hsplit L) (H),
    AddCommGroup (QuotC ed H)]
  [fgQuotC : ∀ {aShift u v hsplit L} (ed : ExtensionData aShift u v hsplit L) (H),
    Module.Finite ℤ (QuotC ed H)]
  piC : ∀ {aShift u v hsplit L} (ed : ExtensionData aShift u v hsplit L) (H),
    (buildSplitFromMilneAV milneSplit).CK →+ QuotC ed H
  targetC : ∀ {aShift u v hsplit L} (ed : ExtensionData aShift u v hsplit L)
    (_c : (prodCoverSources aShift u v hsplit (buildSplitFromMilneAV milneSplit).C_traceless).CPts L) (H), QuotC ed H
  onY : ∀ {aShift u v hsplit L} (_ed : ExtensionData aShift u v hsplit L),
    (prodCoverSources aShift u v hsplit (buildSplitFromMilneAV milneSplit).C_traceless).ClosedB L → Set (buildSplitFromMilneAV milneSplit).BK
  pair_in_X : ∀ {aShift u v hsplit L} (ed : ExtensionData aShift u v hsplit L)
    (Y : (prodCoverSources aShift u v hsplit (buildSplitFromMilneAV milneSplit).C_traceless).ClosedB L)
    (c : (prodCoverSources aShift u v hsplit (buildSplitFromMilneAV milneSplit).C_traceless).CPts L)
    (H : (prodCoverSources aShift u v hsplit (buildSplitFromMilneAV milneSplit).C_traceless).AbSubC L),
    (prodCoverSources aShift u v hsplit (buildSplitFromMilneAV milneSplit).C_traceless).productSubW Y c H →
    ∀ (b : (buildSplitFromMilneAV milneSplit).BK) (cK : (buildSplitFromMilneAV milneSplit).CK),
      b ∈ onY ed Y → piC ed H cK = targetC ed c H →
      aShift + (buildSplitFromMilneAV milneSplit).phiB b +
        (buildSplitFromMilneAV milneSplit).phiC cK ∈ onX
  localCZero : ∀ {aShift u v hsplit L} (ed : ExtensionData aShift u v hsplit L)
    (_c : (prodCoverSources aShift u v hsplit (buildSplitFromMilneAV milneSplit).C_traceless).CPts L)
    (_H : (prodCoverSources aShift u v hsplit (buildSplitFromMilneAV milneSplit).C_traceless).AbSubC L), (curveL ed).Place → Prop
  [decLocalCZero : ∀ {aShift u v hsplit L} (ed : ExtensionData aShift u v hsplit L) c H w,
    Decidable (localCZero ed c H w)]
  localBHit : ∀ {aShift u v hsplit L} (ed : ExtensionData aShift u v hsplit L)
    (_Y : (prodCoverSources aShift u v hsplit (buildSplitFromMilneAV milneSplit).C_traceless).ClosedB L), ∀ {n : ℕ}, (curveL ed).GeomPt n → Prop
  [decLocalBHit : ∀ {aShift u v hsplit L} (ed : ExtensionData aShift u v hsplit L) Y n,
    DecidablePred (@localBHit aShift u v hsplit L ed Y n)]
  memProduct_splits : ∀ {aShift u v hsplit L} (ed : ExtensionData aShift u v hsplit L)
    (Y c H) {n : ℕ} (Q : (curveL ed).GeomPt n),
    (prodCoverSources aShift u v hsplit (buildSplitFromMilneAV milneSplit).C_traceless).memProduct (geomToLocal ed Q) Y c H →
      localBHit ed Y Q ∧ localCZero ed c H ((curveL ed).placeOf Q)
  badAvoidanceSources : ∀ {aShift u v hsplit L} (ed : ExtensionData aShift u v hsplit L)
    (r : ℕ)
    (_badY : Fin r → (prodCoverSources aShift u v hsplit (buildSplitFromMilneAV milneSplit).C_traceless).ClosedB L)
    (badC : Fin r → (prodCoverSources aShift u v hsplit (buildSplitFromMilneAV milneSplit).C_traceless).CPts L)
    (badH : Fin r → (prodCoverSources aShift u v hsplit (buildSplitFromMilneAV milneSplit).C_traceless).AbSubC L),
    (∀ i, mapProfinite (piC ed (badH i)) v ≠ toProfinite (targetC ed (badC i) (badH i))) →
    ∃ (acS : Lemma42SourceInputs (curveL ed) r)
      (proj : ∀ i : Fin r, acS.VL →+ QuotC ed (badH i)),
      (∀ i, mapProfinite (proj i) (acS.ys i) =
        mapProfinite (piC ed (badH i)) v - toProfinite (targetC ed (badC i) (badH i))) ∧
      (∀ i w, acS.locallyNonzero i w → ¬ localCZero ed (badC i) (badH i) w)
  constantDescentSources : ∀ {aShift u v hsplit L} (ed : ExtensionData aShift u v hsplit L)
    (Y : (prodCoverSources aShift u v hsplit (buildSplitFromMilneAV milneSplit).C_traceless).ClosedB L)
    (seqL : ℕ → ℕ) (η : ℝ),
    0 < η → DivisibleSeq seqL →
    (∀ k, η * ((curveL ed).q : ℝ) ^ (seqL k) ≤
      ((Finset.univ.filter (fun Q : (curveL ed).GeomPt (seqL k) => localBHit ed Y Q)).card : ℝ)) →
    Prop31SourceInputs (buildSplitFromMilneAV milneSplit).BK u (curveL ed) seqL (onY ed Y)
      (fun _n Q => localBHit ed Y Q)

attribute [instance] SourceClosureInputs.addCommGroupQuotC SourceClosureInputs.fgQuotC
  SourceClosureInputs.decLocalCZero SourceClosureInputs.decLocalBHit

/-- **End-to-End Source-Level Context for Theorem 1.1 & Corollary 1.2:**
Supplies `SourceClosureInputs` on the translated instance `(t₀, x, seq)`, wiring all four
source-level companions directly through `buildClosureContext` into `theorem_1_1_main` and
`corollary_1_2_density`! -/
structure SourceMainTheoremContext where
  curve : WeilPlaceData
  Tv : curve.Place → Type
  [topTv : ∀ v, TopologicalSpace (Tv v)]
  [t2Tv : ∀ v, T2Space (Tv v)]
  TK : Set (∀ v, Tv v)
  Xv : ∀ v, Set (Tv v)
  [decXv : ∀ v (y : Tv v), Decidable (y ∈ Xv v)]
  isClosed_Xv : ∀ v, IsClosed (Xv v)
  T_BM : Set (∀ v, Tv v)
  BrClassX : Type
  InvGroup : Type
  [zeroInvGroup : Zero InvGroup]
  bmSumX : BrClassX → (∀ v, Tv v) → InvGroup
  X_BM : Set (∀ v, Tv v)
  X_BM_eq : X_BM = {x : ∀ v, Tv v | (∀ v, x v ∈ Xv v) ∧ ∀ α : BrClassX, bmSumX α x = 0}
  bm_reciprocity : ∀ x ∈ TK ∩ {y : ∀ v, Tv v | ∀ v, y v ∈ Xv v}, ∀ α : BrClassX, bmSumX α x = 0
  bm_ortho_closed : ∀ α : BrClassX,
    IsClosed {x : {y : ∀ v, Tv v // ∀ v, y v ∈ Xv v} | bmSumX α x.1 = 0}
  bm_restriction : X_BM ⊆ {y : ∀ v, Tv v | ∀ v, y v ∈ Xv v} ∩ T_BM
  ShaDivVanishes : Prop
  openai_divisors_thm_1_2 : ShaDivVanishes
  TK_sub_TBM : TK ⊆ T_BM
  creutz_thm_6_4 : ShaDivVanishes → T_BM.Nonempty → TK.Nonempty ∧ T_BM = closure TK
  isCompact_closure_TK : IsCompact (closure TK)
  AK : ∀ (t₀ : ∀ v, Tv v), t₀ ∈ TK → Type
  [addCommGroupAK : ∀ t₀ ht₀, AddCommGroup (AK t₀ ht₀)]
  [fgAK : ∀ t₀ ht₀, Module.Finite ℤ (AK t₀ ht₀)]
  onX_A : ∀ t₀ ht₀, Set (AK t₀ ht₀)
  toHat : ∀ t₀ ht₀ (x : ∀ v, Tv v), x ∈ closure TK → ProfiniteElem (AK t₀ ht₀)
  pv_prop_4_1_closure_iff : ∀ t₀ ht₀ (x : ∀ v, Tv v) (hx : x ∈ closure TK),
    InProfiniteClosure (onX_A t₀ ht₀) (toHat t₀ ht₀ x hx) ↔
      x ∈ closure (TK ∩ {y : ∀ v, Tv v | ∀ v, y v ∈ Xv v})
  mkClosureSources : ∀ t₀ ht₀ (x : ∀ v, Tv v) (hx : x ∈ closure TK)
    (seq : ℕ → ℕ), DivisibleSeq seq →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ j in Filter.atTop,
      ((Finset.univ.filter (fun P : curve.GeomPt (seq j) =>
        x (curve.placeOf P) ∉ Xv (curve.placeOf P))).card : ℝ) <
          ε * (curve.q : ℝ) ^ (seq j)) →
    SourceClosureInputs (AK t₀ ht₀) (onX_A t₀ ht₀) (toHat t₀ ht₀ x hx) curve seq
      (fun {_n} P => x (curve.placeOf P) ∈ Xv (curve.placeOf P))

attribute [instance] SourceMainTheoremContext.topTv SourceMainTheoremContext.t2Tv
  SourceMainTheoremContext.decXv SourceMainTheoremContext.zeroInvGroup
  SourceMainTheoremContext.addCommGroupAK SourceMainTheoremContext.fgAK

/-- **End-to-End Source-Level Context for the Constant-Ambient Positive-Proportion Corollary:**
Supplies `Prop31SourceInputs` (containing `Lemma21SourceInputs`) on the translated instance,
wiring Groups 1 & 2 directly into `corollary_1_2_constant_ambient`! -/
structure SourceConstantAmbientContext extends SourceMainTheoremContext where
  mkConstantDescentSources : ∀ t₀ ht₀ (x : ∀ v, Tv v) (hx : x ∈ closure TK)
    (seq : ℕ → ℕ) (η : ℝ), DivisibleSeq seq → 0 < η →
    (∀ j : ℕ, η * (curve.q : ℝ) ^ (seq j) ≤
      ((Finset.univ.filter (fun P : curve.GeomPt (seq j) =>
        x (curve.placeOf P) ∈ Xv (curve.placeOf P))).card : ℝ)) →
    Prop31SourceInputs (AK t₀ ht₀) (toHat t₀ ht₀ x hx) curve seq (onX_A t₀ ht₀)
      (fun _n P => x (curve.placeOf P) ∈ Xv (curve.placeOf P))

end PoonenVoloch
