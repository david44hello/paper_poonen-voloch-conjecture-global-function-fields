-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.Order.Filter.AtTopBot.Basic
public import PoonenVoloch.Defs.ConstantDescent
public import PoonenVoloch.Defs.Density
public import PoonenVoloch.Defs.Profinite

/-!
# Section 4: The Varying Factor, Simultaneous Local Tests, and Closure

Definitions for Lemma 4.2, Lemma 4.3, and Theorem 4.1 of *The Poonen--Voloch (2010)
Conjecture Proven over Global Function Fields*:

- `AvoidanceContext`: Lemma 4.2 separating the ambient finite Galois quotient `GalQuot`
  (where place Frobenius `frobAt w` lives) from its normal geometric torsion-kernel
  subgroup `NQuot ◁ GalQuot` (where finite-level Kummer cocycles `cocycleMod` are
  homomorphisms), stating `geometric_chebotarev` strictly on geometric elements
  `g ∈ NQuot`, and separating local coboundary exclusion at unramified places.
- `ProductCoverContext`: Lemma 4.3 with explicit finite Galois extensions `Ext` /
  `joinExt`, actual subscheme inclusion `SubScheme`, geometrically integral components
  `IsGeomIntegral`, and separated `HasDenseTorsionTranslate` branches (Pink--Rössler
  Theorem 3.6(b) + tracelessness vs Rössler Proposition 3.1 + Creutz Corollary 5.4).
- `ClosureContext`: Theorem 4.1 parameterized on the original `(AK, onX, x, curveK, seq,
  hitsX)` with `[Module.Finite ℤ AK]` (Mordell--Weil), `φ ∘ ρ = [mSplit]`, bounded-fiber
  base-change cover `coverMap`, product-target `badAvoidance` tied to the exact quotient
  differences, type-exact `constantDescentOfPosProp`, and zero Tate--Shafarevich finiteness.
-/

@[expose] public section

namespace PoonenVoloch

/-- Context for Lemma 4.2 (simultaneous avoidance in specified degrees for `r` nonzero
completed elements `ys : Fin r → ProfiniteElem VL` over `curve`), explicitly separating
the ambient finite Galois quotient `GalQuot` from its normal geometric torsion-kernel
subgroup `NQuot ◁ GalQuot`. -/
structure AvoidanceContext (curve : WeilPlaceData) (r : ℕ) where
  /-- Rational points `V(L)` and the `r` nonzero completed elements `ys_i ∈ \widehat{V(L)}`. -/
  VL : Type
  [addCommGroupVL : AddCommGroup VL]
  ys : Fin r → ProfiniteElem VL
  ys_ne_zero : ∀ i : Fin r, ys i ≠ 0
  /-- Local nonvanishing predicate for `ys i` at each place `w` of `L`. -/
  locallyNonzero : Fin r → curve.Place → Prop
  [decLocallyNonzero : ∀ i w, Decidable (locallyNonzero i w)]
  /-- Indices whose local value vanishes at some place (discarding everywhere-nonzero ones). -/
  hasZeroPlace : Fin r → Prop
  [decHasZeroPlace : DecidablePred hasZeroPlace]
  nonzero_everywhere_of_not_hasZero : ∀ i, ¬ hasZeroPlace i → ∀ w, locallyNonzero i w
  /-- Ambient finite Galois quotient `GalQuot` of `G_L` (where place Frobenius elements
  `frobAt w : GalQuot` live) and its normal geometric torsion-kernel subgroup
  `NQuot ◁ GalQuot` (the image of `N = G_L^{geom} ∩ ⋂_ℓ N_ℓ`). -/
  GalQuot : Type
  [groupGalQuot : Group GalQuot]
  [fintypeGalQuot : Fintype GalQuot]
  [decEqGalQuot : DecidableEq GalQuot]
  NQuot : Subgroup GalQuot
  [normalNQuot : NQuot.Normal]
  [decMemNQuot : DecidablePred (· ∈ NQuot)]
  /-- Finite torsion quotient module `T_{ℓ_i} / ℓ_i^{a_i} T_{ℓ_i}` for each active index `i`,
  with finite-level Kummer homomorphism `cocycleMod i hi : NQuot →* Multiplicative (FiniteTorsion i hi)`
  having kernel of index `> r` in `NQuot` (from infinite image on `N` by Creutz Lemma 3.9,
  Poonen--Voloch Lemma 3.1, our unconditional geometric kernel persistence, and pro-`ℓ'`
  avoidance into torsion-free `T_ℓ`). -/
  FiniteTorsion : ∀ i : Fin r, hasZeroPlace i → Type
  [addCommGroupTors : ∀ i hi, AddCommGroup (FiniteTorsion i hi)]
  [decEqTors : ∀ i hi, DecidableEq (FiniteTorsion i hi)]
  cocycleMod : ∀ i : Fin r, ∀ hi : hasZeroPlace i, NQuot →* Multiplicative (FiniteTorsion i hi)
  ker_index_gt : ∀ (i : Fin r) (hi : hasZeroPlace i), r < (cocycleMod i hi).ker.index
  /-- Conjugacy equivariance of `cocycleMod` kernels under `GalQuot`: since `NQuot ◁ GalQuot`
  and `c_{y_i}` is `G_L`-equivariant, conjugating `g ∈ NQuot` by any `h ∈ GalQuot`
  preserves non-membership in `(cocycleMod i hi).ker`. -/
  conj_preserves_not_ker : ∀ (i : Fin r) (hi : hasZeroPlace i) (g : NQuot) (h : GalQuot),
    g ∉ (cocycleMod i hi).ker →
    (⟨h * g.1 * h⁻¹, Subgroup.Normal.conj_mem normalNQuot g.1 g.2 h⟩ : NQuot) ∉ (cocycleMod i hi).ker
  /-- Unramified places of the finite Galois cover and their Frobenius element `frobAt w : GalQuot`. -/
  isUnramified : curve.Place → Prop
  [decIsUnramified : DecidablePred isUnramified]
  frobAt : curve.Place → GalQuot
  /-- Local coboundary exclusion (Section 4.1): at an unramified place `w` whose Frobenius
  lies in `NQuot` (hence acts trivially on the finite torsion level), if `ys i` is locally
  zero at `w` then its compatible local division sequence gives a coboundary on `⟨Frob_w⟩`,
  forcing `⟨frobAt w, hf⟩ ∈ (cocycleMod i hi).ker`. -/
  local_zero_gives_ker : ∀ (i : Fin r) (hi : hasZeroPlace i) (w : curve.Place)
    (hf : frobAt w ∈ NQuot),
    isUnramified w → ¬ locallyNonzero i w → (⟨frobAt w, hf⟩ : NQuot) ∈ (cocycleMod i hi).ker
  /-- Geometric Chebotarev / Weil bound on the twisted smooth projective covering curve,
  stated STRICTLY for **geometric** elements `g : NQuot` (since nongeometric elements
  cannot occur at degrees divisible by the constant-field degree): for any `g : NQuot`,
  there exist `d ≥ 1`, `η > 0`, and `N₀` such that at least `η Q^n / n` unramified places
  of degree `n` have `frobAt w` conjugate to `g.1` in `GalQuot` for all multiples `n ≥ N₀` of `d`. -/
  geometric_chebotarev : ∀ g : NQuot,
    ∃ (d : ℕ) (η : ℝ) (N₀ : ℕ), 1 ≤ d ∧ 0 < η ∧
      ∀ n ≥ N₀, d ∣ n →
        η * (curve.q : ℝ) ^ n / (n : ℝ) ≤
          open Classical in
          (((curve.placesOfDeg n).filter (fun w =>
            isUnramified w ∧ ∃ h : GalQuot, h * g.1 * h⁻¹ = frobAt w)).card : ℝ)

attribute [instance] AvoidanceContext.addCommGroupVL AvoidanceContext.decLocallyNonzero
  AvoidanceContext.decHasZeroPlace AvoidanceContext.groupGalQuot AvoidanceContext.fintypeGalQuot
  AvoidanceContext.decEqGalQuot AvoidanceContext.normalNQuot AvoidanceContext.decMemNQuot
  AvoidanceContext.addCommGroupTors AvoidanceContext.decEqTors AvoidanceContext.decIsUnramified

/-- Context for Lemma 4.3 (finite union of typed products `Y_i × (c_i + H_i) ⊂ W_L` over a
common finite Galois splitting extension `L / K` covering every local value of `(u, v)` in `W`),
with actual subscheme inclusion `SubScheme` and separated `HasDenseTorsionTranslate` branches. -/
structure ProductCoverContext where
  /-- Finite Galois extensions `L / K` splitting `B`, with common finite Galois compositum `joinExt`. -/
  Ext : Type
  baseExt : Ext
  LeExt : Ext → Ext → Prop
  leExt_refl : ∀ L, LeExt L L
  leExt_trans : ∀ {L₁ L₂ L₃}, LeExt L₁ L₂ → LeExt L₂ L₃ → LeExt L₁ L₃
  joinExt : Ext → Ext → Ext
  le_joinExt_left : ∀ L₁ L₂, LeExt L₁ (joinExt L₁ L₂)
  le_joinExt_right : ∀ L₁ L₂, LeExt L₂ (joinExt L₁ L₂)
  /-- Closed subschemes of `B × C` (over finite separable extensions of `K`) with dimension,
  actual subscheme inclusion `SubScheme`, and geometric integrality `IsGeomIntegral`. -/
  ClosedSub : Type
  dim : ClosedSub → ℕ
  SubScheme : ClosedSub → ClosedSub → Prop
  subScheme_refl : ∀ U, SubScheme U U
  subScheme_trans : ∀ {U V Z}, SubScheme U V → SubScheme V Z → SubScheme U Z
  IsGeomIntegral : ClosedSub → Prop
  /-- Predicate saying some geometric translate of a geometrically integral `V` has dense torsion. -/
  HasDenseTorsionTranslate : ClosedSub → Prop
  /-- Local values of `(u, v)` and membership in closed subschemes (monotone under `SubScheme`). -/
  LocalVal : Type
  memLocal : LocalVal → ClosedSub → Prop
  memLocal_of_subScheme : ∀ {U V : ClosedSub} {x : LocalVal},
    SubScheme U V → memLocal x U → memLocal x V
  /-- Target closed subscheme `W ⊂ B × C`. -/
  W : ClosedSub
  /-- Typed product components over a finite Galois extension `L : Ext`:
  closed subvariety `Y ⊂ B_L`, rational point `c ∈ C(L)`, abelian subvariety `H ⊂ C_L`. -/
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
  /-- Finite decomposition of any closed subscheme `U ⊂ W` into geometrically integral
  components of dimension `≤ dim U` with actual `SubScheme V U` (Creutz Lemma 4.2). -/
  decompComponents : ∀ U : ClosedSub, SubScheme U W →
    ∃ (comps : Finset ClosedSub),
      (∀ V ∈ comps, IsGeomIntegral V ∧ dim V ≤ dim U ∧ SubScheme V U) ∧
      (∀ x : LocalVal, memLocal x U → ∃ V ∈ comps, memLocal x V)
  /-- Branch 1 (dense torsion translate): Pink--Rössler Theorem 3.6(b) + tracelessness of `C`
  (no nonzero homomorphism from a constant semiabelian variety to `C / H_C`) + separable
  descent (Milne AV Proposition 12.1) identify `V = Y × (c + H) ⊂ W` over a finite Galois
  extension `L`. -/
  pink_rossler_traceless : ∀ V : ClosedSub,
    IsGeomIntegral V → SubScheme V W → HasDenseTorsionTranslate V →
    ∃ (L : Ext) (Y : ClosedB L) (c : CPts L) (H : AbSubC L),
      productSubW Y c H ∧ ∀ x : LocalVal, memLocal x V → memProduct x Y c H
  /-- Branch 2 (no dense torsion translate): Rössler Proposition 3.1 (uniform proper
  exceptional locus `Exc_a(P, V - R)` for `R ∈ P(L)` representing `(u, v) mod p^a`) +
  Creutz Corollary 5.4 (local containment of `(u, v) - R` in `Exc_a`) produce a proper
  closed subscheme `V' ⊂ V` (`SubScheme V' V`, `dim V' < dim V`) containing all local
  values of `(u, v)` in `V`. -/
  rossler_creutz_exc : ∀ V : ClosedSub,
    IsGeomIntegral V → SubScheme V W → ¬ HasDenseTorsionTranslate V →
    ∃ V' : ClosedSub, SubScheme V' V ∧ dim V' < dim V ∧
      ∀ x : LocalVal, memLocal x V → memLocal x V'

/-- A typed product piece `(Y, c, H)` over a fixed finite Galois extension `L`. -/
structure TypedProductPiece (ctx : ProductCoverContext) (L : ctx.Ext) where
  Y : ctx.ClosedB L
  c : ctx.CPts L
  H : ctx.AbSubC L

/-- Context for Theorem 4.1 (full adelic closure for a general mixed abelian variety
`A / K`, using NO finiteness of Tate--Shafarevich groups).
Parameterized directly on the original `(AK, onX, x, curveK, seq, hitsX)` with
`[Module.Finite ℤ AK]` (Mordell--Weil). -/
structure ClosureContext
    (AK : Type) [AddCommGroup AK] [Module.Finite ℤ AK] (onX : Set AK) (x : ProfiniteElem AK)
    (curveK : WeilPlaceData) (seq : ℕ → ℕ)
    (hitsX : ∀ {n : ℕ}, curveK.GeomPt n → Prop)
    [∀ n, DecidablePred (@hitsX n)] where
  seq_div : DivisibleSeq seq
  /-- Hypothesis of Theorem 4.1 on the original curve `curveK`: missed geometric points
  are `o(q^{seq j})` along `seq`. -/
  misses_little_o_K : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in Filter.atTop,
    ((Finset.univ.filter (fun P : curveK.GeomPt (seq j) => ¬ hitsX P)).card : ℝ) <
      ε * (curveK.q : ℝ) ^ (seq j)
  /-- Splitting homomorphisms `φ = (phiB, phiC) : B × C → A` and `ρ = (rhoB, rhoC) : A → B × C`
  with `φ ∘ ρ = [mSplit]` (`mSplit : ℕ+`, Weil restriction of maximal constant-homomorphism
  sum + complementary traceless `C` via Milne AV §8 and Proposition 12.1), with `C(K)`
  finitely generated by Mordell--Weil. -/
  BK : Type
  [addCommGroupBK : AddCommGroup BK]
  CK : Type
  [addCommGroupCK : AddCommGroup CK]
  [fgCK : Module.Finite ℤ CK]
  phiB : BK →+ AK
  phiC : CK →+ AK
  rhoB : AK →+ BK
  rhoC : AK →+ CK
  mSplit : ℕ+
  phi_comp_rho : ∀ a : AK, phiB (rhoB a) + phiC (rhoC a) = (mSplit : ℕ) • a
  /-- Translated pullback `W = φ⁻¹(X - aShift)` and its `ProductCoverContext` for any
  splitting `x = toProfinite aShift + mapProfinite phiB u + mapProfinite phiC v`
  (constructed in Lean via `profinite_div_split_fg` and `phi_comp_rho`). -/
  prodCoverOf : (aShift : AK) → (u : ProfiniteElem BK) → (v : ProfiniteElem CK) →
    x = toProfinite aShift + mapProfinite phiB u + mapProfinite phiC v →
    ProductCoverContext
  /-- Base-change curve `curveL` over any finite Galois extension `L` from Lemma 4.3, with
  constant-field degree `constDegL ≥ 1` and bounded geometric fiber degree `degCoverL ≥ 1`. -/
  ExtensionData : ∀ (aShift : AK) (u : ProfiniteElem BK) (v : ProfiniteElem CK)
    (hsplit : x = toProfinite aShift + mapProfinite phiB u + mapProfinite phiC v)
    (_L : (prodCoverOf aShift u v hsplit).Ext), Type
  mkExtData : ∀ (aShift : AK) (u : ProfiniteElem BK) (v : ProfiniteElem CK)
    (hsplit : x = toProfinite aShift + mapProfinite phiB u + mapProfinite phiC v)
    (L : (prodCoverOf aShift u v hsplit).Ext),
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
    (curveL ed).GeomPt n → (prodCoverOf aShift u v hsplit).LocalVal
  hitsX_pulls_back_to_W : ∀ {aShift u v hsplit L} (ed : ExtensionData aShift u v hsplit L)
    {n : ℕ} (Q : (curveL ed).GeomPt n),
    hitsX (coverMap ed n Q) →
      (prodCoverOf aShift u v hsplit).memLocal (geomToLocal ed Q)
        (prodCoverOf aShift u v hsplit).W
  QuotC : ∀ {aShift u v hsplit L} (_ed : ExtensionData aShift u v hsplit L),
    (prodCoverOf aShift u v hsplit).AbSubC L → Type
  [addCommGroupQuotC : ∀ {aShift u v hsplit L} (ed : ExtensionData aShift u v hsplit L) (H),
    AddCommGroup (QuotC ed H)]
  [fgQuotC : ∀ {aShift u v hsplit L} (ed : ExtensionData aShift u v hsplit L) (H),
    Module.Finite ℤ (QuotC ed H)]
  piC : ∀ {aShift u v hsplit L} (ed : ExtensionData aShift u v hsplit L) (H),
    CK →+ QuotC ed H
  targetC : ∀ {aShift u v hsplit L} (ed : ExtensionData aShift u v hsplit L)
    (_c : (prodCoverOf aShift u v hsplit).CPts L) (H), QuotC ed H
  onY : ∀ {aShift u v hsplit L} (_ed : ExtensionData aShift u v hsplit L),
    (prodCoverOf aShift u v hsplit).ClosedB L → Set BK
  pair_in_X : ∀ {aShift u v hsplit L} (ed : ExtensionData aShift u v hsplit L)
    (Y : (prodCoverOf aShift u v hsplit).ClosedB L)
    (c : (prodCoverOf aShift u v hsplit).CPts L)
    (H : (prodCoverOf aShift u v hsplit).AbSubC L),
    (prodCoverOf aShift u v hsplit).productSubW Y c H →
    ∀ (b : BK) (cK : CK), b ∈ onY ed Y → piC ed H cK = targetC ed c H →
      aShift + phiB b + phiC cK ∈ onX
  localCZero : ∀ {aShift u v hsplit L} (ed : ExtensionData aShift u v hsplit L)
    (_c : (prodCoverOf aShift u v hsplit).CPts L)
    (_H : (prodCoverOf aShift u v hsplit).AbSubC L), (curveL ed).Place → Prop
  [decLocalCZero : ∀ {aShift u v hsplit L} (ed : ExtensionData aShift u v hsplit L) c H w,
    Decidable (localCZero ed c H w)]
  localBHit : ∀ {aShift u v hsplit L} (ed : ExtensionData aShift u v hsplit L)
    (_Y : (prodCoverOf aShift u v hsplit).ClosedB L), ∀ {n : ℕ}, (curveL ed).GeomPt n → Prop
  [decLocalBHit : ∀ {aShift u v hsplit L} (ed : ExtensionData aShift u v hsplit L) Y n,
    DecidablePred (@localBHit aShift u v hsplit L ed Y n)]
  memProduct_splits : ∀ {aShift u v hsplit L} (ed : ExtensionData aShift u v hsplit L)
    (Y c H) {n : ℕ} (Q : (curveL ed).GeomPt n),
    (prodCoverOf aShift u v hsplit).memProduct (geomToLocal ed Q) Y c H →
      localBHit ed Y Q ∧ localCZero ed c H ((curveL ed).placeOf Q)
  /-- Bad pieces (`mapProfinite (piC ed H) v ≠ toProfinite (targetC ed c H)`) embed into
  their product abelian variety `V = ∏_i (C_L / H_i)` and feed `AvoidanceContext (curveL ed) r`
  with `ac.VL` mapped from each quotient factor and `ac.ys i` matching the `i`-th nonzero
  difference `π_i(v) - π_i(c_i)`! -/
  badAvoidance : ∀ {aShift u v hsplit L} (ed : ExtensionData aShift u v hsplit L)
    (r : ℕ) (bad : Fin r → TypedProductPiece (prodCoverOf aShift u v hsplit) L),
    (∀ i, mapProfinite (piC ed (bad i).H) v ≠ toProfinite (targetC ed (bad i).c (bad i).H)) →
    ∃ (ac : AvoidanceContext (curveL ed) r)
      (proj : ∀ i : Fin r, ac.VL →+ QuotC ed (bad i).H),
      (∀ i, mapProfinite (proj i) (ac.ys i) =
        mapProfinite (piC ed (bad i).H) v - toProfinite (targetC ed (bad i).c (bad i).H)) ∧
      (∀ i w, ac.locallyNonzero i w → ¬ localCZero ed (bad i).c (bad i).H w)
  /-- Positive-proportion `B`-hits on `Y` along a divisible sequence `seqL` on `curveL`
  instantiate `ConstantDescentContext` on the EXACT `(BK, u, curveL ed, seqL, onY ed Y, localBHit ed Y)`! -/
  constantDescentOfPosProp : ∀ {aShift u v hsplit L} (ed : ExtensionData aShift u v hsplit L)
    (Y : (prodCoverOf aShift u v hsplit).ClosedB L)
    (seqL : ℕ → ℕ) (η : ℝ),
    0 < η → DivisibleSeq seqL →
    (∀ k, η * ((curveL ed).q : ℝ) ^ (seqL k) ≤
      ((Finset.univ.filter (fun Q : (curveL ed).GeomPt (seqL k) => localBHit ed Y Q)).card : ℝ)) →
    ConstantDescentContext BK u (curveL ed) seqL (onY ed Y) (fun _n Q => localBHit ed Y Q)

attribute [instance] ClosureContext.addCommGroupBK ClosureContext.addCommGroupCK
  ClosureContext.fgCK ClosureContext.addCommGroupQuotC ClosureContext.fgQuotC
  ClosureContext.decLocalCZero ClosureContext.decLocalBHit

end PoonenVoloch
