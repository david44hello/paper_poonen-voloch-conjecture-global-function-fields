-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Separation.Hausdorff
public import PoonenVoloch.Defs.ConstantDescent
public import PoonenVoloch.Defs.Density
public import PoonenVoloch.Defs.MixedCase
public import PoonenVoloch.Defs.Profinite

/-!
# Section 1: Main Theorem and Density Corollaries

Definitions for Theorem 1.1, Corollary 1.2, and the constant-ambient positive-proportion
corollary of *The Poonen--Voloch (2010) Conjecture Proven over Global Function Fields*:

- `MainTheoremContext`: a torsor `T` under an abelian variety `A / K` and closed
  subscheme `X ⊂ T` over a global function field `K = F_q(D)`, explicitly separating:
  1. OpenAI Divisors Theorem 1.2 (`openai_divisors_thm_1_2`: finiteness of Tate--Shafarevich
     group including the `p`-primary part -> vanishing of its divisible subgroup),
  2. Creutz Theorem 6.4(3) (`creutz_thm_6_4`: nonempty `T(A_K)^{Br T}` + vanishing of
     divisible subgroup of `Sha(A/K)` => `T(K)` nonempty and `T(A_K)^{Br T} = \overline{T(K)}`),
  3. Brauer--Manin pairing on `X` (`BrClass`, `bmSum`, reciprocity on `X(K)`, restriction
     `Br T → Br X`, and local constancy / closedness of each `α`-orthogonality locus via
     Gabber / de Jong Theorem 1.1 + proper model + local implicit function theorem),
  4. Explicit translation `T ≃ A` at any rational origin `t₀ ∈ T(K)` with finitely
     generated `A(K)` (Mordell--Weil) and Poonen--Voloch Proposition 4.1
     (`\overline{A(K)} ≃ \widehat{A(K)}`), type-exact into `ClosureContext`.
- `ConstantAmbientContext`: specialization when `A` is constant over `F_q`, type-exact
  into `ConstantDescentContext` on `(AK t₀, toHat t₀ x, curve, seq, onX_A t₀, hitX)`.
-/

@[expose] public section

namespace PoonenVoloch

/-- Context for Theorem 1.1 and Corollary 1.2 on a torsor `T` under an abelian variety
`A / K` and closed subscheme `X ⊂ T`. -/
structure MainTheoremContext where
  /-- Base curve `D / F_q` with Weil point-count data (Milne JV, Theorem 11.1). -/
  curve : WeilPlaceData
  /-- Local point spaces `T(K_v)` with their `v`-adic Hausdorff topologies. -/
  Tv : curve.Place → Type
  [topTv : ∀ v, TopologicalSpace (Tv v)]
  [t2Tv : ∀ v, T2Space (Tv v)]
  /-- Rational points `T(K)` embedded diagonally in `T(A_K) = ∏_v T(K_v)`. -/
  TK : Set (∀ v, Tv v)
  /-- Local closed subscheme `X(K_v) ⊆ T(K_v)` at each place `v`. -/
  Xv : ∀ v, Set (Tv v)
  [decMemXv : ∀ v, DecidablePred (· ∈ Xv v)]
  isClosed_Xv : ∀ v, IsClosed (Xv v)
  /-- Brauer--Manin set `T(A_K)^{Br T}` and explicit Brauer--Manin pairing on `X`. -/
  T_BM : Set (∀ v, Tv v)
  BrClassX : Type
  InvGroup : Type
  [zeroInv : Zero InvGroup]
  bmSumX : BrClassX → (∀ v, Tv v) → InvGroup
  X_BM : Set (∀ v, Tv v)
  /-- Definition of `X(A_K)^{Br X}` as `{ x ∈ X(A_K) | ∀ α ∈ Br X, ∑_v inv_v(α(x_v)) = 0 }`. -/
  X_BM_eq : X_BM = { x : ∀ v, Tv v | (∀ v, x v ∈ Xv v) ∧ ∀ α : BrClassX, bmSumX α x = 0 }
  /-- Global reciprocity on `X(K)`: every rational point is orthogonal to `Br X`. -/
  bm_reciprocity : ∀ x ∈ TK ∩ { y : ∀ v, Tv v | ∀ v, y v ∈ Xv v }, ∀ α : BrClassX, bmSumX α x = 0
  /-- Local constancy of each torsion Brauer class `α ∈ Br X` on `X(A_K)` (Creutz pp. 4
  and 15; Azumaya representation via Gabber / de Jong Theorem 1.1 + proper model away from
  finitely many places + local implicit function theorem at remaining places, Section 1.1):
  restricted to `X(A_K)`, `{ x : X(A_K) | bmSumX α x = 0 }` is closed in `X(A_K)`. -/
  bm_ortho_closed : ∀ α : BrClassX,
    IsClosed { x : { y : ∀ v, Tv v // ∀ v, y v ∈ Xv v } | bmSumX α x.1 = 0 }
  /-- Restriction of Brauer classes `Br T → Br X` implies `X(A_K)^{Br X} ⊆ T(A_K)^{Br T}`. -/
  bm_restriction : X_BM ⊆ T_BM
  /-- Explicit separation of OpenAI Divisors Theorem 1.2 and Creutz Theorem 6.4(3):
  `ShaDivVanishes` records vanishing of the divisible subgroup of `Sha(A/K)` (including
  the `p`-primary part), supplied by OpenAI Divisors Theorem 1.2. Creutz Theorem 6.4(3)
  gives `T(K)` nonempty and `T(A_K)^{Br T} = \overline{T(K)}` when `T(A_K)^{Br T}` is
  nonempty; the empty case is proved directly in Lean from `TK_sub_TBM`. -/
  ShaDivVanishes : Prop
  openai_divisors_thm_1_2 : ShaDivVanishes
  TK_sub_TBM : TK ⊆ T_BM
  creutz_thm_6_4 : ShaDivVanishes → T_BM.Nonempty → TK.Nonempty ∧ T_BM = closure TK
  /-- Compactness of `\overline{T(K)}` in the product topology (empty if `T(K) = ∅`, else
  homeomorphic to the compact profinite completion `\widehat{A(K)}` by PV Proposition 4.1). -/
  isCompact_closure_TK : IsCompact (closure TK)
  /-- Explicit translation `T ≃ A` given any rational point `t₀ ∈ T(K)` with finitely
  generated `A(K)` (Mordell--Weil) and Poonen--Voloch Proposition 4.1 identification
  `\overline{A(K)} ≃ \widehat{A(K)}`, type-exact into `ClosureContext`. -/
  AK : (t₀ : ∀ v, Tv v) → t₀ ∈ TK → Type
  [addCommGroupAK : ∀ t₀ ht₀, AddCommGroup (AK t₀ ht₀)]
  [fgAK : ∀ t₀ ht₀, Module.Finite ℤ (AK t₀ ht₀)]
  onX_A : ∀ t₀ ht₀, Set (AK t₀ ht₀)
  toHat : ∀ (t₀ : ∀ v, Tv v) (ht₀ : t₀ ∈ TK) (x : ∀ v, Tv v), x ∈ closure TK →
    ProfiniteElem (AK t₀ ht₀)
  pv_prop_4_1_closure_iff : ∀ (t₀ : ∀ v, Tv v) (ht₀ : t₀ ∈ TK) (x : ∀ v, Tv v) (hx : x ∈ closure TK),
    InProfiniteClosure (onX_A t₀ ht₀) (toHat t₀ ht₀ x hx) ↔
      x ∈ closure (TK ∩ {y | ∀ v, y v ∈ Xv v})
  mkClosureCtx : ∀ (t₀ : ∀ v, Tv v) (ht₀ : t₀ ∈ TK) (x : ∀ v, Tv v) (hx : x ∈ closure TK)
    (seq : ℕ → ℕ), DivisibleSeq seq →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ j in Filter.atTop,
      ((Finset.univ.filter (fun P : curve.GeomPt (seq j) =>
        x (curve.placeOf P) ∉ Xv (curve.placeOf P))).card : ℝ) <
        ε * (curve.q : ℝ) ^ (seq j)) →
    ClosureContext (AK t₀ ht₀) (onX_A t₀ ht₀) (toHat t₀ ht₀ x hx) curve seq
      (fun {n} (P : curve.GeomPt n) => x (curve.placeOf P) ∈ Xv (curve.placeOf P))

attribute [instance] MainTheoremContext.topTv MainTheoremContext.t2Tv
  MainTheoremContext.decMemXv MainTheoremContext.zeroInv
  MainTheoremContext.addCommGroupAK MainTheoremContext.fgAK

/-- Adelic points `X(A_K) = ∏_v X(K_v)` inside `T(A_K)`. -/
def MainTheoremContext.XA (M : MainTheoremContext) : Set (∀ v, M.Tv v) :=
  { x | ∀ v, x v ∈ M.Xv v }

/-- Rational points `X(K) = T(K) ∩ X(A_K)`. -/
def MainTheoremContext.XK (M : MainTheoremContext) : Set (∀ v, M.Tv v) :=
  M.TK ∩ M.XA

/-- Projection `∏_v T(K_v) → ∏_{v ∈ Ω} T(K_v)` onto a subset of places `Ω`. -/
def MainTheoremContext.projOmega (M : MainTheoremContext) (Ω : Set M.curve.Place)
    (x : ∀ v, M.Tv v) : ∀ v : Ω, M.Tv v.1 :=
  fun v => x v.1

/-- Additional data for a constant ambient abelian variety `A / F_q` (Abstract and
Section 1.2): type-exact into `ConstantDescentContext` on the EXACT `(AK t₀, toHat t₀ x,
curve, seq, onX_A t₀, hitX)` with `L = K` and `Y₀ = X` (Proposition 3.1). -/
structure ConstantAmbientContext extends MainTheoremContext where
  mkConstantDescentCtx : ∀ (t₀ : ∀ v, Tv v) (ht₀ : t₀ ∈ TK) (x : ∀ v, Tv v) (hx : x ∈ closure TK)
    (seq : ℕ → ℕ) (η : ℝ), DivisibleSeq seq → 0 < η →
    (∀ j : ℕ, η * (curve.q : ℝ) ^ (seq j) ≤
      ((Finset.univ.filter (fun P : curve.GeomPt (seq j) =>
        x (curve.placeOf P) ∈ Xv (curve.placeOf P))).card : ℝ)) →
    ConstantDescentContext (AK t₀ ht₀) (toHat t₀ ht₀ x hx) curve seq (onX_A t₀ ht₀)
      (fun n (P : curve.GeomPt n) => x (curve.placeOf P) ∈ Xv (curve.placeOf P))

end PoonenVoloch
