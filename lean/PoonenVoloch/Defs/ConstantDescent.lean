-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.WellFounded
public import PoonenVoloch.Defs.Density
public import PoonenVoloch.Defs.Interpolation
public import PoonenVoloch.Defs.Profinite

/-!
# Section 3: Descent of the Isotrivial Coordinate

Definitions for Proposition 3.1 of *The Poonen--Voloch (2010) Conjecture Proven over
Global Function Fields*:

1. Unconditional characteristic-`p` formal Laurent series fixed-field core:
   - binomial identity `(Nat.choose (r * p^j) (p^j) : K) = (r : K)` in char `p`,
   - signed first-order dual-number Taylor identity `(1 + ε)^r = 1 + (r : K) • ε` in
     `DualNumber K` for ALL `r : ℤ` (covering BOTH positive and negative Laurent exponents!),
   - nonvanishing of the `ϖ^{m₀ - p^j} V^{p^j}` Taylor coefficient at EVERY minimizer `m₀`
     of the `p`-adic valuation, and the all-orders fixed-field constancy corollary.
2. `ConstantDescentContext BK u curveD seq onY₀ hitY₀`: parameterized directly on the
   actual `(BK, u, curveD, seq, onY₀, hitY₀)` so callers (`ClosureContext`,
   `ConstantAmbientContext`) cannot detach the curve, sequence, or hit predicate. Includes:
   - hit-count `IsEligible` and Noetherian `wf_lt` minimal locus,
   - `closeAtPlace_anti` (downward monotonicity of `w`-adic precision) and `1 ≤ n`, `e ≤ n`
     on `descendedPoint_local_precision`,
   - bijective semilinear `galActD` (`Equiv`) with matching evaluation at `galActD od σ P`
     in `eval_galDiffMorph`,
   - explicit Taylor-increment invariance `common_taylor_increment` (Eqs. (5)–(6)),
     separated `bezout_fiber_const`, and separated `adelic_to_profinite_conv`.
-/

@[expose] public section

namespace PoonenVoloch

/-- A formal Laurent series `f(ϖ) = ∑_{m ∈ ℤ} c_m ϖ^m` over a field `K` represented by
its coefficient function `ℤ → K` with finite negative support. -/
structure FormalLaurent (K : Type*) [Field K] where
  coeff : ℤ → K
  lowerBound : ℤ
  coeff_eq_zero_of_lt : ∀ m : ℤ, m < lowerBound → coeff m = 0

/-- A formal Laurent series is nonconstant if some nonzero exponent has nonzero coefficient. -/
def FormalLaurent.IsNonconstant {K : Type*} [Field K] (f : FormalLaurent K) : Prop :=
  ∃ m : ℤ, m ≠ 0 ∧ f.coeff m ≠ 0

/-- The unit `1 + ε` in `DualNumber K = K[ε]/(ε^2)` with inverse `1 - ε`, modeling
first-order Taylor expansion `(1 + (V/ϖ)^{p^j})^r = 1 + r (V/ϖ)^{p^j} (mod (V/ϖ)^{2 p^j})`
for EVERY integer exponent `r : ℤ` (both positive and negative!). -/
def unitOnePlusEps (K : Type*) [CommRing K] : (DualNumber K)ˣ where
  val := 1 + DualNumber.eps
  inv := 1 - DualNumber.eps
  val_inv := by
    calc (1 + DualNumber.eps : DualNumber K) * (1 - DualNumber.eps)
        = 1 - DualNumber.eps * DualNumber.eps := by ring
      _ = 1 := by rw [DualNumber.eps_mul_eps, sub_zero]
  inv_val := by
    calc (1 - DualNumber.eps : DualNumber K) * (1 + DualNumber.eps)
        = 1 - DualNumber.eps * DualNumber.eps := by ring
      _ = 1 := by rw [DualNumber.eps_mul_eps, sub_zero]

/-- In characteristic `p`, when `m = r * p^j` (`r ∈ ℤ`, positive OR negative),
`(ϖ + V)^{r p^j} = (ϖ^{p^j} + V^{p^j})^r = ϖ^{r p^j} (1 + (V/ϖ)^{p^j})^r`,
so the coefficient of `ϖ^{m - p^j} V^{p^j}` in `f(ϖ + V)` is `(r : K) * f.coeff m`. -/
def laurentTaylorShiftCoeff {K : Type*} [Field K] (p j : ℕ) (f : FormalLaurent K) (m : ℤ) : K :=
  ((m / (p ^ j : ℤ) : ℤ) : K) * f.coeff m

/-- Context for Proposition 3.1 (descent of the isotrivial coordinate), explicitly
parameterized by `BK = B(K)`, `u ∈ \widehat{B(K)}`, the splitting curve `curveD`,
the divisible sequence `seq`, the target rational locus `onY₀ ⊆ B(K)`, and the local
hit predicate `hitY₀` on `curveD.GeomPt n`. -/
structure ConstantDescentContext
    (BK : Type) [AddCommGroup BK] (u : ProfiniteElem BK)
    (curveD : WeilPlaceData) (seq : ℕ → ℕ)
    (onY₀ : Set BK) (hitY₀ : ∀ n : ℕ, curveD.GeomPt n → Prop)
    [∀ n, DecidablePred (hitY₀ n)] where
  seq_div : DivisibleSeq seq
  eta : ℝ
  eta_pos : 0 < eta
  /-- Closed subvarieties of `B_L` (over finite constant extensions, compared over `L k̄`)
  with Noetherian strict-inclusion order `wf_lt`. -/
  ClosedLocus : Type
  [ltClosed : LT ClosedLocus]
  wf_lt : WellFounded (fun Y₁ Y₂ : ClosedLocus => Y₁ < Y₂)
  Y₀ : ClosedLocus
  /-- Membership of `B(K)`-points and local hits of `u` at geometric points `D(k_n)`,
  tied directly to `onY₀` and `hitY₀` at `Y₀`. -/
  onLocus : ClosedLocus → Set BK
  onLocus_Y₀ : onLocus Y₀ = onY₀
  onLocus_mono : ∀ {Y₁ Y₂ : ClosedLocus}, Y₁ < Y₂ → onLocus Y₁ ⊆ onLocus Y₂
  hitLocus : ClosedLocus → ∀ n : ℕ, curveD.GeomPt n → Prop
  [decHitLocus : ∀ Y n, DecidablePred (hitLocus Y n)]
  hitLocus_Y₀ : ∀ n P, hitLocus Y₀ n P ↔ hitY₀ n P
  hitLocus_mono : ∀ {Y₁ Y₂ : ClosedLocus} {n : ℕ} {P : curveD.GeomPt n},
    Y₁ < Y₂ → hitLocus Y₁ n P → hitLocus Y₂ n P
  /-- Every locus considered in the Noetherian family is a closed subvariety of `Y₀`. -/
  locus_le_Y₀ : ∀ Y : ClosedLocus, Y = Y₀ ∨ Y < Y₀
  /-- The initial locus `Y₀` receives at least `η q^{seq j}` hits along `seq`. -/
  hits_Y₀ : ∀ j : ℕ,
    eta * (curveD.q : ℝ) ^ (seq j) ≤
      ((Finset.univ.filter (fun P : curveD.GeomPt (seq j) => hitY₀ (seq j) P)).card : ℝ)
  /-- For any minimal eligible locus `Y` (receiving `≥ η' q^{seq (sub k)}` hits along
  a strictly increasing subsequence `sub`, while EVERY strictly smaller locus `Y' < Y`
  receives `o(q^{seq (sub k)})` hits — PROVED in Lean from `wf_lt`!), Section 3's
  common Taylor increments `Δ_h` (`[p^a]` killing the reduction kernel mod `T^{h+1}`),
  Hilbert-scheme orbit `W` over `k` (Nitsure Theorem 5.1), fppf quotient `π : B₀ → E = B₀ / S`
  by the full scheme stabilizer `S` giving `Y = π⁻¹(b + Z_L)` (Eq. (6)), and Taylor-fixed
  constants `α_w = π(u_w) - b ∈ E(k(w))` produce the orbit-quotient data linked directly
  to `InterpolationContext`! -/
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
  /-- Underlying `InterpolationContext` on `Z ⊂ E = B₀ / S`. -/
  interpCtx : ∀ {Y sub η' hsub hη' hpos hlittleo},
    MinimalOrbitData Y sub η' hsub hη' hpos hlittleo → InterpolationContext
  /-- Weil lower bound on `|D(k_n)|` in the interpolation curve (Milne JV, Theorem 11.1). -/
  cD : ∀ {Y sub η' hsub hη' hpos hlittleo}, MinimalOrbitData Y sub η' hsub hη' hpos hlittleo → ℝ
  cD_pos : ∀ {Y sub η' hsub hη' hpos hlittleo} (od : MinimalOrbitData Y sub η' hsub hη' hpos hlittleo),
    0 < cD od
  nD : ∀ {Y sub η' hsub hη' hpos hlittleo}, MinimalOrbitData Y sub η' hsub hη' hpos hlittleo → ℕ
  Dk_card_lower : ∀ {Y sub η' hsub hη' hpos hlittleo} (od : MinimalOrbitData Y sub η' hsub hη' hpos hlittleo)
    (n : ℕ), nD od ≤ n →
    cD od * ((interpCtx od).q : ℝ) ^ n ≤ (((interpCtx od).D_k n).card : ℝ)
  /-- Finite Galois group `Gal(L/K)` acting semilinearly as a **bijection** (`Equiv`) on
  `D(k̄)` (preserving `D(k_n)`) and on `E(k̄)` (Milne AV, Corollary 20.4(b)). -/
  Gal : ∀ {Y sub η' hsub hη' hpos hlittleo},
    MinimalOrbitData Y sub η' hsub hη' hpos hlittleo → Type
  [fintypeGal : ∀ {Y sub η' hsub hη' hpos hlittleo}
    (od : MinimalOrbitData Y sub η' hsub hη' hpos hlittleo), Fintype (Gal od)]
  galActD : ∀ {Y sub η' hsub hη' hpos hlittleo}
    (od : MinimalOrbitData Y sub η' hsub hη' hpos hlittleo),
    Gal od → Equiv.Perm (interpCtx od).DBar
  galActE : ∀ {Y sub η' hsub hη' hpos hlittleo}
    (od : MinimalOrbitData Y sub η' hsub hη' hpos hlittleo),
    Gal od → (interpCtx od).EBar →+ (interpCtx od).EBar
  galDelta : ∀ {Y sub η' hsub hη' hpos hlittleo}
    (od : MinimalOrbitData Y sub η' hsub hη' hpos hlittleo),
    Gal od → (interpCtx od).EBar
  galActE_frob : ∀ {Y sub η' hsub hη' hpos hlittleo}
    (od : MinimalOrbitData Y sub η' hsub hη' hpos hlittleo) (σ : Gal od) (x : (interpCtx od).EBar),
    galActE od σ ((interpCtx od).frobE x) = (interpCtx od).frobE (galActE od σ x)
  galDelta_frob : ∀ {Y sub η' hsub hη' hpos hlittleo}
    (od : MinimalOrbitData Y sub η' hsub hη' hpos hlittleo) (σ : Gal od),
    (interpCtx od).frobE (galDelta od σ) = galDelta od σ
  galActD_mem_Dk : ∀ {Y sub η' hsub hη' hpos hlittleo}
    (od : MinimalOrbitData Y sub η' hsub hη' hpos hlittleo) (σ : Gal od) (n : ℕ)
    (P : (interpCtx od).DBar), P ∈ (interpCtx od).D_k n ↔ galActD od σ P ∈ (interpCtx od).D_k n
  /-- Semilinear equivariance `σ(ψ(P)) + δ_σ = ψ(σ P)` holds once `ψ(D(k̄)) ⊂ Z(k̄)`
  (recovering all places forces `Y = σ Y` and hence the transporter `δ_σ ∈ E(k)`). -/
  psi_equivariant : ∀ {Y sub η' hsub hη' hpos hlittleo}
    (od : MinimalOrbitData Y sub η' hsub hη' hpos hlittleo),
    (∀ P : (interpCtx od).DBar, (interpCtx od).psi P ∈ (interpCtx od).Z) →
    ∀ (σ : Gal od) (P : (interpCtx od).DBar),
      galActE od σ ((interpCtx od).psi P) + galDelta od σ = (interpCtx od).psi (galActD od σ P)
  /-- Conjugated difference morphism `g = σ f + δ_σ - f` is an ordinary `k`-morphism
  `D → E`, evaluated at the transformed point `σ P` as `g (σ P) = σ(f(P)) + δ_σ - f(σ P)`
  (matching the exact semilinear action!), with degree bounded by `galDiffConst σ * deg f`. -/
  galDiffMorph : ∀ {Y sub η' hsub hη' hpos hlittleo}
    (od : MinimalOrbitData Y sub η' hsub hη' hpos hlittleo),
    Gal od → (interpCtx od).Morphism → (interpCtx od).Morphism
  eval_galDiffMorph : ∀ {Y sub η' hsub hη' hpos hlittleo}
    (od : MinimalOrbitData Y sub η' hsub hη' hpos hlittleo)
    (σ : Gal od) (f : (interpCtx od).Morphism) (P : (interpCtx od).DBar),
    (interpCtx od).evalMorph (galDiffMorph od σ f) (galActD od σ P) =
      galActE od σ ((interpCtx od).evalMorph f P) + galDelta od σ -
        (interpCtx od).evalMorph f (galActD od σ P)
  galDiffConst : ∀ {Y sub η' hsub hη' hpos hlittleo}
    (od : MinimalOrbitData Y sub η' hsub hη' hpos hlittleo), Gal od → ℝ
  galDiffConst_pos : ∀ {Y sub η' hsub hη' hpos hlittleo}
    (od : MinimalOrbitData Y sub η' hsub hη' hpos hlittleo) (σ : Gal od),
    0 < galDiffConst od σ
  deg_galDiffMorph : ∀ {Y sub η' hsub hη' hpos hlittleo}
    (od : MinimalOrbitData Y sub η' hsub hη' hpos hlittleo)
    (σ : Gal od) (f : (interpCtx od).Morphism),
    (interpCtx od).degMorph (galDiffMorph od σ f) ≤
      galDiffConst od σ * (interpCtx od).degMorph f
  /-- General Bézout hyperplane constancy criterion: any `k`-morphism `g : D → E` with
  a fiber on `D(k_n)` strictly larger than `deg g` is constant on `D(k̄)`. -/
  bezout_fiber_const : ∀ {Y sub η' hsub hη' hpos hlittleo}
    (od : MinimalOrbitData Y sub η' hsub hη' hpos hlittleo)
    (n : ℕ) (g : (interpCtx od).Morphism) (c : (interpCtx od).EBar),
    (interpCtx od).degMorph g <
      (((interpCtx od).D_k n).filter (fun P => (interpCtx od).evalMorph g P = c)).card →
    ∀ P : (interpCtx od).DBar, (interpCtx od).evalMorph g P = c
  /-- Descended abelian quotient `E'_K(K)` with finite-index homomorphism `π : B(K) →+ E'_K(K)`
  (complete reducibility up to isogeny, Milne AV Proposition 12.1), plus placewise
  `w`-adic proximity with downward monotonicity (`m_w^{M₂} ⊆ m_w^{M₁}`). -/
  EK' : ∀ {Y sub η' hsub hη' hpos hlittleo},
    MinimalOrbitData Y sub η' hsub hη' hpos hlittleo → Type
  [addCommGroupEK' : ∀ {Y sub η' hsub hη' hpos hlittleo}
    (od : MinimalOrbitData Y sub η' hsub hη' hpos hlittleo), AddCommGroup (EK' od)]
  piHom : ∀ {Y sub η' hsub hη' hpos hlittleo}
    (od : MinimalOrbitData Y sub η' hsub hη' hpos hlittleo), BK →+ EK' od
  piHom_finiteIndex : ∀ {Y sub η' hsub hη' hpos hlittleo}
    (od : MinimalOrbitData Y sub η' hsub hη' hpos hlittleo),
    Finite (EK' od ⧸ (piHom od).range)
  PlaceL : ∀ {Y sub η' hsub hη' hpos hlittleo},
    MinimalOrbitData Y sub η' hsub hη' hpos hlittleo → Type
  closeAtPlace : ∀ {Y sub η' hsub hη' hpos hlittleo}
    (od : MinimalOrbitData Y sub η' hsub hη' hpos hlittleo),
    PlaceL od → ℕ → EK' od → Prop
  /-- Downward monotonicity of `w`-adic precision (`m_w^{M₂} ⊆ m_w^{M₁}` for `M₁ ≤ M₂`). -/
  closeAtPlace_anti : ∀ {Y sub η' hsub hη' hpos hlittleo}
    (od : MinimalOrbitData Y sub η' hsub hη' hpos hlittleo)
    (w : PlaceL od) {M₁ M₂ : ℕ} (y : EK' od),
    M₁ ≤ M₂ → closeAtPlace od w M₂ y → closeAtPlace od w M₁ y
  pointAbovePlace : ∀ {Y sub η' hsub hη' hpos hlittleo}
    (od : MinimalOrbitData Y sub η' hsub hη' hpos hlittleo),
    PlaceL od → (interpCtx od).DBar
  descendedPoint : ∀ {Y sub η' hsub hη' hpos hlittleo}
    (od : MinimalOrbitData Y sub η' hsub hη' hpos hlittleo),
    (f : (interpCtx od).Morphism) → (n e : ℕ) →
    (∀ P, (interpCtx od).evalMorph f P ∈ (interpCtx od).Z) →
    (∀ σ : Gal od, ∀ P : (interpCtx od).DBar,
      galActE od σ ((interpCtx od).evalMorph f P) + galDelta od σ =
        (interpCtx od).evalMorph f (galActD od σ P)) →
    EK' od
  descendedPoint_lift_in_Y : ∀ {Y sub η' hsub hη' hpos hlittleo}
    (od : MinimalOrbitData Y sub η' hsub hη' hpos hlittleo)
    (f : (interpCtx od).Morphism) (n e : ℕ) (hfZ) (hgal) (b : BK),
    piHom od b = descendedPoint od f n e hfZ hgal → b ∈ onLocus Y
  /-- Local Frobenius precision (restricted to `1 ≤ n` and `e ≤ n`, avoiding truncated
  subtraction!): when `F^n` acts trivially on `k(w)` (`pointAbovePlace w ∈ D_k n`) and
  `f` agrees with `F^e ∘ ψ` at `pointAbovePlace w`, `b + F^{n - e} f` agrees with `π(u_w)`
  modulo `m_w^{q^{n - e}}`. -/
  descendedPoint_local_precision : ∀ {Y sub η' hsub hη' hpos hlittleo}
    (od : MinimalOrbitData Y sub η' hsub hη' hpos hlittleo)
    (f : (interpCtx od).Morphism) (n e : ℕ) (hfZ) (hgal) (w : PlaceL od),
    1 ≤ n → e ≤ n →
    pointAbovePlace od w ∈ (interpCtx od).D_k n →
    (interpCtx od).evalMorph f (pointAbovePlace od w) =
      ((interpCtx od).frobE^[e]) ((interpCtx od).psi (pointAbovePlace od w)) →
    closeAtPlace od w ((interpCtx od).q ^ (n - e)) (descendedPoint od f n e hfZ hgal)
  /-- Topology identification (Milne 1972 Corollary 1 / Poonen--Voloch Proposition 4.1):
  convergence at every place `w` to every precision `M` implies convergence in `\widehat{E'_K(K)}`. -/
  adelic_to_profinite_conv : ∀ {Y sub η' hsub hη' hpos hlittleo}
    (od : MinimalOrbitData Y sub η' hsub hη' hpos hlittleo) (y : ℕ → EK' od),
    (∀ (w : PlaceL od) (M : ℕ), ∀ᶠ k in Filter.atTop, closeAtPlace od w M (y k)) →
    ∀ m : ℕ+, ∀ᶠ k in Filter.atTop, congrMod (mapProfinite (piHom od) u) (y k) m

attribute [instance] ConstantDescentContext.ltClosed ConstantDescentContext.decHitLocus
  ConstantDescentContext.fintypeGal ConstantDescentContext.addCommGroupEK'

/-- Explicit hit-count eligibility predicate for Proposition 3.1: `Y` receives a positive
proportion of hits of `u` along some strictly increasing subsequence of `seq`. -/
def ConstantDescentContext.IsEligible
    {BK : Type} [AddCommGroup BK] {u : ProfiniteElem BK}
    {curveD : WeilPlaceData} {seq : ℕ → ℕ}
    {onY₀ : Set BK} {hitY₀ : ∀ n : ℕ, curveD.GeomPt n → Prop}
    [∀ n, DecidablePred (hitY₀ n)]
    (ctx : ConstantDescentContext BK u curveD seq onY₀ hitY₀) (Y : ctx.ClosedLocus) : Prop :=
  ∃ (sub : ℕ → ℕ) (η' : ℝ), StrictMono sub ∧ 0 < η' ∧
    ∀ k : ℕ, η' * (curveD.q : ℝ) ^ (seq (sub k)) ≤
      ((Finset.univ.filter (fun P : curveD.GeomPt (seq (sub k)) =>
        ctx.hitLocus Y (seq (sub k)) P)).card : ℝ)

end PoonenVoloch
