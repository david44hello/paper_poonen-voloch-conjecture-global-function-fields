-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Field.Subfield.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic
public import PoonenVoloch.Defs.ConstantDescent
public import PoonenVoloch.Defs.Density
public import PoonenVoloch.Defs.Interpolation
public import PoonenVoloch.Defs.MainTheorem
public import PoonenVoloch.Defs.MixedCase
public import PoonenVoloch.Defs.Profinite
public import PoonenVoloch.Defs.SourcePrimitives

/-!
# Statement Comparison Challenge

Standalone challenge module importing only `PoonenVoloch.Defs.*` (identical non-proof
imports to `PoonenVoloch.Paper.Statements`, zero proof modules) and leaving all 21
mapped theorem proofs open for `lake comparator`.
-/

public section

namespace PoonenVoloch.Paper

theorem theorem_1_1_main (M : MainTheoremContext) :
    (closure M.XK = M.X_BM ∧
      M.X_BM = M.XA ∩ M.T_BM ∧
      M.XA ∩ M.T_BM = M.XA ∩ closure M.TK) ∧
    (∀ x ∈ M.T_BM \ closure M.XK,
      ∃ (c : ℝ) (d : ℕ) (N₀ : ℕ), 0 < c ∧ 1 ≤ d ∧
        ∀ n ≥ N₀, d ∣ n →
          c * (M.curve.q : ℝ) ^ n / (n : ℝ) ≤
            (((M.curve.placesOfDeg n).filter (fun v => x v ∉ M.Xv v)).card : ℝ)) := by
  sorry

theorem corollary_1_2_density (M : MainTheoremContext) :
    (∀ x ∈ M.T_BM,
      HasUpperDirichletDensityOne M.curve {v : M.curve.Place | x v ∈ M.Xv v} →
        x ∈ closure M.XK) ∧
    (∀ Ω : Set M.curve.Place,
      HasUpperDirichletDensityOne M.curve Ω →
        {y : ∀ v : Ω, M.Tv v.1 | ∀ v : Ω, y v ∈ M.Xv v.1} ∩
          closure (M.projOmega Ω '' M.TK) =
        closure (M.projOmega Ω '' M.XK)) := by
  sorry

theorem corollary_1_2_constant_ambient (M : ConstantAmbientContext)
    (x : ∀ v, M.Tv v) (seq : ℕ → ℕ) (η : ℝ)
    (hx : x ∈ M.T_BM) (hseq : DivisibleSeq seq) (hη : 0 < η) :
    ((∀ j : ℕ,
      η * (M.curve.q : ℝ) ^ (seq j) / (seq j : ℝ) ≤
        (((M.curve.placesOfDeg (seq j)).filter (fun v => x v ∈ M.Xv v)).card : ℝ)) →
      x ∈ closure M.XK) ∧
    ((∀ j : ℕ,
      η * ((M.curve.placesOfDeg (seq j)).card : ℝ) ≤
        (((M.curve.placesOfDeg (seq j)).filter (fun v => x v ∈ M.Xv v)).card : ℝ)) →
      x ∈ closure M.XK) := by
  sorry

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
  sorry

theorem lemma_2_1_torus_pigeonhole {r : ℕ} (L : EuclideanFrobeniusLattice r)
    (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (hε : 0 < ε) :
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
  sorry

theorem lemma_2_1_interpolation (ctx : InterpolationContext) :
    (∀ P : ctx.DBar, ctx.psi P ∈ ctx.Z) ∧
    ∃ (sub : ℕ → ℕ) (f : ℕ → ctx.Morphism) (e : ℕ → ℕ) (R : ℕ+),
      StrictMono sub ∧
      (∀ k P, ctx.evalMorph (f k) P ∈ ctx.Z) ∧
      Filter.Tendsto (fun k => ctx.degMorph (f k) / (ctx.q : ℝ) ^ (ctx.seq (sub k)))
        Filter.atTop (nhds 0) ∧
      (∀ k, e k ≤ ctx.seq (sub k) / 2) ∧
      (∀ k, ∀ P ∈ ctx.D_k (ctx.seq (sub k)),
        (R : ℕ) • (ctx.evalMorph (f k) P - (ctx.frobE^[e k]) (ctx.psi P)) = 0) ∧
      (∀ P : ctx.DBar, ∀ᶠ k in Filter.atTop,
        ctx.evalMorph (f k) P = (ctx.frobE^[e k]) (ctx.psi P)) := by
  sorry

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
  sorry

theorem proposition_3_1_constant_descent {BK : Type} [AddCommGroup BK] {u : ProfiniteElem BK}
    {curveD : WeilPlaceData} {seq : ℕ → ℕ} {onY₀ : Set BK}
    {hitY₀ : ∀ n : ℕ, curveD.GeomPt n → Prop} [∀ n, DecidablePred (hitY₀ n)]
    (ctx : ConstantDescentContext BK u curveD seq onY₀ hitY₀) :
    InProfiniteClosure onY₀ u := by
  sorry

theorem theorem_4_1_closure {AK : Type} [AddCommGroup AK] [Module.Finite ℤ AK] {onX : Set AK}
    {x : ProfiniteElem AK} {curveK : WeilPlaceData} {seq : ℕ → ℕ}
    {hitsX : ∀ {n : ℕ}, curveK.GeomPt n → Prop} [∀ n, DecidablePred (@hitsX n)]
    (ctx : ClosureContext AK onX x curveK seq hitsX) :
    InProfiniteClosure onX x := by
  sorry

theorem lemma_4_2_galois_cocycle_core :
    (∀ (G : Type) [Group G] (G_geom N : Subgroup G)
      (_ : G_geom.Normal) (hN : N.Normal)
      (_ : ∀ g h : G, g * h * g⁻¹ * h⁻¹ ∈ G_geom)
      (T : Type) [AddCommGroup T] (act : G → (T →+ T))
      (_ : ∀ g h t, act (g * h) t = act g (act h t))
      (_ : ∀ t : T, (∀ g : G, act g t = t) → t = 0)
      (φ : N → T)
      (_ : ∀ x y : N, φ (x * y) = φ x + φ y)
      (_ : ∀ (g : G) (x : N), φ ⟨g * x.1 * g⁻¹, Subgroup.Normal.conj_mem hN x.1 x.2 g⟩ = act g (φ x))
      (_ : ∀ x : N, x.1 ∈ G_geom → φ x = 0),
      ∀ x : N, φ x = 0) ∧
    (∀ (G : Type) [Group G] [Fintype G] [DecidableEq G]
      (r : ℕ) (P : Fin r → Prop) [DecidablePred P]
      (H : ∀ i : Fin r, P i → Subgroup G) [∀ i hi, DecidablePred (· ∈ H i hi)],
      (∀ i hi, r < (H i hi).index) →
      ∃ g : G, ∀ i hi, g ∉ H i hi) := by
  sorry

theorem lemma_4_2_avoidance {curve : WeilPlaceData} {r : ℕ} (ctx : AvoidanceContext curve r) :
    ∃ (d : ℕ) (η : ℝ) (N₀ : ℕ), 1 ≤ d ∧ 0 < η ∧
      ∀ n ≥ N₀, d ∣ n →
        η * (curve.q : ℝ) ^ n / (n : ℝ) ≤
          (((curve.placesOfDeg n).filter (fun w => ∀ i : Fin r, ctx.locallyNonzero i w)).card : ℝ) := by
  sorry

theorem lemma_4_3_product_cover (ctx : ProductCoverContext) :
    ∃ (L : ctx.Ext) (pieces : Finset (TypedProductPiece ctx L)),
      (∀ P ∈ pieces, ctx.productSubW P.Y P.c P.H) ∧
      (∀ x : ctx.LocalVal, ctx.memLocal x ctx.W →
        ∃ P ∈ pieces, ctx.memProduct x P.Y P.c P.H) := by
  sorry

theorem profinite_lifting_fg :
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
      ∀ m : ℕ+, ∀ᶠ n in Filter.atTop, ∃ b : B, π b = y n ∧ congrMod u b m) := by
  sorry

theorem non_vacuity_all_contexts :
    Nonempty WeilPlaceData ∧
    Nonempty InterpolationContext ∧
    (∃ (BK : Type) (_ : AddCommGroup BK) (u : ProfiniteElem BK)
      (curveD : WeilPlaceData) (seq : ℕ → ℕ) (onY₀ : Set BK)
      (hitY₀ : ∀ n : ℕ, curveD.GeomPt n → Prop) (_ : ∀ n, DecidablePred (hitY₀ n)),
      Nonempty (ConstantDescentContext BK u curveD seq onY₀ hitY₀)) ∧
    (∃ (curve : WeilPlaceData) (r : ℕ), Nonempty (AvoidanceContext curve r)) ∧
    Nonempty ProductCoverContext ∧
    (∃ (AK : Type) (_ : AddCommGroup AK) (_ : Module.Finite ℤ AK) (onX : Set AK)
      (x : ProfiniteElem AK) (curveK : WeilPlaceData) (seq : ℕ → ℕ)
      (hitsX : ∀ {n : ℕ}, curveK.GeomPt n → Prop) (_ : ∀ n, DecidablePred (@hitsX n)),
      Nonempty (ClosureContext AK onX x curveK seq hitsX)) ∧
    Nonempty MainTheoremContext ∧
    Nonempty ConstantAmbientContext := by
  sorry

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

theorem proposition_3_1_from_sources {BK : Type} [AddCommGroup BK] {u : ProfiniteElem BK}
    {curveD : WeilPlaceData} {seq : ℕ → ℕ} {onY₀ : Set BK}
    {hitY₀ : ∀ n : ℕ, curveD.GeomPt n → Prop} [∀ n, DecidablePred (hitY₀ n)]
    (S : Prop31SourceInputs BK u curveD seq onY₀ hitY₀) :
    (∀ (R : Type) [CommRing R] (m n : ℕ)
      (M₁ M₂ : Fin m → Fin n → R) (piv : Fin m → Fin n),
      (∀ i j : Fin m, M₁ i (piv j) = if i = j then 1 else 0) →
      (∀ i j : Fin m, M₂ i (piv j) = if i = j then 1 else 0) →
      ∀ (C : Fin m → Fin m → R),
        (∀ (i : Fin m) (c : Fin n), M₁ i c = ∑ l : Fin m, C i l * M₂ l c) →
        (∀ i j : Fin m, C i j = if i = j then 1 else 0) ∧
        (∀ (i : Fin m) (c : Fin n), M₁ i c = M₂ i c)) ∧
    (∀ {Y sub η' hsub hη' hpos hlittleo}
      (od : S.MinimalOrbitData Y sub η' hsub hη' hpos hlittleo),
      let T := S.taylorData od
      (∀ h : ℕ, ∃ u' : BK,
        (∀ w : T.PlaceL,
          T.tauH h w (T.uLoc w) - T.inclH h w (T.uLoc w) =
            T.tauH h w (T.locEval w u') - T.inclH h w (T.locEval w u')) ∧
        T.Y_tauRh h = T.transSubRh h (T.tauGlobal h u' - T.inclGlobal h u') (T.Y_baseRh h) ∧
        (∀ w : T.PlaceL,
          T.tauE h w (T.bLoc w) - T.inclE h w (T.bLoc w) =
            T.piRh h w (T.evalRhAt h w (T.tauGlobal h u' - T.inclGlobal h u')))) ∧
      (∀ (d : T.RrefDeg) (i : Fin (T.rrefRows d)) (c : Fin (T.rrefCols d)),
        T.IsConstCoeff (T.rrefMat d i c)) ∧
      T.stabE_Z = T.originE ∧
      (∀ (h : ℕ) (w : T.PlaceL),
        T.tauE h w (T.piLoc w (T.uLoc w) - T.bLoc w) =
          T.inclE h w (T.piLoc w (T.uLoc w) - T.bLoc w)) ∧
      (∀ w : T.PlaceL, T.memSubBL w (T.uLoc w) T.Y_subL) ∧
      (∀ σ : T.Gal, T.galSubY σ T.Y_subL = T.Y_subL)) ∧
    InProfiniteClosure onY₀ u := by
  sorry

theorem lemma_4_2_from_sources {curve : WeilPlaceData} {r : ℕ}
    (S : Lemma42SourceInputs curve r) :
    (∀ (i : Fin r) (hi : S.hasZeroPlace i) (b : ℕ), 1 ≤ b →
      ¬ ∃ t : TateModule (Vsep := S.Vsep) (S.ell i hi),
        ∀ (σ : S.GalL) (a : ℕ),
          b • (S.actGL σ (S.za i hi a) - S.za i hi a) = S.actGL σ (t.1 a) - t.1 a) ∧
    (∃ (d : ℕ) (η : ℝ) (N₀ : ℕ), 1 ≤ d ∧ 0 < η ∧
      ∀ n ≥ N₀, d ∣ n →
        η * (curve.q : ℝ) ^ n / (n : ℝ) ≤
          (((curve.placesOfDeg n).filter (fun w => ∀ i : Fin r, S.locallyNonzero i w)).card : ℝ)) := by
  sorry

theorem lemma_4_3_and_split_from_sources {AK : Type} [AddCommGroup AK]
    (S : Lemma43SourceInputs) (M : MilneAVSplitSourceInputs AK) :
    (∀ (B C : Type) [AddCommGroup B] [AddCommGroup C]
      (H : AddSubgroup (B × C)) (H_B : AddSubgroup B) (H_C : AddSubgroup C),
      (∀ b : B, b ∈ H_B ↔ (b, (0 : C)) ∈ H) →
      (∀ c : C, c ∈ H_C ↔ ((0 : B), c) ∈ H) →
      ∀ (IsAlg : ((H.map (AddMonoidHom.fst B C)) →+ (C ⧸ H_C)) → Prop),
      (∀ φ : (H.map (AddMonoidHom.fst B C)) →+ (C ⧸ H_C),
        (∀ (b : B) (c : C) (h : (b, c) ∈ H), φ ⟨b, ⟨(b, c), h, rfl⟩⟩ = (c : C ⧸ H_C)) → IsAlg φ) →
      (∀ (φ : (H.map (AddMonoidHom.fst B C)) →+ (C ⧸ H_C)), IsAlg φ → ∀ x, φ x = 0) →
      ∀ p : B × C, p ∈ H ↔ p.1 ∈ H_B ∧ p.2 ∈ H_C) ∧
    (∃ (L : S.Ext) (pieces : Finset (S.ClosedB L × S.CPts L × S.AbSubC L)),
      (∀ P ∈ pieces, S.productSubW P.1 P.2.1 P.2.2) ∧
      (∀ x : S.LocalVal, S.memLocal x S.W →
        ∃ P ∈ pieces, S.memProduct x P.1 P.2.1 P.2.2)) ∧
    (∃ (F_max : List M.ConstHomToA)
      (hgal : ∀ σ : M.GalK, M.galActSub σ (sumConstImgs M F_max) = sumConstImgs M F_max)
      (C : M.AbSubA) (CK : Type)
      (_ : AddCommGroup CK) (_ : Module.Finite ℤ CK)
      (phiC : CK →+ AK)
      (mSplit : ℕ+) (rhoB : AK →+ M.BKOf F_max hgal) (rhoC : AK →+ CK),
      (∀ f : M.ConstHomToA,
        M.dimSub (M.sumSub (sumConstImgs M F_max) (M.imConst f)) ≤
          M.dimSub (sumConstImgs M F_max)) ∧
      M.FiniteInter (sumConstImgs M F_max) C ∧
      (∀ f : M.ConstHomToA, M.LeSub (M.imConst f) C → M.dimSub (M.imConst f) = 0) ∧
      (∀ a : AK, M.phiBOf F_max hgal (rhoB a) + phiC (rhoC a) = (mSplit : ℕ) • a)) := by
  sorry

theorem theorem_4_1_from_sources {AK : Type} [AddCommGroup AK] [Module.Finite ℤ AK]
    {onX : Set AK} {x : ProfiniteElem AK} {curveK : WeilPlaceData} {seq : ℕ → ℕ}
    {hitsX : ∀ {n : ℕ}, curveK.GeomPt n → Prop} [∀ n, DecidablePred (@hitsX n)]
    (S : SourceClosureInputs AK onX x curveK seq hitsX) :
    InProfiniteClosure onX x := by
  sorry

theorem theorem_1_1_and_cor_1_2_from_sources :
    (∀ S : SourceMainTheoremContext,
      ((closure (S.TK ∩ {y : ∀ v, S.Tv v | ∀ v, y v ∈ S.Xv v}) = S.X_BM ∧
          S.X_BM = {y : ∀ v, S.Tv v | ∀ v, y v ∈ S.Xv v} ∩ S.T_BM ∧
          {y : ∀ v, S.Tv v | ∀ v, y v ∈ S.Xv v} ∩ S.T_BM =
            {y : ∀ v, S.Tv v | ∀ v, y v ∈ S.Xv v} ∩ closure S.TK) ∧
        (∀ z ∈ S.T_BM \ closure (S.TK ∩ {y : ∀ v, S.Tv v | ∀ v, y v ∈ S.Xv v}),
          ∃ (c : ℝ) (d : ℕ) (N₀ : ℕ), 0 < c ∧ 1 ≤ d ∧
            ∀ n ≥ N₀, d ∣ n →
              c * (S.curve.q : ℝ) ^ n / (n : ℝ) ≤
                (((S.curve.placesOfDeg n).filter (fun v => z v ∉ S.Xv v)).card : ℝ))) ∧
      ((∀ z ∈ S.T_BM,
          HasUpperDirichletDensityOne S.curve {v : S.curve.Place | z v ∈ S.Xv v} →
            z ∈ closure (S.TK ∩ {y : ∀ v, S.Tv v | ∀ v, y v ∈ S.Xv v})) ∧
        (∀ Ω : Set S.curve.Place,
          HasUpperDirichletDensityOne S.curve Ω →
            {y : ∀ v : Ω, S.Tv v.1 | ∀ v : Ω, y v ∈ S.Xv v.1} ∩
              closure ((fun z (v : Ω) => z v.1) '' S.TK) =
            closure ((fun z (v : Ω) => z v.1) '' (S.TK ∩ {y : ∀ v, S.Tv v | ∀ v, y v ∈ S.Xv v}))))) ∧
    (∀ (S : SourceConstantAmbientContext) (x : ∀ v, S.Tv v) (seq : ℕ → ℕ) (η : ℝ),
      x ∈ S.T_BM → DivisibleSeq seq → 0 < η →
      ((∀ j : ℕ,
        η * (S.curve.q : ℝ) ^ (seq j) / (seq j : ℝ) ≤
          (((S.curve.placesOfDeg (seq j)).filter (fun v => x v ∈ S.Xv v)).card : ℝ)) →
        x ∈ closure (S.TK ∩ {y : ∀ v, S.Tv v | ∀ v, y v ∈ S.Xv v})) ∧
      ((∀ j : ℕ,
        η * ((S.curve.placesOfDeg (seq j)).card : ℝ) ≤
          (((S.curve.placesOfDeg (seq j)).filter (fun v => x v ∈ S.Xv v)).card : ℝ)) →
        x ∈ closure (S.TK ∩ {y : ∀ v, S.Tv v | ∀ v, y v ∈ S.Xv v}))) := by
  sorry

theorem non_vacuity_source_inputs :
    Nonempty Lemma21SourceInputs ∧
    (∃ (BK : Type) (_ : AddCommGroup BK) (u : ProfiniteElem BK),
      Nonempty (TaylorOrbitSourceData BK u)) ∧
    (∃ (BK : Type) (_ : AddCommGroup BK) (u : ProfiniteElem BK)
      (curveD : WeilPlaceData) (seq : ℕ → ℕ) (onY₀ : Set BK)
      (hitY₀ : ∀ n : ℕ, curveD.GeomPt n → Prop) (_ : ∀ n, DecidablePred (hitY₀ n)),
      Nonempty (Prop31SourceInputs BK u curveD seq onY₀ hitY₀)) ∧
    (∃ (curve : WeilPlaceData) (r : ℕ), Nonempty (Lemma42SourceInputs curve r)) ∧
    (∃ S : Lemma43SourceInputs, ∃ (L : S.Ext) (H : S.AbSubC L),
      S.IsConstAb L ℤ inferInstance ∧ Infinite (S.QuotCVal L H)) ∧
    (∃ (AK : Type) (_ : AddCommGroup AK) (M : MilneAVSplitSourceInputs AK), 2 ≤ M.dimA) ∧
    (∃ (AK : Type) (_ : AddCommGroup AK) (_ : Module.Finite ℤ AK) (onX : Set AK)
      (x : ProfiniteElem AK) (curveK : WeilPlaceData) (seq : ℕ → ℕ)
      (hitsX : ∀ {n : ℕ}, curveK.GeomPt n → Prop) (_ : ∀ n, DecidablePred (@hitsX n)),
      Nonempty (SourceClosureInputs AK onX x curveK seq hitsX)) ∧
    Nonempty SourceMainTheoremContext ∧
    Nonempty SourceConstantAmbientContext := by
  sorry

end PoonenVoloch.Paper
