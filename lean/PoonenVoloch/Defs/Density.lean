-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

/-!
# Divisible Sequences, Weil Place Bounds, and Dirichlet Density

Core definitions for Section 1 of *The Poonen--Voloch (2010) Conjecture Proven over
Global Function Fields*:

- `DivisibleSeq`: sequences of positive integers tending to infinity and eventually
  divisible by every fixed positive integer.
- `WeilPlaceData`: the Weil point-count bound for a smooth projective geometrically
  integral curve `D / F_q` of genus `g` (Milne, *Jacobian Varieties*, Theorem 11.1),
  linking places of degree `d | n` to geometric points `D(F_{q^n})`.
- `dirichletSeries`, `dirichletRatio`, `HasUpperDirichletDensityOne`: Dirichlet density
  of a set of places normalized by `∑_v q^{-s deg v}` as `s -> 1+`.
-/

@[expose] public section

namespace PoonenVoloch

/-- A sequence of positive integers is divisible if every term is positive, it tends to
infinity, and every fixed positive integer divides all sufficiently late terms. -/
def DivisibleSeq (seq : ℕ → ℕ) : Prop :=
  (∀ j : ℕ, 1 ≤ seq j) ∧
    Filter.Tendsto seq Filter.atTop Filter.atTop ∧
    ∀ d : ℕ, 0 < d → ∀ᶠ j in Filter.atTop, d ∣ seq j

/-- Point-counting data for a smooth projective geometrically integral curve `D / F_q`
of genus `g`, recording the Weil bound (Milne, *Jacobian Varieties*, Theorem 11.1) and
the decomposition of `D(F_{q^n})` into places of degree dividing `n`. -/
structure WeilPlaceData where
  Place : Type
  [decEqPlace : DecidableEq Place]
  q : ℕ
  hq : 2 ≤ q
  genus : ℕ
  deg : Place → ℕ
  deg_pos : ∀ v : Place, 1 ≤ deg v
  placesOfDeg : ℕ → Finset Place
  mem_placesOfDeg : ∀ (n : ℕ) (v : Place), v ∈ placesOfDeg n ↔ deg v = n
  GeomPt : ℕ → Type
  [fintypeGeomPt : ∀ n : ℕ, Fintype (GeomPt n)]
  placeOf : ∀ {n : ℕ}, GeomPt n → Place
  deg_placeOf_dvd : ∀ {n : ℕ} (P : GeomPt n), 1 ≤ n → deg (placeOf P) ∣ n
  fiber_card : ∀ {n : ℕ} (v : Place), 1 ≤ n → deg v ∣ n →
    (Finset.univ.filter (fun P : GeomPt n => placeOf P = v)).card = deg v
  weil_bound : ∀ n : ℕ, 1 ≤ n →
    |(Fintype.card (GeomPt n) : ℝ) - ((q : ℝ) ^ n + 1)| ≤
      2 * (genus : ℝ) * (q : ℝ) ^ ((n : ℝ) / 2)

attribute [instance] WeilPlaceData.decEqPlace WeilPlaceData.fintypeGeomPt

/-- The Dirichlet series `∑_{v ∈ Ω} q^{-s deg v}` for a set of places `Ω`. -/
noncomputable def dirichletSeries (D : WeilPlaceData) (Ω : Set D.Place) (s : ℝ) : ℝ :=
  open Classical in
  ∑' v : D.Place, if v ∈ Ω then (D.q : ℝ) ^ (-(s * (D.deg v : ℝ))) else 0

/-- The normalized Dirichlet ratio `(∑_{v ∈ Ω} q^{-s deg v}) / (∑_v q^{-s deg v})`. -/
noncomputable def dirichletRatio (D : WeilPlaceData) (Ω : Set D.Place) (s : ℝ) : ℝ :=
  dirichletSeries D Ω s / dirichletSeries D Set.univ s

/-- Upper Dirichlet density one as `s -> 1+`: for every `ε > 0` and `δ > 0`, there exists
`s ∈ (1, 1 + δ)` with `dirichletRatio D Ω s ≥ 1 - ε`. (For bounded ratios in `[0, 1]`,
this is equivalent to `limsup_{s -> 1+} dirichletRatio D Ω s = 1`.) -/
def HasUpperDirichletDensityOne (D : WeilPlaceData) (Ω : Set D.Place) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ →
    ∃ s : ℝ, 1 < s ∧ s < 1 + δ ∧ 1 - ε ≤ dirichletRatio D Ω s

end PoonenVoloch
