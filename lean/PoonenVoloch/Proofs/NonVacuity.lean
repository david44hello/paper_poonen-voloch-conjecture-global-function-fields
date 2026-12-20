-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.Lex
public import Mathlib.Data.ZMod.Basic
public import PoonenVoloch.Defs.ConstantDescent
public import PoonenVoloch.Defs.Density
public import PoonenVoloch.Defs.Interpolation
public import PoonenVoloch.Defs.MainTheorem
public import PoonenVoloch.Defs.MixedCase
public import PoonenVoloch.Defs.SourcePrimitives
public import PoonenVoloch.Proofs.Density

/-!
# Non-Vacuity Witnesses for All External-Input Contexts

Constructs explicit concrete inhabited models for every context structure in
`PoonenVoloch.Defs`, built on an explicit combinatorial realization of `ℙ¹ / 𝔽_2`
(primitive binary necklaces of period `d ∣ n` plus `∞`, satisfying the exact genus-0
Weil point count `|ℙ¹(𝔽_{2^n})| = 2^n + 1`).
-/

public section

namespace PoonenVoloch.Proofs

section P1OverF2

/-- Cyclic rotation of a binary word of length `n` by `k` steps. -/
private def rotWord {n : ℕ} (k : ℕ) (w : Fin n → Bool) : Fin n → Bool :=
  fun i => w ⟨(i.1 + k) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (by intro h; subst h; exact Fin.elim0 i))⟩

private lemma rotWord_zero {n : ℕ} (w : Fin n → Bool) : rotWord 0 w = w := by
  ext i
  dsimp [rotWord]
  congr 1
  ext
  simp [Nat.mod_eq_of_lt i.2]

private lemma rotWord_add {n : ℕ} (k₁ k₂ : ℕ) (w : Fin n → Bool) :
    rotWord k₁ (rotWord k₂ w) = rotWord (k₁ + k₂) w := by
  ext i
  dsimp [rotWord]
  congr 1
  ext
  have hn : 0 < n := Nat.pos_of_ne_zero (by intro h; subst h; exact Fin.elim0 i)
  change ((i.1 + k₁) % n + k₂) % n = (i.1 + (k₁ + k₂)) % n
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]

private lemma rotWord_n {n : ℕ} (w : Fin n → Bool) : rotWord n w = w := by
  ext i
  dsimp [rotWord]
  congr 1
  ext
  simp [Nat.add_mod_right, Nat.mod_eq_of_lt i.2]

/-- A binary word `w : Fin d → Bool` is primitive if `1 ≤ d` and `rotWord k w ≠ w` for all `0 < k < d`. -/
private def IsPrimitive {d : ℕ} (w : Fin d → Bool) : Prop :=
  1 ≤ d ∧ ∀ k : ℕ, 0 < k → k < d → rotWord k w ≠ w

private instance decIsPrimitive {d : ℕ} (w : Fin d → Bool) : Decidable (IsPrimitive w) := by
  unfold IsPrimitive
  have hiff : (∀ k : ℕ, 0 < k → k < d → rotWord k w ≠ w) ↔
      ∀ k : Fin d, 0 < k.1 → rotWord k.1 w ≠ w := by
    constructor
    · intro h k hk; exact h k.1 hk k.2
    · intro h k hk hkd; exact h ⟨k, hkd⟩ hk
  exact decidable_of_iff (1 ≤ d ∧ ∀ k : Fin d, 0 < k.1 → rotWord k.1 w ≠ w)
    (and_congr_right fun _ => hiff.symm)

/-- Total order on `Fin d → Bool` via `List.ofFn`. -/
private def wordLE {d : ℕ} (u v : Fin d → Bool) : Prop :=
  List.ofFn u ≤ List.ofFn v

private instance decWordLE {d : ℕ} (u v : Fin d → Bool) : Decidable (wordLE u v) :=
  inferInstanceAs (Decidable (List.ofFn u ≤ List.ofFn v))

/-- A Lyndon word of length `d` is a primitive binary word that is lexicographically minimal
among its `d` cyclic rotations. -/
private def IsLyndon {d : ℕ} (w : Fin d → Bool) : Prop :=
  IsPrimitive w ∧ ∀ k : Fin d, wordLE w (rotWord k.1 w)

private instance decIsLyndon {d : ℕ} (w : Fin d → Bool) : Decidable (IsLyndon w) :=
  inferInstanceAs (Decidable (IsPrimitive w ∧ ∀ k : Fin d, wordLE w (rotWord k.1 w)))

/-- Places of `ℙ¹ / 𝔽_2`: either `none` (`∞`, degree `1`) or `some ⟨d, w⟩` where `w` is a
Lyndon binary word of length `d ≥ 1`. -/
private abbrev P1Place : Type := Option (Σ d : ℕ, { w : Fin d → Bool // IsLyndon w })

private def p1Deg : P1Place → ℕ
  | none => 1
  | some ⟨d, _⟩ => d

private lemma p1Deg_pos (v : P1Place) : 1 ≤ p1Deg v := by
  cases v with
  | none => exact le_rfl
  | some p => exact p.2.2.1.1

private def p1PlacesOfDeg (n : ℕ) : Finset P1Place :=
  let lyndons : Finset P1Place :=
    (Finset.univ.filter (fun w : Fin n → Bool => IsLyndon w)).attach.map
      ⟨fun w => some ⟨n, ⟨w.1, (Finset.mem_filter.mp w.2).2⟩⟩, fun a b h => by
        injection h with h1
        have hsub : (⟨a.1, (Finset.mem_filter.mp a.2).2⟩ : { w : Fin n → Bool // IsLyndon w }) =
            ⟨b.1, (Finset.mem_filter.mp b.2).2⟩ := eq_of_heq (Sigma.mk.inj_iff.mp h1).2
        have h2 : a.1 = b.1 := congrArg (Subtype.val : { w : Fin n → Bool // IsLyndon w } → _) hsub
        exact Subtype.ext h2⟩
  if n = 1 then insert none lyndons else lyndons

private lemma mem_p1PlacesOfDeg (n : ℕ) (v : P1Place) : v ∈ p1PlacesOfDeg n ↔ p1Deg v = n := by
  unfold p1PlacesOfDeg
  split_ifs with hn
  · subst hn
    cases v with
    | none => simp [p1Deg]
    | some p =>
      rcases p with ⟨d, ⟨w, hw⟩⟩
      simp only [Finset.mem_insert, reduceCtorEq, Finset.mem_map, Finset.mem_attach,
        true_and, false_or, p1Deg]
      constructor
      · rintro ⟨⟨w', _⟩, h⟩
        injection h with h1
        exact (Sigma.mk.inj_iff.mp h1).1.symm
      · intro hd
        subst hd
        refine ⟨⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩⟩, rfl⟩
  · cases v with
    | none => simp [p1Deg, Ne.symm hn]
    | some p =>
      rcases p with ⟨d, ⟨w, hw⟩⟩
      simp only [Finset.mem_map, Finset.mem_attach, true_and, p1Deg]
      constructor
      · rintro ⟨⟨w', _⟩, h⟩
        injection h with h1
        exact (Sigma.mk.inj_iff.mp h1).1.symm
      · intro hd
        subst hd
        refine ⟨⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩⟩, rfl⟩

/-- Minimal positive period of a binary word `x : Fin n → Bool` (for `n ≥ 1`). -/
private def minPeriod {n : ℕ} (hn : 1 ≤ n) (x : Fin n → Bool) : ℕ :=
  Nat.find (⟨n, ⟨hn, rotWord_n x⟩⟩ : ∃ d : ℕ, 1 ≤ d ∧ rotWord d x = x)

private lemma minPeriod_spec {n : ℕ} (hn : 1 ≤ n) (x : Fin n → Bool) :
    1 ≤ minPeriod hn x ∧ rotWord (minPeriod hn x) x = x :=
  Nat.find_spec (⟨n, ⟨hn, rotWord_n x⟩⟩ : ∃ d : ℕ, 1 ≤ d ∧ rotWord d x = x)

private lemma minPeriod_le {n : ℕ} (hn : 1 ≤ n) (x : Fin n → Bool) {d : ℕ}
    (hd : 1 ≤ d) (hrot : rotWord d x = x) : minPeriod hn x ≤ d :=
  Nat.find_min' _ ⟨hd, hrot⟩

private lemma minPeriod_dvd {n : ℕ} (hn : 1 ≤ n) (x : Fin n → Bool) : minPeriod hn x ∣ n := by
  set d := minPeriod hn x
  have hd_pos : 1 ≤ d := (minPeriod_spec hn x).1
  have hrot_d : rotWord d x = x := (minPeriod_spec hn x).2
  have hrot_mul : ∀ q : ℕ, rotWord (q * d) x = x := by
    intro q
    induction q with
    | zero => simpa using rotWord_zero x
    | succ k ih =>
      rw [Nat.succ_mul, ← rotWord_add, hrot_d, ih]
  let r := n % d
  have hr_lt : r < d := Nat.mod_lt n hd_pos
  have hrot_r : rotWord r x = x := by
    have hdiv : n = (n / d) * d + r := by
      have hdm := Nat.div_add_mod n d
      have hcomm : d * (n / d) = (n / d) * d := mul_comm d (n / d)
      dsimp only [r]; omega
    have h1 : rotWord ((n / d) * d + r) x = x := by rw [← hdiv]; exact rotWord_n x
    have h2 : rotWord (r + (n / d) * d) x = x := by rwa [add_comm] at h1
    rw [← rotWord_add, hrot_mul] at h2
    exact h2
  by_contra hndvd
  have hr_pos : 1 ≤ r := by
    have : r ≠ 0 := fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0)
    omega
  have hle : d ≤ r := minPeriod_le hn x hr_pos hrot_r
  omega

/-- Restrict a word of length `n` with period `d ∣ n` to its first `d` entries. -/
private def restrictWord {n d : ℕ} (_hd : 1 ≤ d) (hdn : d ∣ n) (hn : 1 ≤ n) (x : Fin n → Bool) :
    Fin d → Bool :=
  fun i => x ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_dvd hn hdn)⟩

/-- Repeat a word of length `d` (`1 ≤ d`) to length `n` (`d ∣ n`). -/
private def repeatWord {d n : ℕ} (hd : 1 ≤ d) (w : Fin d → Bool) : Fin n → Bool :=
  fun i => w ⟨i.1 % d, Nat.mod_lt _ hd⟩

private lemma repeatWord_rot {d n : ℕ} (hd : 1 ≤ d) (hdn : d ∣ n) (k : ℕ) (w : Fin d → Bool) :
    rotWord k (repeatWord (n := n) hd w) = repeatWord (n := n) hd (rotWord k w) := by
  ext i
  dsimp [rotWord, repeatWord]
  congr 1
  ext
  change (i.1 + k) % n % d = (i.1 % d + k) % d
  rw [Nat.mod_mod_of_dvd (i.1 + k) hdn, Nat.add_mod, Nat.add_mod (i.1 % d) k d, Nat.mod_mod]

private lemma restrict_repeatWord {d n : ℕ} (hd : 1 ≤ d) (hdn : d ∣ n) (hn : 1 ≤ n)
    (w : Fin d → Bool) :
    restrictWord hd hdn hn (repeatWord (n := n) hd w) = w := by
  ext i
  dsimp [restrictWord, repeatWord]
  congr 1
  ext
  exact Nat.mod_eq_of_lt i.2

private lemma repeat_restrictWord {d n : ℕ} (hd : 1 ≤ d) (hdn : d ∣ n) (hn : 1 ≤ n)
    (x : Fin n → Bool) (hrot : rotWord d x = x) :
    repeatWord (n := n) hd (restrictWord hd hdn hn x) = x := by
  have hrot_mul : ∀ q : ℕ, rotWord (q * d) x = x := by
    intro q
    induction q with
    | zero => simpa using rotWord_zero x
    | succ k ih => rw [Nat.succ_mul, ← rotWord_add, hrot, ih]
  ext i
  dsimp [repeatWord, restrictWord]
  have hi_eq : i.1 = i.1 % d + (i.1 / d) * d := by
    have hdm := Nat.div_add_mod i.1 d
    have hcomm : d * (i.1 / d) = (i.1 / d) * d := mul_comm d (i.1 / d)
    omega
  have h1 := congrFun (hrot_mul (i.1 / d)) ⟨i.1 % d, lt_of_lt_of_le (Nat.mod_lt _ hd) (Nat.le_of_dvd hn hdn)⟩
  dsimp [rotWord] at h1
  have hmod : (i.1 % d + (i.1 / d) * d) % n = i.1 := by
    rw [← hi_eq]; exact Nat.mod_eq_of_lt i.2
  have hfin : (⟨(i.1 % d + (i.1 / d) * d) % n, Nat.mod_lt _ hn⟩ : Fin n) = i := Fin.ext hmod
  rw [hfin] at h1
  exact h1.symm

private lemma restrict_minPeriod_primitive {n : ℕ} (hn : 1 ≤ n) (x : Fin n → Bool) :
    IsPrimitive (restrictWord (minPeriod_spec hn x).1 (minPeriod_dvd hn x) hn x) := by
  set d := minPeriod hn x
  have hd : 1 ≤ d := (minPeriod_spec hn x).1
  have hdn : d ∣ n := minPeriod_dvd hn x
  refine ⟨hd, fun k hk hkd hEq => ?_⟩
  have hrep : repeatWord (n := n) hd (restrictWord hd hdn hn x) = x :=
    repeat_restrictWord hd hdn hn x (minPeriod_spec hn x).2
  have hrot_x : rotWord k x = x := by
    calc rotWord k x = rotWord k (repeatWord (n := n) hd (restrictWord hd hdn hn x)) := by rw [hrep]
      _ = repeatWord (n := n) hd (rotWord k (restrictWord hd hdn hn x)) := repeatWord_rot hd hdn k _
      _ = repeatWord (n := n) hd (restrictWord hd hdn hn x) := by rw [hEq]
      _ = x := hrep
  have hle : d ≤ k := minPeriod_le hn x hk hrot_x
  omega

/-- Pick the lexicographically smallest cyclic rotation of a primitive word `w : Fin d → Bool`. -/
private noncomputable def canonicalLyndon {d : ℕ} (w : Fin d → Bool) (hw : IsPrimitive w) :
    { u : Fin d → Bool // IsLyndon u ∧ ∃ k : Fin d, rotWord k.1 w = u } := by
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hw.1⟩, Finset.mem_univ _⟩
  let f : Fin d → List Bool := fun k => List.ofFn (rotWord k.1 w)
  have hex := Finset.exists_min_image Finset.univ f hne
  let k₀ : Fin d := Classical.choose hex
  have hk₀_min : ∀ j ∈ (Finset.univ : Finset (Fin d)), f k₀ ≤ f j :=
    (Classical.choose_spec hex).2
  refine ⟨rotWord k₀.1 w, ⟨⟨hw.1, ?_⟩, ?_⟩, k₀, rfl⟩
  · intro m hm hmd hEq
    rw [rotWord_add] at hEq
    have hrot_m : rotWord m w = w := by
      have h1 : rotWord (d - k₀.1) (rotWord (m + k₀.1) w) = rotWord (d - k₀.1) (rotWord k₀.1 w) :=
        congrArg (rotWord (d - k₀.1)) hEq
      rw [rotWord_add, rotWord_add] at h1
      have hadd1 : d - k₀.1 + (m + k₀.1) = m + d := by omega
      have hadd2 : d - k₀.1 + k₀.1 = d := by omega
      rw [hadd1, hadd2, rotWord_n, ← rotWord_add, rotWord_n] at h1
      exact h1
    exact hw.2 m hm hmd hrot_m
  · intro m
    dsimp [wordLE]
    rw [rotWord_add]
    let j : Fin d := ⟨(m.1 + k₀.1) % d, Nat.mod_lt _ hw.1⟩
    have hrot_eq : rotWord (m.1 + k₀.1) w = rotWord j.1 w := by
      have hdiv : m.1 + k₀.1 = j.1 + ((m.1 + k₀.1) / d) * d := by
        have := Nat.div_add_mod (m.1 + k₀.1) d; dsimp [j]; linarith [mul_comm d ((m.1 + k₀.1) / d)]
      rw [hdiv, ← rotWord_add]
      have hmul : ∀ q : ℕ, rotWord (q * d) w = w := by
        intro q; induction q with
        | zero => simpa using rotWord_zero w
        | succ t ih => rw [Nat.succ_mul, ← rotWord_add, rotWord_n, ih]
      rw [hmul]
    rw [hrot_eq]
    exact hk₀_min j (Finset.mem_univ j)

private lemma lyndon_rot_eq_iff {d : ℕ} {u v : Fin d → Bool}
    (hu : IsLyndon u) (hv : IsLyndon v) (k : ℕ) (hrot : rotWord k u = v) : u = v := by
  have hd : 1 ≤ d := hu.1.1
  let k1 : Fin d := ⟨k % d, Nat.mod_lt _ hd⟩
  have h1 : rotWord k1.1 u = v := by
    have hdiv : k = k1.1 + (k / d) * d := by
      have := Nat.div_add_mod k d; dsimp [k1]; linarith [mul_comm d (k / d)]
    rw [hdiv, ← rotWord_add] at hrot
    have hmul : ∀ q : ℕ, rotWord (q * d) u = u := by
      intro q; induction q with
      | zero => simpa using rotWord_zero u
      | succ t ih => rw [Nat.succ_mul, ← rotWord_add, rotWord_n, ih]
    rw [hmul] at hrot
    exact hrot
  let k2 : Fin d := ⟨(d - k1.1) % d, Nat.mod_lt _ hd⟩
  have h2 : rotWord k2.1 v = u := by
    rw [← h1, rotWord_add]
    have hdiv : k2.1 + k1.1 = (if k1.1 = 0 then 0 else d) := by
      dsimp [k2]; split_ifs with hk0
      · simp [hk0]
      · have : d - k1.1 < d := by omega
        rw [Nat.mod_eq_of_lt this]; omega
    rw [hdiv]; split_ifs
    · exact rotWord_zero u
    · exact rotWord_n u
  have hle1 : List.ofFn u ≤ List.ofFn v := by rw [← h1]; exact hu.2 k1
  have hle2 : List.ofFn v ≤ List.ofFn u := by rw [← h2]; exact hv.2 k2
  have heq_list : List.ofFn u = List.ofFn v := le_antisymm hle1 hle2
  exact List.ofFn_injective heq_list

private noncomputable def p1PlaceOf {n : ℕ} (x : Option (Fin n → Bool)) : P1Place :=
  match x with
  | none => none
  | some w =>
    if hn : 1 ≤ n then
      let d := minPeriod hn w
      let w' := restrictWord (minPeriod_spec hn w).1 (minPeriod_dvd hn w) hn w
      let lyn := canonicalLyndon w' (restrict_minPeriod_primitive hn w)
      some ⟨d, ⟨lyn.1, lyn.2.1⟩⟩
    else none

private lemma sigma_canonicalLyndon_eq {d₁ d₂ : ℕ} (hd : d₁ = d₂)
    (v₁ : Fin d₁ → Bool) (hv₁ : IsPrimitive v₁) (u : Fin d₂ → Bool) (hu : IsLyndon u)
    (k : ℕ) (heq : ∀ (i : Fin d₁), v₁ i = rotWord k u ⟨i.1, hd ▸ i.2⟩) :
    (⟨d₁, ⟨(canonicalLyndon v₁ hv₁).1, (canonicalLyndon v₁ hv₁).2.1⟩⟩ :
      Σ d, { w : Fin d → Bool // IsLyndon w }) = ⟨d₂, ⟨u, hu⟩⟩ := by
  subst hd
  congr 1
  apply Subtype.ext
  have hv : v₁ = rotWord k u := funext heq
  rcases (canonicalLyndon v₁ hv₁).2.2 with ⟨k2, hk2⟩
  have hk2' : rotWord (k2.1 + k) u = (canonicalLyndon v₁ hv₁).1 := by
    rw [← rotWord_add, ← hv]; exact hk2
  exact (lyndon_rot_eq_iff hu (canonicalLyndon v₁ hv₁).2.1 (k2.1 + k) hk2').symm

/-- Concrete `WeilPlaceData` witnessing `ℙ¹ / 𝔽_2` (`q = 2`, `genus = 0`). -/
noncomputable def weilPlaceDataWitness : WeilPlaceData where
  Place := P1Place
  q := 2
  hq := le_rfl
  genus := 0
  deg := p1Deg
  deg_pos := p1Deg_pos
  placesOfDeg := p1PlacesOfDeg
  mem_placesOfDeg := mem_p1PlacesOfDeg
  GeomPt := fun n => Option (Fin n → Bool)
  placeOf := @p1PlaceOf
  deg_placeOf_dvd := fun {n} x hn => by
    cases x with
    | none => exact one_dvd n
    | some w =>
      dsimp [p1PlaceOf, p1Deg]
      simp only [hn, ↓reduceDIte]
      exact minPeriod_dvd hn w
  fiber_card := fun {n} v hn hdvd => by
    cases v with
    | none =>
      have hfilt : Finset.univ.filter (fun P : Option (Fin n → Bool) => p1PlaceOf P = none) = {none} := by
        ext P
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        cases P with
        | none => simp [p1PlaceOf]
        | some w => simp [p1PlaceOf, hn]
      rw [hfilt, Finset.card_singleton]; rfl
    | some p =>
      rcases p with ⟨d, ⟨u, hu⟩⟩
      have hd : 1 ≤ d := hu.1.1
      have hdn : d ∣ n := hdvd
      let emb : Fin d ↪ Option (Fin n → Bool) :=
        ⟨fun k => some (repeatWord (n := n) hd (rotWord k.1 u)), fun k₁ k₂ hEq => by
          injection hEq with h1
          have h2 : rotWord k₁.1 u = rotWord k₂.1 u := by
            have := congrArg (restrictWord hd hdn hn) h1
            rwa [restrict_repeatWord hd hdn hn, restrict_repeatWord hd hdn hn] at this
          by_contra hne
          have hne_val : k₁.1 ≠ k₂.1 := fun h => hne (Fin.ext h)
          rcases lt_or_gt_of_ne hne_val with hlt | hgt
          · have hdiff : rotWord (k₂.1 - k₁.1) u = u := by
              have h3 := congrArg (rotWord (d - k₁.1)) h2
              rw [rotWord_add, rotWord_add] at h3
              have ha1 : d - k₁.1 + k₁.1 = d := by omega
              have ha2 : d - k₁.1 + k₂.1 = (k₂.1 - k₁.1) + d := by omega
              rw [ha1, ha2, rotWord_n, ← rotWord_add, rotWord_n] at h3
              exact h3.symm
            exact hu.1.2 (k₂.1 - k₁.1) (by omega) (by omega) hdiff
          · have hdiff : rotWord (k₁.1 - k₂.1) u = u := by
              have h3 := congrArg (rotWord (d - k₂.1)) h2
              rw [rotWord_add, rotWord_add] at h3
              have ha1 : d - k₂.1 + k₂.1 = d := by omega
              have ha2 : d - k₂.1 + k₁.1 = (k₁.1 - k₂.1) + d := by omega
              rw [ha1, ha2, rotWord_n, ← rotWord_add, rotWord_n] at h3
              exact h3
            exact hu.1.2 (k₁.1 - k₂.1) (by omega) (by omega) hdiff⟩
      have hfilt : Finset.univ.filter (fun P : Option (Fin n → Bool) =>
          p1PlaceOf P = some ⟨d, ⟨u, hu⟩⟩) = Finset.univ.map emb := by
        ext P
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        constructor
        · intro hP
          cases P with
          | none => simp [p1PlaceOf] at hP
          | some w =>
            dsimp [p1PlaceOf] at hP
            simp only [hn, ↓reduceDIte] at hP
            injection hP with hsig
            rcases Sigma.mk.inj_iff.mp hsig with ⟨hd_eq, hheq⟩
            cases hd_eq
            have hu_eq : (canonicalLyndon (restrictWord (minPeriod_spec hn w).1 (minPeriod_dvd hn w) hn w)
                (restrict_minPeriod_primitive hn w)).1 = u :=
              congrArg (Subtype.val : { v : Fin (minPeriod hn w) → Bool // IsLyndon v } → _)
                (eq_of_heq hheq)
            have hrot_u := (canonicalLyndon (restrictWord (minPeriod_spec hn w).1 (minPeriod_dvd hn w) hn w)
              (restrict_minPeriod_primitive hn w)).2.2
            rcases hrot_u with ⟨k, hk⟩
            have hk_u : rotWord k.1 (restrictWord (minPeriod_spec hn w).1 (minPeriod_dvd hn w) hn w) = u := by
              rw [← hu_eq]; exact hk
            let k' : Fin (minPeriod hn w) := ⟨(minPeriod hn w - k.1) % minPeriod hn w, Nat.mod_lt _ (minPeriod_spec hn w).1⟩
            refine ⟨k', ?_⟩
            change some (repeatWord (n := n) (minPeriod_spec hn w).1 (rotWord k'.1 u)) = some w
            congr 1
            have hrot_back : rotWord k'.1 u = restrictWord (minPeriod_spec hn w).1 (minPeriod_dvd hn w) hn w := by
              rw [← hk_u, rotWord_add]
              have hsum : k'.1 + k.1 = if k.1 = 0 then 0 else minPeriod hn w := by
                dsimp [k']; split_ifs with hk0
                · simp [hk0]
                · have hlt : minPeriod hn w - k.1 < minPeriod hn w := by omega
                  rw [Nat.mod_eq_of_lt hlt]; omega
              rw [hsum]; split_ifs
              · exact rotWord_zero _
              · exact rotWord_n _
            rw [hrot_back]
            exact repeat_restrictWord (minPeriod_spec hn w).1 (minPeriod_dvd hn w) hn w (minPeriod_spec hn w).2
        · rintro ⟨k, _, rfl⟩
          change p1PlaceOf (some (repeatWord (n := n) hd (rotWord k.1 u))) = some ⟨d, ⟨u, hu⟩⟩
          simp only [p1PlaceOf, hn, ↓reduceDIte]
          let w := repeatWord (n := n) hd (rotWord k.1 u)
          have hrot_d : rotWord d w = w := by
            dsimp [w]; rw [repeatWord_rot hd hdn d, rotWord_add, add_comm, ← rotWord_add, rotWord_n]
          have hmp : minPeriod hn w = d := by
            apply le_antisymm (minPeriod_le hn w hd hrot_d)
            by_contra hlt
            push Not at hlt
            have hm1 := (minPeriod_spec hn w).1
            have hm2 := (minPeriod_spec hn w).2
            have hres : rotWord (minPeriod hn w) (rotWord k.1 u) = rotWord k.1 u := by
              have h1 : repeatWord (n := n) hd (rotWord (minPeriod hn w) (rotWord k.1 u)) =
                  repeatWord (n := n) hd (rotWord k.1 u) := by
                rw [← repeatWord_rot hd hdn]; exact hm2
              have := congrArg (restrictWord hd hdn hn) h1
              rwa [restrict_repeatWord hd hdn hn, restrict_repeatWord hd hdn hn] at this
            rw [rotWord_add] at hres
            have hrot_m : rotWord (minPeriod hn w) u = u := by
              have h3 := congrArg (rotWord (d - k.1)) hres
              rw [rotWord_add, rotWord_add] at h3
              have ha1 : d - k.1 + (minPeriod hn w + k.1) = minPeriod hn w + d := by omega
              have ha2 : d - k.1 + k.1 = d := by omega
              rw [ha1, ha2, rotWord_n, ← rotWord_add, rotWord_n] at h3
              exact h3
            exact hu.1.2 (minPeriod hn w) hm1 hlt hrot_m
          congr 1
          refine sigma_canonicalLyndon_eq hmp
            (restrictWord (minPeriod_spec hn w).1 (minPeriod_dvd hn w) hn w)
            (restrict_minPeriod_primitive hn w) u hu k.1 (fun i => ?_)
          dsimp [restrictWord, w, repeatWord]
          congr 1
          apply Fin.ext
          simp [Nat.mod_eq_of_lt (hmp ▸ i.2 : i.1 < d)]
      rw [hfilt, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      rfl
  weil_bound := fun n _ => by
    have hcard : Fintype.card (Option (Fin n → Bool)) = 2 ^ n + 1 := by
      simp [Fintype.card_option, Fintype.card_bool, add_comm]
    rw [hcard]
    push_cast
    simp

end P1OverF2

/-- Explicit non-vacuity witness for `InterpolationContext` (genus 0, `q = 2`, `E = 0`, `DBar = ℕ`,
`D_k n = Finset.range (2^n)` for `n ≥ 1`). -/
noncomputable def interpolationContextWitness : InterpolationContext where
  q := 2
  hq := le_rfl
  genus := 0
  DBar := ℕ
  EBar := Unit
  JBar := Unit
  frobE := AddMonoidHom.id Unit
  Z := Set.univ
  Z_frob_iff := fun _ => Iff.rfl
  Z_trivial_stab := fun c _ => Subsingleton.elim c 0
  D_k := fun n => Finset.range (2 ^ n)
  D_k_cover := fun P => ⟨P + 1, Nat.succ_pos P, fun n hn hdvd => by
    have hle : P + 1 ≤ n := Nat.le_of_dvd (by omega) hdvd
    exact Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_pow_self (by norm_num : 1 < 2))
      (Nat.pow_le_pow_right (by norm_num) (by omega)))⟩
  J_k := fun _ => ⊤
  fintypeJk := fun _ => Fintype.ofFinite _
  J_k_cover := fun _ => ⟨1, le_rfl, fun _ _ _ => trivial⟩
  E_k := fun _ => ⊤
  fintypeEk := fun _ => Fintype.ofFinite _
  fintypeTorsion := fun _ => inferInstance
  frobE_maps_Ek := fun _ _ _ => trivial
  frobE_fixed_Ek1 := fun _ _ => rfl
  abel := fun _ => ()
  abel_mem_Jk := fun _ _ _ => trivial
  abel_diff_generate := fun x => ⟨[], Subsingleton.elim x _⟩
  Morphism := Unit
  evalMorph := fun _ _ => ()
  degMorph := fun _ => 0
  degMorph_nonneg := fun _ => le_rfl
  constMorph := fun _ => ()
  eval_constMorph := fun _ _ => rfl
  deg_constMorph := fun _ => rfl
  linPart := fun _ => AddMonoidHom.id Unit
  transPart := fun _ => ⟨(), trivial⟩
  morph_decomp := fun _ _ => rfl
  linPart_maps_Jk := fun _ _ _ _ => trivial
  genus_zero_const := fun _ _ _ => rfl
  psi := fun _ => ()
  approx := fun _ => ()
  approx_eventual_eq := fun _ => Filter.Eventually.of_forall fun _ => rfl
  basePointD := 0
  seq := fun j => (j + 1).factorial
  seq_div := ⟨fun j => Nat.factorial_pos (j + 1),
    by
      rw [Filter.tendsto_atTop_atTop]
      intro b; refine ⟨b, fun n hn => le_trans hn (le_trans (Nat.le_succ n) (Nat.self_le_factorial (n + 1)))⟩,
    fun d hd => by
      rw [Filter.eventually_atTop]
      exact ⟨d, fun j hj => Nat.dvd_factorial hd (by omega)⟩⟩
  eta := 1
  eta_pos := zero_lt_one
  hits := fun j => Finset.range (2 ^ (j + 1).factorial)
  hits_sub_Dk := fun _ => Finset.Subset.rfl
  hits_card := fun j => by simp
  hits_in_Z := fun _ _ _ => trivial
  ProperClosedZ := Unit
  memProperZ := fun _ _ => False
  hits_proper_little_o := fun _ δ hδ => Filter.Eventually.of_forall fun j => by
    simp only [Finset.filter_false, Finset.card_empty, Nat.cast_zero]
    positivity
  translate_proper_or_stab := fun _ => Or.inl fun _ _ => trivial
  latRank := 0
  lattice := {
    q := 2
    hq := le_rfl
    basis := LinearEquiv.ofSubsingleton _ _
    T := 0
    T_norm := fun x => by
      have hx : x = 0 := Subsingleton.elim x 0
      simp [hx]
    T_preserves_int := fun _ => ⟨0, Subsingleton.elim _ _⟩
  }
  lattice_q_eq := rfl
  homOfLat := fun _ => AddMonoidHom.id Unit
  lam_n := fun _ => 0
  lam_n_agrees_approx := fun _ _ => ⟨0, fun _ _ _ _ => rfl⟩
  diffArity := 1
  hdiffArity := le_rfl
  h_eq := 1
  h_eq_pos := zero_lt_one
  C_inv := 1
  C_inv_pos := zero_lt_one
  FuncFieldZ := ZMod 2
  powerSpec := {
    p := 2
    hp := Nat.prime_two
    charP := inferInstance
    r := 1
    hr := le_rfl
    k := ⊤
    k_fixed_q := fun x _ => by
      fin_cases x
      · exact zero_pow (by decide)
      · exact one_pow _
    inter_eq := fun _ _ => trivial
  }
  tensorStep := {
    ValidPrefix := fun _ => True
    valid_empty := trivial
    StepIdx := fun _ _ => PEmpty
    stepArity := fun _ _ α => PEmpty.elim α
    stepG := fun _ _ α => PEmpty.elim α
    stepG_indep := fun _ _ α => PEmpty.elim α
    stepC := fun _ _ α => PEmpty.elim α
    stepC_nonzero := fun _ _ α => PEmpty.elim α
    valid_snoc := fun _ _ _ _ _ => trivial
  }
  excOfValid := fun _ _ _ => ()
  bezout_inverse_morph := fun _ _ _ _ _ _ _ _ =>
    ⟨(), fun _ => trivial, by positivity, fun _ _ => rfl⟩
  jacobian_card_bound := fun _ _ => by simp
  rr_const := 1
  rr_const_pos := zero_lt_one
  rr_threshold := 1
  rr_fiber_lower := fun _ _ _ _ h => by omega
  mul_surjective_JBar := fun _ _ _ => ⟨(), rfl⟩

/-- Explicit non-vacuity witness for `ConstantDescentContext` on `(Unit, 0, P^1/F_2, seq, univ, hitY₀)`. -/
noncomputable def constantDescentContextWitness (seq : ℕ → ℕ) (hseq : DivisibleSeq seq)
    (hitY₀ : ∀ n : ℕ, weilPlaceDataWitness.GeomPt n → Prop) [∀ n, DecidablePred (hitY₀ n)]
    (hhit : ∀ n P, hitY₀ n P) :
    ConstantDescentContext Unit (0 : ProfiniteElem Unit) weilPlaceDataWitness seq
      Set.univ hitY₀ where
  seq_div := hseq
  eta := 1
  eta_pos := zero_lt_one
  ClosedLocus := Unit
  ltClosed := ⟨fun _ _ => False⟩
  wf_lt := ⟨fun a => Acc.intro a fun _ h => False.elim h⟩
  Y₀ := ()
  onLocus := fun _ => Set.univ
  onLocus_Y₀ := rfl
  onLocus_mono := fun h => False.elim h
  hitLocus := fun _ _ _ => True
  hitLocus_Y₀ := fun n P => ⟨fun _ => hhit n P, fun _ => trivial⟩
  hitLocus_mono := fun h => False.elim h
  locus_le_Y₀ := fun Y => Or.inl (Subsingleton.elim Y ())
  hits_Y₀ := fun j => by
    have hfilt : Finset.univ.filter (fun P : weilPlaceDataWitness.GeomPt (seq j) => hitY₀ (seq j) P) =
        Finset.univ := by
      ext P; simp [hhit]
    rw [hfilt, Finset.card_univ, one_mul]
    have hcard : Fintype.card (weilPlaceDataWitness.GeomPt (seq j)) = 2 ^ seq j + 1 := by
      change Fintype.card (Option (Fin (seq j) → Bool)) = 2 ^ seq j + 1
      simp [Fintype.card_option, Fintype.card_bool, add_comm]
    rw [hcard]
    simp [weilPlaceDataWitness]
  MinimalOrbitData := fun _ _ _ _ _ _ _ => Unit
  mkOrbitData := fun _ _ _ _ _ _ _ => ()
  interpCtx := fun _ => interpolationContextWitness
  cD := fun _ => 1
  cD_pos := fun _ => zero_lt_one
  nD := fun _ => 1
  Dk_card_lower := fun _ n _ => by simp [interpolationContextWitness]
  Gal := fun _ => Unit
  galActD := fun _ _ => Equiv.refl _
  galActE := fun _ _ => AddMonoidHom.id Unit
  galDelta := fun _ _ => ()
  galActE_frob := fun _ _ _ => rfl
  galDelta_frob := fun _ _ => rfl
  galActD_mem_Dk := fun _ _ _ _ => Iff.rfl
  psi_equivariant := fun _ _ _ _ => rfl
  galDiffMorph := fun _ _ _ => ()
  eval_galDiffMorph := fun _ _ _ _ => rfl
  galDiffConst := fun _ _ => 1
  galDiffConst_pos := fun _ _ => zero_lt_one
  deg_galDiffMorph := fun _ _ _ => by simp [interpolationContextWitness]
  bezout_fiber_const := fun _ _ _ _ _ _ => @Subsingleton.elim Unit _ _ _
  EK' := fun _ => Unit
  piHom := fun _ => AddMonoidHom.id Unit
  piHom_finiteIndex := fun _ => Finite.of_fintype _
  PlaceL := fun _ => Unit
  closeAtPlace := fun _ _ _ _ => True
  closeAtPlace_anti := fun _ _ _ _ _ _ h => h
  pointAbovePlace := fun _ _ => (0 : ℕ)
  descendedPoint := fun _ _ _ _ _ _ => ()
  descendedPoint_lift_in_Y := fun _ _ _ _ _ _ _ _ => trivial
  descendedPoint_local_precision := fun _ _ _ _ _ _ _ _ _ _ _ => trivial
  adelic_to_profinite_conv := fun _ _ _ m =>
    Filter.Eventually.of_forall fun _ => by
      change (mapProfinite (AddMonoidHom.id Unit) (0 : ProfiniteElem Unit)).1 m =
        ((() : Unit) : Unit ⧸ mulSubgroup Unit m)
      have h0 : (() : Unit) = 0 := rfl
      rw [h0, map_zero]; rfl

/-- Explicit non-vacuity witness for `AvoidanceContext` (`r = 0` on `ℙ¹ / 𝔽_2`). -/
noncomputable def avoidanceContextWitness : AvoidanceContext weilPlaceDataWitness 0 where
  VL := Unit
  ys := Fin.elim0
  ys_ne_zero := fun i => Fin.elim0 i
  locallyNonzero := Fin.elim0
  decLocallyNonzero := fun i => Fin.elim0 i
  hasZeroPlace := Fin.elim0
  decHasZeroPlace := fun i => Fin.elim0 i
  nonzero_everywhere_of_not_hasZero := fun i => Fin.elim0 i
  GalQuot := Unit
  NQuot := ⊤
  decMemNQuot := fun _ => isTrue trivial
  FiniteTorsion := fun i => Fin.elim0 i
  addCommGroupTors := fun i => Fin.elim0 i
  decEqTors := fun i => Fin.elim0 i
  cocycleMod := fun i => Fin.elim0 i
  ker_index_gt := fun i => Fin.elim0 i
  conj_preserves_not_ker := fun i => Fin.elim0 i
  isUnramified := fun _ => True
  frobAt := fun _ => ()
  local_zero_gives_ker := fun i => Fin.elim0 i
  geometric_chebotarev := fun _ => by
    obtain ⟨N₀, hN₀⟩ := placesOfDeg_card_lower weilPlaceDataWitness
    refine ⟨1, 1 / 2, N₀, le_rfl, by norm_num, fun n hn _ => ?_⟩
    have hfilt : (open Classical in ((weilPlaceDataWitness.placesOfDeg n).filter
        (fun w => True ∧ ∃ h : Unit, h * () * h⁻¹ = ())).card) =
        (weilPlaceDataWitness.placesOfDeg n).card := by
      have h1 : (open Classical in (weilPlaceDataWitness.placesOfDeg n).filter
          (fun w => True ∧ ∃ h : Unit, h * () * h⁻¹ = ())) =
          weilPlaceDataWitness.placesOfDeg n := by
        ext w; simp
      rw [h1]
    rw [hfilt]
    exact hN₀ n hn

/-- Explicit non-vacuity witness for `ProductCoverContext`. -/
def productCoverContextWitness : ProductCoverContext where
  Ext := Unit
  baseExt := ()
  LeExt := fun _ _ => True
  leExt_refl := fun _ => trivial
  leExt_trans := fun _ _ => trivial
  joinExt := fun _ _ => ()
  le_joinExt_left := fun _ _ => trivial
  le_joinExt_right := fun _ _ => trivial
  ClosedSub := Unit
  dim := fun _ => 0
  SubScheme := fun _ _ => True
  subScheme_refl := fun _ => trivial
  subScheme_trans := fun _ _ => trivial
  IsGeomIntegral := fun _ => True
  HasDenseTorsionTranslate := fun _ => True
  LocalVal := Unit
  memLocal := fun _ _ => True
  memLocal_of_subScheme := fun _ _ => trivial
  W := ()
  ClosedB := fun _ => Unit
  CPts := fun _ => Unit
  AbSubC := fun _ => Unit
  bcClosedB := fun _ _ => ()
  bcCPts := fun _ _ => ()
  bcAbSubC := fun _ _ => ()
  memProduct := fun _ _ _ _ => True
  productSubW := fun _ _ _ => True
  memProduct_bc := fun {_ _} _ {_ _ _ _} _ => trivial
  productSubW_bc := fun {_ _} _ {_ _ _} _ => trivial
  decompComponents := fun _ _ =>
    ⟨{()}, fun _ _ => ⟨trivial, le_rfl, trivial⟩,
     fun _ _ => ⟨(), Finset.mem_singleton_self (), trivial⟩⟩
  pink_rossler_traceless := fun _ _ _ _ => ⟨(), (), (), (), trivial, fun _ _ => trivial⟩
  rossler_creutz_exc := fun _ _ _ h => False.elim (h trivial)

private lemma profiniteElem_unit_subsingleton (a b : ProfiniteElem Unit) : a = b := by
  apply Subtype.ext
  funext m
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (a.1 m)
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (b.1 m)
  rw [← hx, ← hy, Subsingleton.elim x y]

/-- Explicit non-vacuity witness for `ClosureContext`. -/
noncomputable def closureContextWitness (seq : ℕ → ℕ) (hseq : DivisibleSeq seq)
    (hitsX : ∀ {n : ℕ}, weilPlaceDataWitness.GeomPt n → Prop) [∀ n, DecidablePred (@hitsX n)]
    (hhit : ∀ {n : ℕ} (P : weilPlaceDataWitness.GeomPt n), hitsX P) :
    ClosureContext Unit Set.univ (0 : ProfiniteElem Unit) weilPlaceDataWitness seq hitsX where
  seq_div := hseq
  misses_little_o_K := fun ε hε => Filter.Eventually.of_forall fun j => by
    have hemp : Finset.univ.filter (fun P : weilPlaceDataWitness.GeomPt (seq j) => ¬ hitsX P) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro P _; exact not_not.mpr (hhit P)
    rw [hemp, Finset.card_empty, Nat.cast_zero]
    have : (0 : ℝ) < (weilPlaceDataWitness.q : ℝ) := by simp [weilPlaceDataWitness]
    positivity
  BK := Unit
  CK := Unit
  phiB := AddMonoidHom.id Unit
  phiC := AddMonoidHom.id Unit
  rhoB := AddMonoidHom.id Unit
  rhoC := AddMonoidHom.id Unit
  mSplit := 1
  phi_comp_rho := fun _ => rfl
  prodCoverOf := fun _ _ _ _ => productCoverContextWitness
  ExtensionData := fun _ _ _ _ _ => Unit
  mkExtData := fun _ _ _ _ _ => ()
  curveL := fun _ => weilPlaceDataWitness
  constDegL := fun _ => 1
  constDegL_pos := fun _ => le_rfl
  curveL_q_eq := fun _ => by simp [weilPlaceDataWitness]
  degCoverL := fun _ => 1
  degCoverL_pos := fun _ => le_rfl
  coverMap := fun _ n Q => cast (by simp) Q
  coverMap_fiber_le := fun _ n P => by
    classical
    have hsub : (Finset.univ.filter (fun Q : weilPlaceDataWitness.GeomPt n =>
        cast (by simp) Q = P)) ⊆ {cast (by simp) P} := by
      intro Q hQ
      rw [Finset.mem_singleton]
      have h := (Finset.mem_filter.mp hQ).2
      have hcast : ∀ {α β : Type} (h : α = β) (x : α) (y : β), cast h x = y → x = cast h.symm y := by
        rintro α _ rfl x y rfl; rfl
      exact hcast _ Q P h
    exact le_trans (Finset.card_le_card hsub) (by simp)
  geomToLocal := fun {_ _ _ _ _} _ {_} _ => ()
  hitsX_pulls_back_to_W := fun {_ _ _ _ _} _ {_} _ _ => trivial
  QuotC := fun {_ _ _ _ _} _ _ => Unit
  piC := fun {_ _ _ _ _} _ _ => AddMonoidHom.id Unit
  targetC := fun {_ _ _ _ _} _ _ _ => ()
  onY := fun {_ _ _ _ _} _ _ => Set.univ
  pair_in_X := fun {_ _ _ _ _} _ _ _ _ _ _ _ _ _ => trivial
  localCZero := fun {_ _ _ _ _} _ _ _ _ => True
  localBHit := fun {_ _ _ _ _} _ _ {_} _ => True
  memProduct_splits := fun {_ _ _ _ _} _ _ _ _ {_} _ _ => ⟨trivial, trivial⟩
  badAvoidance := fun {_ _ _ _ _} _ r _ hbad => by
    cases r with
    | zero => exact ⟨avoidanceContextWitness, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    | succ k => exact False.elim (hbad 0 (profiniteElem_unit_subsingleton _ _))
  constantDescentOfPosProp := fun {_ u _ _ _} _ _ seqL _ _ hseqL _ => by
    have hu : u = 0 := profiniteElem_unit_subsingleton u 0
    subst hu
    exact constantDescentContextWitness seqL hseqL (fun _ _ => True) (fun _ _ => trivial)

/-- Explicit non-vacuity witness for `MainTheoremContext`. -/
noncomputable def mainTheoremContextWitness : MainTheoremContext where
  curve := weilPlaceDataWitness
  Tv := fun _ => Unit
  TK := Set.univ
  Xv := fun _ => Set.univ
  isClosed_Xv := fun _ => isClosed_univ
  T_BM := Set.univ
  BrClassX := PEmpty
  InvGroup := Unit
  bmSumX := fun α => PEmpty.elim α
  X_BM := Set.univ
  X_BM_eq := by ext x; simp
  bm_reciprocity := fun _ _ α => PEmpty.elim α
  bm_ortho_closed := fun α => PEmpty.elim α
  bm_restriction := Set.Subset.rfl
  ShaDivVanishes := True
  openai_divisors_thm_1_2 := trivial
  TK_sub_TBM := Set.Subset.rfl
  creutz_thm_6_4 := fun _ _ => ⟨⟨fun _ => (), trivial⟩, by simp⟩
  isCompact_closure_TK := by rw [closure_univ]; exact isCompact_univ
  AK := fun _ _ => Unit
  onX_A := fun _ _ => Set.univ
  toHat := fun _ _ _ _ => 0
  pv_prop_4_1_closure_iff := fun _ _ _ _ => by
    constructor
    · intro _; simp
    · intro _ m
      refine ⟨(), trivial, ?_⟩
      change (0 : ProfiniteElem Unit).1 m = ((() : Unit) : Unit ⧸ mulSubgroup Unit m)
      have h0 : (() : Unit) = 0 := rfl
      rw [h0]; rfl
  mkClosureCtx := fun _ _ x _ seq hseq _ =>
    closureContextWitness seq hseq (fun {n} P => x (weilPlaceDataWitness.placeOf P) ∈ Set.univ) (fun _ => trivial)

/-- Explicit non-vacuity witness for `ConstantAmbientContext`. -/
noncomputable def constantAmbientContextWitness : ConstantAmbientContext where
  toMainTheoremContext := mainTheoremContextWitness
  mkConstantDescentCtx := fun _ _ x _ seq _ hseq _ _ =>
    constantDescentContextWitness seq hseq
      (fun _ P => x (weilPlaceDataWitness.placeOf P) ∈ Set.univ) (fun _ _ => trivial)

private lemma factorial_divisibleSeq : DivisibleSeq (fun j : ℕ => (j + 1).factorial) :=
  ⟨fun j => Nat.factorial_pos (j + 1),
   by
     rw [Filter.tendsto_atTop_atTop]
     intro b
     refine ⟨b, fun n hn => le_trans hn (le_trans (Nat.le_succ n) (Nat.self_le_factorial (n + 1)))⟩,
   fun d hd => by
     rw [Filter.eventually_atTop]
     exact ⟨d, fun j hj => Nat.dvd_factorial hd (by omega)⟩⟩

/-- Combined non-vacuity theorem for `PoonenVoloch.Paper.non_vacuity_all_contexts`. -/
theorem non_vacuity_all_contexts_proof :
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
    Nonempty ConstantAmbientContext :=
  ⟨⟨weilPlaceDataWitness⟩,
   ⟨interpolationContextWitness⟩,
   ⟨Unit, inferInstance, 0, weilPlaceDataWitness, fun j => (j + 1).factorial, Set.univ,
     fun _ _ => True, inferInstance,
     ⟨constantDescentContextWitness (fun j => (j + 1).factorial) factorial_divisibleSeq
       (fun _ _ => True) (fun _ _ => trivial)⟩⟩,
   ⟨weilPlaceDataWitness, 0, ⟨avoidanceContextWitness⟩⟩,
   ⟨productCoverContextWitness⟩,
   ⟨Unit, inferInstance, inferInstance, Set.univ, 0, weilPlaceDataWitness,
     fun j => (j + 1).factorial, fun _ => True, inferInstance,
     ⟨closureContextWitness (fun j => (j + 1).factorial) factorial_divisibleSeq
       (fun _ => True) (fun _ => trivial)⟩⟩,
   ⟨mainTheoremContextWitness⟩,
   ⟨constantAmbientContextWitness⟩⟩

/-- Concrete pre-stabilizer non-vacuity witness for `Lemma21PreStabInputs (Finset (Fin 1)) {0} {0}`. -/
noncomputable def lemma21PreStabInputsWitness :
    Lemma21PreStabInputs (Finset (Fin 1)) {0} {0} where
  q := 2
  hq := le_rfl
  genus := 0
  DBar := ℕ
  EBar := Unit
  JBar := Unit
  frobE := AddMonoidHom.id Unit
  Z := Set.univ
  Z_frob_iff := fun _ => Iff.rfl
  D_k := fun n => Finset.range (2 ^ n)
  D_k_cover := fun P => ⟨P + 1, Nat.succ_pos P, fun n hn hdvd => by
    have hle : P + 1 ≤ n := Nat.le_of_dvd (by omega) hdvd
    exact Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_pow_self (by norm_num : 1 < 2))
      (Nat.pow_le_pow_right (by norm_num) (by omega)))⟩
  J_k := fun _ => ⊤
  fintypeJk := fun _ => Fintype.ofFinite _
  J_k_cover := fun _ => ⟨1, le_rfl, fun _ _ _ => trivial⟩
  E_k := fun _ => ⊤
  fintypeEk := fun _ => Fintype.ofFinite _
  fintypeTorsion := fun _ => inferInstance
  frobE_maps_Ek := fun _ _ _ => trivial
  frobE_fixed_Ek1 := fun _ _ => rfl
  abel := fun _ => ()
  abel_mem_Jk := fun _ _ _ => trivial
  abel_diff_generate := fun x => ⟨[], Subsingleton.elim x _⟩
  Morphism := Unit
  evalMorph := fun _ _ => ()
  degMorph := fun _ => 0
  degMorph_nonneg := fun _ => le_rfl
  constMorph := fun _ => ()
  eval_constMorph := fun _ _ => rfl
  deg_constMorph := fun _ => rfl
  linPart := fun _ => AddMonoidHom.id Unit
  transPart := fun _ => ⟨(), trivial⟩
  morph_decomp := fun _ _ => rfl
  linPart_maps_Jk := fun _ _ _ _ => trivial
  genus_zero_const := fun _ _ _ => rfl
  psi := fun _ => ()
  approx := fun _ => ()
  approx_eventual_eq := fun _ => Filter.Eventually.of_forall fun _ => rfl
  basePointD := 0
  seq := fun j => (j + 1).factorial
  seq_div := factorial_divisibleSeq
  eta := 1
  eta_pos := zero_lt_one
  hits := fun j => Finset.range (2 ^ (j + 1).factorial)
  hits_sub_Dk := fun _ => Finset.Subset.rfl
  hits_card := fun j => by simp
  hits_in_Z := fun _ _ _ => trivial
  ProperClosedZ := Unit
  memProperZ := fun _ _ => False
  hits_proper_little_o := fun _ δ hδ => Filter.Eventually.of_forall fun j => by
    simp only [Finset.filter_false, Finset.card_empty, Nat.cast_zero]
    positivity
  translate_proper_or_stab := fun _ => Or.inl fun _ _ => trivial
  latRank := 0
  lattice := {
    q := 2
    hq := le_rfl
    basis := LinearEquiv.ofSubsingleton _ _
    T := 0
    T_norm := fun x => by have hx : x = 0 := Subsingleton.elim x 0; simp [hx]
    T_preserves_int := fun _ => ⟨0, Subsingleton.elim _ _⟩
  }
  lattice_q_eq := rfl
  T_int := AddMonoidHom.id _
  T_int_compat := fun _ => Subsingleton.elim _ _
  homOfLat := 0
  homOfLat_frob := fun _ _ => rfl
  homOfLat_frob_pow_eq_on_Jk := fun _ _ _ _ _ => Subsingleton.elim _ _
  lam_n := fun _ => 0
  lam_n_agrees_approx := fun _ _ => ⟨0, fun _ _ _ _ => rfl⟩
  Z_nonempty := ⟨(), trivial⟩
  Z_sub := {0}
  interSub := (· ∩ ·)
  interSub_le_left := fun _ _ => Finset.inter_subset_left
  interSub_le_right := fun _ _ => Finset.inter_subset_right
  le_interSub := fun _ _ _ h1 h2 => Finset.subset_inter h1 h2
  translateSub := fun S _ => S
  origin_le_translate := fun _ _ => Finset.Subset.rfl
  stab_char := fun T h => h () trivial
  ptSub := fun _ => {0}
  ptSub_le_translate := fun _ _ _ => Finset.Subset.rfl
  ptSub_le_origin := fun c _ => Subsingleton.elim c 0
  FuncFieldZ := ZMod 2
  powerSpec := {
    p := 2
    hp := Nat.prime_two
    charP := inferInstance
    r := 1
    hr := le_rfl
    k := ⊤
    k_fixed_q := fun x _ => by
      fin_cases x
      · exact zero_pow (by decide)
      · exact one_pow _
    inter_eq := fun _ _ => trivial
  }
  power_q_eq := rfl
  WOf := fun _ => Set.univ
  diffMap_mem_WOf := fun _ _ _ => trivial
  IsNonemptyOpenIso := fun _ W0 _ => W0 = Set.univ
  isNonemptyOpenIso_sub := fun _ => Set.subset_univ _
  isNonemptyOpenIso_inv := fun _ _ _ _ => rfl
  zmt_nakayama_generic_iso := fun _ _ _ => ⟨Set.univ, fun _ => (), rfl⟩
  tensorStepOf := fun _ _ _ _ _ => {
    ValidPrefix := fun _ => True
    valid_empty := trivial
    StepIdx := fun _ _ => PEmpty
    stepArity := fun _ _ α => PEmpty.elim α
    stepG := fun _ _ α => PEmpty.elim α
    stepG_indep := fun _ _ α => PEmpty.elim α
    stepC := fun _ _ α => PEmpty.elim α
    stepC_nonzero := fun _ _ α => PEmpty.elim α
    valid_snoc := fun _ _ _ _ _ => trivial
  }
  excOfValidOf := fun _ _ _ _ _ _ _ _ _ => ()
  good_tuple_in_W0Of := fun _ _ _ _ hiso _ _ _ _ _ _ _ _ _ => by rw [hiso]; trivial
  h_eq_of := fun _ _ _ _ _ => 1
  h_eq_of_pos := fun _ _ _ _ _ => zero_lt_one
  C_inv_of := fun _ _ _ _ _ => 1
  C_inv_of_pos := fun _ _ _ _ _ => zero_lt_one
  bezout_factors_WOf := fun _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial
  extend_invFirstOf := fun _ _ _ _ _ _ _ _ => ⟨(), fun _ => trivial, by positivity, fun _ _ => rfl⟩
  jacobian_card_bound := fun _ _ => by simp
  rr_const := 1
  rr_const_pos := zero_lt_one
  rr_threshold := 1
  rr_fiber_lower := fun _ _ _ _ h => by omega
  mul_surjective_JBar := fun _ _ _ => ⟨(), rfl⟩

/-- Concrete non-vacuity witness for `Lemma21SourceInputs`. -/
noncomputable def lemma21SourceInputsWitness : Lemma21SourceInputs :=
  lemma21PreStabInputsWitness.toLemma21SourceInputs rfl

/-- Concrete non-vacuity witness for `TaylorOrbitSourceData`. -/
noncomputable def taylorOrbitSourceDataWitness :
    TaylorOrbitSourceData Unit (0 : ProfiniteElem Unit) where
  primeP := 2
  hp := Nat.prime_two
  PlaceL := Unit
  BLoc := fun _ => Unit
  locEval := fun _ => AddMonoidHom.id Unit
  uLoc := fun _ => ()
  uLoc_congr := fun _ _ _ _ => ⟨(), Subsingleton.elim _ _⟩
  BRh := fun _ _ => Unit
  tauH := fun _ _ => AddMonoidHom.id Unit
  inclH := fun _ _ => AddMonoidHom.id Unit
  frob_kills_taylor_ker := fun _ => ⟨0, fun _ _ => rfl⟩
  BRhGlobal := fun _ => Unit
  evalRhAt := fun _ _ => AddMonoidHom.id Unit
  tauGlobal := fun _ => AddMonoidHom.id Unit
  inclGlobal := fun _ => AddMonoidHom.id Unit
  evalRhAt_tauGlobal := fun _ _ _ => rfl
  evalRhAt_inclGlobal := fun _ _ _ => rfl
  IsZeroModT := fun _ _ => True
  tau_sub_incl_zeroModT := fun _ _ => trivial
  SubSchemeRh := fun _ => Unit
  Y_baseRh := fun _ => ()
  Y_tauRh := fun _ => ()
  transSubRh := fun _ _ _ => ()
  transSubRh_add := fun _ _ _ _ => rfl
  transSubRh_zero := fun _ _ => rfl
  SubRh := fun _ _ _ => True
  HitPlace := Set.univ
  memSubRh := fun _ _ _ _ => True
  hit_tau_mem_Y_tauRh := fun _ _ _ => trivial
  mem_transSubRh := fun _ _ _ _ _ _ => trivial
  density_inclusion_Rh := fun _ _ _ => trivial
  flat_nakayama_eq_Rh := fun _ _ _ _ => rfl
  ELoc := fun _ => Unit
  ERh := fun _ _ => Unit
  piLoc := fun _ => AddMonoidHom.id Unit
  piRh := fun _ _ => AddMonoidHom.id Unit
  tauE := fun _ _ => AddMonoidHom.id Unit
  inclE := fun _ _ => AddMonoidHom.id Unit
  pi_comm_tau := fun _ _ _ => rfl
  pi_comm_incl := fun _ _ _ => rfl
  bLoc := fun _ => ()
  ClosedSubHilbRh := fun _ => Unit
  orbitImageRh := fun _ _ => ()
  orbitImageRh_trans := fun _ _ _ => rfl
  CoeffL := ℤ
  CoeffRh := fun _ => ℤ
  tauCoeff := fun _ => RingHom.id ℤ
  inclCoeff := fun _ => RingHom.id ℤ
  IsConstCoeff := fun _ => True
  laurent_fixed_const := fun _ _ => trivial
  RrefDeg := Unit
  rrefRows := fun _ => 2
  rrefCols := fun _ => 3
  rrefMat := fun _ => ![![1, 0, 5], ![0, 1, -3]]
  rrefPiv := fun _ => ![0, 1]
  rref_is_pivot := fun _ i j => by
    fin_cases i <;> fin_cases j <;> decide
  rref_same_row_space := fun _ _ _ =>
    ⟨fun i j => if i = j then 1 else 0, fun i c => by
      fin_cases i <;> fin_cases c <;> decide⟩
  HilbPtRh := fun _ => Unit
  hilbPtRh := fun _ _ => ()
  hilbTransRh := fun _ _ _ => ()
  hilbPtRh_trans := fun _ _ _ => rfl
  hilbTransRh_zero := fun _ _ => rfl
  hilbTransRh_add := fun _ _ _ _ => rfl
  ClosedSubB0 := Finset (Fin 1)
  ClosedSubE := Finset (Fin 1)
  preimagePi := id
  preimagePi_inj := Function.injective_id
  stabB0_U := {0}
  stabE_Z := {0}
  originE := {0}
  preimage_originE := rfl
  preimage_stabE_Z := rfl
  orbit_descent_coord := fun _ =>
    ⟨fun _ _ _ => (), fun _ _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
  Gal := Unit
  galPlace := fun _ => Equiv.refl _
  galPlace_inv := fun _ _ => rfl
  galBLoc := fun _ _ => AddMonoidHom.id Unit
  uLoc_gal_inv := fun _ _ => rfl
  ClosedSubBL := Unit
  Y_subL := ()
  LeSubBL := fun _ _ => True
  leSubBL_antisymm := fun _ _ => Subsingleton.elim _ _
  interSubBL := fun _ _ => ()
  interSubBL_le_left := fun _ _ => trivial
  interSubBL_le_right := fun _ _ => trivial
  memSubBL := fun _ _ _ => True
  mem_interSubBL := fun _ _ => trivial
  galSubY := fun _ _ => ()
  galSubY_inv := fun _ _ => rfl
  galSubY_mono := fun _ => trivial
  galSubY_mem := fun _ _ _ _ _ => trivial
  density_Y_of_all_uLoc := fun _ _ => trivial

/-- Concrete non-vacuity witness for `Prop31SourceInputs`. -/
noncomputable def prop31SourceInputsWitness (seq : ℕ → ℕ) (hseq : DivisibleSeq seq)
    (hitY₀ : ∀ n : ℕ, weilPlaceDataWitness.GeomPt n → Prop) [∀ n, DecidablePred (hitY₀ n)]
    (hhit : ∀ n P, hitY₀ n P) :
    Prop31SourceInputs Unit (0 : ProfiniteElem Unit) weilPlaceDataWitness seq Set.univ hitY₀ where
  seq_div := hseq
  eta := 1
  eta_pos := zero_lt_one
  ClosedLocus := Unit
  ltClosed := ⟨fun _ _ => False⟩
  wf_lt := ⟨fun a => Acc.intro a fun _ h => False.elim h⟩
  Y₀ := ()
  onLocus := fun _ => Set.univ
  onLocus_Y₀ := rfl
  onLocus_mono := fun h => False.elim h
  hitLocus := fun _ _ _ => True
  hitLocus_Y₀ := fun n P => ⟨fun _ => hhit n P, fun _ => trivial⟩
  hitLocus_mono := fun h => False.elim h
  locus_le_Y₀ := fun Y => Or.inl (Subsingleton.elim Y ())
  hits_Y₀ := fun j => by
    have hfilt : Finset.univ.filter (fun P : weilPlaceDataWitness.GeomPt (seq j) => hitY₀ (seq j) P) =
        Finset.univ := by ext P; simp [hhit]
    rw [hfilt, Finset.card_univ, one_mul]
    have hcard : Fintype.card (weilPlaceDataWitness.GeomPt (seq j)) = 2 ^ seq j + 1 := by
      change Fintype.card (Option (Fin (seq j) → Bool)) = 2 ^ seq j + 1
      simp [Fintype.card_option, Fintype.card_bool, add_comm]
    rw [hcard]
    simp [weilPlaceDataWitness]
  MinimalOrbitData := fun _ _ _ _ _ _ _ => Unit
  mkOrbitData := fun _ _ _ _ _ _ _ => ()
  taylorData := fun _ => taylorOrbitSourceDataWitness
  fintypeGal := fun _ => (inferInstance : Fintype Unit)
  interpPre := fun _ => lemma21PreStabInputsWitness
  frobE_surj := fun _ => Function.surjective_id
  cD := fun _ => 1
  cD_pos := fun _ => zero_lt_one
  nD := fun _ => 1
  Dk_card_lower := fun _ n _ => by simp [lemma21PreStabInputsWitness]
  placeOfD := fun _ _ => ()
  placeOfD_surj := fun _ w => ⟨(0 : ℕ), Subsingleton.elim () w⟩
  evalConstP := fun _ _ => 0
  psi_eq_evalConstP := fun _ _ _ => rfl
  memY_of_pi_sub_b_in_Z := fun _ _ _ _ => trivial
  mkDescendedGalois := fun _ _ => {
    galELoc := fun _ _ => AddMonoidHom.id Unit
    pi_comm_galBLoc := fun _ _ _ => rfl
    galELoc_preserves_const := fun _ _ _ _ _ => rfl
    galActD := fun _ => Equiv.refl _
    galActE := fun _ => AddMonoidHom.id Unit
    galActE_surj := fun _ => Function.surjective_id
    galDelta := fun _ => ()
    galActE_frob := fun _ _ => rfl
    gal_transporter := fun _ _ => Iff.rfl
    galActD_mem_Dk := fun _ _ _ => Iff.rfl
    placeOfD_gal := fun _ _ => rfl
    evalConstP_gal := fun _ _ _ => rfl
    galDelta_eq_evalConstP := fun _ _ _ => rfl
    galDiffMorph := fun _ _ => ()
    eval_galDiffMorph := fun _ _ _ => rfl
    galDiffConst := fun _ => 1
    galDiffConst_pos := fun _ => zero_lt_one
    deg_galDiffMorph := fun _ _ => by simp [lemma21PreStabInputsWitness]
    bezout_fiber_const := fun _ _ _ _ _ => @Subsingleton.elim Unit _ _ _
    EK' := Unit
    piHom := AddMonoidHom.id Unit
    piHom_finiteIndex := Finite.of_fintype _
    PlaceL := Unit
    closeAtPlace := fun _ _ _ => True
    closeAtPlace_anti := fun _ _ _ _ _ h => h
    pointAbovePlace := fun _ => (0 : ℕ)
    descendedPoint := fun _ _ _ _ _ => ()
    descendedPoint_lift_in_Y := fun _ _ _ _ _ _ _ => trivial
    psi_frob_pow_fixed_Dk := fun _ _ _ _ => rfl
    frob_power_local_precision := fun _ _ _ _ _ _ _ => trivial
    adelic_to_profinite_conv := fun _ _ m =>
      Filter.Eventually.of_forall fun _ => by
        change (mapProfinite (AddMonoidHom.id Unit) (0 : ProfiniteElem Unit)).1 m =
          ((() : Unit) : Unit ⧸ mulSubgroup Unit m)
        have h0 : (() : Unit) = 0 := rfl
        rw [h0, map_zero]; rfl
  }

/-- Concrete non-vacuity witness for `Lemma42SourceInputs` (`r = 0` on `ℙ¹ / 𝔽_2`). -/
noncomputable def lemma42SourceInputsWitness : Lemma42SourceInputs weilPlaceDataWitness 0 where
  VL := Unit
  ys := Fin.elim0
  ys_ne_zero := fun i => Fin.elim0 i
  Vsep := Unit
  iotaV := AddMonoidHom.id Unit
  iotaV_inj := Function.injective_id
  GalL := Unit
  actGL := fun _ => AddMonoidHom.id Unit
  actGL_one := fun _ => rfl
  actGL_mul := fun _ _ _ => rfl
  fixed_eq_VL := fun x => ⟨fun _ => ⟨x, rfl⟩, fun _ _ => rfl⟩
  locallyNonzero := Fin.elim0
  decLocallyNonzero := fun i => Fin.elim0 i
  hasZeroPlace := Fin.elim0
  decHasZeroPlace := fun i => Fin.elim0 i
  nonzero_everywhere_of_not_hasZero := fun i => Fin.elim0 i
  ell := fun i => Fin.elim0 i
  ell_prime := fun i => Fin.elim0 i
  Ra := fun i => Fin.elim0 i
  Sa := fun i => Fin.elim0 i
  Ra_step := fun i => Fin.elim0 i
  Ra_compat_ys := fun i => Fin.elim0 i
  ys_ell_inf_order := fun i => Fin.elim0 i
  za := fun i => Fin.elim0 i
  za_pow := fun i => Fin.elim0 i
  za_step := fun i => Fin.elim0 i
  Dw := fun _ => ⊤
  local_zero_divisions := fun i => Fin.elim0 i
  G_geom := ⊤
  comm_in_G_geom := fun _ _ => trivial
  N_indiv := fun i => Fin.elim0 i
  N_indiv_triv_tate := fun i => Fin.elim0 i
  N_all := ⊤
  N_all_eq_inter := fun _ => ⟨fun _ i => Fin.elim0 i, fun _ => trivial⟩
  pro_other_prime_sub := fun i => Fin.elim0 i
  tate_invariants_zero := fun i => Fin.elim0 i
  creutz_3_9_indiv := fun i => Fin.elim0 i
  finiteQuotientOfLevels := fun _ => {
    GalQuot := Unit
    qMap := MonoidHom.id Unit
    qMap_surj := Function.surjective_id
    isUnramified := fun _ => True
    frobGL := fun _ => ()
    frobGL_mem_Dw := fun _ _ => trivial
    factors_levels := fun i => Fin.elim0 i
    geometric_chebotarev := fun _ => by
      obtain ⟨N₀, hN₀⟩ := placesOfDeg_card_lower weilPlaceDataWitness
      refine ⟨1, 1 / 2, N₀, le_rfl, by norm_num, fun n hn _ => ?_⟩
      have hfilt : (open Classical in (weilPlaceDataWitness.placesOfDeg n).filter
          (fun _ => True ∧ ∃ h : Unit, h * (1 : Unit) * h⁻¹ = ())) =
          weilPlaceDataWitness.placesOfDeg n := by
        ext v; simp
      have hcard_eq : (open Classical in ((weilPlaceDataWitness.placesOfDeg n).filter
          (fun _ => True ∧ ∃ h : Unit, h * (1 : Unit) * h⁻¹ = ())).card) =
          (weilPlaceDataWitness.placesOfDeg n).card := congrArg Finset.card hfilt
      exact le_trans (hN₀ n hn) (by exact_mod_cast le_of_eq hcard_eq.symm)
  }

/-- Concrete non-vacuity witness for `Lemma43SourceInputs`, with **INFINITE**
`QuotCVal := fun _ _ => ℤ` (proving `traceless_hom_zero` does NOT force a singleton!). -/
noncomputable def lemma43SourceInputsWitness : Lemma43SourceInputs where
  Ext := Unit
  baseExt := ()
  LeExt := fun _ _ => True
  leExt_refl := fun _ => trivial
  leExt_trans := fun _ _ => trivial
  joinExt := fun _ _ => ()
  le_joinExt_left := fun _ _ => trivial
  le_joinExt_right := fun _ _ => trivial
  ClosedSub := Unit
  dim := fun _ => 0
  SubScheme := fun _ _ => True
  subScheme_refl := fun _ => trivial
  subScheme_trans := fun _ _ => trivial
  IsGeomIntegral := fun _ => True
  HasDenseTorsionTranslate := fun _ => True
  LocalVal := Unit
  memLocal := fun _ _ => True
  memLocal_of_subScheme := fun _ h => h
  W := ()
  ClosedB := fun _ => Unit
  CPts := fun _ => Unit
  AbSubC := fun _ => Unit
  bcClosedB := fun _ _ => ()
  bcCPts := fun _ _ => ()
  bcAbSubC := fun _ _ => ()
  memProduct := fun _ _ _ _ => True
  productSubW := fun _ _ _ => True
  memProduct_bc := fun {_ _} _ {_ _ _ _} h => h
  productSubW_bc := fun {_ _} _ {_ _ _} h => h
  decompComponents := fun _ _ => ⟨{()}, fun _ _ => ⟨trivial, le_rfl, trivial⟩,
    fun _ _ => ⟨(), Finset.mem_singleton_self (), trivial⟩⟩
  GeomPt := ℤ
  memGeom := fun _ _ => True
  memGeom_of_subScheme := fun _ h => h
  IsConstAb := fun _ _ _ => True
  QuotCVal := fun _ _ => ℤ
  IsAlgHom := fun _ _ _ _ φ => φ = 0
  geomBIn := fun _ _ => True
  geomCProj := fun _ _ => 0
  locBIn := fun _ _ => True
  locCProj := fun _ _ => 0
  evalCPt := fun _ _ => 0
  memProduct_of_coords := fun _ _ => trivial
  productSubW_of_geom_sub_W := fun _ => trivial
  pink_rossler_3_6_b := fun _ _ _ _ =>
    ⟨(), (), (), (), ℤ, inferInstance, trivial, Set.univ, 0, fun _ _ => True, rfl,
      fun _ => ⟨fun _ => ⟨0, trivial, trivial⟩, fun _ => trivial⟩,
      fun _ => ⟨fun _ => ⟨0, trivial, trivial, rfl⟩, fun _ => trivial⟩,
      fun _ _ => ⟨trivial, 0, trivial, rfl⟩⟩
  traceless_hom_zero := fun _ _ _ _ _ φ hφ m => by rw [hφ]; rfl
  primeP := 2
  hp := Nat.prime_two
  PL := Unit
  uv := 0
  excBack := fun _ _ _ => ()
  rossler_prop_3_1 := fun _ _ _ hnot => False.elim (hnot trivial)
  creutz_cor_5_4 := fun _ _ _ _ _ _ => trivial

/-- Concrete NON-DEGENERATE `dimA = 2` non-vacuity witness for `MilneAVSplitSourceInputs`:
`AbSubA = Finset (Fin 2)` with `dimSub = card`, `ConstHomToA = Fin 1` with `imConst 0 = {0}`
(dim 1), `GalK = Unit`, and Poincaré complement `C = {0, 1} \ V`, so on `F_max = [0]`
(`V_max = {0}`, `C = {1}`), actual tracelessness `∀ f, {0} ⊆ C → 1 = 0` holds! -/
noncomputable def milneAVSplitSourceInputsWitness : MilneAVSplitSourceInputs Unit where
  AbSubA := Finset (Fin 2)
  dimA := 2
  dimSub := Finset.card
  dimSub_le := fun V => le_trans (Finset.card_le_univ V) (by simp)
  zeroSub := ∅
  dim_zeroSub := Finset.card_empty
  LeSub := (· ⊆ ·)
  leSub_refl := fun _ => Finset.Subset.rfl
  leSub_zero := fun _ => Finset.empty_subset _
  sumSub := (· ∪ ·)
  sumSub_comm := Finset.union_comm
  le_sumSub_left := fun _ _ => Finset.subset_union_left
  le_sumSub_right := fun _ _ => Finset.subset_union_right
  leSub_sum_of_le := fun h1 h2 => Finset.union_subset h1 h2
  eq_of_leSub_of_dim_eq := fun hle heq => Finset.eq_of_subset_of_card_le hle (le_of_eq heq.symm)
  dim_sum_gt_of_not_le := fun V W hnot => by
    have hss : V ⊂ V ∪ W := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, fun heq => hnot ?_⟩
      intro x hx
      rw [heq]
      exact Finset.mem_union_right V hx
    exact Finset.card_lt_card hss
  FiniteInter := Disjoint
  not_le_of_finiteInter := fun hdisj hWC hpos hWV => by
    obtain ⟨x, hxW⟩ := Finset.card_pos.mp hpos
    exact Finset.disjoint_left.mp hdisj (hWV hxW) (hWC hxW)
  ConstHomToA := Fin 1
  imConst := fun _ => ({0} : Finset (Fin 2))
  GalK := Unit
  galActSub := fun _ V => V
  galActConst := fun _ f => f
  imConst_gal := fun _ _ => rfl
  galActSub_zero := fun _ => rfl
  galActSub_sum := fun _ _ _ => rfl
  galActSub_dim := fun _ _ => rfl
  BKOf := fun _ _ => Unit
  phiBOf := fun _ _ => AddMonoidHom.id Unit
  IsSurjToA := fun _ _ _ => True
  IsIsogenyToA := fun _ _ _ => True
  poincare_complement_A := fun F _ =>
    let V := F.foldr (fun (_ : Fin 1) acc => ({0} : Finset (Fin 2)) ∪ acc) ∅
    let C := Finset.univ \ V
    ⟨C, Unit, inferInstance, inferInstance, AddMonoidHom.id Unit,
      disjoint_sdiff_self_right, trivial⟩
  poincare_complement_ker := fun _ _ _ _ => ⟨Unit, inferInstance, 0, trivial⟩
  milne_av_isogeny_inversion := fun _ _ _ _ => ⟨1, 0, fun _ => rfl⟩

/-- Concrete non-vacuity witness for `SourceClosureInputs`. -/
noncomputable def sourceClosureInputsWitness (seq : ℕ → ℕ) (hseq : DivisibleSeq seq)
    (hitsX : ∀ {n : ℕ}, weilPlaceDataWitness.GeomPt n → Prop) [∀ n, DecidablePred (@hitsX n)]
    (hhit : ∀ {n : ℕ} (P : weilPlaceDataWitness.GeomPt n), hitsX P) :
    SourceClosureInputs Unit Set.univ (0 : ProfiniteElem Unit) weilPlaceDataWitness seq hitsX where
  seq_div := hseq
  misses_little_o_K := fun ε hε => Filter.Eventually.of_forall fun j => by
    have hemp : Finset.univ.filter (fun P : weilPlaceDataWitness.GeomPt (seq j) => ¬ hitsX P) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro P _; exact not_not.mpr (hhit P)
    rw [hemp, Finset.card_empty, Nat.cast_zero]
    have hq : (0 : ℝ) < (weilPlaceDataWitness.q : ℝ) := by norm_num [weilPlaceDataWitness]
    positivity
  milneSplit := milneAVSplitSourceInputsWitness
  prodCoverSources := fun _ _ _ _ _ => lemma43SourceInputsWitness
  ExtensionData := fun _ _ _ _ _ => Unit
  mkExtData := fun _ _ _ _ _ => ()
  curveL := fun _ => weilPlaceDataWitness
  constDegL := fun _ => 1
  constDegL_pos := fun _ => le_rfl
  curveL_q_eq := fun _ => by simp [weilPlaceDataWitness]
  degCoverL := fun _ => 1
  degCoverL_pos := fun _ => le_rfl
  coverMap := fun _ n Q => cast (by simp) Q
  coverMap_fiber_le := fun _ n P => by
    classical
    have hsub : (Finset.univ.filter (fun Q : weilPlaceDataWitness.GeomPt n =>
        cast (by simp) Q = P)) ⊆ {cast (by simp) P} := by
      intro Q hQ
      rw [Finset.mem_singleton]
      have h := (Finset.mem_filter.mp hQ).2
      have hcast : ∀ {α β : Type} (h : α = β) (x : α) (y : β), cast h x = y → x = cast h.symm y := by
        rintro α _ rfl x y rfl; rfl
      exact hcast _ Q P h
    exact le_trans (Finset.card_le_card hsub) (by simp)
  geomToLocal := fun {_ _ _ _ _} _ {_} _ => ()
  hitsX_pulls_back_to_W := fun {_ _ _ _ _} _ {_} _ _ => trivial
  QuotC := fun {_ _ _ _ _} _ _ => Unit
  piC := fun {_ _ _ _ _} _ _ => 0
  targetC := fun {_ _ _ _ _} _ _ _ => ()
  onY := fun {_ _ _ _ _} _ _ => Set.univ
  pair_in_X := fun {_ _ _ _ _} _ _ _ _ _ _ _ _ _ => trivial
  localCZero := fun {_ _ _ _ _} _ _ _ _ => True
  localBHit := fun {_ _ _ _ _} _ _ {_} _ => True
  memProduct_splits := fun {_ _ _ _ _} _ _ _ _ {_} _ _ => ⟨trivial, trivial⟩
  badAvoidanceSources := fun {_ _ _ _ _} _ r _ _ _ hbad => by
    cases r with
    | zero => exact ⟨lemma42SourceInputsWitness, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    | succ k => exact False.elim (hbad 0 (profiniteElem_unit_subsingleton _ _))
  constantDescentSources := fun {_ u _ _ _} _ _ seqL _ _ hseqL _ => by
    have hBK : (buildSplitFromMilneAV milneAVSplitSourceInputsWitness).BK = Unit := rfl
    have hu : u = 0 := profiniteElem_unit_subsingleton u 0
    subst hu
    exact prop31SourceInputsWitness seqL hseqL (fun _ _ => True) (fun _ _ => trivial)

/-- Concrete non-vacuity witness for `SourceMainTheoremContext`. -/
noncomputable def sourceMainTheoremContextWitness : SourceMainTheoremContext where
  curve := weilPlaceDataWitness
  Tv := fun _ => Unit
  TK := Set.univ
  Xv := fun _ => Set.univ
  isClosed_Xv := fun _ => isClosed_univ
  T_BM := Set.univ
  BrClassX := PEmpty
  InvGroup := Unit
  bmSumX := fun α => PEmpty.elim α
  X_BM := Set.univ
  X_BM_eq := by ext x; simp
  bm_reciprocity := fun _ _ α => PEmpty.elim α
  bm_ortho_closed := fun α => PEmpty.elim α
  bm_restriction := fun _ _ => ⟨fun _ => trivial, trivial⟩
  ShaDivVanishes := True
  openai_divisors_thm_1_2 := trivial
  TK_sub_TBM := Set.Subset.rfl
  creutz_thm_6_4 := fun _ _ => ⟨⟨fun _ => (), trivial⟩, by simp⟩
  isCompact_closure_TK := by rw [closure_univ]; exact isCompact_univ
  AK := fun _ _ => Unit
  onX_A := fun _ _ => Set.univ
  toHat := fun _ _ _ _ => 0
  pv_prop_4_1_closure_iff := fun _ _ _ _ => by
    constructor
    · intro _; simp
    · intro _ m
      refine ⟨(), trivial, ?_⟩
      change (0 : ProfiniteElem Unit).1 m = ((() : Unit) : Unit ⧸ mulSubgroup Unit m)
      have h0 : (() : Unit) = 0 := rfl
      rw [h0]; rfl
  mkClosureSources := fun _ _ x _ seq hseq _ =>
    sourceClosureInputsWitness seq hseq
      (fun {n} P => x (weilPlaceDataWitness.placeOf P) ∈ Set.univ) (fun _ => trivial)

/-- Concrete non-vacuity witness for `SourceConstantAmbientContext`. -/
noncomputable def sourceConstantAmbientContextWitness : SourceConstantAmbientContext where
  toSourceMainTheoremContext := sourceMainTheoremContextWitness
  mkConstantDescentSources := fun _ _ x _ seq _ hseq _ _ =>
    prop31SourceInputsWitness seq hseq
      (fun _ P => x (weilPlaceDataWitness.placeOf P) ∈ Set.univ) (fun _ _ => trivial)

/-- Combined non-vacuity witness for ALL 9 source-level input bundles in `Defs/SourcePrimitives.lean`
(including countably infinite `M = ℤ` & `QuotCVal = ℤ` in `Lemma43SourceInputs` and non-degenerate
`dimA = 2` `MilneAVSplitSourceInputs`!). -/
theorem non_vacuity_source_inputs_proof :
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
    Nonempty SourceConstantAmbientContext :=
  ⟨⟨lemma21SourceInputsWitness⟩,
   ⟨Unit, inferInstance, 0, ⟨taylorOrbitSourceDataWitness⟩⟩,
   ⟨Unit, inferInstance, 0, weilPlaceDataWitness, fun j => (j + 1).factorial, Set.univ,
     fun _ _ => True, inferInstance,
     ⟨prop31SourceInputsWitness (fun j => (j + 1).factorial) factorial_divisibleSeq
       (fun _ _ => True) (fun _ _ => trivial)⟩⟩,
   ⟨weilPlaceDataWitness, 0, ⟨lemma42SourceInputsWitness⟩⟩,
   ⟨lemma43SourceInputsWitness, (), (), trivial, Int.infinite⟩,
   ⟨Unit, inferInstance, milneAVSplitSourceInputsWitness, le_rfl⟩,
   ⟨Unit, inferInstance, inferInstance, Set.univ, 0, weilPlaceDataWitness,
     fun j => (j + 1).factorial, fun _ => True, inferInstance,
     ⟨sourceClosureInputsWitness (fun j => (j + 1).factorial) factorial_divisibleSeq
       (fun _ => True) (fun _ => trivial)⟩⟩,
   ⟨sourceMainTheoremContextWitness⟩,
   ⟨sourceConstantAmbientContextWitness⟩⟩

end PoonenVoloch.Proofs
