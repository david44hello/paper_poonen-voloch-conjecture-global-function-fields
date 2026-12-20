-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Data.PNat.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Profinite Completions of Abelian Groups

Concrete construction of the profinite completion `\widehat{M} = \varprojlim_m M / mM`
of an additive abelian group `M` over divisibility, together with its canonical map
`toProfinite`, functoriality `mapProfinite`, and congruence predicate `congrMod`.

Used in Section 3 (finite-index lifting) and Section 4 (residual finiteness and
exactness of profinite completion for finitely generated abelian groups).
-/

@[expose] public section

namespace PoonenVoloch

/-- The subgroup `m M = { m • x | x ∈ M }` of an additive commutative group `M`. -/
def mulSubgroup (M : Type*) [AddCommGroup M] (m : ℕ) : AddSubgroup M :=
  (nsmulAddMonoidHom m : M →+ M).range

private lemma mulSubgroup_anti_dvd {M : Type*} [AddCommGroup M] {m n : ℕ} (hmn : m ∣ n) :
    mulSubgroup M n ≤ mulSubgroup M m := by
  rintro x ⟨w, hw⟩
  rcases hmn with ⟨k, hk⟩
  refine ⟨k • w, ?_⟩
  change m • (k • w) = x
  rw [← mul_nsmul', ← hk]
  exact hw

/-- Compatibility condition for a system `(x_m)_{m ∈ ℕ+}` in `∏_{m : ℕ+} M / mM`:
whenever `m | n`, reducing a representative of `x_n` modulo `mM` yields `x_m`. -/
def IsCompatibleSystem {M : Type*} [AddCommGroup M]
    (x : ∀ m : ℕ+, M ⧸ mulSubgroup M m) : Prop :=
  ∀ (m n : ℕ+), (m : ℕ) ∣ (n : ℕ) →
    ∀ a : M, (a : M ⧸ mulSubgroup M n) = x n → (a : M ⧸ mulSubgroup M m) = x m

/-- The additive subgroup of compatible families in `∏_{m : ℕ+} M / mM`. -/
def profiniteSubgroup (M : Type*) [AddCommGroup M] :
    AddSubgroup (∀ m : ℕ+, M ⧸ mulSubgroup M m) where
  carrier := { x | IsCompatibleSystem x }
  zero_mem' m n hmn a ha := by
    have h0 : (a : M ⧸ mulSubgroup M n) = ((0 : M) : M ⧸ mulSubgroup M n) := ha
    have hsub : -a + 0 ∈ mulSubgroup M n := QuotientAddGroup.eq.mp h0
    have hsub_m : -a + 0 ∈ mulSubgroup M m := mulSubgroup_anti_dvd hmn hsub
    exact QuotientAddGroup.eq.mpr hsub_m
  add_mem' {x y} hx hy m n hmn a ha := by
    obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective (x n)
    obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective (y n)
    have hbc : ((b + c : M) : M ⧸ mulSubgroup M n) = (a : M ⧸ mulSubgroup M n) := by
      calc ((b + c : M) : M ⧸ mulSubgroup M n)
          = (b : M ⧸ mulSubgroup M n) + (c : M ⧸ mulSubgroup M n) := rfl
        _ = x n + y n := by rw [hb, hc]
        _ = (x + y) n := rfl
        _ = (a : M ⧸ mulSubgroup M n) := ha.symm
    have hsub : -(b + c) + a ∈ mulSubgroup M n := QuotientAddGroup.eq.mp hbc
    have heq_m : ((b + c : M) : M ⧸ mulSubgroup M m) = (a : M ⧸ mulSubgroup M m) :=
      QuotientAddGroup.eq.mpr (mulSubgroup_anti_dvd hmn hsub)
    calc (a : M ⧸ mulSubgroup M m) = ((b + c : M) : M ⧸ mulSubgroup M m) := heq_m.symm
      _ = (b : M ⧸ mulSubgroup M m) + (c : M ⧸ mulSubgroup M m) := rfl
      _ = x m + y m := by rw [hx m n hmn b hb, hy m n hmn c hc]
      _ = (x + y) m := rfl
  neg_mem' {x} hx m n hmn a ha := by
    have hna : ((-a : M) : M ⧸ mulSubgroup M n) = x n := by
      calc ((-a : M) : M ⧸ mulSubgroup M n) = -(a : M ⧸ mulSubgroup M n) := rfl
        _ = -((-x) n) := by rw [ha]
        _ = -(-(x n)) := rfl
        _ = x n := neg_neg (x n)
    have hm : -(a : M ⧸ mulSubgroup M m) = x m := hx m n hmn (-a) hna
    calc (a : M ⧸ mulSubgroup M m) = -(-(a : M ⧸ mulSubgroup M m)) := (neg_neg _).symm
      _ = -(x m) := congrArg Neg.neg hm
      _ = (-x) m := rfl

/-- An element of the profinite completion `\widehat{M} = \varprojlim_m M / mM`. -/
abbrev ProfiniteElem (M : Type*) [AddCommGroup M] : Type _ :=
  profiniteSubgroup M

/-- Diagonal embedding `M →+ \widehat{M}`. -/
def toProfinite {M : Type*} [AddCommGroup M] : M →+ ProfiniteElem M where
  toFun a := ⟨fun m => (a : M ⧸ mulSubgroup M m), fun m n hmn b hb => by
    have hsub : -b + a ∈ mulSubgroup M n := QuotientAddGroup.eq.mp hb
    exact QuotientAddGroup.eq.mpr (mulSubgroup_anti_dvd hmn hsub)⟩
  map_zero' := Subtype.ext (funext fun _ => rfl)
  map_add' _ _ := Subtype.ext (funext fun _ => rfl)

/-- Functoriality of profinite completion on additive group homomorphisms `f : M →+ N`. -/
def mapProfinite {M N : Type*} [AddCommGroup M] [AddCommGroup N] (f : M →+ N) :
    ProfiniteElem M →+ ProfiniteElem N where
  toFun u := ⟨fun m =>
    QuotientAddGroup.lift (mulSubgroup M m) ((QuotientAddGroup.mk' (mulSubgroup N m)).comp f)
      (fun a ha => by
        rcases ha with ⟨w, hw⟩
        have hw' : (m : ℕ) • w = a := hw
        have hmem : f a ∈ mulSubgroup N m := by
          refine ⟨f w, ?_⟩
          change (m : ℕ) • f w = f a
          rw [← map_nsmul, hw']
        change ((f a : N) : N ⧸ mulSubgroup N m) = ((0 : N) : N ⧸ mulSubgroup N m)
        apply QuotientAddGroup.eq.mpr
        simpa using AddSubgroup.neg_mem _ hmem) (u.1 m),
    fun m n hmn b hb => by
      obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (u.1 n)
      have ham : (a : M ⧸ mulSubgroup M m) = u.1 m := u.2 m n hmn a ha
      have hfb : (b : N ⧸ mulSubgroup N n) = ((f a : N) : N ⧸ mulSubgroup N n) := by
        dsimp only at hb
        rw [hb, ← ha]
        rfl
      have hsub : -b + f a ∈ mulSubgroup N n := QuotientAddGroup.eq.mp hfb
      have heq_m : (b : N ⧸ mulSubgroup N m) = ((f a : N) : N ⧸ mulSubgroup N m) :=
        QuotientAddGroup.eq.mpr (mulSubgroup_anti_dvd hmn hsub)
      dsimp only
      rw [heq_m, ← ham]
      rfl⟩
  map_zero' := Subtype.ext (funext fun m => by
    change QuotientAddGroup.lift _ _ _ (0 : M ⧸ mulSubgroup M m) = 0
    exact map_zero _)
  map_add' x y := Subtype.ext (funext fun m => by
    change QuotientAddGroup.lift _ _ _ (x.1 m + y.1 m) = _
    exact map_add _ (x.1 m) (y.1 m))

/-- Congruence `u ≡ a (mod m)` in the profinite completion `\widehat{M}`. -/
def congrMod {M : Type*} [AddCommGroup M] (u : ProfiniteElem M) (a : M) (m : ℕ+) : Prop :=
  u.1 m = (a : M ⧸ mulSubgroup M m)

/-- An element `u ∈ \widehat{M}` lies in the profinite closure of a subset `S ⊆ M` if
for every `m ∈ ℕ+` there exists `a ∈ S` congruent to `u` modulo `m`. -/
def InProfiniteClosure {M : Type*} [AddCommGroup M] (S : Set M) (u : ProfiniteElem M) : Prop :=
  ∀ m : ℕ+, ∃ a ∈ S, congrMod u a m

end PoonenVoloch
