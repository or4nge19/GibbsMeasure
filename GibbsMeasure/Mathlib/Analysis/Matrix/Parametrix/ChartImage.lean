/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.Parametrix.Chart
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.WeightedImage

/-!
# Weighted images of sums of matrices supported on charts

A finite cover `π : ι' → ι` and a family of charts `e_c : m' ≃. ι'` (`c ∈ S`) lying over one
chart `e₁ : m' ≃. ι` of the base (`π ∘ e_c = e₁`), such that every point of `ι'` over the image
of `e₁` lies in the image of exactly one `e_c`. If each `A_c` lives on the image of `e_c`, `A₁`
on the image of `e₁`, and along the charts `A_c (e_c x) (e_c y) w (e_c y) = w (e_c x) A₁ (e₁ x)
(e₁ y)`, then the sum `∑_c A_c` is the `w`-weighted image of `A₁`
(`Matrix.IsWeightedImage.sum_of_charts`). This is the single-factor intertwining of a local
inverse summed over the lifts of its cube ([FB1, §3.3]: the local inverses read the operator
only on the enlarged cube).

* `Matrix.IsWeightedImage.sum_of_charts`: the image of the sum over the lifts.
* `Matrix.exists_eq_some_of_chartInverse_apply_ne_zero`: `res A'⁻¹ ext` lives on the image of
  its chart.
-/

@[expose] public section

open Finset

namespace Matrix

variable {ι ι' m' κ R : Type*} [Fintype ι] [Fintype ι'] [DecidableEq ι] [CommRing R]

omit [Fintype ι] in
/-- **The sum over the lifts of a chart-supported family is a weighted image.** Let `e_c`
(`c ∈ S`) be charts of the cover over the chart `e₁` of the base (`e_c x = a` gives
`e₁ x = π a`, and `e_c x` is defined where `e₁ x` is), covering the fibres of the image of `e₁`
exactly once (`hex`, `huniq`). If `A_c` vanishes off the image of `e_c`, `A₁` off the image of
`e₁`, and `A_c a b w(b) = w(a) A₁(π a, π b)` along the charts, then `∑_{c ∈ S} A_c` is the
`w`-weighted image of `A₁`. -/
theorem IsWeightedImage.sum_of_charts {π : ι' → ι} {w : ι' → R} (S : Finset κ)
    (e : κ → m' ≃. ι') (e₁ : m' ≃. ι) {A : κ → Matrix ι' ι' R} {A₁ : Matrix ι ι R}
    (hcompat : ∀ c ∈ S, ∀ x a, e c x = some a → e₁ x = some (π a))
    (hdom : ∀ c ∈ S, ∀ x i, e₁ x = some i → ∃ a, e c x = some a)
    (hex : ∀ x a, e₁ x = some (π a) → ∃ c ∈ S, e c x = some a)
    (huniq : ∀ c ∈ S, ∀ c' ∈ S, ∀ x a, e c x = some a → e c' x = some a → c = c')
    (hsupp : ∀ c ∈ S, ∀ a b, A c a b ≠ 0 → (∃ x, e c x = some a) ∧ ∃ y, e c y = some b)
    (hsupp₁ : ∀ i j, A₁ i j ≠ 0 → (∃ x, e₁ x = some i) ∧ ∃ y, e₁ y = some j)
    (halong : ∀ c ∈ S, ∀ x y a b, e c x = some a → e c y = some b →
      A c a b * w b = w a * A₁ (π a) (π b)) :
    IsWeightedImage π w (∑ c ∈ S, A c) A₁ := by
  intro a j
  simp only [Matrix.sum_apply]
  by_cases hrow : ∃ c ∈ S, ∃ x, e c x = some a
  · obtain ⟨c₀, hc₀, x, hx⟩ := hrow
    have hzero : ∀ c ∈ S, c ≠ c₀ → ∀ t, A c a t = 0 := by
      intro c hc hne t
      by_contra h
      obtain ⟨⟨x', hx'⟩, -⟩ := hsupp c hc a t h
      have hxx : x' = x := e₁.inj (hcompat c hc x' a hx') (hcompat c₀ hc₀ x a hx)
      subst hxx
      exact hne (huniq c hc c₀ hc₀ x' a hx' hx)
    have hsum : ∀ t, ∑ c ∈ S, A c a t = A c₀ a t := fun t ↦
      Finset.sum_eq_single_of_mem c₀ hc₀ fun c hc hne ↦ hzero c hc hne t
    simp only [hsum]
    by_cases hj : ∃ y, e₁ y = some j
    · obtain ⟨y, hy⟩ := hj
      obtain ⟨b, hb⟩ := hdom c₀ hc₀ y j hy
      have hπb : π b = j := by
        have h1 := hcompat c₀ hc₀ y b hb
        rw [hy] at h1
        exact (Option.some_injective _ h1).symm
      rw [Finset.sum_eq_single_of_mem b (Finset.mem_filter.2 ⟨Finset.mem_univ _, hπb⟩)]
      · rw [halong c₀ hc₀ x y a b hx hb, hπb]
      · intro t ht hne
        by_contra h
        obtain ⟨-, ⟨y', hy'⟩⟩ := hsupp c₀ hc₀ a t (left_ne_zero_of_mul h)
        have h1 := hcompat c₀ hc₀ y' t hy'
        rw [(Finset.mem_filter.1 ht).2] at h1
        have hyy : y' = y := e₁.inj h1 hy
        subst hyy
        rw [hb] at hy'
        exact hne (Option.some_injective _ hy').symm
    · have hA₁ : A₁ (π a) j = 0 := by
        by_contra h
        exact hj (hsupp₁ _ _ h).2
      rw [hA₁, mul_zero]
      refine Finset.sum_eq_zero fun t ht ↦ ?_
      by_contra h
      obtain ⟨-, ⟨y', hy'⟩⟩ := hsupp c₀ hc₀ a t (left_ne_zero_of_mul h)
      have h1 := hcompat c₀ hc₀ y' t hy'
      rw [(Finset.mem_filter.1 ht).2] at h1
      exact hj ⟨y', h1⟩
  · simp only [not_exists, not_and] at hrow
    have hzero : ∀ c ∈ S, ∀ t, A c a t = 0 := fun c hc t ↦ by
      by_contra h
      obtain ⟨⟨x, hx⟩, -⟩ := hsupp c hc a t h
      exact hrow c hc x hx
    have hA₁ : A₁ (π a) j = 0 := by
      by_contra h
      obtain ⟨⟨x, hx⟩, -⟩ := hsupp₁ _ _ h
      obtain ⟨c, hc, hcx⟩ := hex x a hx
      exact hrow c hc x hcx
    rw [hA₁, mul_zero]
    exact Finset.sum_eq_zero fun t _ ↦ by
      rw [Finset.sum_eq_zero fun c hc ↦ hzero c hc t, zero_mul]

variable {m : Type*} [Fintype m'] [DecidableEq m] [DecidableEq m']

/-- **The local inverse lives on the image of its chart**: a nonzero entry of
`res A'⁻¹ ext = π.symm.toMatrix A'⁻¹ π.toMatrix` has its row and its column in the image of
`π`. -/
theorem exists_eq_some_of_chartInverse_apply_ne_zero (π : m' ≃. m) (A' : Matrix m' m' ℂ)
    {a b : m} (h : chartInverse π A' a b ≠ 0) :
    (∃ x, π x = some a) ∧ ∃ y, π y = some b := by
  constructor
  · by_contra hx
    refine h (PEquiv.toMatrix_symm_mul_mul_toMatrix_apply_of_symm_eq_none_left π _
      (Option.eq_none_iff_forall_ne_some.2 fun x hxa ↦ hx ⟨x, (PEquiv.eq_some_iff π).1 hxa⟩) b)
  · by_contra hy
    refine h (PEquiv.toMatrix_symm_mul_mul_toMatrix_apply_of_symm_eq_none_right π _ a
      (Option.eq_none_iff_forall_ne_some.2 fun y hyb ↦ hy ⟨y, (PEquiv.eq_some_iff π).1 hyb⟩))

end Matrix
