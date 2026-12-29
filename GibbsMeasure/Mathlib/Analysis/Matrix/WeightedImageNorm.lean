/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.WeightedNorm
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.WeightedImage

/-!
# Weighted images: diagonal conjugations and weighted row norms

Let `A` be the `w`-weighted image of `A₁` along `π` (`Matrix.IsWeightedImage`) with unimodular
weights, and let `π` be injective on the support of every row of `A`. Then every fibre sum of the
image identity has at most one nonzero term, so on its support `A` has the entries of `A₁` at the
images, in modulus. If moreover the entry weights of `A` are at most those of the images, the
weighted row norm of `A` is at most that of `A₁`: a covering operator of short range is no larger
than the operator it covers. This is the reverse of `Matrix.IsWeightedImage.weightedRowNorm_le`
(`Mathlib/Analysis/Matrix/Covering`: the base is no larger than a weight-one image, for weights
that do not grow under `π`).

* `Matrix.IsWeightedImage.diagonal_mul_mul_diagonal`: diagonal conjugations pulled back along the
  projection preserve the image identity.
* `Matrix.IsWeightedImage.nnnorm_apply_eq_of_injOn_support`: the entrywise identity in modulus.
* `Matrix.IsWeightedImage.weightedRowNorm_le_of_injOn_support`: the norm bound.
-/

@[expose] public section

open Finset
open scoped NNReal

namespace Matrix.IsWeightedImage

variable {ι ι' R : Type*} [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']

section Diagonal

variable [CommRing R] {π : ι' → ι} {w : ι' → R} {A : Matrix ι' ι' R} {A₁ : Matrix ι ι R}

/-- **Diagonal conjugations pulled back along the projection**: if `A` is the `w`-weighted image
of `A₁`, then `diag(d ∘ π) A diag(e ∘ π)` is the `w`-weighted image of `diag(d) A₁ diag(e)`. -/
theorem diagonal_mul_mul_diagonal (h : IsWeightedImage π w A A₁) (d e : ι → R) :
    IsWeightedImage π w (diagonal (d ∘ π) * A * diagonal (e ∘ π))
      (diagonal d * A₁ * diagonal e) := by
  intro s j
  have hs : ∀ t ∈ (univ.filter fun t ↦ π t = j),
      (diagonal (d ∘ π) * A * diagonal (e ∘ π)) s t * w t = d (π s) * e j * (A s t * w t) := by
    intro t ht
    rw [mul_diagonal, diagonal_mul, Function.comp_apply, Function.comp_apply,
      (mem_filter.1 ht).2]
    ring
  rw [Finset.sum_congr rfl hs, ← Finset.mul_sum, h s j, mul_diagonal, diagonal_mul]
  ring

end Diagonal

section Norm

variable [NormedField R] {π : ι' → ι} {w : ι' → R} {A : Matrix ι' ι' R} {A₁ : Matrix ι ι R}

omit [Fintype ι] [DecidableEq ι'] in
/-- **On the support of a row, a weighted image has the entries of the base in modulus**: if `π`
is injective on the support of the row `s` and the weights are unimodular, then
`‖A s t‖ = ‖A₁ (π s) (π t)‖` whenever `A s t ≠ 0`. -/
theorem nnnorm_apply_eq_of_injOn_support (h : IsWeightedImage π w A A₁) (hw : ∀ t, ‖w t‖ = 1)
    (hinj : ∀ s t t', A s t ≠ 0 → A s t' ≠ 0 → π t = π t' → t = t') {s t : ι'}
    (ht : A s t ≠ 0) : ‖A s t‖₊ = ‖A₁ (π s) (π t)‖₊ := by
  have hw' : ∀ t, ‖w t‖₊ = 1 := fun t ↦ NNReal.eq (by simpa using hw t)
  have h1 := h s (π t)
  have hmem : t ∈ (univ.filter fun t' ↦ π t' = π t) := by simp
  rw [Finset.sum_eq_single_of_mem t hmem] at h1
  · have h2 := congrArg (‖·‖₊) h1
    simp only [nnNorm_mul, hw', mul_one, one_mul] at h2
    exact h2
  · intro t' ht' hne
    have h0 : A s t' = 0 := by
      by_contra hne'
      exact hne (hinj s t' t hne' ht (Finset.mem_filter.1 ht').2)
    rw [h0, zero_mul]

omit [DecidableEq ι'] in
/-- **A weighted image of short range is no larger than its base**: for unimodular weights, a
projection injective on the support of every row, and entry weights `ω s t ≤ ω₁ (π s) (π t)` on
the support, the weighted row norm of `A` is at most that of `A₁`. -/
theorem weightedRowNorm_le_of_injOn_support (h : IsWeightedImage π w A A₁) (hw : ∀ t, ‖w t‖ = 1)
    (hinj : ∀ s t t', A s t ≠ 0 → A s t' ≠ 0 → π t = π t' → t = t')
    {ω : ι' → ι' → ℝ≥0} {ω₁ : ι → ι → ℝ≥0} (hω : ∀ s t, A s t ≠ 0 → ω s t ≤ ω₁ (π s) (π t)) :
    weightedRowNorm ω A ≤ weightedRowNorm ω₁ A₁ := by
  classical
  rw [weightedRowNorm_le_iff]
  intro i
  have hinjOn : Set.InjOn π (({j | A i j ≠ 0} : Finset ι') : Set ι') := by
    intro j hj j' hj' hjj'
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hj hj'
    exact hinj i j j' hj hj' hjj'
  calc ∑ j, ω i j * ‖A i j‖₊ = ∑ j ∈ ({j | A i j ≠ 0} : Finset ι'), ω i j * ‖A i j‖₊ := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs with hj
        · rfl
        · rw [not_not.1 hj, nnNorm_zero, mul_zero]
    _ ≤ ∑ j ∈ ({j | A i j ≠ 0} : Finset ι'), ω₁ (π i) (π j) * ‖A₁ (π i) (π j)‖₊ := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hj' : A i j ≠ 0 := (Finset.mem_filter.1 hj).2
        rw [h.nnnorm_apply_eq_of_injOn_support hw hinj hj']
        exact mul_le_mul_left (hω i j hj') _
    _ = ∑ j' ∈ ({j | A i j ≠ 0} : Finset ι').image π, ω₁ (π i) j' * ‖A₁ (π i) j'‖₊ :=
        (Finset.sum_image (f := fun j' ↦ ω₁ (π i) j' * ‖A₁ (π i) j'‖₊) hinjOn).symm
    _ ≤ ∑ j', ω₁ (π i) j' * ‖A₁ (π i) j'‖₊ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ ≤ weightedRowNorm ω₁ A₁ := sum_le_weightedRowNorm (π i)

end Norm

end Matrix.IsWeightedImage
