/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.Periodize

/-!
# Weighted images of matrices along a projection

For a projection `π : ι' → ι` of finite index types and a weight `w : ι' → R`, the matrix `A` on
`ι'` is the **weighted image** of `A₁` on `ι` (`Matrix.IsWeightedImage`) when it intertwines the
weighted pullback `Φ ψ = w · (ψ ∘ π)`: `A (Φ ψ) = Φ (A₁ ψ)`, entrywise
`∑_{π t = j} A(s, t) w(t) = w(s) A₁(π s, j)`. This is the operator form of the exact intertwining
of a covering operator with the periodic or antiperiodic pullback ([CV1,
eq:rgcov-exact-fermion-intertwining]): the image of a product is the product of the images, and
the image of an inverse is the inverse of the image. Along a section `rowLift` with weight `1`,
the periodized matrix of `Matrix.periodize` is the image.

* `Matrix.IsWeightedImage.mulVec`: the intertwining `A *ᵥ Φ ψ = Φ (A₁ *ᵥ ψ)`.
* `Matrix.IsWeightedImage.of_mulVec`: the converse.
* `Matrix.IsWeightedImage.one`, `.mul`, `.add`, `.sub`, `.smul`, `.sum`: images of the identity,
  of products and of linear combinations.
* `Matrix.IsWeightedImage.isUnit`, `.inv`: for a surjective projection and nowhere vanishing
  weights, an invertible `A` has an invertible image, and `A⁻¹` is the image of `A₁⁻¹`.
* `Matrix.IsWeightedImage.periodize_eq`: `periodize rowLift π w A = A₁`.
-/

@[expose] public section

open Finset

namespace Matrix

variable {ι ι' R : Type*} [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] [CommRing R]

/-- `A` is the `w`-weighted image of `A₁` along `π`: `∑_{π t = j} A(s, t) w(t) = w(s) A₁(π s, j)`,
that is `A (w · π^* ψ) = w · π^* (A₁ ψ)` (`IsWeightedImage.mulVec`). -/
def IsWeightedImage (π : ι' → ι) (w : ι' → R) (A : Matrix ι' ι' R) (A₁ : Matrix ι ι R) : Prop :=
  ∀ s j, ∑ t with π t = j, A s t * w t = w s * A₁ (π s) j

namespace IsWeightedImage

variable {π : ι' → ι} {w : ι' → R} {A B : Matrix ι' ι' R} {A₁ B₁ : Matrix ι ι R}

omit [DecidableEq ι'] in
/-- **The intertwining**: `A (w · π^* ψ) = w · π^* (A₁ ψ)`. -/
theorem mulVec (h : IsWeightedImage π w A A₁) (ψ : ι → R) :
    A *ᵥ (fun t ↦ w t * ψ (π t)) = fun s ↦ w s * (A₁ *ᵥ ψ) (π s) := by
  funext s
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [← Finset.sum_fiberwise_of_maps_to (g := π) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj := h s j
  calc ∑ t with π t = j, A s t * (w t * ψ (π t))
      = ∑ t with π t = j, A s t * w t * ψ j := Finset.sum_congr rfl fun t ht ↦ by
        rw [(Finset.mem_filter.1 ht).2, mul_assoc]
    _ = w s * (A₁ (π s) j * ψ j) := by rw [← Finset.sum_mul, hj, mul_assoc]

omit [DecidableEq ι'] in
theorem of_mulVec
    (H : ∀ ψ : ι → R, A *ᵥ (fun t ↦ w t * ψ (π t)) = fun s ↦ w s * (A₁ *ᵥ ψ) (π s)) :
    IsWeightedImage π w A A₁ := by
  intro s j
  have h := congrFun (H (Pi.single j 1)) s
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  rw [Finset.sum_filter]
  exact h

omit [Fintype ι] in
/-- The identity is its own image. -/
theorem one : IsWeightedImage π w (1 : Matrix ι' ι' R) 1 := by
  intro s j
  by_cases hs : π s = j
  · rw [Finset.sum_eq_single_of_mem s (Finset.mem_filter.2 ⟨Finset.mem_univ _, hs⟩)]
    · subst hs
      simp
    · intro t _ hts
      simp [Ne.symm hts]
  · rw [Finset.sum_eq_zero]
    · simp [hs]
    · intro t ht
      have hst : s ≠ t := fun h ↦ hs (h ▸ (Finset.mem_filter.1 ht).2)
      simp [hst]

omit [DecidableEq ι'] in
/-- **The image of a product is the product of the images.** -/
theorem mul (hA : IsWeightedImage π w A A₁) (hB : IsWeightedImage π w B B₁) :
    IsWeightedImage π w (A * B) (A₁ * B₁) := by
  intro s j
  simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  calc ∑ r, ∑ t with π t = j, A s r * B r t * w t
      = ∑ r, A s r * w r * B₁ (π r) j := Finset.sum_congr rfl fun r _ ↦ by
        simp_rw [mul_assoc]
        rw [← Finset.mul_sum, hB r j]
    _ = ∑ c, (∑ r with π r = c, A s r * w r) * B₁ c j := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := π) (t := Finset.univ)
          (fun _ _ ↦ Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.1 hr).2]
    _ = w s * ∑ c, A₁ (π s) c * B₁ c j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ ↦ by rw [hA s c]; ring

omit [DecidableEq ι'] in
/-- **The image of a sum is the sum of the images.** -/
theorem add (hA : IsWeightedImage π w A A₁) (hB : IsWeightedImage π w B B₁) :
    IsWeightedImage π w (A + B) (A₁ + B₁) := fun s j ↦ by
  simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib, hA s j, hB s j, mul_add]

omit [DecidableEq ι'] in
/-- **The image of a difference is the difference of the images.** -/
theorem sub (hA : IsWeightedImage π w A A₁) (hB : IsWeightedImage π w B B₁) :
    IsWeightedImage π w (A - B) (A₁ - B₁) := fun s j ↦ by
  simp only [Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib, hA s j, hB s j, mul_sub]

omit [DecidableEq ι'] in
/-- **The image of a multiple is the multiple of the image.** -/
theorem smul (hA : IsWeightedImage π w A A₁) (c : R) :
    IsWeightedImage π w (c • A) (c • A₁) := fun s j ↦ by
  simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hA s j]
  ring

omit [DecidableEq ι'] in
/-- **The image of a finite sum is the sum of the images.** -/
theorem sum {κ : Type*} (S : Finset κ) {A : κ → Matrix ι' ι' R} {A₁ : κ → Matrix ι ι R}
    (h : ∀ a ∈ S, IsWeightedImage π w (A a) (A₁ a)) :
    IsWeightedImage π w (∑ a ∈ S, A a) (∑ a ∈ S, A₁ a) := fun s j ↦ by
  simp only [Matrix.sum_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a ha ↦ h a ha s j

omit [Fintype ι] [DecidableEq ι'] in
/-- Along a section with weight `1`, the periodized matrix is the image. -/
theorem periodize_eq (h : IsWeightedImage π w A A₁) (rowLift : ι → ι')
    (hlift : ∀ i, π (rowLift i) = i) (hw : ∀ i, w (rowLift i) = 1) :
    periodize rowLift π w A = A₁ := by
  ext i j
  rw [periodize_apply]
  have h' := h (rowLift i) j
  rw [hw, one_mul, hlift] at h'
  rw [← h']
  exact Finset.sum_congr rfl fun t _ ↦ mul_comm _ _

end IsWeightedImage

section Field

variable {K : Type*} [Field K] {π : ι' → ι} {w : ι' → K} {A : Matrix ι' ι' K}
  {A₁ : Matrix ι ι K}

/-- **An invertible matrix has an invertible image** when the projection is onto and the
weights do not vanish (the weighted pullback is injective). -/
theorem IsWeightedImage.isUnit (hπ : Function.Surjective π) (hw : ∀ s, w s ≠ 0)
    (h : IsWeightedImage π w A A₁) (hA : IsUnit A) : IsUnit A₁ := by
  rw [← mulVec_injective_iff_isUnit]
  intro ψ ψ' hψ
  have hΦ : (fun t ↦ w t * ψ (π t)) = fun t ↦ w t * ψ' (π t) := by
    apply mulVec_injective_iff_isUnit.2 hA
    rw [h.mulVec, h.mulVec, hψ]
  funext j
  obtain ⟨t, rfl⟩ := hπ j
  exact mul_left_cancel₀ (hw t) (congrFun hΦ t)

/-- **The image of the inverse is the inverse of the image.** -/
theorem IsWeightedImage.inv (hπ : Function.Surjective π) (hw : ∀ s, w s ≠ 0)
    (h : IsWeightedImage π w A A₁) (hA : IsUnit A) : IsWeightedImage π w A⁻¹ A₁⁻¹ := by
  have hA₁ := (isUnit_iff_isUnit_det _).1 (h.isUnit hπ hw hA)
  have hA' := (isUnit_iff_isUnit_det _).1 hA
  refine IsWeightedImage.of_mulVec fun ψ ↦ ?_
  have e := h.mulVec (A₁⁻¹ *ᵥ ψ)
  rw [mulVec_mulVec, mul_nonsing_inv _ hA₁, one_mulVec] at e
  rw [← e, mulVec_mulVec, nonsing_inv_mul _ hA', one_mulVec]

end Field

end Matrix
