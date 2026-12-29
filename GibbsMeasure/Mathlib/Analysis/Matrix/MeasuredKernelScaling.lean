/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.MeasuredKernel

/-!
# Mesh cancellation for measured gradient kernels

Both scale normalizations cancel the fine integration volume and the gradient
projection density. The identity holds over every real normed algebra, with
independent input and output scales, including zero scales.
-/

@[expose] public section

namespace Matrix

/-- Both physical normalizations of a gradient density cancel the same mesh.
The forward and paired kernels are those of the native measured-kernel calculus. -/
theorem forwardKernel_pairedKernel_physical_gradient
    {α β R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    (s : α → ℝ) (t : β → ℝ) {η : ℝ} (hη : η ≠ 0)
    (d : ℕ) (M : Matrix α β R) :
    forwardKernel (fun _ ↦ η ^ d) (fun x ↦ (η * s x) ^ 3) (fun y ↦ η * t y)
        ((η ^ (-(d : ℤ) - 2) : ℝ) • M) = forwardKernel 1 (fun x ↦ s x ^ 3) t M ∧
      pairedKernel (fun _ ↦ η ^ d) (fun x ↦ ((η * s x) ^ 3)⁻¹)
          (fun y ↦ (η * t y)⁻¹) ((η ^ (-(d : ℤ) - 2) : ℝ) • M) =
        pairedKernel 1 (fun x ↦ (s x ^ 3)⁻¹) (fun y ↦ (t y)⁻¹) M := by
  have hp : η ^ (-(d : ℤ) - 2) = (η ^ d * η ^ 2)⁻¹ := by
    rw [sub_eq_add_neg, zpow_add₀ hη, _root_.zpow_neg, zpow_natCast]
    norm_num
    ring
  constructor
  · ext x y
    simp only [forwardKernel, of_apply, Pi.one_apply, Matrix.smul_apply, smul_smul]
    congr 1
    rw [hp]
    by_cases ht : t y = 0
    · simp [ht]
    · field_simp [hη]
  · ext x y
    simp only [pairedKernel, of_apply, Pi.one_apply, Matrix.smul_apply, smul_smul]
    congr 1
    rw [hp]
    by_cases ht : t y = 0
    · simp [ht]
    · field_simp [hη]


end Matrix
