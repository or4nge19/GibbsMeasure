/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Mul

/-!
# Real matrices on the real and imaginary parts of a complex vector

`Matrix.mulVec_eq_zero_of_mulVec_add_I_smul_eq_zero`: the kernel of a real matrix splits.
-/

@[expose] public section

namespace Matrix

/-- A matrix with real entries annihilates `u + i v`, for real vectors `u` and `v`, only if it
annihilates `u` and `v`. -/
theorem mulVec_eq_zero_of_mulVec_add_I_smul_eq_zero {m n : Type*} [Fintype n]
    {M : Matrix m n ℂ} (hM : M.map (starRingEnd ℂ) = M) {u v : n → ℂ} (hu : star u = u)
    (hv : star v = v) (h : M *ᵥ (u + Complex.I • v) = 0) : M *ᵥ u = 0 ∧ M *ᵥ v = 0 := by
  have hs : ∀ w : n → ℂ, M *ᵥ star w = star (M *ᵥ w) := fun w ↦ by
    funext i
    simp only [mulVec, dotProduct, Pi.star_apply, star_sum, star_mul']
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show star (M i j) = M i j from congrFun (congrFun hM i) j]
  have hc : star (u + Complex.I • v) = u - Complex.I • v := by
    rw [star_add, star_smul, hu, hv, Complex.star_def, Complex.conj_I, neg_smul, sub_eq_add_neg]
  have h' : M *ᵥ (u - Complex.I • v) = 0 := by
    rw [← hc, hs, h, star_zero]
  rw [mulVec_add, mulVec_smul] at h
  rw [mulVec_sub, mulVec_smul] at h'
  refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩
  · have h1 := congrFun h i
    have h2 := congrFun h' i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 h2 ⊢
    linear_combination (h1 + h2) / 2
  · have h1 := congrFun h i
    have h2 := congrFun h' i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 h2 ⊢
    linear_combination (-Complex.I / 2) * (h1 - h2) + (M *ᵥ v) i * Complex.I_sq

end Matrix

/-- info:
'Matrix.mulVec_eq_zero_of_mulVec_add_I_smul_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.mulVec_eq_zero_of_mulVec_add_I_smul_eq_zero
