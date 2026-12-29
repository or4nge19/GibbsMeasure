/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.WeightedNorm

/-!
# Left factors of perturbed inverses in weighted row norms

`Matrix.weightedRowNorm_mul_ringInverse_add_le`: if `N_w(V) ≤ η`, `N_w(F⁻¹) ≤ C` and
`η C ≤ 1/2`, then for every left factor `δ`, `N_{w'}(δ (F + V)⁻¹) ≤ 2 N_{w'}(δ F⁻¹)`, for
weights with `w' q c ≤ w' q b w b c`. The proof is the resolvent identity
`(F + V)⁻¹ = F⁻¹ - F⁻¹ V (F + V)⁻¹` with `N_w((F + V)⁻¹) ≤ 2 C`
(`Matrix.isUnit_add_and_weightedRowNorm_ringInverse_add_le`).
-/

@[expose] public section

open scoped NNReal

namespace Matrix

variable {l m R : Type*} [Fintype l] [Fintype m] [DecidableEq m] [NormedRing R] [CompleteSpace R]
  [IsStablyFiniteRing R]

/-- **Left factors of a perturbed inverse**: if `N_w(V) ≤ η`, `N_w(F⁻¹) ≤ C` and `η C ≤ 1/2` for a
submultiplicative weight `w`, then `N_{w'}(δ (F + V)⁻¹) ≤ 2 N_{w'}(δ F⁻¹)` for every left factor
`δ` and every weight `w'` with `w' q c ≤ w' q b w b c`. -/
theorem weightedRowNorm_mul_ringInverse_add_le {w : m → m → ℝ≥0} {w' : l → m → ℝ≥0}
    (hw0 : ∀ i j, w i j ≠ 0) (hw : ∀ i j k, w i k ≤ w i j * w j k)
    (hw' : ∀ q b c, w' q c ≤ w' q b * w b c) {F V : Matrix m m R} (hF : IsUnit F) {C η : ℝ≥0}
    (hFC : weightedRowNorm w (Ring.inverse F) ≤ C) (hV : weightedRowNorm w V ≤ η)
    (hCη : η * C ≤ 1 / 2) (δ : Matrix l m R) :
    weightedRowNorm w' (δ * Ring.inverse (F + V)) ≤
      2 * weightedRowNorm w' (δ * Ring.inverse F) := by
  obtain ⟨hFV, hN⟩ := isUnit_add_and_weightedRowNorm_ringInverse_add_le hw0 hw hF hFC hV hCη
  have hres : Ring.inverse (F + V) =
      Ring.inverse F - Ring.inverse F * V * Ring.inverse (F + V) := by
    have h1 : Ring.inverse F * (F + V) * Ring.inverse (F + V) = Ring.inverse F := by
      rw [Matrix.mul_assoc, Ring.mul_inverse_cancel _ hFV, Matrix.mul_one]
    rw [Matrix.mul_add, Ring.inverse_mul_cancel _ hF, Matrix.add_mul, Matrix.one_mul] at h1
    exact eq_sub_of_add_eq h1
  have e : δ * Ring.inverse (F + V) =
      δ * Ring.inverse F - δ * Ring.inverse F * (V * Ring.inverse (F + V)) := by
    conv_lhs => rw [hres]
    simp only [Matrix.mul_sub, Matrix.mul_assoc]
  rw [e]
  have h1 := weightedRowNorm_mul_le hw' (δ * Ring.inverse F) (V * Ring.inverse (F + V))
  have h2 := weightedRowNorm_mul_le hw V (Ring.inverse (F + V))
  have h3 : η * (2 * C) ≤ 1 := by
    calc η * (2 * C) = 2 * (η * C) := by ring
      _ ≤ 2 * (1 / 2) := mul_le_mul_of_nonneg_left hCη (by positivity)
      _ = 1 := by rw [mul_one_div, div_self two_ne_zero]
  calc weightedRowNorm w' (δ * Ring.inverse F - δ * Ring.inverse F * (V * Ring.inverse (F + V)))
      ≤ weightedRowNorm w' (δ * Ring.inverse F) +
          weightedRowNorm w' (δ * Ring.inverse F) * (η * (2 * C)) :=
        weightedRowNorm_sub_le.trans (add_le_add le_rfl
          (h1.trans (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul' hV hN)) (by positivity))))
    _ ≤ weightedRowNorm w' (δ * Ring.inverse F) + weightedRowNorm w' (δ * Ring.inverse F) * 1 :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left h3 (by positivity))
    _ = 2 * weightedRowNorm w' (δ * Ring.inverse F) := by ring

end Matrix
