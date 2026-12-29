/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.SeriesMean

/-!
# Covariance of the mean under units close to unitary

For the existing mean `NormedSpace.lieExpMean ⊤` of a family of units of a complex Banach algebra
(YM3/YM3_main.tex @5d883a6, Proposition I-3-28, L907–956):

* `NormedSpace.lieExpMean_top_units_mul_mul`: `av(P V Q) = P av(V) Q` for units `P, Q`, whenever
  `V` has relative distances `≤ d ≤ 1/40` to one member, the transformed family `P V Q` has
  diameter `≤ 1/40`, and `‖P‖ ‖P⁻¹‖ · 4d ≤ 1/10`.

The proof is the uniqueness clause (`eq_lieExpMean_top_of_sum_seriesLog_eq_zero`): `P av(V) Q`
solves the mean equation of `P V Q`, because the logarithmic series commutes with conjugation by
units (`seriesLog_units_conj`). The unitary case (I-3-24) is `lieExpMean_top_unitary_mul_mul`,
on the whole domain of the mean.
-/

@[expose] public section

open Finset

namespace NormedSpace

variable {B ι : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B] [NormOneClass B]
  [Fintype ι]

/-- **Covariance of the mean under units of small condition number**: if
`‖V_j V_{j₀}⁻¹ - 1‖ ≤ d ≤ 1/40`, every `‖(P V_i Q)(P V_j Q)⁻¹ - 1‖ ≤ 1/40` and
`‖P‖ ‖P⁻¹‖ · 4d ≤ 1/10`, then `lieExpMean ⊤ (P V Q) = P (lieExpMean ⊤ V) Q`. -/
theorem lieExpMean_top_units_mul_mul (V : ι → Bˣ) (j₀ : ι) {d : ℝ} (hd : d ≤ 1 / 40)
    (hV : ∀ j, ‖(V j : B) * ↑(V j₀)⁻¹ - 1‖ ≤ d) (P Q : Bˣ)
    (hPV : ∀ i j, ‖((P * V i * Q : Bˣ) : B) * ↑(P * V j * Q)⁻¹ - 1‖ ≤ 1 / 40)
    (hP : ‖(P : B)‖ * ‖(↑P⁻¹ : B)‖ * (4 * d) ≤ 1 / 10) :
    lieExpMean (⊤ : Submodule ℂ B) (fun j ↦ (P : B) * V j * Q) =
      P * lieExpMean (⊤ : Submodule ℂ B) (fun j ↦ (V j : B)) * Q := by
  obtain ⟨u, hu, hb, hsum⟩ := exists_units_lieExpMean_top V j₀ hd hV
  have hconj (j : ι) : ((P * V j * Q : Bˣ) : B) * ↑(P * u * Q)⁻¹ =
      P * ((V j : B) * ↑u⁻¹) * ↑P⁻¹ := by
    simp only [mul_inv_rev, Units.val_mul, mul_assoc, Units.mul_inv_cancel_left]
  have h₁ : ‖((P * V j₀ * Q : Bˣ) : B) * ↑(P * u * Q)⁻¹ - 1‖ ≤ 1 / 10 := by
    rw [hconj]
    have he : (P : B) * ((V j₀ : B) * ↑u⁻¹) * ↑P⁻¹ - 1 =
        P * ((V j₀ : B) * ↑u⁻¹ - 1) * ↑P⁻¹ := by
      rw [mul_sub, sub_mul, mul_one, Units.mul_inv]
    rw [he]
    have h0 : 0 ≤ ‖(P : B)‖ := norm_nonneg _
    have h0' : 0 ≤ ‖(↑P⁻¹ : B)‖ := norm_nonneg _
    calc ‖(P : B) * ((V j₀ : B) * ↑u⁻¹ - 1) * ↑P⁻¹‖
        ≤ ‖(P : B)‖ * ‖(V j₀ : B) * ↑u⁻¹ - 1‖ * ‖(↑P⁻¹ : B)‖ := norm_mul₃_le
      _ ≤ ‖(P : B)‖ * (4 * d) * ‖(↑P⁻¹ : B)‖ := by gcongr; exact hb j₀
      _ = ‖(P : B)‖ * ‖(↑P⁻¹ : B)‖ * (4 * d) := by ring
      _ ≤ 1 / 10 := hP
  have hz : ∑ i, seriesLog ℂ (((P * V i * Q : Bˣ) : B) * ↑(P * u * Q)⁻¹) = 0 := by
    simp_rw [hconj, seriesLog_units_conj ℂ P, ← Finset.sum_mul, ← Finset.mul_sum, hsum, mul_zero,
      zero_mul]
  have key := eq_lieExpMean_top_of_sum_seriesLog_eq_zero (fun j ↦ P * V j * Q) hPV
    (P * u * Q) j₀ h₁ hz
  have hfun : (fun j ↦ ((P * V j * Q : Bˣ) : B)) = fun j ↦ (P : B) * V j * Q :=
    funext fun j ↦ by simp only [Units.val_mul]
  rw [hfun] at key
  rw [← key, ← hu, Units.val_mul, Units.val_mul]

end NormedSpace
