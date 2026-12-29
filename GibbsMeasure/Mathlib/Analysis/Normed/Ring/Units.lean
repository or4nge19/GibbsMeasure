/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Analysis.Normed.Module.Basic

/-!
# The inverse of a perturbation in a complete normed ring

* `isUnit_and_norm_ringInverse_le_div`: **the perturbation bound**. If `A` is a unit with
  `‖A⁻¹‖ ≤ M` and `‖B - A‖ ≤ δ` with `M δ < 1`, then `B` is a unit and
  `‖B⁻¹‖ ≤ M / (1 - M δ)`, with no condition on `‖1‖`: from `B = A (1 + X)`,
  `X = A⁻¹ (B - A)` (`Units.oneSub`), and `B⁻¹ = A⁻¹ - X B⁻¹`.
* `isUnit_and_norm_ringInverse_le`: the case `M ‖B - A‖ ≤ 1/2`, `‖B⁻¹‖ ≤ 2 M`.
* `isUnit_and_norm_ringInverse_smul_one_sub_le`: **the Neumann bound** `‖(c - T)⁻¹‖ ≤ (c - σ)⁻¹`
  for `‖T‖ ≤ σ < c` in a normed `ℝ`-algebra with `‖1‖ ≤ 1` (the case `A = c • 1`).

Intended home: `Mathlib/Analysis/Normed/Ring/Units.lean`, beside `NormedRing.inverse_one_sub`
(`Ring.inverse (1 - t) = (Units.oneSub t h)⁻¹`, with no norm bound).
-/

@[expose] public section

/-- **The inverse of a perturbation**: in a complete normed ring, if `A` is a unit with
`‖A⁻¹‖ ≤ M`, `‖B - A‖ ≤ δ` and `M δ < 1`, then `B` is a unit and `‖B⁻¹‖ ≤ M / (1 - M δ)`. -/
theorem isUnit_and_norm_ringInverse_le_div {R : Type*} [NormedRing R] [HasSummableGeomSeries R]
    {A B : R} (hA : IsUnit A) {M δ : ℝ} (hM : ‖Ring.inverse A‖ ≤ M) (hBA : ‖B - A‖ ≤ δ)
    (hMδ : M * δ < 1) : IsUnit B ∧ ‖Ring.inverse B‖ ≤ M / (1 - M * δ) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hM
  set X := Ring.inverse A * (B - A) with hXdef
  have hX : ‖X‖ ≤ M * δ :=
    (norm_mul_le _ _).trans (mul_le_mul hM hBA (norm_nonneg _) hM0)
  have hB : B = A * (1 - -X) := by
    rw [sub_neg_eq_add, mul_add, mul_one, hXdef, ← mul_assoc, Ring.mul_inverse_cancel A hA,
      one_mul, add_sub_cancel]
  have h1 : IsUnit (1 - -X) := by
    have := (Units.oneSub (-X) (by rw [norm_neg]; linarith)).isUnit
    rwa [Units.val_oneSub] at this
  have hBu : IsUnit B := hB ▸ hA.mul h1
  refine ⟨hBu, ?_⟩
  have hid : Ring.inverse B = Ring.inverse A - X * Ring.inverse B := by
    rw [hXdef, mul_sub, sub_mul, mul_assoc (Ring.inverse A) B (Ring.inverse B),
      Ring.mul_inverse_cancel B hBu, Ring.inverse_mul_cancel A hA, mul_one, one_mul,
      sub_sub_cancel]
  have h2 : ‖Ring.inverse B‖ ≤ M + M * δ * ‖Ring.inverse B‖ := by
    calc ‖Ring.inverse B‖ = ‖Ring.inverse A - X * Ring.inverse B‖ := by rw [← hid]
      _ ≤ ‖Ring.inverse A‖ + ‖X * Ring.inverse B‖ := norm_sub_le _ _
      _ ≤ M + ‖X‖ * ‖Ring.inverse B‖ := add_le_add hM (norm_mul_le _ _)
      _ ≤ M + M * δ * ‖Ring.inverse B‖ := by gcongr
  rw [le_div_iff₀ (by linarith)]
  nlinarith

/-- **The inverse of a perturbation, `2 M` form**: if `A` is a unit with `‖A⁻¹‖ ≤ M` and
`M ‖B - A‖ ≤ 1/2`, then `B` is a unit with `‖B⁻¹‖ ≤ 2M`. -/
theorem isUnit_and_norm_ringInverse_le {R : Type*} [NormedRing R] [HasSummableGeomSeries R]
    {A B : R} (hA : IsUnit A) {M : ℝ} (hM : ‖Ring.inverse A‖ ≤ M) (hBA : M * ‖B - A‖ ≤ 1 / 2) :
    IsUnit B ∧ ‖Ring.inverse B‖ ≤ 2 * M := by
  obtain ⟨hB, hn⟩ := isUnit_and_norm_ringInverse_le_div hA hM le_rfl (by linarith)
  refine ⟨hB, hn.trans ?_⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hM
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left hBA hM0]

/-- **The Neumann bound**: in a complete normed `ℝ`-algebra with `‖1‖ ≤ 1`, for `‖T‖ ≤ σ < c`,
the element `c • 1 - T` is a unit and `‖(c • 1 - T)⁻¹‖ ≤ (c - σ)⁻¹`. -/
theorem isUnit_and_norm_ringInverse_smul_one_sub_le {R : Type*} [NormedRing R]
    [NormedAlgebra ℝ R] [CompleteSpace R] (h1 : ‖(1 : R)‖ ≤ 1) {T : R} {c σ : ℝ} (hT : ‖T‖ ≤ σ)
    (hc : σ < c) :
    IsUnit (c • (1 : R) - T) ∧ ‖Ring.inverse (c • (1 : R) - T)‖ ≤ (c - σ)⁻¹ := by
  have hc0 : 0 < c := ((norm_nonneg _).trans hT).trans_lt hc
  have hu : IsUnit (c • (1 : R)) := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact (isUnit_iff_ne_zero.2 hc0.ne').map (algebraMap ℝ R)
  have hinv : Ring.inverse (c • (1 : R)) = c⁻¹ • 1 := by
    rw [← hu.unit_spec, Ring.inverse_unit]
    exact Units.inv_eq_of_mul_eq_one_right (by
      rw [hu.unit_spec, smul_mul_smul_comm, mul_inv_cancel₀ hc0.ne', one_mul, one_smul])
  have hM : ‖Ring.inverse (c • (1 : R))‖ ≤ c⁻¹ := by
    rw [hinv, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hc0.le)]
    exact mul_le_of_le_one_right (inv_nonneg.2 hc0.le) h1
  obtain ⟨hB, hn⟩ := isUnit_and_norm_ringInverse_le_div (B := c • (1 : R) - T) (δ := σ) hu hM
    (by rw [sub_sub_cancel_left, norm_neg]; exact hT)
    (by rw [inv_mul_lt_iff₀ hc0, mul_one]; exact hc)
  refine ⟨hB, hn.trans (le_of_eq ?_)⟩
  have hcσ : c - σ ≠ 0 := (sub_pos.2 hc).ne'
  field_simp
