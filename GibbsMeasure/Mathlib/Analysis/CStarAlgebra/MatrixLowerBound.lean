/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Matrices bounded below in `L²`

A square matrix with `‖v‖ ≤ K ‖A v‖` for every `v` (in the `L²` norms) is invertible and its
inverse has `L²` operator norm at most `K` (`Matrix.isUnit_and_l2_opNorm_inv_le_of_sum_norm_sq_le`);
a perturbation `B` of such a matrix with `‖B - A‖ K ≤ 1/2` has `‖B⁻¹‖ ≤ 2 K`
(`Matrix.isUnit_and_l2_opNorm_inv_le_of_l2_opNorm_sub_le`).
Strict accretivity with constant `c > 0` gives the inverse bound `c⁻¹`
(`Matrix.l2_opNorm_inv_le_of_mul_re_dotProduct_le`).

Searched: Mathlib `d13f23b7` has `Matrix.mulVec_injective_iff_isUnit` and the Neumann series in
complete normed rings (`Units.add`), but no operator-norm bound for the inverse of a matrix
bounded below.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- **A matrix bounded below is invertible**: if `‖v‖² ≤ K² ‖A v‖²` for every `v`, `K ≥ 0`, then
`A` is a unit and `‖A⁻¹‖ ≤ K`. -/
theorem isUnit_and_l2_opNorm_inv_le_of_sum_norm_sq_le {A : Matrix n n 𝕜} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ v : n → 𝕜, ∑ i, ‖v i‖ ^ 2 ≤ K ^ 2 * ∑ i, ‖(A *ᵥ v) i‖ ^ 2) :
    IsUnit A ∧ ‖A⁻¹‖ ≤ K := by
  have hinj : Function.Injective A.mulVec := by
    intro f g hfg
    have h1 := h (f - g)
    rw [mulVec_sub, hfg, sub_self] at h1
    simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sum_const_zero, mul_zero] at h1
    have h' : ∀ a ∈ univ, ‖(f - g) a‖ ^ 2 = 0 :=
      (sum_eq_zero_iff_of_nonneg fun _ _ ↦ by positivity).1 (le_antisymm h1
        (sum_nonneg fun _ _ ↦ by positivity))
    funext a
    have := h' a (mem_univ _)
    rw [sq_eq_zero_iff, norm_eq_zero, Pi.sub_apply, sub_eq_zero] at this
    exact this
  have hA : IsUnit A := mulVec_injective_iff_isUnit.1 hinj
  refine ⟨hA, l2_opNorm_le_of_sum_norm_mulVec_sq_le hK fun v ↦ ?_⟩
  have h1 := h (A⁻¹ *ᵥ v)
  rwa [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det A).1 hA), one_mulVec] at h1

/-- **A perturbation of a matrix bounded below**: if `‖v‖² ≤ K² ‖A v‖²` for every `v`, `K ≥ 0`,
and `‖B - A‖ K ≤ 1/2`, then `B` is a unit and `‖B⁻¹‖ ≤ 2 K`. -/
theorem isUnit_and_l2_opNorm_inv_le_of_l2_opNorm_sub_le {A B : Matrix n n 𝕜} {K : ℝ}
    (hK : 0 ≤ K) (h : ∀ v : n → 𝕜, ∑ i, ‖v i‖ ^ 2 ≤ K ^ 2 * ∑ i, ‖(A *ᵥ v) i‖ ^ 2)
    (hBA : ‖B - A‖ * K ≤ 1 / 2) : IsUnit B ∧ ‖B⁻¹‖ ≤ 2 * K := by
  refine isUnit_and_l2_opNorm_inv_le_of_sum_norm_sq_le (by positivity) fun v ↦ ?_
  set x : EuclideanSpace 𝕜 n := WithLp.toLp 2 v
  set y : EuclideanSpace 𝕜 n := WithLp.toLp 2 (A *ᵥ v)
  set z : EuclideanSpace 𝕜 n := WithLp.toLp 2 (B *ᵥ v)
  set u : EuclideanSpace 𝕜 n := WithLp.toLp 2 ((B - A) *ᵥ v)
  have hx : ∑ i, ‖v i‖ ^ 2 = ‖x‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]
  have hy : ∑ i, ‖(A *ᵥ v) i‖ ^ 2 = ‖y‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]
  have hz : ∑ i, ‖(B *ᵥ v) i‖ ^ 2 = ‖z‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]
  have hu : ‖u‖ ≤ ‖B - A‖ * ‖x‖ := by
    have h1 := sum_norm_mulVec_sq_le (B - A) v
    have hu2 : ∑ i, ‖((B - A) *ᵥ v) i‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
    rw [hu2, hx, ← mul_pow] at h1
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 h1
  have hyz : y = z - u := by
    simp only [y, z, u, sub_mulVec, WithLp.toLp_sub]
    abel
  have hxy : ‖x‖ ≤ K * ‖y‖ := by
    have h1 := h v
    rw [hx, hy, ← mul_pow] at h1
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 h1
  have hyz' : ‖y‖ ≤ ‖z‖ + ‖u‖ := by rw [hyz]; exact norm_sub_le _ _
  have hkey : ‖x‖ ≤ 2 * K * ‖z‖ := by
    have h1 : ‖x‖ ≤ K * ‖z‖ + K * ‖u‖ := by nlinarith
    have h2 : K * ‖u‖ ≤ 1 / 2 * ‖x‖ := by
      calc K * ‖u‖ ≤ K * (‖B - A‖ * ‖x‖) := mul_le_mul_of_nonneg_left hu hK
        _ = (‖B - A‖ * K) * ‖x‖ := by ring
        _ ≤ 1 / 2 * ‖x‖ := mul_le_mul_of_nonneg_right hBA (norm_nonneg _)
    linarith
  rw [hx, hz, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hkey 2

/-- Strict accretivity controls the inverse in the `L²` operator norm. -/
theorem l2_opNorm_inv_le_of_mul_re_dotProduct_le {A : Matrix n n 𝕜} {c : ℝ} (hc : 0 < c)
    (hA : ∀ v, c * ∑ i, ‖v i‖ ^ 2 ≤ RCLike.re (star v ⬝ᵥ (A *ᵥ v))) :
    ‖A⁻¹‖ ≤ c⁻¹ := by
  refine (isUnit_and_l2_opNorm_inv_le_of_sum_norm_sq_le (inv_nonneg.mpr hc.le)
    fun v ↦ ?_).2
  have h := sq_mul_sum_norm_sq_le_sum_norm_mulVec_sq hc.le v (hA v)
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ hc2]
  simpa only [mul_comm] using h

end Matrix
