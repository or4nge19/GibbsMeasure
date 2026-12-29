/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.WeightedNorm
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Normed.Lp.PiLp
public import GibbsMeasure.Mathlib.Analysis.Complex.Polydisc

/-!
# Analytic differences in the weighted coefficient norm

Coefficientwise holomorphic Grassmann functions satisfy the Schwarz difference estimate in the
weighted coefficient norm, without a factor counting monomials. The proof uses the existing
finite `L¹` space of weighted coefficients. Weights may vanish, and scalar and odd terms are
retained.

* `ExteriorAlgebra.weightedCoeffNorm_sub_le_of_differentiableOn`: the Schwarz form, `2 K / R`
  times the displacement;
* `ExteriorAlgebra.weightedCoeffNorm_sub_le_mul_inv_sub_one`: the unit difference on the disc of
  radius `R > 1`, `‖F 1 - F 0‖_w ≤ K (R - 1)⁻¹` (NLM1's `‖C_r f‖ ≤ (r - 1)⁻¹ sup ‖f‖`).
-/

@[expose] public section

noncomputable section

open Module Metric Finset

namespace ExteriorAlgebra

variable {E M I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [AddCommGroup M] [Module ℂ M] [Fintype I] [LinearOrder I]

/-- A bounded coefficientwise holomorphic function gains the ratio of the displacement to the
analyticity radius in the weighted coefficient norm. The constant is independent of dimension.
-/
theorem weightedCoeffNorm_sub_le_of_differentiableOn (b : Basis I ℂ M) {w : I → ℝ}
    (hw : 0 ≤ w) {F : E → ExteriorAlgebra ℂ M} {c z : E} {R K : ℝ}
    (hF : ∀ S, DifferentiableOn ℂ (fun x ↦ b.ExteriorAlgebra.repr (F x) S) (ball c R))
    (hK : ∀ x ∈ ball c R, weightedCoeffNorm b w (F x) ≤ K) (hz : z ∈ ball c R) :
    weightedCoeffNorm b w (F z - F c) ≤ 2 * K / R * dist z c := by
  let T (x : ExteriorAlgebra ℂ M) : PiLp 1 (fun _ : Finset I ↦ ℂ) :=
    WithLp.toLp 1 fun S ↦ (∏ i ∈ S, w i : ℝ) • b.ExteriorAlgebra.repr x S
  have hnorm (x : ExteriorAlgebra ℂ M) : ‖T x‖ = weightedCoeffNorm b w x := by
    simp only [T, PiLp.norm_eq_of_L1, norm_smul,
      Real.norm_of_nonneg (prod_nonneg fun i _ ↦ hw i), weightedCoeffNorm, mul_comm]
  have hsub (x y : ExteriorAlgebra ℂ M) : T (x - y) = T x - T y := by
    ext S
    simp [T, map_sub, smul_sub]
  have hd : DifferentiableOn ℂ (fun x ↦ T (F x)) (ball c R) := by
    apply (PiLp.continuousLinearEquiv 1 ℂ
      (fun _ : Finset I ↦ ℂ)).symm.differentiable.comp_differentiableOn
    exact differentiableOn_pi.2 fun S ↦ (hF S).const_smul (∏ i ∈ S, w i)
  have hc : c ∈ ball c R := mem_ball_self (nonempty_ball.mp ⟨z, hz⟩)
  have hmaps : Set.MapsTo (fun x ↦ T (F x)) (ball c R) (closedBall (T (F c)) (2 * K)) := by
    intro x hx
    rw [mem_closedBall, dist_eq_norm]
    calc
      _ ≤ ‖T (F x)‖ + ‖T (F c)‖ := norm_sub_le _ _
      _ ≤ K + K := by rw [hnorm, hnorm]; exact add_le_add (hK x hx) (hK c hc)
      _ = 2 * K := (two_mul K).symm
  have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hmaps hz
  rwa [dist_eq_norm, ← hsub, hnorm] at h

/-- **The contour difference in the weighted coefficient norm** (NLM1 §5.2,
`‖C_r f‖ ≤ (r - 1)⁻¹ sup ‖f‖`): a coefficientwise holomorphic Grassmann function on the disc of
radius `R > 1`, bounded by `K` there, has `‖F 1 - F 0‖_w ≤ K (R - 1)⁻¹`. -/
theorem weightedCoeffNorm_sub_le_mul_inv_sub_one (b : Basis I ℂ M) {w : I → ℝ} (hw : 0 ≤ w)
    {F : ℂ → ExteriorAlgebra ℂ M} {R K : ℝ} (hR : 1 < R)
    (hF : ∀ S, DifferentiableOn ℂ (fun x ↦ b.ExteriorAlgebra.repr (F x) S) (ball 0 R))
    (hK : ∀ x ∈ ball (0 : ℂ) R, weightedCoeffNorm b w (F x) ≤ K) :
    weightedCoeffNorm b w (F 1 - F 0) ≤ K * (R - 1)⁻¹ := by
  let T (x : ExteriorAlgebra ℂ M) : PiLp 1 (fun _ : Finset I ↦ ℂ) :=
    WithLp.toLp 1 fun S ↦ (∏ i ∈ S, w i : ℝ) • b.ExteriorAlgebra.repr x S
  have hnorm (x : ExteriorAlgebra ℂ M) : ‖T x‖ = weightedCoeffNorm b w x := by
    simp only [T, PiLp.norm_eq_of_L1, norm_smul,
      Real.norm_of_nonneg (prod_nonneg fun i _ ↦ hw i), weightedCoeffNorm, mul_comm]
  have hsub (x y : ExteriorAlgebra ℂ M) : T (x - y) = T x - T y := by
    ext S
    simp [T, map_sub, smul_sub]
  have hd : DifferentiableOn ℂ (fun x ↦ T (F x)) (ball 0 R) := by
    apply (PiLp.continuousLinearEquiv 1 ℂ
      (fun _ : Finset I ↦ ℂ)).symm.differentiable.comp_differentiableOn
    exact differentiableOn_pi.2 fun S ↦ (hF S).const_smul (∏ i ∈ S, w i)
  have h := norm_sub_le_mul_inv_sub_one_of_ball hR hd fun x hx ↦ by rw [hnorm]; exact hK x hx
  rwa [← hsub, hnorm] at h

end ExteriorAlgebra
