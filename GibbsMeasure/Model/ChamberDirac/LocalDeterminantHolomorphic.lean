/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.LocalDeterminant
public import GibbsMeasure.Mathlib.Analysis.Complex.ParametricIntegral
public import GibbsMeasure.Mathlib.Analysis.Matrix.Parametrix.Holomorphic

/-!
# Holomorphy of the local determinant terms

FBM1 Proposition 6.1 (`prop:local-determinant-expansion`), analyticity: the local determinant
term `Ẽ = -i a b² ∫₀^∞ Tr [γ₅ 𝓑_y 𝒬 G_y 𝒬♯ 𝓑_y] dy` of a family `G_y(t)`, with block maps
`𝒬(t)`, `𝒬♯(t)`, is holomorphic in a complex parameter `t ∈ U` when the entries of `G_y(t)`,
`𝒬(t)`, `𝒬♯(t)` are, the entry sums `∑ᵢⱼ |G_y(t)(i, j)| ≤ T` and the compressed penalty pieces
`|𝒬♯(t) Q_x 𝒬(t)| ≤ q` are bounded uniformly in `t`, and `G(t)` is measurable in `y`
(`differentiableOn_localDeterminant`). FBM1: "the majorants are independent of `A` and integrable
in `y`. Each integrand is analytic in `A`; [...] The result is analytic." The integrand is a
polynomial in the entries (`Matrix.differentiableOn_mul_apply`), its majorant is
`4 q T (b² + y²)⁻¹` (`norm_trace_localDeterminant_integrand_le`), and a dominated integral of
holomorphic functions is holomorphic (`differentiableOn_integral_of_dominated`).

## References

* FBM1: *Chamber fermion locality and local integration*, §6, Proposition 6.1.
-/

@[expose] public section

noncomputable section

open Finset Matrix Complex MeasureTheory Set Filter

namespace AffineSignedPerm

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [Fintype V] {S P : Matrix ι ι ℂ}
  {U : Set ℂ}

/-- **FBM1 Proposition 6.1, analyticity** (`k ≥ 1`): if the entries of `G_y(t)`, `𝒬(t)` and
`𝒬♯(t)` are holomorphic on the open set `U` (for `y > 0`), `G(t)` is measurable in `y`, and
`∑ᵢⱼ |G_y(t)(i, j)| ≤ T`, `|(𝒬♯(t) Q_x 𝒬(t))(i, j)| ≤ q` uniformly on `U`, then the local
determinant term `Ẽ(t) = -i a b² ∫₀^∞ Tr [S 𝓑_y 𝒬(t) G_y(t) 𝒬♯(t) 𝓑_y] dy` is holomorphic on
`U`. -/
theorem differentiableOn_localDeterminant (hU : IsOpen U) (hS : S.IsHermitian)
    (hSS : S * S = 1) (hP : P.IsHermitian) (hPP : P * P = P) (hSP : S * P = P * S) {b c : ℝ}
    (hb : 0 < b) (hc : 0 ≤ c) (ab2 : ℝ) {Q : ℂ → Matrix ι V ℂ} {Q' : ℂ → Matrix V ι ℂ}
    {G : ℂ → ℝ → Matrix V V ℂ} (hQ : ∀ i j, DifferentiableOn ℂ (fun t ↦ Q t i j) U)
    (hQ' : ∀ i j, DifferentiableOn ℂ (fun t ↦ Q' t i j) U)
    (hG : ∀ y, 0 < y → ∀ i j, DifferentiableOn ℂ (fun t ↦ G t y i j) U)
    (hGm : ∀ t ∈ U, Measurable (G t)) {q T : ℝ} (hq0 : 0 ≤ q)
    (hq : ∀ t ∈ U, ∀ x i j, ‖(Q' t * penaltyPiece S 1 P x * Q t) i j‖ ≤ q)
    (hT : ∀ t ∈ U, ∀ y, 0 < y → ∑ i, ∑ j, ‖G t y i j‖ ≤ T) :
    DifferentiableOn ℂ (fun t ↦ localDeterminant S P b c ab2 (Q t) (Q' t) (G t)) U := by
  simp only [localDeterminant]
  refine DifferentiableOn.const_mul ?_ _
  refine differentiableOn_integral_of_dominated (bound := fun y ↦ T * (4 * q * (b ^ 2 + y ^ 2)⁻¹))
    hU (fun t ht ↦ (measurable_localDeterminant_integrand hb hc (Q t) (Q' t)
      (hGm t ht)).aestronglyMeasurable) ?_ ?_
    (((integrableOn_Ioi_inv_sq_add_sq hb).const_mul (4 * q)).const_mul T)
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y hy ↦ ?_)
    have hcst : ∀ (A : Matrix ι ι ℂ) i j, DifferentiableOn ℂ (fun _ : ℂ ↦ A i j) U :=
      fun A i j ↦ differentiableOn_const _
    simp only [trace, Matrix.diag]
    refine DifferentiableOn.fun_sum fun i _ ↦ ?_
    refine differentiableOn_mul_apply (hcst S) (fun i j ↦ differentiableOn_mul_apply
      (fun i j ↦ differentiableOn_mul_apply (fun i j ↦ differentiableOn_mul_apply
        (fun i j ↦ differentiableOn_mul_apply (hcst _) hQ i j) (hG y hy) i j) hQ' i j)
      (hcst _) i j) i i
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y hy t ht ↦ ?_)
    exact (norm_trace_localDeterminant_integrand_le hS hSS hP hPP hSP hb hc y (hq t ht)
      (G t y)).trans (mul_le_mul_of_nonneg_right (hT t ht y hy) (by positivity))

end AffineSignedPerm
