/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Analytic.ConstrainedSolution
public import GibbsMeasure.Mathlib.Analysis.Analytic.LinearizingChangeKernel
public import GibbsMeasure.Mathlib.Analysis.Matrix.ResponseKernel

/-!
# The response kernel of a constrained solution

For the constrained solution `ℋ(B) = Z(B) - H D(Z(B))`, `Z(B) = A₁(B) + H₁ B`, of
`GibbsMeasure.Mathlib.Analysis.Analytic.ConstrainedSolution` (T. Bałaban, CMP 102 (1985), 277,
(174)–(175)):

* `fderiv_sub_comp_linearizingChange`: `ℋ′(B) = (1 - H D′(Z)) (A₁′(B) + H₁)` (CMP 102 (182),
  RS6 (5.6));
* `isKernelBounded_measuredKernelOf_fderiv_constrainedSolution`: on lattice fields
  `I → ℂ`, `J → ℂ` with measures and normalizers, if the measured kernels of `𝔊`, of the
  Hessian kernel `W′(Z)`, of `H₁`, `H` and of `D′(Z)` are two-sided bounded by
  `b_𝔊, b_W, b_{H₁}, b_H, d₁` at rate `ρ` with `b_𝔊 b_W < 1`, then the measured kernel of the
  response `ℋ′(B)` is two-sided bounded by
  `(1 + b_H d₁) ((1 - b_𝔊 b_W)⁻¹ b_𝔊 b_W b_{H₁} + b_{H₁})`.

The linearised equation `(1 + 𝔊 W′(Z)) A₁′ = -𝔊 W′(Z) H₁`
(`one_add_comp_comp_fderiv_eq_of_eq_sub`) becomes an identity of measured kernels
(`Matrix.measuredKernelOf_comp`), which is solved in the two-sided norm
(`Matrix.IsKernelBounded.of_measuredMul_one_add_eq`); the response of the configuration is
`Matrix.IsKernelBounded.one_sub_mul_response`. Entrywise decay with the source measure
(the depth-free response kernel of the research note RS6 (5.8)) is then
`Matrix.norm_forwardKernel_apply_le`. The kernel bound of `D′(Z)` is
`isKernelBounded_measuredKernelOf_fderiv_linearizingChange`.
-/

@[expose] public section

open Metric Set
open scoped NNReal

section Derivative

variable {X C : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup C]
  [NormedSpace ℂ C]

/-- **The derivative of the constrained solution** (CMP 102 (182), RS6 (5.6)):
`ℋ′(B) = (1 - H D′(Z)) (A₁′(B) + H₁)`, `Z = A₁ B + H₁ B`. -/
theorem fderiv_sub_comp_linearizingChange (H H₁ : C →L[ℂ] X) {D : X → C} {A₁ : C → X}
    {B : C} (hA₁ : DifferentiableAt ℂ A₁ B) (hD : DifferentiableAt ℂ D (A₁ B + H₁ B)) :
    fderiv ℂ (fun B ↦ A₁ B + H₁ B - H (D (A₁ B + H₁ B))) B =
      (1 - H ∘L fderiv ℂ D (A₁ B + H₁ B)) ∘L (fderiv ℂ A₁ B + H₁) := by
  have hZ : HasFDerivAt (fun B ↦ A₁ B + H₁ B) (fderiv ℂ A₁ B + H₁) B :=
    hA₁.hasFDerivAt.add H₁.hasFDerivAt
  have h : HasFDerivAt (fun B ↦ A₁ B + H₁ B - H (D (A₁ B + H₁ B)))
      (fderiv ℂ A₁ B + H₁ - H ∘L fderiv ℂ D (A₁ B + H₁ B) ∘L (fderiv ℂ A₁ B + H₁)) B :=
    hZ.sub (H.hasFDerivAt.comp B (hD.hasFDerivAt.comp B hZ))
  rw [h.fderiv]
  ext1 v
  simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, one_apply_eq_self, map_add]
  abel

end Derivative

section Kernel

variable {I J P : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [PseudoMetricSpace P]

/-- **The response kernel of the constrained solution**: see the module documentation. -/
theorem isKernelBounded_measuredKernelOf_fderiv_constrainedSolution
    (𝔊 : (I → ℂ) →L[ℂ] (I → ℂ)) (H H₁ : (J → ℂ) →L[ℂ] (I → ℂ)) (j : I → ℂ)
    {W : (I → ℂ) → (I → ℂ)} {D : (I → ℂ) → (J → ℂ)} {A₁ : (J → ℂ) → (I → ℂ)}
    {U : Set (J → ℂ)} (hU : IsOpen U) (hA₁ : DifferentiableOn ℂ A₁ U)
    (heq : ∀ B ∈ U, A₁ B = j - 𝔊 (W (A₁ B + H₁ B))) {B : J → ℂ} (hB : B ∈ U)
    (hW : DifferentiableAt ℂ W (A₁ B + H₁ B)) (hD : DifferentiableAt ℂ D (A₁ B + H₁ B))
    {ρ : ℝ} (hρ : 0 ≤ ρ) {p : I → P} {pJ : J → P} {μ : I → ℝ} {μJ : J → ℝ}
    {WX WXs WY WYs : I → ℝ} {WJ WJs : J → ℝ} (hμ : ∀ x, μ x ≠ 0) (hμJ : ∀ c, μJ c ≠ 0)
    (hWX : ∀ x, WX x ≠ 0) (hWXs : ∀ x, WXs x ≠ 0) (hWY : ∀ x, WY x ≠ 0)
    (hWYs : ∀ x, WYs x ≠ 0) (hWJ : ∀ c, WJ c ≠ 0) (hWJs : ∀ c, WJs c ≠ 0)
    {bG bW bH₁ bH d₁ : ℝ≥0}
    (hG : Matrix.IsKernelBounded ρ p p μ μ WX WXs WY WYs (Matrix.measuredKernelOf μ 𝔊) bG)
    (hWk : Matrix.IsKernelBounded ρ p p μ μ WY WYs WX WXs
      (Matrix.measuredKernelOf μ (fderiv ℂ W (A₁ B + H₁ B))) bW)
    (hH₁ : Matrix.IsKernelBounded ρ p pJ μ μJ WX WXs WJ WJs (Matrix.measuredKernelOf μJ H₁) bH₁)
    (hH : Matrix.IsKernelBounded ρ p pJ μ μJ WX WXs WJ WJs (Matrix.measuredKernelOf μJ H) bH)
    (hD' : Matrix.IsKernelBounded ρ pJ p μJ μ WJ WJs WX WXs
      (Matrix.measuredKernelOf μ (fderiv ℂ D (A₁ B + H₁ B))) d₁)
    (hq : bG * bW < 1) :
    Matrix.IsKernelBounded ρ p pJ μ μJ WX WXs WJ WJs
      (Matrix.measuredKernelOf μJ
        (fderiv ℂ (fun B ↦ A₁ B + H₁ B - H (D (A₁ B + H₁ B))) B))
      ((1 + bH * d₁) * (1 / (1 - bG * bW) * (bG * bW * bH₁) + bH₁)) := by
  have hAB : DifferentiableAt ℂ A₁ B := (hA₁ B hB).differentiableAt (hU.mem_nhds hB)
  -- the linearised equation as an identity of measured kernels
  have e := one_add_comp_comp_fderiv_eq_of_eq_sub 𝔊 H₁ j hU hA₁ heq hB hW
  have hK := congrArg (Matrix.measuredKernelOf μJ) e
  rw [Matrix.measuredKernelOf_comp hμ, Matrix.measuredKernelOf_add,
    ContinuousLinearMap.one_def, Matrix.measuredKernelOf_id, Matrix.measuredKernelOf_comp hμ,
    Matrix.measuredKernelOf_neg, Matrix.measuredKernelOf_comp hμ,
    Matrix.measuredKernelOf_comp hμ, ← Matrix.measuredMul_assoc] at hK
  have hGW := hG.mul hρ hWY hWYs hWk
  have hRHS := (hGW.mul hρ hWX hWXs hH₁).neg
  have hA := hGW.of_measuredMul_one_add_eq hρ hμ hWX hWXs hq hRHS hK
  -- the response of the unlinearised variable and of the configuration
  have hR := hA.add hH₁
  rw [← Matrix.measuredKernelOf_add] at hR
  have hfd := fderiv_sub_comp_linearizingChange H H₁ hAB hD
  rw [hfd, Matrix.measuredKernelOf_comp hμ, Matrix.measuredKernelOf_sub,
    ContinuousLinearMap.one_def, Matrix.measuredKernelOf_id, Matrix.measuredKernelOf_comp hμJ]
  exact hH.one_sub_mul_response hρ hμ hWX hWXs hWJ hWJs hD' hR

end Kernel
