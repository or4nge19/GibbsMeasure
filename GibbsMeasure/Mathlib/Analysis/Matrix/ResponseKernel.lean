/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.MeasuredKernel

/-!
# The response kernel of a linearised variational equation

Let the field index set `I` carry a measure `μ` and two pairs of normalizers: `(W_X, W_X⋆)` for
the configurations and `(W_Y, W_Y⋆)` for the forces; the source index set `J` carries `μ_J` and
`(W_J, W_J⋆)`. For a Green kernel `G : Y → X`, the Hessian kernel `W : X → Y` of the nonlinear
remainder at the solution, a second-order kernel `Δ₂ : X → Y` and the minimiser `H₀ : J → X`, the
derivative `𝔄` of the solution of the variational equation with respect to its datum solves

  `(𝟙 + G ⋆ W) ⋆ 𝔄 = G ⋆ Δ₂ ⋆ H₀ - G ⋆ W ⋆ H₀`

(T. Bałaban, CMP 102 (1985), 277, (184); the research note RS6 (5.2)), in the measured products
of `GibbsMeasure.Mathlib.Analysis.Matrix.MeasuredKernel`. In the two-sided norm at rate `ρ`:

* `Matrix.IsKernelBounded.of_response`: if `G`, `W`, `Δ₂`, `H₀` are bounded by `b_G`, `b_W`,
  `b_Δ`, `b_H` and `b_G b_W < 1`, then `𝔄` is bounded by
  `(1 - b_G b_W)⁻¹ b_G (b_Δ + b_W) b_H` (RS6 (5.4));
* the response `ℛ = 𝔄 + H₀` of the unlinearised variable is bounded by that plus `b_H`
  (`Matrix.IsKernelBounded.add`, RS6 (5.5));
* `Matrix.IsKernelBounded.one_sub_mul_response`: the response of the configuration,
  `(𝟙 - H ⋆ D′) ⋆ ℛ`, is bounded by `(1 + b_{H} d₁) b_ℛ` for `H`, `D′` bounded by `b_H`, `d₁`
  (RS6 (5.6)–(5.7)).

The entries of the response kernel then decay at rate `ρ` with the source measure
(`Matrix.norm_forwardKernel_apply_le`, RS6 (5.8)). No constant depends on the index sets: on the
nested domains of a multiscale geometry they are independent of the depth, the volume and the
domains once the inputs are.
-/

@[expose] public section

open scoped NNReal

namespace Matrix

variable {I J P R : Type*} [PseudoMetricSpace P] [NormedRing R] [NormedAlgebra ℝ R] [Fintype I]
  [Fintype J] [DecidableEq I]

/-- **The response kernel of the linearised variational equation** (CMP 102 (184), RS6 (5.4)):
see the module documentation. -/
theorem IsKernelBounded.of_response [NormOneClass R] [CompleteSpace R] [IsStablyFiniteRing R]
    {ρ : ℝ} (hρ : 0 ≤ ρ) {p : I → P} {pJ : J → P} {μ : I → ℝ} {μJ : J → ℝ}
    {WX WXs WY WYs : I → ℝ} {WJ WJs : J → ℝ} (hμ : ∀ x, μ x ≠ 0) (hWX : ∀ x, WX x ≠ 0)
    (hWXs : ∀ x, WXs x ≠ 0) (hWY : ∀ x, WY x ≠ 0) (hWYs : ∀ x, WYs x ≠ 0)
    {G Wk D2 : Matrix I I R} {H₀ A : Matrix I J R} {bG bW bD bH : ℝ≥0}
    (hG : IsKernelBounded ρ p p μ μ WX WXs WY WYs G bG)
    (hWk : IsKernelBounded ρ p p μ μ WY WYs WX WXs Wk bW)
    (hD2 : IsKernelBounded ρ p p μ μ WY WYs WX WXs D2 bD)
    (hH₀ : IsKernelBounded ρ p pJ μ μJ WX WXs WJ WJs H₀ bH) (hq : bG * bW < 1)
    (hA : measuredMul μ (measuredOne μ + measuredMul μ G Wk) A =
      measuredMul μ (measuredMul μ G D2) H₀ - measuredMul μ (measuredMul μ G Wk) H₀) :
    IsKernelBounded ρ p pJ μ μJ WX WXs WJ WJs A (1 / (1 - bG * bW) * (bG * (bD + bW) * bH)) := by
  have hK := hG.mul hρ hWY hWYs hWk
  have hY : IsKernelBounded ρ p pJ μ μJ WX WXs WJ WJs
      (measuredMul μ (measuredMul μ G D2) H₀ - measuredMul μ (measuredMul μ G Wk) H₀)
      (bG * (bD + bW) * bH) := by
    have h1 := (hG.mul hρ hWY hWYs hD2).mul hρ hWX hWXs hH₀
    have h2 := hK.mul hρ hWX hWXs hH₀
    refine (h1.sub h2).mono (le_of_eq ?_)
    ring
  exact hK.of_measuredMul_one_add_eq hρ hμ hWX hWXs hq hY hA

/-- **The response of the configuration** (RS6 (5.6)–(5.7)): for the linearising change
`ℋ = Z - H D(Z)`, `D_B ℋ = (𝟙 - H ⋆ D′) ⋆ ℛ` is bounded by `(1 + b_H d₁) b_ℛ`. -/
theorem IsKernelBounded.one_sub_mul_response {C : Type*} [Fintype C] [DecidableEq C] {ρ : ℝ}
    (hρ : 0 ≤ ρ) {p : I → P} {pC : C → P} {pJ : J → P} {μ : I → ℝ} {μC : C → ℝ} {μJ : J → ℝ}
    {WX WXs : I → ℝ} {WC WCs : C → ℝ} {WJ WJs : J → ℝ} (hμ : ∀ x, μ x ≠ 0)
    (hWX : ∀ x, WX x ≠ 0) (hWXs : ∀ x, WXs x ≠ 0) (hWC : ∀ c, WC c ≠ 0)
    (hWCs : ∀ c, WCs c ≠ 0) {H : Matrix I C R} {D' : Matrix C I R} {ℛ : Matrix I J R}
    {bH d₁ bR : ℝ≥0} (hH : IsKernelBounded ρ p pC μ μC WX WXs WC WCs H bH)
    (hD' : IsKernelBounded ρ pC p μC μ WC WCs WX WXs D' d₁)
    (hℛ : IsKernelBounded ρ p pJ μ μJ WX WXs WJ WJs ℛ bR) :
    IsKernelBounded ρ p pJ μ μJ WX WXs WJ WJs
      (measuredMul μ (measuredOne μ - measuredMul μC H D') ℛ) ((1 + bH * d₁) * bR) := by
  have e : measuredMul μ (measuredOne μ - measuredMul μC H D') ℛ =
      ℛ - measuredMul μ (measuredMul μC H D') ℛ := by
    rw [measuredMul, Matrix.sub_mul, Matrix.sub_mul, ← measuredMul, ← measuredMul,
      measuredOne_measuredMul hμ]
  rw [e]
  have h2 := (hH.mul hρ hWC hWCs hD').mul hρ hWX hWXs hℛ
  refine (hℛ.sub h2).mono (le_of_eq ?_)
  ring

end Matrix
