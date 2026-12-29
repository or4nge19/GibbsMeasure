/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Complex.PolydiscCauchyCoeff
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The Taylor coefficients of a parametric integral of holomorphic functions

For `F : (ι → ℂ) → ℂ`, `ι` finite, `T_m F` is the Taylor polynomial of order `m` at `0`
(`GibbsMeasure.Mathlib.Analysis.Complex.PolydiscTaylor`). Let `μ` be a finite measure on `Ω` and
`H x` holomorphic on the polydisc `∏ᵢ {|zᵢ| < Rᵢ}` for every `x`, strongly measurable in `x` and
bounded on a torus `|zᵢ| = rᵢ`, `0 < rᵢ < Rᵢ`. If `z ↦ ∫ H x z dμ` is holomorphic on the polydisc,
the coefficients of its Taylor polynomial are the integrals of the coefficients of the `T_m (H x)`:
Cauchy's coefficient formula (`coeff_sum_taylor_mul_prod_pow_eq_setIntegral`) on both sides and
Fubini on `[0, 2π]^ι × Ω`.

* `coeff_sum_taylor_integral_eq_integral_coeff`: `(T_m ∫ H x dμ)_α = ∫ (T_m H x)_α dμ` for
  `|α| ≤ m`.

The holomorphy of the integral on the polydisc is a hypothesis here.
-/

@[expose] public section

open Finset Metric MeasureTheory MvPolynomial
open scoped Real

variable {ι : Type*} [Fintype ι]

/-- **The Taylor coefficients of a parametric integral**: let `μ` be a finite measure on `Ω`,
`0 < rᵢ < Rᵢ`, and `H x` holomorphic on the polydisc `∏ᵢ {|zᵢ| < Rᵢ}` for every `x`, with
`x ↦ H x z` strongly measurable and `‖H x z‖ ≤ B` at every point `z` of the torus `|zᵢ| = rᵢ`. If
`z ↦ ∫ H x z dμ` is holomorphic on the polydisc (a hypothesis), then for `|α| ≤ m` the coefficient
of its Taylor polynomial of order `m` at `0` is the integral of the coefficients of the Taylor
polynomials of the `H x`: `(T_m ∫ H x dμ)_α = ∫ (T_m H x)_α dμ`. -/
theorem coeff_sum_taylor_integral_eq_integral_coeff [DecidableEq ι] {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {r R : ι → ℝ} (hr : ∀ i, 0 < r i)
    (hrR : ∀ i, r i < R i) {H : Ω → (ι → ℂ) → ℂ}
    (hH : ∀ x, DifferentiableOn ℂ (H x) (Set.univ.pi fun i => ball 0 (R i)))
    (hHm : ∀ z : ι → ℂ, (∀ i, ‖z i‖ = r i) → StronglyMeasurable fun x => H x z) {B : ℝ}
    (hB : ∀ x (z : ι → ℂ), (∀ i, ‖z i‖ = r i) → ‖H x z‖ ≤ B)
    (hI : DifferentiableOn ℂ (fun z => ∫ x, H x z ∂μ) (Set.univ.pi fun i => ball 0 (R i)))
    {m : ℕ} {α : ι →₀ ℕ} (hα : α.degree ≤ m) :
    (∑ n ∈ range (m + 1), ∑ v : Fin n → ι, C (((n.factorial : ℂ))⁻¹ *
        iteratedFDeriv ℂ n (fun z => ∫ x, H x z ∂μ) 0 (fun l => Pi.single (v l) 1)) *
          ∏ l, X (v l)).coeff α =
      ∫ x, (∑ n ∈ range (m + 1), ∑ v : Fin n → ι, C (((n.factorial : ℂ))⁻¹ *
        iteratedFDeriv ℂ n (H x) 0 (fun l => Pi.single (v l) 1)) * ∏ l, X (v l)).coeff α ∂μ := by
  have hu : ∀ (θ : ι → ℝ) (i : ι), ‖(r i : ℂ) * Complex.exp (θ i * Complex.I)‖ = r i := by
    intro θ i
    rw [norm_mul, Complex.norm_of_nonneg (hr i).le, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hexp : ∀ θ : ι → ℝ, ‖∏ i, Complex.exp (-(α i * θ i * Complex.I))‖ = 1 := by
    intro θ
    rw [Complex.norm_prod]
    refine prod_eq_one fun i _ => ?_
    have h : -((α i : ℂ) * (θ i : ℂ) * Complex.I) = ((-(α i * θ i) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [h, Complex.norm_exp_ofReal_mul_I]
  have hz : Continuous fun θ : ι → ℝ => fun i => (r i : ℂ) * Complex.exp (θ i * Complex.I) := by
    fun_prop
  have he : Continuous fun θ : ι → ℝ => ∏ i, Complex.exp (-(α i * θ i * Complex.I)) := by
    fun_prop
  have hmem : ∀ θ : ι → ℝ, (fun i => (r i : ℂ) * Complex.exp (θ i * Complex.I)) ∈
      Set.univ.pi fun i => ball (0 : ℂ) (R i) :=
    fun θ i _ => mem_ball_zero_iff.2 ((hu θ i).trans_lt (hrR i))
  have : IsFiniteMeasure
      ((volume : Measure (ι → ℝ)).restrict (Set.Icc (0 : ι → ℝ) (fun _ => 2 * π))) :=
    isFiniteMeasure_restrict.2 measure_Icc_lt_top.ne
  have hint : Integrable (Function.uncurry fun (θ : ι → ℝ) (x : Ω) =>
      H x (fun i => (r i : ℂ) * Complex.exp (θ i * Complex.I)) *
        ∏ i, Complex.exp (-(α i * θ i * Complex.I)))
      (((volume : Measure (ι → ℝ)).restrict (Set.Icc (0 : ι → ℝ) (fun _ => 2 * π))).prod μ) := by
    refine Integrable.of_bound (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (fun x => ((hH x).continuousOn.comp_continuous hz hmem).mul he)
      (fun θ => (hHm _ (hu θ)).mul_const _)).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun p => ?_)
    change ‖H p.2 (fun i => (r i : ℂ) * Complex.exp (p.1 i * Complex.I)) *
      ∏ i, Complex.exp (-(α i * p.1 i * Complex.I))‖ ≤ B
    rw [norm_mul, hexp, mul_one]
    exact hB _ _ (hu p.1)
  have h1 := coeff_sum_taylor_mul_prod_pow_eq_setIntegral hr hrR hI hα
  have h2 := fun x => coeff_sum_taylor_mul_prod_pow_eq_setIntegral hr hrR (hH x) hα
  have hP : ∏ i, (r i : ℂ) ^ α i ≠ 0 :=
    prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (Complex.ofReal_ne_zero.2 (hr i).ne')
  refine mul_right_cancel₀ hP ?_
  calc _ = ((2 * π : ℂ) ^ Fintype.card ι)⁻¹ * ∫ θ in Set.Icc (0 : ι → ℝ) (fun _ => 2 * π),
        ∫ x, H x (fun i => (r i : ℂ) * Complex.exp (θ i * Complex.I)) *
          ∏ i, Complex.exp (-(α i * θ i * Complex.I)) ∂μ := by
        rw [h1]
        congr 1
        exact integral_congr_ae (Filter.Eventually.of_forall fun θ =>
          (integral_mul_const _ _).symm)
    _ = ((2 * π : ℂ) ^ Fintype.card ι)⁻¹ * ∫ x, (∫ θ in Set.Icc (0 : ι → ℝ) (fun _ => 2 * π),
        H x (fun i => (r i : ℂ) * Complex.exp (θ i * Complex.I)) *
          ∏ i, Complex.exp (-(α i * θ i * Complex.I))) ∂μ := by
        rw [integral_integral_swap hint]
    _ = ∫ x, (∑ n ∈ range (m + 1), ∑ v : Fin n → ι, C (((n.factorial : ℂ))⁻¹ *
          iteratedFDeriv ℂ n (H x) 0 (fun l => Pi.single (v l) 1)) * ∏ l, X (v l)).coeff α *
            ∏ i, (r i : ℂ) ^ α i ∂μ := by
        rw [← integral_const_mul]
        exact integral_congr_ae (Filter.Eventually.of_forall fun x => (h2 x).symm)
    _ = (∫ x, (∑ n ∈ range (m + 1), ∑ v : Fin n → ι, C (((n.factorial : ℂ))⁻¹ *
          iteratedFDeriv ℂ n (H x) 0 (fun l => Pi.single (v l) 1)) * ∏ l, X (v l)).coeff α ∂μ) *
            ∏ i, (r i : ℂ) ^ α i := integral_mul_const _ _
  rfl
