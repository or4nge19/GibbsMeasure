/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Probability.Distributions.Gaussian.LogSobolev
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# A reverse Hölder inequality for log-concave measures

Let the probability measure `ρ` have the density `exp (-V)`, for a convex `V`, and let `B ≥ 1` be a
function whose second derivative is at most that of `V`. Then

`(1 - α) (∫ B ^ α ∂ρ) (∫ B ^ (-α) ∂ρ) ≤ 1` for `0 ≤ α ≤ 1`,

with no constant that depends on the dimension (`integral_rpow_mul_integral_rpow_neg_le`; relative
to a Gaussian measure, `IsGaussian.integral_rpow_mul_integral_rpow_neg_le`). Hence `B` cannot be
large on a set of positive mass when the mean of `B⁻¹` is bounded below. The proof applies the
Brascamp–Lieb inequality to `B ^ (-α)` under the measure with the density `B ^ α` relative to `ρ`,
which is log-concave as well.

The case `α = 1 / 2`, with this proof, is in the Lean proof edition cited below.

## References

* S. Franz, G. Parisi, F. Ricci-Tersenghi, *Replica symmetry breaking in long-range spin glasses:
  the Dyson hierarchical model and the one-dimensional ring, with and without a random field*,
  arXiv:2612.47081 (2026), and its Lean proof edition *Overlap fluctuations in a Gaussian field*
-/

public section

open MeasureTheory Real

namespace ProbabilityTheory

section Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {V B : E → ℝ}

theorem fderiv_fderiv_log (hB : ContDiff ℝ 2 B) (hB₀ : ∀ x, B x ≠ 0) (x ξ : E) :
    fderiv ℝ (fderiv ℝ fun x ↦ log (B x)) x ξ ξ =
      (B x)⁻¹ * fderiv ℝ (fderiv ℝ B) x ξ ξ - ((B x)⁻¹ * fderiv ℝ B x ξ) ^ 2 := by
  have hd := hB.differentiable two_ne_zero
  have hd' := (hB.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have h₁ : (fderiv ℝ fun x ↦ log (B x)) = fun x ↦ (B x)⁻¹ • fderiv ℝ B x :=
    funext fun x ↦ ((hd x).hasFDerivAt.log (hB₀ x)).fderiv
  have h₂ : HasFDerivAt (fun x ↦ (B x)⁻¹) (-(B x ^ 2)⁻¹ • fderiv ℝ B x) x :=
    (hasDerivAt_inv (hB₀ x)).comp_hasFDerivAt x (hd x).hasFDerivAt
  rw [h₁, (h₂.fun_smul (hd' x).hasFDerivAt).fderiv]
  simp
  ring

/-- The second derivative of `V - α log B` controls the derivative of `B ^ (-α)`. -/
theorem two_mul_fderiv_rpow_neg_le (hV : ContDiff ℝ 2 V) (hB : ContDiff ℝ 2 B)
    (hB₁ : ∀ x, 1 ≤ B x) (hconv : ∀ x ξ, 0 ≤ fderiv ℝ (fderiv ℝ V) x ξ ξ)
    (hess : ∀ x ξ, fderiv ℝ (fderiv ℝ B) x ξ ξ ≤ fderiv ℝ (fderiv ℝ V) x ξ ξ) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (x ξ : E) :
    2 * fderiv ℝ (fun x ↦ B x ^ (-α)) x ξ ≤
      fderiv ℝ (fderiv ℝ fun x ↦ V x - α * log (B x)) x ξ ξ + α * (B x ^ (-α)) ^ 2 := by
  have hB₀ (x : E) : 0 < B x := one_pos.trans_le (hB₁ x)
  have hd := hB.differentiable two_ne_zero
  have hl : ContDiff ℝ 2 fun x ↦ log (B x) := hB.log fun x ↦ (hB₀ x).ne'
  have h₁ : fderiv ℝ (fun x ↦ B x ^ (-α)) x ξ =
      -(α * (B x ^ (-α) * ((B x)⁻¹ * fderiv ℝ B x ξ))) := by
    rw [((hd x).hasFDerivAt.rpow_const (.inl (hB₀ x).ne')).fderiv, rpow_sub_one (hB₀ x).ne']
    simp
    ring
  have h₂ : fderiv ℝ (fderiv ℝ fun x ↦ V x - α * log (B x)) x ξ ξ =
      fderiv ℝ (fderiv ℝ V) x ξ ξ - α * ((B x)⁻¹ * fderiv ℝ (fderiv ℝ B) x ξ ξ -
        ((B x)⁻¹ * fderiv ℝ B x ξ) ^ 2) := by
    rw [← fderiv_fderiv_log hB (fun x ↦ (hB₀ x).ne')]
    have h₃ : (fderiv ℝ fun x ↦ V x - α * log (B x)) =
        fun x ↦ fderiv ℝ V x - α • fderiv ℝ (fun x ↦ log (B x)) x := funext fun x ↦ by
      rw [fderiv_fun_sub (hV.differentiable two_ne_zero x)
        ((hl.differentiable two_ne_zero x).const_mul α),
        fderiv_const_mul (hl.differentiable two_ne_zero x)]
    have hV' := (hV.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
    have hl' := (hl.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
    rw [h₃, ((hV' x).hasFDerivAt.fun_sub ((hl' x).hasFDerivAt.fun_const_smul α)).fderiv]
    simp
  rw [h₁, h₂]
  set w := (B x)⁻¹ * fderiv ℝ B x ξ
  have h₄ : α * ((B x)⁻¹ * fderiv ℝ (fderiv ℝ B) x ξ ξ) ≤ fderiv ℝ (fderiv ℝ V) x ξ ξ := by
    have h₅ : (B x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (hB₁ x)
    have h₆ : 0 ≤ (B x)⁻¹ := (inv_pos.2 (hB₀ x)).le
    calc α * ((B x)⁻¹ * fderiv ℝ (fderiv ℝ B) x ξ ξ)
        ≤ α * ((B x)⁻¹ * fderiv ℝ (fderiv ℝ V) x ξ ξ) := by gcongr; exact hess x ξ
      _ ≤ 1 * (1 * fderiv ℝ (fderiv ℝ V) x ξ ξ) := by
          have := hconv x ξ
          gcongr
      _ = _ := by ring
  nlinarith [mul_nonneg hα₀ (sq_nonneg (B x ^ (-α) + w))]

end Calculus

section Measure

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {B : Ω → ℝ} {α : ℝ}

theorem exp_mul_log_eq_rpow {b : ℝ} (hb : 1 ≤ b) (α : ℝ) : exp (α * log b) = b ^ α := by
  rw [rpow_def_of_pos (one_pos.trans_le hb), mul_comm]

theorem integrable_rpow_neg_sq [IsFiniteMeasure ρ] (hB : Measurable B) (hB₁ : ∀ x, 1 ≤ B x)
    (hα₀ : 0 ≤ α) : Integrable (fun x ↦ α * (B x ^ (-α)) ^ 2) ρ := by
  refine (Integrable.of_bound ((hB.pow_const _).pow_const 2).aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ ?_)).const_mul α
  have h : 0 ≤ B x ^ (-α) := rpow_nonneg (one_pos.le.trans (hB₁ x)) _
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact pow_le_one₀ h (rpow_le_one_of_one_le_of_nonpos (hB₁ x) (neg_nonpos.2 hα₀))

/-- The step from the Brascamp–Lieb inequality for `B ^ (-α)` under the measure of density `B ^ α`
to the reverse Hölder inequality. -/
theorem integral_rpow_mul_integral_rpow_neg_le_of_variance_le [IsProbabilityMeasure ρ]
    (hB : Measurable B) (hB₁ : ∀ x, 1 ≤ B x) (hα₀ : 0 ≤ α) (hi : Integrable (fun x ↦ B x ^ α) ρ)
    (h : Var[fun x ↦ B x ^ (-α); ρ.tilted fun x ↦ α * log (B x)] ≤
      ∫ x, α * (B x ^ (-α)) ^ 2 ∂ρ.tilted fun x ↦ α * log (B x)) :
    (1 - α) * ((∫ x, B x ^ α ∂ρ) * ∫ x, B x ^ (-α) ∂ρ) ≤ 1 := by
  have he (x : Ω) : exp (α * log (B x)) = B x ^ α := exp_mul_log_eq_rpow (hB₁ x) α
  have hB₀ (x : Ω) : 0 < B x := one_pos.trans_le (hB₁ x)
  have hi' : Integrable (fun x ↦ exp (α * log (B x))) ρ := by simpa only [he] using hi
  have := isProbabilityMeasure_tilted hi'
  have hZ : 0 < ∫ x, B x ^ α ∂ρ := by simpa only [he] using integral_exp_pos hi'
  have h₁ : ∫ x, B x ^ (-α) ∂ρ.tilted (fun x ↦ α * log (B x)) = (∫ x, B x ^ α ∂ρ)⁻¹ := by
    rw [integral_tilted]
    simp only [he, smul_eq_mul, div_mul_eq_mul_div, ← rpow_add (hB₀ _), add_neg_cancel, rpow_zero,
      integral_const, probReal_univ, one_div, one_mul]
  have h₂ : ∫ x, (B x ^ (-α)) ^ 2 ∂ρ.tilted (fun x ↦ α * log (B x)) =
      (∫ x, B x ^ (-α) ∂ρ) * (∫ x, B x ^ α ∂ρ)⁻¹ := by
    rw [integral_tilted, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [he, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_eq_mul_inv, sq, ← mul_assoc, ← rpow_add (hB₀ x), add_neg_cancel,
      rpow_zero, one_mul]
  have hL : MemLp (fun x ↦ B x ^ (-α)) 2 (ρ.tilted fun x ↦ α * log (B x)) :=
    MemLp.of_bound (hB.pow_const _).aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (hB₀ x).le _)]
      exact rpow_le_one_of_one_le_of_nonpos (hB₁ x) (neg_nonpos.2 hα₀))
  rw [variance_eq_sub hL, integral_const_mul] at h
  simp only [Pi.pow_apply] at h
  rw [h₁, h₂] at h
  set Z := ∫ x, B x ^ α ∂ρ
  set I := ∫ x, B x ^ (-α) ∂ρ
  have h₃ : (1 - α) * (I * Z⁻¹) ≤ Z⁻¹ ^ 2 := by linarith
  have h₄ := mul_le_mul_of_nonneg_right h₃ (sq_nonneg Z)
  have h₅ : Z⁻¹ * Z = 1 := inv_mul_cancel₀ hZ.ne'
  calc (1 - α) * (Z * I) = (1 - α) * (I * (Z⁻¹ * Z)) * Z := by rw [h₅]; ring
    _ = (1 - α) * (I * Z⁻¹) * Z ^ 2 := by ring
    _ ≤ Z⁻¹ ^ 2 * Z ^ 2 := h₄
    _ = 1 := by rw [← mul_pow, h₅, one_pow]

end Measure

section Main

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {V B : E → ℝ} {α : ℝ}

/-- **A reverse Hölder inequality for log-concave measures.** If the potential `V` is convex and the
second derivative of `B ≥ 1` is at most that of `V`, then the means of `B ^ α` and of `B ^ (-α)`
have a product at most `1 / (1 - α)`. -/
theorem integral_rpow_mul_integral_rpow_neg_le (ν : Measure E) [ν.IsAddHaarMeasure]
    (hV : ContDiff ℝ 2 V) (hB : ContDiff ℝ 2 B) (hB₁ : ∀ x, 1 ≤ B x)
    (hconv : ∀ x ξ, 0 ≤ fderiv ℝ (fderiv ℝ V) x ξ ξ)
    (hess : ∀ x ξ, fderiv ℝ (fderiv ℝ B) x ξ ξ ≤ fderiv ℝ (fderiv ℝ V) x ξ ξ)
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hi : Integrable (fun x ↦ B x ^ α) (ν.tilted fun x ↦ -V x)) :
    (1 - α) * ((∫ x, B x ^ α ∂ν.tilted fun x ↦ -V x) * ∫ x, B x ^ (-α) ∂ν.tilted fun x ↦ -V x)
      ≤ 1 := by
  by_cases hZ : Integrable (fun x ↦ exp (-V x)) ν
  · have := isProbabilityMeasure_tilted hZ
    have hB₀ (x : E) : B x ≠ 0 := (one_pos.trans_le (hB₁ x)).ne'
    have ht : (ν.tilted fun x ↦ -V x).tilted (fun x ↦ α * log (B x)) =
        ν.tilted fun x ↦ -(V x - α * log (B x)) := by
      rw [tilted_tilted hZ]
      congr 1
      funext x
      simp only [Pi.add_apply]
      ring
    have hm : Measurable B := hB.continuous.measurable
    refine integral_rpow_mul_integral_rpow_neg_le_of_variance_le hm hB₁ hα₀ hi ?_
    rw [ht]
    exact variance_tilted_le_integral ν (hV.sub (contDiff_const.mul (hB.log hB₀)))
      ((hB.of_le one_le_two).rpow_const_of_ne hB₀)
      (two_mul_fderiv_rpow_neg_le hV hB hB₁ hconv hess hα₀ hα₁)
      (integrable_rpow_neg_sq hm hB₁ hα₀)
  · rw [tilted_of_not_integrable hZ]
    simp

/-- **The reverse Hölder inequality relative to a Gaussian measure.** -/
theorem IsGaussian.integral_rpow_mul_integral_rpow_neg_le (μ : Measure E) [IsGaussian μ]
    (hV : ContDiff ℝ 2 V) (hB : ContDiff ℝ 2 B) (hB₁ : ∀ x, 1 ≤ B x)
    (hconv : ∀ x ξ, 0 ≤ fderiv ℝ (fderiv ℝ V) x ξ ξ)
    (hess : ∀ x ξ, fderiv ℝ (fderiv ℝ B) x ξ ξ ≤ fderiv ℝ (fderiv ℝ V) x ξ ξ)
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hi : Integrable (fun x ↦ B x ^ α) (μ.tilted fun x ↦ -V x)) :
    (1 - α) * ((∫ x, B x ^ α ∂μ.tilted fun x ↦ -V x) * ∫ x, B x ^ (-α) ∂μ.tilted fun x ↦ -V x)
      ≤ 1 := by
  by_cases hZ : Integrable (fun x ↦ exp (-V x)) μ
  · have := isProbabilityMeasure_tilted hZ
    have hB₀ (x : E) : B x ≠ 0 := (one_pos.trans_le (hB₁ x)).ne'
    have ht : (μ.tilted fun x ↦ -V x).tilted (fun x ↦ α * log (B x)) =
        μ.tilted fun x ↦ -(V x - α * log (B x)) := by
      rw [tilted_tilted hZ]
      congr 1
      funext x
      simp only [Pi.add_apply]
      ring
    have hm : Measurable B := hB.continuous.measurable
    refine integral_rpow_mul_integral_rpow_neg_le_of_variance_le hm hB₁ hα₀ hi ?_
    rw [ht]
    exact variance_tilted_le_integral μ (hV.sub (contDiff_const.mul (hB.log hB₀)))
      ((hB.of_le one_le_two).rpow_const_of_ne hB₀)
      (two_mul_fderiv_rpow_neg_le hV hB hB₁ hconv hess hα₀ hα₁)
      (integrable_rpow_neg_sq hm hB₁ hα₀)
  · rw [tilted_of_not_integrable hZ]
    simp

end Main

end ProbabilityTheory
