/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Probability.Distributions.Gaussian.CameronMartinFernique
public import GibbsMeasure.Mathlib.Probability.Distributions.Gaussian.ExpGrowth
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Probability.HasLaw

/-!
# Gaussian integration by parts on the line (Stein's lemma)

For the real Gaussian law `gaussianReal μ v` and `F : ℝ → ℝ` with `HasDerivAt F (F' x) x` at
every `x`,

`∫ (x - μ) * F x ∂N(μ, v) = v * ∫ F' ∂N(μ, v)`

as soon as `x ↦ (x - μ) * F x` and `F'` are `N(μ, v)`-integrable
(`ProbabilityTheory.integral_sub_mul_gaussianReal_of_integrable`). This is integration by parts on
`ℝ` against the density, whose derivative is `-(x - μ) / v * gaussianPDFReal μ v x`
(`ProbabilityTheory.hasDerivAt_gaussianPDFReal`). Integrability of `F` itself is not assumed: `F`
is continuous, and `|F| ≤ |(x - μ) F|` off `[μ - 1, μ + 1]`
(`ProbabilityTheory.integrable_of_integrable_sub_mul_gaussianReal`). The degenerate law
`v = 0` (a Dirac mass) is included.

The growth classes in use are corollaries:

* polynomial growth of `F` and `F'`: `ProbabilityTheory.gaussian_integration_by_parts_general`,
  `ProbabilityTheory.stein_lemma_gaussianReal` (centered), and the random-variable form
  `ProbabilityTheory.gaussianRV_integration_by_parts`;
* exponential growth (`ProbabilityTheory.HasExpGrowth`):
  `ProbabilityTheory.stein_lemma_gaussianReal_of_expGrowth`,
  `ProbabilityTheory.stein_lemma_gaussianReal_of_expGrowth'`;
* bounded `F` and `F'`: `ProbabilityTheory.integral_sub_mul_gaussianReal`.

The Banach- and Hilbert-space forms are
`ProbabilityTheory.cameronMartin_integral_by_parts_polyGrowth` and
`ProbabilityTheory.IsGaussian.integral_inner_mul_eq_integral_fderiv_covarianceOperator`.
-/

@[expose] public section

open MeasureTheory Filter Real

open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

lemma hasDerivAt_gaussianPDFReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    HasDerivAt (gaussianPDFReal m v) (-(x - m) / v * gaussianPDFReal m v x) x := by
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  have h : HasDerivAt (fun x ↦ -(x - m) ^ 2 / (2 * v)) (-(2 * (x - m)) / (2 * v)) x := by
    simpa using (((hasDerivAt_id x).sub_const m).pow 2).neg.div_const (2 * (v : ℝ))
  convert (h.exp.const_mul (√(2 * π * v))⁻¹) using 1
  · rfl
  · rw [gaussianPDFReal]
    field_simp

lemma integrable_gaussianPDFReal_mul {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0) {g : ℝ → ℝ}
    (hg : Integrable g (gaussianReal m v)) :
    Integrable fun x ↦ gaussianPDFReal m v x * g x := by
  rw [gaussianReal_of_var_ne_zero _ hv, integrable_withDensity_iff_integrable_smul'
    (measurable_gaussianPDF m v) (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at hg
  simpa [toReal_gaussianPDF] using hg

/-- A continuous `F` with `x ↦ (x - μ) * F x` integrable under `N(μ, v)` is itself integrable:
`|F x| ≤ |(x - μ) F x| + sup_{[μ - 1, μ + 1]} |F|`. -/
lemma integrable_of_integrable_sub_mul_gaussianReal {μ : ℝ} {v : ℝ≥0} {F : ℝ → ℝ}
    (hF : Continuous F) (h : Integrable (fun x ↦ (x - μ) * F x) (gaussianReal μ v)) :
    Integrable F (gaussianReal μ v) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := μ - 1) (b := μ + 1)).exists_bound_of_continuousOn
    hF.continuousOn
  refine (h.norm.add (integrable_const M)).mono' hF.aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM μ ⟨by linarith, by linarith⟩)
  have hnn : 0 ≤ ‖(x - μ) * F x‖ := norm_nonneg _
  simp only [Pi.add_apply]
  by_cases hx : |x - μ| ≤ 1
  · have hxI : x ∈ Set.Icc (μ - 1) (μ + 1) := by
      constructor <;> linarith [abs_le.1 hx]
    linarith [hM x hxI]
  · have h1 : ‖F x‖ ≤ ‖(x - μ) * F x‖ := by
      rw [norm_mul, Real.norm_eq_abs (x - μ)]
      exact le_mul_of_one_le_left (norm_nonneg _) (le_of_lt (not_le.1 hx))
    linarith

/-- **Gaussian integration by parts on the line** (Stein's identity), integrability form: if
`HasDerivAt F (F' x) x` for every `x`, and `x ↦ (x - μ) * F x` and `F'` are
`N(μ, v)`-integrable, then `∫ (x - μ) F(x) dN(μ, v) = v ∫ F' dN(μ, v)`. -/
theorem integral_sub_mul_gaussianReal_of_integrable {μ : ℝ} {v : ℝ≥0} {F F' : ℝ → ℝ}
    (hF : ∀ x, HasDerivAt F (F' x) x)
    (hxF : Integrable (fun x ↦ (x - μ) * F x) (gaussianReal μ v))
    (hF' : Integrable F' (gaussianReal μ v)) :
    ∫ x, (x - μ) * F x ∂gaussianReal μ v = v * ∫ x, F' x ∂gaussianReal μ v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [gaussianReal_zero_var]
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun x ↦ (hF x).continuousAt
  have hFi : Integrable F (gaussianReal μ v) :=
    integrable_of_integrable_sub_mul_gaussianReal hFc hxF
  have key := integral_mul_deriv_eq_deriv_mul_of_integrable (u := F)
    (v := gaussianPDFReal μ v) (u' := F') (v' := fun x ↦ -(x - μ) / v * gaussianPDFReal μ v x)
    (fun x _ ↦ hF x) (fun x _ ↦ hasDerivAt_gaussianPDFReal μ hv x)
    (((integrable_gaussianPDFReal_mul hv hxF).const_mul (-(v : ℝ)⁻¹)).congr
      (ae_of_all _ fun x ↦ by simp only [Pi.mul_apply]; field_simp))
    (((integrable_gaussianPDFReal_mul hv hF')).congr
      (ae_of_all _ fun x ↦ by simp only [Pi.mul_apply]; ring))
    (((integrable_gaussianPDFReal_mul hv hFi)).congr
      (ae_of_all _ fun x ↦ by simp only [Pi.mul_apply]; ring))
  rw [integral_gaussianReal_eq_integral_smul hv, integral_gaussianReal_eq_integral_smul hv]
  simp only [smul_eq_mul]
  have h1 : ∫ x, F x * (-(x - μ) / v * gaussianPDFReal μ v x) =
      -(v : ℝ)⁻¹ * ∫ x, gaussianPDFReal μ v x * ((x - μ) * F x) := by
    rw [← integral_const_mul]
    congr 1 with x
    field_simp
  have h2 : ∫ x, F' x * gaussianPDFReal μ v x = ∫ x, gaussianPDFReal μ v x * F' x := by
    congr 1 with x
    ring
  rw [h1, h2] at key
  calc ∫ x, gaussianPDFReal μ v x * ((x - μ) * F x)
      = -(v : ℝ) * (-(v : ℝ)⁻¹ * ∫ x, gaussianPDFReal μ v x * ((x - μ) * F x)) := by
        field_simp
    _ = v * ∫ x, gaussianPDFReal μ v x * F' x := by rw [key]; ring

/-- The weight `x - μ` raises a polynomial bound by one degree:
`|(x - μ) F x| ≤ C (1 + |μ|) (1 + ‖x‖) ^ (m + 1)` when `|F x| ≤ C (1 + |x|) ^ m`. -/
lemma abs_sub_mul_le_mul_one_add_abs_pow {μ : ℝ} {F : ℝ → ℝ} {C : ℝ} {m : ℕ}
    (hF : ∀ x, |F x| ≤ C * (1 + |x|) ^ m) (x : ℝ) :
    |(x - μ) * F x| ≤ C * (1 + |μ|) * (1 + ‖x‖) ^ (m + 1) := by
  have hx : |x - μ| ≤ (1 + |μ|) * (1 + |x|) := by
    have := abs_sub x μ
    nlinarith [abs_nonneg x, abs_nonneg μ]
  rw [abs_mul, Real.norm_eq_abs, pow_succ]
  calc |x - μ| * |F x| ≤ ((1 + |μ|) * (1 + |x|)) * (C * (1 + |x|) ^ m) :=
        mul_le_mul hx (hF x) (abs_nonneg _) (by positivity)
    _ = C * (1 + |μ|) * ((1 + |x|) ^ m * (1 + |x|)) := by ring

/-- **Gaussian integration by parts** for `gaussianReal μ v`, polynomial growth: for `F`
differentiable with `|F x|, |F' x| ≤ C (1 + |x|) ^ m`,
`∫ (x - μ) F(x) dN(μ, v) = v ∫ F' dN(μ, v)`. -/
theorem gaussian_integration_by_parts_general
    {μ : ℝ} {v : ℝ≥0} {F : ℝ → ℝ}
    (hF : Differentiable ℝ F)
    {C : ℝ} {m : ℕ} (hC : 0 ≤ C)
    (hF_growth : ∀ x, |F x| ≤ C * (1 + |x|) ^ m)
    (hF'_growth : ∀ x, |deriv F x| ≤ C * (1 + |x|) ^ m) :
    ∫ x, (x - μ) * F x ∂(gaussianReal μ v)
      = (v : ℝ) * ∫ x, deriv F x ∂(gaussianReal μ v) := by
  refine integral_sub_mul_gaussianReal_of_integrable (fun x ↦ (hF x).hasDerivAt) ?_ ?_
  · exact IsGaussian.integrable_of_abs_le_mul_one_add_norm_pow (μ := gaussianReal μ v)
      ((measurable_id.sub_const μ).mul hF.continuous.measurable) (by positivity)
      (abs_sub_mul_le_mul_one_add_abs_pow hF_growth)
  · exact IsGaussian.integrable_of_abs_le_mul_one_add_norm_pow (μ := gaussianReal μ v)
      (measurable_deriv F) hC (fun x ↦ by simpa [Real.norm_eq_abs] using hF'_growth x)

/-- Witness for `integral_sub_mul_gaussianReal_of_integrable` at `F = id`:
`∫ (x - μ) x dN(μ, v) = v`. -/
theorem integral_sub_mul_self_gaussianReal (μ : ℝ) (v : ℝ≥0) :
    ∫ x, (x - μ) * x ∂gaussianReal μ v = v := by
  have h := integral_sub_mul_gaussianReal_of_integrable (μ := μ) (v := v) (F := fun x ↦ x)
    (F' := fun _ ↦ 1) (fun x ↦ hasDerivAt_id' x)
    (IsGaussian.integrable_of_abs_le_mul_one_add_norm_pow (μ := gaussianReal μ v)
      ((measurable_id.sub_const μ).mul measurable_id) (by positivity)
      (abs_sub_mul_le_mul_one_add_abs_pow (C := 1) (m := 1) (fun x ↦ by simp)))
    (integrable_const 1)
  simpa using h

/-- **Stein's lemma** for the centered Gaussian law `gaussianReal 0 v`, polynomial growth. -/
theorem stein_lemma_gaussianReal
    {v : ℝ≥0} {F : ℝ → ℝ}
    (hF : Differentiable ℝ F)
    {C : ℝ} {m : ℕ} (hC : 0 ≤ C)
    (hF_growth : ∀ x, |F x| ≤ C * (1 + |x|) ^ m)
    (hF'_growth : ∀ x, |deriv F x| ≤ C * (1 + |x|) ^ m) :
    ∫ x, x * F x ∂(gaussianReal 0 v)
      = (v : ℝ) * ∫ x, deriv F x ∂(gaussianReal 0 v) := by
  simpa using gaussian_integration_by_parts_general (μ := 0) (v := v) hF hC hF_growth hF'_growth

/-- **Stein's lemma for functions of exponential growth**: `∫ x F(x) dγ_v = v ∫ F'(x) dγ_v` for
`F` differentiable with `F` and `F'` of exponential growth. -/
theorem stein_lemma_gaussianReal_of_expGrowth {v : ℝ≥0} {F : ℝ → ℝ} (hF : Differentiable ℝ F)
    (hFg : HasExpGrowth F) (hF'g : HasExpGrowth (deriv F)) :
    ∫ x, x * F x ∂(gaussianReal 0 v) = (v : ℝ) * ∫ x, deriv F x ∂(gaussianReal 0 v) := by
  have hid : HasExpGrowth fun x : ℝ ↦ x :=
    HasLinearGrowth.toHasExpGrowth ⟨0, 1, zero_le_one, fun x ↦ by simp⟩
  have hxF : Integrable (fun x ↦ (x - 0) * F x) (gaussianReal 0 v) := by
    simpa using (hid.mul hFg).integrable_gaussianReal
      (measurable_id.mul hF.continuous.measurable).aestronglyMeasurable
  simpa using integral_sub_mul_gaussianReal_of_integrable (μ := 0) (v := v)
    (fun x ↦ (hF x).hasDerivAt) hxF
    (hF'g.integrable_gaussianReal (measurable_deriv F).aestronglyMeasurable)

/-- Stein's lemma for functions of exponential growth, with an explicit derivative. -/
theorem stein_lemma_gaussianReal_of_expGrowth' {v : ℝ≥0} {F F' : ℝ → ℝ}
    (hF : ∀ x, HasDerivAt F (F' x) x) (hFg : HasExpGrowth F) (hF'g : HasExpGrowth F') :
    ∫ x, x * F x ∂(gaussianReal 0 v) = (v : ℝ) * ∫ x, F' x ∂(gaussianReal 0 v) := by
  have hderiv : deriv F = F' := funext fun x ↦ (hF x).deriv
  have := stein_lemma_gaussianReal_of_expGrowth (v := v) (fun x ↦ (hF x).differentiableAt) hFg
    (hderiv ▸ hF'g)
  rwa [hderiv] at this

/-- **Stein's identity** on the line for bounded `φ` with bounded derivative `φ'`:
`∫ (x - m) φ(x) dN(m, v) = v ∫ φ' dN(m, v)`. -/
theorem integral_sub_mul_gaussianReal {m : ℝ} {v : ℝ≥0} {φ φ' : ℝ → ℝ}
    (hφ : ∀ x, HasDerivAt φ (φ' x) x) (hφb : ∃ C, ∀ x, |φ x| ≤ C)
    (hφ'b : ∃ C, ∀ x, |φ' x| ≤ C) :
    ∫ x, (x - m) * φ x ∂gaussianReal m v = v * ∫ x, φ' x ∂gaussianReal m v := by
  obtain ⟨C, hC⟩ := hφb
  obtain ⟨C', hC'⟩ := hφ'b
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun x ↦ (hφ x).continuousAt
  have hφ'm : Measurable φ' := by
    rw [show φ' = deriv φ from funext fun x ↦ (hφ x).deriv.symm]
    exact measurable_deriv φ
  refine integral_sub_mul_gaussianReal_of_integrable hφ ?_ ?_
  · exact (((memLp_id_gaussianReal 1).integrable le_rfl).sub (integrable_const m)).mul_bdd
      hφc.aestronglyMeasurable (ae_of_all _ fun x ↦ by simpa using hC x)
  · exact .of_bound hφ'm.aestronglyMeasurable C' (ae_of_all _ fun x ↦ by simpa using hC' x)

/-- Random-variable version of `stein_lemma_gaussianReal`, transported via `HasLaw`: for `g`
with law `N(0, v)` and `F` differentiable with `F` and `F'` of polynomial growth,
`∫ g F(g) dP = v ∫ F'(g) dP`. -/
theorem gaussianRV_integration_by_parts
    {g : Ω → ℝ} {v : ℝ≥0}
    (hg : HasLaw g (gaussianReal 0 v) P)
    {F : ℝ → ℝ}
    (hF : Differentiable ℝ F)
    {C : ℝ} {m : ℕ} (hC : 0 ≤ C)
    (hF_growth : ∀ x, |F x| ≤ C * (1 + |x|) ^ m)
    (hF'_growth : ∀ x, |deriv F x| ≤ C * (1 + |x|) ^ m) :
    ∫ ω, g ω * F (g ω) ∂P
      = (v : ℝ) * ∫ ω, deriv F (g ω) ∂P := by
  have h1 : ∫ ω, g ω * F (g ω) ∂P = ∫ x, x * F x ∂(gaussianReal 0 v) :=
    hg.integral_comp (f := fun x ↦ x * F x)
      (measurable_id.mul hF.continuous.measurable).aestronglyMeasurable
  have h2 : ∫ ω, deriv F (g ω) ∂P = ∫ x, deriv F x ∂(gaussianReal 0 v) :=
    hg.integral_comp (f := deriv F) (measurable_deriv F).aestronglyMeasurable
  rw [h1, h2]
  exact stein_lemma_gaussianReal hF hC hF_growth hF'_growth

end ProbabilityTheory
