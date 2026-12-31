/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.MeasureTheory.Integral.Lebesgue.PrekopaLeindler
public import GibbsMeasure.Mathlib.Probability.Distributions.Gaussian.FiniteDimensional
public import Mathlib.Analysis.Convex.Integral

/-!
# Variance and entropy inequalities for tilted Gaussian measures

Let `μ` be a Gaussian measure on a finite-dimensional space.

* `IsGaussian.variance_tilted_le_integral`: the **Brascamp–Lieb inequality** relative to `μ`.
* `IsGaussian.integral_tilted_sub_log_le`: **Gross's logarithmic Sobolev inequality**. The entropy
  `∫ g ∂ν - log ∫ exp g ∂μ` of `ν = μ.tilted g` is at most `½ ∫ Var[g'(x); μ] ∂ν(x)`.
* `IsGaussian.variance_integral_fderiv_le`: it is at least `½ Var[∫ g' ∂ν; μ]`.

The logarithmic Sobolev inequality is the infinitesimal form of the **Prékopa–Leindler inequality**
for the standard Gaussian measure (`lintegral_rpow_mul_lintegral_rpow_le_stdGaussian`), as observed
by Bobkov and Ledoux.

## References

* L. Gross, *Logarithmic Sobolev inequalities*, Amer. J. Math. 97 (1975)
* S. Bobkov, M. Ledoux, *From Brunn–Minkowski to Brascamp–Lieb and to logarithmic Sobolev
  inequalities*, Geom. Funct. Anal. 10 (2000)
-/

@[expose] public section

open MeasureTheory Real Filter Topology Module
open scoped ContDiff RealInnerProductSpace ENNReal

namespace ProbabilityTheory

/-! ### The Gibbs variational principle -/

section Gibbs

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {g h : Ω → ℝ}

/-- **The Gibbs variational principle**: among probability measures, the tilt by `g` maximizes
`∫ g ∂ν` minus the entropy. -/
theorem log_integral_exp_add_integral_tilted_le (hg : Integrable (fun x ↦ exp (g x)) μ)
    (hh : Integrable (fun x ↦ exp (h x)) μ) (hi : Integrable (fun x ↦ h x - g x) (μ.tilted g)) :
    log (∫ x, exp (g x) ∂μ) + ∫ x, (h x - g x) ∂μ.tilted g ≤ log (∫ x, exp (h x) ∂μ) := by
  have : IsProbabilityMeasure (μ.tilted g) := isProbabilityMeasure_tilted hg
  have hZ : 0 < ∫ x, exp (g x) ∂μ := integral_exp_pos hg
  have h1 : ∫ x, exp (h x - g x) ∂μ.tilted g = (∫ x, exp (h x) ∂μ) / ∫ x, exp (g x) ∂μ := by
    rw [integral_exp_tilted]
    simp
  have h2 : Integrable (fun x ↦ exp (h x - g x)) (μ.tilted g) := by
    rw [integrable_tilted_iff hg]
    refine hh.congr (ae_of_all _ fun x ↦ ?_)
    simp only [smul_eq_mul, ← exp_add]
    ring_nf
  have h3 : exp (∫ x, (h x - g x) ∂μ.tilted g) ≤ ∫ x, exp (h x - g x) ∂μ.tilted g :=
    convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ (by simp) hi h2
  rw [h1, le_div_iff₀ hZ] at h3
  have h4 := log_le_log (by positivity) h3
  rw [log_mul (exp_pos _).ne' hZ.ne', log_exp] at h4
  linarith

end Gibbs

/-! ### The standard Gaussian measure -/

section StdGaussian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem lintegral_ofReal_exp_sub_norm_sq_div_two {u : E → ℝ} (hu : Measurable u) :
    ∫⁻ x, ENNReal.ofReal (exp (u x - ‖x‖ ^ 2 / 2)) =
      ENNReal.ofReal (∫ x : E, exp (-‖x‖ ^ 2 / 2)) *
        ∫⁻ x, ENNReal.ofReal (exp (u x)) ∂stdGaussian E := by
  rw [← smul_eq_mul, ← lintegral_smul_measure, ← withDensity_exp_neg_norm_sq_div_two,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  refine lintegral_congr fun x ↦ ?_
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
  ring_nf

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem norm_sq_convex_comb (a : ℝ) (x y : E) :
    ‖(1 - a) • x + a • y‖ ^ 2 =
      (1 - a) * ‖x‖ ^ 2 + a * ‖y‖ ^ 2 - a * (1 - a) * ‖x - y‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
    mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  simp only [conj_trivial]
  ring

/-- **The Prékopa–Leindler inequality for the standard Gaussian measure.** -/
theorem lintegral_rpow_mul_lintegral_rpow_le_stdGaussian {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {u v w : E → ℝ} (hu : Measurable u) (hv : Measurable v) (hw : Measurable w)
    (h : ∀ x y, (1 - a) * u x + a * v y - a * (1 - a) * ‖x - y‖ ^ 2 / 2 ≤
      w ((1 - a) • x + a • y)) :
    (∫⁻ x, ENNReal.ofReal (exp (u x)) ∂stdGaussian E) ^ (1 - a) *
        (∫⁻ x, ENNReal.ofReal (exp (v x)) ∂stdGaussian E) ^ a ≤
      ∫⁻ x, ENNReal.ofReal (exp (w x)) ∂stdGaussian E := by
  have ha1' : 0 ≤ 1 - a := by linarith
  have key := lintegral_rpow_mul_lintegral_rpow_le (volume : Measure E) ha0 ha1
    (f := fun x ↦ ENNReal.ofReal (exp (u x - ‖x‖ ^ 2 / 2)))
    (g := fun x ↦ ENNReal.ofReal (exp (v x - ‖x‖ ^ 2 / 2)))
    (j := fun x ↦ ENNReal.ofReal (exp (w x - ‖x‖ ^ 2 / 2)))
    (by fun_prop) (by fun_prop) (by fun_prop) fun x y ↦ by
      rw [ENNReal.ofReal_rpow_of_pos (exp_pos _), ENNReal.ofReal_rpow_of_pos (exp_pos _),
        ← ENNReal.ofReal_mul (by positivity), ← exp_mul, ← exp_mul, ← exp_add]
      refine ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)
      rw [norm_sq_convex_comb]
      linarith [h x y]
  rw [lintegral_ofReal_exp_sub_norm_sq_div_two hu, lintegral_ofReal_exp_sub_norm_sq_div_two hv,
    lintegral_ofReal_exp_sub_norm_sq_div_two hw, ENNReal.mul_rpow_of_nonneg _ _ ha1',
    ENNReal.mul_rpow_of_nonneg _ _ ha0] at key
  set Z := ENNReal.ofReal (∫ x : E, exp (-‖x‖ ^ 2 / 2)) with hZdef
  have hZ0 : Z ≠ 0 := (ENNReal.ofReal_pos.2 integral_exp_neg_norm_sq_div_two_pos).ne'
  have hZt : Z ≠ ⊤ := ENNReal.ofReal_ne_top
  have hZ : Z ^ (1 - a) * Z ^ a = Z := by
    rw [← ENNReal.rpow_add _ _ hZ0 hZt, sub_add_cancel, ENNReal.rpow_one]
  rw [mul_mul_mul_comm, hZ] at key
  exact (ENNReal.mul_le_mul_iff_right hZ0 hZt).1 key

/-- The Hopf–Lax step of the logarithmic Sobolev inequality. -/
theorem log_integral_exp_one_add_mul_le {g : E → ℝ} (hg : ContDiff ℝ 2 g) {C₁ C₂ : ℝ}
    (h₁ : ∀ x, ‖fderiv ℝ g x‖ ≤ C₁) (h₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ C₂) {p : ℝ}
    (hp : 0 < p) (hpC : 2 * p * C₂ < 1) :
    log (∫ x, exp ((1 + p) * g x) ∂stdGaussian E) ≤
      (1 + p) * log (∫ x, exp (g x + p / (2 * (1 - 2 * p * C₂)) * ‖fderiv ℝ g x‖ ^ 2)
        ∂stdGaussian E) := by
  have hgd : Differentiable ℝ g := hg.differentiable two_ne_zero
  have hgc : Continuous g := hg.continuous
  have hg'c : Continuous (fderiv ℝ g) := hg.continuous_fderiv two_ne_zero
  have hg'd : Differentiable ℝ (fderiv ℝ g) :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hκ : 0 < 1 - 2 * p * C₂ := by linarith
  have hC₂ : 0 ≤ C₂ := (norm_nonneg (fderiv ℝ (fderiv ℝ g) 0)).trans (h₂ 0)
  have hC₁ : 0 ≤ C₁ := (norm_nonneg _).trans (h₁ 0)
  set κ := p / (2 * (1 - 2 * p * C₂)) with hκdef
  have hκ0 : 0 < κ := by positivity
  have hp1 : (0 : ℝ) < 1 + p := by linarith
  have ha : 1 - p / (1 + p) = (1 + p)⁻¹ := by field_simp; ring
  -- the quadratic bound behind the Hopf–Lax formula
  have hquad (x z : E) : g x - ‖x - z‖ ^ 2 / (2 * p) ≤ g z + κ * ‖fderiv ℝ g z‖ ^ 2 := by
    have hT : |g x - g z - fderiv ℝ g z (x - z)| ≤ C₂ * ‖x - z‖ * ‖x - z‖ := by
      refine (convex_segment z x).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ)
        (fun y _ ↦ hgd y) (fun y hy ↦ ?_) (left_mem_segment ℝ z x) (right_mem_segment ℝ z x)
      have h3 := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun y _ ↦ hg'd y)
        (fun y _ ↦ h₂ y) (Set.mem_univ z) (Set.mem_univ y)
      exact h3.trans (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hy) hC₂)
    have h4 : fderiv ℝ g z (x - z) ≤ ‖fderiv ℝ g z‖ * ‖x - z‖ :=
      (le_abs_self _).trans ((fderiv ℝ g z).le_opNorm _)
    have h5 : ‖fderiv ℝ g z‖ * ‖x - z‖ + C₂ * ‖x - z‖ * ‖x - z‖ - ‖x - z‖ ^ 2 / (2 * p) ≤
        κ * ‖fderiv ℝ g z‖ ^ 2 := by
      have h6 : κ * ‖fderiv ℝ g z‖ ^ 2 - (‖fderiv ℝ g z‖ * ‖x - z‖ +
          C₂ * ‖x - z‖ * ‖x - z‖ - ‖x - z‖ ^ 2 / (2 * p)) =
          (p * ‖fderiv ℝ g z‖ - (1 - 2 * p * C₂) * ‖x - z‖) ^ 2 /
            (2 * p * (1 - 2 * p * C₂)) := by
        obtain ⟨q, hq⟩ : ∃ q, q = 1 - 2 * p * C₂ := ⟨_, rfl⟩
        have hC : C₂ = (1 - q) / (2 * p) := by rw [hq]; field_simp; ring
        have hq0 : q ≠ 0 := by rw [hq]; exact hκ.ne'
        rw [hκdef, ← hq, hC]
        field_simp
        ring
      have h7 : 0 ≤ (p * ‖fderiv ℝ g z‖ - (1 - 2 * p * C₂) * ‖x - z‖) ^ 2 /
            (2 * p * (1 - 2 * p * C₂)) := by positivity
      linarith
    linarith [(abs_le.1 hT).2]
  have key := lintegral_rpow_mul_lintegral_rpow_le_stdGaussian (E := E) (a := p / (1 + p))
    (by positivity) (by rw [div_le_one hp1]; linarith)
    (u := fun x ↦ (1 + p) * g x) (v := fun _ ↦ 0)
    (w := fun x ↦ g x + κ * ‖fderiv ℝ g x‖ ^ 2) (by fun_prop) (by fun_prop) (by fun_prop)
    fun x y ↦ by
      have hz : x - ((1 - p / (1 + p)) • x + (p / (1 + p)) • y) = (p / (1 + p)) • (x - y) := by
        module
      have h := hquad x ((1 - p / (1 + p)) • x + (p / (1 + p)) • y)
      rw [hz, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h
      refine le_trans (le_of_eq ?_) h
      field_simp
      ring
  simp only [exp_zero, ENNReal.ofReal_one, lintegral_const, measure_univ, mul_one,
    ENNReal.one_rpow] at key
  have hi₁ : Integrable (fun x ↦ exp ((1 + p) * g x)) (stdGaussian E) :=
    ((HasLinearGrowth.of_norm_fderiv_le hgd h₁).exp_mul (1 + p)).integrable _ (by fun_prop)
  have hi₂ : Integrable (fun x ↦ exp (g x + κ * ‖fderiv ℝ g x‖ ^ 2)) (stdGaussian E) :=
    ((HasLinearGrowth.of_norm_fderiv_le hgd h₁).add (g := fun x ↦ κ * ‖fderiv ℝ g x‖ ^ 2)
      ⟨κ * C₁ ^ 2, 0, le_rfl, fun x ↦ by
        have h2 : ‖fderiv ℝ g x‖ ^ 2 ≤ C₁ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (h₁ x) 2
        rw [zero_mul, add_zero, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left h2 hκ0.le⟩).exp.integrable _ (by fun_prop)
  rw [← ofReal_integral_eq_lintegral_ofReal hi₁ (ae_of_all _ fun x ↦ (exp_pos _).le),
    ← ofReal_integral_eq_lintegral_ofReal hi₂ (ae_of_all _ fun x ↦ (exp_pos _).le),
    ENNReal.ofReal_rpow_of_pos (integral_exp_pos hi₁),
    ENNReal.ofReal_le_ofReal_iff (integral_exp_pos hi₂).le] at key
  have h8 := log_le_log (rpow_pos_of_pos (integral_exp_pos hi₁) _) key
  rw [log_rpow (integral_exp_pos hi₁), ha, inv_mul_le_iff₀ hp1] at h8
  exact h8

/-- **Gross's logarithmic Sobolev inequality** for the standard Gaussian measure. -/
theorem integral_tilted_sub_log_le_stdGaussian {g : E → ℝ} (hg : ContDiff ℝ 2 g) {C₁ C₂ : ℝ}
    (h₁ : ∀ x, ‖fderiv ℝ g x‖ ≤ C₁) (h₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ C₂) :
    ∫ x, g x ∂(stdGaussian E).tilted g - log (∫ x, exp (g x) ∂stdGaussian E) ≤
      (∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂(stdGaussian E).tilted g) / 2 := by
  have hgd : Differentiable ℝ g := hg.differentiable two_ne_zero
  have hgc : Continuous g := hg.continuous
  have hg'c : Continuous (fderiv ℝ g) := hg.continuous_fderiv two_ne_zero
  have hC₂ : 0 ≤ C₂ := (norm_nonneg (fderiv ℝ (fderiv ℝ g) 0)).trans (h₂ 0)
  have hC₁ : 0 ≤ C₁ := (norm_nonneg _).trans (h₁ 0)
  have hZi : Integrable (fun x ↦ exp (g x)) (stdGaussian E) :=
    (HasLinearGrowth.of_norm_fderiv_le hgd h₁ |>.exp).integrable _ (by fun_prop)
  have hprob : IsProbabilityMeasure ((stdGaussian E).tilted g) := isProbabilityMeasure_tilted hZi
  have hlin : HasExpGrowth g := (HasLinearGrowth.of_norm_fderiv_le hgd h₁).toHasExpGrowth
  have hgν : Integrable g ((stdGaussian E).tilted g) := by
    rw [integrable_tilted_iff hZi]
    exact ((HasLinearGrowth.of_norm_fderiv_le hgd h₁ |>.exp).mul hlin).integrable _ (by fun_prop)
  have hsq (x : E) : ‖fderiv ℝ g x‖ ^ 2 ≤ C₁ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (h₁ x) 2
  have hDi : Integrable (fun x ↦ ‖fderiv ℝ g x‖ ^ 2) ((stdGaussian E).tilted g) :=
    Integrable.of_bound (by fun_prop) (C₁ ^ 2) (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hsq x)
  set Λ := log (∫ x, exp (g x) ∂stdGaussian E)
  set A := ∫ x, g x ∂(stdGaussian E).tilted g
  set D := ∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂(stdGaussian E).tilted g
  -- the inequality at scale `p`, divided by `p`
  have hstep (p : ℝ) (hp : 0 < p) (hpC : 4 * p * C₂ ≤ 1) (hpC₁ : p * C₁ ^ 2 ≤ 1) :
      A - Λ ≤ (1 + p) * (D / (2 * (1 - 2 * p * C₂)) + p * C₁ ^ 4) := by
    have hκ : 0 < 1 - 2 * p * C₂ := by linarith
    have hκ1 : 1 / (2 * (1 - 2 * p * C₂)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have hlow : Λ + p * A ≤ log (∫ x, exp ((1 + p) * g x) ∂stdGaussian E) := by
      have h := log_integral_exp_add_integral_tilted_le (h := fun x ↦ (1 + p) * g x) hZi
        (((HasLinearGrowth.of_norm_fderiv_le hgd h₁).exp_mul (1 + p)).integrable _ (by fun_prop))
        ((hgν.const_mul p).congr (ae_of_all _ fun x ↦ by simp only; ring))
      have h' : ∫ x, ((1 + p) * g x - g x) ∂(stdGaussian E).tilted g = p * A := by
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun x ↦ by simp only; ring)
      rwa [h'] at h
    have hup : log (∫ x, exp (g x + p / (2 * (1 - 2 * p * C₂)) * ‖fderiv ℝ g x‖ ^ 2)
        ∂stdGaussian E) ≤ Λ + (p * (D / (2 * (1 - 2 * p * C₂))) + p ^ 2 * C₁ ^ 4) := by
      set κ := p / (2 * (1 - 2 * p * C₂)) with hκdef
      have hκp : κ ≤ p := by
        have : κ = p * (1 / (2 * (1 - 2 * p * C₂))) := by rw [hκdef]; ring
        rw [this]
        exact mul_le_of_le_one_right hp.le hκ1
      have hκ0 : 0 < κ := by positivity
      have h1 : ∫ x, exp (g x + κ * ‖fderiv ℝ g x‖ ^ 2) ∂stdGaussian E =
          (∫ x, exp (g x) ∂stdGaussian E) *
            ∫ x, exp (κ * ‖fderiv ℝ g x‖ ^ 2) ∂(stdGaussian E).tilted g := by
        rw [integral_exp_tilted, mul_div_cancel₀ _ (integral_exp_pos hZi).ne']
        rfl
      have h2 : ∫ x, exp (κ * ‖fderiv ℝ g x‖ ^ 2) ∂(stdGaussian E).tilted g ≤
          1 + κ * D + p ^ 2 * C₁ ^ 4 := by
        have h3 : ∫ x, exp (κ * ‖fderiv ℝ g x‖ ^ 2) ∂(stdGaussian E).tilted g ≤
            ∫ x, (1 + p ^ 2 * C₁ ^ 4 + κ * ‖fderiv ℝ g x‖ ^ 2) ∂(stdGaussian E).tilted g := by
          refine integral_mono (Integrable.of_bound (by fun_prop) (exp 1) (ae_of_all _ fun x ↦ ?_))
            ((integrable_const _).add (hDi.const_mul κ)) fun x ↦ ?_
          · rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
            refine exp_le_exp.2 (le_trans ?_ hpC₁)
            exact mul_le_mul hκp (hsq x) (by positivity) hp.le
          · have h4 : κ * ‖fderiv ℝ g x‖ ^ 2 ≤ p * C₁ ^ 2 :=
              mul_le_mul hκp (hsq x) (by positivity) hp.le
            have h5 : 0 ≤ κ * ‖fderiv ℝ g x‖ ^ 2 := by positivity
            have h6 := abs_exp_sub_one_sub_id_le (x := κ * ‖fderiv ℝ g x‖ ^ 2)
              (by rw [abs_of_nonneg h5]; exact h4.trans hpC₁)
            have h7 : (κ * ‖fderiv ℝ g x‖ ^ 2) ^ 2 ≤ (p * C₁ ^ 2) ^ 2 :=
              pow_le_pow_left₀ h5 h4 2
            have h8 := (abs_le.1 h6).2
            simp only
            nlinarith
        refine h3.trans (le_of_eq ?_)
        rw [integral_add (integrable_const _) (hDi.const_mul κ), integral_const,
          integral_const_mul]
        simp only [probReal_univ, smul_eq_mul, one_mul]
        ring
      have h9 : 0 < ∫ x, exp (κ * ‖fderiv ℝ g x‖ ^ 2) ∂(stdGaussian E).tilted g :=
        integral_exp_pos (Integrable.of_bound (by fun_prop) (exp 1) (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
          exact exp_le_exp.2 ((mul_le_mul hκp (hsq x) (by positivity) hp.le).trans hpC₁)))
      rw [h1, log_mul (integral_exp_pos hZi).ne' h9.ne']
      have h10 := log_le_sub_one_of_pos h9
      have h11 : κ * D = p * (D / (2 * (1 - 2 * p * C₂))) := by rw [hκdef]; ring
      linarith
    have h := hlow.trans ((log_integral_exp_one_add_mul_le hg h₁ h₂ hp (by linarith)).trans
      (mul_le_mul_of_nonneg_left hup (by linarith : (0 : ℝ) ≤ 1 + p)))
    have h12 : p * (A - Λ) ≤
        p * ((1 + p) * (D / (2 * (1 - 2 * p * C₂)) + p * C₁ ^ 4)) := by linarith
    exact le_of_mul_le_mul_left h12 hp
  -- let `p → 0`
  have hlim : Tendsto (fun p : ℝ ↦ (1 + p) * (D / (2 * (1 - 2 * p * C₂)) + p * C₁ ^ 4))
      (𝓝[>] 0) (𝓝 (D / 2)) := by
    have h : ContinuousAt
        (fun p : ℝ ↦ (1 + p) * (D / (2 * (1 - 2 * p * C₂)) + p * C₁ ^ 4)) 0 := by
      fun_prop (disch := norm_num)
    have h' := h.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using h'
  refine ge_of_tendsto hlim ?_
  have h13 : ∀ᶠ p : ℝ in 𝓝 0, 4 * p * C₂ < 1 ∧ p * C₁ ^ 2 < 1 := by
    refine Filter.Eventually.and ?_ ?_
    · exact (by fun_prop : ContinuousAt (fun p : ℝ ↦ 4 * p * C₂) 0).eventually_lt_const
        (by norm_num)
    · exact (by fun_prop : ContinuousAt (fun p : ℝ ↦ p * C₁ ^ 2) 0).eventually_lt_const
        (by norm_num)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h13] with p hp h
  exact hstep p hp h.1.le h.2.le

theorem integral_exp_dual_stdGaussian (L : StrongDual ℝ E) :
    ∫ x, exp (L x) ∂stdGaussian E = exp (‖L‖ ^ 2 / 2) := by
  have h := IsGaussian.map_eq_gaussianReal (μ := stdGaussian E) L
  rw [integral_strongDual_stdGaussian, variance_dual_stdGaussian] at h
  have h2 := mgf_id_gaussianReal (μ := 0) (v := (‖L‖ ^ 2).toNNReal)
  have h3 := congrFun h2 1
  rw [← h, mgf, integral_map (by fun_prop) (by fun_prop)] at h3
  simpa [Real.coe_toNNReal _ (sq_nonneg ‖L‖)] using h3

/-- The entropy of a tilt dominates the squared displacement of the mean. -/
theorem norm_integral_fderiv_sq_le_stdGaussian {g : E → ℝ} (hg : ContDiff ℝ 1 g) {C₁ : ℝ}
    (h₁ : ∀ x, ‖fderiv ℝ g x‖ ≤ C₁) :
    ‖∫ x, fderiv ℝ g x ∂(stdGaussian E).tilted g‖ ^ 2 / 2 ≤
      ∫ x, g x ∂(stdGaussian E).tilted g - log (∫ x, exp (g x) ∂stdGaussian E) := by
  have hgd : Differentiable ℝ g := hg.differentiable one_ne_zero
  have hgc : Continuous g := hg.continuous
  have hg'c : Continuous (fderiv ℝ g) := hg.continuous_fderiv one_ne_zero
  have hC₁ : 0 ≤ C₁ := (norm_nonneg _).trans (h₁ 0)
  have hexp := HasLinearGrowth.of_norm_fderiv_le hgd h₁ |>.exp
  have hZi : Integrable (fun x ↦ exp (g x)) (stdGaussian E) := hexp.integrable _ (by fun_prop)
  have hprob : IsProbabilityMeasure ((stdGaussian E).tilted g) := isProbabilityMeasure_tilted hZi
  have hlin : HasExpGrowth g := (HasLinearGrowth.of_norm_fderiv_le hgd h₁).toHasExpGrowth
  have hgν : Integrable g ((stdGaussian E).tilted g) := by
    rw [integrable_tilted_iff hZi]
    exact (hexp.mul hlin).integrable _ (by fun_prop)
  have hg'ν : Integrable (fderiv ℝ g) ((stdGaussian E).tilted g) :=
    Integrable.of_bound (by fun_prop) C₁ (ae_of_all _ h₁)
  set m := ∫ x, fderiv ℝ g x ∂(stdGaussian E).tilted g
  set v : E := (InnerProductSpace.toDual ℝ E).symm m
  have hv (x : E) : ⟪v, x⟫ = m x := InnerProductSpace.toDual_symm_apply
  have hvm : m v = ‖m‖ ^ 2 := by
    rw [← hv, real_inner_self_eq_norm_sq, LinearIsometryEquiv.norm_map]
  have hmg : HasExpGrowth fun x ↦ m x := (HasLinearGrowth.of_clm m).toHasExpGrowth
  have hmν : Integrable (fun x ↦ m x) ((stdGaussian E).tilted g) := by
    rw [integrable_tilted_iff hZi]
    exact (hexp.mul hmg).integrable _ (by fun_prop)
  -- integration by parts gives the mean of `m`
  have hmean : ∫ x, m x ∂(stdGaussian E).tilted g = ‖m‖ ^ 2 := by
    have hd (x : E) : fderiv ℝ (fun x ↦ exp (g x)) x = exp (g x) • fderiv ℝ g x :=
      ((hgd x).hasFDerivAt.exp).fderiv
    have h := integral_inner_mul_stdGaussian (ψ := fun x ↦ exp (g x)) (by fun_prop) hexp
      (by
        rw [funext hd]
        exact hexp.smul (HasExpGrowth.of_bounded h₁)) v
    have h2 : ∫ x, fderiv ℝ g x v ∂(stdGaussian E).tilted g = ‖m‖ ^ 2 := by
      rw [← hvm, ContinuousLinearMap.integral_apply hg'ν]
    rw [← h2, integral_tilted, integral_tilted]
    simp only [smul_eq_mul, div_mul_eq_mul_div, integral_div]
    congr 1
    simp only [hd, hv, smul_apply, smul_eq_mul] at h
    rw [← h]
    exact integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)
  have h := log_integral_exp_add_integral_tilted_le (h := fun x ↦ m x) hZi
    ((HasLinearGrowth.of_clm m).exp.integrable _ (by fun_prop))
    (hmν.sub hgν)
  rw [integral_exp_dual_stdGaussian, log_exp, integral_sub hmν hgν, hmean] at h
  linarith

end StdGaussian

/-! ### Gaussian measures on a finite-dimensional space -/

section Affine

variable {X Y G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup G] [NormedSpace ℝ G] (A : Y →L[ℝ] X) (m : X)

theorem fderiv_comp_add_clm {f : X → G} (hf : Differentiable ℝ f) :
    (fderiv ℝ fun z ↦ f (m + A z)) = fun z ↦ fderiv ℝ f (m + A z) ∘L A := by
  funext z
  have h : HasFDerivAt (fun z ↦ m + A z) A z := A.hasFDerivAt.const_add m
  exact ((hf _).hasFDerivAt.comp z h).fderiv

theorem fderiv_fderiv_comp_add_clm {f : X → ℝ} (hf : ContDiff ℝ 2 f) (z : Y) :
    fderiv ℝ (fderiv ℝ fun z ↦ f (m + A z)) z =
      ((ContinuousLinearMap.compL ℝ Y X ℝ).flip A) ∘L
        (fderiv ℝ (fderiv ℝ f) (m + A z) ∘L A) := by
  rw [fderiv_comp_add_clm A m (hf.differentiable two_ne_zero)]
  have h : HasFDerivAt (fun z ↦ m + A z) A z := A.hasFDerivAt.const_add m
  have h2 : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  exact (((ContinuousLinearMap.compL ℝ Y X ℝ).flip A).hasFDerivAt.comp z
    ((h2 _).hasFDerivAt.comp z h)).fderiv

end Affine

section Finite

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]
  {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y]

omit [FiniteDimensional ℝ X] in
theorem variance_dual_map_stdGaussian (A : Y →L[ℝ] X) (m : X) (L : StrongDual ℝ X) :
    Var[L; (stdGaussian Y).map fun z ↦ m + A z] = ‖L ∘L A‖ ^ 2 := by
  rw [variance_map (by fun_prop) (by fun_prop), ← variance_dual_stdGaussian (L ∘L A)]
  have h : (L ∘ fun z ↦ m + A z) = fun z ↦ L m + (L ∘L A) z := by
    funext z
    simp
  rw [h, variance_const_add (by fun_prop)]

variable {g : X → ℝ} {C₁ C₂ : ℝ}

omit [FiniteDimensional ℝ X] in
theorem integral_tilted_map_add_clm (A : Y →L[ℝ] X) (m : X) [SecondCountableTopology X]
    (hg : Continuous g) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : X → G}
    (hf : Continuous f) :
    ∫ x, f x ∂((stdGaussian Y).map fun z ↦ m + A z).tilted g =
      ∫ z, f (m + A z) ∂(stdGaussian Y).tilted fun z ↦ g (m + A z) := by
  have h2 := map_tilted_comp (μ := stdGaussian Y) (φ := fun z ↦ m + A z) (g := g)
    (by fun_prop) (by fun_prop)
  rw [← h2, integral_map (by fun_prop) (hf.stronglyMeasurable.aestronglyMeasurable)]
  rfl

omit [FiniteDimensional ℝ X] in
private theorem variance_tilted_map_stdGaussian_le (A : Y →L[ℝ] X) (m : X) {V f F : X → ℝ}
    (hV : ContDiff ℝ 2 V) (hf : ContDiff ℝ 1 f)
    (hF : ∀ x ξ, 2 * fderiv ℝ f x ξ ≤ fderiv ℝ (fderiv ℝ V) x ξ ξ + F x)
    (hFi : Integrable F (((stdGaussian Y).map fun z ↦ m + A z).tilted fun x ↦ -V x)) :
    Var[f; ((stdGaussian Y).map fun z ↦ m + A z).tilted fun x ↦ -V x] ≤
      ∫ x, F x ∂((stdGaussian Y).map fun z ↦ m + A z).tilted fun x ↦ -V x := by
  have hVc : Continuous V := hV.continuous
  have hfc : Continuous f := hf.continuous
  have hT : Continuous fun z : Y ↦ m + A z := by fun_prop
  have hTd : ContDiff ℝ 2 fun z : Y ↦ m + A z := by fun_prop
  have h1 : ((stdGaussian Y).map fun z ↦ m + A z).tilted (fun x ↦ -V x) =
      ((volume : Measure Y).tilted fun z ↦ -(‖z‖ ^ 2 / 2 + V (m + A z))).map
        fun z ↦ m + A z := by
    have h2 := map_tilted_comp (μ := stdGaussian Y) (φ := fun z ↦ m + A z) (g := fun x ↦ -V x)
      (by fun_prop) (by fun_prop)
    rw [← h2, ← tilted_neg_norm_sq_div_two, tilted_tilted (by
      simpa only [neg_div] using integrable_exp_neg_norm_sq_div_two (E := Y))]
    congr 2
    funext z
    simp only [Pi.add_apply, Function.comp_apply]
    ring
  rw [h1] at hFi ⊢
  rw [variance_map hfc.aemeasurable hT.aemeasurable,
    integral_map hT.aemeasurable hFi.aestronglyMeasurable]
  have hWd : ContDiff ℝ 2 fun z : Y ↦ ‖z‖ ^ 2 / 2 := (contDiff_norm_sq ℝ).div_const 2
  have hVd : ContDiff ℝ 2 fun z : Y ↦ V (m + A z) := hV.comp hTd
  refine ProbabilityTheory.variance_tilted_le_integral (volume : Measure Y)
    (V := fun z ↦ ‖z‖ ^ 2 / 2 + V (m + A z)) (f := fun z ↦ f (m + A z))
    (F := fun z ↦ F (m + A z)) (hWd.add hVd) (hf.comp (hTd.of_le one_le_two)) (fun z ζ ↦ ?_)
    ((integrable_map_measure hFi.aestronglyMeasurable hT.aemeasurable).1 hFi)
  have h3 : fderiv ℝ (fderiv ℝ fun z : Y ↦ ‖z‖ ^ 2 / 2 + V (m + A z)) z =
      fderiv ℝ (fderiv ℝ fun z : Y ↦ ‖z‖ ^ 2 / 2) z +
        fderiv ℝ (fderiv ℝ fun z : Y ↦ V (m + A z)) z := by
    have h4 : (fderiv ℝ fun z : Y ↦ ‖z‖ ^ 2 / 2 + V (m + A z)) =
        fun z ↦ fderiv ℝ (fun z : Y ↦ ‖z‖ ^ 2 / 2) z + fderiv ℝ (fun z : Y ↦ V (m + A z)) z :=
      funext fun z ↦ fderiv_fun_add (hWd.differentiable two_ne_zero z)
        (hVd.differentiable two_ne_zero z)
    rw [h4]
    exact fderiv_fun_add
      (((hWd.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) z)
      (((hVd.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) z)
  rw [h3, fderiv_fderiv_comp_add_clm A m hV,
    congrFun (fderiv_comp_add_clm A m (hf.differentiable one_ne_zero)) z]
  simp only [_root_.add_apply, fderiv_fderiv_norm_sq_div_two, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply]
  have h5 := hF (m + A z) (A ζ)
  have h6 : 0 ≤ ⟪ζ, ζ⟫ := real_inner_self_nonneg
  linarith

private theorem integral_tilted_map_stdGaussian_sub_log_le (A : Y →L[ℝ] X) (m : X)
    (hg : ContDiff ℝ 2 g)
    (h₁ : ∀ x, ‖fderiv ℝ g x‖ ≤ C₁) (h₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ C₂) :
    ∫ x, g x ∂((stdGaussian Y).map fun z ↦ m + A z).tilted g -
        log (∫ x, exp (g x) ∂(stdGaussian Y).map fun z ↦ m + A z) ≤
      (∫ x, Var[fderiv ℝ g x; (stdGaussian Y).map fun z ↦ m + A z]
        ∂((stdGaussian Y).map fun z ↦ m + A z).tilted g) / 2 := by
  have hgc : Continuous g := hg.continuous
  have hg'c : Continuous (fderiv ℝ g) := hg.continuous_fderiv two_ne_zero
  have hgA := fderiv_comp_add_clm A m (hg.differentiable two_ne_zero)
  have hC₂ := (norm_nonneg (fderiv ℝ (fderiv ℝ g) 0)).trans (h₂ 0)
  have h := integral_tilted_sub_log_le_stdGaussian (g := fun z : Y ↦ g (m + A z))
    (C₁ := C₁ * ‖A‖) (C₂ := C₂ * ‖A‖ * ‖A‖) (hg.comp (by fun_prop))
    (fun z ↦ by
      rw [hgA]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (h₁ _) (norm_nonneg _)))
    (fun z ↦ by
      rw [fderiv_fderiv_comp_add_clm A m hg]
      refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun ζ η ↦ ?_
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.compL_apply]
      calc ‖fderiv ℝ (fderiv ℝ g) (m + A z) (A ζ) (A η)‖
          ≤ ‖fderiv ℝ (fderiv ℝ g) (m + A z)‖ * ‖A ζ‖ * ‖A η‖ :=
            ContinuousLinearMap.le_opNorm₂ _ _ _
        _ ≤ C₂ * (‖A‖ * ‖ζ‖) * (‖A‖ * ‖η‖) := by
            gcongr
            exacts [h₂ _, A.le_opNorm _, A.le_opNorm _]
        _ = C₂ * ‖A‖ * ‖A‖ * ‖ζ‖ * ‖η‖ := by ring)
  simp only [variance_dual_map_stdGaussian]
  rw [integral_tilted_map_add_clm A m hgc hgc, integral_tilted_map_add_clm A m hgc
    (f := fun x ↦ ‖fderiv ℝ g x ∘L A‖ ^ 2) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop)]
  simpa only [hgA] using h

private theorem variance_integral_fderiv_map_stdGaussian_le (A : Y →L[ℝ] X) (m : X)
    (hg : ContDiff ℝ 1 g) (h₁ : ∀ x, ‖fderiv ℝ g x‖ ≤ C₁) :
    Var[⇑(∫ x, fderiv ℝ g x ∂((stdGaussian Y).map fun z ↦ m + A z).tilted g : StrongDual ℝ X);
        (stdGaussian Y).map fun z ↦ m + A z] / 2 ≤
      ∫ x, g x ∂((stdGaussian Y).map fun z ↦ m + A z).tilted g -
        log (∫ x, exp (g x) ∂(stdGaussian Y).map fun z ↦ m + A z) := by
  have hgc : Continuous g := hg.continuous
  have hg'c : Continuous (fderiv ℝ g) := hg.continuous_fderiv one_ne_zero
  have hgA := fderiv_comp_add_clm A m (hg.differentiable one_ne_zero)
  have hbd (z : Y) : ‖fderiv ℝ (fun z : Y ↦ g (m + A z)) z‖ ≤ C₁ * ‖A‖ := by
    rw [hgA]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (h₁ _) (norm_nonneg _))
  have hgT : ContDiff ℝ 1 fun z : Y ↦ g (m + A z) := hg.comp (by fun_prop)
  have h := norm_integral_fderiv_sq_le_stdGaussian (g := fun z : Y ↦ g (m + A z))
    (C₁ := C₁ * ‖A‖) hgT hbd
  have hexp : Integrable (fun z : Y ↦ exp (g (m + A z))) (stdGaussian Y) :=
    (HasLinearGrowth.of_norm_fderiv_le (hgT.differentiable one_ne_zero) hbd).exp.integrable _
      (by fun_prop)
  have hprob : IsProbabilityMeasure ((stdGaussian Y).tilted fun z ↦ g (m + A z)) :=
    isProbabilityMeasure_tilted hexp
  rw [variance_dual_map_stdGaussian, integral_tilted_map_add_clm A m hgc hgc,
    integral_tilted_map_add_clm A m hgc hg'c, integral_map (by fun_prop) (by fun_prop)]
  have h2 : (∫ z, fderiv ℝ g (m + A z) ∂(stdGaussian Y).tilted fun z ↦ g (m + A z)) ∘L A =
      ∫ z, fderiv ℝ (fun z : Y ↦ g (m + A z)) z ∂(stdGaussian Y).tilted fun z ↦ g (m + A z) := by
    rw [hgA]
    exact (ContinuousLinearMap.integral_comp_comm ((ContinuousLinearMap.compL ℝ Y X ℝ).flip A)
      (Integrable.of_bound (by fun_prop) C₁ (ae_of_all _ fun z ↦ h₁ _))).symm
  rw [h2]
  exact h

variable (μ : Measure X) [IsGaussian μ]

/-- **The Brascamp–Lieb inequality** relative to a Gaussian measure. The function `F` majorizes the
Legendre transform of the second derivative of `V` at `2 f'`. -/
theorem IsGaussian.variance_tilted_le_integral {V f F : X → ℝ} (hV : ContDiff ℝ 2 V)
    (hf : ContDiff ℝ 1 f)
    (hF : ∀ x ξ, 2 * fderiv ℝ f x ξ ≤ fderiv ℝ (fderiv ℝ V) x ξ ξ + F x)
    (hFi : Integrable F (μ.tilted fun x ↦ -V x)) :
    Var[f; μ.tilted fun x ↦ -V x] ≤ ∫ x, F x ∂μ.tilted fun x ↦ -V x := by
  obtain ⟨A, m, hμ⟩ := IsGaussian.exists_eq_map_stdGaussian μ
  rw [hμ] at hFi ⊢
  exact variance_tilted_map_stdGaussian_le A m hV hf hF hFi

/-- **Gross's logarithmic Sobolev inequality** for a Gaussian measure `μ`: the entropy of
`μ.tilted g` is at most half the mean variance of `g'(x)` under `μ`. -/
theorem IsGaussian.integral_tilted_sub_log_le (hg : ContDiff ℝ 2 g)
    (h₁ : ∀ x, ‖fderiv ℝ g x‖ ≤ C₁) (h₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ C₂) :
    ∫ x, g x ∂μ.tilted g - log (∫ x, exp (g x) ∂μ) ≤
      (∫ x, Var[fderiv ℝ g x; μ] ∂μ.tilted g) / 2 := by
  obtain ⟨A, m, hμ⟩ := IsGaussian.exists_eq_map_stdGaussian μ
  rw [hμ]
  exact integral_tilted_map_stdGaussian_sub_log_le A m hg h₁ h₂

/-- The entropy of `μ.tilted g` is at least half the variance of its mean derivative. -/
theorem IsGaussian.variance_integral_fderiv_le (hg : ContDiff ℝ 1 g)
    (h₁ : ∀ x, ‖fderiv ℝ g x‖ ≤ C₁) :
    Var[⇑(∫ x, fderiv ℝ g x ∂μ.tilted g : StrongDual ℝ X); μ] / 2 ≤
      ∫ x, g x ∂μ.tilted g - log (∫ x, exp (g x) ∂μ) := by
  obtain ⟨A, m, hμ⟩ := IsGaussian.exists_eq_map_stdGaussian μ
  rw [hμ]
  exact variance_integral_fderiv_map_stdGaussian_le A m hg h₁

end Finite

end ProbabilityTheory
