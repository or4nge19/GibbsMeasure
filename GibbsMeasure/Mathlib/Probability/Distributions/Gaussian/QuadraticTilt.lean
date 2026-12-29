/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Probability.Distributions.Gaussian.ComplexWeight
public import GibbsMeasure.Mathlib.Probability.Distributions.Gaussian.IntegrableExpNorm
public import GibbsMeasure.Mathlib.Analysis.Analytic.IntegralCExp
public import GibbsMeasure.Mathlib.Analysis.Matrix.TraceLogAnalytic
public import GibbsMeasure.Mathlib.Analysis.Matrix.BlockCombesThomas
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.Matrix.Order

/-!
# Complex quadratic insertions in the precision Gaussian

The measure is the existing `multivariateGaussianPi K 0`. A quadratic insertion changes its
precision to `K.map Complex.ofReal - H`, retaining the original normalization. The integration
variable remains real and the quadratic pairing is bilinear. Absolute exponential moments of
linear insertions permit differentiation of the existing complex Gaussian source formula.

The quadratic normalizer is jointly holomorphic on the relative operator ball. Its branch at
zero is the existing trace-log series; its normalized bilinear covariance is the inverse
perturbed precision. Whitening uses Mathlib's `CFC.sqrt`, and all formulas include dimension
zero. The logarithm, normalizer and covariance bounds retain their explicit dimension factors;
a scalar insertion gives the principal complex power of the scalar precision.
-/

@[expose] public section

noncomputable section

open MeasureTheory Complex Matrix Filter Set
open scoped Real Matrix.Norms.L2Operator

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A complex insertion uses the perturbed precision and the original real normalizer. -/
theorem integral_cexp_quadratic_multivariateGaussianPi (K : Matrix ι ι ℝ)
    (H : Matrix ι ι ℂ) :
    ∫ x : ι → ℝ, cexp ((1 / 2) * ((ofReal ∘ x) ⬝ᵥ H *ᵥ (ofReal ∘ x)))
      ∂multivariateGaussianPi K 0 =
      (Real.sqrt (K.det / (2 * π) ^ Fintype.card ι) : ℂ) *
        ∫ x : ι → ℝ, cexp (-(1 / 2) *
          ((ofReal ∘ x) ⬝ᵥ (K.map ofReal - H) *ᵥ (ofReal ∘ x))) := by
  rw [integral_multivariateGaussianPi_zero, Complex.real_smul]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun x ↦ by
    dsimp only
    rw [Complex.real_smul, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    have hKx : (ofReal ∘ x) ⬝ᵥ K.map ofReal *ᵥ (ofReal ∘ x) =
        ((x ⬝ᵥ K *ᵥ x : ℝ) : ℂ) := by
      simp [dotProduct, mulVec]
    simp only [sub_mulVec, dotProduct_sub, hKx]
    push_cast
    ring

/-- Strict accretivity of the perturbed precision guarantees nonvanishing of the tilt. -/
theorem integral_cexp_quadratic_multivariateGaussianPi_ne_zero {K : Matrix ι ι ℝ}
    (hK : K.PosDef) {H : Matrix ι ι ℂ} (hH : H.IsSymm)
    (hKH : ((K.map ofReal - H).map re).PosDef) :
    (∫ x : ι → ℝ, cexp ((1 / 2) * ((ofReal ∘ x) ⬝ᵥ H *ᵥ (ofReal ∘ x)))
      ∂multivariateGaussianPi K 0) ≠ 0 := by
  rw [integral_cexp_quadratic_multivariateGaussianPi]
  refine mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ?_).ne')
    (integral_cexp_neg_half_dotProduct_mulVec_ne_zero ?_ hKH)
  · exact div_pos hK.det_pos (by positivity)
  · exact (hK.isHermitian.isSymm.map _).sub hH

end ProbabilityTheory

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}

omit [DecidableEq ι] in
/-- An accretive complex Gaussian weight has every absolute exponential linear moment. -/
theorem integrable_norm_cexp_mul_exp_sum_norm (hA : (A.map re).PosDef)
    (R : ℝ) (hR : 0 ≤ R) :
    Integrable (fun x : ι → ℝ ↦
      ‖cexp (-(1 / 2) * ((ofReal ∘ x) ⬝ᵥ A *ᵥ (ofReal ∘ x)))‖ *
        Real.exp (R * ∑ i, ‖(x i : ℂ)‖)) := by
  classical
  let B := A.map re
  let c := Real.sqrt (B.det / (2 * π) ^ Fintype.card ι)
  have hc : c ≠ 0 := (Real.sqrt_pos.mpr (div_pos hA.det_pos (by positivity))).ne'
  have := ProbabilityTheory.isGaussian_multivariateGaussianPi hA (0 : ι → ℝ)
  have hi : Integrable (fun x : ι → ℝ ↦ Real.exp (R * ∑ i, ‖(x i : ℂ)‖))
      (ProbabilityTheory.multivariateGaussianPi B 0) := by
    refine (ProbabilityTheory.IsGaussian.integrable_exp_mul_norm
      (ProbabilityTheory.multivariateGaussianPi B 0) (R * Fintype.card ι)).mono'
      (by exact (show Continuous _ by fun_prop).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    calc R * ∑ i, ‖(x i : ℂ)‖ ≤ R * ∑ _i : ι, ‖x‖ := by
           gcongr with i
           simpa only [Complex.norm_real] using norm_le_pi_norm x i
      _ = _ := by simp; ring
  rw [ProbabilityTheory.multivariateGaussianPi,
    integrable_withDensity_iff_integrable_smul'
      (ProbabilityTheory.measurable_multivariateGaussianPDF B 0)
      (ae_of_all _ (ProbabilityTheory.multivariateGaussianPDF_lt_top B 0))] at hi
  convert hi.const_mul c⁻¹ using 1
  funext x
  rw [norm_cexp_neg_half_ofReal_comp_dotProduct_mulVec]
  simp only [ProbabilityTheory.toReal_multivariateGaussianPDF,
    ProbabilityTheory.multivariateGaussianPDFReal, sub_zero, smul_eq_mul]
  dsimp only [c]
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

/-- The linear-source derivative of the accretive Gaussian, with its exact mean. -/
theorem integral_cexp_neg_half_mul_dotProduct (hA : A.IsSymm)
    (hre : (A.map re).PosDef) (J v : ι → ℂ) :
    (∫ x : ι → ℝ,
      (cexp (-(1 / 2) * ((ofReal ∘ x) ⬝ᵥ A *ᵥ (ofReal ∘ x))) *
        (v ⬝ᵥ (ofReal ∘ x))) * cexp (J ⬝ᵥ (ofReal ∘ x))) =
      (∫ x : ι → ℝ, cexp (-(1 / 2) * ((ofReal ∘ x) ⬝ᵥ A *ᵥ (ofReal ∘ x)))) *
        cexp ((1 / 2) * (J ⬝ᵥ A⁻¹ *ᵥ J)) * (v ⬝ᵥ A⁻¹ *ᵥ J) := by
  let w := fun x : ι → ℝ ↦ cexp (-(1 / 2) *
    ((ofReal ∘ x) ⬝ᵥ A *ᵥ (ofReal ∘ x)))
  let F := fun z : ι → ℂ ↦ ∫ x : ι → ℝ, w x * cexp (∑ i, z i * (x i : ℂ))
  have hw : AEStronglyMeasurable w volume :=
    (show Continuous w by dsimp [w]; fun_prop).aestronglyMeasurable
  have hV (i : ι) : AEStronglyMeasurable (fun x : ι → ℝ ↦ (x i : ℂ)) volume :=
    (Complex.continuous_ofReal.comp (continuous_apply i)).aestronglyMeasurable
  have hi := integrable_norm_cexp_mul_exp_sum_norm hre
  have ha := analyticOnNhd_integral_mul_exp_of_integrable_exp_norm hw hV hi
  have hF (z : ι → ℂ) : F z = (∫ x, w x) * cexp ((1 / 2) * (z ⬝ᵥ A⁻¹ *ᵥ z)) := by
    simpa only [F, w, ← Complex.exp_add, dotProduct, Function.comp_apply] using
      integral_cexp_neg_half_dotProduct_mulVec_add_dotProduct hA hre z
  have he (t : ℂ) : (J + t • v) ⬝ᵥ A⁻¹ *ᵥ (J + t • v) =
      (J ⬝ᵥ A⁻¹ *ᵥ J) + t * (2 * (v ⬝ᵥ A⁻¹ *ᵥ J)) +
        t ^ 2 * (v ⬝ᵥ A⁻¹ *ᵥ v) := by
    simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct,
      smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [hA.inv.dotProduct_mulVec_comm (x := J) (y := v)]
    ring
  have hq : HasDerivAt (fun t : ℂ ↦ (1 / 2) *
      ((J + t • v) ⬝ᵥ A⁻¹ *ᵥ (J + t • v))) (v ⬝ᵥ A⁻¹ *ᵥ J) 0 := by
    simp_rw [he]
    convert (((hasDerivAt_const (0 : ℂ) (J ⬝ᵥ A⁻¹ *ᵥ J)).add
      ((hasDerivAt_id 0).mul_const (2 * (v ⬝ᵥ A⁻¹ *ᵥ J)))).add
      (((hasDerivAt_id 0).pow 2).mul_const (v ⬝ᵥ A⁻¹ *ᵥ v))).const_mul (1 / 2 : ℂ)
      using 1 <;> norm_num
    ring
  have hd : HasDerivAt (fun t : ℂ ↦ F (J + t • v)) (fderiv ℂ F J v) 0 := by
    have h : HasFDerivAt F (fderiv ℂ F J) (J + (0 : ℂ) • v) := by
      simpa only [zero_smul, add_zero] using (ha J (mem_univ J)).differentiableAt.hasFDerivAt
    convert h.comp_hasDerivAt 0
      (((hasDerivAt_id (0 : ℂ)).smul_const v).const_add J) using 1 <;> simp [Function.comp_def]
  have hd' : HasDerivAt (fun t : ℂ ↦ F (J + t • v))
      ((∫ x, w x) * cexp ((1 / 2) * (J ⬝ᵥ A⁻¹ *ᵥ J)) * (v ⬝ᵥ A⁻¹ *ᵥ J)) 0 := by
    simp_rw [hF]
    simpa only [zero_smul, add_zero, mul_assoc] using hq.cexp.const_mul (∫ x, w x)
  have hh := hd.unique hd'
  change fderiv ℂ (fun z : ι → ℂ ↦ ∫ x : ι → ℝ,
    w x * cexp (∑ i, z i * (x i : ℂ))) J v = _ at hh
  rw [fderiv_integral_mul_exp_sum_apply hw hV hi] at hh
  exact hh

/-- The unnormalized bilinear second moment is the inverse complex precision times its mass. -/
theorem integral_cexp_neg_half_mul_dotProduct_mul_dotProduct (hA : A.IsSymm)
    (hre : (A.map re).PosDef) (v u : ι → ℂ) :
    (∫ x : ι → ℝ, cexp (-(1 / 2) * ((ofReal ∘ x) ⬝ᵥ A *ᵥ (ofReal ∘ x))) *
      (v ⬝ᵥ (ofReal ∘ x)) * (u ⬝ᵥ (ofReal ∘ x))) =
      (∫ x : ι → ℝ, cexp (-(1 / 2) * ((ofReal ∘ x) ⬝ᵥ A *ᵥ (ofReal ∘ x)))) *
        (v ⬝ᵥ A⁻¹ *ᵥ u) := by
  let w := fun x : ι → ℝ ↦ cexp (-(1 / 2) *
    ((ofReal ∘ x) ⬝ᵥ A *ᵥ (ofReal ∘ x)))
  have hw : AEStronglyMeasurable w volume :=
    (show Continuous w by dsimp [w]; fun_prop).aestronglyMeasurable
  have hV (i : ι) : AEStronglyMeasurable (fun x : ι → ℝ ↦ (x i : ℂ)) volume :=
    (Complex.continuous_ofReal.comp (continuous_apply i)).aestronglyMeasurable
  have hi := integrable_norm_cexp_mul_exp_sum_norm hre
  have hwi := integrable_exp_norm_mul_sum hw hV hi v
  have hwm : AEStronglyMeasurable (fun x ↦ w x * ∑ i, v i * (x i : ℂ)) volume :=
    hw.mul (Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ (hV i).const_mul _)
  let F := fun z : ι → ℂ ↦ ∫ x : ι → ℝ,
    (w x * ∑ i, v i * (x i : ℂ)) * cexp (∑ i, z i * (x i : ℂ))
  have ha := analyticOnNhd_integral_mul_exp_of_integrable_exp_norm hwm hV hwi
  have hF (t : ℂ) : F (t • u) = (∫ x, w x) *
      cexp ((1 / 2) * t ^ 2 * (u ⬝ᵥ A⁻¹ *ᵥ u)) * (t * (v ⬝ᵥ A⁻¹ *ᵥ u)) := by
    have h := integral_cexp_neg_half_mul_dotProduct hA hre (t • u) v
    have hqu : (t • u) ⬝ᵥ A⁻¹ *ᵥ (t • u) = t ^ 2 * (u ⬝ᵥ A⁻¹ *ᵥ u) := by
      rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      ring
    have hli : v ⬝ᵥ A⁻¹ *ᵥ (t • u) = t * (v ⬝ᵥ A⁻¹ *ᵥ u) := by
      rw [mulVec_smul, dotProduct_smul, smul_eq_mul]
    rw [hqu, hli] at h
    simpa only [F, w, Function.comp_apply, dotProduct, mul_assoc] using h
  have hd : HasDerivAt (fun t : ℂ ↦ F (t • u)) (fderiv ℂ F 0 u) 0 := by
    have h : HasFDerivAt F (fderiv ℂ F 0) ((0 : ℂ) • u) := by
      simpa only [zero_smul] using (ha 0 (mem_univ 0)).differentiableAt.hasFDerivAt
    convert h.comp_hasDerivAt 0 ((hasDerivAt_id (0 : ℂ)).smul_const u) using 1 <;>
      simp [Function.comp_def]
  have hd' : HasDerivAt (fun t : ℂ ↦ F (t • u))
      ((∫ x, w x) * (v ⬝ᵥ A⁻¹ *ᵥ u)) 0 := by
    simp_rw [hF]
    convert (((((hasDerivAt_id (0 : ℂ)).pow 2).const_mul (1 / 2 : ℂ)).mul_const
      (u ⬝ᵥ A⁻¹ *ᵥ u)).cexp.const_mul (∫ x, w x)).mul
      ((hasDerivAt_id 0).mul_const (v ⬝ᵥ A⁻¹ *ᵥ u)) using 1 <;> simp [Pi.mul_def]
  have hh := hd.unique hd'
  change fderiv ℂ (fun z : ι → ℂ ↦ ∫ x : ι → ℝ,
    (w x * ∑ i, v i * (x i : ℂ)) * cexp (∑ i, z i * (x i : ℂ))) 0 u = _ at hh
  rw [fderiv_integral_mul_exp_sum_apply hwm hV hwi] at hh
  simpa only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, Complex.exp_zero, mul_one, w,
    dotProduct, Function.comp_apply] using hh

/-- The quadratic form at a real vector is controlled by the complex `L²` operator norm. -/
theorem norm_ofReal_dotProduct_mulVec_le (H : Matrix ι ι ℂ) (x : ι → ℝ) :
    ‖(ofReal ∘ x) ⬝ᵥ H *ᵥ (ofReal ∘ x)‖ ≤ ‖H‖ * ∑ i, x i ^ 2 := by
  have hs : star (ofReal ∘ x) = ofReal ∘ x := by
    ext i
    simp
  simpa only [hs, Function.comp_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs] using
    norm_star_dotProduct_mulVec_le_l2_opNorm H (ofReal ∘ x)

/-- A closed relative precision ball retains its exact Gaussian quadratic decay. -/
theorem norm_cexp_neg_half_one_sub_le {H : Matrix ι ι ℂ} {θ : ℝ} (hH : ‖H‖ ≤ θ)
    (x : ι → ℝ) :
    ‖cexp (-(1 / 2) * ((ofReal ∘ x) ⬝ᵥ (1 - H) *ᵥ (ofReal ∘ x)))‖ ≤
      Real.exp (-(1 / 2) * (1 - θ) * ∑ i, x i ^ 2) := by
  have hq := (Complex.re_le_norm _).trans
    ((norm_ofReal_dotProduct_mulVec_le H x).trans
      (mul_le_mul_of_nonneg_right hH (Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i))))
  rw [Complex.norm_exp, Real.exp_le_exp]
  have he : (-(1 / 2) * ((ofReal ∘ x) ⬝ᵥ (1 - H) *ᵥ (ofReal ∘ x))).re =
      -(1 / 2) * ((∑ i, x i ^ 2) - ((ofReal ∘ x) ⬝ᵥ H *ᵥ (ofReal ∘ x)).re) := by
    rw [sub_mulVec, one_mulVec, dotProduct_sub]
    simp [Complex.mul_re, dotProduct, Function.comp_def, pow_two]
  rw [he]
  nlinarith

/-- The real part of `1 - H` is positive definite in the relative operator unit ball. -/
theorem posDef_map_re_one_sub (hH : A.IsSymm) (hA : ‖A‖ < 1) :
    ((1 - A).map re).PosDef := by
  refine posDef_iff_dotProduct_mulVec.mpr
    ⟨isHermitian_iff_isSymm.mpr ((isSymm_one.sub hH).map re), fun x hx ↦ ?_⟩
  have hs : 0 < ∑ i, x i ^ 2 := by
    exact Finset.sum_pos' (fun i _ ↦ sq_nonneg (x i)) (by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
      exact ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩)
  have hq := (Complex.re_le_norm _).trans (norm_ofReal_dotProduct_mulVec_le A x)
  have he : x ⬝ᵥ (1 - A).map re *ᵥ x =
      (∑ i, x i ^ 2) - ((ofReal ∘ x) ⬝ᵥ A *ᵥ (ofReal ∘ x)).re := by
    have h := congrArg Complex.re (ofReal_comp_dotProduct_mulVec (1 - A) x)
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero] at h
    norm_num at h
    rw [← h, sub_mulVec, one_mulVec, dotProduct_sub]
    simp [dotProduct, Function.comp_def, pow_two]
  simpa only [star_trivial, he] using (show 0 < x ⬝ᵥ (1 - A).map re *ᵥ x from by
    rw [he]
    nlinarith)

/-- The Gaussian normalizer is jointly analytic in every matrix entry in the relative ball.
Symmetry is required for its determinant formula, not for this analytic integral. -/
theorem analyticOnNhd_integral_cexp_neg_half_one_sub :
    AnalyticOnNhd ℂ (fun H : Matrix ι ι ℂ ↦ ∫ x : ι → ℝ,
      cexp (-(1 / 2) * ((ofReal ∘ x) ⬝ᵥ (1 - H) *ᵥ (ofReal ∘ x))))
      (Metric.ball 0 1) := by
  have hd (x : ι → ℝ) : Differentiable ℂ (fun H : Matrix ι ι ℂ ↦
      cexp (-(1 / 2) * ((ofReal ∘ x) ⬝ᵥ (1 - H) *ᵥ (ofReal ∘ x)))) := by
    change Differentiable ℂ (fun H : Matrix ι ι ℂ ↦
      cexp (-(1 / 2) * ∑ i, (ofReal ∘ x) i * ∑ j, (1 - H) i j * (ofReal ∘ x) j))
    have he (i j : ι) : Differentiable ℂ (fun H : Matrix ι ι ℂ ↦ (1 - H) i j) := by
      have hl : Differentiable ℂ (fun H : Matrix ι ι ℂ ↦ H i j) :=
        (LinearMap.toContinuousLinearMap (entryLinearMap ℂ ℂ i j)).differentiable
      convert! (differentiable_const ((1 : Matrix ι ι ℂ) i j)).sub hl using 1
    exact ((Differentiable.fun_sum fun i _ ↦
      (Differentiable.fun_sum fun j _ ↦ (he i j).mul_const ((ofReal ∘ x) j)).const_mul
        ((ofReal ∘ x) i)).const_mul (-(1 / 2) : ℂ)).cexp
  refine analyticOnNhd_integral_of_locally_dominated Metric.isOpen_ball
    (fun H _ ↦ (show Continuous _ by fun_prop).aestronglyMeasurable)
    (ae_of_all _ fun x ↦ (hd x).differentiableOn) ?_
  intro H hH
  have hH' : ‖H‖ < 1 := mem_ball_zero_iff.mp hH
  let θ := (‖H‖ + 1) / 2
  have hθ : θ < 1 := by dsimp [θ]; linarith
  have hi : Integrable (fun x : ι → ℝ ↦
      Real.exp (-(1 / 2) * (1 - θ) * ∑ i, x i ^ 2)) := by
    have hp : ((1 - θ) • (1 : Matrix ι ι ℝ)).PosDef :=
      PosDef.one.smul (by linarith)
    convert ProbabilityTheory.integrable_exp_neg_half_dotProduct_mulVec hp using 1
    funext x
    congr 1
    simp [smul_mulVec, one_mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, pow_two, mul_assoc, mul_left_comm]
  refine ⟨(1 - ‖H‖) / 2, by linarith, _, hi, ae_of_all _ fun x J hJ ↦ ?_⟩
  apply norm_cexp_neg_half_one_sub_le
  have hn : ‖J‖ ≤ ‖J - H‖ + ‖H‖ := by simpa using norm_add_le (J - H) H
  rw [Metric.mem_ball, dist_eq_norm] at hJ
  dsimp [θ]
  linarith

/-- The branch at the real Gaussian is the existing analytic trace-log branch. The proof uses
continuity of the integral and uniqueness of a continuous square root, without assuming its
nonvanishing or choosing eigenvalue square roots. -/
theorem integral_cexp_neg_half_one_sub_div_eq_exp_trace_log (hA : A.IsSymm)
    (hn : ‖A‖ < 1) :
    (∫ x : ι → ℝ, cexp (-(1 / 2) *
      ((ofReal ∘ x) ⬝ᵥ (1 - A) *ᵥ (ofReal ∘ x)))) /
      (∫ x : ι → ℝ, cexp (-(1 / 2) *
        ((ofReal ∘ x) ⬝ᵥ (1 : Matrix ι ι ℂ) *ᵥ (ofReal ∘ x)))) =
      cexp (-(1 / 2) * ∑' k : ℕ, (-1) ^ (k + 1) * ((-A) ^ k).trace / k) := by
  let Z : ℝ → ℂ := fun t ↦ ∫ x : ι → ℝ, cexp (-(1 / 2) *
    ((ofReal ∘ x) ⬝ᵥ (1 - (t : ℂ) • A) *ᵥ (ofReal ∘ x)))
  let g : ℝ → ℂ := fun t ↦ ∑' k : ℕ,
    (-1) ^ (k + 1) * ((-((t : ℂ) • A)) ^ k).trace / k
  let q : ℝ → ℂ := fun t ↦ Z t * cexp ((1 / 2) * g t) / Z 0
  have hnorm (t : ℝ) (ht : t ∈ Icc 0 1) : ‖(t : ℂ) • A‖ < 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg A) ht.2).trans_lt hn
  have hp (t : ℝ) (ht : t ∈ Icc 0 1) : ((1 - (t : ℂ) • A).map re).PosDef :=
    posDef_map_re_one_sub (hA.smul _) (hnorm t ht)
  have hstd : ((1 : Matrix ι ι ℂ).map re).PosDef := by simpa using
    (PosDef.one : (1 : Matrix ι ι ℝ).PosDef)
  have hZ0 : Z 0 ≠ 0 := by
    simpa only [Z, Complex.ofReal_zero, zero_smul, sub_zero] using
      integral_cexp_neg_half_dotProduct_mulVec_ne_zero isSymm_one hstd
  have hsq (t : ℝ) (ht : t ∈ Icc 0 1) :
      Z t ^ 2 = (2 * π : ℂ) ^ Fintype.card ι / (1 - (t : ℂ) • A).det :=
    integral_cexp_neg_half_dotProduct_mulVec_sq (isSymm_one.sub (hA.smul _)) (hp t ht)
  have hsq0 : Z 0 ^ 2 = (2 * π : ℂ) ^ Fintype.card ι := by
    simpa only [Complex.ofReal_zero, zero_smul, sub_zero, det_one, div_one] using
      hsq 0 (by norm_num)
  have hg (t : ℝ) (ht : t ∈ Icc 0 1) : cexp (g t) = (1 - (t : ℂ) • A).det := by
    have hs : spectralRadius ℂ (-((t : ℂ) • A)) < 1 :=
      spectralRadius_lt_one_of_norm_lt_one (by rw [norm_neg]; exact hnorm t ht)
    simpa only [g, sub_eq_add_neg] using exp_tsum_trace_log hs
  have hq2 (t : ℝ) (ht : t ∈ Icc 0 1) : q t ^ 2 = 1 := by
    have he : cexp ((1 / 2) * g t) ^ 2 = cexp (g t) := by
      rw [pow_two, ← Complex.exp_add]
      congr 1
      ring
    have hd := (isUnit_det_of_isSymm_of_posDef_map_re
      (isSymm_one.sub (hA.smul _)) (hp t ht)).ne_zero
    have hc : (2 * π : ℂ) ^ Fintype.card ι ≠ 0 :=
      pow_ne_zero _ (by exact_mod_cast Real.two_pi_pos.ne')
    dsimp only [q]
    rw [div_pow, mul_pow, he, hg t ht, hsq t ht, hsq0]
    field_simp
  have hlin : Continuous (fun t : ℝ ↦ (t : ℂ) • A) := by fun_prop
  have hZc : ContinuousOn Z (Icc 0 1) :=
    analyticOnNhd_integral_cexp_neg_half_one_sub.continuousOn.comp hlin.continuousOn
      (fun t ht ↦ mem_ball_zero_iff.mpr (hnorm t ht))
  have hgc : ContinuousOn g (Icc 0 1) :=
    continuousOn_tsum_trace_log.comp hlin.neg.continuousOn
      (fun t ht ↦ mem_ball_zero_iff.mpr (by simpa only [norm_neg] using hnorm t ht))
  have hqc : ContinuousOn q (Icc 0 1) :=
    (hZc.mul (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul hgc))).div_const _
  have hmaps : MapsTo q (Icc 0 1) ({1, -1} : Set ℂ) := by
    intro t ht
    simpa only [mem_insert_iff, mem_singleton_iff] using sq_eq_one_iff.mp (hq2 t ht)
  have hg0 : g 0 = 0 := by
    change (∑' k : ℕ, (-1 : ℂ) ^ (k + 1) *
      ((-((0 : ℂ) • A)) ^ k).trace / k) = 0
    have he (k : ℕ) : (-1 : ℂ) ^ (k + 1) *
        ((-((0 : ℂ) • A)) ^ k).trace / k = 0 := by
      cases k <;> simp
    simp_rw [he]
    exact tsum_zero
  have hq0 : q 0 = 1 := by simp [q, hg0, hZ0]
  have hq1 : q 1 = 1 := by
    have h := isPreconnected_Icc.constant_of_mapsTo (Set.toFinite ({1, -1} : Set ℂ)).isDiscrete
      hqc hmaps (x := (1 : ℝ)) (y := 0) (by norm_num) (by norm_num)
    exact h.trans hq0
  have hres : Z 1 / Z 0 = cexp (-(1 / 2) * g 1) := by
    apply mul_right_cancel₀ (Complex.exp_ne_zero ((1 / 2) * g 1))
    calc
      Z 1 / Z 0 * cexp ((1 / 2) * g 1) = 1 := by
        simpa only [q, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hq1
      _ = cexp (-(1 / 2) * g 1) * cexp ((1 / 2) * g 1) := by
        rw [← Complex.exp_add, show -(1 / 2 : ℂ) * g 1 + (1 / 2 : ℂ) * g 1 = 0 by ring,
          Complex.exp_zero]
  simpa only [Z, g, Complex.ofReal_one, one_smul, Complex.ofReal_zero, zero_smul,
    sub_zero] using hres

end Matrix

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The perturbed precision formula with an arbitrary complex test insertion. -/
theorem integral_cexp_quadratic_mul_multivariateGaussianPi (K : Matrix ι ι ℝ)
    (H : Matrix ι ι ℂ) (f : (ι → ℝ) → ℂ) :
    ∫ x : ι → ℝ, cexp ((1 / 2) * ((ofReal ∘ x) ⬝ᵥ H *ᵥ (ofReal ∘ x))) * f x
      ∂multivariateGaussianPi K 0 =
      (Real.sqrt (K.det / (2 * π) ^ Fintype.card ι) : ℂ) *
        ∫ x : ι → ℝ, cexp (-(1 / 2) *
          ((ofReal ∘ x) ⬝ᵥ (K.map ofReal - H) *ᵥ (ofReal ∘ x))) * f x := by
  rw [integral_multivariateGaussianPi_zero, Complex.real_smul]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun x ↦ by
    dsimp only
    rw [Complex.real_smul, ← mul_assoc, Complex.ofReal_exp, ← Complex.exp_add]
    congr 2
    have hKx : (ofReal ∘ x) ⬝ᵥ K.map ofReal *ᵥ (ofReal ∘ x) =
        ((x ⬝ᵥ K *ᵥ x : ℝ) : ℂ) := by
      simp [dotProduct, mulVec]
    simp only [sub_mulVec, dotProduct_sub, hKx]
    push_cast
    ring

/-- The normalized bilinear covariance of a complex quadratic tilt is its inverse precision.
The real-part condition permits every strictly accretive symmetric precision. -/
theorem integral_cexp_quadratic_mul_dotProduct_div {K : Matrix ι ι ℝ}
    (hK : K.PosDef) {H : Matrix ι ι ℂ} (hH : H.IsSymm)
    (hKH : ((K.map ofReal - H).map re).PosDef) (v u : ι → ℂ) :
    (∫ x : ι → ℝ, cexp ((1 / 2) * ((ofReal ∘ x) ⬝ᵥ H *ᵥ (ofReal ∘ x))) *
      ((v ⬝ᵥ (ofReal ∘ x)) * (u ⬝ᵥ (ofReal ∘ x)))
      ∂multivariateGaussianPi K 0) /
      (∫ x : ι → ℝ, cexp ((1 / 2) * ((ofReal ∘ x) ⬝ᵥ H *ᵥ (ofReal ∘ x)))
        ∂multivariateGaussianPi K 0) = v ⬝ᵥ (K.map ofReal - H)⁻¹ *ᵥ u := by
  rw [integral_cexp_quadratic_mul_multivariateGaussianPi,
    integral_cexp_quadratic_multivariateGaussianPi]
  have hs : (K.map ofReal - H).IsSymm := (hK.isHermitian.isSymm.map _).sub hH
  simp_rw [← mul_assoc]
  rw [integral_cexp_neg_half_mul_dotProduct_mul_dotProduct hs hKH]
  have hc : (Real.sqrt (K.det / (2 * π) ^ Fintype.card ι) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (div_pos hK.det_pos (by positivity))).ne'
  have hz := integral_cexp_neg_half_dotProduct_mulVec_ne_zero hs hKH
  simpa only [mul_assoc] using mul_div_cancel_left₀
    (v ⬝ᵥ (K.map ofReal - H)⁻¹ *ᵥ u) (mul_ne_zero hc hz)

end ProbabilityTheory

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Congruence of an accretive Gaussian integral under any invertible real change of variables. -/
theorem integral_cexp_neg_half_congr (A : Matrix ι ι ℂ) {P : Matrix ι ι ℝ}
    (hP : P.det ≠ 0) :
    (∫ x : ι → ℝ, cexp (-(1 / 2) * ((ofReal ∘ x) ⬝ᵥ
      ((P.map ofReal)ᵀ * A * P.map ofReal) *ᵥ (ofReal ∘ x)))) =
      (|P.det|⁻¹ : ℝ) • ∫ x : ι → ℝ,
        cexp (-(1 / 2) * ((ofReal ∘ x) ⬝ᵥ A *ᵥ (ofReal ∘ x))) := by
  convert integral_comp_mulVec hP (fun x : ι → ℝ ↦
    cexp (-(1 / 2) * ((ofReal ∘ x) ⬝ᵥ A *ᵥ (ofReal ∘ x)))) using 1
  congr 1
  funext x
  have hx : ofReal ∘ (P *ᵥ x) = P.map ofReal *ᵥ (ofReal ∘ x) := by
    ext i
    simp [mulVec, dotProduct]
  rw [hx, map_ofReal_mulVec_dotProduct_mulVec]

/-- The trace logarithm has its sharp dimension-dependent bound throughout the operator ball. -/
theorem norm_tsum_trace_log_le_card_log {A : Matrix ι ι ℂ} (hA : ‖A‖ < 1) :
    ‖∑' k : ℕ, (-1 : ℂ) ^ (k + 1) * (A ^ k).trace / k‖ ≤
      -(Fintype.card ι : ℝ) * Real.log (1 - ‖A‖) := by
  have hs : Summable (fun k : ℕ ↦
      ‖(-1 : ℂ) ^ (k + 1) * (A ^ k).trace / (k : ℂ)‖) :=
    summable_norm_trace_log (X := A) (spectralRadius_lt_one_of_norm_lt_one hA)
  have hr := Real.hasSum_pow_div_log_of_abs_lt_one
    (show |‖A‖| < 1 by simpa using hA)
  have he : (∑' k : ℕ, (-1 : ℂ) ^ (k + 1) * (A ^ k).trace / k) =
      ∑' k : ℕ, (-1 : ℂ) ^ (k + 2) * (A ^ (k + 1)).trace / (k + 1) := by
    simpa using (Summable.sum_add_tsum_nat_add 1 hs.of_norm).symm
  have hs' : Summable (fun k : ℕ ↦
      ‖(-1 : ℂ) ^ (k + 2) * (A ^ (k + 1)).trace / (k + 1 : ℂ)‖) := by
    simpa only [Function.comp_def, Nat.add_assoc, Nat.cast_add, Nat.cast_one] using
      hs.comp_injective (fun a b (h : a + 1 = b + 1) ↦ Nat.add_right_cancel h)
  rw [he]
  calc
    _ ≤ ∑' k : ℕ, (Fintype.card ι : ℝ) * (‖A‖ ^ (k + 1) / (k + 1)) := by
      refine (norm_tsum_le_tsum_norm hs').trans ?_
      apply Summable.tsum_le_tsum
      · intro k
        have hn : ‖(k + 1 : ℂ)‖ = (k + 1 : ℝ) := by
          simpa only [Nat.cast_add, Nat.cast_one] using Complex.norm_natCast (k + 1)
        rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, hn]
        simpa only [mul_div_assoc] using
          div_le_div_of_nonneg_right (norm_trace_pow_le A (k + 1))
            (show (0 : ℝ) ≤ k + 1 by positivity)
      · exact hs'
      · exact hr.summable.mul_left _
    _ = _ := by rw [tsum_mul_left, hr.tsum_eq]; ring

/-- The scalar trace logarithm agrees with the principal logarithm at the Gaussian branch. -/
theorem tsum_trace_log_neg_smul_one {z : ℂ} (hz : ‖z‖ < 1) :
    (∑' k : ℕ, (-1 : ℂ) ^ (k + 1) * (((-z) • (1 : Matrix ι ι ℂ)) ^ k).trace / k) =
      (Fintype.card ι : ℂ) * Complex.log (1 - z) := by
  have he (k : ℕ) :
      (-1 : ℂ) ^ (k + 1) * (((-z) • (1 : Matrix ι ι ℂ)) ^ k).trace / k =
        -(Fintype.card ι : ℂ) * (z ^ k / k) := by
    have hpw (k : ℕ) : ((-z) • (1 : Matrix ι ι ℂ)) ^ k =
        ((-z) ^ k) • (1 : Matrix ι ι ℂ) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ih, smul_mul_smul_comm, one_mul, pow_succ]
    rw [hpw, trace_smul, trace_one]
    simp only [smul_eq_mul]
    rw [neg_pow z k, pow_succ]
    have hp : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
      rw [← mul_pow]; norm_num
    calc
      _ = -(Fintype.card ι : ℂ) * (z ^ k / k) *
          ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) := by ring
      _ = _ := by rw [hp, mul_one]
  simp_rw [he]
  rw [tsum_mul_left, (Complex.hasSum_taylorSeries_neg_log hz).tsum_eq]
  ring

end Matrix

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The original normalization is exactly the reciprocal mass of its Lebesgue density. -/
theorem integral_cexp_quadratic_eq_div {K : Matrix ι ι ℝ} (hK : K.PosDef)
    (H : Matrix ι ι ℂ) :
    (∫ x : ι → ℝ, cexp ((1 / 2) * ((ofReal ∘ x) ⬝ᵥ H *ᵥ (ofReal ∘ x)))
      ∂multivariateGaussianPi K 0) =
      (∫ x : ι → ℝ, cexp (-(1 / 2) *
        ((ofReal ∘ x) ⬝ᵥ (K.map ofReal - H) *ᵥ (ofReal ∘ x)))) /
      (∫ x : ι → ℝ, cexp (-(1 / 2) *
        ((ofReal ∘ x) ⬝ᵥ K.map ofReal *ᵥ (ofReal ∘ x)))) := by
  have := isProbabilityMeasure_multivariateGaussianPi hK (0 : ι → ℝ)
  have he := integral_cexp_quadratic_multivariateGaussianPi K (0 : Matrix ι ι ℂ)
  simp only [zero_mulVec, dotProduct_zero, mul_zero, Complex.exp_zero, integral_const,
    sub_zero] at he
  simp only [probReal_univ, one_smul] at he
  rw [integral_cexp_quadratic_multivariateGaussianPi]
  have hn : (∫ x : ι → ℝ, cexp (-(1 / 2) *
      ((ofReal ∘ x) ⬝ᵥ K.map ofReal *ᵥ (ofReal ∘ x)))) ≠ 0 := by
    intro h
    rw [h, mul_zero] at he
    exact one_ne_zero he
  apply (eq_div_iff hn).mpr
  calc
    _ = ((Real.sqrt (K.det / (2 * π) ^ Fintype.card ι) : ℂ) *
        ∫ x : ι → ℝ, cexp (-(1 / 2) *
          ((ofReal ∘ x) ⬝ᵥ K.map ofReal *ᵥ (ofReal ∘ x)))) *
        ∫ x : ι → ℝ, cexp (-(1 / 2) *
          ((ofReal ∘ x) ⬝ᵥ (K.map ofReal - H) *ᵥ (ofReal ∘ x))) := by ring
    _ = _ := by rw [← he, one_mul]

/-- The quadratic Gaussian normalizer on any real whitened precision, with the branch fixed
at zero insertion. The change of variables is arbitrary; no coordinate choice is stored. -/
theorem integral_cexp_quadratic_eq_exp_trace_log {K : Matrix ι ι ℝ} (hK : K.PosDef)
    {P : Matrix ι ι ℝ} (hP : Pᵀ * K * P = 1) {H : Matrix ι ι ℂ} (hH : H.IsSymm)
    (hn : ‖(P.map ofReal)ᵀ * H * P.map ofReal‖ < 1) :
    (∫ x : ι → ℝ, cexp ((1 / 2) * ((ofReal ∘ x) ⬝ᵥ H *ᵥ (ofReal ∘ x)))
      ∂multivariateGaussianPi K 0) =
      cexp (-(1 / 2) * ∑' k : ℕ, (-1 : ℂ) ^ (k + 1) *
        ((-((P.map ofReal)ᵀ * H * P.map ofReal)) ^ k).trace / k) := by
  have hp := (isUnit_det_of_transpose_mul_mul_eq_one hP).ne_zero
  have hPK : (P.map ofReal)ᵀ * K.map ofReal * P.map ofReal = 1 := by
    have he := congrArg (fun B : Matrix ι ι ℝ ↦ B.map ofReal) hP
    have hf : (Complex.ofRealHom : ℝ → ℂ) = ofReal :=
      funext Complex.ofRealHom_eq_coe
    change (Pᵀ * K * P).map Complex.ofRealHom =
      (1 : Matrix ι ι ℝ).map Complex.ofRealHom at he
    simp only [Matrix.map_mul, transpose_map,
      Matrix.map_one _ (map_zero _) (map_one _)] at he
    simpa only [hf] using he
  have hPKH : (P.map ofReal)ᵀ * (K.map ofReal - H) * P.map ofReal =
      1 - (P.map ofReal)ᵀ * H * P.map ofReal := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hPK]
  have hs : ((P.map ofReal)ᵀ * H * P.map ofReal).IsSymm := by
    rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hH.eq, Matrix.mul_assoc]
  rw [integral_cexp_quadratic_eq_div hK]
  have hnum := integral_cexp_neg_half_congr (K.map ofReal - H) hp
  have hden := integral_cexp_neg_half_congr (K.map ofReal) hp
  rw [hPKH, Complex.real_smul] at hnum
  rw [hPK, Complex.real_smul] at hden
  have hc : ((|P.det|⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast inv_ne_zero (abs_ne_zero.mpr hp)
  rw [← mul_div_mul_left _ _ hc, ← hnum, ← hden]
  exact integral_cexp_neg_half_one_sub_div_eq_exp_trace_log hs hn

end ProbabilityTheory

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open scoped MatrixOrder in
/-- Mathlib's canonical inverse square root whitens every real positive precision. -/
theorem PosDef.transpose_inv_sqrt_mul_mul {K : Matrix ι ι ℝ} (hK : K.PosDef) :
    ((CFC.sqrt K)⁻¹)ᵀ * K * (CFC.sqrt K)⁻¹ = 1 := by
  have hnonneg : 0 ≤ K := hK.posSemidef.nonneg
  have hs : (CFC.sqrt K).IsSymm :=
    (CFC.sqrt_nonneg K).posSemidef.isHermitian.isSymm
  have hu : IsUnit (CFC.sqrt K).det :=
    (isUnit_iff_isUnit_det _).mp ((CFC.isUnit_sqrt_iff K hnonneg).mpr hK.isUnit)
  rw [hs.inv.eq]
  calc
    _ = (CFC.sqrt K)⁻¹ * (CFC.sqrt K * CFC.sqrt K) * (CFC.sqrt K)⁻¹ :=
      congrArg (fun B : Matrix ι ι ℝ ↦ (CFC.sqrt K)⁻¹ * B * (CFC.sqrt K)⁻¹)
        (CFC.sqrt_mul_sqrt_self K hnonneg).symm
    _ = 1 := by rw [← Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.one_mul,
      mul_nonsing_inv _ hu]

/-- The inverse perturbation estimate retains the empty-index case. -/
theorem norm_inv_one_sub_le {A : Matrix ι ι ℂ} (hA : ‖A‖ < 1) :
    ‖(1 - A)⁻¹‖ ≤ (1 - ‖A‖)⁻¹ := by
  rw [nonsing_inv_eq_ringInverse, ← geom_series_eq_inverse A hA]
  have h := tsum_geometric_le_of_norm_lt_one A hA
  linarith [l2_opNorm_one_le (𝕜 := ℂ) (n := ι)]

end Matrix

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open scoped MatrixOrder in
/-- The quadratic tilt at the canonical relative precision, at every finite dimension. -/
theorem integral_cexp_quadratic_eq_exp_trace_log_inv_sqrt {K : Matrix ι ι ℝ}
    (hK : K.PosDef) {H : Matrix ι ι ℂ} (hH : H.IsSymm)
    (hn : ‖(((CFC.sqrt K)⁻¹).map ofReal)ᵀ * H * ((CFC.sqrt K)⁻¹).map ofReal‖ < 1) :
    (∫ x : ι → ℝ, cexp ((1 / 2) * ((ofReal ∘ x) ⬝ᵥ H *ᵥ (ofReal ∘ x)))
      ∂multivariateGaussianPi K 0) =
      cexp (-(1 / 2) * ∑' k : ℕ, (-1 : ℂ) ^ (k + 1) *
        ((-((((CFC.sqrt K)⁻¹).map ofReal)ᵀ * H *
          ((CFC.sqrt K)⁻¹).map ofReal)) ^ k).trace / k) :=
  integral_cexp_quadratic_eq_exp_trace_log hK hK.transpose_inv_sqrt_mul_mul hH hn

/-- A constant source rescales the precision, with the principal branch at `1`. -/
theorem integral_cexp_quadratic_smul_eq_cpow {K : Matrix ι ι ℝ} (hK : K.PosDef)
    {z : ℂ} (hz : ‖z‖ < 1) :
    (∫ x : ι → ℝ, cexp ((z / 2) * ((x ⬝ᵥ K *ᵥ x : ℝ) : ℂ))
      ∂multivariateGaussianPi K 0) =
      (1 - z) ^ (-(Fintype.card ι : ℂ) / 2) := by
  obtain ⟨P, d, hP, _⟩ := hK.exists_transpose_mul_mul_eq_one_and_diagonal
    (isSymm_zero : (0 : Matrix ι ι ℝ).IsSymm)
  have hPK : (P.map ofReal)ᵀ * K.map ofReal * P.map ofReal = 1 := by
    have he := congrArg (fun B : Matrix ι ι ℝ ↦ B.map ofReal) hP
    have hf : (Complex.ofRealHom : ℝ → ℂ) = ofReal :=
      funext Complex.ofRealHom_eq_coe
    change (Pᵀ * K * P).map Complex.ofRealHom =
      (1 : Matrix ι ι ℝ).map Complex.ofRealHom at he
    simp only [Matrix.map_mul, transpose_map,
      Matrix.map_one _ (map_zero _) (map_one _)] at he
    simpa only [hf] using he
  have hn : ‖z • (1 : Matrix ι ι ℂ)‖ < 1 := by
    rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg z) l2_opNorm_one_le).trans_lt hz
  have he := integral_cexp_quadratic_eq_exp_trace_log hK hP
    ((hK.isHermitian.isSymm.map ofReal).smul z)
    (by simpa only [Matrix.mul_smul, Matrix.smul_mul, hPK] using hn)
  simp only [Matrix.mul_smul, Matrix.smul_mul, hPK, ← neg_smul] at he
  rw [tsum_trace_log_neg_smul_one hz] at he
  have hz0 : 1 - z ≠ 0 := by
    intro h
    have heq : z = 1 := by linear_combination -h
    simp [heq] at hz
  rw [Complex.cpow_def_of_ne_zero hz0]
  convert he using 1
  · congr 1
    funext x
    have hx : (ofReal ∘ x) ⬝ᵥ K.map ofReal *ᵥ (ofReal ∘ x) =
        ((x ⬝ᵥ K *ᵥ x : ℝ) : ℂ) := by
      simp [dotProduct, mulVec]
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, hx]
    congr 1
    ring
  · congr 1
    ring

end ProbabilityTheory

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The extensive logarithmic bound for the relative quadratic Gaussian insertion. -/
theorem norm_half_tsum_trace_log_le {A : Matrix ι ι ℂ} {θ : ℝ}
    (hA : ‖A‖ ≤ θ) (hθ : θ < 1) :
    ‖-(1 / 2 : ℂ) * ∑' k : ℕ, (-1 : ℂ) ^ (k + 1) * ((-A) ^ k).trace / k‖ ≤
      -(Fintype.card ι : ℝ) / 2 * Real.log (1 - θ) := by
  have hn : ‖-A‖ < 1 := by rw [norm_neg]; exact hA.trans_lt hθ
  have h := Matrix.norm_tsum_trace_log_le_card_log hn
  rw [norm_neg] at h
  have hl : Real.log (1 - θ) ≤ Real.log (1 - ‖A‖) :=
    Real.log_le_log (by linarith) (by linarith)
  have hc : ‖-(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  rw [norm_mul, hc]
  nlinarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (Fintype.card ι) :
    (0 : ℝ) ≤ Fintype.card ι)]

/-- The Gaussian normalizer has the sharp dimension-dependent bound on every relative ball. -/
theorem norm_integral_cexp_quadratic_le {K : Matrix ι ι ℝ} (hK : K.PosDef)
    {P : Matrix ι ι ℝ} (hP : Pᵀ * K * P = 1) {H : Matrix ι ι ℂ} (hH : H.IsSymm)
    {θ : ℝ} (hθ : θ < 1) (hn : ‖(P.map ofReal)ᵀ * H * P.map ofReal‖ ≤ θ) :
    ‖∫ x : ι → ℝ, cexp ((1 / 2) * ((ofReal ∘ x) ⬝ᵥ H *ᵥ (ofReal ∘ x)))
      ∂multivariateGaussianPi K 0‖ ≤ (1 - θ) ^ (-(Fintype.card ι : ℝ) / 2) := by
  rw [integral_cexp_quadratic_eq_exp_trace_log hK hP hH (hn.trans_lt hθ),
    Complex.norm_exp, Real.rpow_def_of_pos (by linarith)]
  apply Real.exp_le_exp.mpr
  exact (Complex.re_le_norm _).trans
    (by simpa only [mul_comm] using norm_half_tsum_trace_log_le hn hθ)

end ProbabilityTheory

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Relative covariance in any whitening coordinates is the inverse relative precision. -/
theorem inv_congr_sub_eq {K : Matrix ι ι ℝ} {P : Matrix ι ι ℝ}
    (hP : Pᵀ * K * P = 1) (H : Matrix ι ι ℂ) :
    (P.map ofReal)⁻¹ * (K.map ofReal - H)⁻¹ * ((P.map ofReal)⁻¹)ᵀ =
      (1 - (P.map ofReal)ᵀ * H * P.map ofReal)⁻¹ := by
  have hPK : (P.map ofReal)ᵀ * K.map ofReal * P.map ofReal = 1 := by
    have he := congrArg (fun B : Matrix ι ι ℝ ↦ B.map ofReal) hP
    have hf : (Complex.ofRealHom : ℝ → ℂ) = ofReal :=
      funext Complex.ofRealHom_eq_coe
    change (Pᵀ * K * P).map Complex.ofRealHom =
      (1 : Matrix ι ι ℝ).map Complex.ofRealHom at he
    simp only [Matrix.map_mul, transpose_map,
      Matrix.map_one _ (map_zero _) (map_one _)] at he
    simpa only [hf] using he
  have he : (P.map ofReal)ᵀ * (K.map ofReal - H) * P.map ofReal =
      1 - (P.map ofReal)ᵀ * H * P.map ofReal := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hPK]
  have hi := congrArg (fun B : Matrix ι ι ℂ ↦ B⁻¹) he
  simpa only [Matrix.mul_inv_rev, transpose_nonsing_inv, Matrix.mul_assoc] using hi

/-- The covariance bound on a closed relative precision ball, including dimension zero. -/
theorem norm_inv_congr_sub_le {K : Matrix ι ι ℝ} {P : Matrix ι ι ℝ}
    (hP : Pᵀ * K * P = 1) {H : Matrix ι ι ℂ} {θ : ℝ} (hθ : θ < 1)
    (hn : ‖(P.map ofReal)ᵀ * H * P.map ofReal‖ ≤ θ) :
    ‖(P.map ofReal)⁻¹ * (K.map ofReal - H)⁻¹ * ((P.map ofReal)⁻¹)ᵀ‖ ≤
      (1 - θ)⁻¹ := by
  rw [inv_congr_sub_eq hP]
  refine (norm_inv_one_sub_le (hn.trans_lt hθ)).trans ?_
  gcongr

end Matrix

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Whitening transports the whole insertion, including nonsymmetric parameter directions. -/
theorem integral_cexp_quadratic_eq_whitened_div {K : Matrix ι ι ℝ} (hK : K.PosDef)
    {P : Matrix ι ι ℝ} (hP : Pᵀ * K * P = 1) (H : Matrix ι ι ℂ) :
    (∫ x : ι → ℝ, cexp ((1 / 2) * ((ofReal ∘ x) ⬝ᵥ H *ᵥ (ofReal ∘ x)))
      ∂multivariateGaussianPi K 0) =
      (∫ x : ι → ℝ, cexp (-(1 / 2) * ((ofReal ∘ x) ⬝ᵥ
        (1 - (P.map ofReal)ᵀ * H * P.map ofReal) *ᵥ (ofReal ∘ x)))) /
      (∫ x : ι → ℝ, cexp (-(1 / 2) * ((ofReal ∘ x) ⬝ᵥ
        (1 : Matrix ι ι ℂ) *ᵥ (ofReal ∘ x)))) := by
  have hp := (isUnit_det_of_transpose_mul_mul_eq_one hP).ne_zero
  have hPK : (P.map ofReal)ᵀ * K.map ofReal * P.map ofReal = 1 := by
    have he := congrArg (fun B : Matrix ι ι ℝ ↦ B.map ofReal) hP
    have hf : (Complex.ofRealHom : ℝ → ℂ) = ofReal :=
      funext Complex.ofRealHom_eq_coe
    change (Pᵀ * K * P).map Complex.ofRealHom =
      (1 : Matrix ι ι ℝ).map Complex.ofRealHom at he
    simp only [Matrix.map_mul, transpose_map,
      Matrix.map_one _ (map_zero _) (map_one _)] at he
    simpa only [hf] using he
  have hPKH : (P.map ofReal)ᵀ * (K.map ofReal - H) * P.map ofReal =
      1 - (P.map ofReal)ᵀ * H * P.map ofReal := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hPK]
  rw [integral_cexp_quadratic_eq_div hK]
  have hnum := integral_cexp_neg_half_congr (K.map ofReal - H) hp
  have hden := integral_cexp_neg_half_congr (K.map ofReal) hp
  rw [hPKH, Complex.real_smul] at hnum
  rw [hPK, Complex.real_smul] at hden
  have hc : ((|P.det|⁻¹ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast inv_ne_zero (abs_ne_zero.mpr hp)
  rw [← mul_div_mul_left _ _ hc, ← hnum, ← hden]

/-- Joint holomorphy on the actual relative precision ball; it is not restricted to
coordinate lines or to the scalar-source family. -/
theorem analyticOnNhd_integral_cexp_quadratic {K : Matrix ι ι ℝ} (hK : K.PosDef)
    {P : Matrix ι ι ℝ} (hP : Pᵀ * K * P = 1) :
    AnalyticOnNhd ℂ (fun H : Matrix ι ι ℂ ↦ ∫ x : ι → ℝ,
      cexp ((1 / 2) * ((ofReal ∘ x) ⬝ᵥ H *ᵥ (ofReal ∘ x)))
        ∂multivariateGaussianPi K 0)
      {H | ‖(P.map ofReal)ᵀ * H * P.map ofReal‖ < 1} := by
  have he : (fun H : Matrix ι ι ℂ ↦ ∫ x : ι → ℝ,
      cexp ((1 / 2) * ((ofReal ∘ x) ⬝ᵥ H *ᵥ (ofReal ∘ x)))
        ∂multivariateGaussianPi K 0) = fun H : Matrix ι ι ℂ ↦
      (∫ x : ι → ℝ, cexp (-(1 / 2) * ((ofReal ∘ x) ⬝ᵥ
        (1 - (P.map ofReal)ᵀ * H * P.map ofReal) *ᵥ (ofReal ∘ x)))) /
      (∫ x : ι → ℝ, cexp (-(1 / 2) * ((ofReal ∘ x) ⬝ᵥ
        (1 : Matrix ι ι ℂ) *ᵥ (ofReal ∘ x)))) :=
    funext (integral_cexp_quadratic_eq_whitened_div hK hP)
  rw [he]
  intro H hH
  have hl : AnalyticAt ℂ (fun J : Matrix ι ι ℂ ↦
      (P.map ofReal)ᵀ * J * P.map ofReal) H :=
    (analyticAt_const.mul analyticAt_id).mul analyticAt_const
  exact (AnalyticAt.comp
    (f := fun J : Matrix ι ι ℂ ↦ (P.map ofReal)ᵀ * J * P.map ofReal) (x := H)
    (Matrix.analyticOnNhd_integral_cexp_neg_half_one_sub _ (mem_ball_zero_iff.mpr hH))
    hl).div_const

end ProbabilityTheory

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The relative operator ball implies strict accretivity of the actual perturbed precision. -/
theorem posDef_map_re_sub_of_norm_congr_lt_one {K : Matrix ι ι ℝ} {P : Matrix ι ι ℝ}
    (hP : Pᵀ * K * P = 1) {H : Matrix ι ι ℂ} (hH : H.IsSymm)
    (hn : ‖(P.map ofReal)ᵀ * H * P.map ofReal‖ < 1) :
    ((K.map ofReal - H).map re).PosDef := by
  have hp := isUnit_det_of_transpose_mul_mul_eq_one hP
  have hPK : (P.map ofReal)ᵀ * K.map ofReal * P.map ofReal = 1 := by
    have he := congrArg (fun B : Matrix ι ι ℝ ↦ B.map ofReal) hP
    have hf : (Complex.ofRealHom : ℝ → ℂ) = ofReal := funext Complex.ofRealHom_eq_coe
    change (Pᵀ * K * P).map Complex.ofRealHom =
      (1 : Matrix ι ι ℝ).map Complex.ofRealHom at he
    simp only [Matrix.map_mul, transpose_map,
      Matrix.map_one _ (map_zero _) (map_one _)] at he
    simpa only [hf] using he
  have hPKH : (P.map ofReal)ᵀ * (K.map ofReal - H) * P.map ofReal =
      1 - (P.map ofReal)ᵀ * H * P.map ofReal := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hPK]
  have hs : ((P.map ofReal)ᵀ * H * P.map ofReal).IsSymm := by
    rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hH.eq, Matrix.mul_assoc]
  have ha := posDef_map_re_one_sub hs hn
  have hmap := map_re_transpose_map_ofReal_mul_mul (K.map ofReal - H) P
  rw [hPKH] at hmap
  have hb : (Pᵀ * (K.map ofReal - H).map re * P).PosDef := by
    rw [← hmap]
    exact ha
  have hinj : Function.Injective (P⁻¹).mulVec :=
    mulVec_injective_iff_isUnit.mpr
      ((isUnit_iff_isUnit_det _).mpr (isUnit_nonsing_inv_det P hp))
  have hback := hb.conjTranspose_mul_mul_same hinj
  have heq : (P⁻¹)ᵀ * (Pᵀ * (K.map ofReal - H).map re * P) * P⁻¹ =
      (K.map ofReal - H).map re := by
    calc
      _ = (P * P⁻¹)ᵀ * (K.map ofReal - H).map re * (P * P⁻¹) := by
        rw [transpose_mul]
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [mul_nonsing_inv _ hp, transpose_one, Matrix.one_mul, Matrix.mul_one]
  simpa only [conjTranspose_eq_transpose_of_trivial, heq] using hback

end Matrix

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The inverse-precision covariance on the relative operator ball needs no extra
accretivity premise: that premise follows from the ball condition. -/
theorem integral_cexp_quadratic_mul_dotProduct_div_of_norm_lt_one {K : Matrix ι ι ℝ}
    (hK : K.PosDef) {P : Matrix ι ι ℝ} (hP : Pᵀ * K * P = 1)
    {H : Matrix ι ι ℂ} (hH : H.IsSymm)
    (hn : ‖(P.map ofReal)ᵀ * H * P.map ofReal‖ < 1) (v u : ι → ℂ) :
    (∫ x : ι → ℝ, cexp ((1 / 2) * ((ofReal ∘ x) ⬝ᵥ H *ᵥ (ofReal ∘ x))) *
      ((v ⬝ᵥ (ofReal ∘ x)) * (u ⬝ᵥ (ofReal ∘ x)))
      ∂multivariateGaussianPi K 0) /
      (∫ x : ι → ℝ, cexp ((1 / 2) * ((ofReal ∘ x) ⬝ᵥ H *ᵥ (ofReal ∘ x)))
        ∂multivariateGaussianPi K 0) = v ⬝ᵥ (K.map ofReal - H)⁻¹ *ᵥ u :=
  integral_cexp_quadratic_mul_dotProduct_div hK hH
    (posDef_map_re_sub_of_norm_congr_lt_one hP hH hn) v u

/-- The constant Wilson quadratic source has its printed positive insertion sign. -/
theorem integral_cexp_quadratic_source_eq_cpow {K : Matrix ι ι ℝ} (hK : K.PosDef)
    (g : ℝ) (ξ : ℂ) (hξ : ‖ξ‖ * g ^ 2 < 1) :
    (∫ x : ι → ℝ, cexp (((ξ * (g : ℂ) ^ 2) / 2) *
      ((x ⬝ᵥ K *ᵥ x : ℝ) : ℂ)) ∂multivariateGaussianPi K 0) =
      (1 - ξ * (g : ℂ) ^ 2) ^ (-(Fintype.card ι : ℂ) / 2) :=
  integral_cexp_quadratic_smul_eq_cpow hK
    (by simpa only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] using hξ)

end ProbabilityTheory

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The covariance of a constant complex quadratic source is the original covariance
multiplied by the reciprocal scalar precision. -/
theorem integral_cexp_quadratic_smul_mul_dotProduct_div {K : Matrix ι ι ℝ}
    (hK : K.PosDef) {z : ℂ} (hz : ‖z‖ < 1) (v u : ι → ℂ) :
    (∫ x : ι → ℝ, cexp ((1 / 2) *
      ((ofReal ∘ x) ⬝ᵥ (z • K.map ofReal) *ᵥ (ofReal ∘ x))) *
      ((v ⬝ᵥ (ofReal ∘ x)) * (u ⬝ᵥ (ofReal ∘ x)))
      ∂multivariateGaussianPi K 0) /
      (∫ x : ι → ℝ, cexp ((1 / 2) *
        ((ofReal ∘ x) ⬝ᵥ (z • K.map ofReal) *ᵥ (ofReal ∘ x)))
        ∂multivariateGaussianPi K 0) =
      (1 - z)⁻¹ * (v ⬝ᵥ (K.map ofReal)⁻¹ *ᵥ u) := by
  have hre : ((K.map ofReal - z • K.map ofReal).map re) = (1 - z.re) • K := by
    ext i j
    simp only [map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.sub_re,
      Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero]
    ring
  have hpos : ((K.map ofReal - z • K.map ofReal).map re).PosDef := by
    rw [hre]
    exact hK.smul (by linarith [Complex.re_le_norm z])
  have he := integral_cexp_quadratic_mul_dotProduct_div hK
    ((hK.isHermitian.isSymm.map ofReal).smul z) hpos v u
  have hreal : ((K.map ofReal).map re) = K := by ext i j; simp
  have hu : IsUnit (K.map ofReal).det :=
    isUnit_det_of_isSymm_of_posDef_map_re (hK.isHermitian.isSymm.map ofReal)
      (by rw [hreal]; exact hK)
  have hz0 : 1 - z ≠ 0 := by
    intro h
    have heq : z = 1 := (sub_eq_zero.mp h).symm
    simp [heq] at hz
  have hscale : K.map ofReal - z • K.map ofReal = (1 - z) • K.map ofReal := by
    rw [sub_smul, one_smul]
  have hinv : (K.map ofReal - z • K.map ofReal)⁻¹ =
      (1 - z)⁻¹ • (K.map ofReal)⁻¹ := by
    apply Matrix.inv_eq_left_inv
    rw [hscale, smul_mul_smul_comm, nonsing_inv_mul _ hu, inv_mul_cancel₀ hz0, one_smul]
  rw [hinv, smul_mulVec, dotProduct_smul, smul_eq_mul] at he
  exact he

end ProbabilityTheory
