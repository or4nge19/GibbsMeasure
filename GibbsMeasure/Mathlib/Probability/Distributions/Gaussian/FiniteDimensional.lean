/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.MeasureTheory.Measure.Tilted
public import GibbsMeasure.Mathlib.Probability.ConvexPotential.BrascampLieb
public import GibbsMeasure.Mathlib.Probability.Distributions.Gaussian.ExpGrowth
public import GibbsMeasure.Mathlib.Probability.Distributions.Gaussian.LinearConstraint
public import GibbsMeasure.Mathlib.Probability.Distributions.Gaussian.StdGaussianDensity
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.MeasureTheory.Measure.Tilted

/-!
# Gaussian measures on finite-dimensional spaces

Every Gaussian measure on a finite-dimensional space is an affine image of a standard Gaussian
measure (`IsGaussian.exists_eq_map_stdGaussian`), and the standard Gaussian measure is the
exponential tilt of the volume by `-(‖x‖² / 2)` (`tilted_neg_norm_sq_div_two`). This turns
statements about the volume, such as the Brascamp–Lieb and Prékopa–Leindler inequalities, into
statements about Gaussian measures; the first example is the Gaussian Poincaré inequality
(`variance_stdGaussian_le`).

**Gaussian integration by parts** holds for `C¹` functions which have exponential growth together
with their derivative (`integral_inner_mul_stdGaussian`, `integral_apply_mul_multivariateGaussian`).
-/

@[expose] public section

open MeasureTheory Real Matrix Module
open scoped ContDiff RealInnerProductSpace MatrixOrder

namespace ProbabilityTheory

/-! ### The standard Gaussian measure as a tilt of the volume -/

section StdGaussian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The standard Gaussian measure is the exponential tilt of the volume by `-‖x‖² / 2`. -/
theorem tilted_neg_norm_sq_div_two :
    (volume : Measure E).tilted (fun x ↦ -(‖x‖ ^ 2 / 2)) = stdGaussian E := by
  have hZ := integral_exp_neg_norm_sq_div_two_pos (E := E)
  have h := withDensity_exp_neg_norm_sq_div_two (E := E)
  simp only [neg_div] at h hZ
  have hm : Measurable fun x : E ↦ ENNReal.ofReal (Real.exp (-(‖x‖ ^ 2 / 2))) := by fun_prop
  rw [Measure.tilted, show (fun x : E ↦ ENNReal.ofReal
      (Real.exp (-(‖x‖ ^ 2 / 2)) / ∫ x : E, Real.exp (-(‖x‖ ^ 2 / 2)))) =
      ENNReal.ofReal (∫ x : E, Real.exp (-(‖x‖ ^ 2 / 2)))⁻¹ •
        fun x ↦ ENNReal.ofReal (Real.exp (-(‖x‖ ^ 2 / 2))) from funext fun x ↦ by
      rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hZ.le), div_eq_inv_mul],
    withDensity_smul _ hm, h, smul_smul,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hZ.le), inv_mul_cancel₀ hZ.ne', ENNReal.ofReal_one,
    one_smul]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The second derivative of `‖x‖² / 2` is the inner product. -/
theorem fderiv_fderiv_norm_sq_div_two (x ξ η : E) :
    fderiv ℝ (fderiv ℝ fun x : E ↦ ‖x‖ ^ 2 / 2) x ξ η = inner ℝ ξ η := by
  have h₁ : (fderiv ℝ fun x : E ↦ ‖x‖ ^ 2 / 2) = (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) := by
    funext x
    have h := ((hasStrictFDerivAt_norm_sq (F := E) x).hasFDerivAt.mul_const (2⁻¹ : ℝ)).fderiv
    simp only [← div_eq_mul_inv] at h
    rw [h]
    ext ξ
    simp
  rw [h₁, (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).fderiv, innerSL_apply_apply ℝ]

/-- **The Gaussian Poincaré inequality**, as the case `V = ‖x‖² / 2` of the Brascamp–Lieb
inequality. -/
theorem variance_stdGaussian_le {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    (hf' : MemLp (fderiv ℝ f) 2 (stdGaussian E)) :
    Var[f; stdGaussian E] ≤ ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂stdGaussian E := by
  rw [← tilted_neg_norm_sq_div_two] at hf' ⊢
  have h := variance_tilted_le_integral_norm_fderiv_sq volume
    ((contDiff_norm_sq ℝ).div_const 2) hf one_pos (fun x ξ ↦ by
      rw [fderiv_fderiv_norm_sq_div_two, real_inner_self_eq_norm_sq, one_mul]) hf'
  rwa [inv_one, one_mul] at h

/-- **Stein's identity** for the standard Gaussian measure. -/
theorem integral_inner_mul_stdGaussian {ψ : E → ℝ} (hψ : ContDiff ℝ 1 ψ) (hg : HasExpGrowth ψ)
    (hg' : HasExpGrowth (fderiv ℝ ψ)) (v : E) :
    ∫ x, ⟪v, x⟫ * ψ x ∂stdGaussian E = ∫ x, fderiv ℝ ψ x v ∂stdGaussian E := by
  have hv : HasExpGrowth fun x : E ↦ ⟪v, x⟫ :=
    (HasLinearGrowth.of_clm (innerSL ℝ v)).toHasExpGrowth
  have h₁ : Integrable ψ (stdGaussian E) := hg.integrable _ hψ.continuous.aestronglyMeasurable
  have h₂ : Integrable (fun x ↦ ⟪v, x⟫ * ψ x) (stdGaussian E) :=
    (hv.mul hg).integrable _ (by have := hψ.continuous; fun_prop)
  have hd : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv one_ne_zero
  have h₃ : Integrable (fun x ↦ fderiv ℝ ψ x v) (stdGaussian E) := by
    refine (hg'.of_norm_mul_le (HasExpGrowth.const v) fun x ↦ ?_).integrable _
      (by fun_prop)
    exact (fderiv ℝ ψ x).le_opNorm v
  have hρ : Integrable fun x : E ↦ Real.exp (-(‖x‖ ^ 2 / 2)) := by
    simpa only [neg_div] using integrable_exp_neg_norm_sq_div_two (E := E)
  rw [← tilted_neg_norm_sq_div_two, integrable_tilted_iff hρ] at h₁ h₂ h₃
  have hρ' (x : E) : fderiv ℝ (fun x : E ↦ Real.exp (-(‖x‖ ^ 2 / 2))) x v =
      -(⟪v, x⟫ * Real.exp (-(‖x‖ ^ 2 / 2))) := by
    have h := (((hasStrictFDerivAt_norm_sq x).hasFDerivAt.mul_const (2⁻¹ : ℝ)).fun_neg).exp.fderiv
    simp only [← div_eq_mul_inv] at h
    rw [h]
    simp [real_inner_comm]
    ring
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure E))
    (f := ψ) (g := fun x : E ↦ Real.exp (-(‖x‖ ^ 2 / 2))) (v := v)
    (by simpa only [smul_eq_mul, mul_comm] using h₃)
    (by
      simp only [hρ']
      refine h₂.neg.congr (ae_of_all _ fun x ↦ ?_)
      simp only [Pi.neg_apply, smul_eq_mul]
      ring)
    (by simpa only [smul_eq_mul, mul_comm] using h₁)
    (fun x _ ↦ (hψ.differentiable one_ne_zero) x) (fun x _ ↦ by
      have h : Differentiable ℝ fun x : E ↦ ‖x‖ ^ 2 / 2 :=
        ((contDiff_norm_sq ℝ (n := 1)).div_const 2).differentiable one_ne_zero
      exact (h x).fun_neg.exp)
  rw [← tilted_neg_norm_sq_div_two, integral_tilted, integral_tilted]
  simp only [smul_eq_mul, div_mul_eq_mul_div, integral_div]
  congr 1
  simp only [hρ'] at h
  calc ∫ x, Real.exp (-(‖x‖ ^ 2 / 2)) * (⟪v, x⟫ * ψ x)
      = -∫ x, ψ x * -(⟪v, x⟫ * Real.exp (-(‖x‖ ^ 2 / 2))) := by
        rw [← integral_neg]
        exact integral_congr_ae (ae_of_all _ fun x ↦ by simp only; ring)
    _ = ∫ x, Real.exp (-(‖x‖ ^ 2 / 2)) * fderiv ℝ ψ x v := by
        rw [h, neg_neg]
        exact integral_congr_ae (ae_of_all _ fun x ↦ by simp only; ring)

/-- **Change of variables by a translation** for the standard Gaussian measure. -/
theorem integral_eq_integral_comp_add_stdGaussian {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : E → F) (w : E) :
    ∫ x, f x ∂stdGaussian E =
      ∫ x, Real.exp (-⟪w, x⟫ - ‖w‖ ^ 2 / 2) • f (x + w) ∂stdGaussian E := by
  rw [← tilted_neg_norm_sq_div_two, integral_tilted, integral_tilted,
    ← integral_add_right_eq_self _ w]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [smul_smul]
  congr 1
  rw [div_mul_eq_mul_div, ← Real.exp_add, norm_add_sq_real, real_inner_comm]
  congr 2
  ring

/-- The law of `s x + t y`, for independent standard Gaussian vectors `x` and `y`. -/
theorem map_smul_add_smul_stdGaussian (s t : ℝ) :
    ((stdGaussian E).prod (stdGaussian E)).map (fun p ↦ s • p.1 + t • p.2) =
      (stdGaussian E).map fun x ↦ √(s ^ 2 + t ^ 2) • x := by
  refine Measure.ext_of_charFun (funext fun u ↦ ?_)
  have h₁ : charFun (((stdGaussian E).prod (stdGaussian E)).map fun p ↦ s • p.1 + t • p.2) u =
      charFun (stdGaussian E) (s • u) * charFun (stdGaussian E) (t • u) := by
    simp only [charFun_apply]
    rw [integral_map (by fun_prop) (by fun_prop), ← integral_prod_mul]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    simp only [← Complex.exp_add]
    congr 1
    simp only [inner_add_left, inner_smul_left, inner_smul_right, Complex.ofReal_add,
      Complex.ofReal_mul, RCLike.conj_to_real]
    ring
  have h₂ : charFun ((stdGaussian E).map fun x ↦ √(s ^ 2 + t ^ 2) • x) u =
      charFun (stdGaussian E) (√(s ^ 2 + t ^ 2) • u) := charFun_map_smul _ _
  rw [h₁, h₂, charFun_stdGaussian, charFun_stdGaussian, charFun_stdGaussian, ← Complex.exp_add]
  congr 1
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, Complex.ofReal_mul]
  norm_cast
  rw [sq_abs, sq_abs, sq_abs, Real.sq_sqrt (by positivity)]
  ring

end StdGaussian

/-! ### Gaussian measures as affine images of standard ones -/

section Finite

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]

/-- Every Gaussian measure on a finite-dimensional space is an affine image of a standard
Gaussian measure. -/
theorem IsGaussian.exists_eq_map_stdGaussian (μ : Measure X) [IsGaussian μ] :
    ∃ (A : EuclideanSpace ℝ (Fin (finrank ℝ X)) →L[ℝ] X) (m : X),
      μ = (stdGaussian (EuclideanSpace ℝ (Fin (finrank ℝ X)))).map fun z ↦ m + A z := by
  let e : X ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ X)) := toEuclidean
  have h := IsGaussian.eq_multivariateGaussian (μ.map e)
  set S := Matrix.of fun i j ↦ cov[fun x : EuclideanSpace ℝ _ ↦ x i, fun x ↦ x j; μ.map e]
  set m := ∫ x, x ∂μ.map e
  refine ⟨(e.symm : _ →L[ℝ] X) ∘L toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S), e.symm m, ?_⟩
  have h2 : μ = (μ.map e).map e.symm := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    simp
  rw [h2, h, multivariateGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext z
  simp

end Finite

/-! ### Integration by parts for a centered Gaussian vector -/

section Multivariate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A centered Gaussian measure is invariant under the permutations that preserve its covariance
matrix. -/
theorem multivariateGaussian_map_piLpCongrLeft {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (e : Equiv.Perm ι) (he : ∀ i j, S (e i) (e j) = S i j) :
    (multivariateGaussian 0 S).map (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e) =
      multivariateGaussian 0 S := by
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  have h : charFun ((multivariateGaussian 0 S).map (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e)) t =
      charFun (multivariateGaussian 0 S) ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e).symm t) := by
    rw [charFun_apply, charFun_apply, integral_map (by fun_prop) (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only
    rw [← LinearIsometryEquiv.inner_map_map (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e) x,
      LinearIsometryEquiv.apply_symm_apply]
  have hq : ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e).symm t).ofLp ⬝ᵥ
      S *ᵥ ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e).symm t).ofLp = t.ofLp ⬝ᵥ S *ᵥ t.ofLp := by
    have ht (i : ι) :
        ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e).symm t).ofLp i = t.ofLp (e i) := by
      simp [LinearIsometryEquiv.piLpCongrLeft_symm, LinearIsometryEquiv.piLpCongrLeft_apply,
        Equiv.piCongrLeft']
    simp only [dotProduct, mulVec, ht]
    conv_rhs => rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Equiv.sum_comp e fun j ↦ S (e i) j * t.ofLp j]
    simp only [he]
  rw [h, charFun_multivariateGaussian hS, charFun_multivariateGaussian hS, hq]
  simp

/-- **Gaussian integration by parts** for a centered Gaussian vector with covariance matrix `S`:
`𝔼 xᵢ ψ(x) = ∑ⱼ S i j 𝔼 ∂ⱼψ(x)`. -/
theorem integral_apply_mul_multivariateGaussian {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {ψ : EuclideanSpace ℝ ι → ℝ} (hψ : ContDiff ℝ 1 ψ) (hg : HasExpGrowth ψ)
    (hg' : HasExpGrowth (fderiv ℝ ψ)) (i : ι) :
    ∫ x, x i * ψ x ∂multivariateGaussian 0 S =
      ∫ x, fderiv ℝ ψ x (WithLp.toLp 2 (S i)) ∂multivariateGaussian 0 S := by
  let B : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
  have hB : (stdGaussian (EuclideanSpace ℝ ι)).map B = multivariateGaussian 0 S := by
    simp only [multivariateGaussian, zero_add]
    rfl
  have hBB : B (B (EuclideanSpace.single i 1)) = WithLp.toLp 2 (S i) := by
    have h1 : B ∘L B = toEuclideanCLM (𝕜 := ℝ) S := by
      have h := map_mul (toEuclideanCLM (n := ι) (𝕜 := ℝ)) (CFC.sqrt S) (CFC.sqrt S)
      rw [CFC.sqrt_mul_sqrt_self S (Matrix.nonneg_iff_posSemidef.2 hS)] at h
      exact h.symm
    calc B (B (EuclideanSpace.single i 1)) = (B ∘L B) (EuclideanSpace.single i 1) := rfl
      _ = WithLp.toLp 2 (S i) := by
        rw [h1]
        ext j
        simpa using hS.1.apply i j
  have hsa (x y : EuclideanSpace ℝ ι) : ⟪B x, y⟫ = ⟪x, B y⟫ := by
    have h1 : IsSelfAdjoint B :=
      (CFC.sqrt_nonneg S).isSelfAdjoint.map (toEuclideanCLM (n := ι) (𝕜 := ℝ))
    exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 h1) x y
  have hψB : ContDiff ℝ 1 fun z ↦ ψ (B z) := hψ.comp B.contDiff
  have hlin : HasLinearGrowth B := .of_clm B
  have hd (z : EuclideanSpace ℝ ι) : fderiv ℝ (fun z ↦ ψ (B z)) z = fderiv ℝ ψ (B z) ∘L B := by
    rw [fderiv_fun_comp z ((hψ.differentiable one_ne_zero) _) B.differentiableAt, B.fderiv]
  have h := integral_inner_mul_stdGaussian hψB (hg.comp hlin)
    (by
      simp only [funext hd]
      exact (hg'.comp hlin).of_norm_mul_le (HasExpGrowth.const B) fun z ↦
        (fderiv ℝ ψ (B z)).opNorm_comp_le B)
    (B (EuclideanSpace.single i 1))
  have hc := hψ.continuous
  have hc' : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv one_ne_zero
  rw [← hB, integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
  simp only [hd, ContinuousLinearMap.comp_apply, hBB] at h
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  simp only
  rw [hsa, EuclideanSpace.inner_single_left]
  simp

end Multivariate

end ProbabilityTheory
