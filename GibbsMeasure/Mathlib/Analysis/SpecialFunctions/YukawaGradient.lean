/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.Yukawa
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The gradient of the Yukawa potential and its Fourier transform

The Yukawa potential `Y(x) = e^{-M‖x‖} / (4π‖x‖)` (`yukawa`) is the profile
`h(t) = e^{-M√t} / (4π√t)` (`yukawaProfile`) at `t = ‖x‖²`, also at `x = 0` where both vanish
(`yukawaProfile_norm_sq`). Its gradient off the origin is

  `∇Y(x) = 2 h'(‖x‖²) x = -(M‖x‖ + 1) e^{-M‖x‖} / (4π‖x‖³) · x` (`yukawaGrad`),

with `‖∇Y(x)‖ = (M + ‖x‖⁻¹) Y(x)` (`norm_yukawaGrad`); it is the derivative of `Y` at every
`x ≠ 0` (`hasFDerivAt_yukawa`). In dimension three and for `M > 0`, `∇Y` is integrable
(`integrable_yukawaGrad`) and **its Fourier transform has no point mass at the origin**:

  `𝓕 ⟪∇Y, v⟫ ξ = 2πi ⟪ξ, v⟫ 𝓕 Y ξ` (`fourier_inner_yukawaGrad`).

The proof regularizes: `Y_ε(x) = h(‖x‖² + ε²)` is smooth, `|Y_ε| ≤ Y` and `‖∇Y_ε‖ ≤ ‖∇Y‖`
because `|h|` and `|h'|` decrease, Mathlib's `Real.fourier_fderiv` gives the identity for `Y_ε`,
and dominated convergence lets `ε → 0`.
-/

@[expose] public section

open Real MeasureTheory Set Filter Topology Module
open scoped FourierTransform RealInnerProductSpace

noncomputable section

/-! ### The radial profile -/

/-- The radial profile of the Yukawa potential: `h(t) = e^{-M√t} / (4π√t)`. -/
def yukawaProfile (M t : ℝ) : ℝ :=
  rexp (-(M * √t)) / (4 * π * √t)

/-- Its derivative `h'(t) = -(M√t + 1) e^{-M√t} / (8π t√t)`, `t > 0`. -/
def yukawaProfileDeriv (M t : ℝ) : ℝ :=
  -((M * √t + 1) * rexp (-(M * √t)) / (8 * π * (t * √t)))

theorem yukawaProfile_norm_sq {V : Type*} [SeminormedAddCommGroup V] (M : ℝ) (x : V) :
    yukawaProfile M (‖x‖ ^ 2) = yukawa M x := by
  simp [yukawaProfile, yukawa, sqrt_sq (norm_nonneg x)]

theorem hasDerivAt_yukawaProfile (M : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (yukawaProfile M) (yukawaProfileDeriv M t) t := by
  have hs : 0 < √t := sqrt_pos.2 ht
  have h1 : HasDerivAt (fun t ↦ √t) (1 / (2 * √t)) t := hasDerivAt_sqrt ht.ne'
  have h3 : HasDerivAt (fun s ↦ rexp (-(M * √s))) (rexp (-(M * √t)) * -(M * (1 / (2 * √t))))
      t := ((h1.const_mul M).fun_neg).exp
  have h4 : HasDerivAt (fun s ↦ 4 * π * √s) (4 * π * (1 / (2 * √t))) t := h1.const_mul _
  refine (h3.fun_div h4 (by positivity)).congr_deriv ?_
  rw [yukawaProfileDeriv]
  have hπ := pi_pos
  have htt : t * √t = √t ^ 2 * √t := by rw [sq_sqrt ht.le]
  rw [htt]
  field_simp
  ring

theorem yukawaProfile_nonneg {M t : ℝ} : 0 ≤ yukawaProfile M t := by
  unfold yukawaProfile
  have := pi_pos
  positivity

theorem yukawaProfileDeriv_nonpos {M t : ℝ} (hM : 0 ≤ M) : yukawaProfileDeriv M t ≤ 0 := by
  unfold yukawaProfileDeriv
  have := pi_pos
  have : 0 ≤ (M * √t + 1) * rexp (-(M * √t)) / (8 * π * (t * √t)) := by
    rcases le_or_gt t 0 with ht | ht
    · rw [sqrt_eq_zero'.2 ht]; simp
    · positivity
  linarith

/-- `|h|` decreases on `(0, ∞)`. -/
theorem yukawaProfile_anti {M s t : ℝ} (hM : 0 ≤ M) (hs : 0 < s) (hst : s ≤ t) :
    yukawaProfile M t ≤ yukawaProfile M s := by
  unfold yukawaProfile
  have := pi_pos
  have h1 : √s ≤ √t := sqrt_le_sqrt hst
  have h2 : 0 < √s := sqrt_pos.2 hs
  have h3 : rexp (-(M * √t)) ≤ rexp (-(M * √s)) := exp_le_exp.2 (by nlinarith)
  calc rexp (-(M * √t)) / (4 * π * √t) ≤ rexp (-(M * √s)) / (4 * π * √t) :=
        div_le_div_of_nonneg_right h3 (by positivity)
    _ ≤ rexp (-(M * √s)) / (4 * π * √s) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)

/-- `|h'|` decreases on `(0, ∞)`. -/
theorem neg_yukawaProfileDeriv_anti {M s t : ℝ} (hM : 0 ≤ M) (hs : 0 < s) (hst : s ≤ t) :
    -yukawaProfileDeriv M t ≤ -yukawaProfileDeriv M s := by
  simp only [yukawaProfileDeriv, neg_neg]
  have := pi_pos
  have ht : 0 < t := hs.trans_le hst
  have h1 : √s ≤ √t := sqrt_le_sqrt hst
  have h2 : 0 < √s := sqrt_pos.2 hs
  have h3 : rexp (-(M * √t)) ≤ rexp (-(M * √s)) := exp_le_exp.2 (by nlinarith)
  -- `(M√t + 1)/(t√t) = M/t + 1/(t√t)` decreases
  have h4 : (M * √t + 1) / (t * √t) ≤ (M * √s + 1) / (s * √s) := by
    have e1 : (M * √t + 1) / (t * √t) = M / t + 1 / (t * √t) := by field_simp
    have e2 : (M * √s + 1) / (s * √s) = M / s + 1 / (s * √s) := by field_simp
    rw [e1, e2]
    have : M / t ≤ M / s := div_le_div_of_nonneg_left hM hs hst
    have : 1 / (t * √t) ≤ 1 / (s * √s) :=
      one_div_le_one_div_of_le (by positivity) (mul_le_mul hst h1 h2.le ht.le)
    linarith
  have e3 : ∀ u : ℝ, 0 < u → (M * √u + 1) * rexp (-(M * √u)) / (8 * π * (u * √u)) =
      (8 * π)⁻¹ * ((M * √u + 1) / (u * √u) * rexp (-(M * √u))) := fun u hu ↦ by
    have : 0 < √u := sqrt_pos.2 hu
    field_simp
  rw [e3 t ht, e3 s hs]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h5 : 0 ≤ (M * √t + 1) / (t * √t) := by positivity
  exact mul_le_mul h4 h3 (by positivity) (by positivity)

/-! ### The gradient -/

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {M : ℝ}

/-- **The gradient of the Yukawa potential** `∇Y(x) = 2 h'(‖x‖²) x`, equal to
`-(M‖x‖ + 1) e^{-M‖x‖} / (4π‖x‖³) · x`; it vanishes at the origin. -/
def yukawaGrad (M : ℝ) (x : V) : V :=
  (2 * yukawaProfileDeriv M (‖x‖ ^ 2)) • x

/-- The derivative of the regularized potential `x ↦ h(‖x‖² + s)` where `‖x‖² + s > 0`. -/
theorem hasFDerivAt_yukawaProfile_norm_sq_add (M : ℝ) {s : ℝ} {x : V} (hx : 0 < ‖x‖ ^ 2 + s) :
    HasFDerivAt (fun y ↦ yukawaProfile M (‖y‖ ^ 2 + s))
      (innerSL ℝ ((2 * yukawaProfileDeriv M (‖x‖ ^ 2 + s)) • x)) x := by
  have h1 := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.add_const s)
  refine ((hasDerivAt_yukawaProfile M hx).comp_hasFDerivAt x h1).congr_fderiv ?_
  ext v
  simp
  ring

/-- **`∇Y` is the derivative of `Y` off the origin.** -/
theorem hasFDerivAt_yukawa {x : V} (hx : x ≠ 0) :
    HasFDerivAt (yukawa M) (innerSL ℝ (yukawaGrad M x)) x := by
  have hpos : 0 < ‖x‖ ^ 2 + 0 := by rw [add_zero]; exact pow_pos (norm_pos_iff.2 hx) 2
  have h := hasFDerivAt_yukawaProfile_norm_sq_add M hpos
  simp only [add_zero] at h
  have e : (yukawa M : V → ℝ) = fun y ↦ yukawaProfile M (‖y‖ ^ 2) :=
    funext fun y ↦ (yukawaProfile_norm_sq M y).symm
  rw [e]
  exact h

theorem norm_yukawaGrad (hM : 0 ≤ M) (x : V) :
    ‖yukawaGrad M x‖ = -(2 * yukawaProfileDeriv M (‖x‖ ^ 2)) * ‖x‖ := by
  have h := yukawaProfileDeriv_nonpos (t := ‖x‖ ^ 2) hM
  rw [yukawaGrad, norm_smul, Real.norm_of_nonpos (by linarith)]

/-- `‖∇Y(x)‖ = (M‖x‖ + 1) e^{-M‖x‖} / (4π‖x‖²)`. -/
theorem norm_yukawaGrad_eq (hM : 0 ≤ M) (x : V) :
    ‖yukawaGrad M x‖ = (M * ‖x‖ + 1) * rexp (-(M * ‖x‖)) / (4 * π * ‖x‖ ^ 2) := by
  rw [norm_yukawaGrad hM, yukawaProfileDeriv, sqrt_sq (norm_nonneg x)]
  have := pi_pos
  rcases eq_or_ne ‖x‖ 0 with h0 | h0
  · simp [h0]
  · field_simp
    ring

/-- `‖∇Y(x)‖ = (M + ‖x‖⁻¹) Y(x)`. -/
theorem norm_yukawaGrad_eq_mul (hM : 0 ≤ M) (x : V) :
    ‖yukawaGrad M x‖ = (M + ‖x‖⁻¹) * yukawa M x := by
  rw [norm_yukawaGrad_eq hM, yukawa]
  have := pi_pos
  rcases eq_or_ne ‖x‖ 0 with h0 | h0
  · simp [h0]
  · field_simp

theorem continuousOn_yukawaGrad : ContinuousOn (yukawaGrad M : V → V) {0}ᶜ := by
  intro x hx
  have hx' : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.2 hx) 2
  have hd : ContinuousAt (yukawaProfileDeriv M) (‖x‖ ^ 2) := by
    have hs : 0 < √(‖x‖ ^ 2) := sqrt_pos.2 hx'
    unfold yukawaProfileDeriv
    refine ContinuousAt.neg (ContinuousAt.div (by fun_prop) (by fun_prop) ?_)
    have := pi_pos
    positivity
  have hd' : ContinuousAt (fun y : V ↦ yukawaProfileDeriv M (‖y‖ ^ 2)) x :=
    ContinuousAt.comp (g := yukawaProfileDeriv M) (f := fun y : V ↦ ‖y‖ ^ 2) (x := x) hd
      (by fun_prop)
  exact ((continuousAt_const.mul hd').smul continuousAt_id).continuousWithinAt

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem measurable_yukawaProfile (M : ℝ) : Measurable (yukawaProfile M) := by
  unfold yukawaProfile
  fun_prop

theorem measurable_yukawaProfileDeriv (M : ℝ) : Measurable (yukawaProfileDeriv M) := by
  unfold yukawaProfileDeriv
  fun_prop

theorem measurable_yukawaGrad (M : ℝ) : Measurable (yukawaGrad M : V → V) := by
  unfold yukawaGrad
  exact ((measurable_const.mul ((measurable_yukawaProfileDeriv M).comp
    (continuous_norm.pow 2).measurable))).smul measurable_id

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
theorem measurable_yukawa (M : ℝ) : Measurable (yukawa M : V → ℝ) := by
  have : (yukawa M : V → ℝ) = fun x ↦ yukawaProfile M (‖x‖ ^ 2) :=
    funext fun x ↦ (yukawaProfile_norm_sq M x).symm
  rw [this]
  exact (measurable_yukawaProfile M).comp (continuous_norm.pow 2).measurable

/-- **The gradient of the Yukawa potential is integrable** in dimension three, `M > 0`. -/
theorem integrable_yukawaGrad (hV : finrank ℝ V = 3) (hM : 0 < M) :
    Integrable (yukawaGrad M : V → V) (volume : Measure V) := by
  have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hV
  refine (integrable_norm_iff (measurable_yukawaGrad M).aestronglyMeasurable).1 ?_
  have hfun : (fun x : V ↦ ‖yukawaGrad M x‖) =
      fun x ↦ (fun r : ℝ ↦ (M * r + 1) * rexp (-(M * r)) / (4 * π * r ^ 2)) ‖x‖ :=
    funext fun x ↦ norm_yukawaGrad_eq hM.le x
  rw [hfun]
  refine (integrable_fun_norm_addHaar volume
    (f := fun r : ℝ ↦ (M * r + 1) * rexp (-(M * r)) / (4 * π * r ^ 2))).2 ?_
  have h1 : IntegrableOn (fun r : ℝ ↦ r ^ (1 : ℝ) * rexp (-M * r ^ (1 : ℝ))) (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num) one_pos hM
  have h0 : IntegrableOn (fun r : ℝ ↦ rexp (-M * r)) (Ioi 0) := by
    have := exp_neg_integrableOn_Ioi 0 hM
    simpa [neg_mul] using this
  have h : IntegrableOn (fun r : ℝ ↦ (4 * π)⁻¹ * (M * (r ^ (1 : ℝ) * rexp (-M * r ^ (1 : ℝ))) +
      rexp (-M * r))) (Ioi 0) := ((h1.const_mul M).add h0).const_mul _
  refine IntegrableOn.congr_fun h (fun r (hr : 0 < r) ↦ ?_) measurableSet_Ioi
  simp only [hV, rpow_one, smul_eq_mul, neg_mul]
  have := pi_pos
  field_simp

/-! ### The Fourier transform of the gradient -/

/-- The regularized potential `Y_ε = h(‖x‖² + ε²)` as a complex function. -/
def yukawaReg (M ε : ℝ) (x : V) : ℂ :=
  (yukawaProfile M (‖x‖ ^ 2 + ε ^ 2) : ℂ)

/-- The gradient of the regularized potential, `2 h'(‖x‖² + ε²) x`. -/
def yukawaRegGrad (M ε : ℝ) (x : V) : V :=
  (2 * yukawaProfileDeriv M (‖x‖ ^ 2 + ε ^ 2)) • x

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem norm_yukawaReg_le (hM : 0 ≤ M) {ε : ℝ} {x : V} (hx : x ≠ 0) :
    ‖yukawaReg M ε x‖ ≤ yukawa M x := by
  rw [yukawaReg, Complex.norm_real, Real.norm_of_nonneg yukawaProfile_nonneg,
    ← yukawaProfile_norm_sq]
  exact yukawaProfile_anti hM (pow_pos (norm_pos_iff.2 hx) 2) (by nlinarith [sq_nonneg ε])

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem norm_yukawaRegGrad_le (hM : 0 ≤ M) (ε : ℝ) (x : V) :
    ‖yukawaRegGrad M ε x‖ ≤ ‖yukawaGrad M x‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [yukawaRegGrad]
  have h0 := yukawaProfileDeriv_nonpos (t := ‖x‖ ^ 2 + ε ^ 2) hM
  rw [norm_yukawaGrad hM, yukawaRegGrad, norm_smul, Real.norm_of_nonpos (by linarith)]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg x)
  have := neg_yukawaProfileDeriv_anti hM (pow_pos (norm_pos_iff.2 hx) 2)
    (by nlinarith [sq_nonneg ε] : ‖x‖ ^ 2 ≤ ‖x‖ ^ 2 + ε ^ 2)
  linarith

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem continuous_yukawaProfileDeriv_reg (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Continuous fun x : V ↦ yukawaProfileDeriv M (‖x‖ ^ 2 + ε ^ 2) := by
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  have hpos : 0 < ‖x‖ ^ 2 + ε ^ 2 := by positivity
  have hs : 0 < √(‖x‖ ^ 2 + ε ^ 2) := sqrt_pos.2 hpos
  unfold yukawaProfileDeriv
  refine ContinuousAt.neg (ContinuousAt.div (by fun_prop) (by fun_prop) ?_)
  have := pi_pos
  positivity

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem continuous_yukawaRegGrad (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Continuous (yukawaRegGrad M ε : V → V) :=
  (continuous_const.mul (continuous_yukawaProfileDeriv_reg M hε)).smul continuous_id

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem hasFDerivAt_yukawaReg (M : ℝ) {ε : ℝ} (hε : 0 < ε) (x : V) :
    HasFDerivAt (yukawaReg M ε)
      ((Complex.ofRealCLM).comp (innerSL ℝ (yukawaRegGrad M ε x))) x := by
  have hpos : 0 < ‖x‖ ^ 2 + ε ^ 2 := by positivity
  exact Complex.ofRealCLM.hasFDerivAt.comp x (hasFDerivAt_yukawaProfile_norm_sq_add M hpos)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem fderiv_yukawaReg_apply (M : ℝ) {ε : ℝ} (hε : 0 < ε) (x v : V) :
    fderiv ℝ (yukawaReg M ε) x v = (⟪yukawaRegGrad M ε x, v⟫ : ℂ) := by
  rw [(hasFDerivAt_yukawaReg M hε x).fderiv]
  simp

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem norm_fderiv_yukawaReg_le (hM : 0 ≤ M) {ε : ℝ} (hε : 0 < ε) (x : V) :
    ‖fderiv ℝ (yukawaReg M ε) x‖ ≤ ‖yukawaGrad M x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  rw [fderiv_yukawaReg_apply M hε, Complex.norm_real, Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (norm_yukawaRegGrad_le hM ε x) (norm_nonneg v))

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem continuous_yukawaReg (M : ℝ) {ε : ℝ} (hε : 0 < ε) : Continuous (yukawaReg M ε : V → ℂ) :=
  continuous_iff_continuousAt.2 fun x ↦ (hasFDerivAt_yukawaReg M hε x).continuousAt

theorem integrable_yukawaReg (hV : finrank ℝ V = 3) (hM : 0 < M) {ε : ℝ} (hε : 0 < ε) :
    Integrable (yukawaReg M ε : V → ℂ) := by
  have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hV
  refine (integrable_yukawa hV hM).mono' (continuous_yukawaReg M hε).aestronglyMeasurable ?_
  filter_upwards [(volume : Measure V).ae_ne 0] with x hx
  exact norm_yukawaReg_le hM.le hx

theorem integrable_inner_yukawaRegGrad (hV : finrank ℝ V = 3) (hM : 0 < M) {ε : ℝ}
    (hε : 0 < ε) (v : V) : Integrable fun x : V ↦ (⟪yukawaRegGrad M ε x, v⟫ : ℂ) := by
  refine ((integrable_yukawaGrad hV hM).norm.mul_const ‖v‖).mono' ?_ (ae_of_all _ fun x ↦ ?_)
  · exact (Complex.continuous_ofReal.comp ((continuous_yukawaRegGrad M hε).inner
      continuous_const)).aestronglyMeasurable
  · rw [Complex.norm_real, Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_yukawaRegGrad_le hM.le ε x) (norm_nonneg v))

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem tendsto_yukawaReg (M : ℝ) {x : V} (hx : x ≠ 0) :
    Tendsto (fun ε ↦ yukawaReg M ε x) (𝓝[>] 0) (𝓝 (yukawa M x : ℂ)) := by
  have hpos : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.2 hx) 2
  have hc : ContinuousAt (yukawaProfile M) (‖x‖ ^ 2) :=
    (hasDerivAt_yukawaProfile M hpos).continuousAt
  have h1 : Tendsto (fun ε : ℝ ↦ ‖x‖ ^ 2 + ε ^ 2) (𝓝[>] 0) (𝓝 (‖x‖ ^ 2)) := by
    have : Tendsto (fun ε : ℝ ↦ ‖x‖ ^ 2 + ε ^ 2) (𝓝 0) (𝓝 (‖x‖ ^ 2 + 0 ^ 2)) :=
      ((continuous_const.add (continuous_pow 2)).tendsto 0)
    simpa using this.mono_left nhdsWithin_le_nhds
  rw [← yukawaProfile_norm_sq]
  exact (Complex.continuous_ofReal.tendsto _).comp (hc.tendsto.comp h1)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem tendsto_yukawaRegGrad (M : ℝ) {x : V} (hx : x ≠ 0) :
    Tendsto (fun ε ↦ yukawaRegGrad M ε x) (𝓝[>] 0) (𝓝 (yukawaGrad M x)) := by
  have hpos : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.2 hx) 2
  have hc : ContinuousAt (yukawaProfileDeriv M) (‖x‖ ^ 2) := by
    have hs : 0 < √(‖x‖ ^ 2) := sqrt_pos.2 hpos
    unfold yukawaProfileDeriv
    refine ContinuousAt.neg (ContinuousAt.div (by fun_prop) (by fun_prop) ?_)
    have := pi_pos
    positivity
  have h1 : Tendsto (fun ε : ℝ ↦ ‖x‖ ^ 2 + ε ^ 2) (𝓝[>] 0) (𝓝 (‖x‖ ^ 2)) := by
    have : Tendsto (fun ε : ℝ ↦ ‖x‖ ^ 2 + ε ^ 2) (𝓝 0) (𝓝 (‖x‖ ^ 2 + 0 ^ 2)) :=
      ((continuous_const.add (continuous_pow 2)).tendsto 0)
    simpa using this.mono_left nhdsWithin_le_nhds
  exact ((hc.tendsto.comp h1).const_mul 2).smul_const x

/-- **The Fourier transform of `∇Y`**: in dimension three, for `M > 0`,
`𝓕 ⟪∇Y, v⟫ ξ = 2πi ⟪ξ, v⟫ 𝓕 Y ξ`; the singularity at the origin carries no point mass. -/
theorem fourier_inner_yukawaGrad (hV : finrank ℝ V = 3) (hM : 0 < M) (v ξ : V) :
    𝓕 (fun x : V ↦ (⟪yukawaGrad M x, v⟫ : ℂ)) ξ =
      (2 * π * Complex.I * ⟪ξ, v⟫) * 𝓕 (fun x : V ↦ (yukawa M x : ℂ)) ξ := by
  have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hV
  have hne : ∀ᵐ x ∂(volume : Measure V), x ≠ 0 := (volume : Measure V).ae_ne 0
  -- the identity for the regularization, by `Real.fourier_fderiv`
  have hreg : ∀ ε : ℝ, 0 < ε →
      𝓕 (fun x : V ↦ (⟪yukawaRegGrad M ε x, v⟫ : ℂ)) ξ =
        (2 * π * Complex.I * ⟪ξ, v⟫) * 𝓕 (yukawaReg M ε : V → ℂ) ξ := by
    intro ε hε
    have hint := integrable_yukawaReg hV hM hε
    have hdiff : Differentiable ℝ (yukawaReg M ε : V → ℂ) :=
      fun x ↦ (hasFDerivAt_yukawaReg M hε x).differentiableAt
    have hfd : Integrable (fderiv ℝ (yukawaReg M ε : V → ℂ)) := by
      refine (integrable_yukawaGrad hV hM).norm.mono' ?_
        (ae_of_all _ fun x ↦ norm_fderiv_yukawaReg_le hM.le hε x)
      have : fderiv ℝ (yukawaReg M ε : V → ℂ) = fun x ↦ (Complex.ofRealCLM).comp
          (innerSL ℝ (yukawaRegGrad M ε x)) :=
        funext fun x ↦ (hasFDerivAt_yukawaReg M hε x).fderiv
      rw [this]
      have := continuous_yukawaRegGrad (V := V) M hε
      exact (Continuous.aestronglyMeasurable (by fun_prop))
    have h := congrArg (fun T ↦ T ξ v) (Real.fourier_fderiv hint hdiff hfd)
    simp only [VectorFourier.fourierSMulRight_apply, neg_apply] at h
    rw [Real.fourier_continuousLinearMap_apply hfd] at h
    have e : (fun x : V ↦ fderiv ℝ (yukawaReg M ε) x v) =
        fun x ↦ (⟪yukawaRegGrad M ε x, v⟫ : ℂ) :=
      funext fun x ↦ fderiv_yukawaReg_apply M hε x v
    rw [e] at h
    rw [h, show (innerSL ℝ ξ) v = ⟪ξ, v⟫ from rfl, Complex.real_smul]
    push_cast
    ring
  -- dominated convergence on both sides
  have hL : Tendsto (fun ε ↦ 𝓕 (fun x : V ↦ (⟪yukawaRegGrad M ε x, v⟫ : ℂ)) ξ) (𝓝[>] 0)
      (𝓝 (𝓕 (fun x : V ↦ (⟪yukawaGrad M x, v⟫ : ℂ)) ξ)) := by
    simp only [Real.fourier_eq]
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖yukawaGrad M x‖ * ‖v‖)
      ?_ ?_ ((integrable_yukawaGrad hV hM).norm.mul_const _) ?_
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact ((Real.fourierIntegral_convergent_iff ξ).2
        (integrable_inner_yukawaRegGrad hV hM hε v)).aestronglyMeasurable
    · refine Eventually.of_forall fun ε ↦ ae_of_all _ fun x ↦ ?_
      rw [Circle.smul_def, norm_smul, Circle.norm_coe, one_mul, Complex.norm_real,
        Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (norm_yukawaRegGrad_le hM.le ε x) (norm_nonneg v))
    · filter_upwards [hne] with x hx
      have h1 := ((Complex.continuous_ofReal.tendsto _).comp
        (((tendsto_yukawaRegGrad M hx).inner tendsto_const_nhds) :
          Tendsto (fun ε ↦ ⟪yukawaRegGrad M ε x, v⟫) (𝓝[>] 0) (𝓝 ⟪yukawaGrad M x, v⟫)))
      exact h1.const_smul _
  have hR : Tendsto (fun ε ↦ (2 * π * Complex.I * ⟪ξ, v⟫) * 𝓕 (yukawaReg M ε : V → ℂ) ξ)
      (𝓝[>] 0) (𝓝 ((2 * π * Complex.I * ⟪ξ, v⟫) * 𝓕 (fun x : V ↦ (yukawa M x : ℂ)) ξ)) := by
    refine Tendsto.const_mul _ ?_
    simp only [Real.fourier_eq]
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ yukawa M x)
      ?_ ?_ (integrable_yukawa hV hM) ?_
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact ((Real.fourierIntegral_convergent_iff ξ).2
        (integrable_yukawaReg hV hM hε)).aestronglyMeasurable
    · refine Eventually.of_forall fun ε ↦ ?_
      filter_upwards [hne] with x hx
      rw [Circle.smul_def, norm_smul, Circle.norm_coe, one_mul]
      exact norm_yukawaReg_le hM.le hx
    · filter_upwards [hne] with x hx
      exact (tendsto_yukawaReg M hx).const_smul _
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 𝓕 (fun x : V ↦ (⟪yukawaRegGrad M ε x, v⟫ : ℂ)) ξ =
      (2 * π * Complex.I * ⟪ξ, v⟫) * 𝓕 (yukawaReg M ε : V → ℂ) ξ := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact hreg ε hε
  exact tendsto_nhds_unique (hL.congr' hev) hR
