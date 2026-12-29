/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.Order
public import GibbsMeasure.Mathlib.Analysis.Matrix.SchurTest

/-! # Quadratic exponential moments under Gaussian domination of linear functionals -/

@[expose] public section

noncomputable section

open MeasureTheory Matrix Real Finset Function
open scoped ENNReal RealInnerProductSpace

namespace MeasureTheory

/-- Orthonormal coordinates inherit a Gaussian bound for all exponential pairings. -/
theorem lintegral_exp_dotProduct_orthonormal_le {E T : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype T]
    {μ : Measure E} {φ : T → E} (hφ : Orthonormal ℝ φ)
    (hμ : ∀ v, ∫⁻ F, ENNReal.ofReal (Real.exp ⟪v, F⟫) ∂μ ≤
      ENNReal.ofReal (Real.exp (‖v‖ ^ 2 / 2))) :
    Measurable (fun F c ↦ ⟪φ c, F⟫) ∧ ∀ y : T → ℝ,
      ∫⁻ F, ENNReal.ofReal (Real.exp (y ⬝ᵥ fun c ↦ ⟪φ c, F⟫)) ∂μ ≤
        ENNReal.ofReal (Real.exp ((y ⬝ᵥ y) / 2)) := by
  refine ⟨Measurable.of_eval fun c ↦ (continuous_const.inner continuous_id).measurable, ?_⟩
  intro y
  let v := ∑ c, y c • φ c
  have hp (F : E) : y ⬝ᵥ (fun c ↦ ⟪φ c, F⟫) = ⟪v, F⟫ := by
    simp only [v, sum_inner, real_inner_smul_left, dotProduct]
  have hn : ‖v‖ ^ 2 = y ⬝ᵥ y := by
    rw [← real_inner_self_eq_norm_sq]
    simpa only [RCLike.conj_to_real, dotProduct] using hφ.inner_sum y y univ
  simpa only [hp, hn] using hμ v

/-- Integrating a Gaussian majorant of every linear exponential gives the determinant
bound for the exponential of half the squared norm. No independence of coordinates is needed. -/
theorem lintegral_exp_half_dotProduct_le_of_laplace_le {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {μ : Measure Ω} {X : Ω → ι → ℝ}
    (hX : Measurable X) {M : Matrix ι ι ℝ} (hM : (1 - M).PosDef)
    (h : ∀ y : ι → ℝ, ∫⁻ ω, ENNReal.ofReal (exp (y ⬝ᵥ X ω)) ∂μ ≤
      ENNReal.ofReal (exp (1 / 2 * (y ⬝ᵥ M *ᵥ y)))) :
    ∫⁻ ω, ENNReal.ofReal (exp (1 / 2 * (X ω ⬝ᵥ X ω))) ∂μ ≤
      ENNReal.ofReal (Real.sqrt (1 / (1 - M).det)) := by
  have hmass : μ Set.univ ≤ 1 := by simpa using h (0 : ι → ℝ)
  let _ : IsFiniteMeasure μ := ⟨hmass.trans_lt (by simp)⟩
  let c := Real.sqrt ((2 * π) ^ Fintype.card ι)
  have hc : 0 < c := by dsimp [c]; positivity
  let F := fun (ω : Ω) (y : ι → ℝ) ↦ ENNReal.ofReal (exp (-(1 / 2) * (y ⬝ᵥ y) + y ⬝ᵥ X ω))
  have hmeas : Measurable (uncurry F) := by
    dsimp [F, uncurry, dotProduct]; fun_prop
  have he (ω) : ∫⁻ y, F ω y = ENNReal.ofReal c * ENNReal.ofReal (exp (1 / 2 * (X ω ⬝ᵥ X ω))) := by
    have h1 : (1 : Matrix ι ι ℝ).PosDef := Matrix.PosDef.one
    have hi := h1.integrable_exp_neg_half_dotProduct_mulVec_add_dotProduct (X ω)
    have hv := h1.integral_exp_neg_half_dotProduct_mulVec_add_dotProduct (X ω)
    simp only [Matrix.one_mulVec, inv_one, Matrix.det_one, div_one] at hi hv
    simp only [F, dotProduct_comm _ (X ω)]
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ (exp_pos _).le), hv,
      ENNReal.ofReal_mul hc.le]
  have hbound (y : ι → ℝ) : ∫⁻ ω, F ω y ∂μ ≤
      ENNReal.ofReal (exp (-(1 / 2) * (y ⬝ᵥ (1 - M) *ᵥ y))) := by
    simp only [F, Real.exp_add, ENNReal.ofReal_mul (exp_pos _).le]
    rw [lintegral_const_mul _ (by dsimp only [dotProduct]; fun_prop)]
    refine (mul_le_mul_right (h y) _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← Real.exp_add, Matrix.sub_mulVec, Matrix.one_mulVec,
      dotProduct_sub]
    congr 2
    ring
  have hI := hM.integrable_exp_neg_half_dotProduct_mulVec_add_dotProduct (0 : ι → ℝ)
  simp only [zero_dotProduct, add_zero] at hI
  have htot : ENNReal.ofReal c * (∫⁻ ω, ENNReal.ofReal (exp (1 / 2 * (X ω ⬝ᵥ X ω))) ∂μ) ≤
      ENNReal.ofReal c * ENNReal.ofReal (Real.sqrt (1 / (1 - M).det)) := by
    calc
      _ = ∫⁻ ω, (∫⁻ y, F ω y) ∂μ := by
        simp only [he]
        exact (lintegral_const_mul _ (by dsimp only [dotProduct]; fun_prop)).symm
      _ = ∫⁻ y, ∫⁻ ω, F ω y ∂μ := lintegral_lintegral_swap hmeas.aemeasurable
      _ ≤ _ := (lintegral_mono hbound).trans_eq (by
        rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _ ↦ (exp_pos _).le),
          hM.integral_exp_neg_half_dotProduct_mulVec, ← ENNReal.ofReal_mul hc.le, ← Real.sqrt_mul]
        · congr 2
          ring
        · positivity)
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top).1 htot

open scoped MatrixOrder Matrix.Norms.L2Operator in
/-- The Gaussian determinant bound for the exponential of an arbitrary positive
semidefinite quadratic form. The positive-definiteness hypothesis is the full Gaussian
integrability interval, including singular covariances and the endpoint `s = 0`. -/
theorem lintegral_exp_quadratic_le_det_of_laplace_le {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {μ : Measure Ω} {Z : Ω → ι → ℝ} (hZ : Measurable Z)
    (h : ∀ y : ι → ℝ, ∫⁻ ω, ENNReal.ofReal (Real.exp (y ⬝ᵥ Z ω)) ∂μ ≤
      ENNReal.ofReal (Real.exp ((y ⬝ᵥ y) / 2))) {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    {s : ℝ} (hs : 0 ≤ s) (hsmall : (1 - (2 * s) • M).PosDef) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (s * (Z ω ⬝ᵥ M *ᵥ Z ω))) ∂μ ≤
      ENNReal.ofReal (Real.sqrt (1 / (1 - (2 * s) • M).det)) := by
  let S := (2 * s) • M
  let T := CFC.sqrt S
  have hT : T * T = S := CFC.sqrt_mul_sqrt_self _ (hM.smul (by positivity : 0 ≤ 2 * s)).nonneg
  have hsym : Tᵀ = T := (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg S)).isHermitian.isSymm
  have hadj (x y : ι → ℝ) : x ⬝ᵥ T *ᵥ y = (T *ᵥ x) ⬝ᵥ y := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hsym]
  have hform (y : ι → ℝ) : (T *ᵥ y) ⬝ᵥ (T *ᵥ y) = y ⬝ᵥ S *ᵥ y := by
    rw [← hadj, mulVec_mulVec, hT]
  have hm := lintegral_exp_half_dotProduct_le_of_laplace_le (μ := μ) (X := fun ω ↦ T *ᵥ Z ω)
    (by change Measurable fun ω i ↦ ∑ j, T i j * Z ω j; fun_prop) hsmall (fun y ↦ by
      simp_rw [hadj y]
      have hy := h (T *ᵥ y)
      rw [hform] at hy
      simpa only [div_eq_inv_mul, mul_one] using hy)
  have he (z : ι → ℝ) : 1 / 2 * ((T *ᵥ z) ⬝ᵥ (T *ᵥ z)) = s * (z ⬝ᵥ M *ᵥ z) := by
    rw [hform, show S = (2 * s) • M from rfl, smul_mulVec, dotProduct_smul, smul_eq_mul]
    ring
  simpa only [he] using hm

end MeasureTheory

namespace Matrix

/-- On the half-unit spectral interval, the Gaussian determinant is bounded by
the exponential of the trace. -/
theorem PosSemidef.sqrt_one_div_det_one_sub_le_exp_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (h : ∀ x : ι → ℝ, x ⬝ᵥ M *ᵥ x ≤ (x ⬝ᵥ x) / 2) :
    (1 - M).PosDef ∧ Real.sqrt (1 / (1 - M).det) ≤ Real.exp M.trace := by
  let S := 1 - M
  have hS : S.PosDef := by
    apply PosDef.of_dotProduct_mulVec_pos ((isHermitian_one).sub hM.isHermitian)
    intro x hx
    simp only [star_trivial, sub_mulVec, one_mulVec, dotProduct_sub]
    have hp : 0 < x ⬝ᵥ x := by
      simpa only [star_trivial] using (dotProduct_star_self_pos_iff (v := x)).2 hx
    linarith only [h x, hp]
  let d := hS.isHermitian.eigenvalues
  have heig (i : ι) : 1 / 2 ≤ d i ∧ d i ≤ 1 := by
    let v := hS.isHermitian.eigenvectorBasis i
    have hv : (v : ι → ℝ) ⬝ᵥ v = 1 := by
      have hn := hS.isHermitian.eigenvectorBasis.orthonormal.norm_eq_one i
      rw [← one_pow 2, ← hn, EuclideanSpace.real_norm_sq_eq]
      simp only [dotProduct, sq, v]
    have he := congrArg (fun x ↦ (v : ι → ℝ) ⬝ᵥ x) (hS.isHermitian.mulVec_eigenvectorBasis i)
    change (v : ι → ℝ) ⬝ᵥ S *ᵥ v = (v : ι → ℝ) ⬝ᵥ (d i • (v : ι → ℝ)) at he
    rw [show S = 1 - M from rfl, sub_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, hv,
      smul_eq_mul, mul_one] at he
    have hlow := h (v : ι → ℝ)
    rw [hv] at hlow
    have hz := hM.dotProduct_mulVec_nonneg (v : ι → ℝ)
    simp only [star_trivial] at hz
    constructor <;> linarith
  have hprod : 1 ≤ ∏ i, (d i * Real.exp (2 * (1 - d i))) := by
    apply one_le_prod₀
    intro i _
    have hi := heig i
    have hx := Real.add_one_le_exp (2 * (1 - d i))
    have hp := mul_nonneg (sub_nonneg.2 hi.2) (sub_nonneg.2 hi.1)
    nlinarith only [mul_le_mul_of_nonneg_left hx (by linarith only [hi.1] : 0 ≤ d i), hp]
  have ht : S.trace = ∑ i, d i := by simpa using hS.isHermitian.trace_eq_sum_eigenvalues
  have hd : S.det = ∏ i, d i := by simpa using hS.isHermitian.det_eq_prod_eigenvalues
  have htr : ∑ i, (1 - d i) = M.trace := by
    rw [sum_sub_distrib, ← ht]
    simp [S]
  rw [prod_mul_distrib, ← hd, ← Real.exp_sum,
    ← mul_sum, htr] at hprod
  refine ⟨hS, (Real.sqrt_le_iff).2 ⟨(Real.exp_pos _).le, ?_⟩⟩
  apply (div_le_iff₀ hS.det_pos).2
  rw [sq, ← Real.exp_add]
  simpa only [two_mul, mul_comm S.det] using hprod

end Matrix

namespace MeasureTheory

/-- A Gaussian upper bound on the joint Laplace transform gives the same quadratic
Chernoff bound as the Gaussian covariance `M` up to the factor two in the trace. -/
theorem measure_ge_dotProduct_le_exp_trace {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {μ : Measure Ω} {X : Ω → ι → ℝ}
    (hX : Measurable X) {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (h : ∀ y : ι → ℝ, ∫⁻ ω, ENNReal.ofReal (Real.exp (y ⬝ᵥ X ω)) ∂μ ≤
      ENNReal.ofReal (Real.exp (1 / 2 * (y ⬝ᵥ M *ᵥ y))))
    {s : ℝ} (hs : 0 ≤ s) (hsmall : ∀ y : ι → ℝ, 4 * s * (y ⬝ᵥ M *ᵥ y) ≤ y ⬝ᵥ y) (t : ℝ) :
    μ {ω | t ≤ X ω ⬝ᵥ X ω} ≤ ENNReal.ofReal (Real.exp (2 * s * M.trace - s * t)) := by
  classical
  let a := Real.sqrt (2 * s)
  have ha : a ^ 2 = 2 * s := Real.sq_sqrt (by positivity)
  let S := (2 * s) • M
  have hS := (hM.smul (by positivity : 0 ≤ 2 * s)).sqrt_one_div_det_one_sub_le_exp_trace
    (fun y ↦ by rw [smul_mulVec, dotProduct_smul, smul_eq_mul]; linarith only [hsmall y])
  have hl : ∀ y : ι → ℝ, ∫⁻ ω, ENNReal.ofReal (Real.exp (y ⬝ᵥ (a • X ω))) ∂μ ≤
      ENNReal.ofReal (Real.exp (1 / 2 * (y ⬝ᵥ S *ᵥ y))) := by
    intro y
    have hh := h (a • y)
    simp only [smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul] at hh ⊢
    refine hh.trans_eq ?_
    dsimp only [S]
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
    congr 2
    linear_combination (y ⬝ᵥ M *ᵥ y) / 2 * ha
  have hmgf := lintegral_exp_half_dotProduct_le_of_laplace_le
    (X := fun ω ↦ a • X ω) (by fun_prop) hS.1 hl
  have he (ω) : 1 / 2 * ((a • X ω) ⬝ᵥ (a • X ω)) = s * (X ω ⬝ᵥ X ω) := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    linear_combination (X ω ⬝ᵥ X ω) / 2 * ha
  simp only [he] at hmgf
  let f := fun ω ↦ ENNReal.ofReal (Real.exp (s * (X ω ⬝ᵥ X ω)))
  have hf : Measurable f := by dsimp [f, dotProduct]; fun_prop
  let b := ENNReal.ofReal (Real.exp (s * t))
  have hb : b ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  calc
    _ ≤ μ {ω | b ≤ f ω} := measure_mono fun ω hω ↦ ENNReal.ofReal_le_ofReal
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hω hs))
    _ ≤ (∫⁻ ω, f ω ∂μ) / b := meas_ge_le_lintegral_div hf.aemeasurable hb ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (Real.exp S.trace) / b := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      gcongr
      exact hmgf.trans (ENNReal.ofReal_le_ofReal hS.2)
    _ = _ := by
      rw [Real.exp_sub, ENNReal.ofReal_div_of_pos (Real.exp_pos _)]
      simp [b, S, trace_smul]

/-- The Schur and trace estimates for a local rectangular matrix give a quadratic
large-deviation bound for every jointly Gaussian-dominated coordinate family. -/
theorem measure_mulVec_sq_ge_of_row_col_sum_le {Ω I J : Type*} [MeasurableSpace Ω]
    [Fintype I] [Fintype J] {μ : Measure Ω} {Z : Ω → J → ℝ} (hZ : Measurable Z)
    (h : ∀ y : J → ℝ, ∫⁻ ω, ENNReal.ofReal (Real.exp (y ⬝ᵥ Z ω)) ∂μ ≤
      ENNReal.ofReal (Real.exp ((y ⬝ᵥ y) / 2)))
    (K : Matrix I J ℝ) {R C s : ℝ} (hC : 0 ≤ C)
    (hr : ∀ i, ∑ j, |K i j| ≤ R) (hc : ∀ j, ∑ i, |K i j| ≤ C)
    (hs : 0 ≤ s) (hsz : 4 * s * (R * C) ≤ 1) (t : ℝ) :
    μ {ω | t ≤ ∑ i, ((K *ᵥ Z ω) i) ^ 2} ≤
      ENNReal.ofReal (Real.exp (2 * s * (Fintype.card I * R ^ 2) - s * t)) := by
  classical
  let M := K * Kᵀ
  have hM : M.PosSemidef := by
    simpa only [M, conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose K
  have hform (y : I → ℝ) : y ⬝ᵥ M *ᵥ y = (Kᵀ *ᵥ y) ⬝ᵥ (Kᵀ *ᵥ y) := by
    change y ⬝ᵥ (K * Kᵀ) *ᵥ y = _
    rw [← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose]
  have hLap (y : I → ℝ) : ∫⁻ ω, ENNReal.ofReal (Real.exp (y ⬝ᵥ K *ᵥ Z ω)) ∂μ ≤
      ENNReal.ofReal (Real.exp (1 / 2 * (y ⬝ᵥ M *ᵥ y))) := by
    rw [hform]
    simpa only [dotProduct_mulVec, mulVec_transpose, div_eq_inv_mul, mul_one] using h (Kᵀ *ᵥ y)
  have hsize (y : I → ℝ) : 4 * s * (y ⬝ᵥ M *ᵥ y) ≤ y ⬝ᵥ y := by
    have H := Matrix.sum_norm_sq_mulVec_le_of_row_col_sum_le (A := Kᵀ) hC
      (fun j ↦ by simpa only [Real.norm_eq_abs, transpose_apply] using hc j)
      (fun i ↦ by simpa only [Real.norm_eq_abs, transpose_apply] using hr i) y
    simp only [Real.norm_eq_abs, sq_abs] at H
    simp only [sq] at H
    rw [hform]
    change 4 * s * (∑ j, (Kᵀ *ᵥ y) j * (Kᵀ *ᵥ y) j) ≤ ∑ i, y i * y i
    apply (mul_le_mul_of_nonneg_left H (by positivity : 0 ≤ 4 * s)).trans
    calc
      _ = (4 * s * (R * C)) * (∑ i, y i * y i) := by ring
      _ ≤ 1 * (∑ i, y i * y i) := mul_le_mul_of_nonneg_right hsz
        (sum_nonneg fun i _ ↦ mul_self_nonneg _)
      _ = _ := one_mul _
  have hTr : M.trace ≤ Fintype.card I * R ^ 2 := by
    have hrow (i) : M i i ≤ R ^ 2 := by
      have H := Finset.sum_sq_le_sq_sum_of_nonneg (s := univ) (f := fun j ↦ |K i j|)
        (fun _ _ ↦ abs_nonneg _)
      simp only [sq_abs] at H
      exact (show M i i = ∑ j, (K i j) ^ 2 by simp [M, Matrix.mul_apply, sq]).le.trans
        (H.trans (pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ abs_nonneg _) (hr i) 2))
    calc
      _ ≤ ∑ _i : I, R ^ 2 := sum_le_sum fun i _ ↦ hrow i
      _ = _ := by simp
  have htail := measure_ge_dotProduct_le_exp_trace (X := fun ω ↦ K *ᵥ Z ω)
    (by change Measurable (fun ω i ↦ ∑ j, K i j * Z ω j); fun_prop) hM hLap hs hsize t
  simp only [dotProduct, ← sq] at htail
  apply htail.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
  exact sub_le_sub_right (mul_le_mul_of_nonneg_left hTr (by positivity)) _

end MeasureTheory

/-- info: 'MeasureTheory.lintegral_exp_half_dotProduct_le_of_laplace_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.lintegral_exp_half_dotProduct_le_of_laplace_le

/-- info: 'Matrix.PosSemidef.sqrt_one_div_det_one_sub_le_exp_trace'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.PosSemidef.sqrt_one_div_det_one_sub_le_exp_trace

/-- info: 'MeasureTheory.measure_ge_dotProduct_le_exp_trace'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.measure_ge_dotProduct_le_exp_trace

/-- info: 'MeasureTheory.measure_mulVec_sq_ge_of_row_col_sum_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.measure_mulVec_sq_ge_of_row_col_sum_le

/-- info: 'MeasureTheory.lintegral_exp_dotProduct_orthonormal_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.lintegral_exp_dotProduct_orthonormal_le

/-- info: 'MeasureTheory.lintegral_exp_quadratic_le_det_of_laplace_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.lintegral_exp_quadratic_le_det_of_laplace_le
