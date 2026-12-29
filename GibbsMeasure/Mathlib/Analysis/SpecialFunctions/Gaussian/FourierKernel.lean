/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.Gaussian.MultivariateComplex
public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.Gaussian.Multivariate
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The kernel of a Gaussian Fourier multiplier

For a positive definite real matrix `B` on a finite type `ι`, `m = card ι`, and `L : ι → ℂ`, the
inverse Fourier transform of the Gaussian symbol `exp(-ξᵀ B ξ + Lᵀ ξ)` is

  `(2π)^{-m} ∫ exp(i ξᵀ x) exp(-ξᵀ B ξ + Lᵀ ξ) dξ`
    `= (4π)^{-m/2} det(B)^{-1/2} exp(¼ (L + i x)ᵀ B⁻¹ (L + i x))`,

[LP1, eq:diag-regularized-kernel] ([M] (11.1); `integral_gaussianSymbol`, with `gaussianKernel` the
right side, and `gaussianKernel_half_smul` for the parametrization `Q_s = 2B` of [LP1]). The
pairing in the exponent is bilinear. Its modulus is

  `(4π)^{-m/2} det(B)^{-1/2} exp(¼ (Re L)ᵀ B⁻¹ (Re L)) exp(-¼ (x + Im L)ᵀ B⁻¹ (x + Im L))`

(`norm_gaussianKernel`), and it has Gaussian decay in `x`: with `K = 1 + ∑ᵢⱼ |Bᵢⱼ|`,
`‖k(x)‖ ≤ C exp(-xᵀx / (8K))` (`norm_gaussianKernel_le`), from `tᵀ B⁻¹ t ≥ tᵀt / K`
(`Matrix.PosDef.dotProduct_div_le_dotProduct_inv_mulVec`).

In [LP1, §7.2], `2B = Q_s = 4sI + 2Q` and `L = λ - 2sδ` for the normal-form term
`e^{i⟪δ, A⟫} Υ e^{-⟪E, QE⟫ + ⟪λ, E⟫}` sandwiched between heat factors `e^{-s|E|²}`. For `X = 1`
and `s = 1/4`, `B = I/2`, `L = 0`, and the kernel is `∏ᵢ g₁(xᵢ)`, `g₁` the standard Gaussian density
(`gaussianKernel_half_one`): the heat kernel inserted in `G₁ = 1`.

The proof is `Matrix.integral_cexp_neg_half_dotProduct_mulVec_add_dotProduct` with the complex
matrix `2B` and the linear term `L + i x`, and the real Gaussian integral
`Matrix.PosDef.integral_exp_neg_half_dotProduct_mulVec`.
-/

@[expose] public section

open MeasureTheory Complex Matrix ProbabilityTheory
open scoped Real

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- `tᵀ B t ≤ K tᵀ t` with `K = ∑ᵢⱼ |Bᵢⱼ|`. -/
theorem dotProduct_mulVec_le_sum_abs_mul (B : Matrix ι ι ℝ) (t : ι → ℝ) :
    t ⬝ᵥ B *ᵥ t ≤ (∑ i, ∑ j, |B i j|) * (t ⬝ᵥ t) := by
  have hsq : ∀ i j, |t i| * |t j| ≤ t ⬝ᵥ t := by
    intro i j
    have hi : t i ^ 2 ≤ t ⬝ᵥ t := by
      rw [dotProduct]
      exact (sq (t i)).symm ▸ Finset.single_le_sum (f := fun k ↦ t k * t k)
        (fun k _ ↦ mul_self_nonneg (t k)) (Finset.mem_univ i)
    have hj : t j ^ 2 ≤ t ⬝ᵥ t := by
      rw [dotProduct]
      exact (sq (t j)).symm ▸ Finset.single_le_sum (f := fun k ↦ t k * t k)
        (fun k _ ↦ mul_self_nonneg (t k)) (Finset.mem_univ j)
    nlinarith [sq_nonneg (|t i| - |t j|), sq_abs (t i), sq_abs (t j)]
  calc t ⬝ᵥ B *ᵥ t = ∑ i, ∑ j, t i * B i j * t j := by
        simp only [dotProduct, mulVec, Finset.mul_sum, mul_assoc]
    _ ≤ ∑ i, ∑ j, |B i j| * (t ⬝ᵥ t) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        calc t i * B i j * t j ≤ |t i * B i j * t j| := le_abs_self _
          _ = |B i j| * (|t i| * |t j|) := by rw [abs_mul, abs_mul]; ring
          _ ≤ |B i j| * (t ⬝ᵥ t) := mul_le_mul_of_nonneg_left (hsq i j) (abs_nonneg _)
    _ = (∑ i, ∑ j, |B i j|) * (t ⬝ᵥ t) := by rw [Finset.sum_mul]; simp_rw [Finset.sum_mul]

/-- **Lower bound for the inverse form**: for positive definite `B`,
`tᵀ t / K ≤ tᵀ B⁻¹ t` with `K = 1 + ∑ᵢⱼ |Bᵢⱼ|`. -/
theorem PosDef.dotProduct_div_le_dotProduct_inv_mulVec {B : Matrix ι ι ℝ} (hB : B.PosDef)
    (t : ι → ℝ) : (t ⬝ᵥ t) / (1 + ∑ i, ∑ j, |B i j|) ≤ t ⬝ᵥ B⁻¹ *ᵥ t := by
  set K := 1 + ∑ i, ∑ j, |B i j| with hK
  have hK0 : 0 < K := by positivity
  have h := hB.two_mul_dotProduct_sub_dotProduct_mulVec_le t (K⁻¹ • t)
  have e1 : t ⬝ᵥ (K⁻¹ • t) = K⁻¹ * (t ⬝ᵥ t) := by rw [dotProduct_smul, smul_eq_mul]
  have e2 : (K⁻¹ • t) ⬝ᵥ B *ᵥ (K⁻¹ • t) = K⁻¹ * (K⁻¹ * (t ⬝ᵥ B *ᵥ t)) := by
    rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  rw [e1, e2] at h
  have hB' := dotProduct_mulVec_le_sum_abs_mul B t
  have htt : 0 ≤ t ⬝ᵥ t := by
    rw [dotProduct]
    exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (t i)
  have hBK : t ⬝ᵥ B *ᵥ t ≤ K * (t ⬝ᵥ t) := hB'.trans (by rw [hK]; nlinarith)
  have h2 : K⁻¹ * (K⁻¹ * (t ⬝ᵥ B *ᵥ t)) ≤ K⁻¹ * (t ⬝ᵥ t) := by
    calc K⁻¹ * (K⁻¹ * (t ⬝ᵥ B *ᵥ t)) ≤ K⁻¹ * (K⁻¹ * (K * (t ⬝ᵥ t))) := by gcongr
      _ = K⁻¹ * (t ⬝ᵥ t) := by field_simp
  rw [div_eq_inv_mul]
  linarith

variable {B : Matrix ι ι ℝ}

/-- The kernel `(4π)^{-m/2} det(B)^{-1/2} exp(¼ (L + i x)ᵀ B⁻¹ (L + i x))` of the Gaussian
Fourier multiplier `exp(-ξᵀ B ξ + Lᵀ ξ)`, [LP1, eq:diag-regularized-kernel]. -/
noncomputable def gaussianKernel (B : Matrix ι ι ℝ) (L : ι → ℂ) (x : ι → ℝ) : ℂ :=
  ((Real.sqrt (4 * π))⁻¹ ^ Fintype.card ι * (Real.sqrt B.det)⁻¹ : ℝ) *
    cexp (1 / 4 * ((L + I • (ofReal ∘ x)) ⬝ᵥ B⁻¹.map ofReal *ᵥ (L + I • (ofReal ∘ x))))

omit [DecidableEq ι] in
theorem ofReal_comp_dotProduct (x y : ι → ℝ) :
    (ofReal ∘ x) ⬝ᵥ (ofReal ∘ y) = ((x ⬝ᵥ y : ℝ) : ℂ) := by
  simp [dotProduct]

theorem inv_map_ofReal_smul (hB : B.PosDef) :
    (((2 : ℝ) • B).map ofReal)⁻¹ = ((1 / 2 : ℝ) • B⁻¹).map ofReal := by
  refine inv_eq_left_inv ?_
  have hB1 : B⁻¹ * B = 1 := nonsing_inv_mul B hB.det_pos.ne'.isUnit
  have hmul : ∀ M N : Matrix ι ι ℝ, M.map ofReal * N.map ofReal = (M * N).map ofReal :=
    fun M N ↦ (Matrix.map_mul (f := ofRealHom)).symm
  rw [hmul, smul_mul_smul_comm, hB1]
  ext i j
  by_cases h : i = j <;> simp [h, Matrix.one_apply]

/-- The constant of the kernel: `(2π)^{-m} √((2π)^m / det(2B)) = (4π)^{-m/2} det(B)^{-1/2}`. -/
theorem inv_two_pi_pow_mul_sqrt (hB : B.PosDef) :
    (2 * π)⁻¹ ^ Fintype.card ι * Real.sqrt ((2 * π) ^ Fintype.card ι / ((2 : ℝ) • B).det) =
      (Real.sqrt (4 * π))⁻¹ ^ Fintype.card ι * (Real.sqrt B.det)⁻¹ := by
  set m := Fintype.card ι
  have hd := hB.det_pos
  have hπ := Real.pi_pos
  rw [det_smul, show (2 * π) ^ m / (2 ^ m * B.det) = π ^ m / B.det by
    rw [mul_pow]; field_simp]
  have hpow : Real.sqrt (π ^ m) = Real.sqrt π ^ m := by
    rw [show π ^ m = (Real.sqrt π ^ m) ^ 2 by rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hπ.le],
      Real.sqrt_sq (by positivity)]
  rw [Real.sqrt_div' _ hd.le, hpow, show (4 : ℝ) * π = 2 ^ 2 * π by norm_num,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have hs : Real.sqrt π ^ 2 = π := Real.sq_sqrt hπ.le
  have hs0 : 0 < Real.sqrt π := Real.sqrt_pos.2 hπ
  rw [div_eq_mul_inv, ← mul_assoc, ← mul_pow]
  congr 2
  field_simp
  nlinarith [Real.mul_self_sqrt hπ.le, hs]

/-- **[LP1, eq:diag-regularized-kernel]**: the inverse Fourier transform of a Gaussian symbol,
`(2π)^{-m} ∫ exp(i ξᵀ x) exp(-ξᵀ B ξ + Lᵀ ξ) dξ = gaussianKernel B L x`. -/
theorem integral_gaussianSymbol (hB : B.PosDef) (L : ι → ℂ) (x : ι → ℝ) :
    ((2 * π)⁻¹ ^ Fintype.card ι : ℝ) • ∫ ξ : ι → ℝ,
        cexp (((ξ ⬝ᵥ x : ℝ) : ℂ) * I + (-((ξ ⬝ᵥ B *ᵥ ξ : ℝ) : ℂ) + L ⬝ᵥ (ofReal ∘ ξ))) =
      gaussianKernel B L x := by
  set A : Matrix ι ι ℂ := ((2 : ℝ) • B).map ofReal with hA
  set J : ι → ℂ := L + I • (ofReal ∘ x) with hJ
  have hB2 : ((2 : ℝ) • B).PosDef := hB.smul (α := ℝ) two_pos
  have hsymm : A.IsSymm := by
    rw [hA, IsSymm, ← transpose_map, hB2.transpose_eq]
  have hre : A.map re = (2 : ℝ) • B := by
    ext i j
    simp [hA]
  have him : A.map im = 0 := by
    ext i j
    simp [hA]
  have hre' : (A.map re).PosDef := hre ▸ hB2
  have hint : ∀ ξ : ι → ℝ,
      ((ξ ⬝ᵥ x : ℝ) : ℂ) * I + (-((ξ ⬝ᵥ B *ᵥ ξ : ℝ) : ℂ) + L ⬝ᵥ (ofReal ∘ ξ)) =
        -(1 / 2) * ((ofReal ∘ ξ) ⬝ᵥ A *ᵥ (ofReal ∘ ξ)) + J ⬝ᵥ (ofReal ∘ ξ) := by
    intro ξ
    rw [ofReal_comp_dotProduct_mulVec, hre, him, hJ, add_dotProduct, smul_dotProduct,
      ofReal_comp_dotProduct, smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_comm x ξ]
    simp only [zero_mulVec, dotProduct_zero, ofReal_zero, zero_mul, add_zero, ofReal_mul,
      smul_eq_mul]
    push_cast
    ring
  simp_rw [hint]
  rw [integral_cexp_neg_half_dotProduct_mulVec_add_dotProduct hsymm hre' J]
  have h0 : ∫ ξ : ι → ℝ, cexp (-(1 / 2) * ((ofReal ∘ ξ) ⬝ᵥ A *ᵥ (ofReal ∘ ξ))) =
      ((Real.sqrt ((2 * π) ^ Fintype.card ι / ((2 : ℝ) • B).det) : ℝ) : ℂ) := by
    have hpt : ∀ ξ : ι → ℝ, cexp (-(1 / 2) * ((ofReal ∘ ξ) ⬝ᵥ A *ᵥ (ofReal ∘ ξ))) =
        ((Real.exp (-(1 / 2) * (ξ ⬝ᵥ ((2 : ℝ) • B) *ᵥ ξ)) : ℝ) : ℂ) := by
      intro ξ
      rw [ofReal_comp_dotProduct_mulVec, hre, him, ofReal_exp]
      simp
    simp_rw [hpt]
    rw [integral_complex_ofReal, hB2.integral_exp_neg_half_dotProduct_mulVec]
  have hAinv : A⁻¹ = ((1 / 2 : ℝ) • B⁻¹).map ofReal := by
    rw [hA]
    exact inv_map_ofReal_smul hB
  rw [h0, hAinv, gaussianKernel, ← hJ]
  have hJ' : (1 / 2 : ℂ) * (J ⬝ᵥ (((1 / 2 : ℝ) • B⁻¹).map ofReal) *ᵥ J) =
      1 / 4 * (J ⬝ᵥ B⁻¹.map ofReal *ᵥ J) := by
    have hm : (((1 / 2 : ℝ) • B⁻¹).map ofReal) = (1 / 2 : ℂ) • B⁻¹.map ofReal := by
      ext i j
      simp
    rw [hm, smul_mulVec, dotProduct_smul, smul_eq_mul]
    ring
  rw [hJ', ← inv_two_pi_pow_mul_sqrt hB, Complex.real_smul]
  push_cast
  ring

omit [DecidableEq ι] in
/-- The real part of a real bilinear form at `a + i b` is `aᵀ C a - bᵀ C b`. -/
theorem re_dotProduct_mulVec_add_I_smul (C : Matrix ι ι ℝ) (a b : ι → ℝ) :
    ((ofReal ∘ a + I • (ofReal ∘ b)) ⬝ᵥ C.map ofReal *ᵥ (ofReal ∘ a + I • (ofReal ∘ b))).re =
      a ⬝ᵥ C *ᵥ a - b ⬝ᵥ C *ᵥ b := by
  simp only [dotProduct, mulVec, Pi.add_apply, Pi.smul_apply, Function.comp_apply, map_apply,
    smul_eq_mul, re_sum, add_re, mul_re, add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im,
    zero_mul, one_mul, mul_zero, sub_zero, zero_add, add_zero, im_sum]
  simp only [Finset.mul_sum, Finset.sum_sub_distrib]

theorem norm_gaussianKernel (B : Matrix ι ι ℝ) (L : ι → ℂ) (x : ι → ℝ) :
    ‖gaussianKernel B L x‖ =
      (Real.sqrt (4 * π))⁻¹ ^ Fintype.card ι * (Real.sqrt B.det)⁻¹ *
        Real.exp (1 / 4 * ((fun i ↦ (L i).re) ⬝ᵥ B⁻¹ *ᵥ (fun i ↦ (L i).re)) -
          1 / 4 * ((x + fun i ↦ (L i).im) ⬝ᵥ B⁻¹ *ᵥ (x + fun i ↦ (L i).im))) := by
  have hL : L + I • (ofReal ∘ x) =
      ofReal ∘ (fun i ↦ (L i).re) + I • (ofReal ∘ (x + fun i ↦ (L i).im)) := by
    ext i
    apply Complex.ext <;> simp [add_comm]
  rw [gaussianKernel, norm_mul, Complex.norm_exp, norm_real, Real.norm_of_nonneg (by positivity),
    hL, show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; rfl, re_ofReal_mul,
    re_dotProduct_mulVec_add_I_smul]
  ring_nf

/-- **Gaussian decay of the kernel** in `x`: with `K = 1 + ∑ᵢⱼ |Bᵢⱼ|`,
`‖k(x)‖ ≤ C exp(-xᵀ x / (8K))`. -/
theorem norm_gaussianKernel_le (hB : B.PosDef) (L : ι → ℂ) :
    ∃ C, ∀ x : ι → ℝ, ‖gaussianKernel B L x‖ ≤
      C * Real.exp (-(x ⬝ᵥ x) / (8 * (1 + ∑ i, ∑ j, |B i j|))) := by
  set K := 1 + ∑ i, ∑ j, |B i j| with hK
  have hK0 : 0 < K := by positivity
  set b : ι → ℝ := fun i ↦ (L i).im with hb
  set a : ι → ℝ := fun i ↦ (L i).re with ha
  set c := (Real.sqrt (4 * π))⁻¹ ^ Fintype.card ι * (Real.sqrt B.det)⁻¹ with hc
  refine ⟨c * Real.exp (1 / 4 * (a ⬝ᵥ B⁻¹ *ᵥ a) + (b ⬝ᵥ b) / K / 4), fun x ↦ ?_⟩
  rw [norm_gaussianKernel, ← ha, ← hb, ← hc, mul_assoc c, ← Real.exp_add]
  gcongr
  have h1 := hB.dotProduct_div_le_dotProduct_inv_mulVec (x + b)
  rw [← hK] at h1
  have h2 : (x ⬝ᵥ x) / 2 - b ⬝ᵥ b ≤ (x + b) ⬝ᵥ (x + b) := by
    have hnn : 0 ≤ (x + (2 : ℝ) • b) ⬝ᵥ (x + (2 : ℝ) • b) := by
      rw [dotProduct]
      exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm b x] at hnn ⊢
    linarith
  have h3 : (x ⬝ᵥ x) / 2 / K - (b ⬝ᵥ b) / K ≤ (x + b) ⬝ᵥ (x + b) / K := by
    rw [← sub_div]
    exact div_le_div_of_nonneg_right h2 hK0.le
  have h4 : -(x ⬝ᵥ x) / (8 * K) = -((x ⬝ᵥ x) / 2 / K) / 4 := by
    field_simp
    ring
  rw [h4]
  linarith

/-- **The heat kernel** ([LP1, §7.2], `G₁ = 1`): for `B = ½ I` and `L = 0` the kernel is the
product of standard Gaussian densities, `∏ᵢ g₁(xᵢ)`; it is the kernel of `e^{-|E|²/2}`, the heat
sandwich of `X = 1` with `s = 1/4`. -/
theorem gaussianKernel_half_one (x : ι → ℝ) :
    gaussianKernel ((1 / 2 : ℝ) • (1 : Matrix ι ι ℝ)) 0 x =
      ((∏ i, gaussianPDFReal 0 1 (x i) : ℝ) : ℂ) := by
  set m := Fintype.card ι
  have hdet : ((1 / 2 : ℝ) • (1 : Matrix ι ι ℝ)).det = (1 / 2) ^ m := by
    rw [det_smul, det_one, mul_one]
  have hinv : ((1 / 2 : ℝ) • (1 : Matrix ι ι ℝ))⁻¹ = (2 : ℝ) • 1 := by
    refine inv_eq_left_inv ?_
    rw [smul_mul_smul_comm, mul_one]
    norm_num
  have hform : (0 + I • (ofReal ∘ x)) ⬝ᵥ ((2 : ℝ) • (1 : Matrix ι ι ℝ)).map ofReal *ᵥ
      (0 + I • (ofReal ∘ x)) = -(2 * ∑ i, ((x i : ℂ)) ^ 2) := by
    have hm : ((2 : ℝ) • (1 : Matrix ι ι ℝ)).map ofReal = (2 : ℂ) • (1 : Matrix ι ι ℂ) := by
      ext i j
      by_cases h : i = j <;> simp [h]
    have hs : ∑ i, (x i : ℂ) * (x i : ℂ) = ∑ i, (x i : ℂ) ^ 2 := by simp [sq]
    rw [hm, zero_add, smul_mulVec, one_mulVec, dotProduct_smul, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    simp only [dotProduct, Function.comp_apply]
    rw [hs]
    calc 2 * (I * (I * ∑ i, (x i : ℂ) ^ 2)) = 2 * I ^ 2 * ∑ i, (x i : ℂ) ^ 2 := by ring
      _ = -(2 * ∑ i, (x i : ℂ) ^ 2) := by rw [I_sq]; ring
  have hpow : Real.sqrt ((1 / 2 : ℝ) ^ m) = Real.sqrt (1 / 2) ^ m := by
    rw [show (1 / 2 : ℝ) ^ m = (Real.sqrt (1 / 2) ^ m) ^ 2 by
      rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)],
      Real.sqrt_sq (by positivity)]
  have hconst : (Real.sqrt (4 * π))⁻¹ ^ m * (Real.sqrt ((1 / 2 : ℝ) ^ m))⁻¹ =
      (Real.sqrt (2 * π))⁻¹ ^ m := by
    rw [hpow, ← inv_pow, ← mul_pow, ← mul_inv, ← Real.sqrt_mul (by positivity)]
    congr 3
    ring
  rw [gaussianKernel, hdet, hinv, hform, hconst]
  simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  push_cast
  rw [← Complex.exp_sum]
  congr 2
  rw [mul_neg, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- **The kernel in the parametrization of [LP1] (eq:diag-regularized-kernel)**: with
`Q_s = 2B` (`Q_s = 4sI + 2Q` for the heat sandwich with parameter `s`),
`k(x) = (2π)^{-m/2} det(Q_s)^{-1/2} exp(½ (L + i x)ᵀ Q_s⁻¹ (L + i x))`. -/
theorem gaussianKernel_half_smul {Qs : Matrix ι ι ℝ} (hQs : Qs.PosDef) (L : ι → ℂ)
    (x : ι → ℝ) :
    gaussianKernel ((1 / 2 : ℝ) • Qs) L x =
      (((Real.sqrt (2 * π))⁻¹ ^ Fintype.card ι * (Real.sqrt Qs.det)⁻¹ : ℝ) : ℂ) *
        cexp (1 / 2 * ((L + I • (ofReal ∘ x)) ⬝ᵥ Qs⁻¹.map ofReal *ᵥ (L + I • (ofReal ∘ x)))) := by
  set m := Fintype.card ι
  have hd := hQs.det_pos
  have hdet : ((1 / 2 : ℝ) • Qs).det = (1 / 2) ^ m * Qs.det := det_smul _ _
  have hinv : ((1 / 2 : ℝ) • Qs)⁻¹ = (2 : ℝ) • Qs⁻¹ := by
    refine inv_eq_left_inv ?_
    rw [smul_mul_smul_comm, nonsing_inv_mul Qs hd.ne'.isUnit]
    norm_num
  have hpow : Real.sqrt ((1 / 2 : ℝ) ^ m) = Real.sqrt (1 / 2) ^ m := by
    rw [show (1 / 2 : ℝ) ^ m = (Real.sqrt (1 / 2) ^ m) ^ 2 by
      rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)],
      Real.sqrt_sq (by positivity)]
  have hconst : (Real.sqrt (4 * π))⁻¹ ^ m * (Real.sqrt ((1 / 2) ^ m * Qs.det))⁻¹ =
      (Real.sqrt (2 * π))⁻¹ ^ m * (Real.sqrt Qs.det)⁻¹ := by
    rw [Real.sqrt_mul (x := (1 / 2 : ℝ) ^ m) (by positivity) Qs.det, hpow, mul_inv,
      ← mul_assoc, ← inv_pow, ← mul_pow, ← mul_inv,
      ← Real.sqrt_mul (x := 4 * π) (by positivity) (1 / 2)]
    congr 4
    ring
  have hmap : ((2 : ℝ) • Qs⁻¹).map ofReal = (2 : ℂ) • Qs⁻¹.map ofReal := by
    ext i j
    simp
  rw [gaussianKernel, hdet, hinv, hconst, hmap, smul_mulVec, dotProduct_smul, smul_eq_mul]
  congr 2
  ring

end Matrix
