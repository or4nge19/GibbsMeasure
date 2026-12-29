/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.Gaussian.Multivariate
public import GibbsMeasure.Mathlib.Analysis.Matrix.SimultaneousDiagonalization
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Gaussian integrals with a complex symmetric quadratic form

For a complex symmetric matrix `A : Matrix ι ι ℂ` whose real part `A.map re` is positive
definite, and `J : ι → ℂ`, this file evaluates
```
Z(A, J) = ∫ x : ι → ℝ, exp (-(1/2) xᵀ A x + J ⬝ᵥ x) dx
```
(the vector `x` enters through `ofReal ∘ x`), extending the real case
`Matrix.PosDef.integral_exp_neg_half_dotProduct_mulVec_add_dotProduct`
(`GibbsMeasure.Mathlib.Analysis.SpecialFunctions.Gaussian.Multivariate`).

## Main statements

* `Matrix.integral_cexp_neg_half_dotProduct_mulVec_add_dotProduct`:
  `Z(A, J) = Z(A, 0) · exp ((1/2) Jᵀ A⁻¹ J)`. The ratio has no branch ambiguity.
* `Matrix.integral_cexp_neg_half_dotProduct_mulVec_sq`: `Z(A, 0)² = (2π)ⁿ / det A`;
  `Matrix.norm_integral_cexp_neg_half_dotProduct_mulVec`: `‖Z(A, 0)‖ = √((2π)ⁿ / ‖det A‖)`;
  `Matrix.integral_cexp_neg_half_dotProduct_mulVec_ne_zero`.
* `Matrix.integral_cexp_neg_half_dotProduct_mulVec_eq_prod_roots`: the branch,
  `Z(A, 0) = (det re A)^{-1/2} ∏_κ (2π / (1 + i κ))^{1/2}` over the (real) roots `κ` of the
  characteristic polynomial of `(re A)⁻¹ (im A)`, principal square roots.
* `Matrix.integral_cexp_neg_half_dotProduct_mulVec_add_dotProduct_eq_of_transpose_mul_mul`: the
  same in any coordinates `P` with `Pᵀ (re A) P = 1`, `Pᵀ (im A) P = diagonal d`.
* `Matrix.integrable_cexp_neg_half_dotProduct_mulVec_add_dotProduct`;
  `Matrix.norm_cexp_neg_half_ofReal_comp_dotProduct_mulVec`: the modulus of the integrand is the
  real Gaussian weight of `re A`.
* Determinants: `Matrix.isUnit_det_of_isSymm_of_posDef_map_re`;
  `Matrix.det_map_re_le_norm_det`: `det (re A) ≤ ‖det A‖`;
  `Matrix.norm_det_le_det_map_re_mul_exp`:
  `‖det A‖ ≤ det (re A) · exp ((1/2) tr (((re A)⁻¹ im A)²))`. With
  `Matrix.norm_integral_cexp_neg_half_dotProduct_mulVec` these bound the determinant ratio
  `‖Z(re A, 0)‖ / ‖Z(A, 0)‖ = (‖det A‖ / det (re A))^{1/2}` between `1` and
  `exp ((1/4) tr (((re A)⁻¹ im A)²))`.
* `Matrix.integral_comp_mulVec`: `∫ f (P y) dy = |det P|⁻¹ ∫ f`.

## Proof

`re A` positive definite and `im A` symmetric are simultaneously congruent to `1` and a diagonal
matrix (`Matrix.PosDef.exists_transpose_mul_mul_eq_one_and_diagonal`), so a real linear change of
variables `x = P y` turns the form into `∑ⱼ (1 + i dⱼ) yⱼ²`. The integral then factors into
one-dimensional Gaussians with complex parameters (`GaussianFourier.integral_cexp_neg_sum_mul_add`,
which handles the complex linear term by a contour shift). No analytic continuation in `A` is used.

Searched: Mathlib at the pin (`Gaussian/FourierTransform.lean` has `∑ bᵢ vᵢ²` with diagonal
complex `b` only; `Gaussian/Multivariate.lean` is the real measure), open Mathlib PRs ("complex
Gaussian integral", "multivariate Gaussian"), balaban-lean `Gaussian/Integral.lean`
(`integral_cexp_quadratic_form`: real positive definite `A`, complex `J`, a special case here).
-/

@[expose] public section

open MeasureTheory Complex Matrix
open scoped Real

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Linear change of variables on `ι → ℝ`.** For an invertible real matrix `P`,
`∫ f (P y) dy = |det P|⁻¹ ∫ f(x) dx`. -/
theorem integral_comp_mulVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Matrix ι ι ℝ} (hP : P.det ≠ 0) (f : (ι → ℝ) → E) :
    ∫ y, f (P *ᵥ y) = |P.det|⁻¹ • ∫ x, f x := by
  have hinj : Function.Injective (Matrix.toLin' P) :=
    (Matrix.mulVec_injective_iff_isUnit (A := P)).mpr ((isUnit_iff_isUnit_det P).mpr hP.isUnit)
  have hemb : MeasurableEmbedding (Matrix.toLin' P) :=
    ((Matrix.toLin' P).isClosedEmbedding_of_injective
      (LinearMap.ker_eq_bot.mpr hinj)).measurableEmbedding
  have h := hemb.integral_map (μ := volume) f
  rw [Real.map_matrix_volume_pi_eq_smul_volume_pi hP, integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_inv] at h
  rw [h]
  simp only [Matrix.toLin'_apply]

omit [DecidableEq ι] in
/-- The quadratic form of a complex matrix at a real vector, in terms of its real and imaginary
parts. -/
theorem ofReal_comp_dotProduct_mulVec (A : Matrix ι ι ℂ) (x : ι → ℝ) :
    (ofReal ∘ x) ⬝ᵥ A *ᵥ (ofReal ∘ x) =
      ((x ⬝ᵥ A.map re *ᵥ x : ℝ) : ℂ) + ((x ⬝ᵥ A.map im *ᵥ x : ℝ) : ℂ) * I := by
  apply Complex.ext <;> simp [dotProduct, mulVec, Finset.mul_sum, mul_comm, mul_left_comm]

omit [DecidableEq ι] in
/-- The modulus of the complex Gaussian weight at a real vector is the real Gaussian weight of
the real part of the form. -/
theorem norm_cexp_neg_half_ofReal_comp_dotProduct_mulVec (A : Matrix ι ι ℂ) (x : ι → ℝ) :
    ‖cexp (-(1 / 2) * ((ofReal ∘ x) ⬝ᵥ A *ᵥ (ofReal ∘ x)))‖ =
      Real.exp (-(1 / 2) * (x ⬝ᵥ A.map re *ᵥ x)) := by
  rw [Complex.norm_exp, ofReal_comp_dotProduct_mulVec]
  congr 1
  simp

omit [DecidableEq ι] in
/-- Congruence by a real matrix commutes with taking real parts. -/
theorem map_re_transpose_map_ofReal_mul_mul (A : Matrix ι ι ℂ) (P : Matrix ι ι ℝ) :
    ((P.map ofReal)ᵀ * A * P.map ofReal).map re = Pᵀ * A.map re * P := by
  ext i j
  simp [Matrix.mul_apply, Complex.re_sum, Finset.sum_mul]

omit [DecidableEq ι] in
/-- Congruence by a real matrix commutes with taking imaginary parts. -/
theorem map_im_transpose_map_ofReal_mul_mul (A : Matrix ι ι ℂ) (P : Matrix ι ι ℝ) :
    ((P.map ofReal)ᵀ * A * P.map ofReal).map im = Pᵀ * A.map im * P := by
  ext i j
  simp [Matrix.mul_apply, Complex.im_sum, Finset.sum_mul]

/-- If `P` diagonalizes the real and imaginary parts of `A` by congruence, `Pᵀ (re A) P = 1` and
`Pᵀ (im A) P = diagonal d`, then `Pᵀ A P = diagonal (1 + d i)`. -/
theorem transpose_map_ofReal_mul_mul_eq_diagonal {A : Matrix ι ι ℂ} {P : Matrix ι ι ℝ}
    {d : ι → ℝ} (h1 : Pᵀ * A.map re * P = 1) (h2 : Pᵀ * A.map im * P = diagonal d) :
    (P.map ofReal)ᵀ * A * P.map ofReal = diagonal fun j ↦ 1 + d j * I := by
  ext i j
  apply Complex.ext
  · have := congrFun (congrFun (map_re_transpose_map_ofReal_mul_mul A P) i) j
    simp only [map_apply] at this
    rw [this, h1]
    by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
  · have := congrFun (congrFun (map_im_transpose_map_ofReal_mul_mul A P) i) j
    simp only [map_apply] at this
    rw [this, h2]
    by_cases hij : i = j <;> simp [hij]

/-- The determinant of a real matrix viewed as a complex matrix. -/
theorem det_map_ofReal (P : Matrix ι ι ℝ) : (P.map ofReal).det = (P.det : ℂ) :=
  (RingHom.map_det ofRealHom P).symm

omit [DecidableEq ι] in
/-- Congruence by a real matrix, on quadratic forms: `(P v)ᵀ A (P v) = vᵀ (Pᵀ A P) v`. -/
theorem map_ofReal_mulVec_dotProduct_mulVec (A : Matrix ι ι ℂ) (P : Matrix ι ι ℝ)
    (v : ι → ℂ) :
    (P.map ofReal *ᵥ v) ⬝ᵥ A *ᵥ (P.map ofReal *ᵥ v) =
      v ⬝ᵥ ((P.map ofReal)ᵀ * A * P.map ofReal) *ᵥ v := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec v, vecMul_transpose]

/-- Under the hypotheses of `transpose_map_ofReal_mul_mul_eq_diagonal`,
`A⁻¹ = P diagonal ((1 + d i)⁻¹) Pᵀ`. -/
theorem inv_eq_map_ofReal_mul_diagonal_mul_transpose {A : Matrix ι ι ℂ} {P : Matrix ι ι ℝ}
    {d : ι → ℝ} (h1 : Pᵀ * A.map re * P = 1) (h2 : Pᵀ * A.map im * P = diagonal d) :
    A⁻¹ = P.map ofReal * diagonal (fun j ↦ (1 + d j * I)⁻¹) * (P.map ofReal)ᵀ := by
  have hD := transpose_map_ofReal_mul_mul_eq_diagonal h1 h2
  have hPu : IsUnit (P.map ofReal).det := by
    rw [det_map_ofReal]
    exact (isUnit_det_of_transpose_mul_mul_eq_one h1).map ofRealHom
  have hw : ∀ j, (1 + (d j : ℂ) * I) ≠ 0 := fun j h ↦ by
    simpa using congrArg re h
  have hPA : (P.map ofReal)ᵀ * A = (diagonal fun j ↦ 1 + d j * I) * (P.map ofReal)⁻¹ := by
    rw [← hD, mul_nonsing_inv_cancel_right _ _ hPu]
  refine inv_eq_left_inv ?_
  rw [Matrix.mul_assoc, hPA, ← Matrix.mul_assoc, Matrix.mul_assoc (P.map ofReal),
    diagonal_mul_diagonal, show (fun j ↦ (1 + (d j : ℂ) * I)⁻¹ * (1 + d j * I)) = fun _ ↦ 1 from
      funext fun j ↦ inv_mul_cancel₀ (hw j), diagonal_one, Matrix.mul_one,
    mul_nonsing_inv _ hPu]

/-- **The complex Gaussian integral in diagonalizing coordinates.** Let `A` be a complex matrix
and `P` a real matrix with `Pᵀ (re A) P = 1` and `Pᵀ (im A) P = diagonal d`. Then for every
`J : ι → ℂ`,
`∫ exp (-(1/2) xᵀ A x + J ⬝ᵥ x) dx = |det P| ∏ⱼ (2π / (1 + i dⱼ))^{1/2} exp ((1/2) Jᵀ A⁻¹ J)`,
with the principal branch of each square root (`Re (1 + i dⱼ) = 1 > 0`). -/
theorem integral_cexp_neg_half_dotProduct_mulVec_add_dotProduct_eq_of_transpose_mul_mul
    {A : Matrix ι ι ℂ} {P : Matrix ι ι ℝ} {d : ι → ℝ} (h1 : Pᵀ * A.map re * P = 1)
    (h2 : Pᵀ * A.map im * P = diagonal d) (J : ι → ℂ) :
    ∫ x : ι → ℝ, cexp (-(1 / 2) * ((ofReal ∘ x) ⬝ᵥ A *ᵥ (ofReal ∘ x)) + J ⬝ᵥ (ofReal ∘ x)) =
      |P.det| * (∏ j, (2 * π / (1 + d j * I)) ^ (1 / 2 : ℂ)) *
        cexp ((1 / 2) * (J ⬝ᵥ A⁻¹ *ᵥ J)) := by
  have hPdet : P.det ≠ 0 := (isUnit_det_of_transpose_mul_mul_eq_one h1).ne_zero
  have hD := transpose_map_ofReal_mul_mul_eq_diagonal h1 h2
  set c : ι → ℂ := J ᵥ* P.map ofReal with hc
  set b : ι → ℂ := fun j ↦ (1 + d j * I) / 2 with hb
  have hbre : ∀ j, 0 < (b j).re := fun j ↦ by simp [hb]
  -- the integrand in the new coordinates
  have hcomp : ∀ y : ι → ℝ, ofReal ∘ (P *ᵥ y) = P.map ofReal *ᵥ (ofReal ∘ y) := fun y ↦ by
    funext i
    simp [mulVec, dotProduct]
  have hquad : ∀ y : ι → ℝ, -(1 / 2) * ((ofReal ∘ (P *ᵥ y)) ⬝ᵥ A *ᵥ (ofReal ∘ (P *ᵥ y))) +
      J ⬝ᵥ (ofReal ∘ (P *ᵥ y)) = -∑ j, b j * (y j : ℂ) ^ 2 + ∑ j, c j * y j := fun y ↦ by
    rw [hcomp, map_ofReal_mulVec_dotProduct_mulVec, hD, dotProduct_mulVec J, ← hc]
    simp only [dotProduct, mulVec_diagonal, Function.comp_apply, Finset.mul_sum, hb,
      ← Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hchange : ∫ x : ι → ℝ,
      cexp (-(1 / 2) * ((ofReal ∘ x) ⬝ᵥ A *ᵥ (ofReal ∘ x)) + J ⬝ᵥ (ofReal ∘ x)) =
        ((|P.det| : ℝ) : ℂ) * ∫ y : ι → ℝ, cexp (-∑ j, b j * (y j : ℂ) ^ 2 + ∑ j, c j * y j) := by
    have h := integral_comp_mulVec hPdet fun x : ι → ℝ ↦
      cexp (-(1 / 2) * ((ofReal ∘ x) ⬝ᵥ A *ᵥ (ofReal ∘ x)) + J ⬝ᵥ (ofReal ∘ x))
    simp only [hquad] at h
    rw [h, Complex.real_smul, ← mul_assoc, ← ofReal_mul,
      mul_inv_cancel₀ (abs_pos.mpr hPdet).ne', ofReal_one, one_mul]
  have hw : ∀ j, (1 + (d j : ℂ) * I) ≠ 0 := fun j h ↦ by
    simpa using congrArg re h
  have hsum : ∑ j, c j ^ 2 / (4 * b j) = (1 / 2) * (J ⬝ᵥ A⁻¹ *ᵥ J) := by
    rw [inv_eq_map_ofReal_mul_diagonal_mul_transpose h1 h2, ← mulVec_mulVec, ← mulVec_mulVec,
      dotProduct_mulVec J, mulVec_transpose, ← hc]
    simp only [dotProduct, mulVec_diagonal, Finset.mul_sum, hb]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    field_simp [hw j]
    ring
  rw [hchange, GaussianFourier.integral_cexp_neg_sum_mul_add hbre c, Finset.prod_mul_distrib,
    ← Complex.exp_sum, hsum]
  have hpi : ∀ j, (π : ℂ) / b j = 2 * π / (1 + d j * I) := fun j ↦ by
    simp only [hb]
    field_simp [hw j]
  simp only [hpi]
  ring

/-- Under the hypotheses of `transpose_map_ofReal_mul_mul_eq_diagonal`,
`(det P)² det A = ∏ⱼ (1 + i dⱼ)`. -/
theorem det_sq_mul_det_eq_prod {A : Matrix ι ι ℂ} {P : Matrix ι ι ℝ} {d : ι → ℝ}
    (h1 : Pᵀ * A.map re * P = 1) (h2 : Pᵀ * A.map im * P = diagonal d) :
    (P.det : ℂ) ^ 2 * A.det = ∏ j, (1 + d j * I) := by
  have h := congrArg det (transpose_map_ofReal_mul_mul_eq_diagonal h1 h2)
  rw [det_mul, det_mul, det_transpose, det_map_ofReal, det_diagonal] at h
  rw [← h]
  ring

/-- The complex symmetric matrices with positive definite real part are simultaneously
diagonalizable in the sense of `transpose_map_ofReal_mul_mul_eq_diagonal`. -/
theorem exists_transpose_mul_map_re_mul_eq_one {A : Matrix ι ι ℂ} (hA : A.IsSymm)
    (hre : (A.map re).PosDef) :
    ∃ (P : Matrix ι ι ℝ) (d : ι → ℝ), Pᵀ * A.map re * P = 1 ∧ Pᵀ * A.map im * P = diagonal d :=
  hre.exists_transpose_mul_mul_eq_one_and_diagonal (by
    rw [IsSymm, ← transpose_map, hA.eq])

variable {A : Matrix ι ι ℂ}

/-- A complex symmetric matrix with positive definite real part is invertible. -/
theorem isUnit_det_of_isSymm_of_posDef_map_re (hA : A.IsSymm) (hre : (A.map re).PosDef) :
    IsUnit A.det := by
  obtain ⟨P, d, h1, h2⟩ := exists_transpose_mul_map_re_mul_eq_one hA hre
  have h := det_sq_mul_det_eq_prod h1 h2
  have hw : ∏ j, (1 + (d j : ℂ) * I) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ h ↦ by simpa using congrArg re h
  refine isUnit_iff_ne_zero.mpr fun h0 ↦ hw ?_
  rw [← h, h0, mul_zero]

/-- **The complex Gaussian integral with a linear term.** For a complex symmetric `A` with
positive definite real part and `J : ι → ℂ`,
`∫ exp (-(1/2) xᵀ A x + J ⬝ᵥ x) dx = (∫ exp (-(1/2) xᵀ A x) dx) · exp ((1/2) Jᵀ A⁻¹ J)`.
The normalized value `exp ((1/2) Jᵀ A⁻¹ J)` has no branch ambiguity. -/
theorem integral_cexp_neg_half_dotProduct_mulVec_add_dotProduct (hA : A.IsSymm)
    (hre : (A.map re).PosDef) (J : ι → ℂ) :
    ∫ x : ι → ℝ, cexp (-(1 / 2) * ((ofReal ∘ x) ⬝ᵥ A *ᵥ (ofReal ∘ x)) + J ⬝ᵥ (ofReal ∘ x)) =
      (∫ x : ι → ℝ, cexp (-(1 / 2) * ((ofReal ∘ x) ⬝ᵥ A *ᵥ (ofReal ∘ x)))) *
        cexp ((1 / 2) * (J ⬝ᵥ A⁻¹ *ᵥ J)) := by
  obtain ⟨P, d, h1, h2⟩ := exists_transpose_mul_map_re_mul_eq_one hA hre
  have h0 := integral_cexp_neg_half_dotProduct_mulVec_add_dotProduct_eq_of_transpose_mul_mul h1
    h2 0
  simp only [zero_dotProduct, add_zero, mul_zero, Complex.exp_zero, mul_one] at h0
  rw [integral_cexp_neg_half_dotProduct_mulVec_add_dotProduct_eq_of_transpose_mul_mul h1 h2 J, h0]

/-- **The square of the complex Gaussian integral.** For a complex symmetric `A` with positive
definite real part, `(∫ exp (-(1/2) xᵀ A x) dx)² = (2π)ⁿ / det A`: the integral is one of the two
square roots of `(2π)ⁿ / det A`, the one obtained by continuity from the positive definite real
matrices (`integral_cexp_neg_half_dotProduct_mulVec_add_dotProduct_eq_of_transpose_mul_mul`
gives it explicitly). -/
theorem integral_cexp_neg_half_dotProduct_mulVec_sq (hA : A.IsSymm) (hre : (A.map re).PosDef) :
    (∫ x : ι → ℝ, cexp (-(1 / 2) * ((ofReal ∘ x) ⬝ᵥ A *ᵥ (ofReal ∘ x)))) ^ 2 =
      (2 * π) ^ Fintype.card ι / A.det := by
  obtain ⟨P, d, h1, h2⟩ := exists_transpose_mul_map_re_mul_eq_one hA hre
  have h0 := integral_cexp_neg_half_dotProduct_mulVec_add_dotProduct_eq_of_transpose_mul_mul h1
    h2 0
  simp only [zero_dotProduct, add_zero, mul_zero, Complex.exp_zero, mul_one] at h0
  have hdet := det_sq_mul_det_eq_prod h1 h2
  have hAu := isUnit_det_of_isSymm_of_posDef_map_re hA hre
  have hPdet : (P.det : ℂ) ≠ 0 := by
    exact_mod_cast (isUnit_det_of_transpose_mul_mul_eq_one h1).ne_zero
  have hw : ∀ j, (1 + (d j : ℂ) * I) ≠ 0 := fun j h ↦ by simpa using congrArg re h
  rw [h0, mul_pow, ← Finset.prod_pow]
  have hroot : ∀ j, ((2 * π / (1 + d j * I)) ^ (1 / 2 : ℂ)) ^ 2 = 2 * π / (1 + (d j : ℂ) * I) :=
    fun j ↦ by rw [one_div]; exact cpow_ofNat_inv_pow _ 2
  simp only [hroot]
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, ← hdet]
  have habs : ((|P.det| : ℝ) : ℂ) ^ 2 = (P.det : ℂ) ^ 2 := by
    rw [← ofReal_pow, sq_abs, ofReal_pow]
  rw [habs]
  field_simp [hAu.ne_zero]

omit [DecidableEq ι] in
/-- The complex Gaussian integral does not vanish. -/
theorem integral_cexp_neg_half_dotProduct_mulVec_ne_zero (hA : A.IsSymm)
    (hre : (A.map re).PosDef) :
    ∫ x : ι → ℝ, cexp (-(1 / 2) * ((ofReal ∘ x) ⬝ᵥ A *ᵥ (ofReal ∘ x))) ≠ 0 := by
  classical
  intro h
  have := integral_cexp_neg_half_dotProduct_mulVec_sq hA hre
  rw [h, zero_pow two_ne_zero, eq_comm, div_eq_zero_iff] at this
  rcases this with h' | h'
  · exact pow_ne_zero _ (by exact_mod_cast Real.two_pi_pos.ne' : (2 * π : ℂ) ≠ 0) h'
  · exact (isUnit_det_of_isSymm_of_posDef_map_re hA hre).ne_zero h'

/-- **The modulus of the complex Gaussian integral.** For a complex symmetric `A` with positive
definite real part, `‖∫ exp (-(1/2) xᵀ A x) dx‖ = √((2π)ⁿ / ‖det A‖)`. -/
theorem norm_integral_cexp_neg_half_dotProduct_mulVec (hA : A.IsSymm)
    (hre : (A.map re).PosDef) :
    ‖∫ x : ι → ℝ, cexp (-(1 / 2) * ((ofReal ∘ x) ⬝ᵥ A *ᵥ (ofReal ∘ x)))‖ =
      Real.sqrt ((2 * π) ^ Fintype.card ι / ‖A.det‖) := by
  have h := congrArg norm (integral_cexp_neg_half_dotProduct_mulVec_sq hA hre)
  rw [norm_pow, norm_div, norm_pow, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le] at h
  rw [← h, Real.sqrt_sq (norm_nonneg _)]

omit [DecidableEq ι] in
/-- The complex Gaussian integrand with a linear term is integrable. -/
theorem integrable_cexp_neg_half_dotProduct_mulVec_add_dotProduct (hre : (A.map re).PosDef)
    (J : ι → ℂ) :
    Integrable fun x : ι → ℝ ↦
      cexp (-(1 / 2) * ((ofReal ∘ x) ⬝ᵥ A *ᵥ (ofReal ∘ x)) + J ⬝ᵥ (ofReal ∘ x)) := by
  refine (hre.integrable_exp_neg_half_dotProduct_mulVec_add_dotProduct (re ∘ J)).mono'
    (by fun_prop) (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Complex.norm_exp, add_re, ofReal_comp_dotProduct_mulVec]
  apply le_of_eq
  congr 1
  simp [dotProduct, mul_comm]

/-- Under the hypotheses of `transpose_map_ofReal_mul_mul_eq_diagonal`, `(re A)⁻¹ = P Pᵀ`. -/
theorem inv_map_re_eq_mul_transpose {A : Matrix ι ι ℂ} {P : Matrix ι ι ℝ}
    (h1 : Pᵀ * A.map re * P = 1) : (A.map re)⁻¹ = P * Pᵀ := by
  have hPu := isUnit_det_of_transpose_mul_mul_eq_one h1
  refine inv_eq_left_inv ?_
  have h : P * Pᵀ * A.map re * P = P := by
    rw [Matrix.mul_assoc P Pᵀ, Matrix.mul_assoc P, h1, Matrix.mul_one]
  rw [← mul_nonsing_inv_cancel_right _ (P * Pᵀ * A.map re) hPu, h, mul_nonsing_inv _ hPu]

/-- Under the hypotheses of `transpose_map_ofReal_mul_mul_eq_diagonal`,
`∑ⱼ dⱼ² = tr (((re A)⁻¹ im A)²)`. -/
theorem sum_sq_eq_trace_inv_map_re_mul_map_im_sq {A : Matrix ι ι ℂ} {P : Matrix ι ι ℝ}
    {d : ι → ℝ} (h1 : Pᵀ * A.map re * P = 1) (h2 : Pᵀ * A.map im * P = diagonal d) :
    ∑ j, d j ^ 2 = (((A.map re)⁻¹ * A.map im) ^ 2).trace := by
  rw [inv_map_re_eq_mul_transpose h1, sq]
  have h : P * Pᵀ * A.map im * (P * Pᵀ * A.map im) =
      P * ((Pᵀ * A.map im * P) * (Pᵀ * A.map im)) := by
    simp only [Matrix.mul_assoc]
  rw [h, trace_mul_comm, Matrix.mul_assoc, h2, diagonal_mul_diagonal, trace_diagonal]
  simp [sq]

/-- **The real part bounds the determinant from below:** `det (re A) ≤ ‖det A‖` for a complex
symmetric `A` with positive definite real part. -/
theorem det_map_re_le_norm_det (hA : A.IsSymm) (hre : (A.map re).PosDef) :
    (A.map re).det ≤ ‖A.det‖ := by
  obtain ⟨P, d, h1, h2⟩ := exists_transpose_mul_map_re_mul_eq_one hA hre
  have hdet := congrArg norm (det_sq_mul_det_eq_prod h1 h2)
  have hB := congrArg det h1
  rw [det_mul, det_mul, det_transpose, det_one] at hB
  have hP : 0 < P.det ^ 2 := by
    positivity [(isUnit_det_of_transpose_mul_mul_eq_one h1).ne_zero]
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, norm_prod] at hdet
  have hprod : 1 ≤ ∏ j, ‖1 + (d j : ℂ) * I‖ := by
    calc (1 : ℝ) = ∏ _j : ι, (1 : ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun j _ ↦ by
        rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by simp, norm_add_mul_I]
        exact Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg (d j)])
  have : P.det ^ 2 * (A.map re).det ≤ P.det ^ 2 * ‖A.det‖ := by
    rw [hdet, show P.det ^ 2 * (A.map re).det = 1 by rw [← hB]; ring]
    exact hprod
  exact le_of_mul_le_mul_left this hP

/-- **The imaginary part controls the determinant from above:**
`‖det A‖ ≤ det (re A) · exp ((1/2) tr (((re A)⁻¹ im A)²))` for a complex symmetric `A` with
positive definite real part. -/
theorem norm_det_le_det_map_re_mul_exp (hA : A.IsSymm) (hre : (A.map re).PosDef) :
    ‖A.det‖ ≤
      (A.map re).det * Real.exp ((1 / 2) * (((A.map re)⁻¹ * A.map im) ^ 2).trace) := by
  obtain ⟨P, d, h1, h2⟩ := exists_transpose_mul_map_re_mul_eq_one hA hre
  have hdet := congrArg norm (det_sq_mul_det_eq_prod h1 h2)
  have hB := congrArg det h1
  rw [det_mul, det_mul, det_transpose, det_one] at hB
  have hP : 0 < P.det ^ 2 := by
    positivity [(isUnit_det_of_transpose_mul_mul_eq_one h1).ne_zero]
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, norm_prod] at hdet
  rw [← sum_sq_eq_trace_inv_map_re_mul_map_im_sq h1 h2, Finset.mul_sum, Real.exp_sum]
  have hprod : ∏ j, ‖1 + (d j : ℂ) * I‖ ≤ ∏ j, Real.exp (1 / 2 * d j ^ 2) := by
    refine Finset.prod_le_prod₀ (fun j _ ↦ norm_nonneg _) fun j _ ↦ ?_
    rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by simp, norm_add_mul_I, Real.sqrt_le_left
      (Real.exp_pos _).le, ← Real.exp_nat_mul]
    have := Real.add_one_le_exp (d j ^ 2)
    rw [show ((2 : ℕ) : ℝ) * (1 / 2 * d j ^ 2) = d j ^ 2 by push_cast; ring]
    linarith
  refine le_of_mul_le_mul_left ?_ hP
  rw [hdet, show P.det ^ 2 * ((A.map re).det * ∏ j, Real.exp (1 / 2 * d j ^ 2)) =
    (P.det ^ 2 * (A.map re).det) * ∏ j, Real.exp (1 / 2 * d j ^ 2) by ring,
    show P.det ^ 2 * (A.map re).det = 1 by rw [← hB]; ring, one_mul]
  exact hprod

/-- Under the hypotheses of `transpose_map_ofReal_mul_mul_eq_diagonal`, the characteristic
polynomial of `(re A)⁻¹ (im A)` has the roots `dⱼ`: these are the eigenvalues of the pencil
`(re A, im A)`, independent of `P`. -/
theorem roots_charpoly_inv_map_re_mul_map_im {A : Matrix ι ι ℂ} {P : Matrix ι ι ℝ}
    {d : ι → ℝ} (h1 : Pᵀ * A.map re * P = 1) (h2 : Pᵀ * A.map im * P = diagonal d) :
    ((A.map re)⁻¹ * A.map im).charpoly.roots = Finset.univ.val.map d := by
  have hPu : IsUnit P := (isUnit_iff_isUnit_det P).mpr (isUnit_det_of_transpose_mul_mul_eq_one h1)
  have hconj : (A.map re)⁻¹ * A.map im = hPu.unit.val * diagonal d * hPu.unit.val⁻¹ := by
    rw [IsUnit.unit_spec, inv_map_re_eq_mul_transpose h1, ← h2]
    simp only [Matrix.mul_assoc]
    rw [mul_nonsing_inv _ ((isUnit_iff_isUnit_det P).mp hPu), Matrix.mul_one]
  rw [hconj, charpoly_units_conj, charpoly_diagonal, Finset.prod_eq_multiset_prod,
    show (fun i ↦ Polynomial.X - Polynomial.C (d i)) =
      (fun a ↦ Polynomial.X - Polynomial.C a) ∘ d from rfl,
    ← Multiset.map_map, Polynomial.roots_multiset_prod_X_sub_C]

/-- **The complex Gaussian integral, with its branch.** For a complex symmetric `A` with positive
definite real part, the characteristic polynomial of `(re A)⁻¹ (im A)` splits over `ℝ` with roots
`κ` (the eigenvalues of the pencil `(re A, im A)`), and
`∫ exp (-(1/2) xᵀ A x) dx = (det re A)^{-1/2} ∏_κ (2π / (1 + i κ))^{1/2}`
with the principal branch of each square root. -/
theorem integral_cexp_neg_half_dotProduct_mulVec_eq_prod_roots (hA : A.IsSymm)
    (hre : (A.map re).PosDef) :
    ∫ x : ι → ℝ, cexp (-(1 / 2) * ((ofReal ∘ x) ⬝ᵥ A *ᵥ (ofReal ∘ x))) =
      ((Real.sqrt (A.map re).det)⁻¹ : ℝ) *
        ((((A.map re)⁻¹ * A.map im).charpoly.roots.map
          fun κ : ℝ ↦ (2 * π / (1 + κ * I)) ^ (1 / 2 : ℂ)).prod) := by
  obtain ⟨P, d, h1, h2⟩ := exists_transpose_mul_map_re_mul_eq_one hA hre
  have h0 := integral_cexp_neg_half_dotProduct_mulVec_add_dotProduct_eq_of_transpose_mul_mul h1
    h2 0
  simp only [zero_dotProduct, add_zero, mul_zero, Complex.exp_zero, mul_one] at h0
  rw [h0, roots_charpoly_inv_map_re_mul_map_im h1 h2, Multiset.map_map]
  have hB := congrArg det h1
  rw [det_mul, det_mul, det_transpose, det_one] at hB
  have habs : |P.det| = (Real.sqrt (A.map re).det)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg _),
      show P.det ^ 2 * (A.map re).det = 1 by rw [← hB]; ring, Real.sqrt_one]
  rw [habs]
  rfl

end Matrix
