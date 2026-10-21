/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.PoissonSummation.EuclideanSpace
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

/-!
# Gaussians with a positive definite quadratic form; the multivariate theta inversion

For a real positive definite matrix `A` and `z : ι → ℂ`, write
`G_{A,z}(x) = exp (-π xᵀ A x + 2π zᵀ x)`. Diagonalizing `A` by its eigenvector basis reduces the
Gaussian integral to Mathlib's product formula `GaussianFourier.integral_cexp_neg_sum_mul_add`:

  `∫ G_{A,z} = (det A)^{-1/2} exp (π zᵀ A⁻¹ z)`   (`Matrix.PosDef.integral_cexp_neg_quadratic`).

The Fourier transform of `G_{A,w}` at `ξ` is the integral of `G_{A, w - iξ}`, and both decay
faster than any power, so Poisson summation on `ℝ^ι`
(`EuclideanSpace.tsum_eq_tsum_fourier_of_rpow_decay`) gives the **theta inversion formula**

  `∑' n, exp (-π nᵀ A n + 2π wᵀ n) = (det A)^{-1/2} ∑' k, exp (π (w - ik)ᵀ A⁻¹ (w - ik))`

(`Matrix.PosDef.tsum_cexp_neg_quadratic`), the multidimensional form of Mathlib's
`Complex.tsum_exp_neg_quadratic`. The statement is that of `tsum_cexp_neg_quadratic_pi` in
Armstrong–Loher's formalization of Fröhlich–Spencer (`FroehlichSpencer/FS82/Poisson`), there
proved by a Schur-complement recursion on the dimension; here it is a corollary of the general
Poisson summation formula.
-/

@[expose] public section

noncomputable section

open Complex Matrix Filter Asymptotics MeasureTheory
open scoped Real FourierTransform InnerProductSpace

namespace Matrix.PosDef

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}

/-- The orthogonal matrix `U` of eigenvectors of a real symmetric `A`, with `A = U D Uᵀ`. -/
theorem eq_eigenvectorUnitary_mul_diagonal_mul_transpose (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix ι ι ℝ) * diagonal hA.eigenvalues *
      (hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ := by
  conv_lhs => rw [hA.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial]
  rfl

theorem transpose_eigenvectorUnitary_mul_self (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ * (hA.eigenvectorUnitary : Matrix ι ι ℝ) = 1 := by
  rw [← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose,
    Unitary.coe_star_mul_self]

theorem eigenvectorUnitary_mul_transpose_self (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix ι ι ℝ) * (hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ = 1 := by
  rw [← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose,
    Unitary.mul_star_self_of_mem (hA.eigenvectorUnitary).2]

section Diagonalization

variable (hA : A.IsHermitian)

/-- In the eigenvector coordinates `x = U y`, `xᵀ A x = ∑ₖ λₖ yₖ²`. -/
theorem dotProduct_mulVec_eigenvectorUnitary_mulVec (y : ι → ℝ) :
    ((hA.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ y) ⬝ᵥ
        (A *ᵥ ((hA.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ y)) =
      ∑ k, hA.eigenvalues k * y k ^ 2 := by
  set U : Matrix ι ι ℝ := (hA.eigenvectorUnitary : Matrix ι ι ℝ)
  have hAU : A *ᵥ (U *ᵥ y) = U *ᵥ (diagonal hA.eigenvalues *ᵥ y) := by
    conv_lhs => rw [eq_eigenvectorUnitary_mul_diagonal_mul_transpose hA]
    rw [mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
      transpose_eigenvectorUnitary_mul_self hA, Matrix.mul_one, ← mulVec_mulVec]
  rw [hAU, dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul,
    transpose_eigenvectorUnitary_mul_self hA, vecMul_one]
  simp only [dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

theorem inv_eq_eigenvectorUnitary_mul_diagonal_mul_transpose (hA' : A.PosDef) :
    A⁻¹ = (hA.eigenvectorUnitary : Matrix ι ι ℝ) * diagonal (hA.eigenvalues)⁻¹ *
      (hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ := by
  set U : Matrix ι ι ℝ := (hA.eigenvectorUnitary : Matrix ι ι ℝ)
  refine inv_eq_right_inv ?_
  rw [show A * (U * diagonal hA.eigenvalues⁻¹ * Uᵀ) =
      U * diagonal hA.eigenvalues * Uᵀ * (U * diagonal hA.eigenvalues⁻¹ * Uᵀ) from
    congrArg (· * (U * diagonal hA.eigenvalues⁻¹ * Uᵀ))
      (eq_eigenvectorUnitary_mul_diagonal_mul_transpose hA)]
  have h : ∀ k, hA.eigenvalues k * (hA.eigenvalues)⁻¹ k = 1 := fun k ↦
    mul_inv_cancel₀ (hA'.eigenvalues_pos k).ne'
  calc U * diagonal hA.eigenvalues * Uᵀ * (U * diagonal hA.eigenvalues⁻¹ * Uᵀ)
      = U * (diagonal hA.eigenvalues * (Uᵀ * U) * diagonal hA.eigenvalues⁻¹) * Uᵀ := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [transpose_eigenvectorUnitary_mul_self hA, Matrix.mul_one, diagonal_mul_diagonal,
          show (fun k ↦ hA.eigenvalues k * hA.eigenvalues⁻¹ k) = fun _ ↦ 1 from funext h,
          diagonal_one, Matrix.mul_one, eigenvectorUnitary_mul_transpose_self hA]

/-- In the eigenvector coordinates, a linear form `∑ⱼ zⱼ xⱼ` becomes `∑ₖ cₖ yₖ`,
`cₖ = ∑ⱼ Uⱼₖ zⱼ`. -/
theorem sum_mul_eigenvectorUnitary_mulVec (z : ι → ℂ) (y : ι → ℝ) :
    ∑ j, z j * (((hA.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ y) j : ℂ) =
      ∑ k, (∑ j, ((hA.eigenvectorUnitary : Matrix ι ι ℝ) j k : ℂ) * z j) * y k := by
  simp only [mulVec, dotProduct, ofReal_sum, ofReal_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- `zᵀ A⁻¹ z = ∑ₖ cₖ² / λₖ` in the eigenvector coordinates. -/
theorem sum_sum_mul_inv_mul (hA' : A.PosDef) (z : ι → ℂ) :
    ∑ i, ∑ j, z i * ((A⁻¹ i j : ℝ) : ℂ) * z j =
      ∑ k, (∑ j, ((hA.eigenvectorUnitary : Matrix ι ι ℝ) j k : ℂ) * z j) ^ 2 /
        hA.eigenvalues k := by
  set U : Matrix ι ι ℝ := (hA.eigenvectorUnitary : Matrix ι ι ℝ)
  set l := hA.eigenvalues
  have hinv : ∀ i j, A⁻¹ i j = ∑ k, U i k * (l k)⁻¹ * U j k := fun i j ↦ by
    rw [inv_eq_eigenvectorUnitary_mul_diagonal_mul_transpose hA hA', mul_apply]
    simp [mul_apply, diagonal, U, l]
  calc ∑ i, ∑ j, z i * ((A⁻¹ i j : ℝ) : ℂ) * z j
      = ∑ i, ∑ k, ∑ j, (U i k : ℂ) * z i * ((U j k : ℂ) * z j) * ((l k : ℂ))⁻¹ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [hinv, ofReal_sum, ofReal_mul, ofReal_inv, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ k, ∑ i, ∑ j, (U i k : ℂ) * z i * ((U j k : ℂ) * z j) * ((l k : ℂ))⁻¹ :=
        Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [sq, div_eq_mul_inv, Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.mul_sum, Finset.sum_mul]

omit [DecidableEq ι] in
/-- The real quadratic form `xᵀ A x`, read in `ℂ`. -/
theorem sum_sum_ofReal_mul (x : ι → ℝ) :
    ∑ i, ∑ j, (x i : ℂ) * (A i j : ℂ) * (x j : ℂ) = ((x ⬝ᵥ (A *ᵥ x) : ℝ) : ℂ) := by
  simp only [dotProduct, mulVec, ofReal_sum, ofReal_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- **The Gaussian integral** of `exp (-π xᵀ A x + 2π zᵀ x)` over `ℝ^ι`, for `A` positive definite
and `z` complex: `(det A)^{-1/2} exp (π zᵀ A⁻¹ z)`. -/
theorem integral_cexp_neg_quadratic (hA : A.PosDef) (z : ι → ℂ) :
    ∫ x : EuclideanSpace ℝ ι, cexp (-(π : ℂ) * (∑ i, ∑ j, (x i : ℂ) * (A i j : ℂ) * (x j : ℂ)) +
        2 * π * ∑ i, z i * (x i : ℂ)) =
      ((√A.det : ℝ) : ℂ)⁻¹ * cexp (π * ∑ i, ∑ j, z i * ((A⁻¹ i j : ℝ) : ℂ) * z j) := by
  have hH := hA.isHermitian
  have hl : ∀ k, 0 < hH.eigenvalues k := hA.eigenvalues_pos
  set G : EuclideanSpace ℝ ι → ℂ := fun x ↦ cexp (-(π : ℂ) *
    (∑ i, ∑ j, (x i : ℂ) * (A i j : ℂ) * (x j : ℂ)) + 2 * π * ∑ i, z i * (x i : ℂ))
  -- the change of variables `x = U y`
  have hcoord : ∀ y : ι → ℝ, (hH.eigenvectorBasis.repr.symm (WithLp.toLp 2 y)).ofLp =
      (hH.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ y := fun y ↦ by
    rw [← hH.eigenvectorBasis.sum_repr_symm]
    ext i
    simp [mulVec, dotProduct, mul_comm]
  have h1 : ∫ v, G (hH.eigenvectorBasis.repr.symm v) = ∫ x, G x :=
    (hH.eigenvectorBasis.measurePreserving_measurableEquiv.symm).integral_comp' G
  have h2 : ∫ y : ι → ℝ, G (hH.eigenvectorBasis.repr.symm (WithLp.toLp 2 y)) =
      ∫ v, G (hH.eigenvectorBasis.repr.symm v) :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp ι).symm.integral_comp'
      (fun v ↦ G (hH.eigenvectorBasis.repr.symm v))
  have step2 : ∀ y : ι → ℝ, G (hH.eigenvectorBasis.repr.symm (WithLp.toLp 2 y)) =
      cexp (-∑ k, ((π : ℂ) * hH.eigenvalues k) * (y k : ℂ) ^ 2 +
        ∑ k, (2 * π * ∑ j, ((hH.eigenvectorUnitary : Matrix ι ι ℝ) j k : ℂ) * z j) * y k) :=
    fun y ↦ by
      simp only [G, hcoord]
      rw [sum_sum_ofReal_mul, dotProduct_mulVec_eigenvectorUnitary_mulVec hH,
        sum_mul_eigenvectorUnitary_mulVec hH]
      congr 1
      push_cast
      rw [neg_mul, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · congr 1
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      · exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [← h1, ← h2]
  simp only [step2]
  rw [GaussianFourier.integral_cexp_neg_sum_mul_add
      (fun k ↦ by simpa using mul_pos Real.pi_pos (hl k)),
    Finset.prod_mul_distrib, ← Complex.exp_sum, sum_sum_mul_inv_mul hH hA]
  congr 1
  · -- `∏ₖ (π / (π λₖ))^{1/2} = (det A)^{-1/2}`
    have hdet : A.det = ∏ k, hH.eigenvalues k := by simpa using hH.det_eq_prod_eigenvalues
    have hk : ∀ k, (π : ℂ) / (π * hH.eigenvalues k) = ((hH.eigenvalues k)⁻¹ : ℝ) := by
      intro k
      have : (hH.eigenvalues k : ℂ) ≠ 0 := by exact_mod_cast (hl k).ne'
      push_cast
      field_simp
    have hk2 : ∀ k, (((hH.eigenvalues k)⁻¹ : ℝ) : ℂ) ^ (1 / 2 : ℂ) =
        (((hH.eigenvalues k) ^ (1 / 2 : ℝ))⁻¹ : ℝ) := by
      intro k
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
        ← ofReal_cpow (inv_nonneg.2 (hl k).le), Real.inv_rpow (hl k).le]
    simp only [hk, hk2]
    rw [← ofReal_prod, Finset.prod_inv_distrib,
      Real.finsetProd_rpow _ _ (fun k _ ↦ (hl k).le), ← hdet, ← Real.sqrt_eq_rpow, ofReal_inv]
  · congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have : (hH.eigenvalues k : ℂ) ≠ 0 := by exact_mod_cast (hl k).ne'
    have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
    field_simp
    ring

omit [DecidableEq ι] in
/-- A positive definite `A` dominates a positive multiple of the identity:
`μ ‖x‖² ≤ xᵀ A x`. -/
theorem exists_pos_mul_norm_sq_le (hA : A.PosDef) :
    ∃ μ > 0, ∀ x : EuclideanSpace ℝ ι, μ * ‖x‖ ^ 2 ≤ x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) := by
  classical
  have hH := hA.isHermitian
  have hl : ∀ k, 0 < hH.eigenvalues k := hA.eigenvalues_pos
  set μ := (1 + ∑ k, (hH.eigenvalues k)⁻¹)⁻¹
  have hS : 0 ≤ ∑ k, (hH.eigenvalues k)⁻¹ := Finset.sum_nonneg fun k _ ↦ (inv_pos.2 (hl k)).le
  have hμ : 0 < μ := inv_pos.2 (by linarith)
  have hμl : ∀ k, μ ≤ hH.eigenvalues k := fun k ↦ by
    rw [inv_le_comm₀ (by linarith) (hl k)]
    have := Finset.single_le_sum (fun k _ ↦ (inv_pos.2 (hl k)).le) (Finset.mem_univ k)
      (f := fun k ↦ (hH.eigenvalues k)⁻¹)
    linarith
  refine ⟨μ, hμ, fun x ↦ ?_⟩
  set y := hH.eigenvectorBasis.repr x
  have hx : x = hH.eigenvectorBasis.repr.symm y := by simp [y]
  have hcoord : x.ofLp = (hH.eigenvectorUnitary : Matrix ι ι ℝ) *ᵥ y.ofLp := by
    rw [hx, ← hH.eigenvectorBasis.sum_repr_symm]
    ext i
    simp [mulVec, dotProduct, mul_comm]
  have hnorm : ‖x‖ = ‖y‖ := by simp [y]
  rw [hcoord, dotProduct_mulVec_eigenvectorUnitary_mulVec hH, hnorm,
    EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hμl k) (sq_nonneg _)

omit [DecidableEq ι] in
/-- `exp (-π xᵀ A x + 2π zᵀ x)` decays faster than every power of `‖x‖`. -/
theorem isBigO_cexp_neg_quadratic (hA : A.PosDef) (z : ι → ℂ) (s : ℝ) :
    (fun x : EuclideanSpace ℝ ι ↦ cexp (-(π : ℂ) *
        (∑ i, ∑ j, (x i : ℂ) * (A i j : ℂ) * (x j : ℂ)) + 2 * π * ∑ i, z i * (x i : ℂ)))
      =O[cocompact _] fun x ↦ ‖x‖ ^ s := by
  classical
  obtain ⟨μ, hμ, hQ⟩ := exists_pos_mul_norm_sq_le hA
  set C := ∑ i, ‖z i‖
  have hbound : ∀ x : EuclideanSpace ℝ ι, ‖cexp (-(π : ℂ) *
      (∑ i, ∑ j, (x i : ℂ) * (A i j : ℂ) * (x j : ℂ)) + 2 * π * ∑ i, z i * (x i : ℂ))‖ ≤
      Real.exp ((-π * μ) * ‖x‖ ^ 2 + (2 * π * C) * ‖x‖) := fun x ↦ by
    rw [Complex.norm_exp, sum_sum_ofReal_mul]
    refine Real.exp_le_exp.2 ?_
    have hlin : (2 * π * ∑ i, z i * (x i : ℂ)).re ≤ 2 * π * C * ‖x‖ := by
      have : ‖∑ i, z i * (x i : ℂ)‖ ≤ C * ‖x‖ := by
        rw [Finset.sum_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [norm_mul, Complex.norm_real]
        exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x i) (norm_nonneg _)
      have h2 : (2 * π * ∑ i, z i * (x i : ℂ)).re = 2 * π * (∑ i, z i * (x i : ℂ)).re := by
        simp [Complex.mul_re]
      rw [h2, mul_assoc (2 * π) C]
      exact mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans this) (by positivity)
    have hq : (-(π : ℂ) * ((x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) : ℝ) : ℂ)).re =
        -π * (x.ofLp ⬝ᵥ (A *ᵥ x.ofLp)) := by
      simp [Complex.mul_re]
    rw [Complex.add_re, hq]
    nlinarith [hQ x, Real.pi_pos]
  have hlo := (rexp_neg_quadratic_isLittleO_rpow_atTop (a := -π * μ) (by nlinarith [Real.pi_pos])
    (2 * π * C) s).comp_tendsto (tendsto_norm_cocompact_atTop (E := EuclideanSpace ℝ ι))
  refine (IsBigO.of_bound 1 (Eventually.of_forall fun x ↦ ?_)).trans hlo.isBigO
  rw [one_mul, Function.comp_apply, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact hbound x

/-- **The Fourier transform of a Gaussian** with a positive definite quadratic form and a complex
linear term: `𝓕 G_{A,w} ξ = (det A)^{-1/2} exp (π (w - iξ)ᵀ A⁻¹ (w - iξ))`. -/
theorem fourier_cexp_neg_quadratic (hA : A.PosDef) (w : ι → ℂ) (ξ : EuclideanSpace ℝ ι) :
    𝓕 (fun x : EuclideanSpace ℝ ι ↦ cexp (-(π : ℂ) *
        (∑ i, ∑ j, (x i : ℂ) * (A i j : ℂ) * (x j : ℂ)) + 2 * π * ∑ i, w i * (x i : ℂ))) ξ =
      ((√A.det : ℝ) : ℂ)⁻¹ * cexp (π * ∑ i, ∑ j,
        (w i - I * (ξ i : ℂ)) * ((A⁻¹ i j : ℝ) : ℂ) * (w j - I * (ξ j : ℂ))) := by
  rw [Real.fourier_eq, ← integral_cexp_neg_quadratic hA]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, ← Complex.exp_add]
  congr 1
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, ofReal_neg,
    ofReal_mul, ofReal_sum, sub_mul, Finset.sum_sub_distrib]
  have h1 : ∑ i, I * (ξ i : ℂ) * (x i : ℂ) = I * ∑ i, (ξ i : ℂ) * (x i : ℂ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h1]
  push_cast
  ring

/-- The Fourier transform of `G_{A,w}` is a multiple of `G_{A⁻¹, z}` with `zⱼ = -i (A⁻¹ w)ⱼ`. -/
theorem fourier_cexp_neg_quadratic_eq (hA : A.PosDef) (w : ι → ℂ) :
    𝓕 (fun x : EuclideanSpace ℝ ι ↦ cexp (-(π : ℂ) *
        (∑ i, ∑ j, (x i : ℂ) * (A i j : ℂ) * (x j : ℂ)) + 2 * π * ∑ i, w i * (x i : ℂ))) =
      fun ξ ↦ (((√A.det : ℝ) : ℂ)⁻¹ * cexp (π * ∑ i, ∑ j, w i * ((A⁻¹ i j : ℝ) : ℂ) * w j)) *
        cexp (-(π : ℂ) * (∑ i, ∑ j, (ξ i : ℂ) * ((A⁻¹ i j : ℝ) : ℂ) * (ξ j : ℂ)) +
          2 * π * ∑ j, (-I * ∑ i, w i * ((A⁻¹ i j : ℝ) : ℂ)) * (ξ j : ℂ)) := by
  funext ξ
  rw [fourier_cexp_neg_quadratic hA, mul_assoc, ← Complex.exp_add]
  congr 2
  have hsymm : ∀ i j, A⁻¹ j i = A⁻¹ i j := fun i j ↦ by
    simpa using hA.inv.isHermitian.apply i j
  -- the two cross terms agree by the symmetry of `A⁻¹`
  have hcross : ∑ i, ∑ j, (ξ i : ℂ) * ((A⁻¹ i j : ℝ) : ℂ) * w j =
      ∑ i, ∑ j, w i * ((A⁻¹ i j : ℝ) : ℂ) * (ξ j : ℂ) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [hsymm]; ring
  have hexp : ∀ i j, (w i - I * (ξ i : ℂ)) * ((A⁻¹ i j : ℝ) : ℂ) * (w j - I * (ξ j : ℂ)) =
      w i * ((A⁻¹ i j : ℝ) : ℂ) * w j - I * (w i * ((A⁻¹ i j : ℝ) : ℂ) * (ξ j : ℂ)) -
        I * ((ξ i : ℂ) * ((A⁻¹ i j : ℝ) : ℂ) * w j) -
          (ξ i : ℂ) * ((A⁻¹ i j : ℝ) : ℂ) * (ξ j : ℂ) := fun i j ↦ by
    ring_nf; rw [I_sq]; ring
  simp only [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hcross]
  have hlin : ∑ j, (-I * ∑ i, w i * ((A⁻¹ i j : ℝ) : ℂ)) * (ξ j : ℂ) =
      -I * ∑ i, ∑ j, w i * ((A⁻¹ i j : ℝ) : ℂ) * (ξ j : ℂ) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_assoc, Finset.sum_mul]
  rw [hlin]
  ring

omit [DecidableEq ι] in
/-- `𝓕 G_{A,w}` decays faster than every power. -/
theorem isBigO_fourier_cexp_neg_quadratic (hA : A.PosDef) (w : ι → ℂ) (s : ℝ) :
    𝓕 (fun x : EuclideanSpace ℝ ι ↦ cexp (-(π : ℂ) *
        (∑ i, ∑ j, (x i : ℂ) * (A i j : ℂ) * (x j : ℂ)) + 2 * π * ∑ i, w i * (x i : ℂ)))
      =O[cocompact _] fun x ↦ ‖x‖ ^ s := by
  classical
  rw [fourier_cexp_neg_quadratic_eq hA]
  exact (isBigO_cexp_neg_quadratic hA.inv _ s).const_mul_left _

/-- **The multivariate theta inversion formula**: for real positive definite `A` and `w : ι → ℂ`,
`∑' n, exp (-π nᵀ A n + 2π wᵀ n) = (det A)^{-1/2} ∑' k, exp (π (w - ik)ᵀ A⁻¹ (w - ik))`. -/
theorem tsum_cexp_neg_quadratic (hA : A.PosDef) (w : ι → ℂ) :
    ∑' n : ι → ℤ, cexp (-(π : ℂ) * (∑ i, ∑ j, (n i : ℂ) * (A i j : ℂ) * (n j : ℂ)) +
        2 * π * ∑ i, w i * (n i : ℂ)) =
      ((√A.det : ℝ) : ℂ)⁻¹ * ∑' k : ι → ℤ, cexp (π * ∑ i, ∑ j,
        (w i - I * (k i : ℂ)) * ((A⁻¹ i j : ℝ) : ℂ) * (w j - I * (k j : ℂ))) := by
  have hP := EuclideanSpace.tsum_eq_tsum_fourier_of_rpow_decay
    (f := fun x : EuclideanSpace ℝ ι ↦ cexp (-(π : ℂ) *
      (∑ i, ∑ j, (x i : ℂ) * (A i j : ℂ) * (x j : ℂ)) + 2 * π * ∑ i, w i * (x i : ℂ)))
    (by fun_prop) (b := Fintype.card ι + 1) (by linarith)
    (isBigO_cexp_neg_quadratic hA w _) (isBigO_fourier_cexp_neg_quadratic hA w _) 0
  simp only [zero_add, inner_zero_left, AddChar.map_zero_eq_one, Circle.coe_one, mul_one,
    fourier_cexp_neg_quadratic hA] at hP
  rw [tsum_mul_left] at hP
  simpa using hP

end Diagonalization

end Matrix.PosDef

