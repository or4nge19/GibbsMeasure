/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.UnitaryTrace
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The determinant of `∫₀¹ exp (-t M) dt` for a skew-symmetric real matrix

For a real skew-symmetric matrix `M` (`Mᵀ = -M`), the matrix `i M` is Hermitian; let `θ` be its
eigenvalues. The matrix `Φ = ∫₀¹ exp (-t M) dt` (taken entrywise) is the Jacobian of the
exponential map of a compact Lie group in exponential coordinates (`M = ad X` in an
`Ad`-invariant inner product, rs18 (12.1)). Then:

* `Matrix.det_integral_exp_neg_smul_eq_prod_sinc`: `det Φ = ∏ₖ sinc (θₖ / 2)`. Diagonalising
  `i M = U diag θ U⋆`, `exp (-t M) = U diag (e^{i t θₖ}) U⋆`, and
  `∫₀¹ e^{i t θ} dt = e^{i θ / 2} sinc (θ / 2)`; the phases cancel because `∑ θₖ = tr (i M) = 0`.
* `Matrix.exp_trace_mul_self_div_twelve_le_det_integral_exp_neg_smul`: if every `|θₖ| ≤ 1`,
  `exp (tr (M M) / 12) ≤ det Φ ≤ 1`; here `-tr (M M) = ∑ θₖ²` is the squared Frobenius norm.
* `Matrix.exp_neg_card_mul_sq_div_twelve_le_det_integral_exp_neg_smul`: in the `L²` operator
  norm, if `‖M‖ ≤ 1`, `exp (-n ‖M‖² / 12) ≤ det Φ ≤ 1`, `n` the size: **rs18 (12.2)**, the lower
  bound `e^{-m c_ad² ‖X‖² / 12} ≤ j (X) ≤ 1` of the Haar Jacobian.
-/

@[expose] public section

open NormedSpace Complex
open scoped ComplexConjugate

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The complexification of a real matrix commutes with the exponential.** -/
theorem exp_map_ofReal (A : Matrix n n ℝ) :
    (exp A).map ((↑) : ℝ → ℂ) = exp (A.map ((↑) : ℝ → ℂ)) := by
  have hg : Continuous fun B : Matrix n n ℝ ↦ B.map ((↑) : ℝ → ℂ) :=
    continuous_id.matrix_map continuous_ofReal
  have hg' : Continuous fun B : Matrix n n ℂ ↦ B.map Complex.re :=
    continuous_id.matrix_map continuous_re
  have hinv : Function.LeftInverse (fun B : Matrix n n ℂ ↦ B.map Complex.re)
      (Complex.ofRealHom.mapMatrix : Matrix n n ℝ →+* Matrix n n ℂ) := fun B ↦ by
    ext i j; simp
  have hterm (k : ℕ) : (Complex.ofRealHom.mapMatrix : Matrix n n ℝ →+* Matrix n n ℂ)
      ((k.factorial⁻¹ : ℚ) • A ^ k) = (k.factorial⁻¹ : ℚ) • (A.map ((↑) : ℝ → ℂ)) ^ k := by
    rw [map_rat_smul, map_pow]
    rfl
  have := hinv.map_tsum (L := SummationFilter.unconditional ℕ)
    (fun k : ℕ ↦ ((k.factorial⁻¹ : ℚ) • A ^ k)) hg hg'
  simp only [hterm] at this
  rw [exp_eq_tsum_rat, exp_eq_tsum_rat]
  exact this

omit [Fintype n] [DecidableEq n] in
/-- For a real skew-symmetric `M`, `i M` (complexified) is Hermitian. -/
theorem isHermitian_I_smul_map_ofReal {M : Matrix n n ℝ} (h : Mᵀ = -M) :
    (I • M.map ((↑) : ℝ → ℂ)).IsHermitian := by
  ext i j
  have hij : M j i = -M i j := by simpa using congrFun (congrFun h i) j
  simp [conjTranspose_apply, hij]

/-- **The exponential of a real skew-symmetric matrix, diagonalised**: with `i M = U diag θ U⋆`,
`exp (-t M) = U diag (e^{i t θ}) U⋆`. -/
theorem exp_neg_smul_map_ofReal_eq {M : Matrix n n ℝ} (h : Mᵀ = -M) (t : ℝ) :
    (exp (-(t • M))).map ((↑) : ℝ → ℂ) =
      ((isHermitian_I_smul_map_ofReal h).eigenvectorUnitary : Matrix n n ℂ) *
        diagonal (fun k ↦ Complex.exp (t * I * (isHermitian_I_smul_map_ofReal h).eigenvalues k)) *
          star ((isHermitian_I_smul_map_ofReal h).eigenvectorUnitary : Matrix n n ℂ) := by
  set hN := isHermitian_I_smul_map_ofReal h
  set U : Matrix n n ℂ := (hN.eigenvectorUnitary : Matrix n n ℂ) with hU
  have hspec : I • M.map ((↑) : ℝ → ℂ) =
      U * diagonal (fun k ↦ ((hN.eigenvalues k : ℝ) : ℂ)) * star U := by
    have hs := hN.spectral_theorem
    simp only [Unitary.conjStarAlgAut_apply] at hs
    exact hs
  have hUU : star U * U = 1 := Unitary.star_mul_self_of_mem hN.eigenvectorUnitary.2
  have hUinv : U⁻¹ = star U := Matrix.inv_eq_left_inv hUU
  have hUunit : IsUnit U := (Unitary.toUnits hN.eigenvectorUnitary).isUnit
  have e : (-(t • M)).map ((↑) : ℝ → ℂ) = ((t : ℂ) * I) • (I • M.map ((↑) : ℝ → ℂ)) := by
    ext i j
    simp only [map_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, ofReal_neg, ofReal_mul]
    ring_nf
    rw [I_sq]
    ring
  have hlin : (-(t • M)).map ((↑) : ℝ → ℂ) =
      U * diagonal (fun k ↦ (t : ℂ) * I * hN.eigenvalues k) * U⁻¹ := by
    have hs := congrArg (fun Y ↦ ((t : ℂ) * I) • Y) hspec
    rw [e, hs, hUinv, ← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]
    rfl
  rw [exp_map_ofReal, hlin, Matrix.exp_conj _ _ hUunit, exp_diagonal, hUinv, Pi.exp_def,
    ← Complex.exp_eq_exp_ℂ]

/-- **The integral of a unit-speed phase**: `∫₀¹ e^{i t θ} dt = e^{i θ / 2} sinc (θ / 2)`. -/
theorem integral_exp_mul_I_mul (θ : ℝ) :
    ∫ t in (0 : ℝ)..1, Complex.exp (t * I * θ) =
      Complex.exp (I * θ / 2) * (Real.sinc (θ / 2) : ℂ) := by
  rcases eq_or_ne θ 0 with rfl | hθ
  · simp
  have hc : I * (θ : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.2 hθ)
  have h := integral_exp_mul_complex (a := 0) (b := 1) hc
  simp only [ofReal_one, mul_one, ofReal_zero, mul_zero, Complex.exp_zero] at h
  have hfun : (fun t : ℝ ↦ Complex.exp (t * I * θ)) = fun t : ℝ ↦ Complex.exp (I * θ * t) := by
    funext t; ring_nf
  rw [hfun, h, Real.sinc_of_ne_zero (div_ne_zero hθ two_ne_zero), ofReal_div, ofReal_sin]
  have hθ' : (θ : ℂ) ≠ 0 := ofReal_ne_zero.2 hθ
  set w := Complex.exp (I * θ / 2) with hw
  set v := Complex.exp (-(I * θ / 2)) with hv
  have hvw : v * w = 1 := by rw [hv, hw, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have e1 : Complex.exp (I * θ) = w * w := by rw [hw, ← Complex.exp_add]; ring_nf
  have hsin : Complex.sin (↑(θ / 2)) = (v - w) * I / 2 := by
    have h2 := Complex.two_sin (↑(θ / 2))
    have ev : Complex.exp (-↑(θ / 2) * I) = v := by rw [hv]; push_cast; ring_nf
    have ew : Complex.exp (↑(θ / 2) * I) = w := by rw [hw]; push_cast; ring_nf
    rw [ev, ew] at h2
    linear_combination h2 / 2
  rw [e1, hsin]
  push_cast
  field_simp
  linear_combination (-I ^ 2) * hvw + (w ^ 2 - 1) * I_sq

omit [DecidableEq n] in
/-- A real skew-symmetric matrix has trace zero. -/
theorem trace_eq_zero_of_transpose_eq_neg {M : Matrix n n ℝ} (h : Mᵀ = -M) : M.trace = 0 := by
  have := congrArg trace h
  rw [trace_transpose, trace_neg] at this
  linarith

/-- **The Jacobian determinant of a real skew-symmetric matrix**: with `θ` the eigenvalues of the
Hermitian `i M`, `det (∫₀¹ exp (-t M) dt) = ∏ₖ sinc (θₖ / 2)`. -/
theorem det_integral_exp_neg_smul_eq_prod_sinc {M : Matrix n n ℝ} (h : Mᵀ = -M) :
    (Matrix.of fun i j ↦ ∫ t in (0 : ℝ)..1, exp (-(t • M)) i j).det =
      ∏ k, Real.sinc ((isHermitian_I_smul_map_ofReal h).eigenvalues k / 2) := by
  set hN := isHermitian_I_smul_map_ofReal h
  set U : Matrix n n ℂ := (hN.eigenvectorUnitary : Matrix n n ℂ) with hU
  set θ := hN.eigenvalues with hθ
  have hUU : star U * U = 1 := Unitary.star_mul_self_of_mem hN.eigenvectorUnitary.2
  have hmapΦ : (Matrix.of fun i j ↦ ∫ t in (0 : ℝ)..1, exp (-(t • M)) i j).map ((↑) : ℝ → ℂ) =
      U * diagonal (fun k ↦ Complex.exp (I * θ k / 2) * (Real.sinc (θ k / 2) : ℂ)) * star U := by
    ext i j
    simp only [map_apply, of_apply]
    rw [← intervalIntegral.integral_ofReal]
    have hpt (t : ℝ) : ((exp (-(t • M)) i j : ℝ) : ℂ) =
        ∑ k, U i k * Complex.exp (t * I * θ k) * star U k j := by
      have := congrFun (congrFun (exp_neg_smul_map_ofReal_eq h t) i) j
      rw [map_apply] at this
      rw [this, Matrix.mul_apply]
      simp only [mul_diagonal]
      rfl
    simp_rw [hpt]
    rw [intervalIntegral.integral_finsetSum fun k _ ↦
      Continuous.intervalIntegrable (by fun_prop) _ _, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
      integral_exp_mul_I_mul, mul_diagonal]
  have hdet := Complex.ofRealHom.map_det (Matrix.of fun i j ↦ ∫ t in (0 : ℝ)..1, exp (-(t • M)) i j)
  rw [RingHom.mapMatrix_apply] at hdet
  change (((Matrix.of fun i j ↦ ∫ t in (0 : ℝ)..1, NormedSpace.exp (-(t • M)) i j).det : ℝ) : ℂ) =
    ((Matrix.of fun i j ↦ ∫ t in (0 : ℝ)..1, NormedSpace.exp (-(t • M)) i j).map
      ((↑) : ℝ → ℂ)).det at hdet
  have hUU' : U * star U = 1 := Unitary.mul_star_self_of_mem hN.eigenvectorUnitary.2
  rw [hmapΦ, det_mul, det_mul, det_diagonal, mul_comm (det U), mul_assoc, ← det_mul, hUU', det_one,
    mul_one, Finset.prod_mul_distrib, ← Complex.exp_sum] at hdet
  have hsum : ∑ k, I * (θ k : ℂ) / 2 = 0 := by
    have htr : (I • M.map ((↑) : ℝ → ℂ)).trace = ∑ i, (θ i : ℂ) := hN.trace_eq_sum_eigenvalues
    have h0 : (I • M.map ((↑) : ℝ → ℂ)).trace = 0 := by
      rw [trace_smul, show (M.map ((↑) : ℝ → ℂ)).trace = ((M.trace : ℝ) : ℂ) by
        simp [trace, ofReal_sum], trace_eq_zero_of_transpose_eq_neg h, ofReal_zero, smul_zero]
    rw [← Finset.sum_div, ← Finset.mul_sum, ← htr, h0, mul_zero, zero_div]
  rw [hsum, Complex.exp_zero, one_mul] at hdet
  exact_mod_cast hdet

/-- **The sinc lower bound**: `exp (-θ² / 12) ≤ sinc (θ / 2)` for `|θ| ≤ 1`. -/
theorem _root_.Real.exp_neg_sq_div_twelve_le_sinc_half {θ : ℝ} (hθ : |θ| ≤ 1) :
    Real.exp (-(θ ^ 2) / 12) ≤ Real.sinc (θ / 2) := by
  wlog h0 : 0 ≤ θ generalizing θ
  · have := this (θ := -θ) (by rwa [abs_neg]) (by linarith)
    rw [neg_sq, show -θ / 2 = -(θ / 2) by ring, Real.sinc_neg] at this
    exact this
  rcases h0.eq_or_lt with rfl | hpos
  · simp
  have hu0 : 0 < θ / 2 := by positivity
  have hu1 : θ / 2 ≤ 1 / 2 := by rw [abs_of_nonneg h0] at hθ; linarith
  have hsinc : 1 - (θ / 2) ^ 2 / 6 ≤ Real.sinc (θ / 2) := by
    rw [Real.sinc_of_ne_zero hu0.ne', le_div_iff₀ hu0]
    have := Real.sin_ge_sub_cube hu0.le
    nlinarith
  refine le_trans ?_ hsinc
  set y := (θ / 2) ^ 2 / 6 with hy
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y ≤ 1 / 2 := by rw [hy]; nlinarith
  have e : -(θ ^ 2) / 12 = -(2 * y) := by rw [hy]; ring
  have h1 : 1 + 2 * y ≤ Real.exp (2 * y) := by
    have := Real.add_one_le_exp (2 * y); linarith
  rw [e, Real.exp_neg]
  calc (Real.exp (2 * y))⁻¹ ≤ (1 + 2 * y)⁻¹ := inv_anti₀ (by positivity) h1
    _ ≤ 1 - y := by
      rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
      nlinarith

/-- For a real skew-symmetric `M`, the squares of the eigenvalues of `i M` sum to `-tr (M M)`. -/
theorem sum_eigenvalues_sq_eq_neg_trace {M : Matrix n n ℝ} (h : Mᵀ = -M) :
    ∑ k, (isHermitian_I_smul_map_ofReal h).eigenvalues k ^ 2 = -(M * M).trace := by
  set hN := isHermitian_I_smul_map_ofReal h
  set U : Matrix n n ℂ := (hN.eigenvectorUnitary : Matrix n n ℂ) with hU
  have hspec : I • M.map ((↑) : ℝ → ℂ) =
      U * diagonal (fun k ↦ ((hN.eigenvalues k : ℝ) : ℂ)) * star U := by
    have hs := hN.spectral_theorem
    simp only [Unitary.conjStarAlgAut_apply] at hs
    exact hs
  have hUU : star U * U = 1 := Unitary.star_mul_self_of_mem hN.eigenvectorUnitary.2
  have hsq := congrArg (fun Y ↦ (Y * Y).trace) hspec
  have hR : (U * diagonal (fun k ↦ ((hN.eigenvalues k : ℝ) : ℂ)) * star U *
      (U * diagonal (fun k ↦ ((hN.eigenvalues k : ℝ) : ℂ)) * star U)).trace =
      ∑ k, ((hN.eigenvalues k ^ 2 : ℝ) : ℂ) := by
    rw [show U * diagonal (fun k ↦ ((hN.eigenvalues k : ℝ) : ℂ)) * star U *
        (U * diagonal (fun k ↦ ((hN.eigenvalues k : ℝ) : ℂ)) * star U) =
        U * (diagonal (fun k ↦ ((hN.eigenvalues k : ℝ) : ℂ)) *
          (star U * U) * diagonal (fun k ↦ ((hN.eigenvalues k : ℝ) : ℂ))) * star U by
        simp only [Matrix.mul_assoc], hUU, Matrix.mul_one, diagonal_mul_diagonal,
      trace_mul_cycle, hUU, Matrix.one_mul, trace_diagonal]
    push_cast
    ring_nf
  have hL : ((I • M.map ((↑) : ℝ → ℂ)) * (I • M.map ((↑) : ℝ → ℂ))).trace =
      -(((M * M).trace : ℝ) : ℂ) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, I_mul_I, neg_one_smul, trace_neg]
    congr 1
    simp [trace, Matrix.mul_apply, ofReal_sum, ofReal_mul]
  rw [hL, hR] at hsq
  have hc : ((∑ k, hN.eigenvalues k ^ 2 : ℝ) : ℂ) = ((-(M * M).trace : ℝ) : ℂ) := by
    push_cast at hsq ⊢
    linear_combination -hsq
  exact_mod_cast hc

/-- **The Jacobian lower bound** (rs18 (12.2), eigenvalue form): if every eigenvalue of `i M` has
modulus at most `1`, `exp (tr (M M) / 12) ≤ det (∫₀¹ exp (-t M) dt) ≤ 1`. -/
theorem exp_trace_mul_self_div_twelve_le_det_integral_exp_neg_smul {M : Matrix n n ℝ}
    (h : Mᵀ = -M) (hθ : ∀ k, |(isHermitian_I_smul_map_ofReal h).eigenvalues k| ≤ 1) :
    Real.exp ((M * M).trace / 12) ≤
        (Matrix.of fun i j ↦ ∫ t in (0 : ℝ)..1, NormedSpace.exp (-(t • M)) i j).det ∧
      (Matrix.of fun i j ↦ ∫ t in (0 : ℝ)..1, NormedSpace.exp (-(t • M)) i j).det ≤ 1 := by
  rw [det_integral_exp_neg_smul_eq_prod_sinc h]
  have hlow (k : n) := Real.exp_neg_sq_div_twelve_le_sinc_half (hθ k)
  refine ⟨?_, Finset.prod_le_one₀ (fun k _ ↦ (Real.exp_pos _).le.trans (hlow k))
    fun k _ ↦ Real.sinc_le_one _⟩
  calc Real.exp ((M * M).trace / 12)
      = ∏ k, Real.exp (-((isHermitian_I_smul_map_ofReal h).eigenvalues k ^ 2) / 12) := by
        rw [← Real.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib,
          sum_eigenvalues_sq_eq_neg_trace h, neg_neg]
    _ ≤ _ := Finset.prod_le_prod₀ (fun k _ ↦ (Real.exp_pos _).le) fun k _ ↦ hlow k

section L2

open scoped Matrix.Norms.L2Operator

/-- The complexification of a real matrix has `L²` operator norm at most that of the matrix. -/
theorem l2_opNorm_map_ofReal_le (M : Matrix n n ℝ) : ‖M.map ((↑) : ℝ → ℂ)‖ ≤ ‖M‖ := by
  refine l2_opNorm_le_of_sum_norm_mulVec_sq_le (norm_nonneg _) fun v ↦ ?_
  have hre := sum_norm_mulVec_sq_le M (fun j ↦ (v j).re)
  have him := sum_norm_mulVec_sq_le M (fun j ↦ (v j).im)
  have hcoord (i : n) : (M.map ((↑) : ℝ → ℂ) *ᵥ v) i =
      ((M *ᵥ fun j ↦ (v j).re) i : ℂ) + ((M *ᵥ fun j ↦ (v j).im) i : ℂ) * I := by
    simp only [mulVec, dotProduct, map_apply, ofReal_sum, ofReal_mul, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    conv_lhs => rw [← Complex.re_add_im (v j)]
    ring
  have hnorm (i : n) : ‖(M.map ((↑) : ℝ → ℂ) *ᵥ v) i‖ ^ 2 =
      ‖(M *ᵥ fun j ↦ (v j).re) i‖ ^ 2 + ‖(M *ᵥ fun j ↦ (v j).im) i‖ ^ 2 := by
    rw [hcoord, Complex.norm_add_mul_I, Real.sq_sqrt (by positivity), Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs]
  have hv (j : n) : ‖v j‖ ^ 2 = ‖(v j).re‖ ^ 2 + ‖(v j).im‖ ^ 2 := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    ring
  simp only [hnorm, hv, Finset.sum_add_distrib, mul_add]
  exact add_le_add hre him

/-- **The Jacobian lower bound** (rs18 (12.2)): for a real skew-symmetric `M` with `‖M‖ ≤ 1` in
the `L²` operator norm, `exp (-n ‖M‖² / 12) ≤ det (∫₀¹ exp (-t M) dt) ≤ 1`, `n` the size. -/
theorem exp_neg_card_mul_sq_div_twelve_le_det_integral_exp_neg_smul {M : Matrix n n ℝ}
    (h : Mᵀ = -M) (hM : ‖M‖ ≤ 1) :
    Real.exp (-(Fintype.card n * ‖M‖ ^ 2) / 12) ≤
        (Matrix.of fun i j ↦ ∫ t in (0 : ℝ)..1, NormedSpace.exp (-(t • M)) i j).det ∧
      (Matrix.of fun i j ↦ ∫ t in (0 : ℝ)..1, NormedSpace.exp (-(t • M)) i j).det ≤ 1 := by
  have hθ (k : n) : |(isHermitian_I_smul_map_ofReal h).eigenvalues k| ≤ 1 := by
    refine (abs_eigenvalues_le_l2_opNorm (isHermitian_I_smul_map_ofReal h) k).trans ?_
    rw [norm_smul, norm_I, one_mul]
    exact (l2_opNorm_map_ofReal_le M).trans hM
  obtain ⟨h1, h2⟩ := exp_trace_mul_self_div_twelve_le_det_integral_exp_neg_smul h hθ
  refine ⟨le_trans (Real.exp_le_exp.2 ?_) h1, h2⟩
  have hF := re_trace_conjTranspose_mul_self_le M
  rw [conjTranspose_eq_transpose_of_trivial, h, neg_mul, trace_neg, RCLike.re_to_real] at hF
  linarith

end L2

end Matrix
