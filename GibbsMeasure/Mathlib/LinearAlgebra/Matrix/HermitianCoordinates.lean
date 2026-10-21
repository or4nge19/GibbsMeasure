/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Orthonormal real coordinates of Hermitian matrices

For a linearly ordered finite index type `n`, the real coordinates
`hermitianCoord (j, k) F` of an `n × n` complex matrix are `re F_jj` on the diagonal,
`√2 re F_jk` for `j < k` and `√2 im F_kj` for `j > k`. On Hermitian matrices they are
orthonormal for the trace form: `re tr (F F) = ∑_{(j, k)} (hermitianCoord (j, k) F)²`
(`Matrix.re_trace_mul_self_eq_sum_sq`), and every real vector of coordinates is attained by a
Hermitian matrix (`Matrix.hermitianOfCoord`, `Matrix.hermitianCoord_hermitianOfCoord`). They are
the `n²` coordinates of the Lie algebra `u(n)` (up to the factor `i`) in an orthonormal basis.

Searched: Mathlib at the pin (`Matrix.IsHermitian`, `Matrix.trace_conjTranspose_mul_self`; no
real coordinates of Hermitian matrices, no orthonormal basis of `u(n)` or `su(n)`).
-/

@[expose] public section

open Complex Finset

namespace Matrix

variable {n : Type*} [Fintype n] [LinearOrder n]

/-- **The real coordinates of a complex matrix** adapted to Hermitian matrices: `re F_jj`,
`√2 re F_jk` (`j < k`), `√2 im F_kj` (`j > k`). -/
noncomputable def hermitianCoord (p : n × n) : Matrix n n ℂ →ₗ[ℝ] ℝ where
  toFun F := if p.1 = p.2 then (F p.1 p.1).re else if p.1 < p.2 then √2 * (F p.1 p.2).re
    else √2 * (F p.2 p.1).im
  map_add' F G := by simp only [add_apply, add_re, add_im]; split_ifs <;> ring
  map_smul' c F := by
    simp only [smul_apply, RingHom.id_apply, smul_eq_mul, Complex.real_smul, re_ofReal_mul,
      im_ofReal_mul]
    split_ifs <;> ring

omit [Fintype n] in
theorem hermitianCoord_apply (p : n × n) (F : Matrix n n ℂ) :
    hermitianCoord p F = if p.1 = p.2 then (F p.1 p.1).re else if p.1 < p.2 then
      √2 * (F p.1 p.2).re else √2 * (F p.2 p.1).im :=
  rfl

omit [Fintype n] in
/-- The coordinates of a Hermitian matrix in a pair `(j, k)` and its swap carry the norms of the
entries `F_jk` and `F_kj`. -/
theorem hermitianCoord_sq_add_swap {F : Matrix n n ℂ} (hF : F.IsHermitian) (p : n × n) :
    hermitianCoord p F ^ 2 + hermitianCoord p.swap F ^ 2 =
      normSq (F p.1 p.2) + normSq (F p.2 p.1) := by
  obtain ⟨j, k⟩ := p
  have hjk : F k j = (starRingEnd ℂ) (F j k) := (hF.apply k j).symm
  simp only [hermitianCoord_apply, Prod.swap_prod_mk]
  rcases lt_trichotomy j k with h | rfl | h
  · rw [ite_eq_right h.ne, ite_eq_left h, ite_eq_right h.ne', ite_eq_right (not_lt.2 h.le), hjk,
      normSq_conj, normSq_apply, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    ring
  · have him : (F j j).im = 0 := by
      have := congrArg Complex.im hjk
      rw [conj_im] at this
      linarith
    simp only [ite_true, normSq_apply, him, mul_zero, add_zero]
    ring
  · rw [ite_eq_right h.ne', ite_eq_right (not_lt.2 h.le), ite_eq_right h.ne, ite_eq_left h, hjk,
      normSq_conj, normSq_apply, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), conj_re, conj_im]
    ring

/-- **The coordinates are orthonormal for the trace form on Hermitian matrices**:
`re tr (F F) = ∑_{(j, k)} (hermitianCoord (j, k) F)²`. -/
theorem re_trace_mul_self_eq_sum_sq {F : Matrix n n ℂ} (hF : F.IsHermitian) :
    (F * F).trace.re = ∑ p : n × n, hermitianCoord p F ^ 2 := by
  have htr : (F * F).trace.re = ∑ p : n × n, normSq (F p.1 p.2) := by
    rw [trace, ← Finset.univ_product_univ, Finset.sum_product, re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [diag_apply, mul_apply, re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← hF.apply k j, Complex.star_def, Complex.mul_conj, ofReal_re]
  have hswap (f : n × n → ℝ) : ∑ p : n × n, f (Prod.swap p) = ∑ p, f p :=
    (Equiv.prodComm n n).sum_comp f
  have h2 : 2 * ∑ p : n × n, hermitianCoord p F ^ 2 = 2 * ∑ p : n × n, normSq (F p.1 p.2) := by
    calc 2 * ∑ p : n × n, hermitianCoord p F ^ 2
        = ∑ p : n × n, (hermitianCoord p F ^ 2 + hermitianCoord p.swap F ^ 2) := by
          rw [sum_add_distrib, hswap (fun p ↦ hermitianCoord p F ^ 2)]; ring
      _ = ∑ p : n × n, (normSq (F p.1 p.2) + normSq (F p.2 p.1)) :=
          sum_congr rfl fun p _ ↦ hermitianCoord_sq_add_swap hF p
      _ = 2 * ∑ p : n × n, normSq (F p.1 p.2) := by
          have h₃ : ∑ p : n × n, normSq (F p.2 p.1) = ∑ p : n × n, normSq (F p.1 p.2) :=
            hswap (fun p ↦ normSq (F p.1 p.2))
          rw [sum_add_distrib, h₃]; ring
  rw [htr]
  linarith

/-- **The Hermitian matrix with given coordinates**: `c (j, j)` on the diagonal,
`(c (j, k) + i c (k, j)) / √2` above it and the conjugate below. -/
noncomputable def hermitianOfCoord (c : n × n → ℝ) : Matrix n n ℂ :=
  fun j k ↦ if j = k then (c (j, j) : ℂ) else if j < k then (c (j, k) + c (k, j) * I) / √2
    else (c (k, j) - c (j, k) * I) / √2

omit [Fintype n] in
theorem isHermitian_hermitianOfCoord (c : n × n → ℝ) : (hermitianOfCoord c).IsHermitian := by
  ext j k
  simp only [conjTranspose_apply, hermitianOfCoord]
  rcases lt_trichotomy j k with h | rfl | h
  · rw [ite_eq_right h.ne', ite_eq_right (not_lt.2 h.le), ite_eq_right h.ne, ite_eq_left h]
    simp [conj_ofReal, sub_eq_add_neg]
  · simp [conj_ofReal]
  · rw [ite_eq_right h.ne, ite_eq_left h, ite_eq_right h.ne', ite_eq_right (not_lt.2 h.le)]
    simp [conj_ofReal, sub_eq_add_neg]

omit [Fintype n] in
theorem hermitianCoord_hermitianOfCoord (c : n × n → ℝ) (p : n × n) :
    hermitianCoord p (hermitianOfCoord c) = c p := by
  obtain ⟨j, k⟩ := p
  have h2 : (√2 : ℝ) ≠ 0 := by positivity
  simp only [hermitianCoord_apply, hermitianOfCoord]
  rcases lt_trichotomy j k with h | rfl | h
  · rw [ite_eq_right h.ne, ite_eq_left h, ite_eq_right h.ne, ite_eq_left h, div_ofReal_re]
    simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, mul_one, sub_zero,
      add_zero]
    field_simp
  · simp
  · rw [ite_eq_right h.ne, ite_eq_right (not_lt.2 h.le), ite_eq_right h.ne', ite_eq_left h,
      div_ofReal_im]
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_zero, mul_one, zero_add,
      add_zero]
    field_simp

end Matrix
