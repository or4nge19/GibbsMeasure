/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.Complex.Order

/-!
# Cauchy–Schwarz for a nonnegative complex sesquilinear form

Over `ℂ` nonnegativity of a sesquilinear form forces Hermitian symmetry (polarization), and then
Cauchy–Schwarz holds. This file states it for the four values entering the expansion of
`B(x + λ y, x + λ y)`: if `0 ≤ a + λ b + λ̄ b' + |λ|² d` for every `λ ∈ ℂ` (in the order of `ℂ`:
real and nonnegative), then `b' = b̄` (`eq_conj_of_forall_nonneg`) and
`|b'|² ≤ Re a · Re d` (`Complex.norm_sq_le_re_mul_re_of_forall_nonneg`). Mathlib's
`InnerProductSpace.Core` takes Hermitian symmetry as an axiom; Georgii (17.8) uses it silently
(compare `LinearMap.BilinMap.exists_nonneg_not_sq_apply_le` for the real case, where it fails).
-/

@[expose] public section

namespace Complex

open scoped ComplexOrder

variable {a b b' d : ℂ}

/-- **Nonnegativity gives Hermitian symmetry**: if `0 ≤ a + λ b + λ̄ b' + |λ|² d` for all `λ`,
then `b' = b̄`. -/
theorem eq_conj_of_forall_nonneg
    (h : ∀ l : ℂ, 0 ≤ a + l * b + (starRingEnd ℂ) l * b' + (normSq l : ℂ) * d) :
    b' = (starRingEnd ℂ) b := by
  have h0 := nonneg_iff.1 (h 0)
  have h1 := nonneg_iff.1 (h 1)
  have hI := nonneg_iff.1 (h I)
  have hn1 := nonneg_iff.1 (h (-1))
  have hnI := nonneg_iff.1 (h (-I))
  simp only [zero_mul, map_zero, add_zero, ofReal_zero, one_mul, map_one, ofReal_one, conj_I,
    normSq_I, neg_mul, map_neg, normSq_neg, add_im, mul_im, I_re, I_im, add_re, mul_re, neg_im,
    neg_re, zero_add] at h0 h1 hI hn1 hnI
  apply Complex.ext <;> simp only [conj_re, conj_im] <;> nlinarith

/-- **Cauchy–Schwarz for a nonnegative complex sesquilinear form**: if
`0 ≤ a + λ b + λ̄ b' + |λ|² d` for every `λ ∈ ℂ`, then `|b'|² ≤ Re a · Re d`. -/
theorem norm_sq_le_re_mul_re_of_forall_nonneg
    (h : ∀ l : ℂ, 0 ≤ a + l * b + (starRingEnd ℂ) l * b' + (normSq l : ℂ) * d) :
    ‖b'‖ ^ 2 ≤ a.re * d.re := by
  have hb' := eq_conj_of_forall_nonneg h
  subst hb'
  have ha := (nonneg_iff.1 (by simpa using h 0)).1
  -- along `λ = t b̄`, `t` real: `a + 2 t |b|² + t² |b|² d ≥ 0`
  have hq (t : ℝ) : 0 ≤ a.re + 2 * t * (-normSq b) + t ^ 2 * (normSq b * d.re) := by
    have ht := (nonneg_iff.1 (h (-(t : ℂ) * (starRingEnd ℂ) b))).1
    have hns : normSq (-(t : ℂ) * (starRingEnd ℂ) b) = t ^ 2 * normSq b := by
      rw [normSq_mul, normSq_neg, normSq_ofReal, normSq_conj]; ring
    rw [hns] at ht
    have e1 : (-(t : ℂ) * (starRingEnd ℂ) b * b).re = -t * normSq b := by
      rw [mul_assoc, ← normSq_eq_conj_mul_self]; simp
    have e2 : ((starRingEnd ℂ) (-(t : ℂ) * (starRingEnd ℂ) b) * (starRingEnd ℂ) b).re =
        -t * normSq b := by
      simp only [map_mul, map_neg, conj_ofReal, conj_conj]
      rw [mul_assoc, mul_comm b, ← normSq_eq_conj_mul_self]; simp
    simp only [add_re, e1, e2, re_ofReal_mul] at ht
    nlinarith [ht]
  have hd := sq_le_mul_of_forall_quadratic_nonneg hq
  rw [norm_conj, ← normSq_eq_norm_sq]
  by_cases hb0 : normSq b = 0
  · rw [hb0]
    have hb : b = 0 := normSq_eq_zero.1 hb0
    have hd0 : 0 ≤ d.re := by
      by_contra hneg
      push Not at hneg
      set t := Real.sqrt ((a.re + 1) / (-d.re))
      have ht2 : t ^ 2 = (a.re + 1) / (-d.re) :=
        Real.sq_sqrt (div_nonneg (by linarith) (by linarith))
      have h' := (nonneg_iff.1 (h t)).1
      simp only [hb, mul_zero, map_zero, add_zero, add_re, re_ofReal_mul, normSq_ofReal] at h'
      have : t * t * d.re = -(a.re + 1) := by
        rw [← sq, ht2]
        field_simp
        rw [div_self hneg.ne]
      nlinarith [this]
    exact mul_nonneg ha hd0
  · have hpos : 0 < normSq b := lt_of_le_of_ne (normSq_nonneg b) (Ne.symm hb0)
    nlinarith [hd, hpos]

end Complex
