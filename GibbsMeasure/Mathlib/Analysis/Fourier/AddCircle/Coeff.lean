/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Fourier.AddCircle

/-!
# Operations on interval Fourier coefficients

Complex conjugation reverses the frequency. Taking the real part averages the coefficient
with the conjugate coefficient at the opposite frequency. The statements use the normalized
interval coefficients `fourierCoeffOn`.
-/

@[expose] public section

open Complex MeasureTheory intervalIntegral
open scoped Interval ComplexConjugate

/-- Conjugation reverses the Fourier frequency, without an integrability assumption. -/
theorem fourierCoeffOn_conj {a b : ℝ} (hab : a < b) (f : ℝ → ℂ) (n : ℤ) :
    fourierCoeffOn hab (fun x ↦ conj (f x)) n = conj (fourierCoeffOn hab f (-n)) := by
  simp only [fourierCoeffOn_eq_integral, smul_eq_mul, real_smul, map_mul, conj_ofReal]
  congr 1
  rw [← intervalIntegral_conj]
  apply integral_congr
  intro x _
  simp only [map_mul, ← fourier_neg, neg_neg]

/-- The coefficient of a sum of interval-integrable functions is the sum of the coefficients. -/
theorem fourierCoeffOn_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a b : ℝ} (hab : a < b) {f g : ℝ → E}
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b) (n : ℤ) :
    fourierCoeffOn hab (fun x ↦ f x + g x) n =
      fourierCoeffOn hab f n + fourierCoeffOn hab g n := by
  simp only [fourierCoeffOn_eq_integral, smul_add]
  rw [integral_add (hf.continuousOn_smul (by fun_prop))
    (hg.continuousOn_smul (by fun_prop)), smul_add]

/-- The coefficient of the real part averages the coefficients at opposite frequencies. -/
theorem fourierCoeffOn_re {a b : ℝ} (hab : a < b) {f : ℝ → ℂ}
    (hf : IntervalIntegrable f volume a b) (n : ℤ) :
    fourierCoeffOn hab (fun x ↦ ((f x).re : ℂ)) n =
      (fourierCoeffOn hab f n + conj (fourierCoeffOn hab f (-n))) / 2 := by
  have heq : (fun x ↦ ((f x).re : ℂ)) = fun x ↦ (2 : ℂ)⁻¹ * (f x + conj (f x)) := by
    funext x
    rw [Complex.add_conj]
    push_cast
    ring
  have hconj : IntervalIntegrable (fun x ↦ conj (f x)) volume a b :=
    ⟨Complex.conjCLE.toContinuousLinearMap.integrable_comp hf.1,
      Complex.conjCLE.toContinuousLinearMap.integrable_comp hf.2⟩
  rw [heq, fourierCoeffOn.const_mul, fourierCoeffOn_add hab hf hconj,
    fourierCoeffOn_conj]
  ring

/-- A bound at both opposite frequencies also bounds the coefficient of the real part. -/
theorem norm_fourierCoeffOn_re_le {a b : ℝ} (hab : a < b) {f : ℝ → ℂ}
    (hf : IntervalIntegrable f volume a b) (n : ℤ) {C : ℝ}
    (hn : ‖fourierCoeffOn hab f n‖ ≤ C) (hneg : ‖fourierCoeffOn hab f (-n)‖ ≤ C) :
    ‖fourierCoeffOn hab (fun x ↦ ((f x).re : ℂ)) n‖ ≤ C := by
  rw [fourierCoeffOn_re hab hf, norm_div, Complex.norm_ofNat]
  have h := norm_add_le (fourierCoeffOn hab f n) (conj (fourierCoeffOn hab f (-n)))
  rw [norm_conj] at h
  linarith

/-- Positive dilation preserves normalized Fourier coefficients when the interval is dilated too. -/
theorem fourierCoeffOn_comp_mul_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a b c : ℝ} (hab : a < b) (hc : 0 < c) (f : ℝ → E) (n : ℤ) :
    fourierCoeffOn hab (fun x ↦ f (c * x)) n =
      fourierCoeffOn (mul_lt_mul_of_pos_left hab hc) f n := by
  have hk (x : ℝ) :
      fourier (-n) (x : AddCircle (b - a)) =
        fourier (-n) ((c * x : ℝ) : AddCircle (c * b - c * a)) := by
    simp only [fourier_coe_apply, ofReal_mul, ofReal_sub]
    congr 1
    have hc' : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc.ne'
    have hab' : (b : ℂ) - a ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hab.ne'
    rw [← mul_sub]
    field_simp
  simp only [fourierCoeffOn_eq_integral, hk]
  rw [integral_comp_mul_left
    (fun x ↦ fourier (-n) (x : AddCircle (c * b - c * a)) • f x) hc.ne', smul_smul]
  congr 1
  field_simp
