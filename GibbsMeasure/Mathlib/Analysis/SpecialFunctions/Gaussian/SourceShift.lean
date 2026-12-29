/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Source shifts in Gaussian integrals

This file proves the algebraic source-shift identity for a Gaussian weight composed with an
additive map.  Translation invariance of the ambient measure is the only measure-theoretic input;
no positivity or integrability hypothesis on the remaining complex weight is needed.

The result is the real-source core of the sectorwise shift in [RR1, Proposition 3.2
`prop:external-shift`, lines 1333--1348].  Model-specific applications supply a configuration
space, its curvature homomorphism, and a weight containing the chosen flux sector.
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory

/-- A complex linear source preserves one quarter of a Gaussian's quadratic decay. The
quadratic bound uses real parts because the integration variable remains real. -/
theorem norm_exp_neg_sum_sq_div_two_mul_cexp_sum_mul_le {ι : Type*} [Fintype ι]
    (a : ι → ℂ) (x : ι → ℝ) :
    ‖(Real.exp (-(∑ i, x i ^ 2) / 2) : ℂ) * Complex.exp (∑ i, a i * (x i : ℂ))‖ ≤
      Real.exp (∑ i, (a i).re ^ 2) * Real.exp (-(∑ i, x i ^ 2) / 4) := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Complex.norm_exp, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have h : ∑ i, ((a i).re * x i - x i ^ 2 / 2) ≤
      ∑ i, ((a i).re ^ 2 - x i ^ 2 / 4) :=
    Finset.sum_le_sum fun i _ ↦ by nlinarith [sq_nonneg ((a i).re - x i / 2)]
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, Finset.sum_sub_distrib, ← Finset.sum_div] at h ⊢
  linarith

variable {G ι : Type*} [AddGroup G] [MeasureSpace G] [Fintype ι]

/-- **Gaussian source shift.**  If `F` is additive and the measure on `G` is invariant under
translations, translating by `a` completes the square:

`integral exp (⟨F a, F x⟩ - ‖F x‖²/2) W(x)`
`= exp (‖F a‖²/2) integral exp (-‖F x‖²/2) W(x+a)`.

The finite sums are the counting bilinear pairing and its associated quadratic form. -/
theorem integral_exp_sum_mul_sub_sum_sq_div_two_mul_eq_shift
    (F : G →+ (ι → ℝ)) (a : G) (W : G → ℂ)
    (ha : MeasurableEmbedding fun x : G ↦ x + a)
    [(volume : Measure G).IsAddRightInvariant] :
    ∫ x, (Real.exp
          ((∑ i, F a i * F x i) - (∑ i, F x i ^ 2) / 2) : ℂ) * W x =
      (Real.exp ((∑ i, F a i ^ 2) / 2) : ℂ) *
        ∫ x, (Real.exp (-((∑ i, F x i ^ 2) / 2)) : ℂ) * W (x + a) := by
  have hpres : MeasurePreserving (· + a) :=
    ⟨ha.measurable, Measure.IsAddRightInvariant.map_add_right_eq_self a⟩
  rw [← hpres.integral_comp ha]
  have hexp (x : G) :
      (∑ i, F a i * F (x + a) i) - (∑ i, F (x + a) i ^ 2) / 2 =
        (∑ i, F a i ^ 2) / 2 - (∑ i, F x i ^ 2) / 2 := by
    simp only [map_add, Pi.add_apply]
    simp_rw [mul_add, add_sq]
    simp only [Finset.sum_add_distrib]
    have hcross : (∑ i, 2 * F x i * F a i) = 2 * ∑ i, F a i * F x i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hcross]
    simp only [← pow_two]
    ring
  simp_rw [hexp, Real.exp_sub, Complex.ofReal_div, Complex.ofReal_exp, div_eq_mul_inv,
    ← Complex.exp_neg]
  rw [← integral_const_mul]
  congr 1
  funext x
  rw [mul_assoc]
  congr 3
  push_cast
  rfl

end MeasureTheory
