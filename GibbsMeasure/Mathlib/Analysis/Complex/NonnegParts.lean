/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Basic
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# The four nonnegative parts of a complex number

Every complex number is `z = p₀ - p₁ + i (p₂ - p₃)` with the nonnegative parts
`p₀ = (Re z)⁺`, `p₁ = (Re z)⁻`, `p₂ = (Im z)⁺`, `p₃ = (Im z)⁻` (`Complex.nnPart`, with the
coefficients `Complex.nnPartCoeff = 1, -1, i, -i`), each at most `‖z‖`. Identities of
complex-valued sums and integrals which are linear in a function reduce through these parts to
their `ℝ≥0∞`-valued forms.

## Main results

* `Complex.sum_nnPartCoeff_mul_nnPart`: `∑ⱼ cⱼ pⱼ(z) = z`.
* `Complex.nnPart_zero`, `Complex.nnPart_le_enorm`, `Complex.nnPart_ne_top`,
  `Complex.measurable_nnPart`.
-/

@[expose] public section

open scoped ENNReal

namespace Complex

/-- **The nonnegative parts** `(Re z)⁺, (Re z)⁻, (Im z)⁺, (Im z)⁻` of a complex number. -/
noncomputable def nnPart (z : ℂ) : Fin 4 → ℝ≥0∞ :=
  ![ENNReal.ofReal z.re, ENNReal.ofReal (-z.re), ENNReal.ofReal z.im, ENNReal.ofReal (-z.im)]

/-- The coefficients `1, -1, i, -i` of the nonnegative parts. -/
def nnPartCoeff : Fin 4 → ℂ :=
  ![1, -1, I, -I]

/-- **A complex number is the combination of its nonnegative parts**:
`z = (Re z)⁺ - (Re z)⁻ + i ((Im z)⁺ - (Im z)⁻)`. -/
theorem sum_nnPartCoeff_mul_nnPart (z : ℂ) :
    ∑ j, nnPartCoeff j * ((nnPart z j).toReal : ℂ) = z := by
  simp only [Fin.sum_univ_four, nnPart, nnPartCoeff, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    ENNReal.toReal_ofReal', one_mul, neg_mul]
  apply Complex.ext
  · simp only [add_re, ofReal_re, neg_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero,
      sub_self, add_zero, neg_zero]
    rw [← sub_eq_add_neg, max_zero_sub_max_neg_zero_eq_self]
  · simp only [add_im, ofReal_im, neg_im, neg_zero, add_zero, mul_im, I_re, mul_zero, I_im,
      ofReal_re, one_mul, zero_add]
    rw [← sub_eq_add_neg, max_zero_sub_max_neg_zero_eq_self]

@[simp]
theorem nnPart_zero : nnPart 0 = 0 := by
  funext j
  fin_cases j <;> simp [nnPart]

theorem nnPart_le_enorm (z : ℂ) (j : Fin 4) : nnPart z j ≤ ‖z‖ₑ := by
  rw [← ofReal_norm]
  fin_cases j <;> simp only [nnPart, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons] <;> refine ENNReal.ofReal_le_ofReal ?_
  · exact (le_abs_self _).trans (abs_re_le_norm z)
  · exact (neg_le_abs _).trans (abs_re_le_norm z)
  · exact (le_abs_self _).trans (abs_im_le_norm z)
  · exact (neg_le_abs _).trans (abs_im_le_norm z)

theorem nnPart_ne_top (z : ℂ) (j : Fin 4) : nnPart z j ≠ ∞ :=
  ne_top_of_le_ne_top enorm_ne_top (nnPart_le_enorm z j)

theorem measurable_nnPart (j : Fin 4) : Measurable fun z : ℂ ↦ nnPart z j := by
  fin_cases j <;> simp only [nnPart, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  · exact measurable_re.ennreal_ofReal
  · exact measurable_re.neg.ennreal_ofReal
  · exact measurable_im.ennreal_ofReal
  · exact measurable_im.neg.ennreal_ofReal

end Complex
