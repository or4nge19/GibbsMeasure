/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.QuadraticReadingBound
public import GibbsMeasure.Mathlib.Algebra.Order.Field.HarmonicInversion

/-!
# Witnesses for the harmonic inversion and the constant-mode modulus

The inversion `le_mul_one_add_six_mul_of_inv_add_inv_inv_le` at `b = μ = 1`, `t = 1/12` and
`s = 23/20` (its hypothesis holds: `(1 + 20/23)⁻¹ = 23/43 ≤ 13/24`), and the modulus bound of
the normalized constant mode at the side `2`, the antiperiodic holonomy and the spinor
`u = (1, 0, 0, 0)`.
-/

@[expose] public section

noncomputable section

open AbelianGauge

-- The harmonic inversion at nonconstant data: its hypothesis holds and it gives `s ≤ 3/2`.
example : (23 / 20 : ℝ) ≤ 1 * (1 + 6 * (1 / 12)) :=
  le_mul_one_add_six_mul_of_inv_add_inv_inv_le one_pos one_pos (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

-- The constant mode of side `2` at the antiperiodic holonomy and `u = (1, 0, 0, 0)`.
example (e : (Fin 3 → ZMod 2) × (Fin 2 ⊕ Fin 2)) :
    ‖(((2 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) • towerConstantMode 2 (fun _ ↦ Real.pi)
      (Sum.elim ![(1 : ℂ), 0] ![0, 0])) e‖ ≤ ((2 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
  norm_rpow_smul_towerConstantMode_apply_le 2 (fun _ ↦ Real.pi) _ (by
    rintro (i | i) <;> fin_cases i <;> simp) e
