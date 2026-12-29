/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.Complex.Basic

/-!
# The complex-linear extension of a real functional on real functions

A real-linear functional `T` on real functions `I → ℝ` extends uniquely to a complex-linear
functional on complex functions, `T_ℂ A = T (Re A) + i T (Im A)` (`LinearMap.complexExtend`).
It commutes with complex conjugation (`LinearMap.complexExtend_star`), restricts to `T` on real
functions (`LinearMap.complexExtend_ofReal`), and its real and imaginary parts are `T` of the real
and imaginary parts (`LinearMap.re_complexExtend`, `LinearMap.im_complexExtend`).

These are the path averages of a complex connection: the oriented bond sums of a real link field
extend to complex link fields, and the phases `e^{i q T_ℂ A}` of a complex connection `A` satisfy
`|e^{i q T_ℂ A}| = e^{-q T (Im A)}`.

A bound `|T B| ≤ C κ` on the real functions with `|S_j B| ≤ κ` passes to the complex functions
with `‖(S_j)_ℂ A‖ ≤ κ` (`LinearMap.norm_complexExtend_le_of_abs_le`), by rotating the phase of
the value.
-/

@[expose] public section

namespace LinearMap

variable {I : Type*}

/-- **The complex-linear extension** `T_ℂ A = T (Re A) + i T (Im A)` of a real-linear functional
on real functions. -/
noncomputable def complexExtend (T : (I → ℝ) →ₗ[ℝ] ℝ) : (I → ℂ) →ₗ[ℂ] ℂ where
  toFun A := (T fun i ↦ (A i).re : ℂ) + Complex.I * (T fun i ↦ (A i).im : ℂ)
  map_add' A B := by
    have hre : (fun i ↦ (A i + B i).re) = (fun i ↦ (A i).re) + fun i ↦ (B i).re := by
      funext i; simp
    have him : (fun i ↦ (A i + B i).im) = (fun i ↦ (A i).im) + fun i ↦ (B i).im := by
      funext i; simp
    simp only [Pi.add_apply, hre, him, map_add, Complex.ofReal_add]
    ring
  map_smul' c A := by
    have hre : (fun i ↦ (c * A i).re) = c.re • (fun i ↦ (A i).re) - c.im • fun i ↦ (A i).im := by
      funext i; simp [Complex.mul_re]
    have him : (fun i ↦ (c * A i).im) = c.re • (fun i ↦ (A i).im) + c.im • fun i ↦ (A i).re := by
      funext i; simp [Complex.mul_im]
    simp only [Pi.smul_apply, smul_eq_mul, hre, him, map_sub, map_add, map_smul,
      Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, RingHom.id_apply]
    conv_rhs => rw [← Complex.re_add_im c]
    linear_combination -(c.im : ℂ) * (T fun i ↦ (A i).im : ℂ) * Complex.I_sq

variable (T : (I → ℝ) →ₗ[ℝ] ℝ)

theorem complexExtend_apply (A : I → ℂ) :
    T.complexExtend A = (T fun i ↦ (A i).re : ℂ) + Complex.I * (T fun i ↦ (A i).im : ℂ) :=
  rfl

/-- The real part of `T_ℂ A` is `T (Re A)`. -/
theorem re_complexExtend (A : I → ℂ) : (T.complexExtend A).re = T fun i ↦ (A i).re := by
  simp [complexExtend_apply]

/-- The imaginary part of `T_ℂ A` is `T (Im A)`. -/
theorem im_complexExtend (A : I → ℂ) : (T.complexExtend A).im = T fun i ↦ (A i).im := by
  simp [complexExtend_apply]

/-- On real functions `T_ℂ` is `T`. -/
theorem complexExtend_ofReal (A : I → ℝ) : T.complexExtend (fun i ↦ (A i : ℂ)) = T A := by
  have h0 : (fun i ↦ ((A i : ℂ)).im) = 0 := by funext i; simp
  rw [complexExtend_apply, h0, map_zero]
  simp

/-- **`T_ℂ` commutes with complex conjugation.** -/
theorem complexExtend_star (A : I → ℂ) : T.complexExtend (star A) = star (T.complexExtend A) := by
  have hre : (fun i ↦ ((star A) i).re) = fun i ↦ (A i).re := by funext i; simp
  have him : (fun i ↦ ((star A) i).im) = -fun i ↦ (A i).im := by funext i; simp
  rw [complexExtend_apply, complexExtend_apply, hre, him, map_neg]
  apply Complex.ext <;> simp

/-- **The modulus of a phase** `e^{i q T_ℂ A}` is `e^{-q T (Im A)}`, for real `q`. -/
theorem norm_exp_I_mul_complexExtend (q : ℝ) (A : I → ℂ) :
    ‖Complex.exp (Complex.I * q * T.complexExtend A)‖ = Real.exp (-(q * T fun i ↦ (A i).im)) := by
  rw [Complex.norm_exp]
  congr 1
  simp [complexExtend_apply, Complex.mul_re]

/-- **A real bound passes to the complex extension**: if `|T B| ≤ C κ` for every real `B` with
`|S_j B| ≤ κ` for all `j`, then `‖T_ℂ A‖ ≤ C κ` for every complex `A` with `‖(S_j)_ℂ A‖ ≤ κ`.
Rotate `A` by the phase `u`, `|u| ≤ 1`, that makes `u T_ℂ A = ‖T_ℂ A‖` real, and apply the real
bound to `Re (u A)`. -/
theorem norm_complexExtend_le_of_abs_le {I J : Type*} (T : (I → ℝ) →ₗ[ℝ] ℝ)
    (S : J → (I → ℝ) →ₗ[ℝ] ℝ) {C κ : ℝ}
    (h : ∀ B : I → ℝ, (∀ j, |S j B| ≤ κ) → |T B| ≤ C * κ) (A : I → ℂ)
    (hA : ∀ j, ‖(S j).complexExtend A‖ ≤ κ) : ‖T.complexExtend A‖ ≤ C * κ := by
  set z := T.complexExtend A
  set u : ℂ := if z = 0 then 1 else starRingEnd ℂ z / (‖z‖ : ℂ)
  have hu : ‖u‖ ≤ 1 := by
    by_cases hz : z = 0
    · simp [u, hz]
    · simp only [u, hz, ite_false, norm_div, Complex.norm_conj, Complex.norm_real, norm_norm]
      rw [div_self (norm_ne_zero_iff.2 hz)]
  have huz : u * z = (‖z‖ : ℂ) := by
    by_cases hz : z = 0
    · simp [u, hz]
    · have hz' : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hz
      simp only [u, hz, ite_false]
      rw [div_mul_eq_mul_div, Complex.conj_mul', div_eq_iff hz']
      ring
  set B : I → ℝ := fun i ↦ (u * A i).re
  have hre (R : (I → ℝ) →ₗ[ℝ] ℝ) : R B = (u * R.complexExtend A).re := by
    rw [← smul_eq_mul, ← map_smul, re_complexExtend]
    rfl
  have hB : ∀ j, |S j B| ≤ κ := fun j ↦ by
    rw [hre]
    calc |(u * (S j).complexExtend A).re| ≤ ‖u * (S j).complexExtend A‖ :=
          Complex.abs_re_le_norm _
      _ = ‖u‖ * ‖(S j).complexExtend A‖ := norm_mul _ _
      _ ≤ 1 * κ := mul_le_mul hu (hA j) (norm_nonneg _) zero_le_one
      _ = κ := one_mul _
  have hT := h B hB
  rw [hre, huz, Complex.ofReal_re, abs_norm] at hT
  exact hT

end LinearMap
