/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.DiagonalExp
public import GibbsMeasure.Mathlib.MeasureTheory.Measure.Haar.SpecialUnitaryPi
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Traceless diagonal directions and their special unitary exponentials

The native traceless self-adjoint submodule contains `diag(t, -t, 0, …)` at any
two colour indices. Its exponential has the corresponding diagonal phases,
operator norm defect at most `|t|`, and is nonidentity for `0 < |t| < π`.
-/

@[expose] public section

open Complex
open scoped Matrix.Norms.L2Operator

namespace Matrix.tracelessSelfAdjoint

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The diagonal traceless direction with entries `t` at `i` and `-t` at `j`. -/
noncomputable def diagonalSub (i j : n) (t : ℝ) : tracelessSelfAdjoint n :=
  ⟨diagonal fun k ↦ ((Pi.single i t - Pi.single j t : n → ℝ) k : ℂ), by
    refine ⟨isHermitian_diagonal_of_self_adjoint _ ?_, ?_⟩
    · funext k
      simp
    · rw [trace_diagonal, ← ofReal_sum]
      simp [Finset.sum_sub_distrib]⟩

@[simp]
theorem coe_diagonalSub (i j : n) (t : ℝ) :
    (diagonalSub i j t : Matrix n n ℂ) =
      diagonal fun k ↦ ((Pi.single i t - Pi.single j t : n → ℝ) k : ℂ) := rfl

@[simp]
theorem diagonalSub_zero (i j : n) : diagonalSub i j 0 = 0 := by
  apply Subtype.ext
  simp

theorem diagonalSub_smul (i j : n) (s t : ℝ) :
    diagonalSub i j (s * t) = s • diagonalSub i j t := by
  apply Subtype.ext
  simp only [coe_diagonalSub, SetLike.val_smul, ← diagonal_smul]
  congr 1
  ext k
  simp only [Pi.single_apply, Pi.sub_apply, Complex.real_smul, Complex.ofReal_sub,
    Pi.smul_apply, mul_sub]
  split_ifs <;> simp

theorem continuous_diagonalSub (i j : n) : Continuous (diagonalSub i j) := by
  have h : diagonalSub i j = fun t : ℝ ↦ t • diagonalSub i j 1 := by
    funext t
    simpa using diagonalSub_smul i j t 1
  rw [h]
  exact continuous_id.smul continuous_const

theorem norm_diagonalSub_le (i j : n) (t : ℝ) : ‖diagonalSub i j t‖ ≤ |t| := by
  change ‖(diagonalSub i j t : Matrix n n ℂ)‖ ≤ |t|
  rw [coe_diagonalSub, l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg t)).2 fun k ↦ ?_
  simp only [Complex.norm_real, Real.norm_eq_abs, Pi.sub_apply, Pi.single_apply]
  split_ifs <;> simp

theorem norm_diagonalSub {i j : n} (hij : i ≠ j) (t : ℝ) :
    ‖diagonalSub i j t‖ = |t| := by
  refine le_antisymm (norm_diagonalSub_le i j t) ?_
  have h := norm_apply_le_l2_opNorm (diagonalSub i j t : Matrix n n ℂ) i i
  simpa [Pi.single_eq_of_ne hij] using h

theorem coe_expI_diagonalSub (i j : n) (t : ℝ) :
    (specialUnitaryGroup.expI (diagonalSub i j t) : Matrix n n ℂ) =
      diagonal fun k ↦ Complex.exp
        (I * ((Pi.single i t - Pi.single j t : n → ℝ) k : ℂ)) :=
  exp_I_smul_diagonal_ofReal _

theorem norm_expI_diagonalSub_sub_one_le (i j : n) (t : ℝ) :
    ‖(specialUnitaryGroup.expI (diagonalSub i j t) : Matrix n n ℂ) - 1‖ ≤ |t| := by
  rw [coe_expI_diagonalSub, ← diagonal_one, diagonal_sub, l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg t)).2 fun k ↦ ?_
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  simp only [Real.norm_eq_abs, Pi.sub_apply, Pi.single_apply]
  split_ifs <;> simp

theorem expI_diagonalSub_ne_one {i j : n} (hij : i ≠ j) {t : ℝ}
    (ht : 0 < |t|) (htπ : |t| < Real.pi) :
    specialUnitaryGroup.expI (diagonalSub i j t) ≠ 1 := by
  intro h
  have he := congrArg (fun U : specialUnitaryGroup n ℂ ↦ (U : Matrix n n ℂ) i i) h
  simp only [coe_expI_diagonalSub, diagonal_apply_eq, Pi.sub_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne hij, sub_zero, OneMemClass.coe_one, one_apply_eq] at he
  have hs : Real.sin t = 0 := by
    have h := congrArg Complex.im he
    rw [mul_comm I, Complex.exp_ofReal_mul_I_im] at h
    exact h
  have hs' : Real.sin |t| = 0 := by
    rcases le_total 0 t with hp | hn
    · simpa [abs_of_nonneg hp] using hs
    · simpa [abs_of_nonpos hn, Real.sin_neg] using congrArg Neg.neg hs
  exact (Real.sin_pos_of_pos_of_lt_pi ht htπ).ne' hs'

end Matrix.tracelessSelfAdjoint
