/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.DiagonalExp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Elements of `SU(n)` near `1` which are not central

* `Matrix.specialUnitaryGroup.exists_norm_sub_one_lt_mul_ne`: for `n ≥ 2` every neighbourhood of `1`
  in `SU(n)` has an element which does not commute with every element.
-/

@[expose] public section

open Complex
open scoped Matrix.Norms.L2Operator

namespace Matrix.specialUnitaryGroup

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Elements of `SU(n)` near `1` which are not central**, `n ≥ 2`: for every `r > 0` there are `g`
and `h` in `SU(n)` with `‖g - 1‖ < r` and `g h ≠ h g`. Here `g` is diagonal and `h` is the
transposition of two coordinates with one sign. -/
theorem exists_norm_sub_one_lt_mul_ne [Nontrivial n] {r : ℝ} (hr : 0 < r) :
    ∃ g h : specialUnitaryGroup n ℂ, ‖(g : Matrix n n ℂ) - 1‖ < r ∧ g * h ≠ h * g := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne n
  obtain ⟨P, hP⟩ : ∃ P : Matrix n n ℂ, P = (Equiv.swap i j).permMatrix ℂ := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : n → ℂ, s = Function.update (fun _ ↦ 1) i (-1) := ⟨_, rfl⟩
  have hh : P * diagonal s ∈ specialUnitaryGroup n ℂ := by
    refine mem_specialUnitaryGroup_iff.2 ⟨mul_mem ?_ ?_, ?_⟩
    · rw [mem_unitaryGroup_iff', star_eq_conjTranspose, hP, conjTranspose_permMatrix,
        ← permMatrix_mul, mul_inv_cancel, permMatrix_one]
    · rw [mem_unitaryGroup_iff', star_eq_conjTranspose, diagonal_conjTranspose,
        diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      funext k
      by_cases hk : k = i <;> simp [hs, hk]
    · rw [det_mul, hP, det_permutation, det_diagonal, Equiv.Perm.sign_swap hij, hs,
        Finset.prod_update_of_mem (Finset.mem_univ i)]
      simp
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = min r 1 / 2 := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; positivity
  have htr : t < r := by linarith [min_le_left r 1]
  have ht1 : t < Real.pi := by linarith [min_le_right r 1, Real.two_le_pi]
  obtain ⟨v, hv⟩ : ∃ v : n → ℝ, v = Pi.single i t - Pi.single j t := ⟨_, rfl⟩
  have hvi : v i = t := by simp [hv, hij]
  have hvj : v j = -t := by simp [hv, hij.symm]
  have hvk (k : n) : ‖v k‖ ≤ t := by
    by_cases hi : k = i
    · rw [hi, hvi, Real.norm_of_nonneg ht0.le]
    by_cases hj : k = j
    · rw [hj, hvj, norm_neg, Real.norm_of_nonneg ht0.le]
    · simp [hv, hi, hj, ht0.le]
  have hsum : ∑ k, v k = 0 := by simp [hv]
  refine ⟨⟨_, exp_I_smul_diagonal_ofReal_mem_specialUnitaryGroup hsum⟩, ⟨_, hh⟩, ?_, fun h ↦ ?_⟩
  · change ‖NormedSpace.exp (I • diagonal fun k ↦ (v k : ℂ)) - 1‖ < r
    rw [exp_I_smul_diagonal_ofReal, ← diagonal_one, diagonal_sub, l2_opNorm_diagonal]
    exact ((pi_norm_le_iff_of_nonneg ht0.le).2 fun k ↦
      Real.norm_exp_I_mul_ofReal_sub_one_le.trans (hvk k)).trans_lt htr
  · have h1 := congrFun (congrFun (congrArg Subtype.val h) i) j
    have hPij : P i j = 1 := by simp [hP, Equiv.toPEquiv_apply, PEquiv.toMatrix_apply]
    have hPs : (P * diagonal s) i j = 1 := by
      rw [mul_diagonal, hPij, hs, Function.update_of_ne hij.symm, mul_one]
    change (NormedSpace.exp (I • diagonal fun k ↦ (v k : ℂ)) * (P * diagonal s)) i j =
      (P * diagonal s * NormedSpace.exp (I • diagonal fun k ↦ (v k : ℂ))) i j at h1
    rw [exp_I_smul_diagonal_ofReal, diagonal_mul, hPs, mul_diagonal, hPs, hvi, hvj, mul_one,
      one_mul] at h1
    have h2 := congrArg Complex.im h1
    have h3 := Real.sin_pos_of_pos_of_lt_pi ht0 ht1
    rw [mul_comm I, mul_comm I, exp_ofReal_mul_I_im, exp_ofReal_mul_I_im, Real.sin_neg] at h2
    linarith

end Matrix.specialUnitaryGroup
