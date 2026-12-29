/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix
public import GibbsMeasure.Mathlib.MeasureTheory.Measure.Haar.SpecialUnitary
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The exponential of a real diagonal matrix and the diagonal imaginary probe

For a real vector `v`, `exp (i diag v) = diag (exp (i v))` (`Matrix.exp_I_smul_diagonal_ofReal`);
these matrices pairwise commute (`Matrix.commute_exp_I_smul_diagonal_ofReal`) and lie in `SU(n)`
when `∑ v = 0` (`Matrix.exp_I_smul_diagonal_ofReal_mem_specialUnitaryGroup`). For indices `i`,
`j`, the real-linear functional `X ↦ (Im Xᵢᵢ - Im Xⱼⱼ) / 2` has norm at most `1` for the `L²`
operator norm, since the entries are bounded by the norm
(`Matrix.exists_norm_le_one_apply_eq_im_sub_im`, `Matrix.norm_apply_le_l2_opNorm`), and its value
at `exp (i diag v) - 1` is `(sin vᵢ - sin vⱼ) / 2`
(`Matrix.im_exp_I_smul_diagonal_ofReal_sub_one_sub_im`). Hence for `i ≠ j` the self-adjoint
`t₀ = diag (eᵢ - eⱼ)` is a traceless generator of norm at most `1` on which the probe reads
`exp (i θ t₀) - 1` as `sin θ` (`Matrix.exists_selfAdjoint_trace_eq_zero_map_expUnitary_sub_one`).
-/

@[expose] public section

open Complex
open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The exponential of `i` times a real diagonal matrix** is the diagonal matrix of the
exponentials: `exp (i diag v) = diag (exp (i v))`. -/
theorem exp_I_smul_diagonal_ofReal (v : n → ℝ) :
    NormedSpace.exp (I • diagonal fun k ↦ (v k : ℂ)) =
      diagonal fun k ↦ Complex.exp (I * v k) := by
  rw [← diagonal_smul, exp_diagonal, Pi.exp_def]
  simp only [Pi.smul_apply, smul_eq_mul, Complex.exp_eq_exp_ℂ]

/-- The exponentials of `i` times real diagonal matrices commute. -/
theorem commute_exp_I_smul_diagonal_ofReal (v w : n → ℝ) :
    Commute (NormedSpace.exp (I • diagonal fun k ↦ (v k : ℂ)))
      (NormedSpace.exp (I • diagonal fun k ↦ (w k : ℂ))) := by
  rw [exp_I_smul_diagonal_ofReal, exp_I_smul_diagonal_ofReal, Commute, SemiconjBy,
    diagonal_mul_diagonal, diagonal_mul_diagonal]
  simp only [mul_comm]

/-- **`exp (i diag v) ∈ SU(n)`** for a real vector `v` of sum `0`
(`exp_I_smul_mem_specialUnitaryGroup`). -/
theorem exp_I_smul_diagonal_ofReal_mem_specialUnitaryGroup {v : n → ℝ} (hv : ∑ k, v k = 0) :
    NormedSpace.exp (I • diagonal fun k ↦ (v k : ℂ)) ∈ specialUnitaryGroup n ℂ := by
  refine exp_I_smul_mem_specialUnitaryGroup ?_ ?_
  · refine isHermitian_diagonal_of_self_adjoint _ ?_
    funext k
    simp
  · rw [trace_diagonal, ← ofReal_sum, hv, ofReal_zero]

/-- **The diagonal imaginary probe**: `X ↦ (Im Xᵢᵢ - Im Xⱼⱼ) / 2` is a real-linear functional
of norm at most `1` for the `L²` operator norm (`norm_apply_le_l2_opNorm`). -/
theorem exists_norm_le_one_apply_eq_im_sub_im (i j : n) :
    ∃ φ : Matrix n n ℂ →L[ℝ] ℝ, ‖φ‖ ≤ 1 ∧ ∀ X, φ X = ((X i i).im - (X j j).im) / 2 := by
  let f : Matrix n n ℂ →ₗ[ℝ] ℝ :=
    { toFun := fun X ↦ ((X i i).im - (X j j).im) / 2
      map_add' := fun X Y ↦ by
        simp only [Matrix.add_apply, Complex.add_im]
        ring
      map_smul' := fun c X ↦ by
        simp only [Matrix.smul_apply, Complex.smul_im, smul_eq_mul, RingHom.id_apply]
        ring }
  refine ⟨f.mkContinuous 1 fun X ↦ ?_, LinearMap.mkContinuous_norm_le _ zero_le_one _,
    fun X ↦ rfl⟩
  have hi := (Complex.abs_im_le_norm (X i i)).trans (norm_apply_le_l2_opNorm X i i)
  have hj := (Complex.abs_im_le_norm (X j j)).trans (norm_apply_le_l2_opNorm X j j)
  change |((X i i).im - (X j j).im) / 2| ≤ 1 * ‖X‖
  rw [abs_div, abs_two, one_mul, div_le_iff₀ two_pos]
  linarith [abs_sub (X i i).im (X j j).im]

/-- **The probe at `exp (i diag v) - 1`**: `Im (exp (i vᵢ) - 1) - Im (exp (i vⱼ) - 1) =
sin vᵢ - sin vⱼ`. -/
theorem im_exp_I_smul_diagonal_ofReal_sub_one_sub_im (v : n → ℝ) (i j : n) :
    ((NormedSpace.exp (I • diagonal fun k ↦ (v k : ℂ)) - 1) i i).im -
      ((NormedSpace.exp (I • diagonal fun k ↦ (v k : ℂ)) - 1) j j).im =
        Real.sin (v i) - Real.sin (v j) := by
  have h (k : n) : (Complex.exp (I * v k)).im = Real.sin (v k) := by
    rw [mul_comm, Complex.exp_mul_I]
    simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [exp_I_smul_diagonal_ofReal, Matrix.sub_apply, one_apply_eq, diagonal_apply_eq,
    Complex.sub_im, Complex.one_im, sub_zero, h]

/-- **A traceless generator of norm at most `1` with a sine probe**: for indices `i ≠ j`, the
self-adjoint `t₀ = diag (eᵢ - eⱼ)` is traceless with `‖t₀‖ ≤ 1`, and the probe
`X ↦ (Im Xᵢᵢ - Im Xⱼⱼ) / 2` (norm at most `1`) takes the value `sin θ` at `exp (i θ t₀) - 1`
(`im_exp_I_smul_diagonal_ofReal_sub_one_sub_im`). -/
theorem exists_selfAdjoint_trace_eq_zero_map_expUnitary_sub_one {i j : n} (hij : i ≠ j) :
    ∃ t₀ : selfAdjoint (Matrix n n ℂ), (t₀ : Matrix n n ℂ).trace = 0 ∧ ‖t₀‖ ≤ 1 ∧
      ∃ φ : Matrix n n ℂ →L[ℝ] ℝ, ‖φ‖ ≤ 1 ∧ ∀ θ : ℝ,
        φ ((selfAdjoint.expUnitary (θ • t₀) : Matrix n n ℂ) - 1) = Real.sin θ := by
  set v : n → ℝ := Pi.single i 1 - Pi.single j 1 with hv
  have hherm : (diagonal fun k ↦ (v k : ℂ)).IsHermitian := by
    refine isHermitian_diagonal_of_self_adjoint _ ?_
    funext k
    simp
  obtain ⟨φ, hφ, hφX⟩ := exists_norm_le_one_apply_eq_im_sub_im i j
  refine ⟨⟨diagonal fun k ↦ (v k : ℂ), hherm⟩, ?_, ?_, φ, hφ, fun θ ↦ ?_⟩
  · change (diagonal fun k ↦ (v k : ℂ)).trace = 0
    rw [trace_diagonal, ← ofReal_sum, hv]
    simp [Finset.sum_sub_distrib]
  · change ‖(diagonal fun k ↦ (v k : ℂ) : Matrix n n ℂ)‖ ≤ 1
    rw [l2_opNorm_diagonal]
    refine pi_norm_le_iff_of_nonneg zero_le_one |>.2 fun k ↦ ?_
    rw [Complex.norm_real, Real.norm_eq_abs, hv]
    by_cases hki : k = i
    · subst hki
      simp [Pi.single_eq_of_ne hij]
    · by_cases hkj : k = j
      · subst hkj
        simp [Pi.single_eq_of_ne hki]
      · simp [Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj]
  · have hd : ((θ • (⟨diagonal fun k ↦ (v k : ℂ), hherm⟩ : selfAdjoint (Matrix n n ℂ)) :
        selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ) = diagonal fun k ↦ ((θ * v k : ℝ) : ℂ) := by
      rw [selfAdjoint.val_smul]
      change θ • diagonal (fun k ↦ (v k : ℂ)) = _
      rw [← diagonal_smul]
      congr 1
      funext k
      simp [Complex.real_smul]
    rw [hφX, selfAdjoint.expUnitary_coe, hd, im_exp_I_smul_diagonal_ofReal_sub_one_sub_im, hv]
    simp [Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij.symm, Real.sin_neg]

end Matrix
