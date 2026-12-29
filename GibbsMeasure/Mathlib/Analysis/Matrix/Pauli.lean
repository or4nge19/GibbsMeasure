/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.Pauli
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# The one-parameter subgroups `e^{isσ^b}` of `SU(2)`

The generators `iσ^b` of `su(2)` square to `−1` (`Matrix.I_smul_pauli_mul_self`), so
`e^{isσ^b} = cos s + sin s · iσ^b`. This closed form is a one-parameter subgroup of `SU(2)`,
`Matrix.pauliChar b : AddChar ℝ (specialUnitaryGroup (Fin 2) ℂ)`: unit quaternions
`c + s · iσ^b`, `c² + s² = 1`, are special unitary
(`Matrix.cos_smul_one_add_sin_smul_I_smul_pauli_mem_specialUnitaryGroup`), and the addition
formulas of `cos`, `sin` are the group law. Its tangent at `0` is `iσ^b`, entrywise
(`Matrix.hasDerivAt_pauliChar_apply`), and the generators have Casimir `∑_b (iσ^b)² = −3`
(`Matrix.sum_I_smul_pauli_mul_self`). Moving a link variable `U ↦ e^{isσ^b} U` along these
subgroups gives the link derivations `∂^b_ℓ` of [CA] Def. 10.1.
-/

@[expose] public section

open Complex

namespace Matrix

/-- `(iσ^b)² = −1`. -/
theorem I_smul_pauli_mul_self (b : Fin 3) : (I • pauli b) * (I • pauli b) = -1 := by
  rw [smul_mul_smul_comm, pauli_mul_self, I_mul_I, neg_one_smul]

/-- **The Casimir of `su(2)`** in the generators `iσ^b`: `∑_b (iσ^b)² = −3`. -/
theorem sum_I_smul_pauli_mul_self :
    ∑ b, (I • pauli b) * (I • pauli b) = -((3 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  simp only [I_smul_pauli_mul_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  push_cast
  rw [neg_smul, smul_neg, ← Nat.cast_smul_eq_nsmul ℂ]
  norm_num

/-- `star (iσ^b) = −iσ^b`. -/
theorem star_I_smul_pauli (b : Fin 3) : star (I • pauli b) = -(I • pauli b) := by
  rw [star_smul, star_def, conj_I, star_eq_conjTranspose, (isHermitian_pauli b).eq, neg_smul]

/-- **Unit quaternions along `iσ^b` are special unitary**: `c + s · iσ^b ∈ SU(2)` for real
`c² + s² = 1`. -/
theorem smul_one_add_smul_I_smul_pauli_mem_specialUnitaryGroup (b : Fin 3) {c s : ℝ}
    (h : c ^ 2 + s ^ 2 = 1) :
    (c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (s : ℂ) • (I • pauli b) ∈
      specialUnitaryGroup (Fin 2) ℂ := by
  have hc : ((c : ℂ) ^ 2 + (s : ℂ) ^ 2) = 1 := by exact_mod_cast h
  refine mem_specialUnitaryGroup_iff.2 ⟨mem_unitaryGroup_iff'.2 ?_, ?_⟩
  · rw [star_add, star_smul, star_smul, star_one, star_I_smul_pauli, star_def, conj_ofReal,
      conj_ofReal]
    simp only [add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, smul_neg, neg_mul, I_mul_I,
      pauli_mul_self]
    have h1 : (c : ℂ) * c + s * s = 1 := by linear_combination hc
    calc _ = ((c : ℂ) * c + s * s) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by module
      _ = 1 := by rw [h1, one_smul]
  · fin_cases b <;>
      simp only [coe_smul, pauli, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        cons_val, cons_val_zero, cons_val_one, cons_val', cons_val_fin_one, smul_of, smul_cons,
        smul_eq_mul, smul_empty, mul_zero, mul_one, mul_neg, I_mul_I, neg_neg, det_fin_two,
        Matrix.add_apply, Matrix.smul_apply, one_apply_eq, one_apply_ne, real_smul, of_apply,
        add_zero, zero_add,
        ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, smul_zero, sub_neg_eq_add,
        sub_zero] <;>
      first
        | linear_combination hc
        | linear_combination hc - (s : ℂ) ^ 2 * I_sq

/-- **The one-parameter subgroup `s ↦ e^{isσ^b}` of `SU(2)`**, in the closed form
`cos s + sin s · iσ^b`. -/
noncomputable def pauliChar (b : Fin 3) : AddChar ℝ (specialUnitaryGroup (Fin 2) ℂ) where
  toFun s := ⟨(Real.cos s : ℂ) • 1 + (Real.sin s : ℂ) • (I • pauli b),
    smul_one_add_smul_I_smul_pauli_mem_specialUnitaryGroup b (Real.cos_sq_add_sin_sq s)⟩
  map_zero_eq_one' := by
    ext1
    simp
  map_add_eq_mul' s t := by
    ext1
    simp only [Submonoid.coe_mul, Real.cos_add, Real.sin_add, add_mul, mul_add,
      smul_mul_smul_comm, one_mul, mul_one, I_mul_I, pauli_mul_self]
    push_cast
    module

@[simp] theorem coe_pauliChar (b : Fin 3) (s : ℝ) :
    (pauliChar b s : Matrix (Fin 2) (Fin 2) ℂ) =
      (Real.cos s : ℂ) • 1 + (Real.sin s : ℂ) • (I • pauli b) :=
  rfl

/-- **The tangent of `e^{isσ^b}` at `0` is `iσ^b`**, entrywise. -/
theorem hasDerivAt_pauliChar_apply (b : Fin 3) (i j : Fin 2) :
    HasDerivAt (fun s ↦ (pauliChar b s : Matrix (Fin 2) (Fin 2) ℂ) i j) ((I • pauli b) i j) 0 := by
  have h := ((Real.hasDerivAt_cos 0).ofReal_comp.mul_const
    ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j)).fun_add
      ((Real.hasDerivAt_sin 0).ofReal_comp.mul_const ((I • pauli b) i j))
  simpa using h

end Matrix
