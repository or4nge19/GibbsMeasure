/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.Pauli
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.TracelessPart

/-!
# Commutators with the self-adjoint `2 × 2` matrices

* `Matrix.map_lie_mul_tracelessPartCLM`: a real trace does not see the scalar part against a
  commutator, `τ (⁅x, y⁆ π z) = τ (⁅x, y⁆ z)` for the traceless part `π`.
* `Matrix.eq_zero_of_trace_eq_zero_of_commute_pauli`: a traceless `2 × 2` matrix commuting with
  `σ₁` and `σ₃` is `0`.
* `Matrix.exists_lie_ne_zero_of_trace_eq_zero`: a nonzero traceless `2 × 2` matrix fails to commute
  with some vector of every real basis of the self-adjoint matrices.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace Matrix

/-- **A real trace does not see the scalar part against a commutator**: for a real-linear `τ` with
`τ (x y) = τ (y x)`, `τ (⁅x, y⁆ π z) = τ (⁅x, y⁆ z)`, `π` the traceless part. -/
theorem map_lie_mul_tracelessPartCLM {n : Type*} [Fintype n] [DecidableEq n]
    (τ : Matrix n n ℂ →L[ℝ] ℝ) (hτ : ∀ x y, τ (x * y) = τ (y * x)) (x y z : Matrix n n ℂ) :
    τ (⁅x, y⁆ * tracelessPartCLM n z) = τ (⁅x, y⁆ * z) := by
  have h0 : τ ((z.trace / Fintype.card n) • ⁅x, y⁆) = 0 := by
    have e : (z.trace / Fintype.card n) • ⁅x, y⁆ = ⁅(z.trace / Fintype.card n) • x, y⁆ := by
      rw [Ring.lie_def, Ring.lie_def, smul_sub, smul_mul_assoc, mul_smul_comm]
    rw [e, Ring.lie_def, map_sub, hτ, sub_self]
  rw [tracelessPartCLM_apply, mul_sub, mul_smul_comm, mul_one, map_sub, h0, sub_zero]

/-- **A traceless `2 × 2` complex matrix commuting with `σ₁` and `σ₃` is `0`.** -/
theorem eq_zero_of_trace_eq_zero_of_commute_pauli {z : Matrix (Fin 2) (Fin 2) ℂ}
    (htr : z.trace = 0) (h₁ : z * pauli 0 = pauli 0 * z) (h₃ : z * pauli 2 = pauli 2 * z) :
    z = 0 := by
  have e₁ : z 0 0 = z 1 1 := by
    simpa [pauli, Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h₁ 0) 1
  have e₂ : -z 0 1 = z 0 1 := by
    simpa [pauli, Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h₃ 0) 1
  have e₃ : z 1 0 = -z 1 0 := by
    simpa [pauli, Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h₃ 1) 0
  rw [trace_fin_two] at htr
  have h00 : z 0 0 = 0 := by linear_combination (1 / 2 : ℂ) * htr + (1 / 2 : ℂ) * e₁
  have h01 : z 0 1 = 0 := by linear_combination (-1 / 2 : ℂ) * e₂
  have h10 : z 1 0 = 0 := by linear_combination (1 / 2 : ℂ) * e₃
  have h11 : z 1 1 = 0 := by linear_combination (1 / 2 : ℂ) * htr - (1 / 2 : ℂ) * e₁
  ext i j
  fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · exact h10
  · exact h11

/-- **A nonzero traceless `2 × 2` matrix fails to commute with some basis vector**, for every real
basis `b` of the self-adjoint matrices. -/
theorem exists_lie_ne_zero_of_trace_eq_zero {κ : Type*} [Finite κ]
    (b : Module.Basis κ ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)))
    {z : Matrix (Fin 2) (Fin 2) ℂ} (htr : z.trace = 0) (hz : z ≠ 0) :
    ∃ a, ⁅z, (b a : Matrix (Fin 2) (Fin 2) ℂ)⁆ ≠ 0 := by
  have := Fintype.ofFinite κ
  by_contra hne
  have hc (a : κ) : z * (b a : Matrix (Fin 2) (Fin 2) ℂ) = (b a : Matrix (Fin 2) (Fin 2) ℂ) * z :=
    sub_eq_zero.1 ((Ring.lie_def _ _).symm.trans (not_not.1 (not_exists.1 hne a)))
  have hy (y : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) :
      z * (y : Matrix (Fin 2) (Fin 2) ℂ) = (y : Matrix (Fin 2) (Fin 2) ℂ) * z := by
    have hs := congrArg (fun w : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) ↦
      (w : Matrix (Fin 2) (Fin 2) ℂ)) (b.sum_repr y)
    simp only [AddSubmonoidClass.coe_finsetSum, selfAdjoint.val_smul] at hs
    rw [← hs, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [mul_smul_comm, smul_mul_assoc, hc a]
  exact hz (eq_zero_of_trace_eq_zero_of_commute_pauli htr
    (hy ⟨pauli 0, selfAdjoint.mem_iff.2 (isHermitian_pauli 0)⟩)
    (hy ⟨pauli 2, selfAdjoint.mem_iff.2 (isHermitian_pauli 2)⟩))

end Matrix

/-- info:
'Matrix.map_lie_mul_tracelessPartCLM'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.map_lie_mul_tracelessPartCLM

/-- info:
'Matrix.eq_zero_of_trace_eq_zero_of_commute_pauli'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.eq_zero_of_trace_eq_zero_of_commute_pauli

/-- info:
'Matrix.exists_lie_ne_zero_of_trace_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.exists_lie_ne_zero_of_trace_eq_zero
