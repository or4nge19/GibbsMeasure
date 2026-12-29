/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.PauliTrace
public import Mathlib.Algebra.QuaternionBasis
public import Mathlib.Analysis.Quaternion

/-!
# The Quaternions as `2 × 2` Complex Matrices

The Pauli frame `iσ₃, iσ₂, iσ₁` is a quaternion basis of `M₂(ℂ)` over `ℝ`
(`Matrix.pauliQuaternionBasis`), so `QuaternionAlgebra.Basis.liftHom` gives the `ℝ`-algebra map
`Matrix.quaternionToMatrix : ℍ[ℝ] →ₐ[ℝ] M₂(ℂ)`,
`a + b i + c j + d k ↦ !![a + b i, c + d i; −c + d i, a − b i]` (`quaternionToMatrix_apply`).
It is injective with left inverse `Matrix.toQuaternion` (the first row), carries `star` to the
conjugate transpose, `2 re` to the trace and `normSq` to the determinant
(`quaternionToMatrix_star`, `trace_quaternionToMatrix`, `det_quaternionToMatrix`). Every element
of `SU(2)` is the image of a unit quaternion (`quaternionToMatrix_toQuaternion_of_mem`,
`normSq_toQuaternion_of_mem`), and `toQuaternion` is multiplicative and `star`-preserving on
`SU(2)` (`toQuaternion_mul_of_mem`, `toQuaternion_star_of_mem`): `SU(2)` is the unit sphere of
`ℍ`, and `Re tr (W W'⋆) = 2 ⟪W, W'⟫` (`re_trace_quaternionToMatrix_mul_star`). The
quaternionic structure `M ↦ J M̄ J⋆`, `J = [[0, 1], [-1, 0]]`, is `M ↦ (adj M)⋆`
(`fin_two_mul_map_star_mul_eq_star_adjugate`).
-/

@[expose] public section

noncomputable section

open Complex Quaternion
open scoped ComplexConjugate

namespace Matrix

/-- The Pauli quaternion basis `i ↦ iσ₃`, `j ↦ iσ₂`, `k ↦ iσ₁` of `M₂(ℂ)` over `ℝ`. -/
def pauliQuaternionBasis :
    QuaternionAlgebra.Basis (Matrix (Fin 2) (Fin 2) ℂ) (-1 : ℝ) 0 (-1) where
  i := I • pauli 2
  j := I • pauli 1
  k := I • pauli 0
  i_mul_i := by rw [I_smul_pauli_mul_self]; simp
  j_mul_j := by rw [I_smul_pauli_mul_self]; simp
  i_mul_j := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]
  j_mul_i := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]

/-- **The quaternions as `2 × 2` complex matrices**: the `ℝ`-algebra map
`a + b i + c j + d k ↦ a + b iσ₃ + c iσ₂ + d iσ₁`. -/
def quaternionToMatrix : ℍ[ℝ] →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  pauliQuaternionBasis.liftHom

theorem quaternionToMatrix_apply (x : ℍ[ℝ]) :
    quaternionToMatrix x = !![⟨x.re, x.imI⟩, ⟨x.imJ, x.imK⟩; ⟨-x.imJ, x.imK⟩, ⟨x.re, -x.imI⟩] := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [quaternionToMatrix, QuaternionAlgebra.Basis.lift, pauliQuaternionBasis, pauli,
      Algebra.algebraMap_eq_smul_one] <;> apply Complex.ext <;> simp

theorem quaternionToMatrix_star (x : ℍ[ℝ]) :
    quaternionToMatrix (star x) = star (quaternionToMatrix x) := by
  rw [quaternionToMatrix_apply, quaternionToMatrix_apply, star_eq_conjTranspose]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [conjTranspose_apply] <;> apply Complex.ext <;> simp

theorem trace_quaternionToMatrix (x : ℍ[ℝ]) :
    trace (quaternionToMatrix x) = ((2 * x.re : ℝ) : ℂ) := by
  rw [quaternionToMatrix_apply, trace_fin_two]
  apply Complex.ext <;> simp
  ring

theorem det_quaternionToMatrix (x : ℍ[ℝ]) :
    det (quaternionToMatrix x) = ((Quaternion.normSq x : ℝ) : ℂ) := by
  rw [quaternionToMatrix_apply, det_fin_two, normSq_def']
  apply Complex.ext <;> simp [sq] <;> ring

/-- The quaternion of a `2 × 2` complex matrix: its first row read as `a + b i + c j + d k`. -/
def toQuaternion (M : Matrix (Fin 2) (Fin 2) ℂ) : ℍ[ℝ] :=
  ⟨(M 0 0).re, (M 0 0).im, (M 0 1).re, (M 0 1).im⟩

@[simp] theorem toQuaternion_quaternionToMatrix (x : ℍ[ℝ]) :
    toQuaternion (quaternionToMatrix x) = x := by
  rw [quaternionToMatrix_apply]
  ext <;> simp [toQuaternion]

theorem quaternionToMatrix_injective : Function.Injective quaternionToMatrix :=
  Function.LeftInverse.injective toQuaternion_quaternionToMatrix

/-- A matrix of quaternion type `!![α, β; -β̄, ᾱ]` is the image of its quaternion. -/
theorem quaternionToMatrix_toQuaternion {M : Matrix (Fin 2) (Fin 2) ℂ}
    (h₁₁ : M 1 1 = conj (M 0 0)) (h₁₀ : M 1 0 = -conj (M 0 1)) :
    quaternionToMatrix (toQuaternion M) = M := by
  rw [quaternionToMatrix_apply]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [toQuaternion, h₁₁, h₁₀] <;> apply Complex.ext <;> simp

/-- Every element of `SU(2)` is of quaternion type. -/
theorem quaternionToMatrix_toQuaternion_of_mem {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : M ∈ specialUnitaryGroup (Fin 2) ℂ) : quaternionToMatrix (toQuaternion M) = M := by
  have h := star_eq_adjugate_of_mem_specialUnitaryGroup hM
  rw [adjugate_fin_two] at h
  have h00 := congr_fun (congr_fun h 0) 0
  have h01 := congr_fun (congr_fun h 1) 0
  simp at h00 h01
  refine quaternionToMatrix_toQuaternion ?_ ?_
  · exact h00.symm
  · rw [h01, neg_neg]

/-- The quaternion of an element of `SU(2)` is a unit quaternion. -/
theorem normSq_toQuaternion_of_mem {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : M ∈ specialUnitaryGroup (Fin 2) ℂ) : Quaternion.normSq (toQuaternion M) = 1 := by
  have h := det_quaternionToMatrix (toQuaternion M)
  rw [quaternionToMatrix_toQuaternion_of_mem hM, (mem_specialUnitaryGroup_iff.1 hM).2] at h
  exact_mod_cast h.symm

theorem toQuaternion_mul_of_mem {M N : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : M ∈ specialUnitaryGroup (Fin 2) ℂ) (hN : N ∈ specialUnitaryGroup (Fin 2) ℂ) :
    toQuaternion (M * N) = toQuaternion M * toQuaternion N := by
  conv_lhs => rw [← quaternionToMatrix_toQuaternion_of_mem hM,
    ← quaternionToMatrix_toQuaternion_of_mem hN, ← map_mul]
  exact toQuaternion_quaternionToMatrix _

theorem toQuaternion_star_of_mem {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : M ∈ specialUnitaryGroup (Fin 2) ℂ) : toQuaternion (star M) = star (toQuaternion M) := by
  conv_lhs => rw [← quaternionToMatrix_toQuaternion_of_mem hM, ← quaternionToMatrix_star]
  exact toQuaternion_quaternionToMatrix _

/-- **Unit quaternions are special unitary**: `normSq x = 1` puts `Q(x)` in `SU(2)`. -/
theorem quaternionToMatrix_mem_specialUnitaryGroup {x : ℍ[ℝ]} (h : Quaternion.normSq x = 1) :
    quaternionToMatrix x ∈ specialUnitaryGroup (Fin 2) ℂ := by
  refine mem_specialUnitaryGroup_iff.2 ⟨mem_unitaryGroup_iff.2 ?_, ?_⟩
  · rw [← quaternionToMatrix_star, ← map_mul, Quaternion.self_mul_star, h, Quaternion.coe_one,
      map_one]
  · rw [det_quaternionToMatrix, h]
    simp

/-- `Re tr (Q(x) Q(y)⋆) = 2 ⟪x, y⟫`. -/
theorem re_trace_quaternionToMatrix_mul_star (x y : ℍ[ℝ]) :
    (trace (quaternionToMatrix x * star (quaternionToMatrix y))).re = 2 * (x * star y).re := by
  rw [← quaternionToMatrix_star, ← map_mul, trace_quaternionToMatrix, ofReal_re]

theorem re_trace_quaternionToMatrix (x : ℍ[ℝ]) :
    (trace (quaternionToMatrix x)).re = 2 * x.re := by
  rw [trace_quaternionToMatrix, ofReal_re]

/-- **The quaternionic structure of `ℂ²`**: `J M̄ J⋆ = (adj M)⋆` for `J = [[0, 1], [-1, 0]]`; on a
unitary `V` this is `conj (det V) • V` (`star_adjugate_of_mem_unitaryGroup`), so it fixes
`SU(2)`. -/
theorem fin_two_mul_map_star_mul_eq_star_adjugate (M : Matrix (Fin 2) (Fin 2) ℂ) :
    !![0, 1; -1, 0] * M.map star * !![0, -1; 1, 0] = star M.adjugate := by
  rw [adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Matrix.vecMul, dotProduct]

end Matrix
