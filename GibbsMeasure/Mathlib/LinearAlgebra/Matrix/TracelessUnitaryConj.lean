/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.MeasureTheory.Measure.Haar.SpecialUnitary

/-!
# The adjoint action of the unitary group on the traceless self-adjoint matrices

For a unitary `u`, the conjugation `X ↦ u X u⋆` preserves the traceless self-adjoint matrices
`Matrix.tracelessSelfAdjoint n` (the Lie algebra of `SU(n)` in the convention `U = exp (i X)`).

* `Matrix.tracelessUnitaryConj u`: this real linear map, the adjoint action `Ad u` on `𝔰𝔲(n)`; a
  monoid homomorphism in `u` (`tracelessUnitaryConj_mul`, `tracelessUnitaryConj_one`), with
  inverse `Ad u⋆` (`tracelessUnitaryConj_star_apply`).
* `Matrix.trace_mul_eq_mul_sum_repr_mul`: in a basis `β` orthogonal for the trace form with
  `tr (β a β a') = c δ_{a a'}`, `tr (X Y) = c ∑_a X_a Y_a`.
* `Matrix.transpose_toMatrix_tracelessUnitaryConj_mul_self`: for such a basis (`c ≠ 0`) the matrix
  of `Ad u` is orthogonal, and `Matrix.toMatrix_tracelessUnitaryConj_star`: the matrix of `Ad u⋆`
  is its transpose.

## Searches

Mathlib `d13f23b7`: `Unitary.conjStarAlgAut` (the conjugation on the whole algebra); no adjoint
action on the traceless self-adjoint matrices. The carrier: `selfAdjoint.unitaryConjLinear` and
`selfAdjoint.transpose_toMatrix_unitaryConjLinear_mul_self` (DetConj) are the same statements on the
whole self-adjoint part, whose bases are not bases of the traceless part.
-/

@[expose] public section

open Finset

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The conjugation by a unitary preserves the traceless self-adjoint matrices. -/
theorem unitary_mul_mul_star_mem_tracelessSelfAdjoint (u : unitary (Matrix n n ℂ))
    {X : Matrix n n ℂ} (hX : X ∈ tracelessSelfAdjoint n) :
    (u : Matrix n n ℂ) * X * star (u : Matrix n n ℂ) ∈ tracelessSelfAdjoint n :=
  ⟨hX.1.conjugate _, by rw [trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul, hX.2]⟩

/-- **The adjoint action of a unitary on the traceless self-adjoint matrices**,
`Ad u : X ↦ u X u⋆`, a real linear map. -/
noncomputable def tracelessUnitaryConj (u : unitary (Matrix n n ℂ)) :
    tracelessSelfAdjoint n →ₗ[ℝ] tracelessSelfAdjoint n where
  toFun X := ⟨(u : Matrix n n ℂ) * X * star (u : Matrix n n ℂ),
    unitary_mul_mul_star_mem_tracelessSelfAdjoint u X.2⟩
  map_add' X Y := Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul])
  map_smul' c X := Subtype.ext (by simp)

@[simp]
theorem coe_tracelessUnitaryConj_apply (u : unitary (Matrix n n ℂ))
    (X : tracelessSelfAdjoint n) :
    (tracelessUnitaryConj u X : Matrix n n ℂ) = u * X * star (u : Matrix n n ℂ) :=
  rfl

theorem tracelessUnitaryConj_mul (u v : unitary (Matrix n n ℂ)) :
    tracelessUnitaryConj (u * v) = tracelessUnitaryConj u ∘ₗ tracelessUnitaryConj v := by
  ext X : 2
  simp [Matrix.mul_assoc, star_mul]

@[simp]
theorem tracelessUnitaryConj_one : tracelessUnitaryConj (1 : unitary (Matrix n n ℂ)) =
    LinearMap.id := by
  ext X : 2
  simp

/-- `Ad u⋆ (Ad u X) = X`. -/
@[simp]
theorem tracelessUnitaryConj_star_apply (u : unitary (Matrix n n ℂ))
    (X : tracelessSelfAdjoint n) :
    tracelessUnitaryConj (star u) (tracelessUnitaryConj u X) = X := by
  rw [← LinearMap.comp_apply, ← tracelessUnitaryConj_mul, Unitary.star_mul_self,
    tracelessUnitaryConj_one, LinearMap.id_apply]

section Orthonormal

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {β : Module.Basis κ ℝ (tracelessSelfAdjoint n)}
  {c : ℂ}

omit [DecidableEq n] [DecidableEq κ] in
/-- An element of the traceless self-adjoint matrices in a real basis, as a complex matrix. -/
theorem coe_eq_sum_repr_smul (β : Module.Basis κ ℝ (tracelessSelfAdjoint n))
    (X : tracelessSelfAdjoint n) :
    (X : Matrix n n ℂ) = ∑ a, ((β.repr X a : ℝ) : ℂ) • (β a : Matrix n n ℂ) := by
  conv_lhs => rw [← β.sum_repr X]
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [← Complex.coe_smul]

omit [DecidableEq n] in
/-- **The trace form in an orthogonal basis**: if `tr (β a β a') = c δ_{a a'}`, then
`tr (X Y) = c ∑_a X_a Y_a` for traceless self-adjoint `X`, `Y`. -/
theorem trace_mul_eq_mul_sum_repr_mul
    (hβ : ∀ a a', ((β a : Matrix n n ℂ) * β a').trace = if a = a' then c else 0)
    (X Y : tracelessSelfAdjoint n) :
    ((X : Matrix n n ℂ) * Y).trace = c * ∑ a, ((β.repr X a * β.repr Y a : ℝ) : ℂ) := by
  rw [coe_eq_sum_repr_smul β X, coe_eq_sum_repr_smul β Y, Finset.sum_mul, trace_sum, mul_sum]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum, trace_sum, Finset.sum_eq_single a]
  · rw [smul_mul_smul_comm, trace_smul, hβ, ite_eq_left_iff.2 (fun h ↦ absurd rfl h),
      smul_eq_mul, Complex.ofReal_mul]
    ring
  · intro a' _ ha'
    rw [smul_mul_smul_comm, trace_smul, hβ, ite_eq_right_iff.2 (fun h ↦ absurd h.symm ha'),
      smul_zero]
  · intro h
    exact absurd (Finset.mem_univ a) h

/-- **The matrix of the adjoint action is orthogonal** in a basis orthogonal for the trace form
with a nonzero norm `tr (β a β a') = c δ_{a a'}`: `Rᵀ R = 1`. -/
theorem transpose_toMatrix_tracelessUnitaryConj_mul_self
    (hβ : ∀ a a', ((β a : Matrix n n ℂ) * β a').trace = if a = a' then c else 0) (hc : c ≠ 0)
    (u : unitary (Matrix n n ℂ)) :
    (LinearMap.toMatrix β β (tracelessUnitaryConj u))ᵀ *
      LinearMap.toMatrix β β (tracelessUnitaryConj u) = 1 := by
  ext a a'
  simp only [Matrix.mul_apply, Matrix.transpose_apply, LinearMap.toMatrix_apply]
  have hu : star (u : Matrix n n ℂ) * u = 1 := Unitary.star_mul_self_of_mem u.2
  have e := trace_mul_eq_mul_sum_repr_mul hβ (tracelessUnitaryConj u (β a))
    (tracelessUnitaryConj u (β a'))
  have e' : ((tracelessUnitaryConj u (β a) : Matrix n n ℂ) * tracelessUnitaryConj u (β a')).trace =
      ((β a : Matrix n n ℂ) * β a').trace := by
    rw [coe_tracelessUnitaryConj_apply, coe_tracelessUnitaryConj_apply]
    have h : (u : Matrix n n ℂ) * β a * star (u : Matrix n n ℂ) *
        ((u : Matrix n n ℂ) * β a' * star (u : Matrix n n ℂ)) =
        (u : Matrix n n ℂ) * ((β a : Matrix n n ℂ) * β a' * star (u : Matrix n n ℂ)) := by
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (star (u : Matrix n n ℂ)) (u : Matrix n n ℂ),
        hu, Matrix.one_mul]
    rw [h, trace_mul_comm, Matrix.mul_assoc, hu, Matrix.mul_one]
  rw [e', hβ] at e
  have hsum : (∑ x, β.repr (tracelessUnitaryConj u (β a)) x *
      β.repr (tracelessUnitaryConj u (β a')) x : ℝ) = if a = a' then 1 else 0 := by
    have e2 : c * (((∑ x, β.repr (tracelessUnitaryConj u (β a)) x *
        β.repr (tracelessUnitaryConj u (β a')) x : ℝ) : ℂ)) =
        c * (((if a = a' then 1 else 0 : ℝ)) : ℂ) := by
      rw [Complex.ofReal_sum, ← e]
      split_ifs <;> simp
    exact_mod_cast mul_left_cancel₀ hc e2
  rw [hsum, Matrix.one_apply]

/-- **The matrix of `Ad u⋆` is the transpose of that of `Ad u`** in a basis orthogonal for the
trace form with a nonzero norm. -/
theorem toMatrix_tracelessUnitaryConj_star
    (hβ : ∀ a a', ((β a : Matrix n n ℂ) * β a').trace = if a = a' then c else 0) (hc : c ≠ 0)
    (u : unitary (Matrix n n ℂ)) :
    LinearMap.toMatrix β β (tracelessUnitaryConj (star u)) =
      (LinearMap.toMatrix β β (tracelessUnitaryConj u))ᵀ := by
  have h1 : LinearMap.toMatrix β β (tracelessUnitaryConj (star u)) *
      LinearMap.toMatrix β β (tracelessUnitaryConj u) = 1 := by
    rw [← LinearMap.toMatrix_comp, ← tracelessUnitaryConj_mul, Unitary.star_mul_self,
      tracelessUnitaryConj_one, LinearMap.toMatrix_id]
  have h2 := transpose_toMatrix_tracelessUnitaryConj_mul_self hβ hc u
  have h3 : LinearMap.toMatrix β β (tracelessUnitaryConj u) *
      (LinearMap.toMatrix β β (tracelessUnitaryConj u))ᵀ = 1 := mul_eq_one_comm.1 h2
  calc LinearMap.toMatrix β β (tracelessUnitaryConj (star u))
      = LinearMap.toMatrix β β (tracelessUnitaryConj (star u)) *
          (LinearMap.toMatrix β β (tracelessUnitaryConj u) *
            (LinearMap.toMatrix β β (tracelessUnitaryConj u))ᵀ) := by rw [h3, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]

end Orthonormal

end Matrix
