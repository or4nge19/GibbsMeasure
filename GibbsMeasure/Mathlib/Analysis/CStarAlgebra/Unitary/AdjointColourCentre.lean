/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.AdjointColour
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.TracelessAdjointColour

/-!
# The adjoint colour on the centre

In a trace-orthonormal basis adapted to the centre, `selfAdjoint.adjointColour` is block diagonal,
the identity on the centre, and on `Matrix n n ℂ` its trace-zero block is
`Matrix.tracelessAdjointColour`.
-/

@[expose] public section

namespace selfAdjoint

/-- **`Ad u` fixes a central basis vector**: if `b j = c • 1`, the adjoint colour sends the
coordinate vector of `j` to itself. -/
theorem adjointColour_single_of_eq_smul_one {A : Type*} [CStarAlgebra A] {κ : Type*} [Fintype κ]
    [DecidableEq κ] (b : Module.Basis κ ℝ (selfAdjoint A)) {τ : A →L[ℝ] ℝ}
    (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) (u : unitary A) {j : κ}
    {c : ℝ} (hj : (b j : A) = c • 1) :
    (adjointColour b τ hτ hb u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
      (EuclideanSpace.single j 1) = EuclideanSpace.single j 1 := by
  have hfix : unitaryConjLinear u (b j) = b j := by
    refine Subtype.ext ?_
    rw [coe_unitaryConjLinear_apply, hj, mul_smul_comm, mul_one, smul_mul_assoc,
      Unitary.mul_star_self_of_mem u.2]
  ext i
  rw [adjointColour_apply_single, LinearMap.toMatrix_apply, hfix, Module.Basis.repr_self]
  by_cases h : i = j
  · subst h
    simp
  · simp [h]

/-- **`Ad u` has no entry from a trace-zero basis vector into a central coordinate**: if
`b i = c • 1` and `τ (b j) = 0`, the `i`-th coordinate of the image of the coordinate vector of
`j` vanishes (`τ (u b_j u⋆) = τ (b_j)`). -/
theorem adjointColour_apply_single_eq_zero_of_eq_smul_one {A : Type*} [CStarAlgebra A]
    {κ : Type*} [Fintype κ] [DecidableEq κ] (b : Module.Basis κ ℝ (selfAdjoint A))
    {τ : A →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) (u : unitary A) {i j : κ}
    {c : ℝ} (hi : (b i : A) = c • 1) (hj : τ (b j : A) = 0) :
    (adjointColour b τ hτ hb u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
      (EuclideanSpace.single j 1) i = 0 := by
  have hX : τ ((u : A) * (b j : A) * star (u : A)) = 0 := by
    rw [mul_assoc, hτ, mul_assoc, Unitary.star_mul_self_of_mem u.2, mul_one, hj]
  rw [adjointColour_apply_single, LinearMap.toMatrix_apply, repr_eq_trace_mul b hb,
    coe_unitaryConjLinear_apply, hi, smul_mul_assoc, one_mul, map_smul, hX, smul_zero,
    Complex.ofReal_zero]

open scoped Matrix.Norms.L2Operator in
/-- **The traceless block of `Ad u` is the traceless adjoint colour**: for a basis `b` of the
Hermitian matrices indexed by `κ₀ ⊕ Unit` whose vectors `b (inl a)` are those of a basis `β` of the
traceless Hermitian matrices, the entry of `Ad u` at `(inl a, inl a')` is the entry of
`Matrix.tracelessAdjointColour β` at `(a, a')`. -/
theorem adjointColour_apply_single_inl {n κ₀ : Type*} [Fintype n] [DecidableEq n] [Fintype κ₀]
    [DecidableEq κ₀] (b : Module.Basis (κ₀ ⊕ Unit) ℝ (selfAdjoint (Matrix n n ℂ)))
    {τ : Matrix n n ℂ →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : Matrix n n ℂ) * b a') = if a = a' then 1 else 0)
    (β : Module.Basis κ₀ ℝ (Matrix.tracelessSelfAdjoint n)) {c : ℂ}
    (hβ : ∀ a a', ((β a : Matrix n n ℂ) * β a').trace = if a = a' then c else 0) (hc : c ≠ 0)
    (hbβ : ∀ a, (b (Sum.inl a) : Matrix n n ℂ) = β a) (u : unitary (Matrix n n ℂ))
    (a a' : κ₀) :
    (adjointColour b τ hτ hb u :
        EuclideanSpace ℂ (κ₀ ⊕ Unit) →L[ℂ] EuclideanSpace ℂ (κ₀ ⊕ Unit))
        (EuclideanSpace.single (Sum.inl a') 1) (Sum.inl a) =
      (Matrix.tracelessAdjointColour β hβ hc u : EuclideanSpace ℂ κ₀ →L[ℂ] EuclideanSpace ℂ κ₀)
        (EuclideanSpace.single a' 1) a := by
  rw [adjointColour_apply_single, Matrix.tracelessAdjointColour_apply_single,
    LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
  congr 1
  have hs := congrArg (fun X : Matrix.tracelessSelfAdjoint n ↦ (X : Matrix n n ℂ))
    (β.sum_repr (Matrix.tracelessUnitaryConj u (β a')))
  simp only [Submodule.coe_sum, Submodule.coe_smul,
    Matrix.coe_tracelessUnitaryConj_apply] at hs
  have he : unitaryConjLinear u (b (Sum.inl a')) = ∑ i, (Sum.elim
      (β.repr (Matrix.tracelessUnitaryConj u (β a'))) 0 : κ₀ ⊕ Unit → ℝ) i • b i := by
    refine Subtype.ext ?_
    rw [coe_unitaryConjLinear_apply, hbβ, ← hs, AddSubmonoidClass.coe_finsetSum,
      Fintype.sum_sum_type]
    simp [selfAdjoint.val_smul, hbβ]
  rw [he, Module.Basis.repr_sum_self]
  rfl

end selfAdjoint

/-- info:
'selfAdjoint.adjointColour_single_of_eq_smul_one' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms selfAdjoint.adjointColour_single_of_eq_smul_one

/-- info:
'selfAdjoint.adjointColour_apply_single_eq_zero_of_eq_smul_one' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms selfAdjoint.adjointColour_apply_single_eq_zero_of_eq_smul_one

/-- info:
'selfAdjoint.adjointColour_apply_single_inl' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms selfAdjoint.adjointColour_apply_single_inl
