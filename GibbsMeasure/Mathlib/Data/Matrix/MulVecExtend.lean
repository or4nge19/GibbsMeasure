/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.Group.Action.Faithful
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Matrix multiplication on zero-extended vectors

The row and column inclusions can have unrelated index types.
-/

@[expose] public section

namespace Matrix

open Function

variable {m n p q R : Type*} [Fintype n] [Fintype q] [NonUnitalNonAssocSemiring R]

/-- Selecting columns amounts to extending the input by zero. -/
theorem submatrix_mulVec_eq_mulVec_extend {e : n → q} (he : Injective e) (r : m → p)
    (B : Matrix p q R) (v : n → R) :
    B.submatrix r e *ᵥ v = fun i ↦ (B *ᵥ extend e v 0) (r i) := by
  funext i
  simp only [mulVec, dotProduct, submatrix_apply]
  refine Fintype.sum_of_injective e he _ _ ?_ ?_
  · intro j hj
    rw [extend_apply' _ _ _ hj, Pi.zero_apply, mul_zero]
  · intro j
    rw [he.extend_apply]

theorem submatrix_id_mulVec_eq_mulVec_extend {e : n → q} (he : Injective e)
    (B : Matrix p q R) (v : n → R) : B.submatrix id e *ᵥ v = B *ᵥ extend e v 0 :=
  submatrix_mulVec_eq_mulVec_extend he id B v

/-- Multiplication commutes with zero extension of the output coordinates. -/
theorem extend_mulVec {ι κ η R : Type*} [Fintype η] [NonUnitalNonAssocSemiring R]
    (e : κ → ι) (he : Function.Injective e)
    (A : Matrix κ η R) (v : η → R) :
    (fun x y ↦ Function.extend e (fun z ↦ A z y) 0 x) *ᵥ v =
      Function.extend e (A *ᵥ v) 0 := by
  classical
  ext x
  by_cases hx : x ∈ Set.range e
  · obtain ⟨z, rfl⟩ := hx
    simp only [mulVec, dotProduct, he.extend_apply]
  · simp only [mulVec, dotProduct, Function.extend_apply' _ _ _ hx, Pi.zero_apply,
      zero_mul, Finset.sum_const_zero]

/-- Testing each column against every right factor avoids assuming a unit. -/
theorem mulVec_extend_eq_extend_iff [FaithfulSMul R R]
    {f : m → p} {g : n → q} (hf : Injective f) (hg : Injective g)
    {A : Matrix p q R} {B : Matrix m n R} :
    (∀ v, A *ᵥ extend g v 0 = extend f (B *ᵥ v) 0) ↔
      (∀ i j, A (f i) (g j) = B i j) ∧ (∀ i ∉ Set.range f, ∀ j, A i (g j) = 0) := by
  classical
  let C : Matrix p n R := fun i j ↦ extend f (fun k ↦ B k j) 0 i
  have hC : (∀ v, A *ᵥ extend g v 0 = extend f (B *ᵥ v) 0) ↔ A.submatrix id g = C := by
    simp_rw [← submatrix_id_mulVec_eq_mulVec_extend hg, ← extend_mulVec f hf]
    change (∀ v, A.submatrix id g *ᵥ v = C *ᵥ v) ↔ _
    refine ⟨fun h ↦ ?_, fun h v ↦ by rw [h]⟩
    ext i j
    apply eq_of_smul_eq_smul (α := R)
    intro r
    have hr := h (Pi.single j r)
    rw [mulVec_single, mulVec_single] at hr
    exact congrFun hr i
  rw [hC]
  constructor
  · intro h
    have he (i j) : A i (g j) = C i j := congrFun (congrFun h i) j
    exact ⟨fun i j ↦ (he (f i) j).trans (hf.extend_apply (fun k ↦ B k j) 0 i),
      fun i hi j ↦ (he i j).trans (extend_apply' (fun k ↦ B k j) (0 : p → R) i hi)⟩
  · rintro ⟨h, h₀⟩
    ext i j
    by_cases hi : i ∈ Set.range f
    · obtain ⟨i, rfl⟩ := hi
      exact (h i j).trans (hf.extend_apply (fun k ↦ B k j) 0 i).symm
    · exact (h₀ i hi j).trans (extend_apply' (fun k ↦ B k j) (0 : p → R) i hi).symm

end Matrix
