/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.ConjRepRestrict
public import GibbsMeasure.Mathlib.Analysis.Matrix.HermitianTraceBasis

/-!
# Orthonormal bases for a definite trace form

For a real trace `τ` of a finite-dimensional C⋆-algebra the form `τ (x y)` on a real subspace has an
orthonormal basis if it is positive definite there; on the self-adjoint elements also conversely.

* `Submodule.exists_basis_of_trace_mul_self_pos`: on a real subspace;
* `selfAdjoint.exists_basis_of_trace_mul_self_pos`, `selfAdjoint.trace_mul_self_pos_of_basis`;
* `Matrix.re_map_mul_self_pos_of_tracial`: a nonzero positive tracial functional on matrices.
-/

@[expose] public section

/-- **An orthonormal basis of a subspace on which the trace form is positive definite**: for a real
trace `τ` and a finite-dimensional real subspace `𝔤` with `0 < τ (x x)` for `x ≠ 0` in `𝔤`. -/
theorem Submodule.exists_basis_of_trace_mul_self_pos {A : Type*} [CStarAlgebra A] {τ : A →L[ℝ] ℝ}
    {𝔤 : Submodule ℝ A} [FiniteDimensional ℝ 𝔤] (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (h0 : ∀ x ∈ 𝔤, x ≠ 0 → 0 < τ (x * x)) :
    ∃ (η : Type) (_ : Fintype η) (_ : DecidableEq η) (B : Module.Basis η ℝ 𝔤),
      ∀ i j, τ ((B i : A) * B j) = if i = j then 1 else 0 := by
  let F : LinearMap.BilinForm ℝ 𝔤 :=
    LinearMap.mk₂ ℝ (fun x y ↦ τ ((x : A) * y))
      (fun _ _ _ ↦ by rw [Submodule.coe_add, add_mul, map_add])
      (fun _ _ _ ↦ by rw [Submodule.coe_smul, smul_mul_assoc, map_smul])
      (fun _ _ _ ↦ by rw [Submodule.coe_add, mul_add, map_add])
      (fun _ _ _ ↦ by rw [Submodule.coe_smul, mul_smul_comm, map_smul])
  have hs : LinearMap.IsSymm F := ⟨fun x y ↦ hτ x y⟩
  obtain ⟨b, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis hs
  have hd (i) : 0 < F (b i) (b i) :=
    h0 _ (b i).2 fun h ↦ b.ne_zero i (Subtype.ext h)
  let w := fun i ↦ (Real.sqrt (F (b i) (b i)))⁻¹
  have hw (i) : IsUnit (w i) := (inv_pos.mpr (Real.sqrt_pos.mpr (hd i))).ne'.isUnit
  refine ⟨_, inferInstance, inferInstance, b.isUnitSMul hw, fun i j ↦ ?_⟩
  change F (b.isUnitSMul hw i) (b.isUnitSMul hw j) = _
  rw [Module.Basis.isUnitSMul_apply, Module.Basis.isUnitSMul_apply,
    LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right]
  split_ifs with h
  · subst j
    dsimp only [w]
    rw [← _root_.mul_assoc, ← mul_inv, Real.mul_self_sqrt (hd i).le]
    exact inv_mul_cancel₀ (hd i).ne'
  · rw [LinearMap.isOrthoᵢ_def.mp hv i j h, mul_zero, mul_zero]

namespace selfAdjoint

variable {A : Type*} [CStarAlgebra A] {τ : A →L[ℝ] ℝ}

/-- A positive definite trace form on the self-adjoint elements has an orthonormal basis. -/
theorem exists_basis_of_trace_mul_self_pos [FiniteDimensional ℂ A]
    (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (h0 : ∀ x : selfAdjoint A, x ≠ 0 → 0 < τ ((x : A) * x)) :
    ∃ (η : Type) (_ : Fintype η) (_ : DecidableEq η) (B : Module.Basis η ℝ (selfAdjoint A)),
      ∀ i j, τ ((B i : A) * B j) = if i = j then 1 else 0 := by
  have : FiniteDimensional ℝ A := FiniteDimensional.complexToReal A
  have : FiniteDimensional ℝ (selfAdjoint.submodule ℝ A) :=
    FiniteDimensional.finiteDimensional_submodule _
  exact Submodule.exists_basis_of_trace_mul_self_pos (𝔤 := selfAdjoint.submodule ℝ A) hτ
    fun x hx h ↦ h0 ⟨x, hx⟩ fun hh ↦ h (congrArg Subtype.val hh)

/-- The trace form is positive definite if it has an orthonormal basis. -/
theorem trace_mul_self_pos_of_basis {κ : Type*} [Finite κ] [DecidableEq κ]
    (b : Module.Basis κ ℝ (selfAdjoint A))
    (hb : ∀ i j, τ ((b i : A) * b j) = if i = j then 1 else 0) (x : selfAdjoint A) (hx : x ≠ 0) :
    0 < τ ((x : A) * x) := by
  let := Fintype.ofFinite κ
  have h := Submodule.trace_mul_eq_sum_repr_mul (𝔤 := selfAdjoint.submodule ℝ A) (b := b) hb x x
  rw [h]
  refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _) fun h0 ↦ hx ?_
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ mul_self_nonneg _).1 h0.symm
  exact b.repr.map_eq_zero_iff.1 (Finsupp.ext fun i ↦ mul_self_eq_zero.1 (h1 i (Finset.mem_univ i)))

end selfAdjoint

namespace Matrix

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n]

/-- A nonzero positive tracial functional on the complex matrices is definite on the self-adjoint
matrices. -/
theorem re_map_mul_self_pos_of_tracial (τ : Matrix n n ℂ →ₚ[ℂ] ℂ)
    (htr : ∀ X Y, τ (X * Y) = τ (Y * X)) (hτ : Nonempty n → τ ≠ 0)
    (X : selfAdjoint (Matrix n n ℂ)) (hX : X ≠ 0) : 0 < (τ ((X : Matrix n n ℂ) * X)).re := by
  classical
  obtain ⟨c, hc, h⟩ := exists_pos_mul_trace_of_tracial τ htr hτ
  have hp : 0 < ((X : Matrix n n ℂ)ᴴ * X).trace :=
    lt_of_le_of_ne (posSemidef_conjTranspose_mul_self _).trace_nonneg
      fun hz ↦ hX (Subtype.ext (trace_conjTranspose_mul_self_eq_zero_iff.mp hz.symm))
  rw [show (X : Matrix n n ℂ)ᴴ = X from X.property] at hp
  rw [h, ← Complex.real_smul, Complex.smul_re, smul_eq_mul]
  exact mul_pos hc (Complex.pos_iff.mp hp).1

end Matrix
