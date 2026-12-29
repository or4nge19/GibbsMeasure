/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.Compact
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Algebra.Star.UnitaryStarAlgAut
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The conjugation by a unitary on the self-adjoint part has determinant `± 1`

In a finite-dimensional C⋆-algebra `A`, the conjugation `a ↦ u a u⋆` by a unitary `u` is a real
linear automorphism of the self-adjoint part (`selfAdjoint.unitaryConjLinear`). Its determinant
has absolute value one (`selfAdjoint.abs_det_unitaryConjLinear`): `u ↦ det (Ad u)` is a
continuous homomorphism from the compact unitary group (`unitary.compactSpace`) to `ℝ`, so its
values and those of their inverses are bounded, which forces `|det (Ad u)| = 1`. The matrix form
`selfAdjoint.abs_det_toMatrix_unitaryConjLinear` needs only a finite real basis of the self-adjoint
part: a C⋆-algebra with finite-dimensional self-adjoint part is finite-dimensional
(`selfAdjoint.finiteDimensional_of_finiteDimensional`, from `a = ℜ a + I ℑ a`).

In a basis orthonormal for a trace `τ`, `τ (x y) = ∑ x_a y_a`
(`selfAdjoint.trace_mul_eq_sum_repr_mul`) and the matrix of the conjugation is orthogonal
(`selfAdjoint.transpose_toMatrix_unitaryConjLinear_mul_self`).

Searched: Mathlib at the pin (`LinearMap.det`, `LinearMap.det_toMatrix`, `Continuous.matrix_det`,
`pow_unbounded_of_one_lt`, `realPart_add_I_smul_imaginaryPart`; no determinant of the adjoint
action of a unitary, no finite dimension from the self-adjoint part).
-/

@[expose] public section

namespace selfAdjoint

open ComplexStarModule

variable {A : Type*} [CStarAlgebra A]

/-- **A C⋆-algebra with finite-dimensional self-adjoint part is finite-dimensional**:
`(a, b) ↦ a + I b` maps two copies of the self-adjoint part onto it. -/
theorem finiteDimensional_of_finiteDimensional [FiniteDimensional ℝ (selfAdjoint A)] :
    FiniteDimensional ℂ A := by
  let v : selfAdjoint A →ₗ[ℝ] A :=
    { toFun := Subtype.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun c a ↦ val_smul c a }
  let f : selfAdjoint A × selfAdjoint A →ₗ[ℝ] A :=
    v.coprod (((Complex.I • LinearMap.id : A →ₗ[ℂ] A).restrictScalars ℝ) ∘ₗ v)
  have : FiniteDimensional ℝ A := Module.Finite.of_surjective f fun x ↦
    ⟨(ℜ x, ℑ x), by simpa [f, v] using realPart_add_I_smul_imaginaryPart x⟩
  exact Module.Finite.of_restrictScalars_finite ℝ ℂ A

/-- **The conjugation by a unitary on the self-adjoint part**, `a ↦ u a u⋆`, as a real linear
map. -/
noncomputable def unitaryConjLinear (u : unitary A) : selfAdjoint A →ₗ[ℝ] selfAdjoint A where
  toFun a := ⟨Unitary.conjStarAlgAut ℂ A u a, a.2.conjugate _⟩
  map_add' a b := Subtype.ext (by simp [mul_add, add_mul])
  map_smul' c a := Subtype.ext (by simp [selfAdjoint.val_smul])

@[simp]
theorem coe_unitaryConjLinear_apply (u : unitary A) (a : selfAdjoint A) :
    ((unitaryConjLinear u a : selfAdjoint A) : A) = (u : A) * a * star (u : A) :=
  rfl

theorem unitaryConjLinear_mul (u v : unitary A) :
    unitaryConjLinear (u * v) = unitaryConjLinear u ∘ₗ unitaryConjLinear v := by
  ext a
  simp [mul_assoc, star_mul]

theorem unitaryConjLinear_one : unitaryConjLinear (1 : unitary A) = LinearMap.id := by
  ext a
  simp

/-- **The determinant of the conjugation by a unitary has absolute value one**, in a
finite-dimensional C⋆-algebra. -/
theorem abs_det_unitaryConjLinear [FiniteDimensional ℂ A] (u : unitary A) :
    |LinearMap.det (unitaryConjLinear u)| = 1 := by
  -- the determinant as a monoid homomorphism
  let φ : unitary A →* ℝ :=
    { toFun := fun u ↦ LinearMap.det (unitaryConjLinear u)
      map_one' := by simp [unitaryConjLinear_one]
      map_mul' := fun u v ↦ by simp [unitaryConjLinear_mul, LinearMap.det_comp] }
  -- it is continuous: in a basis, its entries are continuous in `u`
  have : FiniteDimensional ℝ A := inferInstance
  have : FiniteDimensional ℝ (selfAdjoint A) :=
    FiniteDimensional.finiteDimensional_submodule (selfAdjoint.submodule ℝ A)
  let b := Module.finBasis ℝ (selfAdjoint A)
  have hφ : Continuous φ := by
    have h : (⇑φ : unitary A → ℝ) =
        fun u ↦ (LinearMap.toMatrix b b (unitaryConjLinear u)).det := by
      funext u
      exact (LinearMap.det_toMatrix b _).symm
    rw [h]
    refine Continuous.matrix_det (continuous_matrix fun i j ↦ ?_)
    simp only [LinearMap.toMatrix_apply]
    have hrepr : Continuous fun a : selfAdjoint A ↦ b.repr a i :=
      (LinearMap.continuous_of_finiteDimensional ((Finsupp.lapply i).comp b.repr.toLinearMap))
    refine hrepr.comp ?_
    have hval : Continuous fun u : unitary A ↦ ((u : A) * (b j : A) * star (u : A)) :=
      ((continuous_subtype_val.mul continuous_const).mul
        (continuous_star.comp continuous_subtype_val))
    exact Continuous.subtype_mk hval _
  -- its range is bounded
  obtain ⟨R, hR⟩ := (isCompact_range hφ).isBounded.exists_norm_le
  have hbound : ∀ v : unitary A, |φ v| ≤ R := fun v ↦ by
    simpa [Real.norm_eq_abs] using hR (φ v) ⟨v, rfl⟩
  have hinv : φ u * φ u⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have hne : φ u ≠ 0 := left_ne_zero_of_mul_eq_one hinv
  -- powers of `|φ u|` and of `|φ u⁻¹|` are bounded
  have hle : ∀ v : unitary A, |φ v| ≤ 1 := by
    intro v
    by_contra hv
    push Not at hv
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt R hv
    have := hbound (v ^ n)
    rw [map_pow, abs_pow] at this
    linarith
  have h₁ := hle u
  have h₂ := hle u⁻¹
  have hprod : |φ u| * |φ u⁻¹| = 1 := by rw [← abs_mul, hinv, abs_one]
  have hpos : 0 < |φ u| := abs_pos.2 hne
  have hpos' : 0 < |φ u⁻¹| := by
    rcases (abs_nonneg (φ u⁻¹)).lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hprod
      exact absurd hprod zero_ne_one
  change |φ u| = 1
  nlinarith

/-- The matrix form: `|det (Ad u)| = 1` in every finite basis of the self-adjoint part. -/
theorem abs_det_toMatrix_unitaryConjLinear {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : Module.Basis κ ℝ (selfAdjoint A)) (u : unitary A) :
    |(LinearMap.toMatrix b b (unitaryConjLinear u)).det| = 1 := by
  have : FiniteDimensional ℝ (selfAdjoint A) := b.finiteDimensional_of_finite
  have : FiniteDimensional ℂ A := finiteDimensional_of_finiteDimensional
  rw [LinearMap.det_toMatrix]
  exact abs_det_unitaryConjLinear u

section Orthonormal

open Matrix

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {τ : A →L[ℝ] ℝ}
  {b : Module.Basis κ ℝ (selfAdjoint A)}

/-- **A trace in an orthonormal basis of the self-adjoint part**: if `τ (b a b a') = δ_{a a'}`,
then `τ (x y) = ∑_a x_a y_a` for self-adjoint `x`, `y`. -/
theorem trace_mul_eq_sum_repr_mul
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) (x y : selfAdjoint A) :
    τ ((x : A) * y) = ∑ a, b.repr x a * b.repr y a := by
  have hx : (x : A) = ∑ a, b.repr x a • (b a : A) := by
    calc (x : A) = ((∑ a, b.repr x a • b a : selfAdjoint A) : A) := by rw [b.sum_repr]
      _ = _ := by simp only [AddSubmonoidClass.coe_finsetSum, selfAdjoint.val_smul]
  have hy : (y : A) = ∑ a, b.repr y a • (b a : A) := by
    calc (y : A) = ((∑ a, b.repr y a • b a : selfAdjoint A) : A) := by rw [b.sum_repr]
      _ = _ := by simp only [AddSubmonoidClass.coe_finsetSum, selfAdjoint.val_smul]
  rw [hx, hy, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum, map_sum, Finset.sum_eq_single a]
  · rw [smul_mul_smul_comm, map_smul, hb, ite_eq_left_iff.2 (fun h ↦ absurd rfl h),
      smul_eq_mul, mul_one]
  · intro a' _ ha'
    rw [smul_mul_smul_comm, map_smul, hb, ite_eq_right_iff.2 (fun h ↦ absurd h.symm ha'),
      smul_zero]
  · intro h
    exact absurd (Finset.mem_univ a) h

/-- **The conjugation by a unitary is orthogonal in an orthonormal basis for a trace**: if
`τ (b a b a') = δ_{a a'}` and `τ` is a trace, the matrix `M` of `a ↦ u a u⋆` satisfies
`Mᵀ M = 1`. -/
theorem transpose_toMatrix_unitaryConjLinear_mul_self (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) (u : unitary A) :
    (LinearMap.toMatrix b b (unitaryConjLinear u))ᵀ *
      LinearMap.toMatrix b b (unitaryConjLinear u) = 1 := by
  ext a a'
  simp only [Matrix.mul_apply, Matrix.transpose_apply, LinearMap.toMatrix_apply]
  rw [← trace_mul_eq_sum_repr_mul hb, coe_unitaryConjLinear_apply, coe_unitaryConjLinear_apply]
  have hu : star (u : A) * u = 1 := Unitary.star_mul_self_of_mem u.2
  have e : (u : A) * b a * star (u : A) * ((u : A) * b a' * star (u : A)) =
      (u : A) * ((b a : A) * b a' * star (u : A)) := by
    simp only [mul_assoc, ← mul_assoc (star (u : A)) (u : A), hu, one_mul]
  rw [e, hτ, mul_assoc, hu, mul_one, hb, Matrix.one_apply]

end Orthonormal

end selfAdjoint
