/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.CStarAlgebra.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.LinearAlgebra.Complex.Module

/-!
# The complexification of a real-linear map of the self-adjoint part

In a C⋆-algebra `A` every `x` is `ℜ x + i ℑ x` with self-adjoint `ℜ x`, `ℑ x`
(`realPart_add_I_smul_imaginaryPart`), and both parts are at most `‖x‖`
(`norm_coe_realPart_le`, `norm_coe_imaginaryPart_le`: `ℜ x = ½ (x + x⋆)`,
`ℑ x = -i ½ (x - x⋆)`, `‖x⋆‖ = ‖x‖`). Hence a real continuous linear map `T` of the self-adjoint
part extends complex linearly,

* `ContinuousLinearMap.selfAdjointComplexify T : A →L[ℂ] A`, `x ↦ T (ℜ x) + i T (ℑ x)`;
* it agrees with `T` on the self-adjoint elements (`selfAdjointComplexify_apply_coe`), and is the
  only continuous `ℂ`-linear map that does (`eq_selfAdjointComplexify_iff`); it is additive
  in `T` and sends `1` to `1` (`selfAdjointComplexify_sub`, `selfAdjointComplexify_one`);
* `‖T_ℂ‖ ≤ 2 ‖T‖` (`norm_selfAdjointComplexify_le`; research note RS18 round 5, §19.3).

Searched (pin `d13f23b7`): Mathlib has `realPart`, `imaginaryPart`, `realPart_smul`,
`imaginaryPart_smul` (`Mathlib/LinearAlgebra/Complex/Module.lean`), but no norm bound for the real
and imaginary parts and no complexification of a real-linear map of the self-adjoint part.
-/

@[expose] public section

open Complex ComplexStarModule

variable {A : Type*} [CStarAlgebra A]

/-- **The real part is at most the element**: `‖ℜ x‖ ≤ ‖x‖`. -/
theorem norm_coe_realPart_le (x : A) : ‖(ℜ x : A)‖ ≤ ‖x‖ := by
  rw [realPart_apply_coe, norm_smul, norm_inv, Real.norm_two]
  have h := norm_add_le x (star x)
  rw [norm_star] at h
  linarith

/-- **The imaginary part is at most the element**: `‖ℑ x‖ ≤ ‖x‖`. -/
theorem norm_coe_imaginaryPart_le (x : A) : ‖(ℑ x : A)‖ ≤ ‖x‖ := by
  rw [imaginaryPart_apply_coe, norm_smul, norm_neg, norm_I, one_mul, norm_smul, norm_inv,
    Real.norm_two]
  have h := norm_sub_le x (star x)
  rw [norm_star] at h
  linarith

namespace ContinuousLinearMap

/-- **The complex-linear extension** of a real-linear map of the self-adjoint part:
`x ↦ T (ℜ x) + i T (ℑ x)`. -/
noncomputable def selfAdjointComplexifyₗ (T : selfAdjoint A →L[ℝ] selfAdjoint A) :
    A →ₗ[ℂ] A where
  toFun x := (T (ℜ x) : A) + I • (T (ℑ x) : A)
  map_add' x y := by
    simp only [map_add, AddSubgroup.coe_add, smul_add]
    abel
  map_smul' z x := by
    have hre : (T (ℜ (z • x)) : A) = (z.re : ℂ) • (T (ℜ x) : A) - (z.im : ℂ) • (T (ℑ x) : A) := by
      rw [realPart_smul, map_sub, map_smul, map_smul, AddSubgroup.coe_sub, selfAdjoint.val_smul,
        selfAdjoint.val_smul, Complex.coe_smul, Complex.coe_smul]
    have him : (T (ℑ (z • x)) : A) = (z.re : ℂ) • (T (ℑ x) : A) + (z.im : ℂ) • (T (ℜ x) : A) := by
      rw [imaginaryPart_smul, map_add, map_smul, map_smul, AddSubgroup.coe_add,
        selfAdjoint.val_smul, selfAdjoint.val_smul, Complex.coe_smul, Complex.coe_smul]
    rw [RingHom.id_apply, hre, him]
    set a : A := (T (ℜ x) : A)
    set b : A := (T (ℑ x) : A)
    conv_rhs => rw [← Complex.re_add_im z]
    simp only [add_smul, mul_smul, smul_add]
    rw [smul_smul I I b, I_mul_I, neg_one_smul, smul_neg, smul_comm I (z.re : ℂ) b,
      smul_comm I (z.im : ℂ) a]
    abel

theorem selfAdjointComplexifyₗ_apply (T : selfAdjoint A →L[ℝ] selfAdjoint A) (x : A) :
    selfAdjointComplexifyₗ T x = (T (ℜ x) : A) + I • (T (ℑ x) : A) :=
  rfl

theorem norm_selfAdjointComplexifyₗ_apply_le (T : selfAdjoint A →L[ℝ] selfAdjoint A) (x : A) :
    ‖selfAdjointComplexifyₗ T x‖ ≤ 2 * ‖T‖ * ‖x‖ := by
  rw [selfAdjointComplexifyₗ_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_I, one_mul]
  have h₁ : ‖(T (ℜ x) : A)‖ ≤ ‖T‖ * ‖x‖ :=
    (T.le_opNorm (ℜ x)).trans
      (mul_le_mul_of_nonneg_left (norm_coe_realPart_le x) (opNorm_nonneg T))
  have h₂ : ‖(T (ℑ x) : A)‖ ≤ ‖T‖ * ‖x‖ :=
    (T.le_opNorm (ℑ x)).trans
      (mul_le_mul_of_nonneg_left (norm_coe_imaginaryPart_le x) (opNorm_nonneg T))
  linarith

/-- **The complexification** `T_ℂ : A →L[ℂ] A`, `x ↦ T (ℜ x) + i T (ℑ x)`, of a real continuous
linear map `T` of the self-adjoint part, with `‖T_ℂ x‖ ≤ 2 ‖T‖ ‖x‖`. -/
noncomputable def selfAdjointComplexify (T : selfAdjoint A →L[ℝ] selfAdjoint A) : A →L[ℂ] A :=
  (selfAdjointComplexifyₗ T).mkContinuous (2 * ‖T‖) (norm_selfAdjointComplexifyₗ_apply_le T)

theorem selfAdjointComplexify_apply (T : selfAdjoint A →L[ℝ] selfAdjoint A) (x : A) :
    selfAdjointComplexify T x = (T (ℜ x) : A) + I • (T (ℑ x) : A) :=
  rfl

/-- **The complexification extends `T`**: on a self-adjoint element it is `T`. -/
theorem selfAdjointComplexify_apply_coe (T : selfAdjoint A →L[ℝ] selfAdjoint A)
    (x : selfAdjoint A) : selfAdjointComplexify T (x : A) = (T x : A) := by
  rw [selfAdjointComplexify_apply, selfAdjoint.realPart_coe, selfAdjoint.imaginaryPart_coe,
    map_zero, ZeroMemClass.coe_zero, smul_zero, add_zero]

/-- **`‖T_ℂ‖ ≤ 2 ‖T‖`** (RS18 round 5, §19.3). -/
theorem norm_selfAdjointComplexify_le (T : selfAdjoint A →L[ℝ] selfAdjoint A) :
    ‖selfAdjointComplexify T‖ ≤ 2 * ‖T‖ :=
  LinearMap.mkContinuous_norm_le _ (mul_nonneg zero_le_two (opNorm_nonneg T)) _

theorem selfAdjointComplexify_sub (S T : selfAdjoint A →L[ℝ] selfAdjoint A) :
    selfAdjointComplexify (S - T) = selfAdjointComplexify S - selfAdjointComplexify T := by
  ext x
  simp only [selfAdjointComplexify_apply, sub_apply, AddSubgroup.coe_sub, smul_sub]
  abel

theorem selfAdjointComplexify_one :
    selfAdjointComplexify (1 : selfAdjoint A →L[ℝ] selfAdjoint A) = 1 := by
  ext x
  rw [selfAdjointComplexify_apply, one_apply_eq_self, one_apply_eq_self, one_apply_eq_self,
    realPart_add_I_smul_imaginaryPart]

/-- **The complexification is the only `ℂ`-linear extension**: a continuous `ℂ`-linear map is
`T_ℂ` iff it agrees with `T` on the self-adjoint elements (`x = ℜ x + i ℑ x`). -/
theorem eq_selfAdjointComplexify_iff {T : selfAdjoint A →L[ℝ] selfAdjoint A} {T' : A →L[ℂ] A} :
    T' = selfAdjointComplexify T ↔ ∀ x : selfAdjoint A, T' (x : A) = (T x : A) := by
  refine ⟨fun h x ↦ h ▸ selfAdjointComplexify_apply_coe T x, fun h ↦ ?_⟩
  ext x
  rw [selfAdjointComplexify_apply, ← h, ← h, ← map_smul, ← map_add,
    realPart_add_I_smul_imaginaryPart]

end ContinuousLinearMap
