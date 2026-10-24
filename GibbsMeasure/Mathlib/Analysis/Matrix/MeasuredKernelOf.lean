/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.MeasuredKernel

/-!
# The measured kernel of a linear map of fields

For finite index sets with measures `μ_I`, `μ_J` (a fibre, such as colours or Lie algebra
components, is part of the index set) and `𝕜 = ℝ` or `ℂ`, a linear map of fields
`T : (J → 𝕜) →L[𝕜] (I → 𝕜)` has the **measured kernel**

  `K(T)(x, z) = μ_J(z)⁻¹ (T δ_z)(x)` (`Matrix.measuredKernelOf`),

so that `(T f)(x) = ∑_z μ_J(z) K(T)(x, z) f(z)` (`Matrix.apply_eq_sum_measuredKernelOf`): the
convention of `GibbsMeasure.Mathlib.Analysis.Matrix.MeasuredKernel`. Composition of maps is the
measured product of kernels (`Matrix.measuredKernelOf_comp`), the identity has the measured unit
as kernel (`Matrix.measuredKernelOf_id`), and the kernel is additive (`measuredKernelOf_add`,
`measuredKernelOf_sub`, `measuredKernelOf_neg`). So an operator identity, for example the
equation `(1 + C′ h) D′ = C′` of the derivative of a linearising change, is an identity of
measured kernels, and the two-sided bounds of `Matrix.IsKernelBounded` apply to derivatives of
analytic maps of fields.
-/

@[expose] public section

open Finset

namespace Matrix

variable {𝕜 I J K : Type*} [RCLike 𝕜] [DecidableEq J] [DecidableEq K]

/-- **The measured kernel** of a linear map of fields: `K(T)(x, z) = μ(z)⁻¹ (T δ_z)(x)`. -/
noncomputable def measuredKernelOf (μ : J → ℝ) (T : (J → 𝕜) →L[𝕜] (I → 𝕜)) : Matrix I J 𝕜 :=
  of fun x z ↦ (μ z)⁻¹ • T (Pi.single z 1) x

theorem measuredKernelOf_apply (μ : J → ℝ) (T : (J → 𝕜) →L[𝕜] (I → 𝕜)) (x : I) (z : J) :
    measuredKernelOf μ T x z = (μ z)⁻¹ • T (Pi.single z 1) x :=
  rfl

theorem measuredKernelOf_add (μ : J → ℝ) (S T : (J → 𝕜) →L[𝕜] (I → 𝕜)) :
    measuredKernelOf μ (S + T) = measuredKernelOf μ S + measuredKernelOf μ T := by
  ext x z
  simp [measuredKernelOf_apply, smul_add]

theorem measuredKernelOf_sub (μ : J → ℝ) (S T : (J → 𝕜) →L[𝕜] (I → 𝕜)) :
    measuredKernelOf μ (S - T) = measuredKernelOf μ S - measuredKernelOf μ T := by
  ext x z
  simp [measuredKernelOf_apply, smul_sub]

theorem measuredKernelOf_neg (μ : J → ℝ) (T : (J → 𝕜) →L[𝕜] (I → 𝕜)) :
    measuredKernelOf μ (-T) = -measuredKernelOf μ T := by
  ext x z
  simp [measuredKernelOf_apply, smul_neg]

variable [Fintype J]

/-- **The action of a map through its kernel**: `(T f)(x) = ∑_z μ(z) K(T)(x, z) f(z)`. -/
theorem apply_eq_sum_measuredKernelOf {μ : J → ℝ} (hμ : ∀ z, μ z ≠ 0)
    (T : (J → 𝕜) →L[𝕜] (I → 𝕜)) (f : J → 𝕜) (x : I) :
    T f x = ∑ z, μ z • (measuredKernelOf μ T x z * f z) := by
  have hf : f = ∑ z, f z • (Pi.single z 1 : J → 𝕜) := by
    funext w
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hf, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [map_smul, Pi.smul_apply, measuredKernelOf_apply, smul_eq_mul, smul_mul_assoc, smul_smul,
    mul_inv_cancel₀ (hμ z), one_smul, mul_comm]

/-- **Composition is the measured product of kernels.** -/
theorem measuredKernelOf_comp {μJ : J → ℝ} {μK : K → ℝ} (hμJ : ∀ z, μJ z ≠ 0)
    (S : (J → 𝕜) →L[𝕜] (I → 𝕜)) (T : (K → 𝕜) →L[𝕜] (J → 𝕜)) :
    measuredKernelOf μK (S.comp T) =
      measuredMul μJ (measuredKernelOf μJ S) (measuredKernelOf μK T) := by
  ext x w
  rw [measuredMul_apply, measuredKernelOf_apply, ContinuousLinearMap.comp_apply,
    apply_eq_sum_measuredKernelOf hμJ S (T (Pi.single w 1)) x, Finset.smul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [measuredKernelOf_apply (μ := μK)]
  simp only [RCLike.real_smul_eq_coe_mul]
  push_cast
  ring

variable [DecidableEq I]

omit [Fintype J] in
/-- **The identity has the measured unit as kernel.** -/
theorem measuredKernelOf_id (μ : I → ℝ) :
    measuredKernelOf μ (ContinuousLinearMap.id 𝕜 (I → 𝕜)) = measuredOne μ := by
  ext x z
  rw [measuredKernelOf_apply, ContinuousLinearMap.id_apply, measuredOne, diagonal_apply]
  by_cases h : x = z
  · subst h
    rw [ite_eq_left rfl, Pi.single_eq_same, RCLike.real_smul_eq_coe_mul, mul_one,
      RCLike.algebraMap_eq_ofReal]
  · simp [h]

end Matrix
