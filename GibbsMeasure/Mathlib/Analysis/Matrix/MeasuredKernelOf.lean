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

/-! ### Local observables of a bounded kernel -/

section Observable

open Real
open scoped NNReal

variable {P : Type*} [Fintype I] [PseudoMetricSpace P]

omit [DecidableEq J] [DecidableEq I] in
/-- **The kernel of a local observable** (the depth-free response kernel, the research note RS6
(1.5)–(1.6)): if the forward kernel of `K` (measure `μ_J`, normalizers `W_X`, `W_J`) has
weighted row norm at most `c` at rate `ρ ≥ 0`, and the coefficients `a` of a linear observable
`f ↦ ∑_x a(x) f(x)` vanish outside the ball of radius `r` about `y`, then the kernel of the
observable, `k(z) = ∑_x a(x) K(x, z)`, obeys
`‖k(z)‖ ≤ c e^{ρ r} (∑_x ‖a x‖ / W_X(x)) |W_J(z)| |μ_J(z)|⁻¹ e^{-ρ d(y, z)}`. -/
theorem norm_sum_mul_le_of_weightedRowNorm {ρ : ℝ} (hρ : 0 ≤ ρ) {p : I → P} {pJ : J → P}
    {μJ : J → ℝ} {WX : I → ℝ} {WJ : J → ℝ} (hWX : ∀ x, 0 < WX x) {Kr : Matrix I J 𝕜} {c : ℝ≥0}
    (hK : weightedRowNorm (expWeight ρ fun x z ↦ dist (p x) (pJ z))
      (forwardKernel μJ WX WJ Kr) ≤ c) (a : I → 𝕜) {y : P} {r : ℝ}
    (ha : ∀ x, a x ≠ 0 → dist (p x) y ≤ r) (z : J) (hμJ : μJ z ≠ 0) (hWJ : WJ z ≠ 0) :
    ‖∑ x, a x * Kr x z‖ ≤ c * exp (ρ * r) * (∑ x, ‖a x‖ / WX x) * (|WJ z| * |μJ z|⁻¹) *
      exp (-(ρ * dist y (pJ z))) := by
  have hc : (0 : ℝ) ≤ c := c.2
  -- the entries
  have hentry : ∀ x, ‖Kr x z‖ ≤
      c * exp (-(ρ * dist (p x) (pJ z))) * (|WJ z| * |μJ z|⁻¹) / WX x := by
    intro x
    have h := norm_forwardKernel_apply_le hK x z
    simp only [forwardKernel, of_apply, norm_smul, Real.norm_eq_abs] at h
    have hW := hWX x
    have hpos : 0 < |WX x * μJ z / WJ z| := abs_pos.2 (div_ne_zero (mul_ne_zero hW.ne' hμJ) hWJ)
    have e : |WX x * μJ z / WJ z| = WX x * |μJ z| / |WJ z| := by
      rw [abs_div, abs_mul, abs_of_pos hW]
    rw [le_div_iff₀ hW]
    rw [e] at h hpos
    have hJ : 0 < |WJ z| := abs_pos.2 hWJ
    have hμ : 0 < |μJ z| := abs_pos.2 hμJ
    calc ‖Kr x z‖ * WX x = (WX x * |μJ z| / |WJ z| * ‖Kr x z‖) * (|WJ z| * |μJ z|⁻¹) := by
          field_simp
      _ ≤ c * exp (-(ρ * dist (p x) (pJ z))) * (|WJ z| * |μJ z|⁻¹) :=
          mul_le_mul_of_nonneg_right h (by positivity)
  -- the geometry of the support
  have hexp : ∀ x, a x ≠ 0 →
      exp (-(ρ * dist (p x) (pJ z))) ≤ exp (ρ * r) * exp (-(ρ * dist y (pJ z))) := by
    intro x hx
    rw [← exp_add]
    refine exp_le_exp.2 ?_
    have h1 := dist_triangle y (p x) (pJ z)
    have h2 := ha x hx
    rw [dist_comm] at h2
    nlinarith
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [norm_mul]
  by_cases hx : a x = 0
  · rw [hx, norm_zero, zero_mul, zero_div]
    simp
  · have h1 := hentry x
    have h2 := hexp x hx
    have hW := hWX x
    calc ‖a x‖ * ‖Kr x z‖
        ≤ ‖a x‖ * (c * exp (-(ρ * dist (p x) (pJ z))) * (|WJ z| * |μJ z|⁻¹) / WX x) :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ ≤ ‖a x‖ * (c * (exp (ρ * r) * exp (-(ρ * dist y (pJ z)))) * (|WJ z| * |μJ z|⁻¹) /
            WX x) := by gcongr
      _ = c * exp (ρ * r) * (‖a x‖ / WX x) * (|WJ z| * |μJ z|⁻¹) *
            exp (-(ρ * dist y (pJ z))) := by ring


omit [DecidableEq I] in
/-- **The depth-free kernel of a local observable of a bounded map** (the form (1.5)–(1.6) of the
research note RS6, consumed by `LatticeGauge.uniformIncrement_of_depthFreeKernel` with the source
measure `μ_J(z) = ℓ_z^d`): if the measured kernel of `T` has forward row norm at most `c` at rate
`ρ ≥ 0` (normalizers `W_X > 0`, `W_J = 1`), the local observable `β ↦ ∑_x a(x) (T β)(x)`, `a`
supported within `r` of `y`, is `∑_z μ_J(z) k(z) β(z)` with
`‖k(z)‖ ≤ c e^{ρ r} (∑_x ‖a x‖ / W_X(x)) |μ_J(z)|⁻¹ e^{-ρ d(y, z)}`. -/
theorem exists_observable_kernel_of_weightedRowNorm {ρ : ℝ} (hρ : 0 ≤ ρ)
    {p : I → P} {pJ : J → P} {μJ : J → ℝ} (hμJ : ∀ z, μJ z ≠ 0) {WX : I → ℝ}
    (hWX : ∀ x, 0 < WX x) (T : (J → 𝕜) →L[𝕜] (I → 𝕜)) {c : ℝ≥0}
    (hK : weightedRowNorm (expWeight ρ fun x z ↦ dist (p x) (pJ z))
      (forwardKernel μJ WX 1 (measuredKernelOf μJ T)) ≤ c) (a : I → 𝕜) {y : P} {r : ℝ}
    (ha : ∀ x, a x ≠ 0 → dist (p x) y ≤ r) :
    ∃ k : J → 𝕜, (∀ β : J → 𝕜, ∑ x, a x * T β x = ∑ z, μJ z • (k z * β z)) ∧
      ∀ z, ‖k z‖ ≤ c * exp (ρ * r) * (∑ x, ‖a x‖ / WX x) * |μJ z|⁻¹ *
        exp (-(ρ * dist y (pJ z))) := by
  refine ⟨fun z ↦ ∑ x, a x * measuredKernelOf μJ T x z, fun β ↦ ?_, fun z ↦ ?_⟩
  · simp only [apply_eq_sum_measuredKernelOf hμJ, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [mul_smul_comm, mul_assoc]
  · have h := norm_sum_mul_le_of_weightedRowNorm hρ hWX hK a ha z (hμJ z) one_ne_zero
    simpa using h

end Observable

end Matrix
