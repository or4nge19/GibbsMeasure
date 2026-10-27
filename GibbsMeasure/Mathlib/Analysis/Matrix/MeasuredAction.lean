/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.MeasuredKernel

/-!
# Measured kernels acting on fields in scaled supremum norms

A measured kernel `K : Matrix I J 𝕜` acts on fields by `(K q)(x) = ∑_z μ_J(z) K(x, z) q(z)`
(`Matrix.measuredApply`) and, through the measured pairing, its transpose acts by
`(Kᵀ g)(z) = ∑_x μ_I(x) K(x, z) g(x)` (`Matrix.measuredApplyT`;
`∑_x μ_I(x) g(x) (K q)(x) = ∑_z μ_J(z) (Kᵀ g)(z) q(z)`, `Matrix.sum_mul_measuredApply_eq`).

The **scaled supremum norm** of a field with normalizer `W` is `sup_x W(x) ‖f(x)‖` (Bałaban's
`|f|_{(-m)}` for `W = s^m`). A two-sided bounded kernel (`Matrix.IsKernelBounded`) acts boundedly:

* `Matrix.IsKernelBounded.mul_norm_measuredApply_le`: the forward line bounds `K` from the
  `W_J`-normalized fields to the `W_I`-normalized ones;
* `Matrix.IsKernelBounded.mul_norm_measuredApplyT_le`: the paired line bounds `Kᵀ` from the
  `W_I⋆`-normalized fields to the `W_J⋆`-normalized ones.

So the scaled norms of composite expressions such as the functional derivatives of
T. Bałaban, CMP 102 (1985), 277, (85)–(90), are controlled by the two-sided norms of their kernels
and the scaled norms of the fields they are contracted with (the research note RS6 §3.1, Lemma 3).
-/

@[expose] public section

open Finset Real
open scoped NNReal

namespace Matrix

variable {𝕜 I J P : Type*} [RCLike 𝕜] [Fintype I] [Fintype J] [PseudoMetricSpace P]

/-- **The measured action** `(K q)(x) = ∑_z μ(z) K(x, z) q(z)`. -/
noncomputable def measuredApply (μ : J → ℝ) (K : Matrix I J 𝕜) (q : J → 𝕜) : I → 𝕜 :=
  fun x ↦ ∑ z, (μ z : 𝕜) * (K x z * q z)

/-- **The transposed measured action** `(Kᵀ g)(z) = ∑_x μ(x) K(x, z) g(x)`. -/
noncomputable def measuredApplyT (μ : I → ℝ) (K : Matrix I J 𝕜) (g : I → 𝕜) : J → 𝕜 :=
  fun z ↦ ∑ x, (μ x : 𝕜) * (K x z * g x)

/-- **The transpose for the measured pairing**:
`∑_x μ_I(x) g(x) (K q)(x) = ∑_z μ_J(z) (Kᵀ g)(z) q(z)`. -/
theorem sum_mul_measuredApply_eq (μI : I → ℝ) (μJ : J → ℝ) (K : Matrix I J 𝕜) (g : I → 𝕜)
    (q : J → 𝕜) :
    ∑ x, (μI x : 𝕜) * (g x * measuredApply μJ K q x) =
      ∑ z, (μJ z : 𝕜) * (measuredApplyT μI K g z * q z) := by
  simp only [measuredApply, measuredApplyT, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  ring

omit [Fintype I] in
theorem measuredApply_add (μ : J → ℝ) (K : Matrix I J 𝕜) (q q' : J → 𝕜) :
    measuredApply μ K (q + q') = measuredApply μ K q + measuredApply μ K q' := by
  funext x
  simp only [measuredApply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

omit [Fintype I] in
theorem measuredApply_smul (μ : J → ℝ) (K : Matrix I J 𝕜) (c : 𝕜) (q : J → 𝕜) :
    measuredApply μ K (c • q) = c • measuredApply μ K q := by
  funext x
  simp only [measuredApply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  ring

/-- **The forward line acts on scaled fields**: if the forward kernel has weighted row norm at
most `c` at rate `ρ ≥ 0` and `W_J(z) ‖q(z)‖ ≤ Q`, then `|W_I(x)| ‖(K q)(x)‖ ≤ c Q`. -/
theorem mul_norm_measuredApply_le_of_weightedRowNorm {ρ : ℝ} (hρ : 0 ≤ ρ) {pI : I → P}
    {pJ : J → P} {μJ : J → ℝ} {WI : I → ℝ} {WJ : J → ℝ} (hWJ : ∀ z, 0 < WJ z)
    {K : Matrix I J 𝕜} {c : ℝ≥0}
    (hK : weightedRowNorm (expWeight ρ fun x z ↦ dist (pI x) (pJ z))
      (forwardKernel μJ WI WJ K) ≤ c) {q : J → 𝕜} {Q : ℝ} (hQ : 0 ≤ Q)
    (hq : ∀ z, WJ z * ‖q z‖ ≤ Q) (x : I) :
    |WI x| * ‖measuredApply μJ K q x‖ ≤ c * Q := by
  have hrow := (weightedRowNorm_le_iff.1 hK) x
  rw [← NNReal.coe_le_coe] at hrow
  push_cast at hrow
  have hterm : ∀ z, |WI x| * ‖(μJ z : 𝕜) * (K x z * q z)‖ ≤
      exp (ρ * dist (pI x) (pJ z)) * ‖forwardKernel μJ WI WJ K x z‖ * Q := by
    intro z
    have hW := hWJ z
    have hfk : ‖forwardKernel μJ WI WJ K x z‖ = |WI x| * |μJ z| / WJ z * ‖K x z‖ := by
      simp only [forwardKernel, of_apply, norm_smul, Real.norm_eq_abs, abs_div, abs_mul,
        abs_of_pos hW]
    have hq' : ‖q z‖ ≤ Q / WJ z := by rw [le_div_iff₀ hW]; linarith [hq z]
    have hexp : 1 ≤ exp (ρ * dist (pI x) (pJ z)) :=
      one_le_exp (mul_nonneg hρ dist_nonneg)
    rw [hfk, norm_mul, norm_mul, RCLike.norm_ofReal]
    calc |WI x| * (|μJ z| * (‖K x z‖ * ‖q z‖))
        ≤ |WI x| * (|μJ z| * (‖K x z‖ * (Q / WJ z))) := by gcongr
      _ = 1 * (|WI x| * |μJ z| / WJ z * ‖K x z‖) * Q := by field_simp
      _ ≤ exp (ρ * dist (pI x) (pJ z)) * (|WI x| * |μJ z| / WJ z * ‖K x z‖) * Q := by
          gcongr
  calc |WI x| * ‖measuredApply μJ K q x‖
      ≤ |WI x| * ∑ z, ‖(μJ z : 𝕜) * (K x z * q z)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (abs_nonneg _)
    _ = ∑ z, |WI x| * ‖(μJ z : 𝕜) * (K x z * q z)‖ := by rw [Finset.mul_sum]
    _ ≤ ∑ z, exp (ρ * dist (pI x) (pJ z)) * ‖forwardKernel μJ WI WJ K x z‖ * Q :=
        Finset.sum_le_sum fun z _ ↦ hterm z
    _ = (∑ z, exp (ρ * dist (pI x) (pJ z)) * ‖forwardKernel μJ WI WJ K x z‖) * Q := by
        rw [Finset.sum_mul]
    _ ≤ c * Q := mul_le_mul_of_nonneg_right hrow hQ

/-- **The paired line acts on scaled fields by the transpose**: if the paired kernel has weighted
column norm at most `c` at rate `ρ ≥ 0` and `W_I⋆(x) ‖g(x)‖ ≤ G`, then
`|W_J⋆(z)| ‖(Kᵀ g)(z)‖ ≤ c G`. -/
theorem mul_norm_measuredApplyT_le_of_weightedColNorm {ρ : ℝ} (hρ : 0 ≤ ρ) {pI : I → P}
    {pJ : J → P} {μI : I → ℝ} {WIs : I → ℝ} {WJs : J → ℝ} (hWIs : ∀ x, 0 < WIs x)
    {K : Matrix I J 𝕜} {c : ℝ≥0}
    (hK : weightedColNorm (expWeight ρ fun x z ↦ dist (pI x) (pJ z))
      (pairedKernel μI WIs WJs K) ≤ c) {g : I → 𝕜} {G : ℝ} (hG : 0 ≤ G)
    (hg : ∀ x, WIs x * ‖g x‖ ≤ G) (z : J) :
    |WJs z| * ‖measuredApplyT μI K g z‖ ≤ c * G := by
  have hcol := (weightedColNorm_le_iff.1 hK) z
  rw [← NNReal.coe_le_coe] at hcol
  push_cast at hcol
  have hterm : ∀ x, |WJs z| * ‖(μI x : 𝕜) * (K x z * g x)‖ ≤
      exp (ρ * dist (pI x) (pJ z)) * ‖pairedKernel μI WIs WJs K x z‖ * G := by
    intro x
    have hW := hWIs x
    have hpk : ‖pairedKernel μI WIs WJs K x z‖ = |μI x| / WIs x * |WJs z| * ‖K x z‖ := by
      simp only [pairedKernel, of_apply, norm_smul, Real.norm_eq_abs, abs_div, abs_mul,
        abs_of_pos hW]
    have hg' : ‖g x‖ ≤ G / WIs x := by rw [le_div_iff₀ hW]; linarith [hg x]
    have hexp : 1 ≤ exp (ρ * dist (pI x) (pJ z)) :=
      one_le_exp (mul_nonneg hρ dist_nonneg)
    rw [hpk, norm_mul, norm_mul, RCLike.norm_ofReal]
    calc |WJs z| * (|μI x| * (‖K x z‖ * ‖g x‖))
        ≤ |WJs z| * (|μI x| * (‖K x z‖ * (G / WIs x))) := by gcongr
      _ = 1 * (|μI x| / WIs x * |WJs z| * ‖K x z‖) * G := by field_simp
      _ ≤ exp (ρ * dist (pI x) (pJ z)) * (|μI x| / WIs x * |WJs z| * ‖K x z‖) * G := by
          gcongr
  calc |WJs z| * ‖measuredApplyT μI K g z‖
      ≤ |WJs z| * ∑ x, ‖(μI x : 𝕜) * (K x z * g x)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (abs_nonneg _)
    _ = ∑ x, |WJs z| * ‖(μI x : 𝕜) * (K x z * g x)‖ := by rw [Finset.mul_sum]
    _ ≤ ∑ x, exp (ρ * dist (pI x) (pJ z)) * ‖pairedKernel μI WIs WJs K x z‖ * G :=
        Finset.sum_le_sum fun x _ ↦ hterm x
    _ = (∑ x, exp (ρ * dist (pI x) (pJ z)) * ‖pairedKernel μI WIs WJs K x z‖) * G := by
        rw [Finset.sum_mul]
    _ ≤ c * G := mul_le_mul_of_nonneg_right hcol hG

/-- The forward line of a two-sided bounded kernel acts on scaled fields. -/
theorem IsKernelBounded.mul_norm_measuredApply_le {ρ : ℝ} (hρ : 0 ≤ ρ) {pI : I → P}
    {pJ : J → P} {μI : I → ℝ} {μJ : J → ℝ} {WI WIs : I → ℝ} {WJ WJs : J → ℝ}
    (hWJ : ∀ z, 0 < WJ z) {K : Matrix I J 𝕜} {c : ℝ≥0}
    (hK : IsKernelBounded ρ pI pJ μI μJ WI WIs WJ WJs K c) {q : J → 𝕜} {Q : ℝ} (hQ : 0 ≤ Q)
    (hq : ∀ z, WJ z * ‖q z‖ ≤ Q) (x : I) :
    |WI x| * ‖measuredApply μJ K q x‖ ≤ c * Q :=
  mul_norm_measuredApply_le_of_weightedRowNorm hρ hWJ hK.1 hQ hq x

/-- The paired line of a two-sided bounded kernel acts on scaled fields by the transpose. -/
theorem IsKernelBounded.mul_norm_measuredApplyT_le {ρ : ℝ} (hρ : 0 ≤ ρ) {pI : I → P}
    {pJ : J → P} {μI : I → ℝ} {μJ : J → ℝ} {WI WIs : I → ℝ} {WJ WJs : J → ℝ}
    (hWIs : ∀ x, 0 < WIs x) {K : Matrix I J 𝕜} {c : ℝ≥0}
    (hK : IsKernelBounded ρ pI pJ μI μJ WI WIs WJ WJs K c) {g : I → 𝕜} {G : ℝ} (hG : 0 ≤ G)
    (hg : ∀ x, WIs x * ‖g x‖ ≤ G) (z : J) :
    |WJs z| * ‖measuredApplyT μI K g z‖ ≤ c * G :=
  mul_norm_measuredApplyT_le_of_weightedColNorm hρ hWIs hK.2 hG hg z

end Matrix
