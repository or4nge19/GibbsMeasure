/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.MeasuredKernel
public import GibbsMeasure.Mathlib.Analysis.Matrix.MeasuredKernelOf
public import GibbsMeasure.Mathlib.Analysis.Normed.Operator.ApplyBoundedSMul
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Measured kernels acting on fields in scaled supremum norms

A measured kernel `K : Matrix I J R` acts on fields `q : J → V` by
`(K q)(x) = ∑_z μ_J(z) K(x, z) q(z)` (`Matrix.measuredApply`): the entries act on the fibre `V`
(`[SMul R V]`), the measure by real scalars; the transposed action is
`(Kᵀ g)(z) = ∑_x μ_I(x) K(x, z) g(x)` (`Matrix.measuredApplyT`). One object covers

* **scalar kernels**, the instance `R = V = 𝕜` (`Matrix.measuredApply_apply_eq_sum_mul`), where
  the transposed action is the transpose for the measured pairing
  (`∑_x μ_I(x) g(x) (K q)(x) = ∑_z μ_J(z) (Kᵀ g)(z) q(z)`, `Matrix.sum_mul_measuredApply_eq`);
* **operator-valued kernels**, the instance `R = V →L[ℝ] V` acting by application
  (`Matrix.measuredApply_apply_eq_sum_apply`), bounded by the operator norm
  (`ContinuousLinearMap.applyIsBoundedSMul`): fields valued in a Lie algebra or a C⋆-algebra,
  with the blocks of `Matrix.IsKernelBounded` in the endomorphism algebra of one fibre.

A continuous linear map `T` of `V`-valued fields has the **operator-valued measured kernel**
`K(T)(x, z) = μ(z)⁻¹ (ev_x ∘ T ∘ ins_z)` (`Matrix.measuredKernelOfCLM`, research note rs103 §8.3,
the fibre-valued form of `Matrix.measuredKernelOf`, `Matrix.measuredKernelOfCLM_apply_one`): `T` is
the measured action of its kernel (`Matrix.measuredApply_measuredKernelOfCLM`), composition is the
measured product (`Matrix.measuredKernelOfCLM_comp`) and the identity has the measured unit as
kernel (`Matrix.measuredKernelOfCLM_id`); an entry has operator norm at most `|μ(z)|⁻¹ C` when
`‖T (δ_z v)(x)‖ ≤ C ‖v‖` (`Matrix.norm_measuredKernelOfCLM_apply_le`).

The norm bounds need only `‖K(x, z) • v‖ ≤ ‖K(x, z)‖ ‖v‖` (`IsBoundedSMul R V`).

The **scaled supremum norm** of a field with normalizer `W` is `sup_x W(x) ‖f(x)‖` (Bałaban's
`|f|_{(-m)}` for `W = s^m`). A two-sided bounded kernel (`Matrix.IsKernelBounded`) acts boundedly:

* `Matrix.IsKernelBounded.mul_norm_measuredApply_le`: the forward line bounds `K` from the
  `W_J`-normalized fields to the `W_I`-normalized ones;
* `Matrix.IsKernelBounded.mul_norm_measuredApplyT_le`: the paired line bounds `Kᵀ` from the
  `W_I⋆`-normalized fields to the `W_J⋆`-normalized ones.

On a field supported in `S` the action decays away from `S` with the rate of the kernel, from the
whole weighted row sum (no factor `card S`):
`Matrix.mul_norm_measuredApply_le_of_weightedRowNorm_of_support`; integrated along the segment
`t ↦ t b`, this bounds a nonlinear map with `Φ 0 = 0` whose derivatives are such kernels
(**supported interpolation**, research note rs100 (4.4)–(4.5),
`Matrix.mul_norm_apply_le_of_hasDerivAt_measuredApply`).

So the scaled norms of composite expressions such as the functional derivatives of
T. Bałaban, CMP 102 (1985), 277, (85)–(90), are controlled by the two-sided norms of their kernels
and the scaled norms of the fields they are contracted with (the research note RS6 §3.1, Lemma 3).
-/

@[expose] public section

open Finset Real
open scoped NNReal

namespace Matrix

variable {𝕜 I J P R V : Type*} [RCLike 𝕜] [Fintype I] [Fintype J] [PseudoMetricSpace P]

section Action

variable [AddCommMonoid V] [SMul ℝ V] [SMul R V]

/-- **The measured action** `(K q)(x) = ∑_z μ(z) K(x, z) q(z)`: the entries `K(x, z) ∈ R` act on
the fibre `V` of the fields, the measure by real scalars. -/
noncomputable def measuredApply (μ : J → ℝ) (K : Matrix I J R) (q : J → V) : I → V :=
  fun x ↦ ∑ z, μ z • K x z • q z

/-- **The transposed measured action** `(Kᵀ g)(z) = ∑_x μ(x) K(x, z) g(x)`. -/
noncomputable def measuredApplyT (μ : I → ℝ) (K : Matrix I J R) (g : I → V) : J → V :=
  fun z ↦ ∑ x, μ x • K x z • g x

end Action

omit [Fintype I] in
/-- **Scalar kernels** are the instance `R = V = 𝕜`:
`(K q)(x) = ∑_z μ(z) K(x, z) q(z)` in `𝕜`. -/
theorem measuredApply_apply_eq_sum_mul (μ : J → ℝ) (K : Matrix I J 𝕜) (q : J → 𝕜) (x : I) :
    measuredApply μ K q x = ∑ z, (μ z : 𝕜) * (K x z * q z) := by
  simp only [measuredApply, smul_eq_mul, RCLike.real_smul_eq_coe_mul]

omit [Fintype J] in
/-- The transposed action of a scalar kernel. -/
theorem measuredApplyT_apply_eq_sum_mul (μ : I → ℝ) (K : Matrix I J 𝕜) (g : I → 𝕜) (z : J) :
    measuredApplyT μ K g z = ∑ x, (μ x : 𝕜) * (K x z * g x) := by
  simp only [measuredApplyT, smul_eq_mul, RCLike.real_smul_eq_coe_mul]

omit [Fintype I] in
/-- **Operator-valued kernels** are the instance `R = V →L[ℝ] V`, acting by application
(`ContinuousLinearMap.applyModule`): `(K q)(x) = ∑_z μ(z) K(x, z)(q(z))`. -/
theorem measuredApply_apply_eq_sum_apply [NormedAddCommGroup V] [NormedSpace ℝ V] (μ : J → ℝ)
    (K : Matrix I J (V →L[ℝ] V)) (q : J → V) (x : I) :
    measuredApply μ K q x = ∑ z, μ z • K x z (q z) :=
  rfl

/-- **The transpose for the measured pairing** of a scalar kernel:
`∑_x μ_I(x) g(x) (K q)(x) = ∑_z μ_J(z) (Kᵀ g)(z) q(z)`. -/
theorem sum_mul_measuredApply_eq (μI : I → ℝ) (μJ : J → ℝ) (K : Matrix I J 𝕜) (g : I → 𝕜)
    (q : J → 𝕜) :
    ∑ x, (μI x : 𝕜) * (g x * measuredApply μJ K q x) =
      ∑ z, (μJ z : 𝕜) * (measuredApplyT μI K g z * q z) := by
  simp only [measuredApply_apply_eq_sum_mul, measuredApplyT_apply_eq_sum_mul, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  ring

omit [Fintype I] in
theorem measuredApply_add [AddCommMonoid V] [DistribSMul ℝ V] [DistribSMul R V] (μ : J → ℝ)
    (K : Matrix I J R) (q q' : J → V) :
    measuredApply μ K (q + q') = measuredApply μ K q + measuredApply μ K q' := by
  funext x
  simp only [measuredApply, Pi.add_apply, smul_add, Finset.sum_add_distrib]

omit [Fintype I] in
theorem measuredApply_smul {S : Type*} [AddCommMonoid V] [Monoid S] [DistribMulAction S V]
    [SMul ℝ V] [SMul R V] [SMulCommClass R S V] [SMulCommClass ℝ S V] (μ : J → ℝ)
    (K : Matrix I J R) (c : S) (q : J → V) :
    measuredApply μ K (c • q) = c • measuredApply μ K q := by
  funext x
  simp only [measuredApply, Pi.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [smul_comm (K x z) c, smul_comm (μ z) c]

section Norm

variable [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedRing R] [NormedAlgebra ℝ R]
  [Module R V] [IsBoundedSMul R V]

/-- **The forward line acts on scaled fields**: if the forward kernel has weighted row norm at
most `c` at rate `ρ ≥ 0` and `W_J(z) ‖q(z)‖ ≤ Q`, then `|W_I(x)| ‖(K q)(x)‖ ≤ c Q`. -/
theorem mul_norm_measuredApply_le_of_weightedRowNorm {ρ : ℝ} (hρ : 0 ≤ ρ) {pI : I → P}
    {pJ : J → P} {μJ : J → ℝ} {WI : I → ℝ} {WJ : J → ℝ} (hWJ : ∀ z, 0 < WJ z)
    {K : Matrix I J R} {c : ℝ≥0}
    (hK : weightedRowNorm (expWeight ρ fun x z ↦ dist (pI x) (pJ z))
      (forwardKernel μJ WI WJ K) ≤ c) {q : J → V} {Q : ℝ} (hQ : 0 ≤ Q)
    (hq : ∀ z, WJ z * ‖q z‖ ≤ Q) (x : I) :
    |WI x| * ‖measuredApply μJ K q x‖ ≤ c * Q := by
  have hrow := (weightedRowNorm_le_iff.1 hK) x
  rw [← NNReal.coe_le_coe] at hrow
  push_cast at hrow
  have hterm : ∀ z, |WI x| * ‖μJ z • K x z • q z‖ ≤
      exp (ρ * dist (pI x) (pJ z)) * ‖forwardKernel μJ WI WJ K x z‖ * Q := by
    intro z
    have hW := hWJ z
    have hfk : ‖forwardKernel μJ WI WJ K x z‖ = |WI x| * |μJ z| / WJ z * ‖K x z‖ := by
      simp only [forwardKernel, of_apply, norm_smul, Real.norm_eq_abs, abs_div, abs_mul,
        abs_of_pos hW]
    have hq' : ‖q z‖ ≤ Q / WJ z := by rw [le_div_iff₀ hW]; linarith [hq z]
    have hexp : 1 ≤ exp (ρ * dist (pI x) (pJ z)) :=
      one_le_exp (mul_nonneg hρ dist_nonneg)
    rw [hfk]
    calc |WI x| * ‖μJ z • K x z • q z‖ ≤ |WI x| * (|μJ z| * (‖K x z‖ * ‖q z‖)) :=
          by rw [norm_smul, Real.norm_eq_abs]; gcongr; exact norm_smul_le _ _
      _ ≤ |WI x| * (|μJ z| * (‖K x z‖ * (Q / WJ z))) := by gcongr
      _ = 1 * (|WI x| * |μJ z| / WJ z * ‖K x z‖) * Q := by field_simp
      _ ≤ exp (ρ * dist (pI x) (pJ z)) * (|WI x| * |μJ z| / WJ z * ‖K x z‖) * Q := by
          gcongr
  calc |WI x| * ‖measuredApply μJ K q x‖
      ≤ |WI x| * ∑ z, ‖μJ z • K x z • q z‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (abs_nonneg _)
    _ = ∑ z, |WI x| * ‖μJ z • K x z • q z‖ := by rw [Finset.mul_sum]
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
    {K : Matrix I J R} {c : ℝ≥0}
    (hK : weightedColNorm (expWeight ρ fun x z ↦ dist (pI x) (pJ z))
      (pairedKernel μI WIs WJs K) ≤ c) {g : I → V} {G : ℝ} (hG : 0 ≤ G)
    (hg : ∀ x, WIs x * ‖g x‖ ≤ G) (z : J) :
    |WJs z| * ‖measuredApplyT μI K g z‖ ≤ c * G := by
  have hcol := (weightedColNorm_le_iff.1 hK) z
  rw [← NNReal.coe_le_coe] at hcol
  push_cast at hcol
  have hterm : ∀ x, |WJs z| * ‖μI x • K x z • g x‖ ≤
      exp (ρ * dist (pI x) (pJ z)) * ‖pairedKernel μI WIs WJs K x z‖ * G := by
    intro x
    have hW := hWIs x
    have hpk : ‖pairedKernel μI WIs WJs K x z‖ = |μI x| / WIs x * |WJs z| * ‖K x z‖ := by
      simp only [pairedKernel, of_apply, norm_smul, Real.norm_eq_abs, abs_div, abs_mul,
        abs_of_pos hW]
    have hg' : ‖g x‖ ≤ G / WIs x := by rw [le_div_iff₀ hW]; linarith [hg x]
    have hexp : 1 ≤ exp (ρ * dist (pI x) (pJ z)) :=
      one_le_exp (mul_nonneg hρ dist_nonneg)
    rw [hpk]
    calc |WJs z| * ‖μI x • K x z • g x‖ ≤ |WJs z| * (|μI x| * (‖K x z‖ * ‖g x‖)) :=
          by rw [norm_smul, Real.norm_eq_abs]; gcongr; exact norm_smul_le _ _
      _ ≤ |WJs z| * (|μI x| * (‖K x z‖ * (G / WIs x))) := by gcongr
      _ = 1 * (|μI x| / WIs x * |WJs z| * ‖K x z‖) * G := by field_simp
      _ ≤ exp (ρ * dist (pI x) (pJ z)) * (|μI x| / WIs x * |WJs z| * ‖K x z‖) * G := by
          gcongr
  calc |WJs z| * ‖measuredApplyT μI K g z‖
      ≤ |WJs z| * ∑ x, ‖μI x • K x z • g x‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (abs_nonneg _)
    _ = ∑ x, |WJs z| * ‖μI x • K x z • g x‖ := by rw [Finset.mul_sum]
    _ ≤ ∑ x, exp (ρ * dist (pI x) (pJ z)) * ‖pairedKernel μI WIs WJs K x z‖ * G :=
        Finset.sum_le_sum fun x _ ↦ hterm x
    _ = (∑ x, exp (ρ * dist (pI x) (pJ z)) * ‖pairedKernel μI WIs WJs K x z‖) * G := by
        rw [Finset.sum_mul]
    _ ≤ c * G := mul_le_mul_of_nonneg_right hcol hG

/-- The forward line of a two-sided bounded kernel acts on scaled fields. -/
theorem IsKernelBounded.mul_norm_measuredApply_le {ρ : ℝ} (hρ : 0 ≤ ρ) {pI : I → P}
    {pJ : J → P} {μI : I → ℝ} {μJ : J → ℝ} {WI WIs : I → ℝ} {WJ WJs : J → ℝ}
    (hWJ : ∀ z, 0 < WJ z) {K : Matrix I J R} {c : ℝ≥0}
    (hK : IsKernelBounded ρ pI pJ μI μJ WI WIs WJ WJs K c) {q : J → V} {Q : ℝ} (hQ : 0 ≤ Q)
    (hq : ∀ z, WJ z * ‖q z‖ ≤ Q) (x : I) :
    |WI x| * ‖measuredApply μJ K q x‖ ≤ c * Q :=
  mul_norm_measuredApply_le_of_weightedRowNorm hρ hWJ hK.1 hQ hq x

/-- The paired line of a two-sided bounded kernel acts on scaled fields by the transpose. -/
theorem IsKernelBounded.mul_norm_measuredApplyT_le {ρ : ℝ} (hρ : 0 ≤ ρ) {pI : I → P}
    {pJ : J → P} {μI : I → ℝ} {μJ : J → ℝ} {WI WIs : I → ℝ} {WJ WJs : J → ℝ}
    (hWIs : ∀ x, 0 < WIs x) {K : Matrix I J R} {c : ℝ≥0}
    (hK : IsKernelBounded ρ pI pJ μI μJ WI WIs WJ WJs K c) {g : I → V} {G : ℝ} (hG : 0 ≤ G)
    (hg : ∀ x, WIs x * ‖g x‖ ≤ G) (z : J) :
    |WJs z| * ‖measuredApplyT μI K g z‖ ≤ c * G :=
  mul_norm_measuredApplyT_le_of_weightedColNorm hρ hWIs hK.2 hG hg z

/-! ### Supported fields: decay from the whole row (research note rs100 (4.4)–(4.5)) -/

/-- **The forward line on a supported field decays away from the support**: if the forward
kernel has weighted row norm at most `c` at rate `ρ ≥ 0`, `W_J(z) ‖q(z)‖ ≤ Q` and `q` vanishes
off `S`, then `|W_I(x)| ‖(K q)(x)‖ ≤ c Q e^{-ρ D}` for every `D` at most the distance from `x` to
the points of `S`. The whole weighted row sum is bounded first, so no factor `card S` enters
(research note rs100 (4.5)). -/
theorem mul_norm_measuredApply_le_of_weightedRowNorm_of_support {ρ : ℝ} (hρ : 0 ≤ ρ)
    {pI : I → P} {pJ : J → P} {μJ : J → ℝ} {WI : I → ℝ} {WJ : J → ℝ} (hWJ : ∀ z, 0 < WJ z)
    {K : Matrix I J R} {c : ℝ≥0}
    (hK : weightedRowNorm (expWeight ρ fun x z ↦ dist (pI x) (pJ z))
      (forwardKernel μJ WI WJ K) ≤ c) {q : J → V} {Q : ℝ} (hQ : 0 ≤ Q)
    (hq : ∀ z, WJ z * ‖q z‖ ≤ Q) {S : Set J} (hS : ∀ z ∉ S, q z = 0) (x : I) {D : ℝ}
    (hD : ∀ z ∈ S, D ≤ dist (pI x) (pJ z)) :
    |WI x| * ‖measuredApply μJ K q x‖ ≤ c * Q * exp (-(ρ * D)) := by
  have hrow := (weightedRowNorm_le_iff.1 hK) x
  rw [← NNReal.coe_le_coe] at hrow
  push_cast at hrow
  have hterm : ∀ z, |WI x| * ‖μJ z • K x z • q z‖ ≤
      exp (ρ * dist (pI x) (pJ z)) * ‖forwardKernel μJ WI WJ K x z‖ * (Q * exp (-(ρ * D))) := by
    intro z
    by_cases hz : z ∈ S
    · have hW := hWJ z
      have hfk : ‖forwardKernel μJ WI WJ K x z‖ = |WI x| * |μJ z| / WJ z * ‖K x z‖ := by
        simp only [forwardKernel, of_apply, norm_smul, Real.norm_eq_abs, abs_div, abs_mul,
          abs_of_pos hW]
      have hq' : ‖q z‖ ≤ Q / WJ z := by rw [le_div_iff₀ hW]; linarith [hq z]
      have hexp : 1 ≤ exp (ρ * dist (pI x) (pJ z)) * exp (-(ρ * D)) := by
        rw [← exp_add]
        exact one_le_exp (by nlinarith [hD z hz])
      rw [hfk]
      calc |WI x| * ‖μJ z • K x z • q z‖ ≤ |WI x| * (|μJ z| * (‖K x z‖ * ‖q z‖)) :=
            by rw [norm_smul, Real.norm_eq_abs]; gcongr; exact norm_smul_le _ _
        _ ≤ |WI x| * (|μJ z| * (‖K x z‖ * (Q / WJ z))) := by gcongr
        _ = 1 * (|WI x| * |μJ z| / WJ z * ‖K x z‖) * Q := by field_simp
        _ ≤ (exp (ρ * dist (pI x) (pJ z)) * exp (-(ρ * D))) *
              (|WI x| * |μJ z| / WJ z * ‖K x z‖) * Q := by gcongr
        _ = _ := by ring
    · rw [hS z hz, smul_zero, smul_zero, norm_zero, mul_zero]
      positivity
  calc |WI x| * ‖measuredApply μJ K q x‖
      ≤ |WI x| * ∑ z, ‖μJ z • K x z • q z‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (abs_nonneg _)
    _ = ∑ z, |WI x| * ‖μJ z • K x z • q z‖ := by rw [Finset.mul_sum]
    _ ≤ ∑ z, exp (ρ * dist (pI x) (pJ z)) * ‖forwardKernel μJ WI WJ K x z‖ *
          (Q * exp (-(ρ * D))) :=
        Finset.sum_le_sum fun z _ ↦ hterm z
    _ = (∑ z, exp (ρ * dist (pI x) (pJ z)) * ‖forwardKernel μJ WI WJ K x z‖) *
          (Q * exp (-(ρ * D))) := by rw [Finset.sum_mul]
    _ ≤ c * (Q * exp (-(ρ * D))) := mul_le_mul_of_nonneg_right hrow (by positivity)
    _ = c * Q * exp (-(ρ * D)) := by ring

/-- **Supported interpolation** (research note rs100 (4.4)–(4.5)): let `Φ` map the fields on `J`
to the fields on `I` with `Φ 0 = 0`, differentiable along the segment `t ↦ t b`, `0 ≤ t ≤ 1`,
with derivative the measured action of a kernel `K t` whose forward kernel has weighted row norm
at most `c` at rate `ρ ≥ 0` for every `t`. If `W_J(z) ‖b(z)‖ ≤ Q` and `b` vanishes off `S`, then
`|W_I(x)| ‖Φ(b)(x)‖ ≤ c Q e^{-ρ D}` for every `D` at most the distance from `x` to the points
of `S` (`Φ(b) = ∫₀¹ DΦ(t b)[b] dt`; the whole row sum of each `K t` is bounded first, so there is
no factor `card S` and no count of the depth). -/
theorem mul_norm_apply_le_of_hasDerivAt_measuredApply {ρ : ℝ} (hρ : 0 ≤ ρ) {pI : I → P}
    {pJ : J → P} {μJ : J → ℝ} {WI : I → ℝ} {WJ : J → ℝ} (hWJ : ∀ z, 0 < WJ z)
    {Φ : (J → V) → I → V} (h0 : Φ 0 = 0) {b : J → V} {K : ℝ → Matrix I J R} {c : ℝ≥0}
    (hd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ Φ (s • b)) (measuredApply μJ (K t) b) t)
    (hK : ∀ t ∈ Set.Icc (0 : ℝ) 1, weightedRowNorm (expWeight ρ fun x z ↦ dist (pI x) (pJ z))
      (forwardKernel μJ WI WJ (K t)) ≤ c) {Q : ℝ} (hQ : 0 ≤ Q) (hb : ∀ z, WJ z * ‖b z‖ ≤ Q)
    {S : Set J} (hS : ∀ z ∉ S, b z = 0) (x : I) {D : ℝ}
    (hD : ∀ z ∈ S, D ≤ dist (pI x) (pJ z)) :
    |WI x| * ‖Φ b x‖ ≤ c * Q * exp (-(ρ * D)) := by
  have key := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := fun s : ℝ ↦ |WI x| • Φ (s • b) x)
    (f' := fun t ↦ |WI x| • measuredApply μJ (K t) b x)
    (fun t ht ↦ ((hasDerivAt_pi.1 (hd t ht) x).const_smul _).hasDerivWithinAt)
    (fun t ht ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_abs]
      exact mul_norm_measuredApply_le_of_weightedRowNorm_of_support hρ hWJ
        (hK t (Set.Ico_subset_Icc_self ht)) hQ hb hS x hD)
  simpa only [one_smul, zero_smul, h0, Pi.zero_apply, smul_zero, sub_zero, norm_smul,
    Real.norm_eq_abs, abs_abs] using key

end Norm

/-! ### The operator-valued kernel of a linear map of fields -/

section KernelOf

variable {K : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [DecidableEq J]
  [DecidableEq K]

omit [Fintype I] [Fintype J] in
/-- **The operator-valued measured kernel** of a continuous linear map of `V`-valued fields
(research note rs103 §8.3): `K(T)(x, z) = μ(z)⁻¹ (ev_x ∘ T ∘ ins_z) : V →L[ℝ] V`. -/
noncomputable def measuredKernelOfCLM (μ : J → ℝ) (T : (J → V) →L[ℝ] (I → V)) :
    Matrix I J (V →L[ℝ] V) :=
  of fun x z ↦ (μ z)⁻¹ •
    (ContinuousLinearMap.proj x).comp (T.comp (ContinuousLinearMap.single ℝ (fun _ : J ↦ V) z))

omit [Fintype I] [Fintype J] in
theorem measuredKernelOfCLM_apply (μ : J → ℝ) (T : (J → V) →L[ℝ] (I → V)) (x : I) (z : J)
    (v : V) : measuredKernelOfCLM μ T x z v = (μ z)⁻¹ • T (Pi.single z v) x :=
  rfl

omit [Fintype I] [Fintype J] in
/-- **An entry of the operator-valued kernel is bounded by the response to one input**: if
`‖T (δ_z v)(x)‖ ≤ C ‖v‖` for every `v`, then `‖K(T)(x, z)‖ ≤ |μ(z)|⁻¹ C`. -/
theorem norm_measuredKernelOfCLM_apply_le (μ : J → ℝ) {T : (J → V) →L[ℝ] (I → V)} {x : I}
    {z : J} {C : ℝ} (hC : 0 ≤ C) (hT : ∀ v, ‖T (Pi.single z v) x‖ ≤ C * ‖v‖) :
    ‖measuredKernelOfCLM μ T x z‖ ≤ |μ z|⁻¹ * C :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
    rw [measuredKernelOfCLM_apply, norm_smul, norm_inv, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hT v) (by positivity)

omit [Fintype I] in
/-- **A map of fields is the measured action of its operator-valued kernel**:
`(T q)(x) = ∑_z μ(z) K(T)(x, z)(q(z))`. -/
theorem measuredApply_measuredKernelOfCLM {μ : J → ℝ} (hμ : ∀ z, μ z ≠ 0)
    (T : (J → V) →L[ℝ] (I → V)) (q : J → V) :
    measuredApply μ (measuredKernelOfCLM μ T) q = T q := by
  funext x
  rw [measuredApply_apply_eq_sum_apply]
  conv_rhs => rw [← Finset.univ_sum_single q, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [measuredKernelOfCLM_apply, smul_smul, mul_inv_cancel₀ (hμ z), one_smul]

omit [Fintype I] in
/-- **Composition is the measured product of operator-valued kernels.** -/
theorem measuredKernelOfCLM_comp {μJ : J → ℝ} {μK : K → ℝ} (hμJ : ∀ z, μJ z ≠ 0)
    (S : (J → V) →L[ℝ] (I → V)) (T : (K → V) →L[ℝ] (J → V)) :
    measuredKernelOfCLM μK (S.comp T) =
      measuredMul μJ (measuredKernelOfCLM μJ S) (measuredKernelOfCLM μK T) := by
  ext x w v
  calc measuredKernelOfCLM μK (S.comp T) x w v = (μK w)⁻¹ • S (T (Pi.single w v)) x := rfl
    _ = S ((μK w)⁻¹ • T (Pi.single w v)) x := by rw [map_smul, Pi.smul_apply]
    _ = measuredApply μJ (measuredKernelOfCLM μJ S) ((μK w)⁻¹ • T (Pi.single w v)) x := by
        rw [measuredApply_measuredKernelOfCLM hμJ]
    _ = ∑ z, μJ z • measuredKernelOfCLM μJ S x z (measuredKernelOfCLM μK T z w v) := rfl
    _ = measuredMul μJ (measuredKernelOfCLM μJ S) (measuredKernelOfCLM μK T) x w v := by
        rw [measuredMul_apply, FunLike.coe_sum, Finset.sum_apply]
        exact Finset.sum_congr rfl fun z _ ↦ rfl

omit [Fintype I] [Fintype J] [DecidableEq K] in
/-- **The identity has the measured unit as operator-valued kernel.** -/
theorem measuredKernelOfCLM_id (μ : J → ℝ) :
    measuredKernelOfCLM μ (ContinuousLinearMap.id ℝ (J → V)) = measuredOne μ := by
  ext x z v
  rw [measuredKernelOfCLM_apply, ContinuousLinearMap.id_apply, measuredOne, diagonal_apply]
  by_cases h : x = z
  · subst h
    rw [ite_eq_left rfl, Pi.single_eq_same, Algebra.algebraMap_eq_smul_one]
    rfl
  · simp [h]

omit [Fintype I] [Fintype J] [NormedAddCommGroup V] [NormedSpace ℝ V] [DecidableEq K] in
/-- **The scalar kernel is the operator-valued kernel at `1`**: for a `𝕜`-linear map of scalar
fields, `K(T)(x, z) 1 = measuredKernelOf μ T x z`. -/
theorem measuredKernelOfCLM_apply_one (μ : J → ℝ) (T : (J → 𝕜) →L[𝕜] (I → 𝕜)) (x : I)
    (z : J) : measuredKernelOfCLM μ (T.restrictScalars ℝ) x z 1 = measuredKernelOf μ T x z :=
  rfl

end KernelOf

end Matrix
