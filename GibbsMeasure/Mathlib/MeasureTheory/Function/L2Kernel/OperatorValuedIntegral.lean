/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.MeasureTheory.Function.L2Kernel.OperatorValued

/-!
# The integral operator of a square-integrable operator-valued kernel

For `κ : Y × X → (F →L[ℂ] F)` square integrable for `ν ⊗ μ`, the **integral operator**
`(K f)(y) = ∫ κ(y, x) f(x) dμ(x)` is a bounded operator `L²(μ; F) → L²(ν; F)`
(`MeasureTheory.kernelOperator`) with `‖K f‖ ≤ ‖κ‖₂ ‖f‖`, whose values are the kernel integrals
almost everywhere (`MeasureTheory.coeFn_kernelOperator`) and whose matrix elements are the double
integrals (`MeasureTheory.inner_kernelOperator`). This is the operator-valued version of the
carrier's scalar `MeasureTheory.integralOperator` (`Mathlib/MeasureTheory/Function/L2Kernel`).

`MeasureTheory.tsum_integral_inner_integral_apply`: for integrable `φ, ψ` and kernels `k_i` with
`‖k_i(x, y)‖ ≤ c_i` where `φ x ≠ 0` and `ψ y ≠ 0`, `∑ c_i < ∞`, the double integrals of the
`k_i` sum to the double integral of `∑_i k_i`.
-/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal InnerProductSpace

noncomputable section

namespace MeasureTheory

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [SFinite μ] [SFinite ν]

/-- **The integral operator of an `L²` operator-valued kernel**,
`(K f)(y) = ∫ κ(y, x) f(x) dμ(x)`. -/
def kernelOperator (κ : Y × X → F →L[ℂ] F) (hκ : MemLp κ 2 (ν.prod μ)) :
    Lp F 2 μ →L[ℂ] Lp F 2 ν :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_integral_apply hκ f).toLp _
      map_add' := fun f g ↦ by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [ae_integrable_apply hκ f, ae_integrable_apply hκ g] with y hf hg
        rw [Pi.add_apply, ← integral_add hf hg]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add f g] with x hx
        rw [hx, Pi.add_apply, map_add]
      map_smul' := fun c f ↦ by
        simp only [RingHom.id_apply]
        rw [← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards with y
        rw [Pi.smul_apply, ← integral_smul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c f] with x hx
        rw [hx, Pi.smul_apply, map_smul] }
    (eLpNorm κ 2 (ν.prod μ)).toReal fun f ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      have h := lintegral_enorm_integral_apply_sq_le hκ f
      rw [← Lp.enorm_sq_eq_lintegral_two f] at h
      have hT : ‖(memLp_integral_apply hκ f).toLp _‖ₑ ^ 2 =
          ∫⁻ y, ‖∫ x, κ (y, x) (f x) ∂μ‖ₑ ^ 2 ∂ν := by
        rw [Lp.enorm_sq_eq_lintegral_two]
        refine lintegral_congr_ae ?_
        filter_upwards [(memLp_integral_apply hκ f).coeFn_toLp] with y hy
        rw [hy]
      have hk2 : ∫⁻ p, ‖κ p‖ₑ ^ 2 ∂(ν.prod μ) = eLpNorm κ 2 (ν.prod μ) ^ 2 := by
        have h2 := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (μ := ν.prod μ) two_ne_zero
          hκ.aestronglyMeasurable
        simp only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_two] at h2
        exact h2.symm
      rw [← hT, hk2, ← mul_pow] at h
      have h' := (ENNReal.pow_le_pow_left_iff two_ne_zero).1 h
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_toReal hκ.ne,
        ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at h'
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h'

omit [CompleteSpace F] in
theorem kernelOperator_apply (κ : Y × X → F →L[ℂ] F) (hκ : MemLp κ 2 (ν.prod μ))
    (f : Lp F 2 μ) : kernelOperator κ hκ f = (memLp_integral_apply hκ f).toLp _ :=
  rfl

omit [CompleteSpace F] in
theorem coeFn_kernelOperator (κ : Y × X → F →L[ℂ] F) (hκ : MemLp κ 2 (ν.prod μ))
    (f : Lp F 2 μ) :
    (kernelOperator κ hκ f : Y → F) =ᵐ[ν] fun y ↦ ∫ x, κ (y, x) (f x) ∂μ := by
  rw [kernelOperator_apply]
  exact (memLp_integral_apply hκ f).coeFn_toLp

omit [CompleteSpace F] in
theorem inner_kernelOperator (κ : Y × X → F →L[ℂ] F) (hκ : MemLp κ 2 (ν.prod μ))
    (φ : Lp F 2 ν) (f : Lp F 2 μ) :
    ⟪φ, kernelOperator κ hκ f⟫_ℂ = ∫ y, ⟪φ y, ∫ x, κ (y, x) (f x) ∂μ⟫_ℂ ∂ν := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_kernelOperator κ hκ f] with y hy
  rw [hy]

/-! ### Pointwise sums of strongly measurable functions -/

/-- A pointwise summable countable family of strongly measurable functions has a strongly
measurable sum. -/
theorem stronglyMeasurable_tsum {Z E : Type*} [MeasurableSpace Z] [NormedAddCommGroup E]
    {ι : Type*} [Countable ι] {f : ι → Z → E} (hf : ∀ i, StronglyMeasurable (f i))
    (hs : ∀ x, Summable fun i ↦ f i x) : StronglyMeasurable fun x ↦ ∑' i, f i x :=
  stronglyMeasurable_of_tendsto (atTop : Filter (Finset ι))
    (f := fun s x ↦ ∑ i ∈ s, f i x) (fun s ↦ Finset.stronglyMeasurable_fun_sum s fun i _ ↦ hf i)
    (tendsto_pi_nhds.2 fun x ↦ (hs x).hasSum)

/-! ### Summing kernels under a double integral -/

section TsumKernel

variable {V : Type*} [MeasurableSpace V] {μ : Measure V} [SFinite μ]

omit [SFinite μ] [SFinite ν] [CompleteSpace F] in
/-- `‖∫ y, k y (ψ y)‖ ≤ C ‖ψ‖₁` if `‖k y‖ ≤ C` wherever `ψ y ≠ 0`. -/
theorem norm_integral_apply_le {k : V → F →L[ℂ] F} {ψ : V → F} (hψ : Integrable ψ μ) {C : ℝ}
    (hk : ∀ y, ψ y ≠ 0 → ‖k y‖ ≤ C) : ‖∫ y, k y (ψ y) ∂μ‖ ≤ C * ∫ y, ‖ψ y‖ ∂μ := by
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hψ.norm.const_mul C) (ae_of_all _ fun y ↦ ?_)
  by_cases hy : ψ y = 0
  · simp [hy]
  · exact ((k y).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hk y hy) (norm_nonneg _))

omit [SFinite μ] [SFinite ν] [CompleteSpace F] in
/-- `‖∫ x, ⟪φ x, ∫ y, k x y (ψ y)⟫‖ ≤ C ‖φ‖₁ ‖ψ‖₁` if `‖k x y‖ ≤ C` wherever `φ x ≠ 0` and
`ψ y ≠ 0`. -/
theorem norm_integral_inner_integral_apply_le {k : V → V → F →L[ℂ] F} {φ ψ : V → F}
    (hφ : Integrable φ μ) (hψ : Integrable ψ μ) {C : ℝ}
    (hk : ∀ x y, φ x ≠ 0 → ψ y ≠ 0 → ‖k x y‖ ≤ C) :
    ‖∫ x, ⟪φ x, ∫ y, k x y (ψ y) ∂μ⟫_ℂ ∂μ‖ ≤ C * (∫ x, ‖φ x‖ ∂μ) * ∫ y, ‖ψ y‖ ∂μ := by
  set Ψ := ∫ y, ‖ψ y‖ ∂μ
  have hΨ : 0 ≤ Ψ := integral_nonneg fun _ ↦ norm_nonneg _
  rw [mul_comm C, mul_assoc, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (hφ.norm.mul_const _) (ae_of_all _ fun x ↦ ?_)
  by_cases hx : φ x = 0
  · simp [hx]
  · refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact norm_integral_apply_le hψ fun y hy ↦ hk x y hx hy

omit [SFinite μ] [SFinite ν] [CompleteSpace F] in
theorem integrable_apply_of_bound {k : V → F →L[ℂ] F} {ψ : V → F} (hψ : Integrable ψ μ)
    (hkm : AEStronglyMeasurable k μ) {C : ℝ} (hk : ∀ y, ψ y ≠ 0 → ‖k y‖ ≤ C) :
    Integrable (fun y ↦ k y (ψ y)) μ := by
  refine (hψ.norm.const_mul C).mono' ?_ (ae_of_all _ fun y ↦ ?_)
  · exact (isBoundedBilinearMap_apply (𝕜 := ℂ) (E := F) (F := F)).continuous
      |>.comp_aestronglyMeasurable₂ hkm hψ.aestronglyMeasurable
  · by_cases hy : ψ y = 0
    · simp [hy]
    · exact ((k y).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hk y hy) (norm_nonneg _))

omit [SFinite ν] in
/-- **Summing kernels under a double integral**: for integrable `φ, ψ` and strongly measurable
kernels `k_i` with `‖k_i(x, y)‖ ≤ c_i` wherever `φ x ≠ 0` and `ψ y ≠ 0`, `∑ c_i < ∞`,
`∑_i ∫ x, ⟪φ x, ∫ y, k_i x y (ψ y)⟫ = ∫ x, ⟪φ x, ∫ y, (∑_i k_i x y) (ψ y)⟫`. -/
theorem tsum_integral_inner_integral_apply {ι : Type*} [Countable ι]
    {k : ι → V → V → F →L[ℂ] F} {φ ψ : V → F} (hφ : Integrable φ μ) (hψ : Integrable ψ μ)
    (hkm : ∀ i, StronglyMeasurable (Function.uncurry (k i))) {c : ι → ℝ}
    (hc : Summable c) (hk : ∀ i x y, φ x ≠ 0 → ψ y ≠ 0 → ‖k i x y‖ ≤ c i) :
    ∑' i, ∫ x, ⟪φ x, ∫ y, k i x y (ψ y) ∂μ⟫_ℂ ∂μ =
      ∫ x, ⟪φ x, ∫ y, (∑' i, k i x y) (ψ y) ∂μ⟫_ℂ ∂μ := by
  set Ψ := ∫ y, ‖ψ y‖ ∂μ
  set Φ := ∫ x, ‖φ x‖ ∂μ
  have hΨ : 0 ≤ Ψ := integral_nonneg fun _ ↦ norm_nonneg _
  set I : ι → V → F := fun i x ↦ ∫ y, k i x y (ψ y) ∂μ
  have hIb : ∀ i x, φ x ≠ 0 → ‖I i x‖ ≤ c i * Ψ := fun i x hx ↦
    norm_integral_apply_le hψ fun y hy ↦ hk i x y hx hy
  have hIm : ∀ i, AEStronglyMeasurable (I i) μ := fun i ↦ by
    have h : AEStronglyMeasurable (Function.uncurry fun x y ↦ k i x y (ψ y)) (μ.prod μ) :=
      (isBoundedBilinearMap_apply (𝕜 := ℂ) (E := F) (F := F)).continuous
        |>.comp_aestronglyMeasurable₂ (hkm i).aestronglyMeasurable
          (hψ.aestronglyMeasurable.comp_snd)
    exact h.integral_prod_right'
  set g : ι → V → ℂ := fun i x ↦ ⟪φ x, I i x⟫_ℂ
  have hgb : ∀ i x, ‖g i x‖ ≤ c i * Ψ * ‖φ x‖ := fun i x ↦ by
    by_cases hx : φ x = 0
    · simp [g, hx]
    · refine (norm_inner_le_norm _ _).trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hIb i x hx) (norm_nonneg _)
  have hgi : ∀ i, Integrable (g i) μ := fun i ↦
    (hφ.norm.const_mul (c i * Ψ)).mono' (hφ.aestronglyMeasurable.inner (hIm i))
      (ae_of_all _ (hgb i))
  have hgs : Summable fun i ↦ ∫ x, ‖g i x‖ ∂μ := by
    refine Summable.of_nonneg_of_le (fun i ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun i ↦ ?_) ((hc.mul_right Ψ).mul_right Φ)
    calc ∫ x, ‖g i x‖ ∂μ ≤ ∫ x, c i * Ψ * ‖φ x‖ ∂μ :=
          integral_mono (hgi i).norm (hφ.norm.const_mul _) (hgb i)
      _ = c i * Ψ * Φ := integral_const_mul _ _
  rw [integral_tsum_of_summable_integral_norm hgi hgs]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  by_cases hx : φ x = 0
  · simp [g, hx]
  have hIs : Summable fun i ↦ I i x :=
    Summable.of_norm_bounded (hc.mul_right Ψ) fun i ↦ hIb i x hx
  have h1 : ∑' i, g i x = ⟪φ x, ∑' i, I i x⟫_ℂ :=
    ((innerSL ℂ (φ x)).map_tsum hIs).symm
  change ∑' i, g i x = _
  rw [h1]
  congr 1
  have hfi : ∀ i, Integrable (fun y ↦ k i x y (ψ y)) μ := fun i ↦
    integrable_apply_of_bound hψ
      ((hkm i).comp_measurable measurable_prodMk_left).aestronglyMeasurable
      fun y hy ↦ hk i x y hx hy
  have hfs : Summable fun i ↦ ∫ y, ‖k i x y (ψ y)‖ ∂μ := by
    refine Summable.of_nonneg_of_le (fun i ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun i ↦ ?_) (hc.mul_right Ψ)
    rw [← integral_const_mul]
    refine integral_mono (hfi i).norm (hψ.norm.const_mul _) fun y ↦ ?_
    by_cases hy : ψ y = 0
    · simp [hy]
    · exact ((k i x y).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hk i x y hx hy) (norm_nonneg _))
  rw [integral_tsum_of_summable_integral_norm hfi hfs]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  by_cases hy : ψ y = 0
  · simp [hy]
  have hks : Summable fun i ↦ k i x y :=
    Summable.of_norm_bounded hc fun i ↦ hk i x y hx hy
  exact ((ContinuousLinearMap.apply ℂ F (ψ y)).map_tsum hks).symm

end TsumKernel

end MeasureTheory
