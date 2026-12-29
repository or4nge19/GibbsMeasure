/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Convolution.Young
public import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# The trace of a product of operator-valued kernel operators

Let `F` be a finite-dimensional complex inner product space. An operator
`T : L²(μ; F) → L²(ν; F)` has the operator-valued kernel `κ : Y × X → (F →L[ℂ] F)` when
`(T ψ)(y) = ∫ κ(y, x) ψ(x) dμ(x)` for `ν`-almost every `y`, for every `ψ`.

* **The trace of a product of two such operators** with square-integrable kernels `κ₁`, `κ₂` is
  the integral of the trace of the cyclic product of the kernels, in every countable Hilbert
  basis `(eᵢ)` of `L²(μ; F)`:
  `∑ᵢ ⟪eᵢ, T₂ T₁ eᵢ⟫ = ∫∫ tr (κ₁(y, x) κ₂(x, y)) dμ(x) dν(y)`
  (`MeasureTheory.tsum_inner_comp_apply_eq_integral_trace_of_ae_eq`). The operator-valued
  integrand `κ₁(p) κ₂(p.swap)` is Bochner integrable on `ν ⊗ μ`
  (`MeasureTheory.MemLp.integrable_comp_swap`), hence so is its trace
  (`MeasureTheory.MemLp.integrable_trace_comp_swap`).
  For an orthonormal basis `(f_α)` of `F`, `⟪f_α, (T₁ eᵢ)(y)⟫ = ⟪G_α(y), eᵢ⟫` with
  `G_α(y) = κ₁(y, ·)† f_α` and `∫ ⟪eᵢ(x), κ₂(x, y) f_α⟫ dμ(x) = ⟪eᵢ, Φ_α(y)⟫` with
  `Φ_α(y) = κ₂(·, y) f_α`, so `⟪eᵢ, T₂ T₁ eᵢ⟫ = ∑_α ∫ ⟪G_α(y), eᵢ⟫ ⟪eᵢ, Φ_α(y)⟫ dν(y)`; the
  sum over `i` is Parseval's identity under the integral
  (`HilbertBasis.hasSum_integral_inner_mul_inner`, with the bound
  `HilbertBasis.lintegral_enorm_inner_mul_inner_le` and
  `HilbertBasis.integrable_inner_mul_inner`), and
  `∑_α ⟪G_α(y), Φ_α(y)⟫ = ∫ tr (κ₁(y, x) κ₂(x, y)) dμ(x)`.
* **Composition with a convolution**: on an abelian group `G` with an invariant measure `μ`, if
  `T` has the square-integrable kernel `κ` and `g : G → (F →L[ℂ] F)` is integrable, then
  `T ∘ (· ⋆ g)` (`MeasureTheory.Lp.convolutionL`) has the kernel
  `(y, η) ↦ ∫ κ(y, ζ) g(ζ - η) dμ(ζ)` (`MeasureTheory.ae_eq_integral_comp_sub_apply_of_ae_eq`),
  which is square integrable (`MeasureTheory.memLp_integral_comp_sub`), by the kernel form of
  Young's inequality `∫ (∫ a(t) c(t - x) dt)² dx ≤ (∫ c)² ∫ a²`
  (`MeasureTheory.lintegral_lintegral_mul_sub_sq_le`).

## Searches

Mathlib `d13f23b7` has Parseval's identity in a Hilbert basis
(`HilbertBasis.hasSum_inner_mul_inner`) but not under an integral, the trace of an endomorphism
of a finite-dimensional space in an orthonormal basis (`LinearMap.trace_eq_sum_inner`), and no
integral operators on `L²`. The carrier's `Mathlib/MeasureTheory/Function/L2Kernel.lean`
(`tsum_inner_comp_apply_eq_integral_of_hasL2Kernel`) and `L2Kernel/Trace.lean` have the trace
formulas for scalar kernels on `Lp ℂ 2`, and `L2Kernel/OperatorValued.lean` the Hilbert–Schmidt
bound for operator-valued kernels but no trace. The carrier's `Analysis/Convolution/Young.lean`
bounds `∫ ‖f ⋆ g‖²` (`lintegral_enorm_convolution_sq_le`) and defines `Lp.convolutionL`, with no
kernel of a composite with it. The names introduced here were grepped in Mathlib and the carrier
and are absent.
-/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal InnerProductSpace Convolution

namespace HilbertBasis

variable {𝕜 Y H ι : Type*} [RCLike 𝕜] [MeasurableSpace Y] {ν : Measure Y}
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The bound `∫ |⟪G, eᵢ⟫ ⟪eᵢ, F⟫| ≤ ∫ |⟪eᵢ, G⟫|² + ∫ |⟪eᵢ, F⟫|²` behind Parseval's identity under
the integral. -/
theorem lintegral_enorm_inner_mul_inner_le (b : HilbertBasis ι 𝕜 H) {G F : Y → H} (i : ι)
    (hG : AEStronglyMeasurable (fun y ↦ ⟪G y, b i⟫_𝕜) ν) :
    ∫⁻ y, ‖⟪G y, b i⟫_𝕜 * ⟪b i, F y⟫_𝕜‖ₑ ∂ν ≤
      (∫⁻ y, ‖⟪b i, G y⟫_𝕜‖ₑ ^ 2 ∂ν) + ∫⁻ y, ‖⟪b i, F y⟫_𝕜‖ₑ ^ 2 ∂ν := by
  have hab : ∀ a c : ℝ≥0∞, a * c ≤ a ^ 2 + c ^ 2 := fun a c ↦ by
    rcases le_total a c with h | h
    · exact (mul_le_mul_left h c).trans (by rw [← sq]; exact le_add_self)
    · exact (mul_le_mul_right h a).trans (by rw [← sq]; exact le_self_add)
  have hGm : AEMeasurable (fun y ↦ ‖⟪b i, G y⟫_𝕜‖ₑ ^ 2) ν :=
    (hG.enorm.pow_const 2).congr (ae_of_all _ fun y ↦ by simp only [enorm_inner_symm (G y)])
  rw [← lintegral_add_left' hGm]
  refine lintegral_mono fun y ↦ ?_
  rw [enorm_mul, enorm_inner_symm (G y)]
  exact hab _ _

/-- If `∫ ‖G‖²` and `∫ ‖F‖²` are finite and the coefficients are measurable, then
`y ↦ ⟪G y, eᵢ⟫ ⟪eᵢ, F y⟫` is integrable. -/
theorem integrable_inner_mul_inner (b : HilbertBasis ι 𝕜 H) {G F : Y → H} (i : ι)
    (hG : AEStronglyMeasurable (fun y ↦ ⟪G y, b i⟫_𝕜) ν)
    (hF : AEStronglyMeasurable (fun y ↦ ⟪b i, F y⟫_𝕜) ν)
    (hG2 : ∫⁻ y, ‖G y‖ₑ ^ 2 ∂ν ≠ ∞) (hF2 : ∫⁻ y, ‖F y‖ₑ ^ 2 ∂ν ≠ ∞) :
    Integrable (fun y ↦ ⟪G y, b i⟫_𝕜 * ⟪b i, F y⟫_𝕜) ν := by
  have hb : ‖b i‖ₑ = 1 := by rw [← ofReal_norm, b.orthonormal.1 i, ENNReal.ofReal_one]
  refine ⟨hG.mul hF, (b.lintegral_enorm_inner_mul_inner_le i hG).trans_lt ?_⟩
  refine ENNReal.add_lt_top.2 ⟨?_, ?_⟩
  · refine (lintegral_mono fun y ↦ pow_le_pow_left' ?_ 2).trans_lt hG2.lt_top
    exact (enorm_inner_le_enorm _ _).trans_eq (by rw [hb, one_mul])
  · refine (lintegral_mono fun y ↦ pow_le_pow_left' ?_ 2).trans_lt hF2.lt_top
    exact (enorm_inner_le_enorm _ _).trans_eq (by rw [hb, one_mul])

variable [Countable ι]

/-- **Parseval's identity under the integral**: for `G, F : Y → H` with measurable coefficients
in a countable Hilbert basis `(eᵢ)` and `∫ ‖G‖², ∫ ‖F‖² < ∞`,
`∑ᵢ ∫ ⟪G y, eᵢ⟫ ⟪eᵢ, F y⟫ dν(y) = ∫ ⟪G y, F y⟫ dν(y)`. -/
theorem hasSum_integral_inner_mul_inner (b : HilbertBasis ι 𝕜 H) {G F : Y → H}
    (hG : ∀ i, AEStronglyMeasurable (fun y ↦ ⟪G y, b i⟫_𝕜) ν)
    (hF : ∀ i, AEStronglyMeasurable (fun y ↦ ⟪b i, F y⟫_𝕜) ν)
    (hG2 : ∫⁻ y, ‖G y‖ₑ ^ 2 ∂ν ≠ ∞) (hF2 : ∫⁻ y, ‖F y‖ₑ ^ 2 ∂ν ≠ ∞) :
    HasSum (fun i ↦ ∫ y, ⟪G y, b i⟫_𝕜 * ⟪b i, F y⟫_𝕜 ∂ν) (∫ y, ⟪G y, F y⟫_𝕜 ∂ν) := by
  have hGm : ∀ i, AEMeasurable (fun y ↦ ‖⟪b i, G y⟫_𝕜‖ₑ ^ 2) ν := fun i ↦
    ((hG i).enorm.pow_const 2).congr (ae_of_all _ fun y ↦ by simp only [enorm_inner_symm (G y)])
  have hFm : ∀ i, AEMeasurable (fun y ↦ ‖⟪b i, F y⟫_𝕜‖ₑ ^ 2) ν := fun i ↦
    (hF i).enorm.pow_const 2
  have hsum : ∑' i, ∫⁻ y, ‖⟪G y, b i⟫_𝕜 * ⟪b i, F y⟫_𝕜‖ₑ ∂ν ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hG2, hF2⟩) ?_
    calc ∑' i, ∫⁻ y, ‖⟪G y, b i⟫_𝕜 * ⟪b i, F y⟫_𝕜‖ₑ ∂ν
        ≤ ∑' i, ((∫⁻ y, ‖⟪b i, G y⟫_𝕜‖ₑ ^ 2 ∂ν) + ∫⁻ y, ‖⟪b i, F y⟫_𝕜‖ₑ ^ 2 ∂ν) :=
          ENNReal.tsum_le_tsum fun i ↦ b.lintegral_enorm_inner_mul_inner_le i (hG i)
      _ = (∫⁻ y, ‖G y‖ₑ ^ 2 ∂ν) + ∫⁻ y, ‖F y‖ₑ ^ 2 ∂ν := by
          rw [ENNReal.tsum_add, ← lintegral_tsum hGm, ← lintegral_tsum hFm]
          simp only [b.tsum_eNorm_inner_sq]
  have hmeas : ∀ i, AEStronglyMeasurable (fun y ↦ ⟪G y, b i⟫_𝕜 * ⟪b i, F y⟫_𝕜) ν :=
    fun i ↦ (hG i).mul (hF i)
  have h := hasSum_integral_of_summable_integral_norm
    (fun i ↦ b.integrable_inner_mul_inner i (hG i) (hF i) hG2 hF2) (by
      simp only [fun i ↦ integral_norm_eq_lintegral_enorm (hmeas i)]
      exact ENNReal.summable_toReal hsum)
  simpa only [b.tsum_inner_mul_inner] using h

end HilbertBasis

namespace MeasureTheory

section Trace

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- The composite `κ₁(y, x) κ₂(x, y)` of two square-integrable operator-valued kernels is
Bochner integrable on `ν ⊗ μ` (Cauchy–Schwarz). -/
theorem MemLp.integrable_comp_swap [SFinite μ] [SFinite ν] {κ₁ : Y × X → F →L[ℂ] F}
    {κ₂ : X × Y → F →L[ℂ] F} (hκ₁ : MemLp κ₁ 2 (ν.prod μ)) (hκ₂ : MemLp κ₂ 2 (μ.prod ν)) :
    Integrable (fun p : Y × X ↦ κ₁ p ∘L κ₂ p.swap) (ν.prod μ) := by
  have hκ₂' : MemLp (fun p : Y × X ↦ κ₂ p.swap) 2 (ν.prod μ) :=
    hκ₂.comp_measurePreserving Measure.measurePreserving_swap
  refine Integrable.mono' (hκ₁.norm.integrable_mul hκ₂'.norm) ?_ (ae_of_all _ fun p ↦ ?_)
  · exact (ContinuousLinearMap.compL ℂ F F F).continuous₂.comp_aestronglyMeasurable₂
      hκ₁.aestronglyMeasurable hκ₂'.aestronglyMeasurable
  · exact ContinuousLinearMap.opNorm_comp_le _ _

variable [FiniteDimensional ℂ F]

/-- The trace `tr (κ₁(y, x) κ₂(x, y))` of the composite of two square-integrable operator-valued
kernels is integrable on `ν ⊗ μ`. -/
theorem MemLp.integrable_trace_comp_swap [SFinite μ] [SFinite ν] {κ₁ : Y × X → F →L[ℂ] F}
    {κ₂ : X × Y → F →L[ℂ] F} (hκ₁ : MemLp κ₁ 2 (ν.prod μ)) (hκ₂ : MemLp κ₂ 2 (μ.prod ν)) :
    Integrable (fun p : Y × X ↦ LinearMap.trace ℂ F (κ₁ p ∘L κ₂ p.swap)) (ν.prod μ) :=
  (LinearMap.toContinuousLinearMap
    ((LinearMap.trace ℂ F) ∘ₗ ContinuousLinearMap.coeLM ℂ)).integrable_comp
      (hκ₁.integrable_comp_swap hκ₂)

variable [CompleteSpace F] [SFinite μ] [SFinite ν]

/-- **The trace of a product of two operator-valued `L²`-kernel operators**: if
`T₁ : L²(μ; F) → L²(ν; F)` and `T₂ : L²(ν; F) → L²(μ; F)` have the square-integrable kernels
`κ₁`, `κ₂`, then in every countable Hilbert basis of `L²(μ; F)`,
`∑ᵢ ⟪eᵢ, T₂ T₁ eᵢ⟫ = ∫∫ tr (κ₁(y, x) κ₂(x, y)) dμ(x) dν(y)`. -/
theorem tsum_inner_comp_apply_eq_integral_trace_of_ae_eq
    {T₁ : Lp F 2 μ →L[ℂ] Lp F 2 ν} {T₂ : Lp F 2 ν →L[ℂ] Lp F 2 μ}
    {κ₁ : Y × X → F →L[ℂ] F} {κ₂ : X × Y → F →L[ℂ] F}
    (hκ₁ : MemLp κ₁ 2 (ν.prod μ)) (hκ₂ : MemLp κ₂ 2 (μ.prod ν))
    (hT₁ : ∀ ψ : Lp F 2 μ, (T₁ ψ : Y → F) =ᵐ[ν] fun y ↦ ∫ x, κ₁ (y, x) (ψ x) ∂μ)
    (hT₂ : ∀ φ : Lp F 2 ν, (T₂ φ : X → F) =ᵐ[μ] fun x ↦ ∫ y, κ₂ (x, y) (φ y) ∂ν)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp F 2 μ)) :
    ∑' i, ⟪b i, (T₂ ∘L T₁) (b i)⟫_ℂ =
      ∫ y, ∫ x, LinearMap.trace ℂ F (κ₁ (y, x) ∘L κ₂ (x, y)) ∂μ ∂ν := by
  classical
  set f := stdOrthonormalBasis ℂ F
  have hf1 : ∀ α, ‖f α‖ₑ = 1 := fun α ↦ by
    rw [← ofReal_norm, f.orthonormal.1 α, ENNReal.ofReal_one]
  have hadjn : ∀ (A : F →L[ℂ] F) α, ‖ContinuousLinearMap.adjoint A (f α)‖ ≤ 1 * ‖A‖ :=
    fun A α ↦ ((ContinuousLinearMap.adjoint A).le_opNorm _).trans (by
      rw [f.orthonormal.1 α, mul_one, LinearIsometryEquiv.norm_map, one_mul])
  have happn : ∀ (A : F →L[ℂ] F) α, ‖A (f α)‖ ≤ 1 * ‖A‖ :=
    fun A α ↦ (A.le_opNorm _).trans (by rw [f.orthonormal.1 α, mul_one, one_mul])
  have hadjc : Continuous fun A : F →L[ℂ] F ↦ ContinuousLinearMap.adjoint A :=
    (ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := F) (F := F)).continuous
  have hκ₂' : MemLp (fun p : Y × X ↦ κ₂ p.swap) 2 (ν.prod μ) :=
    hκ₂.comp_measurePreserving Measure.measurePreserving_swap
  have hs₁ := hκ₁.ae_memLp_two_slice
  have hs₂ : ∀ᵐ y ∂ν, MemLp (fun x ↦ κ₂ (x, y)) 2 μ := hκ₂'.ae_memLp_two_slice
  have hadj : ∀ y α, MemLp (fun x ↦ κ₁ (y, x)) 2 μ →
      MemLp (fun x ↦ ContinuousLinearMap.adjoint (κ₁ (y, x)) (f α)) 2 μ := fun y α h ↦
    h.of_le_mul ((hadjc.clm_apply continuous_const).comp_aestronglyMeasurable
      h.aestronglyMeasurable) (ae_of_all _ fun x ↦ hadjn _ α)
  have happ : ∀ y α, MemLp (fun x ↦ κ₂ (x, y)) 2 μ → MemLp (fun x ↦ κ₂ (x, y) (f α)) 2 μ :=
    fun y α h ↦ h.of_le_mul ((continuous_id.clm_apply continuous_const).comp_aestronglyMeasurable
      h.aestronglyMeasurable) (ae_of_all _ fun x ↦ happn _ α)
  -- the slices, paired with the basis `f`, as elements of `L²(μ; F)`
  set G : Fin (Module.finrank ℂ F) → Y → Lp F 2 μ := fun α y ↦
    if h : MemLp (fun x ↦ κ₁ (y, x)) 2 μ then (hadj y α h).toLp _ else 0 with hG
  set Φ : Fin (Module.finrank ℂ F) → Y → Lp F 2 μ := fun α y ↦
    if h : MemLp (fun x ↦ κ₂ (x, y)) 2 μ then (happ y α h).toLp _ else 0 with hΦ
  have hGi : ∀ α i, ∀ᵐ y ∂ν, ⟪G α y, b i⟫_ℂ = ⟪f α, (T₁ (b i) : Y → F) y⟫_ℂ := by
    intro α i
    filter_upwards [hT₁ (b i), hs₁, ae_integrable_apply hκ₁ (b i)] with y hy hy₁ hyi
    simp only [hG, hy₁, dite_true]
    rw [hy, ← integral_inner hyi, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hadj y α hy₁).coeFn_toLp] with x hx
    rw [hx, ContinuousLinearMap.adjoint_inner_left]
  have hΦi : ∀ α i, ∀ᵐ y ∂ν,
      ⟪b i, Φ α y⟫_ℂ = ∫ x, ⟪(b i : X → F) x, κ₂ (x, y) (f α)⟫_ℂ ∂μ := by
    intro α i
    filter_upwards [hs₂] with y hy₂
    simp only [hΦ, hy₂, dite_true]
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(happ y α hy₂).coeFn_toLp] with x hx
    rw [hx]
  have hGm : ∀ α i, AEStronglyMeasurable (fun y ↦ ⟪G α y, b i⟫_ℂ) ν := fun α i ↦
    (aestronglyMeasurable_const.inner (Lp.aestronglyMeasurable (T₁ (b i)))).congr
      ((hGi α i).mono fun y h ↦ h.symm)
  have hΦm : ∀ α i, AEStronglyMeasurable (fun y ↦ ⟪b i, Φ α y⟫_ℂ) ν := fun α i ↦ by
    have h : AEStronglyMeasurable (fun p : Y × X ↦ ⟪(b i : X → F) p.2, κ₂ p.swap (f α)⟫_ℂ)
        (ν.prod μ) :=
      (Lp.aestronglyMeasurable (b i)).comp_snd.inner
        ((continuous_id.clm_apply continuous_const).comp_aestronglyMeasurable
          hκ₂'.aestronglyMeasurable)
    exact h.integral_prod_right'.congr ((hΦi α i).mono fun y h ↦ h.symm)
  have hG2 : ∀ α, ∫⁻ y, ‖G α y‖ₑ ^ 2 ∂ν ≠ ∞ := fun α ↦ by
    refine ne_top_of_le_ne_top hκ₁.lintegral_enorm_sq_lt_top.ne ?_
    rw [lintegral_prod _ (hκ₁.aestronglyMeasurable.enorm.pow_const 2)]
    refine lintegral_mono_ae ?_
    filter_upwards [hs₁] with y hy₁
    simp only [hG, hy₁, dite_true]
    rw [Lp.enorm_sq_eq_lintegral_two]
    refine lintegral_mono_ae ?_
    filter_upwards [(hadj y α hy₁).coeFn_toLp] with x hx
    rw [hx]
    gcongr
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((hadjn _ α).trans_eq (one_mul _))
  have hΦ2 : ∀ α, ∫⁻ y, ‖Φ α y‖ₑ ^ 2 ∂ν ≠ ∞ := fun α ↦ by
    refine ne_top_of_le_ne_top hκ₂'.lintegral_enorm_sq_lt_top.ne ?_
    rw [lintegral_prod _ (hκ₂'.aestronglyMeasurable.enorm.pow_const 2)]
    refine lintegral_mono_ae ?_
    filter_upwards [hs₂] with y hy₂
    simp only [hΦ, hy₂, dite_true]
    rw [Lp.enorm_sq_eq_lintegral_two]
    refine lintegral_mono_ae ?_
    filter_upwards [(happ y α hy₂).coeFn_toLp] with x hx
    rw [hx]
    gcongr
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((happn _ α).trans_eq (one_mul _))
  -- each diagonal entry
  have hterm : ∀ i, ⟪b i, (T₂ ∘L T₁) (b i)⟫_ℂ =
      ∑ α, ∫ y, ⟪G α y, b i⟫_ℂ * ⟪b i, Φ α y⟫_ℂ ∂ν := by
    intro i
    set g := T₁ (b i) with hg
    have hprod : MemLp (fun p : X × Y ↦ ‖(b i : X → F) p.1‖ * ‖(g : Y → F) p.2‖) 2
        (μ.prod ν) := by
      refine memLp_two_of_lintegral_enorm_sq_ne_top
        ((Lp.aestronglyMeasurable (b i)).norm.comp_fst.mul
          (Lp.aestronglyMeasurable g).norm.comp_snd) ?_
      simp only [enorm_mul, enorm_norm, mul_pow]
      rw [lintegral_prod_mul ((Lp.aestronglyMeasurable (b i)).enorm.pow_const 2)
        ((Lp.aestronglyMeasurable g).enorm.pow_const 2)]
      exact ENNReal.mul_ne_top (Lp.memLp (b i)).lintegral_enorm_sq_lt_top.ne
        (Lp.memLp g).lintegral_enorm_sq_lt_top.ne
    have hint : Integrable (fun p : X × Y ↦ ⟪(b i : X → F) p.1, κ₂ p ((g : Y → F) p.2)⟫_ℂ)
        (μ.prod ν) := by
      refine Integrable.mono' (hprod.integrable_mul hκ₂.norm) ?_ (ae_of_all _ fun p ↦ ?_)
      · exact (Lp.aestronglyMeasurable (b i)).comp_fst.inner
          (aestronglyMeasurable_apply_snd hκ₂.aestronglyMeasurable (Lp.aestronglyMeasurable g))
      · refine (norm_inner_le_norm _ _).trans ?_
        simp only [Pi.mul_apply]
        calc ‖(b i : X → F) p.1‖ * ‖κ₂ p ((g : Y → F) p.2)‖
            ≤ ‖(b i : X → F) p.1‖ * (‖κ₂ p‖ * ‖(g : Y → F) p.2‖) := by
              gcongr
              exact (κ₂ p).le_opNorm _
          _ = _ := by ring
    rw [← integral_finsetSum _ fun α _ ↦
      HilbertBasis.integrable_inner_mul_inner b i (hGm α i) (hΦm α i) (hG2 α) (hΦ2 α)]
    calc ⟪b i, (T₂ ∘L T₁) (b i)⟫_ℂ = ∫ x, ⟪(b i : X → F) x, (T₂ g : X → F) x⟫_ℂ ∂μ := by
          rw [ContinuousLinearMap.comp_apply, L2.inner_def]
      _ = ∫ x, ∫ y, ⟪(b i : X → F) x, κ₂ (x, y) ((g : Y → F) y)⟫_ℂ ∂ν ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [hT₂ g, ae_integrable_apply hκ₂ g] with x hx hxi
          rw [hx, integral_inner hxi]
      _ = ∫ y, ∫ x, ⟪(b i : X → F) x, κ₂ (x, y) ((g : Y → F) y)⟫_ℂ ∂μ ∂ν :=
          integral_integral_swap hint
      _ = ∫ y, ∑ α, ⟪G α y, b i⟫_ℂ * ⟪b i, Φ α y⟫_ℂ ∂ν := by
          refine integral_congr_ae ?_
          have hGall : ∀ᵐ y ∂ν, ∀ α, ⟪G α y, b i⟫_ℂ = ⟪f α, (g : Y → F) y⟫_ℂ :=
            ae_all_iff.2 fun α ↦ hGi α i
          have hΦall : ∀ᵐ y ∂ν, ∀ α,
              ⟪b i, Φ α y⟫_ℂ = ∫ x, ⟪(b i : X → F) x, κ₂ (x, y) (f α)⟫_ℂ ∂μ :=
            ae_all_iff.2 fun α ↦ hΦi α i
          filter_upwards [hGall, hΦall, hs₂] with y hyG hyΦ hy₂
          have hxint : ∀ α, Integrable (fun x ↦ ⟪(b i : X → F) x, κ₂ (x, y) (f α)⟫_ℂ) μ :=
            fun α ↦ (L2.integrable_inner (b i) ((happ y α hy₂).toLp _)).congr (by
              filter_upwards [(happ y α hy₂).coeFn_toLp] with x hx
              rw [hx])
          calc ∫ x, ⟪(b i : X → F) x, κ₂ (x, y) ((g : Y → F) y)⟫_ℂ ∂μ
              = ∫ x, ∑ α, ⟪f α, (g : Y → F) y⟫_ℂ *
                  ⟪(b i : X → F) x, κ₂ (x, y) (f α)⟫_ℂ ∂μ := by
                refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
                conv_lhs => rw [← f.sum_repr' ((g : Y → F) y)]
                simp only [map_sum, map_smul, inner_sum, inner_smul_right]
            _ = ∑ α, ⟪f α, (g : Y → F) y⟫_ℂ *
                  ∫ x, ⟪(b i : X → F) x, κ₂ (x, y) (f α)⟫_ℂ ∂μ := by
                rw [integral_finsetSum _ fun α _ ↦ (hxint α).const_mul _]
                simp only [integral_const_mul]
            _ = _ := by simp only [hyG, hyΦ]
  -- the pairing of the slices
  have hGΦ : ∀ α, ∀ᵐ y ∂ν,
      ⟪G α y, Φ α y⟫_ℂ = ∫ x, ⟪f α, (κ₁ (y, x) ∘L κ₂ (x, y)) (f α)⟫_ℂ ∂μ := by
    intro α
    filter_upwards [hs₁, hs₂] with y hy₁ hy₂
    simp only [hG, hΦ, hy₁, hy₂, dite_true]
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hadj y α hy₁).coeFn_toLp, (happ y α hy₂).coeFn_toLp] with x hx₁ hx₂
    rw [hx₁, hx₂, ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.comp_apply]
  have hK := hκ₁.integrable_comp_swap hκ₂
  have hfα : ∀ α, Integrable (fun p : Y × X ↦ ⟪f α, (κ₁ p ∘L κ₂ p.swap) (f α)⟫_ℂ)
      (ν.prod μ) := fun α ↦
    ((innerSL ℂ (f α)).comp (ContinuousLinearMap.apply ℂ F (f α))).integrable_comp hK
  calc ∑' i, ⟪b i, (T₂ ∘L T₁) (b i)⟫_ℂ
      = ∑' i, ∑ α, ∫ y, ⟪G α y, b i⟫_ℂ * ⟪b i, Φ α y⟫_ℂ ∂ν := tsum_congr hterm
    _ = ∑ α, ∫ y, ⟪G α y, Φ α y⟫_ℂ ∂ν := (hasSum_sum fun α _ ↦
        b.hasSum_integral_inner_mul_inner (hGm α) (hΦm α) (hG2 α) (hΦ2 α)).tsum_eq
    _ = ∑ α, ∫ p, ⟪f α, (κ₁ p ∘L κ₂ p.swap) (f α)⟫_ℂ ∂(ν.prod μ) := by
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [integral_prod _ (hfα α)]
        exact integral_congr_ae (hGΦ α)
    _ = ∫ p, ∑ α, ⟪f α, (κ₁ p ∘L κ₂ p.swap) (f α)⟫_ℂ ∂(ν.prod μ) :=
        (integral_finsetSum _ fun α _ ↦ hfα α).symm
    _ = ∫ p, LinearMap.trace ℂ F (κ₁ p ∘L κ₂ p.swap) ∂(ν.prod μ) := by
        simp only [LinearMap.trace_eq_sum_inner _ f, ContinuousLinearMap.coe_coe]
    _ = _ := integral_prod _ (hκ₁.integrable_trace_comp_swap hκ₂)


end Trace

section Convolution

open Measure

variable {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
  {μ : Measure G} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]

/-- **Young's inequality for a kernel**, in `ℝ≥0∞`: `∫ (∫ a(t) c(t - x) dt)² dx ≤ (∫ c)² ∫ a²`,
from the weighted Cauchy–Schwarz inequality `ENNReal.lintegral_mul_sq_le` and Tonelli. -/
theorem lintegral_lintegral_mul_sub_sq_le {a c : G → ℝ≥0∞} (ha : AEMeasurable a μ)
    (hc : AEMeasurable c μ) :
    ∫⁻ x, (∫⁻ t, a t * c (t - x) ∂μ) ^ 2 ∂μ ≤ (∫⁻ x, c x ∂μ) ^ 2 * ∫⁻ x, a x ^ 2 ∂μ := by
  set C := ∫⁻ x, c x ∂μ
  have hqs : QuasiMeasurePreserving (fun p : G × G ↦ p.2 - p.1) (μ.prod μ) μ :=
    (quasiMeasurePreserving_sub_of_right_invariant μ μ).comp
      measurePreserving_swap.quasiMeasurePreserving
  have hcs : AEMeasurable (fun p : G × G ↦ c (p.2 - p.1)) (μ.prod μ) :=
    hc.comp_quasiMeasurePreserving hqs
  have hpt : ∀ x, (∫⁻ t, a t * c (t - x) ∂μ) ^ 2 ≤ C * ∫⁻ t, c (t - x) * a t ^ 2 ∂μ := by
    intro x
    have hcx : AEMeasurable (fun t ↦ c (t - x)) μ :=
      hc.comp_quasiMeasurePreserving (measurePreserving_sub_right μ x).quasiMeasurePreserving
    have h2 := ENNReal.lintegral_mul_sq_le hcx ha
    rw [lintegral_sub_right_eq_self c x] at h2
    simpa only [mul_comm (a _)] using h2
  have hprod : AEMeasurable (fun p : G × G ↦ c (p.2 - p.1) * a p.2 ^ 2) (μ.prod μ) :=
    hcs.mul ((ha.pow_const 2).comp_snd)
  calc ∫⁻ x, (∫⁻ t, a t * c (t - x) ∂μ) ^ 2 ∂μ
      ≤ ∫⁻ x, C * ∫⁻ t, c (t - x) * a t ^ 2 ∂μ ∂μ := lintegral_mono hpt
    _ = C * ∫⁻ t, ∫⁻ x, c (t - x) * a t ^ 2 ∂μ ∂μ := by
        rw [lintegral_const_mul'' _ hprod.lintegral_prod_right', lintegral_lintegral_swap hprod]
    _ = C * ∫⁻ t, C * a t ^ 2 ∂μ := by
        congr 1
        refine lintegral_congr fun t ↦ ?_
        rw [lintegral_mul_const'' (f := fun x ↦ c (t - x)) _
          (hc.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_left μ t)),
          lintegral_sub_left_eq_self c t]
    _ = C ^ 2 * ∫⁻ x, a x ^ 2 ∂μ := by
        rw [lintegral_const_mul'' _ (ha.pow_const 2)]
        ring

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **The kernel of a kernel operator followed by a convolution is square integrable**: for
`κ ∈ L²(ν ⊗ μ)` and integrable `g`, `(y, η) ↦ ∫ κ(y, ζ) g(ζ - η) dμ(ζ)` is in `L²(ν ⊗ μ)`. -/
theorem memLp_integral_comp_sub {κ : Y × G → F →L[ℂ] F} (hκ : MemLp κ 2 (ν.prod μ))
    {g : G → F →L[ℂ] F} (hg : Integrable g μ) :
    MemLp (fun p : Y × G ↦ ∫ ζ, κ (p.1, ζ) ∘L g (ζ - p.2) ∂μ) 2 (ν.prod μ) := by
  have hqs : QuasiMeasurePreserving (fun p : G × G ↦ p.2 - p.1) (μ.prod μ) μ :=
    (quasiMeasurePreserving_sub_of_right_invariant μ μ).comp
      measurePreserving_swap.quasiMeasurePreserving
  have hH : AEStronglyMeasurable (fun q : (Y × G) × G ↦ κ (q.1.1, q.2) ∘L g (q.2 - q.1.2))
      ((ν.prod μ).prod μ) := by
    have h1 : AEStronglyMeasurable (fun q : (Y × G) × G ↦ κ (q.1.1, q.2)) ((ν.prod μ).prod μ) :=
      hκ.aestronglyMeasurable.comp_quasiMeasurePreserving
        (MeasureTheory.QuasiMeasurePreserving.prodMap quasiMeasurePreserving_fst
          (QuasiMeasurePreserving.id μ))
    have h2 : AEStronglyMeasurable (fun q : (Y × G) × G ↦ g (q.2 - q.1.2)) ((ν.prod μ).prod μ) :=
      hg.aestronglyMeasurable.comp_quasiMeasurePreserving (hqs.comp
        (MeasureTheory.QuasiMeasurePreserving.prodMap quasiMeasurePreserving_snd
          (QuasiMeasurePreserving.id μ)))
    exact (ContinuousLinearMap.compL ℂ F F F).continuous₂.comp_aestronglyMeasurable₂ h1 h2
  refine memLp_two_of_lintegral_enorm_sq_ne_top hH.integral_prod_right' ?_
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top (n := 2) hg.2.ne)
    hκ.lintegral_enorm_sq_lt_top.ne) ?_
  rw [lintegral_prod _ (hH.integral_prod_right'.enorm.pow_const 2),
    lintegral_prod _ (hκ.aestronglyMeasurable.enorm.pow_const 2),
    ← lintegral_const_mul'' _ (hκ.aestronglyMeasurable.enorm.pow_const 2).lintegral_prod_right']
  refine lintegral_mono_ae ?_
  filter_upwards [hκ.aestronglyMeasurable.prodMk_left] with y hy
  refine (lintegral_mono fun η ↦ pow_le_pow_left' ((enorm_integral_le_lintegral_enorm _).trans
    (lintegral_mono fun ζ ↦ ContinuousLinearMap.opENorm_comp_le _ _)) 2).trans ?_
  exact lintegral_lintegral_mul_sub_sq_le hy.enorm hg.aestronglyMeasurable.enorm

variable [CompleteSpace F]

/-- **The kernel of a kernel operator composed with a convolution**: if `T` has the
square-integrable kernel `κ` and `g` is integrable, then `T ∘ (· ⋆ g)` has the kernel
`(y, η) ↦ ∫ κ(y, ζ) g(ζ - η) dμ(ζ)`. -/
theorem ae_eq_integral_comp_sub_apply_of_ae_eq {T : Lp F 2 μ →L[ℂ] Lp F 2 ν}
    {κ : Y × G → F →L[ℂ] F} (hκ : MemLp κ 2 (ν.prod μ))
    (hT : ∀ ψ : Lp F 2 μ, (T ψ : Y → F) =ᵐ[ν] fun y ↦ ∫ ζ, κ (y, ζ) (ψ ζ) ∂μ)
    {g : G → F →L[ℂ] F} (hg : Integrable g μ) (ψ : Lp F 2 μ) :
    ((T ∘L Lp.convolutionL (ContinuousLinearMap.apply ℂ F) g hg) ψ : Y → F) =ᵐ[ν]
      fun y ↦ ∫ η, (∫ ζ, κ (y, ζ) ∘L g (ζ - η) ∂μ) (ψ η) ∂μ := by
  set L : F →L[ℂ] (F →L[ℂ] F) →L[ℂ] F := ContinuousLinearMap.apply ℂ F
  set C := Lp.convolutionL (μ := μ) L g hg
  have hqs : QuasiMeasurePreserving (fun p : G × G ↦ p.2 - p.1) (μ.prod μ) μ :=
    (quasiMeasurePreserving_sub_of_right_invariant μ μ).comp
      measurePreserving_swap.quasiMeasurePreserving
  have hab : ∀ a c : ℝ≥0∞, a * c ≤ a ^ 2 + c ^ 2 := fun a c ↦ by
    rcases le_total a c with h | h
    · exact (mul_le_mul_left h c).trans (by rw [← sq]; exact le_add_self)
    · exact (mul_le_mul_right h a).trans (by rw [← sq]; exact le_self_add)
  have hex := (Lp.memLp ψ).ae_convolutionExistsAt L hg
  have hgm : AEMeasurable (fun t ↦ ‖g t‖ₑ) μ := hg.aestronglyMeasurable.enorm
  filter_upwards [hT (C ψ), hκ.ae_memLp_two_slice] with y hy hy₂
  set k : G → ℝ≥0∞ := fun ζ ↦ ‖κ (y, ζ)‖ₑ with hk
  set Kc : G → ℝ≥0∞ := fun η ↦ ∫⁻ ζ, k ζ * ‖g (ζ - η)‖ₑ ∂μ with hKc
  have hkm : AEMeasurable k μ := hy₂.aestronglyMeasurable.enorm
  have hKcm : AEMeasurable Kc μ :=
    (hkm.comp_snd.mul (hgm.comp_quasiMeasurePreserving hqs)
      ).lintegral_prod_right'
  have hKc2 : ∫⁻ η, Kc η ^ 2 ∂μ ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top (n := 2) hg.2.ne)
      hy₂.lintegral_enorm_sq_lt_top.ne) (lintegral_lintegral_mul_sub_sq_le hkm hgm)
  have hcomp : ∀ᵐ η ∂μ, Integrable (fun ζ ↦ κ (y, ζ) ∘L g (ζ - η)) μ := by
    filter_upwards [ae_lt_top' (hKcm.pow_const 2) hKc2] with η hη
    refine ⟨(ContinuousLinearMap.compL ℂ F F F).continuous₂.comp_aestronglyMeasurable₂
      hy₂.aestronglyMeasurable (hg.aestronglyMeasurable.comp_quasiMeasurePreserving
        (measurePreserving_sub_right μ η).quasiMeasurePreserving), ?_⟩
    exact (lintegral_mono fun ζ ↦ ContinuousLinearMap.opENorm_comp_le _ _).trans_lt
      ((ENNReal.pow_lt_top_iff.1 hη).resolve_right two_ne_zero)
  have hint : Integrable (fun q : G × G ↦ κ (y, q.1) (g (q.1 - q.2) ((ψ : G → F) q.2)))
      (μ.prod μ) := by
    have h1 : AEStronglyMeasurable (fun q : G × G ↦ κ (y, q.1)) (μ.prod μ) :=
      hy₂.aestronglyMeasurable.comp_fst
    have h2 : AEStronglyMeasurable (fun q : G × G ↦ g (q.1 - q.2)) (μ.prod μ) :=
      hg.aestronglyMeasurable.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_sub_of_right_invariant μ μ)
    have h3 : AEStronglyMeasurable (fun q : G × G ↦ (ψ : G → F) q.2) (μ.prod μ) :=
      (Lp.aestronglyMeasurable ψ).comp_snd
    have happ := (isBoundedBilinearMap_apply (𝕜 := ℂ) (E := F) (F := F)).continuous
    refine ⟨happ.comp_aestronglyMeasurable₂ h1 (happ.comp_aestronglyMeasurable₂ h2 h3), ?_⟩
    have hpt : ∀ q : G × G, ‖κ (y, q.1) (g (q.1 - q.2) ((ψ : G → F) q.2))‖ₑ ≤
        k q.1 * ‖g (q.1 - q.2)‖ₑ * ‖(ψ : G → F) q.2‖ₑ := fun q ↦
      ((κ (y, q.1)).le_opENorm _).trans (by
        rw [mul_assoc]
        gcongr
        exact (g _).le_opENorm _)
    have hm : AEMeasurable (fun q : G × G ↦ k q.1 * ‖g (q.1 - q.2)‖ₑ * ‖(ψ : G → F) q.2‖ₑ)
        (μ.prod μ) :=
      (hkm.comp_fst.mul (hgm.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_sub_of_right_invariant μ μ))).mul
          (Lp.aestronglyMeasurable ψ).enorm.comp_snd
    refine (lintegral_mono hpt).trans_lt ?_
    calc ∫⁻ q, k q.1 * ‖g (q.1 - q.2)‖ₑ * ‖(ψ : G → F) q.2‖ₑ ∂(μ.prod μ)
        = ∫⁻ η, Kc η * ‖(ψ : G → F) η‖ₑ ∂μ := by
          rw [lintegral_prod_symm _ hm]
          exact lintegral_congr fun η ↦ lintegral_mul_const'' ‖(ψ : G → F) η‖ₑ
            (f := fun ζ ↦ k ζ * ‖g (ζ - η)‖ₑ) (hkm.mul
            (hgm.comp_quasiMeasurePreserving
              (measurePreserving_sub_right μ η).quasiMeasurePreserving))
      _ ≤ ∫⁻ η, (Kc η ^ 2 + ‖(ψ : G → F) η‖ₑ ^ 2) ∂μ := lintegral_mono fun η ↦ hab _ _
      _ = (∫⁻ η, Kc η ^ 2 ∂μ) + ∫⁻ η, ‖(ψ : G → F) η‖ₑ ^ 2 ∂μ :=
          lintegral_add_left' (hKcm.pow_const 2) _
      _ < ∞ := ENNReal.add_lt_top.2 ⟨hKc2.lt_top, (Lp.memLp ψ).lintegral_enorm_sq_lt_top⟩
  rw [ContinuousLinearMap.comp_apply, hy]
  calc ∫ ζ, κ (y, ζ) ((C ψ : G → F) ζ) ∂μ
      = ∫ ζ, ∫ η, κ (y, ζ) (g (ζ - η) ((ψ : G → F) η)) ∂μ ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_convolutionL L g hg ψ, hex] with ζ hζ hζe
        rw [hζ, convolution_def, ← (κ (y, ζ)).integral_comp_comm hζe]
        rfl
    _ = ∫ η, ∫ ζ, κ (y, ζ) (g (ζ - η) ((ψ : G → F) η)) ∂μ ∂μ := integral_integral_swap hint
    _ = ∫ η, (∫ ζ, κ (y, ζ) ∘L g (ζ - η) ∂μ) ((ψ : G → F) η) ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [hcomp] with η hη
        rw [ContinuousLinearMap.integral_apply hη]
        rfl


end Convolution

end MeasureTheory
