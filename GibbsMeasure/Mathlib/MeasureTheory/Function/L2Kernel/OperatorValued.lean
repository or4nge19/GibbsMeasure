/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.SchattenClass
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Operator-valued square-integrable kernels

For `L²` functions with values in a normed group, `‖f‖² = ∫ ‖f‖²` in `ℝ≥0∞`
(`MeasureTheory.Lp.enorm_sq_eq_lintegral_two`), a function with `∫ ‖f‖² < ∞` is in `L²`
(`MeasureTheory.memLp_two_of_lintegral_enorm_sq_ne_top`), and almost every slice of an `L²`
function on a product is in `L²` (`MeasureTheory.MemLp.ae_memLp_two_slice`).

Let `F` be a complex inner product space and `κ : Y × X → (F →L[ℂ] F)` square integrable for
`ν ⊗ μ`. Then:

* **Cauchy–Schwarz**: `∫ ‖∫ κ(y, x) f(x) dμ(x)‖² dν(y) ≤ ∫ ‖κ‖² ∫ ‖f‖²`
  (`MeasureTheory.lintegral_enorm_integral_apply_sq_le`), so `y ↦ ∫ κ(y, x) f(x) dμ(x)` is in
  `L²(ν; F)` for `f ∈ L²(μ; F)` (`MeasureTheory.memLp_integral_apply`);
* **an operator whose matrix elements are given by `κ` is Hilbert–Schmidt**: if
  `⟪φ, T ψ⟫ = ∫ ⟪φ(y), ∫ κ(y, x) ψ(x) dμ(x)⟫ dν(y)` for all `φ, ψ`, and `F` is
  finite-dimensional, equivalently if `(T ψ)(y) = ∫ κ(y, x) ψ(x) dμ(x)` almost everywhere
  (`MeasureTheory.ae_eq_integral_apply_of_inner_eq`), then `∑ᵢ ‖T eᵢ‖² ≤ dim F ∫ ‖κ‖²` in every
  Hilbert basis (`MeasureTheory.tsum_enorm_apply_sq_le_of_ae_eq`), so `‖T‖₂² ≤ dim F ∫ ‖κ‖²`
  (`MeasureTheory.eSchattenNorm_two_sq_le_of_ae_eq`, `MeasureTheory.isSchatten_two_of_ae_eq`,
  `MeasureTheory.eSchattenNorm_two_sq_le_of_inner_eq`).
  At almost every `y`, `⟪f_α, (T eᵢ)(y)⟫ = ⟪κ(y, ·)† f_α, eᵢ⟫` for an orthonormal basis `f_α` of
  `F`, and Bessel's inequality bounds the sum over `i` by `∫ ‖κ(y, ·)‖²`.

## Searches

The carrier's `Mathlib/MeasureTheory/Function/L2Kernel.lean` treats scalar kernels
(`MeasureTheory.HasL2Kernel`, `tsum_enorm_apply_sq_le_of_hasL2Kernel`) on `Lp ℂ 2`; its slice and
Cauchy–Schwarz lemmas there are stated for `ℂ`-valued functions. Mathlib `d13f23b7` has no
Hilbert–Schmidt operators. The Hilbert–Schmidt sum is identified with `‖T‖₂²` by
`ContinuousLinearMap.tsum_enorm_apply_sq_eq_eSchattenNorm_two_sq`.
-/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal InnerProductSpace

namespace MeasureTheory

variable {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
  [NormedAddCommGroup E]

/-- `‖f‖² = ∫ ‖f‖²` in `L²`, in `ℝ≥0∞`. -/
theorem Lp.enorm_sq_eq_lintegral_two (f : Lp E 2 μ) : ‖f‖ₑ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  rw [Lp.enorm_def]
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (μ := μ) two_ne_zero
    (Lp.aestronglyMeasurable f)
  simp only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_two] at h
  exact h

/-- A function with `∫ ‖f‖² < ∞` is in `L²`. -/
theorem memLp_two_of_lintegral_enorm_sq_ne_top {f : X → E} (hf : AEStronglyMeasurable f μ)
    (h : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ ≠ ∞) : MemLp f 2 μ := by
  have h2 := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (μ := μ) two_ne_zero hf
  simp only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_two] at h2
  have h3 : eLpNorm f 2 μ ^ 2 < ∞ := by
    rw [h2]
    exact h.lt_top
  exact (ENNReal.pow_lt_top_iff.1 h3).resolve_right two_ne_zero

theorem MemLp.lintegral_enorm_sq_lt_top {f : X → E} (hf : MemLp f 2 μ) :
    ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ < ∞ := by
  have h2 := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (μ := μ) two_ne_zero hf.aestronglyMeasurable
  simp only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_two] at h2
  rw [← h2]
  exact ENNReal.pow_lt_top hf

/-- For `ν`-almost every `y`, the slice `x ↦ κ(y, x)` of an `L²` function on `ν ⊗ μ` is in
`L²(μ)`. -/
theorem MemLp.ae_memLp_two_slice [SFinite μ] [SFinite ν] {κ : Y × X → E}
    (hκ : MemLp κ 2 (ν.prod μ)) : ∀ᵐ y ∂ν, MemLp (fun x ↦ κ (y, x)) 2 μ := by
  have hlt := hκ.lintegral_enorm_sq_lt_top
  rw [lintegral_prod _ (hκ.aestronglyMeasurable.enorm.pow_const 2)] at hlt
  filter_upwards [ae_lt_top' (hκ.aestronglyMeasurable.enorm.pow_const 2).lintegral_prod_right'
    hlt.ne, hκ.aestronglyMeasurable.prodMk_left] with y hy hmeas
  exact memLp_two_of_lintegral_enorm_sq_ne_top hmeas hy.ne


section Operator

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- **Cauchy–Schwarz on a slice**: `‖∫ κ(x) f(x)‖² ≤ ∫ ‖κ‖² ∫ ‖f‖²`, in `ℝ≥0∞`. -/
theorem enorm_integral_apply_sq_le {κ : X → F →L[ℂ] F} {f : X → F}
    (hκ : AEStronglyMeasurable κ μ) (hf : AEStronglyMeasurable f μ) :
    ‖∫ x, κ x (f x) ∂μ‖ₑ ^ 2 ≤ (∫⁻ x, ‖κ x‖ₑ ^ 2 ∂μ) * ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  have h1 : ‖∫ x, κ x (f x) ∂μ‖ₑ ≤ ∫⁻ x, ‖κ x‖ₑ * ‖f x‖ₑ ∂μ :=
    (enorm_integral_le_lintegral_enorm _).trans
      (lintegral_mono fun x ↦ (κ x).le_opENorm (f x))
  have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (f := fun x ↦ ‖κ x‖ₑ) (g := fun x ↦ ‖f x‖ₑ) hκ.enorm hf.enorm
  simp only [Pi.mul_apply, ENNReal.rpow_two] at h2
  calc ‖∫ x, κ x (f x) ∂μ‖ₑ ^ 2
      ≤ ((∫⁻ x, ‖κ x‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ)) ^ 2 :=
        pow_le_pow_left' (h1.trans h2) 2
    _ = (∫⁻ x, ‖κ x‖ₑ ^ 2 ∂μ) * ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
        rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_natCast
          ((∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ) ^ _), ← ENNReal.rpow_mul]
        norm_num

theorem aestronglyMeasurable_apply_snd [SFinite μ] {κ : Y × X → F →L[ℂ] F}
    (hκ : AEStronglyMeasurable κ (ν.prod μ)) {f : X → F} (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun p : Y × X ↦ κ p (f p.2)) (ν.prod μ) :=
  (isBoundedBilinearMap_apply (𝕜 := ℂ) (E := F) (F := F)).continuous.comp_aestronglyMeasurable₂
    hκ hf.comp_snd

variable [SFinite μ]

/-- **The image of an `L²` function under an operator-valued `L²` kernel is in `L²`**, with
`∫ ‖∫ κ(y, x) f(x)‖² ≤ ‖κ‖² ‖f‖²`. -/
theorem lintegral_enorm_integral_apply_sq_le {κ : Y × X → F →L[ℂ] F} (hκ : MemLp κ 2 (ν.prod μ))
    (f : Lp F 2 μ) :
    ∫⁻ y, ‖∫ x, κ (y, x) (f x) ∂μ‖ₑ ^ 2 ∂ν ≤
      (∫⁻ p, ‖κ p‖ₑ ^ 2 ∂(ν.prod μ)) * ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  rw [lintegral_prod _ (hκ.aestronglyMeasurable.enorm.pow_const 2), ← lintegral_mul_const' _ _
    (Lp.memLp f).lintegral_enorm_sq_lt_top.ne]
  refine lintegral_mono_ae ?_
  filter_upwards [hκ.aestronglyMeasurable.prodMk_left] with y hy
  exact enorm_integral_apply_sq_le hy (Lp.aestronglyMeasurable f)

theorem memLp_integral_apply {κ : Y × X → F →L[ℂ] F} (hκ : MemLp κ 2 (ν.prod μ))
    (f : Lp F 2 μ) : MemLp (fun y ↦ ∫ x, κ (y, x) (f x) ∂μ) 2 ν := by
  refine memLp_two_of_lintegral_enorm_sq_ne_top
    (aestronglyMeasurable_apply_snd hκ.aestronglyMeasurable
      (Lp.aestronglyMeasurable f)).integral_prod_right' ?_
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hκ.lintegral_enorm_sq_lt_top.ne
    (Lp.memLp f).lintegral_enorm_sq_lt_top.ne) (lintegral_enorm_integral_apply_sq_le hκ f)

/-- For `ν`-almost every `y`, `x ↦ κ(y, x) f(x)` is integrable. -/
theorem ae_integrable_apply [SFinite ν] {κ : Y × X → F →L[ℂ] F} (hκ : MemLp κ 2 (ν.prod μ))
    (f : Lp F 2 μ) : ∀ᵐ y ∂ν, Integrable (fun x ↦ κ (y, x) (f x)) μ := by
  filter_upwards [hκ.ae_memLp_two_slice] with y hy
  have h := (hy.norm.integrable_mul (p := 2) (q := 2) (Lp.memLp f).norm)
  refine Integrable.mono' h ?_ (ae_of_all _ fun x ↦ ?_)
  · exact (isBoundedBilinearMap_apply (𝕜 := ℂ) (E := F) (F := F)).continuous
      |>.comp_aestronglyMeasurable₂ hy.aestronglyMeasurable (Lp.aestronglyMeasurable f)
  · simp only [Pi.mul_apply]
    exact (κ (y, x)).le_opNorm (f x)

end Operator

section HilbertSchmidt

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [CompleteSpace F] [SFinite μ] [SFinite ν]

omit [FiniteDimensional ℂ F] [CompleteSpace F] [SFinite ν] in
/-- An operator whose matrix elements are given by an `L²` kernel maps `ψ` to the function
`y ↦ ∫ κ(y, x) ψ(x)`. -/
theorem eq_toLp_integral_apply_of_inner_eq {T : Lp F 2 μ →L[ℂ] Lp F 2 ν}
    {κ : Y × X → F →L[ℂ] F} (hκ : MemLp κ 2 (ν.prod μ))
    (hT : ∀ φ ψ, ⟪φ, T ψ⟫_ℂ = ∫ y, ⟪φ y, ∫ x, κ (y, x) (ψ x) ∂μ⟫_ℂ ∂ν) (ψ : Lp F 2 μ) :
    T ψ = (memLp_integral_apply hκ ψ).toLp _ := by
  refine ext_inner_left ℂ fun φ ↦ ?_
  rw [hT, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_integral_apply hκ ψ).coeFn_toLp] with y hy
  rw [hy]

/-- **An operator-valued `L²` kernel defines a Hilbert–Schmidt operator**: if
`(T ψ)(y) = ∫ κ(y, x) ψ(x) dμ(x)` for `ν`-almost every `y`, for every `ψ`, then
`∑ᵢ ‖T eᵢ‖² ≤ dim F ∫ ‖κ‖²` in every Hilbert basis. -/
theorem tsum_enorm_apply_sq_le_of_ae_eq {T : Lp F 2 μ →L[ℂ] Lp F 2 ν}
    {κ : Y × X → F →L[ℂ] F} (hκ : MemLp κ 2 (ν.prod μ))
    (hT : ∀ ψ : Lp F 2 μ, (T ψ : Y → F) =ᵐ[ν] fun y ↦ ∫ x, κ (y, x) (ψ x) ∂μ) {ι : Type*}
    (b : HilbertBasis ι ℂ (Lp F 2 μ)) :
    ∑' i, ‖T (b i)‖ₑ ^ 2 ≤ Module.finrank ℂ F * ∫⁻ p, ‖κ p‖ₑ ^ 2 ∂(ν.prod μ) := by
  set d := Module.finrank ℂ F
  set f := stdOrthonormalBasis ℂ F
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun S ↦ ?_
  have hS : ∀ᵐ y ∂ν, ∀ i ∈ S, (T (b i) : Y → F) y = ∫ x, κ (y, x) (b i x) ∂μ :=
    (eventually_all_finset S).2 fun i _ ↦ hT (b i)
  have hI : ∀ᵐ y ∂ν, ∀ i ∈ S, Integrable (fun x ↦ κ (y, x) (b i x)) μ :=
    (eventually_all_finset S).2 fun i _ ↦ ae_integrable_apply hκ (b i)
  have hadj : Continuous fun A : F →L[ℂ] F ↦ ContinuousLinearMap.adjoint A :=
    (ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := F) (F := F)).continuous
  calc ∑ i ∈ S, ‖T (b i)‖ₑ ^ 2 = ∑ i ∈ S, ∫⁻ y, ‖(T (b i) : Y → F) y‖ₑ ^ 2 ∂ν := by
        simp only [Lp.enorm_sq_eq_lintegral_two]
    _ = ∫⁻ y, ∑ i ∈ S, ‖(T (b i) : Y → F) y‖ₑ ^ 2 ∂ν :=
        (lintegral_finsetSum' S fun i _ ↦
          (Lp.aestronglyMeasurable (T (b i))).enorm.pow_const 2).symm
    _ ≤ ∫⁻ y, d * ∫⁻ x, ‖κ (y, x)‖ₑ ^ 2 ∂μ ∂ν := by
        refine lintegral_mono_ae ?_
        filter_upwards [hS, hI, hκ.ae_memLp_two_slice] with y hy hiy hmy
        have hGm : ∀ α, MemLp (fun x ↦ ContinuousLinearMap.adjoint (κ (y, x)) (f α)) 2 μ :=
          fun α ↦ hmy.of_le ((hadj.clm_apply continuous_const).comp_aestronglyMeasurable
            hmy.aestronglyMeasurable) (ae_of_all _ fun x ↦ by
              refine ((ContinuousLinearMap.adjoint (κ (y, x))).le_opNorm (f α)).trans ?_
              rw [LinearIsometryEquiv.norm_map, f.orthonormal.1 α, mul_one])
        set G : Fin d → Lp F 2 μ := fun α ↦ (hGm α).toLp _
        have hGi : ∀ α, ∀ i ∈ S, ⟪G α, b i⟫_ℂ = ⟪f α, (T (b i) : Y → F) y⟫_ℂ := by
          intro α i hi
          rw [hy i hi, ← integral_inner (hiy i hi), L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [(hGm α).coeFn_toLp] with x hx
          rw [hx, ContinuousLinearMap.adjoint_inner_left]
        have hGn : ∀ α, ‖G α‖ₑ ^ 2 ≤ ∫⁻ x, ‖κ (y, x)‖ₑ ^ 2 ∂μ := by
          intro α
          rw [Lp.enorm_sq_eq_lintegral_two]
          refine lintegral_mono_ae ?_
          filter_upwards [(hGm α).coeFn_toLp] with x hx
          rw [hx]
          gcongr
          refine ((ContinuousLinearMap.adjoint (κ (y, x))).le_opENorm (f α)).trans ?_
          rw [← ofReal_norm, ← ofReal_norm (κ (y, x)), LinearIsometryEquiv.norm_map,
            ← ofReal_norm (f α), f.orthonormal.1 α, ENNReal.ofReal_one, mul_one]
        have hreal : ∑ i ∈ S, ‖(T (b i) : Y → F) y‖ ^ 2 ≤ ∑ α, ‖G α‖ ^ 2 := by
          calc ∑ i ∈ S, ‖(T (b i) : Y → F) y‖ ^ 2
              = ∑ i ∈ S, ∑ α, ‖⟪G α, b i⟫_ℂ‖ ^ 2 := by
                refine Finset.sum_congr rfl fun i hi ↦ ?_
                rw [← f.sum_sq_norm_inner_right]
                exact Finset.sum_congr rfl fun α _ ↦ by rw [hGi α i hi]
            _ = ∑ α, ∑ i ∈ S, ‖⟪b i, G α⟫_ℂ‖ ^ 2 := by
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun i _ ↦ by
                  rw [norm_inner_symm]
            _ ≤ ∑ α, ‖G α‖ ^ 2 := Finset.sum_le_sum fun α _ ↦
                b.orthonormal.sum_inner_products_le (G α)
        calc ∑ i ∈ S, ‖(T (b i) : Y → F) y‖ₑ ^ 2
            = ENNReal.ofReal (∑ i ∈ S, ‖(T (b i) : Y → F) y‖ ^ 2) := by
              rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
              simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
          _ ≤ ENNReal.ofReal (∑ α, ‖G α‖ ^ 2) := ENNReal.ofReal_le_ofReal hreal
          _ = ∑ α, ‖G α‖ₑ ^ 2 := by
              rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
              simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
          _ ≤ ∑ _α : Fin d, ∫⁻ x, ‖κ (y, x)‖ₑ ^ 2 ∂μ := Finset.sum_le_sum fun α _ ↦ hGn α
          _ = d * ∫⁻ x, ‖κ (y, x)‖ₑ ^ 2 ∂μ := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = d * ∫⁻ p, ‖κ p‖ₑ ^ 2 ∂(ν.prod μ) := by
        rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top d),
          lintegral_prod _ (hκ.aestronglyMeasurable.enorm.pow_const 2)]

omit [FiniteDimensional ℂ F] [CompleteSpace F] [SFinite ν] in
/-- `T ψ = ∫ κ(·, x) ψ(x)` almost everywhere, from the matrix elements. -/
theorem ae_eq_integral_apply_of_inner_eq {T : Lp F 2 μ →L[ℂ] Lp F 2 ν}
    {κ : Y × X → F →L[ℂ] F} (hκ : MemLp κ 2 (ν.prod μ))
    (hT : ∀ φ ψ, ⟪φ, T ψ⟫_ℂ = ∫ y, ⟪φ y, ∫ x, κ (y, x) (ψ x) ∂μ⟫_ℂ ∂ν) (ψ : Lp F 2 μ) :
    (T ψ : Y → F) =ᵐ[ν] fun y ↦ ∫ x, κ (y, x) (ψ x) ∂μ := by
  rw [eq_toLp_integral_apply_of_inner_eq hκ hT]
  exact (memLp_integral_apply hκ ψ).coeFn_toLp

/-- **An operator-valued `L²` kernel defines a Hilbert–Schmidt operator**:
`‖T‖₂² ≤ dim F ∫ ‖κ‖²`. -/
theorem eSchattenNorm_two_sq_le_of_ae_eq {T : Lp F 2 μ →L[ℂ] Lp F 2 ν}
    {κ : Y × X → F →L[ℂ] F} (hκ : MemLp κ 2 (ν.prod μ))
    (hT : ∀ ψ : Lp F 2 μ, (T ψ : Y → F) =ᵐ[ν] fun y ↦ ∫ x, κ (y, x) (ψ x) ∂μ) :
    T.eSchattenNorm 2 ^ (2 : ℝ) ≤ Module.finrank ℂ F * ∫⁻ p, ‖κ p‖ₑ ^ 2 ∂(ν.prod μ) := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ (Lp F 2 μ)
  rw [← ContinuousLinearMap.tsum_enorm_apply_sq_eq_eSchattenNorm_two_sq b]
  exact tsum_enorm_apply_sq_le_of_ae_eq hκ hT b

theorem isSchatten_two_of_ae_eq {T : Lp F 2 μ →L[ℂ] Lp F 2 ν}
    {κ : Y × X → F →L[ℂ] F} (hκ : MemLp κ 2 (ν.prod μ))
    (hT : ∀ ψ : Lp F 2 μ, (T ψ : Y → F) =ᵐ[ν] fun y ↦ ∫ x, κ (y, x) (ψ x) ∂μ) :
    T.IsSchatten 2 := by
  have h := eSchattenNorm_two_sq_le_of_ae_eq hκ hT
  have hfin : T.eSchattenNorm 2 ^ (2 : ℝ) ≠ ∞ := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hκ.lintegral_enorm_sq_lt_top.ne) h
  exact fun h ↦ hfin ((ENNReal.rpow_eq_top_iff_of_pos two_pos).2 h)

/-- The matrix-element form of `eSchattenNorm_two_sq_le_of_ae_eq`. -/
theorem eSchattenNorm_two_sq_le_of_inner_eq {T : Lp F 2 μ →L[ℂ] Lp F 2 ν}
    {κ : Y × X → F →L[ℂ] F} (hκ : MemLp κ 2 (ν.prod μ))
    (hT : ∀ φ ψ, ⟪φ, T ψ⟫_ℂ = ∫ y, ⟪φ y, ∫ x, κ (y, x) (ψ x) ∂μ⟫_ℂ ∂ν) :
    T.eSchattenNorm 2 ^ (2 : ℝ) ≤ Module.finrank ℂ F * ∫⁻ p, ‖κ p‖ₑ ^ 2 ∂(ν.prod μ) :=
  eSchattenNorm_two_sq_le_of_ae_eq hκ (ae_eq_integral_apply_of_inner_eq hκ hT)

end HilbertSchmidt

end MeasureTheory
