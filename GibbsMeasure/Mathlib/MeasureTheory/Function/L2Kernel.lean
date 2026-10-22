/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.TraceClass.HilbertSchmidt

/-!
# Integral operators with square-integrable kernels

An operator `T : L²(μ) → L²(ν)` **has the kernel** `k : Y × X → ℂ` (`MeasureTheory.HasL2Kernel`)
when `(T f)(y) = ∫ k(y, x) f(x) dμ(x)` for `ν`-almost every `y`, for every `f ∈ L²(μ)`. For a
square-integrable kernel this is the transfer-operator calculus of a transfer-matrix construction:

* `tsum_enorm_apply_sq_le_of_hasL2Kernel`: **the operator is Hilbert–Schmidt**, with
  `∑ᵢ ‖T eᵢ‖² ≤ ‖k‖²_{L²(ν ⊗ μ)}` in every Hilbert basis of `L²(μ)`. At almost every `y` the values
  `(T eᵢ)(y) = ⟪k̄(y, ·), eᵢ⟫` are the Fourier coefficients of one slice of the kernel, and Bessel's
  inequality bounds their squares by the slice norm.
* `tsum_inner_comp_apply_eq_integral_of_hasL2Kernel`: **the trace of a product of two such
  operators is the integral of the cyclic product of their kernels**,
  `tr (T₂ T₁) = ∫∫ k₁(y, x) k₂(x, y)`, in every countable Hilbert basis.
* `HasL2Kernel.comp`, `memLp_integral_mul_kernel`: **products of such operators are such
  operators**, with the kernel `∫ k₂(z, y) k₁(y, x) dν(y)` of norm at most `‖k₂‖ ‖k₁‖`.

Together these are the word formula of a transfer-operator chain: the trace of a product of
`r ≥ 2` operators with square-integrable kernels is the integral of the cyclic product of the
kernels over the `r` intermediate variables, obtained by composing all but the last kernel and
pairing with the last one; and every factor is Hilbert–Schmidt
(`tsum_enorm_apply_sq_ne_top_of_hasL2Kernel`), as the trace Hölder inequalities require.

The kernel is a function on the product; it is not required to be measurable for the definition,
and the statements carry exactly the integrability they use.

## Searches

Mathlib `d13f23b7` has no integral operators on `L²` and no Hilbert–Schmidt operators. The quarry
`mrdouglasny/pphi2` (`Pphi2/GeneralResults/HilbertSchmidt.lean`, `hs_basis_norm_summable`) proves
the summability of the Hilbert–Schmidt sum for real scalars by the same slice-and-Bessel argument
(Reed–Simon I, Theorem VI.22); the statements here are complex, in `ℝ≥0∞`, between different
spaces, and add the trace and composition formulas.

## References

* [M] the lattice field-strength Osterwalder–Schrader manuscript of the paper host: Lemma 7.11
  (an `L²` kernel defines a Hilbert–Schmidt operator), Theorem 7.17, Lemma 7.24 (e), Lemma 7.26.
* M. Reed, B. Simon, *Methods of Modern Mathematical Physics I*, Theorem VI.22.
-/

@[expose] public section

open Filter
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace MeasureTheory

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}

/-- `T : L²(μ) → L²(ν)` **has the kernel `k`**: `(T f)(y) = ∫ k(y, x) f(x) dμ(x)` for `ν`-almost
every `y`, for every `f ∈ L²(μ)`. -/
def HasL2Kernel (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν) (k : Y × X → ℂ) : Prop :=
  ∀ f : Lp ℂ 2 μ, (T f : Y → ℂ) =ᵐ[ν] fun y ↦ ∫ x, k (y, x) * f x ∂μ

namespace L2Kernel

/-- `‖f‖² = ∫ ‖f‖²` in `L²`, in `ℝ≥0∞`. -/
theorem enorm_sq_eq_lintegral (f : Lp ℂ 2 μ) : ‖f‖ₑ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  rw [Lp.enorm_def]
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (μ := μ) two_ne_zero
    (Lp.aestronglyMeasurable f)
  simp only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_two] at h
  exact h

/-- A function with `∫ ‖f‖² < ∞` is in `L²`. -/
theorem memLp_two_of_lintegral_ne_top {f : X → ℂ} (hf : AEStronglyMeasurable f μ)
    (h : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ ≠ ∞) : MemLp f 2 μ := by
  have h2 := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (μ := μ) two_ne_zero hf
  simp only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_two] at h2
  have h3 : eLpNorm f 2 μ ^ 2 < ∞ := by
    rw [h2]
    exact h.lt_top
  exact (ENNReal.pow_lt_top_iff.1 h3).resolve_right two_ne_zero

/-- For `ν`-almost every `y`, the slice `x ↦ k(y, x)` of an `L²` kernel is in `L²(μ)`. -/
theorem ae_memLp_slice [SFinite μ] [SFinite ν] {k : Y × X → ℂ} (hk : MemLp k 2 (ν.prod μ)) :
    ∀ᵐ y ∂ν, MemLp (fun x ↦ k (y, x)) 2 μ := by
  have hlt : ∫⁻ p, ‖k p‖ₑ ^ 2 ∂(ν.prod μ) < ∞ := by
    have h2 := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (μ := ν.prod μ) two_ne_zero
      hk.aestronglyMeasurable
    simp only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_two] at h2
    rw [← h2]
    exact ENNReal.pow_lt_top hk
  rw [lintegral_prod _ (hk.aestronglyMeasurable.enorm.pow_const 2)] at hlt
  filter_upwards [ae_lt_top' (hk.aestronglyMeasurable.enorm.pow_const 2).lintegral_prod_right'
    hlt.ne, hk.aestronglyMeasurable.prodMk_left] with y hy hmeas
  exact memLp_two_of_lintegral_ne_top hmeas hy.ne

/-- The `L²` pairing with a conjugated function: `⟪ḡ, f⟫ = ∫ g f`. -/
theorem inner_toLp_star_eq_integral {g : X → ℂ} (hg : MemLp g 2 μ) (f : Lp ℂ 2 μ) :
    ⟪hg.star.toLp (star g), f⟫_ℂ = ∫ x, g x * f x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hg.star.coeFn_toLp] with x hx
  rw [hx]
  simp [RCLike.inner_apply, mul_comm]

/-- `∫ ‖f‖² < ∞` for `f ∈ L²`. -/
theorem lintegral_enorm_sq_lt_top {f : X → ℂ} (hf : MemLp f 2 μ) :
    ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ < ∞ := by
  have h2 := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (μ := μ) two_ne_zero hf.aestronglyMeasurable
  simp only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_two] at h2
  rw [← h2]
  exact ENNReal.pow_lt_top hf

/-- The tensor product of two `L²` functions is in `L²` of the product measure. -/
theorem memLp_mul_prod [SFinite ν] {f : X → ℂ} {g : Y → ℂ} (hf : MemLp f 2 μ)
    (hg : MemLp g 2 ν) : MemLp (fun p : X × Y ↦ f p.1 * g p.2) 2 (μ.prod ν) := by
  refine memLp_two_of_lintegral_ne_top
    ((hf.aestronglyMeasurable.comp_fst).mul hg.aestronglyMeasurable.comp_snd) ?_
  simp only [enorm_mul, mul_pow]
  rw [lintegral_prod_mul (hf.aestronglyMeasurable.enorm.pow_const 2)
    (hg.aestronglyMeasurable.enorm.pow_const 2)]
  exact ENNReal.mul_ne_top (lintegral_enorm_sq_lt_top hf).ne (lintegral_enorm_sq_lt_top hg).ne

/-- **The sandwich `f(x) K(x, y) g(y)` of an `L²` kernel is integrable** (Cauchy–Schwarz on the
product). -/
theorem integrable_mul_mul_prod [SFinite ν] {f : X → ℂ} {g : Y → ℂ} {K : X × Y → ℂ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 ν) (hK : MemLp K 2 (μ.prod ν)) :
    Integrable (fun p : X × Y ↦ f p.1 * K p * g p.2) (μ.prod ν) := by
  have h := (memLp_mul_prod hf hg).integrable_mul (p := 2) (q := 2) hK
  refine h.congr (ae_of_all _ fun p ↦ ?_)
  simp only [Pi.mul_apply]
  ring

/-- **Square integrability slice by slice**: if `∫ ‖K(y, x)‖² dν(y) ≤ f(x)` for every `x`, then
`∫ ‖K‖² ≤ ∫ f` on `ν ⊗ μ`. -/
theorem lintegral_enorm_sq_prod_le [SFinite μ] [SFinite ν] {K : Y × X → ℂ}
    (hK : AEStronglyMeasurable K (ν.prod μ)) {f : X → ℝ≥0∞}
    (h : ∀ x, ∫⁻ y, ‖K (y, x)‖ₑ ^ 2 ∂ν ≤ f x) :
    ∫⁻ p, ‖K p‖ₑ ^ 2 ∂(ν.prod μ) ≤ ∫⁻ x, f x ∂μ := by
  rw [lintegral_prod_symm _ (hK.enorm.pow_const 2)]
  exact lintegral_mono h

/-- **A kernel with square-integrable slices of integrable norms is an `L²` kernel**: if
`∫ ‖K(y, x)‖² dν(y) ≤ f(x)` with `∫ f dμ < ∞`, then `K ∈ L²(ν ⊗ μ)`. -/
theorem memLp_two_prod_of_lintegral_le [SFinite μ] [SFinite ν] {K : Y × X → ℂ}
    (hK : AEStronglyMeasurable K (ν.prod μ)) {f : X → ℝ≥0∞}
    (h : ∀ x, ∫⁻ y, ‖K (y, x)‖ₑ ^ 2 ∂ν ≤ f x) (hf : ∫⁻ x, f x ∂μ ≠ ∞) :
    MemLp K 2 (ν.prod μ) :=
  memLp_two_of_lintegral_ne_top hK (ne_top_of_le_ne_top hf (lintegral_enorm_sq_prod_le hK h))

/-- For `ν`-almost every `y`, the slice `x ↦ K(x, y)` of an `L²` kernel is in `L²(μ)`. -/
theorem ae_memLp_slice_swap [SFinite μ] [SFinite ν] {K : X × Y → ℂ} (hK : MemLp K 2 (μ.prod ν)) :
    ∀ᵐ y ∂ν, MemLp (fun x ↦ K (x, y)) 2 μ :=
  ae_memLp_slice (hK.comp_measurePreserving Measure.measurePreserving_swap)

end L2Kernel

open L2Kernel

/-- **An `L²` kernel defines a Hilbert–Schmidt operator** ([M] Lemma 7.11): if `T` has the kernel
`k`, then `∑ᵢ ‖T eᵢ‖² ≤ ∫ ‖k‖²` in every Hilbert basis `(eᵢ)` of `L²(μ)`. -/
theorem tsum_enorm_apply_sq_le_of_hasL2Kernel [SFinite μ] [SFinite ν]
    {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν} {k : Y × X → ℂ} (hT : HasL2Kernel T k)
    (hk : AEStronglyMeasurable k (ν.prod μ)) {ι : Type*} (b : HilbertBasis ι ℂ (Lp ℂ 2 μ)) :
    ∑' i, ‖T (b i)‖ₑ ^ 2 ≤ ∫⁻ p, ‖k p‖ₑ ^ 2 ∂(ν.prod μ) := by
  by_cases htop : ∫⁻ p, ‖k p‖ₑ ^ 2 ∂(ν.prod μ) = ∞
  · rw [htop]
    exact le_top
  have hmem : MemLp k 2 (ν.prod μ) := memLp_two_of_lintegral_ne_top hk htop
  have hslice := ae_memLp_slice hmem
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun S ↦ ?_
  have hS : ∀ᵐ y ∂ν, ∀ i ∈ S, (T (b i) : Y → ℂ) y = ∫ x, k (y, x) * b i x ∂μ :=
    (eventually_all_finset S).2 fun i _ ↦ hT (b i)
  calc ∑ i ∈ S, ‖T (b i)‖ₑ ^ 2 = ∑ i ∈ S, ∫⁻ y, ‖(T (b i) : Y → ℂ) y‖ₑ ^ 2 ∂ν := by
        simp only [enorm_sq_eq_lintegral]
    _ = ∫⁻ y, ∑ i ∈ S, ‖(T (b i) : Y → ℂ) y‖ₑ ^ 2 ∂ν :=
        (lintegral_finsetSum' S fun i _ ↦
          (Lp.aestronglyMeasurable (T (b i))).enorm.pow_const 2).symm
    _ ≤ ∫⁻ y, ∫⁻ x, ‖k (y, x)‖ₑ ^ 2 ∂μ ∂ν := by
        refine lintegral_mono_ae ?_
        filter_upwards [hS, hslice] with y hy hmy
        set G := hmy.star.toLp (star fun x ↦ k (y, x)) with hG
        have hval : ∀ i ∈ S, (T (b i) : Y → ℂ) y = ⟪G, b i⟫_ℂ := fun i hi ↦ by
          rw [hy i hi, hG, inner_toLp_star_eq_integral hmy]
        have hbessel := b.orthonormal.sum_inner_products_le (s := S) (x := G)
        have hGn : ‖G‖ₑ ^ 2 = ∫⁻ x, ‖k (y, x)‖ₑ ^ 2 ∂μ := by
          rw [enorm_sq_eq_lintegral]
          refine lintegral_congr_ae ?_
          filter_upwards [hmy.star.coeFn_toLp] with x hx
          rw [hG, hx]
          simp
        rw [← hGn, Finset.sum_congr rfl fun i hi ↦ by rw [hval i hi]]
        simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
        rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
        refine ENNReal.ofReal_le_ofReal ?_
        simpa only [norm_inner_symm] using hbessel
    _ = ∫⁻ p, ‖k p‖ₑ ^ 2 ∂(ν.prod μ) :=
        (lintegral_prod _ (hk.enorm.pow_const 2)).symm

/-- An operator with a square-integrable kernel has a finite Hilbert–Schmidt sum, the hypothesis
of the trace Hölder inequalities. -/
theorem tsum_enorm_apply_sq_ne_top_of_hasL2Kernel [SFinite μ] [SFinite ν]
    {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν} {k : Y × X → ℂ} (hT : HasL2Kernel T k)
    (hk : MemLp k 2 (ν.prod μ)) {ι : Type*} (b : HilbertBasis ι ℂ (Lp ℂ 2 μ)) :
    ∑' i, ‖T (b i)‖ₑ ^ 2 ≠ ∞ :=
  ne_top_of_le_ne_top (lintegral_enorm_sq_lt_top hk).ne
    (tsum_enorm_apply_sq_le_of_hasL2Kernel hT hk.aestronglyMeasurable b)

/-- **The trace of a product of two `L²`-kernel operators** ([M] Lemma 7.11): if
`T₁ : L²(μ) → L²(ν)` and `T₂ : L²(ν) → L²(μ)` have square-integrable kernels `k₁`, `k₂`, then in
every countable Hilbert basis of `L²(μ)`,
`tr (T₂ T₁) = ∑ᵢ ⟪eᵢ, T₂ T₁ eᵢ⟫ = ∫∫ k₁(y, x) k₂(x, y) dμ(x) dν(y)`, the integral of the cyclic
product of the kernels. At almost every `y`, `⟪eᵢ, T₂ T₁ eᵢ⟫` integrates
`⟪k̄₁(y, ·), eᵢ⟫ ⟪eᵢ, k₂(·, y)⟫`, whose sum over `i` is the `L²(μ)` pairing of the two slices
(Parseval); the exchanges of sum and integrals are justified by Cauchy–Schwarz. -/
theorem tsum_inner_comp_apply_eq_integral_of_hasL2Kernel [SFinite μ] [SFinite ν]
    {T₁ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν} {T₂ : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ} {k₁ : Y × X → ℂ}
    {k₂ : X × Y → ℂ} (h₁ : HasL2Kernel T₁ k₁) (h₂ : HasL2Kernel T₂ k₂)
    (hk₁ : MemLp k₁ 2 (ν.prod μ)) (hk₂ : MemLp k₂ 2 (μ.prod ν)) {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ (Lp ℂ 2 μ)) :
    ∑' i, ⟪b i, (T₂ ∘L T₁) (b i)⟫_ℂ = ∫ y, ∫ x, k₁ (y, x) * k₂ (x, y) ∂μ ∂ν := by
  classical
  -- the slices of the two kernels at `y`, as elements of `L²(μ)`
  set G : Y → Lp ℂ 2 μ := fun y ↦ if h : MemLp (fun x ↦ k₁ (y, x)) 2 μ then
    h.star.toLp (star fun x ↦ k₁ (y, x)) else 0 with hG
  set F : Y → Lp ℂ 2 μ := fun y ↦ if h : MemLp (fun x ↦ k₂ (x, y)) 2 μ then
    h.toLp (fun x ↦ k₂ (x, y)) else 0 with hF
  have hG₁ := ae_memLp_slice hk₁
  have hF₂ := ae_memLp_slice_swap hk₂
  -- each diagonal entry is an integral over `y`
  have hterm : ∀ i, ⟪b i, (T₂ ∘L T₁) (b i)⟫_ℂ = ∫ y, ⟪G y, b i⟫_ℂ * ⟪b i, F y⟫_ℂ ∂ν := by
    intro i
    set g := T₁ (b i) with hg
    have hbi : MemLp (fun x ↦ conj ((b i : X → ℂ) x)) 2 μ := (Lp.memLp (b i)).star
    have hint := integrable_mul_mul_prod hbi (Lp.memLp g) hk₂
    calc ⟪b i, (T₂ ∘L T₁) (b i)⟫_ℂ = ∫ x, conj ((b i : X → ℂ) x) * (T₂ g : X → ℂ) x ∂μ := by
          rw [ContinuousLinearMap.comp_apply, L2.inner_def]
          simp [RCLike.inner_apply, mul_comm, hg]
      _ = ∫ x, ∫ y, conj ((b i : X → ℂ) x) * k₂ (x, y) * (g : Y → ℂ) y ∂ν ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [h₂ g] with x hx
          rw [hx, ← integral_const_mul]
          simp only [mul_assoc]
      _ = ∫ y, ∫ x, conj ((b i : X → ℂ) x) * k₂ (x, y) * (g : Y → ℂ) y ∂μ ∂ν :=
          integral_integral_swap (f := fun x y ↦ conj ((b i : X → ℂ) x) * k₂ (x, y) *
            (g : Y → ℂ) y) hint
      _ = ∫ y, ⟪G y, b i⟫_ℂ * ⟪b i, F y⟫_ℂ ∂ν := by
          refine integral_congr_ae ?_
          filter_upwards [h₁ (b i), hG₁, hF₂] with y hy hy₁ hy₂
          rw [integral_mul_const, mul_comm]
          congr 1
          · change (T₁ (b i) : Y → ℂ) y = _
            rw [hy]
            simp only [hG, hy₁, dite_true]
            rw [inner_toLp_star_eq_integral hy₁]
          · simp only [hF, hy₂, dite_true]
            rw [L2.inner_def]
            refine integral_congr_ae ?_
            filter_upwards [hy₂.coeFn_toLp] with x hx
            rw [hx]
            simp [RCLike.inner_apply, mul_comm]
  -- the sum over the basis is the pairing of the two slices
  have hpair : ∀ᵐ y ∂ν, ∑' i, ⟪G y, b i⟫_ℂ * ⟪b i, F y⟫_ℂ = ∫ x, k₁ (y, x) * k₂ (x, y) ∂μ := by
    filter_upwards [hG₁, hF₂] with y hy₁ hy₂
    rw [b.tsum_inner_mul_inner, L2.inner_def]
    simp only [hG, hF, hy₁, hy₂, dite_true]
    refine integral_congr_ae ?_
    filter_upwards [hy₁.star.coeFn_toLp, hy₂.coeFn_toLp] with x hx₁ hx₂
    rw [hx₁, hx₂]
    simp [RCLike.inner_apply, mul_comm]
  -- the exchange of the sum and the integral
  have hmeasG : ∀ i, AEStronglyMeasurable (fun y ↦ ⟪G y, b i⟫_ℂ) ν := fun i ↦
    (Lp.aestronglyMeasurable (T₁ (b i))).congr (by
      filter_upwards [h₁ (b i), hG₁] with y hy hy₁
      rw [hy]
      simp only [hG, hy₁, dite_true]
      rw [inner_toLp_star_eq_integral hy₁])
  have hmeasF : ∀ i, AEStronglyMeasurable (fun y ↦ ⟪b i, F y⟫_ℂ) ν := fun i ↦ by
    have hm : AEStronglyMeasurable (fun p : Y × X ↦ conj ((b i : X → ℂ) p.2) * k₂ (p.2, p.1))
        (ν.prod μ) :=
      ((Lp.memLp (b i)).star.aestronglyMeasurable.comp_snd).mul
        (hk₂.aestronglyMeasurable.comp_measurePreserving Measure.measurePreserving_swap)
    refine hm.integral_prod_right'.congr ?_
    filter_upwards [hF₂] with y hy₂
    simp only [hF, hy₂, dite_true]
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hy₂.coeFn_toLp] with x hx
    rw [hx]
    simp [RCLike.inner_apply, mul_comm]
  -- the norms of the slices
  set aG : Y → ℝ≥0∞ := fun y ↦ ∫⁻ x, ‖k₁ (y, x)‖ₑ ^ 2 ∂μ with haG
  set aF : Y → ℝ≥0∞ := fun y ↦ ∫⁻ x, ‖k₂ (x, y)‖ₑ ^ 2 ∂μ with haF
  have hGsq : ∀ᵐ y ∂ν, ‖G y‖ₑ ^ 2 = aG y := by
    filter_upwards [hG₁] with y hy₁
    simp only [hG, hy₁, dite_true, haG]
    rw [enorm_sq_eq_lintegral]
    refine lintegral_congr_ae ?_
    filter_upwards [hy₁.star.coeFn_toLp] with x hx
    rw [hx]
    simp
  have hFsq : ∀ᵐ y ∂ν, ‖F y‖ₑ ^ 2 = aF y := by
    filter_upwards [hF₂] with y hy₂
    simp only [hF, hy₂, dite_true, haF]
    rw [enorm_sq_eq_lintegral]
    refine lintegral_congr_ae ?_
    filter_upwards [hy₂.coeFn_toLp] with x hx
    rw [hx]
  have hroot : ∀ t : ℝ≥0∞, t = (t ^ 2) ^ (1 / 2 : ℝ) := fun t ↦ by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have haGm : AEMeasurable aG ν :=
    (hk₁.aestronglyMeasurable.enorm.pow_const 2).lintegral_prod_right'
  have haFm : AEMeasurable aF ν :=
    ((hk₂.aestronglyMeasurable.comp_measurePreserving
      Measure.measurePreserving_swap).enorm.pow_const 2).lintegral_prod_right'
  have hGm : AEMeasurable (fun y ↦ ‖G y‖ₑ) ν :=
    (haGm.pow_const (1 / 2 : ℝ)).congr (by
      filter_upwards [hGsq] with y hy
      rw [← hy, ← hroot])
  have hFm : AEMeasurable (fun y ↦ ‖F y‖ₑ) ν :=
    (haFm.pow_const (1 / 2 : ℝ)).congr (by
      filter_upwards [hFsq] with y hy
      rw [← hy, ← hroot])
  have hintG : ∫⁻ y, ‖G y‖ₑ ^ (2 : ℝ) ∂ν ≠ ∞ := by
    simp only [ENNReal.rpow_two]
    rw [lintegral_congr_ae hGsq, haG,
      ← lintegral_prod _ (hk₁.aestronglyMeasurable.enorm.pow_const 2)]
    exact (lintegral_enorm_sq_lt_top hk₁).ne
  have hintF : ∫⁻ y, ‖F y‖ₑ ^ (2 : ℝ) ∂ν ≠ ∞ := by
    simp only [ENNReal.rpow_two]
    rw [lintegral_congr_ae hFsq, haF,
      ← lintegral_prod_symm _ (hk₂.aestronglyMeasurable.enorm.pow_const 2)]
    exact (lintegral_enorm_sq_lt_top hk₂).ne
  have hbound : ∑' i, ∫⁻ y, ‖⟪G y, b i⟫_ℂ * ⟪b i, F y⟫_ℂ‖ₑ ∂ν ≠ ∞ := by
    rw [← lintegral_tsum (f := fun i y ↦ ‖⟪G y, b i⟫_ℂ * ⟪b i, F y⟫_ℂ‖ₑ)
      fun i ↦ ((hmeasG i).mul (hmeasF i)).enorm]
    have hpt : ∀ y, ∑' i, ‖⟪G y, b i⟫_ℂ * ⟪b i, F y⟫_ℂ‖ₑ ≤ ‖G y‖ₑ * ‖F y‖ₑ := fun y ↦ by
      simp only [enorm_mul]
      refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
      refine (ENNReal.tsum_mul_sq_le _ _).trans (le_of_eq ?_)
      rw [mul_pow, ← b.tsum_enorm_inner_sq (G y), ← b.tsum_enorm_inner_sq (F y)]
      simp only [enorm_inner_symm (G y)]
    refine ne_top_of_le_ne_top ?_ (lintegral_mono hpt)
    refine ne_top_of_le_ne_top ?_ (ENNReal.lintegral_mul_le_Lp_mul_Lq ν
      Real.HolderConjugate.two_two hGm hFm)
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hintG)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hintF)
  calc ∑' i, ⟪b i, (T₂ ∘L T₁) (b i)⟫_ℂ = ∑' i, ∫ y, ⟪G y, b i⟫_ℂ * ⟪b i, F y⟫_ℂ ∂ν := by
        simp only [hterm]
    _ = ∫ y, ∑' i, ⟪G y, b i⟫_ℂ * ⟪b i, F y⟫_ℂ ∂ν :=
        (integral_tsum (fun i ↦ (hmeasG i).mul (hmeasF i)) hbound).symm
    _ = ∫ y, ∫ x, k₁ (y, x) * k₂ (x, y) ∂μ ∂ν := integral_congr_ae hpair

/-- **The composition of two `L²`-kernel operators** has the composed kernel
`(z, x) ↦ ∫ k₂(z, y) k₁(y, x) dν(y)` ([M] Lemma 7.11, Lemma 7.26: products of transfer operators
are integral operators whose kernels are integrals over the intermediate mirror variables). -/
theorem HasL2Kernel.comp {Z : Type*} [MeasurableSpace Z] {ρ : Measure Z} [SFinite μ] [SFinite ν]
    [SFinite ρ] {T₁ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν} {T₂ : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ρ} {k₁ : Y × X → ℂ}
    {k₂ : Z × Y → ℂ} (h₁ : HasL2Kernel T₁ k₁) (h₂ : HasL2Kernel T₂ k₂)
    (hk₁ : MemLp k₁ 2 (ν.prod μ)) (hk₂ : MemLp k₂ 2 (ρ.prod ν)) :
    HasL2Kernel (T₂ ∘L T₁) fun p ↦ ∫ y, k₂ (p.1, y) * k₁ (y, p.2) ∂ν := by
  intro f
  filter_upwards [h₂ (T₁ f), ae_memLp_slice hk₂] with z hz hz₂
  rw [ContinuousLinearMap.comp_apply, hz]
  have hint := integrable_mul_mul_prod hz₂ (Lp.memLp f) hk₁
  calc ∫ y, k₂ (z, y) * (T₁ f : Y → ℂ) y ∂ν
      = ∫ y, ∫ x, k₂ (z, y) * k₁ (y, x) * (f : X → ℂ) x ∂μ ∂ν := by
        refine integral_congr_ae ?_
        filter_upwards [h₁ f] with y hy
        rw [hy, ← integral_const_mul]
        simp only [mul_assoc]
    _ = ∫ x, ∫ y, k₂ (z, y) * k₁ (y, x) * (f : X → ℂ) x ∂ν ∂μ :=
        integral_integral_swap (f := fun y x ↦ k₂ (z, y) * k₁ (y, x) * (f : X → ℂ) x) hint
    _ = ∫ x, (∫ y, k₂ (z, y) * k₁ (y, x) ∂ν) * (f : X → ℂ) x ∂μ := by
        simp only [integral_mul_const]

/-- **The composed kernel is square-integrable**: by Cauchy–Schwarz in the intermediate variable,
`|∫ k₂(z, y) k₁(y, x) dν(y)|² ≤ ∫ |k₂(z, ·)|² ∫ |k₁(·, x)|²`, so `‖k₂ ∘ k₁‖ ≤ ‖k₂‖ ‖k₁‖`. -/
theorem memLp_integral_mul_kernel {Z : Type*} [MeasurableSpace Z] {ρ : Measure Z} [SFinite μ]
    [SFinite ν] [SFinite ρ] {k₁ : Y × X → ℂ} {k₂ : Z × Y → ℂ} (hk₁ : MemLp k₁ 2 (ν.prod μ))
    (hk₂ : MemLp k₂ 2 (ρ.prod ν)) (hm₁ : StronglyMeasurable k₁) (hm₂ : StronglyMeasurable k₂) :
    MemLp (fun p : Z × X ↦ ∫ y, k₂ (p.1, y) * k₁ (y, p.2) ∂ν) 2 (ρ.prod μ) := by
  have hF : StronglyMeasurable fun q : (Z × X) × Y ↦ k₂ (q.1.1, q.2) * k₁ (q.2, q.1.2) :=
    (hm₂.comp_measurable (measurable_fst.fst.prodMk measurable_snd)).mul
      (hm₁.comp_measurable (measurable_snd.prodMk measurable_fst.snd))
  set A : Z → ℝ≥0∞ := fun z ↦ ∫⁻ y, ‖k₂ (z, y)‖ₑ ^ 2 ∂ν with hA
  set B : X → ℝ≥0∞ := fun x ↦ ∫⁻ y, ‖k₁ (y, x)‖ₑ ^ 2 ∂ν with hB
  have hAm : Measurable A := (hm₂.measurable.enorm.pow_const 2).lintegral_prod_right'
  have hBm : Measurable B :=
    ((hm₁.measurable.comp measurable_swap).enorm.pow_const 2).lintegral_prod_right'
  have hpt : ∀ p : Z × X, ‖∫ y, k₂ (p.1, y) * k₁ (y, p.2) ∂ν‖ₑ ^ 2 ≤ A p.1 * B p.2 := by
    intro p
    have h1 := enorm_integral_le_lintegral_enorm (μ := ν) fun y ↦ k₂ (p.1, y) * k₁ (y, p.2)
    have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two
      (f := fun y ↦ ‖k₂ (p.1, y)‖ₑ) (g := fun y ↦ ‖k₁ (y, p.2)‖ₑ)
      (hm₂.measurable.comp measurable_prodMk_left).enorm.aemeasurable
      (hm₁.measurable.comp (measurable_id.prodMk measurable_const)).enorm.aemeasurable
    simp only [Pi.mul_apply, ENNReal.rpow_two] at h2
    simp only [enorm_mul] at h1
    calc ‖∫ y, k₂ (p.1, y) * k₁ (y, p.2) ∂ν‖ₑ ^ 2
        ≤ ((A p.1) ^ (1 / 2 : ℝ) * (B p.2) ^ (1 / 2 : ℝ)) ^ 2 :=
          pow_le_pow_left' (h1.trans h2) 2
      _ = A p.1 * B p.2 := by
          rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_natCast
            (B p.2 ^ _), ← ENNReal.rpow_mul]
          norm_num
  refine memLp_two_of_lintegral_ne_top hF.integral_prod_right'.aestronglyMeasurable ?_
  refine ne_top_of_le_ne_top ?_ (lintegral_mono hpt)
  rw [lintegral_prod_mul hAm.aemeasurable hBm.aemeasurable]
  refine ENNReal.mul_ne_top ?_ ?_
  · rw [hA, ← lintegral_prod _ (hk₂.aestronglyMeasurable.enorm.pow_const 2)]
    exact (lintegral_enorm_sq_lt_top hk₂).ne
  · rw [hB, ← lintegral_prod_symm _ (hk₁.aestronglyMeasurable.enorm.pow_const 2)]
    exact (lintegral_enorm_sq_lt_top hk₁).ne

/-! ### The integral operator of a square-integrable kernel -/

section IntegralOperator

variable [SFinite μ] [SFinite ν]

omit [SFinite ν] in
/-- **Cauchy–Schwarz for an integral operator**: `∫ |∫ k(y, x) f(x) dμ(x)|² dν(y) ≤ ‖k‖² ‖f‖²`,
in `ℝ≥0∞`. -/
theorem lintegral_enorm_integral_mul_sq_le {k : Y × X → ℂ} (hk : MemLp k 2 (ν.prod μ))
    (f : Lp ℂ 2 μ) :
    ∫⁻ y, ‖∫ x, k (y, x) * f x ∂μ‖ₑ ^ 2 ∂ν ≤
      (∫⁻ p, ‖k p‖ₑ ^ 2 ∂(ν.prod μ)) * ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  rw [lintegral_prod _ (hk.aestronglyMeasurable.enorm.pow_const 2), ← lintegral_mul_const' _ _
    (lintegral_enorm_sq_lt_top (Lp.memLp f)).ne]
  refine lintegral_mono_ae ?_
  filter_upwards [hk.aestronglyMeasurable.prodMk_left] with y hy
  have h1 := enorm_integral_le_lintegral_enorm (μ := μ) fun x ↦ k (y, x) * f x
  have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (f := fun x ↦ ‖k (y, x)‖ₑ) (g := fun x ↦ ‖f x‖ₑ) hy.enorm
    (Lp.aestronglyMeasurable f).enorm
  simp only [Pi.mul_apply, ENNReal.rpow_two] at h2
  simp only [enorm_mul] at h1
  calc ‖∫ x, k (y, x) * f x ∂μ‖ₑ ^ 2
      ≤ ((∫⁻ x, ‖k (y, x)‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) *
          (∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ)) ^ 2 :=
        pow_le_pow_left' (h1.trans h2) 2
    _ = (∫⁻ x, ‖k (y, x)‖ₑ ^ 2 ∂μ) * ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
        rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_natCast
          ((∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ) ^ _), ← ENNReal.rpow_mul]
        norm_num

omit [SFinite ν] in
/-- The image of an `L²` function under an `L²` kernel is in `L²`. -/
theorem memLp_integral_mul {k : Y × X → ℂ} (hk : MemLp k 2 (ν.prod μ)) (f : Lp ℂ 2 μ) :
    MemLp (fun y ↦ ∫ x, k (y, x) * f x ∂μ) 2 ν := by
  have hmeas : AEStronglyMeasurable (fun p : Y × X ↦ k p * f p.2) (ν.prod μ) :=
    hk.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f).comp_snd
  refine memLp_two_of_lintegral_ne_top hmeas.integral_prod_right' ?_
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (lintegral_enorm_sq_lt_top hk).ne
    (lintegral_enorm_sq_lt_top (Lp.memLp f)).ne) (lintegral_enorm_integral_mul_sq_le hk f)

/-- For `ν`-almost every `y`, `x ↦ k(y, x) f(x)` is integrable. -/
theorem ae_integrable_mul {k : Y × X → ℂ} (hk : MemLp k 2 (ν.prod μ)) (f : Lp ℂ 2 μ) :
    ∀ᵐ y ∂ν, Integrable (fun x ↦ k (y, x) * f x) μ := by
  filter_upwards [ae_memLp_slice hk] with y hy
  exact hy.integrable_mul (p := 2) (q := 2) (Lp.memLp f)

/-- **The integral operator of a square-integrable kernel**,
`(T f)(y) = ∫ k(y, x) f(x) dμ(x)`, a bounded operator `L²(μ) → L²(ν)` of norm at most `‖k‖₂`. -/
noncomputable def integralOperator (k : Y × X → ℂ) (hk : MemLp k 2 (ν.prod μ)) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_integral_mul hk f).toLp _
      map_add' := fun f g ↦ by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [ae_integrable_mul hk f, ae_integrable_mul hk g] with y hf hg
        rw [Pi.add_apply, ← integral_add hf hg]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add f g] with x hx
        rw [hx, Pi.add_apply, mul_add]
      map_smul' := fun c f ↦ by
        simp only [RingHom.id_apply]
        rw [← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards with y
        rw [Pi.smul_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c f] with x hx
        rw [hx, Pi.smul_apply, smul_eq_mul]
        ring }
    (eLpNorm k 2 (ν.prod μ)).toReal fun f ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      have h := lintegral_enorm_integral_mul_sq_le hk f
      rw [← enorm_sq_eq_lintegral f] at h
      have hT : ‖(memLp_integral_mul hk f).toLp _‖ₑ ^ 2 =
          ∫⁻ y, ‖∫ x, k (y, x) * f x ∂μ‖ₑ ^ 2 ∂ν := by
        rw [enorm_sq_eq_lintegral]
        refine lintegral_congr_ae ?_
        filter_upwards [(memLp_integral_mul hk f).coeFn_toLp] with y hy
        rw [hy]
      have hk2 : ∫⁻ p, ‖k p‖ₑ ^ 2 ∂(ν.prod μ) = eLpNorm k 2 (ν.prod μ) ^ 2 := by
        have h2 := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (μ := ν.prod μ) two_ne_zero
          hk.aestronglyMeasurable
        simp only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_two] at h2
        exact h2.symm
      rw [← hT, hk2, ← mul_pow] at h
      have h' := (ENNReal.pow_le_pow_left_iff two_ne_zero).1 h
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_toReal hk.ne,
        ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at h'
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h'

theorem integralOperator_apply (k : Y × X → ℂ) (hk : MemLp k 2 (ν.prod μ)) (f : Lp ℂ 2 μ) :
    integralOperator k hk f = (memLp_integral_mul hk f).toLp _ :=
  rfl

/-- **The integral operator has its kernel.** -/
theorem hasL2Kernel_integralOperator (k : Y × X → ℂ) (hk : MemLp k 2 (ν.prod μ)) :
    HasL2Kernel (integralOperator k hk) k := fun f ↦ by
  rw [integralOperator_apply]
  exact (memLp_integral_mul hk f).coeFn_toLp

/-- The adjoint kernel `(x, y) ↦ conj k(y, x)` is square-integrable. -/
theorem memLp_adjointKernel {k : Y × X → ℂ} (hk : MemLp k 2 (ν.prod μ)) :
    MemLp (fun p : X × Y ↦ conj (k (p.2, p.1))) 2 (μ.prod ν) :=
  (hk.comp_measurePreserving Measure.measurePreserving_swap).star

/-- **The adjoint of an integral operator** is the integral operator of the adjoint kernel
`(x, y) ↦ conj k(y, x)`. -/
theorem adjoint_integralOperator (k : Y × X → ℂ) (hk : MemLp k 2 (ν.prod μ)) :
    ContinuousLinearMap.adjoint (integralOperator k hk) =
      integralOperator (fun p : X × Y ↦ conj (k (p.2, p.1))) (memLp_adjointKernel hk) := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro g f
  have hint := integrable_mul_mul_prod (Lp.memLp f)
    ((Lp.memLp g).star) (hk.comp_measurePreserving Measure.measurePreserving_swap)
  rw [L2.inner_def, L2.inner_def]
  calc ∫ x, ⟪(integralOperator (fun p : X × Y ↦ conj (k (p.2, p.1))) (memLp_adjointKernel hk) g :
        X → ℂ) x, f x⟫_ℂ ∂μ
      = ∫ x, ∫ y, f x * (k (y, x)) * conj (g y) ∂ν ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [hasL2Kernel_integralOperator _ (memLp_adjointKernel hk) g] with x hx
        rw [hx, RCLike.inner_apply, ← integral_conj, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        simp only [map_mul, Complex.conj_conj]
        ring
    _ = ∫ y, ∫ x, f x * (k (y, x)) * conj (g y) ∂μ ∂ν :=
        integral_integral_swap (f := fun x y ↦ f x * k (y, x) * conj (g y)) (by
          exact hint.congr (ae_of_all _ fun p ↦ rfl))
    _ = ∫ y, ⟪(g : Y → ℂ) y, (integralOperator k hk f : Y → ℂ) y⟫_ℂ ∂ν := by
        refine integral_congr_ae ?_
        filter_upwards [hasL2Kernel_integralOperator k hk f] with y hy
        rw [hy, RCLike.inner_apply, ← integral_mul_const]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        simp only
        ring

end IntegralOperator

end MeasureTheory
