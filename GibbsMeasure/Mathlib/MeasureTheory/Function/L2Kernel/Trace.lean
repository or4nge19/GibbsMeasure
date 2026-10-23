/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.MeasureTheory.Function.L2Kernel.Gram
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# The trace of a cyclic product of kernel operators

Let `T₀, …, T_{N-1}` be operators on `L²(μ)` with square-integrable kernels `k₀, …, k_{N-1}`,
`(Tᵢ f)(x) = ∫ kᵢ(x, y) f(y) dμ(y)` (`MeasureTheory.HasL2Kernel`), `N ≥ 2`. Their product
`T₀ T₁ ⋯ T_{N-1}` is of trace class, and its trace in every countable Hilbert basis is the integral
of the cyclic product of the kernels over `N` variables:

`Tr (T₀ T₁ ⋯ T_{N-1}) = ∫ k₀(x₀, x₁) k₁(x₁, x₂) ⋯ k_{N-1}(x_{N-1}, x₀) dμ^N(x)`

(`tsum_inner_list_prod_apply_eq_integral_cyclicKernel`). Multiplication operators interleaved
between the `Tᵢ` are absorbed into the kernels, `m(x) k(x, y)`. The cyclic product is absolutely
integrable (`lintegral_enorm_cyclicKernel_lt_top`): two adjacent kernels compose to a
square-integrable kernel (Cauchy–Schwarz in the intermediate variable), and for two kernels the
integral is the `L²` pairing.

This is the word formula of a transfer-matrix construction: the partition function of a
periodic chain is the trace of the product of its transfer operators.

## Main results

* `cyclicKernel k x = ∏ᵢ kᵢ(xᵢ, x_{i+1})`, indices modulo `N`.
* `lintegral_cyclicKernel_lt_top` (for `ℝ≥0∞`-kernels), `lintegral_enorm_cyclicKernel_lt_top`,
  `integrable_cyclicKernel`: absolute integrability.
* `integral_cyclicKernel_eq_mergeKernels`: integrating out one variable composes two adjacent
  kernels.
* `tsum_inner_list_prod_apply_eq_integral_cyclicKernel`: **the trace formula**.
* `tsum_inner_list_prod_mul_apply_eq_integral`: the trace formula with bounded multiplication
  operators `Mᵢ` between the kernel operators (`HasL2Kernel.mul_left`, `memLp_mul_left`):
  `Tr (M₀ K₀ ⋯ M_{n+1} K_{n+1}) = ∫ ∏ᵢ mᵢ(xᵢ) kᵢ(xᵢ, x_{i+1})`.
* `summable_inner_list_prod_apply`: the diagonal of the product is absolutely summable (the
  product is of trace class); for two factors this is
  `ContinuousLinearMap.summable_inner_comp_apply`.
-/

@[expose] public section

open Filter
open scoped ENNReal InnerProductSpace

namespace MeasureTheory

open L2Kernel

/-! ### Indices along a cycle -/

namespace CyclicKernel

theorem finRotate_zero_eq (n : ℕ) : finRotate (n + 3) 0 = 1 := by
  rw [finRotate_apply, zero_add]

theorem finRotate_one_eq (n : ℕ) :
    finRotate (n + 3) (Fin.succ (0 : Fin (n + 2))) =
      ((0 : Fin (n + 1)).succ.succ : Fin (n + 3)) := by
  ext
  rw [finRotate_apply]
  simp [Fin.val_add]

theorem one_succAbove_zero (n : ℕ) : (1 : Fin (n + 3)).succAbove (0 : Fin (n + 2)) = 0 :=
  Fin.succAbove_of_castSucc_lt _ _ (by simp)

theorem one_succAbove_succ {n : ℕ} (i : Fin (n + 1)) :
    (1 : Fin (n + 3)).succAbove i.succ = i.succ.succ :=
  Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def])

theorem finRotate_succ_succ {n : ℕ} (j : Fin (n + 1)) :
    finRotate (n + 3) j.succ.succ = (1 : Fin (n + 3)).succAbove (finRotate (n + 2) j.succ) := by
  by_cases hj : j = Fin.last n
  · subst hj
    rw [Fin.succ_last, Fin.succ_last, finRotate_last, finRotate_last, one_succAbove_zero]
  · have h1 : j.succ ≠ Fin.last (n + 1) := by
      rwa [Ne, ← Fin.succ_last, Fin.succ_inj]
    have h2 : j.succ.succ ≠ Fin.last (n + 2) := by
      rwa [Ne, ← Fin.succ_last, Fin.succ_inj]
    have hv : (finRotate (n + 2) j.succ : ℕ) = j + 2 := by
      rw [coe_finRotate_of_ne_last h1, Fin.val_succ]
    have hle : (1 : Fin (n + 3)) ≤ Fin.castSucc (finRotate (n + 2) j.succ) := by
      rw [Fin.le_def, Fin.val_castSucc, hv]
      simp
    ext
    rw [coe_finRotate_of_ne_last h2, Fin.succAbove_of_le_castSucc _ _ hle]
    simp only [Fin.val_succ, hv]

end CyclicKernel

open CyclicKernel

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- **The cyclic product of kernels** along `x : Fin N → X`: `∏ᵢ kᵢ(xᵢ, x_{i+1})`, the indices
modulo `N`. -/
def cyclicKernel {𝕜 : Type*} [CommMonoid 𝕜] {N : ℕ} (k : Fin N → X × X → 𝕜) (x : Fin N → X) :
    𝕜 :=
  ∏ i, k i (x i, x (finRotate N i))

omit [MeasurableSpace X] in
/-- Inserting the second variable of a cycle splits off the first two kernels. -/
theorem cyclicKernel_insertNth {𝕜 : Type*} [CommMonoid 𝕜] {n : ℕ} (k : Fin (n + 3) → X × X → 𝕜)
    (y : X) (x : Fin (n + 2) → X) :
    cyclicKernel k (Fin.insertNth 1 y x) = k 0 (x 0, y) * (k 1 (y, x 1) *
      ∏ j : Fin (n + 1), k j.succ.succ (x j.succ, x (finRotate (n + 2) j.succ))) := by
  rw [cyclicKernel, Fin.prod_univ_succ, Fin.prod_univ_succ]
  have hx0 : Fin.insertNth (α := fun _ ↦ X) 1 y x 0 = x 0 := by
    rw [← one_succAbove_zero n, Fin.insertNth_apply_succAbove]
  have hx1 : Fin.insertNth (α := fun _ ↦ X) 1 y x 1 = y := Fin.insertNth_apply_same _ _ _
  have hxs : ∀ i : Fin (n + 1), Fin.insertNth (α := fun _ ↦ X) 1 y x i.succ.succ = x i.succ :=
    fun i ↦ by rw [← one_succAbove_succ i, Fin.insertNth_apply_succAbove]
  have hx1' : Fin.insertNth (α := fun _ ↦ X) 1 y x (Fin.succ (0 : Fin (n + 2))) = y := hx1
  rw [finRotate_zero_eq, hx0, hx1, finRotate_one_eq, hx1', hxs]
  congr 2
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [finRotate_succ_succ, hxs, Fin.insertNth_apply_succAbove]

/-- The merged kernels: `k₀` and `k₁` composed, `(x, z) ↦ ∫ k₀(x, y) k₁(y, z) dμ(y)`, then
`k₂, …, k_{n+2}`. -/
noncomputable def mergeKernels (μ : Measure X) {n : ℕ} (k : Fin (n + 3) → X × X → ℂ) :
    Fin (n + 2) → X × X → ℂ :=
  Fin.cons (fun p ↦ ∫ y, k 0 (p.1, y) * k 1 (y, p.2) ∂μ) fun j ↦ k j.succ.succ

theorem cyclicKernel_mergeKernels {n : ℕ} (k : Fin (n + 3) → X × X → ℂ) (x : Fin (n + 2) → X) :
    cyclicKernel (mergeKernels μ k) x = (∫ y, k 0 (x 0, y) * k 1 (y, x 1) ∂μ) *
      ∏ j : Fin (n + 1), k j.succ.succ (x j.succ, x (finRotate (n + 2) j.succ)) := by
  rw [cyclicKernel, Fin.prod_univ_succ, finRotate_apply]
  rfl

/-! ### Absolute integrability -/

/-- The `ℝ≥0∞`-valued merged kernels. -/
noncomputable def mergeKernelsENNReal (μ : Measure X) {n : ℕ} (κ : Fin (n + 3) → X × X → ℝ≥0∞) :
    Fin (n + 2) → X × X → ℝ≥0∞ :=
  Fin.cons (fun p ↦ ∫⁻ y, κ 0 (p.1, y) * κ 1 (y, p.2) ∂μ) fun j ↦ κ j.succ.succ

theorem cyclicKernel_mergeKernelsENNReal {n : ℕ} (κ : Fin (n + 3) → X × X → ℝ≥0∞)
    (x : Fin (n + 2) → X) :
    cyclicKernel (mergeKernelsENNReal μ κ) x = (∫⁻ y, κ 0 (x 0, y) * κ 1 (y, x 1) ∂μ) *
      ∏ j : Fin (n + 1), κ j.succ.succ (x j.succ, x (finRotate (n + 2) j.succ)) := by
  rw [cyclicKernel, Fin.prod_univ_succ, finRotate_apply]
  rfl

variable [SigmaFinite μ]

/-- **Integrating out the second variable of a cycle**, in `ℝ≥0∞`. -/
theorem lintegral_cyclicKernel_eq_mergeKernelsENNReal {n : ℕ} (κ : Fin (n + 3) → X × X → ℝ≥0∞)
    (hκ : ∀ i, Measurable (κ i)) :
    ∫⁻ x, cyclicKernel κ x ∂(Measure.pi fun _ ↦ μ) =
      ∫⁻ x, cyclicKernel (mergeKernelsENNReal μ κ) x ∂(Measure.pi fun _ ↦ μ) := by
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 3) ↦ μ) 1).symm
  have hF : Measurable (cyclicKernel κ) :=
    Finset.measurable_prod _ fun i _ ↦ (hκ i).comp
      ((measurable_pi_apply i).prodMk (measurable_pi_apply _))
  rw [← hmp.lintegral_comp hF]
  change ∫⁻ p, cyclicKernel κ (Fin.insertNth 1 p.1 p.2) ∂(μ.prod (Measure.pi fun _ ↦ μ)) = _
  have hG : Measurable fun p : X × (Fin (n + 2) → X) ↦ cyclicKernel κ (Fin.insertNth 1 p.1 p.2) :=
    hF.comp ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 3) ↦ X) 1).symm.measurable)
  rw [lintegral_prod_symm _ hG.aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  simp only [cyclicKernel_insertNth, cyclicKernel_mergeKernelsENNReal, ← mul_assoc]
  rw [lintegral_mul_const]
  exact ((hκ 0).comp (measurable_const.prodMk measurable_id)).mul
    ((hκ 1).comp (measurable_id.prodMk measurable_const))

/-- **The merged kernel is square integrable**: by Cauchy–Schwarz in the intermediate variable,
`∫∫ (∫ κ₀(x, y) κ₁(y, z) dy)² ≤ ∫ κ₀² ∫ κ₁²`. -/
theorem lintegral_lintegral_mul_sq_le {κ₀ κ₁ : X × X → ℝ≥0∞} (h₀ : Measurable κ₀)
    (h₁ : Measurable κ₁) :
    ∫⁻ p, (∫⁻ y, κ₀ (p.1, y) * κ₁ (y, p.2) ∂μ) ^ 2 ∂(μ.prod μ) ≤
      (∫⁻ p, κ₀ p ^ 2 ∂(μ.prod μ)) * ∫⁻ p, κ₁ p ^ 2 ∂(μ.prod μ) := by
  set A : X → ℝ≥0∞ := fun x ↦ ∫⁻ y, κ₀ (x, y) ^ 2 ∂μ
  set B : X → ℝ≥0∞ := fun z ↦ ∫⁻ y, κ₁ (y, z) ^ 2 ∂μ
  have hA : Measurable A := (h₀.pow_const 2).lintegral_prod_right'
  have hB : Measurable B := ((h₁.comp measurable_swap).pow_const 2).lintegral_prod_right'
  have hpt : ∀ p : X × X, (∫⁻ y, κ₀ (p.1, y) * κ₁ (y, p.2) ∂μ) ^ 2 ≤ A p.1 * B p.2 := by
    intro p
    have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
      (f := fun y ↦ κ₀ (p.1, y)) (g := fun y ↦ κ₁ (y, p.2))
      (h₀.comp measurable_prodMk_left).aemeasurable
      (h₁.comp (measurable_id.prodMk measurable_const)).aemeasurable
    simp only [Pi.mul_apply, ENNReal.rpow_two] at h2
    calc (∫⁻ y, κ₀ (p.1, y) * κ₁ (y, p.2) ∂μ) ^ 2
        ≤ ((A p.1) ^ (1 / 2 : ℝ) * (B p.2) ^ (1 / 2 : ℝ)) ^ 2 := pow_le_pow_left' h2 2
      _ = A p.1 * B p.2 := by
          rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_natCast
            (B p.2 ^ _), ← ENNReal.rpow_mul]
          norm_num
  refine (lintegral_mono hpt).trans (le_of_eq ?_)
  rw [lintegral_prod_mul hA.aemeasurable hB.aemeasurable,
    lintegral_prod _ (h₀.pow_const 2).aemeasurable,
    lintegral_prod_symm _ (h₁.pow_const 2).aemeasurable]

/-- **The cyclic product of square-integrable `ℝ≥0∞`-kernels has a finite integral**, for at
least two kernels. -/
theorem lintegral_cyclicKernel_lt_top :
    ∀ {n : ℕ} (κ : Fin (n + 2) → X × X → ℝ≥0∞), (∀ i, Measurable (κ i)) →
      (∀ i, ∫⁻ p, κ i p ^ 2 ∂(μ.prod μ) ≠ ∞) →
        ∫⁻ x, cyclicKernel κ x ∂(Measure.pi fun _ ↦ μ) < ∞
  | 0, κ, hκ, h2 => by
    have hmp := (measurePreserving_finTwoArrow μ)
    have hF : Measurable (cyclicKernel κ) :=
      Finset.measurable_prod _ fun i _ ↦ (hκ i).comp
        ((measurable_pi_apply i).prodMk (measurable_pi_apply _))
    rw [← hmp.symm.lintegral_comp hF]
    change ∫⁻ p, cyclicKernel κ ![p.1, p.2] ∂(μ.prod μ) < ∞
    have he : ∀ p : X × X, cyclicKernel κ ![p.1, p.2] = κ 0 p * κ 1 p.swap := fun p ↦ by
      simp [cyclicKernel, Fin.prod_univ_two, Prod.swap]
    simp only [he]
    have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.prod μ) Real.HolderConjugate.two_two
      (f := κ 0) (g := fun p ↦ κ 1 p.swap) (hκ 0).aemeasurable
      ((hκ 1).comp measurable_swap).aemeasurable
    refine hcs.trans_lt (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_)
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_))
    · simpa only [ENNReal.rpow_two] using h2 0
    · simp only [ENNReal.rpow_two]
      rw [lintegral_prod_swap (fun p ↦ κ 1 p ^ 2)]
      exact h2 1
  | n + 1, κ, hκ, h2 => by
    rw [lintegral_cyclicKernel_eq_mergeKernelsENNReal κ hκ]
    refine lintegral_cyclicKernel_lt_top (mergeKernelsENNReal μ κ) (fun i ↦ ?_) (fun i ↦ ?_)
    · refine Fin.cases ?_ (fun j ↦ hκ j.succ.succ) i
      exact Measurable.lintegral_prod_right' (f := fun q : (X × X) × X ↦
        κ 0 (q.1.1, q.2) * κ 1 (q.2, q.1.2))
        (((hκ 0).comp (measurable_fst.fst.prodMk measurable_snd)).mul
          ((hκ 1).comp (measurable_snd.prodMk measurable_fst.snd)))
    · refine Fin.cases ?_ (fun j ↦ h2 j.succ.succ) i
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (h2 0) (h2 1))
        (lintegral_lintegral_mul_sq_le (hκ 0) (hκ 1))

/-! ### The trace formula -/

theorem measurable_cyclicKernel {N : ℕ} {κ : Fin N → X × X → ℝ≥0∞} (hκ : ∀ i, Measurable (κ i)) :
    Measurable (cyclicKernel κ) :=
  Finset.measurable_prod _ fun i _ ↦ (hκ i).comp
    ((measurable_pi_apply i).prodMk (measurable_pi_apply _))

theorem stronglyMeasurable_cyclicKernel {N : ℕ} {k : Fin N → X × X → ℂ}
    (hk : ∀ i, StronglyMeasurable (k i)) : StronglyMeasurable (cyclicKernel k) :=
  (Finset.measurable_prod _ fun i _ ↦ (hk i).measurable.comp
    ((measurable_pi_apply i).prodMk (measurable_pi_apply _))).stronglyMeasurable

/-- **The cyclic product of square-integrable kernels is absolutely integrable**, for at least
two kernels. -/
theorem lintegral_enorm_cyclicKernel_lt_top {n : ℕ} {k : Fin (n + 2) → X × X → ℂ}
    (hk : ∀ i, MemLp (k i) 2 (μ.prod μ)) (hm : ∀ i, StronglyMeasurable (k i)) :
    ∫⁻ x, ‖cyclicKernel k x‖ₑ ∂(Measure.pi fun _ ↦ μ) < ∞ := by
  have h : ∀ x, ‖cyclicKernel k x‖ₑ = cyclicKernel (fun i p ↦ ‖k i p‖ₑ) x := fun x ↦ by
    rw [cyclicKernel, cyclicKernel, ← ofReal_norm, norm_prod,
      ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ norm_nonneg _]
    simp only [ofReal_norm]
  simp only [h]
  exact lintegral_cyclicKernel_lt_top _ (fun i ↦ (hm i).measurable.enorm)
    fun i ↦ (lintegral_enorm_sq_lt_top (hk i)).ne

theorem integrable_cyclicKernel {n : ℕ} {k : Fin (n + 2) → X × X → ℂ}
    (hk : ∀ i, MemLp (k i) 2 (μ.prod μ)) (hm : ∀ i, StronglyMeasurable (k i)) :
    Integrable (cyclicKernel k) (Measure.pi fun _ ↦ μ) :=
  ⟨(stronglyMeasurable_cyclicKernel hm).aestronglyMeasurable,
    lintegral_enorm_cyclicKernel_lt_top hk hm⟩

/-- **Integrating out the second variable of a cycle**: the cyclic integral of `n + 3` kernels
is the cyclic integral of the merged `n + 2` kernels. -/
theorem integral_cyclicKernel_eq_mergeKernels {n : ℕ} {k : Fin (n + 3) → X × X → ℂ}
    (hk : ∀ i, MemLp (k i) 2 (μ.prod μ)) (hm : ∀ i, StronglyMeasurable (k i)) :
    ∫ x, cyclicKernel k x ∂(Measure.pi fun _ ↦ μ) =
      ∫ x, cyclicKernel (mergeKernels μ k) x ∂(Measure.pi fun _ ↦ μ) := by
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 3) ↦ μ) 1).symm
  have hint := integrable_cyclicKernel hk hm
  rw [← hmp.integral_comp (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 3) ↦ X)
    1).symm.measurableEmbedding]
  change ∫ p, cyclicKernel k (Fin.insertNth 1 p.1 p.2) ∂(μ.prod (Measure.pi fun _ ↦ μ)) = _
  have hint' : Integrable (fun p : X × (Fin (n + 2) → X) ↦ cyclicKernel k (Fin.insertNth 1 p.1 p.2))
      (μ.prod (Measure.pi fun _ ↦ μ)) :=
    (hmp.integrable_comp_emb (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 3) ↦ X)
      1).symm.measurableEmbedding).2 hint
  rw [integral_prod_symm _ hint']
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [cyclicKernel_insertNth, cyclicKernel_mergeKernels, ← mul_assoc]
  exact integral_mul_const _ _

/-- **The trace of a cyclic product of kernel operators** (the word formula): for operators
`T₀, …, T_{n+1}` on `L²(μ)` with square-integrable, strongly measurable kernels `kᵢ`,
`(Tᵢ f)(x) = ∫ kᵢ(x, y) f(y) dμ(y)`, in every countable Hilbert basis,
`Tr (T₀ T₁ ⋯ T_{n+1}) = ∫ k₀(x₀, x₁) k₁(x₁, x₂) ⋯ k_{n+1}(x_{n+1}, x₀) dμ^{n+2}(x)`. -/
theorem tsum_inner_list_prod_apply_eq_integral_cyclicKernel :
    ∀ {n : ℕ} (T : Fin (n + 2) → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (k : Fin (n + 2) → X × X → ℂ),
      (∀ i, HasL2Kernel (T i) (k i)) → (∀ i, MemLp (k i) 2 (μ.prod μ)) →
        (∀ i, StronglyMeasurable (k i)) → ∀ {ι : Type*} [Countable ι]
          (b : HilbertBasis ι ℂ (Lp ℂ 2 μ)),
            ∑' j, ⟪b j, (List.ofFn T).prod (b j)⟫_ℂ =
              ∫ x, cyclicKernel k x ∂(Measure.pi fun _ ↦ μ)
  | 0, T, k, hT, hk, hm, ι, _, b => by
    have hprod : (List.ofFn T).prod = T 0 ∘L T 1 := by
      simp [List.ofFn_succ, ContinuousLinearMap.mul_def]
    rw [hprod, tsum_inner_comp_apply_eq_integral_of_hasL2Kernel (hT 1) (hT 0) (hk 1) (hk 0) b]
    have hmp := measurePreserving_finTwoArrow μ
    rw [← hmp.symm.integral_comp MeasurableEquiv.finTwoArrow.symm.measurableEmbedding]
    change _ = ∫ p, cyclicKernel k ![p.1, p.2] ∂(μ.prod μ)
    have he : ∀ p : X × X, cyclicKernel k ![p.1, p.2] = k 0 p * k 1 (p.2, p.1) := fun p ↦ by
      simp [cyclicKernel, Fin.prod_univ_two]
    simp only [he]
    have hint : Integrable (fun p : X × X ↦ k 0 p * k 1 (p.2, p.1)) (μ.prod μ) := by
      have h := (hmp.symm.integrable_comp_emb
        MeasurableEquiv.finTwoArrow.symm.measurableEmbedding).2 (integrable_cyclicKernel hk hm)
      exact h.congr (ae_of_all _ fun p ↦ he p)
    rw [integral_prod _ hint]
    refine (integral_integral_swap ?_).trans ?_
    · exact (hint.swap).congr (ae_of_all _ fun p ↦ by
        obtain ⟨a, c⟩ := p
        simp [mul_comm])
    · refine integral_congr_ae (ae_of_all _ fun x ↦ integral_congr_ae (ae_of_all _ fun y ↦ ?_))
      exact mul_comm _ _
  | n + 1, T, k, hT, hk, hm, ι, _, b => by
    set T' : Fin (n + 2) → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := Fin.cons (T 0 ∘L T 1)
      fun j ↦ T j.succ.succ with hT'
    have hprod : (List.ofFn T').prod = (List.ofFn T).prod := by
      rw [List.ofFn_succ, List.ofFn_succ (n := n + 2), List.ofFn_succ (n := n + 1),
        List.prod_cons, List.prod_cons, List.prod_cons, ← mul_assoc]
      simp [hT', ContinuousLinearMap.mul_def]
    have hF : ∀ i : Fin (n + 3), StronglyMeasurable (k i) := hm
    have hm0 : StronglyMeasurable fun p : X × X ↦ ∫ y, k 0 (p.1, y) * k 1 (y, p.2) ∂μ :=
      ((hm 0).comp_measurable (measurable_fst.fst.prodMk measurable_snd)).mul
        ((hm 1).comp_measurable (measurable_snd.prodMk measurable_fst.snd)) |>.integral_prod_right'
    rw [integral_cyclicKernel_eq_mergeKernels hk hm, ← hprod]
    refine tsum_inner_list_prod_apply_eq_integral_cyclicKernel T' (mergeKernels μ k)
      (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_) b
    · refine Fin.cases ?_ (fun j ↦ hT j.succ.succ) i
      exact HasL2Kernel.comp (hT 1) (hT 0) (hk 1) (hk 0)
    · refine Fin.cases ?_ (fun j ↦ hk j.succ.succ) i
      exact memLp_integral_mul_kernel (hk 1) (hk 0) (hm 1) (hm 0)
    · exact Fin.cases hm0 (fun j ↦ hm j.succ.succ) i

omit [SigmaFinite μ] in
/-- **The product of `n + 2` kernel operators is of trace class**: its diagonal in every Hilbert
basis is absolutely summable (two of its factors are Hilbert–Schmidt). -/
theorem summable_inner_list_prod_apply [SFinite μ] {n : ℕ}
    (T : Fin (n + 2) → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) {k : Fin (n + 2) → X × X → ℂ}
    (hT : ∀ i, HasL2Kernel (T i) (k i)) (hk : ∀ i, MemLp (k i) 2 (μ.prod μ)) {ι : Type*}
    (b : HilbertBasis ι ℂ (Lp ℂ 2 μ)) :
    Summable fun j ↦ ⟪b j, (List.ofFn T).prod (b j)⟫_ℂ := by
  have hprod : (List.ofFn T).prod = T 0 ∘L (List.ofFn fun j : Fin (n + 1) ↦ T j.succ).prod := by
    rw [List.ofFn_succ, List.prod_cons, ContinuousLinearMap.mul_def]
  rw [hprod]
  refine ContinuousLinearMap.summable_inner_comp_apply b b ?_ ?_
  · exact tsum_enorm_apply_sq_ne_top_of_hasL2Kernel (hT 0) (hk 0) b
  · rw [List.ofFn_succ, List.prod_cons, ContinuousLinearMap.mul_def]
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp)
      (tsum_enorm_apply_sq_ne_top_of_hasL2Kernel (hT 1) (hk 1) b))
      (ContinuousLinearMap.tsum_enorm_apply_comp_sq_le _ _ b b)

/-! ### Multiplication operators between the kernel operators -/

omit [SigmaFinite μ] in
/-- **A multiplication operator after a kernel operator**: if `(M g)(x) = m(x) g(x)` and `K` has
the kernel `k`, then `M K` has the kernel `m(x) k(x, y)`. -/
theorem HasL2Kernel.mul_left {K M : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} {k : X × X → ℂ} {m : X → ℂ}
    (hK : HasL2Kernel K k) (hM : ∀ g, (M g : X → ℂ) =ᵐ[μ] fun x ↦ m x * g x) :
    HasL2Kernel (M ∘L K) fun p ↦ m p.1 * k p := by
  intro f
  filter_upwards [hM (K f), hK f] with x hx hKx
  rw [ContinuousLinearMap.comp_apply, hx, hKx, ← integral_const_mul]
  simp only [mul_assoc]

omit [SigmaFinite μ] in
/-- **A multiplication operator before a kernel operator**: if `(M g)(y) = m(y) g(y)` and `K` has
the kernel `k`, then `K M` has the kernel `k(x, y) m(y)`. -/
theorem HasL2Kernel.comp_mul_right {K M : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} {k : X × X → ℂ}
    {m : X → ℂ} (hK : HasL2Kernel K k) (hM : ∀ g, (M g : X → ℂ) =ᵐ[μ] fun x ↦ m x * g x) :
    HasL2Kernel (K ∘L M) fun p ↦ k p * m p.2 := by
  intro f
  filter_upwards [hK (M f)] with x hKx
  rw [ContinuousLinearMap.comp_apply, hKx]
  refine integral_congr_ae ?_
  filter_upwards [hM f] with y hy
  rw [hy, mul_assoc]

omit [SigmaFinite μ] in
/-- A bounded measurable multiplier keeps a kernel square integrable. -/
theorem memLp_mul_left {k : X × X → ℂ} (hk : MemLp k 2 (μ.prod μ)) {m : X → ℂ}
    (hm : StronglyMeasurable m) {C : ℝ} (hC : ∀ x, ‖m x‖ ≤ C) :
    MemLp (fun p : X × X ↦ m p.1 * k p) 2 (μ.prod μ) := by
  refine memLp_two_of_lintegral_ne_top
    ((hm.comp_measurable measurable_fst).aestronglyMeasurable.mul hk.aestronglyMeasurable) ?_
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top
    (ENNReal.pow_ne_top (n := 2) (ENNReal.ofReal_ne_top (r := C)))
    (lintegral_enorm_sq_lt_top hk).ne) ?_
  rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top (n := 2) (ENNReal.ofReal_ne_top (r := C)))]
  refine lintegral_mono fun p ↦ ?_
  rw [enorm_mul, mul_pow]
  refine mul_le_mul_left (pow_le_pow_left' ?_ 2) _
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hC _)

/-- **The trace formula with multiplication operators**: for kernel operators `Kᵢ` with kernels
`kᵢ` and multiplication operators `Mᵢ` by bounded measurable `mᵢ`,
`Tr (M₀ K₀ M₁ K₁ ⋯ M_{n+1} K_{n+1}) = ∫ ∏ᵢ mᵢ(xᵢ) kᵢ(xᵢ, x_{i+1}) dμ^{n+2}(x)`. -/
theorem tsum_inner_list_prod_mul_apply_eq_integral {n : ℕ}
    (K M : Fin (n + 2) → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (k : Fin (n + 2) → X × X → ℂ)
    (m : Fin (n + 2) → X → ℂ) (hK : ∀ i, HasL2Kernel (K i) (k i))
    (hM : ∀ i g, (M i g : X → ℂ) =ᵐ[μ] fun x ↦ m i x * g x) (hk : ∀ i, MemLp (k i) 2 (μ.prod μ))
    (hks : ∀ i, StronglyMeasurable (k i)) (hm : ∀ i, StronglyMeasurable (m i)) {C : ℝ}
    (hC : ∀ i x, ‖m i x‖ ≤ C) {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 μ)) :
    ∑' j, ⟪b j, (List.ofFn fun i ↦ M i ∘L K i).prod (b j)⟫_ℂ =
      ∫ x, ∏ i, m i (x i) * k i (x i, x (finRotate (n + 2) i)) ∂(Measure.pi fun _ ↦ μ) :=
  tsum_inner_list_prod_apply_eq_integral_cyclicKernel (fun i ↦ M i ∘L K i)
    (fun i p ↦ m i p.1 * k i p) (fun i ↦ (hK i).mul_left (hM i))
    (fun i ↦ memLp_mul_left (hk i) (hm i) (hC i))
    (fun i ↦ ((hm i).comp_measurable measurable_fst).mul (hks i)) b

end MeasureTheory
