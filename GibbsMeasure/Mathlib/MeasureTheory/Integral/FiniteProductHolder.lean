/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# Hölder for a finite product, and splitting an integral along an event

* `MeasureTheory.integral_prod_sq_le_prod_integral_pow`: for `N = #s` real functions,
  `∫ ∏ᵢ fᵢ² ≤ ∏ᵢ (∫ fᵢ^{2N})^{1/N}` (Hölder with `N` factors at the exponent `2N`, from
  `ENNReal.lintegral_prod_norm_pow_le`).
* `MeasureTheory.abs_integral_le_abs_setIntegral_add`: for an event `S` and `G ∈ L²` on a finite
  measure, `|∫ G| ≤ |∫_S G| + μ(Sᶜ)^{1/2} (∫ G²)^{1/2}` (Cauchy–Schwarz on the complement).

Together they bound an expectation of a product of `N` observables by its part on `S` plus
`μ(Sᶜ)^{1/2} ∏ᵢ ‖fᵢ‖_{2N}`, the flux-sector split of [VT] Proposition 5.1.

## References

* [VT] *Volume transfer and component cumulants for lattice QED in three dimensions*
  (`QED3/Submanuscripts/Volume transfer (VT1)/VTM1.tex`), Proposition 5.1, L1046–1073.

## Searches

Mathlib `d13f23b7`: `ENNReal.lintegral_prod_norm_pow_le` (lower integrals) and
`integral_mul_le_Lp_mul_Lq_of_nonneg` (two factors); no Bochner form with `N` factors.
-/

@[expose] public section

open Finset MeasureTheory
open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} {m : MeasurableSpace α} {μ : Measure α}

/-- **Hölder with `N` factors at the exponent `2N`**: `∫ ∏ᵢ fᵢ² ≤ ∏ᵢ (∫ fᵢ^{2N})^{1/N}`,
`N = #s`. -/
theorem integral_prod_sq_le_prod_integral_pow {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, AEMeasurable (f i) μ)
    (hint : ∀ i ∈ s, Integrable (fun x ↦ f i x ^ (2 * #s)) μ) :
    ∫ x, (∏ i ∈ s, f i x ^ 2) ∂μ ≤ ∏ i ∈ s, (∫ x, f i x ^ (2 * #s) ∂μ) ^ (1 / (#s : ℝ)) := by
  set N := #s with hN
  have hN0 : N ≠ 0 := (Finset.card_pos.2 hs).ne'
  have hNR : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN0
  have hpow : ∀ y : ℝ, y ^ (2 * N) = (y ^ 2) ^ N := fun y ↦ pow_mul y 2 N
  have hnn : ∀ y : ℝ, 0 ≤ y ^ (2 * N) := fun y ↦ by rw [hpow]; positivity
  have hH := ENNReal.lintegral_prod_norm_pow_le (μ := μ) s
    (f := fun i x ↦ ENNReal.ofReal (f i x ^ (2 * N)))
    (fun i hi ↦ ((hf i hi).pow_const _).ennreal_ofReal) (p := fun _ ↦ 1 / (N : ℝ))
    (by rw [sum_const, nsmul_eq_mul, ← hN]; field_simp) (fun _ _ ↦ by positivity)
  -- the integrand on the left
  have hleft : ∀ x, ∏ i ∈ s, ENNReal.ofReal (f i x ^ (2 * N)) ^ (1 / (N : ℝ)) =
      ENNReal.ofReal (∏ i ∈ s, f i x ^ 2) := by
    intro x
    rw [ENNReal.ofReal_prod_of_nonneg fun i _ ↦ sq_nonneg _]
    refine prod_congr rfl fun i _ ↦ ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (hnn _) (by positivity), hpow, one_div,
      Real.pow_rpow_inv_natCast (sq_nonneg _) hN0]
  simp only [hleft] at hH
  -- the factors on the right
  have hright : ∀ i ∈ s, (∫⁻ x, ENNReal.ofReal (f i x ^ (2 * N)) ∂μ) ^ (1 / (N : ℝ)) =
      ENNReal.ofReal ((∫ x, f i x ^ (2 * N) ∂μ) ^ (1 / (N : ℝ))) := by
    intro i hi
    rw [← ofReal_integral_eq_lintegral_ofReal (hint i hi)
      (Filter.Eventually.of_forall fun x ↦ hnn _),
      ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun x ↦ hnn _) (by positivity)]
  rw [prod_congr rfl hright, ← ENNReal.ofReal_prod_of_nonneg fun i _ ↦
    Real.rpow_nonneg (integral_nonneg fun x ↦ hnn _) _] at hH
  have hmeas : AEStronglyMeasurable (fun x ↦ ∏ i ∈ s, f i x ^ 2) μ :=
    (Finset.aemeasurable_fun_prod s fun i hi ↦ (hf i hi).pow_const 2).aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x ↦
    prod_nonneg fun i _ ↦ sq_nonneg _) hmeas]
  calc (∫⁻ x, ENNReal.ofReal (∏ i ∈ s, f i x ^ 2) ∂μ).toReal
      ≤ (ENNReal.ofReal (∏ i ∈ s, (∫ x, f i x ^ (2 * N) ∂μ) ^ (1 / (N : ℝ)))).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hH
    _ = ∏ i ∈ s, (∫ x, f i x ^ (2 * N) ∂μ) ^ (1 / (N : ℝ)) :=
        ENNReal.toReal_ofReal (prod_nonneg fun i _ ↦
          Real.rpow_nonneg (integral_nonneg fun x ↦ hnn _) _)

/-- **Splitting an integral along an event**: on a finite measure, for `G ∈ L²`,
`|∫ G| ≤ |∫_S G| + μ(Sᶜ)^{1/2} (∫ G²)^{1/2}`. -/
theorem abs_integral_le_abs_setIntegral_add [IsFiniteMeasure μ] {S : Set α} (hS : MeasurableSet S)
    {G : α → ℝ} (hG : MemLp G 2 μ) :
    |∫ x, G x ∂μ| ≤ |∫ x in S, G x ∂μ| +
      μ.real Sᶜ ^ (1 / 2 : ℝ) * (∫ x, G x ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  have hGi : Integrable G μ := hG.integrable one_le_two
  rw [← integral_add_compl hS hGi]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  have h1 : |∫ x in Sᶜ, G x ∂μ| ≤ ∫ x, Sᶜ.indicator 1 x * |G x| ∂μ := by
    refine (abs_integral_le_integral_abs).trans (le_of_eq ?_)
    rw [← integral_indicator hS.compl]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Sᶜ
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx]
  have hind : MemLp (Sᶜ.indicator (1 : α → ℝ)) (ENNReal.ofReal 2) μ :=
    memLp_indicator_const _ hS.compl.nullMeasurableSet 1 (Or.inr (measure_ne_top μ _))
  have habs : MemLp (fun x ↦ |G x|) (ENNReal.ofReal 2) μ := by
    rw [ENNReal.ofReal_ofNat]
    exact hG.abs
  have h2 := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
    (Filter.Eventually.of_forall fun x ↦ abs_nonneg (G x)) hind habs
  have h3 : ∫ x, Sᶜ.indicator (fun _ ↦ (1 : ℝ)) x ^ (2 : ℝ) ∂μ = μ.real Sᶜ := by
    rw [← integral_indicator_one hS.compl]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Sᶜ
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx]
  have h4 : ∫ x, |G x| ^ (2 : ℝ) ∂μ = ∫ x, G x ^ 2 ∂μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only
    rw [Real.rpow_two, sq_abs]
  rw [h3, h4] at h2
  refine h1.trans (le_of_eq_of_le ?_ h2)
  rfl

end MeasureTheory
