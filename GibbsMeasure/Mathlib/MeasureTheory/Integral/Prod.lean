/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Inserting a function of orbit average one under an invariant integral

Let `T k : Ω → Ω`, `k ∈ K`, be a jointly measurable family of maps, each preserving a measure `P`,
and `ν` a probability measure on `K`. If `F` is constant along the family, `F (T k ω) = F ω`, and
the average of `g ≥ 0` along it is one at every point, `∫ g (T k ω) dν(k) = 1`, then `g` may be
inserted under the integral of `F`:

  `∫ g F dP = ∫ F dP`

(`MeasureTheory.lintegral_mul_eq_of_lintegral_comp_eq_one`,
`MeasureTheory.integral_smul_eq_of_integral_comp_eq_one`). Average the left side over `k ∼ ν`,
move `T k` from `P` onto the integrand, use `F ∘ T k = F`, and exchange the two integrals. The
Bochner form needs no integrability of `F`: by the `ℝ≥0∞` form applied to `‖F‖ₑ`, `g • F` is
integrable exactly when `F` is.

This is the Faddeev–Popov procedure of a gauge theory: `K` is a group of gauge transformations
with its Haar probability, `F` a gauge-invariant observable and `g` a gauge-fixing function whose
average over every gauge orbit is one. Only invariance and Fubini enter; no density on a quotient
and no ghost field.

`MeasureTheory.integral_mul_prod_mul`: `∫ f(z₁) f(z₂) f(z₃) d(μ ⊗ μ ⊗ μ) = (∫ f dμ)³`, by
`MeasureTheory.integral_prod_mul` twice (Mathlib has the two-factor case only).
-/

public section

open Function ENNReal

namespace MeasureTheory

variable {Ω K E : Type*} [MeasurableSpace Ω] [MeasurableSpace K] {P : Measure Ω} {ν : Measure K}

/-- **Insertion of a function of orbit average one** (`ℝ≥0∞` form). If each `T k` preserves `P`,
`F` is constant along the family and `∫⁻ k, g (T k ω) ∂ν = 1` at every `ω`, then
`∫⁻ g F dP = ∫⁻ F dP`. -/
theorem lintegral_mul_eq_of_lintegral_comp_eq_one [SFinite P] [IsProbabilityMeasure ν]
    {T : K → Ω → Ω} (hT : Measurable (uncurry T)) (hTP : ∀ k, MeasurePreserving (T k) P P)
    {F g : Ω → ℝ≥0∞} (hF : AEMeasurable F P) (hg : Measurable g)
    (hFT : ∀ k ω, F (T k ω) = F ω) (hg₁ : ∀ ω, ∫⁻ k, g (T k ω) ∂ν = 1) :
    ∫⁻ ω, g ω * F ω ∂P = ∫⁻ ω, F ω ∂P := by
  have hcomp (k : K) : ∫⁻ ω, g (T k ω) * F ω ∂P = ∫⁻ ω, g ω * F ω ∂P := by
    have hm : AEMeasurable (fun ω ↦ g ω * F ω) (P.map (T k)) := by
      rw [(hTP k).map_eq]; exact hg.aemeasurable.mul hF
    rw [← (hTP k).map_eq, lintegral_map' hm (hTP k).measurable.aemeasurable, (hTP k).map_eq]
    simp_rw [hFT]
  calc ∫⁻ ω, g ω * F ω ∂P = ∫⁻ _k, ∫⁻ ω, g ω * F ω ∂P ∂ν := by
        rw [lintegral_const, measure_univ, mul_one]
    _ = ∫⁻ k, ∫⁻ ω, g (T k ω) * F ω ∂P ∂ν := lintegral_congr fun k ↦ (hcomp k).symm
    _ = ∫⁻ ω, ∫⁻ k, g (T k ω) * F ω ∂ν ∂P :=
        lintegral_lintegral_swap ((hg.comp hT).aemeasurable.mul hF.comp_snd)
    _ = ∫⁻ ω, F ω ∂P := lintegral_congr fun ω ↦ by
        rw [lintegral_mul_const (f := fun k ↦ g (T k ω)) _ (hg.comp hT.of_uncurry_right), hg₁,
          one_mul]

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Insertion of a function of orbit average one** (Bochner form). If each `T k` preserves `P`,
`F` is constant along the family, `g ≥ 0` and `∫ k, g (T k ω) ∂ν = 1` at every `ω`, then
`∫ g • F dP = ∫ F dP`. No integrability of `F` is assumed: `g • F` and `F` are integrable together.
-/
theorem integral_smul_eq_of_integral_comp_eq_one [SFinite P] [IsProbabilityMeasure ν]
    {T : K → Ω → Ω} (hT : Measurable (uncurry T)) (hTP : ∀ k, MeasurePreserving (T k) P P)
    {F : Ω → E} {g : Ω → ℝ} (hF : AEStronglyMeasurable F P) (hg : Measurable g)
    (hg₀ : ∀ ω, 0 ≤ g ω) (hFT : ∀ k ω, F (T k ω) = F ω) (hg₁ : ∀ ω, ∫ k, g (T k ω) ∂ν = 1) :
    ∫ ω, g ω • F ω ∂P = ∫ ω, F ω ∂P := by
  have hgT (ω : Ω) : Integrable (fun k ↦ g (T k ω)) ν :=
    Integrable.of_integral_ne_zero (by rw [hg₁]; exact one_ne_zero)
  have hnorm : ∫⁻ ω, ‖g ω • F ω‖ₑ ∂P = ∫⁻ ω, ‖F ω‖ₑ ∂P := by
    simp_rw [enorm_smul, Real.enorm_of_nonneg (hg₀ _)]
    refine lintegral_mul_eq_of_lintegral_comp_eq_one (ν := ν) hT hTP hF.enorm
      (ENNReal.measurable_ofReal.comp hg) (fun k ω ↦ by rw [hFT]) fun ω ↦ ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hgT ω) (ae_of_all _ fun k ↦ hg₀ _), hg₁,
      ENNReal.ofReal_one]
  by_cases hFi : Integrable F P
  swap
  · rw [integral_undef hFi, integral_undef fun hi ↦ hFi ⟨hF, ?_⟩]
    rw [HasFiniteIntegral, ← hnorm]
    exact hi.2
  have hint : Integrable (uncurry fun k ω ↦ g (T k ω) • F ω) (ν.prod P) := by
    refine (integrable_prod_iff' ((hg.comp hT).aestronglyMeasurable.smul hF.comp_snd)).2
      ⟨ae_of_all _ fun ω ↦ (hgT ω).smul_const (F ω), ?_⟩
    have h : (fun ω ↦ ∫ k, ‖g (T k ω) • F ω‖ ∂ν) = fun ω ↦ ‖F ω‖ := funext fun ω ↦ by
      simp_rw [norm_smul, Real.norm_of_nonneg (hg₀ _), integral_mul_const, hg₁, one_mul]
    exact h ▸ hFi.norm
  have hcomp (k : K) : ∫ ω, g (T k ω) • F ω ∂P = ∫ ω, g ω • F ω ∂P := by
    have hm : AEStronglyMeasurable (fun ω ↦ g ω • F ω) (P.map (T k)) := by
      rw [(hTP k).map_eq]; exact hg.aestronglyMeasurable.smul hF
    rw [← (hTP k).map_eq, integral_map (hTP k).measurable.aemeasurable hm, (hTP k).map_eq]
    simp_rw [hFT]
  calc ∫ ω, g ω • F ω ∂P = ∫ _k, ∫ ω, g ω • F ω ∂P ∂ν := by
        rw [integral_const, probReal_univ, one_smul]
    _ = ∫ k, ∫ ω, g (T k ω) • F ω ∂P ∂ν := integral_congr_ae (ae_of_all _ fun k ↦ (hcomp k).symm)
    _ = ∫ ω, ∫ k, g (T k ω) • F ω ∂ν ∂P := integral_integral_swap hint
    _ = ∫ ω, F ω ∂P := by simp_rw [integral_smul_const, hg₁, one_smul]

/-- `∫ f(z₁) f(z₂) f(z₃) d(μ ⊗ μ ⊗ μ) = (∫ f dμ)³`. -/
theorem integral_mul_prod_mul {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [SFinite μ] (f : α → ℝ) :
    ∫ z : α × α × α, f z.1 * (f z.2.1 * f z.2.2) ∂(μ.prod (μ.prod μ)) = (∫ x, f x ∂μ) ^ 3 := by
  refine (integral_prod_mul f fun w : α × α ↦ f w.1 * f w.2).trans ?_
  rw [integral_prod_mul f f]
  ring

end MeasureTheory
