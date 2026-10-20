/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.GaugeTransform
public import GibbsMeasure.Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Gauge fixing by a normalised function of covariant contour variables

Let a gauge field on a finite graph be distributed by the product prior `ν^L` of a probability
`ν` on `G` invariant under left and right multiplication (the Haar probability of a compact
group). Fix roots `R`, and at every non-root `x` a contour variable `W x U ∈ G` that transforms
under the gauge transformations equal to `1` on `R` by the frame at `x` alone,
`W x (u • U) = W x U * (u x)⁻¹`: the transport from a root to `x` along a path, or an average of
such transports by a mean with `M({u Uⱼ v}) = u M({Uⱼ}) v`. Let `f ≥ 0` be a gauge-fixing function
on `G` with `z = ∫ f dν ≠ 0`.

**Normalisation.** `z⁻¹ ∫ f (W * h) dν(h) = z⁻¹ ∫ f dν = 1` for every `W ∈ G`, by left invariance
(`MeasureTheory.integral_mul_left_eq_self`; with `W * h⁻¹` in place of `W * h` it is
`MeasureTheory.integral_div_left_eq_self`).

**Gauge-fixed form** (`LatticeGauge.integral_prod_smul_eq_integral`). For every observable `F`
invariant under the gauge transformations equal to `1` on `R`,

  `∫ (∏_{x ∉ R} z⁻¹ f (W x U)) • F(U) dν^L(U) = ∫ F dν^L`.

The same holds for `F ≥ 0` with values in `ℝ≥0∞`, with no measurability beyond `AEMeasurable`
(`LatticeGauge.lintegral_prod_mul_eq_lintegral`). The product averages to one over every orbit
of the group `G^{S}` acting by `k ↦ k⁻¹` off `R`, because the contour variables at different sites
move independently, each by a Haar-distributed right factor; the identity is then
`MeasureTheory.integral_smul_eq_of_integral_comp_eq_one`
(`MeasureTheory.lintegral_mul_eq_of_lintegral_comp_eq_one` in the `ℝ≥0∞` form). This
is the Faddeev–Popov procedure of a lattice renormalization transformation with exponential gauge
fixing (`f (U) = exp (-(1 - re tr U) / α)` times a small-field indicator, the roots the sites of
the coarse lattice); no ghost field and no Jacobian enter.
-/

@[expose] public section

open MeasureTheory Function
open scoped ENNReal

namespace LatticeGauge

variable {L S G E : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  [Fintype L] [Fintype S] [DecidableEq S] (src tgt : L → S)
  (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Gauge fixing by a normalised function of covariant contour variables.** Let `W x`, for
`x ∉ R`, transform under the gauge transformations equal to `1` on `R` by
`W x (u • U) = W x U * (u x)⁻¹`, and let `f ≥ 0` have `z = ∫ f dν ≠ 0`. Then inserting
`∏_{x ∉ R} f (W x U) / z` under the integral of a gauge-invariant `F` does not change it. -/
theorem integral_prod_smul_eq_integral (R : Finset S) (W : S → (L → G) → G)
    (hWm : ∀ x, Measurable (W x))
    (hW : ∀ u : S → G, (∀ r ∈ R, u r = 1) → ∀ x ∉ R, ∀ U,
      W x (gaugeTransform src tgt u U) = W x U * (u x)⁻¹)
    {f : G → ℝ} (hf : Measurable f) (hf₀ : ∀ g, 0 ≤ f g) (hz : ∫ g, f g ∂ν ≠ 0)
    {F : (L → G) → E} (hF : AEStronglyMeasurable F (Measure.pi fun _ : L ↦ ν))
    (hFu : ∀ u : S → G, (∀ r ∈ R, u r = 1) → ∀ U, F (gaugeTransform src tgt u U) = F U) :
    ∫ U, (∏ x ∈ Rᶜ, f (W x U) / ∫ g, f g ∂ν) • F U ∂(Measure.pi fun _ : L ↦ ν) =
      ∫ U, F U ∂(Measure.pi fun _ : L ↦ ν) := by
  set z := ∫ g, f g ∂ν
  -- the gauge transformation `k⁻¹` off the roots
  let κ : (S → G) → S → G := fun k s ↦ if s ∈ R then 1 else (k s)⁻¹
  have hκR (k : S → G) : ∀ r ∈ R, κ k r = 1 := fun r hr ↦ ite_eq_left hr
  have hκ (s : S) : Measurable fun k : S → G ↦ κ k s := by
    by_cases hs : s ∈ R
    · simp only [κ, hs, ite_true]; exact measurable_const
    · simp only [κ, hs, ite_false]; exact (measurable_pi_apply s).inv
  have hT : Measurable (uncurry fun (k : S → G) (U : L → G) ↦ gaugeTransform src tgt (κ k) U) :=
    measurable_pi_iff.2 fun l ↦ (((hκ _).comp measurable_fst).mul
      ((measurable_pi_apply l).comp measurable_snd)).mul ((hκ _).comp measurable_fst).inv
  refine integral_smul_eq_of_integral_comp_eq_one (ν := Measure.pi fun _ : S ↦ ν) hT
    (fun k ↦ measurePreserving_gaugeTransform src tgt ν (κ k)) hF
    (Finset.measurable_prod _ fun x _ ↦ (hf.comp (hWm x)).div_const z)
    (fun U ↦ Finset.prod_nonneg fun x _ ↦ div_nonneg (hf₀ _) (integral_nonneg hf₀))
    (fun k U ↦ hFu _ (hκR k) U) fun U ↦ ?_
  have hz₁ (x : S) : ∫ h, f (W x U * h) / z ∂ν = 1 := by
    rw [integral_div, integral_mul_left_eq_self (fun h ↦ f h) (W x U), div_self hz]
  calc ∫ k, ∏ x ∈ Rᶜ, f (W x (gaugeTransform src tgt (κ k) U)) / z ∂(Measure.pi fun _ ↦ ν)
      = ∫ k, ∏ x, (if x ∈ R then 1 else f (W x U * k x) / z) ∂(Measure.pi fun _ ↦ ν) := by
        congr 1; ext k
        rw [← Finset.prod_mul_prod_compl R, Finset.prod_congr rfl (fun x hx ↦ ite_eq_left hx),
          Finset.prod_const_one, one_mul]
        refine Finset.prod_congr rfl fun x hx ↦ ?_
        have hx' : x ∉ R := Finset.mem_compl.1 hx
        rw [ite_eq_right hx', hW _ (hκR k) x hx', show κ k x = (k x)⁻¹ from ite_eq_right hx',
          inv_inv]
    _ = ∏ x, ∫ h, (if x ∈ R then 1 else f (W x U * h) / z) ∂ν :=
        integral_fintype_prod_eq_prod fun x h ↦ if x ∈ R then 1 else f (W x U * h) / z
    _ = 1 := Finset.prod_eq_one fun x _ ↦ by
        by_cases hx : x ∈ R
        · simp [hx]
        · simp only [hx, ite_false]; exact hz₁ x

/-- **Gauge fixing by a normalised function of covariant contour variables** (`ℝ≥0∞` form): for
`F ≥ 0` invariant under the gauge transformations equal to `1` on `R`, inserting
`∏_{x ∉ R} f (W x U) / z` does not change `∫⁻ F dν^L`. -/
theorem lintegral_prod_mul_eq_lintegral (R : Finset S) (W : S → (L → G) → G)
    (hWm : ∀ x, Measurable (W x))
    (hW : ∀ u : S → G, (∀ r ∈ R, u r = 1) → ∀ x ∉ R, ∀ U,
      W x (gaugeTransform src tgt u U) = W x U * (u x)⁻¹)
    {f : G → ℝ} (hf : Measurable f) (hf₀ : ∀ g, 0 ≤ f g) (hz : ∫ g, f g ∂ν ≠ 0)
    {F : (L → G) → ℝ≥0∞} (hF : AEMeasurable F (Measure.pi fun _ : L ↦ ν))
    (hFu : ∀ u : S → G, (∀ r ∈ R, u r = 1) → ∀ U, F (gaugeTransform src tgt u U) = F U) :
    ∫⁻ U, ENNReal.ofReal (∏ x ∈ Rᶜ, f (W x U) / ∫ g, f g ∂ν) * F U
        ∂(Measure.pi fun _ : L ↦ ν) = ∫⁻ U, F U ∂(Measure.pi fun _ : L ↦ ν) := by
  set z := ∫ g, f g ∂ν
  let κ : (S → G) → S → G := fun k s ↦ if s ∈ R then 1 else (k s)⁻¹
  have hκR (k : S → G) : ∀ r ∈ R, κ k r = 1 := fun r hr ↦ ite_eq_left hr
  have hκ (s : S) : Measurable fun k : S → G ↦ κ k s := by
    by_cases hs : s ∈ R
    · simp only [κ, hs, ite_true]; exact measurable_const
    · simp only [κ, hs, ite_false]; exact (measurable_pi_apply s).inv
  have hT : Measurable (uncurry fun (k : S → G) (U : L → G) ↦ gaugeTransform src tgt (κ k) U) :=
    measurable_pi_iff.2 fun l ↦ (((hκ _).comp measurable_fst).mul
      ((measurable_pi_apply l).comp measurable_snd)).mul ((hκ _).comp measurable_fst).inv
  have hgm : Measurable fun U ↦ ∏ x ∈ Rᶜ, f (W x U) / z :=
    Finset.measurable_prod _ fun x _ ↦ (hf.comp (hWm x)).div_const z
  refine lintegral_mul_eq_of_lintegral_comp_eq_one (ν := Measure.pi fun _ : S ↦ ν) hT
    (fun k ↦ measurePreserving_gaugeTransform src tgt ν (κ k)) hF
    (ENNReal.measurable_ofReal.comp hgm) (fun k U ↦ hFu _ (hκR k) U) fun U ↦ ?_
  have hz₁ (x : S) : ∫ h, f (W x U * h) / z ∂ν = 1 := by
    rw [integral_div, integral_mul_left_eq_self (fun h ↦ f h) (W x U), div_self hz]
  have hone : ∫ k, ∏ x ∈ Rᶜ, f (W x (gaugeTransform src tgt (κ k) U)) / z
      ∂(Measure.pi fun _ : S ↦ ν) = 1 := by
    calc ∫ k, ∏ x ∈ Rᶜ, f (W x (gaugeTransform src tgt (κ k) U)) / z ∂(Measure.pi fun _ ↦ ν)
        = ∫ k, ∏ x, (if x ∈ R then 1 else f (W x U * k x) / z) ∂(Measure.pi fun _ ↦ ν) := by
          congr 1; ext k
          rw [← Finset.prod_mul_prod_compl R, Finset.prod_congr rfl (fun x hx ↦ ite_eq_left hx),
            Finset.prod_const_one, one_mul]
          refine Finset.prod_congr rfl fun x hx ↦ ?_
          have hx' : x ∉ R := Finset.mem_compl.1 hx
          rw [ite_eq_right hx', hW _ (hκR k) x hx', show κ k x = (k x)⁻¹ from ite_eq_right hx',
            inv_inv]
      _ = ∏ x, ∫ h, (if x ∈ R then 1 else f (W x U * h) / z) ∂ν :=
          integral_fintype_prod_eq_prod fun x h ↦ if x ∈ R then 1 else f (W x U * h) / z
      _ = 1 := Finset.prod_eq_one fun x _ ↦ by
          by_cases hx : x ∈ R
          · simp [hx]
          · simp only [hx, ite_false]; exact hz₁ x
  have hnn (k : S → G) : 0 ≤ ∏ x ∈ Rᶜ, f (W x (gaugeTransform src tgt (κ k) U)) / z :=
    Finset.prod_nonneg fun x _ ↦ div_nonneg (hf₀ _) (integral_nonneg hf₀)
  have hint : Integrable (fun k ↦ ∏ x ∈ Rᶜ, f (W x (gaugeTransform src tgt (κ k) U)) / z)
      (Measure.pi fun _ : S ↦ ν) :=
    Integrable.of_integral_ne_zero (by rw [hone]; exact one_ne_zero)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn), hone, ENNReal.ofReal_one]

end LatticeGauge
