/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.ZeroFluxGaussianDomination
public import GibbsMeasure.Mathlib.Probability.Moments.HermiteExpMoment

/-!
# Wick products of the zero-flux field strength

The zero-flux law `zeroFluxLaw σ w ρ M r` of the photon–chamber-fermion law on the rectangular
torus is a probability measure, and its Gaussian bound (T09,
`lintegral_exp_pairing_map_zeroFluxLaw_le`) makes every pairing `⟨g, F⟩` of the field strength
with a plaquette cochain `g` sub-Gaussian. The finite-cell Wick product identity for sub-Gaussian
sources (`integral_prod_pow_mul_scaledHermite_sub_eq_centeredMixedDeriv_of_hasSubgaussianMGF`)
therefore holds for finitely many such pairings.

## Main statements

* `isProbabilityMeasure_zeroFluxLaw`: the normalization of `zeroFluxLaw` is exact, since the
  zero-flux partition function is positive (`shiftedPartition_zeroFlux_zero_ne_zero`) and finite
  (`shiftedPartition_zeroFlux_lt_top`).
* `hasSubgaussianMGF_pairing_map_zeroFluxLaw`: `⟨g, F⟩` has a sub-Gaussian moment-generating
  function with parameter `‖P_{F_N} g‖²` under the zero-flux field-strength law (T09 at `t • g`,
  `ProbabilityTheory.HasSubgaussianMGF.of_lintegral_exp_mul_le`).
* `integral_prod_pow_mul_scaledHermite_sub_pairing_map_zeroFluxLaw_eq_centeredMixedDeriv`:
  **[RRM1] `eq:external-Wick-product`** for the sources `X_i = ⟨g_i, F⟩`, under exactly the
  hypotheses of T09.

On the three-dimensional torus `zeroFluxLaw` is the normalized harmonic-average law `E^av` of
[RRM1] (`integral_zeroFluxLaw_eq_div_harmonicAverage`). The identification of the generating
function `z ↦ e^{-v ∑ᵢ (q zᵢ)²/2} E[e^{∑ᵢ q zᵢ Xᵢ}]` with `Φ̊(e z)`
([RRM1] `eq:external-generating-cells`) is not made here.

## References

* [RRM1] *Reference response*, Proposition 3.2, `eq:external-Wick-product`
  (QED3/Submanuscripts/Reference response (RR1)/RRM1.tex, lines 1472--1517).
* [TP] *Terminal measure and pressure*, `eq:interacting-zero-flux-Gaussian`: T09,
  `lintegral_exp_pairing_map_zeroFluxLaw_le`.

## Searches

`grep -rn "zeroFluxLaw" GibbsMeasure`: no probability or finiteness statement for `zeroFluxLaw`
(only `isProbabilityMeasure` of `chamberLaw` in `ChamberLaw.lean` and `zeroFluxLaw_eq_cond`);
`grep -rln HasSubgaussianMGF GibbsMeasure`: only the docstring of
`GibbsMeasure.Mathlib.MeasureTheory.Integral.ExponentialMoment`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory CubicalCochain
open scoped NNReal

namespace AbelianGauge

variable {n : ℕ} {m : Fin (n + 1) → ℕ} [∀ i, NeZero (m i)] {r : ℝ}
  {s : Type*} [Fintype s] [DecidableEq s]

/-- **The zero-flux law is a probability measure**: its normalization by the zero-flux partition
function `Z₀` is exact, since `0 < Z₀ < ∞`. -/
theorem isProbabilityMeasure_zeroFluxLaw {σ : Fin (n + 1) → Matrix s s ℂ}
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) {w : Fin (n + 2) → ℝ}
    (hw : ∀ i, w i ≠ 0) {ρ : ℝ} (hρ : ρ ^ 2 ≠ 1) (M : ℝ) (hr : 0 < r) :
    IsProbabilityMeasure (zeroFluxLaw (m := m) σ w ρ M r) := by
  have hZ0 := shiftedPartition_zeroFlux_zero_ne_zero (m := m) hσσ hw hρ M hr
  have hZt := (shiftedPartition_zeroFlux_lt_top (m := m) σ w ρ M hr 0).ne
  constructor
  rw [zeroFluxLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  simp_rw [ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos hZ0 hZt), div_eq_mul_inv]
  rw [lintegral_mul_const' _ _
      (ENNReal.inv_ne_top.2 (by simpa using ENNReal.toReal_pos hZ0 hZt)),
    ENNReal.ofReal_toReal hZt, ← div_eq_mul_inv]
  convert ENNReal.div_self hZ0 hZt using 2
  simp only [RandomField.shiftedPartition, Pi.zero_apply, add_zero, div_eq_mul_inv]

/-- **The zero-flux pairings are sub-Gaussian** ([TP] `eq:interacting-zero-flux-Gaussian`): under
the hypotheses of `lintegral_exp_pairing_map_zeroFluxLaw_le`, the pairing `⟨g, F⟩` of the
zero-flux field strength with a plaquette cochain `g` has a sub-Gaussian moment-generating
function with parameter `‖P_{F_N} g‖²`. -/
theorem hasSubgaussianMGF_pairing_map_zeroFluxLaw
    {σ : Fin (n + 1) → Matrix s s ℂ} (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) {w : Fin (n + 2) → ℝ}
    (hw : ∀ i, w i ≠ 0) (hw0 : 0 ≤ w 0) (hwl : 0 ≤ w (Fin.last (n + 1))) {ρ : ℝ}
    (hρ : |ρ| < 1) (M : ℝ) (hr : 0 < r) {l : List (Fin (n + 1))} (hl : l.Nodup)
    (hk : n + 1 < 2 + l.length) (hm : ∀ μ ∈ l, 2 ≤ m μ)
    (g : CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 2 →₀ ℝ) :
    HasSubgaussianMGF (RandomField.pairing g)
      (‖(exactCurvatures m).starProjection (WithLp.toLp 2 ⇑g)‖₊ ^ 2)
      ((zeroFluxLaw σ w ρ M r).map
        (fieldStrength (fun ν ↦ cubicProjHom m (Pi.single ν 1)) r 1)) := by
  refine HasSubgaussianMGF.of_lintegral_exp_mul_le
    (RandomField.measurable_pairing g).aemeasurable fun t ↦ ?_
  have h := lintegral_exp_pairing_map_zeroFluxLaw_le hσ hσσ hw hw0 hwl hρ M hr hl hk hm (t • g)
  simp only [RandomField.pairing_smul_left] at h
  refine h.trans (le_of_eq ?_)
  congr 2
  rw [Finsupp.coe_smul, WithLp.toLp_smul, map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  push_cast
  ring

/-- **Finite-cell Wick product identity for the zero-flux field strength** ([RRM1,
Proposition 3.2, `eq:external-Wick-product`, lines 1472--1517]): under the hypotheses of
`lintegral_exp_pairing_map_zeroFluxLaw_le`, for distinct sources `X_i = ⟨g_i, F⟩` given by
plaquette cochains `g_i`, the expectation of `∏ᵢ (qᵖ Hₚ(X_i; v) - c)` under the zero-flux
field-strength law is the mixed centred derivative `∏ᵢ (∂_{z_i}ᵖ - c)` at `z = 0` of
`z ↦ e^{-v ∑ᵢ (q z_i)² / 2} E[e^{∑ᵢ q z_i X_i}]`. -/
theorem integral_prod_pow_mul_scaledHermite_sub_pairing_map_zeroFluxLaw_eq_centeredMixedDeriv
    {σ : Fin (n + 1) → Matrix s s ℂ} (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) {w : Fin (n + 2) → ℝ}
    (hw : ∀ i, w i ≠ 0) (hw0 : 0 ≤ w 0) (hwl : 0 ≤ w (Fin.last (n + 1))) {ρ : ℝ}
    (hρ : |ρ| < 1) (M : ℝ) (hr : 0 < r) {l : List (Fin (n + 1))} (hl : l.Nodup)
    (hk : n + 1 < 2 + l.length) (hm : ∀ μ ∈ l, 2 ≤ m μ) {ι : Type*} [DecidableEq ι]
    (g : ι → CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 2 →₀ ℝ) (p : ℕ) (v q c : ℝ)
    (L : List ι) (hL : L.Nodup) :
    ∫ F, ∏ i ∈ L.toFinset, (q ^ p * scaledHermite p v (RandomField.pairing (g i) F) - c)
        ∂(zeroFluxLaw σ w ρ M r).map
          (fieldStrength (fun ν ↦ cubicProjHom m (Pi.single ν 1)) r 1) =
      centeredMixedDeriv p c L (fun z ↦
        Real.exp (-v * (∑ i ∈ L.toFinset, (q * z i) ^ 2) / 2) *
          ∫ F, Real.exp (∑ i ∈ L.toFinset, q * z i * RandomField.pairing (g i) F)
            ∂(zeroFluxLaw σ w ρ M r).map
              (fieldStrength (fun ν ↦ cubicProjHom m (Pi.single ν 1)) r 1)) := by
  have hρ2 : ρ ^ 2 ≠ 1 := by
    intro h
    have := abs_lt.1 hρ
    nlinarith
  have := isProbabilityMeasure_zeroFluxLaw (m := m) hσσ hw hρ2 M hr
  simpa only [mul_one] using
    integral_prod_pow_mul_scaledHermite_sub_eq_centeredMixedDeriv_of_hasSubgaussianMGF
      (X := fun i ↦ RandomField.pairing (g i))
      (fun i ↦ hasSubgaussianMGF_pairing_map_zeroFluxLaw hσ hσσ hw hw0 hwl hρ M hr hl hk hm
        (g i)) p v q c (G := fun _ ↦ 1) aestronglyMeasurable_const (K := 1)
      (fun _ ↦ by simp) L hL

end AbelianGauge
