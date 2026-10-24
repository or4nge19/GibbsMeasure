/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.ProbePlacement
public import GibbsMeasure.Model.AbelianGauge.ZeroFluxWick

/-!
# The probe observables of the zero-flux field strength

The periodized probe curvature of `ProbePlacement`, the image on the torus `∏ᵢ ℤ/mᵢ` of the
covering plaquette cochain `(f^η)_{[η]} = d â` of a smooth two-form `β` of bounded support
(`Finsupp.mapDomain` along `RandomField.torusCell`), paired with the zero-flux field strength
`F` (T09, `lintegral_exp_pairing_map_zeroFluxLaw_le`), is the probe observable
`X = ⟨d â, F⟩ = F♯(f^η)` of [RRM1] `eq:cells-observable`.

## Main results

* `norm_toLp_sq_eq_normSq`: a finitely supported cochain on a finite set has Euclidean norm
  `‖g‖² = ∑ g²` (`RandomField.normSq`).
* `normSq_probeCurvature`: when the torus of sides `η mᵢ` is wider than the support,
  `2 (r + 2η) < η mᵢ`, the periodized curvature has the norm `v_η = latticeVariance η β`.
* `hasSubgaussianMGF_pairing_probeCurvature` (**the Gaussian bound of the probe observable**):
  under the hypotheses of T09, `X` has a sub-Gaussian moment-generating function with the probe
  variance `v_η` as parameter: `E e^{t X} ≤ e^{v_η t² / 2}` (the parameter `‖P_{F_N} g‖²` of T09
  is at most `‖g‖² = v_η`).
* `integral_prod_pow_mul_scaledHermite_sub_pairing_probeCurvature_eq_centeredMixedDeriv`
  (**[RRM1] `eq:external-Wick-product` for the probe observables**): the finite-cell Wick product
  identity of `ZeroFluxWick` for the probes of a family `β_c` of placed two-forms.

## References

* [RRM1] *Reference response* (`QED3/Submanuscripts/Reference response (RR1)/RRM1.tex`), §2
  (`eq:cells-observable`) and Proposition 3.2 (`eq:external-Wick-product`, lines 1472–1517).
* [TP] *Terminal measure and pressure*, `eq:interacting-zero-flux-Gaussian`: T09.

## Searches

`ZeroFluxWick.lean` proves the identity for arbitrary torus plaquette cochains and
`hasSubgaussianMGF_pairing_map_zeroFluxLaw` with the parameter `‖P_{F_N} g‖²`; Mathlib has
`Submodule.norm_starProjection_apply_le` and `EuclideanSpace.norm_sq_eq`; no statement relating
the probe cochains to the zero-flux law (searched `probe`, `latticeVariance` in `GibbsMeasure/`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory CubicalCochain
open scoped NNReal ContDiff

namespace AbelianGauge

theorem norm_toLp_sq_eq_normSq {S : Type*} [Fintype S] (g : S →₀ ℝ) :
    ‖(WithLp.toLp 2 ⇑g : EuclideanSpace ℝ S)‖ ^ 2 = RandomField.normSq g := by
  rw [EuclideanSpace.norm_sq_eq, RandomField.normSq, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  simp [Real.norm_eq_abs, sq_abs]

variable {m : Fin 3 → ℕ}

/-- **The norm of the periodized probe curvature is the probe variance** when the torus is wider
than the support. -/
theorem normSq_probeCurvature {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν)) {z : ProbeSpace} {r : ℝ}
    (hsupp : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) {η : ℝ} (hη : 0 < η)
    (hfit : ∀ i, 2 * (r + η + η) < η * m i)
    (h : (Function.support (plaquetteSample η (probeTest η β))).Finite) :
    RandomField.normSq ((Finsupp.ofSupportFinite _ h).mapDomain
        (RandomField.torusCell (cubicProjHom m) 2)) = latticeVariance η β := by
  have hs : ∀ μ ν y, probeTest η β μ ν y ≠ 0 → ‖y - z‖ ≤ r + η := fun μ ν y hy ↦ by
    by_contra hc
    exact hy (probeTest_eq_zero_of_far hsupp hη.le μ ν (lt_of_not_ge hc))
  rw [normSq_mapDomain_plaquetteSample hs hη hfit h, ← tsum_coboundary_probeSource_sq hβ hsupp hη,
    coboundary_probeSource hη.ne' fun μ ν ↦ (hβ μ ν).continuous]

variable [∀ i, NeZero (m i)] {r : ℝ} {s : Type*} [Fintype s] [DecidableEq s]

/-- **The probe observable is sub-Gaussian with the probe variance** ([RRM1] §3, the Gaussian
bound behind the normal ordering): under the hypotheses of T09
(`lintegral_exp_pairing_map_zeroFluxLaw_le`) and when the torus of sides `η mᵢ` is wider than the
support of the probe, `X = ⟨d â, F⟩` has `E e^{t X} ≤ e^{v_η t² / 2}`. -/
theorem hasSubgaussianMGF_pairing_probeCurvature {σ : Fin 3 → Matrix s s ℂ}
    (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) {w : Fin 4 → ℝ}
    (hw : ∀ i, w i ≠ 0) (hw0 : 0 ≤ w 0) (hwl : 0 ≤ w (Fin.last 3)) {ρ : ℝ}
    (hρ : |ρ| < 1) (M : ℝ) (hr : 0 < r) {l : List (Fin 3)} (hl : l.Nodup)
    (hk : 3 < 2 + l.length) (hm : ∀ μ ∈ l, 2 ≤ m μ) {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν)) {z : ProbeSpace} {R : ℝ}
    (hsupp : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ R) {η : ℝ} (hη : 0 < η)
    (hfit : ∀ i, 2 * (R + η + η) < η * m i)
    (h : (Function.support (plaquetteSample η (probeTest η β))).Finite) :
    HasSubgaussianMGF (RandomField.pairing ((Finsupp.ofSupportFinite _ h).mapDomain
        (RandomField.torusCell (cubicProjHom m) 2))) (latticeVariance η β).toNNReal
      ((zeroFluxLaw σ w ρ M r).map
        (fieldStrength (fun ν ↦ cubicProjHom m (Pi.single ν 1)) r 1)) := by
  set g := (Finsupp.ofSupportFinite _ h).mapDomain (RandomField.torusCell (cubicProjHom m) 2)
  refine (hasSubgaussianMGF_pairing_map_zeroFluxLaw (n := 2) hσ hσσ hw hw0 hwl hρ M hr hl hk
    hm g).mono ?_
  have hv : RandomField.normSq g = latticeVariance η β := normSq_probeCurvature hβ hsupp hη hfit h
  rw [← NNReal.coe_le_coe, NNReal.coe_pow, coe_nnnorm,
    Real.coe_toNNReal _ (hv ▸ RandomField.normSq_nonneg g), ← hv, ← norm_toLp_sq_eq_normSq]
  exact pow_le_pow_left₀ (norm_nonneg _) (Submodule.norm_starProjection_apply_le _ _) 2

/-- **The finite-cell Wick product identity for the probe observables** ([RRM1] Proposition 3.2,
`eq:external-Wick-product`): for distinct placed two-forms `β c` with finitely supported plaquette
samples, the sources `X_c = ⟨d â_c, F⟩` of the zero-flux field strength satisfy the Wick product
identity of `integral_prod_pow_mul_scaledHermite_sub_pairing_map_zeroFluxLaw_eq_centeredMixedDeriv`.
-/
theorem integral_prod_pow_mul_scaledHermite_sub_pairing_probeCurvature_eq_centeredMixedDeriv
    {σ : Fin 3 → Matrix s s ℂ} (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) {w : Fin 4 → ℝ}
    (hw : ∀ i, w i ≠ 0) (hw0 : 0 ≤ w 0) (hwl : 0 ≤ w (Fin.last 3)) {ρ : ℝ}
    (hρ : |ρ| < 1) (M : ℝ) (hr : 0 < r) {l : List (Fin 3)} (hl : l.Nodup)
    (hk : 3 < 2 + l.length) (hm : ∀ μ ∈ l, 2 ≤ m μ) {ι : Type*} [DecidableEq ι] {η : ℝ}
    (β : ι → Fin 3 → Fin 3 → ProbeSpace → ℝ)
    (h : ∀ c, (Function.support (plaquetteSample η (probeTest η (β c)))).Finite) (p : ℕ)
    (v q c₀ : ℝ) (L : List ι) (hL : L.Nodup) :
    ∫ F, ∏ c ∈ L.toFinset, (q ^ p * scaledHermite p v (RandomField.pairing
        ((Finsupp.ofSupportFinite _ (h c)).mapDomain (RandomField.torusCell (cubicProjHom m) 2))
          F) - c₀)
        ∂(zeroFluxLaw σ w ρ M r).map
          (fieldStrength (fun ν ↦ cubicProjHom m (Pi.single ν 1)) r 1) =
      centeredMixedDeriv p c₀ L (fun z ↦
        Real.exp (-v * (∑ c ∈ L.toFinset, (q * z c) ^ 2) / 2) *
          ∫ F, Real.exp (∑ c ∈ L.toFinset, q * z c * RandomField.pairing
              ((Finsupp.ofSupportFinite _ (h c)).mapDomain
                (RandomField.torusCell (cubicProjHom m) 2)) F)
            ∂(zeroFluxLaw σ w ρ M r).map
              (fieldStrength (fun ν ↦ cubicProjHom m (Pi.single ν 1)) r 1)) :=
  integral_prod_pow_mul_scaledHermite_sub_pairing_map_zeroFluxLaw_eq_centeredMixedDeriv (n := 2)
    hσ hσσ hw hw0 hwl hρ M hr hl hk hm
    (fun c ↦ (Finsupp.ofSupportFinite _ (h c)).mapDomain
      (RandomField.torusCell (cubicProjHom m) 2)) p v q c₀ L hL

end AbelianGauge
