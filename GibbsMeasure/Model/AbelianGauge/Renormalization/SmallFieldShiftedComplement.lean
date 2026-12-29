/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LineTowerSmallFieldShift
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerLoweredComplement
public import GibbsMeasure.Model.AbelianGauge.TowerZeroFlux
public import GibbsMeasure.Mathlib.MeasureTheory.Integral.IndicatorExpInner

/-!
# The shifted complement of the small-field event

QED3.tex 31a47c5, proof of prop:interacting-complement, l.19157–19178: the real source shift
writes `L(ez) = e^{-v_η|z|²/2} μ̄(1_{(F_N \ 𝔊) + G_z} e^{⟨G_z, F⟩})`; "every photon coordinate
changes by at most `‖G_z‖ ≤ 1` under the shift. Thus the shifted complement is contained in
`F_N \ 𝔊⁻`. Cauchy–Schwarz, eq:interacting-small-field-tail, and Gaussian domination at `2G_z`"
give eq:interacting-real-complement.

* Weaker than the print, first: the real source shift identity (the event form of
  prop:external-shift, l.16943–16952) and `‖G_z‖² = v_η |z|²` (l.19158–19160) are not stated here;
  this file bounds the shifted-complement expectation by `√ϖ₀ e^{‖G‖²}`, from which the print's
  `√ϖ₀ e^{v_η|z|²/2}` is the factor `e^{-‖G_z‖²/2}` of the shift; the hypotheses are those of
  `zeroFlux_tower_complement_sub_one_le_printed` (weaker than the print as there).
* `lintegral_indicator_mul_exp_inner_le_sqrt`: for `‖G‖ ≤ 1`,
  `μ̄(1_{(F_N \ 𝔊) + G} e^{⟨G, F⟩}) ≤ √ϖ₀ e^{‖G‖²}`.

## References

* QED3.tex 31a47c5 prop:interacting-complement l.19067–19178, prop:interacting-zero-flux-domination
  l.14317–14328.
-/

@[expose] public section

noncomputable section

open MeasureTheory LatticeGauge LatticeGauge.Abelian CubicalCochain
open scoped RealInnerProductSpace

namespace AbelianGauge

variable {s : Type*} [DecidableEq s] [Fintype s] {L : ℕ} [NeZero L]

/-- **The shifted complement under the zero-flux law** (QED3.tex 31a47c5 l.19167–19176: "every
photon coordinate changes by at most `‖G_z‖ ≤ 1` under the shift. Thus the shifted complement is
contained in `F_N \ 𝔊⁻`. Cauchy–Schwarz, eq:interacting-small-field-tail, and Gaussian domination at
`2G_z` give" the bound). Weaker than the print, first: the expectation after the source shift, the
shift identity itself not stated; the hypotheses of `zeroFlux_tower_complement_sub_one_le_printed`.
For every curvature `G` with `‖G‖ ≤ 1`, under the relabelled zero-flux curvature law `μ̄`:
`∫ 1_{F - G ∉ 𝔊} e^{⟨G, F⟩} dμ̄(F) ≤ √ϖ₀ e^{‖G‖²}`, with
`ϖ₀ = 18 ℓ_*³ e^{-p_{0*}/2} + 6 ℓ_*³ e^{-(p_*-1)²/(2C₀²)}` (eq:interacting-complement-constants,
l.19053–19054), `ℓ_* = N`, `p_{0*} = v^{p₀}`, `p_* = p`. -/
theorem lintegral_indicator_mul_exp_inner_le_sqrt (hL : Odd L) (hL2 : 2 ≤ L) (k N : ℕ)
    [NeZero N] {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L))
    {σ : Fin 3 → Matrix s s ℂ} (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) {w : Fin 4 → ℝ}
    (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ1 : |ρ| < 1) (Mch : ℝ) {r : ℝ} (hr : 0 < r)
    {l : List (Fin 3)} (hl : l.Nodup) (hk : 2 + 1 < 2 + l.length)
    (hm : ∀ μ ∈ l, 2 ≤ towerSize L N k) {v : ℝ} (hv : 3 ≤ v) {p₀ : ℕ}
    (h28 : 28 ≤ p₀ * v ^ (p₀ - 1)) {C₀ : ℝ} (hC₀ : 1 ≤ C₀) {p : ℝ} (hp : 1 ≤ p)
    (G : EuclideanSpace ℝ (LatticePlaquette (Fin 3 → ZMod (towerSize L N k)) (Fin 3)))
    (hG : ‖G‖ ≤ 1) :
    ∫⁻ F, {F | F - G ∉ towerGood (Fin 3) L b k N
          (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀)
          (towerCurlScale L (Fin 3) k * p)}.indicator 1 F * ENNReal.ofReal (Real.exp ⟪G, F⟫)
        ∂(((zeroFluxLaw (m := fun _ : Fin 3 ↦ towerSize L N k) σ w ρ Mch r).map
          (fieldStrength (fun ν ↦ cubicProjHom (fun _ : Fin 3 ↦ towerSize L N k) (Pi.single ν 1))
            r 1)).map fun F ↦ plaquetteRelabel 2 (towerSize L N k) (WithLp.toLp 2 F)) ≤
      ENNReal.ofReal (√(18 * (N : ℝ) ^ 3 * Real.exp (-v ^ p₀ / 2) +
        6 * (N : ℝ) ^ 3 * Real.exp (-(p - 1) ^ 2 / (2 * C₀ ^ 2))) * Real.exp (‖G‖ ^ 2)) := by
  have hϖ0 : 0 ≤ 18 * (N : ℝ) ^ 3 * Real.exp (-v ^ p₀ / 2) +
      6 * (N : ℝ) ^ 3 * Real.exp (-(p - 1) ^ 2 / (2 * C₀ ^ 2)) := by positivity
  have hrel : Measurable fun F : CubicalCell (Fin 3 → ZMod (towerSize L N k)) (Fin 3) 2 → ℝ ↦
      plaquetteRelabel 2 (towerSize L N k) (WithLp.toLp 2 F) :=
    ((plaquetteRelabel 2 (towerSize L N k)).continuous.comp (PiLp.continuous_toLp 2 _)).measurable
  have hpre : MeasurableSet {F : EuclideanSpace ℝ
      (LatticePlaquette (Fin 3 → ZMod (towerSize L N k)) (Fin 3)) |
        F - G ∈ towerGood (Fin 3) L b k N
          (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀)
          (towerCurlScale L (Fin 3) k * p)} :=
    (isClosed_towerGood (ι := Fin 3) (L := L) b k N
      (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀)
      (towerCurlScale L (Fin 3) k * p)).measurableSet.preimage (continuous_sub_right G).measurable
  have hS : MeasurableSet {F : EuclideanSpace ℝ
      (LatticePlaquette (Fin 3 → ZMod (towerSize L N k)) (Fin 3)) |
        F - G ∉ towerGood (Fin 3) L b k N
          (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀)
          (towerCurlScale L (Fin 3) k * p)} :=
    (measurableSet_setOfPred.1 hpre).not.setOf
  have hsub : {F : EuclideanSpace ℝ
      (LatticePlaquette (Fin 3 → ZMod (towerSize L N k)) (Fin 3)) |
        F - G ∉ towerGood (Fin 3) L b k N
        (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀)
        (towerCurlScale L (Fin 3) k * p)} ⊆
      (towerGood (Fin 3) L b k N (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀ - 1)
        (towerCurlScale L (Fin 3) k * (p - 1)))ᶜ := by
    intro F hF
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff] at hF ⊢
    intro hF'
    have e : towerCurlScale L (Fin 3) k * (p - 1) =
        towerCurlScale L (Fin 3) k * p - towerCurlScale L (Fin 3) k := by ring
    rw [e] at hF'
    apply hF
    rw [sub_eq_add_neg]
    exact add_mem_towerGood_of_norm_le_one
      (q := fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀) b hL k N hF'
      (by rwa [norm_neg])
  have hE : (((zeroFluxLaw (m := fun _ : Fin 3 ↦ towerSize L N k) σ w ρ Mch r).map
      (fieldStrength (fun ν ↦ cubicProjHom (fun _ : Fin 3 ↦ towerSize L N k) (Pi.single ν 1))
        r 1)).map fun F ↦ plaquetteRelabel 2 (towerSize L N k) (WithLp.toLp 2 F))
      {F | F - G ∉ towerGood (Fin 3) L b k N
        (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀)
        (towerCurlScale L (Fin 3) k * p)} ≤
      ENNReal.ofReal (18 * (N : ℝ) ^ 3 * Real.exp (-v ^ p₀ / 2) +
        6 * (N : ℝ) ^ 3 * Real.exp (-(p - 1) ^ 2 / (2 * C₀ ^ 2))) := by
    refine (measure_mono hsub).trans ?_
    rw [Measure.map_apply hrel
      (isClosed_towerGood (ι := Fin 3) (L := L) b k N _ _).measurableSet.compl]
    exact zeroFlux_tower_complement_sub_one_le_printed hL hL2 k N b hσ hσσ hw hρ1 Mch hr hl hk hm
      hv h28 hC₀ hp
  have hproj : ‖(exactCurvatureSpace (Fin 3) (towerSize L N k)).starProjection ((2 : ℝ) • G)‖ ^ 2 /
      2 ≤ 2 * ‖G‖ ^ 2 := by
    have h1 := (exactCurvatureSpace (Fin 3) (towerSize L N k)).norm_starProjection_apply_le
      ((2 : ℝ) • G)
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h1
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 : (2 * ‖G‖) ^ 2 = 4 * ‖G‖ ^ 2 := by ring
    rw [h3] at h2
    linarith
  exact lintegral_indicator_mul_exp_inner_le _ hS G hϖ0 hE
    ((lintegral_exp_inner_map_zeroFluxLaw_le (m := towerSize L N k) hσ hσσ
      (fun i ↦ (hw i).ne') (hw 0).le (hw _).le hρ1 Mch hr hl hk hm ((2 : ℝ) • G)).trans
        (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hproj)))

end AbelianGauge
