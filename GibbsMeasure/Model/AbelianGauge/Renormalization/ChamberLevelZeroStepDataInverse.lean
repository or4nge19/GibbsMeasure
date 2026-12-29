/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelZeroExactStep
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelZeroStepCovariance
public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroScaledCorrectionWitness

/-!
# The invertibility and the covariance of the level-zero step at its data

QED3.tex 31a47c5 eq:level-zero-covariance (l.7730–7732): `F_0 = D_A + μ + b_L J P_L J*`,
`Γ_0 = F_0⁻¹`, `δZ_0(A) = det F_0 ≠ 0`, asserted at level zero; the print rests it on the fine
inverse of the walk expansion (the local inverses l.7250–7266 of prop:small-connection-inverse,
l.7164; the parametrix l.7344–7359, "The finite-dimensional operator `F_y(A)` is therefore
invertible", with `M ≥ 108 π C_V a'`, l.7354) and, at level zero, on eq:local-level-zero-families
(l.7764–7768, "At `s = 1` these are the exact operators"). The step's pairs are those of
prop:rgnl-finite-locality (`R̃_0^- × 𝔛_0`, l.11580–11582). These are the premises `hF` and `hΓ₀`
of the exact step at level zero
(`stepTransform_chamberLevelZeroDensity_eq_chamberInputDensity_levelZero_of_det`).

* `AbelianGauge.levelZeroStepPair_fst_add_snd_eq`: at the data of the step, the pair `ζ₀` at
  which `Γ_0` is read sums to the background `B` of the block integration.
* `AbelianGauge.exists_levelZeroCovariance_one_eq_inv_and_isUnit_det_levelZero_stepData`: `hΓ₀`
  and `hF` at the step data on `R̃_0^- × 𝔛_0`, in the frame of the level-zero unit theorem
  (existential constants after `(ρ, L)`).
* `stepTransform_chamberLevelZeroDensity_eq_chamberInputDensity_levelZero_of_det_quotient` (in
  `AbelianGauge`): the exact step at level zero without the premise `hF`, which follows from `hD`
  (a REDUCTION on `hD`, `hΓ₀`, `hFb` and the constants).

The coercivity of the level-zero operator on the carrier
(`AffineSignedPerm.mul_sum_norm_sq_le_re_levelZeroDirac`) is at the free field; at the complex
background of the step the invertibility is that of the unit theorem near local pure gauges.

## References

* QED3.tex 31a47c5: l.7164, l.7210–7223, l.7250–7266, l.7344–7359, l.7730–7732, l.7764–7768,
  l.11580–11582, l.12702–12706, l.12819–12825.
-/

@[expose] public section

noncomputable section

open Finset Matrix MeasureTheory ExteriorAlgebra
open LatticeGauge LatticeGauge.Abelian AffineSignedPerm

namespace AbelianGauge

open Extraction Polymer SimpleGraph EuclideanSpace CubicalCell

section LevelZeroStepData

/-- **The pair of the level-zero activities sums to the background of the block integration**
(QED3.tex 31a47c5 l.12746, `B = A + 𝒞` with `A = 𝒜'_L`; eq:rg-connection-scaling l.10444–10454 at
`k = 0`): at the data of the exact step at level zero — the background `B` (`hB`), the outgoing
pair `ζ = (H_1^ph A', 𝒞')` (`hζ`) and the pair `ζ₀ = (ζ_L.1 + A_χ, ζ_L.2)` at which the
level-zero activities and the covariance are read (`hζ₀`) — `ζ₀.1 + ζ₀.2 = B`. -/
theorem levelZeroStepPair_fst_add_snd_eq (L : ℕ) [NeZero L] {M K' : ℕ} [NeZero M] [NeZero K']
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (A' : LatticeLink (Fin 3 → ZMod (M * K')) (Fin 3) → ℝ)
    (C' : LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ)
    (h : L ^ 0 * (L * (M * K')) = L ^ (0 + 1) * (M * K'))
    (hT' : L * L ^ 0 * (M * K') = L ^ (0 + 1) * (M * K'))
    (B : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)
    (hB : B = (((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (0 + 1) (M * K') h A' +
      (connectionScale L (L ^ 0) (M * K') (C', 0)).1 + chamberSeamField (L ^ 0 * (L * (M * K'))) αχ)
    (ζ : (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ))
    (hζ : ζ = (chamberPhotonField L (0 + 1) (M * K') hT' A', C'))
    (ζ₀ : (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ))
    (hζ₀ : ζ₀ = ((connectionScale L (L ^ 0) (M * K') ζ).1 + fun l ↦
      ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K'))) αχ
        (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), (connectionScale L (L ^ 0) (M * K') ζ).2)) :
    ζ₀.1 + ζ₀.2 = B := by
  subst hζ₀ hζ hB
  exact (add_right_comm _ _ _).trans
    (connectionScale_fst_add_snd_add_chamberSeamField_levelZero L (M * K') hT' h αχ A' C')

/-- **`hΓ₀` and `hF` at the step data of the level-zero step** (QED3.tex 31a47c5
eq:level-zero-covariance l.7730–7732, `Γ_0 = F_0⁻¹` and `det F_0 ≠ 0`; eq:local-level-zero-families
l.7764–7768 at `s = 1`; the step's pairs `R̃_0^- × 𝔛_0`, prop:rgnl-finite-locality
l.11580–11582). WEAKER THAN THE PRINT, said first: the constants `G₀, C_V, C_C` are existential
after `(ρ, L)` (the maxima of those of
`exists_levelZeroCovariance_one_eq_inv_terminalFineMaps_splitGaugeDomain` and
`exists_isUnit_levelZeroCovariance_one_splitGaugeDomain`; the print fixes its constants in
prop:small-connection-inverse l.7164 and in the parametrix l.7354), with that frame's hypotheses
on the cube side (`L ∣ M`, `M/L` odd, `4L < M`, `3M + L ≤ L M`, `3M/2 + 3L + 2 ≤ L M`,
`2⁵ C_C G₀ ≤ M`), on the thresholds `θ₀`, `θ₁` and on the charge; the mass is `μ ≥ 0`. A THEOREM
in that frame: at every pair `ζ₀ ∈ R̃_0^- × 𝔛_0` and every background `B = ζ₀.1 + ζ₀.2` (at the
data of the step, `levelZeroStepPair_fst_add_snd_eq`), the covariance `Γ_0(1)` at `ζ₀` (the
`L`-blocks, the phases at depth one, `b_L = 1/L`, the cube side `M`) is `F⁻¹` for the block
integration's operator `F = terminalFineMaps (D_0(B) + μ) 𝒜 𝒜♯ (1/L)` (the premise `hΓ₀` of
the exact step at level zero at `β = ⌊·/L⌋`, `ℓ = L`, `τ = τ₁`), and `det F` is a unit (its
premise `hF`). -/
theorem exists_levelZeroCovariance_one_eq_inv_and_isUnit_det_levelZero_stepData (ρ : ℝ)
    (hρ : 0 < ρ) (L : ℕ) [NeZero L] (hL : Odd L) :
    ∃ G₀, 0 ≤ G₀ ∧ ∃ CV, 0 ≤ CV ∧ ∃ CC, 0 ≤ CC ∧
      ∀ (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ), Γ.IsHermitian → Γ * Γ = 1 →
        (∀ μ, Γ * chamberGamma μ * Γ = -chamberGamma μ) →
      ∀ (M K' : ℕ) [NeZero M] [NeZero K'] (h₀ : L ^ 0 * (L * (M * K')) = L * (M * K')) (μ : ℝ),
      0 ≤ μ → L ∣ M → Odd (M / L) → 4 * L < M →
      3 * M + L ≤ L * M → 3 * (M : ℝ) / 2 + 3 * L + 2 ≤ L * M → (2 : ℝ) ^ 5 * CC * G₀ ≤ M →
      ∀ (q ε θ θ₀ θ₁ : ℝ), 0 < q → 1 < contourRadius₁ q ε → q ^ (-3 / 4 + ε) ≤ θ₀ →
      q ^ (-3 / 4 + ε) + q ^ (-1 + 2 * ε) + q ^ (-3 / 4 + 4 * ε) / 4 ≤ θ₁ →
      2 * q * (3 * L * θ₁) ≤ 1 → CV * (q * (3 * L * (θ₀ + 2 * θ₁))) * G₀ ≤ 1 / 2 →
      ∀ ζ₀ : (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ),
      ζ₀ ∈ splitGaugeDomain (L ^ 0) (L * (M * K')) M ((L : ℝ) * M) θ
          ((1 - q ^ ε) * connectionThreshold q ε 1) ((1 - q ^ ε) * connectionThreshold q ε 2)
          ((1 - q ^ ε) * connectionThreshold q ε 3) (connectionThreshold q ε 1)
          (connectionThreshold q ε 2) (connectionThreshold q ε 3) ×ˢ
          differenceDomain (L ^ 0) (q ^ (-1 + 2 * ε)) (q ^ (-1 + 3 * ε)) →
      ∀ B : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ, ζ₀.1 + ζ₀.2 = B →
      levelZeroCovariance chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
          (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L
          (μ + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) Γ (1 / (L : ℝ)) (L ^ 0 * M)
          (expLinkC q fun c ↦ (ζ₀.1 + ζ₀.2) (LatticeLink.equivCubicalCell.symm c))
          (expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1
            ZMod.torusLift) fun c ↦ (ζ₀.1 + ζ₀.2) (LatticeLink.equivCubicalCell.symm c))
          (cubeNeighbours (ι := Fin 3) (N := L * K')) 1 =
        (ChamberDirac.terminalFineMaps
          (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * (M * K')))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q B) i + (μ : ℂ) • 1)
          (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
            (fun v : ChamberSite (L ^ 0 * (L * (M * K'))) ↦
              torusBlockIndex L (M * K') (siteCast h₀ v.1))
            fun v ↦ chamberBlockPhase L 0 (M * K') q B (siteCast h₀ v.1))
          (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
            (fun v : ChamberSite (L ^ 0 * (L * (M * K'))) ↦
              torusBlockIndex L (M * K') (siteCast h₀ v.1))
            fun v ↦ chamberBlockPhase L 0 (M * K') q B (siteCast h₀ v.1)) (1 / (L : ℝ)))⁻¹ ∧
      IsUnit (ChamberDirac.terminalFineMaps
          (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * (M * K')))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q B) i + (μ : ℂ) • 1)
          (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
            (fun v : ChamberSite (L ^ 0 * (L * (M * K'))) ↦
              torusBlockIndex L (M * K') (siteCast h₀ v.1))
            fun v ↦ chamberBlockPhase L 0 (M * K') q B (siteCast h₀ v.1))
          (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
            (fun v : ChamberSite (L ^ 0 * (L * (M * K'))) ↦
              torusBlockIndex L (M * K') (siteCast h₀ v.1))
            fun v ↦ chamberBlockPhase L 0 (M * K') q B (siteCast h₀ v.1)) (1 / (L : ℝ))).det := by
  have hbL : (0 : ℝ) < 1 / (L : ℝ) := one_div_pos.2 (Nat.cast_pos.2 (NeZero.pos L))
  obtain ⟨G₁, hG₁, CV₁, hCV₁, CC₁, hCC₁, H₁⟩ :=
    exists_levelZeroCovariance_one_eq_inv_terminalFineMaps_splitGaugeDomain ρ hρ L hL hbL
  obtain ⟨G₂, hG₂, CV₂, hCV₂, CC₂, hCC₂, H₂⟩ :=
    exists_isUnit_levelZeroCovariance_one_splitGaugeDomain ![6, 6 * √2, 6 * √2, 6] ρ hρ
      standardWeights_pos L hL hbL
  refine ⟨max G₁ G₂, le_max_of_le_left hG₁, max CV₁ CV₂, le_max_of_le_left hCV₁, max CC₁ CC₂,
    le_max_of_le_left hCC₁, fun Γ hΓ hΓΓ hanti M K' _ _ h₀ μ hμ hdvd hodd h4L h3ML hRM hM2 q ε θ
    θ₀ θ₁ hq hr₁ hθ₀n hθ₁n hqθ hsmall ζ₀ hζ₀ B hB ↦ ?_⟩
  subst hB
  have h2 : (0 : ℝ) ≤ 2 ^ 5 := by positivity
  have hθ₀ : 0 ≤ θ₀ := (Real.rpow_pos_of_pos hq _).le.trans hθ₀n
  have hθ₁ : 0 ≤ θ₁ := le_trans (add_nonneg (add_nonneg (Real.rpow_pos_of_pos hq _).le
    (Real.rpow_pos_of_pos hq _).le) (div_nonneg (Real.rpow_pos_of_pos hq _).le (by norm_num))) hθ₁n
  have hδ : 0 ≤ q * (3 * L * (θ₀ + 2 * θ₁)) :=
    mul_nonneg hq.le (mul_nonneg (by positivity) (by linarith))
  have hM₁ : (2 : ℝ) ^ 5 * CC₁ * G₁ ≤ M :=
    (mul_le_mul (mul_le_mul_of_nonneg_left (le_max_left CC₁ CC₂) h2) (le_max_left G₁ G₂) hG₁
      (mul_nonneg h2 (le_max_of_le_left hCC₁))).trans hM2
  have hM₂ : (2 : ℝ) ^ 5 * CC₂ * G₂ ≤ M :=
    (mul_le_mul (mul_le_mul_of_nonneg_left (le_max_right CC₁ CC₂) h2) (le_max_right G₁ G₂) hG₂
      (mul_nonneg h2 (le_max_of_le_left hCC₁))).trans hM2
  have hs₁ : CV₁ * (q * (3 * L * (θ₀ + 2 * θ₁))) * G₁ ≤ 1 / 2 :=
    (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left CV₁ CV₂) hδ) (le_max_left G₁ G₂) hG₁
      (mul_nonneg (le_max_of_le_left hCV₁) hδ)).trans hsmall
  have hs₂ : CV₂ * (q * (3 * L * (θ₀ + 2 * θ₁))) * G₂ ≤ 1 / 2 :=
    (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right CV₁ CV₂) hδ) (le_max_right G₁ G₂) hG₂
      (mul_nonneg (le_max_of_le_left hCV₁) hδ)).trans hsmall
  have hE := H₁ Γ hΓ hΓΓ hanti M K' h₀ μ hμ hdvd hodd h4L h3ML hRM hM₁ q ε θ θ₀ θ₁ hq hr₁ hθ₀n
    hθ₁n hqθ hs₁ ζ₀ hζ₀
  have hU := H₂ Γ hΓ hΓΓ hanti M K' μ hμ hdvd hodd h4L h3ML hRM hM₂ q ε θ θ₀ θ₁ hq hr₁ hθ₀n
    hθ₁n hqθ hs₂ ζ₀ hζ₀
  rw [hE] at hU
  exact ⟨hE, (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.isUnit_nonsing_inv_iff.1 hU)⟩

end LevelZeroStepData

section LevelZeroExactStepOfQuotient

variable {L M K' : ℕ} [NeZero L] [NeZero M] [NeZero K']

/-- **The exact step at level zero without the invertibility premise, a REDUCTION** (QED3.tex
31a47c5 eq:rgnl-exact-step l.12702–12706 at `k = 0`, with l.12730–12738 and
eq:rgnl-external-scalar-map l.12659–12663; proof l.12819–12841). PREMISES, named first: `hD` (the
determinant quotient `det F_0(B) / det F_0(A_χ) = exp(∑_X δE^det(X; ζ_L) + ∑_X E^det(X, ζ_L.2))`,
l.12819–12825; at `E^d_0 = chamberDeterminantTerm ρ L M K' 0 μ q α_χ` the conclusion of
`exists_chargeCeiling_levelZero_det_div_det_eq_exp_sum_determinantShift_connectionScale` in its
frame); `hΓ₀` (`Γ_0(1) = F⁻¹`, l.7732; at the step data on `R̃_0^- × 𝔛_0`,
`exists_levelZeroCovariance_one_eq_inv_and_isUnit_det_levelZero_stepData`); `hFb`
(eq:rgnl-F-bound l.11822–11824 at `k = 0`); the constants `κ ≥ 7κ₀ + 7`, `0 ≤ e_F`,
`c_S e_F^{1/4-5ε_F} ≤ 1`. WEAKER THAN THE PRINT, said first: those premises; `L ∣ M`, which
follows from the print's standing `M = L^m` (l.6072, l.7210, l.10243); the output density is the
carrier's `chamberInputDensity` (normalised at the boundary character); `ε^{v,+}` is the exact
value `L³(ε^v + δε_0^0)`. The premise `hF` of
`stepTransform_chamberLevelZeroDensity_eq_chamberInputDensity_levelZero_of_det` is not asked: the
quotient in `hD` is an exponential, which is not zero, so `det F_0(B) ≠ 0` (the print asserts it,
l.7730–7732). STATEMENT: that of
`stepTransform_chamberLevelZeroDensity_eq_chamberInputDensity_levelZero_of_det`. -/
theorem stepTransform_chamberLevelZeroDensity_eq_chamberInputDensity_levelZero_of_det_quotient
    (hL : 1 < L) (hLo : Odd L) (hLM : L ∣ M) {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (q α : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (εv m : ℂ)
    (𝔓 : Finset (Fin 3 → ZMod (L * K')) →
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) → ℂ)
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((Fin 3 → ZMod (M * K')) × (Fin 2 ⊕ Fin 2))]
    {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ)
    [Fact (0 < p₀)]
    (A' : LatticeLink (Fin 3 → ZMod (M * K')) (Fin 3) → ℝ)
    (C' : LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ)
    (h₀ : L ^ 0 * (L * (M * K')) = L * (M * K')) (h₁ : L * (M * K') = L ^ 0 * (L * (M * K')))
    (h₂ : towerSize L (M * K') 1 = L ^ 0 * (L * (M * K')))
    (h : L ^ 0 * (L * (M * K')) = L ^ (0 + 1) * (M * K'))
    (hT' : L * L ^ 0 * (M * K') = L ^ (0 + 1) * (M * K'))
    (e : L * L ^ 0 * (M * K') = L ^ 0 * (L * (M * K')))
    (B : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)
    (hB : B = (((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (0 + 1) (M * K') h A' +
      (connectionScale L (L ^ 0) (M * K') (C', 0)).1 + chamberSeamField (L ^ 0 * (L * (M * K'))) αχ)
    (Ed : Finset (Fin 3 → ZMod (L * K')) →
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) → ℂ)
    (ζ : (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ))
    (hζ : ζ = (chamberPhotonField L (0 + 1) (M * K') hT' A', C'))
    (hD : (ChamberDirac.terminalFineMaps
      (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * (M * K')))) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q B) i + (μ : ℂ) • 1)
      (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
        (fun v : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ torusBlockIndex L (M * K') (siteCast h₀
            v.1))
        fun v ↦ chamberBlockPhase L 0 (M * K') q B (siteCast h₀ v.1))
      (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
        (fun v : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ torusBlockIndex L (M * K') (siteCast h₀
            v.1))
        fun v ↦ chamberBlockPhase L 0 (M * K') q B (siteCast h₀ v.1))
      (1 / (L : ℝ))).det /
      (ChamberDirac.terminalFineMaps
        (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * (M * K')))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q (chamberSeamField (L ^ 0 * (L * (M * K'))) αχ)) i
              +
            (μ : ℂ) • 1)
        (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ torusBlockIndex L (M * K') (siteCast h₀
              v.1))
          fun v ↦ chamberBlockPhase L 0 (M * K') q (chamberSeamField (L ^ 0 * (L * (M * K'))) αχ)
            (siteCast h₀ v.1))
        (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ torusBlockIndex L (M * K') (siteCast h₀
              v.1))
          fun v ↦ chamberBlockPhase L 0 (M * K') q (chamberSeamField (L ^ 0 * (L * (M * K'))) αχ)
            (siteCast h₀ v.1))
        (1 / (L : ℝ))).det =
      Complex.exp (∑ X ∈ connectedPolymers (L * K'),
          determinantShift Ed X (connectionScale L (L ^ 0) (M * K') ζ) +
        ∑ X ∈ connectedPolymers (L * K'),
          externalDeterminant Ed X (connectionScale L (L ^ 0) (M * K') ζ).2))
    {Bt : Type*} [DecidableEq Bt] (β : (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) → Bt) (ℓ : ℕ)
    [NeZero ℓ] (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
    (τ : (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
    {𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))}
    (h𝒳 : ∀ X, X ∈ 𝒳 ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected)
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (ζ₀ : (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ))
    (hζ₀ : ζ₀ = ((connectionScale L (L ^ 0) (M * K') ζ).1 + fun l ↦
      ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K'))) αχ
        (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), (connectionScale L (L ^ 0) (M * K') ζ).2))
    (Fm : Matrix (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) (ChamberSite (L ^ 0 * (L
        * (M * K'))) × (Fin 2 ⊕ Fin 2)) ℂ)
    (hFm : Fm =
      ChamberDirac.terminalFineMaps
        (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * (M * K')))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q B) i + (μ : ℂ) • 1)
        (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ torusBlockIndex L (M * K') (siteCast h₀
              v.1))
          fun v ↦ chamberBlockPhase L 0 (M * K') q B (siteCast h₀ v.1))
        (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ torusBlockIndex L (M * K') (siteCast h₀
              v.1))
          fun v ↦ chamberBlockPhase L 0 (M * K') q B (siteCast h₀ v.1))
        (1 / (L : ℝ)))
    (hΓ₀ : levelZeroCovariance chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
      (ZMod.torusCast (L ^ 0 * (L * (M * K')))) β ℓ
      (μ + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) Γ (1 / (L : ℝ)) (L ^ 0 * M)
      (expLinkC q fun c ↦ (ζ₀.1 + ζ₀.2) (LatticeLink.equivCubicalCell.symm c))
      (expPhaseC q τ fun c ↦ (ζ₀.1 + ζ₀.2) (LatticeLink.equivCubicalCell.symm c)) cubeNeighbours
      (1 : (Fin 3 → ZMod (L * K')) → ℂ) = Fm⁻¹)
    {κ eF εF : ℝ}
    (hFb : ∀ Y ∈ 𝒳,
      ∀ z : (∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
        Set.Icc (-p₀) p₀),
      weightedCoeffNorm (((Pi.basisFun ℂ ((ChamberSite (L ^ 0 * (L * (M * K'))) ×
          (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).prod (Pi.basisFun ℂ (ActivityLeg (L ^ 0 * (L * (M * K')))
            (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))).reindex toLex)
        (fun g ↦ Sum.elim (fun _ ↦ Real.sqrt 48) wl (ofLex g))
        (levelZeroFiniteActivity chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (ZMod.torusCast (L ^ 0 * (L * (M * K')))) β ℓ μ Γ (1 / (L : ℝ)) τ q α L m
          (weakenedBasisFluctuation (L ^ 0) L M (L * K') M K' 0 bE fun c ↦ (z c : ℝ)) 𝒳 ζ₀ Y) ≤
        36 * sizeConst ^ 2 * count₀ ^ 2 * eF ^ (1 / 4 - 5 * εF) *
          Real.exp (-(κ - 2 * decay₀ - 2) * size (L * K') Y))
    (hκ : 7 * decay₀ + 7 ≤ κ) (he : 0 ≤ eF)
    (hcS : 10 ^ 5 * sizeConst ^ 5 * count₀ ^ 5 * Real.exp (6 * κ) * eF ^ (1 / 4 - 5 * εF) ≤ 1)
    (h2ℓ : 2 * ℓ ≤ L ^ 0 * M) (hβ : IsTorusBlocks ℓ β)
    (lblk : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') →
      Fin 3 → ZMod (L * K'))
    (hlblk : ∀ Υ, ∃ x ∈ sliceBasisSites L (M * K') Υ, cubeIndex M (L * K') x = lblk Υ)
    (φ : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
      (((Fin 3 → ZMod (M * K')) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ))
    (hφ : φ =
      ((L : ℂ)⁻¹ • pairMap (ChamberDirac.terminalFieldMaps
        (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * (M * K')))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q B) i + (μ : ℂ) • 1)
        (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ torusBlockIndex L (M * K') (siteCast h₀
              v.1))
          fun v ↦ chamberBlockPhase L 0 (M * K') q B (siteCast h₀ v.1))
        (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ torusBlockIndex L (M * K') (siteCast h₀
              v.1))
          fun v ↦ chamberBlockPhase L 0 (M * K') q B (siteCast h₀ v.1))
        (1 / (L : ℝ)))ᵀ
        (ChamberDirac.terminalFieldMaps
        (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * (M * K')))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q B) i + (μ : ℂ) • 1)ᵀ
        (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ torusBlockIndex L (M * K') (siteCast h₀
              v.1))
          fun v ↦ (chamberBlockPhase L 0 (M * K') q B (siteCast h₀ v.1))⁻¹)
        (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ torusBlockIndex L (M * K') (siteCast h₀
              v.1))
          fun v ↦ (chamberBlockPhase L 0 (M * K') q B (siteCast h₀ v.1))⁻¹)
        (1 / (L : ℝ)))ᵀ))
    (u : WeightedEven (Pi.basisFun ℂ (((Fin 3 → ZMod (M * K')) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1)
    (hu : WeightedEven.val _ 1 u = ExteriorAlgebra.map φ (gaussianForm (((48 : ℂ)⁻¹ * m) •
      (1 : Matrix (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) (ChamberSite (L ^ 0 * (L
          * (M * K'))) × (Fin 2 ⊕ Fin 2)) ℂ))))
    (Ψ : Finset (Fin 3 → ZMod (L * K')) →
      WeightedEven (Pi.basisFun ℂ (((Fin 3 → ZMod (M * K')) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1)
    (hΨ : ∀ X ∈ connectedPolymers (L * K'), WeightedEven.val _ 1 (Ψ X) =
      ExteriorAlgebra.map (φ ∘ₗ pairMap
        (evalMatrix (1 : Matrix (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) _ ℂ)
          (Matrix.holderQuotient (s := (Fin 2 ⊕ Fin 2))
            (fun y : HolderPair (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) ↦ y.1.1)
            (fun y ↦ y.1.2) (fun y ↦ (max (ZMod.torusSupDist y.1.1.1 y.1.2.1 : ℝ) 1) ^ α)
            (fun y ↦ pairTransport q (ζ₀.1 + ζ₀.2) y.1.1.1 y.1.2.1)))
        (evalMatrix (1 : Matrix (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) _ ℂ)
          (Matrix.holderQuotient (s := (Fin 2 ⊕ Fin 2))
            (fun y : HolderPair (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) ↦ y.1.1)
            (fun y ↦ y.1.2) (fun y ↦ (max (ZMod.torusSupDist y.1.1.1 y.1.2.1 : ℝ) 1) ^ α)
            (fun y ↦ pairTransport q (-(ζ₀.1 + ζ₀.2)) y.1.1.1 y.1.2.1))))
      (levelZeroFluctuationLogarithm chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        (ZMod.torusCast (L ^ 0 * (L * (M * K')))) β ℓ μ Γ (1 / (L : ℝ)) τ q α m 𝒳 bE p₀ wl 𝒳 𝒳 X
            ζ₀))
    {G : Type*} (f : (G → ℂ) →ₗ[ℂ] (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M)
      (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (cube : ChamberSite (L * L ^ 0 * (M * K')) → (Fin 3 → ZMod K')) :
    stepTransform (s := Fin 2 ⊕ Fin 2) 1 p₀
        (fun x : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ torusBlockIndex L (M * K') (siteCast h₀
            x.1))
        (fun x ↦ chamberStepBlockPhase L 0 (M * K') q αχ A' C' (siteCast h₀ x.1)) (1 / L) L
        (chamberStepOutgoingPhase L 0 (M * K') q A')
        (fun z ↦ chamberLevelZeroDensity ρ μ (L ^ 0 * (L * (M * K'))) q αχ εv m
          (connectedPolymers (L * K')) 𝔓
          (linkTransport h₁ (chamberBlockField L (M * K') 0 bE A' z))
          (connectionScale L (L ^ 0) (M * K') (C', 0)).1) =
      chamberInputDensity ρ ((L : ℝ) * μ) L (0 + 1) (M * K') (L * L ^ 0 * M) hT' cube
        ((L : ℝ) ^ (1 / 2 : ℝ) * q) α ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ)
        ((L : ℂ) ^ 3 * (εv + (sliceBoxEnergy (Fin 3) L κb (M * K') p₀ : ℂ))) ((L : ℂ) * m)
        (connectedPolymers K')
        (fun (Y : Finset (Fin 3 → ZMod K'))
            (C'' : LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ) ↦
          ∑ X ∈ connectedPolymers (L * K') with X.image (torusCoarse L K') = Y,
            (𝔓 X (connectionScale L (L ^ 0) (M * K') (C'', 0)).1 +
              externalDeterminant Ed X (connectionScale L (L ^ 0) (M * K') (C'', 0)).1))
        (fun (Y : Finset (Fin 3 → ZMod K'))
            (ζ' : (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ) ×
              (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ)) ↦
          reblockFamily 𝒳 (fun X ↦ X.image (torusCoarse L K')) f
              (connectionScale L (L ^ 0) (M * K'))
              (fun X ζ ↦ algebraMap ℂ (ExteriorAlgebra ℂ (G → ℂ)) (determinantShift Ed X ζ)) Y ζ' +
            levelZeroScaledCorrection chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (ZMod.torusCast (L ^ 0 * (L * (M * K')))) β ℓ μ Γ (1 / (L : ℝ)) τ q α αχ m 𝒳 bE p₀
              wl 𝒳 𝒳 𝒳 Y ζ')
        (levelZeroStepActivity_mem_even chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (ZMod.torusCast (L ^ 0 * (L * (M * K')))) β ℓ μ Γ (1 / (L : ℝ)) τ q α αχ m 𝒳 bE p₀ wl
          𝒳 𝒳 𝒳 f Ed)
        A' C' :=
  stepTransform_chamberLevelZeroDensity_eq_chamberInputDensity_levelZero_of_det hL hLo hLM hρ hμ q
    α αχ εv m 𝔓 bE p₀ A' C' h₀ h₁ h₂ h hT' e B hB
    (isUnit_iff_ne_zero.2 fun h0 ↦ Complex.exp_ne_zero _ (hD.symm.trans (by rw [h0, zero_div])))
    Ed ζ hζ hD β ℓ Γ τ h𝒳 wl ζ₀ hζ₀ Fm hFm hΓ₀ hFb hκ he hcS h2ℓ hβ lblk hlblk φ hφ u hu Ψ hΨ f
    cube

end LevelZeroExactStepOfQuotient

end AbelianGauge
