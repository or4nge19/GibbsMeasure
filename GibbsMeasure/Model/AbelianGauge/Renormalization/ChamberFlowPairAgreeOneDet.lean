/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairAgreeOne
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberDeterminantZeroVolume

/-!
# The agreement at level one at the projected family, with its determinant entry discharged

The first non-vacuous case of the induction of QED3.tex 31a47c5, proof of thm:rgfl-common-pair
(l.13779–13789, with thm:rgcov-step-comparison l.13179–13193 at `k = 0`), as reduced in
`Renormalization/ChamberFlowPairAgreeOne` to two premises: (i) the level-zero determinant shifts
of the sides `T + 1` and `T` agree on flat polymers at the scaled connections of the outgoing
domains, (ii) the two level-zero scaled corrections agree on flat polymers on the outgoing
domains. Premise (i) is now a theorem
(`agreeOnFlat_determinantShift_chamberDeterminantTerm_zero_pow`,
`Renormalization/ChamberDeterminantZeroVolume`), so the agreement at level one is REDUCED to
premise (ii) alone, said first: the logarithm entry of the step comparison at zero (the finite
activity at the photon family, the fermion families at the vertices, the field integrals on two
coordinate and mode sets, the Mayer identification), not proved in this file. Premise (ii) is the
theorem `agreeOnFlat_levelZeroScaledCorrection_chamberFlowProjectedFamily`
(`Renormalization/LevelZeroScaledCorrectionAgreement`), and the statement without it is
`exists_chargeCeiling_chamberFlowPairAgree_one_projected`
(`Renormalization/ChamberFlowPairAgreeOneProjected`).

* `exists_chargeCeiling_chamberFlowPairAgree_one_projected_of_agreeOnFlat_scaledCorrection`: the
  agreement at level one from premise (ii), in the existential frame of the two memberships, for
  `m ≥ 2` added to the eventual frame.

NARROWER THAN THE PRINT: the photon family only; the fermion families are the torus's own. Nothing
here is a claim about a mass gap.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm EuclideanSpace
  Filter Topology

open scoped ENNReal

namespace AbelianGauge

open Extraction Polymer

open Classical in
/-- **The agreement at level one at the projected family, REDUCED to its logarithm entry**
(QED3.tex 31a47c5, proof of thm:rgfl-common-pair l.13779–13789 at its first step, with
thm:rgcov-step-comparison l.13179–13193 and its proof l.13194–13319 at `k = 0`): the statement of
`exists_chargeCeiling_chamberFlowPairAgree_one_projected_of_agreeOnFlat` with its premise (i), the
agreement on flat polymers of the level-zero determinant shifts of the sides `T + 1` and `T`,
discharged by `agreeOnFlat_determinantShift_chamberDeterminantTerm_zero_pow` (odd `L ≥ 4^8 ≥ 5`,
`m ≥ 2`, margin `14 (2L + 1) ≥ 2`). PREMISE (ii), said first: IF the top torus's own level-zero
scaled correction on the side `T + 1` and the level-zero scaled correction at the projected family
`Z_0 = chamberFlowProjectedFamily L hL m T K bE 0` on the side `T` agree on flat polymers on the
outgoing domains, THEN the level-one produced activities `chamberFlowPairProduced` (side `T + 1`)
and `chamberFlowPairProducedOf` at the projected sequence (side `T`), both from the mass `μ`, agree
on flat polymers (`chamberFlowPairAgree` at level `1`). Premise (ii) is not proved in this file:
it is `agreeOnFlat_levelZeroScaledCorrection_chamberFlowProjectedFamily`
(`Renormalization/LevelZeroScaledCorrectionAgreement`), and the statement with both premises
discharged is `exists_chargeCeiling_chamberFlowPairAgree_one_projected`
(`Renormalization/ChamberFlowPairAgreeOneProjected`). The
eventual frame in `m` is that of the reduction. NARROWER THAN THE PRINT: the photon family only. -/
theorem exists_chargeCeiling_chamberFlowPairAgree_one_projected_of_agreeOnFlat_scaledCorrection
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL8 : 4 ^ 8 ≤ L)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (hbE : IsReflectionEigenbasis bE)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 →
      ∀ᶠ m in atTop, ∀ p0 : ℝ, ∃ ē : ℝ, 0 < ē ∧
      ∀ (T K : ℕ) (vK mbar : ℝ), 0 < mbar →
      Real.exp (-depthLogCharge L vK K) ≤ ē →
      ((L ^ m : ℕ) : ℝ) * (-Real.log (Real.exp (-depthLogCharge L vK K))) ^ 2 ≤
        ((L * (L ^ m * chamberFlowSide L m T K 0) : ℕ) : ℝ) →
      ∀ μ : ℝ, |μ| ≤ Real.exp (-depthLogCharge L vK K) ^ (3 / 4 - 8 * ε) →
      ∀ h : 1 < L ∧ 0 < depthLogCharge L vK K ∧ 0 + 1 ≤ K ∧ m + 2 ≤ T + (K - (0 + 1)),
    haveI hp : Fact (0 < depthLogCharge L vK K ^ p0) := ⟨Real.rpow_pos_of_pos h.2.1 _⟩
    haveI he : 0 < Real.exp (-depthLogCharge L vK K) := Real.exp_pos _
    haveI hw₁ : 0 < Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4 :=
      div_pos (Real.rpow_pos_of_pos he _) four_pos
    haveI hw₂ : 0 < Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4 :=
      div_pos (Real.rpow_pos_of_pos he _) four_pos
    haveI hl : Fact (∀ g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
        (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
        0 < activityLegWeight (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4)
          (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4) (ofLex g).1) :=
      ⟨fun _ ↦ activityLegWeight_pos hw₁ hw₂ _⟩
    haveI hl' : Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48)
        (fun g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
          (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
          activityLegWeight (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4)
            (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4) (ofLex g).1)
        (ofLex g : ((ChamberSite (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))) ×
          (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _)) :=
      ⟨fun g ↦ by
        rcases ofLex g with _ | b
        · exact Real.sqrt_pos.2 (by norm_num)
        · exact activityLegWeight_pos hw₁ hw₂ _⟩
    haveI hlt : Fact (∀ g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m (T + 1) K 0)))
        (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
        0 < activityLegWeight (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4)
          (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4) (ofLex g).1) :=
      ⟨fun _ ↦ activityLegWeight_pos hw₁ hw₂ _⟩
    haveI hlt' : Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48)
        (fun g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m (T + 1) K 0)))
          (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
          activityLegWeight (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4)
            (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4) (ofLex g).1)
        (ofLex g : ((ChamberSite (L ^ 0 * (L * (L ^ m * chamberFlowSide L m (T + 1) K 0))) ×
          (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _)) :=
      ⟨fun g ↦ by
        rcases ofLex g with _ | b
        · exact Real.sqrt_pos.2 (by norm_num)
        · exact activityLegWeight_pos hw₁ hw₂ _⟩;
      AgreeOnFlat (L * L ^ 0 * L ^ m) (14 * (2 * L + 1))
        (restrictFamily
          (connectionDomain (ι := Fin 3) (L * L ^ 0)
            (L ^ m * chamberFlowSide L m (T + 1) K 0) (L ^ m) ((L : ℝ) * ((L ^ m : ℕ) : ℝ)) α
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K))
              ε 1)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K))
              ε 2)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K))
              ε 3)
            (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ^ (-1 + 2 * ε))
            (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ^ (-1 + 3 * ε)))
          (fun Y ζ ↦ levelZeroScaledCorrection chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (ZMod.torusCast (L ^ 0 * (L * (L ^ m * chamberFlowSide L m (T + 1) K 0))))
            (fun x ↦ torusCoarse L (L ^ m * chamberFlowSide L m (T + 1) K 0)
              (torusCoarse (L ^ 0) (L * (L ^ m * chamberFlowSide L m (T + 1) K 0)) x)) L
            (depthMass L mbar K) chamberGammaFive (L : ℝ)⁻¹
            (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (L ^ m *
              chamberFlowSide L m (T + 1) K 0)))) L 1 ZMod.torusLift)
            (Real.exp (-depthLogCharge L vK K)) α
            (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) (μ : ℂ)
            (connectedPolymers (L * chamberFlowSide L m (T + 1) K 0))
            bE
            (depthLogCharge L vK K ^ p0)
            (fun g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m (T + 1) K 0)))
                (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
              activityLegWeight (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4)
                (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4) (ofLex g).1)
            (connectedPolymers (L * chamberFlowSide L m (T + 1) K 0))
            (connectedPolymers (L * chamberFlowSide L m (T + 1) K 0))
            (connectedPolymers (L * chamberFlowSide L m (T + 1) K 0)) Y ζ))
        (restrictFamily
          (connectionDomain (ι := Fin 3) (L * L ^ 0)
            (L ^ m * chamberFlowSide L m T K 0) (L ^ m) ((L : ℝ) * ((L ^ m : ℕ) : ℝ)) α
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K))
              ε 1)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K))
              ε 2)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K))
              ε 3)
            (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ^ (-1 + 2 * ε))
            (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ^ (-1 + 3 * ε)))
          (fun Y ζ ↦ levelZeroScaledCorrectionOf chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (ZMod.torusCast (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))))
            (fun x ↦ torusCoarse L (L ^ m * chamberFlowSide L m T K 0)
              (torusCoarse (L ^ 0) (L * (L ^ m * chamberFlowSide L m T K 0)) x)) L
            (depthMass L mbar K) chamberGammaFive (L : ℝ)⁻¹
            (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (L ^ m *
              chamberFlowSide L m T K 0)))) L 1 ZMod.torusLift)
            (Real.exp (-depthLogCharge L vK K)) α
            (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) (μ : ℂ)
            (connectedPolymers (L * chamberFlowSide L m T K 0))
            (chamberFlowProjectedFamily L hL m T K bE 0)
            (depthLogCharge L vK K ^ p0)
            (fun g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
                (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
              activityLegWeight (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4)
                (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4) (ofLex g).1)
            (connectedPolymers (L * chamberFlowSide L m T K 0))
            (connectedPolymers (L * chamberFlowSide L m T K 0))
            (connectedPolymers (L * chamberFlowSide L m T K 0)) Y ζ)) →
      chamberFlowPairAgree L m (T + 1) T K vK ε α κd 1
        (chamberFlowPairProduced ρ L m (T + 1) K vK ε α κd bE mbar p0 μ 1).2
        (chamberFlowPairProducedOf ρ L m T K vK ε α κd mbar p0
          (chamberFlowProjectedFamily L hL m T K bE) μ 1).2 := by
  intro κd hκd1 hκd2 ε hε hεbar
  have hL5 : 5 ≤ L := le_trans (by norm_num) hL8
  filter_upwards [exists_chargeCeiling_chamberFlowPairAgree_one_projected_of_agreeOnFlat hρ hρ1 L
    hL hL8 hα0 hα1 bE hbE κd hκd1 hκd2 ε hε hεbar, eventually_ge_atTop 2] with m hm hm2 p0
  obtain ⟨ē, hē, H⟩ := hm p0
  exact ⟨ē, hē, fun T K vK mbar hmbar hq hvol μ hμ h hstar ↦ H T K vK mbar hmbar hq hvol μ hμ h
    (agreeOnFlat_determinantShift_chamberDeterminantTerm_zero_pow hL hL5 hm2 _ _ _ (by omega))
    hstar⟩

end AbelianGauge
