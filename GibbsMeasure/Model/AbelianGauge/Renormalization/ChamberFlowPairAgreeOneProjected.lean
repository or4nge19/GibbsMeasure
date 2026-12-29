/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairAgreeOneDet
public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroScaledCorrectionAgreement

/-!
# The agreement at level one at the projected family

The first non-vacuous case of the induction of QED3.tex 31a47c5, proof of thm:rgfl-common-pair
(l.13779–13789, with thm:rgcov-step-comparison l.13179–13193 at `k = 0`): the statement of
`exists_chargeCeiling_chamberFlowPairAgree_one_projected_of_agreeOnFlat_scaledCorrection`
(`Renormalization/ChamberFlowPairAgreeOneDet`) with its premise (ii), the agreement on flat
polymers of the two level-zero scaled corrections, discharged by
`agreeOnFlat_levelZeroScaledCorrection_chamberFlowProjectedFamily`
(`Renormalization/LevelZeroScaledCorrectionAgreement`).

* `exists_chargeCeiling_chamberFlowPairAgree_one_projected`: the level-one produced activities on
  the side `T + 1` and at the projected sequence on the side `T` agree on flat polymers, in the
  existential frame of the two memberships, for `m ≥ 2` added to the eventual frame.

NARROWER THAN THE PRINT: the photon family only; the fermion families are the torus's own; level
one only (the induction over the levels is not here). Nothing here is a claim about a mass gap.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm EuclideanSpace
  Filter Topology

open scoped ENNReal

namespace AbelianGauge

open Extraction Polymer

open Classical in
/-- **The agreement at level one at the projected family** (QED3.tex 31a47c5, proof of
thm:rgfl-common-pair l.13779–13789 at its first step, with thm:rgcov-step-comparison
l.13179–13193 and its proof l.13194–13319 at `k = 0`): for odd `L ≥ 4^8`, `0 ≤ α < 1`, a
reflection eigenbasis of the axial kernel, a rate `κ` in the window of the reduction and
`0 < ε ≤ 1/200`, eventually in `m`, for every `p₀` there is a charge ceiling `ē > 0` such that
for all `T`, `K`, `v_K`, `m̄ > 0` with `e^{-v} ≤ ē`, the volume condition of the reduction, every
mass `|μ| ≤ e^{-v (3/4 - 8ε)}` and `1 < L`, `0 < v`, `1 ≤ K`, `m + 2 ≤ T + (K - 1)`, the
level-one produced activities `chamberFlowPairProduced` (side `T + 1`) and
`chamberFlowPairProducedOf` at the projected sequence (side `T`), both from the mass `μ`, agree
on flat polymers (`chamberFlowPairAgree` at level `1`). Both premises of the reduction are
theorems: the determinant entry
(`agreeOnFlat_determinantShift_chamberDeterminantTerm_zero_pow`) and the logarithm entry
(`agreeOnFlat_levelZeroScaledCorrection_chamberFlowProjectedFamily`). The eventual frame in `m`
is that of the reduction. NARROWER THAN THE PRINT: the photon family only; level one only. -/
theorem exists_chargeCeiling_chamberFlowPairAgree_one_projected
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
      1 < L ∧ 0 < depthLogCharge L vK K ∧ 0 + 1 ≤ K ∧ m + 2 ≤ T + (K - (0 + 1)) →
      chamberFlowPairAgree L m (T + 1) T K vK ε α κd 1
        (chamberFlowPairProduced ρ L m (T + 1) K vK ε α κd bE mbar p0 μ 1).2
        (chamberFlowPairProducedOf ρ L m T K vK ε α κd mbar p0
          (chamberFlowProjectedFamily L hL m T K bE) μ 1).2 := by
  intro κd hκd1 hκd2 ε hε hεbar
  have hL5 : 5 ≤ L := le_trans (by norm_num) hL8
  have H0 :=
    exists_chargeCeiling_chamberFlowPairAgree_one_projected_of_agreeOnFlat_scaledCorrection
      hρ hρ1 L hL hL8 hα0 hα1 bE hbE κd hκd1 hκd2 ε hε hεbar
  filter_upwards [H0, eventually_ge_atTop 2] with m hm hm2 p0
  obtain ⟨ē, hē, H⟩ := hm p0
  refine ⟨ē, hē, fun T K vK mbar hmbar hcharge hvol μ hμ h ↦
    H T K vK mbar hmbar hcharge hvol μ hμ h ?_⟩
  have hp : Fact (0 < depthLogCharge L vK K ^ p0) := ⟨Real.rpow_pos_of_pos h.2.1 _⟩
  have he : 0 < Real.exp (-depthLogCharge L vK K) := Real.exp_pos _
  have hw₁ : 0 < Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4 :=
    div_pos (Real.rpow_pos_of_pos he _) four_pos
  have hw₂ : 0 < Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4 :=
    div_pos (Real.rpow_pos_of_pos he _) four_pos
  have hl : Fact (∀ g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
      (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      0 < activityLegWeight (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4) (ofLex g).1) :=
    ⟨fun _ ↦ activityLegWeight_pos hw₁ hw₂ _⟩
  have hl' : Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48)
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
  have hlt : Fact (∀ g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m (T + 1) K 0)))
      (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      0 < activityLegWeight (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4) (ofLex g).1) :=
    ⟨fun _ ↦ activityLegWeight_pos hw₁ hw₂ _⟩
  have hlt' : Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48)
      (fun g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m (T + 1) K 0)))
        (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
        activityLegWeight (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4)
          (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4) (ofLex g).1)
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (L ^ m * chamberFlowSide L m (T + 1) K 0))) ×
        (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _)) :=
    ⟨fun g ↦ by
      rcases ofLex g with _ | b
      · exact Real.sqrt_pos.2 (by norm_num)
      · exact activityLegWeight_pos hw₁ hw₂ _⟩
  exact agreeOnFlat_levelZeroScaledCorrection_chamberFlowProjectedFamily L hL hL5 hm2 T K bE
    chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (depthMass L mbar K) chamberGammaFive (L : ℝ)⁻¹
    he.ne' α (μ : ℂ) (depthLogCharge L vK K ^ p0)
    (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4)
    (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4)
    (by omega : 2 * L + 2 ≤ 14 * (2 * L + 1)) _ _

end AbelianGauge
