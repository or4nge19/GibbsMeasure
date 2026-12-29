/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.FamilyTrajectoryContinuation

/-!
# The activity and mass bounds at the stop of the reference trajectory at the projected family

QED3.tex 31a47c5 thm:rgfl-common-pair (l.13749–13793): on the reference torus run from the top
system with the projection of its photon family, "the full activity norm on the reference torus is
bounded by its own continuation estimate" (l.13790–13791). In the terminal form of
lem:terminal-common-perturbation (l.14899–14902) and eq:interacting-activity-input
(l.18035–18039): the activity norm of the extended pair activity at every level up to the stop is
at most `e_j^{1/4-7ε}` at the leg weight of the level, and the produced mass is at most
`e_j^{3/4-8ε}`, for every mass sequence in the window up to the stop. These are the two
trajectory premises of `exists_oneCellFreeLog_and_oneCellError_of_activityBound_flowStop`
(prop:interacting-one-cell, l.18184–18216) at the reference trajectory.

* `AbelianGauge.exists_chargeCeiling_activityNorm_chamberFlowPairActivityOf_projected_le_of_rate`

## References

* QED3.tex 31a47c5: l.13749–13793, l.14899–14902, l.18035–18039, l.18184–18216.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm EuclideanSpace
  Filter Topology

open scoped ENNReal

namespace AbelianGauge

open Extraction Polymer

/-- **The activity and mass bounds at the stop, in the terminal form, at the projected photon
family** (QED3.tex 31a47c5 thm:rgfl-common-pair l.13782–13791 on the reference torus run with the
projection of the top system, in the form of lem:terminal-common-perturbation l.14899–14902): the
statement of `exists_chargeCeiling_activityNorm_chamberFlowPairActivityOf_le_of_rate` at
`Z = chamberFlowProjectedFamily`, with no premise on the family: for every rate of the window,
every `0 < ε ≤ 1/200` with `1 - ε < α`, every large `m` and every `p₀` there is a charge ceiling
such that, for the data of prop:rgfl-scales with `e_{k_*}` below it and every mass sequence `μ`
with `|μ_i| ≤ e_i^{3/4-8ε}` at every level `i ≤ k_*`, at every level `1 ≤ j + 1 ≤ k_*` and every
`e` equal to the level charge `e_{j+1}` (an equation hypothesis, so that a caller names the charge)
the activity norm of the extended pair activity at the projected sequence, over the connection
domain at the leg weights of the level, is at most `e^{1/4-7ε}`, and `‖μ_{j+1}‖ ≤ e^{3/4-8ε}`.
WEAKER than the
print and NARROWER, as `exists_chargeCeiling_activityNorm_chamberFlowPairActivityOf_le_of_rate`
(the existential frame, the hypotheses on `L` and `1 - ε < α`, the photon family only). The masses
produced from the top tuned pair at the projected sequence (`chamberFlowPairProducedOf`) are one
`μ`; that they lie in the window up to the stop is the scalar clause of eq:rgfl-common-bounds
l.13756–13762 (`eventually_exists_chargeCeiling_projectedScalarBounds_of_agree`, at every level
`j ≤ k_*`), not proved here. Proof:
`exists_chargeCeiling_activityNorm_chamberFlowPairActivityOf_le_of_rate` with its premise from
`exists_chargeCeiling_forall_isWeakenedFluctuationFamily_chamberFlowProjectedFamily` at every level
below the stop (`exp_neg_depthLogCharge_le_of_le_stopLevel`). -/
theorem exists_chargeCeiling_activityNorm_chamberFlowPairActivityOf_projected_le_of_rate
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL8 : 4 ^ 8 ≤ L)
    (hL2400 : 2400 ≤ (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400)) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (hbE : IsReflectionEigenbasis bE)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
      ∀ᶠ m in atTop, ∀ p0 : ℝ, ∃ ē : ℝ, 0 < ē ∧
      ∀ (r T K : ℕ) (vK mbar : ℝ), 1 ≤ vK → 2 ≤ r →
      (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) → (31 * L + 16 : ℝ) < vK ^ r →
      depthSizeIndex L m r T vK 0 ≤ 0 → stopDepth L m r T vK < K → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ≤ ē →
      ∀ μ : ℕ → ℝ, (∀ i ≤ stopLevel L m r T K vK,
        |μ i| ≤ Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε)) →
      ∀ j, j + 1 ≤ stopLevel L m r T K vK →
      ∀ {e : ℝ}, e = Real.exp (-depthLogCharge L vK (K - (j + 1))) →
        activityNorm (fun g : ActivityLeg (L ^ (j + 1) * (L * (L ^ m *
            chamberFlowSide L m T K (j + 1)))) (L ^ (j + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
          activityLegWeight (e ^ (-1 / 4 : ℝ))
            (e ^ (-1 / 4 + ε)) (ofLex g).1) κd
          (size (L * chamberFlowSide L m T K (j + 1)))
          (connectionDomain (ι := Fin 3) (L ^ (j + 1))
            (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (L ^ m) ((L : ℝ) * ((L ^ m : ℕ) : ℝ)) α
            (connectionThreshold (e) ε 1)
            (connectionThreshold (e) ε 2)
            (connectionThreshold (e) ε 3)
            (e ^ (-1 + 2 * ε))
            (e ^ (-1 + 3 * ε)))
          (extendFamily _ (chamberFlowPairActivityOf ρ L m T K vK ε α κd mbar p0
            (chamberFlowProjectedFamily L hL m T K bE) μ (j + 1)).1.1) ≤
          ENNReal.ofReal (e ^ (1 / 4 - 7 * ε)) ∧
        ‖((μ (j + 1) : ℝ) : ℂ)‖ ≤
          e ^ (3 / 4 - 8 * ε) := by
  have hL13 : 13 ≤ L := le_trans (by norm_num) hL8
  have hL1 : 1 < L := by omega
  intro κd hκd1 hκd2 ε hε hεbar hα
  filter_upwards [exists_chargeCeiling_activityNorm_chamberFlowPairActivityOf_le_of_rate hρ hρ1 L
      hL hL8 hL2400 hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα,
    exists_chargeCeiling_forall_isWeakenedFluctuationFamily_chamberFlowProjectedFamily hL hL13 hα0
      hα1 bE hε] with m H HP
  intro p0
  obtain ⟨ē₁, hē₁, H₁⟩ := H p0
  obtain ⟨ē₂, hē₂, H₂⟩ := HP p0
  refine ⟨min ē₁ ē₂, lt_min hē₁ hē₂, fun r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop μ hμ j hj
    {e} he ↦ ?_⟩
  subst he
  exact H₁ r T K vK mbar hvK hr hscale h31 hT hK hmbar (hstop.trans (min_le_left _ _))
    (chamberFlowProjectedFamily L hL m T K bE) (fun i hi h ↦ H₂ T K vK i
      ((exp_neg_depthLogCharge_le_of_le_stopLevel hL1.le hi.le).trans
        (hstop.trans (min_le_right _ _))) h.2.1.le) μ hμ j hj

end AbelianGauge

/-- info:
'AbelianGauge.exists_chargeCeiling_activityNorm_chamberFlowPairActivityOf_projected_le_of_rate'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.exists_chargeCeiling_activityNorm_chamberFlowPairActivityOf_projected_le_of_rate
