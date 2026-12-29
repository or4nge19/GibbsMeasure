/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalReferenceProjected
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberActivityLogarithmFlow
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberDeterminantVolume
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairMember

/-!
# The step comparison at the levels `k ≥ 1` along the two flows of the common pair

QED3.tex 31a47c5, proof of thm:rgfl-common-pair (l.13779–13789): "Both trajectories start with
that scalar pair and zero activities. Inductively suppose their scalar sequences agree, as do
their activity ... families on flat polymers. ... thm:rgcov-step-comparison identifies the
extracted mass, vacuum ... and the outgoing activity ... on flat polymers." The induction
hypothesis is the agreement of the scalar sequences and of the activities at EVERY earlier level:
the reference torus's own continuation estimate (l.13782–13784, l.13790–13791) reads the masses of
the reference trajectory at all earlier levels, and they are in the mass window because they equal
the top's.

* the activity trajectory at a sequence of photon families at a level `j` reads the mass sequence
  below `j` only: `chamberFlowPairActivityOf_congr_of_forall_lt`
  (`Renormalization/ChamberFlowPairOfFamily`).
* the induction of the common pair with the step comparison asked under the agreement of the
  masses and of the activities at every earlier level (the print's induction hypothesis) is
  `chamberFlowPairAgree_producedOf_of_step_strong`
  (`Renormalization/ChamberFlowPairAgreeInduction`).
* `eventually_exists_chargeCeiling_chamberFlowPairAgree_stepSucc_projected`:
  thm:rgcov-step-comparison at `k ≥ 1` along the top torus's own flow and the flow at the
  projected photon family, at the
  leaf's data, below the reference stop: the statement that
  `eventually_exists_chargeCeiling_projectedAgree_of_step` and
  `eventually_exists_chargeCeiling_towerFineDensity_tunedPair_of_step` take as their premise.
* `eventually_exists_chargeCeiling_towerFineDensity_tunedPair`: the premise `href` of the leaf
  reduction `exists_commonPair_referenceWick_le_of_referenceRemainder`, with no premise.

NARROWER THAN THE PRINT: the photon family only; the fermion families are those of each torus.
Nothing here is a claim about a mass gap.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm EuclideanSpace CubicalCochain
open scoped Real ENNReal

namespace AbelianGauge

open Extraction Polymer CubicalCell Parametrix ChamberDirac Localization SimpleGraph Matrix
  ExteriorAlgebra.WeightedEven

open Classical in
/-- NO PREMISE. FRAME, said first: that of the leaf (odd `L` with
`61 c_X K_pol L^{-3/8+6/200} ≤ 1/16`, a reflection eigenbasis, eventually in `m`, a ceiling on
`e √h`, the constants `ε = 1/200`, `α = 399/400`, `κ_d = 7κ₀ + 7`, `p₀ = 9`, `r = 2`, the top
tuned mass as the initial mass); the levels are those below the REFERENCE stop.
**thm:rgcov-step-comparison at the levels `k ≥ 1` along the two flows of the common pair, at the
leaf's data** (QED3.tex 31a47c5 l.13179–13193, in the proof of thm:rgfl-common-pair
l.13779–13789): the premise `hstep` of `eventually_exists_chargeCeiling_projectedAgree_of_step`
and of `eventually_exists_chargeCeiling_towerFineDensity_tunedPair_of_step`, in its own words
(the statement is sliced from that premise by the lane's generator): at every level
`1 ≤ i + 1 < k_*(R^*)`, the outgoing activities of the top torus's own pair step and of the pair
step at the projected photon family, at the top's mass, agree on flat polymers. The two
antecedents of the premise (equal masses and agreement at the level `i + 1`) are not used: the
conclusion is proved by the print's induction over all levels below the stop
(`chamberFlowPairAgree_producedOf_of_step_strong`), whose step is
`chamberFlowPairAgree_stepSuccOf_of_agreeOnFlat` with
(D) `agreeOnFlat_determinantShift_chamberDeterminantTerm_pow`,
(L) `exists_chargeCeiling_agreeOnFlat_chamberActivityLogarithmOf_chamberFlowProjectedFamily`,
(M) on the top torus `exists_chargeCeiling_chamberFlowPairStepSucc_eq_castSide_of_rate` at the
tuned bounds of `exists_chargeCeiling_chamberFlowPairProduced_controlled_of_rate` (the masses in
`w^m/8`, the activities in the unit ball below the top's stop), and on the reference torus
`exists_chargeCeiling_chamberFlowPairStepSuccOf_projected_eq_castSide_of_rate` at the reference
torus's own continuation estimate
`exists_chargeCeiling_norm_chamberFlowPairActivityOf_projected_le_of_rate`, applied to the masses
of the reference trajectory below the level, which are in the mass window because they equal the
top's (the induction hypothesis). Neither step is truncated. The base is
`exists_chargeCeiling_chamberFlowPairAgree_one_projected`. NARROWER THAN THE PRINT: the photon
family only; the fermion families are those of each torus. Nothing here is a claim about a mass
gap. -/
theorem eventually_exists_chargeCeiling_chamberFlowPairAgree_stepSucc_projected {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∀ (L : ℕ) [NeZero L] (hL : Odd L),
      61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 →
      ∀ {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)),
      IsReflectionEigenbasis bE →
      ∀ᶠ m in atTop, ∃ ē : ℝ, 0 < ē ∧ ∀ mbar : ℝ, 0 < mbar → mbar ≤ 1 → ∀ e : ℝ, 0 < e →
      e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ) ≤ ē →
      ∀ (vK : ℝ) (Tr : ℕ), vK = -Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)) →
      Tr + 1 = m + depthSizeExp L 2 vK 0 →
      ∀ (N K : ℕ), K = N + (Int.log L mbar⁻¹).toNat → 3 ≤ K →
      ∀ i, i + 2 ≤ stopLevel L m 2 Tr K vK →
        (chamberFlowPairProduced ρ L m (Tr + 1) K vK orderedEpsilon (399 / 400)
          (7 * decay₀ + 7) bE mbar ((9 : ℕ) : ℝ)
          (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
            (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).1 (i + 1)).1 =
          (chamberFlowPairProducedOf ρ L m Tr K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7)
            mbar ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE)
            (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
              (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).1 (i + 1)).1 →
        chamberFlowPairAgree L m (Tr + 1) Tr K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7)
          (i + 1) (chamberFlowPairProduced ρ L m (Tr + 1) K vK orderedEpsilon (399 / 400)
            (7 * decay₀ + 7) bE mbar ((9 : ℕ) : ℝ)
            (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
              (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).1 (i + 1)).2
          (chamberFlowPairProducedOf ρ L m Tr K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7)
            mbar ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE)
            (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
              (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).1 (i + 1)).2 →
        chamberFlowPairAgree L m (Tr + 1) Tr K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7)
          (i + 1 + 1)
          (chamberFlowPairStepSucc ρ L m (Tr + 1) K vK orderedEpsilon (399 / 400)
            (7 * decay₀ + 7) bE mbar ((9 : ℕ) : ℝ) i
            (chamberFlowPairProduced ρ L m (Tr + 1) K vK orderedEpsilon (399 / 400)
              (7 * decay₀ + 7) bE mbar ((9 : ℕ) : ℝ)
              (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
                (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).1 (i + 1)).1
            (chamberFlowPairProduced ρ L m (Tr + 1) K vK orderedEpsilon (399 / 400)
              (7 * decay₀ + 7) bE mbar ((9 : ℕ) : ℝ)
              (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
                (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).1 (i + 1)).2)
          (chamberFlowPairStepSuccOf ρ L m Tr K vK orderedEpsilon (399 / 400)
            (7 * decay₀ + 7) mbar ((9 : ℕ) : ℝ) i
            (chamberFlowProjectedFamily L hL m Tr K bE (i + 1))
            (chamberFlowPairProduced ρ L m (Tr + 1) K vK orderedEpsilon (399 / 400)
              (7 * decay₀ + 7) bE mbar ((9 : ℕ) : ℝ)
              (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
                (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).1 (i + 1)).1
            (chamberFlowPairProducedOf ρ L m Tr K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7)
              mbar ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE)
              (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
                (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).1 (i + 1)).2) := by
  have hε0 : (0 : ℝ) < orderedEpsilon := by norm_num [orderedEpsilon]
  have hε1 : orderedEpsilon ≤ 1 / 200 := by norm_num [orderedEpsilon]
  have hεα : 1 - orderedEpsilon < 399 / 400 := by norm_num [orderedEpsilon]
  have hcfl := orderedFluctuationConstant_eq_sizeConst_mul_count₀
  intro L _ hL hLfl κb _ bE hbE
  have hL8 := (four_pow_le_and_le_rpow_of_flowParameter hLfl).1
  have hL1 : 1 < L := lt_of_lt_of_le (by norm_num) hL8
  have hL2 : 2 ≤ L := le_trans (by norm_num) hL8
  have hL13 : 13 ≤ L := le_trans (by norm_num) hL8
  have hL8r : (8 : ℝ) ≤ L := by exact_mod_cast le_trans (by norm_num) hL8
  have hκd : (7 * decay₀ + 7 : ℝ) ≤ L * ((7 * decay₀ + 7) - 6 * decay₀ - 4) - 1 := by
    nlinarith only [mul_nonneg (sub_nonneg.2 hL8r)
      (by linarith only [Polymer.decay₀_nonneg] : (0 : ℝ) ≤ decay₀ + 3), Polymer.decay₀_nonneg]
  have hL2400 := (four_pow_le_and_le_rpow_of_flowParameter hLfl).2
  obtain ⟨ēL, hēL, HL⟩ :=
    exists_chargeCeiling_agreeOnFlat_chamberActivityLogarithmOf_chamberFlowProjectedFamily ρ L hL
      hL13 (by norm_num : (0 : ℝ) ≤ 399 / 400) (by norm_num : (399 / 400 : ℝ) < 1) bE hε0 hε1
      ((9 : ℕ) : ℝ)
  refine ((((((exists_chargeCeiling_chamberFlowPairAgree_one_projected hρ hρ1.le L hL hL8
      (by norm_num : (0 : ℝ) ≤ 399 / 400) (by norm_num : (399 / 400 : ℝ) < 1) bE hbE
      (7 * decay₀ + 7) le_rfl hκd orderedEpsilon hε0 hε1).and
    (exists_chargeCeiling_chamberFlowPairProduced_controlled_of_rate hρ hρ1.le L hL
      (by norm_num : (0 : ℝ) ≤ 399 / 400) (by norm_num : (399 / 400 : ℝ) < 1) bE hbE hLfl
      (7 * decay₀ + 7) le_rfl hκd orderedEpsilon hε0 hε1 hεα)).and
    (exists_chargeCeiling_chamberFlowPairStepSucc_eq_castSide_of_rate hρ hρ1.le L hL hL8 hL2400
      (by norm_num : (0 : ℝ) ≤ 399 / 400) (by norm_num : (399 / 400 : ℝ) < 1) bE hbE
      (7 * decay₀ + 7) le_rfl hκd orderedEpsilon hε0 hε1 hεα)).and
    (exists_chargeCeiling_chamberFlowPairStepSuccOf_projected_eq_castSide_of_rate hρ hρ1.le L hL
      hL8 hL2400 (by norm_num : (0 : ℝ) ≤ 399 / 400) (by norm_num : (399 / 400 : ℝ) < 1) bE hbE
      (7 * decay₀ + 7) le_rfl hκd orderedEpsilon hε0 hε1 hεα)).and
    (exists_chargeCeiling_norm_chamberFlowPairActivityOf_projected_le_of_rate hρ hρ1.le L hL hL8
      hL2400 (by norm_num : (0 : ℝ) ≤ 399 / 400) (by norm_num : (399 / 400 : ℝ) < 1) bE hbE hLfl
      (7 * decay₀ + 7) le_rfl hκd orderedEpsilon hε0 hε1 hεα)).and
    (eventually_ge_atTop 2)).mono fun m hm ↦ ?_
  obtain ⟨ē₀, hē₀, H1⟩ := hm.1.1.1.1.1 ((9 : ℕ) : ℝ)
  obtain ⟨ē₁, hē₁, H⟩ := hm.1.1.1.1.2 ((9 : ℕ) : ℝ)
  obtain ⟨ē₂, hē₂, HT⟩ := hm.1.1.1.2 ((9 : ℕ) : ℝ)
  obtain ⟨ē₃, hē₃, HP⟩ := hm.1.1.2 ((9 : ℕ) : ℝ)
  obtain ⟨ē₄, hē₄, HC⟩ := hm.1.2 ((9 : ℕ) : ℝ)
  have hm2 : 2 ≤ m := hm.2
  obtain ⟨eb, heb0, -, hebS, heb⟩ := exists_chargeCeiling_stopConditions_reference_top hε0 le_rfl
    hL2 m (le_refl (1 : ℝ)) (le_refl (0 : ℝ)) (le_refl (0 : ℝ)) one_pos
  refine ⟨min (min (min eb ē₀) (min ē₁ ē₂)) (min (min ē₃ ē₄) ēL),
    lt_min (lt_min (lt_min heb0 hē₀) (lt_min hē₁ hē₂)) (lt_min (lt_min hē₃ hē₄) hēL), ?_⟩
  intro mbar hmbar _ e he hce vK Tr hvK hTr _ K _ hK3 i hi _ _
  have hh1 : (1 : ℝ) ≤ ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_pow _ _ (by omega)
  have hq : 0 < e * √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) :=
    mul_pos he (Real.sqrt_pos.2 (by linarith))
  have hexp : Real.exp (-vK) = e * √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) := by
    rw [hvK, neg_neg, Real.exp_log hq]
  have hEc' : Real.exp (-vK) ≤
      min (min (min eb ē₀) (min ē₁ ē₂)) (min (min ē₃ ē₄) ēL) := by
    rw [hexp]
    exact hce
  have hEc : Real.exp (-vK) ≤ min (min eb ē₀) (min ē₁ ē₂) := hEc'.trans (min_le_left _ _)
  have hvKe : Real.exp (-vK) ≤ eb := hEc.trans ((min_le_left _ _).trans (min_le_left _ _))
  obtain ⟨-, hvK15, hscale, h31⟩ := scaleHypotheses_of_mem_terminalCeilingSet hebS hvKe
  have hvK1 : (1 : ℝ) ≤ vK := le_trans (by norm_num) hvK15
  have hvK0 : (0 : ℝ) < vK := lt_of_lt_of_le one_pos hvK1
  have R₁ := stopLevel_scales_of_three_le (T := Tr) hL1 hvK1 hscale h31 (Or.inr hTr) hK3 hmbar
  have R₂ := stopLevel_scales_of_three_le (T := Tr + 1) hL1 hvK1 hscale h31 (Or.inl hTr) hK3
    hmbar
  have hj₁ : stopLevel L m 2 Tr K vK - 1 + 1 = stopLevel L m 2 Tr K vK :=
    Nat.sub_add_cancel R₁.2.2.1
  have hj₂ : stopLevel L m 2 (Tr + 1) K vK - 1 + 1 = stopLevel L m 2 (Tr + 1) K vK :=
    Nat.sub_add_cancel R₂.2.2.1
  have Q := heb Tr K vK mbar hvKe hTr hK3 hmbar _ hj₁ _ hj₂
  have S₂ := Q.2.2.2.2
  have hEv : ∀ t : ℕ, Real.exp (-depthLogCharge L vK t) ≤ Real.exp (-vK) := fun t ↦
    (exp_neg_depthLogCharge_le (vK := vK) hL1.le (Nat.zero_le t)).trans_eq
      (by rw [depthLogCharge_zero])
  obtain ⟨h0, -, -, -, -, -, h6, -, h8, -⟩ := H 2 (Tr + 1) K vK mbar orderedFluctuationConstant
    (fun j ↦ Real.exp (-depthLogCharge L vK (K - j))) rfl S₂.2.2.2.2.2.2.2 hvK15 le_rfl hscale h31
    Q.2.2.2.1.1 Q.2.2.2.1.2 hcfl.ge (by norm_num) hmbar
    ((hEv _).trans (hEc.trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hμ0 : |(chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7)
      ρ bE mbar ((9 : ℕ) : ℝ) 2).1| ≤
      Real.exp (-depthLogCharge L vK K) ^ (3 / 4 - 8 * orderedEpsilon) := by
    rw [h0]
    exact (h6 0 (Nat.zero_le _)).1.trans
      (mul_le_of_le_one_left (Real.rpow_nonneg (Real.exp_pos _).le _) (by norm_num))
  have hvol := (chamberFlowLevelZero_data L hL hL13 hvK1 le_rfl hscale h31 Q.2.1.1 Q.2.1.2
    hmbar).2.2.2.2.1
  have hnd := chamberFlowLevelData_of_lt_stopLevel hL13 hL hvK0 hscale h31 Q.2.1.1 Q.2.1.2
    (j := 0) R₁.2.2.1
  have hsd := (stopLevel_eq hL1 hvK0 hscale Q.2.1.1 Q.2.1.2).1
  have hk1 := R₁.2.2.1
  have hstopLe : stopLevel L m 2 Tr K vK ≤ stopLevel L m 2 (Tr + 1) K vK :=
    stopLevel_reference_le_top hL1 hvK0 hscale hTr hTr hK3
  -- the tuned mass of the top torus and the bounds of the top trajectory
  obtain ⟨μ₀, hμ₀⟩ : ∃ μ₀ : ℝ, (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
      (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).1 = μ₀ := ⟨_, rfl⟩
  rw [hμ₀] at hμ0 ⊢
  have h0' := hμ₀.symm.trans (congrArg Prod.fst h0)
  have h6' : ∀ l ≤ stopLevel L m 2 (Tr + 1) K vK, |(chamberFlowPairProduced ρ L m (Tr + 1) K vK
      orderedEpsilon (399 / 400) (7 * decay₀ + 7) bE mbar ((9 : ℕ) : ℝ) μ₀ l).1| ≤ 1 / 8 * Real.exp
      (-depthLogCharge L vK (K - l)) ^ (3 / 4 - 8 * orderedEpsilon) := fun l hl ↦ by
    rw [h0']
    exact (h6 l hl).1
  have h8' : ∀ l < stopLevel L m 2 (Tr + 1) K vK, ‖(chamberFlowPairProduced ρ L m (Tr + 1) K vK
      orderedEpsilon (399 / 400) (7 * decay₀ + 7) bE mbar ((9 : ℕ) : ℝ) μ₀ l).2‖ ≤ Real.exp
      (-depthLogCharge L vK (K - l)) ^ (1 / 4 - 7 * orderedEpsilon) := fun l hl ↦ by
    rw [h0', ← chamberFlowPairActivity_chamberFlowPairProduced]
    exact (h8 l hl).1
  -- the side conditions of the induction
  have hside : ∀ i', i' + 1 ≤ stopLevel L m 2 Tr K vK → L + 1 + 14 * (2 * L + 1) < L *
      chamberFlowSide L m Tr K (i' + 1) := fun i' hi' ↦ by
    have h := lt_mul_chamberFlowSide (K := K) (j := i' + 1) hL13 hL hvK0 hscale h31 Q.2.1.1
      (by omega)
    omega
  have hside' : ∀ i', i' + 1 ≤ stopLevel L m 2 Tr K vK → L + 1 + 14 * (2 * L + 1) < L *
      chamberFlowSide L m (Tr + 1) K (i' + 1) := fun i' hi' ↦
    lt_of_lt_of_le (hside i' hi') (Nat.mul_le_mul_left L (Nat.le_of_dvd
      (Nat.pos_of_ne_zero (NeZero.ne _))
      (chamberFlowSide_dvd_chamberFlowSide L m K (i' + 1) (Nat.le_succ Tr))))
  -- the step comparison at a level below the reference stop, under the agreement of the masses
  have hS : ∀ i', i' + 2 ≤ stopLevel L m 2 Tr K vK → (∀ l ≤ i' + 1, (chamberFlowPairProduced ρ L m
      (Tr + 1) K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7) bE mbar ((9 : ℕ) : ℝ) μ₀ l).1 =
      (chamberFlowPairProducedOf ρ L m Tr K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7) mbar ((9
      : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE) μ₀ l).1) → chamberFlowPairAgree L m (Tr
      + 1) Tr K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7) (i' + 1) (chamberFlowPairProduced ρ
      L m (Tr + 1) K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7) bE mbar ((9 : ℕ) : ℝ) μ₀ (i' +
      1)).2 (chamberFlowPairProducedOf ρ L m Tr K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7)
      mbar ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE) μ₀ (i' + 1)).2 →
      chamberFlowPairAgree L m (Tr + 1) Tr K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7) (i' + 1
      + 1) (chamberFlowPairStepSucc ρ L m (Tr + 1) K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7)
      bE mbar ((9 : ℕ) : ℝ) i' (chamberFlowPairProduced ρ L m (Tr + 1) K vK orderedEpsilon (399 /
      400) (7 * decay₀ + 7) bE mbar ((9 : ℕ) : ℝ) μ₀ (i' + 1)).1 (chamberFlowPairProduced ρ L m (Tr
      + 1) K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7) bE mbar ((9 : ℕ) : ℝ) μ₀ (i' + 1)).2)
      (chamberFlowPairStepSuccOf ρ L m Tr K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7) mbar ((9
      : ℕ) : ℝ) i' (chamberFlowProjectedFamily L hL m Tr K bE (i' + 1)) (chamberFlowPairProduced ρ
      L m (Tr + 1) K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7) bE mbar ((9 : ℕ) : ℝ) μ₀ (i' +
      1)).1 (chamberFlowPairProducedOf ρ L m Tr K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7)
      mbar ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE) μ₀ (i' + 1)).2) := by
    intro i' hi' hmall hag
    have hlt : i' + 1 < stopLevel L m 2 Tr K vK := by omega
    have hltT : i' + 1 < stopLevel L m 2 (Tr + 1) K vK := lt_of_lt_of_le hlt hstopLe
    have hd₂ := chamberFlowLevelData_of_lt_stopLevel hL13 hL hvK0 hscale h31 Q.2.1.1 Q.2.1.2 hlt
    have hd₁ : 1 < L ∧ 0 < depthLogCharge L vK (K - (i' + 1)) ∧ i' + 1 + 1 ≤ K ∧ m + 2 ≤ Tr + 1 +
        (K - (i' + 1 + 1)) := ⟨hd₂.1, hd₂.2.1, hd₂.2.2.1, by omega⟩
    have hvol₂ := natCast_pow_mul_sq_neg_log_le_of_lt_stopLevel hL13 hvK1 le_rfl hscale h31 Q.2.1.1
        Q.2.1.2 (j := i') hlt
    have hvol₁ := natCast_pow_mul_sq_neg_log_le_of_lt_stopLevel hL13 hvK1 le_rfl hscale h31
        Q.2.2.2.1.1 Q.2.2.2.1.2 (j := i') hltT
    have hone : ∀ x : ℝ, 0 ≤ x → 1 / 8 * x ≤ x := fun x hx ↦ by linarith
    have hfour : ∀ x y : ℝ, 0 ≤ y → x ≤ y → x ≤ 4 * y := fun x y hy hxy ↦ by linarith
    have hμ1 : |(chamberFlowPairProduced ρ L m (Tr + 1) K vK orderedEpsilon (399 / 400) (7 * decay₀
        + 7) bE mbar ((9 : ℕ) : ℝ) μ₀ (i' + 1)).1| ≤ Real.exp (-depthLogCharge L vK (K - (i' + 1)))
        ^ (3 / 4 - 8 * orderedEpsilon) := (h6' (i' + 1) hltT.le).trans (hone _ (Real.rpow_nonneg
        (Real.exp_pos _).le _))
    have hE1 : ‖(chamberFlowPairProduced ρ L m (Tr + 1) K vK orderedEpsilon (399 / 400) (7 * decay₀
        + 7) bE mbar ((9 : ℕ) : ℝ) μ₀ (i' + 1)).2‖ ≤ Real.exp (-depthLogCharge L vK (K - (i' + 1)))
        ^ (1 / 4 - 7 * orderedEpsilon) := h8' (i' + 1) hltT
    have hG1 : ‖(chamberFlowPairProducedOf ρ L m Tr K vK orderedEpsilon (399 / 400) (7 * decay₀ +
        7) mbar ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE) μ₀ (i' + 1)).2‖ ≤
        Real.exp (-depthLogCharge L vK (K - (i' + 1))) ^ (1 / 4 - 7 * orderedEpsilon) := by
      have hν : ∀ l < stopLevel L m 2 Tr K vK, |(fun l : ℕ ↦ if l ≤ i' then
          (chamberFlowPairProducedOf ρ L m Tr K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7) mbar
          ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE) μ₀ l).1 else 0) l| ≤ Real.exp
          (-depthLogCharge L vK (K - l)) ^ (3 / 4 - 8 * orderedEpsilon) := by
        intro l _
        dsimp only
        split_ifs with hli
        · rw [← hmall l (by omega)]
          exact (h6' l (by omega)).trans (hone _ (Real.rpow_nonneg (Real.exp_pos _).le _))
        · rw [abs_zero]
          exact Real.rpow_nonneg (Real.exp_pos _).le _
      have hC := HC 2 Tr K vK mbar hvK1 le_rfl hscale h31 Q.2.1.1 Q.2.1.2 hmbar ((hEv _).trans
          (hEc'.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))))
          (fun l : ℕ ↦ if l ≤ i' then (chamberFlowPairProducedOf ρ L m Tr K vK orderedEpsilon (399
          / 400) (7 * decay₀ + 7) mbar ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE) μ₀
          l).1 else 0) hν (i' + 1) hlt.le
      have e1 := chamberFlowPairActivityOf_congr_of_forall_lt ρ L m Tr K vK orderedEpsilon (399 /
          400) (7 * decay₀ + 7) mbar ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE) (μ
          := fun l : ℕ ↦ if l ≤ i' then (chamberFlowPairProducedOf ρ L m Tr K vK orderedEpsilon
          (399 / 400) (7 * decay₀ + 7) mbar ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K
          bE) μ₀ l).1 else 0) (μ' := fun l ↦ (chamberFlowPairProducedOf ρ L m Tr K vK
          orderedEpsilon (399 / 400) (7 * decay₀ + 7) mbar ((9 : ℕ) : ℝ)
          (chamberFlowProjectedFamily L hL m Tr K bE) μ₀ l).1) (i' + 1) fun l hl ↦ ite_eq_left (by
          omega)
      rw [← chamberFlowPairActivityOf_chamberFlowPairProducedOf, ← e1]
      exact hC.1.trans (hC.2.1.trans hC.2.2)
    have hc2 : Real.exp (-depthLogCharge L vK (K - (i' + 1))) ≤ ē₂ := (hEv _).trans (hEc.trans
        ((min_le_right _ _).trans (min_le_right _ _)))
    have hc3 : Real.exp (-depthLogCharge L vK (K - (i' + 1))) ≤ ē₃ := (hEv _).trans (hEc'.trans
        ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
    have hcL : Real.exp (-depthLogCharge L vK (K - (i' + 1))) ≤ ēL := (hEv _).trans (hEc'.trans
        ((min_le_right _ _).trans (min_le_right _ _)))
    obtain ⟨F, hF, -⟩ := HT (Tr + 1) K vK mbar i' hmbar hc2 hvol₁ _ _ hμ1 hE1 hd₁
    obtain ⟨Hm, hH, -⟩ := HP Tr K vK mbar i' hmbar hc3 hvol₂ _ _ hμ1 hG1 hd₂
    have hsT : 13 ≤ chamberFlowSide L m (Tr + 1) K (i' + 1) := le_trans (Nat.le_mul_of_pos_right 13
        (by omega)) (thirteen_mul_le_chamberFlowSide hL13 hd₁.2.2.1 hd₁.2.2.2)
    have hsS : 13 ≤ chamberFlowSide L m Tr K (i' + 1) := le_trans (Nat.le_mul_of_pos_right 13 (by
        omega)) (thirteen_mul_le_chamberFlowSide hL13 hd₂.2.2.1 hd₂.2.2.2)
    exact chamberFlowPairAgree_stepSuccOf_of_agreeOnFlat ρ L (by omega) m (Tr + 1) Tr K vK
        orderedEpsilon (399 / 400) (7 * decay₀ + 7) (hε1.trans (by norm_num)) (by norm_num) mbar
        ((9 : ℕ) : ℝ) i' (weakenedBasisFluctuation (L ^ (i' + 1)) L (L ^ m) (L * chamberFlowSide L
        m (Tr + 1) K (i' + 1)) (L ^ m) (chamberFlowSide L m (Tr + 1) K (i' + 1)) (i' + 1) bE)
        (chamberFlowProjectedFamily L hL m Tr K bE (i' + 1)) _ _ _ hsT hsS hd₁ hd₂ F hF Hm hH
        (hfour _ _ (Real.rpow_nonneg (Real.exp_pos _).le _) hμ1) (hfour _ _ (Real.rpow_nonneg
        (Real.exp_pos _).le _) hE1) (hfour _ _ (Real.rpow_nonneg (Real.exp_pos _).le _) hG1) hag
        (agreeOnFlat_determinantShift_chamberDeterminantTerm_pow hL (by omega) hm2 (i' + 1) _ _ _
        (by omega)) (HL m hm2 Tr K vK (7 * decay₀ + 7) mbar i' hcL _ _ _ hag hd₁ hd₂)
  -- the induction over the levels below the reference stop
  have key := chamberFlowPairAgree_producedOf_of_step_strong ρ L hL m (Tr + 1) Tr K vK
      orderedEpsilon (399 / 400) (7 * decay₀ + 7) bE mbar ((9 : ℕ) : ℝ) (fun i' ↦
      weakenedBasisFluctuation (L ^ i') L (L ^ m) (L * chamberFlowSide L m (Tr + 1) K i') (L ^ m)
      (chamberFlowSide L m (Tr + 1) K i') i' bE) (chamberFlowProjectedFamily L hL m Tr K bE) μ₀ 0
      (stopLevel L m 2 Tr K vK) ?_ ?_ hside' hside
  · have hA := (key (i + 1) (by omega)).1
    have hM := (key i (by omega)).2.1
    simp only [chamberFlowPairProducedOf_weakenedBasisFluctuation] at hA hM
    rw [chamberFlowPairProducedOf_snd_succ_succ, ← hM] at hA
    exact hA
  · simpa only [chamberFlowPairProducedOf_weakenedBasisFluctuation] using H1 Tr K vK mbar hmbar
      ((hEv K).trans (hEc.trans ((min_le_left _ _).trans (min_le_right _ _)))) hvol μ₀ hμ0 hnd
  · intro i' hi' hmall hagall
    have hag' := hagall i' le_rfl
    simp only [chamberFlowPairProducedOf_weakenedBasisFluctuation] at hmall hag'
    have hS' := hS i' hi' hmall hag'
    simpa only [chamberFlowPairProducedOf_weakenedBasisFluctuation,
        chamberFlowPairStepSuccOf_weakenedBasisFluctuation] using hS'

open Classical in
/-- NO PREMISE. **The premise `href` of the leaf reduction is a theorem** (QED3.tex 31a47c5
prop:term-remainder at `R = R^*`, l.14961–14971, with thm:rgfl-common-pair l.13749–13793): the
conclusion of `eventually_exists_chargeCeiling_towerFineDensity_tunedPair_of_step`, the binder
`href` of `exists_commonPair_referenceWick_le_of_referenceRemainder`
(TerminalReferenceRemainder.lean) character for character (the statement is sliced from that
conclusion by the lane's generator), with its premise `hstep` discharged by
`eventually_exists_chargeCeiling_chamberFlowPairAgree_stepSucc_projected`: for odd `L` with
`61 c_X K_pol L^{-3/8+6/200} ≤ 1/16` and a reflection eigenbasis, eventually in `m`, below a
ceiling on `e √h`, at every cutoff with `K ≥ 3` and the reference stop `j₁ + 1 = k_*(R^*)`, a
terminal vacuum with the tuned bound and the remainder identity of the reference tower density
at the top tuned pair. NARROWER THAN THE PRINT: prop:term-remainder at `R = R^*` only (the print
also treats `R = L R^*`, l.14962), without its continuity clause in `(θ, A)` (l.14971), with the
constants fixed as in the leaf. The statement names no family; its premise `hstep` is proved at
the photon family, the fermion families being those of each torus. Nothing here is a claim about
a mass gap. -/
theorem eventually_exists_chargeCeiling_towerFineDensity_tunedPair {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∀ (L : ℕ) [NeZero L], Odd L →
    61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 →
    ∀ {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)),
    IsReflectionEigenbasis bE →
    ∀ᶠ m in atTop, ∃ ē : ℝ, 0 < ē ∧ ∀ mbar : ℝ, 0 < mbar → mbar ≤ 1 → ∀ e : ℝ, 0 < e →
    e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ) ≤ ē →
    ∀ (vK : ℝ) (Tr : ℕ), vK = -Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)) →
    Tr + 1 = m + depthSizeExp L 2 vK 0 →
    ∀ (N K : ℕ), K = N + (Int.log L mbar⁻¹).toNat → 3 ≤ K →
    (∀ j₁ : ℕ, j₁ + 1 = stopLevel L m 2 Tr K vK →
      ∃ εv₁ : ℝ, |εv₁| ≤ 5 * (61 * (sizeConst * count₀)) *
          Real.exp (-depthLogCharge L vK (K - (j₁ + 1))) ^ (1 / 4 - 6 * orderedEpsilon) ∧
        ∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3)
          (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1)))
          (depthLogCharge L vK (K - (j₁ + 1)) ^ 19), dirMean A = 0 →
        ∃ δ : ℂ,
          towerFineDensity L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ bE (j₁ + 1)
              (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1)))
              (fun i ↦ depthLogCharge L vK (K - (j₁ + 1 - 1 - i)) ^ ((9 : ℕ) : ℝ))
              (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
                (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).2
              (Real.exp (-depthLogCharge L vK K))
              (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + depthMass L mbar K)
              (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
                (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).1
              (chamberSeamField
                (towerSize L (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1))) (j₁ + 1))
                (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)))
              (((L : ℝ) ^ (j₁ + 1)) ^ (1 / 2 : ℝ) •
                (A + fun l : LatticeLink (Fin 3 → ZMod
                    (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1)))) (Fin 3) ↦
                  θ l.dir / (Real.exp (-depthLogCharge L vK (K - (j₁ + 1))) *
                    ((L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1)) : ℕ) : ℝ)))) =
            ((((chamberDiracC (n := 2) (ZMod.torusCast
                (towerSize L (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1))) (j₁ + 1)))
                chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
                (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i +
                  depthMass L mbar K) 1).det.re /
              (chamberDiracC (n := 2) (ZMod.torusCast
                (towerSize L (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1))) (j₁ + 1)))
                chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
                (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i +
                  depthMass L mbar K)
                (linkPhaseC (Real.exp (-depthLogCharge L vK K))
                  (chamberSeamField
                    (towerSize L (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1))) (j₁ + 1))
                    (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))))).det.re)⁻¹ *
              (Real.exp (-(εv₁ *
                ((L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1)) : ℕ) : ℝ) ^ 3)) *
              ((twistCoarseOperatorC (ZMod.torusCast (L ^ (j₁ + 1) *
                  (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1))))) chamberGamma
                  ![6, 6 * √2, 6 * √2, 6] ρ ((L ^ (j₁ + 1) : ℕ) : ℝ)⁻¹
                  (blockPenaltyCoeff L (j₁ + 1)) ((L : ℝ) ^ (j₁ + 1) * depthMass L mbar K)
                  (fun ν ↦ ((θ ν + Real.pi : ℝ) : ℂ))).det.re /
                (twistCoarseOperatorC (ZMod.torusCast (L ^ (j₁ + 1) *
                  (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1))))) chamberGamma
                  ![6, 6 * √2, 6 * √2, 6] ρ ((L ^ (j₁ + 1) : ℕ) : ℝ)⁻¹
                  (blockPenaltyCoeff L (j₁ + 1)) ((L : ℝ) ^ (j₁ + 1) * depthMass L mbar K)
                  (fun _ ↦ ((Real.pi : ℝ) : ℂ))).det.re)) : ℝ) : ℂ) * (1 + δ) ∧
          ‖δ‖ ≤ 1 / 2 *
            Real.exp (-depthLogCharge L vK (K - (j₁ + 1))) ^ (1 / 4 - 9 * orderedEpsilon)) :=
  eventually_exists_chargeCeiling_towerFineDensity_tunedPair_of_step hρ hρ1
    (eventually_exists_chargeCeiling_chamberFlowPairAgree_stepSucc_projected hρ hρ1)

end AbelianGauge
