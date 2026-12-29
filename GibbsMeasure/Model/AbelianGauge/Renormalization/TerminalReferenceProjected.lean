/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.FamilyTrajectoryTower
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairControlled
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalCommonPairDatum

/-!
# The reference remainder at the leaf's frame from the trajectory at the projected photon family

QED3.tex 31a47c5: the reference torus `R^*` runs the projection of the top system (l.13494–13500)
from the common pair `P_N(e)` (l.13738–13747); thm:rgfl-common-pair (l.13749–13763, proof
l.13773–13793) and prop:term-remainder at `R = R^*` (l.14961–14971), at the print's choice of
prop:ordered-constants (l.20854–20870; `r = 2`, `p₀ = 9`, `p = 19`). The leaf reduction
`exists_commonPair_referenceWick_le_of_referenceRemainder` (`TerminalReferenceRemainder`) has the
premise `href`: at the reference stop a terminal vacuum `ε^v₁` with
`|ε^v₁| ≤ 5 c_fl e_{k_*}^{1/4-6ε}` and the remainder identity of the reference tower density from
the TOP tuned pair. Here `href` is derived from the trajectory run at the projected photon family
(`exists_constants_forall_towerFineDensity_eq_mul_one_add_of_producedFlowStopOf_projected`).

* `eventually_exists_chargeCeiling_towerFineDensity_tunedPair_of_projectedBounds`: `href` from the
  mass window at the projected sequence up to the reference stop and the vacuum bound at that
  stop (the frame conversion: the top tuned pair as initial pair, the print's constants, every
  numerical stop premise discharged, the ceilings ordered).
* `eventually_exists_chargeCeiling_forall_projectedScalarBounds_of_eq`: the scalar bounds of
  eq:rgfl-common-bounds on the reference torus at every level where its mass and vacuum equal the
  top's ("The scalar bounds are inherited from the top trajectory", l.13790–13791); no premise.
* `eventually_exists_chargeCeiling_projectedScalarBounds_of_agree`: the same bounds up to the stop
  from the agreement of the masses and vacua up to the stop.
* `eventually_exists_chargeCeiling_towerFineDensity_tunedPair_of_projectedAgree`: `href` from that
  agreement alone (thm:rgfl-common-pair l.13751–13752), the premise C9-B's induction
  `exists_chargeCeiling_chamberFlowPairAgree_projected_of_step` concludes from its `hstep`.
* `eventually_exists_chargeCeiling_projectedAgree_le_two`,
  `eventually_exists_chargeCeiling_projectedScalarBounds_le_two`: the agreement and the scalar
  bounds through level two at the leaf's data, with no premise.
* `eventually_exists_chargeCeiling_projectedAgree_of_step`: the agreement up to the reference stop
  from the step comparison `hstep` at the leaf's data (the frame of the induction discharged);
  `eventually_exists_chargeCeiling_towerFineDensity_tunedPair_of_step`: `href` from `hstep`.

Nothing here is a claim about a mass gap.

## References

* QED3.tex (31a47c5): l.13494–13500, l.13646–13667, l.13738–13793, l.14830–14852, l.14961–14971,
  l.20854–20923.
-/

@[expose] public section

section ReferenceProjected

open Finset Filter Topology MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm EuclideanSpace CubicalCochain
open scoped Real

namespace AbelianGauge

open Extraction Polymer CubicalCell Parametrix ChamberDirac Localization SimpleGraph Matrix
  ExteriorAlgebra.WeightedEven

/-- REDUCTION, premise first: `hR`, at the leaf's data, for the masses and vacua produced at the
projected photon family `chamberFlowProjectedFamily` on the reference side `T_r` from the TOP tuned
pair `chamberTunedFlowPair L m (T_r + 1) …` (the pair `P_N(e)`, l.13738–13747): the mass window
`|m_i| ≤ e_i^{3/4-8ε}` at every level up to the reference stop (the mass clause of controlled,
l.13547–13550) and the vacuum bound `|ε^v_{k_*}| ≤ 5 c_fl e_{k_*}^{1/4-6ε}` at the stop
(eq:rgfl-common-bounds, l.13756–13762). In the print both follow from thm:rgfl-common-pair on
`R^*`; that is `eventually_exists_chargeCeiling_projectedScalarBounds_of_agree`.
**The premise `href` of the leaf reduction, from the trajectory at the projected photon family**
(QED3.tex 31a47c5 prop:term-remainder at `R = R^*`, l.14961–14971, with the reference torus run at
the projection of the top system, l.13494–13500): the conclusion is the binder `href` of
`exists_commonPair_referenceWick_le_of_referenceRemainder` (TerminalReferenceRemainder.lean)
character for character: for odd `L` with `61 c_X K_pol L^{-3/8+6/200} ≤ 1/16` and a reflection
eigenbasis, eventually in `m`, below a ceiling on `e √h`, at every cutoff with `K ≥ 3` and the
reference stop `j₁ + 1 = k_*(R^*)`, a terminal vacuum with the tuned bound and the remainder
identity of the reference tower density at the top tuned pair. The vacuum is the produced vacuum
at the stop. Proof:
`exists_constants_forall_towerFineDensity_eq_mul_one_add_of_producedFlowStopOf_projected` at
`ε = 1/200`, `α = 399/400`, `κ_d = 7κ₀ + 7` (its window at every `L ≥ 4⁸`), `p₀ = 9`, `p = 19`,
`r = 2`, the initial pair the top tuned pair; the photon constant of
`exists_abs_lineLandauMinimizer_one_single_le` enlarged so that `226 𝒮² ≤ C₀²` (`C_F = γ_F = 1`);
the stop conditions at the reference stop and the scale data below one ceiling
(`exists_chargeCeiling_stopConditions_reference_top`), the remainder radius
(`two_mul_exp_mul_le_of_four_mul_lt`), the cube relations (`cubeRelations_chamberFlowSide`,
`M₀ ≤ L^m` eventually in `m`), the polymer sums at `c_κ = K_pol`, the weights,
`c_fl = 61 c_X K_pol`, the curvature threshold `v_*^{19}`, the external families `𝔓 = 0`. Nothing
here is a claim about a mass gap. -/
theorem eventually_exists_chargeCeiling_towerFineDensity_tunedPair_of_projectedBounds {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
    (hR : ∀ (L : ℕ) [NeZero L] (hL : Odd L),
      61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 →
      ∀ {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)),
      IsReflectionEigenbasis bE →
      ∀ᶠ m in atTop, ∃ ē : ℝ, 0 < ē ∧ ∀ mbar : ℝ, 0 < mbar → mbar ≤ 1 → ∀ e : ℝ, 0 < e →
      e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ) ≤ ē →
      ∀ (vK : ℝ) (Tr : ℕ), vK = -Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)) →
      Tr + 1 = m + depthSizeExp L 2 vK 0 →
      ∀ (N K : ℕ), K = N + (Int.log L mbar⁻¹).toNat → 3 ≤ K →
      (∀ i ≤ stopLevel L m 2 Tr K vK,
        |(chamberFlowPairProducedOf ρ L m Tr K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7)
          mbar ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE)
          (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
            (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).1 i).1| ≤
          Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * orderedEpsilon)) ∧
      ∀ j₁ : ℕ, j₁ + 1 = stopLevel L m 2 Tr K vK →
        |chamberFlowPairVacuumOf ρ L m Tr K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7)
          mbar ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE)
          (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
            (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).1
          (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
            (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).2 (j₁ + 1)| ≤
          5 * (61 * (sizeConst * count₀)) *
            Real.exp (-depthLogCharge L vK (K - (j₁ + 1))) ^ (1 / 4 - 6 * orderedEpsilon)) :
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
            Real.exp (-depthLogCharge L vK (K - (j₁ + 1))) ^ (1 / 4 - 9 * orderedEpsilon)) := by
  have hε0 : (0 : ℝ) < orderedEpsilon := by norm_num [orderedEpsilon]
  have hε1 : orderedEpsilon ≤ 1 / 200 := by norm_num [orderedEpsilon]
  have hεα : 1 - orderedEpsilon < 399 / 400 := by norm_num [orderedEpsilon]
  have hε2 : orderedEpsilon ≤ 1 / 2 := by norm_num [orderedEpsilon]
  obtain ⟨𝒮, h𝒮, M₀, cδ, hcδ, HS⟩ :=
    exists_constants_forall_towerFineDensity_eq_mul_one_add_of_producedFlowStopOf_projected hρ hρ1
      (by norm_num : (0 : ℝ) ≤ 399 / 400) (by norm_num : (399 / 400 : ℝ) < 1)
  obtain ⟨CP0, γP, hγP, hLan0⟩ := exists_abs_lineLandauMinimizer_one_single_le (ι := Fin 3)
  have hbdc : 0 < boundaryDecayConst γP := by
    unfold boundaryDecayConst
    exact mul_pos (mul_pos (by norm_num) (Real.exp_pos _))
      (zero_lt_one.trans_le (one_le_latticeExpSum hγP))
  refine Exists.elim (⟨_, rfl⟩ : ∃ x : ℝ, x = max CP0 (√226 * 𝒮 / boundaryDecayConst γP))
    fun CPv hCPv ↦ ?_
  have hCP0v : CP0 ≤ CPv := by
    rw [hCPv]
    exact le_max_left _ _
  have hCPSv : √226 * 𝒮 / boundaryDecayConst γP ≤ CPv := by
    rw [hCPv]
    exact le_max_right _ _
  have h3 : 0 ≤ √226 * 𝒮 := mul_nonneg (Real.sqrt_nonneg _) (zero_le_one.trans h𝒮)
  have hCPv0 : 0 ≤ CPv := (div_nonneg h3 hbdc.le).trans hCPSv
  have hLan : ∀ (n N : ℕ) [NeZero n] [NeZero N], Odd n →
      ∀ (z' : Fin 3 → ZMod N) (ν : Fin 3) (y : Fin 3 → ZMod (n * N)) (μ : Fin 3),
        |(lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
            LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ) ⟨y, μ⟩| ≤
          CPv * (n : ℝ)⁻¹ *
            Real.exp (-(γP * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖)) :=
    fun n N _ _ _ z' ν y μ ↦ (hLan0 n N z' ν y μ).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCP0v
        (inv_nonneg.2 (Nat.cast_nonneg n))) (Real.exp_pos _).le)
  have hC0 : 1 ≤ terminalCalibConst CPv γP 1 1 :=
    one_le_terminalCalibConst CPv γP zero_le_one one_pos
  have h226 : 226 * 𝒮 ^ 2 ≤ terminalCalibConst CPv γP 1 1 ^ 2 := by
    have h1 : √226 * 𝒮 ≤ CPv * boundaryDecayConst γP := (div_le_iff₀ hbdc).1 hCPSv
    have h2 : CPv * boundaryDecayConst γP ≤ terminalCalibConst CPv γP 1 1 := by
      unfold terminalCalibConst
      exact (le_max_left _ _).trans (le_max_left _ _)
    calc 226 * 𝒮 ^ 2 = (√226 * 𝒮) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
      _ ≤ _ := pow_le_pow_left₀ h3 (h1.trans h2) 2
  have hcK0 : (0 : ℝ) ≤ count₀ := by
    unfold count₀
    positivity
  have hcfl0 : (0 : ℝ) ≤ orderedFluctuationConstant := by
    unfold orderedFluctuationConstant orderedVolumeConstant orderedKZero
    positivity
  have hκd0 : decay₀ ≤ 7 * decay₀ + 7 := by linarith only [Polymer.decay₀_nonneg]
  intro L _ hL hLfl κb _ bE hbE
  have hL8 := (four_pow_le_and_le_rpow_of_flowParameter hLfl).1
  have hL1 : 1 < L := lt_of_lt_of_le (by norm_num) hL8
  have hL2 : 2 ≤ L := le_trans (by norm_num) hL8
  have hL5 : 5 ≤ L := le_trans (by norm_num) hL8
  have hL1r : (1 : ℝ) < L := by exact_mod_cast hL1
  have hL8r : (8 : ℝ) ≤ L := by exact_mod_cast le_trans (by norm_num) hL8
  have hκd : (7 * decay₀ + 7 : ℝ) ≤ L * ((7 * decay₀ + 7) - 6 * decay₀ - 4) - 1 := by
    nlinarith only [mul_nonneg (sub_nonneg.2 hL8r)
      (by linarith only [Polymer.decay₀_nonneg] : (0 : ℝ) ≤ decay₀ + 3), Polymer.decay₀_nonneg]
  refine ((HS L hL bE hbE hLfl (7 * decay₀ + 7) le_rfl hκd orderedEpsilon hε0 hε1 hεα
      ((9 : ℕ) : ℝ)).and ((hR L hL hLfl bE hbE).and
      (((tendsto_pow_atTop_atTop_of_one_lt hL1r).eventually_ge_atTop M₀).and
        (eventually_ge_atTop 1)))).mono fun m hm ↦ ?_
  obtain ⟨ē₀, hē₀, H⟩ := hm.1 19
  obtain ⟨ē₁, hē₁, HR⟩ := hm.2.1
  have hM₀m : M₀ ≤ (L : ℝ) ^ m := hm.2.2.1
  have hm1 : 1 ≤ m := hm.2.2.2
  obtain ⟨eb, heb0, -, hebS, heb⟩ := exists_chargeCeiling_stopConditions_reference_top hε0 le_rfl
    hL2 m hC0 hcK0 (le_refl (0 : ℝ)) one_pos
  refine ⟨min (min eb ē₀) (min ē₁ (4 * cδ ^ 2)),
    lt_min (lt_min heb0 hē₀) (lt_min hē₁ (mul_pos (by norm_num) (pow_pos hcδ 2))), ?_⟩
  intro mbar hmbar hmbar1 e he hce vK Tr hvK hTr N K hKN hK3 j₁ hj₁
  have hh1 : (1 : ℝ) ≤ ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_pow _ _ (by omega)
  have hq : 0 < e * √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) :=
    mul_pos he (Real.sqrt_pos.2 (by linarith))
  have hexp : Real.exp (-vK) = e * √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) := by
    rw [hvK, neg_neg, Real.exp_log hq]
  have hEc : Real.exp (-vK) ≤ min (min eb ē₀) (min ē₁ (4 * cδ ^ 2)) := by
    rw [hexp]
    exact hce
  have hvKe : Real.exp (-vK) ≤ eb := hEc.trans ((min_le_left _ _).trans (min_le_left _ _))
  obtain ⟨-, hvK15, hscale, h31⟩ := scaleHypotheses_of_mem_terminalCeilingSet hebS hvKe
  have hvK1 : (1 : ℝ) ≤ vK := le_trans (by norm_num) hvK15
  have R₂ := stopLevel_scales_of_three_le (T := Tr + 1) hL1 hvK1 hscale h31 (Or.inl hTr) hK3
    hmbar
  have hj₂ : stopLevel L m 2 (Tr + 1) K vK - 1 + 1 = stopLevel L m 2 (Tr + 1) K vK :=
    Nat.sub_add_cancel R₂.2.2.1
  have Q := heb Tr K vK mbar hvKe hTr hK3 hmbar j₁ hj₁ _ hj₂
  have S₁ := Q.2.2.1
  have hv : ∀ t : ℕ, 0 ≤ depthLogCharge L vK t := fun t ↦
    le_trans (le_trans (by norm_num : (0 : ℝ) ≤ 15) hvK15) (le_depthLogCharge hL1.le t)
  have hEv : ∀ t : ℕ, Real.exp (-depthLogCharge L vK t) ≤ Real.exp (-vK) := fun t ↦
    (exp_neg_depthLogCharge_le (vK := vK) hL1.le (Nat.zero_le t)).trans_eq
      (by rw [depthLogCharge_zero])
  have hE4 : ∀ t : ℕ, Real.exp (-depthLogCharge L vK t) ≤ 4 * cδ ^ 2 := fun t ↦
    (hEv t).trans (hEc.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hE0 : ∀ t : ℕ, Real.exp (-depthLogCharge L vK t) ≤ ē₀ := fun t ↦
    (hEv t).trans (hEc.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hR23 := HR mbar hmbar hmbar1 e he
    (hce.trans ((min_le_right _ _).trans (min_le_left _ _))) vK Tr hvK hTr N K hKN hK3
  have hwpos : 0 < (terminalCalibConst CPv γP 1 1)⁻¹ *
      Real.exp (-depthLogCharge L vK (K - (j₁ + 1))) ^ (-(1 / 4) + orderedEpsilon) :=
    mul_pos (inv_pos.2 (zero_lt_one.trans_le hC0)) (Real.rpow_pos_of_pos (Real.exp_pos _) _)
  refine Exists.elim (⟨fun _ ↦ (terminalCalibConst CPv γP 1 1)⁻¹ *
      Real.exp (-depthLogCharge L vK (K - (j₁ + 1))) ^ (-(1 / 4) + orderedEpsilon),
      fun _ ↦ rfl⟩ :
      ∃ w : ((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K (j₁ + 1)))) ×
          (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℝ, ∀ g, w g = (terminalCalibConst CPv γP 1 1)⁻¹ *
        Real.exp (-depthLogCharge L vK (K - (j₁ + 1))) ^ (-(1 / 4) + orderedEpsilon))
    fun wt₁ hwt₁ ↦ ?_
  have : Fact (∀ g, 0 < wt₁ g) := ⟨fun g ↦ by rw [hwt₁ g]; exact hwpos⟩
  have hpol : ∀ y : Fin 3 → ZMod (L * chamberFlowSide L m Tr K (j₁ + 1)),
      ∑ Z ∈ connectedPolymers (L * chamberFlowSide L m Tr K (j₁ + 1)) with y ∈ Z,
        Real.exp (-(7 * decay₀ + 7) * size (L * chamberFlowSide L m Tr K (j₁ + 1)) Z) ≤
          count₀ :=
    fun y ↦ Polymer.sum_exp_neg_mul_size_le y _ (fun _ hX ↦
      ⟨(Finset.mem_filter.1 hX).2, mem_connectedPolymers.1 (Finset.mem_filter.1 hX).1⟩) hκd0
  have C₁ := cubeRelations_chamberFlowSide (T := Tr) (K := K) (j := j₁) hL hL5 hm1 hM₀m
  refine ⟨_, hR23.2 j₁ hj₁, fun θ A hA hdir ↦ ?_⟩
  exact H hCPv0 hγP hLan zero_le_one one_pos 2 Tr K vK mbar hvK1 le_rfl hscale h31 Q.2.1.1
    Q.2.1.2 hmbar (hE0 _)
    (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7) ρ bE
      mbar ((9 : ℕ) : ℝ) 2).1
    (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7) ρ bE
      mbar ((9 : ℕ) : ℝ) 2).2 hR23.1 (fun _ _ _ ↦ 0) (fun _ _ ↦ rfl) j₁ hj₁
    (depthLogCharge L vK (K - (j₁ + 1)) ^ 19) (pow_nonneg (hv _) 19) (Real.rpow_ofNat _ 19).ge
    (L * chamberFlowSide L m Tr K (j₁ + 1)) count₀ orderedFluctuationConstant wt₁
    (two_mul_exp_mul_le_of_four_mul_lt (hv _) hε2 hcδ S₁.2.2.2.1 (hE4 _)) S₁.2.2.2.1.le
    C₁.1 C₁.2.1 C₁.2.2.1 C₁.2.2.2.1 C₁.2.2.2.2.1 C₁.2.2.2.2.2 h226 hcK0 hcfl0 S₁.1 S₁.2.1
    S₁.2.2.1 hpol hwt₁ θ A hA hdir

/-- **The scalar bounds of eq:rgfl-common-bounds on the reference torus at a level where its mass
and vacuum agree with the top's** (QED3.tex 31a47c5 l.13756–13762, proof l.13790–13791: "The scalar
bounds are inherited from the top trajectory"): at the leaf's data, at every level `j ≤ k_*(R^*)`
at which the mass and the vacuum produced from the top tuned pair by the top torus's own flow (side
`T_r + 1`) equal those produced at the projected photon family (side `T_r`), the latter obey
`|m_j| ≤ ⅛ e_j^{3/4-8ε}` and `|ε^v_j| ≤ 5 c_fl e_j^{1/4-6ε}`, `c_fl = 61 c_X K_pol`. No premise.
Proof: the tuned bounds eq:rgfl-tuned-bounds of the top trajectory at every level up to the top
stop (`exists_chargeCeiling_chamberFlowPairProduced_controlled_of_rate` at `c = c_fl`, its charge
condition and scale data from `exists_chargeCeiling_stopConditions_reference_top`) and
`k_*(R^*) ≤ k_top` (`stopLevel_reference_le_top`). The proof reads the equality of the vacua, not
only of the masses: the vacuum recursion multiplies by `L³` at each level, and the top's initial
vacuum eq:rgfl-backward-vacuum is built from the top's extractions. Nothing here is a claim about a
mass gap. -/
theorem eventually_exists_chargeCeiling_forall_projectedScalarBounds_of_eq {ρ : ℝ}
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
    ∀ j ≤ stopLevel L m 2 Tr K vK,
      (chamberFlowPairProduced ρ L m (Tr + 1) K vK orderedEpsilon (399 / 400)
        (7 * decay₀ + 7) bE mbar ((9 : ℕ) : ℝ)
        (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
          (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).1 j).1 =
        (chamberFlowPairProducedOf ρ L m Tr K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7)
          mbar ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE)
          (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
            (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).1 j).1 →
      chamberFlowPairVacuum ρ L m (Tr + 1) K vK orderedEpsilon (399 / 400)
        (7 * decay₀ + 7) bE mbar ((9 : ℕ) : ℝ)
        (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
          (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).1
        (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
          (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).2 j =
        chamberFlowPairVacuumOf ρ L m Tr K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7)
          mbar ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE)
          (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
            (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).1
          (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
            (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).2 j →
      |(chamberFlowPairProducedOf ρ L m Tr K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7)
        mbar ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE)
        (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
          (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).1 j).1| ≤
        1 / 8 * Real.exp (-depthLogCharge L vK (K - j)) ^ (3 / 4 - 8 * orderedEpsilon) ∧
      |chamberFlowPairVacuumOf ρ L m Tr K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7)
        mbar ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE)
        (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
          (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).1
        (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
          (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).2 j| ≤
        5 * (61 * (sizeConst * count₀)) *
          Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 6 * orderedEpsilon) := by
  have hε0 : (0 : ℝ) < orderedEpsilon := by norm_num [orderedEpsilon]
  have hε1 : orderedEpsilon ≤ 1 / 200 := by norm_num [orderedEpsilon]
  have hεα : 1 - orderedEpsilon < 399 / 400 := by norm_num [orderedEpsilon]
  have hcfl := orderedFluctuationConstant_eq_sizeConst_mul_count₀
  intro L _ hL hLfl κb _ bE hbE
  have hL8 := (four_pow_le_and_le_rpow_of_flowParameter hLfl).1
  have hL1 : 1 < L := lt_of_lt_of_le (by norm_num) hL8
  have hL2 : 2 ≤ L := le_trans (by norm_num) hL8
  have hL8r : (8 : ℝ) ≤ L := by exact_mod_cast le_trans (by norm_num) hL8
  have hκd : (7 * decay₀ + 7 : ℝ) ≤ L * ((7 * decay₀ + 7) - 6 * decay₀ - 4) - 1 := by
    nlinarith only [mul_nonneg (sub_nonneg.2 hL8r)
      (by linarith only [Polymer.decay₀_nonneg] : (0 : ℝ) ≤ decay₀ + 3), Polymer.decay₀_nonneg]
  refine (exists_chargeCeiling_chamberFlowPairProduced_controlled_of_rate hρ hρ1.le L hL
      (by norm_num : (0 : ℝ) ≤ 399 / 400) (by norm_num : (399 / 400 : ℝ) < 1) bE hbE hLfl
      (7 * decay₀ + 7) le_rfl hκd orderedEpsilon hε0 hε1 hεα).mono fun m hm ↦ ?_
  obtain ⟨ē₀, hē₀, H⟩ := hm ((9 : ℕ) : ℝ)
  obtain ⟨eb, heb0, -, hebS, heb⟩ := exists_chargeCeiling_stopConditions_reference_top hε0 le_rfl
    hL2 m (le_refl (1 : ℝ)) (le_refl (0 : ℝ)) (le_refl (0 : ℝ)) one_pos
  refine ⟨min eb ē₀, lt_min heb0 hē₀, ?_⟩
  intro mbar hmbar hmbar1 e he hce vK Tr hvK hTr N K hKN hK3 j hj hAm hAv
  have hh1 : (1 : ℝ) ≤ ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_pow _ _ (by omega)
  have hq : 0 < e * √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) :=
    mul_pos he (Real.sqrt_pos.2 (by linarith))
  have hexp : Real.exp (-vK) = e * √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) := by
    rw [hvK, neg_neg, Real.exp_log hq]
  have hEc : Real.exp (-vK) ≤ min eb ē₀ := by
    rw [hexp]
    exact hce
  have hvKe : Real.exp (-vK) ≤ eb := hEc.trans (min_le_left _ _)
  obtain ⟨-, hvK15, hscale, h31⟩ := scaleHypotheses_of_mem_terminalCeilingSet hebS hvKe
  have hvK1 : (1 : ℝ) ≤ vK := le_trans (by norm_num) hvK15
  have R₁ := stopLevel_scales_of_three_le (T := Tr) hL1 hvK1 hscale h31 (Or.inr hTr) hK3 hmbar
  have R₂ := stopLevel_scales_of_three_le (T := Tr + 1) hL1 hvK1 hscale h31 (Or.inl hTr) hK3
    hmbar
  have hj₁ : stopLevel L m 2 Tr K vK - 1 + 1 = stopLevel L m 2 Tr K vK :=
    Nat.sub_add_cancel R₁.2.2.1
  have hj₂ : stopLevel L m 2 (Tr + 1) K vK - 1 + 1 = stopLevel L m 2 (Tr + 1) K vK :=
    Nat.sub_add_cancel R₂.2.2.1
  have Q := heb Tr K vK mbar hvKe hTr hK3 hmbar _ hj₁ _ hj₂
  have S₂ := Q.2.2.2.2
  have hstop : stopLevel L m 2 Tr K vK ≤ stopLevel L m 2 (Tr + 1) K vK :=
    stopLevel_reference_le_top hL1 (lt_of_lt_of_le one_pos hvK1) hscale hTr hTr hK3
  have hEv : ∀ t : ℕ, Real.exp (-depthLogCharge L vK t) ≤ Real.exp (-vK) := fun t ↦
    (exp_neg_depthLogCharge_le (vK := vK) hL1.le (Nat.zero_le t)).trans_eq
      (by rw [depthLogCharge_zero])
  obtain ⟨h0, -, -, -, -, -, h6, -⟩ := H 2 (Tr + 1) K vK mbar orderedFluctuationConstant
    (fun j ↦ Real.exp (-depthLogCharge L vK (K - j))) rfl S₂.2.2.2.2.2.2.2 hvK15 le_rfl hscale h31
    Q.2.2.2.1.1 Q.2.2.2.1.2 hcfl.ge (by norm_num) hmbar
    ((hEv _).trans (hEc.trans (min_le_right _ _)))
  have hb := h6 j (hj.trans hstop)
  rw [← hAm, ← hAv, h0]
  exact ⟨hb.1, hb.2.2.2.trans_eq (by rw [hcfl])⟩

/-- REDUCTION, premise first: `hagree`, at the leaf's data, up to the reference stop the masses and
vacua produced from the top tuned pair by the top torus's own flow (side `T_r + 1`) and by the flow
at the projected photon family (side `T_r`) are equal (thm:rgfl-common-pair, QED3.tex 31a47c5
l.13751–13752: "Up to its stop, its mass and vacuum sequence agree with those on the top torus";
the scalar part of the conclusion of `exists_chargeCeiling_chamberFlowPairAgree_projected_of_step`,
a reduction on the step comparison `hstep`, owed on C9-B's route; at the levels `≤ 2` it is
`eventually_exists_chargeCeiling_projectedAgree_le_two`).
**The scalar bounds of eq:rgfl-common-bounds on the reference torus** (QED3.tex 31a47c5
l.13756–13762, proof l.13790–13791): at every level `j ≤ k_*(R^*)` the mass and the vacuum
produced at the projected sequence from the top tuned pair obey `|m_j| ≤ ⅛ e_j^{3/4-8ε}` and
`|ε^v_j| ≤ 5 c_fl e_j^{1/4-6ε}`, `c_fl = 61 c_X K_pol`.
Proof: `eventually_exists_chargeCeiling_forall_projectedScalarBounds_of_eq` at every level. Nothing
here is a claim about a mass gap. -/
theorem eventually_exists_chargeCeiling_projectedScalarBounds_of_agree {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
    (hagree : ∀ (L : ℕ) [NeZero L] (hL : Odd L),
      61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 →
      ∀ {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)),
      IsReflectionEigenbasis bE →
      ∀ᶠ m in atTop, ∃ ē : ℝ, 0 < ē ∧ ∀ mbar : ℝ, 0 < mbar → mbar ≤ 1 → ∀ e : ℝ, 0 < e →
      e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ) ≤ ē →
      ∀ (vK : ℝ) (Tr : ℕ), vK = -Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)) →
      Tr + 1 = m + depthSizeExp L 2 vK 0 →
      ∀ (N K : ℕ), K = N + (Int.log L mbar⁻¹).toNat → 3 ≤ K →
      ∀ j ≤ stopLevel L m 2 Tr K vK,
        (chamberFlowPairProduced ρ L m (Tr + 1) K vK orderedEpsilon (399 / 400)
          (7 * decay₀ + 7) bE mbar ((9 : ℕ) : ℝ)
          (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
            (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).1 j).1 =
          (chamberFlowPairProducedOf ρ L m Tr K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7)
            mbar ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE)
            (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
              (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).1 j).1 ∧
        chamberFlowPairVacuum ρ L m (Tr + 1) K vK orderedEpsilon (399 / 400)
          (7 * decay₀ + 7) bE mbar ((9 : ℕ) : ℝ)
          (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
            (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).1
          (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
            (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).2 j =
          chamberFlowPairVacuumOf ρ L m Tr K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7)
            mbar ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE)
            (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
              (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).1
            (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
              (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).2 j) :
    ∀ (L : ℕ) [NeZero L] (hL : Odd L),
    61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 →
    ∀ {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)),
    IsReflectionEigenbasis bE →
    ∀ᶠ m in atTop, ∃ ē : ℝ, 0 < ē ∧ ∀ mbar : ℝ, 0 < mbar → mbar ≤ 1 → ∀ e : ℝ, 0 < e →
    e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ) ≤ ē →
    ∀ (vK : ℝ) (Tr : ℕ), vK = -Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)) →
    Tr + 1 = m + depthSizeExp L 2 vK 0 →
    ∀ (N K : ℕ), K = N + (Int.log L mbar⁻¹).toNat → 3 ≤ K →
    ∀ j ≤ stopLevel L m 2 Tr K vK,
      |(chamberFlowPairProducedOf ρ L m Tr K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7)
        mbar ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE)
        (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
          (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).1 j).1| ≤
        1 / 8 * Real.exp (-depthLogCharge L vK (K - j)) ^ (3 / 4 - 8 * orderedEpsilon) ∧
      |chamberFlowPairVacuumOf ρ L m Tr K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7)
        mbar ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE)
        (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
          (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).1
        (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
          (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).2 j| ≤
        5 * (61 * (sizeConst * count₀)) *
          Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 6 * orderedEpsilon) := by
  intro L _ hL hLfl κb _ bE hbE
  filter_upwards [eventually_exists_chargeCeiling_forall_projectedScalarBounds_of_eq hρ hρ1 L hL
    hLfl bE hbE, hagree L hL hLfl bE hbE] with m h₁ h₂
  obtain ⟨ē₁, hē₁, H₁⟩ := h₁
  obtain ⟨ē₂, hē₂, H₂⟩ := h₂
  refine ⟨min ē₁ ē₂, lt_min hē₁ hē₂,
    fun mbar hmbar hmbar1 e he hce vK Tr hvK hTr N K hKN hK3 j hj ↦ ?_⟩
  have hA := H₂ mbar hmbar hmbar1 e he (hce.trans (min_le_right _ _)) vK Tr hvK hTr N K hKN hK3
    j hj
  exact H₁ mbar hmbar hmbar1 e he (hce.trans (min_le_left _ _)) vK Tr hvK hTr N K hKN hK3 j hj
    hA.1 hA.2

/-- REDUCTION, premise first: `hagree`, the scalar agreement of thm:rgfl-common-pair at the leaf's
data (QED3.tex 31a47c5 l.13751–13752; the premise of
`eventually_exists_chargeCeiling_projectedScalarBounds_of_agree`), whose instance is owed by the
step comparison `hstep` of `exists_chargeCeiling_chamberFlowPairAgree_projected_of_step` (C9-B);
no other premise.
**The premise `href` of the leaf reduction from the agreement of the reference trajectory at the
projected photon family with the top's** (QED3.tex 31a47c5 prop:term-remainder at `R = R^*`,
l.14961–14971, with thm:rgfl-common-pair l.13749–13793 and l.13494–13500): the conclusion is the
binder `href` of `exists_commonPair_referenceWick_le_of_referenceRemainder` character for character.
Proof: `eventually_exists_chargeCeiling_towerFineDensity_tunedPair_of_projectedBounds` with its
mass window and terminal vacuum bound from
`eventually_exists_chargeCeiling_projectedScalarBounds_of_agree`. Nothing here is a claim about a
mass gap. -/
theorem eventually_exists_chargeCeiling_towerFineDensity_tunedPair_of_projectedAgree {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
    (hagree : ∀ (L : ℕ) [NeZero L] (hL : Odd L),
      61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 →
      ∀ {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)),
      IsReflectionEigenbasis bE →
      ∀ᶠ m in atTop, ∃ ē : ℝ, 0 < ē ∧ ∀ mbar : ℝ, 0 < mbar → mbar ≤ 1 → ∀ e : ℝ, 0 < e →
      e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ) ≤ ē →
      ∀ (vK : ℝ) (Tr : ℕ), vK = -Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)) →
      Tr + 1 = m + depthSizeExp L 2 vK 0 →
      ∀ (N K : ℕ), K = N + (Int.log L mbar⁻¹).toNat → 3 ≤ K →
      ∀ j ≤ stopLevel L m 2 Tr K vK,
        (chamberFlowPairProduced ρ L m (Tr + 1) K vK orderedEpsilon (399 / 400)
          (7 * decay₀ + 7) bE mbar ((9 : ℕ) : ℝ)
          (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
            (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).1 j).1 =
          (chamberFlowPairProducedOf ρ L m Tr K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7)
            mbar ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE)
            (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
              (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).1 j).1 ∧
        chamberFlowPairVacuum ρ L m (Tr + 1) K vK orderedEpsilon (399 / 400)
          (7 * decay₀ + 7) bE mbar ((9 : ℕ) : ℝ)
          (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
            (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).1
          (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
            (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).2 j =
          chamberFlowPairVacuumOf ρ L m Tr K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7)
            mbar ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE)
            (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
              (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).1
            (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
              (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).2 j) :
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
  eventually_exists_chargeCeiling_towerFineDensity_tunedPair_of_projectedBounds hρ hρ1
    fun L _ hL hLfl _ _ bE hbE ↦
      (eventually_exists_chargeCeiling_projectedScalarBounds_of_agree hρ hρ1 hagree L hL hLfl bE
        hbE).mono fun _ hm ↦ hm.elim fun ē hē ↦ ⟨ē, hē.1,
          fun mbar hmbar hmbar1 e he hce vK Tr hvK hTr N K hKN hK3 ↦
            ⟨fun i hi ↦ (hē.2 mbar hmbar hmbar1 e he hce vK Tr hvK hTr N K hKN hK3 i hi).1.trans
                (mul_le_of_le_one_left (Real.rpow_nonneg (Real.exp_pos _).le _) (by norm_num)),
              fun j₁ hj₁ ↦
                (hē.2 mbar hmbar hmbar1 e he hce vK Tr hvK hTr N K hKN hK3 (j₁ + 1) hj₁.le).2⟩⟩

/-- **The scalar agreement of thm:rgfl-common-pair through level two at the leaf's data** (QED3.tex
31a47c5 thm:rgfl-common-pair l.13751–13752 at the levels `j ≤ 2`; the recursion l.13527–13531):
at the leaf's data, eventually in `m` and below a ceiling on `e √h`, the masses and vacua produced
from the top tuned pair by the top torus's own flow (side `T_r + 1`) and by the flow at the
projected photon family (side `T_r`) are equal at every level `j ≤ 2`. No premise: the frame of
`exists_chargeCeiling_chamberFlowPairProduced_fst_eq_projected_of_le_two` is discharged at the
leaf's data (the volume condition `chamberFlowLevelZero_data`, the level-zero data
`chamberFlowLevelData_of_lt_stopLevel`, the side condition at level one from
`lt_mul_chamberFlowSide`, the initial mass bound from the top's tuned bounds
`exists_chargeCeiling_chamberFlowPairProduced_controlled_of_rate`). This is the premise of
`eventually_exists_chargeCeiling_projectedScalarBounds_of_agree` at its first levels, met at the
produced data of the two flows (at level two the masses read the extraction of the level-one
activities). NARROWER THAN THE PRINT: the levels `≤ 2` only. Nothing here is a claim about a mass
gap. -/
theorem eventually_exists_chargeCeiling_projectedAgree_le_two {ρ : ℝ}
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
    ∀ j ≤ 2,
      (chamberFlowPairProduced ρ L m (Tr + 1) K vK orderedEpsilon (399 / 400)
        (7 * decay₀ + 7) bE mbar ((9 : ℕ) : ℝ)
        (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
          (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).1 j).1 =
        (chamberFlowPairProducedOf ρ L m Tr K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7)
          mbar ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE)
          (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
            (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).1 j).1 ∧
      chamberFlowPairVacuum ρ L m (Tr + 1) K vK orderedEpsilon (399 / 400)
        (7 * decay₀ + 7) bE mbar ((9 : ℕ) : ℝ)
        (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
          (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).1
        (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
          (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).2 j =
        chamberFlowPairVacuumOf ρ L m Tr K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7)
          mbar ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE)
          (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
            (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).1
          (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
            (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).2 j := by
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
  refine ((exists_chargeCeiling_chamberFlowPairProduced_fst_eq_projected_of_le_two hρ hρ1.le L hL
      hL8 (by norm_num : (0 : ℝ) ≤ 399 / 400) (by norm_num : (399 / 400 : ℝ) < 1) bE hbE
      (7 * decay₀ + 7) le_rfl hκd orderedEpsilon hε0 hε1).and
    (exists_chargeCeiling_chamberFlowPairProduced_controlled_of_rate hρ hρ1.le L hL
      (by norm_num : (0 : ℝ) ≤ 399 / 400) (by norm_num : (399 / 400 : ℝ) < 1) bE hbE hLfl
      (7 * decay₀ + 7) le_rfl hκd orderedEpsilon hε0 hε1 hεα)).mono fun m hm ↦ ?_
  obtain ⟨ē₀, hē₀, HA⟩ := hm.1 ((9 : ℕ) : ℝ)
  obtain ⟨ē₁, hē₁, H⟩ := hm.2 ((9 : ℕ) : ℝ)
  obtain ⟨eb, heb0, -, hebS, heb⟩ := exists_chargeCeiling_stopConditions_reference_top hε0 le_rfl
    hL2 m (le_refl (1 : ℝ)) (le_refl (0 : ℝ)) (le_refl (0 : ℝ)) one_pos
  refine ⟨min eb (min ē₀ ē₁), lt_min heb0 (lt_min hē₀ hē₁), ?_⟩
  intro mbar hmbar hmbar1 e he hce vK Tr hvK hTr N K hKN hK3 j hj
  have hh1 : (1 : ℝ) ≤ ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_pow _ _ (by omega)
  have hq : 0 < e * √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) :=
    mul_pos he (Real.sqrt_pos.2 (by linarith))
  have hexp : Real.exp (-vK) = e * √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) := by
    rw [hvK, neg_neg, Real.exp_log hq]
  have hEc : Real.exp (-vK) ≤ min eb (min ē₀ ē₁) := by
    rw [hexp]
    exact hce
  have hvKe : Real.exp (-vK) ≤ eb := hEc.trans (min_le_left _ _)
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
  obtain ⟨h0, -, -, -, -, -, h6, -⟩ := H 2 (Tr + 1) K vK mbar orderedFluctuationConstant
    (fun j ↦ Real.exp (-depthLogCharge L vK (K - j))) rfl S₂.2.2.2.2.2.2.2 hvK15 le_rfl hscale h31
    Q.2.2.2.1.1 Q.2.2.2.1.2 hcfl.ge (by norm_num) hmbar
    ((hEv _).trans (hEc.trans ((min_le_right _ _).trans (min_le_right _ _))))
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
  have hside : L + 1 + 14 * (2 * L + 1) < L * chamberFlowSide L m Tr K (0 + 1) := by
    have h := lt_mul_chamberFlowSide (K := K) (j := 0 + 1) hL13 hL hvK0 hscale h31 Q.2.1.1
      (by omega)
    omega
  exact HA Tr K vK mbar hmbar ((hEv K).trans (hEc.trans ((min_le_right _ _).trans
    (min_le_left _ _)))) hvol _ hμ0 hnd hside _ j hj

/-- **The scalar bounds of eq:rgfl-common-bounds on the reference torus through level two at the
leaf's data** (QED3.tex 31a47c5 l.13756–13762 at the levels `j ≤ 2`): at every level `j ≤ 2` below
the reference stop, the mass and the vacuum produced at the projected photon family from the top
tuned pair obey `|m_j| ≤ ⅛ e_j^{3/4-8ε}` and `|ε^v_j| ≤ 5 c_fl e_j^{1/4-6ε}`. No premise:
`eventually_exists_chargeCeiling_forall_projectedScalarBounds_of_eq` at the agreement
`eventually_exists_chargeCeiling_projectedAgree_le_two`. NARROWER THAN THE PRINT: the levels `≤ 2`
only. Nothing here is a claim about a mass gap. -/
theorem eventually_exists_chargeCeiling_projectedScalarBounds_le_two {ρ : ℝ}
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
    ∀ j ≤ 2, j ≤ stopLevel L m 2 Tr K vK →
      |(chamberFlowPairProducedOf ρ L m Tr K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7)
        mbar ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE)
        (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
          (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).1 j).1| ≤
        1 / 8 * Real.exp (-depthLogCharge L vK (K - j)) ^ (3 / 4 - 8 * orderedEpsilon) ∧
      |chamberFlowPairVacuumOf ρ L m Tr K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7)
        mbar ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE)
        (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
          (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).1
        (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
          (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).2 j| ≤
        5 * (61 * (sizeConst * count₀)) *
          Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 6 * orderedEpsilon) := by
  intro L _ hL hLfl κb _ bE hbE
  filter_upwards [eventually_exists_chargeCeiling_forall_projectedScalarBounds_of_eq hρ hρ1 L hL
    hLfl bE hbE, eventually_exists_chargeCeiling_projectedAgree_le_two hρ hρ1 L hL hLfl bE hbE]
    with m h₁ h₂
  obtain ⟨ē₁, hē₁, H₁⟩ := h₁
  obtain ⟨ē₂, hē₂, H₂⟩ := h₂
  refine ⟨min ē₁ ē₂, lt_min hē₁ hē₂,
    fun mbar hmbar hmbar1 e he hce vK Tr hvK hTr N K hKN hK3 j hj2 hj ↦ ?_⟩
  have hA := H₂ mbar hmbar hmbar1 e he (hce.trans (min_le_right _ _)) vK Tr hvK hTr N K hKN hK3
    j hj2
  exact H₁ mbar hmbar hmbar1 e he (hce.trans (min_le_left _ _)) vK Tr hvK hTr N K hKN hK3 j hj
    hA.1 hA.2

open Classical in
/-- REDUCTION, premise first: `hstep`, at the leaf's data, the step comparison of
`exists_chargeCeiling_chamberFlowPairAgree_projected_of_step` along the top torus's own flow (side
`T_r + 1`) and the flow at the projected photon family (side `T_r`) from the top tuned mass, at
the levels `1 ≤ i + 1 < k_*(R^*)`: if the produced masses at the level `i + 1` are equal and the
produced activities agree on flat polymers, the outgoing activities of the two pair steps at the
common mass agree on flat polymers (thm:rgcov-step-comparison at `k ≥ 1`, QED3.tex 31a47c5
l.13179–13193; owed on C9-B's route, reduced there by
`chamberFlowPairAgree_stepSuccOf_of_agreeOnFlat`).
**The scalar agreement of thm:rgfl-common-pair at the leaf's data from the step comparison**
(QED3.tex 31a47c5 thm:rgfl-common-pair l.13751–13752, proof l.13779–13789): up to the reference
stop, the masses and vacua produced from the top tuned pair by the two flows are equal. Proof:
`exists_chargeCeiling_chamberFlowPairAgree_projected_of_step` at `T = T_r`, `μ` the top tuned mass,
`k = k_*(R^*)`, the initial vacuum the top tuned vacuum; its frame discharged at the leaf's data
(the volume condition `chamberFlowLevelZero_data`, the level-zero data
`chamberFlowLevelData_of_lt_stopLevel`, the side conditions from `lt_mul_chamberFlowSide`, the
initial mass bound from the top's tuned bounds
`exists_chargeCeiling_chamberFlowPairProduced_controlled_of_rate`); level `0` by definition. Nothing
here is a claim about a mass gap. -/
theorem eventually_exists_chargeCeiling_projectedAgree_of_step {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
    (hstep : ∀ (L : ℕ) [NeZero L] (hL : Odd L),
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
                (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).1 (i + 1)).2)) :
    ∀ (L : ℕ) [NeZero L] (hL : Odd L),
    61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 →
    ∀ {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)),
    IsReflectionEigenbasis bE →
    ∀ᶠ m in atTop, ∃ ē : ℝ, 0 < ē ∧ ∀ mbar : ℝ, 0 < mbar → mbar ≤ 1 → ∀ e : ℝ, 0 < e →
    e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ) ≤ ē →
    ∀ (vK : ℝ) (Tr : ℕ), vK = -Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)) →
    Tr + 1 = m + depthSizeExp L 2 vK 0 →
    ∀ (N K : ℕ), K = N + (Int.log L mbar⁻¹).toNat → 3 ≤ K →
    ∀ j ≤ stopLevel L m 2 Tr K vK,
      (chamberFlowPairProduced ρ L m (Tr + 1) K vK orderedEpsilon (399 / 400)
        (7 * decay₀ + 7) bE mbar ((9 : ℕ) : ℝ)
        (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
          (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).1 j).1 =
        (chamberFlowPairProducedOf ρ L m Tr K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7)
          mbar ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE)
          (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
            (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).1 j).1 ∧
      chamberFlowPairVacuum ρ L m (Tr + 1) K vK orderedEpsilon (399 / 400)
        (7 * decay₀ + 7) bE mbar ((9 : ℕ) : ℝ)
        (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
          (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).1
        (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
          (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).2 j =
        chamberFlowPairVacuumOf ρ L m Tr K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7)
          mbar ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE)
          (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
            (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).1
          (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
            (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).2 j := by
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
  refine (((exists_chargeCeiling_chamberFlowPairAgree_projected_of_step hρ hρ1.le L hL hL8
      (by norm_num : (0 : ℝ) ≤ 399 / 400) (by norm_num : (399 / 400 : ℝ) < 1) bE hbE
      (7 * decay₀ + 7) le_rfl hκd orderedEpsilon hε0 hε1).and
    (exists_chargeCeiling_chamberFlowPairProduced_controlled_of_rate hρ hρ1.le L hL
      (by norm_num : (0 : ℝ) ≤ 399 / 400) (by norm_num : (399 / 400 : ℝ) < 1) bE hbE hLfl
      (7 * decay₀ + 7) le_rfl hκd orderedEpsilon hε0 hε1 hεα)).and
    (hstep L hL hLfl bE hbE)).mono fun m hm ↦ ?_
  obtain ⟨ē₀, hē₀, HA⟩ := hm.1.1 ((9 : ℕ) : ℝ)
  obtain ⟨ē₁, hē₁, H⟩ := hm.1.2 ((9 : ℕ) : ℝ)
  obtain ⟨ē₂, hē₂, HS⟩ := hm.2
  obtain ⟨eb, heb0, -, hebS, heb⟩ := exists_chargeCeiling_stopConditions_reference_top hε0 le_rfl
    hL2 m (le_refl (1 : ℝ)) (le_refl (0 : ℝ)) (le_refl (0 : ℝ)) one_pos
  refine ⟨min (min eb ē₀) (min ē₁ ē₂), lt_min (lt_min heb0 hē₀) (lt_min hē₁ hē₂), ?_⟩
  intro mbar hmbar hmbar1 e he hce vK Tr hvK hTr N K hKN hK3 j hj
  have hh1 : (1 : ℝ) ≤ ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_pow _ _ (by omega)
  have hq : 0 < e * √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) :=
    mul_pos he (Real.sqrt_pos.2 (by linarith))
  have hexp : Real.exp (-vK) = e * √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) := by
    rw [hvK, neg_neg, Real.exp_log hq]
  have hEc : Real.exp (-vK) ≤ min (min eb ē₀) (min ē₁ ē₂) := by
    rw [hexp]
    exact hce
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
  obtain ⟨h0, -, -, -, -, -, h6, -⟩ := H 2 (Tr + 1) K vK mbar orderedFluctuationConstant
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
  rcases j with _ | j
  · exact ⟨rfl, rfl⟩
  · exact (HA Tr K vK mbar hmbar ((hEv K).trans (hEc.trans ((min_le_left _ _).trans
      (min_le_right _ _)))) hvol _ hμ0 hnd _
      (HS mbar hmbar hmbar1 e he (hce.trans ((min_le_right _ _).trans (min_le_right _ _))) vK Tr
        hvK hTr N K hKN hK3)
      (fun i hi ↦ by
        have h := lt_mul_chamberFlowSide (K := K) (j := i + 1) hL13 hL hvK0 hscale h31 Q.2.1.1
          (by omega)
        omega) _ j hj).2

open Classical in
/-- REDUCTION, premise first: `hstep`, the step comparison at the leaf's data, the premise of
`eventually_exists_chargeCeiling_projectedAgree_of_step` (C9-B's route); no other premise.
**The premise `href` of the leaf reduction from the step comparison** (QED3.tex 31a47c5
prop:term-remainder at `R = R^*`, l.14961–14971, with thm:rgfl-common-pair l.13749–13793): the
conclusion is the binder `href` of `exists_commonPair_referenceWick_le_of_referenceRemainder`
character for character. Proof:
`eventually_exists_chargeCeiling_towerFineDensity_tunedPair_of_projectedAgree` at
`eventually_exists_chargeCeiling_projectedAgree_of_step`. Nothing here is a claim about a mass
gap. -/
theorem eventually_exists_chargeCeiling_towerFineDensity_tunedPair_of_step {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
    (hstep : ∀ (L : ℕ) [NeZero L] (hL : Odd L),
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
                (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).1 (i + 1)).2)) :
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
  eventually_exists_chargeCeiling_towerFineDensity_tunedPair_of_projectedAgree hρ hρ1
    (eventually_exists_chargeCeiling_projectedAgree_of_step hρ hρ1 hstep)


end AbelianGauge

end ReferenceProjected
