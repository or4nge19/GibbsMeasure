/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairAgreeLeaf
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberTunedPairSlopeOne

/-!
# The top tuned pair is controlled on the reference torus at the projected family

QED3_supplement.tex 4c4750b, proof of Proposition 6.3, Step 7 (l.5121): "the tuned pair of `m_b`
has `|m_k| ≤ w_k/8` and is controlled on `R`", for a torus `R` of the scheme of the class below
its top side. On the reference torus `R^* = R_top/L` the flow of the scheme is the flow at the
projection of the top photon family (`chamberFlowProjectedFamily`; QED3.tex 31a47c5
l.13494–13500), not the reference torus's own flow. This file owns:

* `eventually_exists_chargeCeiling_abs_chamberFlowPairProducedOf_projected_tunedFlowPair_le`:
  from the top tuned mass, the masses produced on the reference torus at the projected family
  lie in the windows `w_j/8` at every level up to the reference stop.

NARROWER THAN THE PRINT: the photon family only (the fermion families are those of each torus);
the constants `ε = 1/200`, `α = 399/400`, `κ_d = 7κ₀ + 7`, `p₀ = 9`, `r = 2` of the common pair
theorem it rests on. Nothing here is a claim about a mass gap.

## References

* QED3_supplement.tex 4c4750b: Proposition 6.3 (d) l.4957–4964, proof Step 7 l.5114–5127.
* QED3.tex 31a47c5: thm:rgfl-common-pair l.13749–13793.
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
/-- NO PREMISE. FRAME, said first: that of the common pair theorem at the leaf's data (odd `L`
with `61 c_X K_pol L^{-3/8+6/200} ≤ 1/16`, a reflection eigenbasis, eventually in `m`, a ceiling
on `e √h`, the constants `ε = 1/200`, `α = 399/400`, `κ_d = 7κ₀ + 7`, `p₀ = 9`, `r = 2`).
**The top tuned pair is controlled on the reference torus** (QED3_supplement.tex 4c4750b
l.5121, with QED3.tex 31a47c5 thm:rgfl-common-pair l.13749–13752): for `0 < m̄ ≤ 1`, the
reference side `T_r + 1 = m + i_0` and `K = N + log_L h ≥ 3`, the masses produced on the
reference torus at the projected photon family from the TOP tuned mass satisfy
`|m_j| ≤ w_j/8`, `w_j = e_j^{3/4-8ε}`, at every level `j ≤ k_*(R^*)`. Proof: up to the reference
stop these masses are the top torus's own (`eventually_exists_chargeCeiling_projectedAgree_of_step`
with its premise `eventually_exists_chargeCeiling_chamberFlowPairAgree_stepSucc_projected`), the
top's are in `w_j/8` up to the top stop
(`eventually_exists_chargeCeiling_chamberTunedPair_slope_one`), and the reference stop is not
above the top stop (`stopLevel_reference_le_top`). The flow is the one at
`chamberFlowProjectedFamily`, NOT the reference torus's own flow, for which no such bound at the
top tuned mass is known. -/
theorem eventually_exists_chargeCeiling_abs_chamberFlowPairProducedOf_projected_tunedFlowPair_le
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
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
      |(chamberFlowPairProducedOf ρ L m Tr K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7)
          mbar ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE)
          (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
            (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).1 j).1| ≤
        1 / 8 * Real.exp (-depthLogCharge L vK (K - j)) ^ (3 / 4 - 8 * orderedEpsilon) := by
  intro L _ hL hLfl κb _ bE hbE
  have hε0 : (0 : ℝ) < orderedEpsilon := by norm_num [orderedEpsilon]
  have hε1 : orderedEpsilon ≤ 1 / 200 := by norm_num [orderedEpsilon]
  have hεα : 1 - orderedEpsilon < 399 / 400 := by norm_num [orderedEpsilon]
  have hL8 := (four_pow_le_and_le_rpow_of_flowParameter hLfl).1
  have hL1 : 1 < L := lt_of_lt_of_le (by norm_num) hL8
  have hL8r : (8 : ℝ) ≤ L := by exact_mod_cast le_trans (by norm_num) hL8
  have hκd : (7 * decay₀ + 7 : ℝ) ≤ L * ((7 * decay₀ + 7) - 6 * decay₀ - 4) - 1 := by
    nlinarith only [mul_nonneg (sub_nonneg.2 hL8r)
      (by linarith only [Polymer.decay₀_nonneg] : (0 : ℝ) ≤ decay₀ + 3), Polymer.decay₀_nonneg]
  obtain ⟨ēs, hēs, HS⟩ := exists_chargeCeiling_scaleSmallness_of_three_le hL1 hε0 (r := 2)
    le_rfl (c := 0) le_rfl (ē₀ := 1) one_pos
  filter_upwards [eventually_exists_chargeCeiling_projectedAgree_of_step hρ hρ1
      (eventually_exists_chargeCeiling_chamberFlowPairAgree_stepSucc_projected hρ hρ1) L hL hLfl
      bE hbE,
    eventually_exists_chargeCeiling_chamberTunedPair_slope_one hρ hρ1.le L hL hLfl
      (by norm_num : (0 : ℝ) ≤ 399 / 400) (by norm_num : (399 / 400 : ℝ) < 1) bE hbE
      (7 * decay₀ + 7) le_rfl hκd orderedEpsilon hε0 hε1 hεα ((9 : ℕ) : ℝ) (by norm_num) 2
      le_rfl] with m HA HT
  obtain ⟨ē₁, hē₁, HA⟩ := HA
  obtain ⟨ē₂, hē₂, HT⟩ := HT
  refine ⟨min (min ē₁ ē₂) (min ēs (1 / 3)),
    lt_min (lt_min hē₁ hē₂) (lt_min hēs (by norm_num)),
    fun mbar hmbar hmbar1 e he hce vK Tr hvK hTr N K hK hK3 j hj ↦ ?_⟩
  have hq : 0 < e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ) :=
    mul_pos he (Real.sqrt_pos.2 (Nat.cast_pos.2 (pow_pos (by omega) _)))
  have hc1 := hce.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hc2 := hce.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hc3 := hce.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hc4 := hce.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hN3 : 3 ≤ N + (Int.log L mbar⁻¹).toNat := hK ▸ hK3
  obtain ⟨-, hvK15, hscale, -, -, -, -⟩ := HS m (Int.log L mbar⁻¹).toNat N e he hc3 hN3 vK
    (Tr + 1) K (fun j ↦ Real.exp (-depthLogCharge L vK (K - j))) hvK (Or.inl hTr) hK rfl
  have hvK0 : (0 : ℝ) < vK := by linarith
  have hle : stopLevel L m 2 Tr K vK ≤ stopLevel L m 2 (Tr + 1) K vK :=
    stopLevel_reference_le_top hL1 hvK0 hscale hTr hTr hK3
  have hpair : chamberTunedPair ρ L m 2 orderedEpsilon (399 / 400) (7 * decay₀ + 7) bE mbar
      ((9 : ℕ) : ℝ) N e = chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
        (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2 := by
    unfold chamberTunedPair
    rw [ite_eq_left hN3, hTr, hvK, hK]
  have hT8 := (HT (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)) hq hc2 hc4 mbar hmbar hmbar1 N e he
    le_rfl hN3 vK (Tr + 1) K hvK hTr hK).2.1 j (hj.trans hle)
  rw [hpair] at hT8
  rw [← (HA mbar hmbar hmbar1 e he hc1 vK Tr hvK hTr N K hK hK3 j hj).1]
  exact hT8

end AbelianGauge
