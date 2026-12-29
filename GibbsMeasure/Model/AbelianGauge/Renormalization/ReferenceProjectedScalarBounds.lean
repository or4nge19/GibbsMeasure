/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairAgreeLeaf

/-!
# The scalar bounds of the common pair on the reference torus at the leaf's data

QED3.tex 31a47c5, thm:rgfl-common-pair (l.13749–13762): "Up to its stop, its mass and vacuum
sequence agree with those on the top torus ... For every such level, `|m_j| ≤ ⅛ e_j^{3/4-8ε}`,
... `|ε^v_j| ≤ 5 c_fl e_j^{1/4-6ε}`", and at the stop eq:rgfl-reference-terminal-input
(l.13807–13812), `|m_*| ≤ ⅛ e_*^{3/4-8ε}`. The trajectory of the reference torus is run at the
projected photon family from the top tuned pair; its step comparison with the top torus's own
flow is a theorem at the leaf's data
(`eventually_exists_chargeCeiling_chamberFlowPairAgree_stepSucc_projected`), so the agreement and
the scalar bounds hold with no premise.

* `eventually_exists_chargeCeiling_projectedAgree`: the masses and vacua of the two flows agree up
  to the reference stop, at the leaf's data, no premise.
* `eventually_exists_chargeCeiling_projectedScalarBounds`: the mass window and the vacuum bound of
  the reference trajectory at every level up to the reference stop, the stop included, at the
  leaf's data, no premise: the one statement that discharges the mass-window premise of the
  statements at the top tuned pair.
* `leafData_flowParameters`: the closed conditions on `L`, `κ_d`, `ε̄`, `α` at the leaf's data.
* `exists_chargeCeiling_leafData_regime`: below one charge ceiling the leaf's data
  (`v_K = -log(e√h)`, `T_r + 1 = m + i_0`, `K ≥ 3`) give the regime of the flow at `r = 2` on the
  reference side (`v_K ≥ 15`, the scale condition, `v_K² > 31 L + 16`, `𝔫_0 ≤ 0`, `s_* < K`,
  `k_* ≥ 1`) and `e_t ≤ e√h` at every depth.
* `depthMass_charge_chamberTunedPair_of_leafData`: at the leaf's data the mass and the charge at
  the cutoff are the bare ones and the named pair `P_N(e)` is the top torus's tuned pair.
* `exists_leafData_le_chargeCeiling`: below every ceiling the leaf's data exist (a witness).

NARROWER THAN THE PRINT: the reference trajectory is the one at the projected photon family, the
fermion families being those of the reference torus (as in the step comparison). Nothing here is a
claim about a mass gap.

## References

* QED3.tex 31a47c5: l.13364–13369, l.13403–13431, l.13749–13793, l.13807–13812.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm EuclideanSpace CubicalCochain
open scoped Real

namespace AbelianGauge

open Extraction Polymer CubicalCell Parametrix ChamberDirac Localization SimpleGraph Matrix

/-- NO PREMISE. **The scalar agreement of thm:rgfl-common-pair at the leaf's data** (QED3.tex
31a47c5 l.13751–13752: "Up to its stop, its mass and vacuum sequence agree with those on the top
torus"; proof l.13779–13789): for odd `L` with `61 c_X K_pol L^{-3/8+6/200} ≤ 1/16` and a
reflection eigenbasis, eventually in `m`, below a ceiling on `e √h`, at every cutoff with
`K ≥ 3` and every level `j ≤ k_*(R^*)`, the mass and the vacuum produced from the top tuned pair
by the top torus's own flow (side `T_r + 1`) equal those produced at the projected photon family
(side `T_r`). Proof: `eventually_exists_chargeCeiling_projectedAgree_of_step` with its premise
`hstep` discharged by `eventually_exists_chargeCeiling_chamberFlowPairAgree_stepSucc_projected`.
NARROWER THAN THE PRINT: the photon family only, the fermion families being those of each torus.
No mass gap is claimed. -/
theorem eventually_exists_chargeCeiling_projectedAgree {ρ : ℝ}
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
            (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).2 j :=
  eventually_exists_chargeCeiling_projectedAgree_of_step hρ hρ1
    (eventually_exists_chargeCeiling_chamberFlowPairAgree_stepSucc_projected hρ hρ1)

/-- NO PREMISE. **The scalar bounds of eq:rgfl-common-bounds on the reference torus at the leaf's
data, the stop included** (QED3.tex 31a47c5 thm:rgfl-common-pair l.13756–13762, proof
l.13790–13791; at the stop eq:rgfl-reference-terminal-input l.13807–13812): for odd `L` with
`61 c_X K_pol L^{-3/8+6/200} ≤ 1/16` and a reflection eigenbasis, eventually in `m`, below a
ceiling on `e √h`, at every cutoff with `K ≥ 3` and every level `j ≤ k_*(R^*)`, the mass and the
vacuum produced at the projected photon family (side `T_r`) from the top tuned pair obey
`|m_j| ≤ ⅛ e_j^{3/4-8ε}` and `|ε^v_j| ≤ 5 c_fl e_j^{1/4-6ε}`, `c_fl = 61 c_X K_pol`. This is the
mass window `|m_j| ≤ e_j^{3/4-8ε}` below the stop and `|m_*| ≤ e_*^{3/4-8ε}` at the stop (here
with the print's factor `⅛`) that the statements at the top tuned pair take as their premise.
Proof: `eventually_exists_chargeCeiling_projectedScalarBounds_of_agree` with its premise
`hagree` discharged by `eventually_exists_chargeCeiling_projectedAgree`. NARROWER THAN THE PRINT:
the activity bound `‖E_j‖ ≤ 4 e_j^{1/4-6ε}` of eq:rgfl-common-bounds is not part of this
statement (it is the reference torus's own continuation estimate, read under this window); the
photon family only, as in the step comparison. No mass gap is claimed. -/
theorem eventually_exists_chargeCeiling_projectedScalarBounds {ρ : ℝ}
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
          Real.exp (-depthLogCharge L vK (K - j)) ^ (1 / 4 - 6 * orderedEpsilon) :=
  eventually_exists_chargeCeiling_projectedScalarBounds_of_agree hρ hρ1
    (eventually_exists_chargeCeiling_projectedAgree hρ hρ1)

/-- **The parameters of the leaf's flow** (QED3.tex 31a47c5 l.13377, prop:ordered-constants
l.20854–20870, l.20932): under the print's condition `61 c_X K_pol L^{-3/8+6/200} ≤ 1/16` on
`L ≠ 0`: `4^8 ≤ L`, `2400 ≤ L^{1/8-3/400}`, `2 ≤ L`, the rate `κ_d = 7 decay₀ + 7` satisfies
`κ_d ≤ L (κ_d - 6 decay₀ - 4) - 1`, `0 < ε̄ ≤ 1/200`, `1 - ε̄ < 399/400`, `0 ≤ 399/400 < 1` and
`1/8 ≤ 1`: the closed conditions under which the statements at the top tuned pair are applied at the
leaf's data. Proof: `four_pow_le_and_le_rpow_of_flowParameter` and arithmetic. -/
theorem leafData_flowParameters {L : ℕ} [NeZero L]
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16) :
    4 ^ 8 ≤ L ∧ 2400 ≤ (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400) ∧ 2 ≤ L ∧
      (7 * decay₀ + 7 : ℝ) ≤ L * ((7 * decay₀ + 7) - 6 * decay₀ - 4) - 1 ∧
      (0 : ℝ) < orderedEpsilon ∧ orderedEpsilon ≤ 1 / 200 ∧ 1 - orderedEpsilon < 399 / 400 ∧
      (0 : ℝ) ≤ 399 / 400 ∧ (399 / 400 : ℝ) < 1 ∧ (1 / 8 : ℝ) ≤ 1 := by
  obtain ⟨hL8, hL2400⟩ := four_pow_le_and_le_rpow_of_flowParameter hLfl
  have hL8r : (8 : ℝ) ≤ L := by exact_mod_cast le_trans (by norm_num) hL8
  refine ⟨hL8, hL2400, le_trans (by norm_num) hL8, ?_, by norm_num [orderedEpsilon],
    by norm_num [orderedEpsilon], by norm_num [orderedEpsilon], by norm_num, by norm_num,
    by norm_num⟩
  nlinarith only [mul_nonneg (sub_nonneg.2 hL8r)
    (by linarith only [Polymer.decay₀_nonneg] : (0 : ℝ) ≤ decay₀ + 3), Polymer.decay₀_nonneg]

/-- **The regime of the flow at the leaf's data below one charge ceiling** (QED3.tex 31a47c5
eq:rgfl-scale-smallness l.13364–13369, prop:rgfl-scales l.13403–13431, at `r = 2` and
`ε = ε̄`): for `L ≥ 2` and every block exponent `m` there is a ceiling `e_b > 0` such that for
every `m̄ > 0`, every charge `e > 0` with `e √h ≤ e_b` (`h = L^{⌊log_L m̄⁻¹⌋}`), `v_K = -log(e√h)`,
every reference side `T_r + 1 = m + i_0` and every cutoff level `K ≥ 3`: `v_K ≥ 15`, the scale
condition `(1 + 3 log L/(2v))² < L` at every `v ≥ v_K`, `v_K² > 31 L + 16`, the scale data
`𝔫_0 ≤ 0`, `s_* < K` and `k_* ≥ 1` on the reference side, and `e^{-v̂_t} ≤ e √h` at every depth
`t`. Proof: the ceiling of `exists_chargeCeiling_stopConditions_reference_top` (at `C₀ = 1`,
`c_κ = C_Σ = 0`, `γ_Σ = 1`), `scaleHypotheses_of_mem_terminalCeilingSet` and
`stopLevel_scales_of_three_le`; the charges are monotone (`exp_neg_depthLogCharge_le`). -/
theorem exists_chargeCeiling_leafData_regime {L : ℕ} [NeZero L] (hL2 : 2 ≤ L) (m : ℕ) :
    ∃ eb : ℝ, 0 < eb ∧ ∀ (mbar e vK : ℝ) (Tr K : ℕ), 0 < mbar → 0 < e →
      e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ) ≤ eb →
      vK = -Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)) →
      Tr + 1 = m + depthSizeExp L 2 vK 0 → 3 ≤ K →
      15 ≤ vK ∧ (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ 2 < L) ∧
        (31 * L + 16 : ℝ) < vK ^ 2 ∧ depthSizeIndex L m 2 Tr vK 0 ≤ 0 ∧
        stopDepth L m 2 Tr vK < K ∧ 1 ≤ stopLevel L m 2 Tr K vK ∧
        ∀ t : ℕ, Real.exp (-depthLogCharge L vK t) ≤ e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ) := by
  obtain ⟨eb, heb0, -, hebS, -⟩ := exists_chargeCeiling_stopConditions_reference_top
    (by norm_num [orderedEpsilon] : (0 : ℝ) < orderedEpsilon) le_rfl hL2 m (le_refl (1 : ℝ))
    (le_refl (0 : ℝ)) (le_refl (0 : ℝ)) one_pos
  refine ⟨eb, heb0, fun mbar e vK Tr K hmbar he hce hvK hTr hK3 ↦ ?_⟩
  have hh1 : (1 : ℝ) ≤ ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_pow _ _ (by omega)
  have hq : 0 < e * √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) :=
    mul_pos he (Real.sqrt_pos.2 (by linarith))
  have hexp : Real.exp (-vK) = e * √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) := by
    rw [hvK, neg_neg, Real.exp_log hq]
  have hvKe : Real.exp (-vK) ≤ eb := hexp.trans_le hce
  obtain ⟨hL1, hvK15, hscale, h31⟩ := scaleHypotheses_of_mem_terminalCeilingSet hebS hvKe
  have hvK1 : (1 : ℝ) ≤ vK := le_trans (by norm_num) hvK15
  have R₁ := stopLevel_scales_of_three_le (T := Tr) hL1 hvK1 hscale h31 (Or.inr hTr) hK3 hmbar
  refine ⟨hvK15, hscale, h31, R₁.1, R₁.2.1, R₁.2.2.1, fun t ↦ ?_⟩
  exact ((exp_neg_depthLogCharge_le (vK := vK) hL1.le (Nat.zero_le t)).trans_eq
    (by rw [depthLogCharge_zero])).trans hexp.le

/-- **The reference-root data of the leaf reduction at the leaf's data** (QED3.tex 31a47c5
eq:rgfl-physical-scales l.13338–13342 at the cutoff, `P_N(e)` l.13738–13747): at `0 < m̄ ≤ 1`,
`e > 0`, `v_K = -log(e √h)`, a reference side `T_r + 1 = m + i_0` and `K = N + ⌊log_L m̄⁻¹⌋ ≥ 3`:
the mass at the cutoff is the bare mass, `μ̂_K = m̄ L^{-N}`; the charge at the cutoff is the bare
charge, `e^{-v̂_K} = e √(L^{-N})`; and the named pair `P_N(e)` (`chamberTunedPair`, the pair of the
premise `hroot`) is the tuned pair of the flow on the top torus `T_r + 1`, the pair of the
reference frames at the top tuned pair. Proof: `depthMass_eq_bareMass`,
`exp_neg_depthLogCharge_eq_bareCharge`, `chamberTunedPair_of_three_le`. -/
theorem depthMass_charge_chamberTunedPair_of_leafData {ρ : ℝ} {L : ℕ} [NeZero L] {m : ℕ}
    {ε α κ : ℝ} {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (p0 : ℝ)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
    {mbar e vK : ℝ} {Tr N K : ℕ} (hmbar : 0 < mbar) (hmbar1 : mbar ≤ 1) (he : 0 < e)
    (hvK : vK = -Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)))
    (hTr : Tr + 1 = m + depthSizeExp L 2 vK 0) (hKN : K = N + (Int.log L mbar⁻¹).toNat)
    (hK3 : 3 ≤ K) :
    depthMass L mbar K = mbar * (L : ℝ) ^ (-(N : ℤ)) ∧
      Real.exp (-depthLogCharge L vK K) = e * √((L : ℝ) ^ (-(N : ℤ))) ∧
      chamberTunedPair ρ L m 2 ε α κ bE mbar p0 N e =
        chamberTunedFlowPair L m (Tr + 1) K vK ε α κ ρ bE mbar p0 2 := by
  subst hvK hKN
  refine ⟨depthMass_eq_bareMass L hmbar hmbar1 N, exp_neg_depthLogCharge_eq_bareCharge N _ he, ?_⟩
  rw [chamberTunedPair_of_three_le ρ L m 2 ε α κ bE mbar p0 N e hK3, hTr]

/-- **The leaf's data exist below every charge ceiling** (a witness for the hypotheses of
`eventually_exists_chargeCeiling_projectedScalarBounds` and `exists_chargeCeiling_leafData_regime`):
for every `L ≠ 0`, every ceiling `ē > 0` and every block exponent `m ≥ 1` there are a mass
`0 < m̄ ≤ 1`, a charge `e > 0` with `e √h ≤ ē`, the log-charge `v_K = -log(e√h)`, a reference side
`T_r` with `T_r + 1 = m + i_0` and a cutoff `K = N + ⌊log_L m̄⁻¹⌋ ≥ 3`. The datum moves with the
ceiling: `m̄ = 1`, `e = ē`, `N = K = 3`. -/
theorem exists_leafData_le_chargeCeiling (L : ℕ) [NeZero L] {ē : ℝ} (hē : 0 < ē) {m : ℕ}
    (hm : 1 ≤ m) :
    ∃ (mbar e vK : ℝ) (Tr N K : ℕ), 0 < mbar ∧ mbar ≤ 1 ∧ 0 < e ∧
      e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ) ≤ ē ∧
      vK = -Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)) ∧
      Tr + 1 = m + depthSizeExp L 2 vK 0 ∧ K = N + (Int.log L mbar⁻¹).toNat ∧ 3 ≤ K := by
  refine ⟨1, ē, -Real.log ē, m + depthSizeExp L 2 (-Real.log ē) 0 - 1, 3, 3, one_pos, le_rfl, hē,
    ?_, ?_, by omega, ?_, le_rfl⟩
  · simp
  · simp
  · simp

end AbelianGauge

/-- info: 'AbelianGauge.eventually_exists_chargeCeiling_projectedAgree' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.eventually_exists_chargeCeiling_projectedAgree

/-- info: 'AbelianGauge.eventually_exists_chargeCeiling_projectedScalarBounds' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.eventually_exists_chargeCeiling_projectedScalarBounds

/-- info: 'AbelianGauge.leafData_flowParameters' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.leafData_flowParameters

/-- info: 'AbelianGauge.exists_chargeCeiling_leafData_regime' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_chargeCeiling_leafData_regime

/-- info: 'AbelianGauge.depthMass_charge_chamberTunedPair_of_leafData' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.depthMass_charge_chamberTunedPair_of_leafData

/-- info: 'AbelianGauge.exists_leafData_le_chargeCeiling' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_leafData_le_chargeCeiling
