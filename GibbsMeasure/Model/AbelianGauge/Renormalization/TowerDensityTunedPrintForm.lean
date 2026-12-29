/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerDensityNullSet
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerDensityNativeInstance
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberInputDensityBody

/-!
# The print's form of the mixture on the pair trajectory at its stop

QED3_supplement.tex l.5160-5166 (Proposition 6.2, proof, Step 1 (i)): "Both measures can be
normalised, as `𝓕_{k*}(A'; 0) ≠ 0`", the set `{det B = 0}` is null, and
`𝓕_{k*}(A'; Ψ) = C_det ∫ dmup det B exp(-⟨Ψ̄, 𝒟 Ψ⟩)` whatever the sign of the total mass. This
file proves the three statements for the native density of the carrier's pair trajectory at its
stop, at every field of `Dom_{t+1}`, with the hypotheses of
`exists_chargeCeiling_flowPairNative_stop_eq_towerDensity` and NO premise on the densities, on
the sign of the lattice masses or on `det B`:

* the native density at `A` is the density of the tower at `c_{t+1} A` (that theorem), and the
  native density has a nonzero scalar part at every field
  (`constCoeff_val_chamberInputDensity_ne_zero`): so `𝓕(A; 0) ≠ 0`;
* hence the singular set is null
  (`ae_isUnit_det_towerBlockedOperator_of_constCoeff_ne_zero`) and the print's form of the
  first identity holds (`towerDensity_eq_smul_setIntegral_towerBox_of_constCoeff_ne_zero`).

The positivity of `Y_*`, the normalised laws and the estimates (ii) of Step 1 are not here.

## References

* QED3_supplement.tex: Proposition 6.2, proof, Step 1 (i) (l.5160-5166); Proposition 6.3, proof,
  Steps 1 and 2 (l.4968-4994).
-/

@[expose] public section

noncomputable section

open Finset Filter Topology MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm EuclideanSpace

namespace AbelianGauge

open Extraction Polymer CubicalCell Parametrix ChamberDirac Localization SimpleGraph Matrix
  ExteriorAlgebra.WeightedEven

/-- **At the stop of the pair trajectory: `𝓕(A; 0) ≠ 0`, the singular set is null and the
print's form of the mixture holds** (QED3_supplement.tex l.5160-5166, Proposition 6.2, Step 1
(i), the first identity, on the tuned construction): with the hypotheses of
`exists_chargeCeiling_flowPairNative_stop_eq_towerDensity`, for every `A ∈ Dom_{t+1}` on
`N = L (L^m K'_{t+1})`, the density of the tower at depth `t` on `N`, at the level-zero data
`(m̄_K, e_0, π / e_0, ε^v_in, m_in)`, the trajectory's radii and the terminal field
`(L^{t+1})^{1/2} A` - which is the native density of level `t + 1` at `A` - has a nonzero scalar
part; `det B` at the lattice mass `m̄_K + m_in` is a unit for almost every point of the box; and
the density is the constant of `towerDensity_eq_smul_setIntegral_towerBox` times
`∫_{Box} det B exp(-⟨Ψ̄, 𝒟 Ψ⟩)`. No sign is assumed on the lattice masses and there is no
premise on `det B`. HYPOTHESES ON `L`: odd, and `c_fl L^{-3/8+6/200} ≤ 1/16` (l.13377). -/
theorem exists_chargeCeiling_flowPairNative_stop_printForm {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ < 1) (L : ℕ) [NeZero L] (hL : Odd L) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (hbE : IsReflectionEigenbasis bE)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
      ∀ p0 : ℝ, ∀ᶠ m in atTop, ∃ ē : ℝ, 0 < ē ∧
      ∀ (r T K : ℕ) (vK mbar : ℝ), 1 ≤ vK → 2 ≤ r →
      (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) → (31 * L + 16 : ℝ) < vK ^ r →
      depthSizeIndex L m r T vK 0 ≤ 0 → stopDepth L m r T vK < K → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ≤ ē →
      ∀ mIn εIn : ℝ, (∀ i < stopLevel L m r T K vK,
        |(chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn i).1| ≤
          Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε)) →
      ∀ 𝔓 : ∀ i : ℕ, Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K i)) →
          (LatticeLink (Fin 3 → ZMod (L ^ i * (L * (L ^ m * chamberFlowSide L m T K i))))
            (Fin 3) → ℂ) → ℂ,
      (∀ i X, 𝔓 i X 0 = 0) →
      ∀ t, t + 1 = stopLevel L m r T K vK →
      ∀ A ∈ chamberPhotonDomain L (t + 1) (L * (L ^ m * chamberFlowSide L m T K (t + 1)))
          (L ^ (t + 1)) rfl (L ^ m) (Real.exp (-depthLogCharge L vK (K - (t + 1)))) ε α,
        constCoeff (WeightedEven.val _ 1 (towerDensity L bE ρ (Real.exp (-depthLogCharge L vK K))
          (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) (depthMass L mbar K) (εIn : ℂ) mIn
          t (L * (L ^ m * chamberFlowSide L m T K (t + 1))) (fun k : Fin (t + 1) ↦ depthLogCharge L
          vK (K - (t - (k : ℕ))) ^ p0) (towerCurlScale L (Fin 3) (t + 1) • A))) ≠ 0 ∧
        (∀ᵐ z ∂((Measure.pi fun _ ↦ gaussianReal 0 1).restrict (towerBox (Fin 3) L (κ := κb) (t +
          1) (L * (L ^ m * chamberFlowSide L m T K (t + 1))) (fun k : Fin (t + 1) ↦ depthLogCharge
          L vK (K - (t - (k : ℕ))) ^ p0))), IsUnit (towerBlockedOperator L chamberGamma ![6, 6 *
          √2, 6 * √2, 6] ρ (t + 1) (L * (L ^ m * chamberFlowSide L m T K (t + 1))) (Real.exp
          (-depthLogCharge L vK K)) (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))
          ((depthMass L mbar K) + mIn) (towerCurlScale L (Fin 3) (t + 1) • A) (fun i l ↦
          towerFluctOfBasis (Fin 3) L bE (t + 1) (L * (L ^ m * chamberFlowSide L m T K (t + 1))) z
          ⟨i, l⟩)).det) ∧
        towerDensity L bE ρ (Real.exp (-depthLogCharge L vK K)) (fun _ ↦ Real.pi / Real.exp
          (-depthLogCharge L vK K)) (depthMass L mbar K) (εIn : ℂ) mIn t (L * (L ^ m *
          chamberFlowSide L m T K (t + 1))) (fun k : Fin (t + 1) ↦ depthLogCharge L vK (K - (t - (k
          : ℕ))) ^ p0) (towerCurlScale L (Fin 3) (t + 1) • A) = (Complex.exp (-((εIn : ℂ) *
          ((towerSize L (L * (L ^ m * chamberFlowSide L m T K (t + 1))) (t + 1) : ℕ) : ℂ) ^ 3)) *
          (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (towerSize L (L * (L ^ m * chamberFlowSide
          L m T K (t + 1))) (t + 1))) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC (Real.exp
          (-depthLogCharge L vK K)) (chamberSeamField (towerSize L (L * (L ^ m * chamberFlowSide L
          m T K (t + 1))) (t + 1)) (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)))) i +
          ((depthMass L mbar K) : ℂ) • 1).det⁻¹ / (((blockPenaltyCoeff (L : ℝ) (t + 1) : ℝ) : ℂ) ^
          Fintype.card ((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (t + 1)))) × (Fin 2 ⊕
          Fin 2)) * (L : ℂ) ^ ((t + 1) * Fintype.card (((Fin 3 → ZMod (towerSize L (L * (L ^ m *
          chamberFlowSide L m T K (t + 1))) (t + 1))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))))) •
          ∫ z in towerBox (Fin 3) L (κ := κb) (t + 1) (L * (L ^ m * chamberFlowSide L m T K (t +
          1))) (fun k : Fin (t + 1) ↦ depthLogCharge L vK (K - (t - (k : ℕ))) ^ p0),
          (towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (t + 1) (L * (L ^ m *
          chamberFlowSide L m T K (t + 1))) (Real.exp (-depthLogCharge L vK K)) (fun _ ↦ Real.pi /
          Real.exp (-depthLogCharge L vK K)) ((depthMass L mbar K) + mIn) (towerCurlScale L (Fin 3)
          (t + 1) • A) (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (t + 1) (L * (L ^ m *
          chamberFlowSide L m T K (t + 1))) z ⟨i, l⟩)).det • NormedSpace.exp
          (WeightedEven.gaussianFormEven 1 (towerCoarseOperator L chamberGamma ![6, 6 * √2, 6 * √2,
          6] ρ (t + 1) (L * (L ^ m * chamberFlowSide L m T K (t + 1))) (Real.exp (-depthLogCharge L
          vK K)) (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) ((depthMass L mbar K) + mIn)
          (towerCurlScale L (Fin 3) (t + 1) • A) (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (t + 1)
          (L * (L ^ m * chamberFlowSide L m T K (t + 1))) z ⟨i, l⟩))) ∂(Measure.pi fun _ ↦
          gaussianReal 0 1) := by
  have hL1 : 1 < L := lt_of_lt_of_le (by norm_num) (four_pow_le_and_le_rpow_of_flowParameter hLfl).1
  intro κd hκd1 hκd2 ε hε hεbar hα p0
  filter_upwards [exists_chargeCeiling_flowPairNative_stop_eq_towerDensity hρ hρ1 L hL hα0 hα1 bE
    hbE hLfl κd hκd1 hκd2 ε hε hεbar hα p0] with m hm
  refine hm.elim fun ē hē ↦ ⟨ē, hē.1, fun r T K vK mbar hvK hr hgrow hsize hidx hstop hmbar
    hcharge mIn εIn hprod 𝔓 h𝔓 t ht A hA ↦ ?_⟩
  have h1 := (hē.2 r T K vK mbar hvK hr hgrow hsize hidx hstop hmbar hcharge mIn εIn hprod 𝔓 h𝔓
    t ht A hA).1
  have hbody : constCoeff (WeightedEven.val _ 1 (towerDensity L bE ρ (Real.exp (-depthLogCharge L
    vK K)) (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) (depthMass L mbar K) (εIn : ℂ) mIn
    t (L * (L ^ m * chamberFlowSide L m T K (t + 1))) (fun k : Fin (t + 1) ↦ depthLogCharge L vK (K
    - (t - (k : ℕ))) ^ p0) (towerCurlScale L (Fin 3) (t + 1) • A))) ≠ 0 := by
    rw [← h1]
    exact constCoeff_val_chamberInputDensity_ne_zero hρ.le L hL1 _ _ (Nat.le_add_left 1 t) _ _ _
      (depthMass_pos hL1 hmbar K) _ _ _ _ _ _ _ _ _ _ _
  exact ⟨hbody, ae_isUnit_det_towerBlockedOperator_of_constCoeff_ne_zero L bE ρ _ _ _ _ hL1
      hρ.le _ _ _ _ _ hbody,
    towerDensity_eq_smul_setIntegral_towerBox_of_constCoeff_ne_zero L bE ρ _ _ _ _ hL1 hρ.le _ _
      _ _ _ hbody⟩

end AbelianGauge

/-- info:
'AbelianGauge.exists_chargeCeiling_flowPairNative_stop_printForm'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_chargeCeiling_flowPairNative_stop_printForm
