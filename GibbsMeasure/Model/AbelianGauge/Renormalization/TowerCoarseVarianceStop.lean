/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerCoarseVariance

/-! # Variance bounds at the stopping scale of the native trajectory -/

@[expose] public section

noncomputable section

open Finset Filter Topology MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm EuclideanSpace
open scoped ComplexOrder

namespace AbelianGauge

open Extraction Polymer CubicalCell Parametrix ChamberDirac Localization SimpleGraph Matrix
  ExteriorAlgebra.WeightedEven

/-- At the stop of the native pair trajectory, the quartic norm controls both the
polarized variance and the Hilbert–Schmidt variance at each admitted field. -/
theorem exists_chargeCeiling_flowPairNative_stop_variances_le {ρ : ℝ}
    (hρ : 0 < ρ)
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
      ∀ mIn : ℝ, (∀ i < stopLevel L m r T K vK,
        |(chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn i).1| ≤
          Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε)) →
      ∀ 𝔓 : ∀ i : ℕ, Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K i)) →
          (LatticeLink (Fin 3 → ZMod (L ^ i * (L * (L ^ m * chamberFlowSide L m T K i))))
            (Fin 3) → ℂ) → ℂ,
      (∀ i X, 𝔓 i X 0 = 0) →
      ∀ t, t + 1 = stopLevel L m r T K vK →
      ∀ A ∈ chamberPhotonDomain L (t + 1) (L * (L ^ m * chamberFlowSide L m T K (t + 1)))
          (L ^ (t + 1)) rfl (L ^ m) (Real.exp (-depthLogCharge L vK (K - (t + 1)))) ε α,
        let N := L * (L ^ m * chamberFlowSide L m T K (t + 1))
        let q := Real.exp (-depthLogCharge L vK K)
        let χ := fun _ : Set.powersetCard (Fin 3) 1 ↦ Real.pi / q
        let ζ := fun (z : TowerBasisIndex (Fin 3) L κb N (t + 1) → ℝ) i l ↦
          towerFluctOfBasis (Fin 3) L bE (t + 1) N z ⟨i, l⟩
        let B := fun z ↦ (towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (t + 1) N q χ (depthMass L mbar K + mIn) (towerCurlScale L (Fin 3) (t + 1) • A) (ζ z)).det
        let D := fun z ↦ towerCoarseOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (t + 1) N q χ (depthMass L mbar K + mIn) (towerCurlScale L (Fin 3) (t + 1) • A) (ζ z)
        let s := towerBox (Fin 3) L (κ := κb) (t + 1) N
          (fun k : Fin (t + 1) ↦ depthLogCharge L vK (K - (t - (k : ℕ))) ^ p0)
        let ν := Measure.pi fun _ : TowerBasisIndex (Fin 3) L κb N (t + 1) ↦ gaussianReal 0 1
        let V := (chamberStepInteraction ρ ((L : ℝ) ^ (t + 1) * depthMass L mbar K) L (t + 1) N (L ^
          (t + 1) * L ^ m) rfl (fun x ↦ cubeIndex (L ^ (t + 1) * L ^ m) (L * chamberFlowSide L m T K
          (t + 1)) x.1) (Real.exp (-depthLogCharge L vK (K - (t + 1)))) α (fun _ ↦ Real.pi /
          Real.exp (-depthLogCharge L vK (K - (t + 1)))) (((chamberFlowPairProduced ρ L m T K vK ε α
          κd bE mbar p0 mIn (t + 1)).1 : ℝ) : ℂ) (connectedPolymers (L * chamberFlowSide L m T K (t
          + 1))) (extendFamily _ (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0 (fun n ↦
          (chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn n).1) (t + 1)).1.1)
          (chamberPhotonField L (t + 1) N rfl A) 0)
        let Dk := coarseOperatorC (n := 2) (ZMod.torusCast (L ^ (t + 1) * N)) chamberGamma ![6, 6 *
          √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ (t + 1)) N (siteCast (rfl : L ^ (t + 1) * N
          = L ^ (t + 1) * N) x)) ((L ^ (t + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (t + 1)) ((L : ℝ) ^
          (t + 1) * depthMass L mbar K) (linkPhaseC (Real.exp (-depthLogCharge L vK (K - (t + 1))))
          (chamberPhotonField L (t + 1) N rfl A + 0 + chamberSeamField (L ^ (t + 1) * N) (fun _ ↦
          Real.pi / Real.exp (-depthLogCharge L vK (K - (t + 1)))))) (chamberSitePhase L (t + 1)
          (Real.exp (-depthLogCharge L vK (K - (t + 1)))) (chamberPhotonField L (t + 1) N rfl A + 0
          + chamberSeamField (L ^ (t + 1) * N) (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K
          - (t + 1))))))
        let E := Dk - Matrix.of fun a b ↦ pairCoeff (toLex (a, (1 : Fin 2))) (toLex (b, (0 : Fin
          2))) V
        let δ := fun z ↦ D z - E
        let I := ∫ z in s, ‖B z‖ ∂ν
        let g := fun S ↦ ‖(Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin
          2)).ExteriorAlgebra.repr V S‖
        let A₄ := ∑ S : Finset (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) with S.card = 4, g S
        0 < I ∧ (∫ z in s, B z ∂ν) = (I : ℂ) ∧
        (∀ a b, ∫ z in s, B z * D z a b ∂ν = (I : ℂ) * E a b) ∧
        IntegrableOn (fun z ↦ ‖B z‖ * ∑ a, ∑ b, ‖δ z a b‖ ^ 2) s ν ∧
          ∫ z in s, ‖B z‖ * ∑ a, ∑ b, ‖δ z a b‖ ^ 2 ∂ν ≤ I * (2 * A₄) ∧
        ∀ Ψ : ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) → ℂ, (∀ x i, Ψ (x, Sum.inr i) = 0) →
          ∀ c : ℝ, 0 ≤ c → (∀ b, ‖Ψ b‖ ^ 2 ≤ c) →
          IntegrableOn (fun z ↦ ‖B z‖ * ∑ a, ‖(δ z *ᵥ Ψ) a‖ ^ 2) s ν ∧
          ∫ z in s, ‖B z‖ * ∑ a, ‖(δ z *ᵥ Ψ) a‖ ^ 2 ∂ν ≤ I * (c * A₄) := by
  have hL1 : 1 < L :=
    lt_of_lt_of_le (by norm_num) (four_pow_le_and_le_rpow_of_flowParameter hLfl).1
  intro κd hκd1 hκd2 ε hε hεbar hα p0
  filter_upwards [exists_chargeCeiling_flowPairNative_stop_printForm hρ hρ1 L hL hα0 hα1 bE hbE
    hLfl κd hκd1 hκd2 ε hε hεbar hα p0,
    exists_chargeCeiling_flowPairNative_stop_eq_towerDensity hρ hρ1 L hL hα0 hα1 bE hbE hLfl κd
      hκd1 hκd2 ε hε hεbar hα p0] with m hm hn
  refine hm.elim fun ē₁ H1 ↦ hn.elim fun ē₂ H2 ↦ ⟨min ē₁ ē₂, lt_min H1.1 H2.1,
    fun r T K vK mbar hvK hr hgrow hsize hidx hstop hmbar hcharge mIn hprod 𝔓 h𝔓 t ht A hA ↦ ?_⟩
  intro N q χ ζ B D s ν V Dk E δ I g A₄
  have h1 := (H1.2 r T K vK mbar hvK hr hgrow hsize hidx hstop hmbar
    (hcharge.trans (min_le_left _ _)) mIn 0 hprod 𝔓 h𝔓 t ht A hA).1
  have h2 := (H2.2 r T K vK mbar hvK hr hgrow hsize hidx hstop hmbar
    (hcharge.trans (min_le_right _ _)) mIn 0 hprod 𝔓 h𝔓 t ht A hA).1
  have heq : (∫ z in s, B z ∂ν) = (I : ℂ) := by
    change _ = ((∫ z in s, ‖B z‖ ∂ν : ℝ) : ℂ)
    rw [← integral_complex_ofReal]
    exact congrArg (MeasureTheory.integral _) (funext fun z ↦ Complex.eq_coe_norm_of_nonneg
      (det_towerBlockedOperator_chamberGamma_standard_nonneg L ρ (t + 1) N q χ _ _ (ζ z)))
  obtain ⟨Z, hZ, hβ⟩ := exists_pos_setIntegral_det_towerBlockedOperator_eq
    L bE ρ _ _ _ _ hL1 hρ.le _ _ _ _ _ h1
  have hI : 0 < I := (Complex.ofReal_injective (hβ.symm.trans heq)) ▸ hZ
  have hm (a b) : ∫ z in s, B z * D z a b ∂ν = (I : ℂ) * E a b := by
    rw [← heq]
    exact setIntegral_det_mul_towerCoarseOperator_apply_eq_of_eq_gaussianDensity
      L bE ρ _ _ _ _ hL1 hρ.le _ _ _ _ _ h1 h2.symm a b
  have hvar := towerCoarse_variances_le_of_eq_gaussianDensity L bE ρ _ _ _ _ hL1 hρ.le
    _ _ _ _ _ h1 h2.symm
  have hzero := hvar 0 (fun _ _ ↦ rfl) (c := 0) le_rfl (fun _ ↦ by simp)
  refine ⟨hI, heq, hm, hzero.2.2.1, hzero.2.2.2, fun Ψ hΨ c hc0 hc ↦ ?_⟩
  have H := hvar Ψ hΨ hc0 hc
  exact ⟨H.1, H.2.1⟩

end AbelianGauge

/-- info: 'AbelianGauge.exists_chargeCeiling_flowPairNative_stop_variances_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_chargeCeiling_flowPairNative_stop_variances_le
