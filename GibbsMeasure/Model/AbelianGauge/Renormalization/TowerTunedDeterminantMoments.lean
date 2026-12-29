/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.MeasureTheory.Integral.MatrixMoments
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerBoxLawEnergy
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerCoarseVarianceTuned
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalPhotonWitness
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerTwistSplitStop
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerSumRuleWeighted
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerDensityTunedWeights

/-! # The determinant mixture, its variances and sum rule at the tuned terminal field -/

@[expose] public section

noncomputable section

open Finset Filter Topology MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm EuclideanSpace
open scoped ComplexOrder

namespace AbelianGauge

open Extraction Polymer CubicalCell Parametrix ChamberDirac Localization SimpleGraph Matrix
  ExteriorAlgebra.WeightedEven

/-- Proposition 6.2, Step 1 on the tuned trajectory at every Wilson parameter `0 < ρ < 1` (the
range of QED3_supplement.tex l.4412). The two determinant weights, their normalizers, the mean
and both variances all use the same twisted field. The sum rule holds off the singular set of the
blocked determinant; its Wilson energy carries the coefficient `ρ / 2`. The statement at
`ρ = 1/2` is its instance below; `ρ < 1` is used by the variance bounds
(`exists_constants_forall_chamberTunedFlowPair_stop_variances_le_wilson`). -/
theorem exists_constants_forall_chamberTunedFlowPair_stop_determinant_moments_wilson {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∃ CP γP : ℝ, 0 ≤ CP ∧ 0 < γP ∧ ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧
    ∀ (L : ℕ) [NeZero L], Odd L →
    ∀ {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)),
    IsReflectionEigenbasis bE →
    61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 →
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
    ∀ p0 : ℝ, ∀ᶠ m in atTop,
    ∃ ē : ℝ, 0 < ē ∧
      ∀ {CF γF : ℝ}, 𝒮 ≤ CF → 0 < γF → γF ≤ 24 →
      ∀ (T K : ℕ) (vK mbar eBar0 CSigma gammaSigma e' : ℝ), 0 ≤ CSigma → 0 ≤ gammaSigma →
      e' ∈ terminalCeilingSet eBar0 ε L ((L : ℝ) ^ m) (terminalCalibConst CP γP CF γF)
        orderedKZero CSigma gammaSigma →
      Real.exp (-vK) ≤ e' → depthSizeIndex L m 2 T vK 0 ≤ 0 →
      stopDepth L m 2 T vK < K → 1 ≤ p0 → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m 2 T K vK)) ≤ ē →
      ∀ j : ℕ, j + 1 = stopLevel L m 2 T K vK →
      ∀ P : ℝ, 0 ≤ P → P ≤ depthLogCharge L vK (K - (j + 1)) ^ 19 →
      ∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))) P, dirMean A = 0 →
        let k := j + 1
        let N := L * (L ^ m * chamberFlowSide L m T K k)
        let U := Fin 3 → ZMod N
        let e := Real.exp (-depthLogCharge L vK (K - k))
        let q := Real.exp (-depthLogCharge L vK K)
        let tw := fun i : Fin 3 ↦ θ i / (e * (N : ℝ))
        let Ag := A - gradient (Pi.single · 1) (basePointPotential A 0)
        let A' := Ag + fun l : LatticeLink U (Fin 3) ↦ tw l.dir
        let γ := chamberGamma
        let wt : Fin 4 → ℝ := ![6, 6 * √2, 6 * √2, 6]
        let μ := depthMass L mbar K
        let incoming := chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 2
        let flow := chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 incoming.1 k
        let side := L * chamberFlowSide L m T K k
        let phot := chamberPhotonField L k N rfl A'
        let V := chamberStepInteraction ρ ((L : ℝ) ^ k * μ) L k N (L ^ k * L ^ m) rfl
          (fun x ↦ cubeIndex (L ^ k * L ^ m) side x.1) e α (fun _ ↦ Real.pi / e)
          (flow.1 : ℂ) (connectedPolymers side) (extendFamily _ flow.2.1.1) phot 0
        let χ := fun _ : Set.powersetCard (Fin 3) 1 ↦ Real.pi / q
        let ζ := fun (z : TowerBasisIndex (Fin 3) L κb N k → ℝ) i l ↦
          towerFluctOfBasis (Fin 3) L bE k N z ⟨i, l⟩
        let Ac := towerCurlScale L (Fin 3) k • A'
        let B := fun z ↦ (towerBlockedOperator L γ wt ρ k N q χ (μ + incoming.1) Ac (ζ z)).det
        let D := fun z ↦ towerCoarseOperator L γ wt ρ k N q χ (μ + incoming.1) Ac (ζ z)
        let s := towerBox (Fin 3) L (κ := κb) k N
          (fun i : Fin k ↦ depthLogCharge L vK (K - (j - (i : ℕ))) ^ p0)
        let ν := Measure.pi fun _ : TowerBasisIndex (Fin 3) L κb N k ↦ gaussianReal 0 1
        let Aχ := phot + 0 + chamberSeamField (L ^ k * N) (fun _ ↦ Real.pi / e)
        let Dk := coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N)) γ wt ρ
          (fun x ↦ torusBlockIndex (L ^ k) N (siteCast (rfl : L ^ k * N = _) x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k)
          ((L : ℝ) ^ k * μ) (linkPhaseC e Aχ) (chamberSitePhase L k e Aχ)
        let E := Dk - Matrix.of fun a b ↦ pairCoeff (toLex (a, (1 : Fin 2))) (toLex (b, 0)) V
        let δ := fun z ↦ D z - E
        let I := ∫ z in s, ‖B z‖ ∂ν
        let g := fun S ↦
          ‖(Pi.basisFun ℂ ((U × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).ExteriorAlgebra.repr V S‖
        let A₄ := ∑ S : Finset ((U × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) with S.card = 4, g S
        let M := (L : ℝ) ^ m
        let C₀ := terminalCalibConst CP γP CF γF
        let δ₁ := 4 * C₀ ^ 2 * count₀ * M⁻¹ ^ 3 * e ^ (3 / 4 - 8 * ε)
        let δ₂ := 4 * C₀ ^ 4 * count₀ * M⁻¹ ^ 3 * e ^ (5 / 4 - 10 * ε)
        let d := ((blockPenaltyCoeff (L : ℝ) (j + 1))⁻¹ + (depthMass L mbar (K - (j + 1)))⁻¹)⁻¹
        let mIn := incoming.1
        let εIn := incoming.2
        let F := towerDensity L bE ρ q χ μ (εIn : ℂ) mIn j N
          (fun i ↦ depthLogCharge L vK (K - (j - (i : ℕ))) ^ p0) Ac
        let n := towerSize L N k
        let Z₀ := (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast n) γ wt ρ
          (linkPhaseC q (chamberSeamField n χ)) i + (μ : ℂ) • 1).det
        let y₀ := fun z ↦ Complex.exp (-((εIn : ℂ) * (n : ℂ) ^ 3)) * Z₀⁻¹ *
          (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast n) γ wt ρ
            (towerSeamLinkField L k N q χ Ac (ζ z)) i + ((μ + mIn : ℝ) : ℂ) • 1).det
        let a₀ := lineLandauMinimizer L N k (((L : ℝ) ^ k) ^ (1 / 2 : ℝ) • Ag)
        let wB := towerBlockedWeight L γ wt ρ bE k N q χ (μ + mIn) Ac
        let law := towerBoxLaw (Fin 3) L k N
          (fun i : Fin k ↦ depthLogCharge L vK (K - (j - (i : ℕ))) ^ p0) wB
        let Y := berezin (Pi.basisFun ℂ ((U × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) (WeightedEven.val _ 1 F)
        IsProbabilityMeasure law ∧ constCoeff (WeightedEven.val _ 1 F) ≠ 0 ∧
          0 < Y ∧ Y = (∫ z in s, y₀ z ∂ν) ∧
        (∀ z, 0 ≤ B z) ∧ (∀ᵐ z ∂ν.restrict s, IsUnit (B z)) ∧
        (∃ C : ℝ, 0 < C ∧
          F = (C : ℂ) • ∫ z in s, B z • NormedSpace.exp (WeightedEven.gaussianFormEven 1 (D z)) ∂ν ∧
          ∀ᵐ z ∂ν.restrict s, 0 ≤ (D z).det ∧ (C : ℂ) * (B z * (D z).det) = y₀ z) ∧
        (∀ᵐ z ∂ν.restrict s, ∃ u : CubicalCell (Fin 3 → ZMod n) (Fin 3) 1 → Circle,
          towerSeamLinkField L k N q χ Ac (ζ z) = (fun cell ↦ (u cell : ℂ)) ∧
          ∀ v : U × (Fin 2 ⊕ Fin 2) → ℂ,
          let ψ := ((((L : ℝ) ^ k) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) •
            (meanFieldC (ZMod.torusCast n) γ wt ρ (towerBlockMap L k N)
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) ((L : ℝ) ^ k * (μ + mIn))
              (towerSeamLinkField L k N q χ Ac (ζ z)) (towerSitePhase L k N q χ Ac (ζ z)) *ᵥ v)
          let Φ := D z *ᵥ v
          (star v ⬝ᵥ Φ).re = (blockPenaltyCoeff (L : ℝ) k)⁻¹ * ∑ i, ‖Φ i‖ ^ 2 +
            (L : ℝ) ^ k * ((μ + mIn) * (1 / 48 * ∑ i, ‖ψ i‖ ^ 2) +
              ρ / 2 * (1 / 48 * chamberEnergy (ZMod.torusCast n) u wt ψ))) ∧
        (∀ (u : (TowerBasisIndex (Fin 3) L κb N k → ℝ) →
            CubicalCell (Fin 3 → ZMod n) (Fin 3) 1 → Circle),
          (∀ z, towerSeamLinkField L k N q χ Ac (ζ z) = fun cell ↦ (u z cell : ℂ)) →
          ∀ v : U × (Fin 2 ⊕ Fin 2) → ℂ,
          let ψ := fun z ↦ ((((L : ℝ) ^ k) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) •
            (meanFieldC (ZMod.torusCast n) γ wt ρ (towerBlockMap L k N)
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) ((L : ℝ) ^ k * (μ + mIn))
              (towerSeamLinkField L k N q χ Ac (ζ z)) (towerSitePhase L k N q χ Ac (ζ z)) *ᵥ v)
          let Z := fun z ↦ ‖B z‖ * (1 / 48 * ∑ i, ‖ψ z i‖ ^ 2)
          let H := fun z ↦ ‖B z‖ * ∑ i, ‖(D z *ᵥ v) i‖ ^ 2
          let W := fun z ↦ ‖B z‖ * (ρ / 2 * (1 / 48 *
            chamberEnergy (ZMod.torusCast n) (u z) wt (ψ z)))
          let ψNorm := fun z ↦ 1 / 48 * ∑ i, ‖ψ z i‖ ^ 2
          let energy := fun z ↦ ρ / 2 * (1 / 48 *
            chamberEnergy (ZMod.torusCast n) (u z) wt (ψ z))
          ((∑ i, ‖v i‖ ^ 2) ≤ 1 → ∀ E : Set _, MeasurableSet E →
            (∫ z, (star v ⬝ᵥ (D z *ᵥ v)).re -
              (blockPenaltyCoeff (L : ℝ) k)⁻¹ * ∑ i, ‖(D z *ᵥ v) i‖ ^ 2 ∂law) ≤
              (L : ℝ) ^ k * (∫ z in E, (μ + mIn) * ψNorm z + energy z ∂law) +
                (1 / 4) * law.real Eᶜ) ∧
          IntegrableOn Z s ν ∧ IntegrableOn H s ν ∧ IntegrableOn W s ν ∧
          (L : ℝ) ^ k * ((μ + mIn) * (∫ z in s, Z z ∂ν) + ∫ z in s, W z ∂ν) =
            I * (star v ⬝ᵥ (E *ᵥ v)).re - (blockPenaltyCoeff (L : ℝ) k)⁻¹ *
              (I * (∑ i, ‖(E *ᵥ v) i‖ ^ 2) +
                ∫ z in s, ‖B z‖ * ∑ i, ‖(δ z *ᵥ v) i‖ ^ 2 ∂ν)) ∧
        (∀ z, ∃ φ₀ : (Fin 3 → ZMod n) → ℝ, towerField (Fin 3) L k N Ac (ζ z) =
          (fun l : LatticeLink (Fin 3 → ZMod n) (Fin 3) ↦ ((L : ℝ) ^ k)⁻¹ *
            (((L : ℝ) ^ k) ^ (1 / 2 : ℝ) * tw l.dir)) + a₀ +
              towerField (Fin 3) L k N 0 (ζ z) + gradient (Pi.single · 1) φ₀) ∧
        q * ‖a₀‖ = e * ((L : ℝ) ^ k)⁻¹ * ‖(L : ℝ) ^ k • lineLandauMinimizer L N k Ag‖ ∧
        A' ∈ chamberPhotonDomain L k N (L ^ k) rfl (L ^ m) e ε α ∧
        weightedCoeffNorm (Pi.basisFun ℂ ((U × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
          (fun _ ↦ C₀⁻¹ * e ^ (-1 / 4 + ε)) V ≤
            4 * e ^ (1 / 4 - 6 * ε) * (count₀ * (side : ℝ) ^ 3) ∧
        ((N : ℝ) ^ 3 * δ₁ ≤ 1 / 10 ^ 5 * e ^ (3 / 4 - 10 * ε) * d) ∧
        (δ₂ ≤ 1 / 10 ^ 6 * e ^ (5 / 4 - 12 * ε) * d ^ 2) ∧
        (A₄ ≤ (N : ℝ) ^ 3 * δ₂) ∧
        0 < I ∧ (∫ z in s, B z ∂ν) = (I : ℂ) ∧
        (∀ a b, ∫ z in s, B z * D z a b ∂ν = (I : ℂ) * E a b) ∧
        (∑ a, ∑ b, ‖pairCoeff (toLex (a, (1 : Fin 2))) (toLex (b, (0 : Fin 2))) V‖ ≤
          (N : ℝ) ^ 3 * δ₁) ∧
        IntegrableOn (fun z ↦ ‖B z‖ * ∑ a, ∑ b, ‖δ z a b‖ ^ 2) s ν ∧
          ∫ z in s, ‖B z‖ * ∑ a, ∑ b, ‖δ z a b‖ ^ 2 ∂ν ≤ I * (2 * (N : ℝ) ^ 3 * δ₂) ∧
        ∀ Ψ : ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) → ℂ, (∀ x i, Ψ (x, Sum.inr i) = 0) →
          (∀ b, ‖Ψ b‖ ^ 2 ≤ ((N : ℝ)⁻¹) ^ 3) →
          IntegrableOn (fun z ↦ ‖B z‖ * ∑ a, ‖(δ z *ᵥ Ψ) a‖ ^ 2) s ν ∧
          ∫ z in s, ‖B z‖ * ∑ a, ‖(δ z *ᵥ Ψ) a‖ ^ 2 ∂ν ≤ I * δ₂ := by
  obtain ⟨CP, γP, hCP, hγP, 𝒮, h𝒮, HV⟩ :=
    exists_constants_forall_chamberTunedFlowPair_stop_variances_le_wilson hρ hρ1 hα0 hα1
  obtain ⟨CP', γP', _, _, 𝒮', h𝒮', HP⟩ :=
    exists_constants_forall_berezin_val_towerDensity_pos_of_mem_terminalCeilingSet_wilson
      hρ hρ1 hα0 hα1
  let S := max (max 𝒮 𝒮') (max (CP * boundaryDecayConst γP) (CP' * boundaryDecayConst γP'))
  refine ⟨CP, γP, hCP, hγP, S, h𝒮.trans ((le_max_left ..).trans (le_max_left ..)),
    fun L _ hL κb _ bE hbE hLfl ↦ ?_⟩
  intro κd hκ₁ hκ₂ ε hε hεbar hα p0
  have hL8 := (four_pow_le_and_le_rpow_of_flowParameter hLfl).1
  have hL1 : 1 < L := by omega
  filter_upwards [HV L hL bE hbE hLfl κd hκ₁ hκ₂ ε hε hεbar hα p0,
    HP L hL bE hbE hLfl κd hκ₁ hκ₂ ε hε hεbar hα p0] with m hV hP
  refine hV.elim fun ēv V0 ↦ hP.elim fun ēp P0 ↦ ⟨min ēv ēp, lt_min V0.1 P0.1, ?_⟩
  intro CF γF hCF hγF hγF24 T K vK mbar eBar0 CSigma gammaSigma e' hCS hgS he' hvK hT hK hp0
    hmbar hstop j hj P hP0 hPle θ A hA hmean k N U e q tw Ag A' γ wt μ incoming flow side
    phot V χ ζ Ac B D s ν Aχ Dk E δ I g A₄ M C₀ δ₁ δ₂ d mIn εIn F n Z₀ y₀ a₀ wB law Y
  have hCFv : 𝒮 ≤ CF := ((le_max_left ..).trans (le_max_left ..)).trans hCF
  have hCFp : 𝒮' ≤ CF := ((le_max_right ..).trans (le_max_left ..)).trans hCF
  have hCeq : terminalCalibConst CP γP CF γF = terminalCalibConst CP' γP' CF γF := by
    have hph : CP * boundaryDecayConst γP ≤ CF :=
      ((le_max_left ..).trans (le_max_right ..)).trans hCF
    have hph' : CP' * boundaryDecayConst γP' ≤ CF :=
      ((le_max_right ..).trans (le_max_right ..)).trans hCF
    simp only [terminalCalibConst, max_eq_right hph, max_eq_right hph']
  have he'p := he'
  rw [hCeq] at he'p
  have hv := V0.2 hCFv hγF hγF24 T K vK mbar eBar0 CSigma gammaSigma e' hCS hgS he' hvK hT hK
    hp0 hmbar (hstop.trans (min_le_left ..)) j hj P hP0 hPle θ A hA hmean
  have hAg : Ag ∈ terminalSmall (Fin 3) N P := by
    intro pl
    change |Abelian.curl (Pi.single · 1) (A - Abelian.gradient (Pi.single · 1)
      (basePointPotential A 0)) pl| ≤ P
    rw [map_sub, Abelian.curl_gradient, sub_zero]
    exact hA pl
  have hmeanAg : dirMean Ag = 0 := by
    dsimp only [Ag]
    rw [dirMean_sub, dirMean_gradient, hmean, sub_zero]
  have hpos := (P0.2 hCFp hγF hγF24 T K vK mbar eBar0 CSigma gammaSigma e' hCS hgS he'p hvK hT
    hK hp0 hmbar (hstop.trans (min_le_right ..)) (fun _ _ _ ↦ 0)
    (fun _ _ ↦ rfl) j hj P hP0 hPle θ Ag hAg hmeanAg).2.1
  have hμ := depthMass_pos hL1 hmbar K
  have hρ : (0 : ℝ) ≤ ρ := hρ.le
  let qb := fun i : Fin k ↦ depthLogCharge L vK (K - (j - (i : ℕ))) ^ p0
  obtain ⟨C, hC, hcn⟩ := exists_pos_mixtureConstant_eq L ρ q χ μ εIn hL1 hρ hμ j N
  have hscalar := constCoeff_val_towerDensity_eq_mul_setIntegral_det L bE ρ q χ μ
    (εIn : ℂ) hL1 hρ mIn j N qb Ac
  rw [hcn] at hscalar
  change constCoeff (WeightedEven.val _ 1 F) = (C : ℂ) * (∫ z in s, B z ∂ν) at hscalar
  have hI : 0 < I := hv.2.2.2.2.2.1
  have hdet : (∫ z in s, B z ∂ν) = (I : ℂ) := hv.2.2.2.2.2.2.1
  rw [hdet] at hscalar
  have hF : constCoeff (WeightedEven.val _ 1 F) ≠ 0 := by
    rw [hscalar]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 hC.ne') (Complex.ofReal_ne_zero.2 hI.ne')
  have hae := ae_isUnit_det_towerBlockedOperator_of_constCoeff_ne_zero L bE ρ q χ μ
    (εIn : ℂ) hL1 hρ mIn j N qb Ac hF
  have hmix := towerDensity_eq_smul_setIntegral_towerBox_of_constCoeff_ne_zero L bE
    ρ q χ μ (εIn : ℂ) hL1 hρ mIn j N qb Ac hF
  obtain ⟨_, h8, _, hs⟩ := scale_of_mem_terminalCeilingSet he' hvK
  have hvK0 : 0 < vK := by linarith only [h8]
  have hlevel := (stopLevel_eq hL1 hvK0 hs hT hK).1
  have hkK : k ≤ K := hj.le.trans (hlevel.le.trans (Nat.sub_le ..))
  have hsplit (z) := exists_towerField_stop_eq_and_charge_mul_norm hL vK hkK N Ag tw (ζ z)
  have hscale3 := towerCurlScale_fin_three_eq_rpow (L := L) k
  have hBnorm (z) : wB z = ‖B z‖ := Complex.re_eq_norm.2
    (det_towerBlockedOperator_chamberGamma_standard_nonneg L ρ k N q χ (μ + mIn) Ac (ζ z))
  have hwr : wB = fun z ↦ ‖B z‖ := funext hBnorm
  have hBcont : Continuous B := continuous_det_towerBlockedOperator_towerFluctOfBasis
    L γ wt ρ bE q χ (μ + mIn) k N Ac
  have hwt : IntegrableOn (fun z ↦ ‖B z‖) s ν := hBcont.norm.continuousOn.integrableOn_compact
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hLaw := towerBoxLaw_of_pos_integral (ι := Fin 3) L k N qb wB
    (hwr.symm ▸ hBcont.norm.measurable) (fun z ↦ (hBnorm z).symm ▸ norm_nonneg _)
    (hwr.symm ▸ hwt) (hwr.symm ▸ hI)
  have hprob : IsProbabilityMeasure law := hLaw.1
  refine ⟨hprob, hF, ?_, ?_, (fun z ↦
    det_towerBlockedOperator_chamberGamma_standard_nonneg L ρ k N
    q χ (μ + mIn) Ac (ζ z)), hae, ⟨C, hC, ?_, ?_⟩, ?_, ?_, ?_, (hsplit 0).2, hv⟩
  · change 0 < berezin _ (WeightedEven.val _ 1 (towerDensity L bE ρ q χ μ (εIn : ℂ)
      mIn j N qb (towerCurlScale L (Fin 3) k • A')))
    rw [hscale3]
    exact hpos
  · let c₀ := Complex.exp (-((εIn : ℂ) * (n : ℂ) ^ 3)) * Z₀⁻¹
    let f₀ := fun z ↦ (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast n) γ wt ρ
      (towerSeamLinkField L k N q χ Ac (ζ z)) i + ((μ + mIn : ℝ) : ℂ) • 1).det
    calc
      Y = c₀ * (∫ z in s, f₀ z ∂ν) :=
        berezin_val_towerDensity_eq_mul_setIntegral_det_fineOperator L bE ρ q χ μ
          (εIn : ℂ) hL1 hρ mIn j N qb Ac
      _ = ∫ z in s, y₀ z ∂ν := (integral_const_mul (μ := ν.restrict s) c₀ f₀).symm
  · rw [← hcn]
    exact hmix
  · rw [← hcn]
    exact hae.mono fun z hz ↦
      ⟨det_towerCoarseOperator_chamberGamma_standard_nonneg L hL1 ρ k N q χ
        (μ + mIn) Ac (ζ z) hz,
       mixtureConstant_mul_det_towerBlockedOperator_mul_det_towerCoarseOperator
        L ρ q χ μ (εIn : ℂ) hL1 mIn j N Ac (ζ z) hz⟩
  · exact hae.mono fun z hz ↦ exists_circle_towerCoarseOperator_sumRule L γ
      isHermitian_chamberGamma wt sum_smul_bondDirection_standard ρ k N q χ (μ + mIn)
      Ac (ζ z) hz
  · intro u hu v ψ Z H W ψNorm energy
    obtain ⟨hZ, hH, hW⟩ := integrableOn_norm_det_mul_towerSumRule_terms_of_constCoeff_ne_zero
      L bE ρ q χ μ (εIn : ℂ) hL1 hρ mIn j N qb Ac hF u hu v
    change Integrable Z (ν.restrict s) at hZ
    change Integrable H (ν.restrict s) at hH
    change Integrable W (ν.restrict s) at hW
    have hsr (z) (hz : IsUnit (B z)) : ‖B z‖ * (star v ⬝ᵥ (D z *ᵥ v)).re =
        (blockPenaltyCoeff (L : ℝ) k)⁻¹ * H z + (L : ℝ) ^ k * ((μ + mIn) * Z z + W z) := by
      have h := towerCoarseOperator_sumRule_of_circle L γ isHermitian_chamberGamma wt
        sum_smul_bondDirection_standard ρ k N q χ (μ + mIn) Ac (ζ z) hz (u z) (hu z) v
      change (star v ⬝ᵥ (D z *ᵥ v)).re = _ at h
      rw [h]
      dsimp only [Z, H, W, ψ]
      ring
    refine ⟨fun hv E hE ↦ ?_, hZ, hH, hW, ?_⟩
    · have hiZ : Integrable ψNorm law := (hLaw.2.2 ψNorm).2 (by rw [hwr]; exact hZ)
      have hiW : Integrable energy law := (hLaw.2.2 energy).2 (by rw [hwr]; exact hW)
      have hLr : (1 : ℝ) < L := by exact_mod_cast hL1
      have hk : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le j)
      have hb := (sub_pos.2 (inv_lt_one_of_one_lt₀ hLr)).trans_le (sub_le_blockPenaltyCoeff hLr hk)
      apply integral_re_dotProduct_sub_penalty_le_event (b := blockPenaltyCoeff (L : ℝ) k)
        hb (blockPenaltyCoeff_le_one hLr hk) hv (hiZ.const_mul _ |>.add hiW) _ hE
      have hunit : ∀ᵐ z ∂law, IsUnit (B z) := hLaw.2.1.ae_le hae
      filter_upwards [hunit] with z hz
      have hp := towerCoarseOperator_sumRule_of_circle L γ isHermitian_chamberGamma wt
        sum_smul_bondDirection_standard ρ k N q χ (μ + mIn) Ac (ζ z) hz (u z) (hu z) v
      exact sub_eq_of_eq_add' hp
    · have hraw := integral_sumRule hZ hH hW (hae.mono hsr)
      have hBnorm (z) : ((‖B z‖ : ℝ) : ℂ) = B z := (Complex.eq_coe_norm_of_nonneg
        (det_towerBlockedOperator_chamberGamma_standard_nonneg L ρ k N q χ (μ + mIn)
          Ac (ζ z))).symm
      have hint (a c : U × (Fin 2 ⊕ Fin 2)) :
          IntegrableOn (fun z ↦ ((‖B z‖ : ℝ) : ℂ) * D z a c) s ν := by
        simp only [hBnorm]
        exact integrableOn_det_mul_towerCoarseOperator_apply_of_constCoeff_ne_zero L bE ρ
          q χ μ (εIn : ℂ) hL1 hρ mIn j N qb Ac hF a c
      have hval (a c : U × (Fin 2 ⊕ Fin 2)) :
          (∫ z in s, ((‖B z‖ : ℝ) : ℂ) * D z a c ∂ν) = (I : ℂ) * E a c := by
        simp only [hBnorm]
        exact hv.2.2.2.2.2.2.2.1 a c
      obtain ⟨hVec, hPair⟩ := integrable_and_integral_mulVec_of_entry_means
        (ν := ν.restrict s) (w := fun z ↦ ‖B z‖) (D := D) (E := E) (I := I) hint hval v
      have hw : IntegrableOn (fun z ↦ ‖B z‖) s ν :=
        (continuous_det_towerBlockedOperator_towerFluctOfBasis L γ wt ρ bE q χ (μ + mIn)
          k N Ac).norm.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc)
      have hsq := integral_sum_norm_sq_eq_mean_add_centered (ν := ν.restrict s) (w := fun z ↦ ‖B z‖)
        (X := fun z ↦ D z *ᵥ v) (v := E *ᵥ v) (I := I) hw rfl
        (fun i ↦ (hVec i).1) (fun i ↦ (hVec i).2) hH
      change (∫ z in s, H z ∂ν) = _ at hsq
      simp only [δ, Matrix.sub_mulVec, Pi.sub_apply]
      rw [← hsq, ← hPair v, hraw, add_sub_cancel_left]
  · intro z
    change ∃ _, towerField _ _ _ _ (towerCurlScale L (Fin 3) k • A') _ = _
    rw [hscale3]
    exact (hsplit z).1
where
  /-- The three integrable terms of the chamber energy identity may be averaged separately. -/
  integral_sumRule {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {R Z H W : Ω → ℝ}
      {b L m : ℝ} (hZ : Integrable Z ν) (hH : Integrable H ν) (hW : Integrable W ν)
      (hsr : ∀ᵐ z ∂ν, R z = b * H z + L * (m * Z z + W z)) :
      (∫ z, R z ∂ν) = b * (∫ z, H z ∂ν) + L * (m * (∫ z, Z z ∂ν) + ∫ z, W z ∂ν) := by
    have hZW : Integrable (fun z ↦ m * Z z + W z) ν := (hZ.const_mul m).add hW
    rw [integral_congr_ae hsr, integral_add (hH.const_mul b) (hZW.const_mul L),
      integral_const_mul, integral_const_mul, integral_add (hZ.const_mul m) hW, integral_const_mul]

/-- Proposition 6.2, Step 1 at Wilson parameter one half on the tuned trajectory: the instance
`ρ = 1/2` of `exists_constants_forall_chamberTunedFlowPair_stop_determinant_moments_wilson`.
The two determinant weights, their normalizers, the mean and both variances all use the same
twisted field. The sum rule holds off the singular set of the blocked determinant. -/
theorem exists_constants_forall_chamberTunedFlowPair_stop_determinant_moments {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∃ CP γP : ℝ, 0 ≤ CP ∧ 0 < γP ∧ ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧
    ∀ (L : ℕ) [NeZero L], Odd L →
    ∀ {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)),
    IsReflectionEigenbasis bE →
    61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 →
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
    ∀ p0 : ℝ, ∀ᶠ m in atTop,
    ∃ ē : ℝ, 0 < ē ∧
      ∀ {CF γF : ℝ}, 𝒮 ≤ CF → 0 < γF → γF ≤ 24 →
      ∀ (T K : ℕ) (vK mbar eBar0 CSigma gammaSigma e' : ℝ), 0 ≤ CSigma → 0 ≤ gammaSigma →
      e' ∈ terminalCeilingSet eBar0 ε L ((L : ℝ) ^ m) (terminalCalibConst CP γP CF γF)
        orderedKZero CSigma gammaSigma →
      Real.exp (-vK) ≤ e' → depthSizeIndex L m 2 T vK 0 ≤ 0 →
      stopDepth L m 2 T vK < K → 1 ≤ p0 → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m 2 T K vK)) ≤ ē →
      ∀ j : ℕ, j + 1 = stopLevel L m 2 T K vK →
      ∀ P : ℝ, 0 ≤ P → P ≤ depthLogCharge L vK (K - (j + 1)) ^ 19 →
      ∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))) P, dirMean A = 0 →
        let k := j + 1
        let N := L * (L ^ m * chamberFlowSide L m T K k)
        let U := Fin 3 → ZMod N
        let e := Real.exp (-depthLogCharge L vK (K - k))
        let q := Real.exp (-depthLogCharge L vK K)
        let tw := fun i : Fin 3 ↦ θ i / (e * (N : ℝ))
        let Ag := A - gradient (Pi.single · 1) (basePointPotential A 0)
        let A' := Ag + fun l : LatticeLink U (Fin 3) ↦ tw l.dir
        let γ := chamberGamma
        let wt : Fin 4 → ℝ := ![6, 6 * √2, 6 * √2, 6]
        let μ := depthMass L mbar K
        let incoming := chamberTunedFlowPair L m T K vK ε α κd (1 / 2) bE mbar p0 2
        let flow := chamberFlowPairProduced (1 / 2) L m T K vK ε α κd bE mbar p0 incoming.1 k
        let side := L * chamberFlowSide L m T K k
        let phot := chamberPhotonField L k N rfl A'
        let V := chamberStepInteraction (1 / 2) ((L : ℝ) ^ k * μ) L k N (L ^ k * L ^ m) rfl
          (fun x ↦ cubeIndex (L ^ k * L ^ m) side x.1) e α (fun _ ↦ Real.pi / e)
          (flow.1 : ℂ) (connectedPolymers side) (extendFamily _ flow.2.1.1) phot 0
        let χ := fun _ : Set.powersetCard (Fin 3) 1 ↦ Real.pi / q
        let ζ := fun (z : TowerBasisIndex (Fin 3) L κb N k → ℝ) i l ↦
          towerFluctOfBasis (Fin 3) L bE k N z ⟨i, l⟩
        let Ac := towerCurlScale L (Fin 3) k • A'
        let B := fun z ↦ (towerBlockedOperator L γ wt (1 / 2) k N q χ (μ + incoming.1) Ac (ζ z)).det
        let D := fun z ↦ towerCoarseOperator L γ wt (1 / 2) k N q χ (μ + incoming.1) Ac (ζ z)
        let s := towerBox (Fin 3) L (κ := κb) k N
          (fun i : Fin k ↦ depthLogCharge L vK (K - (j - (i : ℕ))) ^ p0)
        let ν := Measure.pi fun _ : TowerBasisIndex (Fin 3) L κb N k ↦ gaussianReal 0 1
        let Aχ := phot + 0 + chamberSeamField (L ^ k * N) (fun _ ↦ Real.pi / e)
        let Dk := coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N)) γ wt (1 / 2)
          (fun x ↦ torusBlockIndex (L ^ k) N (siteCast (rfl : L ^ k * N = _) x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k)
          ((L : ℝ) ^ k * μ) (linkPhaseC e Aχ) (chamberSitePhase L k e Aχ)
        let E := Dk - Matrix.of fun a b ↦ pairCoeff (toLex (a, (1 : Fin 2))) (toLex (b, 0)) V
        let δ := fun z ↦ D z - E
        let I := ∫ z in s, ‖B z‖ ∂ν
        let g := fun S ↦
          ‖(Pi.basisFun ℂ ((U × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).ExteriorAlgebra.repr V S‖
        let A₄ := ∑ S : Finset ((U × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) with S.card = 4, g S
        let M := (L : ℝ) ^ m
        let C₀ := terminalCalibConst CP γP CF γF
        let δ₁ := 4 * C₀ ^ 2 * count₀ * M⁻¹ ^ 3 * e ^ (3 / 4 - 8 * ε)
        let δ₂ := 4 * C₀ ^ 4 * count₀ * M⁻¹ ^ 3 * e ^ (5 / 4 - 10 * ε)
        let d := ((blockPenaltyCoeff (L : ℝ) (j + 1))⁻¹ + (depthMass L mbar (K - (j + 1)))⁻¹)⁻¹
        let mIn := incoming.1
        let εIn := incoming.2
        let F := towerDensity L bE (1 / 2) q χ μ (εIn : ℂ) mIn j N
          (fun i ↦ depthLogCharge L vK (K - (j - (i : ℕ))) ^ p0) Ac
        let n := towerSize L N k
        let Z₀ := (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast n) γ wt (1 / 2)
          (linkPhaseC q (chamberSeamField n χ)) i + (μ : ℂ) • 1).det
        let y₀ := fun z ↦ Complex.exp (-((εIn : ℂ) * (n : ℂ) ^ 3)) * Z₀⁻¹ *
          (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast n) γ wt (1 / 2)
            (towerSeamLinkField L k N q χ Ac (ζ z)) i + ((μ + mIn : ℝ) : ℂ) • 1).det
        let a₀ := lineLandauMinimizer L N k (((L : ℝ) ^ k) ^ (1 / 2 : ℝ) • Ag)
        let wB := towerBlockedWeight L γ wt (1 / 2) bE k N q χ (μ + mIn) Ac
        let law := towerBoxLaw (Fin 3) L k N
          (fun i : Fin k ↦ depthLogCharge L vK (K - (j - (i : ℕ))) ^ p0) wB
        let Y := berezin (Pi.basisFun ℂ ((U × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) (WeightedEven.val _ 1 F)
        IsProbabilityMeasure law ∧ constCoeff (WeightedEven.val _ 1 F) ≠ 0 ∧
          0 < Y ∧ Y = (∫ z in s, y₀ z ∂ν) ∧
        (∀ z, 0 ≤ B z) ∧ (∀ᵐ z ∂ν.restrict s, IsUnit (B z)) ∧
        (∃ C : ℝ, 0 < C ∧
          F = (C : ℂ) • ∫ z in s, B z • NormedSpace.exp (WeightedEven.gaussianFormEven 1 (D z)) ∂ν ∧
          ∀ᵐ z ∂ν.restrict s, 0 ≤ (D z).det ∧ (C : ℂ) * (B z * (D z).det) = y₀ z) ∧
        (∀ᵐ z ∂ν.restrict s, ∃ u : CubicalCell (Fin 3 → ZMod n) (Fin 3) 1 → Circle,
          towerSeamLinkField L k N q χ Ac (ζ z) = (fun cell ↦ (u cell : ℂ)) ∧
          ∀ v : U × (Fin 2 ⊕ Fin 2) → ℂ,
          let ψ := ((((L : ℝ) ^ k) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) •
            (meanFieldC (ZMod.torusCast n) γ wt (1 / 2) (towerBlockMap L k N)
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) ((L : ℝ) ^ k * (μ + mIn))
              (towerSeamLinkField L k N q χ Ac (ζ z)) (towerSitePhase L k N q χ Ac (ζ z)) *ᵥ v)
          let Φ := D z *ᵥ v
          (star v ⬝ᵥ Φ).re = (blockPenaltyCoeff (L : ℝ) k)⁻¹ * ∑ i, ‖Φ i‖ ^ 2 +
            (L : ℝ) ^ k * ((μ + mIn) * (1 / 48 * ∑ i, ‖ψ i‖ ^ 2) +
              (1 / 2) / 2 * (1 / 48 * chamberEnergy (ZMod.torusCast n) u wt ψ))) ∧
        (∀ (u : (TowerBasisIndex (Fin 3) L κb N k → ℝ) →
            CubicalCell (Fin 3 → ZMod n) (Fin 3) 1 → Circle),
          (∀ z, towerSeamLinkField L k N q χ Ac (ζ z) = fun cell ↦ (u z cell : ℂ)) →
          ∀ v : U × (Fin 2 ⊕ Fin 2) → ℂ,
          let ψ := fun z ↦ ((((L : ℝ) ^ k) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) •
            (meanFieldC (ZMod.torusCast n) γ wt (1 / 2) (towerBlockMap L k N)
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) ((L : ℝ) ^ k * (μ + mIn))
              (towerSeamLinkField L k N q χ Ac (ζ z)) (towerSitePhase L k N q χ Ac (ζ z)) *ᵥ v)
          let Z := fun z ↦ ‖B z‖ * (1 / 48 * ∑ i, ‖ψ z i‖ ^ 2)
          let H := fun z ↦ ‖B z‖ * ∑ i, ‖(D z *ᵥ v) i‖ ^ 2
          let W := fun z ↦ ‖B z‖ * ((1 / 2) / 2 * (1 / 48 *
            chamberEnergy (ZMod.torusCast n) (u z) wt (ψ z)))
          let ψNorm := fun z ↦ 1 / 48 * ∑ i, ‖ψ z i‖ ^ 2
          let energy := fun z ↦ (1 / 2) / 2 * (1 / 48 *
            chamberEnergy (ZMod.torusCast n) (u z) wt (ψ z))
          ((∑ i, ‖v i‖ ^ 2) ≤ 1 → ∀ E : Set _, MeasurableSet E →
            (∫ z, (star v ⬝ᵥ (D z *ᵥ v)).re -
              (blockPenaltyCoeff (L : ℝ) k)⁻¹ * ∑ i, ‖(D z *ᵥ v) i‖ ^ 2 ∂law) ≤
              (L : ℝ) ^ k * (∫ z in E, (μ + mIn) * ψNorm z + energy z ∂law) +
                (1 / 4) * law.real Eᶜ) ∧
          IntegrableOn Z s ν ∧ IntegrableOn H s ν ∧ IntegrableOn W s ν ∧
          (L : ℝ) ^ k * ((μ + mIn) * (∫ z in s, Z z ∂ν) + ∫ z in s, W z ∂ν) =
            I * (star v ⬝ᵥ (E *ᵥ v)).re - (blockPenaltyCoeff (L : ℝ) k)⁻¹ *
              (I * (∑ i, ‖(E *ᵥ v) i‖ ^ 2) +
                ∫ z in s, ‖B z‖ * ∑ i, ‖(δ z *ᵥ v) i‖ ^ 2 ∂ν)) ∧
        (∀ z, ∃ φ₀ : (Fin 3 → ZMod n) → ℝ, towerField (Fin 3) L k N Ac (ζ z) =
          (fun l : LatticeLink (Fin 3 → ZMod n) (Fin 3) ↦ ((L : ℝ) ^ k)⁻¹ *
            (((L : ℝ) ^ k) ^ (1 / 2 : ℝ) * tw l.dir)) + a₀ +
              towerField (Fin 3) L k N 0 (ζ z) + gradient (Pi.single · 1) φ₀) ∧
        q * ‖a₀‖ = e * ((L : ℝ) ^ k)⁻¹ * ‖(L : ℝ) ^ k • lineLandauMinimizer L N k Ag‖ ∧
        A' ∈ chamberPhotonDomain L k N (L ^ k) rfl (L ^ m) e ε α ∧
        weightedCoeffNorm (Pi.basisFun ℂ ((U × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
          (fun _ ↦ C₀⁻¹ * e ^ (-1 / 4 + ε)) V ≤
            4 * e ^ (1 / 4 - 6 * ε) * (count₀ * (side : ℝ) ^ 3) ∧
        ((N : ℝ) ^ 3 * δ₁ ≤ 1 / 10 ^ 5 * e ^ (3 / 4 - 10 * ε) * d) ∧
        (δ₂ ≤ 1 / 10 ^ 6 * e ^ (5 / 4 - 12 * ε) * d ^ 2) ∧
        (A₄ ≤ (N : ℝ) ^ 3 * δ₂) ∧
        0 < I ∧ (∫ z in s, B z ∂ν) = (I : ℂ) ∧
        (∀ a b, ∫ z in s, B z * D z a b ∂ν = (I : ℂ) * E a b) ∧
        (∑ a, ∑ b, ‖pairCoeff (toLex (a, (1 : Fin 2))) (toLex (b, (0 : Fin 2))) V‖ ≤
          (N : ℝ) ^ 3 * δ₁) ∧
        IntegrableOn (fun z ↦ ‖B z‖ * ∑ a, ∑ b, ‖δ z a b‖ ^ 2) s ν ∧
          ∫ z in s, ‖B z‖ * ∑ a, ∑ b, ‖δ z a b‖ ^ 2 ∂ν ≤ I * (2 * (N : ℝ) ^ 3 * δ₂) ∧
        ∀ Ψ : ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) → ℂ, (∀ x i, Ψ (x, Sum.inr i) = 0) →
          (∀ b, ‖Ψ b‖ ^ 2 ≤ ((N : ℝ)⁻¹) ^ 3) →
          IntegrableOn (fun z ↦ ‖B z‖ * ∑ a, ‖(δ z *ᵥ Ψ) a‖ ^ 2) s ν ∧
          ∫ z in s, ‖B z‖ * ∑ a, ‖(δ z *ᵥ Ψ) a‖ ^ 2 ∂ν ≤ I * δ₂ :=
  exists_constants_forall_chamberTunedFlowPair_stop_determinant_moments_wilson (ρ := 1 / 2)
    (by norm_num) (by norm_num) hα0 hα1

/-- On side two, outside the native stopping-scale frame, a single mean-zero field of nonzero
curl witnesses positivity of the blocked determinant in the weak sense at both mass signs. -/
example :
    ∃ A ∈ terminalSmall (Fin 3) 2 1, dirMean A = 0 ∧
      Abelian.curl (Pi.single · 1) A ⟨0, 0, 1, by decide⟩ = 1 / 2 ∧
      ∀ (L : ℕ) [NeZero L] (k : ℕ) (q : ℝ) (χ : Set.powersetCard (Fin 3) 1 → ℝ)
          (ζ : TowerFluct (Fin 3) L 2 k),
      let B := fun m : ℝ ↦ towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6]
        (1 / 2) k 2 q χ m A ζ
      0 ≤ (B 1).det ∧ 0 ≤ (B (-1)).det := by
  let A := fun l : LatticeLink (Fin 3 → ZMod 2) (Fin 3) ↦
    (if l = ⟨0, 0⟩ then (1 / 4 : ℝ) else 0) -
      if l = ⟨(Pi.single 1 1 : Fin 3 → ZMod 2), 0⟩ then 1 / 4 else 0
  obtain ⟨hA, hm, hc⟩ := twoLink_mem_terminalSmall_and_curl 2 le_rfl
    (by norm_num : (0 : ℝ) < 1 / 4)
  refine ⟨A, ?_, hm, ?_, fun L _ k q χ ζ ↦ ?_⟩
  · simpa only [show 4 * (1 / 4 : ℝ) = 1 by norm_num] using hA
  · exact hc.trans (by norm_num)
  · exact ⟨det_towerBlockedOperator_chamberGamma_standard_nonneg L _ k 2 q χ 1 A ζ,
      det_towerBlockedOperator_chamberGamma_standard_nonneg L _ k 2 q χ (-1) A ζ⟩

-- Witness at a Wilson parameter other than `1/2`: the general form at `ρ = 1/3`, `α = 0`. Its
-- premises after `ρ`, `α` are those of the statement at `ρ = 1/2`, free of `ρ`; the ones after the
-- charge ceiling hold at the datum of `exists_stopDatum_mem_terminalCeilingSet`.
example
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :=
  exists_constants_forall_chamberTunedFlowPair_stop_determinant_moments_wilson (ρ := 1 / 3)
    (by norm_num) (by norm_num) (α := 0) le_rfl one_pos

end AbelianGauge

/-- info: 'AbelianGauge.exists_constants_forall_chamberTunedFlowPair_stop_determinant_moments'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_constants_forall_chamberTunedFlowPair_stop_determinant_moments

/-- info:
'AbelianGauge.exists_constants_forall_chamberTunedFlowPair_stop_determinant_moments_wilson'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.exists_constants_forall_chamberTunedFlowPair_stop_determinant_moments_wilson
