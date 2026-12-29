/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerDensityTunedWeights
public import GibbsMeasure.Model.AbelianGauge.Renormalization.QuadraticReadingEntries

/-!
# The mean of the coarse operator of the photon tower: `𝖤 𝒟 = D_{k⋆}(𝒜') - K_E`

QED3_supplement.tex, Theorem 5.16, proof, Step 8 (l.4582–4592), carried out at a general block
field in Proposition 6.2, proof, Step 1 (ii) (l.5175–5178): "A comparison of the logarithms of
the two sides of the identity in (a) gives `𝖤_N 𝒟 = D_{k⋆}(Ω) - K_E`", where
`𝒜_2 = ⟨Ψ̄, K_E Ψ⟩` is the part of degree `(1, 1)` of the interaction of the density of the
level. Here the comparison is made on the coefficients of `ψ̄_a ψ_c` of the two forms of the
density, entry by entry, with the mean written as the quotient of two box integrals:
`∫ det B · 𝒟_{ac} = (∫ det B) (D_{ac} - (K_E)_{ac})`, `(K_E)_{ac}` the coefficient of `ψ̄_a ψ_c`
of the interaction.

* `AbelianGauge.pairCoeff_val_towerDensity_eq_neg_mul_setIntegral_det_mul`: the coefficient of
  `ψ̄_a ψ_c` of the density of the tower is minus the constant of the mixture times
  `∫ det B · 𝒟_{ac}`, at every real added mass where the scalar part is nonzero.
* `AbelianGauge.setIntegral_det_mul_towerCoarseOperator_apply_eq_of_eq_gaussianDensity`: if the
  density of the tower is a Gaussian density `(det D₀)⁻¹ e^c exp(-⟨Ψ̄, D Ψ⟩ + V)` with a nonzero
  scalar part, then `∫ det B · 𝒟_{ac} = (∫ det B) (D_{ac} - V_{ψ̄_a ψ_c})`.
* `AbelianGauge.exists_chargeCeiling_flowPairNative_stop_setIntegral_det_mul_eq`: at the stop
  of the pair trajectory, for every `A ∈ Dom_{k⋆}`, with `D = D_{k⋆}(H_{k⋆} A + A_χ)` and `V`
  the evaluated interaction of the level.

The integral `∫ det B` is a positive real number there
(`exists_pos_setIntegral_det_towerBlockedOperator_eq`), and every entry of `det B · 𝒟` is
integrable (`integrableOn_det_mul_towerCoarseOperator_apply_of_constCoeff_ne_zero`). The bound
of the entries of `K_E` (l.4601) is not in this file.

## References

* QED3_supplement.tex: Theorem 5.16, proof, Step 8 (l.4582–4594); Proposition 6.2, proof,
  Step 1 (l.5139–5184).
-/

@[expose] public section

noncomputable section

open Finset Filter Topology MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm EuclideanSpace
open scoped ComplexOrder

namespace AbelianGauge

open Extraction Polymer CubicalCell Parametrix ChamberDirac Localization SimpleGraph Matrix
  ExteriorAlgebra.WeightedEven

/-- If `x₀ = C I₀ ≠ 0` and `-(C I₁) = x₀ (k - d)`, then `I₁ = I₀ (d - k)`. -/
theorem eq_mul_sub_of_neg_mul_eq_mul_sub {C I₁ I₀ k d x₀ : ℂ} (h0 : x₀ = C * I₀) (hx : x₀ ≠ 0)
    (h : -(C * I₁) = x₀ * (k - d)) : I₁ = I₀ * (d - k) := by
  subst h0
  refine mul_left_cancel₀ (left_ne_zero_of_mul hx) ?_
  linear_combination -h

section Mean

variable (L : ℕ) [NeZero L] [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
  [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] {κb : Type*} [Fintype κb]
  (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (ρ q : ℝ)
  (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (μ : ℝ) (εv : ℂ)

/-- **The coefficient of `ψ̄_a ψ_c` of the density of the tower** (QED3_supplement.tex
l.5162-5165, the first identity of Step 1 (i) read on the monomial `ψ̄_a ψ_c`): for `L > 1` and
`ρ ≥ 0`, at every real added mass and terminal field at which the scalar part of the density is
nonzero, the coefficient is minus the constant of the mixture times `∫_{Box} det B · 𝒟_{ac}`.
The integrand of the mixture is integrable there: its integral is not zero. -/
theorem pairCoeff_val_towerDensity_eq_neg_mul_setIntegral_det_mul (hL : 1 < L) (hρ : 0 ≤ ρ)
    (m : ℝ) (j N : ℕ) [NeZero N] (qb : Fin (j + 1) → ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (hF : constCoeff (WeightedEven.val _ 1 (towerDensity L bE ρ q αχ μ εv m j N qb A)) ≠ 0)
    (a c : (Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) :
    pairCoeff (toLex (a, (1 : Fin 2))) (toLex (c, (0 : Fin 2)))
        (WeightedEven.val _ 1 (towerDensity L bE ρ q αχ μ εv m j N qb A)) =
      -((Complex.exp (-(εv * ((towerSize L N (j + 1) : ℕ) : ℂ) ^ 3)) *
         (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (towerSize L N (j + 1))) chamberGamma
           ![6, 6 * √2, 6 * √2, 6] ρ
           (linkPhaseC q (chamberSeamField (towerSize L N (j + 1)) αχ)) i + (μ : ℂ) • 1).det⁻¹ /
        (((blockPenaltyCoeff (L : ℝ) (j + 1) : ℝ) : ℂ) ^
            Fintype.card ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) *
          (L : ℂ) ^ ((j + 1) * Fintype.card
            (((Fin 3 → ZMod (towerSize L N (j + 1))) × SignedPerm (Fin 3)) ×
              (Fin 2 ⊕ Fin 2))))) *
        ∫ z in towerBox (Fin 3) L (κ := κb) (j + 1) N qb,
          (towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ
              (μ + m) A (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩)).det *
            towerCoarseOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ
              (μ + m) A (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩) a c
          ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) := by
  have hE := towerDensity_eq_smul_setIntegral_towerBox_of_constCoeff_ne_zero L bE ρ q αχ μ εv
    hL hρ m j N qb A hF
  have hint : IntegrableOn (fun z : TowerBasisIndex (Fin 3) L κb N (j + 1) → ℝ ↦
      (towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ
          (μ + m) A (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩)).det •
        NormedSpace.exp (WeightedEven.gaussianFormEven 1 (towerCoarseOperator L
          chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ (μ + m) A
          (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩))))
      (towerBox (Fin 3) L (κ := κb) (j + 1) N qb)
      (Measure.pi fun _ : TowerBasisIndex (Fin 3) L κb N (j + 1) ↦ gaussianReal 0 1) := by
    by_contra hni
    refine hF ?_
    rw [hE, integral_undef hni, smul_zero, map_zero, map_zero]
  have hval : ∀ D : Matrix ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))
      ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ℂ,
      WeightedEven.val _ 1 (NormedSpace.exp (WeightedEven.gaussianFormEven 1 D)) =
        IsNilpotent.exp (gaussianForm D) := fun D ↦ by
    simpa using WeightedEven.val_exp_gaussianFormEven_add (w := 1) D 0
  rw [hE, map_smul, map_smul, smul_eq_mul, apply_val_integral _ hint]
  refine Eq.trans ?_ (mul_neg _ _)
  congr 1
  rw [← integral_neg]
  refine congrArg (MeasureTheory.integral _) (funext fun z ↦ ?_)
  rw [map_smul, map_smul, hval, pairCoeff_exp_gaussianForm, smul_eq_mul, mul_neg]

/-- **The mean of the coarse operator of a tower whose density is a Gaussian density with an
interaction** (QED3_supplement.tex l.4589-4592, "A comparison of the logarithms of the two
sides of the identity in (a) gives `𝖤_N 𝒟 = D_{k⋆}(Ω) - K_E`", at a general terminal field,
l.5175-5178): for `L > 1` and `ρ ≥ 0`, at every real added mass `m` of either sign and terminal
field `A`, if the density of the tower has a nonzero scalar part and equals the Gaussian
density `(det D₀)⁻¹ e^{c₀} exp(-⟨Ψ̄, D Ψ⟩ + V)` of a matrix `D` and an even interaction `V`,
then for all indices `a`, `c`: `∫_{Box} det B · 𝒟_{ac} = (∫_{Box} det B) (D_{ac} - (K_V)_{ac})`
with `(K_V)_{ac}` the coefficient of `ψ̄_a ψ_c` of `V`. Both hypotheses hold at the stop of the
pair trajectory (`exists_chargeCeiling_flowPairNative_stop_setIntegral_det_mul_eq`). -/
theorem setIntegral_det_mul_towerCoarseOperator_apply_eq_of_eq_gaussianDensity (hL : 1 < L)
    (hρ : 0 ≤ ρ) (m : ℝ) (j N : ℕ) [NeZero N] (qb : Fin (j + 1) → ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (hF : constCoeff (WeightedEven.val _ 1 (towerDensity L bE ρ q αχ μ εv m j N qb A)) ≠ 0)
    {D₀ Dk : Matrix ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))
      ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ℂ} {c₀ : ℂ}
    {V : WeightedEven (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1}
    (hN : towerDensity L bE ρ q αχ μ εv m j N qb A = WeightedEven.gaussianDensity 1 D₀ Dk c₀ V)
    (a c : (Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) :
    ∫ z in towerBox (Fin 3) L (κ := κb) (j + 1) N qb,
        (towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ
            (μ + m) A (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩)).det *
          towerCoarseOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ
            (μ + m) A (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩) a c
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1) =
      (∫ z in towerBox (Fin 3) L (κ := κb) (j + 1) N qb,
        (towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ
          (μ + m) A (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩)).det
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) *
      (Dk a c - pairCoeff (toLex (a, (1 : Fin 2))) (toLex (c, (0 : Fin 2)))
        (WeightedEven.val _ 1 V)) := by
  have h1 := pairCoeff_val_towerDensity_eq_neg_mul_setIntegral_det_mul L bE ρ q αχ μ εv hL hρ m
    j N qb A hF a c
  have h2 := constCoeff_val_towerDensity_eq_mul_setIntegral_det L bE ρ q αχ μ εv hL hρ m j N qb A
  have h3 := pairCoeff_val_gaussianDensity 1 a c D₀ Dk c₀ V
  rw [← hN] at h3
  exact eq_mul_sub_of_neg_mul_eq_mul_sub h2 hF (h1.symm.trans h3)

end Mean

/-- **`𝖤^{A'} 𝒟 = D_{k⋆}(𝒜') - K_E` at the stop of the pair trajectory, at every real element
of `Dom_{k⋆}`** (QED3_supplement.tex l.5175-5178, Proposition 6.2, proof, Step 1 (ii), the
displayed identity; l.4589-4592): with the hypotheses of
`exists_chargeCeiling_flowPairNative_stop_eq_towerDensity` (a real incoming mass `m_in` whose
produced masses obey `|m_i| ≤ e_i^{3/4-8ε}` below the stop; the print's is the tuned one;
the incoming vacuum energy does not enter), for every `A ∈ Dom_{t+1}` at the stop level
`t + 1 = k_⋆` and all indices `a`, `c`: `∫_{Box} det B · 𝒟_{ac} = (∫_{Box} det B) (D_{ac} -
(K_E)_{ac})`, where `B`
and `𝒟` are the blocked and the coarse operator of the tower at the lattice mass `m̄_K + m_in`
and the terminal field `(L^{t+1})^{1/2} A`, `D = D_{k⋆}(H_{k⋆} A + A_χ)` is the coarse operator
of the level at the reference mass `L^{k⋆} m̄_K`, the charge `e_⋆` and the character `π / e_⋆`,
and `(K_E)_{ac}` is the coefficient of `ψ̄_a ψ_c` of the evaluated interaction of the level at
the produced mass `m_{k⋆}` and activity `𝓔_{k⋆}`. The integral `∫_{Box} det B` is a positive
real number and every entry of `det B · 𝒟` is integrable
(`exists_chargeCeiling_flowPairNative_stop_mixture_and_weights`), so this is the mean under the
measure proportional to `det B mup`. No sign is assumed on the lattice mass. DIFFERENCES FROM
THE PRINT, said first: `K_E` contains the mass term `-m_{k⋆} ⟨ψ̄, ψ⟩` of the interaction, which
vanishes on the tuned trajectory (`m_{k⋆} = 0`, l.4583); the print's field `𝒜' = H_{k⋆} A'` is
the photon field `chamberPhotonField` of `A`; the bound of the entries of `K_E` is not part of
the statement. -/
theorem exists_chargeCeiling_flowPairNative_stop_setIntegral_det_mul_eq {ρ : ℝ}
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
        ∀ a c : (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (t + 1)))) × (Fin 2 ⊕ Fin 2), ∫
          z in towerBox (Fin 3) L (κ := κb) (t + 1) (L * (L ^ m * chamberFlowSide L m T K (t + 1)))
          (fun k : Fin (t + 1) ↦ depthLogCharge L vK (K - (t - (k : ℕ))) ^ p0),
          (towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (t + 1) (L * (L ^ m *
          chamberFlowSide L m T K (t + 1))) (Real.exp (-depthLogCharge L vK K)) (fun _ ↦ Real.pi /
          Real.exp (-depthLogCharge L vK K)) ((depthMass L mbar K) + mIn) (towerCurlScale L (Fin 3)
          (t + 1) • A) (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (t + 1) (L * (L ^ m *
          chamberFlowSide L m T K (t + 1))) z ⟨i, l⟩)).det * towerCoarseOperator L chamberGamma ![6,
          6 * √2, 6 * √2, 6] ρ (t + 1) (L * (L ^ m * chamberFlowSide L m T K (t + 1))) (Real.exp
          (-depthLogCharge L vK K)) (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))
          ((depthMass L mbar K) + mIn) (towerCurlScale L (Fin 3) (t + 1) • A) (fun i l ↦
          towerFluctOfBasis (Fin 3) L bE (t + 1) (L * (L ^ m * chamberFlowSide L m T K (t + 1))) z
          ⟨i, l⟩) a c ∂(Measure.pi fun _ ↦ gaussianReal 0 1) = (∫ z in towerBox (Fin 3) L (κ := κb)
          (t + 1) (L * (L ^ m * chamberFlowSide L m T K (t + 1))) (fun k : Fin (t + 1) ↦
          depthLogCharge L vK (K - (t - (k : ℕ))) ^ p0), (towerBlockedOperator L chamberGamma ![6, 6
          * √2, 6 * √2, 6] ρ (t + 1) (L * (L ^ m * chamberFlowSide L m T K (t + 1))) (Real.exp
          (-depthLogCharge L vK K)) (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))
          ((depthMass L mbar K) + mIn) (towerCurlScale L (Fin 3) (t + 1) • A) (fun i l ↦
          towerFluctOfBasis (Fin 3) L bE (t + 1) (L * (L ^ m * chamberFlowSide L m T K (t + 1))) z
          ⟨i, l⟩)).det ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) * (coarseOperatorC (n := 2)
          (ZMod.torusCast (L ^ (t + 1) * (L * (L ^ m * chamberFlowSide L m T K (t + 1)))))
          chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ (t + 1)) (L * (L ^ m
          * chamberFlowSide L m T K (t + 1))) (siteCast (rfl : L ^ (t + 1) * (L * (L ^ m *
          chamberFlowSide L m T K (t + 1))) = L ^ (t + 1) * (L * (L ^ m * chamberFlowSide L m T K (t
          + 1)))) x)) ((L ^ (t + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (t + 1)) ((L : ℝ) ^ (t + 1) *
          depthMass L mbar K) (linkPhaseC (Real.exp (-depthLogCharge L vK (K - (t + 1))))
          (chamberPhotonField L (t + 1) (L * (L ^ m * chamberFlowSide L m T K (t + 1))) rfl A + 0 +
          chamberSeamField (L ^ (t + 1) * (L * (L ^ m * chamberFlowSide L m T K (t + 1)))) (fun _ ↦
          Real.pi / Real.exp (-depthLogCharge L vK (K - (t + 1)))))) (chamberSitePhase L (t + 1)
          (Real.exp (-depthLogCharge L vK (K - (t + 1)))) (chamberPhotonField L (t + 1) (L * (L ^ m
          * chamberFlowSide L m T K (t + 1))) rfl A + 0 + chamberSeamField (L ^ (t + 1) * (L * (L ^
          m * chamberFlowSide L m T K (t + 1)))) (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK
          (K - (t + 1)))))) a c - pairCoeff (toLex (a, (1 : Fin 2))) (toLex (c, (0 : Fin 2)))
          (chamberStepInteraction ρ ((L : ℝ) ^ (t + 1) * depthMass L mbar K) L (t + 1) (L * (L ^ m *
          chamberFlowSide L m T K (t + 1))) (L ^ (t + 1) * L ^ m) rfl (fun x ↦ cubeIndex (L ^ (t +
          1) * L ^ m) (L * chamberFlowSide L m T K (t + 1)) x.1) (Real.exp (-depthLogCharge L vK (K
          - (t + 1)))) α (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (t + 1))))
          (((chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn (t + 1)).1 : ℝ) : ℂ)
          (connectedPolymers (L * chamberFlowSide L m T K (t + 1))) (extendFamily _
          (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0 (fun n ↦ (chamberFlowPairProduced
          ρ L m T K vK ε α κd bE mbar p0 mIn n).1) (t + 1)).1.1) (chamberPhotonField L (t + 1) (L *
          (L ^ m * chamberFlowSide L m T K (t + 1))) rfl A) 0)) := by
  have hL1 : 1 < L :=
    lt_of_lt_of_le (by norm_num) (four_pow_le_and_le_rpow_of_flowParameter hLfl).1
  intro κd hκd1 hκd2 ε hε hεbar hα p0
  filter_upwards [exists_chargeCeiling_flowPairNative_stop_printForm hρ hρ1 L hL hα0 hα1 bE hbE
    hLfl κd hκd1 hκd2 ε hε hεbar hα p0,
    exists_chargeCeiling_flowPairNative_stop_eq_towerDensity hρ hρ1 L hL hα0 hα1 bE hbE hLfl κd
      hκd1 hκd2 ε hε hεbar hα p0] with m hm hn
  refine hm.elim fun ē₁ H1 ↦ hn.elim fun ē₂ H2 ↦ ⟨min ē₁ ē₂, lt_min H1.1 H2.1,
    fun r T K vK mbar hvK hr hgrow hsize hidx hstop hmbar hcharge mIn hprod 𝔓 h𝔓 t ht A hA
      a c ↦ ?_⟩
  have h1 := (H1.2 r T K vK mbar hvK hr hgrow hsize hidx hstop hmbar
    (hcharge.trans (min_le_left _ _)) mIn 0 hprod 𝔓 h𝔓 t ht A hA).1
  have h2 := (H2.2 r T K vK mbar hvK hr hgrow hsize hidx hstop hmbar
    (hcharge.trans (min_le_right _ _)) mIn 0 hprod 𝔓 h𝔓 t ht A hA).1
  exact setIntegral_det_mul_towerCoarseOperator_apply_eq_of_eq_gaussianDensity L bE ρ _ _ _ _
    hL1 hρ.le _ _ _ _ _ h1 h2.symm a c

end AbelianGauge

/-! ### Axiom guards -/

/-- info:
'AbelianGauge.eq_mul_sub_of_neg_mul_eq_mul_sub' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.eq_mul_sub_of_neg_mul_eq_mul_sub

/-- info:
'AbelianGauge.pairCoeff_val_towerDensity_eq_neg_mul_setIntegral_det_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.pairCoeff_val_towerDensity_eq_neg_mul_setIntegral_det_mul

/-- info:
'AbelianGauge.setIntegral_det_mul_towerCoarseOperator_apply_eq_of_eq_gaussianDensity'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.setIntegral_det_mul_towerCoarseOperator_apply_eq_of_eq_gaussianDensity

/-- info:
'AbelianGauge.exists_chargeCeiling_flowPairNative_stop_setIntegral_det_mul_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_chargeCeiling_flowPairNative_stop_setIntegral_det_mul_eq
