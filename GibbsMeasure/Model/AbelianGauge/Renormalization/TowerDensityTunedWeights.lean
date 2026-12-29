/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerDensityTunedPrintForm
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerDensityNormalisation
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerCoarseWeighted

/-!
# The mixture and the weights of the photon tower on the pair trajectory at its stop

QED3_supplement.tex l.5139-5174 (Proposition 6.2, proof, Step 1, clause (i)), read clause by
clause against the one statement of this file.

THE FRAME. The print: the tuned pair of Theorem 5.16 (l.4414), `θ ∈ ℝ³`, `A` coclosed of mean
zero with `|dA|_∞ ≤ p_⋆`, `A' = A + c_θ ∈ Dom_{k⋆}` (l.5141-5142), and "any real element of
`Dom_{k⋆}`" (l.5157). Here: every real incoming pair `(m_in, ε^v_in)` of the carrier's pair
trajectory whose produced masses obey `|m_i| ≤ e_i^{3/4-8ε}` below the stop (the tuned pair is
one), and every `A ∈ Dom_{t+1}` at the stop level `t + 1`. The density is `towerDensity` at the
level-zero data and at the field `(L^{t+1})^{1/2} A`; its equality with the native density
`𝓕_{k⋆}` of the trajectory is `exists_chargeCeiling_flowPairNative_stop_eq_towerDensity` and
is not repeated in the statement.

CLAUSES OF (i) IN THE STATEMENT, in its order: `𝓕(A; 0) ≠ 0` (l.5162); `{det B = 0}` is null
(l.5161); the first identity of l.5165 with the constant written out; that constant is a
positive real (l.5163); `∫ det B dmup` is a positive real (the first measure of l.5162 can be
normalised); `∫ dΨ 𝓕(A) ≥ 0`; every entry of `det B · 𝒟` is integrable on the box (not a
clause of (i): it is what the mean `𝖤^{A'} 𝒟` of (ii) needs); `det B ≥ 0` at every point
(l.5160); off the null set `det 𝒟 ≥ 0` (l.5163) and the second identity of l.5165, whose right
side is `e^{-ε^v T³} det(D_0(A_χ) + m̄_K)⁻¹ det 𝒟_0` with `𝒟_0` at the fine link field of the
tower (the print's `y_0(Af_0(A', ζ))`, l.5167-5174, with the antiperiodic character carried
by the seam field `A_χ`).

WEAKER THAN THE PRINT'S (i): `Y_*(A') > 0` (l.5162) is `∫ dΨ 𝓕(A) ≥ 0` only, so the second
measure is not normalised here (`TowerDensityTunedTerminal` proves the strict positivity at
the stop of the tuned trajectory, under the premises of the carrier's terminal remainder).
NOT IN THE STATEMENT: the integrability of `‖ψ‖²`, `‖Φ‖²`, `(ψ, ∇^*∇ψ)` (l.4571-4575); the
estimates (ii) (l.5175-5179); the identity (iii) (pointwise in `TowerCoarseSumRule`); the
photon decomposition (iv) (l.5181-5182). This is NOT Step 1 in full.

## References

* QED3_supplement.tex: Proposition 6.2, proof, Step 1 (l.5139-5184); Theorem 5.16, proof, Steps
  4-6 (l.4536-4575).
-/

@[expose] public section

noncomputable section

open Finset Filter Topology MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm EuclideanSpace
open scoped ComplexOrder

namespace AbelianGauge

open Extraction Polymer CubicalCell Parametrix ChamberDirac Localization SimpleGraph Matrix
  ExteriorAlgebra.WeightedEven

/-- **Clauses of Step 1 (i) at the stop of the pair trajectory** (QED3_supplement.tex
l.5160-5174; WEAKER THAN THE PRINT, said first: `Y_*(A') > 0` appears as `∫ dΨ 𝓕(A) ≥ 0`, and
(ii), (iii), (iv) are not part of the statement): with the hypotheses of
`exists_chargeCeiling_flowPairNative_stop_eq_towerDensity` (a real incoming pair `(m_in, ε^v_in)`
whose produced masses obey `|m_i| ≤ e_i^{3/4-8ε}` below the stop; the print's pair is the tuned
one), for every `A ∈ Dom_{t+1}`, at the level-zero data `(m̄_K, e_0, π / e_0, ε^v_in, m_in)`,
the trajectory's radii and the terminal field `(L^{t+1})^{1/2} A`, for the density
`towerDensity` (the native density of the trajectory by that theorem), in this order:
(1) the scalar part of the density is nonzero; (2) `det B` at the lattice mass `m̄_K + m_in` is
a unit almost everywhere on the box; (3) the density is `C ∫_{Box} det B exp(-⟨Ψ̄, 𝒟 Ψ⟩)`,
`C = e^{-ε^v T³} det(D_0(A_χ) + m̄_K)⁻¹ / (b_{t+1}^n L^{(t+1) d})`; (4) `C` is a positive
real; (5) `∫_{Box} det B` is a positive real; (6) the Berezin integral of the density is `≥ 0`;
(7) every entry of `det B · 𝒟` is integrable on the box; (8) `det B ≥ 0` at every point;
(9) almost everywhere `det 𝒟 ≥ 0` and `C det B det 𝒟 = e^{-ε^v T³} det(D_0(A_χ) + m̄_K)⁻¹
det(D(A_0) + m̄_K + m_in)`, `D(A_0)` at the fine link field of the tower. No sign is assumed
on the lattice mass `m̄_K + m_in`; the reference mass `m̄_K` is positive. -/
theorem exists_chargeCeiling_flowPairNative_stop_mixture_and_weights {ρ : ℝ} (hρ : 0 < ρ)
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
          gaussianReal 0 1) ∧
        (∃ c : ℝ, 0 < c ∧ (Complex.exp (-((εIn : ℂ) * ((towerSize L (L * (L ^ m * chamberFlowSide L
          m T K (t + 1))) (t + 1) : ℕ) : ℂ) ^ 3)) * (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast
          (towerSize L (L * (L ^ m * chamberFlowSide L m T K (t + 1))) (t + 1))) chamberGamma ![6,
          6 * √2, 6 * √2, 6] ρ (linkPhaseC (Real.exp (-depthLogCharge L vK K)) (chamberSeamField
          (towerSize L (L * (L ^ m * chamberFlowSide L m T K (t + 1))) (t + 1)) (fun _ ↦ Real.pi /
          Real.exp (-depthLogCharge L vK K)))) i + ((depthMass L mbar K) : ℂ) • 1).det⁻¹ /
          (((blockPenaltyCoeff (L : ℝ) (t + 1) : ℝ) : ℂ) ^ Fintype.card ((Fin 3 → ZMod (L * (L ^ m
          * chamberFlowSide L m T K (t + 1)))) × (Fin 2 ⊕ Fin 2)) * (L : ℂ) ^ ((t + 1) *
          Fintype.card (((Fin 3 → ZMod (towerSize L (L * (L ^ m * chamberFlowSide L m T K (t + 1)))
          (t + 1))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))))) = (c : ℂ)) ∧
        (∃ Z : ℝ, 0 < Z ∧ ∫ z in towerBox (Fin 3) L (κ := κb) (t + 1) (L * (L ^ m * chamberFlowSide
          L m T K (t + 1))) (fun k : Fin (t + 1) ↦ depthLogCharge L vK (K - (t - (k : ℕ))) ^ p0),
          (towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (t + 1) (L * (L ^ m *
          chamberFlowSide L m T K (t + 1))) (Real.exp (-depthLogCharge L vK K)) (fun _ ↦ Real.pi /
          Real.exp (-depthLogCharge L vK K)) ((depthMass L mbar K) + mIn) (towerCurlScale L (Fin 3)
          (t + 1) • A) (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (t + 1) (L * (L ^ m *
          chamberFlowSide L m T K (t + 1))) z ⟨i, l⟩)).det ∂(Measure.pi fun _ ↦ gaussianReal 0 1) =
          (Z : ℂ)) ∧
        0 ≤ berezin (Pi.basisFun ℂ (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (t + 1))))
          × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) (WeightedEven.val _ 1 (towerDensity L bE ρ (Real.exp
          (-depthLogCharge L vK K)) (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))
          (depthMass L mbar K) (εIn : ℂ) mIn t (L * (L ^ m * chamberFlowSide L m T K (t + 1))) (fun
          k : Fin (t + 1) ↦ depthLogCharge L vK (K - (t - (k : ℕ))) ^ p0) (towerCurlScale L (Fin 3)
          (t + 1) • A))) ∧
        (∀ a c : (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (t + 1)))) × (Fin 2 ⊕ Fin 2),
          IntegrableOn (fun z : TowerBasisIndex (Fin 3) L κb (L * (L ^ m * chamberFlowSide L m T K
          (t + 1))) (t + 1) → ℝ ↦ (towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (t
          + 1) (L * (L ^ m * chamberFlowSide L m T K (t + 1))) (Real.exp (-depthLogCharge L vK K))
          (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) ((depthMass L mbar K) + mIn)
          (towerCurlScale L (Fin 3) (t + 1) • A) (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (t + 1)
          (L * (L ^ m * chamberFlowSide L m T K (t + 1))) z ⟨i, l⟩)).det * towerCoarseOperator L
          chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (t + 1) (L * (L ^ m * chamberFlowSide L m T K (t +
          1))) (Real.exp (-depthLogCharge L vK K)) (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L
          vK K)) ((depthMass L mbar K) + mIn) (towerCurlScale L (Fin 3) (t + 1) • A) (fun i l ↦
          towerFluctOfBasis (Fin 3) L bE (t + 1) (L * (L ^ m * chamberFlowSide L m T K (t + 1))) z
          ⟨i, l⟩) a c) (towerBox (Fin 3) L (κ := κb) (t + 1) (L * (L ^ m * chamberFlowSide L m T K
          (t + 1))) (fun k : Fin (t + 1) ↦ depthLogCharge L vK (K - (t - (k : ℕ))) ^ p0))
          (Measure.pi fun _ ↦ gaussianReal 0 1)) ∧
        (∀ z : TowerBasisIndex (Fin 3) L κb (L * (L ^ m * chamberFlowSide L m T K (t + 1))) (t + 1)
          → ℝ, 0 ≤ (towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (t + 1) (L * (L ^
          m * chamberFlowSide L m T K (t + 1))) (Real.exp (-depthLogCharge L vK K)) (fun _ ↦
          Real.pi / Real.exp (-depthLogCharge L vK K)) ((depthMass L mbar K) + mIn) (towerCurlScale
          L (Fin 3) (t + 1) • A) (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (t + 1) (L * (L ^ m *
          chamberFlowSide L m T K (t + 1))) z ⟨i, l⟩)).det) ∧
        (∀ᵐ z ∂((Measure.pi fun _ ↦ gaussianReal 0 1).restrict (towerBox (Fin 3) L (κ := κb) (t +
          1) (L * (L ^ m * chamberFlowSide L m T K (t + 1))) (fun k : Fin (t + 1) ↦ depthLogCharge
          L vK (K - (t - (k : ℕ))) ^ p0))), 0 ≤ (towerCoarseOperator L chamberGamma ![6, 6 * √2, 6
          * √2, 6] ρ (t + 1) (L * (L ^ m * chamberFlowSide L m T K (t + 1))) (Real.exp
          (-depthLogCharge L vK K)) (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))
          ((depthMass L mbar K) + mIn) (towerCurlScale L (Fin 3) (t + 1) • A) (fun i l ↦
          towerFluctOfBasis (Fin 3) L bE (t + 1) (L * (L ^ m * chamberFlowSide L m T K (t + 1))) z
          ⟨i, l⟩)).det ∧ (Complex.exp (-((εIn : ℂ) * ((towerSize L (L * (L ^ m * chamberFlowSide L
          m T K (t + 1))) (t + 1) : ℕ) : ℂ) ^ 3)) * (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast
          (towerSize L (L * (L ^ m * chamberFlowSide L m T K (t + 1))) (t + 1))) chamberGamma ![6,
          6 * √2, 6 * √2, 6] ρ (linkPhaseC (Real.exp (-depthLogCharge L vK K)) (chamberSeamField
          (towerSize L (L * (L ^ m * chamberFlowSide L m T K (t + 1))) (t + 1)) (fun _ ↦ Real.pi /
          Real.exp (-depthLogCharge L vK K)))) i + ((depthMass L mbar K) : ℂ) • 1).det⁻¹ /
          (((blockPenaltyCoeff (L : ℝ) (t + 1) : ℝ) : ℂ) ^ Fintype.card ((Fin 3 → ZMod (L * (L ^ m
          * chamberFlowSide L m T K (t + 1)))) × (Fin 2 ⊕ Fin 2)) * (L : ℂ) ^ ((t + 1) *
          Fintype.card (((Fin 3 → ZMod (towerSize L (L * (L ^ m * chamberFlowSide L m T K (t + 1)))
          (t + 1))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))))) * ((towerBlockedOperator L
          chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (t + 1) (L * (L ^ m * chamberFlowSide L m T K (t +
          1))) (Real.exp (-depthLogCharge L vK K)) (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L
          vK K)) ((depthMass L mbar K) + mIn) (towerCurlScale L (Fin 3) (t + 1) • A) (fun i l ↦
          towerFluctOfBasis (Fin 3) L bE (t + 1) (L * (L ^ m * chamberFlowSide L m T K (t + 1))) z
          ⟨i, l⟩)).det * (towerCoarseOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (t + 1) (L *
          (L ^ m * chamberFlowSide L m T K (t + 1))) (Real.exp (-depthLogCharge L vK K)) (fun _ ↦
          Real.pi / Real.exp (-depthLogCharge L vK K)) ((depthMass L mbar K) + mIn) (towerCurlScale
          L (Fin 3) (t + 1) • A) (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (t + 1) (L * (L ^ m *
          chamberFlowSide L m T K (t + 1))) z ⟨i, l⟩)).det) = Complex.exp (-((εIn : ℂ) *
          ((towerSize L (L * (L ^ m * chamberFlowSide L m T K (t + 1))) (t + 1) : ℕ) : ℂ) ^ 3)) *
          (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (towerSize L (L * (L ^ m * chamberFlowSide
          L m T K (t + 1))) (t + 1))) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC (Real.exp
          (-depthLogCharge L vK K)) (chamberSeamField (towerSize L (L * (L ^ m * chamberFlowSide L
          m T K (t + 1))) (t + 1)) (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)))) i +
          ((depthMass L mbar K) : ℂ) • 1).det⁻¹ * (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast
          (towerSize L (L * (L ^ m * chamberFlowSide L m T K (t + 1))) (t + 1))) chamberGamma ![6,
          6 * √2, 6 * √2, 6] ρ (towerSeamLinkField L (t + 1) (L * (L ^ m * chamberFlowSide L m T K
          (t + 1))) (Real.exp (-depthLogCharge L vK K)) (fun _ ↦ Real.pi / Real.exp
          (-depthLogCharge L vK K)) (towerCurlScale L (Fin 3) (t + 1) • A) (fun i l ↦
          towerFluctOfBasis (Fin 3) L bE (t + 1) (L * (L ^ m * chamberFlowSide L m T K (t + 1))) z
          ⟨i, l⟩)) i + (((depthMass L mbar K) + mIn : ℝ) : ℂ) • 1).det) := by
  have hL1 : 1 < L := lt_of_lt_of_le (by norm_num) (four_pow_le_and_le_rpow_of_flowParameter hLfl).1
  intro κd hκd1 hκd2 ε hε hεbar hα p0
  filter_upwards [exists_chargeCeiling_flowPairNative_stop_printForm hρ hρ1 L hL hα0 hα1 bE hbE
    hLfl κd hκd1 hκd2 ε hε hεbar hα p0] with m hm
  refine hm.elim fun ē hē ↦ ⟨ē, hē.1, fun r T K vK mbar hvK hr hgrow hsize hidx hstop hmbar
    hcharge mIn εIn hprod 𝔓 h𝔓 t ht A hA ↦ ?_⟩
  have h := hē.2 r T K vK mbar hvK hr hgrow hsize hidx hstop hmbar hcharge mIn εIn hprod 𝔓 h𝔓
    t ht A hA
  have hμ := depthMass_pos hL1 hmbar K
  exact ⟨h.1, h.2.1, h.2.2,
    exists_pos_mixtureConstant_eq L ρ _ _ _ εIn hL1 hρ.le hμ _ _,
    exists_pos_setIntegral_det_towerBlockedOperator_eq L bE ρ _ _ _ _ hL1 hρ.le _ _ _ _ _ h.1,
    berezin_val_towerDensity_nonneg L bE ρ _ _ _ εIn hL1 hρ.le hμ _ _ _ _ _,
    fun a c ↦ integrableOn_det_mul_towerCoarseOperator_apply_of_constCoeff_ne_zero L bE ρ _ _ _
      _ hL1 hρ.le _ _ _ _ _ h.1 a c,
    fun z ↦ det_towerBlockedOperator_chamberGamma_standard_nonneg L ρ _ _ _ _ _ _ _,
    h.2.1.mono fun z hz ↦
      ⟨det_towerCoarseOperator_chamberGamma_standard_nonneg L hL1 ρ _ _ _ _ _ _ _ hz,
        mixtureConstant_mul_det_towerBlockedOperator_mul_det_towerCoarseOperator L ρ _ _ _ _
          hL1 _ _ _ _ _ hz⟩⟩

end AbelianGauge

/-- info:
'AbelianGauge.exists_chargeCeiling_flowPairNative_stop_mixture_and_weights'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_chargeCeiling_flowPairNative_stop_mixture_and_weights
