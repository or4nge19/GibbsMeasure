/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerStepDensity
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerBoxFubiniZero
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerOperatorContinuous

/-!
# The level-one density of the one-step tower in the coordinates of the tower

At a positive lattice mass the level-one density `AbelianGauge.towerStepDensity` is a constant
times the box integral of `det G_0(ζ) exp(-⟨Ψ̄', 𝒟(ζ) Ψ'⟩)` over the photon coordinates of the step
(`AbelianGauge.towerStepDensity_eq_smul_setIntegral`, `G_0 = L⁻¹ B`). This file writes that
integral over the box `towerBox` of the tower of one level, in its basis coordinates, with the
weight `det B` and the factor `L^{-d}` of `det G_0 = L^{-d} det B` moved into the constant, `d`
the number of chamber modes of the fine torus: the base of the mixture of several steps.

* `AbelianGauge.towerStepDensity_eq_smul_setIntegral_towerBox`.

## References

* QED3_supplement.tex: Theorem 5.16 (l.4439–4466) and its proof, Step 4 (l.4536–4547).
-/

@[expose] public section

noncomputable section

open Matrix Finset MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm CubicalCell

namespace AbelianGauge

open Extraction

/-! ### The level-one density in the coordinates of the tower -/

section Base

variable (L : ℕ) [NeZero L] (N : ℕ) [NeZero N]
  [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))] {T : ℕ} [NeZero T]
  [LinearOrder (ChamberSite T × (Fin 2 ⊕ Fin 2))] (hT : towerSize L N 1 = T) {κb : Type*}
  [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))

/-- **The level-one density in the coordinates of the tower** (QED3_supplement.tex l.4544–4547
for one step, in the form of l.4458–4465): for `ρ ≥ 0`, `L > 1` and a positive lattice mass
`μ + m`, at every reference mass, radius and terminal field,
`𝓕_1 = e^{-ε^v T³} det(D_0(A_χ) + μ)⁻¹ L^{-d} ∫_{Box} det B(z) exp(-⟨Ψ̄', 𝒟(z) Ψ'⟩) dμ_I(z)`: the
integral over the box `towerBox` of the tower of one level, in its basis coordinates `z`, of the
determinant of the blocked operator times the Gaussian of the coarse operator of the tower of
one step, at the link fluctuations `E z`; `d` is the number of chamber modes of the fine torus
(`det G_0 = L^{-d} det B`). The constant does not depend on the terminal field or on the
radius. -/
theorem towerStepDensity_eq_smul_setIntegral_towerBox (hL : 1 < L) {ρ : ℝ} (hρ : 0 ≤ ρ) (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (μ : ℝ) (εv : ℂ) {m : ℝ} (hm : 0 < μ + m)
    (qb : Fin (0 + 1) → ℝ) (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) :
    towerStepDensity L N hT bE ρ (qb 0) q αχ μ εv m A =
      (Complex.exp (-(εv * (T : ℂ) ^ 3)) *
            (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ
              (linkPhaseC q (chamberSeamField T αχ)) i + (μ : ℂ) • 1).det⁻¹ *
          ((L : ℂ) ^ Fintype.card
            (((Fin 3 → ZMod (towerSize L N (0 + 1))) × SignedPerm (Fin 3)) ×
              (Fin 2 ⊕ Fin 2)))⁻¹) •
        ∫ z in towerBox (Fin 3) L (κ := κb) (0 + 1) N qb,
          (towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (0 + 1) N q αχ (μ + m) A
              (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (0 + 1) N z ⟨i, l⟩)).det •
            NormedSpace.exp (WeightedEven.gaussianFormEven 1 (towerCoarseOperator L
              chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (0 + 1) N q αχ (μ + m) A
              (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (0 + 1) N z ⟨i, l⟩)))
          ∂(Measure.pi fun _ ↦ gaussianReal 0 1) := by
  have hγ : ∀ ν, (chamberGamma ν).IsHermitian := fun ν ↦
    (isHermitian_pauli ν).fromBlocks (by simp) (isHermitian_pauli ν).neg
  have hW : Continuous fun z : TowerBasisIndex (Fin 3) L κb N (0 + 1) → ℝ ↦
      (towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (0 + 1) N q αχ (μ + m) A
          (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (0 + 1) N z ⟨i, l⟩)).det •
        NormedSpace.exp (WeightedEven.gaussianFormEven 1 (towerCoarseOperator L
          chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (0 + 1) N q αχ (μ + m) A
          (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (0 + 1) N z ⟨i, l⟩))) := by
    have h := (continuous_det_smul_exp_gaussianFormEven_towerCoarseOperator_towerFluctOfBasis L
      chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ bE hγ (fun i ↦ (standardWeights_pos i).le)
      sum_smul_bondDirection_standard hρ hL (k := 0 + 1) (le_refl _) N q αχ hm).comp
      (continuous_const.prodMk continuous_id :
        Continuous fun z : TowerBasisIndex (Fin 3) L κb N (0 + 1) → ℝ ↦ (A, z))
    exact h
  have hLc : ((L : ℝ) : ℂ) = (L : ℂ) := Complex.ofReal_natCast L
  have h3 : ∀ z₀ : (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N → ℝ,
      ((((L : ℝ) : ℂ))⁻¹ • towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (0 + 1) N q αχ (μ + m) A (TowerFluct.cons (sliceBasis N bE *ᵥ z₀) 0)).det •
          NormedSpace.exp (WeightedEven.gaussianFormEven 1 (towerCoarseOperator L chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (0 + 1) N q αχ (μ + m) A
            (TowerFluct.cons (sliceBasis N bE *ᵥ z₀) 0))) =
        ((L : ℂ) ^ Fintype.card
            (((Fin 3 → ZMod (towerSize L N (0 + 1))) × SignedPerm (Fin 3)) ×
              (Fin 2 ⊕ Fin 2)))⁻¹ •
          (towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (0 + 1) N q αχ (μ + m) A
              (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (0 + 1) N
                (fun c ↦ Sum.elim z₀ 0 ((towerBasisIndexSuccEquiv (Fin 3) L κb 0 N).symm c))
                ⟨i, l⟩)).det •
            NormedSpace.exp (WeightedEven.gaussianFormEven 1 (towerCoarseOperator L
              chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (0 + 1) N q αχ (μ + m) A
              (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (0 + 1) N
                (fun c ↦ Sum.elim z₀ 0 ((towerBasisIndexSuccEquiv (Fin 3) L κb 0 N).symm c))
                ⟨i, l⟩))) := fun z₀ ↦ by
    rw [towerFluctOfBasis_sumElim_one bE N z₀ 0, Matrix.det_smul, mul_smul, hLc, inv_pow]
  refine (towerStepDensity_eq_smul_setIntegral L N hT bE hL hρ (qb 0) q αχ μ εv hm A).trans ?_
  rw [setIntegral_towerBox_one_of_continuousOn N qb hW.continuousOn 0]
  refine Eq.trans ?_ (smul_smul _ _ _)
  congr 1
  rw [← integral_smul]
  exact congrArg (MeasureTheory.integral _) (funext h3)

end Base

end AbelianGauge

/-! ### Axiom guards -/

/-- info:
'AbelianGauge.towerStepDensity_eq_smul_setIntegral_towerBox'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.towerStepDensity_eq_smul_setIntegral_towerBox
