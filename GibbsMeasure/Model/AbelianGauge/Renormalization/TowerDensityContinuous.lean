/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerDensityMixture

/-!
# The density of several steps of the photon tower is continuous in the field

At a positive lattice mass the density of `j + 1` steps is continuous in the terminal field: by
the mixture (`towerDensity_eq_smul_setIntegral_towerBox`) it is a constant times an integral
over the compact box of the tower of an integrand that is jointly continuous in the terminal
field and the coordinates
(`continuous_det_smul_exp_gaussianFormEven_towerCoarseOperator_towerFluctOfBasis`), and such a
parametric integral is continuous (`continuous_parametric_integral_of_continuous`). This is
what makes the families of the nested definition integrable on the boxes, the premise of the
carrier's block marginal (`berezin_val_stepTransform_one`).

* `AbelianGauge.continuous_towerDensity`.

## References

* QED3_supplement.tex: Theorem 5.16 (l.4439–4466) and its proof, Step 4 (l.4536–4547).
-/

@[expose] public section

noncomputable section

open Matrix Finset MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm CubicalCell

namespace AbelianGauge

open Extraction

section Continuity

variable (L : ℕ) [NeZero L] [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
  [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] {κb : Type*} [Fintype κb]
  (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (ρ q : ℝ)
  (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (μ : ℝ) (εv : ℂ) (m : ℝ)

/-- **The density of `j + 1` steps is continuous in the terminal field at a positive lattice
mass** (QED3_supplement.tex l.4458–4465 with l.4544–4547): for `ρ ≥ 0`, `L > 1` and
`μ + m > 0`, at every reference mass, vacuum energy, depth and radii. -/
theorem continuous_towerDensity (hL : 1 < L) (hρ : 0 ≤ ρ) (hm : 0 < μ + m) (j N : ℕ)
    [NeZero N] (qb : Fin (j + 1) → ℝ) :
    Continuous fun A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ ↦
      towerDensity L bE ρ q αχ μ εv m j N qb A := by
  have hγ : ∀ ν, (chamberGamma ν).IsHermitian := fun ν ↦
    (isHermitian_pauli ν).fromBlocks (by simp) (isHermitian_pauli ν).neg
  have hK : IsCompact (towerBox (Fin 3) L (κ := κb) (j + 1) N qb) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hW : Continuous (Function.uncurry fun (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
      (z : TowerBasisIndex (Fin 3) L κb N (j + 1) → ℝ) ↦
        (towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ (μ + m) A
            (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩)).det •
          NormedSpace.exp (WeightedEven.gaussianFormEven 1 (towerCoarseOperator L
            chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ (μ + m) A
            (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩)))) :=
    continuous_det_smul_exp_gaussianFormEven_towerCoarseOperator_towerFluctOfBasis L
      chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ bE hγ (fun i ↦ (standardWeights_pos i).le)
      sum_smul_bondDirection_standard hρ hL (k := j + 1) (Nat.succ_le_succ (Nat.zero_le j)) N q
      αχ hm
  simp only [towerDensity_eq_smul_setIntegral_towerBox L bE ρ q αχ μ εv m hL hρ hm j N qb]
  exact (continuous_parametric_integral_of_continuous
    (μ := Measure.pi fun _ : TowerBasisIndex (Fin 3) L κb N (j + 1) ↦ gaussianReal 0 1) hW
    hK).const_smul (_ : ℂ)

end Continuity

end AbelianGauge

/-! ### Axiom guards -/

/-- info:
'AbelianGauge.continuous_towerDensity'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.continuous_towerDensity
