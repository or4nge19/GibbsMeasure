/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerWeightIdentity
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerBoxFubini
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerOperatorContinuous

/-!
# The step of the mixture of the photon tower

For a Hermitian spin family with nonnegative balanced weights, `ρ ≥ 0`, `L > 1`, a level
`k ≥ 1` and a positive mass, one block transformation of the tower maps the box integral of
`det B_k exp(-⟨Ψ̄, 𝒟_k Ψ⟩)` over the tower of `k` levels above `(ℤ/L N)³` to `c_k` times the box
integral of `det B_{k+1} exp(-⟨Ψ̄', 𝒟_{k+1} Ψ'⟩)` over the tower of `k + 1` levels above `(ℤ/N)³`,
`c_k = b_k^{n'} / (b_{k+1}^{n} L^{d})` the constant of the weight identity. The proof composes
the block integration of a level (`blockIntegral_exp_gaussianFormEven_towerCoarseOperator`), the
weight identity (`det_towerBlockedOperator_mul_det_terminalFineMaps_of_pos`), the commutation of
the block integral with the inner box integral (whose integrand is continuous in the coordinates
at a fixed terminal field) and the Fubini step over the box
(`setIntegral_towerBox_succ_of_continuousOn`). No integrability of the outer family is used.

* `AbelianGauge.blockIntegral_det_smul_exp_gaussianFormEven_towerCoarseOperator`: the step at
  fixed fluctuations;
* `AbelianGauge.stepTransform_setIntegral_towerBox_det_smul_exp`: the step of the box integrals.

## References

* QED3_supplement.tex: Theorem 5.16, proof, Steps 2, 4 and 5 (l.4507–4515, l.4536–4557).
-/

@[expose] public section

noncomputable section

open Matrix Finset MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm CubicalCell

namespace AbelianGauge

open Extraction

/-! ### The step of the mixture -/

section MixtureStep

variable (L : ℕ) [NeZero L] {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ)
  (w : Fin 4 → ℝ) (ρ : ℝ)

/-- **A block integration of the tower maps the integrand of the mixture to the integrand of
one more step** (QED3_supplement.tex l.4507–4515 with l.4549–4557, level by level): for a
Hermitian spin family, nonnegative balanced weights, `ρ ≥ 0`, `L > 1`, `k ≥ 1` and `m > 0`,
at every terminal field `A` and all fluctuations `ζ` of the tower of `k + 1` steps above
`(ℤ/N)³`, the block integral of the level-`k` step (the data of
`blockIntegral_exp_gaussianFormEven_towerCoarseOperator`) of
`det B_k exp(-⟨Ψ̄, 𝒟_k Ψ⟩)`, the operators of the tower of `k` steps above `(ℤ/L N)³` at the
terminal field `A^min(A) + Sq ζ₀` and the fluctuations below the top, is
`c_k det B_{k+1} exp(-⟨Ψ̄', 𝒟_{k+1} Ψ'⟩)`, with the constant `c_k = b_k^{n'} / (b_{k+1}^{n} L^{d})`
of the weight identity, which does not depend on `A` or `ζ`. -/
theorem blockIntegral_det_smul_exp_gaussianFormEven_towerCoarseOperator
    (hγ : ∀ ν, (γ ν).IsHermitian) (hw0 : ∀ i, 0 ≤ w i)
    (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 ≤ ρ) (hL : 1 < L) {k : ℕ}
    (hk : 1 ≤ k) (N : ℕ) [NeZero N] [LinearOrder ((Fin 3 → ZMod (L * N)) × s)]
    [LinearOrder ((Fin 3 → ZMod N) × s)] (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    {m : ℝ} (hm : 0 < m) (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (ζ : TowerFluct (Fin 3) L N (k + 1)) :
    WeightedEven.blockIntegral 1 1
        (blockAverageUnits (s := s) (torusBlockIndex L N)
          (chamberStepBlockPhase L k N (q * towerCurlScale L (Fin 3) k)
            ((towerCurlScale L (Fin 3) k)⁻¹ • αχ)
            ((towerCurlScale L (Fin 3) (k + 1))⁻¹ • A) 0))
        (blockAverageUnits (s := s) (torusBlockIndex L N) fun y ↦
          (chamberStepBlockPhase L k N (q * towerCurlScale L (Fin 3) k)
            ((towerCurlScale L (Fin 3) k)⁻¹ • αχ)
            ((towerCurlScale L (Fin 3) (k + 1))⁻¹ • A) 0 y)⁻¹)
        ((((1 : ℝ) / L : ℝ) : ℂ) * (L : ℂ) ^ 3)
        (fun z ↦ ((L : ℂ)⁻¹ * (chamberStepOutgoingPhase L k N
          (q * towerCurlScale L (Fin 3) k) ((towerCurlScale L (Fin 3) (k + 1))⁻¹ • A)
          z.1 : ℂ)) • Pi.single (toLex (z, 0)) 1)
        (fun z ↦ ((L : ℂ)⁻¹ * (((chamberStepOutgoingPhase L k N
          (q * towerCurlScale L (Fin 3) k) ((towerCurlScale L (Fin 3) (k + 1))⁻¹ • A)
          z.1)⁻¹ : ℂˣ) : ℂ)) • Pi.single (toLex (z, 1)) 1)
        ((towerBlockedOperator L γ w ρ k (L * N) q αχ m
            (blockMinimizer L N k A + sliceSqrt (Fin 3) L N k *ᵥ ζ.head) ζ.tail).det •
          NormedSpace.exp (WeightedEven.gaussianFormEven 1 (towerCoarseOperator L γ w ρ k (L * N)
            q αχ m (blockMinimizer L N k A + sliceSqrt (Fin 3) L N k *ᵥ ζ.head) ζ.tail))) =
      (((blockPenaltyCoeff (L : ℝ) k : ℝ) : ℂ) ^ Fintype.card ((Fin 3 → ZMod (L * N)) × s) /
        (((blockPenaltyCoeff (L : ℝ) (k + 1) : ℝ) : ℂ) ^ Fintype.card ((Fin 3 → ZMod N) × s) *
          (L : ℂ) ^ Fintype.card
            (((Fin 3 → ZMod (towerSize L (L * N) k)) × SignedPerm (Fin 3)) × s))) •
        ((towerBlockedOperator L γ w ρ (k + 1) N q αχ m A ζ).det •
          NormedSpace.exp (WeightedEven.gaussianFormEven 1
            (towerCoarseOperator L γ w ρ (k + 1) N q αχ m A ζ))) := by
  rw [map_smul, blockIntegral_exp_gaussianFormEven_towerCoarseOperator L γ w ρ hγ hw0 hwb hρ hL
    hk N q αχ hm A ζ, smul_smul, smul_smul,
    det_towerBlockedOperator_mul_det_terminalFineMaps_of_pos L γ w ρ hγ hw0 hwb hρ hL hk N q αχ
      hm A ζ]

/-- **The block transformation of a step maps the box integral over `k` levels to the box
integral over `k + 1` levels** (QED3_supplement.tex l.4544–4557: the step of
`𝓕_k = ∫ ∏ 1_{Box} dμ_I 𝗐 exp(-⟨Ψ̄, 𝒟 Ψ⟩)`): for a Hermitian spin family, nonnegative balanced
weights, `ρ ≥ 0`, `L > 1`, `k ≥ 1` and `m > 0`, at every terminal field `A` on `(ℤ/N)³` and
radii `qb`, the block transformation of the level-`k` step with the box radius `qb 0` (the step
data of the tower at `A`), applied to the family
`z₀ ↦ ∫_{Box'} det B_k exp(-⟨Ψ̄, 𝒟_k Ψ⟩) dμ_I` - the box of the tower of `k` levels above
`(ℤ/L N)³` with the radii `Fin.tail qb`, the operators at the terminal field
`A^min(A) + Sq E z₀` - is `c_k ∫_{Box} det B_{k+1} exp(-⟨Ψ̄', 𝒟_{k+1} Ψ'⟩) dμ_I` over the box of
the tower of `k + 1` levels above `(ℤ/N)³` with the radii `qb`, in the basis coordinates of the
towers. `c_k` is the constant of the weight identity. -/
theorem stepTransform_setIntegral_towerBox_det_smul_exp {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (hγ : ∀ ν, (γ ν).IsHermitian)
    (hw0 : ∀ i, 0 ≤ w i) (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 ≤ ρ)
    (hL : 1 < L) {k : ℕ} (hk : 1 ≤ k) (N : ℕ) [NeZero N]
    [LinearOrder ((Fin 3 → ZMod (L * N)) × s)] [LinearOrder ((Fin 3 → ZMod N) × s)] (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) {m : ℝ} (hm : 0 < m) (qb : Fin (k + 1) → ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) :
    stepTransform (s := s) 1 (qb 0) (torusBlockIndex L N)
        (chamberStepBlockPhase L k N (q * towerCurlScale L (Fin 3) k)
          ((towerCurlScale L (Fin 3) k)⁻¹ • αχ)
          ((towerCurlScale L (Fin 3) (k + 1))⁻¹ • A) 0)
        (1 / L) L
        (chamberStepOutgoingPhase L k N (q * towerCurlScale L (Fin 3) k)
          ((towerCurlScale L (Fin 3) (k + 1))⁻¹ • A))
        (fun z₀ : (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N → ℝ ↦
          ∫ z' in towerBox (Fin 3) L (κ := κb) k (L * N) (Fin.tail qb),
            (towerBlockedOperator L γ w ρ
                k (L * N) q αχ m
                (blockMinimizer L N k A + sliceSqrt (Fin 3) L N k *ᵥ (sliceBasis N bE *ᵥ z₀))
                (fun i l ↦ towerFluctOfBasis (Fin 3) L bE k (L * N) z' ⟨i, l⟩)).det •
              NormedSpace.exp (WeightedEven.gaussianFormEven 1 (towerCoarseOperator L
                γ w ρ k (L * N) q αχ m
                (blockMinimizer L N k A + sliceSqrt (Fin 3) L N k *ᵥ (sliceBasis N bE *ᵥ z₀))
                (fun i l ↦ towerFluctOfBasis (Fin 3) L bE k (L * N) z' ⟨i, l⟩)))
            ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) =
      (((blockPenaltyCoeff (L : ℝ) k : ℝ) : ℂ) ^ Fintype.card ((Fin 3 → ZMod (L * N)) × s) /
        (((blockPenaltyCoeff (L : ℝ) (k + 1) : ℝ) : ℂ) ^ Fintype.card ((Fin 3 → ZMod N) × s) *
          (L : ℂ) ^ Fintype.card
            (((Fin 3 → ZMod (towerSize L (L * N) k)) × SignedPerm (Fin 3)) × s))) •
        ∫ z in towerBox (Fin 3) L (κ := κb) (k + 1) N qb,
          (towerBlockedOperator L γ w ρ
              (k + 1) N q αχ m A
              (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (k + 1) N z ⟨i, l⟩)).det •
            NormedSpace.exp (WeightedEven.gaussianFormEven 1 (towerCoarseOperator L
              γ w ρ (k + 1) N q αχ m A
              (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (k + 1) N z ⟨i, l⟩)))
          ∂(Measure.pi fun _ ↦ gaussianReal 0 1) := by
  have hW1 : ∀ A₁ : LatticeLink (Fin 3 → ZMod (L * N)) (Fin 3) → ℝ,
      Continuous fun z' : TowerBasisIndex (Fin 3) L κb (L * N) k → ℝ ↦
      (towerBlockedOperator L γ w ρ
          k (L * N) q αχ m A₁
          (fun i l ↦ towerFluctOfBasis (Fin 3) L bE k (L * N) z' ⟨i, l⟩)).det •
        NormedSpace.exp (WeightedEven.gaussianFormEven 1 (towerCoarseOperator L
          γ w ρ k (L * N) q αχ m A₁
          (fun i l ↦ towerFluctOfBasis (Fin 3) L bE k (L * N) z' ⟨i, l⟩))) := fun A₁ ↦ by
    have h := (continuous_det_smul_exp_gaussianFormEven_towerCoarseOperator_towerFluctOfBasis L
      γ w ρ bE hγ hw0 hwb hρ hL hk (L * N) q αχ hm).comp
      (continuous_const.prodMk continuous_id :
        Continuous fun z' : TowerBasisIndex (Fin 3) L κb (L * N) k → ℝ ↦ (A₁, z'))
    exact h
  have hW2 : Continuous fun z : TowerBasisIndex (Fin 3) L κb N (k + 1) → ℝ ↦
      (towerBlockedOperator L γ w ρ
          (k + 1) N q αχ m A
          (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (k + 1) N z ⟨i, l⟩)).det •
        NormedSpace.exp (WeightedEven.gaussianFormEven 1 (towerCoarseOperator L
          γ w ρ (k + 1) N q αχ m A
          (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (k + 1) N z ⟨i, l⟩))) := by
    have h := (continuous_det_smul_exp_gaussianFormEven_towerCoarseOperator_towerFluctOfBasis L
      γ w ρ bE hγ hw0 hwb hρ hL (Nat.le_succ_of_le hk) N q αχ hm).comp
      (continuous_const.prodMk continuous_id :
        Continuous fun z : TowerBasisIndex (Fin 3) L κb N (k + 1) → ℝ ↦ (A, z))
    exact h
  rw [setIntegral_towerBox_succ_of_continuousOn k N qb hW2.continuousOn, stepTransform,
    WeightedEven.blockTransform, one_smul, ← integral_smul]
  refine congrArg (MeasureTheory.integral _) (funext fun z₀ ↦ ?_)
  rw [← integral_smul]
  refine ((LinearMap.toContinuousLinearMap
      (WeightedEven.blockIntegral 1 1
          (blockAverageUnits (s := s) (torusBlockIndex L N)
            (chamberStepBlockPhase L k N (q * towerCurlScale L (Fin 3) k)
              ((towerCurlScale L (Fin 3) k)⁻¹ • αχ)
              ((towerCurlScale L (Fin 3) (k + 1))⁻¹ • A) 0))
          (blockAverageUnits (s := s) (torusBlockIndex L N) fun y ↦
            (chamberStepBlockPhase L k N (q * towerCurlScale L (Fin 3) k)
              ((towerCurlScale L (Fin 3) k)⁻¹ • αχ)
              ((towerCurlScale L (Fin 3) (k + 1))⁻¹ • A) 0 y)⁻¹)
          ((((1 : ℝ) / L : ℝ) : ℂ) * (L : ℂ) ^ 3)
          (fun z ↦ ((L : ℂ)⁻¹ * (chamberStepOutgoingPhase L k N
            (q * towerCurlScale L (Fin 3) k) ((towerCurlScale L (Fin 3) (k + 1))⁻¹ • A)
            z.1 : ℂ)) • Pi.single (toLex (z, 0)) 1)
          (fun z ↦ ((L : ℂ)⁻¹ * (((chamberStepOutgoingPhase L k N
            (q * towerCurlScale L (Fin 3) k) ((towerCurlScale L (Fin 3) (k + 1))⁻¹ • A)
            z.1)⁻¹ : ℂˣ) : ℂ)) • Pi.single (toLex (z, 1)) 1))).integral_comp_comm
    ((hW1 (blockMinimizer L N k A +
      sliceSqrt (Fin 3) L N k *ᵥ (sliceBasis N bE *ᵥ z₀))).continuousOn.integrableOn_compact
      (isCompact_univ_pi fun _ ↦ isCompact_Icc))).symm.trans ?_
  refine congrArg (MeasureTheory.integral _) (funext fun z' ↦ ?_)
  have key := blockIntegral_det_smul_exp_gaussianFormEven_towerCoarseOperator L γ w ρ hγ hw0 hwb
    hρ hL hk N q αχ hm A
    (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (k + 1) N
      (fun c ↦ Sum.elim z₀ z' ((towerBasisIndexSuccEquiv (Fin 3) L κb k N).symm c)) ⟨i, l⟩)
  rw [head_towerFluctOfBasis_sumElim bE k N z₀ z',
    tail_towerFluctOfBasis_sumElim bE k N z₀ z'] at key
  exact key

end MixtureStep

end AbelianGauge

/-! ### Axiom guards -/

/-- info:
'AbelianGauge.blockIntegral_det_smul_exp_gaussianFormEven_towerCoarseOperator'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.blockIntegral_det_smul_exp_gaussianFormEven_towerCoarseOperator

/-- info:
'AbelianGauge.stepTransform_setIntegral_towerBox_det_smul_exp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.stepTransform_setIntegral_towerBox_det_smul_exp
