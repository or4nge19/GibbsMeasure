/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerLevelIntegration

/-!
# The block integration of a step of the photon tower under two unit premises

The block integration of a level `k ≥ 1` of the photon tower
(`AbelianGauge.blockIntegral_exp_gaussianFormEven_towerCoarseOperator`) is stated at a positive
lattice mass, but its proof uses the mass only through two unit statements: the determinant of
the blocked operator `B_k` of the sub-tower and the determinant of the fine operator
`G_k = 𝒟_k + b_L R_k^* R_k` of the step are units (they make the coarse operator of the next
level the Schur complement of the step, `towerCoarseOperator_succ`). This file states the step
under those two premises, at every real lattice mass; the positive-mass forms are its cases (a
compiled example at the end of the file).

* `AbelianGauge.val_blockIntegral_gaussianDensity_towerCoarseOperator_of_isUnit`: on a Gaussian
  density;
* `AbelianGauge.blockIntegral_exp_gaussianFormEven_towerCoarseOperator_of_isUnit`: on
  `exp(-⟨Ψ̄, 𝒟_k Ψ⟩)`, as elements of the even Grassmann algebra.

## References

* QED3_supplement.tex: Theorem 5.16, proof, Steps 1, 2 and 4 (l.4493–4515, l.4536–4547).
* QED3.tex: eq:rg-step-block-transformation (l.10666–10682).
-/

@[expose] public section

noncomputable section

open Matrix Finset MeasureTheory ExteriorAlgebra LatticeGauge LatticeGauge.Abelian
  AffineSignedPerm CubicalCell

namespace AbelianGauge

open Extraction

section LevelStepUnits

variable (L : ℕ) [NeZero L] {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ)
  (w : Fin 4 → ℝ) (ρ : ℝ)

/-- **A block integration of the tower at a level `k ≥ 1`, on a Gaussian density, under two
unit premises** (QED3_supplement.tex l.4507–4515): the conclusion of
`val_blockIntegral_gaussianDensity_towerCoarseOperator` for every real lattice mass `m`, every
`L > 1` and `k ≥ 1`, at every terminal field and fluctuation at which the blocked operator of the
sub-tower and the fine operator `G_k` of the step have unit determinants; no hypothesis on the
spin family or the weights. -/
theorem val_blockIntegral_gaussianDensity_towerCoarseOperator_of_isUnit (hL : 1 < L) {k : ℕ}
    (hk : 1 ≤ k) (N : ℕ) [NeZero N]
    [LinearOrder ((Fin 3 → ZMod (L * N)) × s)] [LinearOrder ((Fin 3 → ZMod N) × s)] (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m : ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (ζ : TowerFluct (Fin 3) L N (k + 1))
    (hB : IsUnit (towerBlockedOperator L γ w ρ k (L * N) q αχ m
      (blockMinimizer L N k A + sliceSqrt (Fin 3) L N k *ᵥ ζ.head) ζ.tail).det)
    (hG : IsUnit (ChamberDirac.terminalFineMaps (towerCoarseOperator L γ w ρ k (L * N) q αχ m
        (blockMinimizer L N k A + sliceSqrt (Fin 3) L N k *ᵥ ζ.head) ζ.tail)
      (blockAverageUnits (s := s) (torusBlockIndex L N) (towerStepPhase L k N q αχ A))
      (blockLiftUnits (s := s) (torusBlockIndex L N) (towerStepPhase L k N q αχ A))
      (1 / (L : ℝ))).det)
    (D₀ : Matrix ((Fin 3 → ZMod (L * N)) × s) ((Fin 3 → ZMod (L * N)) × s) ℂ) (c₀ : ℂ) :
    WeightedEven.val _ 1 (WeightedEven.blockIntegral 1 1
        (blockAverageUnits (s := s) (torusBlockIndex L N)
          (chamberStepBlockPhase L k N (q * towerCurlScale L (Fin 3) k)
            ((towerCurlScale L (Fin 3) k)⁻¹ • αχ) ((towerCurlScale L (Fin 3) (k + 1))⁻¹ • A) 0))
        (blockAverageUnits (s := s) (torusBlockIndex L N) fun y ↦
          (chamberStepBlockPhase L k N (q * towerCurlScale L (Fin 3) k)
            ((towerCurlScale L (Fin 3) k)⁻¹ • αχ) ((towerCurlScale L (Fin 3) (k + 1))⁻¹ • A) 0
            y)⁻¹)
        ((((1 : ℝ) / L : ℝ) : ℂ) * (L : ℂ) ^ 3)
        (fun z ↦ ((L : ℂ)⁻¹ * (chamberStepOutgoingPhase L k N (q * towerCurlScale L (Fin 3) k)
          ((towerCurlScale L (Fin 3) (k + 1))⁻¹ • A) z.1 : ℂ)) • Pi.single (toLex (z, 0)) 1)
        (fun z ↦ ((L : ℂ)⁻¹ * (((chamberStepOutgoingPhase L k N
          (q * towerCurlScale L (Fin 3) k) ((towerCurlScale L (Fin 3) (k + 1))⁻¹ • A)
          z.1)⁻¹ : ℂˣ) : ℂ)) • Pi.single (toLex (z, 1)) 1)
        (WeightedEven.gaussianDensity 1 D₀ (towerCoarseOperator L γ w ρ k (L * N) q αχ m
          (blockMinimizer L N k A + sliceSqrt (Fin 3) L N k *ᵥ ζ.head) ζ.tail) c₀ 0)) =
      ((D₀.det)⁻¹ * Complex.exp c₀ * (ChamberDirac.terminalFineMaps
          (towerCoarseOperator L γ w ρ k (L * N) q αχ m
            (blockMinimizer L N k A + sliceSqrt (Fin 3) L N k *ᵥ ζ.head) ζ.tail)
          (blockAverageUnits (s := s) (torusBlockIndex L N) (towerStepPhase L k N q αχ A))
          (blockLiftUnits (s := s) (torusBlockIndex L N) (towerStepPhase L k N q αχ A))
          (1 / (L : ℝ))).det) •
        IsNilpotent.exp (gaussianForm (towerCoarseOperator L γ w ρ (k + 1) N q αχ m A ζ)) := by
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have hLc : ((L : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hL0
  have hN' : ∀ e', #{e : Fin 3 → ZMod (L * N) | torusBlockIndex L N e = e'} = L ^ 3 := by
    intro e'
    have h := card_filter_torusBlockIndex_siteCast (T := L * N) L rfl e'
    simp only [siteCast_rfl] at h
    exact h
  have hb : (((1 : ℝ) / L : ℝ) : ℂ) * (L : ℂ) ^ 3 =
      (((1 : ℝ) * (1 / (L : ℝ)) : ℝ) : ℂ) * ((L ^ 3 : ℕ) : ℂ) := by
    rw [one_mul, Nat.cast_pow]
  have hsc' : (L : ℂ)⁻¹ ^ 2 * ((L ^ 3 : ℕ) : ℂ) * 1 * (((L : ℝ) : ℂ))⁻¹ = 1 := by
    have hL0' : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
    push_cast
    field_simp
  have hsc : (L : ℂ)⁻¹ ^ 2 * ((L ^ 3 : ℕ) : ℂ) * 1 = ((L : ℝ) : ℂ) :=
    (mul_inv_eq_one₀ hLc).1 hsc'
  have hF := hG
  have key := val_blockIntegral_gaussianDensity_smul_zero (s := s) (torusBlockIndex L N)
    (chamberStepBlockPhase L k N (q * towerCurlScale L (Fin 3) k)
      ((towerCurlScale L (Fin 3) k)⁻¹ • αχ) ((towerCurlScale L (Fin 3) (k + 1))⁻¹ • A) 0)
    (chamberStepOutgoingPhase L k N (q * towerCurlScale L (Fin 3) k)
      ((towerCurlScale L (Fin 3) (k + 1))⁻¹ • A)) (N := L ^ 3) (pow_ne_zero 3 (NeZero.ne L))
    hN' (a := 1) one_ne_zero D₀ (towerCoarseOperator L γ w ρ k (L * N) q αχ m
      (blockMinimizer L N k A + sliceSqrt (Fin 3) L N k *ᵥ ζ.head) ζ.tail) c₀ (1 / (L : ℝ))
    ((L : ℂ)⁻¹) hF
  rw [Complex.ofReal_one, one_smul, one_smul, hsc] at key
  rw [towerCoarseOperator_succ L γ w ρ hL hk N q αχ m A ζ hB hG, hb]
  exact key

/-- **A block integration of the tower at a level `k ≥ 1` under two unit premises**
(QED3_supplement.tex l.4507–4515): the block integral of `exp(-⟨Ψ̄, 𝒟_k Ψ⟩)` is `det G_k` times
`exp(-⟨Ψ̄', 𝒟_{k+1} Ψ'⟩)`, as elements of the even Grassmann algebra, for every real lattice mass,
where the blocked operator of the sub-tower and `G_k` have unit determinants. -/
theorem blockIntegral_exp_gaussianFormEven_towerCoarseOperator_of_isUnit (hL : 1 < L) {k : ℕ}
    (hk : 1 ≤ k) (N : ℕ) [NeZero N] [LinearOrder ((Fin 3 → ZMod (L * N)) × s)]
    [LinearOrder ((Fin 3 → ZMod N) × s)] (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (m : ℝ) (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (ζ : TowerFluct (Fin 3) L N (k + 1))
    (hB : IsUnit (towerBlockedOperator L γ w ρ k (L * N) q αχ m
      (blockMinimizer L N k A + sliceSqrt (Fin 3) L N k *ᵥ ζ.head) ζ.tail).det)
    (hG : IsUnit (ChamberDirac.terminalFineMaps (towerCoarseOperator L γ w ρ k (L * N) q αχ m
        (blockMinimizer L N k A + sliceSqrt (Fin 3) L N k *ᵥ ζ.head) ζ.tail)
      (blockAverageUnits (s := s) (torusBlockIndex L N) (towerStepPhase L k N q αχ A))
      (blockLiftUnits (s := s) (torusBlockIndex L N) (towerStepPhase L k N q αχ A))
      (1 / (L : ℝ))).det) :
    WeightedEven.blockIntegral 1 1
        (blockAverageUnits (s := s) (torusBlockIndex L N)
          (chamberStepBlockPhase L k N (q * towerCurlScale L (Fin 3) k)
            ((towerCurlScale L (Fin 3) k)⁻¹ • αχ) ((towerCurlScale L (Fin 3) (k + 1))⁻¹ • A) 0))
        (blockAverageUnits (s := s) (torusBlockIndex L N) fun y ↦
          (chamberStepBlockPhase L k N (q * towerCurlScale L (Fin 3) k)
            ((towerCurlScale L (Fin 3) k)⁻¹ • αχ) ((towerCurlScale L (Fin 3) (k + 1))⁻¹ • A) 0
            y)⁻¹)
        ((((1 : ℝ) / L : ℝ) : ℂ) * (L : ℂ) ^ 3)
        (fun z ↦ ((L : ℂ)⁻¹ * (chamberStepOutgoingPhase L k N (q * towerCurlScale L (Fin 3) k)
          ((towerCurlScale L (Fin 3) (k + 1))⁻¹ • A) z.1 : ℂ)) • Pi.single (toLex (z, 0)) 1)
        (fun z ↦ ((L : ℂ)⁻¹ * (((chamberStepOutgoingPhase L k N
          (q * towerCurlScale L (Fin 3) k) ((towerCurlScale L (Fin 3) (k + 1))⁻¹ • A)
          z.1)⁻¹ : ℂˣ) : ℂ)) • Pi.single (toLex (z, 1)) 1)
        (NormedSpace.exp (WeightedEven.gaussianFormEven 1 (towerCoarseOperator L γ w ρ k (L * N)
          q αχ m (blockMinimizer L N k A + sliceSqrt (Fin 3) L N k *ᵥ ζ.head) ζ.tail))) =
      (ChamberDirac.terminalFineMaps
          (towerCoarseOperator L γ w ρ k (L * N) q αχ m
            (blockMinimizer L N k A + sliceSqrt (Fin 3) L N k *ᵥ ζ.head) ζ.tail)
          (blockAverageUnits (s := s) (torusBlockIndex L N) (towerStepPhase L k N q αχ A))
          (blockLiftUnits (s := s) (torusBlockIndex L N) (towerStepPhase L k N q αχ A))
          (1 / (L : ℝ))).det •
        NormedSpace.exp (WeightedEven.gaussianFormEven 1
          (towerCoarseOperator L γ w ρ (k + 1) N q αχ m A ζ)) := by
  have hval : ∀ D : Matrix ((Fin 3 → ZMod N) × s) ((Fin 3 → ZMod N) × s) ℂ,
      WeightedEven.val _ 1 (NormedSpace.exp (WeightedEven.gaussianFormEven 1 D)) =
        IsNilpotent.exp (gaussianForm D) := fun D ↦ by
    simpa using WeightedEven.val_exp_gaussianFormEven_add (w := 1) D 0
  have hgd : WeightedEven.gaussianDensity 1
      (1 : Matrix ((Fin 3 → ZMod (L * N)) × s) ((Fin 3 → ZMod (L * N)) × s) ℂ)
      (towerCoarseOperator L γ w ρ k (L * N) q αχ m
        (blockMinimizer L N k A + sliceSqrt (Fin 3) L N k *ᵥ ζ.head) ζ.tail) 0 0 =
      NormedSpace.exp (WeightedEven.gaussianFormEven 1 (towerCoarseOperator L γ w ρ k (L * N)
        q αχ m (blockMinimizer L N k A + sliceSqrt (Fin 3) L N k *ᵥ ζ.head) ζ.tail)) := by
    rw [WeightedEven.gaussianDensity, Matrix.det_one, inv_one, Complex.exp_zero, one_mul,
      one_smul, add_zero]
  have key := val_blockIntegral_gaussianDensity_towerCoarseOperator_of_isUnit L γ w ρ hL hk N q
    αχ m A ζ hB hG 1 0
  rw [hgd, Matrix.det_one, inv_one, Complex.exp_zero, one_mul, one_mul] at key
  refine WeightedEven.val_injective _ _ (key.trans ?_)
  rw [map_smul, hval]

/-- The positive-mass statement `blockIntegral_exp_gaussianFormEven_towerCoarseOperator` is the
case of the unit-premise form where the two units come from the positive mass. -/
example (hγ : ∀ ν, (γ ν).IsHermitian) (hw0 : ∀ i, 0 ≤ w i)
    (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 ≤ ρ) (hL : 1 < L) {k : ℕ}
    (hk : 1 ≤ k) (N : ℕ) [NeZero N] [LinearOrder ((Fin 3 → ZMod (L * N)) × s)]
    [LinearOrder ((Fin 3 → ZMod N) × s)] (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    {m : ℝ} (hm : 0 < m) (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (ζ : TowerFluct (Fin 3) L N (k + 1)) :
    WeightedEven.blockIntegral 1 1
        (blockAverageUnits (s := s) (torusBlockIndex L N)
          (chamberStepBlockPhase L k N (q * towerCurlScale L (Fin 3) k)
            ((towerCurlScale L (Fin 3) k)⁻¹ • αχ) ((towerCurlScale L (Fin 3) (k + 1))⁻¹ • A) 0))
        (blockAverageUnits (s := s) (torusBlockIndex L N) fun y ↦
          (chamberStepBlockPhase L k N (q * towerCurlScale L (Fin 3) k)
            ((towerCurlScale L (Fin 3) k)⁻¹ • αχ) ((towerCurlScale L (Fin 3) (k + 1))⁻¹ • A) 0
            y)⁻¹)
        ((((1 : ℝ) / L : ℝ) : ℂ) * (L : ℂ) ^ 3)
        (fun z ↦ ((L : ℂ)⁻¹ * (chamberStepOutgoingPhase L k N (q * towerCurlScale L (Fin 3) k)
          ((towerCurlScale L (Fin 3) (k + 1))⁻¹ • A) z.1 : ℂ)) • Pi.single (toLex (z, 0)) 1)
        (fun z ↦ ((L : ℂ)⁻¹ * (((chamberStepOutgoingPhase L k N
          (q * towerCurlScale L (Fin 3) k) ((towerCurlScale L (Fin 3) (k + 1))⁻¹ • A)
          z.1)⁻¹ : ℂˣ) : ℂ)) • Pi.single (toLex (z, 1)) 1)
        (NormedSpace.exp (WeightedEven.gaussianFormEven 1 (towerCoarseOperator L γ w ρ k (L * N)
          q αχ m (blockMinimizer L N k A + sliceSqrt (Fin 3) L N k *ᵥ ζ.head) ζ.tail))) =
      (ChamberDirac.terminalFineMaps
          (towerCoarseOperator L γ w ρ k (L * N) q αχ m
            (blockMinimizer L N k A + sliceSqrt (Fin 3) L N k *ᵥ ζ.head) ζ.tail)
          (blockAverageUnits (s := s) (torusBlockIndex L N) (towerStepPhase L k N q αχ A))
          (blockLiftUnits (s := s) (torusBlockIndex L N) (towerStepPhase L k N q αχ A))
          (1 / (L : ℝ))).det •
        NormedSpace.exp (WeightedEven.gaussianFormEven 1
          (towerCoarseOperator L γ w ρ (k + 1) N q αχ m A ζ)) :=
  blockIntegral_exp_gaussianFormEven_towerCoarseOperator_of_isUnit L γ w ρ hL hk N q αχ m A ζ
    (isUnit_det_towerBlockedOperator_and_towerCoarseOperator L γ w ρ hγ hw0 hwb hρ hL hk (L * N)
      q αχ hm _ _).1
    (isUnit_det_terminalFineMaps_towerCoarseOperator L γ w ρ hγ hw0 hwb hρ hL hk N q αχ hm A _ _)

end LevelStepUnits

end AbelianGauge

/-! ### Axiom guards -/

/-- info:
'AbelianGauge.val_blockIntegral_gaussianDensity_towerCoarseOperator_of_isUnit'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.val_blockIntegral_gaussianDensity_towerCoarseOperator_of_isUnit

/-- info:
'AbelianGauge.blockIntegral_exp_gaussianFormEven_towerCoarseOperator_of_isUnit'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.blockIntegral_exp_gaussianFormEven_towerCoarseOperator_of_isUnit
