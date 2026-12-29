/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerCoarseOperatorChamber
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelZeroIntegratedStep

/-!
# The block integration of one step of the photon tower at a fixed fluctuation

A single Gaussian block integration turns the fine operator `𝒟_j` into
`𝒟_{j+1} = L [b_L - b_L² R_j G_j⁻¹ R_j^*]`, `G_j = 𝒟_j + b_L R_j^* R_j`, with the factor `det G_j`
(QED3_supplement.tex l.4507–4515). At level zero the block transformation integrates the chamber
modes of the density `exp(-⟨Ψ̄, (D_{A_0} + m) Ψ⟩^ch)` at the fine field `A_0 = A_0^↓(A, ζ)` of
the tower, with the averages of the block phases of the BACKGROUND and the outgoing gauge phases
(QED3.tex l.10666–10682). This file owns:

* `AffineSignedPerm.val_blockIntegral_gaussianDensity_smul_zero`: the block integral of a
  Gaussian density without interaction, outgoing phases included, is the determinant of the fine
  operator of the step times the Gaussian of its coarse operator;
* `AbelianGauge.towerBlockedOperator_eq`, `AbelianGauge.towerBlockMap_one`,
  `AbelianGauge.towerSitePhase_one`, `AbelianGauge.towerCoarseOperator_one_eq_step`,
  `AbelianGauge.towerBlockedOperator_one_eq_step`: the tower of one step in the data of the
  level-zero step: its site phases are the block phases of the step divided by its outgoing
  phases, and `B = L G_0`;
* `AbelianGauge.val_blockIntegral_chamberLevelZeroDensity_towerField` (and `…_of_pos`): at a
  fixed fluctuation `ζ`, the block integral of the level-zero density at the fine field of the
  one-step tower, with the data of the level-zero step, is
  `e^c det G_0 / det D_0(A_χ) · exp(-⟨Ψ̄', 𝒟(ζ) Ψ'⟩)` with `𝒟(ζ)` the coarse operator of the
  tower;
* `AbelianGauge.linkTransport_chamberBlockField_zero_eq_towerField`: the photon block field of
  the level-zero step is the fine field of the one-step tower;
* `AbelianGauge.stepTransform_chamberLevelZeroDensity_eq_setIntegral_towerCoarseOperator`: at a
  positive lattice mass the level-zero block transformation is the box integral of
  `e^c det G_0(ζ) / det D_0(A_χ)` times `exp(-⟨Ψ̄', 𝒟(ζ) Ψ'⟩)` (QED3_supplement.tex l.4458–4465
  for one step, unnormalised).

## References

* QED3_supplement.tex: Theorem 5.16 (a) (l.4458–4466), its proof, Steps 1, 2, 4, 5
  (l.4493–4515, l.4536–4557).
* QED3.tex: eq:rg-step-block-transformation (l.10666–10682).
-/

@[expose] public section

noncomputable section

open Matrix Finset MeasureTheory ExteriorAlgebra LatticeGauge LatticeGauge.Abelian
  AffineSignedPerm CubicalCell

namespace AffineSignedPerm

/-! ### The block integral of a Gaussian density without interaction -/

section GaussianBlockIntegral

variable {V B s : Type*} [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B] [Fintype s]
  [DecidableEq s] [LinearOrder (V × s)] [LinearOrder (B × s)] (β : V → B) (χ : V → ℂˣ)
  (o : B → ℂˣ) {N : ℕ}

/-- **A single Gaussian block integration** (QED3_supplement.tex l.4507–4515,
`∫ DΨ exp{-b_L ⟨⋯⟩_L - ⟨Ψ̄, 𝒟 Ψ⟩} = det G · exp(-⟨Ψ̄', 𝒟' Ψ'⟩)`,
`𝒟' = L [b_L - b_L² R G⁻¹ R^*]`, `G = 𝒟 + b_L R^* R`): for blocks of `N` sites, a fine operator
`a R` (`a ≠ 0` the weight of a mode), the averages of the phases `χ` and `χ⁻¹`, the coefficient
`a b_L N` and the outgoing fields `c o Ψ'`, `c o⁻¹ Ψ̄'`, the block integral of the Gaussian
density `(det D₀)⁻¹ e^{c₀} exp(-⟨Ψ̄, a R Ψ⟩)` is `(det D₀)⁻¹ e^{c₀} det (a G)` times the Gaussian
of `c² N a D⁰`, where `G = R + b_L 𝒜♯ 𝒜` and `D⁰ = b_L - b_L² 𝒜 G⁻¹ 𝒜♯` are formed with the
average `𝒜` of the phases `χ (o ∘ β)⁻¹`: the outgoing phases enter the averaging map through
their inverse. Domain: `G` invertible. -/
theorem val_blockIntegral_gaussianDensity_smul_zero (hN0 : N ≠ 0)
    (hN : ∀ e, #{v | β v = e} = N) {a : ℝ} (ha : a ≠ 0) (D₀ R : Matrix (V × s) (V × s) ℂ)
    (c₀ : ℂ) (bL : ℝ) (c : ℂ)
    (hF : IsUnit (ChamberDirac.terminalFineMaps R
      (blockAverageUnits (s := s) β fun v ↦ χ v * (o (β v))⁻¹)
      (blockLiftUnits (s := s) β fun v ↦ χ v * (o (β v))⁻¹) bL).det) :
    WeightedEven.val _ 1 (WeightedEven.blockIntegral 1 1 (blockAverageUnits (s := s) β χ)
        (blockAverageUnits (s := s) β fun v ↦ (χ v)⁻¹) (((a * bL : ℝ) : ℂ) * N)
        (fun z ↦ (c * (o z.1 : ℂ)) • Pi.single (toLex (z, 0)) 1)
        (fun z ↦ (c * (((o z.1)⁻¹ : ℂˣ) : ℂ)) • Pi.single (toLex (z, 1)) 1)
        (WeightedEven.gaussianDensity 1 D₀ ((a : ℂ) • R) c₀ 0)) =
      ((D₀.det)⁻¹ * Complex.exp c₀ * ((a : ℂ) • ChamberDirac.terminalFineMaps R
          (blockAverageUnits (s := s) β fun v ↦ χ v * (o (β v))⁻¹)
          (blockLiftUnits (s := s) β fun v ↦ χ v * (o (β v))⁻¹) bL).det) •
        IsNilpotent.exp (gaussianForm ((c ^ 2 * N * a) • ChamberDirac.terminalCoarseMaps R
          (blockAverageUnits (s := s) β fun v ↦ χ v * (o (β v))⁻¹)
          (blockLiftUnits (s := s) β fun v ↦ χ v * (o (β v))⁻¹) bL)) := by
  have hχ : ∀ v, χ v = χ v * (o (β v))⁻¹ * (1 : ℂˣ)⁻¹ * o (β v) := fun v ↦ by
    rw [inv_one, mul_one, inv_mul_cancel_right]
  have hQ := AbelianGauge.diagonal_mul_blockAverageUnits_mul_diagonal_of_eq (s := s) β
    (fun v ↦ χ v * (o (β v))⁻¹) χ (fun _ ↦ 1) o hχ
  have hQb := AbelianGauge.diagonal_mul_blockAverageUnits_inv_mul_diagonal_of_eq (s := s) β
    (fun v ↦ χ v * (o (β v))⁻¹) χ (fun _ ↦ 1) o hχ
  have hφ : (fun z : B × s ↦ (c * (o z.1 : ℂ)) •
      (Pi.single (toLex (z, 0)) 1 : (B × s) ×ₗ Fin 2 → ℂ)) =
      fun z ↦ (o z.1 : ℂ) • (c • Pi.single (toLex (z, 0)) 1) :=
    funext fun z ↦ by rw [smul_smul, mul_comm]
  have hφ' : (fun z : B × s ↦ (c * (((o z.1)⁻¹ : ℂˣ) : ℂ)) •
      (Pi.single (toLex (z, 1)) 1 : (B × s) ×ₗ Fin 2 → ℂ)) =
      fun z ↦ (((o z.1)⁻¹ : ℂˣ) : ℂ) • (c • Pi.single (toLex (z, 1)) 1) :=
    funext fun z ↦ by rw [smul_smul, mul_comm]
  have hg := WeightedEven.blockIntegral_gaussianDensity_gauge 1 1 (fun _ : V × s ↦ (1 : ℂˣ))
    (fun z : B × s ↦ o z.1) D₀ ((a : ℂ) • R) ((a : ℂ) • R) c₀ 0 0
    (blockAverageUnits (s := s) β fun v ↦ χ v * (o (β v))⁻¹) (blockAverageUnits (s := s) β χ)
    (blockAverageUnits (s := s) β fun v ↦ (χ v * (o (β v))⁻¹)⁻¹)
    (blockAverageUnits (s := s) β fun v ↦ (χ v)⁻¹) (((a * bL : ℝ) : ℂ) * N)
    (fun z ↦ c • Pi.single (toLex (z, 0)) 1) (fun z ↦ c • Pi.single (toLex (z, 1)) 1)
    (by simp only [inv_one, Units.val_one, Matrix.diagonal_one, Matrix.one_mul, Matrix.mul_one])
    hQ hQb (by simp only [map_zero])
  have h1 : berezin (Pi.basisFun ℂ ((V × s) ×ₗ Fin 2))
      (IsNilpotent.exp (gaussianForm (1 : Matrix (V × s) (V × s) ℂ))) = 1 := by
    rw [berezin_exp_gaussianForm]
    exact (AbelianGauge.det_eq_det_of_decidableEq _ _ _).trans Matrix.det_one
  have key := berezinPartial_exp_blockAction_smul_mul_map_pairMap (s := s) (G := V × s) β
    (fun v ↦ χ v * (o (β v))⁻¹) hN0 hN ha R ((a : ℂ) • R) rfl bL (((a * bL : ℝ) : ℂ) * N) c
    rfl hF 1 1 1
  simp only [map_one, mul_one] at key
  rw [berezinPartial_map_inl, h1, map_one, mul_one] at key
  rw [hφ, hφ', hg, WeightedEven.val_blockIntegral_gaussianDensity, NormedSpace.exp_zero,
    map_one, map_one, mul_one, key, smul_smul]

end GaussianBlockIntegral

end AffineSignedPerm

namespace AbelianGauge

open Extraction

/-! ### The tower of one step in the data of the level-zero step -/

section OneStep

variable (L : ℕ) [NeZero L] (N : ℕ) [NeZero N]

/-- **The block map of the one-step tower** is the block map of the level-zero step: the block
of side `L` of a site of `(ℤ/L N)³`. -/
theorem towerBlockMap_one (h₀ : towerSize L N 1 = L * N) (x : Fin 3 → ZMod (towerSize L N 1)) :
    towerBlockMap L 1 N x = torusBlockIndex L N (siteCast h₀ x) := by
  have hv : ∀ {M M' : ℕ} (e : M = M') (y : Fin 3 → ZMod M) (μ : Fin 3),
      (siteCast e y μ).val = (y μ).val := fun e y μ ↦ by
    subst e
    rw [siteCast_rfl]
  funext μ
  apply ZMod.val_injective
  rw [towerBlockMap, val_torusBlockIndex, val_torusBlockIndex, hv, hv, pow_one]

/-- **The site phases of the one-step tower are the phases of the level-zero step**
(QED3_supplement.tex l.4496–4499, `R_0 = 𝖲_0⁻¹ e^{-i q ω_0} Q(𝓑_0) J^*`; QED3.tex
l.10666–10682): the block phases of the step (`chamberStepBlockPhase` at level zero, the
level-zero charge and character, the level-one field `c_1⁻¹ A` of the source and the zero
external connection) times the inverse of its outgoing gauge phases at the block. -/
theorem towerSitePhase_one (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (ζ : TowerFluct (Fin 3) L N 1)
    (h₀ : towerSize L N 1 = L * N) (x : Fin 3 → ZMod (towerSize L N 1)) :
    towerSitePhase L 1 N q αχ A ζ x =
      chamberStepBlockPhase L 0 N q αχ ((towerCurlScale L (Fin 3) 1)⁻¹ • A) 0 (siteCast h₀ x) *
        (chamberStepOutgoingPhase L 0 N q ((towerCurlScale L (Fin 3) 1)⁻¹ • A)
          (torusBlockIndex L N (siteCast h₀ x)))⁻¹ := by
  have hv : ∀ {M M' : ℕ} (e : M = M') (y : Fin 3 → ZMod M) (μ : Fin 3),
      (siteCast e y μ).val = (y μ).val := fun e y μ ↦ by
    subst e
    rw [siteCast_rfl]
  have hc : towerCurlScale L (Fin 3) 0 = 1 := by
    rw [towerCurlScale_fin_three, pow_zero]
  have hx : towerBlockMap L 0 (L * N) (siteCast (towerSize_succ' 0) x) = siteCast h₀ x := by
    funext μ
    apply ZMod.val_injective
    rw [towerBlockMap, val_torusBlockIndex, hv, hv, hv, pow_zero, Nat.div_one]
  have h1 : towerSitePhase L 1 N q αχ A ζ x =
      towerStepPhase L 0 N q αχ A (towerBlockMap L 0 (L * N) (siteCast (towerSize_succ' 0) x)) :=
    (congrFun (towerSitePhase_succ L 0 N q αχ A ζ) x).trans (mul_one _)
  have hstep : towerStepPhase L 0 N q αχ A (siteCast h₀ x) =
      chamberStepBlockPhase L 0 N (q * towerCurlScale L (Fin 3) 0)
          ((towerCurlScale L (Fin 3) 0)⁻¹ • αχ) ((towerCurlScale L (Fin 3) 1)⁻¹ • A) 0
          (siteCast h₀ x) *
        (chamberStepOutgoingPhase L 0 N (q * towerCurlScale L (Fin 3) 0)
          ((towerCurlScale L (Fin 3) 1)⁻¹ • A) (torusBlockIndex L N (siteCast h₀ x)))⁻¹ :=
    rfl
  rw [h1, hx, hstep, hc, mul_one, inv_one, one_smul]

variable {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ)
  (ρ : ℝ)

/-- **The blocked operator of the tower in the block maps** (QED3_supplement.tex l.4444–4447,
`B = L^k 𝒟_0 + b_k 𝓡^* 𝓡`): the fine operator of `L^k 𝒟_0`, `𝒟_0 = ∑ᵢ Δᵢ + m`, with the block
average and its reverse of the tower's site phases, at the penalty `b_k`. -/
theorem towerBlockedOperator_eq (k N : ℕ) [NeZero N] (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m : ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (ζ : TowerFluct (Fin 3) L N k) :
    towerBlockedOperator L γ w ρ k N q αχ m A ζ =
      ChamberDirac.terminalFineMaps ((L : ℂ) ^ k •
          (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (towerSize L N k)) γ w ρ
            (towerSeamLinkField L k N q αχ A ζ) i + (m : ℂ) • 1))
        (blockAverageUnits (s := s)
          (fun v : (Fin 3 → ZMod (towerSize L N k)) × SignedPerm (Fin 3) ↦
            towerBlockMap L k N v.1)
          (fun v ↦ towerSitePhase L k N q αχ A ζ v.1))
        (blockLiftUnits (s := s)
          (fun v : (Fin 3 → ZMod (towerSize L N k)) × SignedPerm (Fin 3) ↦
            towerBlockMap L k N v.1)
          (fun v ↦ towerSitePhase L k N q αχ A ζ v.1)) (blockPenaltyCoeff L k) := by
  have h1 : ((((L ^ k : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)⁻¹ = (L : ℂ) ^ k := by
    rw [Complex.ofReal_inv, inv_inv, Complex.ofReal_natCast, Nat.cast_pow]
  have h2 : (((L : ℝ) ^ k * m : ℝ) : ℂ) = (L : ℂ) ^ k * (m : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast]
  rw [towerBlockedOperator, blockedOperatorC, h1, h2, smul_add, smul_smul]

/-- **The coarse operator of the one-step tower in the data of the level-zero step**
(QED3_supplement.tex l.4507–4515 at `j = 0`, `𝒟_1 = L [b_L - b_L² R_0 G_0⁻¹ R_0^*]`): `L` times
the coarse operator of the massive fine operator at the average over the chamber blocks of side
`L` of the block phases of the level-zero step divided by its outgoing phases, with the penalty
`1 / L`. -/
theorem towerCoarseOperator_one_eq_step (hL : 1 < L) (h₀ : towerSize L N 1 = L * N) (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m : ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (ζ : TowerFluct (Fin 3) L N 1) :
    towerCoarseOperator L γ w ρ 1 N q αχ m A ζ =
      ((L : ℝ) : ℂ) • ChamberDirac.terminalCoarseMaps
        (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (towerSize L N 1)) γ w ρ
          (towerSeamLinkField L 1 N q αχ A ζ) i + (m : ℂ) • 1)
        (blockAverageUnits (s := s)
          (fun v : ChamberSite (towerSize L N 1) ↦ torusBlockIndex L N (siteCast h₀ v.1))
          fun v ↦ chamberStepBlockPhase L 0 N q αχ ((towerCurlScale L (Fin 3) 1)⁻¹ • A) 0
              (siteCast h₀ v.1) *
            (chamberStepOutgoingPhase L 0 N q ((towerCurlScale L (Fin 3) 1)⁻¹ • A)
              (torusBlockIndex L N (siteCast h₀ v.1)))⁻¹)
        (blockLiftUnits (s := s)
          (fun v : ChamberSite (towerSize L N 1) ↦ torusBlockIndex L N (siteCast h₀ v.1))
          fun v ↦ chamberStepBlockPhase L 0 N q αχ ((towerCurlScale L (Fin 3) 1)⁻¹ • A) 0
              (siteCast h₀ v.1) *
            (chamberStepOutgoingPhase L 0 N q ((towerCurlScale L (Fin 3) 1)⁻¹ • A)
              (torusBlockIndex L N (siteCast h₀ v.1)))⁻¹)
        (1 / (L : ℝ)) := by
  have hβ : (fun v : (Fin 3 → ZMod (towerSize L N 1)) × SignedPerm (Fin 3) ↦
      towerBlockMap L 1 N v.1) = fun v ↦ torusBlockIndex L N (siteCast h₀ v.1) :=
    funext fun v ↦ towerBlockMap_one L N h₀ v.1
  have hφ : (fun v : (Fin 3 → ZMod (towerSize L N 1)) × SignedPerm (Fin 3) ↦
      towerSitePhase L 1 N q αχ A ζ v.1) = fun v ↦
        chamberStepBlockPhase L 0 N q αχ ((towerCurlScale L (Fin 3) 1)⁻¹ • A) 0
            (siteCast h₀ v.1) *
          (chamberStepOutgoingPhase L 0 N q ((towerCurlScale L (Fin 3) 1)⁻¹ • A)
            (torusBlockIndex L N (siteCast h₀ v.1)))⁻¹ :=
    funext fun v ↦ towerSitePhase_one L N q αχ A ζ h₀ v.1
  rw [towerCoarseOperator_one L γ w ρ hL N q αχ m A ζ, hβ, hφ]

/-- **The blocked operator of the one-step tower is `L` times the fine operator of the
level-zero step** (QED3_supplement.tex l.4444–4447 and l.4507–4509, `B = L 𝒟_0 + b_1 R_0^* R_0 =
L G_0`, `G_0 = 𝒟_0 + b_L R_0^* R_0`, `b_1 = 1 = L b_L`), in the data of the level-zero step. -/
theorem towerBlockedOperator_one_eq_step (hL : 1 < L) (h₀ : towerSize L N 1 = L * N) (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m : ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (ζ : TowerFluct (Fin 3) L N 1) :
    towerBlockedOperator L γ w ρ 1 N q αχ m A ζ =
      ((L : ℝ) : ℂ) • ChamberDirac.terminalFineMaps
        (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (towerSize L N 1)) γ w ρ
          (towerSeamLinkField L 1 N q αχ A ζ) i + (m : ℂ) • 1)
        (blockAverageUnits (s := s)
          (fun v : ChamberSite (towerSize L N 1) ↦ torusBlockIndex L N (siteCast h₀ v.1))
          fun v ↦ chamberStepBlockPhase L 0 N q αχ ((towerCurlScale L (Fin 3) 1)⁻¹ • A) 0
              (siteCast h₀ v.1) *
            (chamberStepOutgoingPhase L 0 N q ((towerCurlScale L (Fin 3) 1)⁻¹ • A)
              (torusBlockIndex L N (siteCast h₀ v.1)))⁻¹)
        (blockLiftUnits (s := s)
          (fun v : ChamberSite (towerSize L N 1) ↦ torusBlockIndex L N (siteCast h₀ v.1))
          fun v ↦ chamberStepBlockPhase L 0 N q αχ ((towerCurlScale L (Fin 3) 1)⁻¹ • A) 0
              (siteCast h₀ v.1) *
            (chamberStepOutgoingPhase L 0 N q ((towerCurlScale L (Fin 3) 1)⁻¹ • A)
              (torusBlockIndex L N (siteCast h₀ v.1)))⁻¹)
        (1 / (L : ℝ)) := by
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have hL1 : (L : ℝ) ≠ 1 := by exact_mod_cast hL.ne'
  have hβ : (fun v : (Fin 3 → ZMod (towerSize L N 1)) × SignedPerm (Fin 3) ↦
      towerBlockMap L 1 N v.1) = fun v ↦ torusBlockIndex L N (siteCast h₀ v.1) :=
    funext fun v ↦ towerBlockMap_one L N h₀ v.1
  have hφ : (fun v : (Fin 3 → ZMod (towerSize L N 1)) × SignedPerm (Fin 3) ↦
      towerSitePhase L 1 N q αχ A ζ v.1) = fun v ↦
        chamberStepBlockPhase L 0 N q αχ ((towerCurlScale L (Fin 3) 1)⁻¹ • A) 0
            (siteCast h₀ v.1) *
          (chamberStepOutgoingPhase L 0 N q ((towerCurlScale L (Fin 3) 1)⁻¹ • A)
            (torusBlockIndex L N (siteCast h₀ v.1)))⁻¹ :=
    funext fun v ↦ towerSitePhase_one L N q αχ A ζ h₀ v.1
  rw [towerBlockedOperator_eq, pow_one, blockPenaltyCoeff_one hL1,
    ← ChamberDirac.terminalFineMaps_smul, mul_one_div_cancel hL0, Complex.ofReal_natCast, hβ,
    hφ]

end OneStep

/-! ### The block integral of the level-zero density at the fine field of the tower -/

section Composite

variable (L : ℕ) [NeZero L] (N : ℕ) [NeZero N]

/-- **The one-step composite at a fixed fluctuation** (QED3_supplement.tex l.4507–4515 at
`j = 0`, with the block transformation of QED3.tex l.10666–10682): on a level-zero torus
`(ℤ/T)³`, `T = L N`, at the chamber spin matrices and the standard weights, for a terminal field
`A`, a fluctuation `ζ` of the one-step tower, a reference mass `μ` and an added mass `m`, the
block integral of the level-zero density at the fine field `A_0^↓(A, ζ)` of the tower and the
zero external connection, with the data of the level-zero step - the averages over the chamber
blocks of the block phases of the step and their inverses, the coefficient `b_L L³`, the outgoing
fields `L⁻¹ ω Ψ'`, `L⁻¹ ω⁻¹ Ψ̄'` of its outgoing gauge phases - is
`e^c det G_0 / det D_0(A_χ)` times `exp(-⟨Ψ̄', 𝒟(ζ) Ψ'⟩)`, with `𝒟(ζ)` the coarse operator of
the tower at the lattice mass `μ + m` and `G_0 = L⁻¹ B(ζ)` the fine operator of the step. Domain:
`det B(ζ)` a unit (QED3_supplement.tex l.4474, "at every `ζ` with `det B ≠ 0`"). -/
theorem val_blockIntegral_chamberLevelZeroDensity_towerField (hL : 1 < L) {T : ℕ} [NeZero T]
    (e : towerSize L N 1 = T) (h₀ : T = L * N) (ρ μ m q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (εv : ℂ) {Cb : Type*} (Pol : Finset (Finset Cb))
    (𝔓 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) → ℂ)
    [LinearOrder (ChamberSite T × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))]
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (ζ : TowerFluct (Fin 3) L N 1)
    (hB : IsUnit (towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ 1 N q αχ
      (μ + m) A ζ).det) :
    WeightedEven.val _ 1 (WeightedEven.blockIntegral 1 1
        (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite T ↦ torusBlockIndex L N (siteCast h₀ v.1))
          fun v ↦ chamberStepBlockPhase L 0 N q αχ ((towerCurlScale L (Fin 3) 1)⁻¹ • A) 0
            (siteCast h₀ v.1))
        (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite T ↦ torusBlockIndex L N (siteCast h₀ v.1))
          fun v ↦ (chamberStepBlockPhase L 0 N q αχ ((towerCurlScale L (Fin 3) 1)⁻¹ • A) 0
            (siteCast h₀ v.1))⁻¹)
        ((((1 : ℝ) / L : ℝ) : ℂ) * (L : ℂ) ^ 3)
        (fun z ↦ ((L : ℂ)⁻¹ * (chamberStepOutgoingPhase L 0 N q
          ((towerCurlScale L (Fin 3) 1)⁻¹ • A) z.1 : ℂ)) • Pi.single (toLex (z, 0)) 1)
        (fun z ↦ ((L : ℂ)⁻¹ * (((chamberStepOutgoingPhase L 0 N q
          ((towerCurlScale L (Fin 3) 1)⁻¹ • A) z.1)⁻¹ : ℂˣ) : ℂ)) • Pi.single (toLex (z, 1)) 1)
        (chamberLevelZeroDensity ρ μ T q αχ εv m Pol 𝔓
          (linkTransport e (towerField (Fin 3) L 1 N A ζ)) 0)) =
      (Complex.exp (-(εv * (T : ℂ) ^ 3) + ∑ X ∈ Pol, 𝔓 X 0) *
          ((((L : ℝ) : ℂ))⁻¹ • towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            1 N q αχ (μ + m) A ζ).det /
          (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q (chamberSeamField T αχ)) i +
              (μ : ℂ) • 1).det) •
        IsNilpotent.exp (gaussianForm (towerCoarseOperator L chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ 1 N q αχ (μ + m) A ζ)) := by
  subst e
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have hLc : ((L : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hL0
  have h48 : (((48 : ℝ)⁻¹ : ℝ) : ℂ) = (48 : ℂ)⁻¹ := by norm_num
  have hb : (((1 : ℝ) / L : ℝ) : ℂ) * (L : ℂ) ^ 3 =
      ((((48 : ℝ)⁻¹ * (1 / (L : ℝ)) : ℝ)) : ℂ) * ((L ^ 3 * 48 : ℕ) : ℂ) := by
    push_cast
    ring
  have hsc' : (L : ℂ)⁻¹ ^ 2 * ((L ^ 3 * 48 : ℕ) : ℂ) * (48 : ℂ)⁻¹ * (((L : ℝ) : ℂ))⁻¹ = 1 := by
    have hL0' : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
    push_cast
    field_simp
  have hsc : (L : ℂ)⁻¹ ^ 2 * ((L ^ 3 * 48 : ℕ) : ℂ) * (48 : ℂ)⁻¹ = ((L : ℝ) : ℂ) :=
    (mul_inv_eq_one₀ hLc).1 hsc'
  have hTB := towerBlockedOperator_one_eq_step L N chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ hL
    h₀ q αχ (μ + m) A ζ
  have hTC := towerCoarseOperator_one_eq_step L N chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ hL
    h₀ q αχ (μ + m) A ζ
  rw [hTB, Matrix.det_smul] at hB
  have key := val_blockIntegral_gaussianDensity_smul_zero (s := Fin 2 ⊕ Fin 2)
    (fun v : ChamberSite (towerSize L N 1) ↦ torusBlockIndex L N (siteCast h₀ v.1))
    (fun v ↦ chamberStepBlockPhase L 0 N q αχ ((towerCurlScale L (Fin 3) 1)⁻¹ • A) 0
      (siteCast h₀ v.1))
    (chamberStepOutgoingPhase L 0 N q ((towerCurlScale L (Fin 3) 1)⁻¹ • A)) (N := L ^ 3 * 48)
    (mul_ne_zero (pow_ne_zero 3 (NeZero.ne L)) (by norm_num))
    (card_filter_chamberSite_torusBlockIndex_siteCast L N h₀) (a := (48 : ℝ)⁻¹) (by norm_num)
    ((48 : ℂ)⁻¹ • (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (towerSize L N 1)) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q (chamberSeamField (towerSize L N 1) αχ)) i +
        (μ : ℂ) • 1))
    (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (towerSize L N 1)) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (towerSeamLinkField L 1 N q αχ A ζ) i + ((μ + m : ℝ) : ℂ) • 1)
    (-(εv * ((towerSize L N 1 : ℕ) : ℂ) ^ 3) + ∑ X ∈ Pol, 𝔓 X 0) (1 / (L : ℝ)) ((L : ℂ)⁻¹)
    (isUnit_of_mul_isUnit_right hB)
  rw [h48, hsc, inv_det_smul_mul_det_smul (a := (48 : ℂ)⁻¹) (by norm_num), ← hTC] at key
  rw [linkTransport_self, hTB, inv_smul_smul₀ hLc, hb]
  unfold chamberLevelZeroDensity
  rw [add_zero, ← Complex.ofReal_add]
  exact key

/-- **The one-step composite at a positive lattice mass** (QED3_supplement.tex l.4507–4531):
for `ρ ≥ 0`, `L > 1` and `μ + m > 0` the identity of
`val_blockIntegral_chamberLevelZeroDensity_towerField` holds at every terminal field and every
fluctuation, with no invertibility premise. -/
theorem val_blockIntegral_chamberLevelZeroDensity_towerField_of_pos (hL : 1 < L) {T : ℕ}
    [NeZero T] (e : towerSize L N 1 = T) (h₀ : T = L * N) {ρ : ℝ} (hρ : 0 ≤ ρ) {μ m : ℝ}
    (hm : 0 < μ + m) (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (εv : ℂ) {Cb : Type*}
    (Pol : Finset (Finset Cb))
    (𝔓 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) → ℂ)
    [LinearOrder (ChamberSite T × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))]
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (ζ : TowerFluct (Fin 3) L N 1) :
    WeightedEven.val _ 1 (WeightedEven.blockIntegral 1 1
        (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite T ↦ torusBlockIndex L N (siteCast h₀ v.1))
          fun v ↦ chamberStepBlockPhase L 0 N q αχ ((towerCurlScale L (Fin 3) 1)⁻¹ • A) 0
            (siteCast h₀ v.1))
        (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite T ↦ torusBlockIndex L N (siteCast h₀ v.1))
          fun v ↦ (chamberStepBlockPhase L 0 N q αχ ((towerCurlScale L (Fin 3) 1)⁻¹ • A) 0
            (siteCast h₀ v.1))⁻¹)
        ((((1 : ℝ) / L : ℝ) : ℂ) * (L : ℂ) ^ 3)
        (fun z ↦ ((L : ℂ)⁻¹ * (chamberStepOutgoingPhase L 0 N q
          ((towerCurlScale L (Fin 3) 1)⁻¹ • A) z.1 : ℂ)) • Pi.single (toLex (z, 0)) 1)
        (fun z ↦ ((L : ℂ)⁻¹ * (((chamberStepOutgoingPhase L 0 N q
          ((towerCurlScale L (Fin 3) 1)⁻¹ • A) z.1)⁻¹ : ℂˣ) : ℂ)) • Pi.single (toLex (z, 1)) 1)
        (chamberLevelZeroDensity ρ μ T q αχ εv m Pol 𝔓
          (linkTransport e (towerField (Fin 3) L 1 N A ζ)) 0)) =
      (Complex.exp (-(εv * (T : ℂ) ^ 3) + ∑ X ∈ Pol, 𝔓 X 0) *
          ((((L : ℝ) : ℂ))⁻¹ • towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            1 N q αχ (μ + m) A ζ).det /
          (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q (chamberSeamField T αχ)) i +
              (μ : ℂ) • 1).det) •
        IsNilpotent.exp (gaussianForm (towerCoarseOperator L chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ 1 N q αχ (μ + m) A ζ)) :=
  val_blockIntegral_chamberLevelZeroDensity_towerField L N hL e h₀ ρ μ m q αχ εv Pol 𝔓 A ζ
    (isUnit_det_towerBlockedOperator_and_towerCoarseOperator_chamberGamma_standard L hρ hL
      le_rfl N q αχ hm A ζ).1

/-- **The fine field of the one-step tower** (QED3_supplement.tex l.4438,
`A_j = A_j^min(A_{j+1}) + Sq_j ζ_j`, at one step): `A_0^↓(A, ζ₀) = A^min(A) + Sq ζ₀`. -/
theorem towerField_one_cons (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (ζ₀ : LatticeLink (Fin 3 → ZMod (L * N)) (Fin 3) → ℝ) :
    towerField (Fin 3) L 1 N A (TowerFluct.cons ζ₀ 0) =
      blockMinimizer L N 0 A + sliceSqrt (Fin 3) L N 0 *ᵥ ζ₀ :=
  (towerField_succ (ι := Fin 3) (L := L) 0 A (TowerFluct.cons ζ₀ 0)).trans
    (linkTransport_self _ _)

/-- **The photon block field of the level-zero step is the fine field of the one-step tower**
(QED3.tex eq:rg-step-photon-fields l.10574–10576 at `k = 0` against QED3_supplement.tex
l.4439–4442): for the level-one field `A'` of the source and photon coordinates `z`,
`A_0(z) = L^{1/2} A_0^min(A') + Sq_0 z` is the tower field of the terminal field `c_1 A'`,
`c_1 = L^{1/2}`, and the link fluctuation of the coordinates `z`. -/
theorem linkTransport_chamberBlockField_zero_eq_towerField {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (A' : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (z : (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N → ℝ) {T : ℕ} (h₁ : L * N = T)
    (h₂ : towerSize L N 1 = T) :
    linkTransport h₁ (chamberBlockField L N 0 bE A' z) =
      linkTransport h₂ (towerField (Fin 3) L 1 N (towerCurlScale L (Fin 3) 1 • A')
        (TowerFluct.cons (sliceBasis N bE *ᵥ z) 0)) := by
  subst h₁
  have hc : towerCurlScale L (Fin 3) 1 = (L : ℝ) ^ (1 / 2 : ℝ) := by
    rw [towerCurlScale_fin_three, pow_one, Real.sqrt_eq_rpow]
  refine Eq.trans (linkTransport_self _ _) (Eq.trans ?_ (linkTransport_self h₂ _).symm)
  rw [towerField_one_cons, chamberBlockField, chamberBlockMinimizer, chamberBlockFluctuation, hc,
    map_smul, pow_zero, Real.one_rpow, one_smul]

/-- **The level-zero block transformation is the box integral of the Gaussians of the tower's
coarse operator** (QED3_supplement.tex l.4458–4465 for one step, unnormalised; Steps 2, 4 and 5
of its proof, l.4507–4515 and l.4536–4557): at the chamber spin matrices and the standard
weights, `ρ ≥ 0`, `L > 1`, a positive lattice mass `μ + m`, the level-one field `A'` of the
source and the zero external connection, the block transformation `T_0` of the level-zero
densities at the photon block fields `A_0(z)`, with the data of the level-zero step, is the
integral over the box, for the standard Gaussian of the photon coordinates, of
`e^c det G_0(z) / det D_0(A_χ)` times `exp(-⟨Ψ̄', 𝒟(z) Ψ'⟩)`, `𝒟(z)` the coarse operator of the
one-step tower at the terminal field `c_1 A'` and `G_0(z) = L⁻¹ B(z)`. -/
theorem stepTransform_chamberLevelZeroDensity_eq_setIntegral_towerCoarseOperator (hL : 1 < L)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {μ m : ℝ} (hm : 0 < μ + m) (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (εv : ℂ) {Cb : Type*} (Pol : Finset (Finset Cb))
    (𝔓 : Finset Cb → (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N))) (Fin 3) → ℂ) → ℂ)
    [LinearOrder (ChamberSite (L ^ 0 * (L * N)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))] {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ)
    (A' : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (h₀ : L ^ 0 * (L * N) = L * N)
    (h₁ : L * N = L ^ 0 * (L * N)) (h₂ : towerSize L N 1 = L ^ 0 * (L * N)) :
    stepTransform (s := Fin 2 ⊕ Fin 2) 1 p₀
        (fun x : ChamberSite (L ^ 0 * (L * N)) ↦ torusBlockIndex L N (siteCast h₀ x.1))
        (fun x ↦ chamberStepBlockPhase L 0 N q αχ A' 0 (siteCast h₀ x.1)) (1 / L) L
        (chamberStepOutgoingPhase L 0 N q A')
        (fun z ↦ chamberLevelZeroDensity ρ μ (L ^ 0 * (L * N)) q αχ εv m Pol 𝔓
          (linkTransport h₁ (chamberBlockField L N 0 bE A' z)) 0) =
      ∫ z in Set.univ.pi fun _ ↦ Set.Icc (-p₀) p₀,
        (Complex.exp (-(εv * ((L ^ 0 * (L * N) : ℕ) : ℂ) ^ 3) + ∑ X ∈ Pol, 𝔓 X 0) *
          ((((L : ℝ) : ℂ))⁻¹ • towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            1 N q αχ (μ + m) (towerCurlScale L (Fin 3) 1 • A')
            (TowerFluct.cons (sliceBasis N bE *ᵥ z) 0)).det /
          (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * N))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
            (linkPhaseC q (chamberSeamField (L ^ 0 * (L * N)) αχ)) i + (μ : ℂ) • 1).det) •
          NormedSpace.exp (WeightedEven.gaussianFormEven 1 (towerCoarseOperator L chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ 1 N q αχ (μ + m) (towerCurlScale L (Fin 3) 1 • A')
            (TowerFluct.cons (sliceBasis N bE *ᵥ z) 0)))
        ∂(Measure.pi fun _ : (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N ↦
          ProbabilityTheory.gaussianReal 0 1) := by
  have hc1 : towerCurlScale L (Fin 3) 1 ≠ 0 := (towerCurlScale_pos 1).ne'
  rw [stepTransform, WeightedEven.blockTransform, one_smul]
  refine congrArg (MeasureTheory.integral _) (funext fun z ↦ ?_)
  have key := val_blockIntegral_chamberLevelZeroDensity_towerField_of_pos L N hL h₂ h₀ hρ hm q
    αχ εv Pol 𝔓 (towerCurlScale L (Fin 3) 1 • A') (TowerFluct.cons (sliceBasis N bE *ᵥ z) 0)
  rw [inv_smul_smul₀ hc1,
    ← linkTransport_chamberBlockField_zero_eq_towerField L N bE A' z h₁ h₂] at key
  refine WeightedEven.val_injective _ _ (key.trans ?_)
  have hval := WeightedEven.val_exp_gaussianFormEven_add (w := 1) (towerCoarseOperator L
    chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ 1 N q αχ (μ + m) (towerCurlScale L (Fin 3) 1 • A')
    (TowerFluct.cons (sliceBasis N bE *ᵥ z) 0)) 0
  rw [add_zero, NormedSpace.exp_zero, map_one, mul_one] at hval
  rw [map_smul, hval]

end Composite

end AbelianGauge

/-! ### Axiom guards -/

/-- info:
'AffineSignedPerm.val_blockIntegral_gaussianDensity_smul_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AffineSignedPerm.val_blockIntegral_gaussianDensity_smul_zero

/-- info:
'AbelianGauge.val_blockIntegral_chamberLevelZeroDensity_towerField'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.val_blockIntegral_chamberLevelZeroDensity_towerField

/-- info:
'AbelianGauge.stepTransform_chamberLevelZeroDensity_eq_setIntegral_towerCoarseOperator'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.stepTransform_chamberLevelZeroDensity_eq_setIntegral_towerCoarseOperator
