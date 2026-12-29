/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.BlockStep
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalDensity
public import GibbsMeasure.Model.ChamberDirac.BlockOperatorEnergy
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerCoarseOperatorPositiveMass

/-!
# Energy of the chamber coarse operator and its mean field

The energy identity for the existing `coarseOperatorC` and `meanFieldC`, at arbitrary complex
link data and real mass. A block of `N` photon sites contains `N |SignedPerm|` chamber sites;
the fine energy has the inverse of this cardinality as its coefficient. The block phases
must have modulus one. No assertion about the terminal interaction is made here.
-/

@[expose] public section

noncomputable section

open Finset Matrix

namespace AffineSignedPerm

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ : ℝ) {B : Type*} [DecidableEq B] [Fintype B] (β : X → B)
  (η b μ : ℝ) (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) (ψ : X → ℂˣ)

/-- The exact energy of the native coarse field, with the actual chamber fiber cardinality.
The mass and penalty may have either sign; only the penalized operator must be invertible. -/
theorem re_star_dotProduct_coarseOperatorC_eq {N : ℕ} (hN0 : N ≠ 0)
    (hN : ∀ e, #{x | β x = e} = N) (hψ : ∀ x, ‖(ψ x : ℂ)‖ = 1)
    (hF : IsUnit (blockedOperatorC p γ w ρ β η b μ z ψ).det) (v : B × s → ℂ) :
    let u := meanFieldC p γ w ρ β η b μ z ψ *ᵥ v
    let Φ := coarseOperatorC p γ w ρ β η b μ z ψ *ᵥ v
    (star v ⬝ᵥ Φ).re = b⁻¹ * ∑ i, ‖Φ i‖ ^ 2 +
      ((N * Fintype.card (SignedPerm (Fin (n + 1))) : ℕ) : ℝ)⁻¹ *
        (star u ⬝ᵥ (((η : ℂ)⁻¹ • ∑ i, bondDifferenceC p γ w ρ z i +
          (μ : ℂ) • 1) *ᵥ u)).re := by
  have hC : N * Fintype.card (SignedPerm (Fin (n + 1))) ≠ 0 :=
    mul_ne_zero hN0 (Fintype.card_ne_zero (α := SignedPerm (Fin (n + 1))))
  have hQ := blockLiftUnits_eq_smul_conjTranspose (s := s)
    (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ ψ v.1)
    (fun v ↦ hψ v.1) hC (card_filter_chamber_eq β hN)
  dsimp only [meanFieldC, coarseOperatorC]
  dsimp only [blockedOperatorC] at hF
  rw [hQ] at hF ⊢
  exact ChamberDirac.re_star_dotProduct_terminalCoarseMaps_eq _ _ b _ hF v

end AffineSignedPerm

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm

variable (L : ℕ) [NeZero L] {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)

/-- The Schur energy identity on the existing photon tower, for every real lattice mass.
There are `(L^k)^3 |SignedPerm (Fin 3)|` fine chamber sites per coarse site. -/
theorem re_star_dotProduct_towerCoarseOperator_eq (k N : ℕ) [NeZero N] (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m : ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (ζ : TowerFluct (Fin 3) L N k)
    (hF : IsUnit (towerBlockedOperator L γ w ρ k N q αχ m A ζ).det)
    (v : (Fin 3 → ZMod N) × s → ℂ) :
    let u := meanFieldC (n := 2) (ZMod.torusCast (towerSize L N k)) γ w ρ
      (towerBlockMap L k N) ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k)
      ((L : ℝ) ^ k * m) (towerSeamLinkField L k N q αχ A ζ)
      (towerSitePhase L k N q αχ A ζ) *ᵥ v
    let Φ := towerCoarseOperator L γ w ρ k N q αχ m A ζ *ᵥ v
    (star v ⬝ᵥ Φ).re = (blockPenaltyCoeff (L : ℝ) k)⁻¹ * ∑ i, ‖Φ i‖ ^ 2 +
      (((L ^ k) ^ 3 * Fintype.card (SignedPerm (Fin 3)) : ℕ) : ℝ)⁻¹ *
        (star u ⬝ᵥ (((L : ℂ) ^ k •
          (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (towerSize L N k)) γ w ρ
            (towerSeamLinkField L k N q αχ A ζ) i + (m : ℂ) • 1)) *ᵥ u)).re := by
  have H := re_star_dotProduct_coarseOperatorC_eq
    (ZMod.torusCast (towerSize L N k)) γ w ρ (towerBlockMap L k N)
    ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) ((L : ℝ) ^ k * m)
    (towerSeamLinkField L k N q αχ A ζ) (towerSitePhase L k N q αχ A ζ)
    (pow_ne_zero 3 (pow_ne_zero k (NeZero.ne L)))
    (fun e ↦ card_filter_torusBlockIndex_siteCast (L ^ k) (towerSize_eq k) e)
    (norm_towerSitePhase L q αχ k N A ζ) hF v
  have h1 : ((((L ^ k : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)⁻¹ = (L : ℂ) ^ k := by
    rw [Complex.ofReal_inv, inv_inv, Complex.ofReal_natCast, Nat.cast_pow]
  have h2 : (((L : ℝ) ^ k * m : ℝ) : ℂ) = (L : ℂ) ^ k * (m : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast]
  simpa only [towerCoarseOperator, h1, h2, smul_add, smul_smul] using H

end AbelianGauge
