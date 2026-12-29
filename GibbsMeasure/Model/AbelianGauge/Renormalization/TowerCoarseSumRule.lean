/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberCoarseOperatorEnergy
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelOperators
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerCoarseOperatorChamber

/-!
# The pointwise sum rule on the source chamber space

The pointwise identity (SR) of QED3_supplement.tex Theorem 5.16 (c), used in Proposition
6.2, Step 1, at every real lattice mass and terminal field. The existing units-map mean
field is multiplied by `L^(-3k/2)` to obtain the source fine field. Its inner product has
weight `1/48`; the coarse space has counting measure. The resulting energy is the mass
term plus the Wilson energy, with the source factor `L^k`. Invertibility is required at
exactly the configurations where the source defines its inverse. No law is asserted here.
-/

@[expose] public section

noncomputable section

open Matrix Finset LatticeGauge LatticeGauge.Abelian AffineSignedPerm CubicalCell

namespace AffineSignedPerm

/-- The chamber energy is quadratic under complex scalar multiplication, at arbitrary weights. -/
theorem chamberEnergy_smul {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X]
    {s : Type*} [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X)
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle) (w : Fin (n + 2) → ℝ) (c : ℂ)
    (f : (X × SignedPerm (Fin (n + 1))) × s → ℂ) :
    chamberEnergy p u w (c • f) = ‖c‖ ^ 2 * chamberEnergy p u w f := by
  simp only [chamberEnergy, Matrix.mulVec_smul, Pi.smul_apply, norm_smul, mul_pow,
    ← Finset.mul_sum]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

end AffineSignedPerm

namespace AbelianGauge

open Extraction

variable (L : ℕ) [NeZero L] {s : Type*} [DecidableEq s] [Fintype s]

/-- The pointwise sum rule in source units, for any Hermitian spin family and balanced
weights. The fine field is the existing mean field with its unitary dilation factor;
there are exactly 48 chambers per photon site. No sign of the lattice mass is assumed. -/
theorem exists_circle_towerCoarseOperator_sumRule (γ : Fin 3 → Matrix s s ℂ)
    (hγ : ∀ ν, (γ ν).IsHermitian) (w : Fin 4 → ℝ)
    (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0) (ρ : ℝ) (k N : ℕ) [NeZero N]
    (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m : ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (ζ : TowerFluct (Fin 3) L N k)
    (hF : IsUnit (towerBlockedOperator L γ w ρ k N q αχ m A ζ).det) :
    ∃ u : CubicalCell (Fin 3 → ZMod (towerSize L N k)) (Fin 3) 1 → Circle,
      towerSeamLinkField L k N q αχ A ζ = (fun c ↦ (u c : ℂ)) ∧
      ∀ v : (Fin 3 → ZMod N) × s → ℂ,
      let ψ := ((((L : ℝ) ^ k) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) •
        (meanFieldC (ZMod.torusCast (towerSize L N k)) γ w ρ (towerBlockMap L k N)
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) ((L : ℝ) ^ k * m)
          (towerSeamLinkField L k N q αχ A ζ) (towerSitePhase L k N q αχ A ζ) *ᵥ v)
      let Φ := towerCoarseOperator L γ w ρ k N q αχ m A ζ *ᵥ v
      (star v ⬝ᵥ Φ).re = (blockPenaltyCoeff (L : ℝ) k)⁻¹ * ∑ i, ‖Φ i‖ ^ 2 +
        (L : ℝ) ^ k * (m * (1 / 48 * ∑ i, ‖ψ i‖ ^ 2) +
          ρ / 2 * (1 / 48 * chamberEnergy (ZMod.torusCast (towerSize L N k)) u w ψ)) := by
  obtain ⟨u, hu⟩ := exists_circle_towerSeamLinkField L k N q αχ A ζ
  refine ⟨u, hu, fun v ↦ ?_⟩
  let f := meanFieldC (ZMod.torusCast (towerSize L N k)) γ w ρ (towerBlockMap L k N)
    ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) ((L : ℝ) ^ k * m)
    (towerSeamLinkField L k N q αχ A ζ) (towerSitePhase L k N q αχ A ζ) *ᵥ v
  let h : ℝ := (L : ℝ) ^ k
  let a : ℝ := h ^ (-(3 / 2 : ℝ))
  have hh : 0 < h := pow_pos (by exact_mod_cast NeZero.pos L) k
  have ha : 0 < a := Real.rpow_pos_of_pos hh _
  have ha2 : a ^ 2 = (h ^ 3)⁻¹ := by
    dsimp only [a]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hh.le]
    norm_num
  have hnorm : ∑ i, ‖((a : ℂ) • f) i‖ ^ 2 = a ^ 2 * ∑ i, ‖f i‖ ^ 2 := by
    simp only [Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
      sq_abs, Finset.mul_sum]
  have henergy := chamberEnergy_smul (ZMod.torusCast (towerSize L N k)) u w (a : ℂ) f
  rw [Complex.norm_real, Real.norm_of_nonneg ha.le] at henergy
  have hD : ∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (towerSize L N k)) γ w ρ
      (towerSeamLinkField L k N q αχ A ζ) i =
      chamberDirac (ZMod.torusCast (towerSize L N k)) γ w ρ (ρ / 2 * ∑ i, w i) u := by
    rw [hu, ← chamberDiracC_eq_sum_bondDifferenceC _ γ w ρ hwb, chamberDiracC_coe]
  have hreal := re_star_dotProduct_chamberDirac_mulVec
    (ZMod.torusCast (towerSize L N k)) u hγ w ρ (ρ / 2 * ∑ i, w i) f
  rw [sub_self, zero_mul, zero_add] at hreal
  have hFine : (star f ⬝ᵥ (((L : ℂ) ^ k •
      (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (towerSize L N k)) γ w ρ
        (towerSeamLinkField L k N q αχ A ζ) i + (m : ℂ) • 1)) *ᵥ f)).re =
      h * (m * ∑ i, ‖f i‖ ^ 2 +
        ρ / 2 * chamberEnergy (ZMod.torusCast (towerSize L N k)) u w f) := by
    rw [hD, smul_mulVec, dotProduct_smul, smul_eq_mul, ← Complex.ofReal_natCast,
      ← Complex.ofReal_pow, Complex.re_ofReal_mul, add_mulVec, dotProduct_add,
      smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, Complex.add_re,
      Complex.re_ofReal_mul, hreal]
    have hff := Matrix.re_star_dotProduct_self (𝕜 := ℂ) f
    simp only [RCLike.re_to_complex] at hff
    rw [hff]
    dsimp only [h]
    ring
  have H := re_star_dotProduct_towerCoarseOperator_eq L γ w ρ k N q αχ m A ζ hF v
  dsimp only at H
  change _ = _ + _ * (star f ⬝ᵥ _).re at H
  rw [hFine, card_signedPerm_fin_three, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
    Nat.cast_ofNat] at H
  dsimp only
  change _ = _ + h * (m * (1 / 48 * ∑ i, ‖((a : ℂ) • f) i‖ ^ 2) +
    ρ / 2 * (1 / 48 * chamberEnergy (ZMod.torusCast (towerSize L N k)) u w
      ((a : ℂ) • f)))
  rw [hnorm, henergy, ha2]
  rw [H]
  dsimp only [h]
  field_simp

/-- The source pointwise (SR) at its four spin matrices and standard weights, at every real
mass and every real terminal field and fluctuation where the blocked operator is nonsingular. -/
theorem exists_circle_towerCoarseOperator_chamberGamma_standard_sumRule (ρ : ℝ)
    (k N : ℕ) [NeZero N] (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m : ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (ζ : TowerFluct (Fin 3) L N k)
    (hF : IsUnit (towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6]
      ρ k N q αχ m A ζ).det) :
    ∃ u : CubicalCell (Fin 3 → ZMod (towerSize L N k)) (Fin 3) 1 → Circle,
      towerSeamLinkField L k N q αχ A ζ = (fun c ↦ (u c : ℂ)) ∧
      ∀ v : (Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2) → ℂ,
      let ψ := ((((L : ℝ) ^ k) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) •
        (meanFieldC (ZMod.torusCast (towerSize L N k)) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (towerBlockMap L k N)
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) ((L : ℝ) ^ k * m)
          (towerSeamLinkField L k N q αχ A ζ) (towerSitePhase L k N q αχ A ζ) *ᵥ v)
      let Φ := towerCoarseOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6]
        ρ k N q αχ m A ζ *ᵥ v
      (star v ⬝ᵥ Φ).re = (blockPenaltyCoeff (L : ℝ) k)⁻¹ * ∑ i, ‖Φ i‖ ^ 2 +
        (L : ℝ) ^ k * (m * (1 / 48 * ∑ i, ‖ψ i‖ ^ 2) + ρ / 2 * (1 / 48 *
          chamberEnergy (ZMod.torusCast (towerSize L N k)) u ![6, 6 * √2, 6 * √2, 6] ψ)) :=
  exists_circle_towerCoarseOperator_sumRule L chamberGamma
    (fun ν ↦ by
      rw [chamberGamma_eq_fromBlocks]
      exact (isHermitian_pauli ν).fromBlocks (by simp) (isHermitian_pauli ν).neg)
    ![6, 6 * √2, 6 * √2, 6] sum_smul_bondDirection_standard ρ k N q αχ m A ζ hF

end AbelianGauge

/-! ### Axiom guards -/

/-- info:
'AffineSignedPerm.chamberEnergy_smul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AffineSignedPerm.chamberEnergy_smul

/-- info:
'AbelianGauge.exists_circle_towerCoarseOperator_sumRule'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_circle_towerCoarseOperator_sumRule

/-- info:
'AbelianGauge.exists_circle_towerCoarseOperator_chamberGamma_standard_sumRule'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_circle_towerCoarseOperator_chamberGamma_standard_sumRule
