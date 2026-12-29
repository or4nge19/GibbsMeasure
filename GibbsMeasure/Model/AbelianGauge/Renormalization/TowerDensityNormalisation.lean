/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerDensityNullSet
public import GibbsMeasure.Model.AbelianGauge.Renormalization.BlockedDeterminantAllMass
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerDensityBerezin

/-!
# The weight `det B` of the photon tower can be normalised

QED3_supplement.tex l.5144, l.5160-5162 (Proposition 6.2, proof, Step 1): `𝖯^{A'}` is "the
measure proportional to `det B mup`"; "One has `det B ≥ 0`"; "Both measures can be normalised,
as `𝓕_{k*}(A'; 0) ≠ 0` and `Y_*(A') > 0`". This file proves the statements on the FIRST measure,
whatever the sign of the total mass:

* `AbelianGauge.det_towerBlockedOperator_chamberGamma_standard_nonneg`: `det B ≥ 0` at the
  chamber spin matrices and the standard weights, at every real mass, terminal field and
  fluctuation;
* `AbelianGauge.constCoeff_val_towerDensity_eq_mul_setIntegral_det`: at EVERY real added mass
  the scalar part of the density of the tower is the constant of the mixture times the total
  weight `∫_{Box} det B`, with no premise;
* `AbelianGauge.det_towerCoarseOperator_chamberGamma_standard_nonneg`: `det 𝒟 ≥ 0` at every
  real mass at which `det B` is a unit;
* `AbelianGauge.exists_pos_setIntegral_det_towerBlockedOperator_eq`: there, the total weight
  `∫_{Box} det B` is a positive real number: the measure `det B mup` is finite, nonzero and
  nonnegative, so it has a normalisation `𝖯^{A'}`.

The second measure (proportional to `det 𝒟_0 mup`, with `Y_*(A') > 0`), the weighted
integrability of the inverse-dependent objects and the estimates (ii) are not here.

## References

* QED3_supplement.tex: Proposition 6.2, proof, Step 1 (l.5139-5166).
-/

@[expose] public section

noncomputable section

open Matrix Finset MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm CubicalCell
open scoped ComplexOrder

namespace AbelianGauge

open Extraction

/-- **`det B ≥ 0` at every real mass** (QED3_supplement.tex l.5160), at the chamber spin
matrices and the standard weights: at every depth, terminal field and fluctuation. -/
theorem det_towerBlockedOperator_chamberGamma_standard_nonneg (L : ℕ) [NeZero L] (ρ : ℝ)
    (k N : ℕ) [NeZero N] (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m : ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (ζ : TowerFluct (Fin 3) L N k) :
    0 ≤ (towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ k N q αχ m A ζ).det :=
  det_towerBlockedOperator_nonneg L isHermitian_pauli ![6, 6 * √2, 6 * √2, 6]
    sum_smul_bondDirection_standard ρ k N q αχ m A ζ

/-- **`det 𝒟 ≥ 0` at every real mass at which `det B` is a unit** (QED3_supplement.tex l.5163,
"Moreover `det 𝒟 ≥ 0`"), at the chamber spin matrices and the standard weights, for `L > 1`:
`det B det 𝒟 = b_k^n det (L^k 𝒟_0)` with `det B > 0`, `b_k > 0` and `det 𝒟_0 ≥ 0`. Off the set
`{det B = 0}` the print's `𝒟` is this operator. -/
theorem det_towerCoarseOperator_chamberGamma_standard_nonneg (L : ℕ) [NeZero L] (hL : 1 < L)
    (ρ : ℝ) (k N : ℕ) [NeZero N] (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m : ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (ζ : TowerFluct (Fin 3) L N k)
    (hB : IsUnit (towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ k N q αχ m A
      ζ).det) :
    0 ≤ (towerCoarseOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ k N q αχ m A ζ).det := by
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  have hb : 0 ≤ blockPenaltyCoeff (L : ℝ) k := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · have h0 : blockPenaltyCoeff (L : ℝ) k = 0 := by
        rw [hk, blockPenaltyCoeff, pow_zero, sub_self, div_zero]
      exact h0.ge
    · exact (sub_pos.2 (inv_lt_one_of_one_lt₀ hL1)).le.trans (sub_le_blockPenaltyCoeff hL1 hk)
  have hid := det_towerBlockedOperator_mul_det_towerCoarseOperator L chamberGamma
    ![6, 6 * √2, 6 * √2, 6] ρ k N q αχ m A ζ hB
  have hN : 0 ≤ ((blockPenaltyCoeff (L : ℝ) k : ℝ) : ℂ) ^
      Fintype.card ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) *
      ((L : ℂ) ^ k • (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (towerSize L N k))
        chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (towerSeamLinkField L k N q αχ A ζ) i +
          (m : ℂ) • 1)).det := by
    rw [Matrix.det_smul]
    exact mul_nonneg (pow_nonneg (Complex.zero_le_real.2 hb) _)
      (mul_nonneg (pow_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℂ) L) _) _)
        (det_towerFineOperator_chamberGamma_standard_nonneg L ρ k N q αχ m A ζ))
  rw [← hid] at hN
  have hBnn := det_towerBlockedOperator_chamberGamma_standard_nonneg L ρ k N q αχ m A ζ
  obtain ⟨x, hx⟩ : ∃ x : ℂ, x =
      (towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ k N q αχ m A ζ).det :=
    ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℂ, y =
      (towerCoarseOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ k N q αχ m A ζ).det :=
    ⟨_, rfl⟩
  rw [← hx] at hB hBnn hN
  rw [← hy] at hN ⊢
  have hxre : x = ((x.re : ℝ) : ℂ) :=
    Complex.ext (Complex.ofReal_re _).symm
      ((Complex.nonneg_iff.1 hBnn).2.symm.trans (Complex.ofReal_im _).symm)
  have hxpos : 0 < x.re := lt_of_le_of_ne (Complex.nonneg_iff.1 hBnn).1 fun h ↦
    hB.ne_zero (by rw [hxre, ← h, Complex.ofReal_zero])
  have hNre : x * y = (((x * y).re : ℝ) : ℂ) :=
    Complex.ext (Complex.ofReal_re _).symm
      ((Complex.nonneg_iff.1 hN).2.symm.trans (Complex.ofReal_im _).symm)
  have hy' : y = (((x * y).re / x.re : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, ← hNre, ← hxre, mul_div_cancel_left₀ _ hB.ne_zero]
  rw [hy']
  exact Complex.zero_le_real.2 (div_nonneg (Complex.nonneg_iff.1 hN).1 hxpos.le)

section Normalisation

variable (L : ℕ) [NeZero L] [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
  [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] {κb : Type*} [Fintype κb]
  (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (ρ q : ℝ)
  (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (μ : ℝ) (εv : ℂ)

/-- **The scalar part of the density of the tower is the constant of the mixture times the
total weight** `∫_{Box} det B` (QED3_supplement.tex l.5162-5165 at `Ψ = 0`): for `L > 1` and
`ρ ≥ 0`, at EVERY real added mass and terminal field, with no premise on the scalar part, on
`det B` or on integrability (the joint density is continuous on the compact box). -/
theorem constCoeff_val_towerDensity_eq_mul_setIntegral_det (hL : 1 < L) (hρ : 0 ≤ ρ)
    (m : ℝ) (j N : ℕ) [NeZero N] (qb : Fin (j + 1) → ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) :
    constCoeff (WeightedEven.val _ 1 (towerDensity L bE ρ q αχ μ εv m j N qb A)) =
      (Complex.exp (-(εv * ((towerSize L N (j + 1) : ℕ) : ℂ) ^ 3)) *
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
          (μ + m) A (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩)).det
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1) := by
  have hint : IntegrableOn (fun z : TowerBasisIndex (Fin 3) L κb N (j + 1) → ℝ ↦
      towerJointDensity L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ (μ + m) A
        (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩))
      (towerBox (Fin 3) L (κ := κb) (j + 1) N qb)
      (Measure.pi fun _ : TowerBasisIndex (Fin 3) L κb N (j + 1) ↦ gaussianReal 0 1) :=
    (continuous_towerJointDensity_towerFluctOfBasis L bE ρ q αχ μ hL hρ m j N
      A).continuousOn.integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  rw [towerDensity_eq_smul_setIntegral_towerJointDensity L bE ρ q αχ μ εv hL hρ m j N qb A,
    map_smul, map_smul, smul_eq_mul, apply_val_integral constCoeff hint]
  simp only [constCoeff_val_towerJointDensity]

/-- **The total weight `∫_{Box} det B` is a positive real number** (QED3_supplement.tex
l.5144, l.5160-5162: the measure proportional to `det B mup` "can be normalised, as
`𝓕_{k*}(A'; 0) ≠ 0`"): for `L > 1` and `ρ ≥ 0`, at every real added mass and terminal field at
which the scalar part of the density of the tower is nonzero. With `det B ≥ 0`
(`det_towerBlockedOperator_chamberGamma_standard_nonneg`) the measure `det B mup` is finite,
nonnegative and nonzero. -/
theorem exists_pos_setIntegral_det_towerBlockedOperator_eq (hL : 1 < L) (hρ : 0 ≤ ρ)
    (m : ℝ) (j N : ℕ) [NeZero N] (qb : Fin (j + 1) → ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (hF : constCoeff (WeightedEven.val _ 1 (towerDensity L bE ρ q αχ μ εv m j N qb A)) ≠ 0) :
    ∃ Z : ℝ, 0 < Z ∧
      ∫ z in towerBox (Fin 3) L (κ := κb) (j + 1) N qb,
        (towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ
          (μ + m) A (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩)).det
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1) = (Z : ℂ) := by
  have hre : ∀ z : TowerBasisIndex (Fin 3) L κb N (j + 1) → ℝ,
      (towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ
          (μ + m) A (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩)).det =
        (((towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ
          (μ + m) A
          (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩)).det.re : ℝ) : ℂ) :=
    fun z ↦
    Complex.ext (Complex.ofReal_re _).symm
      ((Complex.nonneg_iff.1 (det_towerBlockedOperator_chamberGamma_standard_nonneg L ρ (j + 1)
        N q αχ (μ + m) A _)).2.symm.trans (Complex.ofReal_im _).symm)
  have heq : ∫ z in towerBox (Fin 3) L (κ := κb) (j + 1) N qb,
        (towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ
          (μ + m) A (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩)).det
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1) =
      ((∫ z in towerBox (Fin 3) L (κ := κb) (j + 1) N qb,
        (towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ
          (μ + m) A (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩)).det.re
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1) : ℝ) : ℂ) :=
    (integral_congr_ae (Filter.Eventually.of_forall hre)).trans integral_complex_ofReal
  have h0 : 0 ≤ ∫ z in towerBox (Fin 3) L (κ := κb) (j + 1) N qb,
      (towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ
          (μ + m) A (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩)).det.re
      ∂(Measure.pi fun _ ↦ gaussianReal 0 1) :=
    integral_nonneg fun z ↦ (Complex.nonneg_iff.1
      (det_towerBlockedOperator_chamberGamma_standard_nonneg L ρ (j + 1) N q αχ (μ + m) A _)).1
  refine ⟨_, lt_of_le_of_ne h0 fun h ↦ hF ?_, heq⟩
  rw [constCoeff_val_towerDensity_eq_mul_setIntegral_det L bE ρ q αχ μ εv hL hρ m j N qb A,
    heq, ← h, Complex.ofReal_zero, mul_zero]

end Normalisation

end AbelianGauge

/-! ### Axiom guards -/

/-- info:
'AbelianGauge.det_towerBlockedOperator_chamberGamma_standard_nonneg'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.det_towerBlockedOperator_chamberGamma_standard_nonneg

/-- info:
'AbelianGauge.constCoeff_val_towerDensity_eq_mul_setIntegral_det'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.constCoeff_val_towerDensity_eq_mul_setIntegral_det

/-- info:
'AbelianGauge.exists_pos_setIntegral_det_towerBlockedOperator_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_pos_setIntegral_det_towerBlockedOperator_eq

/-- info:
'AbelianGauge.det_towerCoarseOperator_chamberGamma_standard_nonneg'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.det_towerCoarseOperator_chamberGamma_standard_nonneg
