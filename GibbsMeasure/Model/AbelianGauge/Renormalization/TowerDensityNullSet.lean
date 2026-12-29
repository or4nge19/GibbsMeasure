/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerOperatorAnalytic
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerDensityAllMass
public import GibbsMeasure.Mathlib.Analysis.Analytic.NullZeroSet
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.BlockScalarPart

/-!
# The singular set of the blocked operator of the photon tower is null

QED3_supplement.tex l.5160-5166 (Proposition 6.2, proof, Step 1 (i)): "the objects `𝒟`, `ψ`,
`Φ` and `z` are defined off the null set `{det B = 0}`", and
`𝓕_{k*}(A'; Ψ) = C_det ∫ dmup det B exp(-⟨Ψ̄, 𝒟 Ψ⟩)` whatever the sign of the total mass. The
print's argument for the nullity is Theorem 5.16, proof, Step 6 (l.4569-4570): `det B` is real
analytic in `ζ` and does not vanish identically because `𝓕_{k*}(Ω; 0) ≠ 0`; by (K11) (l.3609: a
real analytic function on `ℝ^d` which does not vanish identically has a null zero set) it is
nonzero almost everywhere. This file formalises that argument:

* `AbelianGauge.constCoeff_val_towerJointDensity`: the scalar part of the joint fine Gaussian
  of the tower is `det B`, at every real mass, terminal field and fluctuation, with no
  invertibility;
* `AbelianGauge.ae_isUnit_det_towerBlockedOperator_towerFluctOfBasis`: THE NULL SINGULAR SET.
  At every depth, real mass, terminal field and radii, if `det B(A, E z₀) ≠ 0` at ONE point
  `z₀` of the coordinate space then `det B(A, E z)` is a unit for almost every `z` of the box:
  `det B` is real-analytic in `z` (`analyticOnNhd_det_towerBlockedOperator_towerFluctOfBasis`)
  and the zero set of a real-analytic function which is not identically zero is null for a
  product of measures without atoms (`AnalyticOnNhd.ae_restrict_pi_ne_zero`);
* `AbelianGauge.exists_det_towerBlockedOperator_ne_zero_of_constCoeff_ne_zero`: if the scalar
  part of the density of the tower is nonzero then `det B` is nonzero at some point;
* `AbelianGauge.ae_isUnit_det_towerBlockedOperator_of_constCoeff_ne_zero`,
  `AbelianGauge.towerDensity_eq_smul_setIntegral_towerBox_of_constCoeff_ne_zero`: for `L > 1`
  and `ρ ≥ 0`, at every real added mass (of either sign) and terminal field at which the scalar
  part `𝓕(A; 0)` of the density is nonzero, the singular set is null and THE PRINT'S FORM of the
  first identity of Step 1 (i) holds, with no hypothesis on `det B`.

At a real mass at which `det B` vanishes identically in `z` the print's form is not claimed;
the joint form `towerDensity_eq_smul_setIntegral_towerJointDensity` holds there.

## References

* QED3_supplement.tex: Proposition 6.2, proof, Step 1 (i) (l.5160-5174); Theorem 5.16, proof,
  Steps 4-6 (l.4536-4570); (K11) (l.3609).
-/

@[expose] public section

noncomputable section

open Matrix Finset MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm CubicalCell

namespace ExteriorAlgebra.WeightedEven

/-- **The scalar part of the block integral of a pure Gaussian** `exp(-⟨ψ̄, R ψ⟩)` is
`det (R + b Q̄ᵀ Q)`, for every matrix `R`: no invertibility is assumed. -/
theorem algebraMapInv_val_blockIntegral_exp_gaussianFormEven {κ μ : Type*} [Fintype κ]
    [LinearOrder κ] [Fintype μ] [LinearOrder μ] (R : Matrix κ κ ℂ) (Q Qb : Matrix μ κ ℂ) (b : ℂ)
    (φ φ' : μ → μ ×ₗ Fin 2 → ℂ) :
    algebraMapInv (val _ 1 (blockIntegral 1 1 Q Qb b φ φ'
      (NormedSpace.exp (gaussianFormEven 1 R)))) = (R + b • (Qbᵀ * Q)).det := by
  rw [val_blockIntegral_exp_gaussianFormEven, algebraMapInv_berezinPartial_exp_blockAction]

end ExteriorAlgebra.WeightedEven

namespace AbelianGauge

open Extraction

section NullSet

variable (L : ℕ) [NeZero L] {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ)
  (w : Fin 4 → ℝ) (ρ : ℝ)

/-- **The scalar part of the joint fine Gaussian of the tower is `det B`**, at every depth,
real lattice mass, terminal field and fluctuation: also where `det B = 0`. -/
theorem constCoeff_val_towerJointDensity (k N : ℕ) [NeZero N]
    [LinearOrder (((Fin 3 → ZMod (towerSize L N k)) × SignedPerm (Fin 3)) × s)]
    [LinearOrder ((Fin 3 → ZMod N) × s)] (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m : ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (ζ : TowerFluct (Fin 3) L N k) :
    constCoeff (WeightedEven.val _ 1 (towerJointDensity L γ w ρ k N q αχ m A ζ)) =
      (towerBlockedOperator L γ w ρ k N q αχ m A ζ).det := by
  rw [constCoeff_apply, repr_empty_eq_algebraMapInv, towerJointDensity,
    WeightedEven.algebraMapInv_val_blockIntegral_exp_gaussianFormEven, towerBlockedOperator_eq,
    Matrix.transpose_transpose]
  exact det_eq_det_of_decidableEq _ _ _

/-- **The singular set of the blocked operator of the tower is null** (QED3_supplement.tex
l.5161: "the null set `{det B = 0}`"; the print's argument is Theorem 5.16, proof, Step 6,
l.4569-4570, with (K11), l.3609, which this proof follows): at every depth, real lattice mass,
terminal field and radii, for every spin family, weights and `ρ`, if `det B(A, E z₀) ≠ 0` at one
point `z₀` of the coordinate space, then `det B(A, E z)` is a unit for almost every `z` of the
box, for the standard Gaussian measure of the basis coordinates. The hypothesis holds at every
positive lattice mass (`isUnit_det_towerBlockedOperator_and_towerCoarseOperator`), and wherever
the scalar part of the density of the tower is nonzero
(`exists_det_towerBlockedOperator_ne_zero_of_constCoeff_ne_zero`). -/
theorem ae_isUnit_det_towerBlockedOperator_towerFluctOfBasis {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (k N : ℕ) [NeZero N] (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m : ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (qb : Fin k → ℝ)
    {z₀ : TowerBasisIndex (Fin 3) L κb N k → ℝ}
    (h0 : (towerBlockedOperator L γ w ρ k N q αχ m A
      (fun i l ↦ towerFluctOfBasis (Fin 3) L bE k N z₀ ⟨i, l⟩)).det ≠ 0) :
    ∀ᵐ z ∂((Measure.pi fun _ ↦ gaussianReal 0 1).restrict
        (towerBox (Fin 3) L (κ := κb) k N qb)),
      IsUnit (towerBlockedOperator L γ w ρ k N q αχ m A
        (fun i l ↦ towerFluctOfBasis (Fin 3) L bE k N z ⟨i, l⟩)).det := by
  have hns : NullSingletonClass (gaussianReal 0 1) :=
    nullSingletonClass_gaussianReal one_ne_zero
  have h := ((analyticOnNhd_det_towerBlockedOperator_towerFluctOfBasis L γ w ρ bE k N q αχ m
    A).mono (Set.subset_univ _)).ae_restrict_pi_ne_zero
      (fun _ : TowerBasisIndex (Fin 3) L κb N k ↦ gaussianReal 0 1) (s := fun _ ↦ Set.univ)
      (fun _ ↦ isPreconnected_univ) (fun _ ↦ MeasurableSet.univ) (a := z₀)
      (Set.mem_univ_pi.2 fun _ ↦ Set.mem_univ _) h0
  rw [Set.pi_univ, Measure.restrict_univ] at h
  exact (ae_restrict_of_ae h).mono fun z hz ↦ isUnit_iff_ne_zero.2 hz

end NullSet

section PrintForm

variable (L : ℕ) [NeZero L] [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
  [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] {κb : Type*} [Fintype κb]
  (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (ρ q : ℝ)
  (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (μ : ℝ) (εv : ℂ)

/-- **A nonzero scalar part gives a nonvanishing point of `det B`** (QED3_supplement.tex
l.5162: the measures can be normalised "as `𝓕_{k*}(A'; 0) ≠ 0`"): for `L > 1` and `ρ ≥ 0`, at
every real added mass, if the scalar part of the density of the tower at the terminal field `A`
is nonzero, then `det B(A, E z) ≠ 0` at some `z`: the scalar part of the joint density is
`det B`, and the density is the constant of the mixture times its integral over the box. -/
theorem exists_det_towerBlockedOperator_ne_zero_of_constCoeff_ne_zero (hL : 1 < L)
    (hρ : 0 ≤ ρ) (m : ℝ) (j N : ℕ) [NeZero N] (qb : Fin (j + 1) → ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (hF : constCoeff (WeightedEven.val _ 1 (towerDensity L bE ρ q αχ μ εv m j N qb A)) ≠ 0) :
    ∃ z : TowerBasisIndex (Fin 3) L κb N (j + 1) → ℝ,
      (towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ
        (μ + m) A (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩)).det ≠ 0 := by
  by_contra hcon
  have hall : ∀ z : TowerBasisIndex (Fin 3) L κb N (j + 1) → ℝ,
      (towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ
        (μ + m) A (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩)).det = 0 := fun z ↦
    Classical.byContradiction fun h ↦ hcon ⟨z, h⟩
  refine hF ?_
  rw [towerDensity_eq_smul_setIntegral_towerJointDensity L bE ρ q αχ μ εv hL hρ m j N qb A,
    map_smul, map_smul, smul_eq_mul]
  refine mul_eq_zero_of_right _ ?_
  by_cases hint : Integrable (fun z : TowerBasisIndex (Fin 3) L κb N (j + 1) → ℝ ↦
      towerJointDensity L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ (μ + m) A
        (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩))
      ((Measure.pi fun _ ↦ gaussianReal 0 1).restrict
        (towerBox (Fin 3) L (κ := κb) (j + 1) N qb))
  · rw [apply_val_integral constCoeff hint]
    simp only [constCoeff_val_towerJointDensity, hall, integral_zero]
  · rw [integral_undef hint, map_zero, map_zero]

/-- **The singular set is null wherever the scalar part of the density is nonzero**
(QED3_supplement.tex l.5161-5162): for `L > 1` and `ρ ≥ 0`, at every real added mass and
terminal field at which `𝓕(A; 0) ≠ 0`, `det B(A, E z)` at the lattice mass `μ + m` is a unit for
almost every `z` of the box. -/
theorem ae_isUnit_det_towerBlockedOperator_of_constCoeff_ne_zero (hL : 1 < L) (hρ : 0 ≤ ρ)
    (m : ℝ) (j N : ℕ) [NeZero N] (qb : Fin (j + 1) → ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (hF : constCoeff (WeightedEven.val _ 1 (towerDensity L bE ρ q αχ μ εv m j N qb A)) ≠ 0) :
    ∀ᵐ z ∂((Measure.pi fun _ ↦ gaussianReal 0 1).restrict
        (towerBox (Fin 3) L (κ := κb) (j + 1) N qb)),
      IsUnit (towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ
        (μ + m) A (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩)).det :=
  (exists_det_towerBlockedOperator_ne_zero_of_constCoeff_ne_zero L bE ρ q αχ μ εv hL hρ m j N
    qb A hF).elim fun _ hz ↦
    ae_isUnit_det_towerBlockedOperator_towerFluctOfBasis L chamberGamma ![6, 6 * √2, 6 * √2, 6]
      ρ bE (j + 1) N q αχ (μ + m) A qb hz

/-- **The print's form of the mixture at every real added mass at which the scalar part of the
density is nonzero** (QED3_supplement.tex l.5158-5166, Proposition 6.2, Step 1 (i), the first
identity, `𝓕(A; Ψ) = C ∫ dmup det B exp(-⟨Ψ̄, 𝒟 Ψ⟩)`): for `L > 1` and `ρ ≥ 0`, at every
reference mass, vacuum energy, real added mass `m` of either sign, depth, side, radii and
terminal field `A` with `𝓕(A; 0) ≠ 0`, with the constant of
`towerDensity_eq_smul_setIntegral_towerBox` and NO hypothesis on `det B`. The integrand is the
print's with the totalised inverse: it is `0` on the null set `{det B = 0}`. The print's
hypothesis `𝓕_{k*}(A'; 0) ≠ 0` is a premise here; on the tuned construction it is a theorem
(`TowerDensityTunedPrintForm`). -/
theorem towerDensity_eq_smul_setIntegral_towerBox_of_constCoeff_ne_zero (hL : 1 < L)
    (hρ : 0 ≤ ρ) (m : ℝ) (j N : ℕ) [NeZero N] (qb : Fin (j + 1) → ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (hF : constCoeff (WeightedEven.val _ 1 (towerDensity L bE ρ q αχ μ εv m j N qb A)) ≠ 0) :
    towerDensity L bE ρ q αχ μ εv m j N qb A =
      (Complex.exp (-(εv * ((towerSize L N (j + 1) : ℕ) : ℂ) ^ 3)) *
         (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (towerSize L N (j + 1))) chamberGamma
           ![6, 6 * √2, 6 * √2, 6] ρ
           (linkPhaseC q (chamberSeamField (towerSize L N (j + 1)) αχ)) i + (μ : ℂ) • 1).det⁻¹ /
        (((blockPenaltyCoeff (L : ℝ) (j + 1) : ℝ) : ℂ) ^
            Fintype.card ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) *
          (L : ℂ) ^ ((j + 1) * Fintype.card
            (((Fin 3 → ZMod (towerSize L N (j + 1))) × SignedPerm (Fin 3)) ×
              (Fin 2 ⊕ Fin 2))))) •
        ∫ z in towerBox (Fin 3) L (κ := κb) (j + 1) N qb,
          (towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (j + 1) N q αχ (μ + m) A
              (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩)).det •
            NormedSpace.exp (WeightedEven.gaussianFormEven 1 (towerCoarseOperator L
              chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ (μ + m) A
              (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩)))
          ∂(Measure.pi fun _ ↦ gaussianReal 0 1) :=
  towerDensity_eq_smul_setIntegral_towerBox_of_ae_isUnit L bE ρ q αχ μ εv hL hρ m j N qb A
    (ae_isUnit_det_towerBlockedOperator_of_constCoeff_ne_zero L bE ρ q αχ μ εv hL hρ m j N qb A
      hF)

end PrintForm

/-- WITNESS (the hypothesis of the null singular set): at a positive lattice mass `m`, for
`ρ ≥ 0` and `L > 1`, `det B` does not vanish at the origin of the coordinates, at every
terminal field, so the null-set theorem applies there. -/
example (L : ℕ) [NeZero L] {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L)) {ρ : ℝ} (hρ : 0 ≤ ρ) (hL : 1 < L)
    (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) {m : ℝ} (hm : 0 < m) (j N : ℕ) [NeZero N]
    (qb : Fin (j + 1) → ℝ) (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) :
    ∀ᵐ z ∂((Measure.pi fun _ ↦ gaussianReal 0 1).restrict
        (towerBox (Fin 3) L (κ := κ) (j + 1) N qb)),
      IsUnit (towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ m A
        (fun i l ↦ towerFluctOfBasis (Fin 3) L b (j + 1) N z ⟨i, l⟩)).det :=
  ae_isUnit_det_towerBlockedOperator_towerFluctOfBasis L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
    b (j + 1) N q αχ m A qb (z₀ := 0)
    (isUnit_det_towerBlockedOperator_and_towerCoarseOperator_chamberGamma_standard L hρ hL
      (k := j + 1) (Nat.succ_le_succ (Nat.zero_le j)) N q αχ hm A _).1.ne_zero

end AbelianGauge

/-! ### Axiom guards -/

/-- info:
'ExteriorAlgebra.WeightedEven.algebraMapInv_val_blockIntegral_exp_gaussianFormEven'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ExteriorAlgebra.WeightedEven.algebraMapInv_val_blockIntegral_exp_gaussianFormEven

/-- info:
'AbelianGauge.constCoeff_val_towerJointDensity'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.constCoeff_val_towerJointDensity

/-- info:
'AbelianGauge.ae_isUnit_det_towerBlockedOperator_towerFluctOfBasis'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.ae_isUnit_det_towerBlockedOperator_towerFluctOfBasis

/-- info:
'AbelianGauge.exists_det_towerBlockedOperator_ne_zero_of_constCoeff_ne_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_det_towerBlockedOperator_ne_zero_of_constCoeff_ne_zero

/-- info:
'AbelianGauge.ae_isUnit_det_towerBlockedOperator_of_constCoeff_ne_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.ae_isUnit_det_towerBlockedOperator_of_constCoeff_ne_zero

/-- info:
'AbelianGauge.towerDensity_eq_smul_setIntegral_towerBox_of_constCoeff_ne_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.towerDensity_eq_smul_setIntegral_towerBox_of_constCoeff_ne_zero
