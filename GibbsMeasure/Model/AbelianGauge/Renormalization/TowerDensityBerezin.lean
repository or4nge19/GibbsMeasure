/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerDensityAllMass
public import GibbsMeasure.Model.AbelianGauge.Renormalization.BlockedDeterminantAllMass
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberRealInverses

/-!
# The Berezin integral of the density of the photon tower at every real mass

QED3_supplement.tex l.5144-5174 (Proposition 6.2, proof, Step 1 (i)): the second measure is
"proportional to `det 𝒟_0 mup`"; `y_0(Ă) = e^{-ε^v n³} det(D_Ă + 𝝁) / det(D_0 + m η)`,
"integrating the density [...] at level zero gives this same function" (l.5172); `C_det > 0`
(l.5163); the total weight of the second measure is `Y_*(A')` (l.5270: "the integral of `w_N`
against the fluctuation boxes is `Y_*`"). This file proves, whatever the sign of the total mass:

* `AffineSignedPerm.det_sum_bondDifferenceC_add_smul_one_nonneg`,
  `AbelianGauge.det_towerFineOperator_chamberGamma_standard_nonneg`,
  `AbelianGauge.det_seamFineOperator_chamberGamma_standard_nonneg`: `det 𝒟_0 ≥ 0` at every real
  mass (the blocked determinant at the penalty `0`);
* `AbelianGauge.continuous_towerJointDensity_towerFluctOfBasis`: the joint fine Gaussian of the
  tower is continuous in the basis coordinates at every real added mass (its polynomial
  coefficients in the mass are continuous), hence integrable on the box;
* `AbelianGauge.berezin_val_towerJointDensity`: its Berezin integral is
  `b_k^n det (L^k 𝒟_0)`, with no invertibility;
* `AbelianGauge.berezin_val_towerDensity_eq_mul_setIntegral_det_fineOperator`: for `L > 1` and
  `ρ ≥ 0`, at EVERY real added mass, `∫ dΨ 𝓕(A) = e^{-ε^v T³} det(D_0(A_χ) + μ)⁻¹
  ∫_{Box} det 𝒟_0`; `AbelianGauge.berezin_val_towerDensity_eq_mul_setIntegral_det` and
  `AbelianGauge.berezin_val_towerDensity_eq_mul_towerFineDensity_of_mixture` (the two statements
  of the cross-check at a positive lattice mass) are its corollaries, stated here;
* `AbelianGauge.berezin_val_towerDensity_eq_mul_towerFineDensity_of_real`: at every real added
  mass `∫ dΨ 𝓕(A) = (det 𝒟_M[1] / det 𝒟_M[A_χ]) Y(A)`, `Y` the iterated box density of the fine
  weight (`towerFineDensity`);
* `AbelianGauge.exists_pos_exp_mul_inv_det_seamFineOperator_eq`,
  `AbelianGauge.exists_pos_mixtureConstant_eq`: for a real vacuum energy and a positive
  reference mass the constant of the mixture is a positive real number (`C_det > 0`);
* `AbelianGauge.berezin_val_towerDensity_nonneg`: then `∫ dΨ 𝓕(A) ≥ 0` at every real added
  mass;
* `AbelianGauge.exists_pos_setIntegral_det_towerFineOperator_eq`: where `∫ dΨ 𝓕(A) ≠ 0` the
  total weight `∫_{Box} det 𝒟_0` of the second measure is a positive real number.

The nonvanishing of `∫ dΨ 𝓕(A)` (the print's `Y_*(A') > 0`, l.5162) is not proved here: at the
stop of the tuned trajectory it is `TowerDensityTunedTerminal`.

## References

* QED3_supplement.tex: Proposition 6.2, proof, Step 1 (l.5139-5184); Theorem 5.16, proof, Steps
  4-6 (l.4536-4570).
-/

@[expose] public section

noncomputable section

open Matrix Finset MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm CubicalCell
open scoped ComplexOrder

namespace AffineSignedPerm

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **The determinant of the massive fine operator is nonnegative at every real mass**: for a
Hermitian family `σ`, balanced weights and a Circle-valued link field, at the doubled family
`diag(σ, -σ)`. It is the blocked determinant at the penalty `0`. -/
theorem det_sum_bondDifferenceC_add_smul_one_nonneg {σ : Fin (n + 1) → Matrix s s ℂ}
    (hσ : ∀ μ, (σ μ).IsHermitian) (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0) (μ : ℝ)
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle) :
    0 ≤ (∑ i, bondDifferenceC p (fun ν ↦ fromBlocks (σ ν) 0 0 (-σ ν)) w ρ
      (fun l ↦ (u l : ℂ)) i + (μ : ℂ) • 1).det := by
  have h := det_blockedOperatorC_nonneg_of_circle p w ρ hσ hwb (id : X → X) one_pos 0 μ u 1
    (fun _ ↦ by simp)
  have e : blockedOperatorC p (fun ν ↦ fromBlocks (σ ν) 0 0 (-σ ν)) w ρ (id : X → X) 1 0 μ
      (fun l ↦ (u l : ℂ)) 1 =
      ∑ i, bondDifferenceC p (fun ν ↦ fromBlocks (σ ν) 0 0 (-σ ν)) w ρ (fun l ↦ (u l : ℂ)) i +
        (μ : ℂ) • 1 := by
    simp only [blockedOperatorC, ChamberDirac.terminalFineMaps, Complex.ofReal_one, inv_one,
      one_smul, Complex.ofReal_zero, zero_smul, add_zero]
  rwa [e] at h

end AffineSignedPerm

namespace AbelianGauge

open Extraction

/-- **`det 𝒟_0 ≥ 0` at every real mass** (QED3_supplement.tex l.5144, l.5173): the determinant
of the massive fine operator at the fine link field of the tower, at the chamber spin matrices
and the standard weights, at every depth, terminal field and fluctuation. -/
theorem det_towerFineOperator_chamberGamma_standard_nonneg (L : ℕ) [NeZero L] (ρ : ℝ)
    (k N : ℕ) [NeZero N] (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m : ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (ζ : TowerFluct (Fin 3) L N k) :
    0 ≤ (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (towerSize L N k)) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (towerSeamLinkField L k N q αχ A ζ) i + (m : ℂ) • 1).det := by
  obtain ⟨u, hu⟩ := exists_circle_towerSeamLinkField L k N q αχ A ζ
  rw [hu]
  exact det_sum_bondDifferenceC_add_smul_one_nonneg (ZMod.torusCast (towerSize L N k))
    ![6, 6 * √2, 6 * √2, 6] ρ isHermitian_pauli sum_smul_bondDirection_standard m u

/-- **The reference determinant is nonnegative at every real mass**: the determinant of the
massive fine operator at the seam field of the boundary character. -/
theorem det_seamFineOperator_chamberGamma_standard_nonneg (L : ℕ) [NeZero L] (ρ : ℝ)
    (k N : ℕ) [NeZero N] (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (μ : ℝ) :
    0 ≤ (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (towerSize L N k)) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q (chamberSeamField (towerSize L N k) αχ)) i +
        (μ : ℂ) • 1).det := by
  have h := linkPhaseC_ofReal_eq_circle (T := towerSize L N k) q
    (fun l ↦ CubicalCochain.seam (n := fun _ ↦ towerSize L N k) αχ
      (LatticeLink.equivCubicalCell l))
  rw [show linkPhaseC q (chamberSeamField (towerSize L N k) αχ) = _ from h]
  exact det_sum_bondDifferenceC_add_smul_one_nonneg (ZMod.torusCast (towerSize L N k))
    ![6, 6 * √2, 6 * √2, 6] ρ isHermitian_pauli sum_smul_bondDirection_standard μ _

section Joint

variable (L : ℕ) [NeZero L] {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ)
  (w : Fin 4 → ℝ) (ρ : ℝ)

/-- **The Berezin integral of the joint fine Gaussian of the tower** is
`b_k^n det (L^k (∑ᵢ Δᵢ + m))`, `n` the number of coarse modes, at every depth, real lattice
mass, terminal field and fluctuation: no invertibility is assumed (the block marginal). The
coarse generators of `towerJointDensity` and of `berezin_val_blockIntegral` are `Pi.single`
at two decidable equalities of the coarse index (the product instance here, the instance of
the linear order there), equal as propositions only; the proof compares them by congruence. -/
theorem berezin_val_towerJointDensity (k N : ℕ) [NeZero N]
    [LinearOrder (((Fin 3 → ZMod (towerSize L N k)) × SignedPerm (Fin 3)) × s)]
    [LinearOrder ((Fin 3 → ZMod N) × s)] (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m : ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (ζ : TowerFluct (Fin 3) L N k) :
    berezin (Pi.basisFun ℂ (((Fin 3 → ZMod N) × s) ×ₗ Fin 2))
        (WeightedEven.val _ 1 (towerJointDensity L γ w ρ k N q αχ m A ζ)) =
      ((blockPenaltyCoeff (L : ℝ) k : ℝ) : ℂ) ^ Fintype.card ((Fin 3 → ZMod N) × s) *
        ((L : ℂ) ^ k • (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (towerSize L N k)) γ w ρ
          (towerSeamLinkField L k N q αχ A ζ) i + (m : ℂ) • 1)).det := by
  have h := berezin_val_smul_exp_gaussianFormEven 1 ((L : ℂ) ^ k •
    (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (towerSize L N k)) γ w ρ
      (towerSeamLinkField L k N q αχ A ζ) i + (m : ℂ) • 1))
  rw [one_smul, one_mul] at h
  rw [towerJointDensity]
  refine Eq.trans ?_ ((WeightedEven.berezin_val_blockIntegral 1 1
    (blockAverageUnits (s := s)
      (fun v : (Fin 3 → ZMod (towerSize L N k)) × SignedPerm (Fin 3) ↦ towerBlockMap L k N v.1)
      (fun v ↦ towerSitePhase L k N q αχ A ζ v.1))
    (blockLiftUnits (s := s)
      (fun v : (Fin 3 → ZMod (towerSize L N k)) × SignedPerm (Fin 3) ↦ towerBlockMap L k N v.1)
      (fun v ↦ towerSitePhase L k N q αχ A ζ v.1))ᵀ
    ((blockPenaltyCoeff L k : ℝ) : ℂ)
    (NormedSpace.exp (WeightedEven.gaussianFormEven 1 ((L : ℂ) ^ k •
      (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (towerSize L N k)) γ w ρ
        (towerSeamLinkField L k N q αχ A ζ) i + (m : ℂ) • 1))))).trans (by rw [h]))
  congr!

end Joint

section Berezin

variable (L : ℕ) [NeZero L] [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
  [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] {κb : Type*} [Fintype κb]
  (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (ρ q : ℝ)
  (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (μ : ℝ)

/-- **The joint fine Gaussian of the tower is continuous in the basis coordinates at every real
added mass**: for `L > 1` and `ρ ≥ 0`, at every reference mass, terminal field and depth. It is
a polynomial in the added mass whose coefficients are fixed combinations of its values at
finitely many positive lattice masses, where it is `det B exp(-⟨Ψ̄, 𝒟 Ψ⟩)` and continuous. -/
theorem continuous_towerJointDensity_towerFluctOfBasis (hL : 1 < L) (hρ : 0 ≤ ρ) (m : ℝ)
    (j N : ℕ) [NeZero N] (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) :
    Continuous fun z : TowerBasisIndex (Fin 3) L κb N (j + 1) → ℝ ↦
      towerJointDensity L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ (μ + m) A
        (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩) := by
  have hγ : ∀ ν, (chamberGamma ν).IsHermitian := fun ν ↦
    (isHermitian_pauli ν).fromBlocks (by simp) (isHermitian_pauli ν).neg
  obtain ⟨d₂, hd₂⟩ := exists_polynomialModule_eval_towerJointDensity L chamberGamma
    ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ μ
  choose pJ hpJ0 hpJ using fun z : TowerBasisIndex (Fin 3) L κb N (j + 1) → ℝ ↦
    hd₂ A (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩)
  have hpos (i : ℕ) : 0 < μ + (|μ| + 1 + (i : ℝ)) := by
    have h1 := neg_abs_le μ
    have h2 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
    linarith
  have ht : Function.Injective fun i : Fin d₂ ↦ (((|μ| + 1 + ((i : ℕ) : ℝ) : ℝ)) : ℂ) :=
    fun i i' h ↦ by
      have h' : |μ| + 1 + ((i : ℕ) : ℝ) = |μ| + 1 + ((i' : ℕ) : ℝ) := Complex.ofReal_injective h
      exact Fin.ext (by exact_mod_cast add_left_cancel h')
  have hJ (i : ℕ) (z : TowerBasisIndex (Fin 3) L κb N (j + 1) → ℝ) :
      towerJointDensity L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ
          (μ + (|μ| + 1 + (i : ℝ))) A
          (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩) =
        (towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ
            (μ + (|μ| + 1 + (i : ℝ))) A
            (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩)).det •
          NormedSpace.exp (WeightedEven.gaussianFormEven 1 (towerCoarseOperator L chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ (μ + (|μ| + 1 + (i : ℝ))) A
            (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩))) :=
    towerJointDensity_eq_det_smul_exp L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ _ A
      _ (isUnit_det_towerBlockedOperator_and_towerCoarseOperator_chamberGamma_standard L hρ hL
        (k := j + 1) (by omega) N q αχ (hpos i) A _).1
  have hc (i : Fin d₂) : ContinuousOn (fun z ↦ PolynomialModule.eval
      (((|μ| + 1 + ((i : ℕ) : ℝ) : ℝ)) : ℂ) (pJ z)) Set.univ := by
    refine ((continuous_det_smul_exp_gaussianFormEven_towerCoarseOperator_towerFluctOfBasis L
      chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ bE hγ (fun i ↦ (standardWeights_pos i).le)
      sum_smul_bondDirection_standard hρ hL (k := j + 1) (by omega) N q αχ (hpos i)).comp
      (continuous_const.prodMk continuous_id :
        Continuous fun z : TowerBasisIndex (Fin 3) L κb N (j + 1) → ℝ ↦ (A, z))).continuousOn.congr
      fun z _ ↦ ?_
    exact (hpJ z _).symm.trans (hJ i z)
  have hfun : (fun z : TowerBasisIndex (Fin 3) L κb N (j + 1) → ℝ ↦
      towerJointDensity L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ (μ + m) A
        (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩)) =
      fun z ↦ ∑ n : Fin d₂, (m : ℂ) ^ (n : ℕ) • (pJ z).coeff n :=
    funext fun z ↦ (hpJ z m).trans (PolynomialModule.eval_eq_sum_fin (hpJ0 z) _)
  rw [hfun]
  exact continuousOn_univ.1 (continuousOn_finsetSum _ fun n _ ↦
    (show ContinuousOn (fun z ↦ (m : ℂ) ^ (n : ℕ) • (pJ z).coeff n) Set.univ from
      (PolynomialModule.continuousOn_coeff ht hpJ0 hc n).const_smul ((m : ℂ) ^ (n : ℕ))))

variable (εv : ℂ)

/-- **The Berezin integral of the density of the tower at every real added mass**
(QED3_supplement.tex l.5165-5174: `y_0 = e^{-ε^v n³} det(D_Ă + 𝝁) / det(D_0 + m η)` and
"integrating the density [...] gives this same function"): for `L > 1` and `ρ ≥ 0`, at every
reference mass, vacuum energy, real added mass `m` of either sign, depth, radii and terminal
field, `∫ dΨ 𝓕_{j+1}(A) = e^{-ε^v T³} det(D_0(A_χ) + μ)⁻¹ ∫_{Box} det 𝒟_0(A, E z) dμ_I(z)`,
`𝒟_0 = Σ Δ + μ + m` at the fine link field of the tower. No hypothesis on the mass or on
`det B`. -/
theorem berezin_val_towerDensity_eq_mul_setIntegral_det_fineOperator (hL : 1 < L) (hρ : 0 ≤ ρ)
    (m : ℝ) (j N : ℕ) [NeZero N] (qb : Fin (j + 1) → ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) :
    berezin (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
        (WeightedEven.val _ 1 (towerDensity L bE ρ q αχ μ εv m j N qb A)) =
      (Complex.exp (-(εv * ((towerSize L N (j + 1) : ℕ) : ℂ) ^ 3)) *
        (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (towerSize L N (j + 1))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ
          (linkPhaseC q (chamberSeamField (towerSize L N (j + 1)) αχ)) i + (μ : ℂ) • 1).det⁻¹) *
      ∫ z in towerBox (Fin 3) L (κ := κb) (j + 1) N qb,
        (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (towerSize L N (j + 1))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (towerSeamLinkField L (j + 1) N q αχ A
            (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩)) i +
          ((μ + m : ℝ) : ℂ) • 1).det
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1) := by
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  have hb : ((blockPenaltyCoeff (L : ℝ) (j + 1) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (lt_of_lt_of_le (sub_pos.2 (inv_lt_one_of_one_lt₀ hL1))
      (sub_le_blockPenaltyCoeff hL1 (k := j + 1) (Nat.succ_le_succ (Nat.zero_le j)))).ne'
  have hLc : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have hK : IsCompact (towerBox (Fin 3) L (κ := κb) (j + 1) N qb) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hint : IntegrableOn (fun z : TowerBasisIndex (Fin 3) L κb N (j + 1) → ℝ ↦
      towerJointDensity L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ (μ + m) A
        (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩))
      (towerBox (Fin 3) L (κ := κb) (j + 1) N qb)
      (Measure.pi fun _ : TowerBasisIndex (Fin 3) L κb N (j + 1) ↦ gaussianReal 0 1) :=
    (continuous_towerJointDensity_towerFluctOfBasis L bE ρ q αχ μ hL hρ m j N
      A).continuousOn.integrableOn_compact hK
  rw [towerDensity_eq_smul_setIntegral_towerJointDensity L bE ρ q αχ μ εv hL hρ m j N qb A,
    map_smul, map_smul, smul_eq_mul, apply_val_integral (berezin (Pi.basisFun ℂ _)) hint,
    ← integral_const_mul, ← integral_const_mul]
  refine congrArg (MeasureTheory.integral _) (funext fun z ↦ ?_)
  rw [berezin_val_towerJointDensity, Matrix.det_smul]
  exact div_mul_pow_mul_eq hb hLc _ _ _ _ rfl

/-- **Where the Berezin integral of the density is nonzero, the total weight of the second
measure is a positive real number** (QED3_supplement.tex l.5144, l.5162: the measure
proportional to `det 𝒟_0 mup` "can be normalised, as [...] `Y_*(A') > 0`"): for `L > 1` and
`ρ ≥ 0`, at every real added mass and terminal field with `∫ dΨ 𝓕(A) ≠ 0`,
`∫_{Box} det 𝒟_0` is a positive real; with `det 𝒟_0 ≥ 0` the measure `det 𝒟_0 mup` is finite,
nonnegative and nonzero. -/
theorem exists_pos_setIntegral_det_towerFineOperator_eq (hL : 1 < L) (hρ : 0 ≤ ρ)
    (m : ℝ) (j N : ℕ) [NeZero N] (qb : Fin (j + 1) → ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (hY : berezin (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
        (WeightedEven.val _ 1 (towerDensity L bE ρ q αχ μ εv m j N qb A)) ≠ 0) :
    ∃ Z : ℝ, 0 < Z ∧
      ∫ z in towerBox (Fin 3) L (κ := κb) (j + 1) N qb,
        (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (towerSize L N (j + 1))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (towerSeamLinkField L (j + 1) N q αχ A
            (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩)) i +
          ((μ + m : ℝ) : ℂ) • 1).det
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1) = (Z : ℂ) := by
  have hnn : ∀ z : TowerBasisIndex (Fin 3) L κb N (j + 1) → ℝ, 0 ≤
      (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (towerSize L N (j + 1))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (towerSeamLinkField L (j + 1) N q αχ A
            (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩)) i +
          ((μ + m : ℝ) : ℂ) • 1).det := fun z ↦
    det_towerFineOperator_chamberGamma_standard_nonneg L ρ (j + 1) N q αχ (μ + m) A _
  have heq : ∫ z in towerBox (Fin 3) L (κ := κb) (j + 1) N qb,
        (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (towerSize L N (j + 1))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (towerSeamLinkField L (j + 1) N q αχ A
            (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩)) i +
          ((μ + m : ℝ) : ℂ) • 1).det
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1) =
      ((∫ z in towerBox (Fin 3) L (κ := κb) (j + 1) N qb,
        (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (towerSize L N (j + 1))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (towerSeamLinkField L (j + 1) N q αχ A
            (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩)) i +
          ((μ + m : ℝ) : ℂ) • 1).det.re
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1) : ℝ) : ℂ) :=
    (integral_congr_ae (Filter.Eventually.of_forall fun z ↦
      Complex.ext (Complex.ofReal_re _).symm
        ((Complex.nonneg_iff.1 (hnn z)).2.symm.trans (Complex.ofReal_im _).symm))).trans
      integral_complex_ofReal
  have h0 : 0 ≤ ∫ z in towerBox (Fin 3) L (κ := κb) (j + 1) N qb,
      (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (towerSize L N (j + 1))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (towerSeamLinkField L (j + 1) N q αχ A
            (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩)) i +
          ((μ + m : ℝ) : ℂ) • 1).det.re
      ∂(Measure.pi fun _ ↦ gaussianReal 0 1) :=
    integral_nonneg fun z ↦ (Complex.nonneg_iff.1 (hnn z)).1
  refine ⟨_, lt_of_le_of_ne h0 fun h ↦ hY ?_, heq⟩
  rw [berezin_val_towerDensity_eq_mul_setIntegral_det_fineOperator L bE ρ q αχ μ εv hL hρ m j
    N qb A, heq, ← h, Complex.ofReal_zero, mul_zero]

end Berezin

section Positive

variable (L : ℕ) [NeZero L] [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
  [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] {κb : Type*} [Fintype κb]
  (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (ρ q : ℝ)
  (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (μ : ℝ) (εv : ℝ)

omit [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
  [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] in
/-- **The factor `e^{-ε^v T³} / det(D_0(A_χ) + μ)` is a positive real number**: for a real
vacuum energy, `ρ ≥ 0`, `L > 1` and a positive reference mass `μ`. -/
theorem exists_pos_exp_mul_inv_det_seamFineOperator_eq (hL : 1 < L) (hρ : 0 ≤ ρ) (hμ : 0 < μ)
    (j N : ℕ) [NeZero N] :
    ∃ e : ℝ, 0 < e ∧
      Complex.exp (-((εv : ℂ) * ((towerSize L N (j + 1) : ℕ) : ℂ) ^ 3)) *
        (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (towerSize L N (j + 1))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ
          (linkPhaseC q (chamberSeamField (towerSize L N (j + 1)) αχ)) i +
            (μ : ℂ) • 1).det⁻¹ = (e : ℂ) := by
  have hC := towerDensity_constant_ne_zero L hL hρ q αχ hμ (εv : ℂ) j N
  have hnn := det_seamFineOperator_chamberGamma_standard_nonneg L ρ (j + 1) N q αχ μ
  obtain ⟨D, hD⟩ : ∃ D : ℂ, D =
      (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (towerSize L N (j + 1))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ
          (linkPhaseC q (chamberSeamField (towerSize L N (j + 1)) αχ)) i + (μ : ℂ) • 1).det :=
    ⟨_, rfl⟩
  rw [← hD] at hC hnn ⊢
  have hD0 : D ≠ 0 := fun h ↦ hC (by rw [h, _root_.inv_zero, mul_zero, zero_div])
  have hre : D = ((D.re : ℝ) : ℂ) :=
    Complex.ext (Complex.ofReal_re _).symm
      ((Complex.nonneg_iff.1 hnn).2.symm.trans (Complex.ofReal_im _).symm)
  have hpos : 0 < D.re := lt_of_le_of_ne (Complex.nonneg_iff.1 hnn).1 fun h ↦
    hD0 (by rw [hre, ← h, Complex.ofReal_zero])
  have hexp : Complex.exp (-((εv : ℂ) * ((towerSize L N (j + 1) : ℕ) : ℂ) ^ 3)) =
      ((Real.exp (-(εv * ((towerSize L N (j + 1) : ℕ) : ℝ) ^ 3)) : ℝ) : ℂ) := by
    simp
  refine ⟨Real.exp (-(εv * ((towerSize L N (j + 1) : ℕ) : ℝ) ^ 3)) * (D.re)⁻¹,
    mul_pos (Real.exp_pos _) (inv_pos.2 hpos), ?_⟩
  rw [Complex.ofReal_mul, Complex.ofReal_inv, ← hre, hexp]

omit [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
  [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] in
/-- **The constant of the mixture is a positive real number** (QED3_supplement.tex l.5163,
`𝖢_det > 0`): for a real vacuum energy, `ρ ≥ 0`, `L > 1` and a positive reference mass `μ`,
at every depth, charge and character. -/
theorem exists_pos_mixtureConstant_eq (hL : 1 < L) (hρ : 0 ≤ ρ) (hμ : 0 < μ)
    (j N : ℕ) [NeZero N] :
    ∃ c : ℝ, 0 < c ∧
      (Complex.exp (-((εv : ℂ) * ((towerSize L N (j + 1) : ℕ) : ℂ) ^ 3)) *
         (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (towerSize L N (j + 1))) chamberGamma
           ![6, 6 * √2, 6 * √2, 6] ρ
           (linkPhaseC q (chamberSeamField (towerSize L N (j + 1)) αχ)) i + (μ : ℂ) • 1).det⁻¹ /
        (((blockPenaltyCoeff (L : ℝ) (j + 1) : ℝ) : ℂ) ^
            Fintype.card ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) *
          (L : ℂ) ^ ((j + 1) * Fintype.card
            (((Fin 3 → ZMod (towerSize L N (j + 1))) × SignedPerm (Fin 3)) ×
              (Fin 2 ⊕ Fin 2))))) = (c : ℂ) := by
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  have hb : 0 < blockPenaltyCoeff (L : ℝ) (j + 1) :=
    lt_of_lt_of_le (sub_pos.2 (inv_lt_one_of_one_lt₀ hL1))
      (sub_le_blockPenaltyCoeff hL1 (k := j + 1) (Nat.succ_le_succ (Nat.zero_le j)))
  have hL0 : (0 : ℝ) < L := lt_trans zero_lt_one hL1
  refine (exists_pos_exp_mul_inv_det_seamFineOperator_eq L ρ q αχ μ εv hL hρ hμ j N).elim
    fun e he ↦ ⟨e / (blockPenaltyCoeff (L : ℝ) (j + 1) ^
        Fintype.card ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) *
      (L : ℝ) ^ ((j + 1) * Fintype.card
        (((Fin 3 → ZMod (towerSize L N (j + 1))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)))),
      div_pos he.1 (mul_pos (pow_pos hb _) (pow_pos hL0 _)), ?_⟩
  rw [he.2, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow,
    Complex.ofReal_natCast]

/-- **The Berezin integral of the density of the tower is a nonnegative real number at every
real added mass** (QED3_supplement.tex l.5162, l.5270: `Y_*(A') ≥ 0`; its strict positivity is
its nonvanishing): for a real vacuum energy, `ρ ≥ 0`, `L > 1` and a positive reference mass,
at every real added mass of either sign, depth, radii and terminal field. -/
theorem berezin_val_towerDensity_nonneg (hL : 1 < L) (hρ : 0 ≤ ρ) (hμ : 0 < μ) (m : ℝ)
    (j N : ℕ) [NeZero N] (qb : Fin (j + 1) → ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) :
    0 ≤ berezin (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
        (WeightedEven.val _ 1 (towerDensity L bE ρ q αχ μ (εv : ℂ) m j N qb A)) := by
  have hnn : ∀ z : TowerBasisIndex (Fin 3) L κb N (j + 1) → ℝ, 0 ≤
      (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (towerSize L N (j + 1))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (towerSeamLinkField L (j + 1) N q αχ A
            (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩)) i +
          ((μ + m : ℝ) : ℂ) • 1).det := fun z ↦
    det_towerFineOperator_chamberGamma_standard_nonneg L ρ (j + 1) N q αχ (μ + m) A _
  have heq : ∫ z in towerBox (Fin 3) L (κ := κb) (j + 1) N qb,
        (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (towerSize L N (j + 1))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (towerSeamLinkField L (j + 1) N q αχ A
            (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩)) i +
          ((μ + m : ℝ) : ℂ) • 1).det
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1) =
      ((∫ z in towerBox (Fin 3) L (κ := κb) (j + 1) N qb,
        (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (towerSize L N (j + 1))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (towerSeamLinkField L (j + 1) N q αχ A
            (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩)) i +
          ((μ + m : ℝ) : ℂ) • 1).det.re
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1) : ℝ) : ℂ) :=
    (integral_congr_ae (Filter.Eventually.of_forall fun z ↦
      Complex.ext (Complex.ofReal_re _).symm
        ((Complex.nonneg_iff.1 (hnn z)).2.symm.trans (Complex.ofReal_im _).symm))).trans
      integral_complex_ofReal
  refine (exists_pos_exp_mul_inv_det_seamFineOperator_eq L ρ q αχ μ εv hL hρ hμ j N).elim
    fun e he ↦ ?_
  rw [berezin_val_towerDensity_eq_mul_setIntegral_det_fineOperator L bE ρ q αχ μ (εv : ℂ) hL hρ
    m j N qb A, he.2, heq]
  exact mul_nonneg (Complex.zero_le_real.2 he.1.le) (Complex.zero_le_real.2
    (integral_nonneg fun z ↦ (Complex.nonneg_iff.1 (hnn z)).1))

end Positive

section CrossCheck

variable (L : ℕ) [NeZero L] [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
  [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] {κb : Type*} [Fintype κb]
  (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (ρ q : ℝ)
  (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (μ m : ℝ)

/-- **The Berezin integral of the density of `j + 1` steps through the mixture**
(QED3_supplement.tex l.4549–4557: `𝗐 det 𝒟 = e^{-ε^v n³} det 𝒟_0 / det(D_0 + m̄η)` and
`det 𝒟 det B = b_⋆^{4n} det(L^{k⋆} 𝒟_0)`): for `ρ ≥ 0`, `L > 1` and a positive lattice mass
`μ + m`, at every reference mass, vacuum energy, depth, radii and terminal field,
`∫ dΨ 𝓕_{j+1}(A) = e^{-ε^v T³} det(D_0(A_χ) + μ)⁻¹ ∫_{Box} det F(A, z) dμ_I(z)`, `F` the fine
operator `Σ Δ + μ + m` at the fine link field of the tower, `T` the side of the fine torus: the
constant of the mixture times `b_{j+1}^{n} L^{(j+1) d}`. It is the case of a positive lattice
mass of `berezin_val_towerDensity_eq_mul_setIntegral_det_fineOperator`, which has no hypothesis
on the mass; the hypothesis `hm` is not used by the proof. -/
theorem berezin_val_towerDensity_eq_mul_setIntegral_det (hL : 1 < L) (hρ : 0 ≤ ρ)
    (hm : 0 < μ + m) (εv : ℂ) (j N : ℕ) [NeZero N] (qb : Fin (j + 1) → ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) :
    berezin (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
        (WeightedEven.val _ 1 (towerDensity L bE ρ q αχ μ εv m j N qb A)) =
      (Complex.exp (-(εv * ((towerSize L N (j + 1) : ℕ) : ℂ) ^ 3)) *
          (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (towerSize L N (j + 1))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
            (linkPhaseC q (chamberSeamField (towerSize L N (j + 1)) αχ)) i +
              (μ : ℂ) • 1).det⁻¹) *
        ∫ z in towerBox (Fin 3) L (κ := κb) (j + 1) N qb,
          (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (towerSize L N (j + 1))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (towerSeamLinkField L (j + 1) N q αχ A
              (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩)) i +
            ((μ + m : ℝ) : ℂ) • 1).det
          ∂(Measure.pi fun _ ↦ gaussianReal 0 1) := by
  have _hm := hm
  exact berezin_val_towerDensity_eq_mul_setIntegral_det_fineOperator L bE ρ q αχ μ εv hL hρ m j
    N qb A

/-- **THE CROSS-CHECK: the constant of the mixture gives the value of the block marginals**
(QED3_supplement.tex l.4549–4557): for a real vacuum energy, `ρ ≥ 0`, `L > 1`, `μ > 0` and
`μ + m > 0`, at every depth, radii and terminal field, the Berezin integral of the density of
`j + 1` steps computed THROUGH THE MIXTURE (its constant, the determinant identity of the tower)
is `(det 𝒟_M[1] / det 𝒟_M[A_χ]) Y_{j+1}(A)`, the value that the block marginals give without the
mixture (`berezin_val_towerDensity_eq_mul_towerFineDensity`). -/
theorem berezin_val_towerDensity_eq_mul_towerFineDensity_of_mixture (hL : 1 < L) (hρ : 0 ≤ ρ)
    (hμ : 0 < μ) (hm : 0 < μ + m) (εv : ℝ) (j N : ℕ) [NeZero N] (qb : Fin (j + 1) → ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) :
    berezin (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
        (WeightedEven.val _ 1 (towerDensity L bE ρ q αχ μ (εv : ℂ) m j N qb A)) =
      (chamberDiracC (n := 2) (ZMod.torusCast (towerSize L N (j + 1))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
            (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ) 1).det /
          (chamberDiracC (n := 2) (ZMod.torusCast (towerSize L N (j + 1))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
            (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ)
            (linkPhaseC q (chamberSeamField (towerSize L N (j + 1)) αχ))).det *
        towerFineDensity L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ bE (j + 1) N qb εv q
          (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ) m
          (chamberSeamField (towerSize L N (j + 1)) αχ) A :=
  (berezin_val_towerDensity_eq_mul_setIntegral_det L bE ρ q αχ μ m hL hρ hm (εv : ℂ) j N qb
    A).trans (mul_towerFineDensity_eq_mul_setIntegral_det L bE ρ q αχ μ m hρ hμ εv j N qb A).symm

/-- **The Berezin integral of the density of the tower is the normaliser times the iterated
box density of the fine weight, at every real added mass** (QED3_supplement.tex l.5172, l.5270:
"the integral of `w_N` against the fluctuation boxes is `Y_*`"): for a real vacuum energy,
`ρ ≥ 0`, `L > 1` and a positive reference mass `μ`, at every real added mass `m` of either sign,
depth, radii and terminal field, `∫ dΨ 𝓕_{j+1}(A) = (det 𝒟_M[1] / det 𝒟_M[A_χ]) Y_{j+1}(A)`,
`Y` the carrier's `towerFineDensity` at the external field `A_χ`, `M = ρ/2 Σ w + μ`. The
statements `berezin_val_towerDensity_eq_mul_towerFineDensity` (by the block marginals) and
`berezin_val_towerDensity_eq_mul_towerFineDensity_of_mixture` are its case `μ + m > 0`. -/
theorem berezin_val_towerDensity_eq_mul_towerFineDensity_of_real (hL : 1 < L) (hρ : 0 ≤ ρ)
    (hμ : 0 < μ) (εv : ℝ) (j N : ℕ) [NeZero N] (qb : Fin (j + 1) → ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) :
    berezin (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
        (WeightedEven.val _ 1 (towerDensity L bE ρ q αχ μ (εv : ℂ) m j N qb A)) =
      (chamberDiracC (n := 2) (ZMod.torusCast (towerSize L N (j + 1))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
            (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ) 1).det /
          (chamberDiracC (n := 2) (ZMod.torusCast (towerSize L N (j + 1))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
            (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ)
            (linkPhaseC q (chamberSeamField (towerSize L N (j + 1)) αχ))).det *
        towerFineDensity L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ bE (j + 1) N qb εv q
          (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ) m
          (chamberSeamField (towerSize L N (j + 1)) αχ) A :=
  (berezin_val_towerDensity_eq_mul_setIntegral_det_fineOperator L bE ρ q αχ μ (εv : ℂ) hL hρ m j
    N qb A).trans (mul_towerFineDensity_eq_mul_setIntegral_det L bE ρ q αχ μ m hρ hμ εv j N qb
    A).symm

end CrossCheck

end AbelianGauge

/-! ### Axiom guards -/

/-- info:
'AffineSignedPerm.det_sum_bondDifferenceC_add_smul_one_nonneg'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AffineSignedPerm.det_sum_bondDifferenceC_add_smul_one_nonneg

/-- info:
'AbelianGauge.det_towerFineOperator_chamberGamma_standard_nonneg'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.det_towerFineOperator_chamberGamma_standard_nonneg

/-- info:
'AbelianGauge.det_seamFineOperator_chamberGamma_standard_nonneg'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.det_seamFineOperator_chamberGamma_standard_nonneg

/-- info:
'AbelianGauge.berezin_val_towerJointDensity'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.berezin_val_towerJointDensity

/-- info:
'AbelianGauge.continuous_towerJointDensity_towerFluctOfBasis'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.continuous_towerJointDensity_towerFluctOfBasis

/-- info:
'AbelianGauge.berezin_val_towerDensity_eq_mul_setIntegral_det_fineOperator'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.berezin_val_towerDensity_eq_mul_setIntegral_det_fineOperator

/-- info:
'AbelianGauge.exists_pos_setIntegral_det_towerFineOperator_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_pos_setIntegral_det_towerFineOperator_eq

/-- info:
'AbelianGauge.exists_pos_exp_mul_inv_det_seamFineOperator_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_pos_exp_mul_inv_det_seamFineOperator_eq

/-- info:
'AbelianGauge.exists_pos_mixtureConstant_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_pos_mixtureConstant_eq

/-- info:
'AbelianGauge.berezin_val_towerDensity_nonneg'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.berezin_val_towerDensity_nonneg

/-- info:
'AbelianGauge.berezin_val_towerDensity_eq_mul_setIntegral_det'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.berezin_val_towerDensity_eq_mul_setIntegral_det

/-- info:
'AbelianGauge.berezin_val_towerDensity_eq_mul_towerFineDensity_of_mixture'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.berezin_val_towerDensity_eq_mul_towerFineDensity_of_mixture

/-- info:
'AbelianGauge.berezin_val_towerDensity_eq_mul_towerFineDensity_of_real'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.berezin_val_towerDensity_eq_mul_towerFineDensity_of_real
