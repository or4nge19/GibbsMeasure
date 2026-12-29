/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerDensityPolynomial
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerCoarseOperatorChamber
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerStepIntegration
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepIntegration
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerDensityCrossCheck

/-!
# The mixture of the density of the photon tower at every real mass

QED3_supplement.tex l.5139-5190 (Proposition 6.2, proof, Step 1 (i)) states
`𝓕_{k*}(A'; Ψ) = C_det ∫ dmup det B exp(-⟨Ψ̄, 𝒟 Ψ⟩)` "whatever the sign of" the total mass,
the integrand understood off the null set `{det B = 0}`. The carrier proved it at a positive
lattice mass (`towerDensity_eq_smul_setIntegral_towerBox`). This file proves, for `L > 1` and
`ρ ≥ 0` and at EVERY real added mass, the identity with the print's integrand replaced by the
fine Gaussian block integral `towerJointDensity`, which is defined everywhere and equals the
print's integrand wherever `det B` is a unit; the print's own form is reduced to the nullity of
`{det B = 0}`:

* `AbelianGauge.towerJointDensity`: the fine Gaussian block integral
  `∫ dψ exp(-⟨ψ̄, L^k 𝒟_0 ψ⟩ - b_k ⟨Ψ̄ - (𝓡^*)ᵀ ψ̄, Ψ - 𝓡 ψ⟩)` of the tower, with the operators of
  `towerBlockedOperator` (QED3_supplement.tex l.4444-4447);
* `ExteriorAlgebra.WeightedEven.val_blockIntegral_exp_gaussianFormEven`,
  `ExteriorAlgebra.WeightedEven.berezinPartial_exp_blockAction_eq_det_smul_exp_gaussianForm`,
  `ExteriorAlgebra.WeightedEven.blockIntegral_exp_gaussianFormEven_terminalMaps` and
  `AbelianGauge.towerJointDensity_eq_det_smul_exp`: where `det B` is a unit the joint density is
  `det B exp(-⟨Ψ̄, 𝒟 Ψ⟩)`, at every real mass;
* `AbelianGauge.exists_polynomialModule_eval_towerJointDensity`: it is a polynomial in the added
  mass;
* `AbelianGauge.towerDensity_eq_smul_setIntegral_towerJointDensity`: THE MIXTURE AT EVERY REAL
  ADDED MASS, for `L > 1` and `ρ ≥ 0`, with the constant of
  `towerDensity_eq_smul_setIntegral_towerBox` (the print's `C_N`, l.4549-4557; positivity not
  stated): the identity theorem for polynomials at finitely many positive lattice masses, where
  the carrier's mixture holds, the integrated form of the print's own continuation (Theorem
  5.16, proof, Step 6, l.4559-4561);
* `AbelianGauge.towerDensity_eq_smul_setIntegral_towerBox_of_ae_isUnit`: the print's integrand
  `det B exp(-⟨Ψ̄, 𝒟 Ψ⟩)` at every real mass at which `det B` is a unit almost everywhere on the
  box: the reduction of the print's form to the null singular set. The nullity is proved in
  `TowerDensityNullSet` (`AbelianGauge.ae_isUnit_det_towerBlockedOperator_towerFluctOfBasis`)
  wherever `det B` does not vanish identically, and the print's form with no hypothesis on
  `det B` is `AbelianGauge.towerDensity_eq_smul_setIntegral_towerBox_of_constCoeff_ne_zero`;
* `AbelianGauge.mixtureConstant_mul_det_towerBlockedOperator_mul_det_towerCoarseOperator`: the
  second identity of Step 1 (i), `y_0(Af_0(A', ζ)) = C det B det 𝒟`, at every real mass, where
  `det B` is a unit.

## References

* QED3_supplement.tex: Proposition 6.2, proof, Step 1 (l.5139-5184; clause (i) is
  l.5160-5174); Theorem 5.16, proof, Steps 4 and 5 (l.4536-4557) and Step 6 (l.4559-4561).
-/

@[expose] public section

noncomputable section

open Matrix Finset MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm CubicalCell

namespace ExteriorAlgebra.WeightedEven

/-- The block integral of a pure Gaussian `exp(-⟨ψ̄, R ψ⟩)` is the partial Berezin integral of
the exponential of the block action with the operator `R`. -/
theorem val_blockIntegral_exp_gaussianFormEven {κ μ : Type*} [Fintype κ] [LinearOrder κ]
    [Fintype μ] [LinearOrder μ] (R : Matrix κ κ ℂ) (Q Qb : Matrix μ κ ℂ) (b : ℂ)
    (φ φ' : μ → μ ×ₗ Fin 2 → ℂ) :
    val _ 1 (blockIntegral 1 1 Q Qb b φ φ' (NormedSpace.exp (gaussianFormEven 1 R))) =
      berezinPartial (Pi.basisFun ℂ (κ ×ₗ Fin 2))
        (IsNilpotent.exp (blockAction R Q Qb b φ φ')) := by
  classical
  have hgd : gaussianDensity 1 (1 : Matrix κ κ ℂ) R 0 0 =
      NormedSpace.exp (gaussianFormEven 1 R) := by
    rw [gaussianDensity, Matrix.det_one, inv_one, Complex.exp_zero, one_mul, one_smul, add_zero]
  rw [← hgd, val_blockIntegral_gaussianDensity]
  simp only [Matrix.det_one, inv_one, Complex.exp_zero, one_smul, NormedSpace.exp_zero, map_one,
    mul_one]

/-- **The Gaussian block integral at the coarse generators**, in the exterior algebra: for
`K = R + b 𝒜'ᵀ Q` a unit, `∫ dψ exp(-⟨ψ̄, R ψ⟩ - b ⟨Ψ̄ - 𝒜' ψ̄, Ψ - Q ψ⟩) = det K exp(-⟨Ψ̄, D⁰ Ψ⟩)`,
`D⁰ = b - b² Q K⁻¹ 𝒜'ᵀ`, at `Ψ_z = e(z, 0)`, `Ψ̄_z = e(z, 1)`. -/
theorem berezinPartial_exp_blockAction_eq_det_smul_exp_gaussianForm {κ μ : Type*} [Fintype κ]
    [LinearOrder κ] [DecidableEq κ] [Fintype μ] [LinearOrder μ] [DecidableEq μ] (R : Matrix κ κ ℂ)
    (Q 𝒜' : Matrix μ κ ℂ) (b : ℂ) (hK : IsUnit (R + b • (𝒜'ᵀ * Q)).det) :
    berezinPartial (Pi.basisFun ℂ (κ ×ₗ Fin 2)) (IsNilpotent.exp (blockAction R Q 𝒜' b
        (fun z ↦ (Pi.single (toLex (z, 0)) 1 : μ ×ₗ Fin 2 → ℂ))
        (fun z ↦ Pi.single (toLex (z, 1)) 1))) =
      (R + b • (𝒜'ᵀ * Q)).det •
        IsNilpotent.exp (gaussianForm (b • 1 - b ^ 2 • (Q * (R + b • (𝒜'ᵀ * Q))⁻¹ * 𝒜'ᵀ))) := by
  have hB := blockIntegration_eq R Q 𝒜' b
    (fun z : μ ↦ (Pi.single (toLex (z, 0)) 1 : μ ×ₗ Fin 2 → ℂ))
    (fun z ↦ Pi.single (toLex (z, 1)) 1) (by convert hK) 1
  simp only [mul_one, map_one, berezinPartial_map_inl, berezin_exp_gaussianForm,
    Matrix.det_one] at hB
  rw [hB, gaussianForm]
  congr!

/-- **The Gaussian block integral at the coarse generators**: for `K = R + b Q'Q` a unit,
`∫ dψ exp(-⟨ψ̄, R ψ⟩ - b ⟨Ψ̄ - Q'ᵀ ψ̄, Ψ - Q ψ⟩) = det K exp(-⟨Ψ̄, D⁰ Ψ⟩)`,
`D⁰ = b - b² Q K⁻¹ Q'` the terminal coarse operator, as elements of the even algebra. -/
theorem blockIntegral_exp_gaussianFormEven_terminalMaps {κ μ : Type*} [Fintype κ]
    [LinearOrder κ] [DecidableEq κ] [Fintype μ] [LinearOrder μ] [DecidableEq μ]
    (R : Matrix κ κ ℂ) (Q : Matrix μ κ ℂ) (Q' : Matrix κ μ ℂ) (b : ℝ)
    (hK : IsUnit (ChamberDirac.terminalFineMaps R Q Q' b).det) :
    blockIntegral 1 1 Q Q'ᵀ (b : ℂ) (fun z ↦ Pi.single (toLex (z, 0)) 1)
        (fun z ↦ Pi.single (toLex (z, 1)) 1) (NormedSpace.exp (gaussianFormEven 1 R)) =
      (ChamberDirac.terminalFineMaps R Q Q' b).det •
        NormedSpace.exp (gaussianFormEven 1 (ChamberDirac.terminalCoarseMaps R Q Q' b)) := by
  have hF : ChamberDirac.terminalFineMaps R Q Q' b = R + (b : ℂ) • (Q'ᵀᵀ * Q) := by
    rw [Matrix.transpose_transpose]
    rfl
  have hC : ChamberDirac.terminalCoarseMaps R Q Q' b =
      (b : ℂ) • 1 - (b : ℂ) ^ 2 • (Q * (R + (b : ℂ) • (Q'ᵀᵀ * Q))⁻¹ * Q'ᵀᵀ) := by
    rw [ChamberDirac.terminalCoarseMaps_eq, hF, Matrix.transpose_transpose]
  have hval (D : Matrix μ μ ℂ) :
      val _ 1 (NormedSpace.exp (gaussianFormEven 1 D)) = IsNilpotent.exp (gaussianForm D) := by
    have h := val_exp_gaussianFormEven_add (w := 1) D 0
    rw [add_zero, NormedSpace.exp_zero, map_one, mul_one] at h
    exact h
  have h1 := val_blockIntegral_exp_gaussianFormEven R Q Q'ᵀ (b : ℂ)
    (fun z ↦ (Pi.single (toLex (z, 0)) 1 : μ ×ₗ Fin 2 → ℂ)) (fun z ↦ Pi.single (toLex (z, 1)) 1)
  have h2 := berezinPartial_exp_blockAction_eq_det_smul_exp_gaussianForm R Q Q'ᵀ (b : ℂ)
    (hF ▸ hK)
  refine val_injective _ _ (h1.trans (h2.trans ?_))
  rw [map_smul (val (Pi.basisFun ℂ (μ ×ₗ Fin 2)) 1), hval, hC, hF]

end ExteriorAlgebra.WeightedEven

namespace AbelianGauge

open Extraction

section JointDensity

variable (L : ℕ) [NeZero L] {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ)
  (w : Fin 4 → ℝ) (ρ : ℝ)

/-- **The joint fine Gaussian of the tower** (not displayed in the print: the operators are those
of QED3_supplement.tex l.4444-4447; where `det B` is a unit it is the print's integrand of
l.5165, and it plays the role of `𝓖 / C_N` in the continuation of Theorem 5.16, proof, Step 6,
l.4559-4561; its equality with the iterated `𝓖` of l.4543-4547 is not proved):
the block integral, with the block average `𝓡` of the tower's site phases over its block map,
the reverse map `𝓡^*` and the penalty `b_k`, at the coarse generators, of
`exp(-⟨ψ̄, L^k (∑ᵢ Δᵢ + m) ψ⟩)` at the fine link field of the tower. It is defined at every
real lattice mass `m`; where `det B` is a unit it is `det B exp(-⟨Ψ̄, 𝒟 Ψ⟩)`
(`towerJointDensity_eq_det_smul_exp`). JUNK VALUES: the definition contains no inverse; the
penalty `b_k = blockPenaltyCoeff L k` is `0` at `k = 0` and at `L = 1`, and then the value is
`det (L^k (∑ᵢ Δᵢ + m)) • 1`; the two linear orders are arbitrary. -/
def towerJointDensity (k N : ℕ) [NeZero N]
    [LinearOrder (((Fin 3 → ZMod (towerSize L N k)) × SignedPerm (Fin 3)) × s)]
    [LinearOrder ((Fin 3 → ZMod N) × s)] (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m : ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (ζ : TowerFluct (Fin 3) L N k) :
    WeightedEven (Pi.basisFun ℂ (((Fin 3 → ZMod N) × s) ×ₗ Fin 2)) 1 :=
  WeightedEven.blockIntegral 1 1
    (blockAverageUnits (s := s)
      (fun v : (Fin 3 → ZMod (towerSize L N k)) × SignedPerm (Fin 3) ↦ towerBlockMap L k N v.1)
      (fun v ↦ towerSitePhase L k N q αχ A ζ v.1))
    (blockLiftUnits (s := s)
      (fun v : (Fin 3 → ZMod (towerSize L N k)) × SignedPerm (Fin 3) ↦ towerBlockMap L k N v.1)
      (fun v ↦ towerSitePhase L k N q αχ A ζ v.1))ᵀ
    ((blockPenaltyCoeff L k : ℝ) : ℂ) (fun z ↦ Pi.single (toLex (z, 0)) 1)
    (fun z ↦ Pi.single (toLex (z, 1)) 1)
    (NormedSpace.exp (WeightedEven.gaussianFormEven 1 ((L : ℂ) ^ k •
      (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (towerSize L N k)) γ w ρ
        (towerSeamLinkField L k N q αχ A ζ) i + (m : ℂ) • 1))))

/-- **Where `det B` is a unit, the joint density of the tower is `det B exp(-⟨Ψ̄, 𝒟 Ψ⟩)`**
(QED3_supplement.tex l.5158-5166), at every real lattice mass, terminal field and fluctuation,
for every spin family, weights and `ρ`. -/
theorem towerJointDensity_eq_det_smul_exp (k N : ℕ) [NeZero N]
    [LinearOrder (((Fin 3 → ZMod (towerSize L N k)) × SignedPerm (Fin 3)) × s)]
    [LinearOrder ((Fin 3 → ZMod N) × s)] (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m : ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (ζ : TowerFluct (Fin 3) L N k)
    (hB : IsUnit (towerBlockedOperator L γ w ρ k N q αχ m A ζ).det) :
    towerJointDensity L γ w ρ k N q αχ m A ζ =
      (towerBlockedOperator L γ w ρ k N q αχ m A ζ).det •
        NormedSpace.exp (WeightedEven.gaussianFormEven 1
          (towerCoarseOperator L γ w ρ k N q αχ m A ζ)) := by
  rw [towerBlockedOperator_eq] at hB ⊢
  rw [towerJointDensity, towerCoarseOperator_eq]
  exact WeightedEven.blockIntegral_exp_gaussianFormEven_terminalMaps _ _ _ _ hB

/-- **The joint density of the tower is a polynomial in the added mass**: for all data and a
reference mass `μ` there is a degree bound `d` such that at every terminal field and
fluctuation one polynomial, with coefficients vanishing from degree `d` on, gives the joint
density at the lattice mass `μ + m` for EVERY real `m`. -/
theorem exists_polynomialModule_eval_towerJointDensity (k N : ℕ) [NeZero N]
    [LinearOrder (((Fin 3 → ZMod (towerSize L N k)) × SignedPerm (Fin 3)) × s)]
    [LinearOrder ((Fin 3 → ZMod N) × s)] (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (μ : ℝ) :
    ∃ d : ℕ, ∀ (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (ζ : TowerFluct (Fin 3) L N k),
      ∃ p : PolynomialModule ℂ (WeightedEven (Pi.basisFun ℂ (((Fin 3 → ZMod N) × s) ×ₗ Fin 2)) 1),
        (∀ n, d ≤ n → p.coeff n = 0) ∧ ∀ m : ℝ,
          towerJointDensity L γ w ρ k N q αχ (μ + m) A ζ = PolynomialModule.eval (m : ℂ) p := by
  obtain ⟨d, hd⟩ := isNilpotent_gaussianForm ((L : ℂ) ^ k • (1 : Matrix
    (((Fin 3 → ZMod (towerSize L N k)) × SignedPerm (Fin 3)) × s)
    (((Fin 3 → ZMod (towerSize L N k)) × SignedPerm (Fin 3)) × s) ℂ))
  have hb : (WeightedEven.gaussianFormEven 1 ((L : ℂ) ^ k • (1 : Matrix
      (((Fin 3 → ZMod (towerSize L N k)) × SignedPerm (Fin 3)) × s)
      (((Fin 3 → ZMod (towerSize L N k)) × SignedPerm (Fin 3)) × s) ℂ))) ^ d = 0 :=
    WeightedEven.val_injective _ _ (by rw [map_pow, WeightedEven.val_gaussianFormEven, hd,
      map_zero])
  refine ⟨d, fun A ζ ↦ ?_⟩
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (towerSize L N k)) γ w
      ρ (towerSeamLinkField L k N q αχ A ζ) i := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, f = WeightedEven.blockIntegral 1 1
      (blockAverageUnits (s := s)
        (fun v : (Fin 3 → ZMod (towerSize L N k)) × SignedPerm (Fin 3) ↦ towerBlockMap L k N v.1)
        (fun v ↦ towerSitePhase L k N q αχ A ζ v.1))
      (blockLiftUnits (s := s)
        (fun v : (Fin 3 → ZMod (towerSize L N k)) × SignedPerm (Fin 3) ↦ towerBlockMap L k N v.1)
        (fun v ↦ towerSitePhase L k N q αχ A ζ v.1))ᵀ
      ((blockPenaltyCoeff L k : ℝ) : ℂ) (fun z ↦ Pi.single (toLex (z, 0)) 1)
      (fun z ↦ Pi.single (toLex (z, 1)) 1) := ⟨_, rfl⟩
  have hsplit (m : ℝ) :
      WeightedEven.gaussianFormEven 1 ((L : ℂ) ^ k • (S + (((μ + m : ℝ)) : ℂ) • 1)) =
      WeightedEven.gaussianFormEven 1 ((L : ℂ) ^ k • (S + (μ : ℂ) • 1)) +
        (m : ℂ) • WeightedEven.gaussianFormEven 1 ((L : ℂ) ^ k • 1) := by
    refine WeightedEven.val_injective _ _ ?_
    rw [map_add, map_smul]
    simp only [WeightedEven.val_gaussianFormEven]
    rw [← gaussianForm_smul, ← gaussianForm_add]
    congr 1
    push_cast
    module
  have hev (p : PolynomialModule ℂ
      (WeightedEven (Pi.basisFun ℂ
        ((((Fin 3 → ZMod (towerSize L N k)) × SignedPerm (Fin 3)) × s) ×ₗ Fin 2)) 1)) (r : ℂ) :
      PolynomialModule.eval r (PolynomialModule.map ℂ f p) = f (PolynomialModule.eval r p) := by
    simpa using PolynomialModule.eval_map ℂ f p r
  refine ⟨PolynomialModule.map ℂ f (∑ j ∈ Finset.range d, PolynomialModule.single ℂ j
      (((j.factorial : ℂ)⁻¹) • (NormedSpace.exp (WeightedEven.gaussianFormEven 1
        ((L : ℂ) ^ k • (S + (μ : ℂ) • 1))) * WeightedEven.gaussianFormEven 1
          ((L : ℂ) ^ k • 1) ^ j))), fun n hn ↦ ?_, fun m ↦ ?_⟩
  · rw [PolynomialModule.coeff_map, PolynomialModule.coeff_sum_range_single_eq_zero hn,
      map_zero]
  · rw [towerJointDensity, ← hS, ← hf, hsplit m,
      NormedSpace.exp_add_smul_eq_eval (Commute.all _ _) hb (m : ℂ), hev]

end JointDensity

section AllMass

variable (L : ℕ) [NeZero L] [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
  [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] {κb : Type*} [Fintype κb]
  (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (ρ q : ℝ)
  (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (μ : ℝ) (εv : ℂ)

/-- **The mixture of the density of the tower at EVERY real added mass** (QED3_supplement.tex
l.5158-5166, Proposition 6.2, Step 1 (i): the first identity with `towerJointDensity` in the
place of the print's integrand): for `ρ ≥ 0` and `L > 1`, at every reference mass `μ`, vacuum
energy, real added mass `m` (of either sign, so every real total lattice mass `μ + m`), depth,
side, radii and terminal field, `𝓕_{j+1}(A) = C ∫_{Box} 𝒥(A, E z) dμ_I(z)`,
`𝒥 = towerJointDensity` at the lattice mass `μ + m`, with the constant `C` of
`towerDensity_eq_smul_setIntegral_towerBox`, which does not depend on `m`. No hypothesis on the
mass or on `det B`. Where `det (D_0(A_χ) + μ) = 0` both sides are `0`. The positivity of the
constant (l.5163) is not stated. -/
theorem towerDensity_eq_smul_setIntegral_towerJointDensity (hL : 1 < L) (hρ : 0 ≤ ρ) (m : ℝ)
    (j N : ℕ) [NeZero N] (qb : Fin (j + 1) → ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) :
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
          towerJointDensity L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ (μ + m) A
            (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩)
          ∂(Measure.pi fun _ ↦ gaussianReal 0 1) := by
  have hγ : ∀ ν, (chamberGamma ν).IsHermitian := fun ν ↦
    (isHermitian_pauli ν).fromBlocks (by simp) (isHermitian_pauli ν).neg
  have hK : IsCompact (towerBox (Fin 3) L (κ := κb) (j + 1) N qb) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨d₁, hd₁⟩ := exists_polynomialModule_eval_towerDensity L bE ρ q αχ μ εv hL hρ j N qb
  obtain ⟨pL, hpL0, hpL⟩ := hd₁ A
  obtain ⟨d₂, hd₂⟩ := exists_polynomialModule_eval_towerJointDensity L chamberGamma
    ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ μ
  choose pJ hpJ0 hpJ using fun z : TowerBasisIndex (Fin 3) L κb N (j + 1) → ℝ ↦
    hd₂ A (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩)
  have hpos (i : ℕ) : 0 < μ + (|μ| + 1 + (i : ℝ)) := by
    have h1 := neg_abs_le μ
    have h2 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
    linarith
  have ht : Function.Injective fun i : Fin (d₁ + d₂) ↦ (((|μ| + 1 + ((i : ℕ) : ℝ) : ℝ)) : ℂ) :=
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
  have hc (i : Fin (d₁ + d₂)) : ContinuousOn (fun z ↦ PolynomialModule.eval
      (((|μ| + 1 + ((i : ℕ) : ℝ) : ℝ)) : ℂ) (pJ z))
        (towerBox (Fin 3) L (κ := κb) (j + 1) N qb) := by
    refine ((continuous_det_smul_exp_gaussianFormEven_towerCoarseOperator_towerFluctOfBasis L
      chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ bE hγ (fun i ↦ (standardWeights_pos i).le)
      sum_smul_bondDirection_standard hρ hL (k := j + 1) (by omega) N q αχ (hpos i)).comp
      (continuous_const.prodMk continuous_id :
        Continuous fun z : TowerBasisIndex (Fin 3) L κb N (j + 1) → ℝ ↦ (A, z))).continuousOn.congr
      fun z _ ↦ ?_
    exact (hpJ z _).symm.trans (hJ i z)
  have hR (r : ℂ) :
      (Complex.exp (-(εv * ((towerSize L N (j + 1) : ℕ) : ℂ) ^ 3)) *
         (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (towerSize L N (j + 1))) chamberGamma
           ![6, 6 * √2, 6 * √2, 6] ρ
           (linkPhaseC q (chamberSeamField (towerSize L N (j + 1)) αχ)) i + (μ : ℂ) • 1).det⁻¹ /
        (((blockPenaltyCoeff (L : ℝ) (j + 1) : ℝ) : ℂ) ^
            Fintype.card ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) *
          (L : ℂ) ^ ((j + 1) * Fintype.card
            (((Fin 3 → ZMod (towerSize L N (j + 1))) × SignedPerm (Fin 3)) ×
              (Fin 2 ⊕ Fin 2))))) •
        ∫ z in towerBox (Fin 3) L (κ := κb) (j + 1) N qb, PolynomialModule.eval r (pJ z)
          ∂(Measure.pi fun _ ↦ gaussianReal 0 1) =
      PolynomialModule.eval r (∑ n ∈ Finset.range (d₁ + d₂), PolynomialModule.single ℂ n
        ((Complex.exp (-(εv * ((towerSize L N (j + 1) : ℕ) : ℂ) ^ 3)) *
         (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (towerSize L N (j + 1))) chamberGamma
           ![6, 6 * √2, 6 * √2, 6] ρ
           (linkPhaseC q (chamberSeamField (towerSize L N (j + 1)) αχ)) i + (μ : ℂ) • 1).det⁻¹ /
        (((blockPenaltyCoeff (L : ℝ) (j + 1) : ℝ) : ℂ) ^
            Fintype.card ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) *
          (L : ℂ) ^ ((j + 1) * Fintype.card
            (((Fin 3 → ZMod (towerSize L N (j + 1))) × SignedPerm (Fin 3)) ×
              (Fin 2 ⊕ Fin 2))))) •
          ∫ z in towerBox (Fin 3) L (κ := κb) (j + 1) N qb, (pJ z).coeff n
            ∂(Measure.pi fun _ ↦ gaussianReal 0 1))) := by
    rw [PolynomialModule.setIntegral_eval_eq (μ := Measure.pi fun _ ↦ gaussianReal 0 1) hK ht
      (fun z n hn ↦ hpJ0 z n (by omega)) hc r]
    simp only [map_sum, PolynomialModule.eval_single, Finset.smul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ smul_comm _ _ _
  have hagree (i : Fin (d₁ + d₂)) :
      PolynomialModule.eval (((|μ| + 1 + ((i : ℕ) : ℝ) : ℝ)) : ℂ) pL =
      PolynomialModule.eval (((|μ| + 1 + ((i : ℕ) : ℝ) : ℝ)) : ℂ)
        (∑ n ∈ Finset.range (d₁ + d₂), PolynomialModule.single ℂ n
        ((Complex.exp (-(εv * ((towerSize L N (j + 1) : ℕ) : ℂ) ^ 3)) *
         (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (towerSize L N (j + 1))) chamberGamma
           ![6, 6 * √2, 6 * √2, 6] ρ
           (linkPhaseC q (chamberSeamField (towerSize L N (j + 1)) αχ)) i + (μ : ℂ) • 1).det⁻¹ /
        (((blockPenaltyCoeff (L : ℝ) (j + 1) : ℝ) : ℂ) ^
            Fintype.card ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) *
          (L : ℂ) ^ ((j + 1) * Fintype.card
            (((Fin 3 → ZMod (towerSize L N (j + 1))) × SignedPerm (Fin 3)) ×
              (Fin 2 ⊕ Fin 2))))) •
          ∫ z in towerBox (Fin 3) L (κ := κb) (j + 1) N qb, (pJ z).coeff n
            ∂(Measure.pi fun _ ↦ gaussianReal 0 1))) := by
    rw [← hR, ← hpL, towerDensity_eq_smul_setIntegral_towerBox L bE ρ q αχ μ εv _ hL hρ
      (hpos i) j N qb A]
    simp only [← hpJ, hJ]
  have hpq := PolynomialModule.eq_of_eval_eq ht (fun n hn ↦ hpL0 n (by omega))
    (fun n hn ↦ PolynomialModule.coeff_sum_range_single_eq_zero hn _) hagree
  rw [hpL m, hpq, ← hR]
  simp only [← hpJ]

/-- **Reduction of the print's form of the mixture to the null singular set**
(QED3_supplement.tex l.5158-5166; the nullity of `{det B = 0}`, l.5161, argued in the print at
l.4569-4570 with (K11), l.3609, is `ae_isUnit_det_towerBlockedOperator_towerFluctOfBasis` in
`TowerDensityNullSet`): for
`ρ ≥ 0`, `L > 1` and every real added mass `m` at which `det B(A, E z)` at the lattice mass
`μ + m` is a unit for almost every `z` of the box, `𝓕_{j+1}(A) = C ∫_{Box} det B exp(-⟨Ψ̄, 𝒟 Ψ⟩)`
with the constant of `towerDensity_eq_smul_setIntegral_towerBox`. -/
theorem towerDensity_eq_smul_setIntegral_towerBox_of_ae_isUnit (hL : 1 < L) (hρ : 0 ≤ ρ)
    (m : ℝ) (j N : ℕ) [NeZero N] (qb : Fin (j + 1) → ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (hB : ∀ᵐ z ∂((Measure.pi fun _ ↦ gaussianReal 0 1).restrict
        (towerBox (Fin 3) L (κ := κb) (j + 1) N qb)),
      IsUnit (towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ
        (μ + m) A (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩)).det) :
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
          ∂(Measure.pi fun _ ↦ gaussianReal 0 1) := by
  rw [towerDensity_eq_smul_setIntegral_towerJointDensity L bE ρ q αχ μ εv hL hρ m j N qb A]
  exact congrArg (_ • ·) (integral_congr_ae (hB.mono fun z hz ↦
    towerJointDensity_eq_det_smul_exp L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ
      (μ + m) A _ hz))

end AllMass

section SecondIdentity

variable (L : ℕ) [NeZero L] (ρ q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (μ : ℝ) (εv : ℂ)

/-- **The second identity of Step 1 (i)** (QED3_supplement.tex l.5165 and l.5173-5174,
`y_0(Af_0(A', ζ)) = C_det det B det 𝒟`, with `y_0(Ă) = e^{-ε^v n³} det(D_Ă + 𝝁) / det(D_0 + m η)`,
l.5167-5169; Theorem 5.16, proof, Steps 5 and 6, l.4549-4561): for `L > 1`, at every reference
mass `μ`, vacuum energy, real added mass `m` of either sign, depth, side, terminal field and
fluctuation at which `det B` at the lattice mass `μ + m` is a unit, the constant of the mixture
times `det B det 𝒟` is `e^{-ε^v T³} det(D(A_0) + μ + m) / det(D_0(A_χ) + μ)`, with `A_0` the fine
field of the tower and `T` the side of the fine torus. The print's `y_0` is read as this
quotient; where `det (D_0(A_χ) + μ) = 0` both sides are `0`. -/
theorem mixtureConstant_mul_det_towerBlockedOperator_mul_det_towerCoarseOperator (hL : 1 < L)
    (m : ℝ) (j N : ℕ) [NeZero N] (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (ζ : TowerFluct (Fin 3) L N (j + 1))
    (hB : IsUnit (towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ
      (μ + m) A ζ).det) :
    (Complex.exp (-(εv * ((towerSize L N (j + 1) : ℕ) : ℂ) ^ 3)) *
         (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (towerSize L N (j + 1))) chamberGamma
           ![6, 6 * √2, 6 * √2, 6] ρ
           (linkPhaseC q (chamberSeamField (towerSize L N (j + 1)) αχ)) i + (μ : ℂ) • 1).det⁻¹ /
        (((blockPenaltyCoeff (L : ℝ) (j + 1) : ℝ) : ℂ) ^
            Fintype.card ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) *
          (L : ℂ) ^ ((j + 1) * Fintype.card
            (((Fin 3 → ZMod (towerSize L N (j + 1))) × SignedPerm (Fin 3)) ×
              (Fin 2 ⊕ Fin 2))))) *
        ((towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ (μ + m) A
            ζ).det *
          (towerCoarseOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ (μ + m) A
            ζ).det) =
      Complex.exp (-(εv * ((towerSize L N (j + 1) : ℕ) : ℂ) ^ 3)) *
          (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (towerSize L N (j + 1))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
            (linkPhaseC q (chamberSeamField (towerSize L N (j + 1)) αχ)) i +
              (μ : ℂ) • 1).det⁻¹ *
        (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (towerSize L N (j + 1))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (towerSeamLinkField L (j + 1) N q αχ A ζ) i +
          ((μ + m : ℝ) : ℂ) • 1).det := by
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  have hb : ((blockPenaltyCoeff (L : ℝ) (j + 1) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (lt_of_lt_of_le (sub_pos.2 (inv_lt_one_of_one_lt₀ hL1))
      (sub_le_blockPenaltyCoeff hL1 (k := j + 1) (Nat.succ_le_succ (Nat.zero_le j)))).ne'
  have hLc : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  rw [det_towerBlockedOperator_mul_det_towerCoarseOperator L chamberGamma
    ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ (μ + m) A ζ hB, Matrix.det_smul]
  exact div_mul_pow_mul_eq hb hLc _ _ _ _ rfl

end SecondIdentity

/-- WITNESS: the all-mass mixture applies at the negative total lattice mass `1 + (-5) = -4`,
at the nonzero constant terminal field `1`, with `L = 3`, `ρ = 1`, one step (`N = 1`: the
one-site coarse torus). -/
example [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) 3)) (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (εv : ℂ) (qb : Fin (0 + 1) → ℝ) :
    towerDensity 3 b 1 q αχ 1 εv (-5) 0 1 qb (fun _ ↦ 1) =
      (Complex.exp (-(εv * ((towerSize 3 1 (0 + 1) : ℕ) : ℂ) ^ 3)) *
         (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (towerSize 3 1 (0 + 1))) chamberGamma
           ![6, 6 * √2, 6 * √2, 6] 1
           (linkPhaseC q (chamberSeamField (towerSize 3 1 (0 + 1)) αχ)) i +
             ((1 : ℝ) : ℂ) • 1).det⁻¹ /
        (((blockPenaltyCoeff ((3 : ℕ) : ℝ) (0 + 1) : ℝ) : ℂ) ^
            Fintype.card ((Fin 3 → ZMod 1) × (Fin 2 ⊕ Fin 2)) *
          ((3 : ℕ) : ℂ) ^ ((0 + 1) * Fintype.card
            (((Fin 3 → ZMod (towerSize 3 1 (0 + 1))) × SignedPerm (Fin 3)) ×
              (Fin 2 ⊕ Fin 2))))) •
        ∫ z in towerBox (Fin 3) 3 (κ := κ) (0 + 1) 1 qb,
          towerJointDensity 3 chamberGamma ![6, 6 * √2, 6 * √2, 6] 1 (0 + 1) 1 q αχ (1 + -5)
            (fun _ ↦ 1) (fun i l ↦ towerFluctOfBasis (Fin 3) 3 b (0 + 1) 1 z ⟨i, l⟩)
          ∂(Measure.pi fun _ ↦ gaussianReal 0 1) :=
  towerDensity_eq_smul_setIntegral_towerJointDensity 3 b 1 q αχ 1 εv (by norm_num)
    zero_le_one (-5) 0 1 qb (fun _ ↦ 1)

/-- WITNESS (non-constant data): the all-mass mixture at the negative total lattice mass
`1 + (-5) = -4` on the coarse torus of side `N = 2`, at the terminal field which is `1` on one
link `l₀` and `0` on every other link, with `L = 3`, `ρ = 1`, one step. -/
example [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) 3)) (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (εv : ℂ) (qb : Fin (0 + 1) → ℝ)
    [DecidableEq (LatticeLink (Fin 3 → ZMod 2) (Fin 3))]
    (l₀ : LatticeLink (Fin 3 → ZMod 2) (Fin 3)) :
    towerDensity 3 b 1 q αχ 1 εv (-5) 0 2 qb (Pi.single l₀ 1) =
      (Complex.exp (-(εv * ((towerSize 3 2 (0 + 1) : ℕ) : ℂ) ^ 3)) *
         (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (towerSize 3 2 (0 + 1))) chamberGamma
           ![6, 6 * √2, 6 * √2, 6] 1
           (linkPhaseC q (chamberSeamField (towerSize 3 2 (0 + 1)) αχ)) i +
             ((1 : ℝ) : ℂ) • 1).det⁻¹ /
        (((blockPenaltyCoeff ((3 : ℕ) : ℝ) (0 + 1) : ℝ) : ℂ) ^
            Fintype.card ((Fin 3 → ZMod 2) × (Fin 2 ⊕ Fin 2)) *
          ((3 : ℕ) : ℂ) ^ ((0 + 1) * Fintype.card
            (((Fin 3 → ZMod (towerSize 3 2 (0 + 1))) × SignedPerm (Fin 3)) ×
              (Fin 2 ⊕ Fin 2))))) •
        ∫ z in towerBox (Fin 3) 3 (κ := κ) (0 + 1) 2 qb,
          towerJointDensity 3 chamberGamma ![6, 6 * √2, 6 * √2, 6] 1 (0 + 1) 2 q αχ (1 + -5)
            (Pi.single l₀ 1) (fun i l ↦ towerFluctOfBasis (Fin 3) 3 b (0 + 1) 2 z ⟨i, l⟩)
          ∂(Measure.pi fun _ ↦ gaussianReal 0 1) :=
  towerDensity_eq_smul_setIntegral_towerJointDensity 3 b 1 q αχ 1 εv (by norm_num)
    zero_le_one (-5) 0 2 qb (Pi.single l₀ 1)

/-- WITNESS (the hypothesis of the reduction): at a positive total lattice mass `μ + m`, for
`ρ ≥ 0` and `L > 1`, `det B` is a unit at every point of the box, at every depth, side, radii
and terminal field. -/
example (L : ℕ) [NeZero L] {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L)) {ρ : ℝ} (hρ : 0 ≤ ρ) (hL : 1 < L)
    (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) {μ m : ℝ} (hm : 0 < μ + m) (j N : ℕ)
    [NeZero N] (qb : Fin (j + 1) → ℝ) (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) :
    ∀ᵐ z ∂((Measure.pi fun _ ↦ gaussianReal 0 1).restrict
        (towerBox (Fin 3) L (κ := κ) (j + 1) N qb)),
      IsUnit (towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ
        (μ + m) A (fun i l ↦ towerFluctOfBasis (Fin 3) L b (j + 1) N z ⟨i, l⟩)).det :=
  Filter.Eventually.of_forall fun _ ↦
    (isUnit_det_towerBlockedOperator_and_towerCoarseOperator_chamberGamma_standard L hρ hL
      (k := j + 1) (Nat.succ_le_succ (Nat.zero_le j)) N q αχ hm A _).1

end AbelianGauge

/-! ### Axiom guards -/

/-- info:
'AbelianGauge.mixtureConstant_mul_det_towerBlockedOperator_mul_det_towerCoarseOperator'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.mixtureConstant_mul_det_towerBlockedOperator_mul_det_towerCoarseOperator

/-- info:
'ExteriorAlgebra.WeightedEven.val_blockIntegral_exp_gaussianFormEven'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ExteriorAlgebra.WeightedEven.val_blockIntegral_exp_gaussianFormEven

/-- info:
'ExteriorAlgebra.WeightedEven.berezinPartial_exp_blockAction_eq_det_smul_exp_gaussianForm'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  ExteriorAlgebra.WeightedEven.berezinPartial_exp_blockAction_eq_det_smul_exp_gaussianForm

/-- info:
'ExteriorAlgebra.WeightedEven.blockIntegral_exp_gaussianFormEven_terminalMaps'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ExteriorAlgebra.WeightedEven.blockIntegral_exp_gaussianFormEven_terminalMaps

/-- info:
'AbelianGauge.towerJointDensity'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.towerJointDensity

/-- info:
'AbelianGauge.towerJointDensity_eq_det_smul_exp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.towerJointDensity_eq_det_smul_exp

/-- info:
'AbelianGauge.exists_polynomialModule_eval_towerJointDensity'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_polynomialModule_eval_towerJointDensity

/-- info:
'AbelianGauge.towerDensity_eq_smul_setIntegral_towerJointDensity'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.towerDensity_eq_smul_setIntegral_towerJointDensity

/-- info:
'AbelianGauge.towerDensity_eq_smul_setIntegral_towerBox_of_ae_isUnit'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.towerDensity_eq_smul_setIntegral_towerBox_of_ae_isUnit
