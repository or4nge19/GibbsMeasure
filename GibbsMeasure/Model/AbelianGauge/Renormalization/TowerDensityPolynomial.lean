/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerDensityContinuous
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelZeroIntegratedStep
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.BlockTransformPolynomial
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpPolynomialModule

/-!
# The density of the photon tower is a polynomial in the added mass

QED3_supplement.tex l.5139-5190 (Proposition 6.2, proof, Step 1) asserts the mixture of the
density of the tower "whatever the sign of" the total mass. The carrier proves the mixture at a
positive lattice mass (`towerDensity_eq_smul_setIntegral_towerBox`). This file supplies the
ingredient of the continuation to every real mass: for fixed data the density is a polynomial in
the real added mass `m`, with a degree bound that does not depend on the terminal field.

* `AbelianGauge.exists_polynomialModule_eval_chamberLevelZeroDensity`: the level-zero density
  at EVERY complex added mass, for every field, connection, polymer family and activity;
* `AffineSignedPerm.exists_stepTransform_eval_eq`: a block transformation of a polynomial family
  whose values at `d` distinct parameters are continuous on its box is a polynomial;
* `AbelianGauge.continuous_linkTransport_towerField_cons`: the level-zero field of the one-step
  tower is continuous in the photon coordinates;
* `AbelianGauge.exists_polynomialModule_eval_towerStepDensity`: the level-one density;
* `AbelianGauge.exists_polynomialModule_eval_towerDensity`: the density of `j + 1` steps, for
  `L > 1` and `ρ ≥ 0`, at every real added mass, by induction on the steps; the continuity of
  the inner densities at `d` positive lattice masses (`continuous_towerDensity`) makes their
  coefficients continuous.

No sign, size or invertibility condition on the added mass is assumed.

## References

* QED3_supplement.tex: Proposition 6.2, proof, Step 1 (l.5139-5184); Theorem 5.16, proof,
  Steps 4 and 5 (l.4536-4557) and Step 6 (l.4559-4561), the print's own continuation.
-/

@[expose] public section

noncomputable section

open Matrix Finset MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm CubicalCell

namespace AffineSignedPerm

/-- **A block transformation of a polynomial family of densities is a polynomial**: if all
coefficients of `P ζ` vanish from degree `d` on and the values of `P` at `d` distinct parameters
are continuous on the box `[-p₀, p₀]^Λ`, then one polynomial `Q`, with the same degree bound,
gives the block transformation of `ζ ↦ eval r (P ζ)` at EVERY parameter `r`. -/
theorem exists_stepTransform_eval_eq {s B B' Λ : Type*} [DecidableEq s] [Fintype s]
    [Fintype B] [LinearOrder (B × s)] [DecidableEq B'] [Fintype B']
    [LinearOrder (B' × s)] [Fintype Λ] (ck : ℂ) (p₀ : ℝ) (π : B → B') (χ : B → ℂˣ) (bL : ℝ)
    (L : ℕ) (ω : B' → ℂˣ) {d : ℕ} {t : Fin d → ℂ} (ht : Function.Injective t)
    {P : (Λ → ℝ) → PolynomialModule ℂ (WeightedEven (Pi.basisFun ℂ ((B × s) ×ₗ Fin 2)) 1)}
    (hP : ∀ ζ n, d ≤ n → (P ζ).coeff n = 0)
    (hc : ∀ i, ContinuousOn (fun ζ ↦ PolynomialModule.eval (t i) (P ζ))
      (Set.univ.pi fun _ ↦ Set.Icc (-p₀) p₀)) :
    ∃ Q : PolynomialModule ℂ (WeightedEven (Pi.basisFun ℂ ((B' × s) ×ₗ Fin 2)) 1),
      (∀ n, d ≤ n → Q.coeff n = 0) ∧ ∀ r : ℂ,
        stepTransform (s := s) ck p₀ π χ bL L ω (fun ζ ↦ PolynomialModule.eval r (P ζ)) =
          PolynomialModule.eval r Q := by
  simp only [stepTransform]
  exact WeightedEven.exists_blockTransform_eval_eq 1 1 ck
    (Measure.pi fun _ : Λ ↦ gaussianReal 0 1) (isCompact_univ_pi fun _ ↦ isCompact_Icc) _ _ _ _ _
    ht hP hc

end AffineSignedPerm

namespace AbelianGauge

open Extraction

/-- **The level-zero density is a polynomial in the added mass**: for all data there is a
degree bound `d` such that at every real terminal field `A` and complex connection `C` one
polynomial, with coefficients vanishing from degree `d` on, gives the level-zero density at
EVERY complex added mass `m`. The bound is the nilpotency of the Gaussian form of `48⁻¹`. -/
theorem exists_polynomialModule_eval_chamberLevelZeroDensity (ρ μ : ℝ) (T : ℕ) [NeZero T]
    (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (εv : ℂ) {Cb : Type*}
    (Pol : Finset (Finset Cb)) (𝔓 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) → ℂ)
    [LinearOrder (ChamberSite T × (Fin 2 ⊕ Fin 2))] :
    ∃ d : ℕ, ∀ (A : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ)
      (C : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ),
      ∃ p : PolynomialModule ℂ
          (WeightedEven (Pi.basisFun ℂ ((ChamberSite T × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1),
        (∀ n, d ≤ n → p.coeff n = 0) ∧ ∀ m : ℂ,
          chamberLevelZeroDensity ρ μ T q αχ εv m Pol 𝔓 A C = PolynomialModule.eval m p := by
  obtain ⟨d, hd⟩ := isNilpotent_gaussianForm ((48 : ℂ)⁻¹ •
    (1 : Matrix (ChamberSite T × (Fin 2 ⊕ Fin 2)) (ChamberSite T × (Fin 2 ⊕ Fin 2)) ℂ))
  have hb : (WeightedEven.gaussianFormEven 1 ((48 : ℂ)⁻¹ •
      (1 : Matrix (ChamberSite T × (Fin 2 ⊕ Fin 2)) (ChamberSite T × (Fin 2 ⊕ Fin 2)) ℂ))) ^ d =
        0 :=
    WeightedEven.val_injective _ _ (by rw [map_pow, WeightedEven.val_gaussianFormEven, hd,
      map_zero])
  refine ⟨d, fun A C ↦ ?_⟩
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q ((fun l ↦ (A l : ℂ)) + C + chamberSeamField T αχ))
        i := ⟨_, rfl⟩
  obtain ⟨S₀, hS₀⟩ : ∃ S₀, S₀ = ∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q (chamberSeamField T αχ)) i := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = -(εv * (T : ℂ) ^ 3) + ∑ X ∈ Pol, 𝔓 X C := ⟨_, rfl⟩
  have hsplit (m : ℂ) : WeightedEven.gaussianFormEven 1 ((48 : ℂ)⁻¹ • (S + ((μ : ℂ) + m) • 1)) =
      WeightedEven.gaussianFormEven 1 ((48 : ℂ)⁻¹ • (S + (μ : ℂ) • 1)) +
        m • WeightedEven.gaussianFormEven 1 ((48 : ℂ)⁻¹ • 1) := by
    refine WeightedEven.val_injective _ _ ?_
    rw [map_add, map_smul]
    simp only [WeightedEven.val_gaussianFormEven]
    rw [← gaussianForm_smul, ← gaussianForm_add]
    congr 1
    module
  refine ⟨∑ j ∈ Finset.range d, PolynomialModule.single ℂ j
      ((((48 : ℂ)⁻¹ • (S₀ + (μ : ℂ) • 1)).det⁻¹ * Complex.exp c) • (((j.factorial : ℂ)⁻¹) •
        (NormedSpace.exp (WeightedEven.gaussianFormEven 1 ((48 : ℂ)⁻¹ • (S + (μ : ℂ) • 1))) *
          WeightedEven.gaussianFormEven 1 ((48 : ℂ)⁻¹ • 1) ^ j))),
    fun n hn ↦ PolynomialModule.coeff_sum_range_single_eq_zero hn _, fun m ↦ ?_⟩
  rw [chamberLevelZeroDensity, ← hS, ← hS₀, ← hc, WeightedEven.gaussianDensity, add_zero,
    hsplit m, NormedSpace.exp_add_smul_eq_eval (Commute.all _ _) hb m]
  simp only [map_sum, PolynomialModule.eval_single, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ smul_comm _ _ _

/-- **The level-zero field of the one-step tower is continuous in the photon coordinates**:
`z ↦ A_0^↓(A, E₀ z)` read on the fine torus `(ℤ/T)³`, `T = L N`. -/
theorem continuous_linkTransport_towerField_cons (L : ℕ) [NeZero L] (N : ℕ) [NeZero N] {T : ℕ}
    (hT : towerSize L N 1 = T) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) :
    Continuous fun z : (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N → ℝ ↦
      linkTransport hT (towerField (Fin 3) L 1 N A (TowerFluct.cons (sliceBasis N bE *ᵥ z) 0)) := by
  have h : (fun z : (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N → ℝ ↦
      linkTransport hT (towerField (Fin 3) L 1 N A (TowerFluct.cons (sliceBasis N bE *ᵥ z) 0))) =
      fun z ↦ linkTransport hT (linkTransport (towerSize_succ' (L := L) (N := N) 0).symm
        (blockMinimizer L N 0 A + sliceSqrt (Fin 3) L N 0 *ᵥ (sliceBasis N bE *ᵥ z))) :=
    funext fun z ↦ by rw [towerField_succ, TowerFluct.head_cons, towerField_zero_levels]
  rw [h]
  exact (LinearMap.continuous_of_finiteDimensional (linkTransport (ι := Fin 3) hT).toLinearMap).comp
    ((LinearMap.continuous_of_finiteDimensional (linkTransport (ι := Fin 3)
      (towerSize_succ' (L := L) (N := N) 0).symm).toLinearMap).comp
        (continuous_const.add (continuous_const.matrix_mulVec
          (continuous_const.matrix_mulVec continuous_id))))

/-- **The level-one density is a polynomial in the added mass**: for all data there is a degree
bound `d` such that at every terminal field `A` one polynomial, with coefficients vanishing from
degree `d` on, gives `towerStepDensity` at EVERY real added mass `m`. -/
theorem exists_polynomialModule_eval_towerStepDensity (L : ℕ) [NeZero L] (N : ℕ) [NeZero N]
    [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))] {T : ℕ} [NeZero T]
    [LinearOrder (ChamberSite T × (Fin 2 ⊕ Fin 2))] (hT : towerSize L N 1 = T) {κb : Type*}
    [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (ρ p₀ q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (μ : ℝ) (εv : ℂ) :
    ∃ d : ℕ, ∀ A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ,
      ∃ p : PolynomialModule ℂ
          (WeightedEven (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1),
        (∀ n, d ≤ n → p.coeff n = 0) ∧ ∀ m : ℝ,
          towerStepDensity L N hT bE ρ p₀ q αχ μ εv m A = PolynomialModule.eval (m : ℂ) p := by
  obtain ⟨d, hd⟩ := exists_polynomialModule_eval_chamberLevelZeroDensity ρ μ T q αχ εv
    (∅ : Finset (Finset Unit)) (fun _ _ ↦ 0)
  refine ⟨d, fun A ↦ ?_⟩
  choose P hP0 hP using fun z : (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N → ℝ ↦
    hd (linkTransport hT (towerField (Fin 3) L 1 N A (TowerFluct.cons (sliceBasis N bE *ᵥ z) 0)))
      0
  have ht : Function.Injective fun i : Fin d ↦ ((i : ℕ) : ℂ) :=
    fun i i' h ↦ Fin.ext (Nat.cast_injective (R := ℂ) h)
  have hfield := continuous_linkTransport_towerField_cons L N hT bE A
  have hc (i : Fin d) : ContinuousOn (fun z ↦ PolynomialModule.eval ((i : ℕ) : ℂ) (P z))
      (Set.univ.pi fun _ ↦ Set.Icc (-p₀) p₀) := by
    refine ((continuous_chamberLevelZeroDensity ρ μ T q αχ εv ((i : ℕ) : ℂ)
      (∅ : Finset (Finset Unit)) (fun _ _ ↦ 0) 0).comp hfield).continuousOn.congr fun z _ ↦ ?_
    exact (hP z _).symm
  obtain ⟨Q, hQ0, hQ⟩ := exists_stepTransform_eval_eq (s := Fin 2 ⊕ Fin 2) 1 p₀
    (fun x : ChamberSite T ↦
      torusBlockIndex L N (siteCast (hT.symm.trans (towerSize_one L N)) x.1))
    (fun x ↦ chamberStepBlockPhase L 0 N q αχ ((towerCurlScale L (Fin 3) 1)⁻¹ • A) 0
      (siteCast (hT.symm.trans (towerSize_one L N)) x.1)) (1 / L) L
    (chamberStepOutgoingPhase L 0 N q ((towerCurlScale L (Fin 3) 1)⁻¹ • A)) ht hP0 hc
  refine ⟨Q, hQ0, fun m ↦ ?_⟩
  rw [towerStepDensity]
  simp only [hP]
  exact hQ m

section TowerPolynomial

variable (L : ℕ) [NeZero L] [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
  [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] {κb : Type*} [Fintype κb]
  (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (ρ q : ℝ)
  (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (μ : ℝ) (εv : ℂ)

/-- **The density of the tower is a polynomial in the added mass** (the continuation ingredient
of QED3_supplement.tex l.5139-5190, Proposition 6.2, Step 1): for `L > 1` and `ρ ≥ 0`, at every
reference mass `μ`, vacuum energy, depth, side and radii there is a degree bound `d` such that at
every terminal field `A` one polynomial, with coefficients vanishing from degree `d` on, gives
`towerDensity` at EVERY real added mass `m`. -/
theorem exists_polynomialModule_eval_towerDensity (hL : 1 < L) (hρ : 0 ≤ ρ) :
    ∀ (j N : ℕ) [NeZero N] (qb : Fin (j + 1) → ℝ), ∃ d : ℕ,
      ∀ A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ,
        ∃ p : PolynomialModule ℂ
            (WeightedEven (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1),
          (∀ n, d ≤ n → p.coeff n = 0) ∧ ∀ m : ℝ,
            towerDensity L bE ρ q αχ μ εv m j N qb A = PolynomialModule.eval (m : ℂ) p
  | 0, N, _, qb => by
    obtain ⟨d, hd⟩ := exists_polynomialModule_eval_towerStepDensity L N rfl bE ρ (qb 0) q αχ μ εv
    exact ⟨d, fun A ↦ (hd A).imp fun p hp ↦ ⟨hp.1, fun m ↦
      (towerDensity_zero L bE ρ q αχ μ εv m N qb A).trans (hp.2 m)⟩⟩
  | j + 1, N, _, qb => by
    obtain ⟨d, hd⟩ := exists_polynomialModule_eval_towerDensity hL hρ j (L * N) (Fin.tail qb)
    choose P hP0 hP using hd
    refine ⟨d, fun A ↦ ?_⟩
    have hA : Continuous fun z₀ : (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N → ℝ ↦
        blockMinimizer L N (j + 1) A + sliceSqrt (Fin 3) L N (j + 1) *ᵥ (sliceBasis N bE *ᵥ z₀) :=
      continuous_const.add (continuous_const.matrix_mulVec
        (continuous_const.matrix_mulVec continuous_id))
    have ht : Function.Injective fun i : Fin d ↦ (((|μ| + 1 + ((i : ℕ) : ℝ) : ℝ)) : ℂ) :=
      fun i i' h ↦ by
        have h' : |μ| + 1 + ((i : ℕ) : ℝ) = |μ| + 1 + ((i' : ℕ) : ℝ) :=
          Complex.ofReal_injective h
        exact Fin.ext (by exact_mod_cast add_left_cancel h')
    have hc (i : Fin d) : ContinuousOn (fun z₀ ↦ PolynomialModule.eval
        (((|μ| + 1 + ((i : ℕ) : ℝ) : ℝ)) : ℂ)
        (P (blockMinimizer L N (j + 1) A + sliceSqrt (Fin 3) L N (j + 1) *ᵥ
          (sliceBasis N bE *ᵥ z₀)))) (Set.univ.pi fun _ ↦ Set.Icc (-(qb 0)) (qb 0)) := by
      have hm : 0 < μ + (|μ| + 1 + ((i : ℕ) : ℝ)) := by
        have h1 := neg_abs_le μ
        have h2 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
      refine ((continuous_towerDensity L bE ρ q αχ μ εv (|μ| + 1 + ((i : ℕ) : ℝ)) hL hρ hm j
        (L * N) (Fin.tail qb)).comp hA).continuousOn.congr fun z₀ _ ↦ ?_
      exact (hP _ _).symm
    obtain ⟨Q, hQ0, hQ⟩ := exists_stepTransform_eval_eq (s := Fin 2 ⊕ Fin 2) 1 (qb 0)
      (torusBlockIndex L N)
      (chamberStepBlockPhase L (j + 1) N (q * towerCurlScale L (Fin 3) (j + 1))
        ((towerCurlScale L (Fin 3) (j + 1))⁻¹ • αχ)
        ((towerCurlScale L (Fin 3) (j + 1 + 1))⁻¹ • A) 0)
      (1 / L) L
      (chamberStepOutgoingPhase L (j + 1) N (q * towerCurlScale L (Fin 3) (j + 1))
        ((towerCurlScale L (Fin 3) (j + 1 + 1))⁻¹ • A)) ht
      (P := fun z₀ ↦ P (blockMinimizer L N (j + 1) A + sliceSqrt (Fin 3) L N (j + 1) *ᵥ
        (sliceBasis N bE *ᵥ z₀))) (fun z₀ ↦ hP0 _) hc
    refine ⟨Q, hQ0, fun m ↦ ?_⟩
    rw [towerDensity_succ]
    simp only [hP]
    exact hQ m

end TowerPolynomial

end AbelianGauge

/-! ### Axiom guards -/

/-- info:
'AffineSignedPerm.exists_stepTransform_eval_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AffineSignedPerm.exists_stepTransform_eval_eq

/-- info:
'AbelianGauge.exists_polynomialModule_eval_chamberLevelZeroDensity'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_polynomialModule_eval_chamberLevelZeroDensity

/-- info:
'AbelianGauge.continuous_linkTransport_towerField_cons'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.continuous_linkTransport_towerField_cons

/-- info:
'AbelianGauge.exists_polynomialModule_eval_towerStepDensity'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_polynomialModule_eval_towerStepDensity

/-- info:
'AbelianGauge.exists_polynomialModule_eval_towerDensity'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_polynomialModule_eval_towerDensity
