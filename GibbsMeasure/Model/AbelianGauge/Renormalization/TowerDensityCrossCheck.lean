/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerDensityMarginal

/-!
# The cross-check of the constant of the mixture by two routes

The constant of the mixture (`towerDensity_eq_smul_setIntegral_towerBox`),
`C = e^{-ε^v T³} det(D_0(A_χ) + μ)⁻¹ / (b_{j+1}^{n} L^{(j+1) d})`, is determined a second time,
and three different statements compare the two determinations.

TWO INDEPENDENT COMPUTATIONS OF THE COEFFICIENT OF `∫_{Box} det F`, `F = Σ Δ + μ + m` the fine
operator at the fine link field of the tower. THROUGH THE MIXTURE: the Berezin integral of
`C ∫ det B exp(-⟨Ψ̄, 𝒟 Ψ⟩)` is `C ∫ det B det 𝒟`, and the determinant identity of the tower
(`det_towerBlockedOperator_mul_det_towerCoarseOperator`, `det B det 𝒟 = b^{n} det(L^{j+1} F)`)
gives the coefficient `C b^{n} L^{(j+1) d} = e^{-ε^v T³} det(D_0(A_χ) + μ)⁻¹`
(`berezin_val_towerDensity_eq_mul_setIntegral_det`; the cancellation is algebraic, before the
integral; this theorem and `berezin_val_towerDensity_eq_mul_towerFineDensity_of_mixture` are
stated in `TowerDensityBerezin`, as the case of a positive lattice mass of the statement at
every real mass). BY THE BLOCK MARGINALS (`TowerDensityMarginal`, which uses neither the mixture's
constant nor the weight identity nor `𝒟`; the mixture enters it only through the continuity
that gives integrability): `∫ dΨ 𝓕_{j+1} = (det 𝒟_M[1] / det 𝒟_M[A_χ]) Y_{j+1}`, `Y` the
carrier's `towerFineDensity`, whose fine weight is `e^{-ε^v T³} det F / det 𝒟_M[1]`, so the
coefficient is `(det 𝒟_M[1] / det 𝒟_M[A_χ]) (e^{-ε^v T³} / det 𝒟_M[1])`.

THE THREE STATEMENTS. (1) THE NAMED EQUALITY OF THE TWO PREFACTORS, scalars before any
integral: `mixtureConstant_mul_eq_marginalConstant` (real vacuum energy, `ρ ≥ 0`, `μ > 0`,
`L > 1`). (2) THE TWO RIGHT SIDES ARE EQUAL, by the closed form of the fine weight alone
(`mul_towerFineDensity_eq_mul_setIntegral_det`: real vacuum energy, `ρ ≥ 0`, `μ > 0`, every
lattice mass). (3) THE VALUE OF THE BLOCK MARGINALS DERIVED A SECOND TIME, through the mixture
(`berezin_val_towerDensity_eq_mul_towerFineDensity_of_mixture`): an equality of Berezin
integrals (marginal values), not of the bare constants, and by itself it determines no
coefficient. Neither route sees the phases of the steps (no Berezin integral does).

* `AbelianGauge.apply_val_integral`, `AbelianGauge.berezin_val_smul_exp_gaussianFormEven`: a
  linear functional commutes with the box integral; the Berezin integral of `c exp(-⟨Ψ̄, D Ψ⟩)`;
* `AbelianGauge.div_mul_pow_mul_eq`, `AbelianGauge.div_mul_mul_div_eq`,
  `AbelianGauge.div_mul_div_cancel_left_eq`: three field identities;
* `AbelianGauge.mul_towerFineDensity_eq_mul_setIntegral_det`: the two right sides agree;
* `AbelianGauge.mixtureConstant_mul_eq_marginalConstant`: the two prefactors are equal.

## References

* QED3_supplement.tex: Theorem 5.16, proof, Steps 4 and 5 (l.4536–4557).
-/

@[expose] public section

noncomputable section

open Matrix Finset MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm CubicalCell
open scoped ComplexOrder

namespace AbelianGauge

open Extraction

/-- **A linear functional of the even algebra commutes with a Bochner integral** of an
integrable family. -/
theorem apply_val_integral {X : Type*} [MeasurableSpace X] {ν : Measure X} {κ : Type*}
    [Fintype κ] [LinearOrder κ] (ℓ : ExteriorAlgebra ℂ ((κ ×ₗ Fin 2) → ℂ) →ₗ[ℂ] ℂ)
    {f : X → WeightedEven (Pi.basisFun ℂ (κ ×ₗ Fin 2)) 1} (hf : Integrable f ν) :
    ℓ (WeightedEven.val _ 1 (∫ x, f x ∂ν)) = ∫ x, ℓ (WeightedEven.val _ 1 (f x)) ∂ν :=
  ((LinearMap.toContinuousLinearMap (ℓ.comp (WeightedEven.val _ 1).toLinearMap)).integral_comp_comm
    hf).symm

/-- **The Berezin integral of `c exp(-⟨Ψ̄, D Ψ⟩)` is `c det D`.** -/
theorem berezin_val_smul_exp_gaussianFormEven {κ : Type*} [Fintype κ] [LinearOrder κ]
    [DecidableEq κ] (c : ℂ) (D : Matrix κ κ ℂ) :
    berezin (Pi.basisFun ℂ (κ ×ₗ Fin 2))
        (WeightedEven.val _ 1 (c • NormedSpace.exp (WeightedEven.gaussianFormEven 1 D))) =
      c * D.det := by
  have hval : WeightedEven.val _ 1 (NormedSpace.exp (WeightedEven.gaussianFormEven 1 D)) =
      IsNilpotent.exp (gaussianForm D) := by
    simpa using WeightedEven.val_exp_gaussianFormEven_add (w := 1) D 0
  rw [map_smul, map_smul, hval, berezin_exp_gaussianForm, smul_eq_mul]
  exact congrArg (c * ·) (det_eq_det_of_decidableEq _ _ D)

/-- A field identity: the constant of the mixture against the factors of the determinant
identity of the tower. -/
theorem div_mul_pow_mul_eq {E b l X : ℂ} (hb : b ≠ 0) (hl : l ≠ 0) (n k d d' : ℕ)
    (hd : d' = d) :
    E / (b ^ n * l ^ (k * d)) * (b ^ n * ((l ^ k) ^ d' * X)) = E * X := by
  subst hd
  rw [pow_mul, div_mul_eq_mul_div,
    div_eq_iff (mul_ne_zero (pow_ne_zero _ hb) (pow_ne_zero _ (pow_ne_zero _ hl)))]
  ring

/-- A field identity: the reference ratio against the fine weight. -/
theorem div_mul_mul_div_eq {d₁ dS dS' e e' X X' : ℂ} (h₁ : d₁ ≠ 0) (hS : dS = dS')
    (he : e = e') (hX : X = X') :
    d₁ / dS * (e * X / d₁) = e' * dS'⁻¹ * X' := by
  subst hS he hX
  rw [div_eq_mul_inv, div_eq_mul_inv]
  calc d₁ * dS⁻¹ * (e * X * d₁⁻¹) = d₁ * d₁⁻¹ * (e * dS⁻¹ * X) := by ring
    _ = e * dS⁻¹ * X := by rw [mul_inv_cancel₀ h₁, one_mul]

section CrossCheck

variable (L : ℕ) [NeZero L] [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
  [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] {κb : Type*} [Fintype κb]
  (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (ρ q : ℝ)
  (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (μ m : ℝ)

omit [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
  [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] in
/-- **The two right sides agree** (QED3_supplement.tex l.4549–4557 against the box density of
the source's terminal measure): for a real vacuum energy, `ρ ≥ 0` and a positive reference mass
`μ`, at every lattice mass `μ + m`, depth, radii and terminal field, the value of the block
marginals, `(det 𝒟_M[1] / det 𝒟_M[A_χ]) Y_{j+1}(A)`, equals the value through the mixture,
`e^{-ε^v T³} det(D_0(A_χ) + μ)⁻¹ ∫_{Box} det F(A, z) dμ_I(z)`, by the closed form of the fine
weight (`fineWeight_eq_exp_mul_det_div`) alone. -/
theorem mul_towerFineDensity_eq_mul_setIntegral_det (hρ : 0 ≤ ρ) (hμ : 0 < μ) (εv : ℝ)
    (j N : ℕ) [NeZero N] (qb : Fin (j + 1) → ℝ) (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) :
    (chamberDiracC (n := 2) (ZMod.torusCast (towerSize L N (j + 1))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
            (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ) 1).det /
          (chamberDiracC (n := 2) (ZMod.torusCast (towerSize L N (j + 1))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
            (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ)
            (linkPhaseC q (chamberSeamField (towerSize L N (j + 1)) αχ))).det *
        towerFineDensity L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ bE (j + 1) N qb εv q
          (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ) m
          (chamberSeamField (towerSize L N (j + 1)) αχ) A =
      (Complex.exp (-((εv : ℂ) * ((towerSize L N (j + 1) : ℕ) : ℂ) ^ 3)) *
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
  have h₁ := (det_chamberDiracC_chamberGamma_one_pos (towerSize L N (j + 1)) hρ hμ).ne'
  rw [towerFineDensity, ← integral_const_mul, ← integral_const_mul]
  refine congrArg (MeasureTheory.integral _) (funext fun z ↦ ?_)
  rw [fineWeight]
  refine div_mul_mul_div_eq h₁ ?_ ?_ ?_
  · rw [chamberDiracC_eq_sum_bondDifferenceC_add_mass _ _ _ _ _ _ sum_smul_bondDirection_standard]
  · rw [Complex.ofReal_exp]
    congr 1
    simp [ZMod.card]
  · rw [show ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ + m =
        ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + (μ + m) by ring,
      chamberDiracC_eq_sum_bondDifferenceC_add_mass _ _ _ _ _ _ sum_smul_bondDirection_standard]
    rfl

end CrossCheck

/-- A field identity: `a / b * (c / a) = c b⁻¹` for `a ≠ 0`. -/
theorem div_mul_div_cancel_left_eq {a b c : ℂ} (ha : a ≠ 0) : a / b * (c / a) = c * b⁻¹ := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  calc a * b⁻¹ * (c * a⁻¹) = a * a⁻¹ * (c * b⁻¹) := by ring
    _ = c * b⁻¹ := by rw [mul_inv_cancel₀ ha, one_mul]

/-- **The two prefactors of the cross-check are equal** (QED3_supplement.tex l.4549–4557), as
scalars, before any integral: for a real vacuum energy, `ρ ≥ 0`, `μ > 0` and `L > 1`, at every
charge, character and depth, the constant of the mixture times `b_{j+1}^{n} L^{(j+1) d}` (the
coefficient of `∫ det F` through the mixture, `berezin_val_towerDensity_eq_mul_setIntegral_det`)
equals `det 𝒟_M[1] / det 𝒟_M[A_χ]` times the constant factor `e^{-ε^v T³} / det 𝒟_M[1]` of the
fine weight (the coefficient of `∫ det F` by the block marginals,
`berezin_val_towerDensity_eq_mul_towerFineDensity` with `fineWeight`), `M = ρ/2 Σ w + μ`, `T` the
side of the fine torus. -/
theorem mixtureConstant_mul_eq_marginalConstant (L : ℕ) [NeZero L] (hL : 1 < L) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) {μ : ℝ} (hμ : 0 < μ) (εv : ℝ)
    (j N : ℕ) [NeZero N] :
    (Complex.exp (-((εv : ℂ) * ((towerSize L N (j + 1) : ℕ) : ℂ) ^ 3)) *
          (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (towerSize L N (j + 1))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
            (linkPhaseC q (chamberSeamField (towerSize L N (j + 1)) αχ)) i + (μ : ℂ) • 1).det⁻¹ /
        (((blockPenaltyCoeff (L : ℝ) (j + 1) : ℝ) : ℂ) ^
            Fintype.card ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) *
          (L : ℂ) ^ ((j + 1) * Fintype.card
            (((Fin 3 → ZMod (towerSize L N (j + 1))) × SignedPerm (Fin 3)) ×
              (Fin 2 ⊕ Fin 2))))) *
      (((blockPenaltyCoeff (L : ℝ) (j + 1) : ℝ) : ℂ) ^
            Fintype.card ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) *
          (L : ℂ) ^ ((j + 1) * Fintype.card
            (((Fin 3 → ZMod (towerSize L N (j + 1))) × SignedPerm (Fin 3)) ×
              (Fin 2 ⊕ Fin 2)))) =
      (chamberDiracC (n := 2) (ZMod.torusCast (towerSize L N (j + 1))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
            (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ) 1).det /
          (chamberDiracC (n := 2) (ZMod.torusCast (towerSize L N (j + 1))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
            (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ)
            (linkPhaseC q (chamberSeamField (towerSize L N (j + 1)) αχ))).det *
        (((Real.exp (-(εv * Fintype.card (Fin 3 → ZMod (towerSize L N (j + 1))))) : ℝ) : ℂ) /
          (chamberDiracC (n := 2) (ZMod.torusCast (towerSize L N (j + 1))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
            (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ) 1).det) := by
  have h₁ := (det_chamberDiracC_chamberGamma_one_pos (towerSize L N (j + 1)) hρ hμ).ne'
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  have hb : ((blockPenaltyCoeff (L : ℝ) (j + 1) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (lt_of_lt_of_le (sub_pos.2 (inv_lt_one_of_one_lt₀ hL1))
      (sub_le_blockPenaltyCoeff hL1 (k := j + 1) (Nat.succ_le_succ (Nat.zero_le j)))).ne'
  have hLc : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have hS : (chamberDiracC (n := 2) (ZMod.torusCast (towerSize L N (j + 1))) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ
        (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ)
        (linkPhaseC q (chamberSeamField (towerSize L N (j + 1)) αχ))).det =
      (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (towerSize L N (j + 1))) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ
        (linkPhaseC q (chamberSeamField (towerSize L N (j + 1)) αχ)) i + (μ : ℂ) • 1).det := by
    rw [chamberDiracC_eq_sum_bondDifferenceC_add_mass _ _ _ _ _ _ sum_smul_bondDirection_standard]
  have he : ((Real.exp (-(εv * Fintype.card (Fin 3 → ZMod (towerSize L N (j + 1))))) : ℝ) : ℂ) =
      Complex.exp (-((εv : ℂ) * ((towerSize L N (j + 1) : ℕ) : ℂ) ^ 3)) := by
    rw [Complex.ofReal_exp]
    congr 1
    simp [ZMod.card]
  rw [div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero _ hb) (pow_ne_zero _ hLc)), hS, he]
  exact (div_mul_div_cancel_left_eq h₁).symm

end AbelianGauge

/-! ### Axiom guards -/

/-- info:
'AbelianGauge.mul_towerFineDensity_eq_mul_setIntegral_det'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.mul_towerFineDensity_eq_mul_setIntegral_det

/-- info:
'AbelianGauge.apply_val_integral'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.apply_val_integral

/-- info:
'AbelianGauge.berezin_val_smul_exp_gaussianFormEven'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.berezin_val_smul_exp_gaussianFormEven

/-- info:
'AbelianGauge.div_mul_pow_mul_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.div_mul_pow_mul_eq

/-- info:
'AbelianGauge.div_mul_mul_div_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.div_mul_mul_div_eq

/-- info:
'AbelianGauge.div_mul_div_cancel_left_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.div_mul_div_cancel_left_eq

/-- info:
'AbelianGauge.mixtureConstant_mul_eq_marginalConstant'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.mixtureConstant_mul_eq_marginalConstant
