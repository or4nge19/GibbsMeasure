/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerStepDensity
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerDensityReading
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerCoarseOperatorPositiveMass

/-!
# The reading number of the one-step tower

The reading number of the tower is ONE definition, `AbelianGauge.towerReading`
(`TowerDensityReading`); at one step it is its value with no step below the top, `j = 0`. This
file has no definition. Its statements are about the reading (`quadraticReading`) of the
level-one density `AbelianGauge.towerStepDensity` at any spelling `hT : towerSize L N 1 = T` of
the fine torus and any orders of the generators, and about `towerReading` at `j = 0`:

* `AbelianGauge.quadraticReading_val_towerStepDensity_eq_of_add_eq`: for `ρ ≥ 0` and positive
  reference masses the reading depends on the reference mass, the vacuum energy and the added
  mass through the lattice mass only, at EVERY real lattice mass (the scalar law of the density);
* `AbelianGauge.quadraticReading_val_towerStepDensity_eq`, `AbelianGauge.towerReading_zero_eq`:
  for `ρ ≥ 0`, `L > 1`, a positive reference mass and a positive lattice mass it is the mean of
  `⟨v, 𝒟(ζ) v⟩` over the box with the weight `det G_0(ζ)` (QED3_supplement.tex l.4448–4451 for
  one step);
* `AbelianGauge.quadraticReading_val_towerStepDensity_eq_towerReading`: on that domain the
  reading of the level-one density at any spelling and any orders, at `(μ, ε^v, m)`, is
  `towerReading` at `j = 0` at any `(μ', ε^v', m')` with `μ' > 0` and the same lattice mass;
* `AbelianGauge.towerReading_zero_charge_zero`: at charge zero, a positive radius and a vector
  constant in the site it is `(b_1 μ' / (μ' + b_1)) ⟨v, v⟩`, `μ' = L (μ + m)`.

The logarithm at one step is the case `j = 0` of `towerDensity_eq_smul_exp_seriesLog`, and at
any spelling `towerStepDensity_eq_smul_exp_seriesLog`. Where the scalar part of the density
vanishes the reading is the value `0` of the division by zero; the scalar part is proved not to
vanish for `ρ ≥ 0`, `L > 1`, a positive radius, a positive reference mass and a positive lattice
mass only. At a lattice mass `μ + m ≤ 0` the reading may be that `0`.

## References

* QED3_supplement.tex: Theorem 5.16 (l.4439–4466); Proposition 6.3 (b) (l.4938–4949) and its
  proof, Steps 1 and 2 (l.4968–5019).
-/

@[expose] public section

noncomputable section

open Matrix Finset MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm CubicalCell
open scoped ComplexOrder

namespace AbelianGauge

open Extraction

/-! ### The reading of the level-one density at any spelling and any orders -/

section StepReading

variable (L : ℕ) [NeZero L] (N : ℕ) [NeZero N]
  [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))] {T : ℕ} [NeZero T]
  [LinearOrder (ChamberSite T × (Fin 2 ⊕ Fin 2))] (hT : towerSize L N 1 = T) {κb : Type*}
  [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))

/-- **The reading of the level-one density does not depend on the reference mass or on the
vacuum energy, at every real lattice mass** (QED3_supplement.tex l.4968–4983: the level-zero
density is a positive number times `exp{-⟨Ψ̄, (D_{A_0} + tη) Ψ⟩}`, "each map `𝐓_j` is linear",
"up to a positive factor"): at any spelling of the fine torus and any orders of the generators,
for `ρ ≥ 0`, positive reference masses `μ`, `μ'` and real added masses with one lattice mass
`μ + m = μ' + m'`, of any sign, the readings are equal, whatever the vacuum energies. Where the
scalar part vanishes both are `0`. -/
theorem quadraticReading_val_towerStepDensity_eq_of_add_eq {ρ : ℝ} (hρ : 0 ≤ ρ) (p₀ q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) {μ μ' : ℝ} (hμ : 0 < μ) (hμ' : 0 < μ') (εv εv' : ℂ)
    {m m' : ℝ} (h : μ + m = μ' + m') (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (v : (Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2) → ℂ) :
    quadraticReading v
        (WeightedEven.val _ 1 (towerStepDensity L N hT bE ρ p₀ q αχ μ εv m A)) =
      quadraticReading v
        (WeightedEven.val _ 1 (towerStepDensity L N hT bE ρ p₀ q αχ μ' εv' m' A)) := by
  obtain ⟨c, hc, hX⟩ :=
    exists_ne_zero_towerStepDensity_eq_smul L N hT bE hρ q αχ hμ hμ' h εv εv'
  rw [hX p₀ A, map_smul, quadraticReading_smul v hc]

/-- **The reading of the level-one density is the mean of the quadratic form of its coarse
operator over the box, with the weight `det G_0`** (QED3_supplement.tex l.4448–4451 and
l.4458–4465 for one step; l.4985–4994 at `k = 1`): at any spelling of the fine torus and any
orders of the generators, for `ρ ≥ 0`, `L > 1`, a positive reference mass `μ` and a positive
lattice mass `μ + m`, at every charge, character, vacuum energy, terminal field and vector,
`𝗓_1 = ∫_{Box} det G_0(ζ) ⟨v, 𝒟(ζ) v⟩ dμ_I(ζ) / ∫_{Box} det G_0(ζ) dμ_I(ζ)`, `G_0 = L⁻¹ B`,
in the photon coordinates of the step, with the operators of the tower at the lattice mass
`μ + m`. The right side has no reference mass, no vacuum energy, no fine torus and no order of
the generators. No positivity of the radius is assumed. -/
theorem quadraticReading_val_towerStepDensity_eq (hL : 1 < L) {ρ : ℝ} (hρ : 0 ≤ ρ) (p₀ q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) {μ : ℝ} (hμ : 0 < μ) (εv : ℂ) {m : ℝ}
    (hm : 0 < μ + m) (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (v : (Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2) → ℂ) :
    quadraticReading v (WeightedEven.val _ 1 (towerStepDensity L N hT bE ρ p₀ q αχ μ εv m A)) =
      (∫ z in Set.univ.pi fun _ ↦ Set.Icc (-p₀) p₀,
          ((((L : ℝ) : ℂ))⁻¹ • towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            1 N q αχ (μ + m) A (TowerFluct.cons (sliceBasis N bE *ᵥ z) 0)).det *
            (star v ⬝ᵥ (towerCoarseOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ 1 N q αχ
              (μ + m) A (TowerFluct.cons (sliceBasis N bE *ᵥ z) 0) *ᵥ v))
          ∂(Measure.pi fun _ : (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N ↦
            gaussianReal 0 1)) /
        ∫ z in Set.univ.pi fun _ ↦ Set.Icc (-p₀) p₀,
          ((((L : ℝ) : ℂ))⁻¹ • towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            1 N q αχ (μ + m) A (TowerFluct.cons (sliceBasis N bE *ᵥ z) 0)).det
          ∂(Measure.pi fun _ : (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N ↦
            gaussianReal 0 1) := by
  obtain ⟨C, hC, hU⟩ :=
    exists_apply_val_towerStepDensity_eq L N hT bE hL hρ p₀ q αχ hμ εv hm
  obtain ⟨-, hcoef⟩ := hU A
  rw [quadraticReading, hcoef (bilinearCoeff (star v) v), hcoef constCoeff]
  simp only [bilinearCoeff_exp_gaussianForm, constCoeff_exp_gaussianForm, mul_one, mul_neg,
    integral_neg, neg_neg, mul_assoc, integral_const_mul]
  exact mul_div_mul_left _ _ hC

end StepReading

/-! ### The reading number at one step -/

section Value

variable (L : ℕ) [NeZero L] (N : ℕ) [NeZero N]
  [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
  [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] {κb : Type*} [Fintype κb]
  (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))

/-- **The reading number at one step is the mean of the quadratic form of the coarse operator
over the box, with the weight `det G_0`** (QED3_supplement.tex l.4448–4451 for one step): for
`ρ ≥ 0`, `L > 1`, a positive reference mass and a positive lattice mass, `towerReading` with no
step below the top and the radius `p₀` is the quotient of
`quadraticReading_val_towerStepDensity_eq`, in the photon coordinates of the step. -/
theorem towerReading_zero_eq (hL : 1 < L) {ρ : ℝ} (hρ : 0 ≤ ρ) (p₀ q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) {μ : ℝ} (hμ : 0 < μ) (εv : ℂ) {m : ℝ}
    (hm : 0 < μ + m) (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (v : (Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2) → ℂ) :
    towerReading L bE ρ q αχ μ εv m 0 N (fun _ ↦ p₀) A v =
      (∫ z in Set.univ.pi fun _ ↦ Set.Icc (-p₀) p₀,
          ((((L : ℝ) : ℂ))⁻¹ • towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            1 N q αχ (μ + m) A (TowerFluct.cons (sliceBasis N bE *ᵥ z) 0)).det *
            (star v ⬝ᵥ (towerCoarseOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ 1 N q αχ
              (μ + m) A (TowerFluct.cons (sliceBasis N bE *ᵥ z) 0) *ᵥ v))
          ∂(Measure.pi fun _ : (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N ↦
            gaussianReal 0 1)) /
        ∫ z in Set.univ.pi fun _ ↦ Set.Icc (-p₀) p₀,
          ((((L : ℝ) : ℂ))⁻¹ • towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            1 N q αχ (μ + m) A (TowerFluct.cons (sliceBasis N bE *ᵥ z) 0)).det
          ∂(Measure.pi fun _ : (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N ↦
            gaussianReal 0 1) := by
  rw [towerReading, towerDensity_zero]
  exact quadraticReading_val_towerStepDensity_eq L N rfl bE hL hρ p₀ q αχ hμ εv hm A v

/-- **At a positive lattice mass the reading at one step does not depend on the spelling of the
fine torus or on the orders of the generators** (QED3_supplement.tex l.4968–4983): for `ρ ≥ 0`,
`L > 1`, positive reference masses `μ`, `μ'` and one positive lattice mass `μ + m = μ' + m'`,
the reading of the level-one density at any spelling `hT` of the fine torus and any orders of
its generators, at `(μ, ε^v, m)`, is the reading number `towerReading` with no step below the
top at `(μ', ε^v', m')`, whatever the vacuum energies (through the quotient of box integrals,
which has no fine torus and no order). -/
theorem quadraticReading_val_towerStepDensity_eq_towerReading
    [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))] {T : ℕ} [NeZero T]
    [LinearOrder (ChamberSite T × (Fin 2 ⊕ Fin 2))] (hT : towerSize L N 1 = T) (hL : 1 < L)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (p₀ q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) {μ μ' : ℝ}
    (hμ : 0 < μ) (hμ' : 0 < μ') (εv εv' : ℂ) {m m' : ℝ} (hm : 0 < μ + m)
    (h : μ + m = μ' + m') (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (v : (Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2) → ℂ) :
    quadraticReading v (WeightedEven.val _ 1 (towerStepDensity L N hT bE ρ p₀ q αχ μ εv m A)) =
      towerReading L bE ρ q αχ μ' εv' m' 0 N (fun _ ↦ p₀) A v := by
  rw [quadraticReading_val_towerStepDensity_eq L N hT bE hL hρ p₀ q αχ hμ εv hm A v,
    towerReading_zero_eq L N bE hL hρ p₀ q αχ hμ' εv' (h ▸ hm) A v, h]

/-- **The reading number at one step at charge zero** (QED3_supplement.tex l.4577–4580 and
l.4985–4994 at `q = 0`, `k = 1`): for `ρ ≥ 0`, `L > 1`, a positive box radius, a positive
reference mass and a positive lattice mass `μ + m`, at a vector `v = 1 ⊗ u` constant in the
site, `towerReading` with no step below the top is exactly `(b_1 μ' / (μ' + b_1)) ⟨v, v⟩`,
`μ' = L (μ + m)`, whatever the character and the terminal field. -/
theorem towerReading_zero_charge_zero (hL : 1 < L) {ρ : ℝ} (hρ : 0 ≤ ρ) {p₀ : ℝ} (hp₀ : 0 < p₀)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) {μ : ℝ} (hμ : 0 < μ) (εv : ℂ) {m : ℝ}
    (hm : 0 < μ + m) (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (u : Fin 2 ⊕ Fin 2 → ℂ) :
    towerReading L bE ρ 0 αχ μ εv m 0 N (fun _ ↦ p₀) A (fun e ↦ u e.2) =
      ((blockPenaltyCoeff L 1 * ((L : ℝ) ^ 1 * (μ + m)) /
        ((L : ℝ) ^ 1 * (μ + m) + blockPenaltyCoeff L 1) : ℝ) : ℂ) *
          (star (fun e : (Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2) ↦ u e.2) ⬝ᵥ
            fun e : (Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2) ↦ u e.2) := by
  have hγ : ∀ ν, (chamberGamma ν).IsHermitian := fun ν ↦
    (isHermitian_pauli ν).fromBlocks (by simp) (isHermitian_pauli ν).neg
  have hLc : ((L : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Nat.cast_ne_zero.2 (NeZero.ne L))
  have hB := (isUnit_det_towerBlockedOperator_and_towerCoarseOperator_chamberGamma_standard L
    hρ hL le_rfl N 0 αχ hm A 0).1
  have hd₀ : ((((L : ℝ) : ℂ))⁻¹ • towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6]
      ρ 1 N 0 αχ (μ + m) A 0).det ≠ 0 := by
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hLc)) hB.ne_zero
  have hB0 : ∀ z : (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N → ℝ,
      towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ 1 N 0 αχ (μ + m) A
          (TowerFluct.cons (sliceBasis N bE *ᵥ z) 0) =
        towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ 1 N 0 αχ (μ + m) A 0 :=
    fun z ↦ by rw [towerBlockedOperator_charge_zero, towerBlockedOperator_charge_zero]
  have hD0 : ∀ z : (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N → ℝ,
      star (fun e : (Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2) ↦ u e.2) ⬝ᵥ
          (towerCoarseOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ 1 N 0 αχ (μ + m) A
            (TowerFluct.cons (sliceBasis N bE *ᵥ z) 0) *ᵥ
              fun e : (Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2) ↦ u e.2) =
        ((blockPenaltyCoeff L 1 * ((L : ℝ) ^ 1 * (μ + m)) /
          ((L : ℝ) ^ 1 * (μ + m) + blockPenaltyCoeff L 1) : ℝ) : ℂ) *
            (star (fun e : (Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2) ↦ u e.2) ⬝ᵥ
              fun e : (Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2) ↦ u e.2) := fun z ↦ by
    rw [towerCoarseOperator_charge_zero_mulVec_const L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
      hγ (fun i ↦ (standardWeights_pos i).le) sum_smul_bondDirection_standard hρ hL le_rfl N αχ
      hm A _ u, dotProduct_smul, smul_eq_mul]
  have hS : (Measure.pi fun _ : (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N ↦
      gaussianReal 0 1) (Set.univ.pi fun _ ↦ Set.Icc (-p₀) p₀) ≠ 0 := by
    rw [Measure.pi_pi]
    exact Finset.prod_ne_zero_iff.2 fun i _ ↦ (gaussianReal_Icc_pos hp₀).ne'
  have hr : ((((Measure.pi fun _ : (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N ↦
      gaussianReal 0 1).real (Set.univ.pi fun _ ↦ Set.Icc (-p₀) p₀) : ℝ) : ℂ)) ≠ 0 :=
    Complex.ofReal_ne_zero.2 ((measureReal_eq_zero_iff (measure_ne_top _ _)).not.2 hS)
  rw [towerReading_zero_eq L N bE hL hρ p₀ 0 αχ hμ εv hm A]
  simp only [hB0, hD0]
  rw [setIntegral_const, setIntegral_const, Complex.real_smul, Complex.real_smul,
    mul_div_mul_left _ _ hr, mul_div_cancel_left₀ _ hd₀]

end Value

end AbelianGauge

/-! ### Axiom guards -/

/-- info:
'AbelianGauge.quadraticReading_val_towerStepDensity_eq_of_add_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.quadraticReading_val_towerStepDensity_eq_of_add_eq

/-- info:
'AbelianGauge.quadraticReading_val_towerStepDensity_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.quadraticReading_val_towerStepDensity_eq

/-- info:
'AbelianGauge.towerReading_zero_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.towerReading_zero_eq

/-- info:
'AbelianGauge.quadraticReading_val_towerStepDensity_eq_towerReading'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.quadraticReading_val_towerStepDensity_eq_towerReading

/-- info:
'AbelianGauge.towerReading_zero_charge_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.towerReading_zero_charge_zero
