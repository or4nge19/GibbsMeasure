/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerDensityCrossCheck

/-!
# The scalar part and the reading number of the density of several steps

The reading number `𝗓_{j+1}` of the density of `j + 1` steps (QED3_supplement.tex l.4985–4994:
minus the component of degree `(1, 1)` of `log(𝓕(Ω; Ψ) / 𝓕(Ω; 0))`), under ONE name at every
depth, defined after the mixture and the non-vanishing of the scalar part:

* `AbelianGauge.setIntegral_ne_zero_of_pos`, `AbelianGauge.measure_towerBox_ne_zero`,
  `AbelianGauge.continuous_det_towerBlockedOperator_towerFluctOfBasis`: three lemmas for the
  scalar part;
* `AbelianGauge.exists_apply_val_towerDensity_eq`: for `ρ ≥ 0`, `L > 1`, `μ > 0` and
  `μ + m > 0` there is `C ≠ 0` (the constant of the mixture) with
  `ℓ(𝓕_{j+1}) = C ∫_{Box} det B(z) ℓ(exp(-⟨Ψ̄, 𝒟(z) Ψ⟩)) dμ_I(z)` for every linear functional `ℓ`;
* `AbelianGauge.constCoeff_val_towerDensity_ne_zero`: for positive radii the scalar part is not
  zero (`C ∫ det B` with `det B > 0`);
* `AbelianGauge.towerReading`: the reading number at a general terminal field and vector;
* `AbelianGauge.towerReading_eq`: it is the mean of `⟨v, 𝒟(z) v⟩` over the box of the tower with
  the weight `det B(z)` (QED3_supplement.tex l.4448–4451);
* `AbelianGauge.towerDensity_eq_smul_exp_seriesLog`: the density is its scalar part times the
  exponential of the logarithmic series at the normalised density, and the reading is minus the
  component of degree `(1, 1)` of that logarithm (l.4990–4994);
* `AbelianGauge.towerReading_eq_of_add_eq`: for positive reference masses the reading depends on
  the reference mass, the vacuum energy and the added mass through the lattice mass only, at
  EVERY real lattice mass (the scalar law);
* `AbelianGauge.towerReading_eq_of_orders`: on the domain of `towerReading_eq` (`ρ ≥ 0`, `L > 1`,
  `μ > 0`, `μ + m > 0`) the reading does not depend on the two families of orders of the
  generators. At a lattice mass `μ + m ≤ 0` that independence is not proved.

Where the scalar part vanishes the reading is the value `0` of the division by zero; the scalar
part is proved not to vanish for `ρ ≥ 0`, `L > 1`, positive radii, a positive reference mass
and a positive lattice mass only. This is the one reading number of the tower: the statements
at one step, with no step below the top, are about it at `j = 0` (`TowerStepReading`).

## References

* QED3_supplement.tex: Theorem 5.16 (l.4439–4466); Proposition 6.3, proof, Steps 1 and 2
  (l.4968–4994).
-/

@[expose] public section

noncomputable section

open Matrix Finset MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm CubicalCell
open scoped ComplexOrder

namespace AbelianGauge

open Extraction

/-- **A function with positive values, integrable on a set of positive measure, has a nonzero
integral** (in the order of `ℂ`: the values are positive reals). -/
theorem setIntegral_ne_zero_of_pos {X : Type*} [MeasurableSpace X] {ν : Measure X} {S : Set X}
    {d : X → ℂ} (hd : IntegrableOn d S ν) (hpos : ∀ z, 0 < d z) (hS : ν S ≠ 0) :
    ∫ z in S, d z ∂ν ≠ 0 := by
  have hrepos : ∀ z, 0 < (d z).re := fun z ↦ (Complex.pos_iff.1 (hpos z)).1
  have hre : d = fun z ↦ (((d z).re : ℝ) : ℂ) := funext fun z ↦
    Complex.ext (Complex.ofReal_re _).symm
      ((Complex.pos_iff.1 (hpos z)).2.symm.trans (Complex.ofReal_im _).symm)
  have hint : Integrable (fun z ↦ (d z).re) (ν.restrict S) := Integrable.re hd
  have hsupp : Function.support (fun z ↦ (d z).re) = Set.univ :=
    Set.eq_univ_of_forall fun z ↦ (hrepos z).ne'
  have hI : 0 < ∫ z in S, (d z).re ∂ν :=
    (integral_pos_iff_support_of_nonneg (fun z ↦ (hrepos z).le) hint).2 (by
      rw [hsupp, Measure.restrict_apply_univ]
      exact pos_iff_ne_zero.2 hS)
  rw [hre, integral_complex_ofReal]
  exact Complex.ofReal_ne_zero.2 hI.ne'

/-- **The box of the tower has positive standard Gaussian measure for positive radii.** -/
theorem measure_towerBox_ne_zero {ι : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]
    {κ : Type*} [Fintype κ] (k N : ℕ) [NeZero N] {qb : Fin k → ℝ} (hqb : ∀ i, 0 < qb i) :
    (Measure.pi fun _ : TowerBasisIndex ι L κ N k ↦ gaussianReal 0 1)
      (towerBox ι L (κ := κ) k N qb) ≠ 0 := by
  rw [towerBox, Measure.pi_pi]
  exact Finset.prod_ne_zero_iff.2 fun c _ ↦ (gaussianReal_Icc_pos (hqb c.1)).ne'

/-- **The determinant of the blocked operator of the tower is continuous in the basis
coordinates** of the box, at a fixed terminal field, at every depth and every real mass. -/
theorem continuous_det_towerBlockedOperator_towerFluctOfBasis (L : ℕ) [NeZero L] {s : Type*}
    [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) {κb : Type*}
    [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m : ℝ) (k N : ℕ) [NeZero N]
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) :
    Continuous fun z : TowerBasisIndex (Fin 3) L κb N k → ℝ ↦
      (towerBlockedOperator L γ w ρ k N q αχ m A
        (fun i l ↦ towerFluctOfBasis (Fin 3) L bE k N z ⟨i, l⟩)).det := by
  have hfl : Continuous fun z : TowerBasisIndex (Fin 3) L κb N k → ℝ ↦
      ((A, fun i l ↦ towerFluctOfBasis (Fin 3) L bE k N z ⟨i, l⟩) :
        (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) × TowerFluct (Fin 3) L N k) :=
    continuous_const.prodMk (continuous_pi fun i ↦ continuous_pi fun l ↦
      (continuous_apply (⟨i, l⟩ : TowerFluctCoord (Fin 3) L N k)).comp
        (continuous_towerFluctOfBasis bE k N))
  have hB : Continuous fun z : TowerBasisIndex (Fin 3) L κb N k → ℝ ↦
      towerBlockedOperator L γ w ρ k N q αχ m A
        (fun i l ↦ towerFluctOfBasis (Fin 3) L bE k N z ⟨i, l⟩) := by
    have h := (continuous_towerBlockedOperator L γ w ρ k N q αχ m).comp hfl
    exact h
  exact hB.matrix_det

section Reading

variable (L : ℕ) [NeZero L] [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
  [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] {κb : Type*} [Fintype κb]
  (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (ρ q : ℝ)
  (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (μ : ℝ) (εv : ℂ) (m : ℝ)

/-- **Every linear functional of the density of `j + 1` steps is a box integral**
(QED3_supplement.tex l.4448–4451 and l.4544–4557): for `ρ ≥ 0`, `L > 1`, a positive reference
mass `μ` and a positive lattice mass `μ + m` there is a nonzero constant `C` (the constant of the
mixture), chosen before
the radii, the terminal field and the functional, such that every linear functional `ℓ` of the
density is `C ∫_{Box} det B(z) ℓ(exp(-⟨Ψ̄, 𝒟(z) Ψ⟩)) dμ_I(z)` over the box of the tower of `j + 1`
levels in its basis coordinates. -/
theorem exists_apply_val_towerDensity_eq (hL : 1 < L) (hρ : 0 ≤ ρ) (hμ : 0 < μ)
    (hm : 0 < μ + m) (j N : ℕ) [NeZero N] :
    ∃ C : ℂ, C ≠ 0 ∧ ∀ (qb : Fin (j + 1) → ℝ) (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
      (ℓ : ExteriorAlgebra ℂ ((((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℂ) →ₗ[ℂ] ℂ),
      ℓ (WeightedEven.val _ 1 (towerDensity L bE ρ q αχ μ εv m j N qb A)) =
        C * ∫ z in towerBox (Fin 3) L (κ := κb) (j + 1) N qb,
          (towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ (μ + m) A
              (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩)).det *
            ℓ (IsNilpotent.exp (gaussianForm (towerCoarseOperator L chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ (μ + m) A
              (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩))))
          ∂(Measure.pi fun _ ↦ gaussianReal 0 1) := by
  have hγ : ∀ ν, (chamberGamma ν).IsHermitian := fun ν ↦
    (isHermitian_pauli ν).fromBlocks (by simp) (isHermitian_pauli ν).neg
  have hval : ∀ D : Matrix ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))
      ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ℂ,
      WeightedEven.val _ 1 (NormedSpace.exp (WeightedEven.gaussianFormEven 1 D)) =
        IsNilpotent.exp (gaussianForm D) := fun D ↦ by
    simpa using WeightedEven.val_exp_gaussianFormEven_add (w := 1) D 0
  refine ⟨_, towerDensity_constant_ne_zero L hL hρ q αχ hμ εv j N, fun qb A ℓ ↦ ?_⟩
  have hW : Continuous fun z : TowerBasisIndex (Fin 3) L κb N (j + 1) → ℝ ↦
      (towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ (μ + m) A
          (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩)).det •
        NormedSpace.exp (WeightedEven.gaussianFormEven 1 (towerCoarseOperator L
          chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ (μ + m) A
          (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩))) := by
    have h := (continuous_det_smul_exp_gaussianFormEven_towerCoarseOperator_towerFluctOfBasis L
      chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ bE hγ (fun i ↦ (standardWeights_pos i).le)
      sum_smul_bondDirection_standard hρ hL (k := j + 1) (Nat.succ_le_succ (Nat.zero_le j)) N q
      αχ hm).comp
      (continuous_const.prodMk continuous_id :
        Continuous fun z : TowerBasisIndex (Fin 3) L κb N (j + 1) → ℝ ↦ (A, z))
    exact h
  have hK : IsCompact (towerBox (Fin 3) L (κ := κb) (j + 1) N qb) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hint : IntegrableOn _ (towerBox (Fin 3) L (κ := κb) (j + 1) N qb)
      (Measure.pi fun _ : TowerBasisIndex (Fin 3) L κb N (j + 1) ↦ gaussianReal 0 1) :=
    hW.continuousOn.integrableOn_compact hK
  rw [towerDensity_eq_smul_setIntegral_towerBox L bE ρ q αχ μ εv m hL hρ hm j N qb A, map_smul,
    map_smul, smul_eq_mul, apply_val_integral ℓ hint]
  congr 1
  refine congrArg (MeasureTheory.integral _) (funext fun z ↦ ?_)
  rw [map_smul, map_smul, hval, smul_eq_mul]

/-- **The scalar part of the density of `j + 1` steps is not zero** (QED3_supplement.tex
l.4985–4994: the density is divided by its value at `Ψ = 0`): for `ρ ≥ 0`, `L > 1`, positive radii,
a positive reference mass and a positive lattice mass, at every charge, character, vacuum energy,
depth and terminal field. The scalar part is `C ∫_{Box} det B(z) dμ_I(z)` with `C ≠ 0` and
`det B > 0`. -/
theorem constCoeff_val_towerDensity_ne_zero (hL : 1 < L) (hρ : 0 ≤ ρ) (hμ : 0 < μ)
    (hm : 0 < μ + m) (j N : ℕ) [NeZero N] {qb : Fin (j + 1) → ℝ} (hqb : ∀ i, 0 < qb i)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) :
    constCoeff (WeightedEven.val _ 1 (towerDensity L bE ρ q αχ μ εv m j N qb A)) ≠ 0 := by
  obtain ⟨C, hC, hU⟩ := exists_apply_val_towerDensity_eq L bE ρ q αχ μ εv m hL hρ hμ hm j N
  rw [hU qb A constCoeff]
  simp only [constCoeff_exp_gaussianForm, mul_one]
  refine mul_ne_zero hC (setIntegral_ne_zero_of_pos ?_ (fun z ↦
    det_towerBlockedOperator_chamberGamma_standard_pos L hρ hL (Nat.succ_le_succ (Nat.zero_le j)) N
      q αχ hm A _) (measure_towerBox_ne_zero (j + 1) N hqb))
  exact (continuous_det_towerBlockedOperator_towerFluctOfBasis L chamberGamma
    ![6, 6 * √2, 6 * √2, 6] ρ bE q αχ (μ + m) (j + 1) N A).continuousOn.integrableOn_compact
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)

/-- **The reading number of the density of `j + 1` steps** (QED3_supplement.tex l.4985–4994, the
number `𝗓_{j+1}` at a general terminal field and vector): the reading at `v` of the density of
`j + 1` steps (`quadraticReading`: minus the component of degree `(1, 1)` at `(v̄, v)` over the
scalar part). It is `0` where the scalar part vanishes; for `ρ ≥ 0`, `L > 1`, positive radii,
`μ > 0` and `μ + m > 0` the scalar part is not zero (`constCoeff_val_towerDensity_ne_zero`). -/
def towerReading (j N : ℕ) [NeZero N] (qb : Fin (j + 1) → ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (v : (Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2) → ℂ) : ℂ :=
  quadraticReading v (WeightedEven.val _ 1 (towerDensity L bE ρ q αχ μ εv m j N qb A))

/-- **The reading number of `j + 1` steps is the mean of the quadratic form of the coarse
operator over the box of the tower, with the weight `det B`** (QED3_supplement.tex l.4448–4451
and l.4458–4465, l.4985–4994): for `ρ ≥ 0`, `L > 1`, a positive reference mass and a positive
lattice mass, at every charge, character, vacuum energy, depth, radii, terminal field and vector,
`𝗓_{j+1} = ∫_{Box} det B(z) ⟨v, 𝒟(z) v⟩ dμ_I(z) / ∫_{Box} det B(z) dμ_I(z)`. The right side has no
reference mass, no vacuum energy and no order of the generators. No positivity of the radii is
assumed. -/
theorem towerReading_eq (hL : 1 < L) (hρ : 0 ≤ ρ) (hμ : 0 < μ) (hm : 0 < μ + m) (j N : ℕ)
    [NeZero N] (qb : Fin (j + 1) → ℝ) (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (v : (Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2) → ℂ) :
    towerReading L bE ρ q αχ μ εv m j N qb A v =
      (∫ z in towerBox (Fin 3) L (κ := κb) (j + 1) N qb,
          (towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ (μ + m) A
              (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩)).det *
            (star v ⬝ᵥ (towerCoarseOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q
              αχ (μ + m) A (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩) *ᵥ v))
          ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) /
        ∫ z in towerBox (Fin 3) L (κ := κb) (j + 1) N qb,
          (towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ (μ + m) A
              (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩)).det
          ∂(Measure.pi fun _ ↦ gaussianReal 0 1) := by
  obtain ⟨C, hC, hU⟩ := exists_apply_val_towerDensity_eq L bE ρ q αχ μ εv m hL hρ hμ hm j N
  rw [towerReading, quadraticReading, hU qb A (bilinearCoeff (star v) v), hU qb A constCoeff]
  simp only [bilinearCoeff_exp_gaussianForm, constCoeff_exp_gaussianForm, mul_one, mul_neg,
    integral_neg, neg_neg]
  exact mul_div_mul_left _ _ hC

/-- **The density of `j + 1` steps is its scalar part times the exponential of a logarithm, and
its reading is read from that logarithm** (QED3_supplement.tex l.4990–4994,
`log(𝓕_{j+1}(Ω; Ψ) / 𝓕_{j+1}(Ω; 0))`): for `ρ ≥ 0`, `L > 1`, positive radii, a positive
reference mass and a positive lattice mass, at every charge, character, vacuum energy, depth and
terminal field, the scalar part `x_∅` of the density `x` is not zero, `x = x_∅ exp ℓ` with `ℓ` the
logarithmic series at `x / x_∅`, and the reading number at every vector `v` is minus the
component of degree `(1, 1)` of `ℓ` at `(v̄, v)`. -/
theorem towerDensity_eq_smul_exp_seriesLog (hL : 1 < L) (hρ : 0 ≤ ρ) (hμ : 0 < μ)
    (hm : 0 < μ + m) (j N : ℕ) [NeZero N] {qb : Fin (j + 1) → ℝ} (hqb : ∀ i, 0 < qb i)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) :
    constCoeff (WeightedEven.val _ 1 (towerDensity L bE ρ q αχ μ εv m j N qb A)) ≠ 0 ∧
      towerDensity L bE ρ q αχ μ εv m j N qb A =
        constCoeff (WeightedEven.val _ 1 (towerDensity L bE ρ q αχ μ εv m j N qb A)) •
          NormedSpace.exp (NormedSpace.seriesLog ℂ
            ((constCoeff (WeightedEven.val _ 1
              (towerDensity L bE ρ q αχ μ εv m j N qb A)))⁻¹ •
                towerDensity L bE ρ q αχ μ εv m j N qb A)) ∧
      ∀ v : (Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2) → ℂ,
        towerReading L bE ρ q αχ μ εv m j N qb A v =
          -(bilinearCoeff (star v) v (WeightedEven.val _ 1 (NormedSpace.seriesLog ℂ
            ((constCoeff (WeightedEven.val _ 1
              (towerDensity L bE ρ q αχ μ εv m j N qb A)))⁻¹ •
                towerDensity L bE ρ q αχ μ εv m j N qb A)))) := by
  have hx := constCoeff_val_towerDensity_ne_zero L bE ρ q αχ μ εv m hL hρ hμ hm j N hqb A
  refine ⟨hx, ?_, fun v ↦ quadraticReading_val_eq_neg_bilinearCoeff_seriesLog _ v hx⟩
  rw [exp_seriesLog_inv_constCoeff_smul _ hx, smul_smul, mul_inv_cancel₀ hx, one_smul]

/-- **The reading number of `j + 1` steps does not depend on the reference mass or on the vacuum
energy, at every real lattice mass** (QED3_supplement.tex l.4968–4983: the level-zero density is
a positive number times `exp{-⟨Ψ̄, (D_{A_0} + tη) Ψ⟩}`, "each map `𝐓_j` is linear", "up to a
positive factor"): for `ρ ≥ 0`, positive reference masses `μ`, `μ'` and real added masses with
one lattice mass `μ + m = μ' + m'`, of any sign, the reading numbers are equal at every depth,
radii, terminal field and vector, whatever the vacuum energies. Where the scalar part vanishes
both are `0`. -/
theorem towerReading_eq_of_add_eq (hρ : 0 ≤ ρ) (hμ : 0 < μ) {μ' : ℝ} (hμ' : 0 < μ') {m' : ℝ}
    (h : μ + m = μ' + m') (εv' : ℂ) (j N : ℕ) [NeZero N] (qb : Fin (j + 1) → ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (v : (Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2) → ℂ) :
    towerReading L bE ρ q αχ μ εv m j N qb A v =
      towerReading L bE ρ q αχ μ' εv' m' j N qb A v := by
  obtain ⟨c, hc, hX⟩ :=
    exists_ne_zero_towerDensity_eq_smul L bE ρ q αχ μ εv m hρ hμ hμ' h εv' j N
  rw [towerReading, towerReading, hX qb A, map_smul, quadraticReading_smul v hc]

end Reading

/-! ### The reading number and the orders of the generators -/

/-- **On the domain of `towerReading_eq` the reading number does not depend on the orders of
the generators** (the two families of linear orders that type the density, on the unit sites and
on the chamber sites of every torus): for `ρ ≥ 0`, `L > 1`, `μ > 0` and `μ + m > 0`, at every
charge, character, vacuum energy, depth, radii, terminal field and vector, the reading numbers
under two pairs of order families are equal. Both are the quotient of `towerReading_eq`, whose
right side has no order of the generators. At a lattice mass `μ + m ≤ 0` the statement is not
proved here. -/
theorem towerReading_eq_of_orders (L : ℕ) [NeZero L] {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (o₁ o₂ : ∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2)))
    (p₁ p₂ : ∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))) (hL : 1 < L) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) {μ : ℝ} (hμ : 0 < μ) (εv : ℂ)
    {m : ℝ} (hm : 0 < μ + m) (j N : ℕ) [NeZero N] (qb : Fin (j + 1) → ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (v : (Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2) → ℂ) :
    (letI := o₁; letI := p₁; towerReading L bE ρ q αχ μ εv m j N qb A v) =
      letI := o₂; letI := p₂; towerReading L bE ρ q αχ μ εv m j N qb A v := by
  have h₁ := (letI := o₁; letI := p₁;
    towerReading_eq L bE ρ q αχ μ εv m hL hρ hμ hm j N qb A v)
  have h₂ := (letI := o₂; letI := p₂;
    towerReading_eq L bE ρ q αχ μ εv m hL hρ hμ hm j N qb A v)
  exact h₁.trans h₂.symm

end AbelianGauge

/-! ### Axiom guards -/

/-- info:
'AbelianGauge.continuous_det_towerBlockedOperator_towerFluctOfBasis'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.continuous_det_towerBlockedOperator_towerFluctOfBasis

/-- info:
'AbelianGauge.constCoeff_val_towerDensity_ne_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.constCoeff_val_towerDensity_ne_zero

/-- info:
'AbelianGauge.towerReading_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.towerReading_eq

/-- info:
'AbelianGauge.towerDensity_eq_smul_exp_seriesLog'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.towerDensity_eq_smul_exp_seriesLog

/-- info:
'AbelianGauge.towerReading_eq_of_add_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.towerReading_eq_of_add_eq

/-- info:
'AbelianGauge.setIntegral_ne_zero_of_pos'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.setIntegral_ne_zero_of_pos

/-- info:
'AbelianGauge.measure_towerBox_ne_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.measure_towerBox_ne_zero

/-- info:
'AbelianGauge.exists_apply_val_towerDensity_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_apply_val_towerDensity_eq

/-- info:
'AbelianGauge.towerReading_eq_of_orders'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.towerReading_eq_of_orders
