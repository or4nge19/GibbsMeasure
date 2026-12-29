/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerLevelIntegration
public import GibbsMeasure.Model.AbelianGauge.Renormalization.QuadraticReadingLogInverse
public import GibbsMeasure.Mathlib.Probability.Distributions.Gaussian.BoxLaw

/-!
# The level-one density of the one-step photon tower

The level-one density `𝓕_1 = 𝐓_0 𝓕_0` (QED3_supplement.tex l.4981 at `k = 1`, with `𝓕_0` of
l.4541; QED3.tex l.10666–10682): the block transformation of the level-zero step, with its data
at the terminal field of the tower, of the level-zero densities at the fine fields of the tower
of one step. It is the first step of the density of several steps.

NORMALISATION (inherited). The level-zero density is `chamberLevelZeroDensity`: the density of
the level-zero functional with respect to the counting Berezin form; as an element it is
`48^{|I|}` times the printed `𝓕_0`, `|I|` the number of chamber modes
(`chamberLevelZeroDensity_eq_smul_gaussianDensity`), and with it the block transformation at
`c_0 = 1` carries no further factor. Its normaliser is the determinant at the REFERENCE mass
`μ` at the boundary character (l.4541, `𝓕_0 = det(D_0 + m̄η)⁻¹ exp{⋯}`); its operator carries the
lattice mass `μ + m` for any real `m` (l.4461, "whatever the real value"). Where
`det (D_0(A_χ) + μ) = 0` - excluded for `μ > 0` with `ρ ≥ 0` - the density is `0`.

FROZEN by the first use: dimension three, the chamber spin matrices and the standard weights,
the weight `1` of the even algebra, `c_0 = 1` and `b_L = 1 / L` (the print's `b = 1`), a real
added mass, no external family and the zero external connection (l.4537, l.4543).

The fine torus is a side `T` with a proof `hT : towerSize L N 1 = T`, so that the tower's
spelling `towerSize L N 1` and the carrier's `L ^ 0 * (L * N)` are both instances; under a
family of orders of the chamber generators the density at `hT` is the density at `rfl`
(`towerStepDensity_eq_rfl`).

* `AbelianGauge.towerStepBlockIntegral`, `AbelianGauge.towerStepDensity`: the fine block integral
  of the level-zero step at the data of the tower, and the level-one density;
* `AbelianGauge.stepTransform_one_smul`: a scalar of the family comes out of the block
  transformation;
* `AbelianGauge.smul_chamberLevelZeroDensity_eq_smul_of_add_eq`,
  `AbelianGauge.smul_towerStepDensity_eq_smul_of_add_eq`,
  `AbelianGauge.exists_ne_zero_towerStepDensity_eq_smul`: THE SCALAR LAW (l.4969–4973): the
  density depends on the reference mass and the vacuum energy through a scalar that does not
  depend on the terminal field or the radius, and on the lattice mass `μ + m`, at every real
  lattice mass; the scalar is not zero for positive reference masses;
* `AbelianGauge.stepTransform_chamberLevelZeroDensity_eq_smul_towerStepDensity`: the left side of
  the carrier's level-zero exact step, at the zero external connection, is `e^{∑ 𝔓}` times the
  level-one density at the terminal field `c_1 A'`;
* `AbelianGauge.towerStepBlockIntegral_chamberLevelZeroDensity_eq`,
  `AbelianGauge.towerStepDensity_eq_smul_setIntegral`: at a positive lattice mass the block
  integral of the level-zero density is `e^{-ε^v T³} det(D_0(A_χ) + μ)⁻¹ det G_0(ζ)` times
  `exp(-⟨Ψ̄', 𝒟(ζ) Ψ'⟩)`, and the density is `e^{-ε^v T³} det(D_0(A_χ) + μ)⁻¹` times the box
  integral of `det G_0(ζ) exp(-⟨Ψ̄', 𝒟(ζ) Ψ'⟩)`, `G_0 = L⁻¹ B`, an identity in the even algebra;
* `AbelianGauge.exists_apply_val_towerStepDensity_eq`,
  `AbelianGauge.constCoeff_val_towerStepDensity_ne_zero`: the same for every linear functional,
  with the weight continuous; the scalar part of the density is not zero (positive radius,
  positive reference mass and positive lattice mass);
* `AbelianGauge.towerStepDensity_eq_smul_exp_seriesLog`: under those hypotheses the density is
  its scalar part times the exponential of the logarithmic series at the normalised density,
  and its reading is minus the component of degree `(1, 1)` of that logarithm (l.4990–4994);
* `AbelianGauge.exists_blockIntegral_towerStepBlockIntegral_eq`: two successive block
  integrations (levels zero and one) give `C det G_0 det G_1 exp(-⟨Ψ̄', 𝒟 Ψ'⟩)`, `𝒟` the coarse
  operator of the tower of two steps.

Not here: the scalar part and the box-integral form at a lattice mass `μ + m ≤ 0`; the reading
number of one step (`TowerStepReading`, provisional).

## References

* QED3_supplement.tex: Theorem 5.16 (l.4439–4466) and its proof, Steps 1, 2 and 4 (l.4493–4515,
  l.4536–4547); Proposition 6.3 (b) (l.4938–4949) and its proof, Steps 1 and 2 (l.4968–5019).
* QED3.tex: eq:rg-step-block-transformation (l.10666–10682).
-/

@[expose] public section

noncomputable section

open Matrix Finset MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm CubicalCell
open scoped ComplexOrder

namespace AbelianGauge

open Extraction

/-! ### The level-one density of the one-step tower -/

/-- The fine torus of the one-step tower has the side `L N`. -/
theorem towerSize_one (L N : ℕ) : towerSize L N 1 = L * N :=
  rfl

/-! ### Scalars of the family and of the level-zero density -/

section Scalar

variable {s : Type*} [DecidableEq s] [Fintype s] {B : Type*} [Fintype B]
  [LinearOrder (B × s)] {B' : Type*} [DecidableEq B'] [Fintype B'] [LinearOrder (B' × s)]
  {Λ : Type*} [Fintype Λ]

/-- **A scalar of the family comes out of the block transformation at `c_k = 1`**:
`T (c F) = c T F`. The block transformation is a field integral of a linear block integral; no
integrability is used. -/
theorem stepTransform_one_smul (c : ℂ) (p₀ : ℝ) (π : B → B') (χ : B → ℂˣ) (bL : ℝ) (L : ℕ)
    (ω : B' → ℂˣ) (F : (Λ → ℝ) → WeightedEven (Pi.basisFun ℂ ((B × s) ×ₗ Fin 2)) 1) :
    stepTransform 1 p₀ π χ bL L ω (fun ζ ↦ c • F ζ) =
      c • stepTransform 1 p₀ π χ bL L ω F := by
  simp only [stepTransform, WeightedEven.blockTransform, map_smul, integral_smul, one_smul]

end Scalar

/-- **The level-zero density depends on the reference mass and the vacuum energy through its
scalar factor only** (QED3_supplement.tex l.4969–4973, "equals a positive number multiplied by
`exp{-⟨Ψ̄, (D_{A_0} + tη) Ψ⟩}`"): with no external family and at the zero external connection,
for reference masses `μ`, `μ'`, vacuum energies `ε^v`, `ε^v'` and real added masses with one
lattice mass `μ + m = μ' + m'`, the two densities are proportional, with the scalar factors
`det(48⁻¹ (D_0(A_χ) + μ))⁻¹ e^{-ε^v T³}` cross-multiplied. No hypothesis on the masses: where a
reference determinant vanishes both sides are `0`. -/
theorem smul_chamberLevelZeroDensity_eq_smul_of_add_eq (ρ : ℝ) (T : ℕ) [NeZero T]
    [LinearOrder (ChamberSite T × (Fin 2 ⊕ Fin 2))] (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) {μ μ' m m' : ℝ} (h : μ + m = μ' + m') (εv εv' : ℂ)
    (B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ) :
    ((((48 : ℂ)⁻¹ • (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q (chamberSeamField T αχ)) i +
            (μ' : ℂ) • 1)).det)⁻¹ * Complex.exp (-(εv' * (T : ℂ) ^ 3))) •
        chamberLevelZeroDensity ρ μ T q αχ εv m (∅ : Finset (Finset Unit)) (fun _ _ ↦ 0) B 0 =
      ((((48 : ℂ)⁻¹ • (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q (chamberSeamField T αχ)) i +
            (μ : ℂ) • 1)).det)⁻¹ * Complex.exp (-(εv * (T : ℂ) ^ 3))) •
        chamberLevelZeroDensity ρ μ' T q αχ εv' m' (∅ : Finset (Finset Unit)) (fun _ _ ↦ 0)
          B 0 := by
  have hm : ((μ : ℂ) + (m : ℂ)) = ((μ' : ℂ) + (m' : ℂ)) := by
    rw [← Complex.ofReal_add, ← Complex.ofReal_add, h]
  simp only [chamberLevelZeroDensity, WeightedEven.gaussianDensity, Finset.sum_empty, add_zero,
    smul_smul, hm]
  congr 1
  ring

/-- **The scalar factor of the level-zero density is not zero at a positive reference mass**:
for `ρ ≥ 0` and `μ > 0`, on the fine torus of the one-step tower, at every charge, character and
vacuum energy. -/
theorem inv_det_levelZero_mul_exp_ne_zero (L : ℕ) [NeZero L] (N : ℕ) [NeZero N] {T : ℕ}
    [NeZero T] (hT : towerSize L N 1 = T) {ρ : ℝ} (hρ : 0 ≤ ρ) (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) {μ : ℝ} (hμ : 0 < μ) (εv : ℂ) :
    (((48 : ℂ)⁻¹ • (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q (chamberSeamField T αχ)) i +
          (μ : ℂ) • 1)).det)⁻¹ * Complex.exp (-(εv * (T : ℂ) ^ 3)) ≠ 0 := by
  subst hT
  have hγ : ∀ ν, (chamberGamma ν).IsHermitian := fun ν ↦
    (isHermitian_pauli ν).fromBlocks (by simp) (isHermitian_pauli ν).neg
  have hd := (isUnit_det_levelZero_chamberSeamField hγ (fun i ↦ (standardWeights_pos i).le)
    sum_smul_bondDirection_standard hρ L N hμ q αχ).1
  rw [Matrix.det_smul]
  exact mul_ne_zero (inv_ne_zero (mul_ne_zero (pow_ne_zero _ (inv_ne_zero (by norm_num)))
    hd.ne_zero)) (Complex.exp_ne_zero _)

section StepDensity

variable (L : ℕ) [NeZero L] (N : ℕ) [NeZero N]
  [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))] {T : ℕ} [NeZero T]
  [LinearOrder (ChamberSite T × (Fin 2 ⊕ Fin 2))] (hT : towerSize L N 1 = T) {κb : Type*}
  [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))

/-- **The fine block integral of the level-zero step at the data of the tower** (QED3.tex
l.10666–10682, `F ↦ ∫ dΨ e^{𝒬_bl} F`, at the zero external connection): for a level-zero charge
`q`, a level-zero character `α_χ` and a terminal field `A` of the tower, the block integral over
the chamber modes of the fine torus `(ℤ/T)³`, `T = L N`, with the averages over the chamber
blocks of the block phases of the step (`chamberStepBlockPhase` at level zero and the level-one
field `c_1⁻¹ A` of the source) and their inverses, the coefficient `b_L L³`, `b_L = 1 / L`, and
the outgoing fields `L⁻¹ ω Ψ'`, `L⁻¹ ω⁻¹ Ψ̄'` of its outgoing gauge phases `ω`
(`chamberStepOutgoingPhase`). -/
def towerStepBlockIntegral (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) :
    WeightedEven (Pi.basisFun ℂ ((ChamberSite T × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1 →ₗ[ℂ]
      WeightedEven (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1 :=
  WeightedEven.blockIntegral 1 1
    (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
      (fun v : ChamberSite T ↦
        torusBlockIndex L N (siteCast (hT.symm.trans (towerSize_one L N)) v.1))
      fun v ↦ chamberStepBlockPhase L 0 N q αχ ((towerCurlScale L (Fin 3) 1)⁻¹ • A) 0
        (siteCast (hT.symm.trans (towerSize_one L N)) v.1))
    (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
      (fun v : ChamberSite T ↦
        torusBlockIndex L N (siteCast (hT.symm.trans (towerSize_one L N)) v.1))
      fun v ↦ (chamberStepBlockPhase L 0 N q αχ ((towerCurlScale L (Fin 3) 1)⁻¹ • A) 0
        (siteCast (hT.symm.trans (towerSize_one L N)) v.1))⁻¹)
    ((((1 : ℝ) / L : ℝ) : ℂ) * (L : ℂ) ^ 3)
    (fun z ↦ ((L : ℂ)⁻¹ * (chamberStepOutgoingPhase L 0 N q
      ((towerCurlScale L (Fin 3) 1)⁻¹ • A) z.1 : ℂ)) • Pi.single (toLex (z, 0)) 1)
    (fun z ↦ ((L : ℂ)⁻¹ * (((chamberStepOutgoingPhase L 0 N q
      ((towerCurlScale L (Fin 3) 1)⁻¹ • A) z.1)⁻¹ : ℂˣ) : ℂ)) • Pi.single (toLex (z, 1)) 1)

/-- **The level-one density of the one-step tower** `𝓕_1 = 𝐓_0 𝓕_0` (QED3_supplement.tex
l.4979–4983 at `k = 1`, with `𝓕_0` of l.4541; QED3.tex l.10666–10682): the block transformation
of the level-zero step, with its data at the terminal field `A` of the tower and the box radius
`p₀`, of the level-zero densities at the fine fields `A_0 = A_0^↓(A, ζ)` of the tower:
`chamberLevelZeroDensity` at the REFERENCE mass `μ` (its normaliser is the determinant at `μ`,
as in the source), the vacuum energy `ε^v`, the added mass `m` - the lattice mass of its
operator is `μ + m`, any real number - with no external family, at the zero external
connection. Where `det (D_0(A_χ) + μ) = 0` it is `0`; for `μ > 0` and `ρ ≥ 0` that determinant
is a unit (`isUnit_det_levelZero_chamberSeamField`). Frozen by this use: dimension three, the
chamber spin matrices and the standard weights, the weight `1` of the even algebra, `c_0 = 1` and
`b_L = 1 / L` (the print's `b = 1`), a real added mass. The normalisation is that of
`chamberLevelZeroDensity`: the density with respect to the counting Berezin form, as an element
`48^{|I|}` times the printed `𝓕_0` (`chamberLevelZeroDensity_eq_smul_gaussianDensity`). -/
def towerStepDensity (ρ p₀ q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (μ : ℝ) (εv : ℂ)
    (m : ℝ) (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) :
    WeightedEven (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1 :=
  stepTransform (s := Fin 2 ⊕ Fin 2) 1 p₀
    (fun x : ChamberSite T ↦
      torusBlockIndex L N (siteCast (hT.symm.trans (towerSize_one L N)) x.1))
    (fun x ↦ chamberStepBlockPhase L 0 N q αχ ((towerCurlScale L (Fin 3) 1)⁻¹ • A) 0
      (siteCast (hT.symm.trans (towerSize_one L N)) x.1)) (1 / L) L
    (chamberStepOutgoingPhase L 0 N q ((towerCurlScale L (Fin 3) 1)⁻¹ • A))
    (fun z : (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N → ℝ ↦
      chamberLevelZeroDensity ρ μ T q αχ εv m (∅ : Finset (Finset Unit)) (fun _ _ ↦ 0)
        (linkTransport hT
          (towerField (Fin 3) L 1 N A (TowerFluct.cons (sliceBasis N bE *ᵥ z) 0))) 0)

/-- **The level-one density is the box integral of the block integrals of the level-zero
densities** (QED3.tex l.10666–10682). -/
theorem towerStepDensity_eq (ρ p₀ q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (μ : ℝ)
    (εv : ℂ) (m : ℝ) (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) :
    towerStepDensity L N hT bE ρ p₀ q αχ μ εv m A =
      ∫ z in Set.univ.pi fun _ ↦ Set.Icc (-p₀) p₀,
        towerStepBlockIntegral L N hT q αχ A
          (chamberLevelZeroDensity ρ μ T q αχ εv m (∅ : Finset (Finset Unit)) (fun _ _ ↦ 0)
            (linkTransport hT
              (towerField (Fin 3) L 1 N A (TowerFluct.cons (sliceBasis N bE *ᵥ z) 0))) 0)
        ∂(Measure.pi fun _ : (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N ↦
          gaussianReal 0 1) := by
  rw [towerStepDensity, stepTransform, WeightedEven.blockTransform, one_smul]
  rfl

/-- **The block integral of the level-zero density at the fine field of the tower, at a positive
reference mass and a positive lattice mass** (QED3_supplement.tex l.4507–4515 at `j = 0`): for
`ρ ≥ 0`, `L > 1`, `μ > 0` and `μ + m > 0` there is a nonzero constant `C`, the same at every
terminal field and every fluctuation of the one-step tower, such that the block integral of the
level-zero density is `C det G_0(ζ)` times `exp(-⟨Ψ̄', 𝒟(ζ) Ψ'⟩)`, `G_0 = L⁻¹ B(ζ)`, with the
operators of the tower at the lattice mass `μ + m`. -/
theorem exists_towerStepBlockIntegral_chamberLevelZeroDensity_eq (hL : 1 < L) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) {μ : ℝ} (hμ : 0 < μ) (εv : ℂ)
    {m : ℝ} (hm : 0 < μ + m) :
    ∃ C : ℂ, C ≠ 0 ∧ ∀ (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
      (ζ : TowerFluct (Fin 3) L N 1),
      towerStepBlockIntegral L N hT q αχ A
          (chamberLevelZeroDensity ρ μ T q αχ εv m (∅ : Finset (Finset Unit)) (fun _ _ ↦ 0)
            (linkTransport hT (towerField (Fin 3) L 1 N A ζ)) 0) =
        (C * ((((L : ℝ) : ℂ))⁻¹ • towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          1 N q αχ (μ + m) A ζ).det) •
          NormedSpace.exp (WeightedEven.gaussianFormEven 1 (towerCoarseOperator L chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ 1 N q αχ (μ + m) A ζ)) := by
  subst hT
  have hγ : ∀ ν, (chamberGamma ν).IsHermitian := fun ν ↦
    (isHermitian_pauli ν).fromBlocks (by simp) (isHermitian_pauli ν).neg
  have hd := (isUnit_det_levelZero_chamberSeamField hγ (fun i ↦ (standardWeights_pos i).le)
    sum_smul_bondDirection_standard hρ L N hμ q αχ).1
  have hval : ∀ D : Matrix ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))
      ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ℂ,
      WeightedEven.val _ 1 (NormedSpace.exp (WeightedEven.gaussianFormEven 1 D)) =
        IsNilpotent.exp (gaussianForm D) := fun D ↦ by
    simpa using WeightedEven.val_exp_gaussianFormEven_add (w := 1) D 0
  refine ⟨Complex.exp (-(εv * ((towerSize L N 1 : ℕ) : ℂ) ^ 3)) *
    (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (towerSize L N 1)) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q (chamberSeamField (towerSize L N 1) αχ)) i +
        (μ : ℂ) • 1).det⁻¹,
    mul_ne_zero (Complex.exp_ne_zero _) (inv_ne_zero hd.ne_zero), fun A ζ ↦ ?_⟩
  have key := val_blockIntegral_chamberLevelZeroDensity_towerField_of_pos L N hL rfl
    (towerSize_one L N) hρ hm q αχ εv (∅ : Finset (Finset Unit)) (fun _ _ ↦ 0) A ζ
  rw [Finset.sum_empty, add_zero] at key
  refine WeightedEven.val_injective _ _ (key.trans ?_)
  rw [map_smul, hval]
  congr 1
  ring

/-- **Every linear functional of the level-one density is a box integral, and the weight is
continuous** (QED3_supplement.tex l.4448–4451 and l.4458–4465 for one step): for `ρ ≥ 0`,
`L > 1`, `μ > 0` and `μ + m > 0` there is a nonzero constant `C` such that, at every terminal
field `A`, the weight `ζ ↦ det G_0(ζ)`, `G_0 = L⁻¹ B`, is continuous in the photon coordinates
of the step, and every linear functional `ℓ` of the level-one density is the integral over the
box of `C det G_0(ζ) ℓ(exp(-⟨Ψ̄', 𝒟(ζ) Ψ'⟩))`. -/
theorem exists_apply_val_towerStepDensity_eq (hL : 1 < L) {ρ : ℝ} (hρ : 0 ≤ ρ) (p₀ q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) {μ : ℝ} (hμ : 0 < μ) (εv : ℂ) {m : ℝ}
    (hm : 0 < μ + m) :
    ∃ C : ℂ, C ≠ 0 ∧ ∀ A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ,
      (Continuous fun z : (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N → ℝ ↦
        ((((L : ℝ) : ℂ))⁻¹ • towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ 1 N
          q αχ (μ + m) A (TowerFluct.cons (sliceBasis N bE *ᵥ z) 0)).det) ∧
      ∀ ℓ : ExteriorAlgebra ℂ ((((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℂ) →ₗ[ℂ] ℂ,
        ℓ (WeightedEven.val _ 1 (towerStepDensity L N hT bE ρ p₀ q αχ μ εv m A)) =
          ∫ z in Set.univ.pi fun _ ↦ Set.Icc (-p₀) p₀,
            C * ((((L : ℝ) : ℂ))⁻¹ • towerBlockedOperator L chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ 1 N q αχ (μ + m) A
              (TowerFluct.cons (sliceBasis N bE *ᵥ z) 0)).det *
              ℓ (IsNilpotent.exp (gaussianForm (towerCoarseOperator L chamberGamma
                ![6, 6 * √2, 6 * √2, 6] ρ 1 N q αχ (μ + m) A
                (TowerFluct.cons (sliceBasis N bE *ᵥ z) 0))))
            ∂(Measure.pi fun _ : (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N ↦
              gaussianReal 0 1) := by
  obtain ⟨C, hC, hU⟩ :=
    exists_towerStepBlockIntegral_chamberLevelZeroDensity_eq L N hT hL hρ q αχ hμ εv hm
  subst hT
  have hval : ∀ D : Matrix ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))
      ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ℂ,
      WeightedEven.val _ 1 (NormedSpace.exp (WeightedEven.gaussianFormEven 1 D)) =
        IsNilpotent.exp (gaussianForm D) := fun D ↦ by
    simpa using WeightedEven.val_exp_gaussianFormEven_add (w := 1) D 0
  refine ⟨C, hC, fun A ↦ ?_⟩
  have hfield : Continuous fun z : (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N → ℝ ↦
      linkTransport rfl
        (towerField (Fin 3) L 1 N A (TowerFluct.cons (sliceBasis N bE *ᵥ z) 0)) := by
    have h : (fun z : (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N → ℝ ↦
        linkTransport rfl
          (towerField (Fin 3) L 1 N A (TowerFluct.cons (sliceBasis N bE *ᵥ z) 0))) =
        fun z ↦ blockMinimizer L N 0 A + sliceSqrt (Fin 3) L N 0 *ᵥ (sliceBasis N bE *ᵥ z) :=
      funext fun z ↦ (linkTransport_self _ _).trans (towerField_one_cons L N A _)
    rw [h]
    exact continuous_const.add
      (continuous_const.matrix_mulVec (continuous_const.matrix_mulVec continuous_id))
  have hFc : Continuous fun z : (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N → ℝ ↦
      chamberLevelZeroDensity ρ μ (towerSize L N 1) q αχ εv m (∅ : Finset (Finset Unit))
        (fun _ _ ↦ 0)
        (linkTransport rfl
          (towerField (Fin 3) L 1 N A (TowerFluct.cons (sliceBasis N bE *ᵥ z) 0))) 0 :=
    (continuous_chamberLevelZeroDensity ρ μ _ q αχ εv m (∅ : Finset (Finset Unit))
      (fun _ _ ↦ 0) 0).comp' hfield
  have hF : IntegrableOn (fun z : (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N → ℝ ↦
      chamberLevelZeroDensity ρ μ (towerSize L N 1) q αχ εv m (∅ : Finset (Finset Unit))
        (fun _ _ ↦ 0)
        (linkTransport rfl
          (towerField (Fin 3) L 1 N A (TowerFluct.cons (sliceBasis N bE *ᵥ z) 0))) 0)
      (Set.univ.pi fun _ ↦ Set.Icc (-p₀) p₀)
      (Measure.pi fun _ : (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N ↦
        gaussianReal 0 1) :=
    ContinuousOn.integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc)
      hFc.continuousOn
  have hdet : (fun z : (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N → ℝ ↦
      ((((L : ℝ) : ℂ))⁻¹ • towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ 1 N
        q αχ (μ + m) A (TowerFluct.cons (sliceBasis N bE *ᵥ z) 0)).det) =
      fun z ↦ C⁻¹ * constCoeff (WeightedEven.val _ 1 (towerStepBlockIntegral L N rfl q αχ A
        (chamberLevelZeroDensity ρ μ (towerSize L N 1) q αχ εv m (∅ : Finset (Finset Unit))
          (fun _ _ ↦ 0)
          (linkTransport rfl
            (towerField (Fin 3) L 1 N A (TowerFluct.cons (sliceBasis N bE *ᵥ z) 0))) 0))) :=
    funext fun z ↦ by
      have h2 := congrArg (fun x : WeightedEven (Pi.basisFun ℂ
          (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1 ↦
        constCoeff (WeightedEven.val _ 1 x)) (hU A (TowerFluct.cons (sliceBasis N bE *ᵥ z) 0))
      simp only [map_smul, hval, smul_eq_mul, constCoeff_exp_gaussianForm, mul_one] at h2
      rw [h2, ← mul_assoc, inv_mul_cancel₀ hC, one_mul]
  refine ⟨?_, fun ℓ ↦ ?_⟩
  · rw [hdet]
    exact continuous_const.mul ((LinearMap.continuous_of_finiteDimensional
      (constCoeff.comp ((WeightedEven.val _ 1).toLinearMap.comp
        (towerStepBlockIntegral L N rfl q αχ A)))).comp hFc)
  · rw [towerStepDensity_eq]
    refine ((LinearMap.toContinuousLinearMap
      (ℓ.comp (WeightedEven.val _ 1).toLinearMap)).integral_comp_comm
        ((LinearMap.toContinuousLinearMap
          (towerStepBlockIntegral L N rfl q αχ A)).integrable_comp hF)).symm.trans ?_
    refine congrArg (MeasureTheory.integral _) (funext fun z ↦ ?_)
    have h2 := congrArg (fun x : WeightedEven (Pi.basisFun ℂ
        (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1 ↦ ℓ (WeightedEven.val _ 1 x))
      (hU A (TowerFluct.cons (sliceBasis N bE *ᵥ z) 0))
    simp only [map_smul, hval, smul_eq_mul] at h2
    exact h2

/-- **The scalar part of the level-one density is not zero** (QED3_supplement.tex l.4985–4994:
the density is divided by its value at `Ψ = 0`): for `ρ ≥ 0`, `L > 1`, a positive box radius, a
positive reference mass `μ` and a positive lattice mass `μ + m`, at every charge, character,
vacuum energy and terminal field. The scalar part is `C ∫_{Box} det G_0(ζ) dμ_I(ζ)` with
`C ≠ 0` and `det G_0 > 0`. -/
theorem constCoeff_val_towerStepDensity_ne_zero (hL : 1 < L) {ρ : ℝ} (hρ : 0 ≤ ρ) {p₀ : ℝ}
    (hp₀ : 0 < p₀) (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) {μ : ℝ} (hμ : 0 < μ) (εv : ℂ)
    {m : ℝ} (hm : 0 < μ + m) (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) :
    constCoeff (WeightedEven.val _ 1 (towerStepDensity L N hT bE ρ p₀ q αχ μ εv m A)) ≠ 0 := by
  obtain ⟨C, hC, hU⟩ :=
    exists_apply_val_towerStepDensity_eq L N hT bE hL hρ p₀ q αχ hμ εv hm
  obtain ⟨hcont, hcoef⟩ := hU A
  obtain ⟨d, hd⟩ : ∃ d : ((Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N → ℝ) → ℂ,
      ∀ z, d z = ((((L : ℝ) : ℂ))⁻¹ • towerBlockedOperator L chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ 1 N q αχ (μ + m) A
        (TowerFluct.cons (sliceBasis N bE *ᵥ z) 0)).det := ⟨_, fun _ ↦ rfl⟩
  have hd' : (fun z : (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N → ℝ ↦
      ((((L : ℝ) : ℂ))⁻¹ • towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ 1 N
        q αχ (μ + m) A (TowerFluct.cons (sliceBasis N bE *ᵥ z) 0)).det) = d :=
    funext fun z ↦ (hd z).symm
  have hLpos : (0 : ℂ) < (((L : ℝ) : ℂ))⁻¹ := by
    rw [← Complex.ofReal_inv]
    exact Complex.zero_lt_real.2 (inv_pos.2 (Nat.cast_pos.2 (NeZero.pos L)))
  have hpos : ∀ z, 0 < d z := fun z ↦ by
    rw [hd z, Matrix.det_smul]
    exact mul_pos (pow_pos hLpos _)
      (det_towerBlockedOperator_chamberGamma_standard_pos L hρ hL le_rfl N q αχ hm A _)
  have hrepos : ∀ z, 0 < (d z).re := fun z ↦ (Complex.pos_iff.1 (hpos z)).1
  have hre : d = fun z ↦ (((d z).re : ℝ) : ℂ) := funext fun z ↦
    Complex.ext (Complex.ofReal_re _).symm
      ((Complex.pos_iff.1 (hpos z)).2.symm.trans (Complex.ofReal_im _).symm)
  have hS : (Measure.pi fun _ : (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N ↦
      gaussianReal 0 1) (Set.univ.pi fun _ ↦ Set.Icc (-p₀) p₀) ≠ 0 := by
    rw [Measure.pi_pi]
    exact Finset.prod_ne_zero_iff.2 fun i _ ↦ (gaussianReal_Icc_pos hp₀).ne'
  have hint : Integrable (fun z ↦ (d z).re)
      ((Measure.pi fun _ : (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N ↦
        gaussianReal 0 1).restrict (Set.univ.pi fun _ ↦ Set.Icc (-p₀) p₀)) :=
    ContinuousOn.integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc)
      (Complex.continuous_re.comp (hd' ▸ hcont)).continuousOn
  have hsupp : Function.support (fun z ↦ (d z).re) = Set.univ :=
    Set.eq_univ_of_forall fun z ↦ (hrepos z).ne'
  have hI : 0 < ∫ z in Set.univ.pi fun _ ↦ Set.Icc (-p₀) p₀, (d z).re
      ∂(Measure.pi fun _ : (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N ↦
        gaussianReal 0 1) :=
    (integral_pos_iff_support_of_nonneg (fun z ↦ (hrepos z).le) hint).2 (by
      rw [hsupp, Measure.restrict_apply_univ]
      exact pos_iff_ne_zero.2 hS)
  rw [hcoef constCoeff]
  simp only [constCoeff_exp_gaussianForm, mul_one]
  rw [integral_const_mul, hd', hre, integral_complex_ofReal]
  exact mul_ne_zero hC (Complex.ofReal_ne_zero.2 hI.ne')

/-- **The block integral of the level-zero density at the fine field of the tower, with its
constant** (QED3_supplement.tex l.4507–4515 at `j = 0`): for `ρ ≥ 0`, `L > 1` and a positive
lattice mass `μ + m`, at every reference mass, terminal field and fluctuation of the one-step
tower, the block integral of the level-zero density is
`e^{-ε^v T³} det(D_0(A_χ) + μ)⁻¹ det G_0(ζ)` times `exp(-⟨Ψ̄', 𝒟(ζ) Ψ'⟩)`, `G_0 = L⁻¹ B(ζ)`, with
the operators of the tower at the lattice mass `μ + m`. Where the reference determinant
vanishes both sides are `0`. -/
theorem towerStepBlockIntegral_chamberLevelZeroDensity_eq (hL : 1 < L) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (μ : ℝ) (εv : ℂ) {m : ℝ} (hm : 0 < μ + m)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (ζ : TowerFluct (Fin 3) L N 1) :
    towerStepBlockIntegral L N hT q αχ A
        (chamberLevelZeroDensity ρ μ T q αχ εv m (∅ : Finset (Finset Unit)) (fun _ _ ↦ 0)
          (linkTransport hT (towerField (Fin 3) L 1 N A ζ)) 0) =
      (Complex.exp (-(εv * (T : ℂ) ^ 3)) *
          (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q (chamberSeamField T αχ)) i +
              (μ : ℂ) • 1).det⁻¹ *
          ((((L : ℝ) : ℂ))⁻¹ • towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            1 N q αχ (μ + m) A ζ).det) •
        NormedSpace.exp (WeightedEven.gaussianFormEven 1 (towerCoarseOperator L chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ 1 N q αχ (μ + m) A ζ)) := by
  subst hT
  have hval : ∀ D : Matrix ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))
      ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ℂ,
      WeightedEven.val _ 1 (NormedSpace.exp (WeightedEven.gaussianFormEven 1 D)) =
        IsNilpotent.exp (gaussianForm D) := fun D ↦ by
    simpa using WeightedEven.val_exp_gaussianFormEven_add (w := 1) D 0
  have key := val_blockIntegral_chamberLevelZeroDensity_towerField_of_pos L N hL rfl
    (towerSize_one L N) hρ hm q αχ εv (∅ : Finset (Finset Unit)) (fun _ _ ↦ 0) A ζ
  rw [Finset.sum_empty, add_zero] at key
  refine WeightedEven.val_injective _ _ (key.trans ?_)
  rw [map_smul, hval]
  congr 1
  ring

/-- **The level-one density is a constant times the box integral of the Gaussians of the coarse
operator, as an identity in the even algebra** (QED3_supplement.tex l.4544–4547 for one step):
for `ρ ≥ 0`, `L > 1` and a positive lattice mass `μ + m`, at every reference mass, radius and
terminal field,
`𝓕_1 = e^{-ε^v T³} det(D_0(A_χ) + μ)⁻¹ ∫_{Box} det G_0(ζ) exp(-⟨Ψ̄', 𝒟(ζ) Ψ'⟩) dμ_I(ζ)`,
`G_0 = L⁻¹ B(ζ)`, in the photon coordinates of the step. The constant does not depend on the
terminal field or on the radius. -/
theorem towerStepDensity_eq_smul_setIntegral (hL : 1 < L) {ρ : ℝ} (hρ : 0 ≤ ρ) (p₀ q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (μ : ℝ) (εv : ℂ) {m : ℝ} (hm : 0 < μ + m)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) :
    towerStepDensity L N hT bE ρ p₀ q αχ μ εv m A =
      (Complex.exp (-(εv * (T : ℂ) ^ 3)) *
          (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q (chamberSeamField T αχ)) i +
              (μ : ℂ) • 1).det⁻¹) •
        ∫ z in Set.univ.pi fun _ ↦ Set.Icc (-p₀) p₀,
          ((((L : ℝ) : ℂ))⁻¹ • towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              1 N q αχ (μ + m) A (TowerFluct.cons (sliceBasis N bE *ᵥ z) 0)).det •
            NormedSpace.exp (WeightedEven.gaussianFormEven 1 (towerCoarseOperator L chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ 1 N q αχ (μ + m) A
              (TowerFluct.cons (sliceBasis N bE *ᵥ z) 0)))
          ∂(Measure.pi fun _ : (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N ↦
            gaussianReal 0 1) := by
  rw [towerStepDensity_eq, ← integral_smul]
  refine congrArg (MeasureTheory.integral _) (funext fun z ↦ ?_)
  rw [towerStepBlockIntegral_chamberLevelZeroDensity_eq L N hT hL hρ q αχ μ εv hm A, smul_smul]

/-- **The scalar law of the level-one density** (QED3_supplement.tex l.4969–4973: the level-zero
density "equals a positive number multiplied by `exp{-⟨Ψ̄, (D_{A_0} + tη) Ψ⟩}`. Each map `𝐓_j` is
linear"): for reference masses `μ`, `μ'`, vacuum energies `ε^v`, `ε^v'` and real added masses
with one lattice mass `μ + m = μ' + m'`, of any sign, the two level-one densities are
proportional, with the scalar factors `det(48⁻¹ (D_0(A_χ) + μ))⁻¹ e^{-ε^v T³}` of the level-zero
densities cross-multiplied; the factors do not depend on the radius or on the terminal field.
No hypothesis on the masses. -/
theorem smul_towerStepDensity_eq_smul_of_add_eq (ρ p₀ q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) {μ μ' m m' : ℝ} (h : μ + m = μ' + m') (εv εv' : ℂ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) :
    ((((48 : ℂ)⁻¹ • (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q (chamberSeamField T αχ)) i +
            (μ' : ℂ) • 1)).det)⁻¹ * Complex.exp (-(εv' * (T : ℂ) ^ 3))) •
        towerStepDensity L N hT bE ρ p₀ q αχ μ εv m A =
      ((((48 : ℂ)⁻¹ • (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q (chamberSeamField T αχ)) i +
            (μ : ℂ) • 1)).det)⁻¹ * Complex.exp (-(εv * (T : ℂ) ^ 3))) •
        towerStepDensity L N hT bE ρ p₀ q αχ μ' εv' m' A := by
  rw [towerStepDensity_eq, towerStepDensity_eq, ← integral_smul, ← integral_smul]
  refine congrArg (MeasureTheory.integral _) (funext fun z ↦ ?_)
  exact ((towerStepBlockIntegral L N hT q αχ A).map_smul _ _).symm.trans
    ((congrArg (towerStepBlockIntegral L N hT q αχ A)
      (smul_chamberLevelZeroDensity_eq_smul_of_add_eq ρ T q αχ h εv εv' _)).trans
      ((towerStepBlockIntegral L N hT q αχ A).map_smul _ _))

/-- **The level-one density depends on the reference mass and the vacuum energy through a
nonzero scalar that is constant in the radius and in the terminal field** (QED3_supplement.tex
l.4969–4973 with l.4981–4983, "up to a positive factor"): for `ρ ≥ 0`, positive reference
masses `μ`, `μ'` and real added masses with one lattice mass `μ + m = μ' + m'`, of any sign,
there is `c ≠ 0` with `𝓕_1(μ, ε^v, m) = c 𝓕_1(μ', ε^v', m')` at every radius and terminal
field. -/
theorem exists_ne_zero_towerStepDensity_eq_smul {ρ : ℝ} (hρ : 0 ≤ ρ) (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) {μ μ' : ℝ} (hμ : 0 < μ) (hμ' : 0 < μ') {m m' : ℝ}
    (h : μ + m = μ' + m') (εv εv' : ℂ) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ (p₀ : ℝ) (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ),
      towerStepDensity L N hT bE ρ p₀ q αχ μ εv m A =
        c • towerStepDensity L N hT bE ρ p₀ q αχ μ' εv' m' A := by
  have hK := inv_det_levelZero_mul_exp_ne_zero L N hT hρ q αχ hμ εv
  have hK' := inv_det_levelZero_mul_exp_ne_zero L N hT hρ q αχ hμ' εv'
  refine ⟨_⁻¹ * _, mul_ne_zero (inv_ne_zero hK') hK, fun p₀ A ↦ ?_⟩
  have key := smul_towerStepDensity_eq_smul_of_add_eq L N hT bE ρ p₀ q αχ h εv εv' A
  rw [mul_smul, ← key, inv_smul_smul₀ hK']

/-- **The level-one density is its scalar part times the exponential of a logarithm, and its
reading is read from that logarithm** (QED3_supplement.tex l.4990–4994 at `k = 1`,
`log(𝓕_1(Ω; Ψ) / 𝓕_1(Ω; 0))`): for `ρ ≥ 0`, `L > 1`, a positive box radius, a positive
reference mass and a positive lattice mass `μ + m`, at every charge, character, vacuum energy
and terminal field, the scalar part `x_∅` of the density `x` is not zero, `x = x_∅ exp ℓ` with
`ℓ` the logarithmic series at `x / x_∅`, and the reading of `x` at every vector `v` is minus the
component of degree `(1, 1)` of `ℓ` at `(v̄, v)`. -/
theorem towerStepDensity_eq_smul_exp_seriesLog (hL : 1 < L) {ρ : ℝ} (hρ : 0 ≤ ρ) {p₀ : ℝ}
    (hp₀ : 0 < p₀) (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) {μ : ℝ} (hμ : 0 < μ) (εv : ℂ)
    {m : ℝ} (hm : 0 < μ + m) (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) :
    constCoeff (WeightedEven.val _ 1 (towerStepDensity L N hT bE ρ p₀ q αχ μ εv m A)) ≠ 0 ∧
      towerStepDensity L N hT bE ρ p₀ q αχ μ εv m A =
        constCoeff (WeightedEven.val _ 1 (towerStepDensity L N hT bE ρ p₀ q αχ μ εv m A)) •
          NormedSpace.exp (NormedSpace.seriesLog ℂ
            ((constCoeff (WeightedEven.val _ 1
              (towerStepDensity L N hT bE ρ p₀ q αχ μ εv m A)))⁻¹ •
                towerStepDensity L N hT bE ρ p₀ q αχ μ εv m A)) ∧
      ∀ v : (Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2) → ℂ,
        quadraticReading v
            (WeightedEven.val _ 1 (towerStepDensity L N hT bE ρ p₀ q αχ μ εv m A)) =
          -(bilinearCoeff (star v) v (WeightedEven.val _ 1 (NormedSpace.seriesLog ℂ
            ((constCoeff (WeightedEven.val _ 1
              (towerStepDensity L N hT bE ρ p₀ q αχ μ εv m A)))⁻¹ •
                towerStepDensity L N hT bE ρ p₀ q αχ μ εv m A)))) := by
  have hx := constCoeff_val_towerStepDensity_ne_zero L N hT bE hL hρ hp₀ q αχ hμ εv hm A
  refine ⟨hx, ?_, fun v ↦ quadraticReading_val_eq_neg_bilinearCoeff_seriesLog _ v hx⟩
  rw [exp_seriesLog_inv_constCoeff_smul _ hx, smul_smul, mul_inv_cancel₀ hx, one_smul]

end StepDensity

/-! ### The left side of the carrier's level-zero exact step -/

section CarrierStep

variable (L : ℕ) [NeZero L] (N : ℕ) [NeZero N]
  [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))]
  [LinearOrder (ChamberSite (L ^ 0 * (L * N)) × (Fin 2 ⊕ Fin 2))] {κb : Type*} [Fintype κb]
  (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))

/-- **The left side of the carrier's level-zero exact step is the level-one density of the
one-step tower** (QED3.tex l.10666–10682; the left side of
`stepTransform_chamberLevelZeroDensity_eq_chamberInputDensity_levelZero_of_det`, at the zero
external connection `𝒞' = 0`, in its spelling `(connectionScale L (L ^ 0) N (0, 0)).1` of the
connection of the density and `L ^ 0 * (L * N)` of the fine side): for every reference mass `μ`,
vacuum energy `ε^v`, real added mass `m`, family of polymers and external family `𝔓`, basis of
the photon slice, box radius and level-one field `A'` of the source, the block transformation of
the level-zero densities at the photon block fields is `exp(∑_X 𝔓(X, 0))` times
`towerStepDensity` at the terminal field `c_1 A'`, `c_1 = towerCurlScale L (Fin 3) 1`. -/
theorem stepTransform_chamberLevelZeroDensity_eq_smul_towerStepDensity (ρ p₀ q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (μ : ℝ) (εv : ℂ) (m : ℝ) {Cb : Type*}
    (Pol : Finset (Finset Cb))
    (𝔓 : Finset Cb → (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N))) (Fin 3) → ℂ) → ℂ)
    (A' : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (h₀ : L ^ 0 * (L * N) = L * N)
    (h₁ : L * N = L ^ 0 * (L * N)) (h₂ : towerSize L N 1 = L ^ 0 * (L * N)) :
    stepTransform (s := Fin 2 ⊕ Fin 2) 1 p₀
        (fun x : ChamberSite (L ^ 0 * (L * N)) ↦ torusBlockIndex L N (siteCast h₀ x.1))
        (fun x ↦ chamberStepBlockPhase L 0 N q αχ A' 0 (siteCast h₀ x.1)) (1 / L) L
        (chamberStepOutgoingPhase L 0 N q A')
        (fun z ↦ chamberLevelZeroDensity ρ μ (L ^ 0 * (L * N)) q αχ εv m Pol 𝔓
          (linkTransport h₁ (chamberBlockField L N 0 bE A' z))
          (connectionScale L (L ^ 0) N (0, 0)).1) =
      Complex.exp (∑ X ∈ Pol, 𝔓 X 0) •
        towerStepDensity L N h₂ bE ρ p₀ q αχ μ εv m (towerCurlScale L (Fin 3) 1 • A') := by
  have hC : (connectionScale (ι := Fin 3) L (L ^ 0) N (0, 0)).1 = 0 := by
    funext l
    simp [connectionScale]
  have hc1 : towerCurlScale L (Fin 3) 1 ≠ 0 := (towerCurlScale_pos 1).ne'
  have hF : ∀ z : (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N → ℝ,
      chamberLevelZeroDensity ρ μ (L ^ 0 * (L * N)) q αχ εv m Pol 𝔓
          (linkTransport h₁ (chamberBlockField L N 0 bE A' z)) 0 =
        Complex.exp (∑ X ∈ Pol, 𝔓 X 0) •
          chamberLevelZeroDensity ρ μ (L ^ 0 * (L * N)) q αχ εv m (∅ : Finset (Finset Unit))
            (fun _ _ ↦ 0)
            (linkTransport h₂ (towerField (Fin 3) L 1 N (towerCurlScale L (Fin 3) 1 • A')
              (TowerFluct.cons (sliceBasis N bE *ᵥ z) 0))) 0 := fun z ↦ by
    rw [linkTransport_chamberBlockField_zero_eq_towerField L N bE A' z h₁ h₂]
    simp only [chamberLevelZeroDensity, WeightedEven.gaussianDensity, Finset.sum_empty,
      add_zero, smul_smul]
    congr 1
    rw [Complex.exp_add]
    ring
  rw [hC, towerStepDensity, inv_smul_smul₀ hc1, stepTransform, stepTransform,
    WeightedEven.blockTransform, WeightedEven.blockTransform, one_smul, one_smul,
    ← integral_smul]
  refine congrArg (MeasureTheory.integral _) (funext fun z ↦ ?_)
  rw [hF z, map_smul]

end CarrierStep

/-! ### Two successive block integrations -/

section DepthTwo

variable (L : ℕ) [NeZero L] (N : ℕ) [NeZero N]
  [LinearOrder (ChamberSite (towerSize L (L * N) 1) × (Fin 2 ⊕ Fin 2))]
  [LinearOrder ((Fin 3 → ZMod (L * N)) × (Fin 2 ⊕ Fin 2))]
  [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))]

/-- **Two successive block integrations give the coarse operator of the tower of two steps**
(QED3_supplement.tex l.4507–4515 at `j = 0, 1`, l.4544–4547): at the chamber spin matrices and
the standard weights, `ρ ≥ 0`, `L > 1`, a positive reference mass `μ` and a positive lattice
mass `μ + m`, there is a nonzero constant `C` such that, for every terminal field `A` and all
fluctuations `ζ` of the tower of two steps above `(ℤ/N)³`, the level-one block integral (the
step data at the charge `q c_1`, the character `c_1⁻¹ α_χ` and the field `c_2⁻¹ A`) of the
level-zero block integral (the step data of the tower above `(ℤ/L N)³` at the terminal field
`A_1 = A^min(A) + Sq ζ₀`) of the level-zero density at the fine field of the tower is
`C det G_0 det G_1` times `exp(-⟨Ψ̄', 𝒟(ζ) Ψ'⟩)`, `𝒟(ζ)` the coarse operator of the tower of
two steps at the lattice mass `μ + m`. -/
theorem exists_blockIntegral_towerStepBlockIntegral_eq (hL : 1 < L) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) {μ : ℝ} (hμ : 0 < μ) (εv : ℂ) {m : ℝ}
    (hm : 0 < μ + m) :
    ∃ C : ℂ, C ≠ 0 ∧ ∀ (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
      (ζ : TowerFluct (Fin 3) L N (1 + 1)),
      WeightedEven.blockIntegral 1 1
          (blockAverageUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L N)
            (chamberStepBlockPhase L 1 N (q * towerCurlScale L (Fin 3) 1)
              ((towerCurlScale L (Fin 3) 1)⁻¹ • αχ) ((towerCurlScale L (Fin 3) (1 + 1))⁻¹ • A)
              0))
          (blockAverageUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L N) fun y ↦
            (chamberStepBlockPhase L 1 N (q * towerCurlScale L (Fin 3) 1)
              ((towerCurlScale L (Fin 3) 1)⁻¹ • αχ) ((towerCurlScale L (Fin 3) (1 + 1))⁻¹ • A)
              0 y)⁻¹)
          ((((1 : ℝ) / L : ℝ) : ℂ) * (L : ℂ) ^ 3)
          (fun z ↦ ((L : ℂ)⁻¹ * (chamberStepOutgoingPhase L 1 N
            (q * towerCurlScale L (Fin 3) 1) ((towerCurlScale L (Fin 3) (1 + 1))⁻¹ • A)
            z.1 : ℂ)) • Pi.single (toLex (z, 0)) 1)
          (fun z ↦ ((L : ℂ)⁻¹ * (((chamberStepOutgoingPhase L 1 N
            (q * towerCurlScale L (Fin 3) 1) ((towerCurlScale L (Fin 3) (1 + 1))⁻¹ • A)
            z.1)⁻¹ : ℂˣ) : ℂ)) • Pi.single (toLex (z, 1)) 1)
          (towerStepBlockIntegral L (L * N) rfl q αχ
            (blockMinimizer L N 1 A + sliceSqrt (Fin 3) L N 1 *ᵥ ζ.head)
            (chamberLevelZeroDensity ρ μ (towerSize L (L * N) 1) q αχ εv m
              (∅ : Finset (Finset Unit)) (fun _ _ ↦ 0)
              (towerField (Fin 3) L 1 (L * N)
                (blockMinimizer L N 1 A + sliceSqrt (Fin 3) L N 1 *ᵥ ζ.head) ζ.tail) 0)) =
        (C * ((((L : ℝ) : ℂ))⁻¹ • towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            1 (L * N) q αχ (μ + m)
            (blockMinimizer L N 1 A + sliceSqrt (Fin 3) L N 1 *ᵥ ζ.head) ζ.tail).det *
          (ChamberDirac.terminalFineMaps
            (towerCoarseOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ 1 (L * N) q αχ
              (μ + m) (blockMinimizer L N 1 A + sliceSqrt (Fin 3) L N 1 *ᵥ ζ.head) ζ.tail)
            (blockAverageUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L N)
              (towerStepPhase L 1 N q αχ A))
            (blockLiftUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L N)
              (towerStepPhase L 1 N q αχ A)) (1 / (L : ℝ))).det) •
          NormedSpace.exp (WeightedEven.gaussianFormEven 1 (towerCoarseOperator L chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (1 + 1) N q αχ (μ + m) A ζ)) := by
  have hγ : ∀ ν, (chamberGamma ν).IsHermitian := fun ν ↦
    (isHermitian_pauli ν).fromBlocks (by simp) (isHermitian_pauli ν).neg
  obtain ⟨C, hC, hU⟩ := exists_towerStepBlockIntegral_chamberLevelZeroDensity_eq L (L * N) rfl
    hL hρ q αχ hμ εv hm
  refine ⟨C, hC, fun A ζ ↦ ?_⟩
  have h := hU (blockMinimizer L N 1 A + sliceSqrt (Fin 3) L N 1 *ᵥ ζ.head) ζ.tail
  rw [linkTransport_self] at h
  rw [h, map_smul,
    blockIntegral_exp_gaussianFormEven_towerCoarseOperator L chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ hγ (fun i ↦ (standardWeights_pos i).le)
      sum_smul_bondDirection_standard hρ hL le_rfl N q αχ hm A ζ, smul_smul]

end DepthTwo

/-! ### The spelling of the fine torus -/

section Spelling

variable (L : ℕ) [NeZero L] (N : ℕ) [NeZero N]
  [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))]
  [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] {κb : Type*} [Fintype κb]
  (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))

/-- **The level-one density does not depend on the spelling of the fine torus**, under a family
of orders of the chamber generators: for every side `T` with a proof `hT : towerSize L N 1 = T`,
the density at `hT`, with the order of the family at `T`, is the density at the tower's own
spelling `towerSize L N 1`. -/
theorem towerStepDensity_eq_rfl {T : ℕ} [NeZero T] (hT : towerSize L N 1 = T) (ρ p₀ q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (μ : ℝ) (εv : ℂ) (m : ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) :
    towerStepDensity L N hT bE ρ p₀ q αχ μ εv m A =
      towerStepDensity L N rfl bE ρ p₀ q αχ μ εv m A := by
  subst hT
  rfl

end Spelling

end AbelianGauge

/-! ### Axiom guards -/

/-- info:
'AbelianGauge.stepTransform_one_smul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.stepTransform_one_smul

/-- info:
'AbelianGauge.smul_chamberLevelZeroDensity_eq_smul_of_add_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.smul_chamberLevelZeroDensity_eq_smul_of_add_eq

/-- info:
'AbelianGauge.inv_det_levelZero_mul_exp_ne_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.inv_det_levelZero_mul_exp_ne_zero

/-- info:
'AbelianGauge.towerStepDensity_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.towerStepDensity_eq

/-- info:
'AbelianGauge.exists_towerStepBlockIntegral_chamberLevelZeroDensity_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_towerStepBlockIntegral_chamberLevelZeroDensity_eq

/-- info:
'AbelianGauge.exists_apply_val_towerStepDensity_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_apply_val_towerStepDensity_eq

/-- info:
'AbelianGauge.constCoeff_val_towerStepDensity_ne_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.constCoeff_val_towerStepDensity_ne_zero

/-- info:
'AbelianGauge.towerStepBlockIntegral_chamberLevelZeroDensity_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.towerStepBlockIntegral_chamberLevelZeroDensity_eq

/-- info:
'AbelianGauge.towerStepDensity_eq_smul_setIntegral'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.towerStepDensity_eq_smul_setIntegral

/-- info:
'AbelianGauge.smul_towerStepDensity_eq_smul_of_add_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.smul_towerStepDensity_eq_smul_of_add_eq

/-- info:
'AbelianGauge.exists_ne_zero_towerStepDensity_eq_smul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_ne_zero_towerStepDensity_eq_smul

/-- info:
'AbelianGauge.towerStepDensity_eq_smul_exp_seriesLog'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.towerStepDensity_eq_smul_exp_seriesLog

/-- info:
'AbelianGauge.stepTransform_chamberLevelZeroDensity_eq_smul_towerStepDensity'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.stepTransform_chamberLevelZeroDensity_eq_smul_towerStepDensity

/-- info:
'AbelianGauge.exists_blockIntegral_towerStepBlockIntegral_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_blockIntegral_towerStepBlockIntegral_eq

/-- info:
'AbelianGauge.towerStepDensity_eq_rfl'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.towerStepDensity_eq_rfl

/-- info: 'AbelianGauge.towerSize_one' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.towerSize_one
