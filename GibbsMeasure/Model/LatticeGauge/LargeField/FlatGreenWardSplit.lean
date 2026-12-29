/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleConstrainedGreenDecay
public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatMinimizer
public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatCurlUnbounded
public import GibbsMeasure.Mathlib.Analysis.Matrix.ConstrainedGreenLandau

/-!
# The fully constrained Green operator of the flat `1`-forms splits by the Ward identities

At the trivial gauge field (`U = 1`) on the torus `(ℤ/n)^ι` with a multiscale geometry, let
`T = multiscaleOneFormOperator univ L k Ω 1 Q' 𝒬 a` (an averaging `Q'` of the cells with the kernel
of the flat axial cell sum), `G = T⁻¹`, `𝒬` the sum-normalised line sums of the bonds of the
levels, `d₀` the flat differences on the `1`-form coordinates and `R` the Landau projection of the
flat axial cell sum at coupling `1`. The carrier's constrained Green operator of the flat `1`-forms
is the matrix `(1 - H 𝒬) G - G d₀ R d₀* G`, `H = G 𝒬* (𝒬 G 𝒬*)⁻¹`
(`scale_inv_mul_constrainedGreen_mul_scale_inv_eq`, `exists_blockSchurNorm_constrainedGreen_le`).
This file identifies it with the variational object, the constrained Green operator
(`Submodule.constrainedGreen`) of `T` on the tangent space `Z = ker 𝒬 ∩ ker (R d₀*)`.

* `isPosOn_multiscaleOneFormOperator_one_of_isUnit`: `T` invertible is positive on every subspace
  (it is positive semidefinite, `posSemidef_multiscaleOneFormOperator`).
* `constrainedGreen_ker_inf_ker_multiscaleOneFormOperator_one_eq`: for `T` invertible,
  `𝔊_Z f = ((1 - H 𝒬) G - G d₀ R d₀* G) f`. It is `Matrix.constrainedGreen_ker_inf_ker_eq_of_ward`
  at `D = d₀`, `R`, `Q = 𝒬` and `P = G d₀ R`, whose Ward identities hold at the flat `1`-forms:
  `T P = d₀ R`, `P R = P`, `𝒬 P = 0` (`levelLineSum_mul_inv_mul_torusDiff_mul_landau`) and
  `R d₀* P = R` (`landau_mul_torusDiff_conjTranspose_mul_inv_mul_torusDiff_mul_landau`); `T` is
  positive definite and `𝒬` is onto (`injective_vecMul_levelLineSumMatrix_submatrix`), so
  `𝒬 G 𝒬*` is invertible.
* The one hypothesis that depends on the regime is the invertibility of `T`: for the flat axial
  cell sum at the coupling `a > 0`, `T` is positive definite on every multiscale geometry separated
  by `ϱ ≥ ϱ₀`, `ϱ₀` depending on `d`, `L` and `a` only
  (`exists_posDef_multiscaleOneFormOperator_one`).
* `constrainedGreen_ker_inf_ker_multiscaleOneFormOperator_one_eq_witness`: on the constant domains
  `Ω j = univ` with `L^k ∣ n` (separated at every `ϱ`,
  `isMultiscaleGeometry_const_univ_and_separated`) every hypothesis holds at once, for every
  volume, depth, axial order, colour type and coupling `a > 0`, and so does the conclusion.
* `inv_mul_torusDiff_mul_landau_mul_conjTranspose_mul_inv_ne_zero`: the gauge term is not zero on
  the one-cell torus `(ℤ/L^k)^ι` (`L ≥ 2`, `k ≥ 1`, one colour): the split is not the
  bond-constrained Green operator.

At `U = 1` only: the split of T. Bałaban, CMP 99 (1985), 389, (3.152)–(3.153) is at the background
`U`; its curved form is not proved here.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

attribute [local instance] instDecidableEqLevelBondRows

section Flat

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} {o : List ι} {a : ℝ}
  {Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {γ : ℝ}

/-- The flat gauge field. -/
local notation "𝟙" =>
  (1 : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))

/-- The flat differences read on the `1`-form coordinates of the torus. -/
local notation "𝒟" => Matrix.submatrix (torusDiffMatrix 𝟙)
  (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)
  (Subtype.val : {x : (ι → ZMod n) × κ // Prod.fst x ∈ (univ : Finset (ι → ZMod n))} →
    (ι → ZMod n) × κ)

/-- The flat Landau projection of the axial cell sum at coupling `1`. -/
local notation "ℛ₀" =>
  multiscaleLandauProjection univ L k Ω 𝟙 (layerCellSumMatrix o L k Ω 𝟙) 1

/-- The flat line sums read on the `1`-form coordinates of the torus. -/
local notation "𝒬₁" => Matrix.submatrix (levelLineSumMatrix univ o L k Ω 𝟙) id
  (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)

/-- The operator of the `1`-forms of the torus. -/
local notation "𝒯" =>
  multiscaleOneFormOperator univ L k Ω 𝟙 Q' (levelLineSumMatrix univ o L k Ω 𝟙) a

/-- **The operator of the `1`-forms of the torus, once invertible, is positive on every
subspace** (`a ≥ 0`): it is positive semidefinite (`posSemidef_multiscaleOneFormOperator`), hence
positive definite. -/
theorem isPosOn_multiscaleOneFormOperator_one_of_isUnit (ha : 0 ≤ a) (hT : IsUnit 𝒯)
    (K : Submodule ℝ (EuclideanSpace ℂ (BondOn (univ : Finset (ι → ZMod n)) κ))) :
    K.IsPosOn ((𝒯).toEuclideanLin.restrictScalars ℝ) :=
  ((posSemidef_multiscaleOneFormOperator univ 𝟙 Q' (levelLineSumMatrix univ o L k Ω 𝟙)
    ha).posDef_iff_isUnit.2 hT).isPosOn_toEuclideanLin K

/-- info:
'LatticeGauge.Multiscale.isPosOn_multiscaleOneFormOperator_one_of_isUnit'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isPosOn_multiscaleOneFormOperator_one_of_isUnit

/-- **The fully constrained Green operator of the flat `1`-forms splits by the Ward identities**:
for `T = multiscaleOneFormOperator univ L k Ω 1 Q' 𝒬 a` invertible (`Q'` an averaging of the cells
with the kernel of the flat axial cell sum), the constrained Green operator of `T` on
`ker 𝒬 ∩ ker (R d₀*)` is `(1 - H 𝒬) G - G d₀ R d₀* G`, `G = T⁻¹`, `H = G 𝒬* (𝒬 G 𝒬*)⁻¹`, `R` the
Landau projection of the flat axial cell sum at coupling `1` and `d₀` the flat differences. -/
theorem constrainedGreen_ker_inf_ker_multiscaleOneFormOperator_one_eq [Nonempty ι]
    (hgeom : IsMultiscaleGeometry L k Ω) (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) (ha : 0 ≤ a)
    (hγ : 0 < γ) (hQ : IsCellAverage L k Ω 𝟙 Q' a γ)
    (hKQ : IsUnit (cornerGreenSq univ L k Ω 𝟙 Q' a))
    (hker : ∀ l, averageOn univ L k Ω Q' *ᵥ l = 0 ↔
      averageOn univ L k Ω (layerCellSumMatrix o L k Ω 𝟙) *ᵥ l = 0)
    (hT : IsUnit 𝒯)
    (hpos : (LinearMap.ker ((𝒬₁).toEuclideanLin.restrictScalars ℝ) ⊓
      LinearMap.ker ((ℛ₀ * (𝒟)ᴴ).toEuclideanLin.restrictScalars ℝ)).IsPosOn
        ((𝒯).toEuclideanLin.restrictScalars ℝ))
    (f : EuclideanSpace ℂ (BondOn (univ : Finset (ι → ZMod n)) κ)) :
    ((LinearMap.ker ((𝒬₁).toEuclideanLin.restrictScalars ℝ) ⊓
      LinearMap.ker ((ℛ₀ * (𝒟)ᴴ).toEuclideanLin.restrictScalars ℝ)).constrainedGreen
        ((𝒯).toEuclideanLin.restrictScalars ℝ) hpos f :
          EuclideanSpace ℂ (BondOn (univ : Finset (ι → ZMod n)) κ)) =
      ((1 - constrainedMinimizer (𝒯)⁻¹ 𝒬₁ * 𝒬₁) * (𝒯)⁻¹ -
        (𝒯)⁻¹ * 𝒟 * ℛ₀ * (𝒟)ᴴ * (𝒯)⁻¹).toEuclideanLin f := by
  have hTd : (𝒯).PosDef :=
    (posSemidef_multiscaleOneFormOperator univ 𝟙 Q' (levelLineSumMatrix univ o L k Ω 𝟙)
      ha).posDef_iff_isUnit.2 hT
  have hTdet : IsUnit (𝒯).det := (isUnit_iff_isUnit_det _).1 hT
  have hR := isStarProjection_multiscaleLandauProjection univ
    (isUnit_cornerGreenSq_layerCellSumMatrix univ
      (isUnit_multiscaleOperatorOn_layerCellSumMatrix_one (κ := κ) hgeom o))
  have hRh : (ℛ₀)ᴴ = ℛ₀ := hR.isSelfAdjoint
  have hRR : ℛ₀ * ℛ₀ = ℛ₀ := hR.isIdempotentElem.eq
  have hS : IsUnit (𝒬₁ * (𝒯)⁻¹ * (𝒬₁)ᴴ).det := (isUnit_iff_isUnit_det _).1
    (hTd.inv.mul_mul_conjTranspose_same
      (injective_vecMul_levelLineSumMatrix_submatrix hgeom)).isUnit
  have hPR : (𝒯)⁻¹ * 𝒟 * ℛ₀ * ℛ₀ = (𝒯)⁻¹ * 𝒟 * ℛ₀ := by rw [Matrix.mul_assoc, hRR]
  have hTP : 𝒯 * ((𝒯)⁻¹ * 𝒟 * ℛ₀) = 𝒟 * ℛ₀ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hTdet, Matrix.one_mul]
  have hQP : 𝒬₁ * ((𝒯)⁻¹ * 𝒟 * ℛ₀) = 0 := by
    simpa only [Matrix.mul_assoc] using
      levelLineSum_mul_inv_mul_torusDiff_mul_landau hgeom ho ho' ha hγ hQ hKQ hker hT
  have hDP : ℛ₀ * (𝒟)ᴴ * ((𝒯)⁻¹ * 𝒟 * ℛ₀) = ℛ₀ := by
    simpa only [Matrix.mul_assoc] using
      landau_mul_torusDiff_conjTranspose_mul_inv_mul_torusDiff_mul_landau hgeom ho ho' ha hγ hQ
        hKQ hker hT
  have hGh : ((𝒯)⁻¹)ᴴ = (𝒯)⁻¹ := by rw [conjTranspose_nonsing_inv, hTd.isHermitian.eq]
  have e : (1 - constrainedMinimizer (𝒯)⁻¹ 𝒬₁ * 𝒬₁) * (𝒯)⁻¹ -
      (𝒯)⁻¹ * 𝒟 * ℛ₀ * (𝒟)ᴴ * (𝒯)⁻¹ =
      (𝒯)⁻¹ - (𝒯)⁻¹ * (𝒬₁)ᴴ * (𝒬₁ * (𝒯)⁻¹ * (𝒬₁)ᴴ)⁻¹ * 𝒬₁ * (𝒯)⁻¹ -
        (𝒯)⁻¹ * 𝒟 * ℛ₀ * ((𝒯)⁻¹ * 𝒟 * ℛ₀)ᴴ := by
    rw [conjTranspose_mul, conjTranspose_mul, hRh, hGh, constrainedMinimizer, Matrix.sub_mul,
      Matrix.one_mul, ← Matrix.mul_assoc ((𝒯)⁻¹ * 𝒟 * ℛ₀) ℛ₀, hPR]
    simp only [Matrix.mul_assoc]
  rw [e]
  exact constrainedGreen_ker_inf_ker_eq_of_ward hTd.isHermitian.eq hTdet hS hRh hPR hTP hQP hDP
    hpos f

/-- info:
'LatticeGauge.Multiscale.constrainedGreen_ker_inf_ker_multiscaleOneFormOperator_one_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms constrainedGreen_ker_inf_ker_multiscaleOneFormOperator_one_eq

end Flat

section Witness

universe u

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] {n : ℕ} [NeZero n] {κ : Type u}
  [Fintype κ] [DecidableEq κ] {L k : ℕ} {o : List ι} {a : ℝ}

/-- The flat gauge field. -/
local notation "𝟙" =>
  (1 : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))

/-- The flat differences read on the `1`-form coordinates of the torus. -/
local notation "𝒟" => Matrix.submatrix (torusDiffMatrix 𝟙)
  (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)
  (Subtype.val : {x : (ι → ZMod n) × κ // Prod.fst x ∈ (univ : Finset (ι → ZMod n))} →
    (ι → ZMod n) × κ)

/-- The flat Landau projection of the axial cell sum at coupling `1`, constant domains. -/
local notation "ℛᵤ" => multiscaleLandauProjection univ L k (fun _ ↦ univ) 𝟙
  (layerCellSumMatrix o L k (fun _ ↦ univ) 𝟙) 1

/-- The flat line sums read on the `1`-form coordinates, constant domains. -/
local notation "𝒬ᵤ" => Matrix.submatrix (levelLineSumMatrix univ o L k (fun _ ↦ univ) 𝟙) id
  (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)

/-- The operator of the `1`-forms of the torus for the axial cell sum, constant domains. -/
local notation "𝒯ᵤ" => multiscaleOneFormOperator univ L k (fun _ ↦ univ) 𝟙
  (layerCellSumMatrix o L k (fun _ ↦ univ) 𝟙) (levelLineSumMatrix univ o L k (fun _ ↦ univ) 𝟙) a

/-- **Joint witness of the Ward split at the flat `1`-forms**: on the constant domains
`Ω j = univ` of a torus with `L^k ∣ n` (a multiscale geometry separated at every `ϱ`,
`isMultiscaleGeometry_const_univ_and_separated`), for every axial order, colour type and coupling
`a > 0`, with `Q'` the flat axial cell sum, every hypothesis of
`constrainedGreen_ker_inf_ker_multiscaleOneFormOperator_one_eq` holds (the invertibility of `T` from
`exists_posDef_multiscaleOneFormOperator_one`, which is positive definite), and so does its
conclusion, for every proof of the positivity on the tangent space. -/
theorem constrainedGreen_ker_inf_ker_multiscaleOneFormOperator_one_eq_witness (hL : 1 ≤ L)
    (hLn : L ^ k ∣ n) (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) (ha : 0 < a) :
    (𝒯ᵤ).PosDef ∧
      ∀ (hpos : (LinearMap.ker ((𝒬ᵤ).toEuclideanLin.restrictScalars ℝ) ⊓
          LinearMap.ker ((ℛᵤ * (𝒟)ᴴ).toEuclideanLin.restrictScalars ℝ)).IsPosOn
            ((𝒯ᵤ).toEuclideanLin.restrictScalars ℝ))
        (f : EuclideanSpace ℂ (BondOn (univ : Finset (ι → ZMod n)) κ)),
        ((LinearMap.ker ((𝒬ᵤ).toEuclideanLin.restrictScalars ℝ) ⊓
          LinearMap.ker ((ℛᵤ * (𝒟)ᴴ).toEuclideanLin.restrictScalars ℝ)).constrainedGreen
            ((𝒯ᵤ).toEuclideanLin.restrictScalars ℝ) hpos f :
              EuclideanSpace ℂ (BondOn (univ : Finset (ι → ZMod n)) κ)) =
          ((1 - constrainedMinimizer (𝒯ᵤ)⁻¹ 𝒬ᵤ * 𝒬ᵤ) * (𝒯ᵤ)⁻¹ -
            (𝒯ᵤ)⁻¹ * 𝒟 * ℛᵤ * (𝒟)ᴴ * (𝒯ᵤ)⁻¹).toEuclideanLin f := by
  obtain ⟨ϱ₀, H⟩ := exists_posDef_multiscaleOneFormOperator_one ι hL ha
  have hgs := isMultiscaleGeometry_const_univ_and_separated (ι := ι) hL hLn ϱ₀
  have hTd := H ϱ₀ le_rfl n k (fun _ ↦ univ) o hgs.1 ho ho' hgs.2 κ
  have hγ : 0 < cellBound (Fintype.card ι) (1 / 2) a 0 := cellBound_one_pos (ι := ι) ha
  have hQ : IsCellAverage L k (fun _ ↦ univ) 𝟙 (layerCellSumMatrix o L k (fun _ ↦ univ) 𝟙) a
      (cellBound (Fintype.card ι) (1 / 2) a 0) :=
    isCellAverage_layerCellSumMatrix hgs.1 ho ho' le_rfl
      (fun c _ p _ ↦ by rw [zero_div]; simp [plaquetteHolonomy, squareHolonomy])
      (by norm_num) (by norm_num) ha.le
  exact ⟨hTd, fun hpos f ↦ constrainedGreen_ker_inf_ker_multiscaleOneFormOperator_one_eq hgs.1 ho
    ho' ha.le hγ hQ (isUnit_cornerGreenSq_layerCellSumMatrix univ
      (isUnit_multiscaleOperatorOn hgs.1 ha.le hγ hQ univ)) (fun _ ↦ Iff.rfl) hTd.isUnit hpos f⟩

/-- info:
'LatticeGauge.Multiscale.constrainedGreen_ker_inf_ker_multiscaleOneFormOperator_one_eq_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms constrainedGreen_ker_inf_ker_multiscaleOneFormOperator_one_eq_witness

end Witness

section NonDegenerate

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] {L k : ℕ} [NeZero (L ^ k)]
  {o : List ι} {a : ℝ}

/-- The flat gauge field of one colour on `(ℤ/L^k)^ι`. -/
local notation "𝟙₁" =>
  (1 : LatticeLink (ι → ZMod (L ^ k)) ι →
    unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))

/-- The flat differences read on the `1`-form coordinates of `(ℤ/L^k)^ι`, one colour. -/
local notation "𝒟₁" => Matrix.submatrix (torusDiffMatrix 𝟙₁)
  (Subtype.val : BondOn (univ : Finset (ι → ZMod (L ^ k))) Unit →
    ((ι → ZMod (L ^ k)) × ι) × Unit)
  (Subtype.val :
    {x : (ι → ZMod (L ^ k)) × Unit // Prod.fst x ∈ (univ : Finset (ι → ZMod (L ^ k)))} →
      (ι → ZMod (L ^ k)) × Unit)

/-- The flat Landau projection of the axial cell sum on the one-cell torus. -/
local notation "ℛ₁" => multiscaleLandauProjection univ L k
  (fun _ ↦ (univ : Finset (ι → ZMod (L ^ k)))) 𝟙₁ (layerCellSumMatrix o L k (fun _ ↦ univ) 𝟙₁) 1

/-- The operator of the `1`-forms for the axial cell sum on the one-cell torus. -/
local notation "𝒯₁" => multiscaleOneFormOperator univ L k
  (fun _ ↦ (univ : Finset (ι → ZMod (L ^ k)))) 𝟙₁ (layerCellSumMatrix o L k (fun _ ↦ univ) 𝟙₁)
  (levelLineSumMatrix univ o L k (fun _ ↦ univ) 𝟙₁) a

/-- **The gauge term of the split does not vanish** on the one-cell torus `(ℤ/L^k)^ι` (`L ≥ 2`,
`k ≥ 1`, one colour, `Ω j = univ`, the flat axial cell sum at any coupling `a > 0`):
`G d₀ R d₀* G ≠ 0`, so the constrained Green operator on `ker 𝒬 ∩ ker (R d₀*)` is not the
bond-constrained one `(1 - H 𝒬) G`. The Landau projection fixes every nonzero field of total sum
`0` (`multiscaleLandauProjection_const_univ_mulVec_eq_self`), so `R ≠ 0`, and `R d₀* G d₀ R = R`. -/
theorem inv_mul_torusDiff_mul_landau_mul_conjTranspose_mul_inv_ne_zero (hL : 2 ≤ L) (hk : 1 ≤ k)
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) (ha : 0 < a) :
    (𝒯₁)⁻¹ * 𝒟₁ * ℛ₁ * (𝒟₁)ᴴ * (𝒯₁)⁻¹ ≠ 0 := by
  have hL1 : 1 ≤ L := by omega
  have hgeom : IsMultiscaleGeometry L k (fun _ ↦ (univ : Finset (ι → ZMod (L ^ k)))) :=
    isMultiscaleGeometry_const_univ hL1 dvd_rfl
  have hγ : 0 < cellBound (Fintype.card ι) (1 / 2) a 0 := cellBound_one_pos (ι := ι) ha
  have hQ : IsCellAverage L k (fun _ ↦ univ) 𝟙₁ (layerCellSumMatrix o L k (fun _ ↦ univ) 𝟙₁) a
      (cellBound (Fintype.card ι) (1 / 2) a 0) :=
    isCellAverage_layerCellSumMatrix hgeom ho ho' le_rfl
      (fun c _ p _ ↦ by rw [zero_div]; simp [plaquetteHolonomy, squareHolonomy])
      (by norm_num) (by norm_num) ha.le
  have hTd := (constrainedGreen_ker_inf_ker_multiscaleOneFormOperator_one_eq_witness (κ := Unit)
    hL1 (dvd_refl (L ^ k)) ho ho' ha).1
  have hDP := landau_mul_torusDiff_conjTranspose_mul_inv_mul_torusDiff_mul_landau hgeom ho ho'
    ha.le hγ hQ (isUnit_cornerGreenSq_layerCellSumMatrix univ
      (isUnit_multiscaleOperatorOn hgeom ha.le hγ hQ univ)) (fun _ ↦ Iff.rfl) hTd.isUnit
  have hR := isStarProjection_multiscaleLandauProjection univ
    (isUnit_cornerGreenSq_layerCellSumMatrix univ
      (isUnit_multiscaleOperatorOn_layerCellSumMatrix_one (κ := Unit) hgeom o))
  have hRh : (ℛ₁)ᴴ = ℛ₁ := hR.isSelfAdjoint
  have hRR : ℛ₁ * ℛ₁ = ℛ₁ := hR.isIdempotentElem.eq
  have hGh : ((𝒯₁)⁻¹)ᴴ = (𝒯₁)⁻¹ := by rw [conjTranspose_nonsing_inv, hTd.isHermitian.eq]
  -- the Landau projection is not zero
  obtain ⟨μ⟩ := ‹Nonempty ι›
  have h1 : 1 < L ^ k := lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) L)
  have : Fact (1 < L ^ k) := ⟨h1⟩
  have he : (0 : ι → ZMod (L ^ k)) ≠ Pi.single μ 1 := fun h ↦ by
    simpa using (congrFun h μ).symm
  have hc (c : ι → ZMod (L ^ k)) :
      ∑ y : {x : (ι → ZMod (L ^ k)) × Unit // x.1 ∈ (univ : Finset (ι → ZMod (L ^ k)))},
        (if y.1.1 = c then (1 : ℂ) else 0) = 1 := by
    refine (Fintype.sum_equiv (Equiv.subtypeUnivEquiv
        (p := fun x : (ι → ZMod (L ^ k)) × Unit ↦ x.1 ∈ (univ : Finset (ι → ZMod (L ^ k))))
        fun x ↦ mem_univ x.1) (fun y ↦ if y.1.1 = c then (1 : ℂ) else 0)
        (fun x ↦ if x.1 = c then (1 : ℂ) else 0) fun _ ↦ rfl).trans ?_
    simp only [Fintype.sum_prod_type, Fintype.sum_unique, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
  have hsum : ∑ y : {x : (ι → ZMod (L ^ k)) × Unit // x.1 ∈ (univ : Finset (ι → ZMod (L ^ k)))},
      ((if y.1.1 = 0 then (1 : ℂ) else 0) -
        (if y.1.1 = Pi.single μ 1 then (1 : ℂ) else 0)) = 0 := by
    rw [Finset.sum_sub_distrib, hc, hc, sub_self]
  have hRg := multiscaleLandauProjection_const_univ_mulVec_eq_self hL1 ho ho' _ hsum
  have hR0 : ℛ₁ ≠ 0 := fun h ↦ by
    have h0 := congrFun hRg ⟨((0 : ι → ZMod (L ^ k)), ()), mem_univ _⟩
    rw [h, zero_mulVec] at h0
    simp [he] at h0
  -- the gauge term is `P Pᴴ`, `P = G d₀ R`, and `R d₀* P = R`
  intro h0
  have hPP : (𝒯₁)⁻¹ * 𝒟₁ * ℛ₁ * (𝒟₁)ᴴ * (𝒯₁)⁻¹ =
      (𝒯₁)⁻¹ * 𝒟₁ * ℛ₁ * ((𝒯₁)⁻¹ * 𝒟₁ * ℛ₁)ᴴ := by
    rw [conjTranspose_mul, conjTranspose_mul, hRh, hGh,
      ← Matrix.mul_assoc ((𝒯₁)⁻¹ * 𝒟₁ * ℛ₁) ℛ₁, Matrix.mul_assoc ((𝒯₁)⁻¹ * 𝒟₁) ℛ₁ ℛ₁, hRR]
    simp only [Matrix.mul_assoc]
  rw [hPP, Matrix.self_mul_conjTranspose_eq_zero] at h0
  refine hR0 ?_
  calc ℛ₁ = ℛ₁ * (𝒟₁)ᴴ * ((𝒯₁)⁻¹ * 𝒟₁ * ℛ₁) := by simpa only [Matrix.mul_assoc] using hDP.symm
    _ = 0 := by rw [h0, Matrix.mul_zero]

/-- info:
'LatticeGauge.Multiscale.inv_mul_torusDiff_mul_landau_mul_conjTranspose_mul_inv_ne_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inv_mul_torusDiff_mul_landau_mul_conjTranspose_mul_inv_ne_zero

end NonDegenerate

end LatticeGauge.Multiscale
