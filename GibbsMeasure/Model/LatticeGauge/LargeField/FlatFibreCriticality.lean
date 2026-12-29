/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatLandauGradient
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.ConstraintFibre

/-!
# CMP 102b (123)–(133) at `U = 1`: the constraint fibre, the Landau slice and Eq. (158)

T. Bałaban, CMP 102 (1985) 277 (CMP 102b; local `reference_docs/balaban1985-3`), §E, E.md:63–141,
and §F, F.md:93–97. The critical configuration is constructed on the *Landau slice*
`{Q A = B, R D* A = 0}` ((42)–(43), (157)); Bałaban shows that it is critical on the whole
*constraint fibre* `{Q A = B}` ((123)–(127): "configurations with `f ≠ 0` can be obtained from
configurations with `f = 0` … by gauge transformations"), and criticality on the fibre gives, with
the projection `P₀ = I - G Q* (Q G Q*)⁻¹ Q` of (131), the equation (133) and its integrated form
(143), which at `U = 1` is (158): `A₁ + G̃ (δV/δA′)(A₁ + HB) = 0`, `G̃ = G P₀* = (1 - H Q) G`.

At the flat field on the torus, with `𝒟` the flat differences on the `1`-forms, `𝒬′` the axial cell
sums (`averageOn … layerCellSumMatrix`), `ℛ` the Landau projection of `𝒬′`
(`multiscaleLandauProjection`, range `Δ N(𝒬′)`), `𝒬` the line sums of the bonds of the levels,
`Δ₁ = ½ Cᴴ C` the curl form and `𝒯 = Δ₁ + 𝒟 ℛ 𝒟ᴴ + 𝒬ᴴ W 𝒬` the operator of the `1`-forms, this
file proves the linear content of (123)–(133):

* `exists_averageOn_mulVec_eq_zero_and_landau_sub_eq_zero`,
  `torusDiff_mulVec_eq_zero_of_averageOn_of_landau`,
  `levelLineSum_mulVec_torusDiff_mulVec_eq_zero`: **the fibre decomposition**
  `ker 𝒬 = (ker 𝒬 ∩ ker ℛ 𝒟ᴴ) ⊕ 𝒟 N(𝒬′)` (the linearisation of (124)–(125) at `A = 0`: solve
  `Δ λ = ℛ 𝒟ᴴ δ` in `N(𝒬′)`; `𝒬 𝒟 λ = 0` for `λ ∈ N(𝒬′)`); witness
  `exists_levelLineSum_eq_zero_and_landau_sub_ne_zero_and_ne_zero`: on the one-cell torus there
  is `δ ∈ ker 𝒬` both of whose components are nonzero.
* `forall_star_dotProduct_eq_zero_iff_exists_eq_levelLineSum_conjTranspose`:
  `(ker 𝒬)^⊥ = range 𝒬ᴴ`.
* `forall_star_dotProduct_eq_zero_iff_forall_landau_and_forall_gauge_one`: criticality on the
  fibre is criticality on the slice plus orthogonality to `𝒟 N(𝒬′)` (the linear (126)–(127));
  `exists_eq_levelLineSum_conjTranspose_add_landau_of_forall`: criticality on the slice is the
  multiplier form `v = 𝒬ᴴ ω + 𝒟 ℛ μ` (the slice equations (101)–(111), D.md:211–241), with
  `μ = G′ 𝒟ᴴ v`;
  `landau_mulVec_eq_zero_of_forall_levelLineSum`: on the fibre the Landau multiplier vanishes,
  `ℛ μ = 0`.
* `forall_star_dotProduct_half_curl_add_eq_zero_iff`: **CMP 102b (128)–(133), (143), (158) at
  `U = 1`**: for `A` with the Landau rows, `Δ₁ A + f ⊥ ker 𝒬` iff `A = H 𝒬 A - G̃ f`;
  `sub_flatVariationalH_eq_neg_constrainedGreen_of_forall`: the fixed point `A₁ = A - H B` of a
  configuration on the slice critical on the fibre satisfies (158), `𝒬 A₁ = 0` and the Landau rows
  (the hypotheses `hA`, `hR` of `exists_norm_le_max_of_eq_neg_constrainedGreen`, R5);
  `eq_flatVariationalH_sub_iff_forall_gauge`: a configuration on the slice critical on the slice
  satisfies (158) iff `f ⊥ 𝒟 N(𝒬′)`.
* `exists_norm_le_max_of_forall_star_dotProduct_eq_zero`: **the corrected CMP 102b (165)–(167),
  `A₁` term, at the critical configuration**: R5 with its inputs (158) and (153) derived from
  criticality on the fibre; the first-order entries of `A₁` remain its only analytic hypotheses.

Not here (OPEN, Divergences CMP102b-P4-C4): the nonlinear step of (123)–(127), i.e. that the
critical configuration of the slice is critical on the fibre, equivalently (by
`eq_flatVariationalH_sub_iff_forall_gauge`) that `f = (δV/δA′)(A′₁)` is orthogonal to `𝒟 N(𝒬′)`.
It needs the functional `𝔉(A′) = ½ ⟨A′, ∂*∂ A′⟩ + V(A′)` of (157) (the action after the
linearizing transformation `A = A′ - H D(A′)`) as a carrier object together with its gauge
invariance and the solution of (125) near the critical point; the carrier has the action
(`domainWilsonAction`) and the linearizing change (`exists_linearizingChange_towerFlatVariationalH`)
but not `𝔉` with its gauge orbits.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ]

/-- The flat gauge field. -/
local notation "𝟙" => (1 : LatticeLink (ι → ZMod n) ι →
  unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))

attribute [local instance] instDecidableEqLevelBondRows

section OneGeometry

variable {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} {o : List ι}

/-- The flat curl form `½ C* C` on the `1`-forms of the torus. -/
local notation "Δ₁" => Matrix.submatrix (((1 / 2 : ℝ) : ℂ) •
  ((covariantCurlMatrix (Pi.single · 1) 𝟙)ᴴ * covariantCurlMatrix (Pi.single · 1) 𝟙))
    (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)
    (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)

/-- The flat differences read on the `1`-form coordinates of the torus. -/
local notation "𝒟" => Matrix.submatrix (torusDiffMatrix 𝟙)
  (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)
  (Subtype.val : {x : (ι → ZMod n) × κ // Prod.fst x ∈ (univ : Finset (ι → ZMod n))} →
    (ι → ZMod n) × κ)

/-- The flat Landau projection of the axial cell sum. -/
local notation "ℛ₀" => multiscaleLandauProjection univ L k Ω 𝟙 (layerCellSumMatrix o L k Ω 𝟙) 1

/-- The axial cell sums `Q′` on the fields of the torus. -/
local notation "𝒬′" => averageOn univ L k Ω (layerCellSumMatrix o L k Ω 𝟙)

/-- The flat line sums read on the `1`-forms of the torus. -/
local notation "𝒬₁" => Matrix.submatrix (levelLineSumMatrix univ o L k Ω 𝟙) id
  (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)

/-- The operator of the `1`-forms of the torus (axial cell sum, `a = 1`). -/
local notation "𝒯" =>
  multiscaleOneFormOperator univ L k Ω 𝟙 (layerCellSumMatrix o L k Ω 𝟙)
    (levelLineSumMatrix univ o L k Ω 𝟙) 1

/-! ### Gradients -/

/-- **The flat Laplacian of the fields of the torus is `𝒟ᴴ 𝒟`** on the `1`-form coordinates. -/
theorem laplacianOn_univ_one_eq_conjTranspose_mul :
    laplacianOn univ 𝟙 = (𝒟)ᴴ * 𝒟 := by
  have hbij : Function.Bijective
      (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ) :=
    ⟨Subtype.val_injective, fun b ↦ ⟨⟨b, Or.inl (mem_univ _)⟩, rfl⟩⟩
  rw [laplacianOn_eq_conjTranspose_mul, ← submatrix_id_id
    (((torusDiffMatrix 𝟙).submatrix id (Subtype.val :
      {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → (ι → ZMod n) × κ))ᴴ *
    (torusDiffMatrix 𝟙).submatrix id (Subtype.val :
      {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → (ι → ZMod n) × κ)),
    submatrix_mul _ _ _ _ _ hbij]
  rfl

/-- **The flat curl form kills the gradients**: `Δ₁ 𝒟 = 0`. -/
theorem half_curl_mul_torusDiff_eq_zero : Δ₁ * 𝒟 = 0 := by
  have hbij : Function.Bijective
      (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ) :=
    ⟨Subtype.val_injective, fun b ↦ ⟨⟨b, Or.inl (mem_univ _)⟩, rfl⟩⟩
  rw [← submatrix_mul _ _ _ _ _ hbij, Matrix.smul_mul, Matrix.mul_assoc,
    covariantCurlMatrix_one_mul_torusDiffMatrix_one, Matrix.mul_zero, smul_zero, submatrix_zero]
  rfl

/-- **The gradients are orthogonal to the range of the flat curl form**: `𝒟ᴴ Δ₁ = 0`. -/
theorem torusDiff_conjTranspose_mul_half_curl_eq_zero : (𝒟)ᴴ * Δ₁ = 0 := by
  have hbij : Function.Bijective
      (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ) :=
    ⟨Subtype.val_injective, fun b ↦ ⟨⟨b, Or.inl (mem_univ _)⟩, rfl⟩⟩
  rw [conjTranspose_submatrix, ← submatrix_mul _ _ _ _ _ hbij, Matrix.mul_smul,
    ← Matrix.mul_assoc, ← conjTranspose_mul, covariantCurlMatrix_one_mul_torusDiffMatrix_one,
    conjTranspose_zero, Matrix.zero_mul, smul_zero, submatrix_zero]
  rfl

/-- **The gauge directions of `N(𝒬′)` have vanishing line sums**: `𝒬 𝒟 λ = 0` if every cell sum
of `λ` vanishes (CMP 102b E.md:85, the gauge transformations of (124) preserve `Q(ηA) = B`). -/
theorem levelLineSum_mulVec_torusDiff_mulVec_eq_zero (hgeom : IsMultiscaleGeometry L k Ω)
    {l : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → ℂ} (hl : 𝒬′ *ᵥ l = 0) :
    𝒬₁ *ᵥ (𝒟 *ᵥ l) = 0 := by
  have hbij : Function.Bijective
      (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ) :=
    ⟨Subtype.val_injective, fun b ↦ ⟨⟨b, Or.inl (mem_univ _)⟩, rfl⟩⟩
  have hQD : 𝒬₁ * 𝒟 = levelLineSumMatrix univ o L k Ω 𝟙 * (torusDiffMatrix 𝟙).submatrix id
      (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
        (ι → ZMod n) × κ) := by
    rw [← submatrix_id_id (levelLineSumMatrix univ o L k Ω 𝟙 * (torusDiffMatrix 𝟙).submatrix id
      (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
        (ι → ZMod n) × κ)), submatrix_mul _ _ _ _ _ hbij]
    rfl
  rw [mulVec_mulVec, hQD, ← mulVec_mulVec, submatrix_mulVec_univ]
  exact levelLineSumMatrix_one_mulVec_torusDiffMatrix_one_mulVec hgeom univ o
    ((averageOn_univ_layerCellSumMatrix_one_mulVec_eq_zero_iff o l).1 hl)

variable (o) in
/-- **The range of the flat Landau projection is `𝒟ᴴ 𝒟 N(𝒬′)`** (CMP 99b (3.21) at `U = 1`,
`multiscaleLandauProjection_mulVec_eq_self_iff` with `Δ = 𝒟ᴴ 𝒟`). -/
theorem landau_mulVec_eq_self_iff_exists_torusDiff [Nonempty ι]
    (hgeom : IsMultiscaleGeometry L k Ω)
    (f : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → ℂ) :
    ℛ₀ *ᵥ f = f ↔ ∃ l, 𝒬′ *ᵥ l = 0 ∧ (𝒟)ᴴ *ᵥ (𝒟 *ᵥ l) = f := by
  have hB := isUnit_multiscaleOperatorOn_layerCellSumMatrix_one (κ := κ) hgeom o
  rw [multiscaleLandauProjection_mulVec_eq_self_iff hgeom
    (fun _ _ h ↦ layerCellSumMatrix_apply_ne_zero h) univ (fun _ _ ↦ mem_univ _) hB
    (isUnit_cornerGreenSq_layerCellSumMatrix univ hB), laplacianOn_univ_one_eq_conjTranspose_mul]
  simp only [mulVec_mulVec]

variable (o) in
/-- The flat Landau projection is idempotent. -/
theorem landau_mul_self_one [Nonempty ι] (hgeom : IsMultiscaleGeometry L k Ω) :
    ℛ₀ * ℛ₀ = ℛ₀ :=
  (isStarProjection_multiscaleLandauProjection univ (isUnit_cornerGreenSq_layerCellSumMatrix univ
    (isUnit_multiscaleOperatorOn_layerCellSumMatrix_one (κ := κ) hgeom o))).isIdempotentElem.eq

/-! ### The fibre decomposition: CMP 102b (123)–(125) at `U = 1`, linearised -/

/-- **The fibre decomposition, existence** (CMP 102b (123)–(125), E.md:65–85, linearised at
`U = 1`): every `δ ∈ ker 𝒬` is `(δ - 𝒟 λ) + 𝒟 λ` with `λ ∈ N(𝒬′)` the solution of the linearised
(125), `𝒟ᴴ 𝒟 λ = ℛ 𝒟ᴴ δ`, and `δ - 𝒟 λ` on the tangent of the Landau slice:
`𝒬 (δ - 𝒟 λ) = 0`, `ℛ 𝒟ᴴ (δ - 𝒟 λ) = 0`. -/
theorem exists_averageOn_mulVec_eq_zero_and_landau_sub_eq_zero [Nonempty ι]
    (hgeom : IsMultiscaleGeometry L k Ω) {δ : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ}
    (hδ : 𝒬₁ *ᵥ δ = 0) :
    ∃ l, 𝒬′ *ᵥ l = 0 ∧ (𝒟)ᴴ *ᵥ (𝒟 *ᵥ l) = ℛ₀ *ᵥ ((𝒟)ᴴ *ᵥ δ) ∧
      𝒬₁ *ᵥ (δ - 𝒟 *ᵥ l) = 0 ∧ ℛ₀ *ᵥ ((𝒟)ᴴ *ᵥ (δ - 𝒟 *ᵥ l)) = 0 := by
  obtain ⟨l, hl, hDl, hR⟩ := Matrix.exists_mulVec_eq_zero_and_landau_mulVec_sub_eq_zero
    (landau_mul_self_one o hgeom) (landau_mulVec_eq_self_iff_exists_torusDiff o hgeom) δ
  refine ⟨l, hl, hDl, ?_, hR⟩
  rw [mulVec_sub, hδ, levelLineSum_mulVec_torusDiff_mulVec_eq_zero hgeom hl, sub_zero]

/-- **The fibre decomposition is direct** (CMP 102b E.md:85, "each submanifold intersecting the
subspace (42), (43) at exactly one point", linearised): a gauge direction `𝒟 λ`, `λ ∈ N(𝒬′)`,
with `ℛ 𝒟ᴴ 𝒟 λ = 0` vanishes. -/
theorem torusDiff_mulVec_eq_zero_of_averageOn_of_landau [Nonempty ι]
    (hgeom : IsMultiscaleGeometry L k Ω)
    {l : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → ℂ} (hl : 𝒬′ *ᵥ l = 0)
    (h : ℛ₀ *ᵥ ((𝒟)ᴴ *ᵥ (𝒟 *ᵥ l)) = 0) : 𝒟 *ᵥ l = 0 :=
  Matrix.mulVec_eq_zero_of_landau_mulVec_eq_zero
    (landau_mulVec_eq_self_iff_exists_torusDiff o hgeom) hl h

variable (o) in
/-- **`(ker 𝒬)^⊥ = range 𝒬ᴴ`** for the flat line sums (independent rows,
`injective_vecMul_levelLineSumMatrix_submatrix`; the step "the above equation is satisfied for
arbitrary `A′`" of CMP 102b E.md:137). -/
theorem forall_star_dotProduct_eq_zero_iff_exists_eq_levelLineSum_conjTranspose
    (hgeom : IsMultiscaleGeometry L k Ω) (v : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ) :
    (∀ δ, 𝒬₁ *ᵥ δ = 0 → star δ ⬝ᵥ v = 0) ↔ ∃ ω, v = (𝒬₁)ᴴ *ᵥ ω :=
  (Matrix.forall_star_dotProduct_eq_zero_iff_exists_eq_conjTranspose_mulVec
    (injective_vecMul_levelLineSumMatrix_submatrix hgeom) v).1

variable (o) in
/-- **Criticality on the fibre is criticality on the Landau slice plus orthogonality to the
gauge directions** (CMP 102b (126)–(127), E.md:85–99, linear content at `U = 1`): `v ⊥ ker 𝒬` iff
`v ⊥ ker 𝒬 ∩ ker ℛ 𝒟ᴴ` and `v ⊥ 𝒟 N(𝒬′)`. -/
theorem forall_star_dotProduct_eq_zero_iff_forall_landau_and_forall_gauge_one [Nonempty ι]
    (hgeom : IsMultiscaleGeometry L k Ω) (v : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ) :
    (∀ δ, 𝒬₁ *ᵥ δ = 0 → star δ ⬝ᵥ v = 0) ↔
      (∀ δ, 𝒬₁ *ᵥ δ = 0 → ℛ₀ *ᵥ ((𝒟)ᴴ *ᵥ δ) = 0 → star δ ⬝ᵥ v = 0) ∧
        ∀ l, 𝒬′ *ᵥ l = 0 → star (𝒟 *ᵥ l) ⬝ᵥ v = 0 :=
  Matrix.forall_star_dotProduct_eq_zero_iff_forall_landau_and_forall_gauge
    (landau_mul_self_one o hgeom) (landau_mulVec_eq_self_iff_exists_torusDiff o hgeom)
    (fun _ hl ↦ levelLineSum_mulVec_torusDiff_mulVec_eq_zero hgeom hl) v

/-- **The Landau multiplier vanishes on the fibre** (CMP 102b E.md:63–99 at `U = 1`): if
`𝒬ᴴ ω + 𝒟 ℛ μ` is orthogonal to `ker 𝒬`, then `ℛ μ = 0` (so `𝒟 ℛ μ = 0`). -/
theorem landau_mulVec_eq_zero_of_forall_levelLineSum [Nonempty ι]
    (hgeom : IsMultiscaleGeometry L k Ω) {ω : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ}
    {μ : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → ℂ}
    (h : ∀ δ, 𝒬₁ *ᵥ δ = 0 → star δ ⬝ᵥ ((𝒬₁)ᴴ *ᵥ ω + 𝒟 *ᵥ (ℛ₀ *ᵥ μ)) = 0) : ℛ₀ *ᵥ μ = 0 :=
  Matrix.landau_mulVec_eq_zero_of_forall_star_dotProduct_eq_zero (landau_mul_self_one o hgeom)
    (landau_mulVec_eq_self_iff_exists_torusDiff o hgeom)
    (fun _ hl ↦ levelLineSum_mulVec_torusDiff_mulVec_eq_zero hgeom hl) h

/-- **Criticality on the Landau slice is the multiplier form** (CMP 102b (101)–(111), (127) at
`U = 1`):
if `v ⊥ ker 𝒬 ∩ ker ℛ 𝒟ᴴ`, then `v = 𝒬ᴴ ω + 𝒟 ℛ μ` with the Landau multiplier
`μ = G′ 𝒟ᴴ v`, `G′` the Green function of the flat axial cell sum at coupling `1`. -/
theorem exists_eq_levelLineSum_conjTranspose_add_landau_of_forall [Nonempty ι]
    (hgeom : IsMultiscaleGeometry L k Ω) {v : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ}
    (h : ∀ δ, 𝒬₁ *ᵥ δ = 0 → ℛ₀ *ᵥ ((𝒟)ᴴ *ᵥ δ) = 0 → star δ ⬝ᵥ v = 0) :
    ∃ ω, v = (𝒬₁)ᴴ *ᵥ ω + 𝒟 *ᵥ (ℛ₀ *ᵥ
      ((multiscaleOperatorOn univ L k Ω 𝟙 (layerCellSumMatrix o L k Ω 𝟙) 1)⁻¹ *ᵥ
        ((𝒟)ᴴ *ᵥ v))) := by
  have hB := isUnit_multiscaleOperatorOn_layerCellSumMatrix_one (κ := κ) hgeom o
  have hK := isUnit_cornerGreenSq_layerCellSumMatrix univ hB
  have hdec := multiscaleOperatorOn_eq_add (U := 𝟙) (Q := layerCellSumMatrix o L k Ω 𝟙) (a := 1)
    hgeom
    (fun _ _ h ↦ layerCellSumMatrix_apply_ne_zero h) univ (fun _ _ ↦ mem_univ _)
  have hG : (𝒟)ᴴ * 𝒟 * (multiscaleOperatorOn univ L k Ω 𝟙 (layerCellSumMatrix o L k Ω 𝟙) 1)⁻¹ =
      1 - (𝒬′)ᴴ * (cornerWeight univ L k Ω 1 * 𝒬′ *
        (multiscaleOperatorOn univ L k Ω 𝟙 (layerCellSumMatrix o L k Ω 𝟙) 1)⁻¹ :
          Matrix (CornerIndex L k Ω univ κ)
            {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ℂ) := by
    have hΔ : (𝒟)ᴴ * 𝒟 = multiscaleOperatorOn univ L k Ω 𝟙 (layerCellSumMatrix o L k Ω 𝟙) 1 -
        (𝒬′)ᴴ * cornerWeight univ L k Ω 1 * 𝒬′ := by
      rw [← laplacianOn_univ_one_eq_conjTranspose_mul, hdec, add_sub_cancel_right]
    rw [hΔ, Matrix.sub_mul, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hB)]
    simp only [Matrix.mul_assoc]
  exact Matrix.exists_eq_conjTranspose_mulVec_add_of_forall_landau
    (injective_vecMul_levelLineSumMatrix_submatrix hgeom)
    (isStarProjection_multiscaleLandauProjection univ hK).isSelfAdjoint.star_eq
    (landau_mul_self_one o hgeom) (landau_mulVec_eq_self_iff_exists_torusDiff o hgeom)
    (fun _ hl ↦ levelLineSum_mulVec_torusDiff_mulVec_eq_zero hgeom hl) hG h

/-! ### Criticality on the fibre and Eq. (158) -/

/-- **The operator of the `1`-forms of the torus is the gauge-fixed form** at `a = 1` with the
axial cell sum (`multiscaleOneFormOperator_one_eq_gaugeForm` at `Q′ = layerCellSumMatrix`). -/
theorem multiscaleOneFormOperator_layerCellSum_one_eq_gaugeForm [Nonempty ι]
    (hgeom : IsMultiscaleGeometry L k Ω) (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) :
    𝒯 = Δ₁ + 𝒟 * ℛ₀ * (𝒟)ᴴ + (𝒬₁)ᴴ *
      diagonal (fun b : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L b.1.1.1.1 1 : ℝ) : ℂ)) * 𝒬₁ := by
  have hγ₀ := cellBound_one_pos (ι := ι) (one_pos : (0 : ℝ) < 1)
  have hQ₀ : IsCellAverage L k Ω 𝟙 (layerCellSumMatrix o L k Ω 𝟙) 1
      (cellBound (Fintype.card ι) (1 / 2) 1 0) :=
    isCellAverage_layerCellSumMatrix hgeom ho ho' le_rfl
      (fun c _ p _ ↦ by rw [zero_div]; simp [plaquetteHolonomy, squareHolonomy])
      (by norm_num) (by norm_num) zero_le_one
  exact multiscaleOneFormOperator_one_eq_gaugeForm hgeom ho ho' zero_le_one hγ₀ hQ₀
    (isUnit_cornerGreenSq_layerCellSumMatrix univ
      (isUnit_multiscaleOperatorOn hgeom zero_le_one hγ₀ hQ₀ univ)) fun _ ↦ Iff.rfl

/-- **On the Landau slice the fibre pairing of `𝒯` is that of `Δ₁`** (CMP 102b (127)–(128),
E.md:97–105: `D R D* A′₁ = 0` and `⟨δA′, Q* a Q A′₁⟩ = 0` for `Q δA′ = 0`): if `ℛ 𝒟ᴴ A = 0` and
`𝒬 δ = 0`, then `⟨δ, 𝒯 A + f⟩ = ⟨δ, Δ₁ A + f⟩`. -/
theorem star_dotProduct_mulVec_add_eq_half_curl_of_landau [Nonempty ι]
    (hgeom : IsMultiscaleGeometry L k Ω) (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {A δ : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ} (hR : ℛ₀ *ᵥ ((𝒟)ᴴ *ᵥ A) = 0)
    (hδ : 𝒬₁ *ᵥ δ = 0) (f : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ) :
    star δ ⬝ᵥ (𝒯 *ᵥ A + f) = star δ ⬝ᵥ (Δ₁ *ᵥ A + f) := by
  rw [multiscaleOneFormOperator_layerCellSum_one_eq_gaugeForm hgeom ho ho']
  simp only [add_mulVec, ← mulVec_mulVec, hR, mulVec_zero, add_zero]
  rw [add_right_comm, dotProduct_add (star δ) (Δ₁ *ᵥ A + f),
    Matrix.star_dotProduct_conjTranspose_mulVec_eq_zero hδ, add_zero]

/-- **CMP 102b (128)–(133), (143), (158) at `U = 1`: criticality on the fibre is the fixed-point
equation with `G̃`** (E.md:99–141, 213–229; F.md:93–97): if `𝒯` is positive definite and `A` has
the Landau rows `ℛ 𝒟ᴴ A = 0`, then `Δ₁ A + f` is orthogonal to `ker 𝒬` (criticality on the fibre
of `𝔉(A) = ½ ⟨A, Δ₁ A⟩ + V(A)`, `f = (δV/δA′)(A)`) iff `A = H 𝒬 A - G̃ f`, with
`H = flatVariationalH` and `G̃ = (1 - H 𝒬) 𝒯⁻¹ = G P₀*` ((131), E.md:223). -/
theorem forall_star_dotProduct_half_curl_add_eq_zero_iff [Nonempty ι]
    (hgeom : IsMultiscaleGeometry L k Ω) (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) (hT : (𝒯).PosDef)
    {A : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ} (hR : ℛ₀ *ᵥ ((𝒟)ᴴ *ᵥ A) = 0)
    (f : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ) :
    (∀ δ, 𝒬₁ *ᵥ δ = 0 → star δ ⬝ᵥ (Δ₁ *ᵥ A + f) = 0) ↔
      A = flatVariationalH κ o L k Ω *ᵥ (𝒬₁ *ᵥ A) -
        ((1 - flatVariationalH κ o L k Ω * 𝒬₁) * (𝒯)⁻¹) *ᵥ f := by
  have key := Matrix.forall_star_dotProduct_eq_zero_iff_eq_constrainedMinimizer_mulVec_sub
    hT.isHermitian ((isUnit_iff_isUnit_det _).1 hT.isUnit)
    (hT.isUnit_det_mul_inv_mul_conjTranspose
      (injective_vecMul_levelLineSumMatrix_submatrix (o := o) (κ := κ) hgeom)) A f
  refine Iff.trans ?_ key
  refine forall₂_congr fun δ hδ ↦ ?_
  rw [star_dotProduct_mulVec_add_eq_half_curl_of_landau hgeom ho ho' hR hδ]

/-- **The fixed point of CMP 102b (158) from criticality on the fibre** (F.md:93–97 at `U = 1`): if
`𝒯` is positive definite and `A` lies on the Landau slice, `𝒬 A = B`, `ℛ 𝒟ᴴ A = 0` ((156)–(157)),
and `Δ₁ A + f ⊥ ker 𝒬`, then `A₁ = A - H B` satisfies (158), `A₁ = -G̃ f`, `𝒬 A₁ = 0` and the
Landau rows `ℛ 𝒟ᴴ A₁ = 0` ((153)): the hypotheses `hA`, `hR` of R5
(`exists_norm_le_max_of_eq_neg_constrainedGreen`). -/
theorem sub_flatVariationalH_eq_neg_constrainedGreen_of_forall [Nonempty ι]
    (hgeom : IsMultiscaleGeometry L k Ω) (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) (hT : (𝒯).PosDef)
    {A f : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ}
    {B : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ} (hB : 𝒬₁ *ᵥ A = B)
    (hR : flatLandauCodiff κ o L k Ω *ᵥ A = 0)
    (hcrit : ∀ δ, 𝒬₁ *ᵥ δ = 0 → star δ ⬝ᵥ (Δ₁ *ᵥ A + f) = 0) :
    A - flatVariationalH κ o L k Ω *ᵥ B =
        -(((1 - flatVariationalH κ o L k Ω * 𝒬₁) * (𝒯)⁻¹) *ᵥ f) ∧
      𝒬₁ *ᵥ (A - flatVariationalH κ o L k Ω *ᵥ B) = 0 ∧
      flatLandauCodiff κ o L k Ω *ᵥ (A - flatVariationalH κ o L k Ω *ᵥ B) = 0 := by
  have hR' : ℛ₀ *ᵥ ((𝒟)ᴴ *ᵥ A) = 0 := by
    rw [mulVec_mulVec]
    exact hR
  have h158 := (forall_star_dotProduct_half_curl_add_eq_zero_iff hgeom ho ho' hT hR' f).1 hcrit
  rw [hB] at h158
  have hS := hT.isUnit_det_mul_inv_mul_conjTranspose
    (injective_vecMul_levelLineSumMatrix_submatrix (o := o) (κ := κ) hgeom)
  have hγ₀ := cellBound_one_pos (ι := ι) (one_pos : (0 : ℝ) < 1)
  have hQ₀ : IsCellAverage L k Ω 𝟙 (layerCellSumMatrix o L k Ω 𝟙) 1
      (cellBound (Fintype.card ι) (1 / 2) 1 0) :=
    isCellAverage_layerCellSumMatrix hgeom ho ho' le_rfl
      (fun c _ p _ ↦ by rw [zero_div]; simp [plaquetteHolonomy, squareHolonomy])
      (by norm_num) (by norm_num) zero_le_one
  have hls := isLeast_constrainedMinimizer_multiscaleOneFormOperator_one hgeom ho ho' zero_le_one
    hγ₀ hQ₀ (isUnit_cornerGreenSq_layerCellSumMatrix univ
      (isUnit_multiscaleOperatorOn hgeom zero_le_one hγ₀ hQ₀ univ)) (fun _ ↦ Iff.rfl) hT B
  refine ⟨by linear_combination h158, ?_, ?_⟩
  · rw [mulVec_sub, hB, mulVec_mulVec,
      show 𝒬₁ * flatVariationalH κ o L k Ω = 1 from mul_constrainedMinimizer hS, one_mulVec,
      sub_self]
  · rw [mulVec_sub, hR, zero_sub, neg_eq_zero]
    have h := hls.1.2
    rw [mulVec_mulVec] at h
    exact h

/-- **A configuration on the Landau slice that is critical on the slice satisfies CMP 102b (158)
iff its source term is orthogonal to the gauge directions** (the linear content of E.md:63–99 at
`U = 1`): if `ℛ 𝒟ᴴ A = 0` and `Δ₁ A + f ⊥ ker 𝒬 ∩ ker ℛ 𝒟ᴴ`, then `A = H 𝒬 A - G̃ f` iff
`⟨𝒟 λ, f⟩ = 0` for every `λ ∈ N(𝒬′)` (`Δ₁ 𝒟 = 0`). The orthogonality of `f = (δV/δA′)(A′₁)` to
`𝒟 N(𝒬′)` is what the gauge invariance of the functional (157) has to give (OPEN). -/
theorem eq_flatVariationalH_sub_iff_forall_gauge [Nonempty ι]
    (hgeom : IsMultiscaleGeometry L k Ω) (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) (hT : (𝒯).PosDef)
    {A : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ} (hR : ℛ₀ *ᵥ ((𝒟)ᴴ *ᵥ A) = 0)
    (f : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ)
    (hslice : ∀ δ, 𝒬₁ *ᵥ δ = 0 → ℛ₀ *ᵥ ((𝒟)ᴴ *ᵥ δ) = 0 → star δ ⬝ᵥ (Δ₁ *ᵥ A + f) = 0) :
    A = flatVariationalH κ o L k Ω *ᵥ (𝒬₁ *ᵥ A) -
        ((1 - flatVariationalH κ o L k Ω * 𝒬₁) * (𝒯)⁻¹) *ᵥ f ↔
      ∀ l, 𝒬′ *ᵥ l = 0 → star (𝒟 *ᵥ l) ⬝ᵥ f = 0 := by
  rw [← forall_star_dotProduct_half_curl_add_eq_zero_iff hgeom ho ho' hT hR f,
    forall_star_dotProduct_eq_zero_iff_forall_landau_and_forall_gauge_one o hgeom]
  have hgauge : ∀ l, star (𝒟 *ᵥ l) ⬝ᵥ (Δ₁ *ᵥ A + f) = star (𝒟 *ᵥ l) ⬝ᵥ f := fun l ↦ by
    rw [dotProduct_add, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec,
      torusDiff_conjTranspose_mul_half_curl_eq_zero, zero_mulVec, dotProduct_zero, zero_add]
  simp only [hgauge]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hslice, h⟩⟩

/-! ### The decomposition is not trivial -/

/-- **Both components of the fibre decomposition are nonzero** as soon as a `1`-form `A₀ ∈ ker 𝒬`
has `|𝒯 A₀| < |Δ₁ A₀|` at one link: the slice component `A₀ - 𝒟 λ` has the curl of `A₀`
(`Δ₁ 𝒟 = 0`), and if `𝒟 λ = 0` the Landau rows of `A₀` would give `𝒯 A₀ = Δ₁ A₀`. -/
theorem landau_sub_ne_zero_and_torusDiff_ne_zero_of_norm_lt [Nonempty ι]
    (hgeom : IsMultiscaleGeometry L k Ω) (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {A₀ : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ} (hQ : 𝒬₁ *ᵥ A₀ = 0)
    {b : BondOn (univ : Finset (ι → ZMod n)) κ} (hb : ‖(𝒯 *ᵥ A₀) b‖ < ‖(Δ₁ *ᵥ A₀) b‖)
    {l : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → ℂ}
    (hR : ℛ₀ *ᵥ ((𝒟)ᴴ *ᵥ (A₀ - 𝒟 *ᵥ l)) = 0) : A₀ - 𝒟 *ᵥ l ≠ 0 ∧ 𝒟 *ᵥ l ≠ 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · have hA : A₀ = 𝒟 *ᵥ l := sub_eq_zero.1 h0
    have hΔ : Δ₁ *ᵥ A₀ = 0 := by
      rw [hA, mulVec_mulVec, half_curl_mul_torusDiff_eq_zero, zero_mulVec]
    rw [hΔ, Pi.zero_apply, norm_zero] at hb
    exact absurd hb (not_lt.2 (norm_nonneg _))
  · rw [h0, sub_zero] at hR
    have hTA : 𝒯 *ᵥ A₀ = Δ₁ *ᵥ A₀ := by
      rw [multiscaleOneFormOperator_layerCellSum_one_eq_gaugeForm hgeom ho ho']
      simp only [add_mulVec, ← mulVec_mulVec, hR, hQ, mulVec_zero, add_zero]
    rw [hTA] at hb
    exact lt_irrefl _ hb

end OneGeometry

/-- **Witness of the fibre decomposition** (CMP 102b (123)–(125) at `U = 1`, non-triviality): on
the one-cell torus `n = L^k` with `8^7 ≤ L^k` and two directions there is `δ ∈ ker 𝒬` with a
decomposition `δ = (δ - 𝒟 λ) + 𝒟 λ`, `λ ∈ N(𝒬′)`, `ℛ 𝒟ᴴ (δ - 𝒟 λ) = 0`, and for every such
splitting both components are nonzero. `δ` is the `1`-form of GAP-165
(`exists_mulVec_le_and_le_norm_half_curl_mulVec` at `s = 6`: `|𝒯 δ| ≤ 5 < 6 ≤ |Δ₁ δ|` at one
link). -/
theorem exists_levelLineSum_eq_zero_and_landau_sub_ne_zero_and_ne_zero {L : ℕ} (hL : 2 ≤ L)
    {μ₁ μ₂ : ι} (hμ : μ₁ ≠ μ₂) (k : ℕ) (hk : 8 ^ 7 ≤ L ^ k) [NeZero (L ^ k)] {o : List ι}
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) :
    ∃ δ : BondOn (univ : Finset (ι → ZMod (L ^ k))) Unit → ℂ,
      (levelLineSumMatrix univ o L k (fun _ ↦ univ) (1 : LatticeLink (ι → ZMod (L ^ k)) ι →
        unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))).submatrix id
          (Subtype.val : BondOn (univ : Finset (ι → ZMod (L ^ k))) Unit → _) *ᵥ δ = 0 ∧
      (∃ l, averageOn univ L k (fun _ ↦ univ) (layerCellSumMatrix o L k (fun _ ↦ univ)
          (1 : LatticeLink (ι → ZMod (L ^ k)) ι →
            unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))) *ᵥ l = 0 ∧
        multiscaleLandauProjection univ L k (fun _ ↦ univ) 1
            (layerCellSumMatrix o L k (fun _ ↦ univ) 1) 1 *ᵥ
          (((torusDiffMatrix (1 : LatticeLink (ι → ZMod (L ^ k)) ι →
            unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))).submatrix
              (Subtype.val : BondOn (univ : Finset (ι → ZMod (L ^ k))) Unit → _)
              (Subtype.val : {x : (ι → ZMod (L ^ k)) × Unit //
                x.1 ∈ (univ : Finset (ι → ZMod (L ^ k)))} → _))ᴴ *ᵥ
            (δ - (torusDiffMatrix 1).submatrix Subtype.val Subtype.val *ᵥ l)) = 0) ∧
      ∀ l : {x : (ι → ZMod (L ^ k)) × Unit // x.1 ∈ (univ : Finset (ι → ZMod (L ^ k)))} → ℂ,
        multiscaleLandauProjection univ L k (fun _ ↦ univ) 1
            (layerCellSumMatrix o L k (fun _ ↦ univ) 1) 1 *ᵥ
          (((torusDiffMatrix (1 : LatticeLink (ι → ZMod (L ^ k)) ι →
            unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))).submatrix
              (Subtype.val : BondOn (univ : Finset (ι → ZMod (L ^ k))) Unit → _)
              (Subtype.val : {x : (ι → ZMod (L ^ k)) × Unit //
                x.1 ∈ (univ : Finset (ι → ZMod (L ^ k)))} → _))ᴴ *ᵥ
            (δ - (torusDiffMatrix 1).submatrix Subtype.val Subtype.val *ᵥ l)) = 0 →
        δ - (torusDiffMatrix (1 : LatticeLink (ι → ZMod (L ^ k)) ι →
            unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))).submatrix
              (Subtype.val : BondOn (univ : Finset (ι → ZMod (L ^ k))) Unit → _)
              (Subtype.val : {x : (ι → ZMod (L ^ k)) × Unit //
                x.1 ∈ (univ : Finset (ι → ZMod (L ^ k)))} → _) *ᵥ l ≠ 0 ∧
          (torusDiffMatrix (1 : LatticeLink (ι → ZMod (L ^ k)) ι →
            unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))).submatrix
              (Subtype.val : BondOn (univ : Finset (ι → ZMod (L ^ k))) Unit → _)
              (Subtype.val : {x : (ι → ZMod (L ^ k)) × Unit //
                x.1 ∈ (univ : Finset (ι → ZMod (L ^ k)))} → _) *ᵥ l ≠ 0 := by
  have : Nonempty ι := ⟨μ₁⟩
  have hgeom : IsMultiscaleGeometry L k (fun _ ↦ (univ : Finset (ι → ZMod (L ^ k)))) :=
    isMultiscaleGeometry_const_univ (by omega) dvd_rfl
  obtain ⟨A₀, hQ, -, hbd, b, hb⟩ :=
    exists_mulVec_le_and_le_norm_half_curl_mulVec hL one_pos hμ 6 k hk ho ho'
  have hlt := (hbd b).trans_lt (lt_of_lt_of_le (by norm_num) hb)
  obtain ⟨l₀, hl₀, -, -, hR₀⟩ :=
    exists_averageOn_mulVec_eq_zero_and_landau_sub_eq_zero (κ := Unit) hgeom hQ
  exact ⟨A₀, hQ, ⟨l₀, hl₀, hR₀⟩, fun l hR ↦
    landau_sub_ne_zero_and_torusDiff_ne_zero_of_norm_lt hgeom ho ho' hQ hlt hR⟩

variable (ι) in
/-- **CMP 102b (165)–(167), the `A₁` term, at the critical configuration** (F.md:93–161, at
`U = 1`, one colour): R5 (`exists_norm_le_max_of_eq_neg_constrainedGreen`) with its inputs (158)
and the Landau rows (153) derived, not assumed: for separated domains (`ϱ ≥ ϱ₀`), every axial
order and every `1`-form `A` on the Landau slice (`𝒬 A = B`, `ℛ 𝒟ᴴ A = 0`, (156)–(157)) with
`Δ₁ A + f ⊥ ker 𝒬` (criticality on the fibre of `𝔉 = ½ ⟨A, ∂*∂ A⟩ + V`, `f = (δV/δA′)(A)`), the
fixed point `A₁ = A - H B` (`sub_flatVariationalH_eq_neg_constrainedGreen_of_forall`) satisfies all
four entries of (165) with `B₀′ = max {B₀, 1 + B♯ + B_P B₀}`, given `|f|_(-3) ≤ F` ((98)) and the
first-order entries `|A₁|_(-1)`, `|∇ A₁|_(-2) ≤ B₀ F` (owed, Divergences E2-ROUTE). Criticality on
the fibre is equivalent to criticality on the slice plus `f ⊥ 𝒟 N(𝒬′)`
(`eq_flatVariationalH_sub_iff_forall_gauge`); the latter is the OPEN nonlinear step of
(123)–(127). -/
theorem exists_norm_le_max_of_forall_star_dotProduct_eq_zero [Nonempty ι] {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) :
    ∃ B Bp ϱ₀ : ℝ, 0 ≤ B ∧ 0 ≤ Bp ∧ ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
      ∀ (f A A₁ : BondOn (univ : Finset (ι → ZMod n)) Unit → ℂ)
        (Bd : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × Unit → ℂ) (F B₀ : ℝ), 0 ≤ B₀ →
        (levelLineSumMatrix univ o L k Ω (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))).submatrix id
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) Unit → _) *ᵥ A = Bd →
        flatLandauCodiff Unit o L k Ω *ᵥ A = 0 →
        (∀ δ, (levelLineSumMatrix univ o L k Ω (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))).submatrix id
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) Unit → _) *ᵥ δ = 0 →
          star δ ⬝ᵥ ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix
            (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
            covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1)).submatrix
              (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) Unit → _)
              (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) Unit → _) *ᵥ A + f) = 0) →
        A₁ = A - flatVariationalH Unit o L k Ω *ᵥ Bd →
        (∀ x ν, ‖f ⟨((x, ν), ()), Or.inl (mem_univ _)⟩‖ ≤ F * (layerScale L k Ω x ^ 3)⁻¹) →
        (∀ x ν, ‖A₁ ⟨((x, ν), ()), Or.inl (mem_univ _)⟩‖ ≤ B₀ * F * (layerScale L k Ω x)⁻¹) →
        (∀ x ν μ, ‖A₁ ⟨((x + Pi.single μ 1, ν), ()), Or.inl (mem_univ _)⟩ -
          A₁ ⟨((x, ν), ()), Or.inl (mem_univ _)⟩‖ ≤ B₀ * F * (layerScale L k Ω x ^ 2)⁻¹) →
        (∀ x ν, ‖A₁ ⟨((x, ν), ()), Or.inl (mem_univ _)⟩‖ ≤
          max B₀ (1 + B + Bp * B₀) * F * (layerScale L k Ω x)⁻¹) ∧
        (∀ x ν μ, ‖A₁ ⟨((x + Pi.single μ 1, ν), ()), Or.inl (mem_univ _)⟩ -
          A₁ ⟨((x, ν), ()), Or.inl (mem_univ _)⟩‖ ≤
            max B₀ (1 + B + Bp * B₀) * F * (layerScale L k Ω x ^ 2)⁻¹) ∧
        (∀ x ν, ‖(((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix
            (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
            covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1))).submatrix
              (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) Unit → _) Subtype.val *ᵥ A₁)
            ⟨((x, ν), ()), Or.inl (mem_univ _)⟩‖ ≤
          max B₀ (1 + B + Bp * B₀) * F * (layerScale L k Ω x ^ 3)⁻¹) ∧
        (∀ x ν, ‖((((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix
            (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
            covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1))).submatrix
              (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) Unit → _) Subtype.val +
            (torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))).submatrix
              (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) Unit → _)
              (Subtype.val : {x : (ι → ZMod n) × Unit // x.1 ∈ (univ : Finset (ι → ZMod n))} →
                _) *
            ((torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))).submatrix
              (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) Unit → _)
              (Subtype.val : {x : (ι → ZMod n) × Unit // x.1 ∈ (univ : Finset (ι → ZMod n))} →
                _))ᴴ) *ᵥ A₁) ⟨((x, ν), ()), Or.inl (mem_univ _)⟩‖ ≤
          max B₀ (1 + B + Bp * B₀) * F * (layerScale L k Ω x ^ 3)⁻¹) := by
  obtain ⟨B, Bp, ϱ₅, hB, hBp, H5⟩ := exists_norm_le_max_of_eq_neg_constrainedGreen ι hL
  obtain ⟨ϱP, HP⟩ := exists_posDef_multiscaleOneFormOperator_one ι (by omega : 1 ≤ L) one_pos
  refine ⟨B, Bp, max ϱ₅ ϱP, hB, hBp, fun ϱ hϱ n _ k Ω o hgeom ho ho' hsep f A A₁ Bv F B₀ hB₀
    hQA hRA hcrit hA₁ hf h1 h2 ↦ ?_⟩
  have hT := HP ϱ ((le_max_right _ _).trans hϱ) n k Ω o hgeom ho ho' hsep Unit
  have hfix := sub_flatVariationalH_eq_neg_constrainedGreen_of_forall (κ := Unit) hgeom ho ho' hT
    hQA hRA hcrit
  rw [← hA₁] at hfix
  exact H5 ϱ ((le_max_left _ _).trans hϱ) n k Ω o hgeom ho ho' hsep f A₁ F B₀ hB₀ hfix.1
    hfix.2.2 hf h1 h2

end LatticeGauge.Multiscale
