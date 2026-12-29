/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatMinimizer

/-!
# The curl form on the flat variational `H`: CMP 102b (87)–(89) at `U₀ = 1`

T. Bałaban, CMP 102 (1985) 277, (87)–(89) (D.md:89–105, journal p. 291): the terms of `V` of (80)
quadratic in `H D(A′)` read `A′` only through `Q A′` and `D(A′)`, because the Hessian `Δ_π`
(at `U₀ = 1` the curl form `∂*∂`) applied to the variational `H = G Q* (Q G Q*)⁻¹` is
`Q* ((Q G Q*)⁻¹ - a)`: `G⁻¹ = Δ_π + D R D* + Q* a Q` and `R D* H = 0`. Here at the carrier's flat
objects on the torus with `κ` colours (`flatVariationalH`, `G = T⁻¹`, `T` the operator of the
`1`-forms `multiscaleOneFormOperator` at `a = 1`, `a` the diagonal of the level weights
`levelBondWeight`: the printed `a`, "the operator of multiplication by `(L^{j(·)}η)^{-2}`", D.md:97,
in the carrier's normalisation of the line sums), with `Δ₁ = ½ Cᴴ C` (Bałaban's `∂*∂` in his
normalised pairing, RV80):

* `curlForm_mul_flatVariationalH` ((87)): `Δ₁ H = Qᴴ ((Q G Qᴴ)⁻¹ - a)`;
* `star_dotProduct_curlForm_flatVariationalH_mulVec` ((87) as printed, a pairing):
  `⟨A, Δ₁ H X⟩ = ⟨Q A, ((Q G Qᴴ)⁻¹ - a) X⟩`;
* `conjTranspose_flatVariationalH_mul_curlForm_mul` ((89), sign of the READING below):
  `Hᴴ Δ₁ H = (Q G Qᴴ)⁻¹ - a`, so `𝔇* H* Δ_π H D = 𝔇* (Q G Q*)⁻¹ D - 𝔇* a D`. READING. Printed
  (journal p. 291, read on the scan): no sign between the two terms of (89). Used: their
  difference, the sign forced by (87). (With `Q H = 1`.)

Each holds when `T` is positive definite (separated domains,
`exists_posDef_multiscaleOneFormOperator_one`, with its separation `ϱ₀` depending on `d`, `L`
only); witness of that hypothesis: `posDef_multiscaleOneFormOperator_one_const_univ` (the
constant domains: only the coarsest level carries bonds). The pairings here are the Hermitian
ones `star A ⬝ᵥ ·`; the line sums `Q` at `U = 1` are real, so they agree with the print's bilinear
pairing on real fields. NOT here: the identification of `Δ₁` (on vectorised `1`-forms) with the
operator `∂ᵀ c ∂` of the trace pairing of matrix fields (`DomainActionVariation`), needed to read
the D-terms of `f` there through (87)–(89) (owed with (88)–(89)'s (−3) bounds, P4); for `Ω₀` a
proper subset of the torus these are the torus-geometry operators (Divergences E2-ROUTE).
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

/-- **CMP 102b (87) at `U₀ = 1`: the curl form on the variational `H`** (D.md:89, journal p. 291:
`Δ_π H D = (G⁻¹ - Q* a Q) G Q* (Q G Q*)⁻¹ (L^{j(·)}η)⁻¹ D`, using `R D* H = 0`): if the operator
`T` of the `1`-forms (at `a = 1`, the axial cell sum along `o`) is positive definite, then
`Δ₁ H = Qᴴ ((Q T⁻¹ Qᴴ)⁻¹ - a)`, `Δ₁ = ½ Cᴴ C`, `H = flatVariationalH`, `Q` the line sums on the
bonds of the levels and `a` the diagonal of the level weights. -/
theorem curlForm_mul_flatVariationalH [Nonempty ι] (hgeom : IsMultiscaleGeometry L k Ω)
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (hT : (multiscaleOneFormOperator univ L k Ω 𝟙 (layerCellSumMatrix o L k Ω 𝟙)
      (levelLineSumMatrix univ o L k Ω 𝟙) 1).PosDef) :
    Matrix.submatrix (((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) 𝟙)ᴴ *
        covariantCurlMatrix (Pi.single · 1) 𝟙))
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)
        Subtype.val * flatVariationalH κ o L k Ω =
      ((levelLineSumMatrix univ o L k Ω 𝟙).submatrix id
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ))ᴴ *
      (((levelLineSumMatrix univ o L k Ω 𝟙).submatrix id
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ) *
        (multiscaleOneFormOperator univ L k Ω 𝟙 (layerCellSumMatrix o L k Ω 𝟙)
          (levelLineSumMatrix univ o L k Ω 𝟙) 1)⁻¹ *
        ((levelLineSumMatrix univ o L k Ω 𝟙).submatrix id
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ))ᴴ)⁻¹ -
        diagonal (fun b : LevelBond univ L k Ω × κ ↦
          ((levelBondWeight (Fintype.card ι) L b.1.1.1.1 1 : ℝ) : ℂ))) := by
  have hγ₀ := cellBound_one_pos (ι := ι) (one_pos : (0 : ℝ) < 1)
  have hQ₀ : IsCellAverage L k Ω (1 : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
      (layerCellSumMatrix o L k Ω 1) 1 (cellBound (Fintype.card ι) (1 / 2) 1 0) :=
    isCellAverage_layerCellSumMatrix hgeom ho ho' le_rfl
      (fun c _ p _ ↦ by rw [zero_div]; simp [plaquetteHolonomy, squareHolonomy])
      (by norm_num) (by norm_num) zero_le_one
  have hKQ₀ := isUnit_cornerGreenSq_layerCellSumMatrix univ
    (isUnit_multiscaleOperatorOn hgeom zero_le_one hγ₀ hQ₀ univ)
  have hMeq := multiscaleOneFormOperator_one_eq_gaugeForm hgeom ho ho' zero_le_one hγ₀ hQ₀ hKQ₀
    (fun _ ↦ Iff.rfl)
  have h77 := landau_mul_torusDiff_conjTranspose_mul_inv_mul_levelLineSum_conjTranspose hgeom ho
    ho' zero_le_one hγ₀ hQ₀ hKQ₀ (fun _ ↦ Iff.rfl) hT.isUnit
  have hMdet := (Matrix.isUnit_iff_isUnit_det _).1 hT.isUnit
  have hS := hT.isUnit_det_mul_inv_mul_conjTranspose
    (injective_vecMul_levelLineSumMatrix_submatrix (κ := κ) (o := o) hgeom)
  refine mul_constrainedMinimizer_inv_eq_of_eq_add hMdet hS hMeq ?_
  rw [constrainedMinimizer]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ (multiscaleLandauProjection univ L k Ω _ _ 1), Matrix.mul_assoc _
    (multiscaleLandauProjection univ L k Ω _ _ 1 * _), Matrix.mul_assoc _
    (multiscaleLandauProjection univ L k Ω _ _ 1 * _ * _), h77, Matrix.mul_zero, Matrix.zero_mul]

/-- The flat curl form `½ Cᴴ C` on the `1`-forms of the torus (Bałaban's `∂*∂` at `U = 1`). -/
local notation "Δ₁" => Matrix.submatrix (((1 / 2 : ℝ) : ℂ) •
  ((covariantCurlMatrix (Pi.single · 1) 𝟙)ᴴ * covariantCurlMatrix (Pi.single · 1) 𝟙))
    (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ) Subtype.val

/-- The flat line sums read on the `1`-forms of the torus. -/
local notation "𝒬₁" => Matrix.submatrix (levelLineSumMatrix univ o L k Ω 𝟙) id
  (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)

/-- The operator of the `1`-forms of the torus at `a = 1`. -/
local notation "𝒯" => multiscaleOneFormOperator univ L k Ω 𝟙 (layerCellSumMatrix o L k Ω 𝟙)
  (levelLineSumMatrix univ o L k Ω 𝟙) 1

/-- **CMP 102b (87) at `U₀ = 1` as printed, a pairing** (D.md:89, journal p. 291:
`⟨A′, Δ_π H D(A′)⟩ = ⟨A′, Q* (Q G Q*)⁻¹ (L^{j(·)}η)⁻¹ D(A′)⟩ - ⟨A′, Q* a (L^{j(·)}η)⁻¹ D(A′)⟩`): if
`T` is positive definite, `⟨A, Δ₁ H X⟩ = ⟨Q A, ((Q T⁻¹ Qᴴ)⁻¹ - a) X⟩` for every `1`-form `A` and
datum `X`: the second term of `V` reads `A′` only through `Q A′`. -/
theorem star_dotProduct_curlForm_flatVariationalH_mulVec [Nonempty ι]
    (hgeom : IsMultiscaleGeometry L k Ω) (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) (hT : (𝒯).PosDef)
    (A : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ) (X : LevelBond univ L k Ω × κ → ℂ) :
    star A ⬝ᵥ (Δ₁ *ᵥ (flatVariationalH κ o L k Ω *ᵥ X)) =
      star (𝒬₁ *ᵥ A) ⬝ᵥ (((𝒬₁ * (𝒯)⁻¹ * (𝒬₁)ᴴ)⁻¹ - diagonal (fun b : LevelBond univ L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L b.1.1.1.1 1 : ℝ) : ℂ))) *ᵥ X) := by
  rw [mulVec_mulVec, curlForm_mul_flatVariationalH hgeom ho ho' hT, ← mulVec_mulVec,
    dotProduct_mulVec, star_mulVec]

/-- **CMP 102b (89) at `U₀ = 1`, with the sign of the READING** (D.md:103, journal p. 291,
printed `𝔇* H* Δ_π H D = 𝔇* (L^{j(·)}η)⁻¹ (Q G Q*)⁻¹ (L^{j(·)}η)⁻¹ D 𝔇* (L^{j(·)}η)⁻⁴ D`;
READING. Printed (journal p. 291, read on the scan): no sign between the two terms of (89). Used:
their difference, the sign forced by (87).): if `T` is positive definite,
`Hᴴ Δ₁ H = (Q T⁻¹ Qᴴ)⁻¹ - a`, from (87) and `Q H = 1`; so the third term of `V` has the
derivative `𝔇* ((Q G Q*)⁻¹ - a) D`: the sign used between the two printed products is a
minus. -/
theorem conjTranspose_flatVariationalH_mul_curlForm_mul [Nonempty ι]
    (hgeom : IsMultiscaleGeometry L k Ω) (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) (hT : (𝒯).PosDef) :
    (flatVariationalH κ o L k Ω)ᴴ * (Δ₁ * flatVariationalH κ o L k Ω) =
      (𝒬₁ * (𝒯)⁻¹ * (𝒬₁)ᴴ)⁻¹ - diagonal (fun b : LevelBond univ L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L b.1.1.1.1 1 : ℝ) : ℂ)) := by
  have hS := hT.isUnit_det_mul_inv_mul_conjTranspose
    (injective_vecMul_levelLineSumMatrix_submatrix (κ := κ) (o := o) hgeom)
  have hQH : 𝒬₁ * flatVariationalH κ o L k Ω = 1 := mul_constrainedMinimizer hS
  rw [curlForm_mul_flatVariationalH hgeom ho ho' hT, ← Matrix.mul_assoc,
    ← conjTranspose_mul, hQH, conjTranspose_one, Matrix.one_mul]

end OneGeometry

/-- **Witness of the positivity hypothesis**: for `L ≥ 1` there is `ϱ₀` such that on every torus
with `L^k ∣ n` and every complete axial order the constant domains `Ω j = univ` (a multiscale
geometry, separated at every `ϱ`: only the coarsest level carries bonds) give a positive definite
operator `T` at `a = 1` (`exists_posDef_multiscaleOneFormOperator_one`). -/
theorem posDef_multiscaleOneFormOperator_one_const_univ [Nonempty ι] {L : ℕ} (hL : 1 ≤ L) :
    ∀ (n : ℕ) [NeZero n] (k : ℕ), L ^ k ∣ n → ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
      IsMultiscaleGeometry L k (fun _ ↦ (univ : Finset (ι → ZMod n))) ∧
      (multiscaleOneFormOperator univ L k (fun _ ↦ (univ : Finset (ι → ZMod n)))
        (1 : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
        (layerCellSumMatrix o L k (fun _ ↦ univ) 1)
        (levelLineSumMatrix univ o L k (fun _ ↦ univ) 1) 1).PosDef := by
  obtain ⟨ϱ₀, H⟩ := exists_posDef_multiscaleOneFormOperator_one (ι := ι) hL one_pos
  intro n _ k hLn o ho ho'
  have hgeom := isMultiscaleGeometry_const_univ (ι := ι) (n := n) hL hLn (k := k)
  exact ⟨hgeom, H ϱ₀ le_rfl n k _ o hgeom ho ho' (fun _ _ _ x hx ↦ absurd (mem_univ x) hx) κ⟩

end LatticeGauge.Multiscale
