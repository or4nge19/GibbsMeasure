/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.ConstrainedGreenWard
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeComplementReal
public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledMinimizerColour

/-!
# The pulled Hessian on the constrained fields at any colour

* `pullbackGauge_constrained_spec`: for real operators the constrained Green operator inverts the
  pulled Hessian on the constrained fields, and the constrained minimiser is orthogonal to them.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

attribute [local instance] instDecidableEqLevelBondRows

variable {ι κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] {n : ℕ} [NeZero n]
  {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
  {U : LatticeLink (ι → ZMod n) ι →
    unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
  {Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {a : ℝ}
  {Q : Matrix (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ}
  {H : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ}

/-- The covariant differences on the fields of the torus. -/
local notation "𝔇" => Matrix.submatrix (torusDiffMatrix U) id
  (Subtype.val : {x : (ι → ZMod n) × κ // Prod.fst x ∈ (univ : Finset (ι → ZMod n))} → _)

/-- The gauge-fixing part `D R Dᴴ`. -/
local notation "𝔉" => 𝔇 * multiscaleLandauProjection univ L k Ω U Q' a * 𝔇ᴴ

/-- The averaging part `Qᴴ w Q`. -/
local notation "𝔔" => Qᴴ * diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
  ((levelBondWeight (Fintype.card ι) L
    (Fin.val (Prod.fst (Prod.fst (Subtype.val (Prod.fst r))))) a : ℝ) : ℂ)) * Q

/-- The complement of the Landau gauge. -/
local notation "𝔖" => 1 - 𝔇 * multiscaleLandauGauge univ L k Ω U Q' a

/-- **The pulled Hessian on the constrained fields, at any real colour field**: let
`Δ_π = Sᴴ H S`, `T_π = Δ_π + D R Dᴴ + Qᴴ w Q`, `H_π = T_π⁻¹ Qᴴ (Q T_π⁻¹ Qᴴ)⁻¹`, `P = D G' R` and
`𝔊₀ = (1 - H_π Q) T_π⁻¹ - P Pᴴ`. `Δ_π` is symmetric, `R Dᴴ` and `H_π` are real. The columns of
`𝔊₀` satisfy the constraints `Q y = 0`, `R Dᴴ y = 0`; on the space of these constraints
`y ⬝ Δ_π (𝔊₀ f) = y ⬝ f` and `Δ_π` is positive. The minimiser satisfies `Q H_π = 1` and
`R Dᴴ H_π = 0`, and `y ⬝ Δ_π (H_π g) = 0` for the constrained `y`. -/
theorem pullbackGauge_constrained_spec (hgeom : IsMultiscaleGeometry L k Ω)
    (hsupp : ∀ c y, Q' c y ≠ 0 → layerCorner L k Ω y.1 = c.1)
    (hB : IsUnit (multiscaleOperatorOn univ L k Ω U Q' a))
    (hK : IsUnit (cornerGreenSq univ L k Ω U Q' a))
    (hQD : ∀ v, averageOn univ L k Ω Q' *ᵥ v = 0 → Q *ᵥ (𝔇 *ᵥ v) = 0)
    (hT : (H + 𝔉 + 𝔔).PosDef) (hS : IsUnit (Q * (H + 𝔉 + 𝔔)⁻¹ * Qᴴ).det) (hH : H.IsHermitian)
    (hU : ∀ l i j, starRingEnd ℂ (((U l : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
        (EuclideanSpace.single j 1)) i) =
      ((U l : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (EuclideanSpace.single j 1)) i)
    (hQ'r : Q'.map (starRingEnd ℂ) = Q') (hQr : Q.map (starRingEnd ℂ) = Q)
    (hHr : H.map (starRingEnd ℂ) = H) :
    let R := multiscaleLandauProjection univ L k Ω U Q' a
    let P := 𝔇 * (multiscaleOperatorOn univ L k Ω U Q' a)⁻¹ * R
    let Δπ := 𝔖ᴴ * H * 𝔖
    let Tπ := Δπ + 𝔉 + 𝔔
    let 𝔊₀ := (1 - constrainedMinimizer Tπ⁻¹ Q * Q) * Tπ⁻¹ - P * Pᴴ
    Δπ.IsSymm ∧ (R * 𝔇ᴴ).map (starRingEnd ℂ) = R * 𝔇ᴴ ∧
    (constrainedMinimizer Tπ⁻¹ Q).map (starRingEnd ℂ) = constrainedMinimizer Tπ⁻¹ Q ∧
    Q * 𝔊₀ = 0 ∧ R * 𝔇ᴴ * 𝔊₀ = 0 ∧
    (∀ y, Q *ᵥ y = 0 → (R * 𝔇ᴴ) *ᵥ y = 0 → ∀ f, y ⬝ᵥ (Δπ *ᵥ (𝔊₀ *ᵥ f)) = y ⬝ᵥ f) ∧
    (∀ v, Q *ᵥ v = 0 → (R * 𝔇ᴴ) *ᵥ v = 0 → v ≠ 0 → 0 < star v ⬝ᵥ (Δπ *ᵥ v)) ∧
    Q * constrainedMinimizer Tπ⁻¹ Q = 1 ∧ R * 𝔇ᴴ * constrainedMinimizer Tπ⁻¹ Q = 0 ∧
    ∀ y, Q *ᵥ y = 0 → (R * 𝔇ᴴ) *ᵥ y = 0 → ∀ g,
      y ⬝ᵥ (Δπ *ᵥ (constrainedMinimizer Tπ⁻¹ Q *ᵥ g)) = 0 := by
  intro R P Δπ Tπ 𝔊₀
  have hR := isStarProjection_multiscaleLandauProjection' (L := L) (k := k) (Ω := Ω) univ U Q' a
  have hg := conjTranspose_mul_add_mul_inv_multiscaleOperatorOn_eq_one hgeom hsupp univ
    (fun _ _ ↦ mem_univ _) hB
  have hQ'gR :=
    averageOn_mul_inv_multiscaleOperatorOn_mul_multiscaleLandauProjection univ U Q' a hK
  have hE : 1 - 𝔇 * (multiscaleOperatorOn univ L k Ω U Q' a)⁻¹ * R * 𝔇ᴴ = 𝔖 := by
    simp only [R, multiscaleLandauGauge, Matrix.mul_assoc]
  obtain ⟨hTπ, hSπ⟩ := posDef_and_isUnit_pullbackGauge_add hgeom hsupp hB hK hQD hT hS
  -- the operators are real
  have hDr : (𝔇).map (starRingEnd ℂ) = 𝔇 := by
    rw [← submatrix_map, map_starRingEnd_torusDiffMatrix hU]
  have hRr : R.map (starRingEnd ℂ) = R := map_starRingEnd_multiscaleLandauProjection univ hU hQ'r a
  have hRDr : (R * 𝔇ᴴ).map (starRingEnd ℂ) = R * 𝔇ᴴ := by
    rw [Matrix.map_mul, hRr, conjTranspose_map (starRingEnd ℂ) fun _ ↦ rfl, hDr]
  have hEr : (𝔖).map (starRingEnd ℂ) = 𝔖 := by
    rw [Matrix.map_sub (starRingEnd ℂ) (map_sub (starRingEnd ℂ)),
      Matrix.map_one (starRingEnd ℂ) (map_zero _) (map_one _), Matrix.map_mul, hDr,
      map_starRingEnd_multiscaleLandauGauge univ hU hQ'r a]
  have hΔr : Δπ.map (starRingEnd ℂ) = Δπ := by
    simp only [Δπ, Matrix.map_mul, conjTranspose_map (starRingEnd ℂ) fun _ ↦ rfl, hEr, hHr]
  have hΔh : Δπ.IsHermitian := Matrix.isHermitian_conjTranspose_mul_mul _ hH
  have hTr : Tπ.map (starRingEnd ℂ) = Tπ := by
    simp only [Tπ, Matrix.map_add (starRingEnd ℂ) (map_add _), Matrix.map_mul, hΔr, hDr, hRr, hQr,
      conjTranspose_map (starRingEnd ℂ) fun _ ↦ rfl, diagonal_map (map_zero (starRingEnd ℂ)),
      Complex.conj_ofReal, R]
  have h3 := Matrix.mul_constrainedGreen_pullbackGaugeForm_eq hg hQ'gR hR.isIdempotentElem.eq
    hR.isSelfAdjoint hQD (T := Tπ) (F := H) (by rw [hE]) hTπ.isHermitian.eq
    (hTπ.isUnit.map detMonoidHom) hSπ
  have h4 := Matrix.constrainedMinimizer_inv_pullbackGaugeForm_spec hg hQ'gR
    hR.isIdempotentElem.eq hR.isSelfAdjoint hQD hE (X := H) (Y := 0) (T := Tπ)
    (by rw [sub_zero]) hTπ.isHermitian.eq (hTπ.isUnit.map detMonoidHom) hSπ hQr hEr
  rw [sub_zero] at h4
  refine ⟨hΔh.isSymm_of_map_starRingEnd hΔr, hRDr, map_starRingEnd_constrainedMinimizer
    (by rw [Matrix.map_nonsing_inv (starRingEnd ℂ), hTr]) hQr, h3.1, h3.2.1, fun y hy1 hy2 f ↦
    Matrix.dotProduct_mulVec_mulVec_eq_of_ward_add h3.2.2 h3.1 h3.2.1 hQr hRDr hy1 hy2 f,
    fun v hv1 hv2 hv0 ↦ ?_, h4⟩
  have h := hTπ.dotProduct_mulVec_pos hv0
  rwa [Matrix.add_mul_mul_conjTranspose_add_mulVec_eq hv1 hv2] at h

end LatticeGauge.Multiscale
