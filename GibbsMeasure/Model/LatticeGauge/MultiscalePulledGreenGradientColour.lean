/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledFormGreenGradient
public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledMinimizerColour

/-!
# The covariant gradient of the constrained Green operator of the pulled form at any colour

In the situation of `MultiscalePulledMinimizerColour` let `K` be the constrained Green operator of
`T = H + D R Dᴴ + Qᴴ w Q`, `P = D G' R`, `𝒲 = H P` and `Θ u = 𝒲ᴴ P u - 𝒲ᴴ K 𝒲 u`. The value of
`((1 - H_π Q) T_π⁻¹ - P Pᴴ) f` is read on the solutions of `u = (Pᴴ f - 𝒲ᴴ K f) + Θ u`. The gradient
of the source of this equation is not estimated here. The difference `w = u - Pᴴ f` solves
`w = 𝒲ᴴ (P s - K 𝒲 s - K f) + Θ w` with `s = Pᴴ f`. The source of this equation has a bounded
gradient, and the gradient of `P s = P Pᴴ f` is estimated by itself.

* `norm_grad_pullbackGauge_constrainedGreen_mulVec_le`.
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

/-- **The covariant gradient of the constrained Green operator of the pulled form, at any colour
field**: let `K` be the constrained Green operator of `T = H + D R Dᴴ + Qᴴ w Q`, `P = D G' R`,
`𝒲 = H P` and `s = Pᴴ f`. If the gradient of `K f` is at most `B₀`, those of `P s` and `K 𝒲 s` are
together at most `B₁`, and for every solution `w` of
`w = 𝒲ᴴ (P s - K 𝒲 s - K f) + (𝒲ᴴ P w - 𝒲ᴴ K 𝒲 w)` those of `P w` and `K 𝒲 w` are together at most
`B₂`, then the gradient of `((1 - H_π Q) T_π⁻¹ - P Pᴴ) f` is at most `B₀ + (B₁ + B₂)`. -/
theorem norm_grad_pullbackGauge_constrainedGreen_mulVec_le (hgeom : IsMultiscaleGeometry L k Ω)
    (hsupp : ∀ c y, Q' c y ≠ 0 → layerCorner L k Ω y.1 = c.1)
    (hB : IsUnit (multiscaleOperatorOn univ L k Ω U Q' a))
    (hK : IsUnit (cornerGreenSq univ L k Ω U Q' a))
    (hQD : ∀ v, averageOn univ L k Ω Q' *ᵥ v = 0 → Q *ᵥ (𝔇 *ᵥ v) = 0)
    (hT : (H + 𝔉 + 𝔔).PosDef) (hS : IsUnit (Q * (H + 𝔉 + 𝔔)⁻¹ * Qᴴ).det) (hH : H.IsHermitian)
    (f : ((ι → ZMod n) × ι) × κ → ℂ) {B₀ B₁ B₂ : (ι → ZMod n) → ℝ} :
    let T₁ := multiscaleOneFormOperator univ L k Ω U Q' Q a +
      (H - ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
        covariantCurlMatrix (Pi.single · 1) U)).submatrix Subtype.val Subtype.val
    let Q₁ := Q.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)
    let Gt := (1 - constrainedMinimizer T₁⁻¹ Q₁ * Q₁) * T₁⁻¹
    let G' := (multiscaleOperator L k Ω U Q' a)⁻¹
    let R := multiscaleLandauProjection univ L k Ω U Q' a
    let D := torusDiffMatrix U
    let r := fun (v : (ι → ZMod n) × κ → ℂ) (w : (ι → ZMod n) × κ) ↦
      (R *ᵥ fun y ↦ v y.1) ⟨w, mem_univ _⟩
    let K := fun (g : ((ι → ZMod n) × ι) × κ → ℂ) (l : ((ι → ZMod n) × ι) × κ) ↦
      (Gt *ᵥ fun j : BondOn (univ : Finset (ι → ZMod n)) κ ↦ g j.1) ⟨l, Or.inl (mem_univ _)⟩
    let s := r (G' *ᵥ (Dᴴ *ᵥ f))
    (∀ x ν μ', ‖euclideanField (D *ᵥ fun z ↦ K f ((z.1, ν), z.2)) (x, μ')‖ ≤ B₀ x) →
    (∀ x ν μ', ‖euclideanField (D *ᵥ fun z ↦ (D *ᵥ (G' *ᵥ r s)) ((z.1, ν), z.2)) (x, μ')‖ +
      ‖euclideanField (D *ᵥ fun z ↦ K ((H * D) *ᵥ (G' *ᵥ r s)) ((z.1, ν), z.2)) (x, μ')‖ ≤
        B₁ x) →
    (∀ w, w = r (G' *ᵥ ((H * D)ᴴ *ᵥ
          (D *ᵥ (G' *ᵥ r s) - K ((H * D) *ᵥ (G' *ᵥ r s)) - K f))) +
        (r (G' *ᵥ ((H * D)ᴴ *ᵥ (D *ᵥ (G' *ᵥ r w)))) -
          r (G' *ᵥ ((H * D)ᴴ *ᵥ K ((H * D) *ᵥ (G' *ᵥ r w))))) →
      ∀ x ν μ', ‖euclideanField (D *ᵥ fun z ↦ (D *ᵥ (G' *ᵥ r w)) ((z.1, ν), z.2)) (x, μ')‖ +
        ‖euclideanField (D *ᵥ fun z ↦ K ((H * D) *ᵥ (G' *ᵥ r w)) ((z.1, ν), z.2)) (x, μ')‖ ≤
          B₂ x) →
    let P := 𝔇 * (multiscaleOperatorOn univ L k Ω U Q' a)⁻¹ * R
    let Tπ := 𝔖ᴴ * H * 𝔖 + 𝔉 + 𝔔
    ∀ (x : ι → ZMod n) (ν μ' : ι),
      ‖euclideanField (D *ᵥ fun z ↦ (((1 - constrainedMinimizer Tπ⁻¹ Q * Q) * Tπ⁻¹ - P * Pᴴ) *ᵥ f)
        ((z.1, ν), z.2)) (x, μ')‖ ≤ B₀ x + (B₁ x + B₂ x) := by
  intro T₁ Q₁ Gt G' R D r K s h₀ h₁ h₂ P Tπ x ν μ'
  have hR := isStarProjection_multiscaleLandauProjection' (L := L) (k := k) (Ω := Ω) univ U Q' a
  obtain ⟨⟨N, hN⟩, hid⟩ := exists_pullbackGauge_constrainedGreen_eq hgeom hsupp hB hK hQD hT hS
  have h6 := submatrix_constrainedGreen_multiscaleOneFormOperator_add_eq (Ω := Ω) U Q' Q a H
    fun _ ↦ 1
  refine norm_grad_euclideanField_mulVec_le_add_of_greenCorrection
    (multiscaleLandauProjection univ L k Ω U Q' a) (multiscaleOperatorOn univ L k Ω U Q' a) N
    (multiscaleOperator L k Ω U Q' a) H _ _ (torusDiffMatrix U) _ _ Q Gt D hR.isSelfAdjoint
    hR.isIdempotentElem isHermitian_multiscaleOperator hH rfl rfl rfl h6.1 hN (hid N hN) f B₀
    (fun x ↦ B₁ x + B₂ x) h₀ (fun u hu x ν μ' ↦ ?_) x ν μ'
  -- the three operators of the Ward equation are additive
  have hr : ∀ v v', r (v + v') = r v + r v' := fun v v' ↦ funext fun w ↦
    congrFun (mulVec_add R (fun y ↦ v y.1) fun y ↦ v' y.1) ⟨w, mem_univ _⟩
  have hK' : ∀ g g', K (g + g') = K g + K g' := fun g g' ↦ funext fun l ↦
    congrFun (mulVec_add Gt (fun j ↦ g j.1) fun j ↦ g' j.1) ⟨l, Or.inl (mem_univ _)⟩
  obtain ⟨V, hV⟩ : ∃ V : (((ι → ZMod n) × ι) × κ → ℂ) → (ι → ZMod n) × κ → ℂ,
      V = fun g ↦ r (G' *ᵥ ((H * D)ᴴ *ᵥ g)) := ⟨_, rfl⟩
  have hVa : ∀ g g', V (g + g') = V g + V g' := fun g g' ↦ by
    simp only [hV, mulVec_add, hr]
  have hVs : ∀ g g', V (g - g') = V g - V g' := fun g g' ↦ by
    rw [eq_sub_iff_add_eq, ← hVa, sub_add_cancel]
  obtain ⟨w, hw⟩ : ∃ w, w = u - s := ⟨_, rfl⟩
  have hsw : u = s + w := by rw [hw, add_sub_cancel]
  have hA : D *ᵥ (G' *ᵥ r u) = D *ᵥ (G' *ᵥ r s) + D *ᵥ (G' *ᵥ r w) := by
    rw [hsw, hr, mulVec_add, mulVec_add]
  have hB : K ((H * D) *ᵥ (G' *ᵥ r u)) =
      K ((H * D) *ᵥ (G' *ᵥ r s)) + K ((H * D) *ᵥ (G' *ᵥ r w)) := by
    rw [hsw, hr, mulVec_add, mulVec_add, hK']
  have hu' : u = (s - V (K f)) +
      (V (D *ᵥ (G' *ᵥ r u)) - V (K ((H * D) *ᵥ (G' *ᵥ r u)))) := by rw [hV]; exact hu
  rw [hA, hB, hVa, hVa] at hu'
  have hw' : w = V (D *ᵥ (G' *ᵥ r s) - K ((H * D) *ᵥ (G' *ᵥ r s)) - K f) +
      (V (D *ᵥ (G' *ᵥ r w)) - V (K ((H * D) *ᵥ (G' *ᵥ r w)))) := by
    rw [hVs, hVs]
    exact (eq_sub_of_add_eq' (hsw.symm.trans hu')).trans (by abel)
  have h3 := h₂ w (by rw [hV] at hw'; exact hw') x ν μ'
  have h4 := h₁ x ν μ'
  have h5 : ∀ g g₁ g₂ : ((ι → ZMod n) × ι) × κ → ℂ, g = g₁ + g₂ →
      ‖euclideanField (D *ᵥ fun z ↦ g ((z.1, ν), z.2)) (x, μ')‖ ≤
        ‖euclideanField (D *ᵥ fun z ↦ g₁ ((z.1, ν), z.2)) (x, μ')‖ +
          ‖euclideanField (D *ᵥ fun z ↦ g₂ ((z.1, ν), z.2)) (x, μ')‖ := by
    rintro _ g₁ g₂ rfl
    rw [show (fun z : (ι → ZMod n) × κ ↦ (g₁ + g₂) ((z.1, ν), z.2)) =
      (fun z ↦ g₁ ((z.1, ν), z.2)) + fun z ↦ g₂ ((z.1, ν), z.2) from rfl, mulVec_add,
      euclideanField_add]
    exact norm_add_le _ _
  refine (add_le_add (h5 _ _ _ hA) (h5 _ _ _ hB)).trans ?_
  linarith

end LatticeGauge.Multiscale
