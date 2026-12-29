/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.ConstrainedGreenPulledForm
public import GibbsMeasure.Model.LatticeGauge.MultiscaleConstrainedGreenColour
public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledFormGreenCell
public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledMinimizerColumnGradient

/-!
# The constrained operators of the pulled form at an arbitrary colour

Let `H` be a Hermitian form on the `1`-forms of the torus, `D` the covariant differences at a
unitary colour field, `R` the Landau projection, `G'` the scalar Green operator, `P = D G' R`,
`S = 1 - P Dᴴ` and `T_π = Sᴴ H S + D R Dᴴ + Qᴴ w Q`. The constrained minimiser and the constrained
Green operator of `T_π` are expressed through those of `T = H + D R Dᴴ + Qᴴ w Q`; no bound on `H D`
is used.

* `submatrix_constrainedGreen_multiscaleOneFormOperator_add_eq`: the operators of `T` on the bonds
  of the torus, read on its links;
* `posDef_and_isUnit_pullbackGauge_add`: `T_π` is positive definite and `Q T_π⁻¹ Qᴴ` invertible
  when `T` has these properties;
* `norm_pullbackGauge_constrainedMinimizer_mul_mulVec_le`: the minimiser of `T_π` and its covariant
  gradient from those of `T` and from the solutions of the Ward equation;
* `exists_pullbackGauge_constrainedGreen_eq`: the constrained Green operator of `T_π` minus `P Pᴴ`;
* `norm_pullbackGauge_constrainedGreen_mulVec_le`: its value from that of `T` and from the solutions
  of the Ward equation.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

attribute [local instance] instDecidableEqLevelBondRows

variable {ι κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] {n : ℕ} [NeZero n]
  {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- **The constrained Green operator and the weighted minimiser of `G⁻¹(Q) + (H - ½ Cᴴ C)` on the
bonds of the torus, read on its links**, are those of `H + D R Dᴴ + Qᴴ w Q`, at any colour field
`U` and any `H`. -/
theorem submatrix_constrainedGreen_multiscaleOneFormOperator_add_eq
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
    (Q : Matrix (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    (a : ℝ) (H : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    (m : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℝ) :
    let D := (torusDiffMatrix U).submatrix id
      (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → _)
    let T := H + D * multiscaleLandauProjection univ L k Ω U Q' a * Dᴴ +
      Qᴴ * diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q
    let T₁ := multiscaleOneFormOperator univ L k Ω U Q' Q a +
      (H - ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
        covariantCurlMatrix (Pi.single · 1) U)).submatrix Subtype.val Subtype.val
    let Q₁ := Q.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)
    ((1 - constrainedMinimizer T₁⁻¹ Q₁ * Q₁) * T₁⁻¹).submatrix
        (fun l : ((ι → ZMod n) × ι) × κ ↦ ⟨l, Or.inl (mem_univ _)⟩)
        (fun l : ((ι → ZMod n) × ι) × κ ↦ ⟨l, Or.inl (mem_univ _)⟩) =
      (1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹ ∧
    (constrainedMinimizer T₁⁻¹ Q₁ * diagonal (fun c ↦ ((m c : ℝ) : ℂ))).submatrix
        (fun l : ((ι → ZMod n) × ι) × κ ↦ ⟨l, Or.inl (mem_univ _)⟩) id =
      constrainedMinimizer T⁻¹ Q * diagonal (fun c ↦ ((m c : ℝ) : ℂ)) := by
  intro D T T₁ Q₁
  let e : BondOn (univ : Finset (ι → ZMod n)) κ ≃ ((ι → ZMod n) × ι) × κ :=
    Equiv.subtypeUnivEquiv fun _ ↦ Or.inl (mem_univ _)
  have hinv : T₁⁻¹ = T⁻¹.submatrix e e := by
    rw [show T₁ = T.submatrix e e from multiscaleOneFormOperator_add_submatrix_eq L k Ω U Q' Q a H]
    exact inv_submatrix_equiv T e e
  have hQ : Q₁ = Q.submatrix id e := rfl
  refine ⟨?_, ?_⟩
  · rw [hinv, hQ, Matrix.one_sub_constrainedMinimizer_mul_mul_submatrix_equiv T⁻¹ Q e]
    ext i j
    rfl
  · rw [hinv, hQ, Matrix.constrainedMinimizer_submatrix_equiv_left T⁻¹ Q e]
    ext i j
    rfl

variable {U : LatticeLink (ι → ZMod n) ι →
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

/-- **The pulled form is positive definite with an invertible constraint covariance**, at any
colour field, when `T = H + D R Dᴴ + Qᴴ w Q` is and `Q` vanishes on the gauge directions of the
kernel of `Q'`. -/
theorem posDef_and_isUnit_pullbackGauge_add (hgeom : IsMultiscaleGeometry L k Ω)
    (hsupp : ∀ c y, Q' c y ≠ 0 → layerCorner L k Ω y.1 = c.1)
    (hB : IsUnit (multiscaleOperatorOn univ L k Ω U Q' a))
    (hK : IsUnit (cornerGreenSq univ L k Ω U Q' a))
    (hQD : ∀ v, averageOn univ L k Ω Q' *ᵥ v = 0 → Q *ᵥ (𝔇 *ᵥ v) = 0)
    (hT : (H + 𝔉 + 𝔔).PosDef) (hS : IsUnit (Q * (H + 𝔉 + 𝔔)⁻¹ * Qᴴ).det) :
    (𝔖ᴴ * H * 𝔖 + 𝔉 + 𝔔).PosDef ∧ IsUnit (Q * (𝔖ᴴ * H * 𝔖 + 𝔉 + 𝔔)⁻¹ * Qᴴ).det := by
  have hR := isStarProjection_multiscaleLandauProjection' (L := L) (k := k) (Ω := Ω) univ U Q' a
  have h := Matrix.PosDef.pullbackGaugeForm_of_landau
    (conjTranspose_mul_add_mul_inv_multiscaleOperatorOn_eq_one hgeom hsupp univ
      (fun _ _ ↦ mem_univ _) hB)
    (averageOn_mul_inv_multiscaleOperatorOn_mul_multiscaleLandauProjection univ U Q' a hK)
    hR.isIdempotentElem.eq hR.isSelfAdjoint hQD hT
  rw [show 𝔇 * (multiscaleOperatorOn univ L k Ω U Q' a)⁻¹ *
      multiscaleLandauProjection univ L k Ω U Q' a * 𝔇ᴴ =
        𝔇 * multiscaleLandauGauge univ L k Ω U Q' a by
    simp only [multiscaleLandauGauge, Matrix.mul_assoc]] at h
  refine ⟨h, h.isUnit_det_mul_inv_mul_conjTranspose fun u v huv ↦ ?_⟩
  have h' := congrArg (fun x ↦ x ᵥ* constrainedMinimizer (H + 𝔉 + 𝔔)⁻¹ Q) huv
  simpa only [vecMul_vecMul, mul_constrainedMinimizer hS, vecMul_one] using h'

/-- **The constrained minimiser of the pulled form and its covariant gradient, at any colour
field**: `H_π = T_π⁻¹ Qᴴ (Q T_π⁻¹ Qᴴ)⁻¹` for `T_π = Sᴴ H S + D R Dᴴ + Qᴴ w Q`. Let `H₁` and `G̃` be
the constrained minimiser and the constrained Green operator of `T = H + D R Dᴴ + Qᴴ w Q`. If
`h = H₁ (m g)` is at most `B₀`, and every solution of the Ward equation
`u = 𝒲ᴴ h + (𝒲ᴴ P u - 𝒲ᴴ G̃ 𝒲 u)`, `P = D G' R`, `𝒲 = H P`, has `‖P u‖ + ‖G̃ 𝒲 u‖ ≤ B₁`, then
`‖H_π (m g)‖ ≤ B₀ + B₁`; and the same for the gradients with `B₀'` and `B₁'`. -/
theorem norm_pullbackGauge_constrainedMinimizer_mul_mulVec_le (hgeom : IsMultiscaleGeometry L k Ω)
    (hsupp : ∀ c y, Q' c y ≠ 0 → layerCorner L k Ω y.1 = c.1)
    (hB : IsUnit (multiscaleOperatorOn univ L k Ω U Q' a))
    (hK : IsUnit (cornerGreenSq univ L k Ω U Q' a))
    (hQD : ∀ v, averageOn univ L k Ω Q' *ᵥ v = 0 → Q *ᵥ (𝔇 *ᵥ v) = 0)
    (hT : (H + 𝔉 + 𝔔).PosDef) (hS : IsUnit (Q * (H + 𝔉 + 𝔔)⁻¹ * Qᴴ).det) (hH : H.IsHermitian)
    (m : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℝ)
    (g : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ)
    {B₀ B₁ B₀' B₁' : (ι → ZMod n) → ℝ} :
    let T₁ := multiscaleOneFormOperator univ L k Ω U Q' Q a +
      (H - ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
        covariantCurlMatrix (Pi.single · 1) U)).submatrix Subtype.val Subtype.val
    let Q₁ := Q.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)
    let h := (constrainedMinimizer T₁⁻¹ Q₁ * diagonal (fun c ↦ ((m c : ℝ) : ℂ))) *ᵥ g
    let Gt := (1 - constrainedMinimizer T₁⁻¹ Q₁ * Q₁) * T₁⁻¹
    let G' := (multiscaleOperator L k Ω U Q' a)⁻¹
    let R := multiscaleLandauProjection univ L k Ω U Q' a
    let D := torusDiffMatrix U
    (∀ (x : ι → ZMod n) (ν : ι),
      ‖euclideanField (fun b' ↦ h ⟨b', Or.inl (mem_univ _)⟩) (x, ν)‖ ≤ B₀ x ∧
      ∀ μ' : ι, ‖euclideanField (D *ᵥ fun s ↦ h ⟨((s.1, ν), s.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
        B₀' x) →
    (∀ u : (ι → ZMod n) × κ → ℂ,
      u = (fun w : (ι → ZMod n) × κ ↦
          (R *ᵥ fun y ↦ (G' *ᵥ ((H * D)ᴴ *ᵥ fun b' ↦ h ⟨b', Or.inl (mem_univ _)⟩)) y.1)
            ⟨w, mem_univ _⟩) +
        (fun w : (ι → ZMod n) × κ ↦
          (R *ᵥ fun y ↦ (G' *ᵥ ((H * D)ᴴ *ᵥ (D *ᵥ (G' *ᵥ fun q : (ι → ZMod n) × κ ↦
            (R *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)))) y.1) ⟨w, mem_univ _⟩ -
          (R *ᵥ fun y ↦ (G' *ᵥ ((H * D)ᴴ *ᵥ fun l' ↦
            (Gt *ᵥ fun j : BondOn (univ : Finset (ι → ZMod n)) κ ↦
              ((H * D) *ᵥ (G' *ᵥ fun q : (ι → ZMod n) × κ ↦
                (R *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1) ⟨l', Or.inl (mem_univ _)⟩)) y.1)
            ⟨w, mem_univ _⟩) →
      ∀ (x : ι → ZMod n) (ν : ι),
        ‖euclideanField (D *ᵥ (G' *ᵥ fun q : (ι → ZMod n) × κ ↦
            (R *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)) (x, ν)‖ +
          ‖euclideanField (fun l' ↦ (Gt *ᵥ fun j : BondOn (univ : Finset (ι → ZMod n)) κ ↦
              ((H * D) *ᵥ (G' *ᵥ fun q : (ι → ZMod n) × κ ↦
                (R *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1) ⟨l', Or.inl (mem_univ _)⟩)
            (x, ν)‖ ≤ B₁ x ∧
        ∀ μ' : ι, ‖euclideanField (D *ᵥ fun s ↦ (D *ᵥ (G' *ᵥ fun q : (ι → ZMod n) × κ ↦
              (R *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)) ((s.1, ν), s.2)) (x, μ')‖ +
          ‖euclideanField (D *ᵥ fun s ↦ (Gt *ᵥ fun j : BondOn (univ : Finset (ι → ZMod n)) κ ↦
              ((H * D) *ᵥ (G' *ᵥ fun q : (ι → ZMod n) × κ ↦
                (R *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1)
              ⟨((s.1, ν), s.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤ B₁' x) →
    let Hπ := constrainedMinimizer (𝔖ᴴ * H * 𝔖 + 𝔉 + 𝔔)⁻¹ Q * diagonal (fun c ↦ ((m c : ℝ) : ℂ))
    ∀ (x : ι → ZMod n) (ν : ι),
      ‖euclideanField (Hπ *ᵥ g) (x, ν)‖ ≤ B₀ x + B₁ x ∧
      ∀ μ' : ι, ‖euclideanField (D *ᵥ fun s ↦ (Hπ *ᵥ g) ((s.1, ν), s.2)) (x, μ')‖ ≤
        B₀' x + B₁' x := by
  intro T₁ Q₁ h Gt G' R D h₀ hW Hπ x ν
  have hR := isStarProjection_multiscaleLandauProjection' (L := L) (k := k) (Ω := Ω) univ U Q' a
  have hg := conjTranspose_mul_add_mul_inv_multiscaleOperatorOn_eq_one hgeom hsupp univ
    (fun _ _ ↦ mem_univ _) hB
  have hQ'gR :=
    averageOn_mul_inv_multiscaleOperatorOn_mul_multiscaleLandauProjection univ U Q' a hK
  obtain ⟨N₁, hN₁⟩ :=
    (Matrix.PosDef.inv_mul_inv_pullbackGaugeForm_mul_conjTranspose_eq_of_landau hg hQ'gR
      hR.isIdempotentElem.eq hR.isSelfAdjoint hQD rfl hT hS).1
  have hid := Matrix.PosDef.constrainedMinimizer_pullbackGaugeForm_eq_of_landau hg hQ'gR
    hR.isIdempotentElem.eq hR.isSelfAdjoint hQD rfl hT hS hN₁
  rw [show 𝔇 * (multiscaleOperatorOn univ L k Ω U Q' a)⁻¹ *
      multiscaleLandauProjection univ L k Ω U Q' a * 𝔇ᴴ =
        𝔇 * multiscaleLandauGauge univ L k Ω U Q' a by
    simp only [multiscaleLandauGauge, Matrix.mul_assoc]] at hid
  have h6 := submatrix_constrainedGreen_multiscaleOneFormOperator_add_eq (Ω := Ω) U Q' Q a H m
  exact ⟨norm_euclideanField_mul_mulVec_le_add_of_wardCorrection
      (multiscaleLandauProjection univ L k Ω U Q' a) (multiscaleOperatorOn univ L k Ω U Q' a) N₁
      (multiscaleOperator L k Ω U Q' a) H _ (torusDiffMatrix U) _ _ Q Gt
      (constrainedMinimizer T₁⁻¹ Q₁ * diagonal (fun c ↦ ((m c : ℝ) : ℂ))) m _ hR.isSelfAdjoint
      hR.isIdempotentElem isHermitian_multiscaleOperator hH rfl rfl rfl h6.1 h6.2 hN₁ hid g B₀ B₁
      (fun x ν ↦ (h₀ x ν).1) (fun u hu x ν ↦ (hW u hu x ν).1) x ν,
    fun μ' ↦ norm_grad_euclideanField_mul_mulVec_le_add_of_wardCorrection
      (multiscaleLandauProjection univ L k Ω U Q' a) (multiscaleOperatorOn univ L k Ω U Q' a) N₁
      (multiscaleOperator L k Ω U Q' a) H _ (torusDiffMatrix U) _ _ Q Gt
      (constrainedMinimizer T₁⁻¹ Q₁ * diagonal (fun c ↦ ((m c : ℝ) : ℂ))) m _ (torusDiffMatrix U)
      hR.isSelfAdjoint hR.isIdempotentElem isHermitian_multiscaleOperator hH rfl rfl rfl h6.1 h6.2
      hN₁ hid g B₀' B₁' (fun x ν μ' ↦ (h₀ x ν).2 μ') (fun u hu x ν μ' ↦ (hW u hu x ν).2 μ') x ν μ'⟩

/-- **The constrained Green operator of the pulled form, at any colour field**: let `P = D G' R`,
`T = H + D R Dᴴ + Qᴴ w Q` and `K = (1 - H₁ Q) T⁻¹`, `H₁ = T⁻¹ Qᴴ (Q T⁻¹ Qᴴ)⁻¹`. There is `N` with
`(R - (Pᴴ H P - (H P)ᴴ K (H P))) N = R`, and for every such `N` the pulled form
`T_π = Sᴴ H S + D R Dᴴ + Qᴴ w Q` and its minimiser `H_π = T_π⁻¹ Qᴴ (Q T_π⁻¹ Qᴴ)⁻¹` satisfy
`(1 - H_π Q) T_π⁻¹ - P Pᴴ = K - (P - K (H P)) N (Pᴴ - (H P)ᴴ K)`. -/
theorem exists_pullbackGauge_constrainedGreen_eq (hgeom : IsMultiscaleGeometry L k Ω)
    (hsupp : ∀ c y, Q' c y ≠ 0 → layerCorner L k Ω y.1 = c.1)
    (hB : IsUnit (multiscaleOperatorOn univ L k Ω U Q' a))
    (hK : IsUnit (cornerGreenSq univ L k Ω U Q' a))
    (hQD : ∀ v, averageOn univ L k Ω Q' *ᵥ v = 0 → Q *ᵥ (𝔇 *ᵥ v) = 0)
    (hT : (H + 𝔉 + 𝔔).PosDef) (hS : IsUnit (Q * (H + 𝔉 + 𝔔)⁻¹ * Qᴴ).det) :
    let R := multiscaleLandauProjection univ L k Ω U Q' a
    let P := 𝔇 * (multiscaleOperatorOn univ L k Ω U Q' a)⁻¹ * R
    let K := (1 - constrainedMinimizer (H + 𝔉 + 𝔔)⁻¹ Q * Q) * (H + 𝔉 + 𝔔)⁻¹
    let Tπ := 𝔖ᴴ * H * 𝔖 + 𝔉 + 𝔔
    (∃ N, (R - (Pᴴ * (H * P) - (H * P)ᴴ * K * (H * P))) * N = R) ∧
    ∀ N, (R - (Pᴴ * (H * P) - (H * P)ᴴ * K * (H * P))) * N = R →
      (1 - constrainedMinimizer Tπ⁻¹ Q * Q) * Tπ⁻¹ - P * Pᴴ =
        K - (P - K * (H * P)) * N * (Pᴴ - (H * P)ᴴ * K) := by
  have hR := isStarProjection_multiscaleLandauProjection' (L := L) (k := k) (Ω := Ω) univ U Q' a
  have hg := conjTranspose_mul_add_mul_inv_multiscaleOperatorOn_eq_one hgeom hsupp univ
    (fun _ _ ↦ mem_univ _) hB
  have hQ'gR :=
    averageOn_mul_inv_multiscaleOperatorOn_mul_multiscaleLandauProjection univ U Q' a hK
  refine ⟨(Matrix.PosDef.inv_mul_inv_pullbackGaugeForm_mul_conjTranspose_eq_of_landau hg hQ'gR
    hR.isIdempotentElem.eq hR.isSelfAdjoint hQD rfl hT hS).1, fun N hN ↦ ?_⟩
  have hid := Matrix.PosDef.inv_pullbackGaugeForm_sub_eq_of_landau hg hQ'gR
    hR.isIdempotentElem.eq hR.isSelfAdjoint hQD rfl hT hS hN
  rw [show 𝔇 * (multiscaleOperatorOn univ L k Ω U Q' a)⁻¹ *
      multiscaleLandauProjection univ L k Ω U Q' a * 𝔇ᴴ =
        𝔇 * multiscaleLandauGauge univ L k Ω U Q' a by
    simp only [multiscaleLandauGauge, Matrix.mul_assoc]] at hid
  exact hid

/-- **The value of the constrained Green operator of the pulled form, at any colour field**: let `K`
be the constrained Green operator of `T = H + D R Dᴴ + Qᴴ w Q`, `P = D G' R` and `𝒲 = H P`. If
`‖K f‖ ≤ B₀`, and every solution of the Ward equation
`u = (Pᴴ f - 𝒲ᴴ K f) + (𝒲ᴴ P u - 𝒲ᴴ K 𝒲 u)` has `‖P u‖ + ‖K 𝒲 u‖ ≤ B₁`, then
`‖((1 - H_π Q) T_π⁻¹ - P Pᴴ) f‖ ≤ B₀ + B₁`. -/
theorem norm_pullbackGauge_constrainedGreen_mulVec_le (hgeom : IsMultiscaleGeometry L k Ω)
    (hsupp : ∀ c y, Q' c y ≠ 0 → layerCorner L k Ω y.1 = c.1)
    (hB : IsUnit (multiscaleOperatorOn univ L k Ω U Q' a))
    (hK : IsUnit (cornerGreenSq univ L k Ω U Q' a))
    (hQD : ∀ v, averageOn univ L k Ω Q' *ᵥ v = 0 → Q *ᵥ (𝔇 *ᵥ v) = 0)
    (hT : (H + 𝔉 + 𝔔).PosDef) (hS : IsUnit (Q * (H + 𝔉 + 𝔔)⁻¹ * Qᴴ).det) (hH : H.IsHermitian)
    (f : ((ι → ZMod n) × ι) × κ → ℂ) {B₀ B₁ : (ι → ZMod n) → ℝ} :
    let T₁ := multiscaleOneFormOperator univ L k Ω U Q' Q a +
      (H - ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
        covariantCurlMatrix (Pi.single · 1) U)).submatrix Subtype.val Subtype.val
    let Q₁ := Q.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)
    let Gt := (1 - constrainedMinimizer T₁⁻¹ Q₁ * Q₁) * T₁⁻¹
    let G' := (multiscaleOperator L k Ω U Q' a)⁻¹
    let R := multiscaleLandauProjection univ L k Ω U Q' a
    let D := torusDiffMatrix U
    (∀ (x : ι → ZMod n) (ν : ι), ‖euclideanField (fun b' ↦
      (Gt *ᵥ fun j : BondOn (univ : Finset (ι → ZMod n)) κ ↦ f j.1) ⟨b', Or.inl (mem_univ _)⟩)
        (x, ν)‖ ≤ B₀ x) →
    (∀ u : (ι → ZMod n) × κ → ℂ,
      u = ((fun w : (ι → ZMod n) × κ ↦
            (R *ᵥ fun y ↦ (G' *ᵥ (Dᴴ *ᵥ f)) y.1) ⟨w, mem_univ _⟩) -
          fun w : (ι → ZMod n) × κ ↦
            (R *ᵥ fun y ↦ (G' *ᵥ ((H * D)ᴴ *ᵥ fun l' ↦
              (Gt *ᵥ fun j : BondOn (univ : Finset (ι → ZMod n)) κ ↦ f j.1)
                ⟨l', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) +
        (fun w : (ι → ZMod n) × κ ↦
          (R *ᵥ fun y ↦ (G' *ᵥ ((H * D)ᴴ *ᵥ (D *ᵥ (G' *ᵥ fun q : (ι → ZMod n) × κ ↦
            (R *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)))) y.1) ⟨w, mem_univ _⟩ -
          (R *ᵥ fun y ↦ (G' *ᵥ ((H * D)ᴴ *ᵥ fun l' ↦
            (Gt *ᵥ fun j : BondOn (univ : Finset (ι → ZMod n)) κ ↦
              ((H * D) *ᵥ (G' *ᵥ fun q : (ι → ZMod n) × κ ↦
                (R *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1) ⟨l', Or.inl (mem_univ _)⟩)) y.1)
            ⟨w, mem_univ _⟩) →
      ∀ (x : ι → ZMod n) (ν : ι),
        ‖euclideanField (D *ᵥ (G' *ᵥ fun q : (ι → ZMod n) × κ ↦
            (R *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)) (x, ν)‖ +
          ‖euclideanField (fun l' ↦ (Gt *ᵥ fun j : BondOn (univ : Finset (ι → ZMod n)) κ ↦
              ((H * D) *ᵥ (G' *ᵥ fun q : (ι → ZMod n) × κ ↦
                (R *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1) ⟨l', Or.inl (mem_univ _)⟩)
            (x, ν)‖ ≤ B₁ x) →
    let P := 𝔇 * (multiscaleOperatorOn univ L k Ω U Q' a)⁻¹ * R
    let Tπ := 𝔖ᴴ * H * 𝔖 + 𝔉 + 𝔔
    ∀ (x : ι → ZMod n) (ν : ι),
      ‖euclideanField (((1 - constrainedMinimizer Tπ⁻¹ Q * Q) * Tπ⁻¹ - P * Pᴴ) *ᵥ f) (x, ν)‖ ≤
        B₀ x + B₁ x := by
  intro T₁ Q₁ Gt G' R D h₀ hW P Tπ x ν
  have hR := isStarProjection_multiscaleLandauProjection' (L := L) (k := k) (Ω := Ω) univ U Q' a
  obtain ⟨⟨N, hN⟩, hid⟩ := exists_pullbackGauge_constrainedGreen_eq hgeom hsupp hB hK hQD hT hS
  have h6 := submatrix_constrainedGreen_multiscaleOneFormOperator_add_eq (Ω := Ω) U Q' Q a H
    fun _ ↦ 1
  exact norm_euclideanField_mulVec_le_add_of_greenCorrection
    (multiscaleLandauProjection univ L k Ω U Q' a) (multiscaleOperatorOn univ L k Ω U Q' a) N
    (multiscaleOperator L k Ω U Q' a) H _ _ (torusDiffMatrix U) _ _ Q Gt hR.isSelfAdjoint
    hR.isIdempotentElem isHermitian_multiscaleOperator hH rfl rfl rfl h6.1 hN (hid N hN) f B₀ B₁ h₀
    hW x ν

end LatticeGauge.Multiscale
