/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleLevelBondRows

/-!
# `Q D G' R = 0` from the kernel form, for cell kernels

For a cell kernel whose corner entries are onto, the averaging of the cells is onto, so the
coarse operator `Q' G'² Q'*` is invertible as soon as `G'` is
(`isUnit_cornerGreenSq_univ_cellKernelMatrix`) and then `Q' G' R = 0` for the Landau projection
`R`. Rows `Q` with `Q (D λ) = 0` whenever `Q' λ = 0` therefore satisfy `Q D G' R = 0`
(`mul_torusDiffMatrix_mul_inv_mul_landau_eq_zero_of_mulVec`), the field `ward` of
`IsLevelBondRows` (T. Bałaban, CMP 99 (1985), 389, (3.115)); where `G'` is singular its inverse is
`0` and the product vanishes.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
  {n : ℕ} [NeZero n] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- **`Q' G'² Q'*` is invertible for a cell kernel with onto corner entries** whenever `G'` is
(on the torus): every corner row is reached through its corner entry alone, so the averaging of
the cells is onto. -/
theorem isUnit_cornerGreenSq_univ_cellKernelMatrix
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {M : (ι → ZMod n) → (ι → ZMod n) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ} (a : ℝ)
    (hM : ∀ c, layerCorner L k Ω c = c → Function.Surjective (M c c))
    (hB : IsUnit (multiscaleOperatorOn univ L k Ω U (cellKernelMatrix L k Ω M) a)) :
    IsUnit (cornerGreenSq univ L k Ω U (cellKernelMatrix L k Ω M) a) := by
  refine isUnit_cornerGreenSq_of_surjective univ hB fun t ↦ ?_
  let tc : (ι → ZMod n) → EuclideanSpace ℂ κ := fun c ↦ WithLp.toLp 2 fun h ↦
    if hc : layerCorner L k Ω c = c then t ⟨(c, h), hc, mem_univ _⟩ else 0
  let s : (ι → ZMod n) → EuclideanSpace ℂ κ := fun c ↦
    if hc : layerCorner L k Ω c = c then Function.surjInv (hM c hc) (tc c) else 0
  have hsc (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) :
      s c = Function.surjInv (hM c hc) (tc c) :=
    dite_eq_left hc
  have hsn (c : ι → ZMod n) (hc : layerCorner L k Ω c ≠ c) : s c = 0 :=
    dite_eq_right hc
  let w : (ι → ZMod n) × κ → ℂ := fun y ↦ s y.1 y.2
  refine ⟨fun y ↦ w y.1, funext fun r ↦ ?_⟩
  obtain ⟨⟨c, h⟩, hc₀, hcu⟩ := r
  have hc : layerCorner L k Ω c = c := hc₀
  have hav : (averageOn univ L k Ω (cellKernelMatrix L k Ω M) *ᵥ fun y ↦ w y.1)
      ⟨(c, h), hc₀, hcu⟩ = (cellKernelMatrix L k Ω M *ᵥ w) (c, h) := by
    simp only [averageOn, mulVec, dotProduct, submatrix_apply]
    exact Fintype.sum_equiv
      (Equiv.subtypeUnivEquiv fun x : (ι → ZMod n) × κ ↦ mem_univ x.1) _ _ (fun _ ↦ rfl)
  rw [hav, cellKernelMatrix_mulVec, Finset.sum_eq_single c]
  · have hw : euclideanField w c = s c := rfl
    rw [hw, hsc c hc, Function.surjInv_eq (hM c hc)]
    exact dite_eq_left hc
  · intro x hx hxc
    have hx' : layerCorner L k Ω x = c := (mem_filter.1 hx).2
    have hnc : layerCorner L k Ω x ≠ x := fun h' ↦ hxc (h'.symm.trans hx')
    have hw : euclideanField w x = 0 := hsn x hnc
    rw [hw, map_zero]
  · intro hc'
    exact (hc' (mem_filter.2 ⟨mem_univ _, hc⟩)).elim

/-- **`Q D G' R = 0` from the kernel form** (the field `ward` of `IsLevelBondRows`): for a cell
kernel `Q'` with onto corner entries, rows `Q` with `Q (D λ) = 0` whenever `Q' λ = 0` annihilate
`D G' R`. -/
theorem mul_torusDiffMatrix_mul_inv_mul_landau_eq_zero_of_mulVec {R : Type*}
    (hgeom : IsMultiscaleGeometry L k Ω)
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {M : (ι → ZMod n) → (ι → ZMod n) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ} (a : ℝ)
    (hM : ∀ c, layerCorner L k Ω c = c → Function.Surjective (M c c))
    (Q : Matrix R (((ι → ZMod n) × ι) × κ) ℂ)
    (hQ : ∀ v : (ι → ZMod n) × κ → ℂ, cellKernelMatrix L k Ω M *ᵥ v = 0 →
      Q *ᵥ (torusDiffMatrix U *ᵥ v) = 0) :
    Q.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ →
        ((ι → ZMod n) × ι) × κ) *
      (torusDiffMatrix U).submatrix
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
          (ι → ZMod n) × κ) *
      (multiscaleOperatorOn univ L k Ω U (cellKernelMatrix L k Ω M) a)⁻¹ *
        multiscaleLandauProjection univ L k Ω U (cellKernelMatrix L k Ω M) a = 0 := by
  by_cases hB : IsUnit (multiscaleOperatorOn univ L k Ω U (cellKernelMatrix L k Ω M) a)
  swap
  · rw [Matrix.nonsing_inv_apply_not_isUnit _ fun h ↦ hB ((isUnit_iff_isUnit_det _).2 h),
      Matrix.mul_zero, Matrix.zero_mul]
  have h0 := averageOn_mul_inv_multiscaleOperatorOn_mul_multiscaleLandauProjection univ U
    (cellKernelMatrix L k Ω M) a (isUnit_cornerGreenSq_univ_cellKernelMatrix U a hM hB)
  rw [submatrix_bondOn_univ_mul_submatrix]
  refine Matrix.ext_iff_mulVec.2 fun w ↦ ?_
  have hy0 : averageOn univ L k Ω (cellKernelMatrix L k Ω M) *ᵥ
      ((multiscaleOperatorOn univ L k Ω U (cellKernelMatrix L k Ω M) a)⁻¹ *ᵥ
        (multiscaleLandauProjection univ L k Ω U (cellKernelMatrix L k Ω M) a *ᵥ w)) = 0 := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h0, Matrix.zero_mulVec]
  rw [Matrix.zero_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec]
  generalize (multiscaleOperatorOn univ L k Ω U (cellKernelMatrix L k Ω M) a)⁻¹ *ᵥ
    (multiscaleLandauProjection univ L k Ω U (cellKernelMatrix L k Ω M) a *ᵥ w) = y at hy0 ⊢
  have hv : cellKernelMatrix L k Ω M *ᵥ (fun x ↦ y ⟨x, mem_univ x.1⟩) = 0 :=
    (averageOn_univ_mulVec_eq_zero_iff hgeom (fun _ _ h ↦ cellKernelMatrix_apply_ne_zero h)
      (fun x ↦ y ⟨x, mem_univ x.1⟩)).1 hy0
  have hD : (torusDiffMatrix U).submatrix id
      (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
        (ι → ZMod n) × κ) *ᵥ y = torusDiffMatrix U *ᵥ (fun x ↦ y ⟨x, mem_univ x.1⟩) := by
    funext b
    simp only [mulVec, dotProduct, submatrix_apply, id]
    exact Fintype.sum_equiv
      (Equiv.subtypeUnivEquiv fun x : (ι → ZMod n) × κ ↦ mem_univ x.1) _ _ (fun _ ↦ rfl)
  rw [hD]
  exact hQ _ hv

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.isUnit_cornerGreenSq_univ_cellKernelMatrix' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.isUnit_cornerGreenSq_univ_cellKernelMatrix

/-- info:
'LatticeGauge.Multiscale.mul_torusDiffMatrix_mul_inv_mul_landau_eq_zero_of_mulVec' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.mul_torusDiffMatrix_mul_inv_mul_landau_eq_zero_of_mulVec
