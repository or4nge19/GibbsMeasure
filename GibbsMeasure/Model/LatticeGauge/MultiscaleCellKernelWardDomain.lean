/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleCellKernelWard
public import GibbsMeasure.Model.LatticeGauge.MultiscaleCellAverageDirichlet

/-!
# Rows on a domain from rows on the torus

For a cell kernel `Q'` with onto corner entries and a domain `S ⊇ Ω₁`, the zero extension of a
gauge function of `S` is a gauge function of the torus. Rows `Q` with `Q (D λ) = 0` whenever
`Q' λ = 0` on the torus therefore satisfy `Q D G' R = 0` on `S`, and rows in `IsLevelBondRows`
with that kernel form restrict to rows in `IsLevelBondRowsOn S` (T. Bałaban, CMP 99 (1985), 389,
(3.115) on `Ω₀ = S`).

* `isUnit_cornerGreenSq_cellKernelMatrix`: `Q' G'² Q'*` on `S` is invertible whenever `G'` is;
* `mul_torusDiffMatrix_mul_inv_mul_landau_eq_zero_of_mulVec_of_supp`: `ward` on `S` from the
  kernel form on the fields vanishing off `S` (`…_of_mulVec_of_subset`: on all fields);
* `IsLevelBondRows.isLevelBondRowsOn_submatrix`: the restriction of the rows to `S`.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
  {n : ℕ} [NeZero n] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

omit [NeZero n] in
/-- A bond of the levels meeting `S` meets every `T ⊇ S`. -/
theorem IsLevelBond.mono {S T : Finset (ι → ZMod n)} (hST : S ⊆ T) {j : ℕ} {y : ι → ZMod n}
    {μ : ι} (h : IsLevelBond S L k Ω j y μ) : IsLevelBond T L k Ω j y μ := by
  unfold IsLevelBond at h ⊢
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.imp (fun hy ↦ hST hy) fun hy ↦ hST hy⟩

/-- **`Q' G'² Q'*` on a domain is invertible for a cell kernel with onto corner entries** whenever
`G'` is: every corner row of `S` is reached through its corner entry alone. -/
theorem isUnit_cornerGreenSq_cellKernelMatrix (S : Finset (ι → ZMod n))
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {M : (ι → ZMod n) → (ι → ZMod n) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ} (a : ℝ)
    (hM : ∀ c, layerCorner L k Ω c = c → Function.Surjective (M c c))
    (hB : IsUnit (multiscaleOperatorOn S L k Ω U (cellKernelMatrix L k Ω M) a)) :
    IsUnit (cornerGreenSq S L k Ω U (cellKernelMatrix L k Ω M) a) := by
  refine isUnit_cornerGreenSq_of_surjective S hB fun t ↦ ?_
  let tc : (ι → ZMod n) → EuclideanSpace ℂ κ := fun c ↦ WithLp.toLp 2 fun h ↦
    if hc : layerCorner L k Ω c = c ∧ c ∈ S then t ⟨(c, h), hc⟩ else 0
  let s : (ι → ZMod n) → EuclideanSpace ℂ κ := fun c ↦
    if hc : layerCorner L k Ω c = c ∧ c ∈ S then Function.surjInv (hM c hc.1) (tc c) else 0
  have hsc (c : ι → ZMod n) (hc : layerCorner L k Ω c = c ∧ c ∈ S) :
      s c = Function.surjInv (hM c hc.1) (tc c) :=
    dite_eq_left hc
  have hsn (c : ι → ZMod n) (hc : ¬ (layerCorner L k Ω c = c ∧ c ∈ S)) : s c = 0 :=
    dite_eq_right hc
  let w : (ι → ZMod n) × κ → ℂ := fun y ↦ s y.1 y.2
  have hext : Function.extend (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → _)
      (fun y ↦ w y.1) 0 = w := by
    funext y
    by_cases hy : y.1 ∈ S
    · exact Subtype.val_injective.extend_apply (fun y ↦ w y.1) 0 ⟨y, hy⟩
    · rw [Function.extend_apply' _ _ _ fun ⟨z, hz⟩ ↦ hy (hz ▸ z.2), Pi.zero_apply]
      simp [w, hsn y.1 fun h ↦ hy h.2]
  refine ⟨fun y ↦ w y.1, funext fun r ↦ ?_⟩
  obtain ⟨⟨c, h⟩, hc₀, hcS⟩ := r
  have hc : layerCorner L k Ω c = c := hc₀
  have hav : (averageOn S L k Ω (cellKernelMatrix L k Ω M) *ᵥ fun y ↦ w y.1)
      ⟨(c, h), hc₀, hcS⟩ = (cellKernelMatrix L k Ω M *ᵥ w) (c, h) := by
    rw [averageOn, submatrix_mulVec_eq_mulVec_extend Subtype.val_injective, hext]
  rw [hav, cellKernelMatrix_mulVec, Finset.sum_eq_single c]
  · have hw : euclideanField w c = s c := rfl
    rw [hw, hsc c ⟨hc, hcS⟩, Function.surjInv_eq (hM c hc)]
    exact dite_eq_left ⟨hc, hcS⟩
  · intro x hx hxc
    have hx' : layerCorner L k Ω x = c := (mem_filter.1 hx).2
    have hnc : ¬ (layerCorner L k Ω x = x ∧ x ∈ S) := fun h' ↦ hxc (h'.1.symm.trans hx')
    have hw : euclideanField w x = 0 := hsn x hnc
    rw [hw, map_zero]
  · intro hc'
    exact (hc' (mem_filter.2 ⟨mem_univ _, hc⟩)).elim

/-- **`Q D G' R = 0` on a domain from the kernel form on the fields of the domain**: for a cell
kernel `Q'` with onto corner entries and a domain `S ⊇ Ω₁`, rows `Q` with `Q (D λ) = 0` whenever
`λ` vanishes off `S` and `Q' λ = 0` annihilate `D G' R` on `S` (the zero extension of a gauge
function of `S` is one of the torus, and `D` of it vanishes off the links meeting `S`). -/
theorem mul_torusDiffMatrix_mul_inv_mul_landau_eq_zero_of_mulVec_of_supp {ρ : Type*}
    (hgeom : IsMultiscaleGeometry L k Ω) {S : Finset (ι → ZMod n)} (hS : Ω 1 ⊆ S)
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {M : (ι → ZMod n) → (ι → ZMod n) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ} (a : ℝ)
    (hM : ∀ c, layerCorner L k Ω c = c → Function.Surjective (M c c))
    (Q : Matrix ρ (((ι → ZMod n) × ι) × κ) ℂ)
    (hQ : ∀ v : (ι → ZMod n) × κ → ℂ, (∀ x, x.1 ∉ S → v x = 0) →
      cellKernelMatrix L k Ω M *ᵥ v = 0 → Q *ᵥ (torusDiffMatrix U *ᵥ v) = 0) :
    Q.submatrix id (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ) *
      (torusDiffMatrix U).submatrix (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ) *
      (multiscaleOperatorOn S L k Ω U (cellKernelMatrix L k Ω M) a)⁻¹ *
        multiscaleLandauProjection S L k Ω U (cellKernelMatrix L k Ω M) a = 0 := by
  by_cases hB : IsUnit (multiscaleOperatorOn S L k Ω U (cellKernelMatrix L k Ω M) a)
  swap
  · rw [Matrix.nonsing_inv_apply_not_isUnit _ fun h ↦ hB ((isUnit_iff_isUnit_det _).2 h),
      Matrix.mul_zero, Matrix.zero_mul]
  have h0 := averageOn_mul_inv_multiscaleOperatorOn_mul_multiscaleLandauProjection S U
    (cellKernelMatrix L k Ω M) a (isUnit_cornerGreenSq_cellKernelMatrix S U a hM hB)
  refine Matrix.ext_iff_mulVec.2 fun w ↦ ?_
  have hy0 : averageOn S L k Ω (cellKernelMatrix L k Ω M) *ᵥ
      ((multiscaleOperatorOn S L k Ω U (cellKernelMatrix L k Ω M) a)⁻¹ *ᵥ
        (multiscaleLandauProjection S L k Ω U (cellKernelMatrix L k Ω M) a *ᵥ w)) = 0 := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h0, Matrix.zero_mulVec]
  rw [Matrix.zero_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec]
  generalize (multiscaleOperatorOn S L k Ω U (cellKernelMatrix L k Ω M) a)⁻¹ *ᵥ
    (multiscaleLandauProjection S L k Ω U (cellKernelMatrix L k Ω M) a *ᵥ w) = y at hy0 ⊢
  have hv : cellKernelMatrix L k Ω M *ᵥ Function.extend Subtype.val y 0 = 0 :=
    (averageOn_univ_mulVec_eq_zero_iff hgeom (Q := cellKernelMatrix L k Ω M)
      (fun _ _ h ↦ cellKernelMatrix_apply_ne_zero h) (Function.extend Subtype.val y 0)).1
      ((averageOn_mulVec_extend_eq_zero_iff_of_supp hgeom hS (Q := cellKernelMatrix L k Ω M)
        (fun _ _ h ↦ cellKernelMatrix_apply_ne_zero h) y).2 hy0)
  have hD : (torusDiffMatrix U).submatrix (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)
      (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ) *ᵥ y =
      fun b ↦ (torusDiffMatrix U *ᵥ Function.extend Subtype.val y 0) b.1 :=
    funext fun b ↦ congrFun
      (submatrix_id_mulVec_eq_mulVec_extend Subtype.val_injective (torusDiffMatrix U) y) b.1
  have hext : Function.extend (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)
      (fun b ↦ (torusDiffMatrix U *ᵥ Function.extend Subtype.val y 0) b.1) 0 =
      torusDiffMatrix U *ᵥ Function.extend Subtype.val y 0 := by
    funext b
    by_cases hb : b.1.1 ∈ S ∨ b.1.1 + Pi.single b.1.2 1 ∈ S
    · exact Subtype.val_injective.extend_apply
        (fun b : BondOn S κ ↦ (torusDiffMatrix U *ᵥ Function.extend Subtype.val y 0) b.1) 0
        ⟨b, hb⟩
    · rw [Function.extend_apply' _ _ _ fun ⟨z, hz⟩ ↦ hb (hz ▸ z.2), Pi.zero_apply]
      simp only [mulVec, dotProduct]
      refine (Finset.sum_eq_zero fun x _ ↦ ?_).symm
      by_cases hx : x.1 ∈ S
      · rw [torusDiffMatrix_apply_eq_zero U (fun h ↦ hb (Or.inl (h ▸ hx)))
          (fun h ↦ hb (Or.inr (h ▸ hx))), zero_mul]
      · rw [Function.extend_apply' _ _ _ fun ⟨z, hz⟩ ↦ hx (hz ▸ z.2), Pi.zero_apply, mul_zero]
  rw [hD, submatrix_id_mulVec_eq_mulVec_extend Subtype.val_injective, hext]
  exact hQ _ (fun x hx ↦ by
    rw [Function.extend_apply' _ _ _ fun ⟨z, hz⟩ ↦ hx (hz ▸ z.2), Pi.zero_apply]) hv

/-- **`Q D G' R = 0` on a domain from the kernel form on the torus**: for a cell kernel `Q'` with
onto corner entries and a domain `S ⊇ Ω₁`, rows `Q` with `Q (D λ) = 0` whenever `Q' λ = 0` on the
torus annihilate `D G' R` on `S` (the zero extension of a gauge function of `S` is one of the
torus, and `D` of it vanishes off the links meeting `S`). -/
theorem mul_torusDiffMatrix_mul_inv_mul_landau_eq_zero_of_mulVec_of_subset {ρ : Type*}
    (hgeom : IsMultiscaleGeometry L k Ω) {S : Finset (ι → ZMod n)} (hS : Ω 1 ⊆ S)
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {M : (ι → ZMod n) → (ι → ZMod n) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ} (a : ℝ)
    (hM : ∀ c, layerCorner L k Ω c = c → Function.Surjective (M c c))
    (Q : Matrix ρ (((ι → ZMod n) × ι) × κ) ℂ)
    (hQ : ∀ v : (ι → ZMod n) × κ → ℂ, cellKernelMatrix L k Ω M *ᵥ v = 0 →
      Q *ᵥ (torusDiffMatrix U *ᵥ v) = 0) :
    Q.submatrix id (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ) *
      (torusDiffMatrix U).submatrix (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ) *
      (multiscaleOperatorOn S L k Ω U (cellKernelMatrix L k Ω M) a)⁻¹ *
        multiscaleLandauProjection S L k Ω U (cellKernelMatrix L k Ω M) a = 0 :=
  mul_torusDiffMatrix_mul_inv_mul_landau_eq_zero_of_mulVec_of_supp hgeom hS U a hM Q
    fun v _ hv ↦ hQ v hv

/-- **Rows of the torus restricted to a domain**: rows in the class on the torus at a cell kernel
`Q'` with onto corner entries, with `Q (D λ) = 0` whenever `Q' λ = 0` on the torus, restrict to
rows in the class on every domain `S ⊇ Ω₁`, at the same constants. -/
theorem IsLevelBondRows.isLevelBondRowsOn_submatrix (hgeom : IsMultiscaleGeometry L k Ω)
    {S : Finset (ι → ZMod n)} (hS : Ω 1 ⊆ S) {o : List ι}
    {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {M : (ι → ZMod n) → (ι → ZMod n) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ} {a : ℝ}
    {R : ℕ} {q KQ : ℝ}
    {Q : Matrix (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ}
    (h : IsLevelBondRows L k Ω o U (cellKernelMatrix L k Ω M) a R q KQ Q)
    (hM : ∀ c, layerCorner L k Ω c = c → Function.Surjective (M c c))
    (hQ : ∀ v : (ι → ZMod n) × κ → ℂ, cellKernelMatrix L k Ω M *ᵥ v = 0 →
      Q *ᵥ (torusDiffMatrix U *ᵥ v) = 0) :
    IsLevelBondRowsOn S L k Ω o U (cellKernelMatrix L k Ω M) a R q KQ
      (Q.submatrix (fun r : LevelBond S L k Ω × κ ↦
        ((⟨r.1.1, r.1.2.mono (subset_univ S)⟩ : LevelBond (univ : Finset (ι → ZMod n)) L k Ω),
          r.2)) id) := by
  refine ⟨fun c x hx ↦ h.read ⟨c.1, c.2.mono (subset_univ S)⟩ x hx,
    fun c ↦ (h.near ⟨c.1, c.2.mono (subset_univ S)⟩).imp fun Wc hW v ↦ ?_,
    fun c x ↦ h.entry ⟨c.1, c.2.mono (subset_univ S)⟩ x,
    mul_torusDiffMatrix_mul_inv_mul_landau_eq_zero_of_mulVec_of_subset hgeom hS U a hM _
      fun v hv ↦ funext fun r ↦ congrFun (hQ v hv) (⟨r.1.1, r.1.2.mono (subset_univ S)⟩, r.2)⟩
  have hv := hW v
  simp only [levelLineSumMatrix_mulVec] at hv ⊢
  exact hv

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.IsLevelBond.mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.IsLevelBond.mono

/-- info:
'LatticeGauge.Multiscale.isUnit_cornerGreenSq_cellKernelMatrix' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.isUnit_cornerGreenSq_cellKernelMatrix

/-- info:
'LatticeGauge.Multiscale.mul_torusDiffMatrix_mul_inv_mul_landau_eq_zero_of_mulVec_of_subset'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.mul_torusDiffMatrix_mul_inv_mul_landau_eq_zero_of_mulVec_of_subset

/-- info:
'LatticeGauge.Multiscale.IsLevelBondRows.isLevelBondRowsOn_submatrix' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.IsLevelBondRows.isLevelBondRowsOn_submatrix

/-- info:
'LatticeGauge.Multiscale.mul_torusDiffMatrix_mul_inv_mul_landau_eq_zero_of_mulVec_of_supp' depends
on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.mul_torusDiffMatrix_mul_inv_mul_landau_eq_zero_of_mulVec_of_supp
