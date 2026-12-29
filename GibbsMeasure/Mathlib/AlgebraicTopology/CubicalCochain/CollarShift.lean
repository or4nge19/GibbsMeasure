/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.CollarTranslate

/-!
# Re-basing the upper level of a slab: a translation of any height with a change of offset

A slab of step `v` from the level `o` (at the base point) to the level `o'` (read at the base point
plus `v`) has its upper level at the height `h v + o'`. The same level is the level
`o'' = o' + h u` read at the base point plus `v - u`, for every `u`: the translation by `u` carries
the collar cells and the cut cells of the level `o'` onto those of `o''`
(`cellTranslate_mem_collarCells_of_eq`, `cellTranslate_mem_cutCells_of_eq`), with their incidence
numbers (`cellIncidence_submatrix_cutCellShift`). The slab variables, the slab weight and the data
at the cut cells of the upper level are the same in the two presentations, the upper collar
variables read through this translation (`collarShift`, measure preserving):

* `assembleCells_shift`, `slabAssemble_shift`: the assembled slab variables;
* `slabWeight_shift`: the slab weight, for a collar split invariant under `u`;
* `cutLower_shift`: the data of the slab at the cells cut by its upper level.

`CollarTranslate` is the case `h u = 0`, `o'' = o'` (a translation along the mirrors). Here `h u`
is arbitrary: this is the change of offset of a level ([LP1] `eq:slab-operator-rules`, the
translation of the mirror data, for levels presented at different base points).

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex`), §4.2,
  `eq:slab-operator-rules`; archived `QED3/OLD/…/LPM1.tex` (e9825ce) `prop:unequal-slabs`, proof
  L4297–4299.
-/

@[expose] public section

open MeasureTheory

namespace CubicalCochain

open CubicalCell

variable {X ι : Type*} [AddCommGroup X] {h : X →+ ℤ} {e : ι → X} [Fintype ι]
  {hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite} {δ : ℤ} {w : X}

omit [Fintype ι] in
/-- **A translation by `w` carries the collar of the level `o` onto that of `o' = o + h w`.** -/
theorem cellTranslate_mem_collarCells_of_eq [Finite ι] {o o' : ℤ} (ho : o' = o + h w) {n : ℕ}
    (c : CubicalCell X ι n) :
    cellTranslate w c ∈ collarCells e hfin δ o' n ↔ c ∈ collarCells e hfin δ o n := by
  rw [ho, mem_collarCells, mem_collarCells]
  exact cellTranslate_mem_collar_iff w c

/-- The inverse shift: `o = o' + h (-w)` when `o' = o + h w`. -/
theorem eq_add_neg_of_eq_add {o o' : ℤ} (ho : o' = o + h w) : o = o' + h (-w) := by
  rw [ho, map_neg]
  ring

variable (e hfin δ) in
/-- **The translation of the collar cells of the level `o` onto those of `o' = o + h w`.** -/
def collarCellShift {o o' : ℤ} (ho : o' = o + h w) (n : ℕ) :
    collarCells e hfin δ o n ≃ collarCells e hfin δ o' n where
  toFun c := ⟨cellTranslate w c.1, (cellTranslate_mem_collarCells_of_eq ho c.1).2 c.2⟩
  invFun c := ⟨cellTranslate (-w) c.1,
    (cellTranslate_mem_collarCells_of_eq (eq_add_neg_of_eq_add ho) c.1).2 c.2⟩
  left_inv c := Subtype.ext (cellTranslate_neg_cellTranslate w c.1)
  right_inv c := Subtype.ext (cellTranslate_cellTranslate_neg w c.1)

theorem coe_collarCellShift {o o' : ℤ} (ho : o' = o + h w) {n : ℕ}
    (c : collarCells e hfin δ o n) :
    (collarCellShift e hfin δ ho n c : CubicalCell X ι n) = cellTranslate w c.1 :=
  rfl

theorem coe_collarCellShift_symm {o o' : ℤ} (ho : o' = o + h w) {n : ℕ}
    (c : collarCells e hfin δ o' n) :
    ((collarCellShift e hfin δ ho n).symm c : CubicalCell X ι n) = cellTranslate (-w) c.1 :=
  rfl

variable (e hfin δ) (M₁ M₂ : Type*) [MeasurableSpace M₁] [MeasurableSpace M₂] (k : ℕ) in
/-- **The collar variables of the level `o` as those of `o' = o + h w`**:
`x ↦ x ∘ τ_{-w}`. -/
def collarShift {o o' : ℤ} (ho : o' = o + h w) :
    CollarCellVar e hfin δ M₁ M₂ k o ≃ᵐ CollarCellVar e hfin δ M₁ M₂ k o' :=
  (MeasurableEquiv.arrowCongr' (collarCellShift e hfin δ ho k)
    (MeasurableEquiv.refl M₁)).prodCongr
    (MeasurableEquiv.arrowCongr' (collarCellShift e hfin δ ho (k + 1))
      (MeasurableEquiv.refl M₂))

variable {M₁ M₂ : Type*} [MeasurableSpace M₁] [MeasurableSpace M₂] {k : ℕ}

theorem collarShift_apply {o o' : ℤ} (ho : o' = o + h w) (x : CollarCellVar e hfin δ M₁ M₂ k o) :
    collarShift e hfin δ M₁ M₂ k ho x =
      (x.1 ∘ (collarCellShift e hfin δ ho k).symm,
        x.2 ∘ (collarCellShift e hfin δ ho (k + 1)).symm) :=
  rfl

/-- **The shift of the collar variables carries the collar measure of `o` to that of `o'`.** -/
theorem measurePreserving_collarShift (μ₁ : Measure M₁) (μ₂ : Measure M₂) [SigmaFinite μ₁]
    [SigmaFinite μ₂] {o o' : ℤ} (ho : o' = o + h w) :
    MeasurePreserving (collarShift e hfin δ M₁ M₂ k ho)
      (collarMeasure e hfin δ k μ₁ μ₂ o) (collarMeasure e hfin δ k μ₁ μ₂ o') :=
  (measurePreserving_arrowCongr' _ _ _ _ fun _ ↦ MeasurePreserving.id μ₁).prod
    (measurePreserving_arrowCongr' _ _ _ _ fun _ ↦ MeasurePreserving.id μ₂)

/-- **The upper collar of a slab re-based**, on one degree: the slab of step `v` with the upper
level `o'` reads its upper collar as the slab of step `v - u` with the upper level `o'' = o' + h u`
reads the shifted collar. -/
theorem assembleCells_shift {M : Type*} [Zero M] (v u : X) (o o' o'' H : ℤ)
    (ho : o'' = o' + h u) {n : ℕ} (x : collarCells e hfin δ o n → M)
    (y : interiorCells e hfin δ o H n → M) (x' : collarCells e hfin δ o' n → M) :
    assembleCells e hfin δ v o o' H x y x' =
      assembleCells e hfin δ (v - u) o o'' H x y
        (x' ∘ (collarCellShift e hfin δ ho n).symm) := by
  classical
  funext c
  have hc : cellTranslate (-v) c.1 = cellTranslate (-u) (cellTranslate (-(v - u)) c.1) := by
    rw [cellTranslate_cellTranslate]
    congr 1
    abel
  have hiff : cellTranslate (-v) c.1 ∈ collarCells e hfin δ o' n ↔
      cellTranslate (-(v - u)) c.1 ∈ collarCells e hfin δ o'' n := by
    rw [hc]
    exact cellTranslate_mem_collarCells_of_eq (eq_add_neg_of_eq_add ho) _
  simp only [assembleCells]
  by_cases h0 : c.1 ∈ collarCells e hfin δ o n
  · simp only [h0, dite_true]
  · simp only [h0, dite_false]
    by_cases h1 : cellTranslate (-v) c.1 ∈ collarCells e hfin δ o' n
    · rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true (hiff.1 h1)),
        Function.comp_apply]
      exact congrArg x' (Subtype.ext hc)
    · rw [dite_eq_right_of_eq_false (eq_false h1),
        dite_eq_right_of_eq_false (eq_false fun h' ↦ h1 (hiff.2 h'))]

/-- **The variables of a slab re-based at its upper level** (`assembleCells_shift`). -/
theorem slabAssemble_shift [Zero M₁] [Zero M₂] (v u : X) (o o' o'' H : ℤ)
    (ho : o'' = o' + h u) (x : CollarCellVar e hfin δ M₁ M₂ k o)
    (y : InteriorCellVar e hfin δ M₁ M₂ k o H) (x' : CollarCellVar e hfin δ M₁ M₂ k o') :
    slabAssemble e hfin δ v o o' H x y x' =
      slabAssemble e hfin δ (v - u) o o'' H x y (collarShift e hfin δ M₁ M₂ k ho x') := by
  rw [slabAssemble, slabAssemble, assembleCells_shift v u o o' o'' H ho,
    assembleCells_shift v u o o' o'' H ho]
  rfl

/-- **The weight of a slab re-based at its upper level** is unchanged, for a collar split
invariant under the translation by `u`. -/
theorem slabWeight_shift [LinearOrder ι] (r : ℝ) (θ : CubicalCell X ι (k + 1) → ℝ) {u : X}
    (hθ : ∀ c, θ (cellTranslate u c) = θ c) (v : X) {o' o'' : ℤ} (ho : o'' = o' + h u)
    {o H : ℤ} (D : SlabCellVar e hfin δ ℝ ℤ k o H) :
    slabWeight e hfin δ r θ v o' D = slabWeight e hfin δ r θ (v - u) o'' D := by
  have hC : (∏ c ∈ collarCells e hfin δ o' (k + 1),
      Real.exp (-((1 / 2 - θ c) * slabField e hfin δ r D (cellTranslate v c) ^ 2))) =
      ∏ c ∈ collarCells e hfin δ o'' (k + 1),
        Real.exp (-((1 / 2 - θ c) * slabField e hfin δ r D (cellTranslate (v - u) c) ^ 2)) := by
    refine Finset.prod_nbij' (fun c ↦ cellTranslate u c) (fun c ↦ cellTranslate (-u) c)
      (fun c hc ↦ (cellTranslate_mem_collarCells_of_eq ho c).2 hc)
      (fun c hc ↦ (cellTranslate_mem_collarCells_of_eq (eq_add_neg_of_eq_add ho) c).2 hc)
      (fun c _ ↦ cellTranslate_neg_cellTranslate u c)
      (fun c _ ↦ cellTranslate_cellTranslate_neg u c) fun c _ ↦ ?_
    rw [hθ, cellTranslate_cellTranslate, add_sub_cancel]
  simp only [slabWeight, hC]

/-! ### The cells cut by the upper level -/

omit [Fintype ι] in
/-- **A translation by `w` carries the cells cut by the level `o` onto those cut by
`o' = o + h w`.** -/
theorem cellTranslate_mem_cutCells_of_eq [Finite ι] {o o' : ℤ} (ho : o' = o + h w) {n : ℕ}
    (c : CubicalCell X ι n) :
    cellTranslate w c ∈ cutCells e hfin o' n ↔ c ∈ cutCells e hfin o n := by
  have hc := cellTranslate_mem_collar_iff (h := h) (e := e) (a := o) (δ := 1) w c
  rw [ho, mem_cutCells, mem_cutCells, hc, cellTranslate, heightMin_translate,
    heightMax_translate]
  simp only [add_lt_add_iff_right]

variable (e hfin) in
/-- **The translation of the cells cut by the level `o` onto those cut by `o' = o + h w`.** -/
def cutCellShift {o o' : ℤ} (ho : o' = o + h w) (n : ℕ) :
    cutCells e hfin o n ≃ cutCells e hfin o' n where
  toFun c := ⟨cellTranslate w c.1, (cellTranslate_mem_cutCells_of_eq ho c.1).2 c.2⟩
  invFun c := ⟨cellTranslate (-w) c.1,
    (cellTranslate_mem_cutCells_of_eq (eq_add_neg_of_eq_add ho) c.1).2 c.2⟩
  left_inv c := Subtype.ext (cellTranslate_neg_cellTranslate w c.1)
  right_inv c := Subtype.ext (cellTranslate_cellTranslate_neg w c.1)

theorem coe_cutCellShift {o o' : ℤ} (ho : o' = o + h w) {n : ℕ} (c : cutCells e hfin o n) :
    (cutCellShift e hfin ho n c : CubicalCell X ι n) = cellTranslate w c.1 :=
  rfl

variable [LinearOrder ι] [DecidableEq X]

/-- **The incidence matrix of the cells cut by a level is carried to that of the shifted level**
(`coboundary_single_cellTranslate`). -/
theorem cellIncidence_submatrix_cutCellShift {o o' : ℤ} (ho : o' = o + h w) {n : ℕ} :
    (cellIncidence e (Subtype.val : cutCells e hfin o' (n + 1) → CubicalCell X ι (n + 1))
        (Subtype.val : cutCells e hfin o' n → CubicalCell X ι n)).submatrix
          (cutCellShift e hfin ho (n + 1)) (cutCellShift e hfin ho n) =
      cellIncidence e Subtype.val Subtype.val := by
  ext σ b
  exact coboundary_single_cellTranslate w b.1 σ.1

omit [DecidableEq X] in
/-- **The data of a slab at the cells cut by its upper level, re-based**: with the step `v` and
the upper level `o'` they are those with the step `v - u` and the upper level `o'' = o' + h u`
at the shifted cut cells. -/
theorem cutLower_shift {R : Type*} [CommRing R] (v u : X) {o' o'' : ℤ} (ho : o'' = o' + h u)
    {o H : ℤ} {n : ℕ} (x : slabWindowCells e hfin 0 o H n → R) :
    cutLower e hfin v o' x = cutLower e hfin (v - u) o'' x ∘ cutCellShift e hfin ho (n + 1) := by
  funext σ
  change -coboundary e n (extendCells _ x) (cellTranslate v σ.1) =
    -coboundary e n (extendCells _ x) (cellTranslate (v - u) (cellTranslate u σ.1))
  rw [cellTranslate_cellTranslate, add_sub_cancel]

end CubicalCochain
