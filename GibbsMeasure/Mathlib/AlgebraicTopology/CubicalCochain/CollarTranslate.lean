/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.ChainTraceSigmaReflection
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.CutBlocks

/-!
# Translating the step of a slab by a vector of height zero

A slab of a chain reads its upper collar through the translation by its step `v`. Adding to the
step a vector `w` of height `0` (a translation along the mirrors, the shear of the closing slab of
a twisted torus) reads the same upper collar through the translation of the collar cells by `-w`
(`slabAssemble_add_step`), a measure-preserving relabeling of the collar variables
(`collarTranslate`, `measurePreserving_collarTranslate`). On the collars of all classes, the
kernel of a slab with the step `v + w` is the kernel with the step `v` read through this
relabeling of the upper collar (`sigmaSlabKernel_add_step`); the weight of the slab does not
change for a collar split invariant under the translation (`slabWeight_add_step`).

The cells cut by a level are preserved by the translation as well (`cutCellTranslate`), with
their incidence numbers (`cellIncidence_submatrix_cutCellTranslate`), and the data of a slab with
the step `v + w` at the cells cut by its upper level are those with the step `v` at the
translated cut cells (`cutLower_add_step`).

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex`), §4.2,
  `eq:slab-operator-rules` (the translations `V_v`).
-/

@[expose] public section

open MeasureTheory

namespace CubicalCochain

open CubicalCell

variable {X ι : Type*} [AddCommGroup X] {h : X →+ ℤ} {e : ι → X} [Fintype ι]
  {hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite} {δ : ℤ} {w : X} (hw : h w = 0)

omit [Fintype ι] in
include hw in
/-- **A translation of height `0` preserves the collars.** -/
theorem cellTranslate_mem_collarCells_iff [Finite ι] {o : ℤ} {n : ℕ} (c : CubicalCell X ι n) :
    cellTranslate w c ∈ collarCells e hfin δ o n ↔ c ∈ collarCells e hfin δ o n := by
  have := cellTranslate_mem_collar_iff (h := h) (e := e) (a := o) (δ := δ) w c
  rw [hw, add_zero] at this
  rw [mem_collarCells, mem_collarCells, this]

include hw in
theorem map_neg_eq_zero_of_eq_zero : h (-w) = 0 := by
  rw [map_neg, hw, neg_zero]

variable (e hfin δ) in
/-- **The translation of the collar cells by a vector of height `0`.** -/
def collarCellTranslate (o : ℤ) (n : ℕ) :
    collarCells e hfin δ o n ≃ collarCells e hfin δ o n where
  toFun c := ⟨cellTranslate w c.1, (cellTranslate_mem_collarCells_iff hw c.1).2 c.2⟩
  invFun c := ⟨cellTranslate (-w) c.1,
    (cellTranslate_mem_collarCells_iff (map_neg_eq_zero_of_eq_zero hw) c.1).2 c.2⟩
  left_inv c := Subtype.ext (cellTranslate_neg_cellTranslate w c.1)
  right_inv c := Subtype.ext (cellTranslate_cellTranslate_neg w c.1)

variable (e hfin δ) (M₁ M₂ : Type*) [MeasurableSpace M₁] [MeasurableSpace M₂] (k : ℕ) in
/-- **The collar variables read through the translation of the cells by `-w`**:
`x ↦ x ∘ τ_{-w}`. -/
def collarTranslate (o : ℤ) :
    CollarCellVar e hfin δ M₁ M₂ k o ≃ᵐ CollarCellVar e hfin δ M₁ M₂ k o :=
  (MeasurableEquiv.arrowCongr' (collarCellTranslate e hfin δ hw o k)
    (MeasurableEquiv.refl M₁)).prodCongr
    (MeasurableEquiv.arrowCongr' (collarCellTranslate e hfin δ hw o (k + 1))
      (MeasurableEquiv.refl M₂))

variable {M₁ M₂ : Type*} [MeasurableSpace M₁] [MeasurableSpace M₂] {k : ℕ}

theorem collarTranslate_apply (o : ℤ) (x : CollarCellVar e hfin δ M₁ M₂ k o) :
    collarTranslate e hfin δ hw M₁ M₂ k o x =
      (x.1 ∘ (collarCellTranslate e hfin δ hw o k).symm,
        x.2 ∘ (collarCellTranslate e hfin δ hw o (k + 1)).symm) :=
  rfl

/-- **The translation by `0` fixes the collar cells.** -/
theorem collarCellTranslate_zero (o : ℤ) (n : ℕ) :
    collarCellTranslate e hfin δ (map_zero h) o n = Equiv.refl _ :=
  Equiv.ext fun c ↦ Subtype.ext (cellTranslate_zero c.1)

/-- **The translation by `0` fixes the collar variables.** -/
theorem collarTranslate_zero_apply (o : ℤ) (x : CollarCellVar e hfin δ M₁ M₂ k o) :
    collarTranslate e hfin δ (map_zero h) M₁ M₂ k o x = x := by
  rw [collarTranslate_apply, collarCellTranslate_zero, collarCellTranslate_zero]
  rfl

/-- **The translation of the collar variables preserves the collar measure.** -/
theorem measurePreserving_collarTranslate (μ₁ : Measure M₁) (μ₂ : Measure M₂) [SigmaFinite μ₁]
    [SigmaFinite μ₂] (o : ℤ) :
    MeasurePreserving (collarTranslate e hfin δ hw M₁ M₂ k o)
      (collarMeasure e hfin δ k μ₁ μ₂ o) (collarMeasure e hfin δ k μ₁ μ₂ o) :=
  (measurePreserving_arrowCongr' _ _ _ _ fun _ ↦ MeasurePreserving.id μ₁).prod
    (measurePreserving_arrowCongr' _ _ _ _ fun _ ↦ MeasurePreserving.id μ₂)

/-- **A slab with the step `v + w` reads its upper collar through the translation by `-w`**, on
one degree. -/
theorem assembleCells_add_step {M : Type*} [Zero M] (v : X) (o o' H : ℤ) {n : ℕ}
    (x : collarCells e hfin δ o n → M) (y : interiorCells e hfin δ o H n → M)
    (x' : collarCells e hfin δ o' n → M) :
    assembleCells e hfin δ (v + w) o o' H x y x' =
      assembleCells e hfin δ v o o' H x y (x' ∘ (collarCellTranslate e hfin δ hw o' n).symm) := by
  classical
  funext c
  have hc : cellTranslate (-(v + w)) c.1 = cellTranslate (-w) (cellTranslate (-v) c.1) := by
    rw [cellTranslate_cellTranslate, neg_add, add_comm]
  have hiff : cellTranslate (-(v + w)) c.1 ∈ collarCells e hfin δ o' n ↔
      cellTranslate (-v) c.1 ∈ collarCells e hfin δ o' n := by
    rw [hc]
    exact cellTranslate_mem_collarCells_iff (map_neg_eq_zero_of_eq_zero hw) _
  simp only [assembleCells]
  by_cases h0 : c.1 ∈ collarCells e hfin δ o n
  · simp only [h0, dite_true]
  · simp only [h0, dite_false]
    by_cases h1 : cellTranslate (-v) c.1 ∈ collarCells e hfin δ o' n
    · rw [dite_eq_left_of_eq_true (eq_true (hiff.2 h1)), dite_eq_left_of_eq_true (eq_true h1),
        Function.comp_apply]
      exact congrArg x' (Subtype.ext hc)
    · rw [dite_eq_right_of_eq_false (eq_false fun h' ↦ h1 (hiff.1 h')),
        dite_eq_right_of_eq_false (eq_false h1)]

/-- **A slab with the step `v + w` reads its upper collar through the translation by `-w`.** -/
theorem slabAssemble_add_step [Zero M₁] [Zero M₂] (v : X) (o o' H : ℤ)
    (x : CollarCellVar e hfin δ M₁ M₂ k o) (y : InteriorCellVar e hfin δ M₁ M₂ k o H)
    (x' : CollarCellVar e hfin δ M₁ M₂ k o') :
    slabAssemble e hfin δ (v + w) o o' H x y x' =
      slabAssemble e hfin δ v o o' H x y (collarTranslate e hfin δ hw M₁ M₂ k o' x') := by
  rw [slabAssemble, slabAssemble, assembleCells_add_step hw, assembleCells_add_step hw]
  rfl

/-- **The kernel of a slab with the step `v + w` on the collars of all classes** is the kernel
with the step `v` read through the translation of the upper collar by `-w`. -/
theorem sigmaSlabKernel_add_step [Zero M₁] [Zero M₂] {O : Type*} [DecidableEq O] {ofs : O → ℤ}
    {J : Type*} (v : X) (a b : O) {H : ℤ}
    (G : SlabCellVar e hfin δ M₁ M₂ k (ofs a) H → Matrix J J ℂ)
    (z : SigmaCollarVar e hfin δ M₁ M₂ k ofs) (y : InteriorCellVar e hfin δ M₁ M₂ k (ofs a) H)
    (z' : SigmaCollarVar e hfin δ M₁ M₂ k ofs) :
    sigmaSlabKernel e hfin δ (v + w) a b G z y z' =
      sigmaSlabKernel e hfin δ v a b G z y
        ⟨z'.1, collarTranslate e hfin δ hw M₁ M₂ k (ofs z'.1) z'.2⟩ := by
  obtain ⟨q', x'⟩ := z'
  simp only [sigmaSlabKernel]
  by_cases hq : z.1 = a ∧ q' = b
  · obtain ⟨ha, rfl⟩ := hq
    rw [ite_eq_left ⟨ha, rfl⟩, ite_eq_left ⟨ha, rfl⟩, Sigma.getD_mk_self, Sigma.getD_mk_self,
      slabAssemble_add_step hw]
  · rw [ite_eq_right hq, ite_eq_right hq]

include hw in
/-- **The weight of a slab with the step `v + w`** is the weight with the step `v`, for a collar
split invariant under the translation by `w`. -/
theorem slabWeight_add_step [LinearOrder ι] (r : ℝ) (θ : CubicalCell X ι (k + 1) → ℝ)
    (hθ : ∀ c, θ (cellTranslate w c) = θ c) (v : X) (o' : ℤ) {o H : ℤ}
    (D : SlabCellVar e hfin δ ℝ ℤ k o H) :
    slabWeight e hfin δ r θ (v + w) o' D = slabWeight e hfin δ r θ v o' D := by
  have hC : (∏ c ∈ collarCells e hfin δ o' (k + 1),
      Real.exp (-((1 / 2 - θ c) * slabField e hfin δ r D (cellTranslate (v + w) c) ^ 2))) =
      ∏ c ∈ collarCells e hfin δ o' (k + 1),
        Real.exp (-((1 / 2 - θ c) * slabField e hfin δ r D (cellTranslate v c) ^ 2)) := by
    refine Finset.prod_nbij' (fun c ↦ cellTranslate w c) (fun c ↦ cellTranslate (-w) c)
      (fun c hc ↦ (cellTranslate_mem_collarCells_iff hw c).2 hc)
      (fun c hc ↦ (cellTranslate_mem_collarCells_iff (map_neg_eq_zero_of_eq_zero hw) c).2 hc)
      (fun c _ ↦ cellTranslate_neg_cellTranslate w c)
      (fun c _ ↦ cellTranslate_cellTranslate_neg w c) fun c _ ↦ ?_
    rw [hθ, cellTranslate_cellTranslate, add_comm w v]
  simp only [slabWeight, hC]

/-! ### The cells cut by a level -/

omit [Fintype ι] in
include hw in
/-- **A translation of height `0` preserves the cells cut by a level.** -/
theorem cellTranslate_mem_cutCells_iff [Finite ι] {o : ℤ} {n : ℕ} (c : CubicalCell X ι n) :
    cellTranslate w c ∈ cutCells e hfin o n ↔ c ∈ cutCells e hfin o n := by
  have hc := cellTranslate_mem_collar_iff (h := h) (e := e) (a := o) (δ := 1) w c
  rw [hw, add_zero] at hc
  rw [mem_cutCells, mem_cutCells, hc, cellTranslate, heightMin_translate, heightMax_translate, hw,
    add_zero, add_zero]

variable (e hfin) in
/-- **The translation of the cells cut by a level by a vector of height `0`.** -/
def cutCellTranslate (o : ℤ) (n : ℕ) : cutCells e hfin o n ≃ cutCells e hfin o n where
  toFun c := ⟨cellTranslate w c.1, (cellTranslate_mem_cutCells_iff hw c.1).2 c.2⟩
  invFun c := ⟨cellTranslate (-w) c.1,
    (cellTranslate_mem_cutCells_iff (map_neg_eq_zero_of_eq_zero hw) c.1).2 c.2⟩
  left_inv c := Subtype.ext (cellTranslate_neg_cellTranslate w c.1)
  right_inv c := Subtype.ext (cellTranslate_cellTranslate_neg w c.1)

theorem coe_cutCellTranslate {o : ℤ} {n : ℕ} (c : cutCells e hfin o n) :
    (cutCellTranslate e hfin hw o n c : CubicalCell X ι n) = cellTranslate w c.1 :=
  rfl

/-- **The translation by `0` fixes the cut cells.** -/
theorem cutCellTranslate_zero (o : ℤ) (n : ℕ) :
    cutCellTranslate e hfin (map_zero h) o n = Equiv.refl _ :=
  Equiv.ext fun c ↦ Subtype.ext (cellTranslate_zero c.1)

variable [LinearOrder ι] [DecidableEq X]

omit [Fintype ι] in
/-- **A translation preserves the incidence numbers of cells**: `[σ + w : b + w] = [σ : b]`. -/
theorem coboundary_single_cellTranslate [Finite ι] (u : X) {n : ℕ} (b : CubicalCell X ι n)
    (σ : CubicalCell X ι (n + 1)) :
    coboundary e n (Pi.single (cellTranslate u b) 1 : CubicalCell X ι n → ℤ)
        (cellTranslate u σ) =
      coboundary e n (Pi.single b 1 : CubicalCell X ι n → ℤ) σ := by
  have := Fintype.ofFinite ι
  have hφ : ∀ x i, x + e i + u = x + u + e i := fun x i ↦ add_right_comm x (e i) u
  have key := congrFun (coboundary_comp (R := ℤ) (e := e) (e' := e) (φ := fun x ↦ x + u) hφ
    (Pi.single (cellTranslate u b) 1 : CubicalCell X ι n → ℤ)) σ
  have hinj : Function.Injective (cellTranslate (ι := ι) (k := n) u) :=
    Function.LeftInverse.injective (cellTranslate_neg_cellTranslate u)
  have hu : (fun c : CubicalCell X ι n ↦
      (Pi.single (cellTranslate u b) 1 : CubicalCell X ι n → ℤ) ⟨c.site + u, c.dirs⟩) =
        Pi.single b 1 := by
    funext c
    change (Pi.single (cellTranslate u b) 1 : CubicalCell X ι n → ℤ) (cellTranslate u c) = _
    simp only [Pi.single_apply, hinj.eq_iff]
  rw [hu] at key
  exact key.symm

include hw in
/-- **The incidence matrix of the cells cut by a level is invariant under the translation** of
both families by a vector of height `0`. -/
theorem cellIncidence_submatrix_cutCellTranslate {o : ℤ} {n : ℕ} :
    (cellIncidence e (Subtype.val : cutCells e hfin o (n + 1) → CubicalCell X ι (n + 1))
        (Subtype.val : cutCells e hfin o n → CubicalCell X ι n)).submatrix
          (cutCellTranslate e hfin hw o (n + 1)) (cutCellTranslate e hfin hw o n) =
      cellIncidence e Subtype.val Subtype.val := by
  ext σ b
  exact coboundary_single_cellTranslate w b.1 σ.1

omit [DecidableEq X] in
/-- **The data of a slab with the step `v + w` at the cells cut by its upper level** are those of
the slab with the step `v` at the cut cells translated by `w`. -/
theorem cutLower_add_step {R : Type*} [CommRing R] (v : X) (o' : ℤ) {o H : ℤ} {n : ℕ}
    (x : slabWindowCells e hfin 0 o H n → R) :
    cutLower e hfin (v + w) o' x =
      cutLower e hfin v o' x ∘ cutCellTranslate e hfin hw o' (n + 1) := by
  funext σ
  change -coboundary e n (extendCells _ x) (cellTranslate (v + w) σ.1) =
    -coboundary e n (extendCells _ x) (cellTranslate v (cellTranslate w σ.1))
  rw [cellTranslate_cellTranslate, add_comm w v]

end CubicalCochain
