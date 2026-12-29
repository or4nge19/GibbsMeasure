/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.CoordinateTorusWallChessboard
public import GibbsMeasure.Model.AbelianGauge.DiagonalTorusWallSourceClass

/-!
# The wall chessboard of the coordinate tori at the source's class `𝒜(Q_κ)`

The chessboard of the coordinate tori `ℤ³ ⧸ Γ` (`Γ` with `2m_μ ∣ γ_μ`, `2m_μ e_μ ∈ Γ`, invariant
under the negation of each coordinate: the coordinate tori `C(2m₀, 2m₁, 2m₂)`) with the source's
copies holds for insertions with bounded coefficients local in the open cells
(`CoordinateTorusWallChessboard`). This file passes it to the source's cell integrands
`G_κ ∈ 𝒜(Q_κ)` ([QED3] `eq:slab-admissible-product`, QED3.tex 31a47c5 L1552–1565, box factors of
growth `eq:slab-box-growth` L1484–1487) through the truncations `F^{(R)}` of AdmissibleTruncation
and dominated convergence, as DiagonalTorusWallSourceClass does for `D(a, b, 2m)`.

* **The growth on the cells** (`CoordCellGrowthAt`) is carried by the translations by whole slabs,
  the wall reflections and the copies (`CoordCellGrowthAt.wallCopy`), hence by the folds
  (`isGrowthIns_coordCellCellsOfWidth_cellMove_wallCopy`); the copies act by a pullback on the
  scalar factors (`isScalarPullback_coordCellMove_wallCopy`); distinct cells are disjoint
  (`disjoint_coordCellCellsOfWidth`), so the folds of the truncations converge
  (`tendsto_chamberFunctional_prod_coordCellMove_wallCopy`).

## References

* [QED3] QED3.tex 31a47c5, §4.3, `eq:slab-box-growth` (L1484–1487), `eq:slab-admissible-product`
  (L1552–1565), `eq:slab-cells` (L2018–2030), `eq:slab-chessboard-norm` (L2036–2044),
  `thm:slab-chessboard` (L2045–2077).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology CubicalCochain CubicalCell ExteriorAlgebra AffineSignedPerm
  RandomField

namespace AbelianGauge

open LatticeGauge MirrorHeight

/-! ### The growth on the cells under the translations, the reflections and the copies -/

section CoordGrowth

variable {Γ : AddSubgroup (Fin 3 → ℤ)} {m : Fin 3 → ℕ} [∀ μ, NeZero (m μ)]
  (hneg : ∀ μ, Γ.map (axisNeg μ).toAddMonoidHom = Γ)
  (hdvd : ∀ μ, ∀ γ ∈ Γ, ((2 * m μ : ℕ) : ℤ) ∣ γ μ)
  (hmem : ∀ μ, ((2 * m μ : ℕ) : ℤ) • (Pi.single μ 1 : Fin 3 → ℤ) ∈ Γ)
  (h : Fin 3 → ℕ) (site : Fin 3 → Bool) (N : Fin 3 → ℕ)
  {s : Type*} [Fintype s] [DecidableEq s] {r : ℝ}
  {γ : Fin 3 → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
  (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
  [Fintype ((Fin 3 → ℤ) ⧸ Γ)] [LinearOrder ((((Fin 3 → ℤ) ⧸ Γ) × SignedPerm (Fin 3)) × s)]
  {η : ℝ}

variable (s r) in
/-- **An insertion of growth `e^{η ∑ F²}` on the open cell with integer indices `κ`** of widths
`h` of the coordinate frame, the indices read modulo `2N_μ` (`IsGrowthIns` on
`coordCellCellsOfWidth`). -/
def CoordCellGrowthAt (η : ℝ) (κ : Fin 3 → ℤ) (G : ConfigEven s (QuotientAddGroup.mk' Γ) r) :
    Prop :=
  IsGrowthIns _ (coordCellCellsOfWidth hdvd h site fun μ ↦ ((κ μ : ZMod (2 * N μ))).val) η G

omit [∀ μ, NeZero (m μ)] [DecidableEq s] in
/-- **The integer indices of a cell are its indices.** -/
theorem coordCellGrowthAt_natCast_iff [∀ μ, NeZero (N μ)] (κ : ∀ μ, Fin (2 * N μ))
    (G : ConfigEven s (QuotientAddGroup.mk' Γ) r) :
    CoordCellGrowthAt hdvd h site N s r η (fun μ ↦ ((κ μ : ℕ) : ℤ)) G ↔
      IsGrowthIns _ (coordCellCellsOfWidth hdvd h site fun μ ↦ (κ μ : ℕ)) η G := by
  have e : (fun μ ↦ ((((κ μ : ℕ) : ℤ) : ZMod (2 * N μ))).val) = fun μ ↦ (κ μ : ℕ) := by
    funext μ
    rw [Int.cast_natCast]
    exact ZMod.val_natCast_of_lt (κ μ).isLt
  unfold CoordCellGrowthAt
  rw [e]

omit [∀ μ, NeZero (m μ)] [DecidableEq s] in
/-- **A translation by whole slabs moves the growth**: if `u_μ = k_μ h_μ`, the translation by `u`
carries the growth on the cell `κ` to the cell `κ + k`. -/
theorem CoordCellGrowthAt.shift [∀ μ, NeZero (N μ)] (hη : 0 ≤ η) (hm : ∀ μ, m μ = N μ * h μ)
    {u k : Fin 3 → ℤ} (hu : ∀ μ, u μ = k μ * h μ) {κ : Fin 3 → ℤ}
    {G : ConfigEven s (QuotientAddGroup.mk' Γ) r} (hG : CoordCellGrowthAt hdvd h site N s r η κ G) :
    CoordCellGrowthAt hdvd h site N s r η (κ + k) (shiftAut (QuotientAddGroup.mk' Γ u) G) := by
  refine (IsGrowthIns.shiftAut hG _).mono hη fun c hc ↦ ?_
  intro μ
  exact mem_axisKindSlabCells_of_shift_int (hdvd μ) (hm μ) (hu μ) (κ μ) (hc μ)

open Classical in
/-- **The reflection in the wall `0` of the direction `i` reflects the growth** from the cell
index `κᵢ` to `-1 - κᵢ`. -/
theorem CoordCellGrowthAt.frameReflect [∀ μ, NeZero (N μ)] (hη : 0 ≤ η)
    (hm : ∀ μ, m μ = N μ * h μ) (i : Fin 3) {κ : Fin 3 → ℤ}
    {G : ConfigEven s (QuotientAddGroup.mk' Γ) r} (hG : CoordCellGrowthAt hdvd h site N s r η κ G) :
    CoordCellGrowthAt hdvd h site N s r η (Function.update κ i (-1 - κ i))
      (coordFrameReflect hneg hdvd hmem site s r hγ hγγ i G) := by
  have hlt : (κ i : ZMod (2 * N i)).val + 1 ≤ 2 * N i := ZMod.val_lt _
  have hidx : (fun μ ↦ ((Function.update κ i (-1 - κ i) μ : ZMod (2 * N μ))).val) =
      Function.update (fun μ ↦ ((κ μ : ZMod (2 * N μ))).val) i
        (2 * N i - 1 - (κ i : ZMod (2 * N i)).val) := by
    funext μ
    by_cases hμ : μ = i
    · subst hμ
      rw [Function.update_self, Function.update_self, val_intCast_neg_one_sub]
    · rw [Function.update_of_ne hμ, Function.update_of_ne hμ]
  unfold CoordCellGrowthAt at hG ⊢
  rw [hidx]
  cases hs : site i
  · have hh := IsGrowthIns.reflectAut (axisLinkOf i (hneg i) (hdvd i)
      (hmem i)).toChamberSplit.refl (axisLinkOf i (hneg i) (hdvd i)
        (hmem i)).toChamberSplit.normal_dvd hγ hγγ hG
    have e : coordFrameReflect hneg hdvd hmem site s r hγ hγγ i =
        axisLinkReflectAut (hneg i) (hdvd i) (hmem i) hγ hγγ := by
      simp only [coordFrameReflect, hs, Bool.cond_false]
    rw [e]
    refine hh.mono hη fun c hc ↦ ?_
    intro μ
    by_cases hμ : μ = i
    · subst hμ
      have hc' := hc μ
      rw [hs] at hc'
      rw [Function.update_self, hs]
      exact mem_axisLinkSlabCells_of_reflect (hneg μ) (hdvd μ) (hmem μ) (hm μ) hlt hc'
    · rw [Function.update_of_ne hμ]
      exact mem_axisKindSlabCells_of_axisLinkReflect_ne (hneg i) (hdvd i) (hmem i) (hdvd μ) hμ
        (hc μ)
  · have hh := IsGrowthIns.reflectAut (axisOf i (hneg i) (hdvd i)
      (hmem i)).toChamberSplit.refl (axisOf i (hneg i) (hdvd i)
        (hmem i)).toChamberSplit.normal_dvd hγ hγγ hG
    have e : coordFrameReflect hneg hdvd hmem site s r hγ hγγ i =
        axisReflectAut (hneg i) (hdvd i) (hmem i) hγ hγγ := by
      simp only [coordFrameReflect, hs, Bool.cond_true]
    rw [e]
    refine hh.mono hη fun c hc ↦ ?_
    intro μ
    by_cases hμ : μ = i
    · subst hμ
      have hc' := hc μ
      rw [hs] at hc'
      rw [Function.update_self, hs]
      exact mem_axisSlabCells_of_reflect (hneg μ) (hdvd μ) (hmem μ) (hm μ) hlt hc'
    · rw [Function.update_of_ne hμ]
      exact mem_axisKindSlabCells_of_axisReflect_ne (hneg i) (hdvd i) (hmem i) (hdvd μ) hμ (hc μ)

open Classical in
/-- **The reflection in the wall `1` of the direction `i` reflects the growth** from the cell
index `κᵢ` to `1 - κᵢ`. -/
theorem CoordCellGrowthAt.frameReflectOne [∀ μ, NeZero (N μ)] (hη : 0 ≤ η)
    (hm : ∀ μ, m μ = N μ * h μ) (i : Fin 3) {κ : Fin 3 → ℤ}
    {G : ConfigEven s (QuotientAddGroup.mk' Γ) r} (hG : CoordCellGrowthAt hdvd h site N s r η κ G) :
    CoordCellGrowthAt hdvd h site N s r η (Function.update κ i (1 - κ i))
      (coordFrameReflectOne hneg hdvd hmem h site s r hγ hγγ i G) := by
  have h1 := CoordCellGrowthAt.shift hdvd h site N hη hm
    (u := -LatticeGauge.axisStep i (h i)) (k := -Pi.single i 1)
    (fun μ ↦ by rw [Pi.neg_apply, Pi.neg_apply, axisStep_width_apply h i μ, neg_mul]) hG
  have h2 := CoordCellGrowthAt.frameReflect hneg hdvd hmem h site N hγ hγγ hη hm i h1
  have h3 := CoordCellGrowthAt.shift hdvd h site N hη hm (u := LatticeGauge.axisStep i (h i))
    (k := Pi.single i 1) (fun μ ↦ axisStep_width_apply h i μ) h2
  have hκ : Function.update (κ + -Pi.single i 1 : Fin 3 → ℤ) i
      (-1 - (κ + -Pi.single i 1 : Fin 3 → ℤ) i) + (Pi.single i 1 : Fin 3 → ℤ) =
        Function.update κ i (1 - κ i) := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp only [Pi.add_apply, Function.update_self, Pi.neg_apply, Pi.single_eq_same]
      ring
    · simp only [Pi.add_apply, Function.update_of_ne hj, Pi.neg_apply, Pi.single_eq_of_ne hj,
        neg_zero, add_zero]
  rw [← hκ]
  change CoordCellGrowthAt hdvd h site N s r η _
    (shiftAut (QuotientAddGroup.mk' Γ (LatticeGauge.axisStep i (h i)))
      (coordFrameReflect hneg hdvd hmem site s r hγ hγγ i
        ((shiftAut (QuotientAddGroup.mk' Γ (LatticeGauge.axisStep i (h i))))⁻¹ G)))
  rw [shiftAut_quotientMk_inv]
  exact h3

open Classical in
/-- **The source's copies carry the growth** ([QED3] QED3.tex 31a47c5 L2025–2030): the copy from
the slab `j` to the slab `j'` of the direction `i` carries the growth on the cell `κ[i ↦ j]` to
the cell `κ[i ↦ j']` (`MeasureTheory.GibbsMeasure.wallCopy_mapsTo`). -/
theorem CoordCellGrowthAt.wallCopy [∀ μ, NeZero (N μ)] (hη : 0 ≤ η)
    (hm : ∀ μ, m μ = N μ * h μ) (i : Fin 3) (κ : Fin 3 → ℤ) (j j' : ℤ)
    {G : ConfigEven s (QuotientAddGroup.mk' Γ) r}
    (hG : CoordCellGrowthAt hdvd h site N s r η (Function.update κ i j) G) :
    CoordCellGrowthAt hdvd h site N s r η (Function.update κ i j')
      (MeasureTheory.GibbsMeasure.wallCopy (coordFrameReflect hneg hdvd hmem site s r hγ hγγ i)
        (coordFrameReflectOne hneg hdvd hmem h site s r hγ hγγ i) j j' G) := by
  refine MeasureTheory.GibbsMeasure.wallCopy_mapsTo (Q := fun j x ↦
    CoordCellGrowthAt hdvd h site N s r η (Function.update κ i j) x)
    (coordFrameReflect_mul_self hneg hdvd hmem site r hγ hγγ i)
    (MeasureTheory.GibbsMeasure.conj_mul_conj_eq_one
      (coordFrameReflect_mul_self hneg hdvd hmem site r hγ hγγ i)) (fun j x hx ↦ ?_)
    (fun j x hx ↦ ?_) j j' hG
  · have h' := CoordCellGrowthAt.frameReflect hneg hdvd hmem h site N hγ hγγ hη hm i hx
    rwa [Function.update_idem, Function.update_self] at h'
  · have h' := CoordCellGrowthAt.frameReflectOne hneg hdvd hmem h site N hγ hγγ hη hm i hx
    rwa [Function.update_idem, Function.update_self] at h'

end CoordGrowth

/-! ### The copies: locality, growth, scalar factors, disjointness, the limit of the folds -/

section CoordCopyFold

open MeasureTheory.GibbsMeasure (cellMove)

variable {Γ : AddSubgroup (Fin 3 → ℤ)} {m : Fin 3 → ℕ} [∀ μ, NeZero (m μ)]
  (hneg : ∀ μ, Γ.map (axisNeg μ).toAddMonoidHom = Γ)
  (hdvd : ∀ μ, ∀ γ ∈ Γ, ((2 * m μ : ℕ) : ℤ) ∣ γ μ)
  (hmem : ∀ μ, ((2 * m μ : ℕ) : ℤ) • (Pi.single μ 1 : Fin 3 → ℤ) ∈ Γ)
  (h : Fin 3 → ℕ) (site : Fin 3 → Bool) (N : Fin 3 → ℕ) [∀ μ, NeZero (N μ)]
  {s : Type*} [Fintype s] [DecidableEq s] (r : ℝ)
  {γ : Fin 3 → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
  (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
  [Fintype ((Fin 3 → ℤ) ⧸ Γ)] [LinearOrder ((((Fin 3 → ℤ) ⧸ Γ) × SignedPerm (Fin 3)) × s)]

open Classical in
/-- **The source's copies keep the cell locality**: if `G` is local in the open cell `κ₀`, its
copy `G^{[κ]}` (`cellMove` of `wallCopy`) is local in the open cell `κ`. -/
theorem coordCellLocalOfWidth_cellMove_wallCopy (hm : ∀ μ, m μ = N μ * h μ)
    {κ₀ : ∀ i, Fin (2 * N i)} {G : ConfigEven s (QuotientAddGroup.mk' Γ) r}
    (hG : CoordCellLocalOfWidth hdvd h site s r (fun μ ↦ (κ₀ μ : ℕ)) G) (κ : ∀ i, Fin (2 * N i)) :
    CoordCellLocalOfWidth hdvd h site s r (fun μ ↦ (κ μ : ℕ)) (cellMove (fun c j i x ↦
      MeasureTheory.GibbsMeasure.wallCopy (coordFrameReflect hneg hdvd hmem site s r hγ hγγ c)
        (coordFrameReflectOne hneg hdvd hmem h site s r hγ hγγ c) ((j : ℕ) : ℤ) ((i : ℕ) : ℤ) x)
        κ₀ G κ) :=
  (coordCellLocalAt_natCast_iff hdvd h site N κ _).1
    (MeasureTheory.GibbsMeasure.cellMove_mapsTo_three (fun c j i x ↦
      MeasureTheory.GibbsMeasure.wallCopy (coordFrameReflect hneg hdvd hmem site s r hγ hγγ c)
        (coordFrameReflectOne hneg hdvd hmem h site s r hγ hγγ c) j i x)
      (CoordCellLocalAt hdvd h site N s r)
      (fun i K j x hx ↦ CoordCellLocalAt.wallCopy hneg hdvd hmem h site N r hγ hγγ hm i K (K i) j
        (by rwa [Function.update_eq_self]))
      κ₀ κ ((coordCellLocalAt_natCast_iff hdvd h site N κ₀ G).2 hG))

open Classical in
/-- **The source's copies carry the growth**: if `G` has growth on the open cell `κ₀`, its copy
`G^{[κ]}` has growth on the open cell `κ` (`CoordCellGrowthAt.wallCopy`). -/
theorem isGrowthIns_coordCellCellsOfWidth_cellMove_wallCopy (hm : ∀ μ, m μ = N μ * h μ)
    {η : ℝ} (hη : 0 ≤ η) {κ₀ : ∀ i, Fin (2 * N i)} {G : ConfigEven s (QuotientAddGroup.mk' Γ) r}
    (hG : IsGrowthIns _ (coordCellCellsOfWidth hdvd h site fun μ ↦ (κ₀ μ : ℕ)) η G)
    (κ : ∀ i, Fin (2 * N i)) :
    IsGrowthIns _ (coordCellCellsOfWidth hdvd h site fun μ ↦ (κ μ : ℕ)) η (cellMove
      (fun c j i x ↦
        MeasureTheory.GibbsMeasure.wallCopy (coordFrameReflect hneg hdvd hmem site s r hγ hγγ c)
          (coordFrameReflectOne hneg hdvd hmem h site s r hγ hγγ c) ((j : ℕ) : ℤ) ((i : ℕ) : ℤ)
            x)
        κ₀ G κ) :=
  (coordCellGrowthAt_natCast_iff hdvd h site N κ _).1
    (MeasureTheory.GibbsMeasure.cellMove_mapsTo_three (fun c j i x ↦
      MeasureTheory.GibbsMeasure.wallCopy (coordFrameReflect hneg hdvd hmem site s r hγ hγγ c)
        (coordFrameReflectOne hneg hdvd hmem h site s r hγ hγγ c) j i x)
      (CoordCellGrowthAt hdvd h site N s r η)
      (fun i K j x hx ↦ CoordCellGrowthAt.wallCopy hneg hdvd hmem h site N hγ hγγ hη hm i K (K i)
        j (by rwa [Function.update_eq_self]))
      κ₀ κ ((coordCellGrowthAt_natCast_iff hdvd h site N κ₀ G).2 hG))

omit [∀ μ, NeZero (N μ)] [LinearOrder ((((Fin 3 → ℤ) ⧸ Γ) × SignedPerm (Fin 3)) × s)] in
open Classical in
include hγ hγγ in
/-- **The source's copies act by a pullback on the scalar factors** (words in the translations and
the wall reflections; `MeasureTheory.GibbsMeasure.wallCopy_induction`). -/
theorem isScalarPullback_coordCellMove_wallCopy (κ₀ κ : ∀ i, Fin (2 * N i)) :
    IsScalarPullback _ r (fun x : ConfigEven s (QuotientAddGroup.mk' Γ) r ↦ cellMove
      (fun c j i x ↦
        MeasureTheory.GibbsMeasure.wallCopy (coordFrameReflect hneg hdvd hmem site s r hγ hγγ c)
          (coordFrameReflectOne hneg hdvd hmem h site s r hγ hγγ c) ((j : ℕ) : ℤ) ((i : ℕ) : ℤ)
            x)
        κ₀ x κ) := by
  have hstep (i : Fin 3) (j j' : ℤ) : IsScalarPullback _ r ⇑(MeasureTheory.GibbsMeasure.wallCopy
      (coordFrameReflect hneg hdvd hmem site s r hγ hγγ i)
      (coordFrameReflectOne hneg hdvd hmem h site s r hγ hγγ i) j j') := by
    have hΘ : IsScalarPullback _ r ⇑(coordFrameReflect hneg hdvd hmem site s r hγ hγγ i) := by
      unfold coordFrameReflect
      cases site i <;> exact isScalarPullback_reflectFun _ _ _
    refine MeasureTheory.GibbsMeasure.wallCopy_induction
      (G := type_of% (coordFrameReflect hneg hdvd hmem site s r hγ hγγ i))
      (fun e ↦ IsScalarPullback _ r ⇑e) isScalarPullback_id (fun x y hx hy ↦ hy.comp hx)
      (coordFrameReflect_mul_self hneg hdvd hmem site r hγ hγγ i)
      (MeasureTheory.GibbsMeasure.conj_mul_conj_eq_one
        (coordFrameReflect_mul_self hneg hdvd hmem site r hγ hγγ i)) hΘ ?_ j j'
    exact (isScalarPullback_shiftFun _).comp (hΘ.comp (isScalarPullback_shiftFun _))
  have e : (fun x : ConfigEven s (QuotientAddGroup.mk' Γ) r ↦ cellMove (fun c j i x ↦
      MeasureTheory.GibbsMeasure.wallCopy (coordFrameReflect hneg hdvd hmem site s r hγ hγγ c)
        (coordFrameReflectOne hneg hdvd hmem h site s r hγ hγγ c) ((j : ℕ) : ℤ) ((i : ℕ) : ℤ) x)
      κ₀ x κ) =
      ⇑(MeasureTheory.GibbsMeasure.wallCopy (coordFrameReflect hneg hdvd hmem site s r hγ hγγ 2)
        (coordFrameReflectOne hneg hdvd hmem h site s r hγ hγγ 2) ((κ₀ 2 : ℕ) : ℤ)
          ((κ 2 : ℕ) : ℤ)) ∘
      ⇑(MeasureTheory.GibbsMeasure.wallCopy (coordFrameReflect hneg hdvd hmem site s r hγ hγγ 1)
        (coordFrameReflectOne hneg hdvd hmem h site s r hγ hγγ 1) ((κ₀ 1 : ℕ) : ℤ)
          ((κ 1 : ℕ) : ℤ)) ∘
      ⇑(MeasureTheory.GibbsMeasure.wallCopy (coordFrameReflect hneg hdvd hmem site s r hγ hγγ 0)
        (coordFrameReflectOne hneg hdvd hmem h site s r hγ hγγ 0) ((κ₀ 0 : ℕ) : ℤ)
          ((κ 0 : ℕ) : ℤ)) := by
    funext x
    rfl
  rw [e]
  exact ((hstep 0 _ _).comp (hstep 1 _ _)).comp (hstep 2 _ _)

omit [∀ μ, NeZero (m μ)] [Fintype s] [DecidableEq s] [∀ μ, NeZero (N μ)]
  [Fintype ((Fin 3 → ℤ) ⧸ Γ)] [LinearOrder ((((Fin 3 → ℤ) ⧸ Γ) × SignedPerm (Fin 3)) × s)] in
/-- **Distinct open cells of the coordinate frame have no common cell** (`m_μ = N_μ h_μ`,
`0 ≤ κ_μ < 2N_μ`; an open slab lies in the link slab of its index,
`eq_of_mem_axisLinkSlabCells`). -/
theorem disjoint_coordCellCellsOfWidth (hm : ∀ μ, m μ = N μ * h μ) {κ κ' : ∀ i, Fin (2 * N i)}
    (hκ : κ ≠ κ') {k : ℕ} :
    Disjoint (coordCellCellsOfWidth hdvd h site (fun μ ↦ (κ μ : ℕ)) (k := k))
      (coordCellCellsOfWidth hdvd h site fun μ ↦ (κ' μ : ℕ)) := by
  refine Set.disjoint_left.2 fun c hc hc' ↦ hκ (funext fun i ↦ Fin.ext ?_)
  exact eq_of_mem_axisLinkSlabCells (hdvd i) (hm i) (κ i).isLt (κ' i).isLt
    (mem_axisLinkSlabCells_of_mem_axisKindSlabCells (hdvd i) (hc i))
    (mem_axisLinkSlabCells_of_mem_axisKindSlabCells (hdvd i) (hc' i))

open Classical in
/-- **The folds of the truncations converge to the fold** (dominated convergence): if
`X_R = t_R · X₀` with `|t_R| ≤ 1`, `t_R → 1` eventually at every configuration, the `X_R` local in
the open cell `κ₀` and `X₀` of growth `e^{(1/2 - ε) ∑ F²}` on it, then
`Z_τ[Fold_{κ₀} X_R] → Z_τ[Fold_{κ₀} X₀]` (`isScalarPullback_coordCellMove_wallCopy`,
`isGrowthIns_coordCellCellsOfWidth_cellMove_wallCopy`, `disjoint_coordCellCellsOfWidth`). -/
theorem tendsto_chamberFunctional_prod_coordCellMove_wallCopy (hm : ∀ μ, m μ = N μ * h μ)
    (w : Fin 4 → ℝ) (ρ M : ℝ) (τ : CubicalCell ((Fin 3 → ℤ) ⧸ Γ) (Fin 3) 1 → Circle)
    (hr : 0 < r) {κ₀ : ∀ i, Fin (2 * N i)} {X : ℕ → ConfigEven s (QuotientAddGroup.mk' Γ) r}
    {X₀ : ConfigEven s (QuotientAddGroup.mk' Γ) r}
    (hX : ∀ R, CoordCellLocalOfWidth hdvd h site s r (fun μ ↦ (κ₀ μ : ℕ)) (X R)) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1 / 2)
    (hX₀ : IsGrowthIns _ (coordCellCellsOfWidth hdvd h site fun μ ↦ (κ₀ μ : ℕ)) (1 / 2 - ε) X₀)
    {t : ℕ → Configuration (fun μ ↦ QuotientAddGroup.mk' Γ (Pi.single μ 1)) r 1 → ℝ}
    (ht : ∀ R c, (X R c).1 = ((t R c : ℝ) : ℂ) • (X₀ c).1)
    (ht1 : ∀ R c, |t R c| ≤ 1) (htl : ∀ c, ∀ᶠ R in atTop, t R c = 1) :
    Tendsto (fun R ↦ chamberFunctional (QuotientAddGroup.mk' Γ) γ w ρ M τ r
        (fun q ↦ ((∏ κ', cellMove (fun c j i x ↦ MeasureTheory.GibbsMeasure.wallCopy
          (coordFrameReflect hneg hdvd hmem site s r hγ hγγ c)
          (coordFrameReflectOne hneg hdvd hmem h site s r hγ hγγ c) ((j : ℕ) : ℤ) ((i : ℕ) : ℤ)
            x)
          κ₀ (X R) κ') q : _))) atTop
      (𝓝 (chamberFunctional (QuotientAddGroup.mk' Γ) γ w ρ M τ r
        (fun q ↦ ((∏ κ', cellMove (fun c j i x ↦ MeasureTheory.GibbsMeasure.wallCopy
          (coordFrameReflect hneg hdvd hmem site s r hγ hγγ c)
          (coordFrameReflectOne hneg hdvd hmem h site s r hγ hγγ c) ((j : ℕ) : ℤ) ((i : ℕ) : ℤ)
            x)
          κ₀ X₀ κ') q : _)))) := by
  choose φ hφ using fun κ' ↦ by
    have h' := isScalarPullback_coordCellMove_wallCopy hneg hdvd hmem h site N r hγ hγγ κ₀ κ'
    unfold IsScalarPullback at h'
    exact h'
  have hη : 0 ≤ 1 / 2 - ε := by linarith
  choose C hC hCb using fun κ' ↦ by
    have h' := isGrowthIns_coordCellCellsOfWidth_cellMove_wallCopy hneg hdvd hmem h site N r hγ
      hγγ hm hη hX₀ κ'
    unfold IsGrowthIns at h'
    exact h'
  refine tendsto_chamberFunctional_prod_of_growth _ γ w ρ M τ hr
    (W := fun κ' ↦ coordCellCellsOfWidth hdvd h site fun μ ↦ (κ' μ : ℕ)) (C := ∑ κ', C κ')
    (ε := ε) (Eventually.of_forall fun R κ' S ↦ ?_)
    (fun κ' κ'' hκ ↦ disjoint_coordCellCellsOfWidth hdvd h site N hm hκ)
    (Finset.sum_nonneg fun κ' _ ↦ hC κ') hε hε' (Eventually.of_forall fun R κ' c ↦ ?_)
    fun c κ' ↦ ?_
  · exact (coordCellLocalOfWidth_cellMove_wallCopy hneg hdvd hmem h site N r hγ hγγ hm (hX R)
      κ').measurable_repr S
  · exact (weightedCoeffNorm_le_of_eq_smul (hφ κ' X₀ (X R) (t R) (ht R) c) (ht1 _ _)).trans
      ((hCb κ' c).trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun j _ ↦ hC j)
        (Finset.mem_univ κ')) (Real.exp_pos _).le))
  · filter_upwards [htl (φ κ' c)] with R hR
    exact Subtype.ext ((hφ κ' X₀ (X R) (t R) (ht R) c).trans
      (by rw [hR, Complex.ofReal_one, one_smul]))

end CoordCopyFold

/-! ### The translated offsets -/

section CoordOffset

open MeasureTheory.GibbsMeasure (cellMove)

variable {Γ : AddSubgroup (Fin 3 → ℤ)} {m : Fin 3 → ℕ} [∀ μ, NeZero (m μ)]
  (hneg : ∀ μ, Γ.map (axisNeg μ).toAddMonoidHom = Γ)
  (hdvd : ∀ μ, ∀ γ ∈ Γ, ((2 * m μ : ℕ) : ℤ) ∣ γ μ)
  (hmem : ∀ μ, ((2 * m μ : ℕ) : ℤ) • (Pi.single μ 1 : Fin 3 → ℤ) ∈ Γ)
  (h : Fin 3 → ℕ) (site : Fin 3 → Bool) (N : Fin 3 → ℕ)
  {s : Type*} [Fintype s] [DecidableEq s] (r : ℝ)
  {γ : Fin 3 → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
  (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
  [Fintype ((Fin 3 → ℤ) ⧸ Γ)] [LinearOrder ((((Fin 3 → ℤ) ⧸ Γ) × SignedPerm (Fin 3)) × s)]

variable [∀ μ, NeZero (N μ)]

open Classical in
open scoped ComplexOrder in
/-- **The folded partition functions of the cells of the translated offsets are nonnegative**
(`chamberFunctional_pullback_translate_prod_cellMove`,
`chamberFunctional_coordTorus_prod_cellMove_wallCopy_nonneg`). -/
theorem chamberFunctional_coordTorus_translate_prod_cellMove_wallCopy_nonneg
    (hm : ∀ μ, m μ = N μ * h μ) {w : Fin 4 → ℝ} {ρ : ℝ} (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1)
    (M : ℝ) (hr : 0 < r) (u : Fin 3 → ℤ)
    (G : (∀ i, Fin (2 * N i)) → ConfigEven s (QuotientAddGroup.mk' Γ) r)
    (hG : ∀ κ, CoordCellLocalOfWidth hdvd h site s r (fun μ ↦ (κ μ : ℕ))
      (shiftAut (QuotientAddGroup.mk' Γ (-u)) (G κ))) (κ : ∀ i, Fin (2 * N i)) :
    0 ≤ chamberFunctional (QuotientAddGroup.mk' Γ) γ w ρ M
      (pullbackLinkField (LatticeIsometry.translate
        (fun μ ↦ QuotientAddGroup.mk' Γ (Pi.single μ 1)) (QuotientAddGroup.mk' Γ (-u)))
        (∏ ν, axisCoordSeam ν (hdvd ν))) r (fun q ↦ ((∏ κ', cellMove
        (fun c j i x ↦ (shiftAut (QuotientAddGroup.mk' Γ (-u))).symm
          (MeasureTheory.GibbsMeasure.wallCopy (coordFrameReflect hneg hdvd hmem site s r hγ hγγ c)
            (coordFrameReflectOne hneg hdvd hmem h site s r hγ hγγ c) ((j : ℕ) : ℤ)
              ((i : ℕ) : ℤ) (shiftAut (QuotientAddGroup.mk' Γ (-u)) x)))
        κ (G κ) κ') q : _)) :=
  (chamberFunctional_coordTorus_prod_cellMove_wallCopy_nonneg hneg hdvd hmem h site N r hγ hγγ hm
    hw hρ M hr (fun κ ↦ shiftAut (QuotientAddGroup.mk' Γ (-u)) (G κ)) hG κ).trans_eq
    (chamberFunctional_pullback_translate_prod_cellMove N r M hr _ u _ (G κ) κ).symm

open Classical in
open scoped ComplexOrder in
/-- **The chessboard estimate of the coordinate torus at the translated offsets** (bounded
cell-local class, NOT the source statement in the class): for the background `τ_{-u}^* τ_C` and
`T_{-u} G_κ` local in the cell `κ`,
`|Z[∏_κ G_κ]| ≤ ∏_κ Z[Fold^u_κ G_κ]^{1/N}`, `Fold^u` with the copies `S⁻¹ G^{[κ']} S`,
`S = T_{-u}` (translation covariance of
`norm_chamberFunctional_coordTorus_le_prod_cellMove_wallCopy`). -/
theorem norm_chamberFunctional_coordTorus_translate_le_prod_cellMove_wallCopy
    (hm : ∀ μ, m μ = N μ * h μ) {w : Fin 4 → ℝ} {ρ : ℝ} (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1)
    (M : ℝ) (hr : 0 < r) (u : Fin 3 → ℤ)
    (G : (∀ i, Fin (2 * N i)) → ConfigEven s (QuotientAddGroup.mk' Γ) r)
    (hG : ∀ κ, CoordCellLocalOfWidth hdvd h site s r (fun μ ↦ (κ μ : ℕ))
      (shiftAut (QuotientAddGroup.mk' Γ (-u)) (G κ))) :
    ((‖chamberFunctional (QuotientAddGroup.mk' Γ) γ w ρ M
          (pullbackLinkField (LatticeIsometry.translate
            (fun μ ↦ QuotientAddGroup.mk' Γ (Pi.single μ 1)) (QuotientAddGroup.mk' Γ (-u)))
            (∏ ν, axisCoordSeam ν (hdvd ν))) r (fun q ↦ ((∏ κ, G κ) q : _))‖ : ℝ) : ℂ) ≤
      ∏ κ, chamberFunctional (QuotientAddGroup.mk' Γ) γ w ρ M
          (pullbackLinkField (LatticeIsometry.translate
            (fun μ ↦ QuotientAddGroup.mk' Γ (Pi.single μ 1)) (QuotientAddGroup.mk' Γ (-u)))
            (∏ ν, axisCoordSeam ν (hdvd ν))) r (fun q ↦ ((∏ κ', cellMove
          (fun c j i x ↦ (shiftAut (QuotientAddGroup.mk' Γ (-u))).symm
            (MeasureTheory.GibbsMeasure.wallCopy
              (coordFrameReflect hneg hdvd hmem site s r hγ hγγ c)
              (coordFrameReflectOne hneg hdvd hmem h site s r hγ hγγ c) ((j : ℕ) : ℤ)
                ((i : ℕ) : ℤ) (shiftAut (QuotientAddGroup.mk' Γ (-u)) x)))
          κ (G κ) κ') q : _)) ^ (1 / ((∏ i, (2 * N i) : ℕ) : ℂ)) := by
  have H := norm_chamberFunctional_coordTorus_le_prod_cellMove_wallCopy hneg hdvd hmem h site N r
    hγ hγγ hm hw hρ M hr (fun κ ↦ shiftAut (QuotientAddGroup.mk' Γ (-u)) (G κ)) hG
  have hL := chamberFunctional_shiftAut γ w ρ M (∏ ν, axisCoordSeam ν (hdvd ν)) hr
    (QuotientAddGroup.mk' Γ (-u)) (∏ κ, G κ)
  rw [map_prod] at hL
  exact Eq.trans_le (congrArg (fun z ↦ ((‖z‖ : ℝ) : ℂ)) hL.symm) (H.trans_eq
    (Finset.prod_congr rfl fun κ _ ↦ congrArg (· ^ (1 / ((∏ i, (2 * N i) : ℕ) : ℂ)))
      (chamberFunctional_pullback_translate_prod_cellMove N r M hr _ u _ (G κ) κ).symm))

end CoordOffset

/-! ### The source's cell integrands on the cells of one width `H` -/

section CoordSourceWidth

variable {Γ : AddSubgroup (Fin 3 → ℤ)} {m : Fin 3 → ℕ}
  (hdvd : ∀ μ, ∀ γ ∈ Γ, ((2 * m μ : ℕ) : ℤ) ∣ γ μ) {site : Fin 3 → Bool} {N : Fin 3 → ℕ}
  {s : Type*} [Fintype s] [DecidableEq s] {r : ℝ}
  [Fintype ((Fin 3 → ℤ) ⧸ Γ)] [LinearOrder ((((Fin 3 → ℤ) ⧸ Γ) × SignedPerm (Fin 3)) × s)]
  [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × s)]

omit [Fintype s] [DecidableEq s] [Fintype ((Fin 3 → ℤ) ⧸ Γ)]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ Γ) × SignedPerm (Fin 3)) × s)]
  [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × s)] in
/-- **The torus image of an open coarse slab of `x_μ`** with walls at `o + H ℤ`, `o = 0`
(`site₀`, site planes) or `o = -½` (link planes), is the slab of `x_μ` of the frame. -/
theorem torusCell_mem_axisKindSlabCells_coordFrame {H M : ℕ} (μ : Fin 3) (hm : m μ = M * H)
    (site₀ : Bool) {κ : ℤ} {j : ℕ} (hj : ((κ : ℤ) : ZMod (2 * M)) = (j : ZMod (2 * M))) {k : ℕ}
    {c : CubicalCell (Fin 3 → ℤ) (Fin 3) k}
    (hc : c ∈ slabCells (coordFrame μ) ((bif site₀ then 0 else -1) + 2 * H * κ)
      ((bif site₀ then 0 else -1) + 2 * H * (κ + 1)) k) :
    torusCell (QuotientAddGroup.mk' Γ) k c ∈ axisKindSlabCells (hdvd μ) site₀ H j := by
  obtain ⟨h1, h2⟩ := hc
  rw [cellMin_coordFrame] at h1
  rw [cellMax_coordFrame] at h2
  obtain ⟨t, ht⟩ := dvd_sub_of_intCast_eq_natCast hj
  push_cast at ht
  obtain ⟨e2, he2, he2n, he2z⟩ := exists_ite_eq (μ ∈ (c.dirs : Finset (Fin 3)))
  rw [he2z, show (2 : ℤ) * H * (κ + 1) = 2 * (H * κ) + 2 * H by ring] at h2
  rw [show (2 : ℤ) * H * κ = 2 * (H * κ) by ring] at h1
  cases site₀
  · simp only [Bool.cond_false] at h1 h2
    have hx : (0 : ℤ) ≤ c.site μ - H * κ := by omega
    have hy : c.site μ + e2 + 1 ≤ H * κ + H := by omega
    refine ⟨(c.site μ - H * κ).toNat, ?_, ?_⟩
    · change _ + (if μ ∈ (c.dirs : Finset (Fin 3)) then 1 else 0) + 1 ≤ H
      rw [he2n]
      omega
    · change axisCoord μ _ ((c.site : Fin 3 → ℤ) : (Fin 3 → ℤ) ⧸ Γ) = _
      rw [axisCoord_mk, ← Int.cast_natCast (R := ZMod (2 * m μ)),
        ZMod.intCast_eq_intCast_iff_dvd_sub]
      refine ⟨-t, ?_⟩
      rw [hm]
      push_cast [Int.toNat_of_nonneg hx]
      linear_combination (-(H : ℤ)) * ht
  · simp only [Bool.cond_true, zero_add] at h1 h2
    have hx : (1 : ℤ) ≤ c.site μ - H * κ := by omega
    have hx0 : (0 : ℤ) ≤ c.site μ - H * κ := by omega
    have hy : c.site μ + e2 + 1 ≤ H * κ + H := by omega
    refine ⟨(c.site μ - H * κ).toNat, by omega, ?_, ?_⟩
    · change _ + (if μ ∈ (c.dirs : Finset (Fin 3)) then 1 else 0) + 1 ≤ H
      rw [he2n]
      omega
    · change axisCoord μ _ ((c.site : Fin 3 → ℤ) : (Fin 3 → ℤ) ⧸ Γ) = _
      rw [axisCoord_mk, ← Int.cast_natCast (R := ZMod (2 * m μ)),
        ZMod.intCast_eq_intCast_iff_dvd_sub]
      refine ⟨-t, ?_⟩
      rw [hm]
      push_cast [Int.toNat_of_nonneg hx0]
      linear_combination (-(H : ℤ)) * ht

omit [Fintype s] [DecidableEq s] [Fintype ((Fin 3 → ℤ) ⧸ Γ)]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ Γ) × SignedPerm (Fin 3)) × s)]
  [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × s)] in
/-- **The torus image of an open coarse cell of `(coordFrame, O, 2H)`**, `O_μ = 0` (`site μ`) or
`-1`, **is the open cell of width `H` of the coordinate frame** with the indices modulo `2N`. -/
theorem torusCell_mem_coordCellCellsOfWidth {H : ℕ} (hm : ∀ μ, m μ = N μ * H) {κ : Fin 3 → ℤ}
    {j : Fin 3 → ℕ} (hj : ∀ μ, ((κ μ : ℤ) : ZMod (2 * N μ)) = (j μ : ZMod (2 * N μ))) {k : ℕ}
    {c : CubicalCell (Fin 3 → ℤ) (Fin 3) k}
    (hc : c ∈ frameCell coordFrame (fun μ ↦ bif site μ then 0 else -1) (2 * H) κ k) :
    torusCell (QuotientAddGroup.mk' Γ) k c ∈ coordCellCellsOfWidth hdvd (fun _ ↦ H) site j :=
  fun μ ↦ torusCell_mem_axisKindSlabCells_coordFrame hdvd μ (hm μ) (site μ) (hj μ) (hc μ)

omit [Fintype s] [DecidableEq s] [Fintype ((Fin 3 → ℤ) ⧸ Γ)]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ Γ) × SignedPerm (Fin 3)) × s)]
  [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × s)] in
/-- The chamber sites over a point of an open cell are in the open cell. -/
theorem mem_coordCellSitesOfWidth_of_mem_coordCellCellsOfWidth {h j : Fin 3 → ℕ}
    {c : CubicalCell ((Fin 3 → ℤ) ⧸ Γ) (Fin 3) 0} (hc : c ∈ coordCellCellsOfWidth hdvd h site j)
    (π : SignedPerm (Fin 3)) : (c.site, π) ∈ coordCellSitesOfWidth hdvd h site j := by
  have hd : (c.dirs : Finset (Fin 3)) = ∅ :=
    Finset.card_eq_zero.1 (Set.powersetCard.card_eq c.dirs)
  intro μ
  have hcμ := hc μ
  cases hs : site μ
  · rw [hs] at hcμ
    obtain ⟨i, hih, hC⟩ := hcμ
    simp only [hd, Finset.notMem_empty, ite_false, add_zero] at hih
    exact ⟨i, hih, hC⟩
  · rw [hs] at hcμ
    obtain ⟨i, hi1, hih, hC⟩ := hcμ
    simp only [hd, Finset.notMem_empty, ite_false, add_zero] at hih
    exact ⟨i, hi1, hih, hC⟩

omit [Fintype s] [DecidableEq s] [Fintype ((Fin 3 → ℤ) ⧸ Γ)]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ Γ) × SignedPerm (Fin 3)) × s)]
  [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × s)] in
/-- **The translate of the box of an open cell of the coordinate frame is a frame cell**: if
`O + 2v = A`, the translation by `v` carries the cells of the box of the open cell `κ` with doubled
offsets `O` and doubled width `W` into the open cell `κ` with doubled offsets `A`. -/
theorem add_site_mem_frameCell_coordFrame {O A v : Fin 3 → ℤ} (hO : ∀ i, O i + 2 * v i = A i)
    (W : ℤ) (κ : Fin 3 → ℤ) {k : ℕ} {c : CubicalCell (Fin 3 → ℤ) (Fin 3) k}
    (hc : c ∈ boxCells coordFrame (fun i ↦ O i + W * κ i) (fun i ↦ O i + W * (κ i + 1)) k) :
    (⟨c.site + v, c.dirs⟩ : CubicalCell (Fin 3 → ℤ) (Fin 3) k) ∈ frameCell coordFrame A W κ k :=
  boxCells_mono (fun i ↦ by linarith [hO i, dotInt_coordFrame i v])
    (fun i ↦ by linarith [hO i, dotInt_coordFrame i v]) (add_site_mem_boxCells hc v)

omit [DecidableEq s] [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × s)] in
open Classical in
/-- **An insertion local in the torus image of a box moves into an open cell of width `H`**: if
the translation by `v` carries the box `(lo, hi)` of the coordinate frame into the open cell `κ`
of `(coordFrame, O, 2H)` (`O_μ = 0` or `-1`), an even insertion local in the torus image of the
box, translated by `v`, is local in the open cell `κ mod 2N` of width `H`. -/
theorem coordCellLocalOfWidth_shiftAut_of_isLocalIns {H : ℕ} (hm : ∀ μ, m μ = N μ * H)
    {κ : Fin 3 → ℤ} {j : Fin 3 → ℕ}
    (hj : ∀ μ, ((κ μ : ℤ) : ZMod (2 * N μ)) = (j μ : ZMod (2 * N μ))) {lo hi : Fin 3 → ℤ}
    {v : Fin 3 → ℤ} (hv : ∀ {k : ℕ} (c : CubicalCell (Fin 3 → ℤ) (Fin 3) k),
      c ∈ boxCells coordFrame lo hi k → (⟨c.site + v, c.dirs⟩ : CubicalCell (Fin 3 → ℤ) (Fin 3) k) ∈
        frameCell coordFrame (fun μ ↦ bif site μ then 0 else -1) (2 * H) κ k)
    {G : ConfigEven s (QuotientAddGroup.mk' Γ) r}
    (hG : IsLocalIns (torusCell (QuotientAddGroup.mk' Γ) 1 '' boxCells coordFrame lo hi 1)
      (torusCell (QuotientAddGroup.mk' Γ) 2 '' boxCells coordFrame lo hi 2)
      {x | ∃ c ∈ boxCells coordFrame lo hi 0, x.1 = QuotientAddGroup.mk' Γ c.site} G) :
    CoordCellLocalOfWidth hdvd (fun _ ↦ H) site s r j
      (shiftAut (QuotientAddGroup.mk' Γ v) G) := by
  have hcell {k : ℕ} {c : CubicalCell ((Fin 3 → ℤ) ⧸ Γ) (Fin 3) k}
      (hc : c ∈ shiftCells (QuotientAddGroup.mk' Γ v)
        (torusCell (QuotientAddGroup.mk' Γ) k '' boxCells coordFrame lo hi k)) :
      c ∈ coordCellCellsOfWidth hdvd (fun _ ↦ H) site j := by
    obtain ⟨c₀, hc₀, he⟩ := hc
    have e : c = torusCell (QuotientAddGroup.mk' Γ) k ⟨c₀.site + v, c₀.dirs⟩ := by
      obtain ⟨x, I⟩ := c
      simp only [torusCell, CubicalCell.mk.injEq] at he ⊢
      refine ⟨?_, he.2.symm⟩
      rw [map_add, he.1, sub_add_cancel]
    rw [e]
    exact torusCell_mem_coordCellCellsOfWidth hdvd hm hj (hv c₀ hc₀)
  refine (IsLocalIns.shiftAut hG _).mono (fun c hc ↦ hcell hc) (fun c hc ↦ hcell hc)
    (fun x hx ↦ ?_)
  obtain ⟨c₀, hc₀, he⟩ := hx
  have hx1 : x.1 - QuotientAddGroup.mk' Γ v = QuotientAddGroup.mk' Γ c₀.site := by
    simpa [siteShift, sub_eq_add_neg] using he
  have h' := hcell (k := 0) (c := ⟨x.1, c₀.dirs⟩) ⟨c₀, hc₀, by
    simp only [torusCell, CubicalCell.mk.injEq, and_true]
    exact hx1.symm⟩
  exact mem_coordCellSitesOfWidth_of_mem_coordCellCellsOfWidth hdvd h' x.2

omit [DecidableEq s] in
/-- **The truncations of an admissible product of an open cell are local in the open cell of width
`H`**: for `F ∈ 𝒜_Λ(Q_κ)` ([QED3, eq:slab-admissible-product], QED3.tex 31a47c5 L1552–1565),
`Q_κ` the open cell `κ` of the coordinate frame with doubled offsets `O` and doubled width `2H`
(`eq:slab-cells` L2018–2023), and `O + 2v = (bif site μ then 0 else -1)_μ`, the evaluation
`ι F^{(R)}` translated by `v` is local in the open cell `κ mod 2N` of width `H`
(`m_μ = N_μ H`). -/
theorem coordCellLocalOfWidth_shiftAut_quotRead_curvatureTrunc (hr : 0 < r) {H : ℕ}
    (hm : ∀ μ, m μ = N μ * H) {O v : Fin 3 → ℤ}
    (hO : ∀ i, O i + 2 * v i = bif site i then 0 else -1) {κ : Fin 3 → ℤ} {j : Fin 3 → ℕ}
    (hj : ∀ μ, ((κ μ : ℤ) : ZMod (2 * N μ)) = (j μ : ZMod (2 * N μ)))
    {Λ : AddSubgroup (Fin 3 → ℤ)}
    {F : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) → ExteriorAlgebra ℂ (CoverGen 2 s →₀ ℂ)}
    (hF : F ∈ admissible s r Λ (realCell coordFrame O (2 * (H : ℤ)) κ)) (R : ℝ)
    {Y : ConfigEven s (QuotientAddGroup.mk' Γ) r}
    (hY : ∀ c, (Y c : ExteriorAlgebra ℂ _) = quotRead (QuotientAddGroup.mk' Γ) r
        (curvatureTrunc (cellsIn (realCell coordFrame O (2 * (H : ℤ)) κ) (1 + 1)) R F) c) :
    CoordCellLocalOfWidth hdvd (fun _ ↦ H) site s r j (shiftAut (QuotientAddGroup.mk' Γ v) Y) :=
  coordCellLocalOfWidth_shiftAut_of_isLocalIns hdvd hm hj
    (fun _ hc ↦ add_site_mem_frameCell_coordFrame hO _ κ hc)
    (isLocalIns_quotRead_curvatureTrunc _ hr hF coordFrame_separates
      (cellsIn_realCell_subset_boxCells coordFrame O _ κ) R hY)

omit [Fintype s] [DecidableEq s] [Fintype ((Fin 3 → ℤ) ⧸ Γ)]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ Γ) × SignedPerm (Fin 3)) × s)]
  [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × s)] in
open Classical in
/-- **The torus image of an open cell, translated, lies in the open cell of width `H`**: for
`O + 2v = (bif site μ then 0 else -1)_μ`, the torus images of the cells of `Q_κ` moved by `v` are
cells of the open cell `κ` of width `H` of the coordinate frame. -/
theorem shiftCells_image_cellsIn_subset_coordCellCellsOfWidth {H : ℕ}
    (hm : ∀ μ, m μ = N μ * H) {O v : Fin 3 → ℤ}
    (hO : ∀ i, O i + 2 * v i = bif site i then 0 else -1) (κ : ∀ i, Fin (2 * N i)) {k : ℕ} :
    shiftCells (QuotientAddGroup.mk' Γ v)
      ((fun σ : CubicalCell (Fin 3 → ℤ) (Fin 3) k ↦
        (⟨QuotientAddGroup.mk' Γ σ.site, σ.dirs⟩ : CubicalCell ((Fin 3 → ℤ) ⧸ Γ) (Fin 3) k)) ''
        cellsIn (realCell coordFrame O (2 * (H : ℤ)) fun i ↦ ((κ i : ℕ) : ℤ)) k) ⊆
      coordCellCellsOfWidth hdvd (fun _ ↦ H) site fun μ ↦ (κ μ : ℕ) := by
  intro τ hτ
  obtain ⟨σ, hσ, e⟩ := hτ
  have hτ' : τ = RandomField.torusCell (QuotientAddGroup.mk' Γ) k ⟨σ.site + v, σ.dirs⟩ := by
    obtain ⟨x, I⟩ := τ
    simp only [CubicalCell.mk.injEq] at e
    simp only [RandomField.torusCell, CubicalCell.mk.injEq]
    refine ⟨?_, e.2.symm⟩
    rw [map_add, e.1, sub_add_cancel]
  rw [hτ']
  exact torusCell_mem_coordCellCellsOfWidth hdvd hm (j := fun i ↦ (κ i : ℕ))
    (fun _ ↦ Int.cast_natCast _) (add_site_mem_frameCell_coordFrame hO _ _
      (cellsIn_realCell_subset_boxCells coordFrame O _ _ _ hσ))

omit [Fintype s] [DecidableEq s] [Fintype ((Fin 3 → ℤ) ⧸ Γ)]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ Γ) × SignedPerm (Fin 3)) × s)]
  [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × s)] in
include hdvd in
/-- **The lattice cells of one open cell inject into the torus** (the cell spans `H < 2m_μ` in
`x_μ` and `2m_μ` divides the periods in `x_μ`). -/
theorem injOn_cellsIn_realCell_coordFrame {H : ℕ} (hm : ∀ μ, m μ = N μ * H) (O : Fin 3 → ℤ)
    (κ : ∀ i, Fin (2 * N i)) {k : ℕ} :
    Set.InjOn (fun σ : CubicalCell (Fin 3 → ℤ) (Fin 3) k ↦
      (⟨QuotientAddGroup.mk' Γ σ.site, σ.dirs⟩ : CubicalCell ((Fin 3 → ℤ) ⧸ Γ) (Fin 3) k))
      (cellsIn (realCell coordFrame O (2 * (H : ℤ)) fun i ↦ ((κ i : ℕ) : ℤ)) k) := by
  intro σ hσ σ' hσ' he
  simp only [CubicalCell.mk.injEq] at he
  have hγ := (QuotientAddGroup.eq).1 he.1
  refine CubicalCell.ext (coordFrame_separates _ _ fun μ ↦ ?_) he.2
  have e := lt_two_mul_dotInt_site_of_mem_cellsIn_realCell hσ μ
  have e' := lt_two_mul_dotInt_site_of_mem_cellsIn_realCell hσ' μ
  simp only [dotInt_coordFrame] at e e' ⊢
  have hd : (H : ℤ) ∣ σ'.site μ - σ.site μ := by
    have h2 := hdvd μ _ hγ
    rw [hm μ] at h2
    obtain ⟨t, ht⟩ := h2
    exact ⟨2 * N μ * t, by simp only [Pi.add_apply, Pi.neg_apply] at ht; push_cast at ht; linarith⟩
  refine eq_of_two_mul_mem_Ioo_of_dvd (A := O μ + 2 * H * ((κ μ : ℕ) : ℤ)) (M := H)
    ⟨e.1, by linarith [e.2]⟩ ⟨e'.1, by linarith [e'.2]⟩ hd

omit [DecidableEq s] in
/-- **The cell integrands of the source's class have growth on their open cell of width `H`**
([QED3, eq:slab-box-growth], QED3.tex 31a47c5 L1484–1487, through eq:slab-admissible-product
L1552–1565): for `F ∈ 𝒜_Λ(Q_κ)` and `O + 2v = (bif site μ then 0 else -1)_μ`, the evaluation `ι F`
translated by `v` has growth `e^{(1/2 - ε) ∑ F_σ²}` on the plaquettes of the open cell `κ` of width
`H`, for one `ε ∈ (0, 1/2]`. -/
theorem exists_isGrowthIns_coordCellCellsOfWidth_shiftAut_quotRead {H : ℕ}
    (hm : ∀ μ, m μ = N μ * H) {O v : Fin 3 → ℤ}
    (hO : ∀ i, O i + 2 * v i = bif site i then 0 else -1) (κ : ∀ i, Fin (2 * N i))
    {Λ : AddSubgroup (Fin 3 → ℤ)}
    {F : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) → ExteriorAlgebra ℂ (CoverGen 2 s →₀ ℂ)}
    (hF : F ∈ admissible s r Λ (realCell coordFrame O (2 * (H : ℤ)) fun i ↦ ((κ i : ℕ) : ℤ))) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧
      ∀ Y : ConfigEven s (QuotientAddGroup.mk' Γ) r,
        (∀ c, (Y c : ExteriorAlgebra ℂ _) = quotRead (QuotientAddGroup.mk' Γ) r F c) →
        IsGrowthIns _ (coordCellCellsOfWidth hdvd (fun _ ↦ H) site fun μ ↦ (κ μ : ℕ)) (1 / 2 - ε)
          (shiftAut (QuotientAddGroup.mk' Γ v) Y) := by
  have hfin : (cellsIn (realCell coordFrame O (2 * (H : ℤ)) fun i ↦ ((κ i : ℕ) : ℤ))
      (1 + 1)).Finite := (finite_boxCells coordFrame_separates _ _ _).subset
    (cellsIn_realCell_subset_boxCells coordFrame O _ _ _)
  obtain ⟨C, ε, hC, hε, hε', hb'⟩ := exists_weightedCoeffNorm_quotRead_le_of_mem_admissible hF
    hfin (QuotientAddGroup.mk' Γ)
  have hπ := injOn_cellsIn_realCell_coordFrame hdvd hm O κ (k := 1 + 1)
  refine ⟨ε, hε, hε', fun Y hY ↦ ?_⟩
  refine IsGrowthIns.mono (IsGrowthIns.shiftAut ⟨C, hC, fun c ↦ ?_⟩ _) (by linarith)
    (shiftCells_image_cellsIn_subset_coordCellCellsOfWidth hdvd hm hO κ)
  rw [hY]
  exact (hb' c).trans_eq (congrArg (fun t ↦ C * Real.exp ((1 / 2 - ε) * t))
    (finsum_mem_comp_eq_sum_indicator_image hfin hπ (fun τ ↦ fieldStrength _ r 1 c τ ^ 2)))

end CoordSourceWidth

/-! ### The wall chessboard of the coordinate tori at the source's class -/

section CoordSourceChessboard

open MeasureTheory.GibbsMeasure (cellMove)

variable {Γ : AddSubgroup (Fin 3 → ℤ)} {m : Fin 3 → ℕ} [∀ μ, NeZero (m μ)]
  (hneg : ∀ μ, Γ.map (axisNeg μ).toAddMonoidHom = Γ)
  (hdvd : ∀ μ, ∀ γ ∈ Γ, ((2 * m μ : ℕ) : ℤ) ∣ γ μ)
  (hmem : ∀ μ, ((2 * m μ : ℕ) : ℤ) • (Pi.single μ 1 : Fin 3 → ℤ) ∈ Γ)
  (h : Fin 3 → ℕ) (site : Fin 3 → Bool) (N : Fin 3 → ℕ) [∀ μ, NeZero (N μ)]
  {s : Type*} [Fintype s] [DecidableEq s] (r : ℝ)
  {γ : Fin 3 → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
  (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
  [Fintype ((Fin 3 → ℤ) ⧸ Γ)] [LinearOrder ((((Fin 3 → ℤ) ⧸ Γ) × SignedPerm (Fin 3)) × s)]
  [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × s)]

omit [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × s)] in
open Classical in
open scoped ComplexOrder in
/-- **The chessboard estimate of the coordinate torus for the cell integrands of growth with local
truncations** (reduction of [QED3, eq:slab-chessboard-rectangular], QED3.tex 31a47c5 L2047–2052,
beyond the bounded class): if each `G_κ` is the limit of `X_{R,κ} = t_{R,κ} · G_κ`
(`|t_{R,κ}| ≤ 1`, `t_{R,κ} = 1` for large `R` at every configuration) of insertions local in the
cells moved by `u`, and `T_{-u} G_κ` has growth `e^{(1/2 - ε) ∑ F²}` on the open cell `κ`, then
`|Z[∏_κ G_κ]| ≤ ∏_κ Z[Fold^u_κ G_κ]^{1/N}` and `Z[Fold^u_κ G_κ] ≥ 0` on `τ_{-u}^* τ_C`: the limit
`R → ∞` of `norm_chamberFunctional_coordTorus_translate_le_prod_cellMove_wallCopy`
(`tendsto_chamberFunctional_prod_of_growth`,
`tendsto_chamberFunctional_prod_coordCellMove_wallCopy`). -/
theorem chamberFunctional_coordTorus_translate_chessboard_of_growth (hm : ∀ μ, m μ = N μ * h μ)
    {w : Fin 4 → ℝ} {ρ : ℝ} (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (M : ℝ) (hr : 0 < r)
    (u : Fin 3 → ℤ) (G : (∀ i, Fin (2 * N i)) → ConfigEven s (QuotientAddGroup.mk' Γ) r)
    {X : ℕ → (∀ i, Fin (2 * N i)) → ConfigEven s (QuotientAddGroup.mk' Γ) r}
    (hX : ∀ R κ, CoordCellLocalOfWidth hdvd h site s r (fun μ ↦ (κ μ : ℕ))
      (shiftAut (QuotientAddGroup.mk' Γ (-u)) (X R κ)))
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2)
    (hG : ∀ κ, IsGrowthIns _ (coordCellCellsOfWidth hdvd h site fun μ ↦ (κ μ : ℕ)) (1 / 2 - ε)
      (shiftAut (QuotientAddGroup.mk' Γ (-u)) (G κ)))
    {t : ℕ → (∀ i, Fin (2 * N i)) →
      Configuration (fun μ ↦ QuotientAddGroup.mk' Γ (Pi.single μ 1)) r 1 → ℝ}
    (ht : ∀ R κ c, (X R κ c).1 = ((t R κ c : ℝ) : ℂ) • (G κ c).1)
    (ht1 : ∀ R κ c, |t R κ c| ≤ 1) (htl : ∀ κ c, ∀ᶠ R in atTop, t R κ c = 1) :
    ((‖chamberFunctional (QuotientAddGroup.mk' Γ) γ w ρ M
          (pullbackLinkField (LatticeIsometry.translate
            (fun μ ↦ QuotientAddGroup.mk' Γ (Pi.single μ 1)) (QuotientAddGroup.mk' Γ (-u)))
            (∏ ν, axisCoordSeam ν (hdvd ν))) r (fun q ↦ ((∏ κ, G κ) q : _))‖ : ℝ) : ℂ) ≤
      ∏ κ, chamberFunctional (QuotientAddGroup.mk' Γ) γ w ρ M
          (pullbackLinkField (LatticeIsometry.translate
            (fun μ ↦ QuotientAddGroup.mk' Γ (Pi.single μ 1)) (QuotientAddGroup.mk' Γ (-u)))
            (∏ ν, axisCoordSeam ν (hdvd ν))) r (fun q ↦ ((∏ κ', cellMove
          (fun c j i x ↦ (shiftAut (QuotientAddGroup.mk' Γ (-u))).symm
            (MeasureTheory.GibbsMeasure.wallCopy
              (coordFrameReflect hneg hdvd hmem site s r hγ hγγ c)
              (coordFrameReflectOne hneg hdvd hmem h site s r hγ hγγ c) ((j : ℕ) : ℤ)
                ((i : ℕ) : ℤ) (shiftAut (QuotientAddGroup.mk' Γ (-u)) x)))
          κ (G κ) κ') q : _)) ^ (1 / ((∏ i, (2 * N i) : ℕ) : ℂ)) ∧
      ∀ κ, 0 ≤ chamberFunctional (QuotientAddGroup.mk' Γ) γ w ρ M
          (pullbackLinkField (LatticeIsometry.translate
            (fun μ ↦ QuotientAddGroup.mk' Γ (Pi.single μ 1)) (QuotientAddGroup.mk' Γ (-u)))
            (∏ ν, axisCoordSeam ν (hdvd ν))) r (fun q ↦ ((∏ κ', cellMove
          (fun c j i x ↦ (shiftAut (QuotientAddGroup.mk' Γ (-u))).symm
            (MeasureTheory.GibbsMeasure.wallCopy
              (coordFrameReflect hneg hdvd hmem site s r hγ hγγ c)
              (coordFrameReflectOne hneg hdvd hmem h site s r hγ hγγ c) ((j : ℕ) : ℤ)
                ((i : ℕ) : ℤ) (shiftAut (QuotientAddGroup.mk' Γ (-u)) x)))
          κ (G κ) κ') q : _)) := by
  have hinv (Y : ConfigEven s (QuotientAddGroup.mk' Γ) r) :
      shiftAut (QuotientAddGroup.mk' Γ u) (shiftAut (QuotientAddGroup.mk' Γ (-u)) Y) = Y := by
    rw [map_neg, shiftAut_neg, MulAut.apply_inv_self]
  choose C hC hCb using fun κ ↦ by
    have h' := IsGrowthIns.shiftAut (hG κ) (QuotientAddGroup.mk' Γ u)
    rw [hinv] at h'
    unfold IsGrowthIns at h'
    exact h'
  have hL := tendsto_chamberFunctional_prod_of_growth (QuotientAddGroup.mk' Γ) γ w ρ M
    (pullbackLinkField (LatticeIsometry.translate
      (fun μ ↦ QuotientAddGroup.mk' Γ (Pi.single μ 1)) (QuotientAddGroup.mk' Γ (-u)))
      (∏ ν, axisCoordSeam ν (hdvd ν))) hr (Y := X) (Y₀ := G)
    (W := fun κ ↦ shiftCells (QuotientAddGroup.mk' Γ u)
      (coordCellCellsOfWidth hdvd h site fun μ ↦ (κ μ : ℕ)))
    (C := ∑ κ, C κ) (ε := ε) (l := atTop) (Eventually.of_forall fun R κ S ↦ by
      have h' := IsLocalIns.shiftAut (hX R κ) (QuotientAddGroup.mk' Γ u)
      rw [hinv] at h'
      exact h'.measurable_repr S)
    (fun κ κ' hκ ↦ Set.disjoint_left.2 fun c h1 h2 ↦ Set.disjoint_left.1
      (disjoint_coordCellCellsOfWidth hdvd h site N (k := 1 + 1) hm hκ) h1 h2)
    (Finset.sum_nonneg fun κ _ ↦ hC κ) hε hε' (Eventually.of_forall fun R κ c ↦
      (weightedCoeffNorm_le_of_eq_smul (ht R κ c) (ht1 R κ c)).trans ((hCb κ c).trans
        (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun j _ ↦ hC j)
          (Finset.mem_univ κ)) (Real.exp_pos _).le)))
    fun c κ ↦ (htl κ c).mono fun R hR ↦
      Subtype.ext (by rw [ht R κ c, hR, Complex.ofReal_one, one_smul])
  have hRHS (κ : ∀ i, Fin (2 * N i)) : Tendsto (fun R : ℕ ↦ chamberFunctional
      (QuotientAddGroup.mk' Γ) γ w ρ M (pullbackLinkField (LatticeIsometry.translate
        (fun μ ↦ QuotientAddGroup.mk' Γ (Pi.single μ 1)) (QuotientAddGroup.mk' Γ (-u)))
        (∏ ν, axisCoordSeam ν (hdvd ν))) r (fun q ↦ ((∏ κ', cellMove
      (fun c j i x ↦ (shiftAut (QuotientAddGroup.mk' Γ (-u))).symm
        (MeasureTheory.GibbsMeasure.wallCopy (coordFrameReflect hneg hdvd hmem site s r hγ hγγ c)
          (coordFrameReflectOne hneg hdvd hmem h site s r hγ hγγ c) ((j : ℕ) : ℤ) ((i : ℕ) : ℤ)
          (shiftAut (QuotientAddGroup.mk' Γ (-u)) x)))
      κ (X R κ) κ') q : _))) atTop (𝓝 (chamberFunctional
      (QuotientAddGroup.mk' Γ) γ w ρ M (pullbackLinkField (LatticeIsometry.translate
        (fun μ ↦ QuotientAddGroup.mk' Γ (Pi.single μ 1)) (QuotientAddGroup.mk' Γ (-u)))
        (∏ ν, axisCoordSeam ν (hdvd ν))) r (fun q ↦ ((∏ κ', cellMove
      (fun c j i x ↦ (shiftAut (QuotientAddGroup.mk' Γ (-u))).symm
        (MeasureTheory.GibbsMeasure.wallCopy (coordFrameReflect hneg hdvd hmem site s r hγ hγγ c)
          (coordFrameReflectOne hneg hdvd hmem h site s r hγ hγγ c) ((j : ℕ) : ℤ) ((i : ℕ) : ℤ)
          (shiftAut (QuotientAddGroup.mk' Γ (-u)) x)))
      κ (G κ) κ') q : _)))) := by
    obtain ⟨φ, hφ⟩ := isScalarPullback_shiftFun (s := s) (r := r)
      (p := QuotientAddGroup.mk' Γ) (QuotientAddGroup.mk' Γ (-u))
    have key := tendsto_chamberFunctional_prod_coordCellMove_wallCopy hneg hdvd hmem h site N r
      hγ hγγ hm w ρ M (∏ ν, axisCoordSeam ν (hdvd ν)) hr (κ₀ := κ)
      (X := fun R ↦ shiftAut (QuotientAddGroup.mk' Γ (-u)) (X R κ))
      (X₀ := shiftAut (QuotientAddGroup.mk' Γ (-u)) (G κ))
      (fun R ↦ hX R κ) hε hε' (hG κ) (t := fun R c ↦ t R κ (φ c))
      (fun R c ↦ hφ (G κ) (X R κ) (t R κ) (ht R κ) c) (fun R c ↦ ht1 R κ (φ c))
      (fun c ↦ htl κ (φ c))
    rw [chamberFunctional_pullback_translate_prod_cellMove N r M hr _ u _ (G κ) κ]
    exact key.congr fun R ↦
      (chamberFunctional_pullback_translate_prod_cellMove N r M hr _ u _ (X R κ) κ).symm
  have hnn (R : ℕ) (κ : ∀ i, Fin (2 * N i)) :=
    chamberFunctional_coordTorus_translate_prod_cellMove_wallCopy_nonneg hneg hdvd hmem h site N r
      hγ hγγ hm hw hρ M hr u (X R) (hX R) κ
  have hN : 0 < (1 / ((∏ i, (2 * N i) : ℕ) : ℂ)).re := by
    have h' : (0 : ℝ) < ((∏ i, (2 * N i) : ℕ) : ℝ) := by
      exact_mod_cast Finset.prod_pos fun i _ ↦ by have := NeZero.pos (N i); omega
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
    positivity
  refine ⟨?_, fun κ ↦ ge_of_tendsto' (hRHS κ) fun R ↦ hnn R κ⟩
  refine le_of_tendsto_of_tendsto' ((Complex.continuous_ofReal.tendsto _).comp hL.norm)
    (tendsto_finsetProd _ fun κ _ ↦ ((Complex.continuousAt_cpow_const_of_re_pos (Or.inl
      (Complex.nonneg_iff.1 (ge_of_tendsto' (hRHS κ) fun R ↦ hnn R κ)).1) hN).tendsto.comp
        (hRHS κ))) fun R ↦ ?_
  exact norm_chamberFunctional_coordTorus_translate_le_prod_cellMove_wallCopy hneg hdvd hmem h site
    N r hγ hγγ hm hw hρ M hr u (X R) (hX R)

open Classical in
open scoped ComplexOrder in
/-- **The chessboard estimate of the coordinate torus at the source's class `𝒜(Q_κ)` with the
source's copies, cells of one width `H`** (reduction of [QED3] `eq:slab-chessboard-rectangular`,
QED3.tex 31a47c5 L2047–2052, with `‖G‖_𝕋 = Z_𝕋[Fold_𝕋 G]^{1/N}` of `eq:slab-chessboard-norm`
L2036–2041, on the coordinate torus `ℤ³ ⧸ Γ`, with the copies of the reflections in the walls,
L2023–2030): for the open cells `Q_κ` of the coordinate frame with doubled offsets
`O_μ = (bif site μ then 0 else -1) + 2u_μ` (the walls of `x_μ` at the site planes `u_μ + H ℤ` or the
link planes `u_μ - ½ + H ℤ`) and doubled width `2H` (`eq:slab-cells` L2018–2023, any `H ≥ 1`),
`m_μ = N_μ H`, and the cell integrands `G_κ = ι F_κ` of the source's class,
`F_κ ∈ 𝒜_{Λ_κ}(Q_κ)` (`eq:slab-admissible-product` L1552–1565),

  `|Z[∏_κ G_κ]| ≤ ∏_κ Z[Fold^u_κ G_κ]^{1/N}` in `ℂ`,  `N = ∏_μ 2N_μ`,

and `Z[Fold^u_κ G_κ] ≥ 0`, on the background `τ_{-u}^* τ_C`, `τ_C` the product of the coordinate
seams (characters `-1`), the folds with the wall copies of the cells `Q_κ`:
`chamberFunctional_coordTorus_translate_chessboard_of_growth` at the truncations `F_κ^{(R)}`
(`coordCellLocalOfWidth_shiftAut_quotRead_curvatureTrunc`,
`exists_quotRead_curvatureTrunc_eq_smul_quotient`) with the growth of `ι F_κ` on its cell
(`exists_isGrowthIns_coordCellCellsOfWidth_shiftAut_quotRead`). Every admissible offset
(`Adm(x_μ) = ½ ℤ`, QED3.tex 31a47c5 L612–613) is one of these (`coordFrame_offset_eq`). The
evaluation here is the unsigned one on `τ_{-u}^* τ_C` with the wall copies; their identification
with the source's character-twisted evaluation (QED3.tex 31a47c5 L776–797) and the source's copies
`coordCellCopy`, and the source statement itself, are
`norm_chamberFunctional_coordTorusRect_source_le_prod_fold` (CoordinateRectangularSource). -/
theorem chamberFunctional_coordTorus_translate_chessboard_of_admissible {H : ℕ}
    (hm : ∀ μ, m μ = N μ * H) {w : Fin 4 → ℝ} {ρ : ℝ} (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1)
    (M : ℝ) (hr : 0 < r) (u : Fin 3 → ℤ) {O : Fin 3 → ℤ}
    (hO : ∀ μ, O μ = (bif site μ then 0 else -1) + 2 * u μ)
    {Λ : (∀ i, Fin (2 * N i)) → AddSubgroup (Fin 3 → ℤ)}
    {F : (∀ i, Fin (2 * N i)) → (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 s →₀ ℂ)}
    (hF : ∀ κ, F κ ∈ admissible s r (Λ κ)
      (realCell coordFrame O (2 * (H : ℤ)) fun i ↦ ((κ i : ℕ) : ℤ)))
    (G : (∀ i, Fin (2 * N i)) → ConfigEven s (QuotientAddGroup.mk' Γ) r)
    (hG : ∀ κ c, (G κ c : ExteriorAlgebra ℂ _) = quotRead (QuotientAddGroup.mk' Γ) r (F κ) c) :
    ((‖chamberFunctional (QuotientAddGroup.mk' Γ) γ w ρ M
          (pullbackLinkField (LatticeIsometry.translate
            (fun μ ↦ QuotientAddGroup.mk' Γ (Pi.single μ 1)) (QuotientAddGroup.mk' Γ (-u)))
            (∏ ν, axisCoordSeam ν (hdvd ν))) r (fun q ↦ ((∏ κ, G κ) q : _))‖ : ℝ) : ℂ) ≤
      ∏ κ, chamberFunctional (QuotientAddGroup.mk' Γ) γ w ρ M
          (pullbackLinkField (LatticeIsometry.translate
            (fun μ ↦ QuotientAddGroup.mk' Γ (Pi.single μ 1)) (QuotientAddGroup.mk' Γ (-u)))
            (∏ ν, axisCoordSeam ν (hdvd ν))) r (fun q ↦ ((∏ κ', cellMove
          (fun c j i x ↦ (shiftAut (QuotientAddGroup.mk' Γ (-u))).symm
            (MeasureTheory.GibbsMeasure.wallCopy
              (coordFrameReflect hneg hdvd hmem site s r hγ hγγ c)
              (coordFrameReflectOne hneg hdvd hmem (fun _ ↦ H) site s r hγ hγγ c) ((j : ℕ) : ℤ)
                ((i : ℕ) : ℤ) (shiftAut (QuotientAddGroup.mk' Γ (-u)) x)))
          κ (G κ) κ') q : _)) ^ (1 / ((∏ i, (2 * N i) : ℕ) : ℂ)) ∧
      ∀ κ, 0 ≤ chamberFunctional (QuotientAddGroup.mk' Γ) γ w ρ M
          (pullbackLinkField (LatticeIsometry.translate
            (fun μ ↦ QuotientAddGroup.mk' Γ (Pi.single μ 1)) (QuotientAddGroup.mk' Γ (-u)))
            (∏ ν, axisCoordSeam ν (hdvd ν))) r (fun q ↦ ((∏ κ', cellMove
          (fun c j i x ↦ (shiftAut (QuotientAddGroup.mk' Γ (-u))).symm
            (MeasureTheory.GibbsMeasure.wallCopy
              (coordFrameReflect hneg hdvd hmem site s r hγ hγγ c)
              (coordFrameReflectOne hneg hdvd hmem (fun _ ↦ H) site s r hγ hγγ c) ((j : ℕ) : ℤ)
                ((i : ℕ) : ℤ) (shiftAut (QuotientAddGroup.mk' Γ (-u)) x)))
          κ (G κ) κ') q : _)) := by
  have hH : 0 < H := by
    have h' := NeZero.pos (m 0)
    rw [hm 0] at h'
    exact Nat.pos_of_ne_zero fun h'' ↦ by simp [h''] at h'
  have hfin (κ : ∀ i, Fin (2 * N i)) : (cellsIn (realCell coordFrame O (2 * (H : ℤ))
      fun i ↦ ((κ i : ℕ) : ℤ)) (1 + 1)).Finite :=
    (finite_boxCells coordFrame_separates _ _ _).subset
      (cellsIn_realCell_subset_boxCells coordFrame O _ _ _)
  obtain ⟨GR, hGR⟩ : ∃ GR : ℕ → (∀ i, Fin (2 * N i)) → ConfigEven s (QuotientAddGroup.mk' Γ) r,
      ∀ R κ c, (GR R κ c : ExteriorAlgebra ℂ _) = quotRead (QuotientAddGroup.mk' Γ) r
        (curvatureTrunc (cellsIn (realCell coordFrame O (2 * (H : ℤ))
          fun i ↦ ((κ i : ℕ) : ℤ)) (1 + 1)) R (F κ)) c :=
    ⟨fun R κ c ↦ ⟨_, quotRead_mem_even (curvatureTrunc_mem_admissible (hfin κ) (hF κ) R) _ c⟩,
      fun _ _ _ ↦ rfl⟩
  have hO' (i : Fin 3) : O i + 2 * (-u) i = bif site i then 0 else -1 := by
    rw [hO i, Pi.neg_apply]
    ring
  choose ε hε hε' hgr using fun κ ↦
    exists_isGrowthIns_coordCellCellsOfWidth_shiftAut_quotRead hdvd hm hO' κ (hF κ)
  obtain ⟨ε₀, hε₀, hε₀', hε₀κ⟩ := exists_pos_le_half_forall_le hε
  choose t ht ht1 htl using fun κ ↦
    exists_quotRead_curvatureTrunc_eq_smul_quotient (Γ := Γ) (r := r) (hfin κ) (F κ)
  exact chamberFunctional_coordTorus_translate_chessboard_of_growth hneg hdvd hmem (fun _ ↦ H)
    site N r hγ hγγ hm hw hρ M hr u G (X := GR)
    (fun R κ ↦ coordCellLocalOfWidth_shiftAut_quotRead_curvatureTrunc hdvd hr hm hO'
      (j := fun i ↦ (κ i : ℕ)) (fun _ ↦ Int.cast_natCast _) (hF κ) R (hGR R κ)) hε₀ hε₀'
    (fun κ ↦ IsGrowthIns.mono_exp (hgr κ (G κ) (hG κ)) (by linarith [hε₀κ κ]))
    (t := fun R κ ↦ t κ R) (fun R κ c ↦ by rw [hGR, hG]; exact ht κ R c)
    (fun R κ c ↦ ht1 κ R c) (fun κ c ↦ htl κ c)

end CoordSourceChessboard

/-- **Every admissible offset of the coordinate frame is an offset of the walls of the frame**:
for doubled offsets `O` (`o_μ = O_μ / 2 ∈ ½ ℤ`, `Adm(x_μ) = ½ ℤ`, QED3.tex 31a47c5 L612–613),
`O_μ = (bif site μ then 0 else -1) + 2 u_μ` with `site μ` the parity of `O_μ` (site planes for
`O_μ` even, link planes for `O_μ` odd) and `u_μ = (O_μ + 1) / 2`. -/
theorem coordFrame_offset_eq (O : Fin 3 → ℤ) (μ : Fin 3) :
    O μ = (bif decide (Even (O μ)) then 0 else -1) + 2 * ((O μ + 1) / 2) := by
  rcases Int.even_or_odd (O μ) with ⟨t, ht⟩ | ⟨t, ht⟩
  · have he : Even (O μ) := ⟨t, ht⟩
    simp only [he, decide_true, Bool.cond_true, zero_add]
    omega
  · have he : ¬Even (O μ) := Int.not_even_iff_odd.2 ⟨t, ht⟩
    simp only [he, decide_false, Bool.cond_false]
    omega

/-- **The coordinate tori satisfy the divisibility hypothesis** of the coordinate frame:
`2m_μ ∣ γ_μ` on `frameLattice coordFrame (2m)` (the witness of `hdvd`; `hneg` is
`map_axisNeg_frameLattice_coordFrame`, `hmem` is `smul_single_mem_frameLattice_coordFrame`). -/
theorem dvd_of_mem_frameLattice_coordFrame {d : ℕ} {m : Fin d → ℕ} (μ : Fin d) {γ : Fin d → ℤ}
    (hγ : γ ∈ frameLattice coordFrame fun ν ↦ ((2 * m ν : ℕ) : ℤ)) :
    ((2 * m μ : ℕ) : ℤ) ∣ γ μ := by
  have h' := mem_frameLattice.1 hγ μ
  rwa [dotInt_coordFrame] at h'

/-- **The coordinate tori contain the periods `2m_μ e_μ`** (the witness of `hmem`). -/
theorem smul_single_mem_frameLattice_coordFrame {d : ℕ} {m : Fin d → ℕ} (μ : Fin d) :
    ((2 * m μ : ℕ) : ℤ) • (Pi.single μ 1 : Fin d → ℤ) ∈
      frameLattice coordFrame fun ν ↦ ((2 * m ν : ℕ) : ℤ) := by
  refine mem_frameLattice.2 fun ν ↦ ?_
  rw [dotInt_coordFrame, Pi.smul_apply, smul_eq_mul]
  by_cases h' : ν = μ
  · subst h'
    simp
  · simp [Pi.single_eq_of_ne h']

end AbelianGauge
