/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.DiagonalTorusWallChessboard
public import GibbsMeasure.Model.AbelianGauge.DiagonalTorusSourceClass

/-!
# The wall chessboard of `D(a, b, 2m)` at the source's class `𝒜(Q_κ)`, cells of any width

The chessboard of `D(a, b, 2m)` with the source's copies (the reflections in the walls,
DiagonalTorusWallChessboard) holds for insertions with bounded coefficients local in the open cells
of any widths. This file passes it to the source's cell integrands `G_κ ∈ 𝒜(Q_κ)` ([QED3]
`eq:slab-admissible-product`, QED3.tex 31a47c5 L1552–1565, box factors of growth
`eq:slab-box-growth` L1484–1487) through the truncations `F^{(R)}` of AdmissibleTruncation and
dominated convergence, as DiagonalTorusSourceClass does for the copies `slabCopy` of even widths.
No translation by one cell enters, so the width `H` of the cells may be odd.

* **The growth on the cells of widths `h`** (`DiagTorusCellGrowthAt`, integer indices modulo `2Nᵢ`)
  is carried by the translations by whole slabs (`DiagTorusCellGrowthAt.shift`), the three frame
  reflections (`IsGrowthIns.diagTorusOfWidth_diagReflectAut`, `…_antidiagReflectAut` through
  `mem_diagTorusCellCellsOfWidth_of_antidiagRefl`, `…_axisLinkReflectAut`), the reflections in the
  walls `1` and the copies (`DiagTorusCellGrowthAt.wallCopy`), and the folds
  (`isGrowthIns_diagTorusCellCellsOfWidth_cellMove_wallCopy`; the cell locality of the folds is
  `diagTorusCellLocalOfWidth_cellMove_wallCopy`).
* **The copies act by a pullback on the scalar factors** (`isScalarPullback_cellMove_wallCopy`,
  words in translations and reflections, `MeasureTheory.GibbsMeasure.wallCopy_induction`); distinct
  cells are disjoint (`disjoint_diagTorusCellCellsOfWidth`), so the folds of the truncations
  converge (`tendsto_chamberFunctional_prod_cellMove_wallCopy`).
* **The source's integrands on the cells of one width `H`, odd or even**: their truncations are
  local (`diagTorusCellLocalOfWidth_shiftAut_quotRead_curvatureTrunc`) and they have growth
  (`exists_isGrowthIns_diagTorusCellCellsOfWidth_shiftAut_quotRead`) in the open cell of width `H`
  of the frame (`torusCell_mem_diagTorusCellCellsOfWidth`).
* **The chessboard** beyond the bounded class
  (`norm_chamberFunctional_diagTorus_translate_le_prod_cellMove_wallCopy_of_growth`, any widths) and
  at the source's class
  (`norm_chamberFunctional_diagTorus_translate_le_prod_cellMove_wallCopy_of_admissible`, one width
  `H ≥ 1`, the copies of the walls with `V₀ = V₁` the translation by `H e₀`):
  reduction of `eq:slab-chessboard-rectangular` (L2047–2052; its identification with the
  source's character-twisted evaluation L776–797 and the source statement are in
  `DiagonalRectangularSource`) on `D(a, b, 2m)` at every admissible offset
  (`o₋, o₊ ∈ ℤ`, `o₃ ∈ ½ ℤ`, QED3.tex 31a47c5 L612–613): the walls of `ℓ₋` at `-1 + H ℤ`
  (`oddMinus`, `o₋ ≢ o₊ (mod 2)`) or `H ℤ` (`o₋ ≡ o₊`), of `x₂` at link planes (`o₃ ∈ 1/2 + ℤ`) or
  site planes (`site`, `o₃ ∈ ℤ`), and their integer translates
  (`norm_chamberFunctional_diagTorus_le_prod_wallCopy_of_admissible_offset`, every `O` with
  `O₀, O₁` even); at odd `H` the offsets `o₋ ≢ o₊` are also the relabelling
  `…_wallCopy_admissible_shift` (DiagonalTorusWallOffsets).

## References

* [QED3] QED3.tex 31a47c5, §4.3, `eq:slab-box-growth` (L1484–1487), `eq:slab-admissible-product`
  (L1552–1565), `eq:slab-cells` (L2018–2030), `eq:slab-chessboard-norm` (L2036–2044),
  `thm:slab-chessboard` (L2045–2072).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology CubicalCochain CubicalCell ExteriorAlgebra AffineSignedPerm
  RandomField

namespace AbelianGauge

open LatticeGauge MirrorHeight

/-! ### The growth on the cells of widths `h` under the reflections of the frame -/

section WidthReflectGrowth

variable (a b m : ℕ) (h : Fin 3 → ℕ) {site oddMinus : Bool} {s : Type*} [Fintype s] [DecidableEq s]
    {r : ℝ}
  {γ : Fin 3 → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
  (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)]
  {η : ℝ}

open Classical in
/-- **The diagonal reflection** in the wall `ℓ₋ = -1` (`oddMinus`) or `ℓ₋ = 0` moves the growth on
the cell `(j₀, j₁, j₂)` of widths `h` to the cell `(2N - 1 - j₀, j₁, j₂)` (`a = N h₀`). -/
theorem _root_.AffineSignedPerm.IsGrowthIns.diagTorusOfWidth_diagReflectAut [NeZero a]
    (hη : 0 ≤ η) {N : ℕ} (ha : a = N * h 0) {j₀ j₁ j₂ : ℕ} (hj₀ : j₀ + 1 ≤ 2 * N)
    {G : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    (hG : IsGrowthIns _ (diagTorusCellCellsOfWidth a b m h site oddMinus j₀ j₁ j₂) η G) :
    IsGrowthIns _ (diagTorusCellCellsOfWidth a b m h site oddMinus (2 * N - 1 - j₀) j₁ j₂) η
      (diagReflectAutAt (m := a) (by decide) (smul_diagonal_mem_diagTorus a b (2 * m))
        (dvd_sub_of_mem_diagTorus a b (2 * m)) hγ hγγ (bif oddMinus then -1 else 0) G) := by
  refine (IsGrowthIns.reflectAut (MirrorHeight.diagonalOf (by decide : (0 : Fin 3) ≠ 1) a
    (smul_diagonal_mem_diagTorus a b (2 * m)) (dvd_sub_of_mem_diagTorus a b (2 * m))
      (bif oddMinus then -1 else 0)).toChamberSplit.refl
    (MirrorHeight.diagonalOf (by decide : (0 : Fin 3) ≠ 1) a
    (smul_diagonal_mem_diagTorus a b (2 * m)) (dvd_sub_of_mem_diagTorus a b (2 * m))
      (bif oddMinus then -1 else 0)).toChamberSplit.normal_dvd hγ hγγ hG).mono hη fun c hc ↦ ?_
  obtain ⟨⟨hA, hB⟩, hC⟩ := hc
  exact ⟨⟨mem_diagSlabCellsAt_of_reflect (dvd_sub_of_mem_diagTorus a b (2 * m)) (by decide)
      (smul_diagonal_mem_diagTorus a b (2 * m)) _ ha hj₀ hA,
    mem_antidiagSlabCells_of_diagReflect (by decide) (smul_diagonal_mem_diagTorus a b (2 * m))
      (dvd_sub_of_mem_diagTorus a b (2 * m)) _ hB⟩,
    mem_axisKindSlabCells_of_diagReflect _ (by decide) (smul_diagonal_mem_diagTorus a b (2 * m))
      (dvd_sub_of_mem_diagTorus a b (2 * m)) (by decide) (by decide) hC⟩

open Classical in
/-- **The coordinate link reflection** in `x₂ = -1/2` moves the growth on the cell `(j₀, j₁, j₂)`
of widths `h` to the cell `(j₀, j₁, 2N - 1 - j₂)` (`m = N h₂`). -/
theorem _root_.AffineSignedPerm.IsGrowthIns.diagTorusOfWidth_axisLinkReflectAut [NeZero m]
    (hη : 0 ≤ η) {N : ℕ} (hm : m = N * h 2) {j₀ j₁ j₂ : ℕ} (hj₂ : j₂ + 1 ≤ 2 * N)
    {G : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    (hG : IsGrowthIns _ (diagTorusCellCellsOfWidth a b m h false oddMinus j₀ j₁ j₂) η G) :
    IsGrowthIns _ (diagTorusCellCellsOfWidth a b m h false oddMinus j₀ j₁ (2 * N - 1 - j₂)) η
      (axisLinkReflectAut (m := m) (map_diagTorus_axisNeg a b (2 * m))
        (dvd_two_of_mem_diagTorus a b (2 * m)) (smul_axis_mem_diagTorus a b m) hγ hγγ G) := by
  refine (IsGrowthIns.reflectAut (axisLinkOf 2 (map_diagTorus_axisNeg a b (2 * m))
    (dvd_two_of_mem_diagTorus a b (2 * m)) (smul_axis_mem_diagTorus a b m)).toChamberSplit.refl
      (axisLinkOf 2 (map_diagTorus_axisNeg a b (2 * m)) (dvd_two_of_mem_diagTorus a b (2 * m))
        (smul_axis_mem_diagTorus a b m)).toChamberSplit.normal_dvd hγ hγγ hG).mono hη
    fun c hc ↦ ?_
  obtain ⟨⟨hA, hB⟩, hC⟩ := hc
  exact ⟨⟨mem_diagSlabCellsAt_of_axisLinkReflect (map_diagTorus_axisNeg a b (2 * m))
      (dvd_two_of_mem_diagTorus a b (2 * m)) (smul_axis_mem_diagTorus a b m) _
      (by decide) (by decide) _ hA,
    mem_antidiagSlabCells_of_axisLinkReflect (map_diagTorus_axisNeg a b (2 * m))
      (dvd_two_of_mem_diagTorus a b (2 * m)) (smul_axis_mem_diagTorus a b m)
      (by decide) (by decide) _ hB⟩,
    mem_axisLinkSlabCells_of_reflect (map_diagTorus_axisNeg a b (2 * m))
      (dvd_two_of_mem_diagTorus a b (2 * m)) (smul_axis_mem_diagTorus a b m) hm hj₂ hC⟩

open Classical in
/-- **The coordinate reflection** in the site plane `x₂ = 0` moves the growth on the cell
`(j₀, j₁, j₂)` of widths `h` to the cell `(j₀, j₁, 2N - 1 - j₂)` (`m = N h₂`). -/
theorem _root_.AffineSignedPerm.IsGrowthIns.diagTorusOfWidth_axisReflectAut [NeZero m]
    (hη : 0 ≤ η) {N : ℕ} (hm : m = N * h 2) {j₀ j₁ j₂ : ℕ} (hj₂ : j₂ + 1 ≤ 2 * N)
    {G : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    (hG : IsGrowthIns _ (diagTorusCellCellsOfWidth a b m h true oddMinus j₀ j₁ j₂) η G) :
    IsGrowthIns _ (diagTorusCellCellsOfWidth a b m h true oddMinus j₀ j₁ (2 * N - 1 - j₂)) η
      (axisReflectAut (m := m) (map_diagTorus_axisNeg a b (2 * m))
        (dvd_two_of_mem_diagTorus a b (2 * m)) (smul_axis_mem_diagTorus a b m) hγ hγγ G) := by
  refine (IsGrowthIns.reflectAut (axisOf 2 (map_diagTorus_axisNeg a b (2 * m))
    (dvd_two_of_mem_diagTorus a b (2 * m)) (smul_axis_mem_diagTorus a b m)).toChamberSplit.refl
      (axisOf 2 (map_diagTorus_axisNeg a b (2 * m)) (dvd_two_of_mem_diagTorus a b (2 * m))
        (smul_axis_mem_diagTorus a b m)).toChamberSplit.normal_dvd hγ hγγ hG).mono hη
    fun c hc ↦ ?_
  obtain ⟨⟨hA, hB⟩, hC⟩ := hc
  exact ⟨⟨mem_diagSlabCellsAt_of_axisReflect (map_diagTorus_axisNeg a b (2 * m))
      (dvd_two_of_mem_diagTorus a b (2 * m)) (smul_axis_mem_diagTorus a b m) _
      (by decide) (by decide) _ hA,
    mem_antidiagSlabCells_of_axisReflect (map_diagTorus_axisNeg a b (2 * m))
      (dvd_two_of_mem_diagTorus a b (2 * m)) (smul_axis_mem_diagTorus a b m)
      (by decide) (by decide) _ hB⟩,
    mem_axisSlabCells_of_reflect (map_diagTorus_axisNeg a b (2 * m))
      (dvd_two_of_mem_diagTorus a b (2 * m)) (smul_axis_mem_diagTorus a b m) hm hj₂ hC⟩

open Classical in
/-- **The antidiagonal reflection** in `ℓ₊ = 0` moves the growth on the cell `(j₀, j₁, j₂)` of
widths `h` to the cell `(j₀, 2N₁ - 1 - j₁, j₂)` (`b = N₁ h₁`;
`mem_diagTorusCellCellsOfWidth_of_antidiagRefl`). -/
theorem _root_.AffineSignedPerm.IsGrowthIns.diagTorusOfWidth_antidiagReflectAut [NeZero b]
    (hη : 0 ≤ η) {N₁ : ℕ} (hb : b = N₁ * h 1) {j₀ j₁ j₂ : ℕ} (hj₁ : j₁ + 1 ≤ 2 * N₁)
    {G : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    (hG : IsGrowthIns _ (diagTorusCellCellsOfWidth a b m h site oddMinus j₀ j₁ j₂) η G) :
    IsGrowthIns _ (diagTorusCellCellsOfWidth a b m h site oddMinus j₀ (2 * N₁ - 1 - j₁) j₂) η
      (antidiagReflectAut a b (2 * m) s hγ hγγ r G) :=
  (IsGrowthIns.reflectAut (antidiagRefl a b (2 * m)) antidiagNormal_dvd hγ hγγ hG).mono hη
    fun _ hc ↦ mem_diagTorusCellCellsOfWidth_of_antidiagRefl a b m h hb hj₁ hc

end WidthReflectGrowth

/-! ### The growth on the cells with integer indices and the wall copies -/

section GrowthAt

variable (a b m : ℕ) (h : Fin 3 → ℕ) (site oddMinus : Bool) (N : Fin 3 → ℕ)
  {s : Type*} [Fintype s] [DecidableEq s] {r : ℝ}
  {γ : Fin 3 → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
  (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)]
  {η : ℝ}

variable (s r) in
/-- **An insertion of growth `e^{η ∑ F²}` on the open cell with integer indices `κ`** of widths `h`
of `D(a, b, 2m)`, the indices read modulo `2Nᵢ` (`IsGrowthIns` on `diagTorusCellCellsOfWidth`; the
class `DiagTorusCellGrowth` for cells of any widths). -/
def DiagTorusCellGrowthAt (η : ℝ) (κ : Fin 3 → ℤ)
    (G : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r) : Prop :=
  IsGrowthIns _ (diagTorusCellCellsOfWidth a b m h site oddMinus ((κ 0 : ZMod (2 * N 0)).val)
    ((κ 1 : ZMod (2 * N 1)).val) ((κ 2 : ZMod (2 * N 2)).val)) η G

variable {site oddMinus}

omit [DecidableEq s] in
/-- **The integer indices of a cell are its indices.** -/
theorem diagTorusCellGrowthAt_natCast_iff [∀ i, NeZero (N i)] (κ : ∀ i, Fin (2 * N i))
    (G : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r) :
    DiagTorusCellGrowthAt a b m h site oddMinus N s r η (fun i ↦ ((κ i : ℕ) : ℤ)) G ↔
      IsGrowthIns _ (diagTorusCellCellsOfWidth a b m h site oddMinus (κ 0) (κ 1) (κ 2)) η G := by
  have e (i : Fin 3) : ((((κ i : ℕ) : ℤ) : ZMod (2 * N i)).val) = κ i := by
    rw [Int.cast_natCast]
    exact ZMod.val_natCast_of_lt (κ i).isLt
  unfold DiagTorusCellGrowthAt
  rw [e 0, e 1, e 2]

omit [DecidableEq s] in
open Classical in
/-- **A translation by whole slabs moves the growth**: if `u₀ - u₁ = k₀ h₀`, `u₀ + u₁ = k₁ h₁` and
`u₂ = k₂ h₂`, the translation by `u` carries the growth on the cell `κ` to the cell `κ + k`. -/
theorem DiagTorusCellGrowthAt.shift [∀ i, NeZero (N i)] (hη : 0 ≤ η) (ha : a = N 0 * h 0)
    (hb : b = N 1 * h 1) (hm : m = N 2 * h 2) {u k : Fin 3 → ℤ} (hu₀ : u 0 - u 1 = k 0 * h 0)
    (hu₁ : u 0 + u 1 = k 1 * h 1) (hu₂ : u 2 = k 2 * h 2) {κ : Fin 3 → ℤ}
    {G : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    (hG : DiagTorusCellGrowthAt a b m h site oddMinus N s r η κ G) :
    DiagTorusCellGrowthAt a b m h site oddMinus N s r η (κ + k) (shiftAut
        (QuotientAddGroup.mk' _ u) G) := by
  refine (IsGrowthIns.shiftAut hG _).mono hη fun c hc ↦ ?_
  obtain ⟨⟨hA, hB⟩, hC⟩ := hc
  exact ⟨⟨mem_diagSlabCellsAt_of_shift_int _ _ ha hu₀ _ hA,
    mem_antidiagSlabCells_of_shift_int _ hb hu₁ _ hB⟩,
    mem_axisKindSlabCells_of_shift_int _ hm hu₂ _ hC⟩

variable [NeZero a] [NeZero b] [NeZero m]

open Classical in
/-- **The frame reflection in the wall `0` of the direction `i` reflects the growth** from the cell
index `κᵢ` to `-1 - κᵢ`. -/
theorem DiagTorusCellGrowthAt.frameReflect [∀ i, NeZero (N i)] (hη : 0 ≤ η) (ha : a = N 0 * h 0)
    (hb : b = N 1 * h 1) (hm : m = N 2 * h 2) (i : Fin 3) {κ : Fin 3 → ℤ}
    {G : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    (hG : DiagTorusCellGrowthAt a b m h site oddMinus N s r η κ G) :
    DiagTorusCellGrowthAt a b m h site oddMinus N s r η (Function.update κ i (-1 - κ i))
      (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus i G) := by
  have hlt (n : ℕ) [NeZero n] (z : ℤ) : (z : ZMod (2 * n)).val + 1 ≤ 2 * n := ZMod.val_lt _
  fin_cases i
  · have h' := IsGrowthIns.diagTorusOfWidth_diagReflectAut a b m h hγ hγγ hη ha
      (hlt (N 0) (κ 0)) hG
    simp only [DiagTorusCellGrowthAt, Fin.zero_eta, Function.update_self,
      Function.update_of_ne (show (1 : Fin 3) ≠ 0 by decide),
      Function.update_of_ne (show (2 : Fin 3) ≠ 0 by decide), val_intCast_neg_one_sub]
    exact h'
  · have h' := IsGrowthIns.diagTorusOfWidth_antidiagReflectAut a b m h hγ hγγ hη hb
      (hlt (N 1) (κ 1)) hG
    simp only [DiagTorusCellGrowthAt, Fin.mk_one, Function.update_self,
      Function.update_of_ne (show (0 : Fin 3) ≠ 1 by decide),
      Function.update_of_ne (show (2 : Fin 3) ≠ 1 by decide), val_intCast_neg_one_sub]
    exact h'
  · cases site
    · have h' := IsGrowthIns.diagTorusOfWidth_axisLinkReflectAut a b m h hγ hγγ hη hm
        (hlt (N 2) (κ 2)) hG
      simp only [DiagTorusCellGrowthAt, Fin.reduceFinMk, Function.update_self,
        Function.update_of_ne (show (0 : Fin 3) ≠ 2 by decide),
        Function.update_of_ne (show (1 : Fin 3) ≠ 2 by decide), val_intCast_neg_one_sub]
      exact h'
    · have h' := IsGrowthIns.diagTorusOfWidth_axisReflectAut a b m h hγ hγγ hη hm
        (hlt (N 2) (κ 2)) hG
      simp only [DiagTorusCellGrowthAt, Fin.reduceFinMk, Function.update_self,
        Function.update_of_ne (show (0 : Fin 3) ≠ 2 by decide),
        Function.update_of_ne (show (1 : Fin 3) ≠ 2 by decide), val_intCast_neg_one_sub]
      exact h'

open Classical in
/-- **The frame reflection in the wall `1` of the direction `i` reflects the growth** from the cell
index `κᵢ` to `1 - κᵢ`. -/
theorem DiagTorusCellGrowthAt.frameReflectOne [∀ i, NeZero (N i)] (hη : 0 ≤ η)
    (ha : a = N 0 * h 0) (hb : b = N 1 * h 1) (hm : m = N 2 * h 2) {v k : Fin 3 → Fin 3 → ℤ}
    (hv : ∀ i, v i 0 - v i 1 = k i 0 * h 0 ∧ v i 0 + v i 1 = k i 1 * h 1 ∧ v i 2 = k i 2 * h 2)
    (hk : ∀ i, k i i = 1) (i : Fin 3) {κ : Fin 3 → ℤ}
    {G : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    (hG : DiagTorusCellGrowthAt a b m h site oddMinus N s r η κ G) :
    DiagTorusCellGrowthAt a b m h site oddMinus N s r η (Function.update κ i (1 - κ i))
      (diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus v i G) := by
  obtain ⟨h₀, h₁, h₂⟩ := hv i
  have h1 := DiagTorusCellGrowthAt.shift a b m h N hη ha hb hm (u := -v i) (k := -k i)
    (by simp only [Pi.neg_apply]; linarith) (by simp only [Pi.neg_apply]; linarith)
    (by simp only [Pi.neg_apply]; linarith) hG
  have h2 := DiagTorusCellGrowthAt.frameReflect a b m h N hγ hγγ hη ha hb hm i h1
  have h3 := DiagTorusCellGrowthAt.shift a b m h N hη ha hb hm h₀ h₁ h₂ h2
  have hinv : (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (v i)) :
      MulAut (ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r))⁻¹ =
        shiftAut (QuotientAddGroup.mk' _ (-v i)) :=
    (eq_inv_of_mul_eq_one_left (by rw [shiftAut_mul, ← map_add, neg_add_cancel, map_zero,
      shiftAut_zero])).symm
  have hκ : Function.update (κ + -k i) i (-1 - (κ + -k i) i) + k i =
      Function.update κ i (1 - κ i) := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp only [Pi.add_apply, Function.update_self, Pi.neg_apply, hk]
      ring
    · simp only [Pi.add_apply, Function.update_of_ne hj, Pi.neg_apply]
      ring
  rw [← hκ]
  change DiagTorusCellGrowthAt a b m h site oddMinus N s r η _ (shiftAut (QuotientAddGroup.mk' _
      (v i))
    (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus i ((shiftAut (QuotientAddGroup.mk'
        (diagTorus a b
      ((2 * m : ℕ) : ℤ)) (v i)) : MulAut (ConfigEven s (QuotientAddGroup.mk' (diagTorus a b
        ((2 * m : ℕ) : ℤ))) r))⁻¹ G)))
  rw [hinv]
  exact h3

open Classical in
/-- **The source's copies carry the growth** ([QED3] QED3.tex 31a47c5 L2025–2030): the copy from
the slab `j` to the slab `j'` of the direction `i` carries the growth on the cell `κ[i ↦ j]` to
the cell `κ[i ↦ j']` (`MeasureTheory.GibbsMeasure.wallCopy_mapsTo`). -/
theorem DiagTorusCellGrowthAt.wallCopy [∀ i, NeZero (N i)] (hη : 0 ≤ η) (ha : a = N 0 * h 0)
    (hb : b = N 1 * h 1) (hm : m = N 2 * h 2) {v k : Fin 3 → Fin 3 → ℤ}
    (hv : ∀ i, v i 0 - v i 1 = k i 0 * h 0 ∧ v i 0 + v i 1 = k i 1 * h 1 ∧ v i 2 = k i 2 * h 2)
    (hk : ∀ i, k i i = 1) (i : Fin 3) (κ : Fin 3 → ℤ) (j j' : ℤ)
    {G : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    (hG : DiagTorusCellGrowthAt a b m h site oddMinus N s r η (Function.update κ i j) G) :
    DiagTorusCellGrowthAt a b m h site oddMinus N s r η (Function.update κ i j')
      (MeasureTheory.GibbsMeasure.wallCopy
          (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus i)
        (diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus v i) j j' G) := by
  refine MeasureTheory.GibbsMeasure.wallCopy_mapsTo (Q := fun j x ↦
    DiagTorusCellGrowthAt a b m h site oddMinus N s r η (Function.update κ i j) x)
    (diagTorusFrameReflectOf_mul_self a b m r hγ hγγ (site := site) (oddMinus := oddMinus) i)
    (MeasureTheory.GibbsMeasure.conj_mul_conj_eq_one
      (diagTorusFrameReflectOf_mul_self a b m r hγ hγγ (site := site) (oddMinus := oddMinus) i))
          (fun j x hx ↦ ?_)
    (fun j x hx ↦ ?_) j j' hG
  · have h' := DiagTorusCellGrowthAt.frameReflect a b m h N hγ hγγ hη ha hb hm i hx
    rwa [Function.update_idem, Function.update_self] at h'
  · have h' := DiagTorusCellGrowthAt.frameReflectOne a b m h N hγ hγγ hη ha hb hm hv hk i hx
    rwa [Function.update_idem, Function.update_self] at h'

end GrowthAt

/-! ### The copies of the cells of widths `h`: locality, growth, scalar factors, disjointness -/

section CopyFold

open MeasureTheory.GibbsMeasure (cellMove)

variable (a b m : ℕ) (h : Fin 3 → ℕ) {site oddMinus : Bool} (N : Fin 3 → ℕ)
  {s : Type*} [Fintype s] [DecidableEq s] (r : ℝ)
  {γ : Fin 3 → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
  (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)]
  [NeZero a] [NeZero b] [NeZero m] [∀ i, NeZero (N i)]

open Classical in
/-- **The source's copies keep the cell locality**: if `G` is local in the open cell `κ₀` of widths
`h` of `D(a, b, 2m)`, its copy `G^{[κ]}` (`cellMove` of `wallCopy`) is local in the open cell `κ`
(`DiagTorusCellLocalAt.wallCopy` in each direction). -/
theorem diagTorusCellLocalOfWidth_cellMove_wallCopy (ha : a = N 0 * h 0) (hb : b = N 1 * h 1)
    (hm : m = N 2 * h 2) {v k : Fin 3 → Fin 3 → ℤ}
    (hv : ∀ i, v i 0 - v i 1 = k i 0 * h 0 ∧ v i 0 + v i 1 = k i 1 * h 1 ∧ v i 2 = k i 2 * h 2)
    (hk : ∀ i, k i i = 1) {κ₀ : ∀ i, Fin (2 * N i)}
    {G : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    (hG : DiagTorusCellLocalOfWidth a b m h site oddMinus s r (κ₀ 0) (κ₀ 1) (κ₀ 2) G) (κ : ∀ i, Fin
        (2 * N
        i)) :
    DiagTorusCellLocalOfWidth a b m h site oddMinus s r (κ 0) (κ 1) (κ 2) (cellMove (fun c j i x ↦
      MeasureTheory.GibbsMeasure.wallCopy (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus c)
        (diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus v c) ((j : ℕ) : ℤ) ((i : ℕ) : ℤ) x)
        κ₀ G κ) :=
  (diagTorusCellLocalAt_natCast_iff a b m h N κ _).1
    (MeasureTheory.GibbsMeasure.cellMove_mapsTo_three (fun c j i x ↦
      MeasureTheory.GibbsMeasure.wallCopy (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus c)
        (diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus v c) j i x)
      (DiagTorusCellLocalAt a b m h site oddMinus N s r)
      (fun i K j x hx ↦ DiagTorusCellLocalAt.wallCopy a b m h N r hγ hγγ ha hb hm hv hk i K (K i) j
        (by rwa [Function.update_eq_self]))
      κ₀ κ ((diagTorusCellLocalAt_natCast_iff a b m h N κ₀ G).2 hG))

open Classical in
/-- **The source's copies carry the growth**: if `G` has growth on the open cell `κ₀` of widths
`h`, its copy `G^{[κ]}` has growth on the open cell `κ` (`DiagTorusCellGrowthAt.wallCopy`). -/
theorem isGrowthIns_diagTorusCellCellsOfWidth_cellMove_wallCopy (ha : a = N 0 * h 0)
    (hb : b = N 1 * h 1) (hm : m = N 2 * h 2) {v k : Fin 3 → Fin 3 → ℤ}
    (hv : ∀ i, v i 0 - v i 1 = k i 0 * h 0 ∧ v i 0 + v i 1 = k i 1 * h 1 ∧ v i 2 = k i 2 * h 2)
    (hk : ∀ i, k i i = 1) {η : ℝ} (hη : 0 ≤ η) {κ₀ : ∀ i, Fin (2 * N i)}
    {G : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    (hG : IsGrowthIns _ (diagTorusCellCellsOfWidth a b m h site oddMinus (κ₀ 0) (κ₀ 1) (κ₀ 2)) η G)
    (κ : ∀ i, Fin (2 * N i)) :
    IsGrowthIns _ (diagTorusCellCellsOfWidth a b m h site oddMinus (κ 0) (κ 1) (κ 2)) η (cellMove
        (fun c j i
        x ↦
      MeasureTheory.GibbsMeasure.wallCopy (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus c)
        (diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus v c) ((j : ℕ) : ℤ) ((i : ℕ) : ℤ) x)
        κ₀ G κ) :=
  (diagTorusCellGrowthAt_natCast_iff a b m h N κ _).1
    (MeasureTheory.GibbsMeasure.cellMove_mapsTo_three (fun c j i x ↦
      MeasureTheory.GibbsMeasure.wallCopy (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus c)
        (diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus v c) j i x)
      (DiagTorusCellGrowthAt a b m h site oddMinus N s r η)
      (fun i K j x hx ↦ DiagTorusCellGrowthAt.wallCopy a b m h N hγ hγγ hη ha hb hm hv hk i K
        (K i) j (by rwa [Function.update_eq_self]))
      κ₀ κ ((diagTorusCellGrowthAt_natCast_iff a b m h N κ₀ G).2 hG))

omit [∀ i, NeZero (N i)]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)] in
open Classical in
include hγ hγγ in
/-- **The source's copies act by a pullback on the scalar factors** (words in the translations and
the reflections of the frame; `MeasureTheory.GibbsMeasure.wallCopy_induction`). -/
theorem isScalarPullback_cellMove_wallCopy (v : Fin 3 → Fin 3 → ℤ) (κ₀ κ : ∀ i, Fin (2 * N i)) :
    IsScalarPullback _ r (fun x : ConfigEven s (QuotientAddGroup.mk'
        (diagTorus a b ((2 * m : ℕ) : ℤ))) r ↦ cellMove (fun c j i x ↦
      MeasureTheory.GibbsMeasure.wallCopy (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus c)
        (diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus v c) ((j : ℕ) : ℤ) ((i : ℕ) : ℤ) x)
        κ₀ x κ) := by
  have hstep (i : Fin 3) (j j' : ℤ) : IsScalarPullback _ r ⇑(MeasureTheory.GibbsMeasure.wallCopy
      (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus i)
          (diagTorusFrameReflectOne a b m s r hγ hγγ
          site oddMinus v i)
        j j') := by
    have hΘ : IsScalarPullback _ r ⇑(diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus i) := by
      fin_cases i
      · exact isScalarPullback_reflectFun _ _ _
      · exact isScalarPullback_reflectFun _ _ _
      · cases site <;> exact isScalarPullback_reflectFun _ _ _
    refine MeasureTheory.GibbsMeasure.wallCopy_induction
      (G := type_of% (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus i))
      (fun e ↦ IsScalarPullback _ r ⇑e) isScalarPullback_id (fun x y hx hy ↦ hy.comp hx)
      (diagTorusFrameReflectOf_mul_self a b m r hγ hγγ (site := site) (oddMinus := oddMinus) i)
      (MeasureTheory.GibbsMeasure.conj_mul_conj_eq_one
        (diagTorusFrameReflectOf_mul_self a b m r hγ hγγ (site := site)
            (oddMinus := oddMinus) i)) hΘ ?_ j j'
    exact (isScalarPullback_shiftFun _).comp (hΘ.comp (isScalarPullback_shiftFun _))
  have e : (fun x : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r ↦
      cellMove (fun c j i x ↦ MeasureTheory.GibbsMeasure.wallCopy
        (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus c)
            (diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus v c)
          ((j : ℕ) : ℤ) ((i : ℕ) : ℤ) x) κ₀ x κ) =
      ⇑(MeasureTheory.GibbsMeasure.wallCopy
          (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus 2)
        (diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus v 2) ((κ₀ 2 : ℕ) : ℤ)
            ((κ 2 : ℕ) : ℤ)) ∘
      ⇑(MeasureTheory.GibbsMeasure.wallCopy
          (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus 1)
        (diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus v 1) ((κ₀ 1 : ℕ) : ℤ)
            ((κ 1 : ℕ) : ℤ)) ∘
      ⇑(MeasureTheory.GibbsMeasure.wallCopy
          (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus 0)
        (diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus v 0) ((κ₀ 0 : ℕ) : ℤ)
            ((κ 0 : ℕ) : ℤ)) := by
    funext x
    rfl
  rw [e]
  exact ((hstep 0 _ _).comp (hstep 1 _ _)).comp (hstep 2 _ _)

end CopyFold

open Classical in
/-- Distinct open diagonal slabs `j, j' < 2N` with walls at `o + h ℤ` (`m = N h`) have no common
cell (`eq_of_mem_diagSlabCells` is `o = 0`). -/
theorem _root_.LatticeGauge.eq_of_mem_diagSlabCellsAt {n : ℕ} {Γ : AddSubgroup (Fin (n + 1) → ℤ)}
    {τ σ : Fin (n + 1)} {m : ℕ} (hdvd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ) (o : ℤ) {h N j j' : ℕ}
    (hm : m = N * h) (hj : j < 2 * N) (hj' : j' < 2 * N) {k : ℕ}
    {c : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) k}
    (hc : c ∈ diagSlabCellsAt hdvd o h j) (hc' : c ∈ diagSlabCellsAt hdvd o h j') : j = j' := by
  obtain ⟨i, -, hi, e⟩ := hc
  obtain ⟨i', -, hi', e'⟩ := hc'
  rw [e] at e'
  subst hm
  simp only [add_assoc] at e'
  exact Nat.eq_of_natCast_mul_add_eq (by omega) (by omega) hj hj' e'

section WidthDisjoint

variable {a b m : ℕ} {h : Fin 3 → ℕ} {site oddMinus : Bool} {N : Fin 3 → ℕ}

/-- **Distinct open cells of widths `h` of `D(a, b, 2m)` have no common cell**
(`a = N₀ h₀`, `b = N₁ h₁`, `m = N₂ h₂`, `0 ≤ κᵢ < 2Nᵢ`). -/
theorem disjoint_diagTorusCellCellsOfWidth (ha : a = N 0 * h 0) (hb : b = N 1 * h 1)
    (hm : m = N 2 * h 2) {κ κ' : ∀ i, Fin (2 * N i)} (hκ : κ ≠ κ') {k : ℕ} :
    Disjoint (diagTorusCellCellsOfWidth a b m h site oddMinus (κ 0) (κ 1) (κ 2) (k := k))
      (diagTorusCellCellsOfWidth a b m h site oddMinus (κ' 0) (κ' 1) (κ' 2)) := by
  refine Set.disjoint_left.2 fun c hc hc' ↦ hκ (funext fun i ↦ Fin.ext ?_)
  fin_cases i
  · exact eq_of_mem_diagSlabCellsAt _ _ ha (κ 0).isLt (κ' 0).isLt hc.1.1 hc'.1.1
  · exact eq_of_mem_antidiagSlabCells _ hb (κ 1).isLt (κ' 1).isLt hc.1.2 hc'.1.2
  · exact eq_of_mem_axisLinkSlabCells _ hm (κ 2).isLt (κ' 2).isLt
      (mem_axisLinkSlabCells_of_mem_axisKindSlabCells _ hc.2)
      (mem_axisLinkSlabCells_of_mem_axisKindSlabCells _ hc'.2)

end WidthDisjoint

/-! ### The limit of the folds of the truncations -/

section WallFoldLimit

open MeasureTheory.GibbsMeasure (cellMove)

variable (a b m : ℕ) (h : Fin 3 → ℕ) {site oddMinus : Bool} (N : Fin 3 → ℕ)
  {s : Type*} [Fintype s] [DecidableEq s] (r : ℝ)
  {γ : Fin 3 → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
  (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)]
  [NeZero a] [NeZero b] [NeZero m] [∀ i, NeZero (N i)]

open Classical in
/-- **The folds of the truncations converge to the fold, with the source's copies of the
reflections in the walls** (dominated convergence): if `X_R = t_R · X₀` with `|t_R| ≤ 1`,
`t_R → 1` eventually at every configuration, the `X_R` local in the open cell `κ₀` of widths `h`
and `X₀` of growth `e^{(1/2 - ε) ∑ F²}` on it, then `Z_τ[Fold_{κ₀} X_R] → Z_τ[Fold_{κ₀} X₀]`
(`isScalarPullback_cellMove_wallCopy`, `isGrowthIns_diagTorusCellCellsOfWidth_cellMove_wallCopy`,
`disjoint_diagTorusCellCellsOfWidth`). -/
theorem tendsto_chamberFunctional_prod_cellMove_wallCopy (ha : a = N 0 * h 0)
    (hb : b = N 1 * h 1) (hm : m = N 2 * h 2) {v k : Fin 3 → Fin 3 → ℤ}
    (hv : ∀ i, v i 0 - v i 1 = k i 0 * h 0 ∧ v i 0 + v i 1 = k i 1 * h 1 ∧ v i 2 = k i 2 * h 2)
    (hk : ∀ i, k i i = 1) (w : Fin 4 → ℝ) (ρ M : ℝ)
    (τ : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) (Fin 3) 1 → Circle)
    (hr : 0 < r) {κ₀ : ∀ i, Fin (2 * N i)}
    {X : ℕ → ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    {X₀ : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    (hX : ∀ R, DiagTorusCellLocalOfWidth a b m h site oddMinus s r (κ₀ 0) (κ₀ 1) (κ₀ 2) (X R))
        {ε : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1 / 2)
    (hX₀ : IsGrowthIns _ (diagTorusCellCellsOfWidth a b m h site oddMinus (κ₀ 0) (κ₀ 1) (κ₀ 2))
        (1 / 2 - ε)
        X₀)
    {t : ℕ → Configuration (fun μ ↦ QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
      (Pi.single μ 1)) r 1 → ℝ}
    (ht : ∀ R c, (X R c).1 = ((t R c : ℝ) : ℂ) • (X₀ c).1)
    (ht1 : ∀ R c, |t R c| ≤ 1) (htl : ∀ c, ∀ᶠ R in atTop, t R c = 1) :
    Tendsto (fun R ↦ chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w
        ρ M τ r (fun q ↦ ((∏ κ', cellMove (fun c j i x ↦
          MeasureTheory.GibbsMeasure.wallCopy
              (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus c)
            (diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus v c) ((j : ℕ) : ℤ)
                ((i : ℕ) : ℤ) x)
          κ₀ (X R) κ') q : _))) atTop
      (𝓝 (chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M τ r
        (fun q ↦ ((∏ κ', cellMove (fun c j i x ↦
          MeasureTheory.GibbsMeasure.wallCopy
              (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus c)
            (diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus v c) ((j : ℕ) : ℤ)
                ((i : ℕ) : ℤ) x)
          κ₀ X₀ κ') q : _)))) := by
  choose φ hφ using fun κ' ↦ by
    have h := isScalarPullback_cellMove_wallCopy a b m N r hγ hγγ (site := site)
        (oddMinus := oddMinus) v κ₀ κ'
    unfold IsScalarPullback at h
    exact h
  have hη : 0 ≤ 1 / 2 - ε := by linarith
  choose C hC hCb using fun κ' ↦ by
    have h := isGrowthIns_diagTorusCellCellsOfWidth_cellMove_wallCopy a b m h N r hγ hγγ ha hb hm
      hv hk hη hX₀ κ'
    unfold IsGrowthIns at h
    exact h
  refine tendsto_chamberFunctional_prod_of_growth _ γ w ρ M τ hr
    (W := fun κ' ↦ diagTorusCellCellsOfWidth a b m h site oddMinus (κ' 0) (κ' 1) (κ' 2))
        (C := ∑ κ', C κ')
    (ε := ε) (Eventually.of_forall fun R κ' S ↦ ?_)
    (fun κ' κ'' hκ ↦ disjoint_diagTorusCellCellsOfWidth ha hb hm hκ)
    (Finset.sum_nonneg fun κ' _ ↦ hC κ') hε hε' (Eventually.of_forall fun R κ' c ↦ ?_)
    fun c κ' ↦ ?_
  · exact (diagTorusCellLocalOfWidth_cellMove_wallCopy a b m h N r hγ hγγ ha hb hm hv hk (hX R)
      κ').measurable_repr S
  · exact (weightedCoeffNorm_le_of_eq_smul (hφ κ' X₀ (X R) (t R) (ht R) c) (ht1 _ _)).trans
      ((hCb κ' c).trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun j _ ↦ hC j)
        (Finset.mem_univ κ')) (Real.exp_pos _).le))
  · filter_upwards [htl (φ κ' c)] with R hR
    exact Subtype.ext ((hφ κ' X₀ (X R) (t R) (ht R) c).trans
      (by rw [hR, Complex.ofReal_one, one_smul]))

end WallFoldLimit

/-! ### The source's cell integrands on the cells of one width `H`, odd or even -/

section SourceWidth

variable {a b m : ℕ} {site oddMinus : Bool} {N : Fin 3 → ℕ} {s : Type*} [Fintype s] [DecidableEq s]
    {r : ℝ}
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)]
  [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × s)]

omit [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))] in
/-- **The torus image of an open coarse slab in the direction `ℓ₋` with walls at `o + H ℤ`**
(`2o + 2Hκ < 2ℓ₋ < 2o + 2H(κ + 1)`) is the open diagonal slab with walls at `o + H ℤ` of the frame
(`torusCell_mem_diagSlabCells` is `o = 0`). -/
theorem torusCell_mem_diagSlabCellsAt {H M : ℕ} (ha : a = M * H) (o : ℤ) {κ : ℤ} {j : ℕ}
    (hj : ((κ : ℤ) : ZMod (2 * M)) = (j : ZMod (2 * M))) {k : ℕ}
    {c : CubicalCell (Fin 3 → ℤ) (Fin 3) k}
    (hc : c ∈ slabCells (diagFrame 0) (2 * o + 2 * H * κ) (2 * o + 2 * H * (κ + 1)) k) :
    torusCell (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) k c ∈
      diagSlabCellsAt (dvd_sub_of_mem_diagTorus a b (2 * m)) o H j := by
  obtain ⟨h1, h2⟩ := hc
  rw [cellMin_diagFrame_zero] at h1
  rw [cellMax_diagFrame_zero] at h2
  obtain ⟨t, ht⟩ := dvd_sub_of_intCast_eq_natCast hj
  push_cast at ht
  obtain ⟨e0, he0, he0n, he0z⟩ := exists_ite_eq ((0 : Fin 3) ∈ (c.dirs : Finset (Fin 3)))
  obtain ⟨e1, he1, he1n, he1z⟩ := exists_ite_eq ((1 : Fin 3) ∈ (c.dirs : Finset (Fin 3)))
  rw [he1z] at h1
  rw [he0z] at h2
  have hx : (1 : ℤ) ≤ c.site 0 - c.site 1 - e1 - o - H * κ := by nlinarith
  have hy : c.site 0 - c.site 1 + e0 + 1 ≤ o + H * κ + H := by nlinarith
  refine ⟨(c.site 0 - c.site 1 - e1 - o - H * κ).toNat, ?_, ?_, ?_⟩
  · omega
  · change _ + (if (0 : Fin 3) ∈ (c.dirs : Finset (Fin 3)) then 1 else 0) +
      (if (1 : Fin 3) ∈ (c.dirs : Finset (Fin 3)) then 1 else 0) + 1 ≤ H
    rw [he0n, he1n]
    omega
  · change diagCoord 0 1 o _
        ((c.site : Fin 3 → ℤ) : (Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) =
      ((j * H + (c.site 0 - c.site 1 - e1 - o - H * κ).toNat +
        (if (1 : Fin 3) ∈ (c.dirs : Finset (Fin 3)) then 1 else 0) : ℕ) : ZMod (2 * a))
    rw [diagCoord_mk, he1n, ← Int.cast_natCast (R := ZMod (2 * a)),
      ZMod.intCast_eq_intCast_iff_dvd_sub]
    refine ⟨-t, ?_⟩
    have hnn : 0 ≤ c.site 0 - c.site 1 - e1 - o - H * κ := by omega
    rw [ha]
    push_cast [Int.toNat_of_nonneg hnn]
    linear_combination (-(H : ℤ)) * ht

omit [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))] in
/-- **The torus image of an open coarse slab in the direction `x₂` between the site planes
`x₂ ∈ H ℤ`** is the open slab of `x₂` of the frame (the link-plane case is
`torusCell_mem_axisLinkSlabCells`). -/
theorem torusCell_mem_axisSlabCells {H M : ℕ} (hm : m = M * H) {κ : ℤ} {j : ℕ}
    (hj : ((κ : ℤ) : ZMod (2 * M)) = (j : ZMod (2 * M))) {k : ℕ}
    {c : CubicalCell (Fin 3 → ℤ) (Fin 3) k}
    (hc : c ∈ slabCells (diagFrame 2) (2 * H * κ) (2 * H * (κ + 1)) k) :
    torusCell (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) k c ∈
      axisSlabCells (dvd_two_of_mem_diagTorus a b (2 * m)) H j := by
  obtain ⟨h1, h2⟩ := hc
  rw [cellMin_diagFrame_two] at h1
  rw [cellMax_diagFrame_two] at h2
  obtain ⟨t, ht⟩ := dvd_sub_of_intCast_eq_natCast hj
  push_cast at ht
  obtain ⟨e2, he2, he2n, he2z⟩ := exists_ite_eq ((2 : Fin 3) ∈ (c.dirs : Finset (Fin 3)))
  rw [he2z, show (2 : ℤ) * H * (κ + 1) = 2 * (H * κ) + 2 * H by ring] at h2
  rw [show (2 : ℤ) * H * κ = 2 * (H * κ) by ring] at h1
  have hx : (1 : ℤ) ≤ c.site 2 - H * κ := by omega
  have hx0 : (0 : ℤ) ≤ c.site 2 - H * κ := by omega
  have hy : c.site 2 + e2 + 1 ≤ H * κ + H := by omega
  refine ⟨(c.site 2 - H * κ).toNat, by omega, ?_, ?_⟩
  · change _ + (if (2 : Fin 3) ∈ (c.dirs : Finset (Fin 3)) then 1 else 0) + 1 ≤ H
    rw [he2n]
    omega
  · change axisCoord 2 _ ((c.site : Fin 3 → ℤ) : (Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) = _
    rw [axisCoord_mk, ← Int.cast_natCast (R := ZMod (2 * m)),
      ZMod.intCast_eq_intCast_iff_dvd_sub]
    refine ⟨-t, ?_⟩
    rw [hm]
    push_cast [Int.toNat_of_nonneg hx0]
    linear_combination (-(H : ℤ)) * ht

omit [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))] in
/-- **The torus image of an open coarse cell of `(diagFrame, (O₀, 0, O₂), 2H)`**, `O₀ = -2`
(`oddMinus`) or `0`, `O₂ = -1` or (`site`) `0`, **is the open cell of
width `H` of the frame of `D(a, b, 2m)`** with the indices modulo `2N`, for every `H` (the case
`H = 2g₀ = 2g₁ = g₂` is `torusCell_mem_diagTorusCellCells`). -/
theorem torusCell_mem_diagTorusCellCellsOfWidth {H : ℕ} (ha : a = N 0 * H) (hb : b = N 1 * H)
    (hm : m = N 2 * H) {κ : Fin 3 → ℤ} {j : Fin 3 → ℕ}
    (hj : ∀ i, ((κ i : ℤ) : ZMod (2 * N i)) = (j i : ZMod (2 * N i))) {k : ℕ}
    {c : CubicalCell (Fin 3 → ℤ) (Fin 3) k}
    (hc : c ∈ frameCell diagFrame ![bif oddMinus then -2 else 0, 0, bif site then 0 else -1]
        (2 * H) κ k) :
    torusCell (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) k c ∈
      diagTorusCellCellsOfWidth a b m ![H, H, H] site oddMinus (j 0) (j 1) (j 2) := by
  have hc0 := hc 0
  have hc1 := hc 1
  have hc2 := hc 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, zero_add] at hc0 hc1 hc2
  refine ⟨⟨torusCell_mem_diagSlabCellsAt ha _ (hj 0) ?_,
    torusCell_mem_antidiagSlabCells hb (hj 1) ?_⟩, ?_⟩
  · convert hc0 using 2 <;> cases oddMinus <;> simp
  · convert hc1 using 2
  · cases site
    · simp only [Bool.cond_false] at hc2
      exact torusCell_mem_axisLinkSlabCells hm (hj 2) (by convert hc2 using 2)
    · simp only [Bool.cond_true, zero_add] at hc2
      exact torusCell_mem_axisSlabCells hm (hj 2) (by convert hc2 using 2)

omit [Fintype s] [DecidableEq s] [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)]
  [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × s)] in
/-- The chamber sites over a point of an open cell of widths `h` are in the open cell. -/
theorem mem_diagTorusCellSitesOfWidth_of_mem_diagTorusCellCellsOfWidth {h : Fin 3 → ℕ}
    {j₀ j₁ j₂ : ℕ} {c : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) (Fin 3) 0}
    (hc : c ∈ diagTorusCellCellsOfWidth a b m h site oddMinus j₀ j₁ j₂) (π : SignedPerm (Fin 3)) :
    (c.site, π) ∈ diagTorusCellSitesOfWidth a b m h site oddMinus j₀ j₁ j₂ := by
  have hd : (c.dirs : Finset (Fin 3)) = ∅ :=
    Finset.card_eq_zero.1 (Set.powersetCard.card_eq c.dirs)
  obtain ⟨⟨⟨i, hi1, hih, hA⟩, ⟨i', hi1', hih', hB⟩⟩, hC⟩ := hc
  simp only [hd, Finset.notMem_empty, ite_false, add_zero] at hih hih' hA
  refine ⟨⟨⟨i, hi1, hih, hA⟩, ⟨i', hi1', hih', hB⟩⟩, ?_⟩
  cases site
  · obtain ⟨i'', hih'', hC⟩ := hC
    simp only [hd, Finset.notMem_empty, ite_false, add_zero] at hih''
    exact ⟨i'', hih'', hC⟩
  · obtain ⟨i'', hi1'', hih'', hC⟩ := hC
    simp only [hd, Finset.notMem_empty, ite_false, add_zero] at hih''
    exact ⟨i'', hi1'', hih'', hC⟩

omit [DecidableEq s] [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × s)] in
open Classical in
/-- **An insertion local in the torus image of a box moves into an open cell of width `H`** (the
case `H = 2g₀ = 2g₁ = g₂` is `diagTorusCellLocal_shiftAut_of_isLocalIns`): if the translation by
`v` carries the box `(lo, hi)` of the diagonal frame into the open cell `κ` of
`(diagFrame, (O₀, 0, O₂), 2H)` (`O₀ = -2` or `0`, `O₂ = -1` or `0`), an even insertion local in the
torus image of the box, translated by
`v`, is local in the open cell `κ mod 2N` of width `H` of the frame of `D(a, b, 2m)`. -/
theorem diagTorusCellLocalOfWidth_shiftAut_of_isLocalIns {H : ℕ} (ha : a = N 0 * H)
    (hb : b = N 1 * H) (hm : m = N 2 * H) {κ : Fin 3 → ℤ} {j : Fin 3 → ℕ}
    (hj : ∀ i, ((κ i : ℤ) : ZMod (2 * N i)) = (j i : ZMod (2 * N i))) {lo hi : Fin 3 → ℤ}
    {v : Fin 3 → ℤ} (hv : ∀ {k : ℕ} (c : CubicalCell (Fin 3 → ℤ) (Fin 3) k),
      c ∈ boxCells diagFrame lo hi k → (⟨c.site + v, c.dirs⟩ : CubicalCell (Fin 3 → ℤ) (Fin 3) k) ∈
        frameCell diagFrame ![bif oddMinus then -2 else 0, 0, bif site then 0 else -1] (2 * H) κ k)
    {G : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    (hG : IsLocalIns
      (torusCell (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) 1 ''
        boxCells diagFrame lo hi 1)
      (torusCell (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) 2 ''
        boxCells diagFrame lo hi 2)
      {x | ∃ c ∈ boxCells diagFrame lo hi 0,
        x.1 = QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) c.site} G) :
    DiagTorusCellLocalOfWidth a b m ![H, H, H] site oddMinus s r (j 0) (j 1) (j 2)
      (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) v) G) := by
  have hcell {k : ℕ} {c : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) (Fin 3) k}
      (hc : c ∈ shiftCells (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) v)
        (torusCell (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) k ''
          boxCells diagFrame lo hi k)) :
      c ∈ diagTorusCellCellsOfWidth a b m ![H, H, H] site oddMinus (j 0) (j 1) (j 2) := by
    obtain ⟨c₀, hc₀, he⟩ := hc
    have e : c = torusCell (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) k
        ⟨c₀.site + v, c₀.dirs⟩ := by
      obtain ⟨x, I⟩ := c
      simp only [torusCell, CubicalCell.mk.injEq] at he ⊢
      refine ⟨?_, he.2.symm⟩
      rw [map_add, he.1, sub_add_cancel]
    rw [e]
    exact torusCell_mem_diagTorusCellCellsOfWidth ha hb hm hj (hv c₀ hc₀)
  refine (IsLocalIns.shiftAut hG _).mono (fun c hc ↦ hcell hc) (fun c hc ↦ hcell hc)
    (fun x hx ↦ ?_)
  obtain ⟨c₀, hc₀, he⟩ := hx
  have hx1 : x.1 - QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) v =
      QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) c₀.site := by
    simpa [siteShift, sub_eq_add_neg] using he
  have h := hcell (k := 0) (c := ⟨x.1, c₀.dirs⟩) ⟨c₀, hc₀, by
    simp only [torusCell, CubicalCell.mk.injEq, and_true]
    exact hx1.symm⟩
  exact mem_diagTorusCellSitesOfWidth_of_mem_diagTorusCellCellsOfWidth h x.2

omit [DecidableEq s] in
/-- **The truncations of an admissible product of an open cell are local in the open cell of width
`H` of the frame, for every `H`** (the case `H = 2g₀ = 2g₁ = g₂` is
`diagTorusCellLocal_shiftAut_quotRead_curvatureTrunc`): for `F ∈ 𝒜_Γ(Q_κ)` ([QED3,
eq:slab-admissible-product], QED3.tex 31a47c5 L1552–1565), `Q_κ` the open cell `κ` of the diagonal
frame with doubled offsets `O` and doubled width `2H` (`eq:slab-cells` L2018–2023), and
`O + 2 ℓ(v) = (O₀, 0, O₂)` (`O₀ = -2` or `0`, `O₂ = -1` or `0`), the evaluation `ι F^{(R)}` on
`D(a, b, 2m)`, translated by `v`, is local
in the open cell `κ mod 2N` of width `H` (`a = N₀ H`, `b = N₁ H`, `m = N₂ H`). -/
theorem diagTorusCellLocalOfWidth_shiftAut_quotRead_curvatureTrunc (hr : 0 < r) {H : ℕ}
    (ha : a = N 0 * H) (hb : b = N 1 * H) (hm : m = N 2 * H) {O v : Fin 3 → ℤ}
    (hO : ∀ i, O i + 2 * dotInt (diagFrame i) v =
        ![bif oddMinus then -2 else 0, 0, bif site then 0 else -1] i) {κ : Fin 3 →
        ℤ}
    {j : Fin 3 → ℕ} (hj : ∀ i, ((κ i : ℤ) : ZMod (2 * N i)) = (j i : ZMod (2 * N i)))
    {Γ : AddSubgroup (Fin 3 → ℤ)}
    {F : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) → ExteriorAlgebra ℂ (CoverGen 2 s →₀ ℂ)}
    (hF : F ∈ admissible s r Γ (realCell diagFrame O (2 * (H : ℤ)) κ)) (R : ℝ)
    {Y : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    (hY : ∀ c, (Y c : ExteriorAlgebra ℂ _) =
      quotRead (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r
        (curvatureTrunc (cellsIn (realCell diagFrame O (2 * (H : ℤ)) κ) (1 + 1)) R F) c) :
    DiagTorusCellLocalOfWidth a b m ![H, H, H] site oddMinus s r (j 0) (j 1) (j 2)
      (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) v) Y) :=
  diagTorusCellLocalOfWidth_shiftAut_of_isLocalIns ha hb hm hj
    (fun _ hc ↦ add_site_mem_frameCell_of_mem_boxCells hO _ κ hc)
    (isLocalIns_quotRead_curvatureTrunc _ hr hF diagFrame_separates
      (cellsIn_realCell_subset_boxCells diagFrame O _ κ) R hY)

omit [Fintype s] [DecidableEq s] [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)]
  [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × s)] in
open Classical in
/-- **The torus image of an open cell, translated, lies in the open cell of width `H` of the
frame**, for every `H`: for `O + 2 ℓ(v) = (O₀, 0, O₂)` (`O₀ = -2` or `0`, `O₂ = -1` or `0`), the
torus images of the cells of `Q_κ` moved
by `v` are cells of the open cell `κ` of width `H` of `D(a, b, 2m)`. -/
theorem shiftCells_image_cellsIn_subset_diagTorusCellCellsOfWidth {H : ℕ} (ha : a = N 0 * H)
    (hb : b = N 1 * H) (hm : m = N 2 * H) {O v : Fin 3 → ℤ}
    (hO : ∀ i, O i + 2 * dotInt (diagFrame i) v =
        ![bif oddMinus then -2 else 0, 0, bif site then 0 else -1] i) (κ : ∀ i, Fin
        (2 * N i))
    {k : ℕ} :
    shiftCells (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) v)
      ((fun σ : CubicalCell (Fin 3 → ℤ) (Fin 3) k ↦
        (⟨QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) σ.site, σ.dirs⟩ :
          CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) (Fin 3) k)) ''
        cellsIn (realCell diagFrame O (2 * (H : ℤ)) fun i ↦ ((κ i : ℕ) : ℤ)) k) ⊆
      diagTorusCellCellsOfWidth a b m ![H, H, H] site oddMinus (κ 0) (κ 1) (κ 2) := by
  intro τ hτ
  obtain ⟨σ, hσ, e⟩ := hτ
  have hτ' : τ = RandomField.torusCell (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
      k ⟨σ.site + v, σ.dirs⟩ := by
    obtain ⟨x, I⟩ := τ
    simp only [CubicalCell.mk.injEq] at e
    simp only [RandomField.torusCell, CubicalCell.mk.injEq]
    refine ⟨?_, e.2.symm⟩
    rw [map_add, e.1, sub_add_cancel]
  rw [hτ']
  exact torusCell_mem_diagTorusCellCellsOfWidth ha hb hm (j := fun i ↦ (κ i : ℕ))
    (fun _ ↦ Int.cast_natCast _) (add_site_mem_frameCell_of_mem_boxCells hO _ _
      (cellsIn_realCell_subset_boxCells diagFrame O _ _ _ hσ))

omit [DecidableEq s] in
/-- **The cell integrands of the source's class have growth on their open cell of width `H`, for
every `H`** ([QED3, eq:slab-box-growth], QED3.tex 31a47c5 L1484–1487, through
eq:slab-admissible-product L1552–1565; the case `H = 2g₀ = 2g₁ = g₂` is
`exists_isGrowthIns_shiftAut_quotRead`): for `F ∈ 𝒜_Γ(Q_κ)` and `O + 2 ℓ(v) = (O₀, 0, O₂)`
(`O₀ = -2` or `0`, `O₂ = -1` or `0`), the
evaluation `ι F` on `D(a, b, 2m)`, translated by `v`, has growth `e^{(1/2 - ε) ∑ F_σ²}` on the
plaquettes of the open cell `κ` of width `H`, for one `ε ∈ (0, 1/2]`. -/
theorem exists_isGrowthIns_diagTorusCellCellsOfWidth_shiftAut_quotRead {H : ℕ} (hH : 0 < H)
    (ha : a = N 0 * H) (hb : b = N 1 * H) (hm : m = N 2 * H) {O v : Fin 3 → ℤ}
    (hO : ∀ i, O i + 2 * dotInt (diagFrame i) v =
        ![bif oddMinus then -2 else 0, 0, bif site then 0 else -1] i) (κ : ∀ i, Fin
        (2 * N i))
    {Γ : AddSubgroup (Fin 3 → ℤ)}
    {F : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) → ExteriorAlgebra ℂ (CoverGen 2 s →₀ ℂ)}
    (hF : F ∈ admissible s r Γ (realCell diagFrame O (2 * (H : ℤ)) fun i ↦ ((κ i : ℕ) : ℤ))) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧
      ∀ Y : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r,
        (∀ c, (Y c : ExteriorAlgebra ℂ _) =
          quotRead (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r F c) →
        IsGrowthIns _ (diagTorusCellCellsOfWidth a b m ![H, H, H] site oddMinus (κ 0) (κ 1) (κ 2))
            (1 / 2 -
            ε)
          (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) v) Y) := by
  have hfin : (cellsIn (realCell diagFrame O (2 * (H : ℤ)) fun i ↦ ((κ i : ℕ) : ℤ))
      (1 + 1)).Finite := (finite_boxCells diagFrame_separates _ _ _).subset
    (cellsIn_realCell_subset_boxCells diagFrame O _ _ _)
  obtain ⟨C, ε, hC, hε, hε', hb'⟩ := exists_weightedCoeffNorm_quotRead_le_of_mem_admissible hF
    hfin (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
  have hπ := injOn_cellsIn_realCell_diagFrame (a := a) (b := b) (m := m) hH ha hb hm O κ
    (k := 1 + 1)
  refine ⟨ε, hε, hε', fun Y hY ↦ ?_⟩
  refine IsGrowthIns.mono (IsGrowthIns.shiftAut ⟨C, hC, fun c ↦ ?_⟩ _) (by linarith)
    (shiftCells_image_cellsIn_subset_diagTorusCellCellsOfWidth ha hb hm hO κ)
  rw [hY]
  exact (hb' c).trans_eq (congrArg (fun t ↦ C * Real.exp ((1 / 2 - ε) * t))
    (finsum_mem_comp_eq_sum_indicator_image hfin hπ (fun τ ↦ fieldStrength _ r 1 c τ ^ 2)))

end SourceWidth

/-! ### The wall chessboard of `D(a, b, 2m)` at the source's class -/

section WallSourceChessboard

open MeasureTheory.GibbsMeasure (cellMove)

variable (a b m : ℕ) (h : Fin 3 → ℕ) {site oddMinus : Bool} (N : Fin 3 → ℕ)
  {s : Type*} [Fintype s] [DecidableEq s] (r : ℝ)
  {γ : Fin 3 → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
  (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)]
  [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × s)]
  [NeZero a] [NeZero b] [NeZero m] [∀ i, NeZero (N i)]

omit [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × s)] in
open Classical in
open scoped ComplexOrder in
/-- **The chessboard estimate of `D(a, b, 2m)` with the source's copies, for the cell integrands of
growth with local truncations, cell widths under `hv`, `hk`** (reduction of [QED3,
eq:slab-chessboard-rectangular], QED3.tex 31a47c5 L2047–2052, beyond the bounded class): if each
`G_κ` is the limit of `X_{R,κ} = t_{R,κ} · G_κ` (`|t_{R,κ}| ≤ 1`, `t_{R,κ} = 1` for large `R` at
every configuration) of insertions local in the cells of widths `h` moved by `u`, and `T_{-u} G_κ`
has growth `e^{(1/2 - ε) ∑ F²}` on the open cell `κ`, then

  `|Z[∏_κ G_κ]| ≤ ∏_κ Z[Fold^u_κ G_κ]^{1/N}` in `ℂ`,  `N = ∏_i 2Nᵢ`,

on `τ_{-u}^* τ_D`, the folds with the wall copies (`wallCopy`, L2023–2030): the limit `R → ∞` of
`norm_chamberFunctional_diagTorus_translate_le_prod_cellMove_wallCopy`
(`tendsto_chamberFunctional_prod_of_growth`, `tendsto_chamberFunctional_prod_cellMove_wallCopy`). -/
theorem chamberFunctional_diagTorus_translate_chessboard_of_growth
    (ha : a = N 0 * h 0) (hb : b = N 1 * h 1) (hm : m = N 2 * h 2) {v k : Fin 3 → Fin 3 → ℤ}
    (hv : ∀ i, v i 0 - v i 1 = k i 0 * h 0 ∧ v i 0 + v i 1 = k i 1 * h 1 ∧ v i 2 = k i 2 * h 2)
    (hk : ∀ i, k i i = 1) {w : Fin 4 → ℝ} {ρ : ℝ} (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (M : ℝ)
    (hr : 0 < r) (u : Fin 3 → ℤ)
    (G : (∀ i, Fin (2 * N i)) →
      ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r)
    {X : ℕ → (∀ i, Fin (2 * N i)) →
      ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    (hX : ∀ R κ, DiagTorusCellLocalOfWidth a b m h site oddMinus s r (κ 0) (κ 1) (κ 2)
      (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-u)) (X R κ)))
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2)
    (hG : ∀ κ, IsGrowthIns _ (diagTorusCellCellsOfWidth a b m h site oddMinus (κ 0) (κ 1) (κ 2))
        (1 / 2 - ε)
      (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-u)) (G κ)))
    {t : ℕ → (∀ i, Fin (2 * N i)) → Configuration (fun μ ↦ QuotientAddGroup.mk'
      (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single μ 1)) r 1 → ℝ}
    (ht : ∀ R κ c, (X R κ c).1 = ((t R κ c : ℝ) : ℂ) • (G κ c).1)
    (ht1 : ∀ R κ c, |t R κ c| ≤ 1) (htl : ∀ κ c, ∀ᶠ R in atTop, t R κ c = 1) :
    ((‖chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
          (pullbackLinkField (LatticeIsometry.translate
            (fun μ ↦ QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
            (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-u)))
            (diagTorusBackground a b (2 * m) 1 1 1)) r
          (fun q ↦ ((∏ κ, G κ) q : _))‖ : ℝ) : ℂ) ≤
      ∏ κ, chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
          (pullbackLinkField (LatticeIsometry.translate
            (fun μ ↦ QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
            (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-u)))
            (diagTorusBackground a b (2 * m) 1 1 1)) r (fun q ↦ ((∏ κ', cellMove
          (fun c j i x ↦
            (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-u))).symm
            (MeasureTheory.GibbsMeasure.wallCopy
                (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus c)
              (diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus v c) ((j : ℕ) : ℤ)
                  ((i : ℕ) : ℤ)
              (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-u)) x)))
          κ (G κ) κ') q : _)) ^ (1 / ((∏ i, (2 * N i) : ℕ) : ℂ)) ∧
      ∀ κ, 0 ≤ chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
          (pullbackLinkField (LatticeIsometry.translate
            (fun μ ↦ QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
            (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-u)))
            (diagTorusBackground a b (2 * m) 1 1 1)) r (fun q ↦ ((∏ κ', cellMove
          (fun c j i x ↦
            (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-u))).symm
            (MeasureTheory.GibbsMeasure.wallCopy
                (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus c)
              (diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus v c) ((j : ℕ) : ℤ)
                  ((i : ℕ) : ℤ)
              (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-u)) x)))
          κ (G κ) κ') q : _)) := by
  have hinv (Y : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r) :
      shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) u)
        (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-u)) Y) = Y := by
    rw [map_neg, shiftAut_neg, MulAut.apply_inv_self]
  choose C hC hCb using fun κ ↦ by
    have h := IsGrowthIns.shiftAut (hG κ)
      (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) u)
    rw [hinv] at h
    unfold IsGrowthIns at h
    exact h
  have hL := tendsto_chamberFunctional_prod_of_growth
    (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
    (pullbackLinkField (LatticeIsometry.translate
      (fun μ ↦ QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
      (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-u)))
      (diagTorusBackground a b (2 * m) 1 1 1)) hr (Y := X) (Y₀ := G)
    (W := fun κ ↦ shiftCells (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) u)
      (diagTorusCellCellsOfWidth a b m h site oddMinus (κ 0) (κ 1) (κ 2)))
    (C := ∑ κ, C κ) (ε := ε) (l := atTop) (Eventually.of_forall fun R κ S ↦ by
      have h := IsLocalIns.shiftAut (hX R κ)
        (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) u)
      rw [hinv] at h
      exact h.measurable_repr S)
    (fun κ κ' hκ ↦ Set.disjoint_left.2 fun c h1 h2 ↦ Set.disjoint_left.1
      (disjoint_diagTorusCellCellsOfWidth (k := 1 + 1) ha hb hm hκ) h1 h2)
    (Finset.sum_nonneg fun κ _ ↦ hC κ) hε hε' (Eventually.of_forall fun R κ c ↦
      (weightedCoeffNorm_le_of_eq_smul (ht R κ c) (ht1 R κ c)).trans ((hCb κ c).trans
        (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun j _ ↦ hC j)
          (Finset.mem_univ κ)) (Real.exp_pos _).le)))
    fun c κ ↦ (htl κ c).mono fun R hR ↦
      Subtype.ext (by rw [ht R κ c, hR, Complex.ofReal_one, one_smul])
  have hRHS (κ : ∀ i, Fin (2 * N i)) : Tendsto (fun R : ℕ ↦ chamberFunctional
      (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
      (pullbackLinkField (LatticeIsometry.translate
        (fun μ ↦ QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
        (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-u)))
        (diagTorusBackground a b (2 * m) 1 1 1)) r (fun q ↦ ((∏ κ', cellMove
      (fun c j i x ↦
        (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-u))).symm
        (MeasureTheory.GibbsMeasure.wallCopy
            (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus c)
          (diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus v c) ((j : ℕ) : ℤ) ((i : ℕ) : ℤ)
          (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-u)) x)))
      κ (X R κ) κ') q : _))) atTop (𝓝 (chamberFunctional
      (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
      (pullbackLinkField (LatticeIsometry.translate
        (fun μ ↦ QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
        (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-u)))
        (diagTorusBackground a b (2 * m) 1 1 1)) r (fun q ↦ ((∏ κ', cellMove
      (fun c j i x ↦
        (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-u))).symm
        (MeasureTheory.GibbsMeasure.wallCopy
            (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus c)
          (diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus v c) ((j : ℕ) : ℤ) ((i : ℕ) : ℤ)
          (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-u)) x)))
      κ (G κ) κ') q : _)))) := by
    obtain ⟨φ, hφ⟩ := isScalarPullback_shiftFun (s := s) (r := r)
      (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
      (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-u))
    have key := tendsto_chamberFunctional_prod_cellMove_wallCopy a b m h N r hγ hγγ ha hb hm hv
      hk w ρ M (diagTorusBackground a b (2 * m) 1 1 1) hr (κ₀ := κ)
      (X := fun R ↦ shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-u))
        (X R κ))
      (X₀ := shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-u)) (G κ))
      (fun R ↦ hX R κ) hε hε' (hG κ) (t := fun R c ↦ t R κ (φ c))
      (fun R c ↦ hφ (G κ) (X R κ) (t R κ) (ht R κ) c) (fun R c ↦ ht1 R κ (φ c))
      (fun c ↦ htl κ (φ c))
    rw [chamberFunctional_pullback_translate_prod_cellMove N r M hr
      (diagTorusBackground a b (2 * m) 1 1 1) u _ (G κ) κ]
    exact key.congr fun R ↦
      (chamberFunctional_pullback_translate_prod_cellMove N r M hr
      (diagTorusBackground a b (2 * m) 1 1 1) u _ (X R κ) κ).symm
  have hnn (R : ℕ) (κ : ∀ i, Fin (2 * N i)) :=
    chamberFunctional_diagTorus_translate_prod_cellMove_wallCopy_nonneg a b m h N r hγ hγγ ha hb
      hm hv hk hw hρ M hr u (X R) (hX R) κ
  have hN : 0 < (1 / ((∏ i, (2 * N i) : ℕ) : ℂ)).re := by
    have h : (0 : ℝ) < ((∏ i, (2 * N i) : ℕ) : ℝ) := by
      exact_mod_cast Finset.prod_pos fun i _ ↦ by have := NeZero.pos (N i); omega
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
    positivity
  refine ⟨?_, fun κ ↦ ge_of_tendsto' (hRHS κ) fun R ↦ hnn R κ⟩
  refine le_of_tendsto_of_tendsto' ((Complex.continuous_ofReal.tendsto _).comp hL.norm)
    (tendsto_finsetProd _ fun κ _ ↦ ((Complex.continuousAt_cpow_const_of_re_pos (Or.inl
      (Complex.nonneg_iff.1 (ge_of_tendsto' (hRHS κ) fun R ↦ hnn R κ)).1) hN).tendsto.comp
        (hRHS κ))) fun R ↦ ?_
  exact norm_chamberFunctional_diagTorus_translate_le_prod_cellMove_wallCopy a b m h N r hγ hγγ ha
    hb hm hv hk hw hρ M hr u (X R) (hX R)

omit [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × s)] in
open Classical in
open scoped ComplexOrder in
/-- The norm estimate of `chamberFunctional_diagTorus_translate_chessboard_of_growth`. -/
theorem norm_chamberFunctional_diagTorus_translate_le_prod_cellMove_wallCopy_of_growth
    (ha : a = N 0 * h 0) (hb : b = N 1 * h 1) (hm : m = N 2 * h 2) {v k : Fin 3 → Fin 3 → ℤ}
    (hv : ∀ i, v i 0 - v i 1 = k i 0 * h 0 ∧ v i 0 + v i 1 = k i 1 * h 1 ∧ v i 2 = k i 2 * h 2)
    (hk : ∀ i, k i i = 1) {w : Fin 4 → ℝ} {ρ : ℝ} (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (M : ℝ)
    (hr : 0 < r) (u : Fin 3 → ℤ)
    (G : (∀ i, Fin (2 * N i)) →
      ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r)
    {X : ℕ → (∀ i, Fin (2 * N i)) →
      ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    (hX : ∀ R κ, DiagTorusCellLocalOfWidth a b m h site oddMinus s r (κ 0) (κ 1) (κ 2)
      (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-u)) (X R κ)))
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2)
    (hG : ∀ κ, IsGrowthIns _ (diagTorusCellCellsOfWidth a b m h site oddMinus (κ 0) (κ 1) (κ 2))
        (1 / 2 - ε)
      (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-u)) (G κ)))
    {t : ℕ → (∀ i, Fin (2 * N i)) → Configuration (fun μ ↦ QuotientAddGroup.mk'
      (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single μ 1)) r 1 → ℝ}
    (ht : ∀ R κ c, (X R κ c).1 = ((t R κ c : ℝ) : ℂ) • (G κ c).1)
    (ht1 : ∀ R κ c, |t R κ c| ≤ 1) (htl : ∀ κ c, ∀ᶠ R in atTop, t R κ c = 1) :
    ((‖chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
          (pullbackLinkField (LatticeIsometry.translate
            (fun μ ↦ QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
            (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-u)))
            (diagTorusBackground a b (2 * m) 1 1 1)) r
          (fun q ↦ ((∏ κ, G κ) q : _))‖ : ℝ) : ℂ) ≤
      ∏ κ, chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
          (pullbackLinkField (LatticeIsometry.translate
            (fun μ ↦ QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
            (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-u)))
            (diagTorusBackground a b (2 * m) 1 1 1)) r (fun q ↦ ((∏ κ', cellMove
          (fun c j i x ↦
            (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-u))).symm
            (MeasureTheory.GibbsMeasure.wallCopy
                (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus c)
              (diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus v c) ((j : ℕ) : ℤ)
                  ((i : ℕ) : ℤ)
              (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-u)) x)))
          κ (G κ) κ') q : _)) ^ (1 / ((∏ i, (2 * N i) : ℕ) : ℂ)) :=
  (chamberFunctional_diagTorus_translate_chessboard_of_growth a b m h N r hγ hγγ
    ha hb hm hv hk hw hρ M hr u G hX hε hε' hG ht ht1 htl).1

open Classical in
open scoped ComplexOrder in
/-- **The chessboard estimate of `D(a, b, 2m)` at the source's class `𝒜(Q_κ)` with the source's
copies, for cells of one width `H`, odd or even** ([QED3] `eq:slab-chessboard-rectangular`,
QED3.tex 31a47c5 L2047–2052, with `‖G‖_𝕋 = Z_𝕋[Fold_𝕋 G]^{1/N}` of `eq:slab-chessboard-norm`
L2036–2041, on `D(a, b, 2m)` in the diagonal frame, with the copies of the reflections in the walls,
L2023–2030): for the open cells `Q_κ` of the diagonal frame with doubled offsets
`O = (O₀, 0, O₂) + 2ℓ(u)`, `O₀ = -2` (`oddMinus`, the walls of `ℓ₋` at `-1 + H ℤ`) or `0`,
`O₂ = -1` (the walls of `x₂` link planes) or `0` (`site`, site planes), and doubled width `2H`
(`eq:slab-cells` L2018–2023, any `H ≥ 1`),
`a = N₀ H`, `b = N₁ H`, `m = N₂ H`, and the cell integrands `G_κ = ι F_κ` of the source's class,
`F_κ ∈ 𝒜_{Γ_κ}(Q_κ)` (`eq:slab-admissible-product` L1552–1565),

  `|Z[∏_κ G_κ]| ≤ ∏_κ Z[Fold^u_κ G_κ]^{1/N}` in `ℂ`,  `N = ∏_i 2Nᵢ`,

on the background `τ_{-u}^* τ_D`, the folds with the wall copies of the cells `Q_κ`
(`Θ₁ⁱ = Vᵢ Θᵢ Vᵢ⁻¹`, `V₀ = V₁` the translation by `H e₀`, a lattice vector for every `H`, and `V₂`
by `H e₂`) and `Z[Fold^u_κ G_κ] ≥ 0`:
`norm_chamberFunctional_diagTorus_translate_le_prod_cellMove_wallCopy_of_growth` at the
truncations `F_κ^{(R)}` (`diagTorusCellLocalOfWidth_shiftAut_quotRead_curvatureTrunc`,
`exists_quotRead_curvatureTrunc_eq_smul_quotient`) with the growth of `ι F_κ` on its cell
(`exists_isGrowthIns_diagTorusCellCellsOfWidth_shiftAut_quotRead`). The class is the source's and
the width is any `H`. The offsets are `o₋ = -[oddMinus] + u₀ - u₁`, `o₊ = u₀ + u₁` and
`o₃ = -1/2 + u₂` or (`site`) `u₂`: every admissible offset (`Adm(x_μ ± x_ν) = ℤ`,
`Adm(x_μ) = ½ ℤ`, QED3.tex 31a47c5 L612–613) is one of them
(`exists_diagFrame_offset_eq`,
`norm_chamberFunctional_diagTorus_le_prod_wallCopy_of_admissible_offset`).
The left side is on `τ_{-u}^* τ_D`, a realization of the characters of `D(a, b, 2m)`. -/
theorem chamberFunctional_diagTorus_translate_chessboard_of_admissible
    {H : ℕ} (ha : a = N 0 * H) (hb : b = N 1 * H) (hm : m = N 2 * H) {w : Fin 4 → ℝ} {ρ : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (M : ℝ) (hr : 0 < r) (u : Fin 3 → ℤ) {O : Fin 3 → ℤ}
    (hO : ∀ i, O i = ![bif oddMinus then -2 else 0, 0, bif site then 0 else -1] i + 2 * dotInt
        (diagFrame i) u)
    {Γ : (∀ i, Fin (2 * N i)) → AddSubgroup (Fin 3 → ℤ)}
    {F : (∀ i, Fin (2 * N i)) → (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 s →₀ ℂ)}
    (hF : ∀ κ, F κ ∈ admissible s r (Γ κ)
      (realCell diagFrame O (2 * (H : ℤ)) fun i ↦ ((κ i : ℕ) : ℤ)))
    (G : (∀ i, Fin (2 * N i)) →
      ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r)
    (hG : ∀ κ c, (G κ c : ExteriorAlgebra ℂ _) =
      quotRead (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r (F κ) c) :
    ((‖chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
          (pullbackLinkField (LatticeIsometry.translate
            (fun μ ↦ QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
            (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-u)))
            (diagTorusBackground a b (2 * m) 1 1 1)) r
          (fun q ↦ ((∏ κ, G κ) q : _))‖ : ℝ) : ℂ) ≤
      ∏ κ, chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
          (pullbackLinkField (LatticeIsometry.translate
            (fun μ ↦ QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
            (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-u)))
            (diagTorusBackground a b (2 * m) 1 1 1)) r (fun q ↦ ((∏ κ', cellMove
          (fun c j i x ↦
            (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-u))).symm
            (MeasureTheory.GibbsMeasure.wallCopy
                (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus c)
              (diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus
                ![![(H : ℤ), 0, 0], ![(H : ℤ), 0, 0], ![0, 0, (H : ℤ)]] c)
              ((j : ℕ) : ℤ) ((i : ℕ) : ℤ)
              (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-u)) x)))
          κ (G κ) κ') q : _)) ^ (1 / ((∏ i, (2 * N i) : ℕ) : ℂ)) ∧
      ∀ κ, 0 ≤ chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
          (pullbackLinkField (LatticeIsometry.translate
            (fun μ ↦ QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
            (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-u)))
            (diagTorusBackground a b (2 * m) 1 1 1)) r (fun q ↦ ((∏ κ', cellMove
          (fun c j i x ↦
            (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-u))).symm
            (MeasureTheory.GibbsMeasure.wallCopy
                (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus c)
              (diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus
                ![![(H : ℤ), 0, 0], ![(H : ℤ), 0, 0], ![0, 0, (H : ℤ)]] c)
              ((j : ℕ) : ℤ) ((i : ℕ) : ℤ)
              (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-u)) x)))
          κ (G κ) κ') q : _)) := by
  have hH : 0 < H := by
    have h := NeZero.pos a
    rw [ha] at h
    exact Nat.pos_of_ne_zero fun h' ↦ by simp [h'] at h
  have hfin (κ : ∀ i, Fin (2 * N i)) : (cellsIn (realCell diagFrame O (2 * (H : ℤ))
      fun i ↦ ((κ i : ℕ) : ℤ)) (1 + 1)).Finite :=
    (finite_boxCells diagFrame_separates _ _ _).subset
      (cellsIn_realCell_subset_boxCells diagFrame O _ _ _)
  obtain ⟨GR, hGR⟩ : ∃ GR : ℕ → (∀ i, Fin (2 * N i)) →
      ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r,
      ∀ R κ c, (GR R κ c : ExteriorAlgebra ℂ _) =
        quotRead (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r
          (curvatureTrunc (cellsIn (realCell diagFrame O (2 * (H : ℤ))
            fun i ↦ ((κ i : ℕ) : ℤ)) (1 + 1)) R (F κ)) c :=
    ⟨fun R κ c ↦ ⟨_, quotRead_mem_even (curvatureTrunc_mem_admissible (hfin κ) (hF κ) R) _ c⟩,
      fun _ _ _ ↦ rfl⟩
  have hO' (i : Fin 3) : O i + 2 * dotInt (diagFrame i) (-u) =
      ![bif oddMinus then -2 else 0, 0, bif site then 0 else -1] i := by
    rw [hO i]
    simp only [dotInt, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
    ring
  choose ε hε hε' hgr using fun κ ↦
    exists_isGrowthIns_diagTorusCellCellsOfWidth_shiftAut_quotRead hH ha hb hm hO' κ (hF κ)
  obtain ⟨ε₀, hε₀, hε₀', hε₀κ⟩ := exists_pos_le_half_forall_le hε
  choose t ht ht1 htl using fun κ ↦ exists_quotRead_curvatureTrunc_eq_smul_quotient
    (Γ := diagTorus a b ((2 * m : ℕ) : ℤ)) (r := r) (hfin κ) (F κ)
  exact chamberFunctional_diagTorus_translate_chessboard_of_growth a b m
    ![H, H, H] N r hγ hγγ ha hb hm (k := ![![1, 1, 0], ![1, 1, 0], ![0, 0, 1]])
    (fun i ↦ by fin_cases i <;> simp) (fun i ↦ by fin_cases i <;> rfl) hw hρ M hr u G (X := GR)
    (fun R κ ↦ diagTorusCellLocalOfWidth_shiftAut_quotRead_curvatureTrunc hr ha hb hm hO'
      (j := fun i ↦ (κ i : ℕ)) (fun _ ↦ Int.cast_natCast _) (hF κ) R (hGR R κ)) hε₀ hε₀'
    (fun κ ↦ IsGrowthIns.mono_exp (hgr κ (G κ) (hG κ)) (by linarith [hε₀κ κ]))
    (t := fun R κ ↦ t κ R) (fun R κ c ↦ by rw [hGR, hG]; exact ht κ R c)
    (fun R κ c ↦ ht1 κ R c) (fun κ c ↦ htl κ c)

open Classical in
open scoped ComplexOrder in
/-- The norm estimate of `chamberFunctional_diagTorus_translate_chessboard_of_admissible`. -/
theorem norm_chamberFunctional_diagTorus_translate_le_prod_cellMove_wallCopy_of_admissible
    {H : ℕ} (ha : a = N 0 * H) (hb : b = N 1 * H) (hm : m = N 2 * H) {w : Fin 4 → ℝ} {ρ : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (M : ℝ) (hr : 0 < r) (u : Fin 3 → ℤ) {O : Fin 3 → ℤ}
    (hO : ∀ i, O i = ![bif oddMinus then -2 else 0, 0, bif site then 0 else -1] i + 2 * dotInt
        (diagFrame i) u)
    {Γ : (∀ i, Fin (2 * N i)) → AddSubgroup (Fin 3 → ℤ)}
    {F : (∀ i, Fin (2 * N i)) → (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 s →₀ ℂ)}
    (hF : ∀ κ, F κ ∈ admissible s r (Γ κ)
      (realCell diagFrame O (2 * (H : ℤ)) fun i ↦ ((κ i : ℕ) : ℤ)))
    (G : (∀ i, Fin (2 * N i)) →
      ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r)
    (hG : ∀ κ c, (G κ c : ExteriorAlgebra ℂ _) =
      quotRead (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r (F κ) c) :
    ((‖chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
          (pullbackLinkField (LatticeIsometry.translate
            (fun μ ↦ QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
            (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-u)))
            (diagTorusBackground a b (2 * m) 1 1 1)) r
          (fun q ↦ ((∏ κ, G κ) q : _))‖ : ℝ) : ℂ) ≤
      ∏ κ, chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
          (pullbackLinkField (LatticeIsometry.translate
            (fun μ ↦ QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
            (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-u)))
            (diagTorusBackground a b (2 * m) 1 1 1)) r (fun q ↦ ((∏ κ', cellMove
          (fun c j i x ↦
            (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-u))).symm
            (MeasureTheory.GibbsMeasure.wallCopy
                (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus c)
              (diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus
                ![![(H : ℤ), 0, 0], ![(H : ℤ), 0, 0], ![0, 0, (H : ℤ)]] c)
              ((j : ℕ) : ℤ) ((i : ℕ) : ℤ)
              (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-u)) x)))
          κ (G κ) κ') q : _)) ^ (1 / ((∏ i, (2 * N i) : ℕ) : ℂ)) :=
  (chamberFunctional_diagTorus_translate_chessboard_of_admissible a b m N r hγ hγγ
    ha hb hm hw hρ M hr u hO hF G hG).1

/-- **Every admissible offset of the diagonal frame is an offset of the walls of the frame**: for
doubled offsets `O` with `O₀ = 2o₋`, `O₁ = 2o₊` even (`o₋, o₊ ∈ ℤ`, `Adm(x_μ ± x_ν) = ℤ`) and any
`O₂ = 2o₃` (`o₃ ∈ ½ ℤ`, `Adm(x_μ) = ½ ℤ`; QED3.tex 31a47c5 L612–613), there are `site`,
`oddMinus` and `u ∈ ℤ³` with `O = (bif oddMinus then -2 else 0, 0, bif site then 0 else -1) + 2ℓ(u)`
(`oddMinus` iff `o₋ + o₊` is odd, `site` iff `O₂` is even). -/
theorem exists_diagFrame_offset_eq {O : Fin 3 → ℤ} (h0 : Even (O 0)) (h1 : Even (O 1)) :
    ∃ (site oddMinus : Bool) (u : Fin 3 → ℤ), ∀ i,
      O i = ![bif oddMinus then -2 else 0, 0, bif site then 0 else -1] i +
        2 * dotInt (diagFrame i) u := by
  obtain ⟨p, hp⟩ := h0
  obtain ⟨q, hq⟩ := h1
  have e (site oddMinus : Bool) (u : Fin 3 → ℤ)
      (e0 : O 0 = (bif oddMinus then -2 else 0) + 2 * (u 0 - u 1))
      (e1 : O 1 = 2 * (u 0 + u 1)) (e2 : O 2 = (bif site then 0 else -1) + 2 * u 2) :
      ∀ i, O i = ![bif oddMinus then -2 else 0, 0, bif site then 0 else -1] i +
        2 * dotInt (diagFrame i) u := by
    intro i
    fin_cases i
    · simpa [dotInt_diagFrame_zero] using e0
    · simpa [dotInt_diagFrame_one] using e1
    · simpa [dotInt_diagFrame_two] using e2
  rcases Int.even_or_odd (O 2) with ⟨w2, hw2⟩ | ⟨w2, hw2⟩ <;>
    rcases Int.even_or_odd (p + q) with ⟨t, ht⟩ | ⟨t, ht⟩
  · exact ⟨true, false, ![t, q - t, w2],
      e true false _ (by simp; omega) (by simp; omega) (by simp; omega)⟩
  · exact ⟨true, true, ![t + 1, q - t - 1, w2],
      e true true _ (by simp; omega) (by simp; omega) (by simp; omega)⟩
  · exact ⟨false, false, ![t, q - t, w2 + 1],
      e false false _ (by simp; omega) (by simp; omega) (by simp; omega)⟩
  · exact ⟨false, true, ![t + 1, q - t - 1, w2 + 1],
      e false true _ (by simp; omega) (by simp; omega) (by simp; omega)⟩

open Classical in
open scoped ComplexOrder in
/-- **Reduction of [QED3] `eq:slab-chessboard-rectangular` on `D(a, b, 2m)` at every admissible
offset, cells of one width `H ≥ 1`, at the source's class** (NOT the source statement: both sides
read the cover observables by the unsigned `quotRead` on the translated periodic background and
fold through the carrier's wall copies; their identification with the source's character-twisted
evaluation, QED3.tex 31a47c5 L776–797, L1506–1507, and copies, L2025–2040, and the source
statement are `norm_chamberFunctional_diagTorusRect_source_le_prod_fold(_of_offset)`
(`DiagonalRectangularSource`); QED3.tex 31a47c5 L2047–2052,
`‖G‖_𝕋 = Z_𝕋[Fold_𝕋 G]^{1/N}` of `eq:slab-chessboard-norm` L2036–2044, the cells `eq:slab-cells`
L2018–2023 with doubled offsets `O`, `O₀ = 2o₋` and `O₁ = 2o₊` even, the copies L2023–2030): for
`F_κ ∈ 𝒜_{Γ_κ}(Q_κ)` (`eq:slab-admissible-product` L1552–1565) and `G_κ = ι F_κ`, the walls of the
cells at `O` are those of the frame `(site, oddMinus)` translated by `u`
(`exists_diagFrame_offset_eq`), and

  `|Z[∏_κ G_κ]| ≤ ∏_κ Z[Fold_κ G_κ]^{1/N}`,  `N = ∏_i 2Nᵢ`,

on `τ_{-u}^* τ_D`, a realization of the characters of `D(a, b, 2m)`, the folds with the copies by
the reflections in the walls of the cells
(`norm_chamberFunctional_diagTorus_translate_le_prod_cellMove_wallCopy_of_admissible`). -/
theorem norm_chamberFunctional_diagTorus_le_prod_wallCopy_of_admissible_offset
    {H : ℕ} (ha : a = N 0 * H) (hb : b = N 1 * H) (hm : m = N 2 * H) {w : Fin 4 → ℝ} {ρ : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (M : ℝ) (hr : 0 < r) {O : Fin 3 → ℤ} (hO₀ : Even (O 0))
    (hO₁ : Even (O 1)) {Γ : (∀ i, Fin (2 * N i)) → AddSubgroup (Fin 3 → ℤ)}
    {F : (∀ i, Fin (2 * N i)) → (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 s →₀ ℂ)}
    (hF : ∀ κ, F κ ∈ admissible s r (Γ κ)
      (realCell diagFrame O (2 * (H : ℤ)) fun i ↦ ((κ i : ℕ) : ℤ)))
    (G : (∀ i, Fin (2 * N i)) →
      ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r)
    (hG : ∀ κ c, (G κ c : ExteriorAlgebra ℂ _) =
      quotRead (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r (F κ) c) :
    ∃ (site oddMinus : Bool) (u : Fin 3 → ℤ),
      (∀ i, O i = ![bif oddMinus then -2 else 0, 0, bif site then 0 else -1] i +
        2 * dotInt (diagFrame i) u) ∧
      ((‖chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
            (pullbackLinkField (LatticeIsometry.translate
              (fun μ ↦ QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
              (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-u)))
              (diagTorusBackground a b (2 * m) 1 1 1)) r
            (fun q ↦ ((∏ κ, G κ) q : _))‖ : ℝ) : ℂ) ≤
        ∏ κ, chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
            (pullbackLinkField (LatticeIsometry.translate
              (fun μ ↦ QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
              (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-u)))
              (diagTorusBackground a b (2 * m) 1 1 1)) r (fun q ↦ ((∏ κ', cellMove
            (fun c j i x ↦
              (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-u))).symm
              (MeasureTheory.GibbsMeasure.wallCopy
                  (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus c)
                (diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus
                  ![![(H : ℤ), 0, 0], ![(H : ℤ), 0, 0], ![0, 0, (H : ℤ)]] c)
                ((j : ℕ) : ℤ) ((i : ℕ) : ℤ)
                (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-u)) x)))
            κ (G κ) κ') q : _)) ^ (1 / ((∏ i, (2 * N i) : ℕ) : ℂ)) := by
  obtain ⟨site, oddMinus, u, hO⟩ := exists_diagFrame_offset_eq hO₀ hO₁
  exact ⟨site, oddMinus, u, hO,
    norm_chamberFunctional_diagTorus_translate_le_prod_cellMove_wallCopy_of_admissible a b m N r hγ
      hγγ ha hb hm hw hρ M hr u hO hF G hG⟩

end WallSourceChessboard


end AbelianGauge
