/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.ChainWeight

/-!
# The slabs between the levels themselves, and the cells cut by the levels

On a cylinder `X` with a height `h`, the **cells cut by the level `o`** are the cells with vertices
strictly below and strictly above `o` (`cutCells`, taken in the collar of half-width `1`: cells of
span at most `2`). The slab of half-width `0` between the levels `o` and `H` holds the cells of
`[o, H]` lying in neither level (`interiorCells e hfin 0 o H`); its collars are the cells lying in
the levels (`collarCells e hfin 0 o`). A cell of the collar of half-width `1` of a level lies in
the level, or is cut by it, or lies above it or below it (`collarCells_one_cases`); the cells above
belong to the slab of half-width `0` above the level (`mem_interiorCells_zero_of_up`), the cells
below to the slab below it (`cellTranslate_mem_interiorCells_zero_of_low`), and the slab of
half-width `1` between two levels lies in the slab of half-width `0`
(`mem_interiorCells_zero_of_one`). Conversely a cell of the slab of half-width `0` lies in one of
these three sets (`interiorCells_zero_cases`).

For a torus cut along a chain of levels at offsets `o_j` with gaps at least `3` between the levels:

* **the torus cells are the cells of the levels, of the slabs of half-width `0` and of the cut
  cells** (`cutBlockEquiv`, regrouping the blocks of half-width `1`; `torusCutStdEquiv`), so a
  torus cochain is a family of cochains of these blocks, and product measures are products over
  them (`torusCutSplit`, `measurePreserving_torusCutSplit`); the slab of half-width `0` read on the
  torus is assembled from its two levels and its interior (`readCells_zero_eq_assembleCells`);
* **the weights of the slabs of half-width `0` and the weights of the cut cells make the Gaussian
  weight of the torus** (`prod_slabWeight_readSlab_mul_torusCutWeight`);
* **the coboundary at a cut cell is glued** from the slab above, the slab below and the cut cells
  (`coboundary_cut_eq`): the field strength and the curl at the cut cells split into the data of
  the two slabs of the level and the cut variables.

This is the cell geometry of the mirror space of [LP1] at a level with cut cells (a diagonal
mirror): the mirror variables are those of the cells in the level and the dual variables of the
cut cells, and the slab between two levels holds every other cell of its window.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §4.2 (`eq:slab-dual-measure`, `eq:slab-boundary-measure`, `eq:slab-photon-gluing`).
-/

@[expose] public section

open Finset MeasureTheory

namespace CubicalCochain

open CubicalCell

variable {X T ι : Type*} [AddCommGroup X] [AddCommGroup T] {π : X →+ T} {h : X →+ ℤ} {e : ι → X}
  {n : ℕ}

section Cut

variable (e) (hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite) [Finite ι]

/-- **The cells cut by the level `o`**: the cells of the collar of half-width `1` of `o` with a
vertex strictly below `o` and a vertex strictly above it. -/
noncomputable def cutCells (o : ℤ) (n : ℕ) : Finset (CubicalCell X ι n) :=
  (collarCells e hfin 1 o n).filter fun c ↦ c.heightMin h e < o ∧ o < c.heightMax h e

variable {e hfin}

theorem mem_cutCells {o : ℤ} {c : CubicalCell X ι n} :
    c ∈ cutCells e hfin o n ↔
      c ∈ collar h e o 1 n ∧ c.heightMin h e < o ∧ o < c.heightMax h e := by
  rw [cutCells, mem_filter, mem_collarCells]

/-- The cells in a level lie in its collar of half-width `1`. -/
theorem mem_collarCells_one_of_zero {o : ℤ} {c : CubicalCell X ι n}
    (hc : c ∈ collarCells e hfin 0 o n) : c ∈ collarCells e hfin 1 o n :=
  (mem_collarCells hfin).2
    (heightWindow_mono (by omega) (by omega) ((mem_collarCells hfin).1 hc))

/-- A cell cut by a level lies in its collar of half-width `1`. -/
theorem mem_collarCells_one_of_cut {o : ℤ} {c : CubicalCell X ι n}
    (hc : c ∈ cutCells e hfin o n) : c ∈ collarCells e hfin 1 o n :=
  (mem_collarCells hfin).2 (mem_cutCells.1 hc).1

/-- **A cell of the collar of half-width `1` of a level** lies in the level, or is cut by it, or
lies above it (its least height is the level), or below it (its largest height is the level). -/
theorem collarCells_one_cases {o : ℤ} {c : CubicalCell X ι n}
    (hc : c ∈ collarCells e hfin 1 o n) :
    c ∈ collarCells e hfin 0 o n ∨ c ∈ cutCells e hfin o n ∨
      (c ∉ collarCells e hfin 0 o n ∧ o ≤ c.heightMin h e) ∨
      (c ∉ collarCells e hfin 0 o n ∧ c.heightMax h e ≤ o) := by
  have hc' := (mem_collarCells hfin).1 hc
  by_cases h0 : c ∈ collarCells e hfin 0 o n
  · exact Or.inl h0
  by_cases hlo : o ≤ c.heightMin h e
  · exact Or.inr (Or.inr (Or.inl ⟨h0, hlo⟩))
  by_cases hhi : c.heightMax h e ≤ o
  · exact Or.inr (Or.inr (Or.inr ⟨h0, hhi⟩))
  exact Or.inr (Or.inl (mem_cutCells.2 ⟨hc', by omega, by omega⟩))

/-- **A cell of the collar above its level lies in the slab of half-width `0` above it.** -/
theorem mem_interiorCells_zero_of_up {o H : ℤ} (hoH : o + 2 ≤ H) {c : CubicalCell X ι n}
    (hc : c ∈ collarCells e hfin 1 o n) (h0 : c ∉ collarCells e hfin 0 o n)
    (hlo : o ≤ c.heightMin h e) : c ∈ interiorCells e hfin 0 o H n := by
  have hc' := (mem_collarCells hfin).1 hc
  have hmm := heightMin_le_heightMax h e c
  refine (mem_interiorCells hfin).2 ⟨⟨hlo, by have := hc'.2; omega⟩, fun h12 ↦ ?_⟩
  rcases h12 with h1 | h1
  · exact h0 ((mem_collarCells hfin).2 h1)
  · have := h1.1
    have := hc'.2
    omega

/-- **A cell of the collar below its level lies, translated, in the slab of half-width `0` below
it**: the level `o'` read at the top `H = h v + o'` of the slab. -/
theorem cellTranslate_mem_interiorCells_zero_of_low {o o' H : ℤ} {v : X} (hH : H = h v + o')
    (hoH : o + 2 ≤ H) {c : CubicalCell X ι n} (hc : c ∈ collarCells e hfin 1 o' n)
    (h0 : c ∉ collarCells e hfin 0 o' n) (hhi : c.heightMax h e ≤ o') :
    cellTranslate v c ∈ interiorCells e hfin 0 o H n := by
  have hc' := (mem_collarCells hfin).1 hc
  have hmm := heightMin_le_heightMax h e c
  have hmin : (cellTranslate v c).heightMin h e = c.heightMin h e + h v :=
    heightMin_translate h e c v
  have hmax : (cellTranslate v c).heightMax h e = c.heightMax h e + h v :=
    heightMax_translate h e c v
  refine (mem_interiorCells hfin).2 ⟨⟨by have := hc'.1; omega, by omega⟩, fun h12 ↦ ?_⟩
  rcases h12 with h1 | h1
  · have := h1.2
    have := hc'.1
    omega
  · refine h0 ((mem_collarCells hfin).2 ?_)
    have := h1.1
    have := h1.2
    exact ⟨by omega, by omega⟩

/-- **The slab of half-width `1` lies in the slab of half-width `0`.** -/
theorem mem_interiorCells_zero_of_one {o H : ℤ} {c : CubicalCell X ι n}
    (hc : c ∈ interiorCells e hfin 1 o H n) : c ∈ interiorCells e hfin 0 o H n := by
  obtain ⟨hw, hnot⟩ := (mem_interiorCells hfin).1 hc
  refine (mem_interiorCells hfin).2 ⟨hw, fun h12 ↦ hnot ?_⟩
  rcases h12 with h1 | h1
  · exact Or.inl ⟨by have := h1.1; omega, by have := h1.2; omega⟩
  · exact Or.inr ⟨by have := h1.1; omega, by have := h1.2; omega⟩

/-- **A cell of the slab of half-width `0` between `o` and `H = h v + o'`** lies in the collar of
half-width `1` of `o`, or, translated back by `v`, in that of `o'`, or in the slab of half-width
`1`. -/
theorem interiorCells_zero_cases {o o' H : ℤ} {v : X} (hH : H = h v + o')
    {c : CubicalCell X ι n} (hc : c ∈ interiorCells e hfin 0 o H n) :
    c ∈ collarCells e hfin 1 o n ∨ cellTranslate (-v) c ∈ collarCells e hfin 1 o' n ∨
      c ∈ interiorCells e hfin 1 o H n := by
  obtain ⟨⟨hlo, hhi⟩, -⟩ := (mem_interiorCells hfin).1 hc
  by_cases h1 : c ∈ collarCells e hfin 1 o n
  · exact Or.inl h1
  by_cases h2 : cellTranslate (-v) c ∈ collarCells e hfin 1 o' n
  · exact Or.inr (Or.inl h2)
  refine Or.inr (Or.inr ((mem_interiorCells hfin).2 ⟨⟨hlo, hhi⟩, fun h12 ↦ ?_⟩))
  rcases h12 with h12 | h12
  · exact h1 ((mem_collarCells hfin).2 h12)
  · refine h2 ((mem_collarCells hfin).2 ?_)
    have := (cellTranslate_mem_collar_iff (h := h) (e := e) (a := H) (δ := 1) (-v) c).2 h12
    rwa [map_neg, show H + -h v = o' by omega] at this

/-- A cell of the collar of half-width `1` neither cut by the level nor above it lies below it. -/
theorem heightMax_le_of_not_cut {o : ℤ} {c : CubicalCell X ι n}
    (hc : c ∈ collarCells e hfin 1 o n) (hX : c ∉ cutCells e hfin o n)
    (hU : ¬o ≤ c.heightMin h e) : c.heightMax h e ≤ o := by
  by_contra hlt
  exact hX (mem_cutCells.2 ⟨(mem_collarCells hfin).1 hc, by omega, by omega⟩)

/-- A cell of a slab of half-width `0` is not cut by its lower level. -/
theorem not_mem_cutCells_of_mem_interiorCells_zero {o H : ℤ} {c : CubicalCell X ι n}
    (hc : c ∈ interiorCells e hfin 0 o H n) : c ∉ cutCells e hfin o n := fun hX ↦ by
  have := ((mem_interiorCells hfin).1 hc).1.1
  have := (mem_cutCells.1 hX).2.1
  omega

/-- A cell cut by a level does not lie in it. -/
theorem not_mem_collarCells_zero_of_cut {o : ℤ} {c : CubicalCell X ι n}
    (hc : c ∈ cutCells e hfin o n) : c ∉ collarCells e hfin 0 o n := fun h0 ↦ by
  have := ((mem_collarCells hfin).1 h0).1
  have := (mem_cutCells.1 hc).2.1
  omega

/-- A cell of the collar of half-width `1` of `o'`, translated by `v` with `o + 3 ≤ h v + o'`,
leaves the collar of half-width `1` of `o`. -/
theorem cellTranslate_not_mem_collarCells_one {o o' : ℤ} {v : X} (hv : o + 3 ≤ h v + o')
    {c : CubicalCell X ι n} (hc : c ∈ collarCells e hfin 1 o' n) :
    cellTranslate v c ∉ collarCells e hfin 1 o n := fun h' ↦ by
  have h1 := ((mem_collarCells hfin).1 hc).1
  have h2 := ((mem_collarCells hfin).1 h' : cellTranslate v c ∈ collar h e o 1 n).2
  have hmin : (cellTranslate v c).heightMin h e = c.heightMin h e + h v :=
    heightMin_translate h e c v
  have := heightMin_le_heightMax h e (cellTranslate v c)
  omega

omit [Finite ι] in
/-- **No face of a cell cut by a level lies in the level**: the vertices of a cell are those of
one face and their translates by the direction of the face, all on one side of it. -/
theorem not_level_face_of_cut [DecidableEq ι] {o : ℤ} {c : CubicalCell X ι (n + 1)}
    (hc : c.heightMin h e < o ∧ o < c.heightMax h e) (j : (c.dirs : Finset ι)) (b : Bool) :
    ¬(o ≤ (c.face e j b).heightMin h e ∧ (c.face e j b).heightMax h e ≤ o) := by
  rintro ⟨h1, h2⟩
  have hm := (add_sum_erase (c.dirs : Finset ι) (fun i ↦ min 0 (h (e i))) j.2).symm
  have hM := (add_sum_erase (c.dirs : Finset ι) (fun i ↦ max 0 (h (e i))) j.2).symm
  have hle : ∑ i ∈ (c.dirs : Finset ι).erase j, min 0 (h (e i)) ≤
      ∑ i ∈ (c.dirs : Finset ι).erase j, max 0 (h (e i)) :=
    sum_le_sum fun i _ ↦ min_le_max
  have hmin0 := min_le_left 0 (h (e j))
  have hmax0 := le_max_left 0 (h (e j))
  have hmin0' := min_le_right 0 (h (e j))
  have hmax0' := le_max_right 0 (h (e j))
  simp only [heightMin, heightMax, face_site, face_dirs] at h1 h2 hc
  rw [hm, hM] at hc
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2
    rcases le_total 0 (h (e j)) with ha | ha
    · rw [min_eq_left ha] at hc
      omega
    · rw [max_eq_left ha] at hc
      omega
  · simp only [↓reduceIte, map_add] at h1 h2
    rcases le_total 0 (h (e j)) with ha | ha
    · rw [max_eq_right ha] at hc
      omega
    · rw [min_eq_right ha] at hc
      omega

/-- **A face of a cell cut by a level lies strictly above the level, strictly below it, or is cut
by it** (`not_level_face_of_cut`). -/
theorem face_cases_of_mem_cutCells [DecidableEq ι] {o : ℤ} {c : CubicalCell X ι (n + 1)}
    (hc : c ∈ cutCells e hfin o (n + 1)) (j : (c.dirs : Finset ι)) (b : Bool) :
    (o ≤ (c.face e j b).heightMin h e ∧ o < (c.face e j b).heightMax h e) ∨
      ((c.face e j b).heightMax h e ≤ o ∧ (c.face e j b).heightMin h e < o) ∨
        c.face e j b ∈ cutCells e hfin o n := by
  obtain ⟨⟨hc1, hc2⟩, hlo, hhi⟩ := mem_cutCells.1 hc
  have hn := not_level_face_of_cut ⟨hlo, hhi⟩ j b
  have hmin := heightMin_le_heightMin_face h e c j b
  have hmax := heightMax_face_le_heightMax h e c j b
  have hmm := heightMin_le_heightMax h e (c.face e j b)
  by_cases h1 : o ≤ (c.face e j b).heightMin h e
  · exact Or.inl ⟨h1, by omega⟩
  by_cases h2 : (c.face e j b).heightMax h e ≤ o
  · exact Or.inr (Or.inl ⟨h2, by omega⟩)
  exact Or.inr (Or.inr (mem_cutCells.2 ⟨⟨by omega, by omega⟩, by omega, by omega⟩))

/-- A cell of the slab of half-width `0` between `o` and `H = h v + o'` translated back by `v` into
the collar of half-width `1` of `o'` lies below `o'` and not in it. -/
theorem cellTranslate_neg_low {o o' H : ℤ} {v : X} (hH : H = h v + o') {c : CubicalCell X ι n}
    (hc : c ∈ interiorCells e hfin 0 o H n) :
    cellTranslate (-v) c ∉ collarCells e hfin 0 o' n ∧
      (cellTranslate (-v) c).heightMax h e ≤ o' ∧ cellTranslate (-v) c ∉ cutCells e hfin o' n ∧
        ¬o' ≤ (cellTranslate (-v) c).heightMin h e := by
  obtain ⟨⟨hlo, hhi⟩, hnot⟩ := (mem_interiorCells hfin).1 hc
  have hmin : (cellTranslate (-v) c).heightMin h e = c.heightMin h e - h v := by
    rw [show cellTranslate (-v) c = ⟨c.site + -v, c.dirs⟩ from rfl, heightMin_translate h e,
      map_neg,
      sub_eq_add_neg]
  have hmax : (cellTranslate (-v) c).heightMax h e = c.heightMax h e - h v := by
    rw [show cellTranslate (-v) c = ⟨c.site + -v, c.dirs⟩ from rfl, heightMax_translate h e,
      map_neg,
      sub_eq_add_neg]
  have hmm := heightMin_le_heightMax h e c
  have h0 : cellTranslate (-v) c ∉ collarCells e hfin 0 o' n := fun h0 ↦ by
    have := ((mem_collarCells hfin).1 h0).1
    exact hnot (Or.inr ⟨by omega, by omega⟩)
  refine ⟨h0, by omega, fun hX ↦ ?_, fun hU ↦ h0 ((mem_collarCells hfin).2 ⟨by omega, by omega⟩)⟩
  have := (mem_cutCells.1 hX).2.2
  omega

end Cut

section Blocks

variable (h e) (hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite) [Fintype ι] {r : ℕ} (s : Fin (r + 1) → X)
  (o : Fin (r + 1) → ℤ)

/-- **The standard blocks of a chain at the levels themselves**, the level `j` at the offset
`o_j`: `inl (inl j)` the cells of the level `j`, `inl (inr l)` the slab of half-width `0` between
the levels `l` and `l + 1`, `inr j` the cells cut by the level `j`. -/
noncomputable def cutStdBlock (n : ℕ) : (Fin r ⊕ Fin r) ⊕ Fin r → Finset (CubicalCell X ι n)
  | .inl (.inl j) => collarCells e hfin 0 (o j.castSucc) n
  | .inl (.inr l) =>
    interiorCells e hfin 0 (o l.castSucc) (h (s l.succ - s l.castSucc) + o l.succ) n
  | .inr j => cutCells e hfin (o j.castSucc) n

/-- The point of the chain at which a standard block is read: that of its lower level. -/
def cutStdPos : (Fin r ⊕ Fin r) ⊕ Fin r → Fin (r + 1)
  | .inl (.inl j) => j.castSucc
  | .inl (.inr l) => l.castSucc
  | .inr j => j.castSucc

variable {h e hfin s o}

/-- The offset at the top of the slab below the level `j` is that of the level `j`. -/
theorem apply_succ_finRotate_symm {α : Type*} {f : Fin (r + 1) → α}
    (hf : f (Fin.last r) = f 0) (j : Fin r) : f ((finRotate r).symm j).succ = f j.castSucc := by
  rw [apply_succ_eq_apply_castSucc_finRotate hf, Equiv.apply_symm_apply]

open Classical in
/-- **The blocks of half-width `1` regrouped into the blocks at the levels**: a cell of the collar
of half-width `1` of the level `j` goes to the level, to the cut cells, to the slab above (if it
lies above the level) or, translated, to the slab below; a cell of a slab of half-width `1` goes to
the slab of half-width `0`. -/
noncomputable def cutBlockFwd (ho : o (Fin.last r) = o 0)
    (hgap : ∀ l : Fin r, o l.castSucc + 3 ≤ h (s l.succ - s l.castSucc) + o l.succ) :
    (Σ b : Fin r ⊕ Fin r, stdBlock h e hfin 1 s o n b) → Σ b, cutStdBlock h e hfin s o n b
  | ⟨.inl j, c⟩ =>
    if h0 : c.1 ∈ collarCells e hfin 0 (o j.castSucc) n then ⟨.inl (.inl j), c.1, h0⟩
    else if hX : c.1 ∈ cutCells e hfin (o j.castSucc) n then ⟨.inr j, c.1, hX⟩
    else if hU : o j.castSucc ≤ c.1.heightMin h e then
      ⟨.inl (.inr j), c.1, mem_interiorCells_zero_of_up (by have := hgap j; omega) c.2 h0 hU⟩
    else ⟨.inl (.inr ((finRotate r).symm j)),
      cellTranslate (s ((finRotate r).symm j).succ - s ((finRotate r).symm j).castSucc) c.1,
      cellTranslate_mem_interiorCells_zero_of_low (by rw [apply_succ_finRotate_symm ho j])
        (by have := hgap ((finRotate r).symm j); omega) c.2 h0
        (heightMax_le_of_not_cut c.2 hX hU)⟩
  | ⟨.inr l, c⟩ => ⟨.inl (.inr l), c.1, mem_interiorCells_zero_of_one c.2⟩

open Classical in
/-- The inverse regrouping: a cell of a slab of half-width `0` goes to the collar of its lower
level if it lies in it, translated to the collar of its upper level if it lies in that, and to the
slab of half-width `1` otherwise. -/
noncomputable def cutBlockInv (ho : o (Fin.last r) = o 0) :
    (Σ b, cutStdBlock h e hfin s o n b) → Σ b : Fin r ⊕ Fin r, stdBlock h e hfin 1 s o n b
  | ⟨.inl (.inl j), c⟩ => ⟨.inl j, c.1, mem_collarCells_one_of_zero c.2⟩
  | ⟨.inr j, c⟩ => ⟨.inl j, c.1, mem_collarCells_one_of_cut c.2⟩
  | ⟨.inl (.inr l), c⟩ =>
    if hU : c.1 ∈ collarCells e hfin 1 (o l.castSucc) n then ⟨.inl l, c.1, hU⟩
    else if hL : cellTranslate (-(s l.succ - s l.castSucc)) c.1 ∈
        collarCells e hfin 1 (o (finRotate r l).castSucc) n then
      ⟨.inl (finRotate r l), _, hL⟩
    else ⟨.inr l, c.1, ((interiorCells_zero_cases
      (by rw [← apply_succ_eq_apply_castSucc_finRotate ho l]) c.2).resolve_left hU).resolve_left
      hL⟩

theorem cutBlockInv_cutBlockFwd (ho : o (Fin.last r) = o 0)
    (hgap : ∀ l : Fin r, o l.castSucc + 3 ≤ h (s l.succ - s l.castSucc) + o l.succ)
    (x : Σ b : Fin r ⊕ Fin r, stdBlock h e hfin 1 s o n b) :
    cutBlockInv ho (cutBlockFwd ho hgap x) = x := by
  rcases x with ⟨j | l, c⟩
  · simp only [cutBlockFwd]
    split_ifs with h0 hX hU
    · rfl
    · rfl
    · simp only [cutBlockInv,
        dite_eq_left (show c.1 ∈ collarCells e hfin 1 (o j.castSucc) n from c.2)]
    · simp only [cutBlockInv]
      have hv := hgap ((finRotate r).symm j)
      rw [apply_succ_finRotate_symm ho j] at hv
      rw [dite_eq_right (cellTranslate_not_mem_collarCells_one hv c.2), dite_eq_left (by
        rw [cellTranslate_neg_cellTranslate, Equiv.apply_symm_apply]; exact c.2)]
      exact Sigma.subtype_ext (congrArg Sum.inl ((finRotate r).apply_symm_apply j))
        (cellTranslate_neg_cellTranslate _ _)
  · have hc := (mem_interiorCells hfin).1 c.2
    simp only [cutBlockFwd, cutBlockInv]
    rw [dite_eq_right fun h' ↦ hc.2 (Or.inl ((mem_collarCells hfin).1 h')),
      dite_eq_right fun h' ↦ hc.2
      (Or.inr (by
        have := (cellTranslate_mem_collar_iff (h := h) (e := e)
          (a := o (finRotate r l).castSucc) (δ := 1)
          (s l.succ - s l.castSucc) _).2 ((mem_collarCells hfin).1 h')
        rwa [cellTranslate_cellTranslate_neg, add_comm,
          ← apply_succ_eq_apply_castSucc_finRotate ho l] at this))]

theorem cutBlockFwd_cutBlockInv (ho : o (Fin.last r) = o 0)
    (hgap : ∀ l : Fin r, o l.castSucc + 3 ≤ h (s l.succ - s l.castSucc) + o l.succ)
    (y : Σ b, cutStdBlock h e hfin s o n b) :
    cutBlockFwd ho hgap (cutBlockInv ho y) = y := by
  rcases y with ⟨(j | l) | j, c⟩
  · simp only [cutBlockInv, cutBlockFwd,
      dite_eq_left (show c.1 ∈ collarCells e hfin 0 (o j.castSucc) n from c.2)]
  · have hc := c.2
    have hc' := (mem_interiorCells hfin).1 hc
    simp only [cutBlockInv]
    split_ifs with hU hL
    · simp only [cutBlockFwd]
      rw [dite_eq_right fun h' ↦ hc'.2 (Or.inl ((mem_collarCells hfin).1 h')),
        dite_eq_right (not_mem_cutCells_of_mem_interiorCells_zero hc), dite_eq_left hc'.1.1]
    · obtain ⟨h0, -, hX, hU'⟩ := cellTranslate_neg_low (v := s l.succ - s l.castSucc)
        (o' := o (finRotate r l).castSucc)
        (by rw [← apply_succ_eq_apply_castSucc_finRotate ho l]) hc
      simp only [cutBlockFwd]
      rw [dite_eq_right h0, dite_eq_right hX, dite_eq_right hU']
      refine Sigma.subtype_ext (congrArg (fun l ↦ Sum.inl (Sum.inr l))
        ((finRotate r).symm_apply_apply l)) ?_
      change cellTranslate _ (cellTranslate _ _) = _
      rw [Equiv.symm_apply_apply]
      exact cellTranslate_cellTranslate_neg _ _
    · rfl
  · simp only [cutBlockInv, cutBlockFwd]
    rw [dite_eq_right (not_mem_collarCells_zero_of_cut c.2),
      dite_eq_left (show c.1 ∈ cutCells e hfin (o j.castSucc) n from c.2)]

variable (h e hfin s o) in
/-- **The torus blocks of half-width `1` are the blocks at the levels** (`cutBlockFwd`). -/
noncomputable def cutBlockEquiv (ho : o (Fin.last r) = o 0)
    (hgap : ∀ l : Fin r, o l.castSucc + 3 ≤ h (s l.succ - s l.castSucc) + o l.succ) :
    (Σ b : Fin r ⊕ Fin r, stdBlock h e hfin 1 s o n b) ≃ Σ b, cutStdBlock h e hfin s o n b where
  toFun := cutBlockFwd ho hgap
  invFun := cutBlockInv ho
  left_inv := cutBlockInv_cutBlockFwd ho hgap
  right_inv := cutBlockFwd_cutBlockInv ho hgap

end Blocks

/-! ### Torus cochains as cochains of the blocks at the levels -/

section Split

variable (π h e) (hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite) [Fintype ι] {r : ℕ} (s : Fin (r + 1) → X)
  (o : Fin (r + 1) → ℤ)

/-- **The torus cells are the cells of the blocks at the levels**: of the levels, of the slabs of
half-width `0` between them, and of the cut cells of the levels, read at the points of the chain
(`torusCutStdEquiv_symm_apply`). -/
noncomputable def torusCutStdEquiv (hsurj : Function.Surjective π)
    (hker : ∀ x, π x = 0 → ∃ m : ℤ, x = m • (s (Fin.last r) - s 0))
    (hπ : π (s (Fin.last r) - s 0) = 0) (hP : 0 < h (s (Fin.last r) - s 0))
    (hδ : ∑ i, |h (e i)| ≤ 1 + 1) (ho : o (Fin.last r) = o 0)
    (hgap : ∀ l : Fin r, o l.castSucc + 3 ≤ h (s l.succ - s l.castSucc) + o l.succ)
    (n : ℕ) : CubicalCell T ι n ≃ Σ b, cutStdBlock h e hfin s o n b :=
  (torusStdEquiv π h e hfin 1 s o hsurj hker hπ hP zero_le_one hδ ho
    (fun j ↦ by
      have := hgap j
      rw [map_sub] at this
      omega) n).trans (cutBlockEquiv h e hfin s o ho hgap)

variable {π h e hfin s o}

/-- **The torus cell of a block cell** at the levels: `π (c + s_j)`, `j` the lower level of the
block. -/
theorem torusCutStdEquiv_symm_apply (hsurj : Function.Surjective π)
    (hker : ∀ x, π x = 0 → ∃ m : ℤ, x = m • (s (Fin.last r) - s 0))
    (hπ : π (s (Fin.last r) - s 0) = 0) (hP : 0 < h (s (Fin.last r) - s 0))
    (hδ : ∑ i, |h (e i)| ≤ 1 + 1) (ho : o (Fin.last r) = o 0)
    (hgap : ∀ l : Fin r, o l.castSucc + 3 ≤ h (s l.succ - s l.castSucc) + o l.succ)
    {n : ℕ} (c : Σ b, cutStdBlock h e hfin s o n b) :
    (torusCutStdEquiv π h e hfin s o hsurj hker hπ hP hδ ho hgap n).symm c =
      cellProj π (cellTranslate (s (cutStdPos c.1)) c.2.1) := by
  rcases c with ⟨(j | l) | j, c⟩
  · rfl
  · simp only [torusCutStdEquiv, Equiv.symm_trans_apply, cutBlockEquiv, Equiv.coe_fn_symm_mk,
      cutBlockInv, cutStdPos]
    split_ifs with hU hL
    · rfl
    · rw [torusStdEquiv_symm_apply]
      simp only [Sum.elim_inl]
      rw [← cellProj_cellTranslate_succ hπ, cellTranslate_cellTranslate]
      congr 2
      abel
    · rfl
  · rfl

variable (π h e hfin s o) (M : Type*) [MeasurableSpace M]

/-- **A cochain of the torus as cochains of the blocks at the levels**: on the cells of the level
`j`, of the slab `l` of half-width `0` and of the cut cells of the level `j`, read at the points
of the chain (`torusCutSplit_fst_fst`, `torusCutSplit_fst_snd`, `torusCutSplit_snd`). -/
noncomputable def torusCutSplit (hsurj : Function.Surjective π)
    (hker : ∀ x, π x = 0 → ∃ m : ℤ, x = m • (s (Fin.last r) - s 0))
    (hπ : π (s (Fin.last r) - s 0) = 0) (hP : 0 < h (s (Fin.last r) - s 0))
    (hδ : ∑ i, |h (e i)| ≤ 1 + 1) (ho : o (Fin.last r) = o 0)
    (hgap : ∀ l : Fin r, o l.castSucc + 3 ≤ h (s l.succ - s l.castSucc) + o l.succ)
    (n : ℕ) :
    (CubicalCell T ι n → M) ≃ᵐ
      (((j : Fin r) → collarCells e hfin 0 (o j.castSucc) n → M) ×
        ((l : Fin r) → interiorCells e hfin 0 (o l.castSucc)
          (h (s l.succ - s l.castSucc) + o l.succ) n → M)) ×
      ((j : Fin r) → cutCells e hfin (o j.castSucc) n → M) :=
  ((MeasurableEquiv.piCongrLeft (fun _ ↦ M)
      (torusCutStdEquiv π h e hfin s o hsurj hker hπ hP hδ ho hgap n).symm).symm.trans
    (MeasurableEquiv.piCurry fun b (_ : cutStdBlock h e hfin s o n b) ↦ M)).trans
    ((MeasurableEquiv.sumPiEquivProdPi fun b ↦ cutStdBlock h e hfin s o n b → M).trans
      ((MeasurableEquiv.sumPiEquivProdPi
        fun b ↦ cutStdBlock h e hfin s o n (.inl b) → M).prodCongr (MeasurableEquiv.refl _)))

variable {π h e hfin s o M}

theorem torusCutSplit_apply (hsurj : Function.Surjective π)
    (hker : ∀ x, π x = 0 → ∃ m : ℤ, x = m • (s (Fin.last r) - s 0))
    (hπ : π (s (Fin.last r) - s 0) = 0) (hP : 0 < h (s (Fin.last r) - s 0))
    (hδ : ∑ i, |h (e i)| ≤ 1 + 1) (ho : o (Fin.last r) = o 0)
    (hgap : ∀ l : Fin r, o l.castSucc + 3 ≤ h (s l.succ - s l.castSucc) + o l.succ)
    {n : ℕ} (u : CubicalCell T ι n → M) :
    torusCutSplit π h e hfin s o M hsurj hker hπ hP hδ ho hgap n u =
      ((fun j c ↦ u (cellProj π (cellTranslate (s j.castSucc) c.1)),
        fun l c ↦ u (cellProj π (cellTranslate (s l.castSucc) c.1))),
        fun j c ↦ u (cellProj π (cellTranslate (s j.castSucc) c.1))) := by
  refine Prod.ext (Prod.ext (funext fun j ↦ funext fun c ↦ ?_) (funext fun l ↦ funext fun c ↦ ?_))
    (funext fun j ↦ funext fun c ↦ ?_)
  · exact congrArg u (torusCutStdEquiv_symm_apply hsurj hker hπ hP hδ ho hgap ⟨.inl (.inl j), c⟩)
  · exact congrArg u (torusCutStdEquiv_symm_apply hsurj hker hπ hP hδ ho hgap ⟨.inl (.inr l), c⟩)
  · exact congrArg u (torusCutStdEquiv_symm_apply hsurj hker hπ hP hδ ho hgap ⟨.inr j, c⟩)

variable (μ : Measure M) [SigmaFinite μ]

/-- **Product measures on the cochains of the torus are the products over the blocks at the
levels.** -/
theorem measurePreserving_torusCutSplit (hsurj : Function.Surjective π)
    (hker : ∀ x, π x = 0 → ∃ m : ℤ, x = m • (s (Fin.last r) - s 0))
    (hπ : π (s (Fin.last r) - s 0) = 0) (hP : 0 < h (s (Fin.last r) - s 0))
    (hδ : ∑ i, |h (e i)| ≤ 1 + 1) (ho : o (Fin.last r) = o 0)
    (hgap : ∀ l : Fin r, o l.castSucc + 3 ≤ h (s l.succ - s l.castSucc) + o l.succ)
    (n : ℕ) [Fintype (CubicalCell T ι n)] :
    MeasurePreserving (torusCutSplit π h e hfin s o M hsurj hker hπ hP hδ ho hgap n)
      (Measure.pi fun _ : CubicalCell T ι n ↦ μ)
      (((Measure.pi fun j : Fin r ↦
          Measure.pi fun _ : collarCells e hfin 0 (o j.castSucc) n ↦ μ).prod
        (Measure.pi fun l : Fin r ↦ Measure.pi fun _ : interiorCells e hfin 0 (o l.castSucc)
          (h (s l.succ - s l.castSucc) + o l.succ) n ↦ μ)).prod
        (Measure.pi fun j : Fin r ↦ Measure.pi fun _ : cutCells e hfin (o j.castSucc) n ↦ μ)) :=
    by
  classical
  have h1 := (measurePreserving_piCongrLeft (fun _ : CubicalCell T ι n ↦ μ)
    (torusCutStdEquiv π h e hfin s o hsurj hker hπ hP hδ ho hgap n).symm).symm
  have h2 := measurePreserving_piCurry_pi (fun b ↦ cutStdBlock h e hfin s o n b) μ
  have h3 := measurePreserving_sumPiEquivProdPi
    (fun b : (Fin r ⊕ Fin r) ⊕ Fin r ↦ Measure.pi fun _ : cutStdBlock h e hfin s o n b ↦ μ)
  have h4 := (measurePreserving_sumPiEquivProdPi
    (fun b : Fin r ⊕ Fin r ↦ Measure.pi fun _ : cutStdBlock h e hfin s o n (.inl b) ↦ μ)).prod
    (MeasurePreserving.id (Measure.pi fun j : Fin r ↦
      Measure.pi fun _ : cutStdBlock h e hfin s o n (.inr j) ↦ μ))
  exact h4.comp ((h1.trans h2).trans h3)

/-- **A product over the torus cells is the product over the blocks at the levels**: over the
cells of the levels, the slabs of half-width `0` and the cut cells, read at the points of the
chain. -/
theorem prod_torus_eq_prod_cutBlocks [Fintype T] {N : Type*} [CommMonoid N]
    (hsurj : Function.Surjective π)
    (hker : ∀ x, π x = 0 → ∃ m : ℤ, x = m • (s (Fin.last r) - s 0))
    (hπ : π (s (Fin.last r) - s 0) = 0) (hP : 0 < h (s (Fin.last r) - s 0))
    (hδ : ∑ i, |h (e i)| ≤ 1 + 1) (ho : o (Fin.last r) = o 0)
    (hgap : ∀ l : Fin r, o l.castSucc + 3 ≤ h (s l.succ - s l.castSucc) + o l.succ)
    {n : ℕ} (f : CubicalCell T ι n → N) :
    ∏ d, f d = ((∏ j : Fin r, ∏ c ∈ collarCells e hfin 0 (o j.castSucc) n,
        f (cellProj π (cellTranslate (s j.castSucc) c))) *
      ∏ l : Fin r, ∏ c ∈ interiorCells e hfin 0 (o l.castSucc)
          (h (s l.succ - s l.castSucc) + o l.succ) n,
        f (cellProj π (cellTranslate (s l.castSucc) c))) *
      ∏ j : Fin r, ∏ c ∈ cutCells e hfin (o j.castSucc) n,
        f (cellProj π (cellTranslate (s j.castSucc) c)) := by
  rw [← (torusCutStdEquiv π h e hfin s o hsurj hker hπ hP hδ ho hgap n).symm.prod_comp,
    Fintype.prod_sigma, Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp only [torusCutStdEquiv_symm_apply]
  congr 1
  · congr 1
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      exact Finset.prod_coe_sort (collarCells e hfin 0 (o j.castSucc) n)
        (fun c ↦ f (cellProj π (cellTranslate (s j.castSucc) c)))
    · refine Finset.prod_congr rfl fun l _ ↦ ?_
      exact Finset.prod_coe_sort
        (interiorCells e hfin 0 (o l.castSucc) (h (s l.succ - s l.castSucc) + o l.succ) n)
        (fun c ↦ f (cellProj π (cellTranslate (s l.castSucc) c)))
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    exact Finset.prod_coe_sort (cutCells e hfin (o j.castSucc) n)
      (fun c ↦ f (cellProj π (cellTranslate (s j.castSucc) c)))

open Classical in
/-- **The slab `l` of half-width `0` read on the torus is assembled from the cochains of the
blocks at the levels**, on one degree. -/
theorem readCells_zero_eq_assembleCells [Zero M] (hsurj : Function.Surjective π)
    (hker : ∀ x, π x = 0 → ∃ m : ℤ, x = m • (s (Fin.last r) - s 0))
    (hπ : π (s (Fin.last r) - s 0) = 0) (hP : 0 < h (s (Fin.last r) - s 0))
    (hδ : ∑ i, |h (e i)| ≤ 1 + 1) (ho : o (Fin.last r) = o 0)
    (hgap : ∀ l : Fin r, o l.castSucc + 3 ≤ h (s l.succ - s l.castSucc) + o l.succ)
    {n : ℕ} (u : CubicalCell T ι n → M) (l : Fin r) :
    readCells π e hfin 0 (s l.castSucc) (o l.castSucc) (h (s l.succ - s l.castSucc) + o l.succ)
        u =
      assembleCells e hfin 0 (s l.succ - s l.castSucc) (o l.castSucc) (o (finRotate r l).castSucc)
        (h (s l.succ - s l.castSucc) + o l.succ)
        ((torusCutSplit π h e hfin s o M hsurj hker hπ hP hδ ho hgap n u).1.1 l)
        ((torusCutSplit π h e hfin s o M hsurj hker hπ hP hδ ho hgap n u).1.2 l)
        ((torusCutSplit π h e hfin s o M hsurj hker hπ hP hδ ho hgap n u).1.1 (finRotate r l)) := by
  funext c
  rw [torusCutSplit_apply]
  simp only [readCells, assembleCells]
  split_ifs with h0 h1 h2
  · rfl
  · rw [← cellProj_cellTranslate_succ hπ, cellTranslate_cellTranslate]
    congr 3
    abel
  · rfl
  · exfalso
    have hw := (mem_windowCells hfin).1 c.2
    refine h2 ((mem_interiorCells hfin).2 ⟨⟨by have := hw.1; omega, by have := hw.2; omega⟩,
      fun h12 ↦ ?_⟩)
    rcases h12 with h12 | h12
    · exact h0 ((mem_collarCells hfin).2 h12)
    · refine h1 ((mem_collarCells hfin).2 ?_)
      rw [← apply_succ_eq_apply_castSucc_finRotate ho l]
      have := (cellTranslate_mem_collar_iff (h := h) (e := e)
        (a := h (s l.succ - s l.castSucc) + o l.succ) (δ := 0) (-(s l.succ - s l.castSucc)) c.1).2
        h12
      rwa [map_neg, add_neg_cancel_comm] at this

end Split

/-! ### Pairs of torus cochains as variables of the blocks at the levels -/

section PairSplit

variable [Fintype ι] {hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite} {r : ℕ} {s : Fin (r + 1) → X}
  {o : Fin (r + 1) → ℤ}

variable (π e hfin) in
/-- **The variables of the cells cut by the level `a`, read on the torus at `x`**:
`c ↦ u (π (c + x))`. -/
def cutRead {M : Type*} (a : ℤ) (x : X) {n : ℕ} (u : CubicalCell T ι n → M) :
    cutCells e hfin a n → M :=
  fun c ↦ u (cellProj π (cellTranslate x c.1))

variable (e hfin) (M₁ M₂ : Type*) (k : ℕ) in
/-- **The variables of the cells cut by the level `a`**: values in `M₁` on its cut `k`-cells and
in `M₂` on its cut `(k + 1)`-cells. -/
abbrev CutCellVar (a : ℤ) : Type _ :=
  (cutCells e hfin a k → M₁) × (cutCells e hfin a (k + 1) → M₂)

variable (π e hfin s o) (M₁ M₂ : Type*) [MeasurableSpace M₁] [MeasurableSpace M₂] (k : ℕ)

/-- **The torus variables as the variables of the blocks at the levels**: of the cells in the
levels (the collars of half-width `0`), of the slab interiors of half-width `0` and of the cut
cells, read at the points of the chain (`torusCutPairSplit_apply`). -/
noncomputable def torusCutPairSplit (hsurj : Function.Surjective π)
    (hker : ∀ x, π x = 0 → ∃ m : ℤ, x = m • (s (Fin.last r) - s 0))
    (hπ : π (s (Fin.last r) - s 0) = 0) (hP : 0 < h (s (Fin.last r) - s 0))
    (hδ : ∑ i, |h (e i)| ≤ 1 + 1) (ho : o (Fin.last r) = o 0)
    (hgap : ∀ l : Fin r, o l.castSucc + 3 ≤ h (s l.succ - s l.castSucc) + o l.succ) :
    (CubicalCell T ι k → M₁) × (CubicalCell T ι (k + 1) → M₂) ≃ᵐ
      (((j : Fin r) → CollarCellVar e hfin 0 M₁ M₂ k (o j.castSucc)) ×
        ((l : Fin r) → InteriorCellVar e hfin 0 M₁ M₂ k (o l.castSucc)
          (h (s l.succ - s l.castSucc) + o l.succ))) ×
      ((j : Fin r) → CutCellVar e hfin M₁ M₂ k (o j.castSucc)) :=
  ((torusCutSplit π h e hfin s o M₁ hsurj hker hπ hP hδ ho hgap k).prodCongr
      (torusCutSplit π h e hfin s o M₂ hsurj hker hπ hP hδ ho hgap (k + 1))).trans
    (MeasurableEquiv.prodProdProdComm.trans
      ((MeasurableEquiv.prodProdProdComm.trans
        ((MeasurableEquiv.piProdEquivProdPi _).symm.prodCongr
          (MeasurableEquiv.piProdEquivProdPi _).symm)).prodCongr
        (MeasurableEquiv.piProdEquivProdPi _).symm))

variable {π e hfin s o M₁ M₂ k}

theorem torusCutPairSplit_apply (hsurj : Function.Surjective π)
    (hker : ∀ x, π x = 0 → ∃ m : ℤ, x = m • (s (Fin.last r) - s 0))
    (hπ : π (s (Fin.last r) - s 0) = 0) (hP : 0 < h (s (Fin.last r) - s 0))
    (hδ : ∑ i, |h (e i)| ≤ 1 + 1) (ho : o (Fin.last r) = o 0)
    (hgap : ∀ l : Fin r, o l.castSucc + 3 ≤ h (s l.succ - s l.castSucc) + o l.succ)
    (p : (CubicalCell T ι k → M₁) × (CubicalCell T ι (k + 1) → M₂)) :
    torusCutPairSplit π e hfin s o M₁ M₂ k hsurj hker hπ hP hδ ho hgap p =
      ((fun j ↦ ((torusCutSplit π h e hfin s o M₁ hsurj hker hπ hP hδ ho hgap k p.1).1.1 j,
          (torusCutSplit π h e hfin s o M₂ hsurj hker hπ hP hδ ho hgap (k + 1) p.2).1.1 j),
        fun l ↦ ((torusCutSplit π h e hfin s o M₁ hsurj hker hπ hP hδ ho hgap k p.1).1.2 l,
          (torusCutSplit π h e hfin s o M₂ hsurj hker hπ hP hδ ho hgap (k + 1) p.2).1.2 l)),
        fun j ↦ ((torusCutSplit π h e hfin s o M₁ hsurj hker hπ hP hδ ho hgap k p.1).2 j,
          (torusCutSplit π h e hfin s o M₂ hsurj hker hπ hP hδ ho hgap (k + 1) p.2).2 j)) :=
  rfl

/-- **The slab `l` of half-width `0` read on the torus is assembled from the variables of the
blocks at the levels.** -/
theorem readSlab_zero_eq_slabAssemble [Zero M₁] [Zero M₂] (hsurj : Function.Surjective π)
    (hker : ∀ x, π x = 0 → ∃ m : ℤ, x = m • (s (Fin.last r) - s 0))
    (hπ : π (s (Fin.last r) - s 0) = 0) (hP : 0 < h (s (Fin.last r) - s 0))
    (hδ : ∑ i, |h (e i)| ≤ 1 + 1) (ho : o (Fin.last r) = o 0)
    (hgap : ∀ l : Fin r, o l.castSucc + 3 ≤ h (s l.succ - s l.castSucc) + o l.succ)
    (p : (CubicalCell T ι k → M₁) × (CubicalCell T ι (k + 1) → M₂)) (l : Fin r) :
    readSlab π e hfin 0 (s l.castSucc) (o l.castSucc) (h (s l.succ - s l.castSucc) + o l.succ) p =
      slabAssemble e hfin 0 (s l.succ - s l.castSucc) (o l.castSucc) (o (finRotate r l).castSucc)
        (h (s l.succ - s l.castSucc) + o l.succ)
        ((torusCutPairSplit π e hfin s o M₁ M₂ k hsurj hker hπ hP hδ ho hgap p).1.1 l)
        ((torusCutPairSplit π e hfin s o M₁ M₂ k hsurj hker hπ hP hδ ho hgap p).1.2 l)
        ((torusCutPairSplit π e hfin s o M₁ M₂ k hsurj hker hπ hP hδ ho hgap p).1.1
          (finRotate r l)) :=
  Prod.ext (readCells_zero_eq_assembleCells hsurj hker hπ hP hδ ho hgap p.1 l)
    (readCells_zero_eq_assembleCells hsurj hker hπ hP hδ ho hgap p.2 l)

/-- **The cut variables of the level `j` read on the torus are the cut variables of the blocks.** -/
theorem torusCutPairSplit_snd (hsurj : Function.Surjective π)
    (hker : ∀ x, π x = 0 → ∃ m : ℤ, x = m • (s (Fin.last r) - s 0))
    (hπ : π (s (Fin.last r) - s 0) = 0) (hP : 0 < h (s (Fin.last r) - s 0))
    (hδ : ∑ i, |h (e i)| ≤ 1 + 1) (ho : o (Fin.last r) = o 0)
    (hgap : ∀ l : Fin r, o l.castSucc + 3 ≤ h (s l.succ - s l.castSucc) + o l.succ)
    (p : (CubicalCell T ι k → M₁) × (CubicalCell T ι (k + 1) → M₂)) (j : Fin r) :
    (torusCutPairSplit π e hfin s o M₁ M₂ k hsurj hker hπ hP hδ ho hgap p).2 j =
      (cutRead π e hfin (o j.castSucc) (s j.castSucc) p.1,
        cutRead π e hfin (o j.castSucc) (s j.castSucc) p.2) := by
  rw [torusCutPairSplit_apply, torusCutSplit_apply, torusCutSplit_apply]
  rfl

variable (μ₁ : Measure M₁) (μ₂ : Measure M₂) [SigmaFinite μ₁] [SigmaFinite μ₂]

variable (e hfin k) in
/-- **The measure on the variables of the cells cut by the level `a`**: the products of `μ₁` and
`μ₂`. -/
noncomputable def cutMeasure (a : ℤ) : Measure (CutCellVar e hfin M₁ M₂ k a) :=
  (Measure.pi fun _ ↦ μ₁).prod (Measure.pi fun _ ↦ μ₂)

instance (a : ℤ) : SigmaFinite (cutMeasure e hfin k μ₁ μ₂ a) := by
  unfold cutMeasure
  infer_instance

/-- **Product measures on the torus variables are the products over the blocks at the levels.** -/
theorem measurePreserving_torusCutPairSplit [Fintype T] (hsurj : Function.Surjective π)
    (hker : ∀ x, π x = 0 → ∃ m : ℤ, x = m • (s (Fin.last r) - s 0))
    (hπ : π (s (Fin.last r) - s 0) = 0) (hP : 0 < h (s (Fin.last r) - s 0))
    (hδ : ∑ i, |h (e i)| ≤ 1 + 1) (ho : o (Fin.last r) = o 0)
    (hgap : ∀ l : Fin r, o l.castSucc + 3 ≤ h (s l.succ - s l.castSucc) + o l.succ) :
    MeasurePreserving (torusCutPairSplit π e hfin s o M₁ M₂ k hsurj hker hπ hP hδ ho hgap)
      ((Measure.pi fun _ : CubicalCell T ι k ↦ μ₁).prod
        (Measure.pi fun _ : CubicalCell T ι (k + 1) ↦ μ₂))
      (((Measure.pi fun j : Fin r ↦ collarMeasure e hfin 0 k μ₁ μ₂ (o j.castSucc)).prod
        (Measure.pi fun l : Fin r ↦ interiorMeasure e hfin 0 k μ₁ μ₂ (o l.castSucc)
          (h (s l.succ - s l.castSucc) + o l.succ))).prod
        (Measure.pi fun j : Fin r ↦ cutMeasure e hfin k μ₁ μ₂ (o j.castSucc))) := by
  have h1 := (measurePreserving_torusCutSplit (π := π) (h := h) (e := e) (hfin := hfin) (s := s)
    (o := o) μ₁ hsurj hker hπ hP hδ ho hgap k).prod
    (measurePreserving_torusCutSplit (π := π) (h := h) (e := e) (hfin := hfin) (s := s) (o := o)
      μ₂ hsurj hker hπ hP hδ ho hgap (k + 1))
  have h2 := measurePreserving_prodProdProdComm
    ((Measure.pi fun j : Fin r ↦
        Measure.pi fun _ : collarCells e hfin 0 (o j.castSucc) k ↦ μ₁).prod
      (Measure.pi fun l : Fin r ↦ Measure.pi fun _ : interiorCells e hfin 0 (o l.castSucc)
        (h (s l.succ - s l.castSucc) + o l.succ) k ↦ μ₁))
    (Measure.pi fun j : Fin r ↦ Measure.pi fun _ : cutCells e hfin (o j.castSucc) k ↦ μ₁)
    ((Measure.pi fun j : Fin r ↦
        Measure.pi fun _ : collarCells e hfin 0 (o j.castSucc) (k + 1) ↦ μ₂).prod
      (Measure.pi fun l : Fin r ↦ Measure.pi fun _ : interiorCells e hfin 0 (o l.castSucc)
        (h (s l.succ - s l.castSucc) + o l.succ) (k + 1) ↦ μ₂))
    (Measure.pi fun j : Fin r ↦ Measure.pi fun _ : cutCells e hfin (o j.castSucc) (k + 1) ↦ μ₂)
  have h3 := measurePreserving_prodProdProdComm
    (Measure.pi fun j : Fin r ↦ Measure.pi fun _ : collarCells e hfin 0 (o j.castSucc) k ↦ μ₁)
    (Measure.pi fun l : Fin r ↦ Measure.pi fun _ : interiorCells e hfin 0 (o l.castSucc)
      (h (s l.succ - s l.castSucc) + o l.succ) k ↦ μ₁)
    (Measure.pi fun j : Fin r ↦
      Measure.pi fun _ : collarCells e hfin 0 (o j.castSucc) (k + 1) ↦ μ₂)
    (Measure.pi fun l : Fin r ↦ Measure.pi fun _ : interiorCells e hfin 0 (o l.castSucc)
      (h (s l.succ - s l.castSucc) + o l.succ) (k + 1) ↦ μ₂)
  have h4 := (measurePreserving_piProdEquivProdPi _
      (fun j : Fin r ↦ Measure.pi fun _ : collarCells e hfin 0 (o j.castSucc) k ↦ μ₁)
      (fun j : Fin r ↦
        Measure.pi fun _ : collarCells e hfin 0 (o j.castSucc) (k + 1) ↦ μ₂)).symm.prod
    (measurePreserving_piProdEquivProdPi _
      (fun l : Fin r ↦ Measure.pi fun _ : interiorCells e hfin 0 (o l.castSucc)
        (h (s l.succ - s l.castSucc) + o l.succ) k ↦ μ₁)
      (fun l : Fin r ↦ Measure.pi fun _ : interiorCells e hfin 0 (o l.castSucc)
        (h (s l.succ - s l.castSucc) + o l.succ) (k + 1) ↦ μ₂)).symm
  have h5 := (measurePreserving_piProdEquivProdPi _
    (fun j : Fin r ↦ Measure.pi fun _ : cutCells e hfin (o j.castSucc) k ↦ μ₁)
    (fun j : Fin r ↦ Measure.pi fun _ : cutCells e hfin (o j.castSucc) (k + 1) ↦ μ₂)).symm
  exact ((h4.comp h3).prod h5).comp (h2.comp h1)

end PairSplit

/-! ### The weight of a torus cut at levels with cut cells -/

section Weight

variable [LinearOrder ι] [Fintype ι]
  {hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite} {r : ℕ} {s : Fin (r + 1) → X} {o : Fin (r + 1) → ℤ}
  {k : ℕ}

variable (π e hfin) in
/-- **The weight of the cells cut by a level**, read on the torus at `j`: `e^{-F²/2}` on the cut
`(k + 1)`-cells and `dz = 0` on the cut `(k + 2)`-cells. -/
noncomputable def torusCutWeight (a : ℤ) (e' : ι → T) (q : ℝ) (j : X)
    (p : (CubicalCell T ι k → ℝ) × (CubicalCell T ι (k + 1) → ℤ)) : ℝ :=
  (∏ σ ∈ cutCells e hfin a (k + 1),
      Real.exp (-torusField q e' p (cellProj π (cellTranslate j σ)) ^ 2 / 2)) *
    ∏ Q ∈ cutCells e hfin a (k + 2),
      if coboundary e' (k + 1) p.2 (cellProj π (cellTranslate j Q)) = 0 then (1 : ℝ) else 0

/-- **The weights of the slabs of half-width `0` and of the cut cells make the Gaussian weight of
the torus**: `∏_l w_l(D_l) ∏_j c_j = e^{-‖F‖²/2} [dz = 0]`, `D_l` the slab `l` of half-width `0`
read on the torus, for every split `θ` of the cells in the levels. -/
theorem prod_slabWeight_readSlab_mul_torusCutWeight [Fintype T] {e' : ι → T}
    (hπe : ∀ i, π (e i) = e' i) (q : ℝ) (θ : CubicalCell X ι (k + 1) → ℝ)
    (hsurj : Function.Surjective π)
    (hker : ∀ x, π x = 0 → ∃ m : ℤ, x = m • (s (Fin.last r) - s 0))
    (hπ : π (s (Fin.last r) - s 0) = 0) (hP : 0 < h (s (Fin.last r) - s 0))
    (hδ : ∑ i, |h (e i)| ≤ 1 + 1) (ho : o (Fin.last r) = o 0)
    (hgap : ∀ l : Fin r, o l.castSucc + 3 ≤ h (s l.succ - s l.castSucc) + o l.succ)
    (p : (CubicalCell T ι k → ℝ) × (CubicalCell T ι (k + 1) → ℤ)) :
    (∏ l : Fin r, slabWeight e hfin 0 q θ (s l.succ - s l.castSucc) (o (finRotate r l).castSucc)
        (readSlab π e hfin 0 (s l.castSucc) (o l.castSucc)
          (h (s l.succ - s l.castSucc) + o l.succ) p)) *
      ∏ j : Fin r, torusCutWeight π e hfin (o j.castSucc) e' q (s j.castSucc) p =
      Real.exp (-(∑ σ, torusField q e' p σ ^ 2) / 2) *
        if coboundary e' (k + 1) p.2 = 0 then 1 else 0 := by
  classical
  have hH : ∀ l : Fin r, o l.castSucc ≤ h (s l.succ - s l.castSucc) + o l.succ := fun l ↦ by
    have := hgap l
    omega
  have hv : ∀ l : Fin r,
      o (finRotate r l).castSucc + h (s l.succ - s l.castSucc) =
        h (s l.succ - s l.castSucc) + o l.succ := fun l ↦ by
    rw [← apply_succ_eq_apply_castSucc_finRotate ho l, add_comm]
  set g : CubicalCell T ι (k + 1) → ℝ := fun σ ↦ Real.exp (-torusField q e' p σ ^ 2 / 2)
  set qL : CubicalCell X ι (k + 1) → CubicalCell T ι (k + 1) → ℝ := fun c σ ↦
    Real.exp (-(θ c * torusField q e' p σ ^ 2))
  set qU : CubicalCell X ι (k + 1) → CubicalCell T ι (k + 1) → ℝ := fun c σ ↦
    Real.exp (-((1 / 2 - θ c) * torusField q e' p σ ^ 2))
  set χ : CubicalCell T ι (k + 2) → ℝ := fun Q ↦ if coboundary e' (k + 1) p.2 Q = 0 then 1 else 0
  have hw : ∀ l : Fin r, slabWeight e hfin 0 q θ (s l.succ - s l.castSucc)
      (o (finRotate r l).castSucc) (readSlab π e hfin 0 (s l.castSucc) (o l.castSucc)
        (h (s l.succ - s l.castSucc) + o l.succ) p) =
      (∏ σ ∈ interiorCells e hfin 0 (o l.castSucc) (h (s l.succ - s l.castSucc) + o l.succ)
          (k + 1), g (cellProj π (cellTranslate (s l.castSucc) σ))) *
        (∏ c ∈ collarCells e hfin 0 (o l.castSucc) (k + 1),
          qL c (cellProj π (cellTranslate (s l.castSucc) c))) *
        (∏ c ∈ collarCells e hfin 0 (o (finRotate r l).castSucc) (k + 1),
          qU c (cellProj π (cellTranslate (s (finRotate r l).castSucc) c))) *
        ((∏ Q ∈ interiorCells e hfin 0 (o l.castSucc) (h (s l.succ - s l.castSucc) + o l.succ)
            (k + 2), χ (cellProj π (cellTranslate (s l.castSucc) Q))) *
          ∏ Q ∈ collarCells e hfin 0 (o l.castSucc) (k + 2),
            χ (cellProj π (cellTranslate (s l.castSucc) Q))) := by
    intro l
    rw [slabWeight]
    congr 1
    · congr 1
      · congr 1
        · refine Finset.prod_congr rfl fun σ hσ ↦ ?_
          rw [slabField_readSlab hπe _ p (mem_slabWindowCells_of_mem_interiorCells le_rfl hσ)]
        · refine Finset.prod_congr rfl fun c hc ↦ ?_
          rw [slabField_readSlab hπe _ p (mem_slabWindowCells_of_mem_collarCells (hH l) hc)]
      · refine Finset.prod_congr rfl fun c hc ↦ ?_
        rw [slabField_readSlab hπe _ p (cellTranslate_mem_slabWindowCells (hH l) (hv l) hc),
          cellTranslate_cellTranslate, sub_add_cancel, cellProj_cellTranslate_succ hπ l c]
    · congr 1
      · refine Finset.prod_congr rfl fun Q hQ ↦ ?_
        rw [slabCurl_readSlab hπe _ p (mem_slabWindowCells_of_mem_interiorCells le_rfl hQ)]
      · refine Finset.prod_congr rfl fun Q hQ ↦ ?_
        rw [slabCurl_readSlab hπe _ p (mem_slabWindowCells_of_mem_collarCells (hH l) hQ)]
  simp only [hw, Finset.prod_mul_distrib, torusCutWeight]
  have hrot : ∏ l : Fin r, ∏ c ∈ collarCells e hfin 0 (o (finRotate r l).castSucc) (k + 1),
      qU c (cellProj π (cellTranslate (s (finRotate r l).castSucc) c)) =
      ∏ j : Fin r, ∏ c ∈ collarCells e hfin 0 (o j.castSucc) (k + 1),
        qU c (cellProj π (cellTranslate (s j.castSucc) c)) :=
    Fintype.prod_equiv (finRotate r) _ _ fun _ ↦ rfl
  rw [hrot]
  have hcollar : (∏ j : Fin r, ∏ c ∈ collarCells e hfin 0 (o j.castSucc) (k + 1),
      qL c (cellProj π (cellTranslate (s j.castSucc) c))) *
      (∏ j : Fin r, ∏ c ∈ collarCells e hfin 0 (o j.castSucc) (k + 1),
        qU c (cellProj π (cellTranslate (s j.castSucc) c))) =
      ∏ j : Fin r, ∏ c ∈ collarCells e hfin 0 (o j.castSucc) (k + 1),
        g (cellProj π (cellTranslate (s j.castSucc) c)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun c _ ↦ ?_
    simp only [qL, qU, g, ← Real.exp_add]
    congr 1
    ring
  have hg := prod_torus_eq_prod_cutBlocks (π := π) (hfin := hfin) (o := o) hsurj hker hπ hP hδ
    ho hgap g
  have hχ := prod_torus_eq_prod_cutBlocks (π := π) (hfin := hfin) (o := o) hsurj hker hπ hP hδ
    ho hgap χ
  have hexp : ∏ σ, g σ = Real.exp (-(∑ σ, torusField q e' p σ ^ 2) / 2) := by
    simp only [g, ← Real.exp_sum]
    congr 1
    rw [← Finset.sum_div, ← Finset.sum_neg_distrib]
  have hind : ∏ Q, χ Q = if coboundary e' (k + 1) p.2 = 0 then 1 else 0 := by
    simp only [χ]
    rw [Finset.prod_boole]
    congr 1
    exact propext ⟨fun h ↦ funext fun Q ↦ h Q (Finset.mem_univ _), fun h Q _ ↦ by rw [h]; rfl⟩
  rw [← hexp, ← hind, hg, hχ, ← hcollar]
  ring

end Weight

/-! ### The coboundary at a cut cell, glued from the two slabs of its level -/

section Glue

variable [LinearOrder ι] [Fintype ι] {hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite} {a : ℤ}

open Classical in
omit [AddCommGroup X] [Fintype ι] in
theorem extendCells_of_not_mem {R : Type*} [Zero R] {S : Finset (CubicalCell X ι n)}
    (u : S → R) {c : CubicalCell X ι n} (hc : c ∉ S) : extendCells S u c = 0 := by
  simp [extendCells, hc]

/-- **The coboundary of a torus cochain at a cut cell is glued from the two slabs of half-width
`0` of its level and the cut cells**: for a `(n + 1)`-cell `σ` cut by the level `a` (its faces lie
strictly above the level, strictly below it, or are cut by it: `face_cases_of_mem_cutCells`), read
on the torus at `s_a`, with the slab above read at `s_a` (lower level `a`), the slab below read at
`s_b` (`σ` lying at its top translated by `v`, `π (s_b + v) = π s_a`, `H_b = h v + a`, any lower
level `o_b` below `H_b`) and the cut cells read at `s_a`,
`d u (σ) = d u_a (σ) + d u_b (σ + v) + d u_X (σ)`, all cochains extended by zero. -/
theorem coboundary_cut_eq {e' : ι → T} (hπe : ∀ i, π (e i) = e' i) {R : Type*} [CommRing R]
    {sa sb v : X} (hv : π (sb + v) = π sa) {ob Ha Hb : ℤ} (hHa : a + 1 ≤ Ha)
    (hHb : Hb = h v + a) (hob : ob + 1 ≤ Hb) (u : CubicalCell T ι n → R)
    {σ : CubicalCell X ι (n + 1)} (hσ : σ ∈ cutCells e hfin a (n + 1)) :
    coboundary e' n u (cellProj π (cellTranslate sa σ)) =
      coboundary e n (extendCells _ (readCells π e hfin 0 sa a Ha u)) σ +
        coboundary e n (extendCells _ (readCells π e hfin 0 sb ob Hb u)) (cellTranslate v σ) +
          coboundary e n (extendCells (cutCells e hfin a n)
            fun c ↦ u (cellProj π (cellTranslate sa c.1))) σ := by
  have hσ' := mem_cutCells.1 hσ
  -- the torus coboundary as a coboundary on the cylinder
  have hA := congrFun (coboundary_comp (R := R) (e := e) (e' := e') (k := n)
    (φ := fun x ↦ π (x + sa)) (fun x i ↦ by simp only [map_add, hπe]; abel) u) σ
  have hB := congrFun (coboundary_comp (R := R) (e := e) (e' := e) (k := n)
    (φ := fun x ↦ x + v) (fun x i ↦ by abel)
    (extendCells _ (readCells π e hfin 0 sb ob Hb u))) σ
  change coboundary e n (fun c ↦ u (cellProj π (cellTranslate sa c))) σ =
    coboundary e' n u (cellProj π (cellTranslate sa σ)) at hA
  rw [← hA, show cellTranslate v σ = ⟨σ.site + v, σ.dirs⟩ from rfl, ← hB, ← Pi.add_apply,
    ← map_add, ← Pi.add_apply, ← map_add]
  refine coboundary_eq_of_eq_on_faces fun j b ↦ ?_
  have hmin := heightMin_le_heightMin_face h e σ j b
  have hmax := heightMax_face_le_heightMax h e σ j b
  have h1 := hσ'.1.1
  have h2 := hσ'.1.2
  have hfmin : (cellTranslate v (σ.face e j b)).heightMin h e =
      (σ.face e j b).heightMin h e + h v := heightMin_translate h e _ v
  have hfmax : (cellTranslate v (σ.face e j b)).heightMax h e =
      (σ.face e j b).heightMax h e + h v := heightMax_translate h e _ v
  change u (cellProj π (cellTranslate sa (σ.face e j b))) =
    extendCells _ (readCells π e hfin 0 sa a Ha u) (σ.face e j b) +
      extendCells _ (readCells π e hfin 0 sb ob Hb u) (cellTranslate v (σ.face e j b)) +
        extendCells (cutCells e hfin a n) (fun c ↦ u (cellProj π (cellTranslate sa c.1)))
          (σ.face e j b)
  rcases face_cases_of_mem_cutCells hσ j b with ⟨hu1, hu2⟩ | ⟨hl1, hl2⟩ | hX
  · have ha : σ.face e j b ∈ slabWindowCells e hfin 0 a Ha n :=
      (mem_windowCells hfin).2 ⟨by omega, by omega⟩
    have hb : cellTranslate v (σ.face e j b) ∉ slabWindowCells e hfin 0 ob Hb n := fun hb ↦ by
      have := ((mem_windowCells hfin).1 hb).2
      omega
    have hX : σ.face e j b ∉ cutCells e hfin a n := fun hX ↦ by
      have := (mem_cutCells.1 hX).2.1
      omega
    rw [extendCells_of_mem _ ha, extendCells_of_not_mem _ hb, extendCells_of_not_mem _ hX,
      add_zero, add_zero]
    rfl
  · have ha : σ.face e j b ∉ slabWindowCells e hfin 0 a Ha n := fun ha ↦ by
      have := ((mem_windowCells hfin).1 ha).1
      omega
    have hb : cellTranslate v (σ.face e j b) ∈ slabWindowCells e hfin 0 ob Hb n :=
      (mem_windowCells hfin).2 ⟨by omega, by omega⟩
    have hX : σ.face e j b ∉ cutCells e hfin a n := fun hX ↦ by
      have := (mem_cutCells.1 hX).2.2
      omega
    rw [extendCells_of_not_mem _ ha, zero_add, extendCells_of_mem _ hb,
      extendCells_of_not_mem _ hX, add_zero]
    simp only [readCells]
    congr 1
    refine CubicalCell.ext ?_ rfl
    simp only [cellProj_site, cellTranslate_site]
    rw [add_assoc, add_comm v sb, map_add π (σ.face e j b).site (sb + v), hv, ← map_add]
  · have hX' := mem_cutCells.1 hX
    have ha : σ.face e j b ∉ slabWindowCells e hfin 0 a Ha n := fun ha ↦ by
      have := ((mem_windowCells hfin).1 ha).1
      omega
    have hb : cellTranslate v (σ.face e j b) ∉ slabWindowCells e hfin 0 ob Hb n := fun hb ↦ by
      have := ((mem_windowCells hfin).1 hb).2
      omega
    rw [extendCells_of_not_mem _ ha, extendCells_of_not_mem _ hb, extendCells_of_mem _ hX,
      zero_add, zero_add]

end Glue

/-! ### Incidence matrices and the data of the slabs at the cut cells -/

section Incidence

open scoped Matrix

variable [LinearOrder ι] [Fintype ι] [DecidableEq X] {hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite}

variable (e) in
/-- **The incidence matrix of two families of cells**: `[σ : b] = d (single b 1) σ ∈ ℤ`, for
`(n + 1)`-cells `fA σ` and `n`-cells `fB b`. -/
noncomputable def cellIncidence {A B : Type*} (fA : A → CubicalCell X ι (n + 1))
    (fB : B → CubicalCell X ι n) : Matrix A B ℤ :=
  Matrix.of fun σ b ↦ coboundary e n (Pi.single (fB b) 1 : CubicalCell X ι n → ℤ) (fA σ)

/-- **The coboundary of a cochain supported on a finite set of cells is its incidence matrix**:
`d (u extended by zero) (σ) = ∑_b [σ : b] u b`. -/
theorem coboundary_extendCells_eq_mulVec {R : Type*} [CommRing R] {A : Type*}
    (fA : A → CubicalCell X ι (n + 1)) (S : Finset (CubicalCell X ι n)) (u : S → R) (σ : A) :
    coboundary e n (extendCells S u) (fA σ) =
      ((cellIncidence e fA (Subtype.val : S → CubicalCell X ι n)).map (Int.cast : ℤ → R) *ᵥ u)
        σ := by
  classical
  have hu : extendCells S u = ∑ b : S, u b • (Pi.single b.1 1 : CubicalCell X ι n → R) := by
    funext c
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero]
    by_cases hc : c ∈ S
    · rw [extendCells_of_mem _ hc, Finset.sum_eq_single ⟨c, hc⟩ (fun b _ hb ↦ ite_eq_right
        fun h ↦ hb (Subtype.ext h.symm)) (fun h ↦ absurd (Finset.mem_univ _) h), ite_eq_left rfl]
    · rw [extendCells_of_not_mem _ hc]
      exact (Finset.sum_eq_zero fun b _ ↦ ite_eq_right fun h ↦ hc (by rw [h]; exact b.2)).symm
  rw [hu, map_sum, Finset.sum_apply]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, cellIncidence, Matrix.of_apply]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [coboundary_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  congr 1
  have h := congrFun (coboundary_map (e := e) (Int.castRingHom R)
    (Pi.single b.1 1 : CubicalCell X ι n → ℤ)) (fA σ)
  have h1 : (fun c ↦ (Int.castRingHom R) ((Pi.single b.1 1 : CubicalCell X ι n → ℤ) c)) =
      (Pi.single b.1 1 : CubicalCell X ι n → R) := by
    funext c
    by_cases hc : c = b.1
    · subst hc; simp
    · simp [hc]
  rw [h1] at h
  simpa using h

/-- A cell with a nonzero incidence on `b` has `b` as a face. -/
theorem exists_face_eq_of_coboundary_single_ne_zero {b : CubicalCell X ι n}
    {σ : CubicalCell X ι (n + 1)}
    (hσ : coboundary e n (Pi.single b 1 : CubicalCell X ι n → ℤ) σ ≠ 0) :
    ∃ j bb, σ.face e j bb = b := by
  by_contra hne
  simp only [not_exists] at hne
  refine hσ ?_
  rw [coboundary_eq_sum_faces]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [Pi.single_eq_of_ne (hne j true), Pi.single_eq_of_ne (hne j false), sub_zero, mul_zero]

omit [DecidableEq X] in
/-- **A cell with a face cut by a level is cut by it**, when all cells have span at most `2`. -/
theorem mem_cutCells_of_face_mem (hδ : ∑ i, |h (e i)| ≤ 1 + 1) {a : ℤ}
    {σ : CubicalCell X ι (n + 1)} (j : (σ.dirs : Finset ι)) (bb : Bool)
    (hb : σ.face e j bb ∈ cutCells e hfin a n) : σ ∈ cutCells e hfin a (n + 1) := by
  have hb' := mem_cutCells.1 hb
  have hmin := heightMin_le_heightMin_face h e σ j bb
  have hmax := heightMax_face_le_heightMax h e σ j bb
  have hspan := heightMax_sub_heightMin_le h e σ
  exact mem_cutCells.2 ⟨⟨by omega, by omega⟩, by omega, by omega⟩

/-- **The product of the incidences of three consecutive degrees of cut cells vanishes**: a cell
with a face cut by the level is cut by it (`mem_cutCells_of_face_mem`), so the product is the
full `d ∘ d = 0`. -/
theorem cellIncidence_mul_cellIncidence_cut (hδ : ∑ i, |h (e i)| ≤ 1 + 1) (a : ℤ) :
    cellIncidence e (Subtype.val : cutCells e hfin a (n + 2) → _)
        (Subtype.val : cutCells e hfin a (n + 1) → CubicalCell X ι (n + 1)) *
      cellIncidence e (Subtype.val : cutCells e hfin a (n + 1) → _)
        (Subtype.val : cutCells e hfin a n → CubicalCell X ι n) = 0 := by
  classical
  ext Q b
  have h := congrFun (coboundary_coboundary (e := e)
    (Pi.single b.1 1 : CubicalCell X ι n → ℤ)) Q.1
  -- the coboundary of the single cut cell `b` is supported on the cut cells
  have hsupp : coboundary e n (Pi.single b.1 1 : CubicalCell X ι n → ℤ) =
      extendCells (cutCells e hfin a (n + 1))
        (fun σ ↦ coboundary e n (Pi.single b.1 1 : CubicalCell X ι n → ℤ) σ.1) := by
    funext σ
    by_cases hσ : σ ∈ cutCells e hfin a (n + 1)
    · rw [extendCells_of_mem _ hσ]
    · rw [extendCells_of_not_mem _ hσ]
      by_contra hne
      obtain ⟨j, bb, hjb⟩ := exists_face_eq_of_coboundary_single_ne_zero hne
      exact hσ (mem_cutCells_of_face_mem hδ j bb (hjb ▸ b.2))
  rw [hsupp, coboundary_extendCells_eq_mulVec] at h
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, cellIncidence] using h

variable (e hfin) in
/-- **The data of a slab at the cells cut by its lower level** `o`: the coboundary of its cochain
`w` (extended by zero) at the cut cells, the contribution of their faces lying above the level. -/
noncomputable def cutUpper {R : Type*} [CommRing R] {o H : ℤ}
    (w : slabWindowCells e hfin 0 o H n → R) : cutCells e hfin o (n + 1) → R :=
  fun σ ↦ coboundary e n (extendCells _ w) σ.1

variable (e hfin) in
/-- **The data of a slab at the cells cut by its upper level** `H = h v + o'`, read back by `v`:
minus the coboundary of its cochain at the translated cut cells, the contribution of their faces
lying below the level with the sign of the lower side. -/
noncomputable def cutLower {R : Type*} [CommRing R] (v : X) (o' : ℤ) {o H : ℤ}
    (w : slabWindowCells e hfin 0 o H n → R) : cutCells e hfin o' (n + 1) → R :=
  fun σ ↦ -coboundary e n (extendCells _ w) (cellTranslate v σ.1)

omit [DecidableEq X] in
/-- The data of a slab at the cells cut by its lower level depend continuously on its real
variables. -/
theorem continuous_cutUpper {o H : ℤ} :
    Continuous fun w : slabWindowCells e hfin 0 o H n → ℝ ↦ cutUpper e hfin w := by
  refine continuous_pi fun σ ↦ ?_
  simp only [cutUpper, coboundary_eq_sum_faces]
  exact continuous_finsetSum _ fun j _ ↦ continuous_const.mul
    ((continuous_extendCells_apply _ _).sub (continuous_extendCells_apply _ _))

omit [DecidableEq X] in
/-- The data of a slab at the cells cut by its upper level depend continuously on its real
variables. -/
theorem continuous_cutLower (v : X) (o' : ℤ) {o H : ℤ} :
    Continuous fun w : slabWindowCells e hfin 0 o H n → ℝ ↦ cutLower e hfin v o' w := by
  refine continuous_pi fun σ ↦ ?_
  simp only [cutLower, coboundary_eq_sum_faces]
  exact (continuous_finsetSum _ fun j _ ↦ continuous_const.mul
    ((continuous_extendCells_apply _ _).sub (continuous_extendCells_apply _ _))).neg

/-- **The coboundary at the cells cut by a level, in the data of the two slabs and the incidence
of the cut cells** (`coboundary_cut_eq`): `d u = cutUpper u_a - cutLower u_b + D u_X`. -/
theorem coboundary_cut_eq_mulVec {e' : ι → T} (hπe : ∀ i, π (e i) = e' i) {R : Type*}
    [CommRing R] {a : ℤ} {sa sb v : X} (hv : π (sb + v) = π sa) {ob Ha Hb : ℤ}
    (hHa : a + 1 ≤ Ha) (hHb : Hb = h v + a) (hob : ob + 1 ≤ Hb) (u : CubicalCell T ι n → R)
    (σ : cutCells e hfin a (n + 1)) :
    coboundary e' n u (cellProj π (cellTranslate sa σ.1)) =
      cutUpper e hfin (readCells π e hfin 0 sa a Ha u) σ -
        cutLower e hfin v a (readCells π e hfin 0 sb ob Hb u) σ +
          ((cellIncidence e (Subtype.val : cutCells e hfin a (n + 1) → _)
            (Subtype.val : cutCells e hfin a n → CubicalCell X ι n)).map (Int.cast : ℤ → R) *ᵥ
              fun c ↦ u (cellProj π (cellTranslate sa c.1))) σ := by
  rw [coboundary_cut_eq hπe hv hHa hHb hob u σ.2, ← coboundary_extendCells_eq_mulVec, cutUpper,
    cutLower, sub_neg_eq_add]

end Incidence

end CubicalCochain
