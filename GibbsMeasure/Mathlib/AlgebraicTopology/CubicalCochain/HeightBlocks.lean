/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.HeightStrip
public import GibbsMeasure.Mathlib.MeasureTheory.Constructions.PiSigma

/-!
# Cochains of a torus as cochains of the standard blocks of a chain

On a cylinder `X` with a height `h` whose fibres are finite, the windows are finite sets of cells
(`windowCells`); the **standard collar of the level `o`** is the collar of `o` (`collarCells`) and
the **standard slab interior between `o` and `H`** is the slab window between them
(`interiorCells`). A chain of levels on the cylinder is given by points `s₀, …, s_r` and offsets
`o₀, …, o_r` (the level `a_j = h s_j + o_j`; offsets reach the levels that are not heights of
points, e.g. the link planes of a coordinate direction, of odd doubled height); the collar of
`a_j` is the translate by `s_j` of the standard collar of `o_j`, and the slab window between `a_j`
and `a_{j+1}` the translate of the standard slab interior between `o_j` and
`h (s_{j+1} - s_j) + o_{j+1}` (`cellTranslate_mem_collar_iff`, `cellTranslate_mem_slabWindow_iff`).
The offsets `0` are the levels of the points.

For a torus `T` with `π : X →+ T` onto with kernel `ℤ (s_r - s₀)` and `o_r = o₀`, the torus
cells are therefore the cells of `r` standard collars and of the `r` standard slab interiors
(`torusStdEquiv`, the torus cell `π (c + s_j)` for a standard cell `c` of the block `j`). Hence
**a cochain of the torus is a family of cochains of the standard blocks** (`torusSplit`), and
product measures on the cochains of the torus are the products over the blocks
(`measurePreserving_torusSplit`): the standard blocks do not depend on the torus, only on the
heights and offsets of the slabs.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §4.2.
-/

@[expose] public section

open Finset MeasureTheory

namespace CubicalCochain

open CubicalCell

variable {X T ι : Type*} [AddCommGroup X] [AddCommGroup T] {π : X →+ T} {h : X →+ ℤ} {e : ι → X}
  {k : ℕ}

/-! ### Windows as finite sets of cells -/

section Cells

variable (hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite) [Finite ι]

/-- **The cells of the window `[lo, hi]`**, a finite set when the fibres of the height are. -/
noncomputable def windowCells (lo hi : ℤ) (k : ℕ) : Finset (CubicalCell X ι k) :=
  (finite_heightWindow (e := e) (k := k) hfin lo hi).toFinset

theorem mem_windowCells {lo hi : ℤ} {c : CubicalCell X ι k} :
    c ∈ windowCells (e := e) hfin lo hi k ↔ c ∈ heightWindow h e lo hi k :=
  Set.Finite.mem_toFinset _

variable (e) in
/-- **The standard collar of the level `o`**: the cells of the window `[o - δ, o + δ]`. -/
noncomputable def collarCells (δ o : ℤ) (k : ℕ) : Finset (CubicalCell X ι k) :=
  windowCells (e := e) hfin (o - δ) (o + δ) k

theorem mem_collarCells {δ o : ℤ} {c : CubicalCell X ι k} :
    c ∈ collarCells e hfin δ o k ↔ c ∈ collar h e o δ k := by
  rw [collarCells, mem_windowCells]
  rfl

/-- **No cell spanning at least `2` lies in the standard collar of half-width `1` of an even
level** when all heights are even: at a coordinate site plane the collar holds only cells in the
plane. -/
theorem collarCells_one_eq_empty_of_even (hev : ∀ x, Even (h x)) {o : ℤ} (ho : Even o)
    (hspan : ∀ c : CubicalCell X ι k, c.heightMin h e + 2 ≤ c.heightMax h e) :
    collarCells e hfin 1 o k = ∅ :=
  Finset.eq_empty_of_forall_notMem fun c hc ↦
    not_mem_collar_one_of_even hev ho (hspan c) ((mem_collarCells hfin).1 hc)

variable (e) in
open Classical in
/-- **The standard slab interior between the levels `o` and `H`**: the cells of the slab window
between `o` and `H`. -/
noncomputable def interiorCells (δ o H : ℤ) (k : ℕ) : Finset (CubicalCell X ι k) :=
  (windowCells (e := e) hfin o H k).filter fun c ↦ c ∈ slabWindow h e δ o H k

open Classical in
theorem mem_interiorCells {δ o H : ℤ} {c : CubicalCell X ι k} :
    c ∈ interiorCells e hfin δ o H k ↔ c ∈ slabWindow h e δ o H k := by
  rw [interiorCells, mem_filter, mem_windowCells]
  exact ⟨fun hc ↦ hc.2, fun hc ↦ ⟨hc.1, hc⟩⟩

end Cells

/-! ### Translates of the standard blocks -/

section Translate

/-- The translate of a cell. -/
def cellTranslate (v : X) (c : CubicalCell X ι k) : CubicalCell X ι k :=
  ⟨c.site + v, c.dirs⟩

@[simp]
theorem cellTranslate_site (v : X) (c : CubicalCell X ι k) :
    (cellTranslate v c).site = c.site + v :=
  rfl

@[simp]
theorem cellTranslate_dirs (v : X) (c : CubicalCell X ι k) : (cellTranslate v c).dirs = c.dirs :=
  rfl

theorem cellTranslate_cellTranslate (v w : X) (c : CubicalCell X ι k) :
    cellTranslate w (cellTranslate v c) = cellTranslate (v + w) c := by
  simp [cellTranslate, add_assoc]

@[simp]
theorem cellTranslate_zero (c : CubicalCell X ι k) : cellTranslate 0 c = c := by
  simp [cellTranslate]

theorem cellTranslate_neg_cellTranslate (v : X) (c : CubicalCell X ι k) :
    cellTranslate (-v) (cellTranslate v c) = c := by
  rw [cellTranslate_cellTranslate, add_neg_cancel, cellTranslate_zero]

theorem cellTranslate_cellTranslate_neg (v : X) (c : CubicalCell X ι k) :
    cellTranslate v (cellTranslate (-v) c) = c := by
  rw [cellTranslate_cellTranslate, neg_add_cancel, cellTranslate_zero]

/-- A translation moves a window by the height of the translation. -/
theorem cellTranslate_mem_heightWindow_iff (v : X) {lo hi : ℤ} (c : CubicalCell X ι k) :
    cellTranslate v c ∈ heightWindow h e (lo + h v) (hi + h v) k ↔
      c ∈ heightWindow h e lo hi k :=
  mem_heightWindow_translate c v

theorem cellTranslate_mem_collar_iff (v : X) {a δ : ℤ} (c : CubicalCell X ι k) :
    cellTranslate v c ∈ collar h e (a + h v) δ k ↔ c ∈ collar h e a δ k := by
  rw [collar, collar, ← cellTranslate_mem_heightWindow_iff v c]
  rw [show a + h v - δ = a - δ + h v by ring, show a + h v + δ = a + δ + h v by ring]

theorem cellTranslate_mem_slabWindow_iff (v : X) {δ a a' : ℤ} (c : CubicalCell X ι k) :
    cellTranslate v c ∈ slabWindow h e δ (a + h v) (a' + h v) k ↔
      c ∈ slabWindow h e δ a a' k := by
  simp only [slabWindow, Set.mem_sdiff, Set.mem_union, cellTranslate_mem_heightWindow_iff,
    cellTranslate_mem_collar_iff]

end Translate

/-! ### The torus cells as standard blocks -/

section Torus

variable (π h e) (hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite) [Fintype ι] (δ : ℤ) {r : ℕ}
  (s : Fin (r + 1) → X) (o : Fin (r + 1) → ℤ)

/-- **The standard blocks of a chain** `s₀, …, s_r` of points of the cylinder with offsets
`o₀, …, o_r` (the levels `h (s_j) + o_j`): `inl j` the standard collar of the level `o_j`, `inr j`
the standard slab interior between `o_j` and `h (s_{j+1} - s_j) + o_{j+1}`. -/
noncomputable def stdBlock (k : ℕ) : Fin r ⊕ Fin r → Finset (CubicalCell X ι k)
  | .inl j => collarCells e hfin δ (o j.castSucc) k
  | .inr j => interiorCells e hfin δ (o j.castSucc) (h (s j.succ - s j.castSucc) + o j.succ) k

variable {π h e hfin δ s o}

theorem mem_chainBlock_iff_mem_stdBlock (b : Fin r ⊕ Fin r) (c : CubicalCell X ι k) :
    cellTranslate (s (Sum.elim Fin.castSucc Fin.castSucc b)) c ∈
        chainBlock h e δ (fun j ↦ h (s j) + o j) k b ↔ c ∈ stdBlock h e hfin δ s o k b := by
  rcases b with j | j
  · simp only [chainBlock, stdBlock, Sum.elim_inl, mem_collarCells]
    have := cellTranslate_mem_collar_iff (h := h) (e := e) (a := o j.castSucc) (δ := δ)
      (s j.castSucc) c
    rwa [add_comm (o j.castSucc)] at this
  · simp only [chainBlock, stdBlock, Sum.elim_inr, mem_interiorCells]
    have := cellTranslate_mem_slabWindow_iff (h := h) (e := e) (δ := δ) (a := o j.castSucc)
      (a' := h (s j.succ - s j.castSucc) + o j.succ) (s j.castSucc) c
    rwa [add_comm (o j.castSucc), map_sub, show h (s j.succ) - h (s j.castSucc) + o j.succ +
      h (s j.castSucc) = h (s j.succ) + o j.succ by ring, ← map_sub] at this

variable (π h e hfin δ s o)

/-- **A chain block is the translate of its standard block.** -/
noncomputable def chainBlockEquivStd (k : ℕ) (b : Fin r ⊕ Fin r) :
    chainBlock h e δ (fun j ↦ h (s j) + o j) k b ≃ stdBlock h e hfin δ s o k b where
  toFun c := ⟨cellTranslate (-s (Sum.elim Fin.castSucc Fin.castSucc b)) c.1, by
    rw [← mem_chainBlock_iff_mem_stdBlock, cellTranslate_cellTranslate_neg]
    exact c.2⟩
  invFun c := ⟨cellTranslate (s (Sum.elim Fin.castSucc Fin.castSucc b)) c.1,
    (mem_chainBlock_iff_mem_stdBlock b c.1).2 c.2⟩
  left_inv c := Subtype.ext (cellTranslate_cellTranslate_neg _ _)
  right_inv c := Subtype.ext (cellTranslate_neg_cellTranslate _ _)

/-- **The torus cells are the cells of the standard blocks.** For a chain `s₀, …, s_r` of points of
the cylinder with offsets `o_j` (`o_r = o₀`) whose levels `h (s_j) + o_j` have gaps larger than
`2δ`, and `π` onto with kernel `ℤ (s_r - s₀)`, a torus cell is `π (c + s_j)` for exactly one block
`j` and standard cell `c`. -/
noncomputable def torusStdEquiv (hsurj : Function.Surjective π)
    (hker : ∀ x, π x = 0 → ∃ m : ℤ, x = m • (s (Fin.last r) - s 0))
    (hπ : π (s (Fin.last r) - s 0) = 0) (hP : 0 < h (s (Fin.last r) - s 0)) (hδ0 : 0 ≤ δ)
    (hδ : ∑ i, |h (e i)| ≤ δ + 1) (ho : o (Fin.last r) = o 0)
    (hgap : ∀ j : Fin r, h (s j.castSucc) + o j.castSucc + 2 * δ < h (s j.succ) + o j.succ)
    (k : ℕ) :
    CubicalCell T ι k ≃ Σ b : Fin r ⊕ Fin r, stdBlock h e hfin δ s o k b :=
  have ha : StrictMono fun j ↦ h (s j) + o j := Fin.strictMono_iff_lt_succ.2 fun j ↦ by
    have := hgap j
    omega
  (torusBlockEquiv π h e (s (Fin.last r) - s 0) δ (fun j ↦ h (s j) + o j) hsurj hπ hker hP hδ0
      hδ ha hgap (by simp only [map_sub, ho]; ring) k).trans
    (Equiv.sigmaCongrRight (chainBlockEquivStd h e hfin δ s o k))

/-- **The torus cell of a standard block cell**: `π (c + s_j)`. -/
theorem torusStdEquiv_symm_apply (hsurj : Function.Surjective π)
    (hker : ∀ x, π x = 0 → ∃ m : ℤ, x = m • (s (Fin.last r) - s 0))
    (hπ : π (s (Fin.last r) - s 0) = 0) (hP : 0 < h (s (Fin.last r) - s 0)) (hδ0 : 0 ≤ δ)
    (hδ : ∑ i, |h (e i)| ≤ δ + 1) (ho : o (Fin.last r) = o 0)
    (hgap : ∀ j : Fin r, h (s j.castSucc) + o j.castSucc + 2 * δ < h (s j.succ) + o j.succ)
    (c : Σ b : Fin r ⊕ Fin r, stdBlock h e hfin δ s o k b) :
    (torusStdEquiv π h e hfin δ s o hsurj hker hπ hP hδ0 hδ ho hgap k).symm c =
      cellProj π (cellTranslate (s (Sum.elim Fin.castSucc Fin.castSucc c.1)) c.2.1) :=
  rfl

end Torus

/-! ### Cochains of the torus as cochains of the standard blocks -/

section Split

variable (π h e) (hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite) [Fintype ι] (δ : ℤ) {r : ℕ}
  (s : Fin (r + 1) → X) (o : Fin (r + 1) → ℤ) (M : Type*) [MeasurableSpace M]

/-- **A cochain of the torus as cochains of the standard blocks**: on the standard collar `j`
and the standard slab interior `j`, `c ↦ u (π (c + s_j))`. -/
noncomputable def torusSplit (hsurj : Function.Surjective π)
    (hker : ∀ x, π x = 0 → ∃ m : ℤ, x = m • (s (Fin.last r) - s 0))
    (hπ : π (s (Fin.last r) - s 0) = 0) (hP : 0 < h (s (Fin.last r) - s 0)) (hδ0 : 0 ≤ δ)
    (hδ : ∑ i, |h (e i)| ≤ δ + 1) (ho : o (Fin.last r) = o 0)
    (hgap : ∀ j : Fin r, h (s j.castSucc) + o j.castSucc + 2 * δ < h (s j.succ) + o j.succ)
    (k : ℕ) :
    (CubicalCell T ι k → M) ≃ᵐ
      ((j : Fin r) → collarCells e hfin δ (o j.castSucc) k → M) ×
        ((j : Fin r) → interiorCells e hfin δ (o j.castSucc)
          (h (s j.succ - s j.castSucc) + o j.succ) k → M) :=
  ((MeasurableEquiv.piCongrLeft (fun _ ↦ M)
      (torusStdEquiv π h e hfin δ s o hsurj hker hπ hP hδ0 hδ ho hgap k).symm).symm.trans
    (MeasurableEquiv.piCurry fun b (_ : stdBlock h e hfin δ s o k b) ↦ M)).trans
    (MeasurableEquiv.sumPiEquivProdPi fun b ↦ stdBlock h e hfin δ s o k b → M)

theorem torusSplit_apply (hsurj : Function.Surjective π)
    (hker : ∀ x, π x = 0 → ∃ m : ℤ, x = m • (s (Fin.last r) - s 0))
    (hπ : π (s (Fin.last r) - s 0) = 0) (hP : 0 < h (s (Fin.last r) - s 0)) (hδ0 : 0 ≤ δ)
    (hδ : ∑ i, |h (e i)| ≤ δ + 1) (ho : o (Fin.last r) = o 0)
    (hgap : ∀ j : Fin r, h (s j.castSucc) + o j.castSucc + 2 * δ < h (s j.succ) + o j.succ)
    (k : ℕ) (u : CubicalCell T ι k → M) :
    torusSplit π h e hfin δ s o M hsurj hker hπ hP hδ0 hδ ho hgap k u =
      (fun j c ↦ u (cellProj π (cellTranslate (s j.castSucc) c.1)),
        fun j c ↦ u (cellProj π (cellTranslate (s j.castSucc) c.1))) := by
  rfl

variable {M} (ν : Measure M) [SigmaFinite ν]

/-- **Product measures on the cochains of the torus are the products over the standard blocks.** -/
theorem measurePreserving_torusSplit (hsurj : Function.Surjective π)
    (hker : ∀ x, π x = 0 → ∃ m : ℤ, x = m • (s (Fin.last r) - s 0))
    (hπ : π (s (Fin.last r) - s 0) = 0) (hP : 0 < h (s (Fin.last r) - s 0)) (hδ0 : 0 ≤ δ)
    (hδ : ∑ i, |h (e i)| ≤ δ + 1) (ho : o (Fin.last r) = o 0)
    (hgap : ∀ j : Fin r, h (s j.castSucc) + o j.castSucc + 2 * δ < h (s j.succ) + o j.succ)
    (k : ℕ) [Fintype (CubicalCell T ι k)] :
    MeasurePreserving (torusSplit π h e hfin δ s o M hsurj hker hπ hP hδ0 hδ ho hgap k)
      (Measure.pi fun _ : CubicalCell T ι k ↦ ν)
      ((Measure.pi fun j : Fin r ↦
          Measure.pi fun _ : collarCells e hfin δ (o j.castSucc) k ↦ ν).prod
        (Measure.pi fun j : Fin r ↦ Measure.pi fun _ : interiorCells e hfin δ (o j.castSucc)
          (h (s j.succ - s j.castSucc) + o j.succ) k ↦ ν)) := by
  classical
  have h1 := (measurePreserving_piCongrLeft (fun _ : CubicalCell T ι k ↦ ν)
    (torusStdEquiv π h e hfin δ s o hsurj hker hπ hP hδ0 hδ ho hgap k).symm).symm
  have h2 := measurePreserving_piCurry_pi (fun b ↦ stdBlock h e hfin δ s o k b) ν
  have h3 := measurePreserving_sumPiEquivProdPi
    (fun b : Fin r ⊕ Fin r ↦ Measure.pi fun _ : stdBlock h e hfin δ s o k b ↦ ν)
  exact (h1.trans h2).trans h3

end Split

end CubicalCochain
