/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.PlacementGeometry
public import GibbsMeasure.Model.SlabDirac
public import GibbsMeasure.Mathlib.Algebra.Group.Fin.Rotate

/-!
# Free columns and local supports for placed slice insertions

The free column of a placement constructs one unused spatial plaquette for all
time slices. The statement ranges over every cell of every placed set, including
sets crossing period seams; it does not require placement in coordinate cells.
-/

@[expose] public section

noncomputable section

open CubicalCell AffineSignedPerm Set AbelianGauge
open scoped Pointwise

namespace CubicalCochain

/-- The free column of a placement supplies the spatial flux plaquette on every
slice, simultaneously for all placed boxes and all their cells. -/
theorem IsPlacement.exists_free_spatial_cell
    {n : ℕ} {T Y α : Type*} [AddCommGroup T] [AddCommGroup Y]
    (τ : T) (e' : Fin n → Y) (hτ : Function.Surjective fun t : ℤ ↦ t • τ)
    {B : Set (Fin (n + 1) → ℝ)} {g : α → AffineSignedPerm (Fin (n + 1))}
    (h : IsPlacement (timeHom τ e').ker B g) :
    ∃ σ₀ : CubicalCell Y (Fin n) 2, ∀ a t,
      ∀ c : CubicalCell (Fin n → ℤ) (Fin n) 2,
        (⟨Fin.cons t c.site, succDirs c.dirs⟩ :
          CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 2) ∈ cellsIn (g a • B) 2 →
        (⟨Fintype.linearCombination ℤ e' c.site, c.dirs⟩ : CubicalCell Y (Fin n) 2) ≠
          σ₀ := by
  obtain ⟨σ, hμ, hσ⟩ := h.exists_free_cell_column 0
  refine ⟨spatialPart σ hμ, ?_⟩
  intro a t c hc hcs
  obtain ⟨z, hz⟩ := hτ (t • τ - σ.site.1)
  change z • τ = t • τ - σ.site.1 at hz
  apply hσ a _ hc z
  have hd : succDirs (spatialPart σ hμ).dirs = σ.dirs := by
    apply Subtype.ext
    exact map_succEmb_preimage_succ hμ
  apply CubicalCell.ext
  · change timeHom τ e' (Fin.cons t c.site) =
      σ.site + z • timeHom τ e' (Pi.single 0 1)
    rw [timeHom_single]
    apply Prod.ext
    · simpa only [timeHom_apply, Fin.cons_zero, timeSteps_zero,
        Prod.fst_add, Prod.smul_fst] using
        (show t • τ = σ.site.1 + z • τ by rw [hz]; abel_nf)
    · simpa only [timeHom_apply, Fin.cons_succ, timeSteps_zero,
        Prod.snd_add, Prod.smul_snd, smul_zero, add_zero,
        Fintype.linearCombination_apply, spatialPart] using
        congrArg CubicalCell.site hcs
  · exact (congrArg succDirs
      (congrArg (fun c : CubicalCell Y (Fin n) 2 ↦ c.dirs) hcs)).trans hd

/-- A finite cyclic chart discharges the generator hypothesis of the slice
free-column theorem. No extra condition is imposed on the placed boxes. -/
theorem IsPlacement.exists_free_spatial_cell_of_finRotate
    {n k : ℕ} {T Y α : Type*} [AddCommGroup T] [AddCommGroup Y]
    (τ : T) (e' : Fin n → Y) (e : Fin (k + 2) ≃ T)
    (he : ∀ i, e (finRotate (k + 2) i) + τ = e i)
    {B : Set (Fin (n + 1) → ℝ)} {g : α → AffineSignedPerm (Fin (n + 1))}
    (h : IsPlacement (timeHom τ e').ker B g) :
    ∃ σ₀ : CubicalCell Y (Fin n) 2, ∀ a t,
      ∀ c : CubicalCell (Fin n → ℤ) (Fin n) 2,
        (⟨Fin.cons t c.site, succDirs c.dirs⟩ :
          CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 2) ∈ cellsIn (g a • B) 2 →
        (⟨Fintype.linearCombination ℤ e' c.site, c.dirs⟩ : CubicalCell Y (Fin n) 2) ≠
          σ₀ :=
  h.exists_free_spatial_cell τ e' fun t ↦
    ⟨((e.symm 0).val : ℤ) - (e.symm t).val, Equiv.zsmul_coordinates_of_finRotate e he t⟩


/-- A spatial cell lies in a product box exactly when its time and spatial cells do. -/
theorem cons_mem_boxCells_coordFrame_iff {n k : ℕ} {t a b : ℤ}
    {lo hi : Fin n → ℤ} {c : CubicalCell (Fin n → ℤ) (Fin n) k} :
    (⟨Fin.cons t c.site, succDirs c.dirs⟩ :
      CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) k) ∈
        boxCells coordFrame (Fin.cons a lo) (Fin.cons b hi) k ↔
      (a < 2 * t ∧ 2 * t < b) ∧ c ∈ boxCells coordFrame lo hi k := by
  simp [mem_boxCells_coordFrame_iff, Fin.forall_fin_succ, coe_succDirs]

/-- A temporal link in a unit slab reads precisely its spatial base vertex. -/
theorem temporal_link_mem_boxCells_coordFrame_iff {n : ℕ} {t : ℤ}
    {lo hi : Fin n → ℤ} {y : Fin n → ℤ} :
    linkEquiv (Fin.cons t y, 0) ∈
      boxCells coordFrame (Fin.cons (2 * t - 1) lo) (Fin.cons (2 * t + 3) hi) 1 ↔
        vertexEquiv y ∈ boxCells coordFrame lo hi 0 := by
  have ht : 2 * (t + 1) < 2 * t + 3 := by omega
  simp [mem_boxCells_coordFrame_iff, Fin.forall_fin_succ, ht, linkEquiv_apply,
    vertexEquiv_apply, Set.powersetCard.val_ofCard]

/-- Membership of a local spatial link supplies all four links read by its
lattice insertion on a time slab. -/
theorem link_mem_slab_box_of_mem {n : ℕ} {lo hi : Fin n → ℤ}
    {y : Fin n → ℤ} {ν : Fin n}
    (h : linkEquiv (y, ν) ∈ boxCells coordFrame lo hi 1) (t : ℤ) :
    let low := Fin.cons (2 * t - 1) lo
    let high := Fin.cons (2 * t + 3) hi
    linkEquiv (Fin.cons (t + 1) y, ν.succ) ∈ boxCells coordFrame low high 1 ∧
      linkEquiv (Fin.cons t y, ν.succ) ∈ boxCells coordFrame low high 1 ∧
      linkEquiv (Fin.cons t y, 0) ∈ boxCells coordFrame low high 1 ∧
      linkEquiv (Fin.cons t (y + Pi.single ν 1), 0) ∈ boxCells coordFrame low high 1 := by
  intro low high
  have hvertex (upper : Bool) :
      vertexEquiv (if upper then y + Pi.single ν 1 else y) ∈
        boxCells coordFrame lo hi 0 := by
    have hf := face_mem_boxCells h
      (⟨ν, by simp [linkEquiv_apply, Set.powersetCard.val_ofCard]⟩) upper
    convert hf using 1
    apply CubicalCell.ext
    · rfl
    · apply Subtype.ext
      change ∅ = _
      exact (Finset.card_eq_zero.mp (Set.powersetCard.card_eq _)).symm
  have hspatial (s : ℤ) (hs : 2 * t - 1 < 2 * s ∧ 2 * s < 2 * t + 3) :
      linkEquiv (Fin.cons s y, ν.succ) ∈ boxCells coordFrame low high 1 := by
    have hcell := (cons_mem_boxCells_coordFrame_iff (c := linkEquiv (y, ν))).2 ⟨hs, h⟩
    convert hcell using 1
    apply CubicalCell.ext rfl
    apply Subtype.ext
    simp [linkEquiv_apply, Set.powersetCard.val_ofCard]
  exact ⟨hspatial (t + 1) (by omega), hspatial t (by omega),
    temporal_link_mem_boxCells_coordFrame_iff.2 (hvertex false),
    temporal_link_mem_boxCells_coordFrame_iff.2 (hvertex true)⟩


/-- Equal quotient sites on equal time slices have a unique placement and spatial lift. -/
theorem EmbedsDisjointly.eq_of_spatial_site_map_eq
    {n : ℕ} {T Y α : Type*} [AddCommGroup T] [AddCommGroup Y]
    {τ : T} {e' : Fin n → Y} {B : α → Set (Fin (n + 1) → ℝ)}
    (h : EmbedsDisjointly (timeHom τ e').ker B)
    {a b : α} {t u : ℤ} {x y : Fin n → ℤ}
    (hx : intVec (Fin.cons t x) ∈ B a) (hy : intVec (Fin.cons u y) ∈ B b)
    (htu : t • τ = u • τ)
    (hxy : Fintype.linearCombination ℤ e' x = Fintype.linearCombination ℤ e' y) :
    a = b ∧ t = u ∧ x = y := by
  have hm : timeHom τ e' (Fin.cons t x) = timeHom τ e' (Fin.cons u y) := by
    apply Prod.ext
    · simpa only [timeHom_apply, Fin.cons_zero] using htu
    · simpa only [timeHom_apply, Fin.cons_succ, Fintype.linearCombination_apply] using hxy
  obtain ⟨hab, hsites⟩ := h.eq_of_map_eq hx hy hm
  exact ⟨hab, by simpa only [Fin.cons_zero] using congrFun hsites 0,
    by simpa only [Fin.tail_cons] using congrArg Fin.tail hsites⟩

/-- Equal quotient cells on equal time slices have a unique placement and cell lift. -/
theorem EmbedsDisjointly.eq_of_spatial_cell_map_eq
    {n k : ℕ} {T Y α : Type*} [AddCommGroup T] [AddCommGroup Y]
    {τ : T} {e' : Fin n → Y} {B : α → Set (Fin (n + 1) → ℝ)}
    (h : EmbedsDisjointly (timeHom τ e').ker B) {a b : α} {t u : ℤ}
    {c d : CubicalCell (Fin n → ℤ) (Fin n) k}
    (hc : (⟨Fin.cons t c.site, succDirs c.dirs⟩ :
      CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) k) ∈ cellsIn (B a) k)
    (hd : (⟨Fin.cons u d.site, succDirs d.dirs⟩ :
      CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) k) ∈ cellsIn (B b) k)
    (htu : t • τ = u • τ)
    (hcd : (⟨Fintype.linearCombination ℤ e' c.site, c.dirs⟩ : CubicalCell Y (Fin n) k) =
      ⟨Fintype.linearCombination ℤ e' d.site, d.dirs⟩) : a = b ∧ t = u ∧ c = d := by
  have hbase (c : CubicalCell (Fin n → ℤ) (Fin n) k) (v : ℤ) :
      intVec (Fin.cons v c.site) ∈
        cellSet (⟨Fin.cons v c.site, succDirs c.dirs⟩ :
          CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) k) :=
    fun _ ↦ ⟨fun _ ↦ ⟨le_rfl, by simp [intVec]⟩, fun _ ↦ rfl⟩
  obtain ⟨hab, htu', hsites⟩ := h.eq_of_spatial_site_map_eq (hc (hbase c t)) (hd (hbase d u))
    htu (congrArg CubicalCell.site hcd)
  exact ⟨hab, htu', CubicalCell.ext hsites
    (congrArg (fun c : CubicalCell Y (Fin n) k ↦ c.dirs) hcd)⟩

/-- Exact spatial integer hulls of the placed real cubes have a common free
plaquette. The cyclic chart constructs time coordinates and the quotient column. -/
theorem IsPlacement.exists_free_spatial_boxCells_cube
    {n k : ℕ} {T Y α : Type*} [AddCommGroup T] [AddCommGroup Y]
    (τ : T) (e' : Fin n → Y) (e : Fin (k + 2) ≃ T)
    (he : ∀ i, e (finRotate (k + 2) i) + τ = e i)
    {z : Fin (n + 1) → ℝ} {radius : ℝ}
    {g : α → AffineSignedPerm (Fin (n + 1))}
    (h : IsPlacement (timeHom τ e').ker (cube z radius) g)
    (s : α → ℤ) (hs : ∀ a, |(s a : ℝ) - (g a • z) 0| ≤ radius) :
    let lo := fun a i ↦ 2 * ⌈(g a • z) i.succ - radius⌉ - 1
    let hi := fun a i ↦ 2 * ⌊(g a • z) i.succ + radius⌋ + 1
    ∃ σ₀ : CubicalCell Y (Fin n) 2,
      ∀ a, ∀ c ∈ boxCells coordFrame (lo a) (hi a) 2,
        (⟨Fintype.linearCombination ℤ e' c.site, c.dirs⟩ : CubicalCell Y (Fin n) 2) ≠
          σ₀ := by
  intro lo hi
  obtain ⟨σ₀, hσ₀⟩ := h.exists_free_spatial_cell_of_finRotate τ e' e he
  refine ⟨σ₀, fun a c hc ↦ hσ₀ a (s a) c ?_⟩
  rw [smul_cube_eq]
  apply cons_mem_cellsIn_cube_iff.2
  refine ⟨hs a, ?_⟩
  rw [cellsIn_cube_eq_boxCells]
  exact hc


/-- The quotient crossing embeddings and disjointness are constructed from their covering
labels and membership in the placed sets. No torus embedding is supplied. -/
theorem EmbedsDisjointly.exists_spatial_slabLabel_embeddings
    {n : ℕ} {T Y α : Type*} [AddCommGroup T] [AddCommGroup Y]
    {τ : T} {e' : Fin n → Y} {B : α → Set (Fin (n + 1) → ℝ)}
    (h : EmbedsDisjointly (timeHom τ e').ker B) {J : α → Type*}
    (s : α → ℤ) (c : ∀ a, J a ↪ SlabLabel n (Fin n → ℤ))
    (hc : ∀ a j, intVec (Fin.cons (s a) (c a j).1) ∈ B a) :
    ∃ cl : ∀ a, J a ↪ SlabLabel n Y,
      (∀ a j, cl a j = (Fintype.linearCombination ℤ e' (c a j).1, (c a j).2)) ∧
      ∀ a b, s a • τ = s b • τ → a ≠ b → ∀ j k, cl a j ≠ cl b k := by
  have hinj (a) : Function.Injective fun j : J a ↦
      (Fintype.linearCombination ℤ e' (c a j).1, (c a j).2) := by
    intro j k hjk
    obtain ⟨-, -, hs⟩ := h.eq_of_spatial_site_map_eq (hc a j) (hc a k)
      rfl (congrArg Prod.fst hjk)
    apply (c a).injective
    exact Prod.ext hs (congrArg (fun c : SlabLabel n Y ↦ c.2) hjk)
  let cl : ∀ a, J a ↪ SlabLabel n Y := fun a ↦ ⟨_, hinj a⟩
  refine ⟨cl, fun _ _ ↦ rfl, ?_⟩
  intro a b hab hne j k hjk
  exact hne (h.eq_of_spatial_site_map_eq (hc a j) (hc b k) hab
    (congrArg Prod.fst hjk)).1

/-- The quotient cell embeddings and disjointness are constructed in every degree from
the covering cells in the placed sets. -/
theorem EmbedsDisjointly.exists_spatial_cell_embeddings
    {n k : ℕ} {T Y α : Type*} [AddCommGroup T] [AddCommGroup Y]
    {τ : T} {e' : Fin n → Y} {B : α → Set (Fin (n + 1) → ℝ)}
    (h : EmbedsDisjointly (timeHom τ e').ker B) {S : α → Type*}
    (s : α → ℤ) (L : ∀ a, S a ↪ CubicalCell (Fin n → ℤ) (Fin n) k)
    (hL : ∀ a j, (⟨Fin.cons (s a) (L a j).site, succDirs (L a j).dirs⟩ :
      CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) k) ∈ cellsIn (B a) k) :
    ∃ l : ∀ a, S a ↪ CubicalCell Y (Fin n) k,
      (∀ a j, l a j = ⟨Fintype.linearCombination ℤ e' (L a j).site, (L a j).dirs⟩) ∧
      ∀ a b, s a • τ = s b • τ → a ≠ b → ∀ j j', l a j ≠ l b j' := by
  have hinj (a) : Function.Injective fun j : S a ↦
      (⟨Fintype.linearCombination ℤ e' (L a j).site, (L a j).dirs⟩ :
        CubicalCell Y (Fin n) k) := by
    intro j j' hjj'
    exact (L a).injective (h.eq_of_spatial_cell_map_eq (hL a j) (hL a j') rfl hjj').2.2
  let l : ∀ a, S a ↪ CubicalCell Y (Fin n) k := fun a ↦ ⟨_, hinj a⟩
  refine ⟨l, fun _ _ ↦ rfl, ?_⟩
  intro a b hab hne j j' hjj'
  exact hne (h.eq_of_spatial_cell_map_eq (hL a j) (hL b j') hab hjj').1

end CubicalCochain
