/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.AdmissibleTranslate
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.TimeSlice

/-!
# Placement geometry on quotient lattices

Disjoint period translates separate the sites and cells of the placed sets after
passage to a quotient. These statements use the existing `EmbedsDisjointly`,
`IsPlacement` and `cellsIn`; the quotient may be any additive lattice quotient.
-/

@[expose] public section

open CubicalCell Set
open scoped Pointwise

namespace CubicalCochain

/-- A lattice vertex lies in a real set exactly when its integer point does. -/
theorem vertexEquiv_mem_cellsIn_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Set (ι → ℝ)} {y : ι → ℤ} :
    vertexEquiv y ∈ cellsIn U 0 ↔ intVec y ∈ U := by
  constructor
  · intro h
    exact h (fun _ ↦ ⟨fun _ ↦ ⟨le_rfl, by simp [intVec]⟩, fun _ ↦ rfl⟩)
  · intro h x hx
    have heq : x = intVec y := funext fun i ↦ (hx i).2 (by
      simp [vertexEquiv_apply, Set.powersetCard.val_ofCard])
    rwa [heq]

variable {ι X α : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup X]
  {p : (ι → ℤ) →+ X} {B : α → Set (ι → ℝ)}

omit [Fintype ι] [DecidableEq ι] in
/-- Distinct placed sites cannot have the same image in the quotient lattice. -/
theorem EmbedsDisjointly.eq_of_map_eq (h : EmbedsDisjointly p.ker B)
    {a b : α} {x y : ι → ℤ} (hx : intVec x ∈ B a) (hy : intVec y ∈ B b)
    (hxy : p x = p y) : a = b ∧ x = y := by
  have hγ : y - x ∈ p.ker := by
    change p (y - x) = 0
    rw [map_sub, hxy, sub_self]
  by_contra hne
  have hn : a ≠ b ∨ y - x ≠ 0 := by
    by_cases hab : a = b
    · exact Or.inr fun hzero ↦ hne ⟨hab, (sub_eq_zero.mp hzero).symm⟩
    · exact Or.inl hab
  apply Set.disjoint_left.1 (h.2 a b (y - x) hγ hn) _ hy
  refine ⟨intVec x, hx, ?_⟩
  ext i
  simp [intVec]

omit [Fintype ι] [DecidableEq ι] in
/-- A quotient is injective on the lattice sites of any embedded set. -/
theorem Embeds.injOn_sites {U : Set (ι → ℝ)} (h : Embeds p.ker U) :
    Set.InjOn p {x | intVec x ∈ U} := by
  intro x hx y hy hxy
  exact ((embedsDisjointly_unique (B := fun _ : Unit ↦ U) fun _ ↦ h).eq_of_map_eq
    (a := ()) (b := ()) hx hy hxy).2

/-- Quotient cells belonging to disjoint placed sets have a unique set and lift. -/
theorem EmbedsDisjointly.eq_of_cell_map_eq (h : EmbedsDisjointly p.ker B)
    {a b : α} {k : ℕ} {c d : CubicalCell (ι → ℤ) ι k}
    (hc : c ∈ cellsIn (B a) k) (hd : d ∈ cellsIn (B b) k)
    (hcd : (⟨p c.site, c.dirs⟩ : CubicalCell X ι k) = ⟨p d.site, d.dirs⟩) :
    a = b ∧ c = d := by
  have hsite (c : CubicalCell (ι → ℤ) ι k) : intVec c.site ∈ cellSet c :=
    fun _ ↦ ⟨fun _ ↦ ⟨le_rfl, by simp [intVec]⟩, fun _ ↦ rfl⟩
  obtain ⟨hab, hsites⟩ := h.eq_of_map_eq (hc (hsite c)) (hd (hsite d))
    (congrArg CubicalCell.site hcd)
  exact ⟨hab, CubicalCell.ext hsites
    (congrArg (fun c : CubicalCell X ι k ↦ c.dirs) hcd)⟩

/-- The quotient is injective on every degree of the cells in an embedded set. -/
theorem Embeds.injOn_cellsIn {U : Set (ι → ℝ)} (h : Embeds p.ker U) (k : ℕ) :
    Set.InjOn (fun c : CubicalCell (ι → ℤ) ι k ↦
      (⟨p c.site, c.dirs⟩ : CubicalCell X ι k)) (cellsIn U k) := by
  intro c hc d hd hcd
  exact ((embedsDisjointly_unique (B := fun _ : Unit ↦ U) fun _ ↦ h).eq_of_cell_map_eq
    (a := ()) (b := ()) hc hd hcd).2

/-- The cell supports of distinct placements remain disjoint in the quotient. -/
theorem EmbedsDisjointly.disjoint_image_cellsIn (h : EmbedsDisjointly p.ker B)
    {a b : α} (hab : a ≠ b) (k : ℕ) :
    Disjoint ((fun c : CubicalCell (ι → ℤ) ι k ↦
      (⟨p c.site, c.dirs⟩ : CubicalCell X ι k)) '' cellsIn (B a) k)
      ((fun c : CubicalCell (ι → ℤ) ι k ↦
        (⟨p c.site, c.dirs⟩ : CubicalCell X ι k)) '' cellsIn (B b) k) := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨c, hc, rfl⟩ ⟨d, hd, hdc⟩
  exact hab (h.eq_of_cell_map_eq hc hd hdc.symm).1

/-- A placement leaves an entire plaquette column unused in the quotient.
The period correction is constructed from equality of the quotient sites. -/
theorem IsPlacement.exists_free_cell_column {U : Set (ι → ℝ)}
    {g : α → AffineSignedPerm ι} (h : IsPlacement p.ker U g) (μ : ι) :
    ∃ σ : CubicalCell X ι 2, μ ∉ (σ.dirs : Finset ι) ∧
      ∀ a, ∀ c ∈ cellsIn (g a • U) 2, ∀ t : ℤ,
        (⟨p c.site, c.dirs⟩ : CubicalCell X ι 2) ≠
          ⟨σ.site + t • p (Pi.single μ 1), σ.dirs⟩ := by
  obtain ⟨σ, hμ, hσ⟩ := h.freeColumn μ
  refine ⟨⟨p σ.site, σ.dirs⟩, hμ, ?_⟩
  intro a c hc t hct
  have hs : p c.site = p σ.site + t • p (Pi.single μ 1) :=
    congrArg CubicalCell.site hct
  have hd : c.dirs = σ.dirs :=
    congrArg (fun c : CubicalCell X ι 2 ↦ c.dirs) hct
  have hγ : σ.site + t • Pi.single μ 1 - c.site ∈ p.ker := by
    change p (σ.site + t • Pi.single μ 1 - c.site) = 0
    rw [map_sub, map_add, map_zsmul, hs, sub_self]
  apply hσ a _ hγ t
  have heq : (⟨σ.site + t • Pi.single μ 1, σ.dirs⟩ : CubicalCell (ι → ℤ) ι 2) =
      ⟨c.site + (σ.site + t • Pi.single μ 1 - c.site), c.dirs⟩ := by
    apply CubicalCell.ext
    · abel_nf
    · exact hd.symm
  rw [heq, cellSet_translate]
  exact Set.image_mono hc


/-- An affine signed permutation carries a cube onto the cube about its image centre. -/
theorem smul_cube_eq {ι : Type*} (g : AffineSignedPerm ι) (z : ι → ℝ) (ρ : ℝ) :
    g • cube z ρ = cube (g • z) ρ := by
  refine Set.Subset.antisymm (smul_cube_subset g z ρ) ?_
  intro x hx
  refine ⟨g⁻¹ • x, ?_, smul_inv_smul g x⟩
  have hh := smul_cube_subset g⁻¹ (g • z) ρ
    (show g⁻¹ • x ∈ g⁻¹ • cube (g • z) ρ from ⟨x, hx, rfl⟩)
  simpa only [inv_smul_smul] using hh

/-- A spatial cell is the product of its fixed time and its spatial closed cell. -/
theorem mem_cellSet_cons_iff {n k : ℕ} {t : ℤ}
    {c : CubicalCell (Fin n → ℤ) (Fin n) k} {x : Fin (n + 1) → ℝ} :
    x ∈ cellSet (⟨Fin.cons t c.site, succDirs c.dirs⟩ :
      CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) k) ↔
        x 0 = t ∧ Fin.tail x ∈ cellSet c := by
  have hmem (i : Fin n) :
      i.succ ∈ (succDirs c.dirs : Finset (Fin (n + 1))) ↔ i ∈ (c.dirs : Finset (Fin n)) := by
    simp [coe_succDirs]
  constructor
  · intro hx
    refine ⟨(hx 0).2 (zero_notMem_map_succEmb _), fun i ↦ ?_⟩
    exact ⟨fun hi ↦ (hx i.succ).1 ((hmem i).2 hi),
      fun hi ↦ (hx i.succ).2 (fun h ↦ hi ((hmem i).1 h))⟩
  · rintro ⟨hx0, hx⟩ i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact ⟨fun h ↦ False.elim (zero_notMem_map_succEmb _ h), fun _ ↦ hx0⟩
    · exact ⟨fun hj ↦ (hx j).1 ((hmem j).1 hj),
        fun hj ↦ (hx j).2 (fun h ↦ hj ((hmem j).2 h))⟩

/-- The spatial cells contained in a cube are exactly the cells of its spatial slice. -/
theorem cons_mem_cellsIn_cube_iff {n k : ℕ} {t : ℤ}
    {z : Fin (n + 1) → ℝ} {ρ : ℝ} {c : CubicalCell (Fin n → ℤ) (Fin n) k} :
    (⟨Fin.cons t c.site, succDirs c.dirs⟩ :
      CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) k) ∈ cellsIn (cube z ρ) k ↔
        |(t : ℝ) - z 0| ≤ ρ ∧ c ∈ cellsIn (cube (Fin.tail z) ρ) k := by
  constructor
  · intro h
    have hbase : intVec (Fin.cons t c.site) ∈
        cellSet (⟨Fin.cons t c.site, succDirs c.dirs⟩ :
          CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) k) :=
      fun _ ↦ ⟨fun _ ↦ ⟨le_rfl, by simp [intVec]⟩, fun _ ↦ rfl⟩
    refine ⟨h hbase 0, ?_⟩
    intro x hx i
    have hx' : Fin.cons (t : ℝ) x ∈
        cellSet (⟨Fin.cons t c.site, succDirs c.dirs⟩ :
          CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) k) :=
      mem_cellSet_cons_iff.2 ⟨rfl, by simpa only [Fin.tail_cons] using hx⟩
    exact h hx' i.succ
  · rintro ⟨ht, hc⟩ x hx μ
    obtain ⟨hx0, hxt⟩ := mem_cellSet_cons_iff.1 hx
    refine Fin.cases ?_ (fun i ↦ ?_) μ
    · simpa only [hx0] using ht
    · exact hc hxt i

end CubicalCochain
