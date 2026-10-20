/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Face
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Orientation
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Reflection
public import GibbsMeasure.Model.LatticeGauge.AdaptedTorus

/-!
# Diagonal reflections of cubical quotient lattices

On a lattice split along `eτ - eσ`, the existing `diagRefl` acts on cells of every degree.
Fixed cells containing neither exchanged direction lie in the boundary planes.
Those containing both are cut and have negative orientation. The height inequalities
for the closed half are preserved by taking faces.
-/

@[expose] public section

open Finset LatticeGauge

namespace CubicalCochain

variable {d n m : ℕ} {Γ : AddSubgroup (Fin d → ℤ)} {τ σ : Fin d} {k : ℤ}
  {hswap : ∀ γ ∈ Γ, γ ∘ Equiv.swap τ σ ∈ Γ}
  {hdvd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ}

namespace LatticeReflection

/-- Reflection in `xτ - xσ = k`, acting on cubical cells of the quotient lattice. -/
def diagonal (τ σ : Fin d) (k : ℤ) (hswap : ∀ γ ∈ Γ, γ ∘ Equiv.swap τ σ ∈ Γ) :
    LatticeReflection (X := (Fin d → ℤ) ⧸ Γ)
      (QuotientAddGroup.mk ∘ (Pi.single · 1 : Fin d → Fin d → ℤ)) where
  toFun := diagRefl τ σ k hswap
  dirs := Equiv.swap τ σ
  sign _ := 1
  map_add_step x i := by simpa using (diagRefl_add_single (hswap := hswap) (k := k) x i)
  toFun_toFun := diagRefl_diagRefl
  dirs_dirs i := Equiv.swap_apply_self τ σ i
  sign_dirs _ := rfl

theorem diagonal_cellMap (c : CubicalCell ((Fin d → ℤ) ⧸ Γ) (Fin d) n) :
    (diagonal τ σ k hswap).cellMap c =
      ⟨diagRefl τ σ k hswap c.site,
        Set.powersetCard.map n (Equiv.swap τ σ).toEmbedding c.dirs⟩ := by
  simp [cellMap, diagonal]

@[simp]
theorem diagonal_cellMap_site (c : CubicalCell ((Fin d → ℤ) ⧸ Γ) (Fin d) n) :
    ((diagonal τ σ k hswap).cellMap c).site = diagRefl τ σ k hswap c.site := by
  rw [diagonal_cellMap]

@[simp]
theorem mem_diagonal_cellMap_dirs (c : CubicalCell ((Fin d → ℤ) ⧸ Γ) (Fin d) n)
    (i : Fin d) :
    i ∈ (((diagonal τ σ k hswap).cellMap c).dirs : Finset (Fin d)) ↔
      Equiv.swap τ σ i ∈ (c.dirs : Finset (Fin d)) := by
  simp [diagonal_cellMap, Set.powersetCard.map, mem_map_equiv]

theorem diagonal_orientation_of_mem (hτσ : τ ≠ σ) {I : Finset (Fin d)}
    (hτ : τ ∈ I) (hσ : σ ∈ I) :
    orientation (R := ℤ) (diagonal τ σ k hswap).dirs
      (diagonal τ σ k hswap).sign I = -1 :=
  orientation_swap_of_mem hτσ hτ hσ

theorem diagonal_orientation_of_not_mem {I : Finset (Fin d)}
    (hτ : τ ∉ I) (hσ : σ ∉ I) :
    orientation (R := ℤ) (diagonal τ σ k hswap).dirs
      (diagonal τ σ k hswap).sign I = 1 := by
  apply orientation_one_of_forall_eq
  intro i hi
  exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hτ (h ▸ hi)) (fun h ↦ hσ (h ▸ hi))

/-- A fixed cell has fixed base and either both or neither of the exchanged directions. -/
theorem diagonal_cellMap_eq_self_iff
    (c : CubicalCell ((Fin d → ℤ) ⧸ Γ) (Fin d) n) :
    (diagonal τ σ k hswap).cellMap c = c ↔
      diagRefl τ σ k hswap c.site = c.site ∧
        (τ ∈ (c.dirs : Finset (Fin d)) ↔ σ ∈ (c.dirs : Finset (Fin d))) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have hs := congrArg CubicalCell.site h
      simpa only [diagonal_cellMap] using hs
    · have hI := congrArg (fun c ↦ τ ∈ (c.dirs : Finset (Fin d))) h
      simpa using hI.to_iff.symm
  · rintro ⟨hx, hI⟩
    apply CubicalCell.ext
    · simpa only [diagonal_cellMap] using hx
    · apply Subtype.ext
      ext i
      by_cases hiτ : i = τ
      · subst i
        simpa using hI.symm
      by_cases hiσ : i = σ
      · subst i
        simpa using hI
      simp [Equiv.swap_apply_of_ne_of_ne hiτ hiσ]

theorem mem_diagonal_boundary_iff (hτσ : τ ≠ σ)
    (c : CubicalCell ((Fin d → ℤ) ⧸ Γ) (Fin d) n) :
    c ∈ (diagonal τ σ k hswap).boundary n ↔
      diagRefl τ σ k hswap c.site = c.site ∧
        τ ∉ (c.dirs : Finset (Fin d)) ∧ σ ∉ (c.dirs : Finset (Fin d)) := by
  constructor
  · intro h
    obtain ⟨hx, hI⟩ := (diagonal_cellMap_eq_self_iff c).mp h.1
    have hτ : τ ∉ (c.dirs : Finset (Fin d)) := by
      intro hτ
      have ho := h.2
      rw [diagonal_orientation_of_mem hτσ hτ (hI.mp hτ)] at ho
      norm_num at ho
    exact ⟨hx, hτ, fun hσ ↦ hτ (hI.mpr hσ)⟩
  · rintro ⟨hx, hτ, hσ⟩
    exact ⟨(diagonal_cellMap_eq_self_iff c).mpr ⟨hx, by simp [hτ, hσ]⟩,
      diagonal_orientation_of_not_mem hτ hσ⟩

theorem mem_diagonal_cut_iff (hτσ : τ ≠ σ)
    (c : CubicalCell ((Fin d → ℤ) ⧸ Γ) (Fin d) n) :
    c ∈ (diagonal τ σ k hswap).cut n ↔
      diagRefl τ σ k hswap c.site = c.site ∧
        τ ∈ (c.dirs : Finset (Fin d)) ∧ σ ∈ (c.dirs : Finset (Fin d)) := by
  constructor
  · intro h
    obtain ⟨hx, hI⟩ := (diagonal_cellMap_eq_self_iff c).mp h.1
    have hτ : τ ∈ (c.dirs : Finset (Fin d)) := by
      by_contra hτ
      have hσ : σ ∉ (c.dirs : Finset (Fin d)) := fun hσ ↦ hτ (hI.mpr hσ)
      have ho := h.2
      rw [diagonal_orientation_of_not_mem hτ hσ] at ho
      norm_num at ho
    exact ⟨hx, hτ, hI.mp hτ⟩
  · rintro ⟨hx, hτ, hσ⟩
    exact ⟨(diagonal_cellMap_eq_self_iff c).mpr ⟨hx, by simp [hτ, hσ]⟩,
      diagonal_orientation_of_mem hτσ hτ hσ⟩

end LatticeReflection

/-- Cells whose relative interiors lie in the positive open diagonal slab.
At height zero only the `τ` direction can enter that slab; at height `m` only `σ` can. -/
def diagonalUpperCells (τ σ : Fin d) (k : ℤ)
    (hdvd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ) (n : ℕ) :
    Set (CubicalCell ((Fin d → ℤ) ⧸ Γ) (Fin d) n) :=
  {c | (diagCoord τ σ k hdvd c.site).val ≤ m ∧
    (σ ∈ (c.dirs : Finset (Fin d)) → 0 < (diagCoord τ σ k hdvd c.site).val) ∧
    (τ ∈ (c.dirs : Finset (Fin d)) → (diagCoord τ σ k hdvd c.site).val < m) ∧
    (τ ∉ (c.dirs : Finset (Fin d)) → σ ∉ (c.dirs : Finset (Fin d)) →
      0 < (diagCoord τ σ k hdvd c.site).val ∧ (diagCoord τ σ k hdvd c.site).val < m)}

variable [NeZero m]

theorem mem_diagonal_upper_union_boundary_iff (hτσ : τ ≠ σ)
    (hmem : (m : ℤ) • (Pi.single τ 1 - Pi.single σ 1 : Fin d → ℤ) ∈ Γ)
    (c : CubicalCell ((Fin d → ℤ) ⧸ Γ) (Fin d) n) :
    c ∈ diagonalUpperCells τ σ k hdvd n ∪
      (LatticeReflection.diagonal τ σ k hswap).boundary n ↔
      (diagCoord τ σ k hdvd c.site).val ≤ m ∧
        (σ ∈ (c.dirs : Finset (Fin d)) → 0 < (diagCoord τ σ k hdvd c.site).val) ∧
        (τ ∈ (c.dirs : Finset (Fin d)) → (diagCoord τ σ k hdvd c.site).val < m) := by
  have hm : m < 2 * m := by have := NeZero.pos m; omega
  simp only [Set.mem_union, diagonalUpperCells, Set.mem_ofPred_eq,
    LatticeReflection.mem_diagonal_boundary_iff hτσ,
    diagRefl_eq_self_iff hτσ hmem (hdvd := hdvd), ← ZMod.val_eq_zero,
    ZMod.eq_natCast_iff_val_eq hm]
  by_cases hτ : τ ∈ (c.dirs : Finset (Fin d)) <;>
    by_cases hσ : σ ∈ (c.dirs : Finset (Fin d)) <;>
    simp only [hτ, hσ, not_true_eq_false, not_false_eq_true, true_implies, false_implies,
      true_and, and_true, and_false, or_false]
  all_goals omega

theorem diagonal_cellMap_not_mem_upper (hτσ : τ ≠ σ)
    {c : CubicalCell ((Fin d → ℤ) ⧸ Γ) (Fin d) n}
    (hc : c ∈ diagonalUpperCells τ σ k hdvd n) :
    (LatticeReflection.diagonal τ σ k hswap).cellMap c ∉
      diagonalUpperCells τ σ k hdvd n := by
  intro hr
  have hz := (diagCoord τ σ k hdvd c.site).val_lt
  have hm := NeZero.pos m
  simp only [diagonalUpperCells, Set.mem_ofPred_eq,
    LatticeReflection.mem_diagonal_cellMap_dirs, Equiv.swap_apply_left,
    Equiv.swap_apply_right, LatticeReflection.diagonal_cellMap_site,
    diagCoord_diagRefl hτσ, ZMod.val_neg_eq_ite] at hc hr
  by_cases hτ : τ ∈ (c.dirs : Finset (Fin d)) <;>
    by_cases hσ : σ ∈ (c.dirs : Finset (Fin d)) <;>
    simp only [hτ, hσ, not_true_eq_false, not_false_eq_true, true_implies,
      false_implies, true_and, and_true] at hc hr <;> split_ifs at hr <;> omega

theorem diagonal_mem_upper_or_cellMap_mem_upper (hτσ : τ ≠ σ)
    (hmem : (m : ℤ) • (Pi.single τ 1 - Pi.single σ 1 : Fin d → ℤ) ∈ Γ)
    {c : CubicalCell ((Fin d → ℤ) ⧸ Γ) (Fin d) n}
    (hc : (LatticeReflection.diagonal τ σ k hswap).cellMap c ≠ c) :
    c ∈ diagonalUpperCells τ σ k hdvd n ∨
      (LatticeReflection.diagonal τ σ k hswap).cellMap c ∈
        diagonalUpperCells τ σ k hdvd n := by
  have hz := (diagCoord τ σ k hdvd c.site).val_lt
  have hm : m < 2 * m := by have := NeZero.pos m; omega
  rw [Ne, LatticeReflection.diagonal_cellMap_eq_self_iff,
    diagRefl_eq_self_iff hτσ hmem (hdvd := hdvd), ← ZMod.val_eq_zero,
    ZMod.eq_natCast_iff_val_eq hm] at hc
  simp only [diagonalUpperCells, Set.mem_ofPred_eq,
    LatticeReflection.mem_diagonal_cellMap_dirs, Equiv.swap_apply_left,
    Equiv.swap_apply_right, LatticeReflection.diagonal_cellMap_site,
    diagCoord_diagRefl hτσ, ZMod.val_neg_eq_ite]
  by_cases hτ : τ ∈ (c.dirs : Finset (Fin d)) <;>
    by_cases hσ : σ ∈ (c.dirs : Finset (Fin d)) <;>
    simp only [hτ, hσ, not_true_eq_false, not_false_eq_true, true_implies,
      false_implies, true_and, and_true, and_false, iff_true, iff_false] at hc ⊢ <;>
      split_ifs <;> omega

/-- The closed diagonal half is closed under taking faces, also at the two mirror planes. -/
theorem face_mem_diagonal_upper_union_boundary (hτσ : τ ≠ σ)
    (hmem : (m : ℤ) • (Pi.single τ 1 - Pi.single σ 1 : Fin d → ℤ) ∈ Γ)
    {c : CubicalCell ((Fin d → ℤ) ⧸ Γ) (Fin d) (n + 1)}
    (hc : c ∈ diagonalUpperCells τ σ k hdvd (n + 1) ∪
      (LatticeReflection.diagonal τ σ k hswap).boundary (n + 1))
    (j : (c.dirs : Finset (Fin d))) (b : Bool) :
    c.face (QuotientAddGroup.mk ∘ (Pi.single · 1)) j b ∈
      diagonalUpperCells τ σ k hdvd n ∪
        (LatticeReflection.diagonal τ σ k hswap).boundary n := by
  rw [mem_diagonal_upper_union_boundary_iff hτσ hmem] at hc ⊢
  have hm := NeZero.pos m
  by_cases hjτ : (j : Fin d) = τ
  · have hτ : τ ∈ (c.dirs : Finset (Fin d)) := hjτ ▸ j.2
    have hlt := hc.2.2 hτ
    cases b with
    | false =>
      simp only [CubicalCell.face_site, Bool.false_eq_true, ite_false,
        CubicalCell.face_dirs, hjτ, mem_erase, ne_eq, hτσ.symm, not_false_eq_true,
        true_and, not_true_eq_false, false_and, false_implies, and_true]
      exact ⟨hc.1, hc.2.1⟩
    | true =>
      have hadd : (diagCoord τ σ k hdvd c.site + 1).val =
          (diagCoord τ σ k hdvd c.site).val + 1 := by
        rw [ZMod.val_add_one_eq_ite, ite_eq_right (by omega)]
      simp [CubicalCell.face, hjτ, hτσ.symm, diagCoord_add_single_left hτσ, hadd]
      omega
  by_cases hjσ : (j : Fin d) = σ
  · have hσ : σ ∈ (c.dirs : Finset (Fin d)) := hjσ ▸ j.2
    have hpos := hc.2.1 hσ
    cases b with
    | false =>
      simp only [CubicalCell.face_site, Bool.false_eq_true, ite_false,
        CubicalCell.face_dirs, hjσ, mem_erase, ne_eq, hτσ, not_false_eq_true,
        true_and, not_true_eq_false, false_and, false_implies]
      exact ⟨hc.1, hc.2.2⟩
    | true =>
      have hsub : (diagCoord τ σ k hdvd c.site - 1).val =
          (diagCoord τ σ k hdvd c.site).val - 1 := by
        rw [ZMod.val_sub_one_eq_ite, ite_eq_right (by omega)]
      simp only [CubicalCell.face_site, ite_true, Function.comp_apply, hjσ,
        diagCoord_add_single_right hτσ, hsub, CubicalCell.face_dirs, mem_erase, ne_eq,
        hτσ, not_false_eq_true, true_and, not_true_eq_false, false_and, false_implies]
      exact ⟨by omega, fun hτ ↦ by have := hc.2.2 hτ; omega⟩
  cases b <;>
    simp only [CubicalCell.face_site, CubicalCell.face_dirs, Bool.false_eq_true,
      ite_false, ite_true, Function.comp_apply, diagCoord_add_single_of_ne hjτ hjσ,
      mem_erase]
  all_goals exact ⟨hc.1, fun hσ ↦ hc.2.1 hσ.2, fun hτ ↦ hc.2.2 hτ.2⟩

/-- A face of a cut cell cannot be a boundary cell: deleting one direction cannot delete both
directions exchanged by the reflection. -/
theorem face_not_mem_diagonal_boundary_of_mem_cut (hτσ : τ ≠ σ)
    {c : CubicalCell ((Fin d → ℤ) ⧸ Γ) (Fin d) (n + 1)}
    (hc : c ∈ (LatticeReflection.diagonal τ σ k hswap).cut (n + 1))
    (j : (c.dirs : Finset (Fin d))) (b : Bool) :
    c.face (QuotientAddGroup.mk ∘ (Pi.single · 1)) j b ∉
      (LatticeReflection.diagonal τ σ k hswap).boundary n := by
  intro hf
  rw [LatticeReflection.mem_diagonal_cut_iff hτσ] at hc
  rw [LatticeReflection.mem_diagonal_boundary_iff hτσ] at hf
  simp only [CubicalCell.face_dirs, mem_erase] at hf
  exact hτσ ((not_ne_iff.mp (fun h ↦ hf.2.1 ⟨h, hc.2.1⟩)).trans
    (not_ne_iff.mp (fun h ↦ hf.2.2 ⟨h, hc.2.2⟩)).symm)

/-- A cell with a cut face is itself cut. -/
theorem mem_diagonal_cut_of_face_mem (hτσ : τ ≠ σ)
    {c : CubicalCell ((Fin d → ℤ) ⧸ Γ) (Fin d) (n + 1)}
    (j : (c.dirs : Finset (Fin d))) (b : Bool)
    (hc : c.face (QuotientAddGroup.mk ∘ (Pi.single · 1)) j b ∈
      (LatticeReflection.diagonal τ σ k hswap).cut n) :
    c ∈ (LatticeReflection.diagonal τ σ k hswap).cut (n + 1) := by
  rw [LatticeReflection.mem_diagonal_cut_iff hτσ] at hc ⊢
  have hτ := mem_erase.mp hc.2.1
  have hσ := mem_erase.mp hc.2.2
  refine ⟨?_, hτ.2, hσ.2⟩
  cases b with
  | false => simpa using hc.1
  | true =>
    have hs := hc.1
    simp only [CubicalCell.face_site, ite_true, Function.comp_apply, diagRefl_add_single,
      Equiv.swap_apply_of_ne_of_ne hτ.1.symm hσ.1.symm] at hs
    exact add_right_cancel hs

namespace SplitReflection

open Classical in
/-- Diagonal reflection on a quotient lattice split with normal period `m`.
The divisibility and normal-period conditions describe the lattice, and all
cell-partition and incidence obligations are proved from them. -/
noncomputable def diagonal (hτσ : τ ≠ σ)
    (hmem : (m : ℤ) • (Pi.single τ 1 - Pi.single σ 1 : Fin d → ℤ) ∈ Γ)
    (hdvd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ) (k : ℤ) :
    SplitReflection (X := (Fin d → ℤ) ⧸ Γ)
      (QuotientAddGroup.mk ∘ (Pi.single · 1 : Fin d → Fin d → ℤ)) where
  toLatticeReflection := LatticeReflection.diagonal τ σ k
    (fun _ h ↦ comp_swap_mem_of_dvd hmem hdvd h)
  upper := diagonalUpperCells τ σ k hdvd
  cellMap_not_mem_upper := diagonal_cellMap_not_mem_upper hτσ
  mem_upper_or_cellMap_mem_upper := diagonal_mem_upper_or_cellMap_mem_upper hτσ hmem
  incidence_upper hσ hc := by
    by_contra h
    obtain ⟨j, b, rfl⟩ := exists_face_of_coboundary_single_ne_zero h
    exact hc (face_mem_diagonal_upper_union_boundary hτσ hmem hσ j b)
  incidence_cut hσ hc := by
    by_contra h
    obtain ⟨j, b, rfl⟩ := exists_face_of_coboundary_single_ne_zero h
    exact face_not_mem_diagonal_boundary_of_mem_cut hτσ hσ j b hc
  incidence_not_cut hσ hc := by
    by_contra h
    obtain ⟨j, b, rfl⟩ := exists_face_of_coboundary_single_ne_zero h
    exact hσ (mem_diagonal_cut_of_face_mem hτσ j b hc)

open Classical in
/-- The concrete diagonal reflection on the host's split torus, with no lattice hypotheses
left to supply. -/
noncomputable def diagonalSplit (hτσ : τ ≠ σ) (m : ℕ) [NeZero m] (k : ℤ) :
    SplitReflection (X := (Fin d → ℤ) ⧸ diagSplitLattice τ σ m)
      (QuotientAddGroup.mk ∘ (Pi.single · 1 : Fin d → Fin d → ℤ)) :=
  diagonal hτσ (smul_single_sub_single_mem_diagSplitLattice hτσ m)
    (dvd_sub_of_mem_diagSplitLattice m) k

end SplitReflection

end CubicalCochain
