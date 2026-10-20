/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Reflection

/-!
# Transport of cubical reflections along additive equivalences

An additive equivalence sends the lattice steps to their images. It carries cells,
incidence coefficients and split reflections along with them, without assuming the
lattice is finite.
-/

@[expose] public section

open Finset

namespace CubicalCell

variable {X Y ι : Type*} {k : ℕ}

/-- Transport the site of a cell along an equivalence, retaining its directions. -/
def mapEquiv (f : X ≃ Y) : CubicalCell X ι k ≃ CubicalCell Y ι k where
  toFun c := ⟨f c.site, c.dirs⟩
  invFun c := ⟨f.symm c.site, c.dirs⟩
  left_inv c := by cases c; simp
  right_inv c := by cases c; simp

@[simp]
theorem mapEquiv_site (f : X ≃ Y) (c : CubicalCell X ι k) :
    (mapEquiv f c).site = f c.site := rfl

@[simp]
theorem mapEquiv_dirs (f : X ≃ Y) (c : CubicalCell X ι k) :
    (mapEquiv f c).dirs = c.dirs := rfl

end CubicalCell

namespace CubicalCochain

variable {X Y ι : Type*} [AddCommGroup X] [AddCommGroup Y] {e : ι → X}
  (f : X ≃+ Y) {e' : ι → Y} (he : ∀ i, f (e i) = e' i)

namespace LatticeReflection

variable (θ : LatticeReflection e)

/-- Transport a lattice reflection and its steps along an additive equivalence. -/
def map : LatticeReflection e' where
  toFun y := f (θ.toFun (f.symm y))
  dirs := θ.dirs
  sign := θ.sign
  map_add_step y i := by simp [← he, θ.map_add_step]
  toFun_toFun y := by simp [θ.toFun_toFun]
  dirs_dirs := θ.dirs_dirs
  sign_dirs := θ.sign_dirs

theorem map_cellMap {k : ℕ} (c : CubicalCell X ι k) :
    (θ.map f he).cellMap (CubicalCell.mapEquiv f.toEquiv c) =
      CubicalCell.mapEquiv f.toEquiv (θ.cellMap c) := by
  apply CubicalCell.ext
  · simp [cellMap_site, map, ← he]
  · rfl

theorem map_cellMap_symm {k : ℕ} (c : CubicalCell Y ι k) :
    CubicalCell.mapEquiv f.symm.toEquiv ((θ.map f he).cellMap c) =
      θ.cellMap (CubicalCell.mapEquiv f.symm.toEquiv c) := by
  apply CubicalCell.ext
  · simp [CubicalCell.mapEquiv, cellMap_site, map, ← he]
  · rfl

variable [LinearOrder ι]

theorem map_mem_boundary_iff {k : ℕ} (c : CubicalCell Y ι k) :
    c ∈ (θ.map f he).boundary k ↔
      CubicalCell.mapEquiv f.symm.toEquiv c ∈ θ.boundary k := by
  change (_ = _ ∧ _ = _) ↔ (_ = _ ∧ _ = _)
  rw [← θ.map_cellMap_symm f he, Equiv.apply_eq_iff_eq]
  rfl

theorem map_mem_cut_iff {k : ℕ} (c : CubicalCell Y ι k) :
    c ∈ (θ.map f he).cut k ↔
      CubicalCell.mapEquiv f.symm.toEquiv c ∈ θ.cut k := by
  change (_ = _ ∧ _ = _) ↔ (_ = _ ∧ _ = _)
  rw [← θ.map_cellMap_symm f he, Equiv.apply_eq_iff_eq]
  rfl

end LatticeReflection

variable [LinearOrder ι] [Fintype ι] [DecidableEq X] [DecidableEq Y] {k : ℕ}

include he in
/-- Additive changes of lattice coordinates preserve the incidence coefficients. -/
theorem coboundary_single_map (v : CubicalCell Y ι k) (c : CubicalCell Y ι (k + 1)) :
    coboundary e' k (Pi.single v 1 : _ → ℤ) c =
      coboundary e k
        (Pi.single (CubicalCell.mapEquiv f.symm.toEquiv v) 1 : _ → ℤ)
          (CubicalCell.mapEquiv f.symm.toEquiv c) := by
  have h := congrFun (coboundary_comp (e := e) (e' := e')
    (φ := f) (fun x i ↦ by rw [f.map_add, he]) (Pi.single v 1 : _ → ℤ))
    (CubicalCell.mapEquiv f.symm.toEquiv c)
  have hv : (fun b : CubicalCell X ι k ↦ (Pi.single v 1 : _ → ℤ)
      ⟨f b.site, b.dirs⟩) =
        Pi.single (CubicalCell.mapEquiv f.symm.toEquiv v) 1 := by
    ext b
    change (Pi.single v 1 : _ → ℤ) (CubicalCell.mapEquiv f.toEquiv b) = _
    simp only [Pi.single_apply, ← Equiv.eq_symm_apply]
    rfl
  rw [hv] at h
  simpa [CubicalCell.mapEquiv] using h.symm

namespace SplitReflection

variable (M : SplitReflection e)

/-- Transport a split reflection to the image lattice. -/
def map : SplitReflection e' where
  toLatticeReflection := M.toLatticeReflection.map f he
  upper n := (CubicalCell.mapEquiv f.symm.toEquiv) ⁻¹' M.upper n
  cellMap_not_mem_upper hc hr := M.cellMap_not_mem_upper hc (by
    rwa [Set.mem_preimage, M.toLatticeReflection.map_cellMap_symm f he] at hr)
  mem_upper_or_cellMap_mem_upper := by
    intro n c hc
    have hn : M.cellMap (CubicalCell.mapEquiv f.symm.toEquiv c) ≠
        CubicalCell.mapEquiv f.symm.toEquiv c := by
      rw [← M.toLatticeReflection.map_cellMap_symm f he]
      exact (CubicalCell.mapEquiv f.symm.toEquiv).injective.ne hc
    simpa only [Set.mem_preimage, M.toLatticeReflection.map_cellMap_symm f he] using
      M.mem_upper_or_cellMap_mem_upper hn
  incidence_upper hσ hc := by
    rw [coboundary_single_map f he]
    apply M.incidence_upper
    · simpa only [Set.mem_union, Set.mem_preimage,
        M.toLatticeReflection.map_mem_boundary_iff f he] using hσ
    · simpa only [Set.mem_union, Set.mem_preimage,
        M.toLatticeReflection.map_mem_boundary_iff f he] using hc
  incidence_cut hσ hc := by
    rw [coboundary_single_map f he]
    exact M.incidence_cut ((M.toLatticeReflection.map_mem_cut_iff f he _).mp hσ)
      ((M.toLatticeReflection.map_mem_boundary_iff f he _).mp hc)
  incidence_not_cut hσ hc := by
    rw [coboundary_single_map f he]
    exact M.incidence_not_cut ((M.toLatticeReflection.map_mem_cut_iff f he _).not.mp hσ)
      ((M.toLatticeReflection.map_mem_cut_iff f he _).mp hc)

end SplitReflection

end CubicalCochain
