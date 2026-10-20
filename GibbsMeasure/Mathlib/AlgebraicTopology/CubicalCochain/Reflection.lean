/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Pullback
public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Function.DependsOn

/-!
# Reflections of a cubical lattice

A *lattice reflection* of `X` with unit steps `e : ι → X` is an involutive cubical map: a map
`θ : X → X` with `θ (x + e i) = θ x + s i • e (σ i)`, `θ ∘ θ = id`, along an involution `σ` of the
directions and signs `s` with `s ∘ σ = s`. These are the reflections of [Q]'s torus in its mirrors:
in a coordinate mirror `x_μ = c` (`σ = id`, `s μ = -1`), in a diagonal mirror `x_μ - x_ν = c`
(`σ = (μ ν)`, `s = 1`) and in an antidiagonal mirror `x_μ + x_ν = c` (`σ = (μ ν)`,
`s μ = s ν = -1`).

The reflection carries the cube `x + [0,1]^I` onto the cube
`cellMap (x + [0,1]^I) = θ x - ∑_{i ∈ I, s i = -1} e (σ i) + [0,1]^{σ I}`
with the orientation sign `orientation σ s I`, and the oriented pullback of `k`-cochains
(`CubicalCochain.pullback`) is `(θ* u) c = orientation σ s c.dirs * u (cellMap c)`
(`pullback_eq`). This file proves that it is an involution on cells (`cellMap_cellMap`), that the
sign is constant on orbits (`orientation_cellMap`), and that the pullback is an involution of
cochains commuting with `d` (`pullback_pullback`, and `coboundary_pullback` from
`CubicalCochain.Pullback`). A cell is fixed with sign `+1` when it lies in the mirror and with sign
`-1` when the mirror cuts it ([Q] §2.7, [M] Lemma 4.5): `boundary` and `cut`.

## Split reflections

A `SplitReflection` is a lattice reflection with a choice of the cells of one open half,
`upper k`, one cell of each pair `{c, θ c}` of moved cells, subject to the incidences of
[M] Lemma 4.5:

* the faces of an upper or boundary cell are upper or boundary (`dependsOn_upper`);
* the faces of a cut cell are not boundary (`dependsOn_cut`);
* a cell with a cut face is cut (`dependsOn_not_cut`).

Faces are stated without enumerating them: "the faces of `σ` lie in `S`" is
`DependsOn (fun u ↦ coboundary e k u σ) S`. Every cell is exactly one of upper, lower
(`cellMap c ∈ upper`), boundary, cut (`mem_upper_or_mem_lower_or`).
-/

@[expose] public section

open Finset

namespace CubicalCochain

variable {X ι : Type*} [AddCommGroup X]

/-- **A reflection of a cubical lattice**: an involutive cubical map along an involution of the
directions and signs constant on its orbits. -/
structure LatticeReflection (e : ι → X) where
  /-- The map of the lattice. -/
  toFun : X → X
  /-- The permutation of the directions. -/
  dirs : ι ≃ ι
  /-- The signs of the directions. -/
  sign : ι → ℤˣ
  map_add_step (x : X) (i : ι) : toFun (x + e i) = toFun x + (sign i : ℤ) • e (dirs i)
  toFun_toFun (x : X) : toFun (toFun x) = x
  dirs_dirs (i : ι) : dirs (dirs i) = i
  sign_dirs (i : ι) : sign (dirs i) = sign i

namespace LatticeReflection

variable {e : ι → X} (θ : LatticeReflection e) {k : ℕ}

/-- **The image of a cell**: `x + [0,1]^I ↦ θ x - ∑_{i ∈ I, s i = -1} e (σ i) + [0,1]^{σ I}`. -/
def cellMap (c : CubicalCell X ι k) : CubicalCell X ι k :=
  ⟨θ.toFun c.site - ∑ i ∈ (c.dirs : Finset ι) with θ.sign i = -1, e (θ.dirs i),
    Set.powersetCard.map k θ.dirs.toEmbedding c.dirs⟩

theorem cellMap_site (c : CubicalCell X ι k) :
    (θ.cellMap c).site = θ.toFun c.site - ∑ i ∈ (c.dirs : Finset ι) with θ.sign i = -1,
      e (θ.dirs i) :=
  rfl

theorem coe_cellMap_dirs (c : CubicalCell X ι k) :
    ((θ.cellMap c).dirs : Finset ι) = (c.dirs : Finset ι).map θ.dirs.toEmbedding :=
  rfl

@[simp]
theorem dirs_symm_apply (i : ι) : θ.dirs.symm i = θ.dirs i := by
  rw [Equiv.symm_apply_eq, θ.dirs_dirs]

/-- One step backwards: `θ (x - e (σ i)) = θ x - s i • e i`. -/
theorem toFun_sub_step (x : X) (i : ι) :
    θ.toFun (x - e (θ.dirs i)) = θ.toFun x - (θ.sign i : ℤ) • e i := by
  have h := θ.map_add_step (x - e (θ.dirs i)) (θ.dirs i)
  rw [sub_add_cancel, θ.dirs_dirs, θ.sign_dirs] at h
  rw [h, add_sub_cancel_right]

theorem toFun_sub_sum (x : X) (S : Finset ι) :
    θ.toFun (x - ∑ i ∈ S, e (θ.dirs i)) = θ.toFun x - ∑ i ∈ S, (θ.sign i : ℤ) • e i := by
  classical
  induction S using Finset.induction_on generalizing x with
  | empty => simp
  | insert a S ha ih =>
    rw [sum_insert ha, sum_insert ha, ← sub_sub, ih, θ.toFun_sub_step]
    abel

/-- The shift of the image cell, read on the image directions, is the shift of the cell. -/
theorem sum_map_filter (I : Finset ι) :
    ∑ i ∈ I.map θ.dirs.toEmbedding with θ.sign i = -1, e (θ.dirs i) =
      ∑ i ∈ I with θ.sign i = -1, e i := by
  rw [filter_map, sum_map]
  refine sum_congr ?_ fun i _ ↦ by simp [θ.dirs_dirs]
  ext i
  simp [θ.sign_dirs]

/-- **The reflection is an involution on cells.** -/
theorem cellMap_cellMap (c : CubicalCell X ι k) : θ.cellMap (θ.cellMap c) = c := by
  classical
  refine CubicalCell.ext ?_ ?_
  · rw [cellMap_site, cellMap_site, θ.toFun_sub_sum, θ.toFun_toFun, coe_cellMap_dirs,
      θ.sum_map_filter]
    have h1 : ∑ i ∈ (c.dirs : Finset ι) with θ.sign i = -1, ((θ.sign i : ℤ) • e i) =
        -∑ i ∈ (c.dirs : Finset ι) with θ.sign i = -1, e i := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun i hi ↦ ?_
      rw [(mem_filter.1 hi).2]
      simp
    rw [h1]
    abel
  · ext i
    simp [cellMap]

theorem cellMap_involutive : Function.Involutive (θ.cellMap (k := k)) := θ.cellMap_cellMap

/-- The cell map as an equivalence. -/
def cellEquiv (k : ℕ) : CubicalCell X ι k ≃ CubicalCell X ι k :=
  θ.cellMap_involutive.toPerm _

@[simp]
theorem cellEquiv_apply (c : CubicalCell X ι k) : θ.cellEquiv k c = θ.cellMap c :=
  rfl

variable [LinearOrder ι]

/-- **The orientation sign is constant on the orbits of the directions.** -/
theorem orientation_map (R : Type*) [CommRing R] (I : Finset ι) :
    orientation (R := R) θ.dirs θ.sign (I.map θ.dirs.toEmbedding) =
      orientation θ.dirs θ.sign I := by
  rw [orientation, orientation, prod_map, prod_map]
  congr 1
  · exact prod_congr rfl fun i _ ↦ by simp [θ.sign_dirs]
  · simp only [prod_map, Equiv.coe_toEmbedding, θ.dirs_dirs]
    rw [prod_comm]
    exact prod_congr rfl fun a _ ↦ prod_congr rfl fun b _ ↦ if_congr and_comm rfl rfl

theorem orientation_cellMap (R : Type*) [CommRing R] (c : CubicalCell X ι k) :
    orientation (R := R) θ.dirs θ.sign ((θ.cellMap c).dirs : Finset ι) =
      orientation θ.dirs θ.sign (c.dirs : Finset ι) := by
  rw [coe_cellMap_dirs, θ.orientation_map]

variable {R : Type*} [CommRing R]

/-- **The oriented pullback of `k`-cochains**:
`(θ* u) c = orientation σ s c.dirs * u (cellMap c)`. -/
theorem pullback_eq (u : CubicalCell X ι k → R) (c : CubicalCell X ι k) :
    pullback θ.toFun θ.dirs θ.sign e k u c =
      orientation θ.dirs θ.sign (c.dirs : Finset ι) * u (θ.cellMap c) :=
  pullback_apply u c

/-- **The pullback is an involution of cochains.** -/
@[simp]
theorem pullback_pullback (u : CubicalCell X ι k → R) :
    pullback θ.toFun θ.dirs θ.sign e k (pullback θ.toFun θ.dirs θ.sign e k u) = u := by
  ext c
  rw [pullback_eq, pullback_eq, θ.orientation_cellMap, ← mul_assoc, orientation_mul_orientation,
    one_mul, θ.cellMap_cellMap]

theorem orientation_eq_one_or (I : Finset ι) :
    orientation (R := ℤ) θ.dirs θ.sign I = 1 ∨ orientation (R := ℤ) θ.dirs θ.sign I = -1 :=
  Int.eq_one_or_neg_one_of_mul_eq_one (orientation_mul_orientation _ _ _)

/-- The integer orientation sign cast to any ring. -/
theorem intCast_orientation (I : Finset ι) :
    ((orientation (R := ℤ) θ.dirs θ.sign I : ℤ) : R) = orientation θ.dirs θ.sign I := by
  simp only [orientation]
  push_cast
  rfl

/-- **The cells lying in the mirror**: fixed by the reflection with orientation `+1`. -/
def boundary (k : ℕ) : Set (CubicalCell X ι k) :=
  {c | θ.cellMap c = c ∧ orientation (R := ℤ) θ.dirs θ.sign c.dirs = 1}

/-- **The cells cut by the mirror**: fixed by the reflection with orientation `-1`. -/
def cut (k : ℕ) : Set (CubicalCell X ι k) :=
  {c | θ.cellMap c = c ∧ orientation (R := ℤ) θ.dirs θ.sign c.dirs = -1}

theorem not_mem_cut_of_mem_boundary {c : CubicalCell X ι k} (h : c ∈ θ.boundary k) :
    c ∉ θ.cut k := fun h' ↦ by
  have := h.2.symm.trans h'.2
  norm_num at this

theorem mem_boundary_or_mem_cut {c : CubicalCell X ι k} (h : θ.cellMap c = c) :
    c ∈ θ.boundary k ∨ c ∈ θ.cut k :=
  (θ.orientation_eq_one_or _).imp (fun h' ↦ ⟨h, h'⟩) fun h' ↦ ⟨h, h'⟩

variable [Fintype ι]

/-- **`d` commutes with the reflection.** -/
theorem coboundary_pullback (u : CubicalCell X ι k → R) :
    coboundary e k (pullback θ.toFun θ.dirs θ.sign e k u) =
      pullback θ.toFun θ.dirs θ.sign e (k + 1) (coboundary e k u) :=
  CubicalCochain.coboundary_pullback θ.map_add_step u

end LatticeReflection

/-- **A reflection with a choice of upper half** ([M] Lemma 4.5): the cells `upper k` of the
open upper half contain one cell of each pair `{c, θ c}` of moved cells, the faces of upper and
boundary cells are upper or boundary, the faces of cut cells are not boundary, and a cell with a
cut face is cut. -/
structure SplitReflection [LinearOrder ι] [Fintype ι] (e : ι → X) extends LatticeReflection e where
  /-- The cells of the open upper half. -/
  upper (k : ℕ) : Set (CubicalCell X ι k)
  cellMap_not_mem_upper {k : ℕ} {c : CubicalCell X ι k} :
    c ∈ upper k → toLatticeReflection.cellMap c ∉ upper k
  mem_upper_or_cellMap_mem_upper {k : ℕ} {c : CubicalCell X ι k} :
    toLatticeReflection.cellMap c ≠ c → c ∈ upper k ∨ toLatticeReflection.cellMap c ∈ upper k
  dependsOn_upper {k : ℕ} {σ : CubicalCell X ι (k + 1)} :
    σ ∈ upper (k + 1) ∪ toLatticeReflection.boundary (k + 1) →
      DependsOn (fun u : CubicalCell X ι k → ℝ ↦ coboundary e k u σ)
        (upper k ∪ toLatticeReflection.boundary k)
  dependsOn_cut {k : ℕ} {σ : CubicalCell X ι (k + 1)} :
    σ ∈ toLatticeReflection.cut (k + 1) →
      DependsOn (fun u : CubicalCell X ι k → ℝ ↦ coboundary e k u σ)
        (toLatticeReflection.boundary k)ᶜ
  dependsOn_not_cut {k : ℕ} {σ : CubicalCell X ι (k + 1)} :
    σ ∉ toLatticeReflection.cut (k + 1) →
      DependsOn (fun u : CubicalCell X ι k → ℝ ↦ coboundary e k u σ)
        (toLatticeReflection.cut k)ᶜ

namespace SplitReflection

variable [LinearOrder ι] [Fintype ι] {e : ι → X} (M : SplitReflection e) {k : ℕ}

theorem upper_ne_cellMap {c : CubicalCell X ι k} (h : c ∈ M.upper k) :
    M.cellMap c ≠ c := fun h' ↦ M.cellMap_not_mem_upper h (h'.symm ▸ h)

theorem not_mem_boundary_of_mem_upper {c : CubicalCell X ι k} (h : c ∈ M.upper k) :
    c ∉ M.boundary k := fun h' ↦ M.upper_ne_cellMap h h'.1

theorem not_mem_cut_of_mem_upper {c : CubicalCell X ι k} (h : c ∈ M.upper k) :
    c ∉ M.cut k := fun h' ↦ M.upper_ne_cellMap h h'.1

/-- **Every cell is upper, lower, boundary or cut.** -/
theorem mem_upper_or_mem_lower_or (c : CubicalCell X ι k) :
    c ∈ M.upper k ∨ M.cellMap c ∈ M.upper k ∨ c ∈ M.boundary k ∨ c ∈ M.cut k := by
  by_cases h : M.cellMap c = c
  · exact Or.inr (Or.inr (M.mem_boundary_or_mem_cut h))
  · exact (M.mem_upper_or_cellMap_mem_upper h).elim Or.inl fun h' ↦ Or.inr (Or.inl h')

end SplitReflection

end CubicalCochain
