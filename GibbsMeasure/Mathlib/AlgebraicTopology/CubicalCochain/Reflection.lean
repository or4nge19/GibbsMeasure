/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Pullback
public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Function.DependsOn
import Mathlib.Tactic.Abel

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

/-! ### Incidence numbers -/

section Incidence

variable [LinearOrder ι] [Fintype ι] [DecidableEq X] {e : ι → X} {k : ℕ}

/-- **The coboundary is the integer incidence matrix**: `d u σ = ∑_c [σ : c] u c`, with
`[σ : c] = d (single c 1) σ ∈ ℤ`. -/
theorem coboundary_apply_eq_sum [Fintype X] {R : Type*} [CommRing R]
    (u : CubicalCell X ι k → R) (σ : CubicalCell X ι (k + 1)) :
    coboundary e k u σ =
      ∑ c, ((coboundary e k (Pi.single c 1 : CubicalCell X ι k → ℤ) σ : ℤ) : R) * u c := by
  have hu : u = ∑ c, u c • (Pi.single c 1 : CubicalCell X ι k → R) := by
    ext b
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hu]
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [coboundary_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  congr 1
  have h := congrFun (coboundary_map (e := e) (Int.castRingHom R) (Pi.single c 1 :
    CubicalCell X ι k → ℤ)) σ
  have h1 : (fun b ↦ (Int.castRingHom R) ((Pi.single c 1 : CubicalCell X ι k → ℤ) b)) =
      (Pi.single c 1 : CubicalCell X ι k → R) := by
    ext b
    by_cases hb : b = c
    · subst hb; simp
    · simp [hb]
  rw [h1] at h
  simpa using h

/-- **Faces from incidence numbers**: if `[σ : c] = 0` for every `c ∉ S`, then `d u σ` depends only
on `u` on `S`, for cochains with values in any commutative ring. -/
theorem dependsOn_coboundary_of_incidence [Finite X] {S : Set (CubicalCell X ι k)}
    {σ : CubicalCell X ι (k + 1)}
    (h : ∀ c ∉ S, coboundary e k (Pi.single c 1 : CubicalCell X ι k → ℤ) σ = 0)
    (R : Type*) [CommRing R] :
    DependsOn (fun u : CubicalCell X ι k → R ↦ coboundary e k u σ) S := by
  have := Fintype.ofFinite X
  intro u v huv
  change coboundary e k u σ = coboundary e k v σ
  rw [coboundary_apply_eq_sum u σ, coboundary_apply_eq_sum v σ]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases hc : c ∈ S
  · rw [huv c hc]
  · rw [h c hc]
    simp

end Incidence

/-- **A reflection with a choice of upper half** ([M] Lemma 4.5): the cells `upper k` of the
open upper half contain one cell of each pair `{c, θ c}` of moved cells, the faces of upper and
boundary cells are upper or boundary, the faces of cut cells are not boundary, and a cell with a
cut face is cut. Faces are read off the integer incidence numbers `[σ : c] = d (single c 1) σ`. -/
structure SplitReflection [LinearOrder ι] [Fintype ι] [DecidableEq X] (e : ι → X)
    extends LatticeReflection e where
  /-- The cells of the open upper half. -/
  upper (k : ℕ) : Set (CubicalCell X ι k)
  cellMap_not_mem_upper {k : ℕ} {c : CubicalCell X ι k} :
    c ∈ upper k → toLatticeReflection.cellMap c ∉ upper k
  mem_upper_or_cellMap_mem_upper {k : ℕ} {c : CubicalCell X ι k} :
    toLatticeReflection.cellMap c ≠ c → c ∈ upper k ∨ toLatticeReflection.cellMap c ∈ upper k
  incidence_upper {k : ℕ} {σ : CubicalCell X ι (k + 1)} {c : CubicalCell X ι k} :
    σ ∈ upper (k + 1) ∪ toLatticeReflection.boundary (k + 1) →
      c ∉ upper k ∪ toLatticeReflection.boundary k →
        coboundary e k (Pi.single c 1 : CubicalCell X ι k → ℤ) σ = 0
  incidence_cut {k : ℕ} {σ : CubicalCell X ι (k + 1)} {c : CubicalCell X ι k} :
    σ ∈ toLatticeReflection.cut (k + 1) → c ∈ toLatticeReflection.boundary k →
      coboundary e k (Pi.single c 1 : CubicalCell X ι k → ℤ) σ = 0
  incidence_not_cut {k : ℕ} {σ : CubicalCell X ι (k + 1)} {c : CubicalCell X ι k} :
    σ ∉ toLatticeReflection.cut (k + 1) → c ∈ toLatticeReflection.cut k →
      coboundary e k (Pi.single c 1 : CubicalCell X ι k → ℤ) σ = 0

namespace SplitReflection

variable [LinearOrder ι] [Fintype ι] [DecidableEq X] {e : ι → X} (M : SplitReflection e)
  {k : ℕ}

theorem upper_ne_cellMap {c : CubicalCell X ι k} (h : c ∈ M.upper k) :
    M.cellMap c ≠ c := fun h' ↦ M.cellMap_not_mem_upper h (h'.symm ▸ h)

theorem not_mem_boundary_of_mem_upper {c : CubicalCell X ι k} (h : c ∈ M.upper k) :
    c ∉ M.boundary k := fun h' ↦ M.upper_ne_cellMap h h'.1

theorem not_mem_cut_of_mem_upper {c : CubicalCell X ι k} (h : c ∈ M.upper k) :
    c ∉ M.cut k := fun h' ↦ M.upper_ne_cellMap h h'.1

theorem not_mem_boundary_of_mem_cut {c : CubicalCell X ι k} (h : c ∈ M.cut k) :
    c ∉ M.boundary k := fun h' ↦ M.not_mem_cut_of_mem_boundary h' h

/-- **Every cell is upper, lower, boundary or cut.** -/
theorem mem_upper_or_mem_lower_or (c : CubicalCell X ι k) :
    c ∈ M.upper k ∨ M.cellMap c ∈ M.upper k ∨ c ∈ M.boundary k ∨ c ∈ M.cut k := by
  by_cases h : M.cellMap c = c
  · exact Or.inr (Or.inr (M.mem_boundary_or_mem_cut h))
  · exact (M.mem_upper_or_cellMap_mem_upper h).elim Or.inl fun h' ↦ Or.inr (Or.inl h')

/-! ### Assembling a cochain from its four parts -/

/-- The upper cells as a type. -/
abbrev Up (n : ℕ) := {c : CubicalCell X ι n // c ∈ M.upper n}

/-- The boundary cells as a type. -/
abbrev Bd (n : ℕ) := {c : CubicalCell X ι n // c ∈ M.boundary n}

/-- The cut cells as a type. -/
abbrev Ct (n : ℕ) := {c : CubicalCell X ι n // c ∈ M.cut n}

variable {R : Type*} [CommRing R] {n : ℕ}

/-- **A cochain from its boundary, upper, lower and cut parts**: `p` on the boundary cells, `x` on
the upper cells, `y` read on the lower cells through the reflection (`θ* y`), `ξ` on the cut cells:
`assemble p x y ξ = p + x + θ* y + ξ`, each part extended by zero. -/
noncomputable def assemble (p : M.Bd n → R) (x y : M.Up n → R) (ξ : M.Ct n → R) :
    CubicalCell X ι n → R :=
  Function.extend Subtype.val p 0 + Function.extend Subtype.val x 0 +
    pullback M.toFun M.dirs M.sign e n (Function.extend Subtype.val y 0) +
      Function.extend Subtype.val ξ 0

omit [AddCommGroup X] [LinearOrder ι] [Fintype ι] [DecidableEq X] in
theorem extend_val_apply_of_not_mem {S : Set (CubicalCell X ι n)} (f : S → R)
    {c : CubicalCell X ι n} (hc : c ∉ S) : Function.extend Subtype.val f 0 c = 0 :=
  Function.extend_apply' _ _ _ fun ⟨a, ha⟩ ↦ hc (ha ▸ a.2)

omit [AddCommGroup X] [LinearOrder ι] [Fintype ι] [DecidableEq X] in
@[simp]
theorem extend_val_apply_val {S : Set (CubicalCell X ι n)} (f : S → R) (c : S) :
    Function.extend Subtype.val f 0 (c : CubicalCell X ι n) = f c :=
  Subtype.val_injective.extend_apply _ _ _

omit [AddCommGroup X] [LinearOrder ι] [Fintype ι] [DecidableEq X] in
@[simp]
theorem extend_val_zero {S : Set (CubicalCell X ι n)} :
    Function.extend Subtype.val (0 : S → R) 0 = 0 := by
  ext c
  by_cases hc : c ∈ S
  · exact extend_val_apply_val (0 : S → R) ⟨c, hc⟩
  · exact extend_val_apply_of_not_mem _ hc

theorem cellMap_mem_boundary_iff {c : CubicalCell X ι n} :
    M.cellMap c ∈ M.boundary n ↔ c ∈ M.boundary n := by
  constructor
  · intro h
    have h1 : c = M.cellMap c := by
      conv_lhs => rw [← M.cellMap_cellMap c]
      exact h.1
    exact ⟨h1.symm, by rw [← M.orientation_cellMap]; exact h.2⟩
  · intro h
    rwa [h.1]

theorem cellMap_mem_cut_iff {c : CubicalCell X ι n} :
    M.cellMap c ∈ M.cut n ↔ c ∈ M.cut n := by
  constructor
  · intro h
    have h1 : c = M.cellMap c := by
      conv_lhs => rw [← M.cellMap_cellMap c]
      exact h.1
    exact ⟨h1.symm, by rw [← M.orientation_cellMap]; exact h.2⟩
  · intro h
    rwa [h.1]

theorem pullback_extend_boundary (p : M.Bd n → R) :
    pullback M.toFun M.dirs M.sign e n (Function.extend Subtype.val p 0) =
      Function.extend Subtype.val p 0 := by
  ext c
  rw [M.pullback_eq]
  by_cases hc : c ∈ M.boundary n
  · rw [hc.1, ← M.intCast_orientation, hc.2, Int.cast_one, one_mul]
  · rw [extend_val_apply_of_not_mem _ hc,
      extend_val_apply_of_not_mem _ (M.cellMap_mem_boundary_iff.not.2 hc), mul_zero]

theorem pullback_extend_cut (ξ : M.Ct n → R) :
    pullback M.toFun M.dirs M.sign e n (Function.extend Subtype.val ξ 0) =
      -Function.extend Subtype.val ξ 0 := by
  ext c
  rw [M.pullback_eq, Pi.neg_apply]
  by_cases hc : c ∈ M.cut n
  · rw [hc.1, ← M.intCast_orientation, hc.2, Int.cast_neg, Int.cast_one, neg_one_mul]
  · rw [extend_val_apply_of_not_mem _ hc,
      extend_val_apply_of_not_mem _ (M.cellMap_mem_cut_iff.not.2 hc), mul_zero, neg_zero]

omit [AddCommGroup X] [LinearOrder ι] [Fintype ι] [DecidableEq X] in
theorem extend_neg {S : Set (CubicalCell X ι n)} (f : S → R) :
    Function.extend Subtype.val (-f) 0 = -Function.extend Subtype.val f 0 := by
  ext c
  by_cases hc : c ∈ S
  · rw [show c = ((⟨c, hc⟩ : S) : CubicalCell X ι n) from rfl, extend_val_apply_val,
      Pi.neg_apply, Pi.neg_apply, extend_val_apply_val]
  · rw [extend_val_apply_of_not_mem _ hc, Pi.neg_apply, extend_val_apply_of_not_mem _ hc,
      neg_zero]

/-- **Reflecting an assembled cochain exchanges the upper and lower parts and reverses the cut
part**: `θ* (assemble p x y ξ) = assemble p y x (-ξ)`. -/
theorem pullback_assemble (p : M.Bd n → R) (x y : M.Up n → R) (ξ : M.Ct n → R) :
    pullback M.toFun M.dirs M.sign e n (M.assemble p x y ξ) = M.assemble p y x (-ξ) := by
  simp only [assemble, map_add, M.pullback_pullback, M.pullback_extend_boundary,
    M.pullback_extend_cut, extend_neg]
  abel

theorem assemble_upper (p : M.Bd n → R) (x y : M.Up n → R) (ξ : M.Ct n → R) (u : M.Up n) :
    M.assemble p x y ξ u = x u := by
  simp only [assemble, Pi.add_apply, M.pullback_eq, extend_val_apply_val]
  rw [extend_val_apply_of_not_mem _ (M.not_mem_boundary_of_mem_upper u.2),
    extend_val_apply_of_not_mem _ (M.cellMap_not_mem_upper u.2),
    extend_val_apply_of_not_mem _ (M.not_mem_cut_of_mem_upper u.2)]
  ring

theorem assemble_lower (p : M.Bd n → R) (x y : M.Up n → R) (ξ : M.Ct n → R) (u : M.Up n) :
    M.assemble p x y ξ (M.cellMap u) =
      orientation M.dirs M.sign ((u : CubicalCell X ι n).dirs : Finset ι) * y u := by
  have h := congrFun (M.pullback_assemble p x y ξ) u
  rw [M.assemble_upper, M.pullback_eq] at h
  rw [← h, ← mul_assoc, orientation_mul_orientation, one_mul]

theorem assemble_boundary (p : M.Bd n → R) (x y : M.Up n → R) (ξ : M.Ct n → R) (b : M.Bd n) :
    M.assemble p x y ξ b = p b := by
  have hb := b.2
  simp only [assemble, Pi.add_apply, M.pullback_eq, extend_val_apply_val]
  rw [extend_val_apply_of_not_mem _ fun h ↦ M.not_mem_boundary_of_mem_upper h hb, hb.1,
    extend_val_apply_of_not_mem _ fun h ↦ M.not_mem_boundary_of_mem_upper h hb,
    extend_val_apply_of_not_mem _ (M.not_mem_cut_of_mem_boundary hb)]
  ring

theorem assemble_cut (p : M.Bd n → R) (x y : M.Up n → R) (ξ : M.Ct n → R) (c : M.Ct n) :
    M.assemble p x y ξ c = ξ c := by
  have hc := c.2
  simp only [assemble, Pi.add_apply, M.pullback_eq, extend_val_apply_val]
  rw [extend_val_apply_of_not_mem _ fun h ↦ M.not_mem_cut_of_mem_boundary h hc, hc.1,
    extend_val_apply_of_not_mem _ fun h ↦ M.not_mem_cut_of_mem_upper h hc,
    extend_val_apply_of_not_mem _ fun h ↦ M.not_mem_cut_of_mem_upper h hc]
  ring

/-! ### Splitting cochains into their four parts -/

theorem mem_cut_of_not {c : CubicalCell X ι n} (h₁ : c ∉ M.boundary n) (h₂ : c ∉ M.upper n)
    (h₃ : M.cellMap c ∉ M.upper n) : c ∈ M.cut n := by
  rcases M.mem_upper_or_mem_lower_or c with h | h | h | h
  · exact absurd h h₂
  · exact absurd h h₃
  · exact absurd h h₁
  · exact h

/-- **The cells split into boundary, upper, lower and cut cells**: the lower cells are the images
`θ u` of the upper cells `u`. -/
noncomputable def cellSplit (n : ℕ) : M.Bd n ⊕ ((M.Up n ⊕ M.Up n) ⊕ M.Ct n) ≃ CubicalCell X ι n
    where
  toFun := Sum.elim Subtype.val (Sum.elim (Sum.elim Subtype.val fun u ↦ M.cellMap u)
    Subtype.val)
  invFun c := by
    classical
    exact if h : c ∈ M.boundary n then .inl ⟨c, h⟩
      else if h' : c ∈ M.upper n then .inr (.inl (.inl ⟨c, h'⟩))
      else if h'' : M.cellMap c ∈ M.upper n then .inr (.inl (.inr ⟨M.cellMap c, h''⟩))
      else .inr (.inr ⟨c, M.mem_cut_of_not h h' h''⟩)
  left_inv i := by
    classical
    rcases i with b | (u | u) | c
    · simp [b.2]
    · simp [M.not_mem_boundary_of_mem_upper u.2, u.2]
    · have h1 : M.cellMap (u : CubicalCell X ι n) ∉ M.boundary n :=
        M.cellMap_mem_boundary_iff.not.2 (M.not_mem_boundary_of_mem_upper u.2)
      simp [h1, M.cellMap_not_mem_upper u.2, M.cellMap_cellMap, u.2]
    · have h1 : (c : CubicalCell X ι n) ∉ M.upper n := fun h ↦ M.not_mem_cut_of_mem_upper h c.2
      have h2 : M.cellMap (c : CubicalCell X ι n) ∉ M.upper n := by
        rw [c.2.1]
        exact h1
      simp [M.not_mem_boundary_of_mem_cut c.2, h1, h2]
  right_inv c := by
    classical
    by_cases h : c ∈ M.boundary n
    · simp [h]
    by_cases h' : c ∈ M.upper n
    · simp [h, h']
    by_cases h'' : M.cellMap c ∈ M.upper n
    · simp [h, h', h'', M.cellMap_cellMap]
    · simp [h, h', h'']

@[simp]
theorem cellSplit_inl (b : M.Bd n) : M.cellSplit n (.inl b) = b :=
  rfl

@[simp]
theorem cellSplit_inr_inl_inl (u : M.Up n) : M.cellSplit n (.inr (.inl (.inl u))) = u :=
  rfl

@[simp]
theorem cellSplit_inr_inl_inr (u : M.Up n) :
    M.cellSplit n (.inr (.inl (.inr u))) = M.cellMap u :=
  rfl

@[simp]
theorem cellSplit_inr_inr (c : M.Ct n) : M.cellSplit n (.inr (.inr c)) = c :=
  rfl

/-- **A cochain is assembled from its four parts**: `u` on the boundary, upper and cut cells and
`θ* u` on the upper cells. -/
theorem assemble_restrict (u : CubicalCell X ι n → R) :
    M.assemble (fun b ↦ u b) (fun x ↦ u x)
      (fun x ↦ pullback M.toFun M.dirs M.sign e n u x) (fun c ↦ u c) = u := by
  ext c
  rcases M.mem_upper_or_mem_lower_or c with h | h | h | h
  · exact M.assemble_upper _ _ _ _ ⟨c, h⟩
  · have h1 := M.assemble_lower (fun b ↦ u b) (fun x ↦ u x)
      (fun x ↦ pullback M.toFun M.dirs M.sign e n u x) (fun c ↦ u c) ⟨M.cellMap c, h⟩
    simp only [M.cellMap_cellMap] at h1
    rw [h1, M.pullback_eq, ← mul_assoc, orientation_mul_orientation, one_mul, M.cellMap_cellMap]
  · exact M.assemble_boundary _ _ _ _ ⟨c, h⟩
  · exact M.assemble_cut _ _ _ _ ⟨c, h⟩

/-- **The four parts of a cochain** as a linear equivalence: the values on the boundary, upper and
cut cells and the values of `θ* u` on the upper cells; its inverse is `assemble`. -/
noncomputable def splitLinearEquiv (n : ℕ) (R : Type*) [CommRing R] :
    (CubicalCell X ι n → R) ≃ₗ[R]
      (M.Bd n → R) × (((M.Up n → R) × (M.Up n → R)) × (M.Ct n → R)) where
  toFun u := (fun b ↦ u b, ((fun x ↦ u x, fun x ↦ pullback M.toFun M.dirs M.sign e n u x),
    fun c ↦ u c))
  invFun q := M.assemble q.1 q.2.1.1 q.2.1.2 q.2.2
  map_add' u v := by ext <;> simp
  map_smul' a u := by ext <;> simp
  left_inv u := M.assemble_restrict u
  right_inv q := by
    obtain ⟨p, ⟨x, y⟩, ξ⟩ := q
    refine Prod.ext (funext fun b ↦ M.assemble_boundary _ _ _ _ b) (Prod.ext (Prod.ext
      (funext fun u ↦ M.assemble_upper _ _ _ _ u) (funext fun u ↦ ?_))
        (funext fun c ↦ M.assemble_cut _ _ _ _ c))
    change pullback M.toFun M.dirs M.sign e n (M.assemble p x y ξ) u = y u
    rw [M.pullback_assemble, M.assemble_upper]

@[simp]
theorem splitLinearEquiv_symm_apply (n : ℕ) (R : Type*) [CommRing R]
    (q : (M.Bd n → R) × (((M.Up n → R) × (M.Up n → R)) × (M.Ct n → R))) :
    (M.splitLinearEquiv n R).symm q = M.assemble q.1 q.2.1.1 q.2.1.2 q.2.2 :=
  rfl

/-! ### The coboundary of an assembled cochain on each kind of cell -/

variable [Finite X]

noncomputable instance (n : ℕ) : Fintype (M.Bd n) := Fintype.ofFinite _
noncomputable instance (n : ℕ) : Fintype (M.Up n) := Fintype.ofFinite _
noncomputable instance (n : ℕ) : Fintype (M.Ct n) := Fintype.ofFinite _

theorem dependsOn_coboundary_upper {σ : CubicalCell X ι (n + 1)}
    (hσ : σ ∈ M.upper (n + 1) ∪ M.boundary (n + 1)) :
    DependsOn (fun u : CubicalCell X ι n → R ↦ coboundary e n u σ) (M.upper n ∪ M.boundary n) :=
  dependsOn_coboundary_of_incidence (fun _ hc ↦ M.incidence_upper hσ hc) R

/-- **At an upper or boundary cell, `d` sees only the boundary and upper parts.** -/
theorem coboundary_assemble_upper (p : M.Bd n → R) (x y : M.Up n → R) (ξ : M.Ct n → R)
    {σ : CubicalCell X ι (n + 1)} (hσ : σ ∈ M.upper (n + 1) ∪ M.boundary (n + 1)) :
    coboundary e n (M.assemble p x y ξ) σ = coboundary e n (M.assemble p x 0 0) σ := by
  refine M.dependsOn_coboundary_upper hσ fun c hc ↦ ?_
  rcases hc with hc | hc
  · exact (M.assemble_upper p x y ξ ⟨c, hc⟩).trans (M.assemble_upper p x 0 0 ⟨c, hc⟩).symm
  · exact (M.assemble_boundary p x y ξ ⟨c, hc⟩).trans (M.assemble_boundary p x 0 0 ⟨c, hc⟩).symm

/-- **At a lower cell, `d` sees only the boundary and lower parts**, read through the
reflection: `d (assemble p x y ξ) (θ σ) = ± d (assemble p y 0 0) σ`. -/
theorem coboundary_assemble_lower (p : M.Bd n → R) (x y : M.Up n → R) (ξ : M.Ct n → R)
    (σ : M.Up (n + 1)) :
    coboundary e n (M.assemble p x y ξ) (M.cellMap σ) =
      orientation M.dirs M.sign ((σ : CubicalCell X ι (n + 1)).dirs : Finset ι) *
        coboundary e n (M.assemble p y 0 0) σ := by
  have h := congrFun (M.coboundary_pullback (M.assemble p x y ξ)) σ
  rw [M.pullback_assemble, M.pullback_eq,
    M.coboundary_assemble_upper p y x (-ξ) (Or.inl σ.2)] at h
  rw [h, ← mul_assoc, orientation_mul_orientation, one_mul]

/-- **At a boundary cell, `d` sees only the boundary part.** -/
theorem coboundary_assemble_boundary (p : M.Bd n → R) (x y : M.Up n → R) (ξ : M.Ct n → R)
    (σ : M.Bd (n + 1)) :
    coboundary e n (M.assemble p x y ξ) σ = coboundary e n (M.assemble p 0 0 0) σ := by
  rw [M.coboundary_assemble_upper p x y ξ (Or.inr σ.2)]
  have h := congrFun (M.coboundary_pullback (M.assemble p x 0 0)) σ
  rw [M.pullback_assemble, M.pullback_eq, σ.2.1, ← M.intCast_orientation, σ.2.2, Int.cast_one,
    one_mul, neg_zero, M.coboundary_assemble_upper p 0 x 0 (Or.inr σ.2)] at h
  exact h.symm

omit [Finite X] in
theorem assemble_eq (p : M.Bd n → R) (x y : M.Up n → R) (ξ : M.Ct n → R) :
    M.assemble p x y ξ = M.assemble p 0 0 0 + M.assemble 0 x 0 0 + M.assemble 0 0 y 0 +
      M.assemble 0 0 0 ξ := by
  simp only [assemble, extend_val_zero, map_zero, add_zero, zero_add]

/-- **At a cut cell, `d` splits into the upper part, minus the lower part read through the
reflection, plus the cut part** ([Q] (2.35), [M] Lemma 4.5):
`d (assemble p x y ξ) σ = d x σ - d y σ + d ξ σ`. -/
theorem coboundary_assemble_cut (p : M.Bd n → R) (x y : M.Up n → R) (ξ : M.Ct n → R)
    (σ : M.Ct (n + 1)) :
    coboundary e n (M.assemble p x y ξ) σ = coboundary e n (M.assemble 0 x 0 0) σ -
      coboundary e n (M.assemble 0 y 0 0) σ + coboundary e n (M.assemble 0 0 0 ξ) σ := by
  have hp : coboundary e n (M.assemble p 0 0 0) σ = 0 := by
    have h := dependsOn_coboundary_of_incidence (e := e) (S := (M.boundary n)ᶜ)
      (fun _ hc ↦ M.incidence_cut σ.2 (not_not.1 hc)) R (x := M.assemble p 0 0 0)
      (y := 0) fun c hc ↦ by
        simp only [assemble, extend_val_zero, map_zero, add_zero, Pi.zero_apply]
        exact extend_val_apply_of_not_mem _ hc
    simpa using h
  have hy : coboundary e n (M.assemble 0 0 y 0) σ = -coboundary e n (M.assemble 0 y 0 0) σ := by
    have h := congrFun (M.coboundary_pullback (M.assemble 0 0 y 0)) σ
    rw [M.pullback_assemble, M.pullback_eq, σ.2.1, ← M.intCast_orientation, σ.2.2,
      Int.cast_neg, Int.cast_one, neg_one_mul, neg_zero] at h
    rw [h, neg_neg]
  rw [M.assemble_eq p x y ξ, map_add, map_add, map_add, Pi.add_apply, Pi.add_apply,
    Pi.add_apply, hp, hy]
  ring

/-- **The cut part acts through the incidence numbers among cut cells**:
`d (assemble 0 0 0 ξ) σ = ∑_{b cut} [σ : b] ξ b`. -/
theorem coboundary_assemble_cut_part (ξ : M.Ct n → R) (σ : CubicalCell X ι (n + 1)) :
    coboundary e n (M.assemble 0 0 0 ξ) σ =
      ∑ b : M.Ct n, ((coboundary e n (Pi.single (b : CubicalCell X ι n) 1 :
        CubicalCell X ι n → ℤ) σ : ℤ) : R) * ξ b := by
  classical
  let := Fintype.ofFinite X
  rw [coboundary_apply_eq_sum]
  have h0 : ∀ c, M.assemble 0 0 0 ξ c = Function.extend Subtype.val ξ 0 c := fun c ↦ by
    simp [assemble]
  simp only [h0]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (· ∈ M.cut n))) fun c _ hc ↦ by
    rw [extend_val_apply_of_not_mem _ (by simpa using hc), mul_zero]]
  rw [Finset.sum_subtype (Finset.univ.filter (· ∈ M.cut n)) (p := (· ∈ M.cut n)) (by simp)]
  exact Finset.sum_congr rfl fun b _ ↦ by rw [extend_val_apply_val]

end SplitReflection

end CubicalCochain
