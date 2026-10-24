/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Reflection
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Lattice isometries between cubical lattices

A **lattice isometry** `φ : X ≃ Y` between lattices with steps `e : ι → X`, `e' : ι' → Y` is an
equivalence cubical along a bijection of directions `σ : ι ≃ ι'` and signs `s : ι → ℤˣ`:
`φ (x + e i) = φ x + s i • e' (σ i)` (`LatticeIsometry`). It maps cells bijectively to cells
(`cellMap`, with inverse `cellInv`: `cellEquiv`), so the oriented pullback
`φ* = pullback φ σ s e' k` is a linear equivalence of cochains (`pullbackEquiv`) commuting with
the coboundary (`coboundary_pullback`, `coboundary_pullbackEquiv_symm`) and preserving the pairing
(`sum_pullback_mul_pullback`). A lattice reflection is a lattice isometry of a lattice to itself
(`LatticeReflection.toLatticeIsometry`), and its pullback preserves the counting norm
`∑' c, u c ^ 2` on an infinite lattice (`LatticeReflection.tsum_pullback_sq`).

## Main definitions

* `CubicalCochain.LatticeIsometry e e'`, `LatticeIsometry.cellMap`, `LatticeIsometry.cellInv`,
  `LatticeIsometry.cellEquiv`, `LatticeIsometry.pullbackEquiv`,
  `LatticeReflection.toLatticeIsometry`.
-/

@[expose] public section

open Finset

namespace CubicalCochain

open CubicalCell

variable {X Y ι ι' : Type*} [AddCommGroup X] [AddCommGroup Y]

/-- **A lattice isometry** between cubical lattices with steps `e` and `e'`: an equivalence of the
lattices cubical along a bijection of the directions and signs,
`φ (x + e i) = φ x + s i • e' (σ i)`. -/
structure LatticeIsometry (e : ι → X) (e' : ι' → Y) extends X ≃ Y where
  /-- The bijection of the directions. -/
  dirs : ι ≃ ι'
  /-- The signs of the directions. -/
  sign : ι → ℤˣ
  map_add_step (x : X) (i : ι) : toFun (x + e i) = toFun x + (sign i : ℤ) • e' (dirs i)

namespace LatticeIsometry

variable {e : ι → X} {e' : ι' → Y} (φ : LatticeIsometry e e') {k : ℕ}

/-- **The image of a cell**: `x + [0,1]^I ↦ φ x - ∑_{i ∈ I, s i = -1} e' (σ i) + [0,1]^{σ I}`. -/
def cellMap (c : CubicalCell X ι k) : CubicalCell Y ι' k :=
  ⟨φ.toFun c.site - ∑ i ∈ (c.dirs : Finset ι) with φ.sign i = -1, e' (φ.dirs i),
    Set.powersetCard.map k φ.dirs.toEmbedding c.dirs⟩

theorem cellMap_site (c : CubicalCell X ι k) :
    (φ.cellMap c).site = φ.toFun c.site - ∑ i ∈ (c.dirs : Finset ι) with φ.sign i = -1,
      e' (φ.dirs i) :=
  rfl

theorem coe_cellMap_dirs (c : CubicalCell X ι k) :
    ((φ.cellMap c).dirs : Finset ι') = (c.dirs : Finset ι).map φ.dirs.toEmbedding :=
  rfl

/-- **The preimage of a cell**: `y + [0,1]^J ↦ φ⁻¹ (y + ∑_{i ∈ σ⁻¹ J, s i = -1} e' (σ i)) +
[0,1]^{σ⁻¹ J}`, the inverse of `cellMap` (`cellMap_cellInv`, `cellInv_cellMap`). -/
def cellInv (d : CubicalCell Y ι' k) : CubicalCell X ι k :=
  ⟨φ.invFun (d.site + ∑ i ∈ (Set.powersetCard.map k φ.dirs.symm.toEmbedding d.dirs :
      Finset ι) with φ.sign i = -1, e' (φ.dirs i)),
    Set.powersetCard.map k φ.dirs.symm.toEmbedding d.dirs⟩

/-- `cellInv` is a left inverse of `cellMap`. -/
theorem cellInv_cellMap (c : CubicalCell X ι k) : φ.cellInv (φ.cellMap c) = c := by
  have hd : Set.powersetCard.map k φ.dirs.symm.toEmbedding
      (Set.powersetCard.map k φ.dirs.toEmbedding c.dirs) = c.dirs := by
    apply Subtype.ext
    simp [Set.powersetCard.val_map, Finset.map_map]
  refine CubicalCell.ext ?_ hd
  simp only [cellInv, cellMap, hd, sub_add_cancel, φ.left_inv c.site]

/-- `cellInv` is a right inverse of `cellMap`. -/
theorem cellMap_cellInv (d : CubicalCell Y ι' k) : φ.cellMap (φ.cellInv d) = d := by
  have hd : Set.powersetCard.map k φ.dirs.toEmbedding
      (Set.powersetCard.map k φ.dirs.symm.toEmbedding d.dirs) = d.dirs := by
    apply Subtype.ext
    simp [Set.powersetCard.val_map, Finset.map_map]
  refine CubicalCell.ext ?_ hd
  simp only [cellInv, cellMap, φ.right_inv _, add_sub_cancel_right]

/-- **The cell map is a bijection**, with inverse `cellInv`. -/
def cellEquiv (k : ℕ) : CubicalCell X ι k ≃ CubicalCell Y ι' k where
  toFun := φ.cellMap
  invFun := φ.cellInv
  left_inv := φ.cellInv_cellMap
  right_inv := φ.cellMap_cellInv

@[simp]
theorem cellEquiv_apply (c : CubicalCell X ι k) : φ.cellEquiv k c = φ.cellMap c :=
  rfl

/-- The inverse of the cell bijection is `cellInv`. -/
@[simp]
theorem cellEquiv_symm_apply (d : CubicalCell Y ι' k) : (φ.cellEquiv k).symm d = φ.cellInv d :=
  rfl

variable [LinearOrder ι] [LinearOrder ι'] {R : Type*} [CommRing R]

/-- **The oriented pullback** along a lattice isometry:
`(φ* u) c = orientation σ s c.dirs * u (φ c)`. -/
theorem pullback_eq (u : CubicalCell Y ι' k → R) (c : CubicalCell X ι k) :
    pullback φ.toFun φ.dirs φ.sign e' k u c =
      orientation φ.dirs φ.sign (c.dirs : Finset ι) * u (φ.cellMap c) :=
  pullback_apply u c

theorem orientation_mul_self (I : Finset ι) :
    orientation (R := R) φ.dirs φ.sign I * orientation φ.dirs φ.sign I = 1 :=
  orientation_mul_orientation _ _ _

/-- The integer orientation sign is `1` or `-1`. -/
theorem orientation_eq_one_or (I : Finset ι) :
    orientation (R := ℤ) φ.dirs φ.sign I = 1 ∨ orientation (R := ℤ) φ.dirs φ.sign I = -1 :=
  Int.eq_one_or_neg_one_of_mul_eq_one (orientation_mul_orientation _ _ _)

/-- The integer orientation sign cast to any ring. -/
theorem intCast_orientation (I : Finset ι) :
    ((orientation (R := ℤ) φ.dirs φ.sign I : ℤ) : R) = orientation φ.dirs φ.sign I := by
  simp only [orientation]
  push_cast
  rfl

/-- The pullback of the image of an integer cochain in a ring is the image of its pullback. -/
theorem pullback_intCast {n : ℕ} (u : CubicalCell Y ι' n → ℤ) :
    pullback φ.toFun φ.dirs φ.sign e' n (fun b ↦ (u b : R)) =
      fun b ↦ ((pullback φ.toFun φ.dirs φ.sign e' n u b : ℤ) : R) := by
  ext b
  rw [φ.pullback_eq, φ.pullback_eq, Int.cast_mul, φ.intCast_orientation]

/-- **The oriented pullback is a linear equivalence** of cochains, with inverse
`v ↦ (d ↦ orientation σ s (cellInv d).dirs * v (cellInv d))` (`pullbackEquiv_symm_apply`). -/
def pullbackEquiv (R : Type*) [CommRing R] (k : ℕ) :
    (CubicalCell Y ι' k → R) ≃ₗ[R] (CubicalCell X ι k → R) :=
  { pullback φ.toFun φ.dirs φ.sign e' k with
    invFun v d := orientation φ.dirs φ.sign ((φ.cellInv d).dirs : Finset ι) * v (φ.cellInv d)
    left_inv u := funext fun d ↦ by
      change _ * pullback φ.toFun φ.dirs φ.sign e' k u _ = u d
      rw [φ.pullback_eq, ← mul_assoc, orientation_mul_orientation, one_mul, φ.cellMap_cellInv]
    right_inv v := funext fun c ↦ by
      change pullback φ.toFun φ.dirs φ.sign e' k _ c = v c
      simp only [φ.pullback_eq, φ.cellInv_cellMap]
      rw [← mul_assoc, orientation_mul_orientation, one_mul] }

@[simp]
theorem coe_pullbackEquiv (k : ℕ) :
    ⇑(φ.pullbackEquiv R k) = pullback φ.toFun φ.dirs φ.sign e' k :=
  rfl

/-- The inverse of the pullback reads a cochain on the preimage cell, with the orientation
sign. -/
theorem pullbackEquiv_symm_apply (v : CubicalCell X ι k → R) (d : CubicalCell Y ι' k) :
    (φ.pullbackEquiv R k).symm v d =
      orientation φ.dirs φ.sign ((φ.cellInv d).dirs : Finset ι) * v (φ.cellInv d) :=
  rfl

variable [Fintype ι] [Fintype ι']

/-- **`d (φ* u) = φ* (d u)`.** -/
theorem coboundary_pullback (u : CubicalCell Y ι' k → R) :
    coboundary e k (pullback φ.toFun φ.dirs φ.sign e' k u) =
      pullback φ.toFun φ.dirs φ.sign e' (k + 1) (coboundary e' k u) :=
  CubicalCochain.coboundary_pullback φ.map_add_step u

/-- **`d ((φ*)⁻¹ v) = (φ*)⁻¹ (d v)`.** -/
theorem coboundary_pullbackEquiv_symm (v : CubicalCell X ι k → R) :
    coboundary e' k ((φ.pullbackEquiv R k).symm v) =
      (φ.pullbackEquiv R (k + 1)).symm (coboundary e k v) := by
  apply (φ.pullbackEquiv R (k + 1)).injective
  rw [LinearEquiv.apply_symm_apply, coe_pullbackEquiv, ← φ.coboundary_pullback,
    ← coe_pullbackEquiv, LinearEquiv.apply_symm_apply]

/-- **Lattice isometries preserve the pairing** `∑_c u c * v c`. -/
theorem sum_pullback_mul_pullback [Fintype X] [Fintype Y] (u v : CubicalCell Y ι' k → R) :
    ∑ c, pullback φ.toFun φ.dirs φ.sign e' k u c * pullback φ.toFun φ.dirs φ.sign e' k v c =
      ∑ c, u c * v c :=
  CubicalCochain.sum_pullback_mul_pullback φ.toEquiv.bijective u v

end LatticeIsometry

namespace LatticeReflection

variable {e : ι → X} (θ : LatticeReflection e)

/-- **A lattice reflection is a lattice isometry** of the lattice to itself. -/
def toLatticeIsometry : LatticeIsometry e e where
  toFun := θ.toFun
  invFun := θ.toFun
  left_inv := θ.toFun_toFun
  right_inv := θ.toFun_toFun
  dirs := θ.dirs
  sign := θ.sign
  map_add_step := θ.map_add_step

theorem toLatticeIsometry_toFun : θ.toLatticeIsometry.toFun = θ.toFun :=
  rfl

/-- `toLatticeIsometry_toFun` in `simp` normal form. -/
@[simp]
theorem coe_toLatticeIsometry_toEquiv : ⇑θ.toLatticeIsometry.toEquiv = θ.toFun :=
  rfl

@[simp]
theorem toLatticeIsometry_dirs : θ.toLatticeIsometry.dirs = θ.dirs :=
  rfl

@[simp]
theorem toLatticeIsometry_sign : θ.toLatticeIsometry.sign = θ.sign :=
  rfl

@[simp]
theorem toLatticeIsometry_cellMap {k : ℕ} (c : CubicalCell X ι k) :
    θ.toLatticeIsometry.cellMap c = θ.cellMap c :=
  rfl

/-- **The pullback by a lattice reflection preserves the counting norm** `∑' c, u c ^ 2`, on any
lattice: `θ* u = orientation • u ∘ θ` with `orientation² = 1`, and `θ` permutes the cells. -/
theorem tsum_pullback_sq [LinearOrder ι] {R : Type*} [CommRing R]
    [TopologicalSpace R] {k : ℕ} (u : CubicalCell X ι k → R) :
    ∑' c, pullback θ.toFun θ.dirs θ.sign e k u c ^ 2 = ∑' c, u c ^ 2 := by
  simp only [θ.pullback_eq, mul_pow]
  have ho : ∀ c : CubicalCell X ι k,
      orientation (R := R) θ.dirs θ.sign (c.dirs : Finset ι) ^ 2 = 1 :=
    fun c ↦ by rw [sq, orientation_mul_orientation]
  simp only [ho, one_mul]
  exact (Function.Involutive.toPerm _ θ.cellMap_cellMap).tsum_eq (fun c ↦ u c ^ 2)

end LatticeReflection

end CubicalCochain
