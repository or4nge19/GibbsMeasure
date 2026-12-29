/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Isometry
public import GibbsMeasure.Specification.RandomField.CochainSymmetry

/-!
# Inverses and composites of lattice isometries as pullbacks

A lattice isometry `φ` with all signs `1` (`φ.sign = 1`, e.g. a relabeling of the coordinates)
has a cubical inverse: `φ⁻¹ (y + e' i) = φ⁻¹ y + e (σ⁻¹ i)` (`LatticeIsometry.invFun_add_step`).
The inverse of its oriented pullback is the oriented pullback along `φ⁻¹`
(`LatticeIsometry.pullbackEquiv_symm_eq_pullback`), so that functoriality
(`CubicalCochain.pullback_pullback`) applies to it. The orientation signs of `σ` on `σ⁻¹ I` and of
`σ⁻¹` on `I` agree (`CubicalCochain.orientation_map_symm`).

The composite `ψ ∘ φ` of lattice isometries is a lattice isometry (`LatticeIsometry.trans`), with
the composite cell map (`LatticeIsometry.cellMap_trans`) and the composite pullback
`(ψ ∘ φ)* = φ* ∘ ψ*` (`LatticeIsometry.pullback_trans`, `LatticeIsometry.pullbackEquiv_trans`);
lattice isometries are determined by their maps, directions and signs (`LatticeIsometry.ext`).

Home (later): `LatticeIsometry.trans`, `LatticeIsometry.ext`, `LatticeIsometry.map_sub_step` and
`LatticeIsometry.cellMap_trans` next to `LatticeIsometry` (`CubicalCochain/Isometry`), the
functoriality lemmas with `CubicalCochain.pullback_pullback` once that moves to
`CubicalCochain/Pullback`.
-/

@[expose] public section

open Finset

namespace CubicalCochain

open CubicalCell

section Orientation

variable {ι ι' R : Type*} [LinearOrder ι] [LinearOrder ι'] [CommRing R]

/-- **The orientation of the inverse**: the inversions of `σ` on `σ⁻¹ I` are those of `σ⁻¹` on
`I`. -/
theorem orientation_map_symm (σ : ι ≃ ι') (I : Finset ι') :
    orientation (R := R) σ (fun _ ↦ 1) (I.map σ.symm.toEmbedding) =
      orientation σ.symm (fun _ ↦ 1) I := by
  have h := orientation_trans (R := R) σ.symm (fun _ ↦ 1) σ (fun _ ↦ 1) I
  simp only [mul_one, Equiv.symm_trans_self] at h
  rw [orientation_refl_one] at h
  have h2 := orientation_mul_orientation (R := R) σ.symm (fun _ ↦ 1) I
  calc orientation (R := R) σ (fun _ ↦ 1) (I.map σ.symm.toEmbedding)
      = orientation σ.symm (fun _ ↦ 1) I * orientation σ.symm (fun _ ↦ 1) I *
          orientation σ (fun _ ↦ 1) (I.map σ.symm.toEmbedding) := by rw [h2, one_mul]
    _ = orientation σ.symm (fun _ ↦ 1) I := by rw [mul_assoc, ← h, mul_one]

end Orientation

namespace LatticeIsometry

variable {X Y ι ι' : Type*} [AddCommGroup X] [AddCommGroup Y] {e : ι → X} {e' : ι' → Y}
  (φ : LatticeIsometry e e')

/-- **The inverse of an orientation-preserving lattice isometry is cubical**:
`φ⁻¹ (y + e' i) = φ⁻¹ y + e (σ⁻¹ i)` when all signs are `1`. -/
theorem invFun_add_step (hs : φ.sign = 1) (y : Y) (i : ι') :
    φ.invFun (y + e' i) = φ.invFun y + ((1 : ℤˣ) : ℤ) • e (φ.dirs.symm i) := by
  rw [Units.val_one, one_smul]
  apply φ.toEquiv.injective
  change φ.toFun (φ.invFun (y + e' i)) = φ.toFun (φ.invFun y + e (φ.dirs.symm i))
  rw [φ.map_add_step, φ.right_inv, φ.right_inv, hs, Pi.one_apply, Units.val_one, one_smul,
    Equiv.apply_symm_apply]

variable [LinearOrder ι] [LinearOrder ι'] {R : Type*} [CommRing R] {k : ℕ}

/-- **The inverse pullback is the pullback along the inverse** for an orientation-preserving
lattice isometry: `(φ*)⁻¹ v = (φ⁻¹)* v`. -/
theorem pullbackEquiv_symm_eq_pullback (hs : φ.sign = 1) (v : CubicalCell X ι k → R) :
    (φ.pullbackEquiv R k).symm v = pullback φ.invFun φ.dirs.symm (fun _ ↦ 1) e k v := by
  funext d
  rw [pullbackEquiv_symm_apply, pullback_apply]
  have hf : ∀ (J : Finset ι), ∑ i ∈ J with φ.sign i = -1, e' (φ.dirs i) = 0 := fun J ↦ by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_filter, hs, Pi.one_apply] at hi
    exact absurd hi.2 (by decide)
  have hf' : ∑ i ∈ (d.dirs : Finset ι') with (1 : ℤˣ) = -1, e (φ.dirs.symm i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ absurd (Finset.mem_filter.1 hi).2 (by decide)
  have hcell : φ.cellInv d = ⟨φ.invFun d.site, Set.powersetCard.map k φ.dirs.symm.toEmbedding
      d.dirs⟩ := by
    refine CubicalCell.ext ?_ rfl
    change φ.invFun (d.site + _) = _
    rw [hf, add_zero]
  rw [hcell, hf', sub_zero, hs]
  congr 1
  rw [Set.powersetCard.val_map]
  exact orientation_map_symm φ.dirs _

/-! ### Composites -/

omit [LinearOrder ι] [LinearOrder ι'] in
/-- **The step relation backwards**: `φ (x - e i) = φ x - s i • e' (σ i)`. -/
theorem map_sub_step (x : X) (i : ι) :
    φ.toFun (x - e i) = φ.toFun x - (φ.sign i : ℤ) • e' (φ.dirs i) := by
  rw [eq_sub_iff_add_eq, ← φ.map_add_step, sub_add_cancel]

omit [LinearOrder ι] [LinearOrder ι'] in
/-- Lattice isometries with the same map, directions and signs are equal. -/
theorem ext {φ ψ : LatticeIsometry e e'} (h : φ.toEquiv = ψ.toEquiv) (hd : φ.dirs = ψ.dirs)
    (hs : φ.sign = ψ.sign) : φ = ψ := by
  cases φ
  cases ψ
  cases h
  cases hd
  cases hs
  rfl

variable {Z ι'' : Type*} [AddCommGroup Z] {e'' : ι'' → Z}

omit [LinearOrder ι] [LinearOrder ι'] in
/-- **The composite of lattice isometries** `ψ ∘ φ`, along the directions `σ_ψ ∘ σ_φ` and the
signs `i ↦ s_φ i * s_ψ (σ_φ i)`. -/
def trans (ψ : LatticeIsometry e' e'') : LatticeIsometry e e'' where
  toEquiv := φ.toEquiv.trans ψ.toEquiv
  dirs := φ.dirs.trans ψ.dirs
  sign i := φ.sign i * ψ.sign (φ.dirs i)
  map_add_step x i := by
    change ψ.toFun (φ.toFun (x + e i)) = ψ.toFun (φ.toFun x) +
      ((φ.sign i * ψ.sign (φ.dirs i) : ℤˣ) : ℤ) • e'' (ψ.dirs (φ.dirs i))
    rw [φ.map_add_step]
    rcases Int.units_eq_one_or (φ.sign i) with h | h
    · rw [h, Units.val_one, one_smul, ψ.map_add_step, one_mul]
    · rw [h, Units.val_neg, Units.val_one, neg_one_smul, ← sub_eq_add_neg, ψ.map_sub_step,
        neg_one_mul, Units.val_neg, neg_smul, sub_eq_add_neg]

omit [LinearOrder ι] [LinearOrder ι'] in
theorem trans_toFun (ψ : LatticeIsometry e' e'') (x : X) :
    (φ.trans ψ).toFun x = ψ.toFun (φ.toFun x) :=
  rfl

omit [LinearOrder ι] [LinearOrder ι'] in
theorem trans_dirs (ψ : LatticeIsometry e' e'') : (φ.trans ψ).dirs = φ.dirs.trans ψ.dirs :=
  rfl

omit [LinearOrder ι] [LinearOrder ι'] in
theorem trans_sign (ψ : LatticeIsometry e' e'') (i : ι) :
    (φ.trans ψ).sign i = φ.sign i * ψ.sign (φ.dirs i) :=
  rfl

omit [LinearOrder ι] [LinearOrder ι'] in
/-- **The cell map of a composite** is the composite of the cell maps. -/
theorem cellMap_trans (ψ : LatticeIsometry e' e'') (c : CubicalCell X ι k) :
    (φ.trans ψ).cellMap c = ψ.cellMap (φ.cellMap c) := by
  classical
  refine CubicalCell.ext ?_ (Subtype.ext ?_)
  · simp only [cellMap_site, trans_toFun]
    rw [map_sub_sum_steps ψ.map_add_step]
    simp only [sum_filter, coe_cellMap_dirs, sum_map, Equiv.coe_toEmbedding, sub_sub]
    congr 1
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    have hone : (1 : ℤˣ) ≠ -1 := by decide
    rcases Int.units_eq_one_or (φ.sign i) with h1 | h1 <;>
      rcases Int.units_eq_one_or (ψ.sign (φ.dirs i)) with h2 | h2 <;>
      simp [trans_sign, trans_dirs, h1, h2, hone]
  · simp only [cellMap, Set.powersetCard.val_map, Finset.map_map]
    rfl

variable [LinearOrder ι'']

/-- **Functoriality**: `(ψ ∘ φ)* u = φ* (ψ* u)`. -/
theorem pullback_trans (ψ : LatticeIsometry e' e'') (u : CubicalCell Z ι'' k → R) :
    pullback (φ.trans ψ).toFun (φ.trans ψ).dirs (φ.trans ψ).sign e'' k u =
      pullback φ.toFun φ.dirs φ.sign e' k (pullback ψ.toFun ψ.dirs ψ.sign e'' k u) :=
  (pullback_pullback ψ.map_add_step u).symm

/-- **Functoriality of the pullback equivalence**: `(ψ ∘ φ)* = φ* ∘ ψ*`. -/
theorem pullbackEquiv_trans (ψ : LatticeIsometry e' e'') :
    (φ.trans ψ).pullbackEquiv R k = (ψ.pullbackEquiv R k).trans (φ.pullbackEquiv R k) :=
  LinearEquiv.ext fun u ↦ φ.pullback_trans ψ u

end LatticeIsometry

end CubicalCochain
