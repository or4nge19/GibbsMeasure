/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Reflection
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel

/-!
# Reversing coordinate orientations

Replacing the unit steps `e i` by `s i • e i`, for signs `s i ∈ ℤˣ`, changes the
base of a cell by the sum of its reversed steps. This equivalence preserves the
support of the coboundary and transports split reflections, including their
boundary and cut cells. No finiteness assumption on the lattice of sites is needed.
-/

@[expose] public section

open Finset

namespace CubicalCell

variable {X ι : Type*} [AddCommGroup X] (e : ι → X) (s : ι → ℤˣ) (k : ℕ)

/-- Read a cell with steps `s i • e i` in the original coordinate orientations. -/
def reorient : CubicalCell X ι k ≃ CubicalCell X ι k where
  toFun c := ⟨c.site - ∑ i ∈ (c.dirs : Finset ι) with s i = -1, e i, c.dirs⟩
  invFun c := ⟨c.site + ∑ i ∈ (c.dirs : Finset ι) with s i = -1, e i, c.dirs⟩
  left_inv c := by cases c; simp
  right_inv c := by cases c; simp

@[simp]
theorem reorient_site (c : CubicalCell X ι k) :
    (reorient e s k c).site = c.site - ∑ i ∈ (c.dirs : Finset ι) with s i = -1, e i :=
  rfl

@[simp]
theorem reorient_dirs (c : CubicalCell X ι k) : (reorient e s k c).dirs = c.dirs :=
  rfl

end CubicalCell

namespace CubicalCochain

variable {X ι : Type*} [AddCommGroup X] [LinearOrder ι] {e : ι → X} (s : ι → ℤˣ)

namespace LatticeReflection

variable (θ : LatticeReflection e)

/-- The same site reflection, expressed using the steps `s i • e i`. -/
def reorient : LatticeReflection (fun i ↦ (s i : ℤ) • e i) where
  toFun := θ.toFun
  dirs := θ.dirs
  sign i := s i * θ.sign i * s (θ.dirs i)
  map_add_step x i := by
    rcases Int.units_eq_one_or (s i) with hi | hi
    · simp only [hi, Units.val_one, one_smul, one_mul, θ.map_add_step,
        smul_smul, mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, mul_one]
    · have h := θ.toFun_sub_step x (θ.dirs i)
      simp only [θ.dirs_dirs, θ.sign_dirs] at h
      simpa [hi, sub_eq_add_neg, Units.val_mul, smul_smul, mul_assoc,
        ← Units.val_mul, Int.units_mul_self] using h
  toFun_toFun := θ.toFun_toFun
  dirs_dirs := θ.dirs_dirs
  sign_dirs i := by simp only [θ.dirs_dirs, θ.sign_dirs]; ac_rfl

theorem toFun_sub_sum_steps (x : X) (I : Finset ι) :
    θ.toFun (x - ∑ i ∈ I, e i) =
      θ.toFun x - ∑ i ∈ I, (θ.sign i : ℤ) • e (θ.dirs i) := by
  induction I using Finset.induction_on generalizing x with
  | empty => simp
  | @insert i I hi ih =>
    rw [sum_insert hi, sum_insert hi, ← sub_sub, ih]
    have h := θ.toFun_sub_step x (θ.dirs i)
    simp only [θ.dirs_dirs, θ.sign_dirs] at h
    rw [h]
    abel

/-- Reorienting a reflected cell gives the reflection of the reoriented cell. -/
theorem reorient_cellMap {k : ℕ} (c : CubicalCell X ι k) :
    CubicalCell.reorient e s k ((θ.reorient s).cellMap c) =
      θ.cellMap (CubicalCell.reorient e s k c) := by
  apply CubicalCell.ext
  · simp only [CubicalCell.reorient_site, cellMap_site, coe_cellMap_dirs, reorient,
      CubicalCell.reorient_dirs, θ.toFun_sub_sum_steps, filter_map, sum_map]
    rw [sub_sub, sub_sub]
    congr 1
    simp only [sum_filter, ← sum_add_distrib, Equiv.coe_toEmbedding]
    apply sum_congr rfl
    intro i hi
    have hone : (1 : ℤˣ) ≠ -1 := by decide
    rcases Int.units_eq_one_or (s i) with hs | hs <;>
      rcases Int.units_eq_one_or (s (θ.dirs i)) with ht | ht <;>
      rcases Int.units_eq_one_or (θ.sign i) with hu | hu <;> simp [hs, ht, hu, hone]
  · rfl

theorem reorient_cellMap_eq_self_iff {k : ℕ} (c : CubicalCell X ι k) :
    (θ.reorient s).cellMap c = c ↔
      θ.cellMap (CubicalCell.reorient e s k c) = CubicalCell.reorient e s k c := by
  rw [← θ.reorient_cellMap s, Equiv.apply_eq_iff_eq]

/-- Reorientation preserves the orientation sign of a fixed cell. -/
theorem orientation_reorient_of_map_eq {I : Finset ι}
    (hI : I.map θ.dirs.toEmbedding = I) :
    orientation (R := ℤ) θ.dirs (θ.reorient s).sign I =
      orientation θ.dirs θ.sign I := by
  have hs : ∏ i ∈ I, (s (θ.dirs i) : ℤ) = ∏ i ∈ I, (s i : ℤ) := by
    calc
      _ = ∏ i ∈ I.map θ.dirs.toEmbedding, (s i : ℤ) := by simp
      _ = _ := by rw [hI]
  have hsq : (∏ i ∈ I, (s i : ℤ)) * (∏ i ∈ I, (s i : ℤ)) = 1 := by
    rw [← prod_mul_distrib]
    simp [← Units.val_mul, Int.units_mul_self]
  simp only [orientation, reorient, Units.val_mul, Int.cast_id, prod_mul_distrib, hs]
  linear_combination (∏ i ∈ I, (θ.sign i : ℤ)) *
    (∏ a ∈ I, ∏ b ∈ I, if a < b ∧ θ.dirs b < θ.dirs a then (-1 : ℤ) else 1) * hsq

theorem reorient_mem_boundary_iff {k : ℕ} (c : CubicalCell X ι k) :
    c ∈ (θ.reorient s).boundary k ↔
      CubicalCell.reorient e s k c ∈ θ.boundary k := by
  simp only [boundary, Set.mem_ofPred_eq, θ.reorient_cellMap_eq_self_iff s,
    show (θ.reorient s).dirs = θ.dirs from rfl, CubicalCell.reorient_dirs]
  by_cases h : θ.cellMap (CubicalCell.reorient e s k c) = CubicalCell.reorient e s k c
  · have hI := congrArg (fun c ↦ (c.dirs : Finset ι)) h
    simp only [coe_cellMap_dirs, CubicalCell.reorient_dirs] at hI
    rw [θ.orientation_reorient_of_map_eq s hI]
  · simp [h]

theorem reorient_mem_cut_iff {k : ℕ} (c : CubicalCell X ι k) :
    c ∈ (θ.reorient s).cut k ↔
      CubicalCell.reorient e s k c ∈ θ.cut k := by
  simp only [cut, Set.mem_ofPred_eq, θ.reorient_cellMap_eq_self_iff s,
    show (θ.reorient s).dirs = θ.dirs from rfl, CubicalCell.reorient_dirs]
  by_cases h : θ.cellMap (CubicalCell.reorient e s k c) = CubicalCell.reorient e s k c
  · have hI := congrArg (fun c ↦ (c.dirs : Finset ι)) h
    simp only [coe_cellMap_dirs, CubicalCell.reorient_dirs] at hI
    rw [θ.orientation_reorient_of_map_eq s hI]
  · simp [h]

end LatticeReflection

variable [Fintype ι] [DecidableEq X] {k : ℕ}

omit [Fintype ι] [DecidableEq X] in
theorem pullback_reorient_apply {R : Type*} [CommRing R]
    (u : CubicalCell X ι k → R) (c : CubicalCell X ι k) :
    pullback id (Equiv.refl ι) s e k u c =
      orientation (Equiv.refl ι) s c.dirs * u (CubicalCell.reorient e s k c) := by
  simp [pullback_apply, CubicalCell.reorient, Set.powersetCard.map]

omit [Fintype ι] in
theorem pullback_reorient_single (v : CubicalCell X ι k) :
    pullback id (Equiv.refl ι) s e k
      (Pi.single (CubicalCell.reorient e s k v) 1 : CubicalCell X ι k → ℤ) =
        orientation (R := ℤ) (Equiv.refl ι) s v.dirs • (Pi.single v 1 : CubicalCell X ι k → ℤ) := by
  ext c
  rw [pullback_reorient_apply]
  by_cases h : c = v
  · subst c
    simp
  · simp [h, (CubicalCell.reorient e s k).injective.ne h]

/-- Reversing coordinate orientations preserves exactly the zero incidence coefficients. -/
theorem coboundary_single_reorient_eq_zero_iff
    (v : CubicalCell X ι k) (c : CubicalCell X ι (k + 1)) :
    coboundary (fun i ↦ (s i : ℤ) • e i) k (Pi.single v 1 : _ → ℤ) c = 0 ↔
      coboundary e k (Pi.single (CubicalCell.reorient e s k v) 1 : _ → ℤ)
        (CubicalCell.reorient e s (k + 1) c) = 0 := by
  have h := congrFun (coboundary_pullback (e := fun i ↦ (s i : ℤ) • e i)
    (e' := e) (φ := id) (σ := Equiv.refl ι) (s := s) (fun _ _ ↦ rfl)
    (Pi.single (CubicalCell.reorient e s k v) 1 : _ → ℤ)) c
  rw [pullback_reorient_single, coboundary_smul, Pi.smul_apply, smul_eq_mul,
    pullback_reorient_apply] at h
  have hv := orientation_mul_orientation (R := ℤ) (Equiv.refl ι) s v.dirs
  have hc := orientation_mul_orientation (R := ℤ) (Equiv.refl ι) s c.dirs
  have hv0 : orientation (R := ℤ) (Equiv.refl ι) s v.dirs ≠ 0 := by
    intro hz; simp [hz] at hv
  have hc0 : orientation (R := ℤ) (Equiv.refl ι) s c.dirs ≠ 0 := by
    intro hz; simp [hz] at hc
  constructor
  · intro hz
    rw [hz, mul_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hc0
  · intro hz
    rw [hz, mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left hv0

namespace SplitReflection

variable (M : SplitReflection e)

/-- A split reflection is independent of the choices of coordinate orientations. -/
def reorient : SplitReflection (fun i ↦ (s i : ℤ) • e i) where
  toLatticeReflection := M.toLatticeReflection.reorient s
  upper n := (CubicalCell.reorient e s n) ⁻¹' M.upper n
  cellMap_not_mem_upper hc hr := M.cellMap_not_mem_upper hc (by
    rwa [Set.mem_preimage, M.toLatticeReflection.reorient_cellMap s] at hr)
  mem_upper_or_cellMap_mem_upper hc := by
    have h := M.mem_upper_or_cellMap_mem_upper
      ((M.toLatticeReflection.reorient_cellMap_eq_self_iff s _).not.mp hc)
    simpa only [Set.mem_preimage, M.toLatticeReflection.reorient_cellMap s] using h
  incidence_upper hσ hc := by
    apply (coboundary_single_reorient_eq_zero_iff s _ _).mpr
    apply M.incidence_upper
    · simpa only [Set.mem_union, Set.mem_preimage,
        M.toLatticeReflection.reorient_mem_boundary_iff s] using hσ
    · simpa only [Set.mem_union, Set.mem_preimage,
        M.toLatticeReflection.reorient_mem_boundary_iff s] using hc
  incidence_cut hσ hc := by
    apply (coboundary_single_reorient_eq_zero_iff s _ _).mpr
    exact M.incidence_cut ((M.toLatticeReflection.reorient_mem_cut_iff s _).mp hσ)
      ((M.toLatticeReflection.reorient_mem_boundary_iff s _).mp hc)
  incidence_not_cut hσ hc := by
    apply (coboundary_single_reorient_eq_zero_iff s _ _).mpr
    exact M.incidence_not_cut ((M.toLatticeReflection.reorient_mem_cut_iff s _).not.mp hσ)
      ((M.toLatticeReflection.reorient_mem_cut_iff s _).mp hc)

end SplitReflection

end CubicalCochain
