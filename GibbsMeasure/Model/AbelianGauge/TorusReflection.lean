/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Face
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Reflection
public import GibbsMeasure.Mathlib.Data.ZMod.Basic
public import GibbsMeasure.Specification.ReflectionPositivity

/-!
# Coordinate link reflections of cubical tori

The existing site reflection `torusReflAt` acts on cubical cells of every degree.
The positive half consists of the cells whose vertices have reflected coordinate less
than `N`. The two cuts are between layers `-1, 0` and `N - 1, N`.
-/

@[expose] public section

open Finset MeasureTheory.GibbsMeasure

namespace CubicalCochain

variable {d N k : ℕ}

namespace LatticeReflection

/-- The coordinate link reflection of the even torus, on all degrees of cubical cells. -/
def torusLink (N : ℕ) (μ : Fin d) :
    LatticeReflection (X := Fin d → ZMod (2 * N)) (Pi.single · 1) where
  toFun := torusReflAt N μ
  dirs := Equiv.refl _
  sign i := if i = μ then -1 else 1
  map_add_step x i := by
    by_cases hi : i = μ
    · subst i
      simpa [sub_eq_add_neg] using torusReflAt_add_single_self μ x
    · simpa [hi] using torusReflAt_add_single_of_ne hi x 1
  toFun_toFun := torusReflAt_torusReflAt μ
  dirs_dirs _ := rfl
  sign_dirs _ := rfl

theorem torusLink_cellMap (μ : Fin d)
    (c : CubicalCell (Fin d → ZMod (2 * N)) (Fin d) k) :
    (torusLink N μ).cellMap c =
      ⟨if μ ∈ (c.dirs : Finset (Fin d)) then torusReflAt N μ c.site - Pi.single μ 1
        else torusReflAt N μ c.site, c.dirs⟩ := by
  apply CubicalCell.ext
  · simp only [cellMap, torusLink, Equiv.refl_apply]
    split_ifs with h <;> simp [Finset.sum_filter, h]
  · apply Subtype.ext
    simp [cellMap, torusLink, Set.powersetCard.map]

theorem torusLink_orientation (μ : Fin d) (I : Finset (Fin d)) :
    orientation (R := ℤ) (torusLink N μ).dirs (torusLink N μ).sign I =
      if μ ∈ I then -1 else 1 := by
  have hinv (a b : Fin d) : ¬(a < b ∧ b < a) := fun h ↦ lt_asymm h.1 h.2
  simp only [orientation, torusLink, Equiv.refl_apply, hinv, ite_false,
    prod_const_one, mul_one]
  simp_rw [apply_ite]
  simp [Finset.prod_ite_eq']

variable [NeZero N]

theorem mem_dirs_of_torusLink_cellMap_eq_self (μ : Fin d)
    {c : CubicalCell (Fin d → ZMod (2 * N)) (Fin d) k}
    (h : (torusLink N μ).cellMap c = c) : μ ∈ (c.dirs : Finset (Fin d)) := by
  by_contra hμ
  have hs := congrArg CubicalCell.site h
  simp only [torusLink_cellMap, hμ, ite_false] at hs
  exact torusReflAt_ne_self μ c.site hs

@[simp]
theorem torusLink_boundary (μ : Fin d) : (torusLink N μ).boundary k = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro c h
  have hμ := mem_dirs_of_torusLink_cellMap_eq_self μ h.1
  have ho := h.2
  rw [torusLink_orientation, ite_eq_left hμ] at ho
  norm_num at ho

theorem mem_torusLink_cut_iff (μ : Fin d)
    (c : CubicalCell (Fin d → ZMod (2 * N)) (Fin d) k) :
    c ∈ (torusLink N μ).cut k ↔
      μ ∈ (c.dirs : Finset (Fin d)) ∧
        torusReflAt N μ c.site - Pi.single μ 1 = c.site := by
  constructor
  · intro h
    have hμ := mem_dirs_of_torusLink_cellMap_eq_self μ h.1
    refine ⟨hμ, ?_⟩
    simpa only [torusLink_cellMap, ite_eq_left hμ] using congrArg CubicalCell.site h.1
  · rintro ⟨hμ, hs⟩
    constructor
    · rw [torusLink_cellMap, ite_eq_left hμ, hs]
    · rw [torusLink_orientation, ite_eq_left hμ]

end LatticeReflection

/-- Cells with all vertices in the positive half of the coordinate link reflection. -/
def torusUpperCells (N : ℕ) (μ : Fin d) (k : ℕ) :
    Set (CubicalCell (Fin d → ZMod (2 * N)) (Fin d) k) :=
  {c | (c.site μ).val < N ∧
    (μ ∈ (c.dirs : Finset (Fin d)) → (c.site μ + 1).val < N)}

variable [NeZero N]

/-- Reflection exchanges upper cells with cells all of whose vertices are in the other half. -/
theorem torusLink_cellMap_mem_upper_iff (μ : Fin d)
    (c : CubicalCell (Fin d → ZMod (2 * N)) (Fin d) k) :
    (LatticeReflection.torusLink N μ).cellMap c ∈ torusUpperCells N μ k ↔
      ¬(c.site μ).val < N ∧
        (μ ∈ (c.dirs : Finset (Fin d)) → ¬(c.site μ + 1).val < N) := by
  have hneg (z : ZMod (2 * N)) : (-1 - z).val < N ↔ ¬z.val < N := by
    rw [ZMod.val_neg_one_sub]
    have hz := z.val_lt
    omega
  have hsub (z : ZMod (2 * N)) : -1 - z - 1 = -1 - (z + 1) := by ring
  have hadd (z : ZMod (2 * N)) : -1 - (z + 1) + 1 = -1 - z := by ring
  by_cases hμ : μ ∈ (c.dirs : Finset (Fin d)) <;>
    simp [LatticeReflection.torusLink_cellMap, torusUpperCells, hμ, hsub, hadd, hneg,
      and_comm]

/-- A cell not fixed by reflection has all of its vertices in the same open half. -/
theorem torusLink_same_half_of_cellMap_ne (μ : Fin d)
    {c : CubicalCell (Fin d → ZMod (2 * N)) (Fin d) k}
    (hc : (LatticeReflection.torusLink N μ).cellMap c ≠ c)
    (hμ : μ ∈ (c.dirs : Finset (Fin d))) :
    (c.site μ).val < N ↔ (c.site μ + 1).val < N := by
  by_contra h
  have hz := ZMod.two_mul_add_one_eq_zero_of_not_iff h
  apply hc
  rw [LatticeReflection.torusLink_cellMap, ite_eq_left hμ]
  refine CubicalCell.ext ?_ rfl
  ext i
  by_cases hi : i = μ
  · subst i
    simp only [Pi.sub_apply, Pi.single_eq_same, torusReflAt_apply_self]
    linear_combination -hz
  · simp [torusReflAt_apply_of_ne hi, hi]

omit [NeZero N] in
/-- The positive half is closed under taking faces. -/
theorem face_mem_torusUpperCells (μ : Fin d)
    {c : CubicalCell (Fin d → ZMod (2 * N)) (Fin d) (k + 1)}
    (hc : c ∈ torusUpperCells N μ (k + 1)) (j : (c.dirs : Finset (Fin d))) (b : Bool) :
    c.face (Pi.single · 1) j b ∈ torusUpperCells N μ k := by
  have h0 := hc.1
  have h1 := hc.2
  by_cases hj : (j : Fin d) = μ
  · have hμ : μ ∈ (c.dirs : Finset (Fin d)) := hj ▸ j.2
    cases b <;>
      simp [torusUpperCells, CubicalCell.face, hj, h0, h1 hμ]
  · have hμj : μ ≠ (j : Fin d) := Ne.symm hj
    cases b <;>
      simp only [torusUpperCells, Set.mem_ofPred_eq, CubicalCell.face_site,
        CubicalCell.face_dirs, Bool.false_eq_true, ite_false, ite_true,
        Pi.add_apply, Pi.single_eq_of_ne hμj, add_zero, Finset.mem_erase]
    all_goals exact ⟨h0, fun h ↦ h1 h.2⟩

/-- A cell with a cut face is itself cut. -/
theorem mem_torusLink_cut_of_face_mem (μ : Fin d)
    {c : CubicalCell (Fin d → ZMod (2 * N)) (Fin d) (k + 1)}
    (j : (c.dirs : Finset (Fin d))) (b : Bool)
    (hc : c.face (Pi.single · 1) j b ∈ (LatticeReflection.torusLink N μ).cut k) :
    c ∈ (LatticeReflection.torusLink N μ).cut (k + 1) := by
  rw [LatticeReflection.mem_torusLink_cut_iff] at hc ⊢
  have hμ : μ ∈ (c.dirs : Finset (Fin d)) := (Finset.mem_erase.mp hc.1).2
  have hj : (j : Fin d) ≠ μ := (Finset.mem_erase.mp hc.1).1.symm
  refine ⟨hμ, ?_⟩
  cases b with
  | false => simpa using hc.2
  | true =>
    have hs := hc.2
    simp only [CubicalCell.face_site, ite_true, torusReflAt_add_single_of_ne hj,
      add_sub_right_comm] at hs
    exact add_right_cancel hs

namespace SplitReflection

/-- The coordinate link reflection is a split reflection in every dimension and degree. -/
def torusLink (N : ℕ) [NeZero N] (μ : Fin d) :
    SplitReflection (X := Fin d → ZMod (2 * N)) (Pi.single · 1) where
  toLatticeReflection := LatticeReflection.torusLink N μ
  upper := torusUpperCells N μ
  cellMap_not_mem_upper h h' := (torusLink_cellMap_mem_upper_iff μ _).mp h' |>.1 h.1
  mem_upper_or_cellMap_mem_upper {k} {c} hc := by
    by_cases h0 : (c.site μ).val < N
    · left
      exact ⟨h0, fun hμ ↦ (torusLink_same_half_of_cellMap_ne μ hc hμ).mp h0⟩
    · right
      apply (torusLink_cellMap_mem_upper_iff μ c).mpr
      exact ⟨h0, fun hμ h1 ↦ h0 ((torusLink_same_half_of_cellMap_ne μ hc hμ).mpr h1)⟩
  incidence_upper {k} {σ} {c} hσ hc := by
    have hσ' : σ ∈ torusUpperCells N μ (k + 1) := by simpa using hσ
    by_contra h
    obtain ⟨j, b, rfl⟩ := exists_face_of_coboundary_single_ne_zero h
    exact hc (Or.inl (face_mem_torusUpperCells μ hσ' j b))
  incidence_cut _ hc := by simp at hc
  incidence_not_cut {k} {σ} {c} hσ hc := by
    by_contra h
    obtain ⟨j, b, rfl⟩ := exists_face_of_coboundary_single_ne_zero h
    exact hσ (mem_torusLink_cut_of_face_mem μ j b hc)

end SplitReflection

end CubicalCochain
