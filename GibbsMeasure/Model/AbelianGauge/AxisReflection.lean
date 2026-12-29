/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.DiagonalMirror

/-!
# Coordinate site reflections of quotient lattices

Let `Γ ≤ ℤᵈ` be invariant under the negation of the coordinate `x_μ`, with `2m ∣ γ_μ` on `Γ` and
`2m e_μ ∈ Γ`. The negation of `x_μ` descends to a reflection of `ℤᵈ ⧸ Γ` (`LatticeGauge.axisRefl`)
whose fixed sites are the planes `x_μ = 0` and `x_μ = m` (`LatticeGauge.axisRefl_eq_self_iff`).
On the cubical cells it is a split reflection (`CubicalCochain.SplitReflection.axisSite`): the
upper cells are those with relative interior in the open slab `0 < x_μ < m`, the boundary cells
lie in the two planes, and no cell is cut. As height data of a chamber mirror it has normal
`e_μ`, half period `2m` and height `2 x_μ mod 4m`
(`AffineSignedPerm.MirrorHeight.axisOf`). This is the coordinate mirror of every lattice split
along `e_μ`, e.g. the direction `x₂` of the diagonal torus `D(a, b, 2m)`; the cubic tori are the
case `Γ = (2N ℤ)ᵈ` (`MirrorHeight.torusSite`).

## Main definitions

* `LatticeGauge.axisNeg`, `LatticeGauge.axisRefl`.
* `CubicalCochain.LatticeReflection.axisSite`, `CubicalCochain.axisSiteUpperCells`,
  `CubicalCochain.SplitReflection.axisSite`.
* `AffineSignedPerm.MirrorHeight.axisOf`.
-/

@[expose] public section

open Finset CubicalCochain

/-! ### The coordinate reflection of a quotient lattice -/

namespace LatticeGauge

variable {d : ℕ} {Γ : AddSubgroup (Fin d → ℤ)} {μ : Fin d} {m : ℕ}

variable (μ) in
/-- The negation of the coordinate `x_μ` of `ℤᵈ`. -/
abbrev axisNeg : (Fin d → ℤ) ≃+ (Fin d → ℤ) :=
  CubicalCochain.signedPerm (Equiv.refl (Fin d)) (Pi.mulSingle μ (-1))

theorem axisNeg_apply (y : Fin d → ℤ) (i : Fin d) :
    axisNeg μ y i = if i = μ then -y i else y i := by
  rw [CubicalCochain.signedPerm_apply]
  rcases eq_or_ne i μ with rfl | hi
  · simp
  · simp [hi]

variable (hneg : Γ.map (axisNeg μ).toAddMonoidHom = Γ)

variable (μ) in
/-- **The reflection in the coordinate plane `x_μ = 0`** of `ℤᵈ ⧸ Γ`, for `Γ` invariant under
the negation of `x_μ`. -/
def axisRefl : (Fin d → ℤ) ⧸ Γ ≃+ (Fin d → ℤ) ⧸ Γ :=
  QuotientAddGroup.congr Γ Γ (axisNeg μ) hneg

theorem axisRefl_mk (y : Fin d → ℤ) :
    axisRefl μ hneg (y : (Fin d → ℤ) ⧸ Γ) = ((axisNeg μ y : Fin d → ℤ) : (Fin d → ℤ) ⧸ Γ) :=
  rfl

theorem axisRefl_axisRefl (x : (Fin d → ℤ) ⧸ Γ) : axisRefl μ hneg (axisRefl μ hneg x) = x := by
  induction x using QuotientAddGroup.induction_on with
  | H y =>
    rw [axisRefl_mk, axisRefl_mk]
    congr 1
    funext i
    rw [axisNeg_apply, axisNeg_apply]
    split_ifs <;> simp

theorem axisRefl_add_single (x : (Fin d → ℤ) ⧸ Γ) (i : Fin d) :
    axisRefl μ hneg (x + ((Pi.single i 1 : Fin d → ℤ) : (Fin d → ℤ) ⧸ Γ)) =
      axisRefl μ hneg x +
        (if i = μ then -1 else 1 : ℤ) • ((Pi.single i 1 : Fin d → ℤ) : (Fin d → ℤ) ⧸ Γ) := by
  rw [map_add, axisRefl_mk, ← QuotientAddGroup.mk_zsmul]
  congr 2
  funext j
  rw [axisNeg_apply, Pi.smul_apply]
  by_cases hj : j = i
  · subst hj
    split_ifs <;> simp
  · rw [Pi.single_eq_of_ne hj]
    split_ifs <;> simp

variable (hdvd : ∀ γ ∈ Γ, ((2 * m : ℕ) : ℤ) ∣ γ μ)

theorem axisCoord_axisRefl (x : (Fin d → ℤ) ⧸ Γ) :
    axisCoord μ hdvd (axisRefl μ hneg x) = -axisCoord μ hdvd x := by
  induction x using QuotientAddGroup.induction_on with
  | H y =>
    rw [axisRefl_mk, axisCoord_mk, axisCoord_mk, axisNeg_apply, ite_eq_left rfl]
    push_cast
    rfl

theorem axisCoord_add_single (x : (Fin d → ℤ) ⧸ Γ) (i : Fin d) :
    axisCoord μ hdvd (x + ((Pi.single i 1 : Fin d → ℤ) : (Fin d → ℤ) ⧸ Γ)) =
      axisCoord μ hdvd x + if i = μ then 1 else 0 := by
  induction x using QuotientAddGroup.induction_on with
  | H y =>
    rw [← QuotientAddGroup.mk_add, axisCoord_mk, axisCoord_mk, Pi.add_apply]
    rcases eq_or_ne i μ with rfl | hi
    · simp
    · simp [hi]

theorem axisCoord_sub_single (x : (Fin d → ℤ) ⧸ Γ) (i : Fin d) :
    axisCoord μ hdvd (x - ((Pi.single i 1 : Fin d → ℤ) : (Fin d → ℤ) ⧸ Γ)) =
      axisCoord μ hdvd x - if i = μ then 1 else 0 := by
  rw [eq_sub_iff_add_eq, ← axisCoord_add_single, sub_add_cancel]

/-- **The fixed sites of the coordinate reflection** are the planes `x_μ = 0` and `x_μ = m`. -/
theorem axisRefl_eq_self_iff [NeZero m]
    (hmem : ((2 * m : ℕ) : ℤ) • (Pi.single μ 1 : Fin d → ℤ) ∈ Γ) (x : (Fin d → ℤ) ⧸ Γ) :
    axisRefl μ hneg x = x ↔ axisCoord μ hdvd x = 0 ∨ axisCoord μ hdvd x = m := by
  induction x using QuotientAddGroup.induction_on with
  | H y =>
    rw [axisRefl_mk, axisCoord_mk, QuotientAddGroup.eq]
    have hv : -axisNeg μ y + y = (2 * y μ) • (Pi.single μ 1 : Fin d → ℤ) := by
      funext i
      rw [Pi.add_apply, Pi.neg_apply, axisNeg_apply, Pi.smul_apply]
      rcases eq_or_ne i μ with rfl | hi
      · simp
        ring
      · simp [hi]
    rw [hv]
    have hm : (0 : ℤ) < m := by exact_mod_cast NeZero.pos m
    constructor
    · intro h
      have h2 := hdvd _ h
      simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at h2
      push_cast at h2
      obtain ⟨t, ht⟩ : (m : ℤ) ∣ y μ := by
        obtain ⟨t, ht⟩ := h2
        exact ⟨t, by linarith⟩
      rcases Int.even_or_odd t with ⟨u, rfl⟩ | ⟨u, rfl⟩
      · left
        rw [ht, ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact ⟨u, by push_cast; ring⟩
      · right
        rw [ht, show (m : ℤ) * (2 * u + 1) = m + ((2 * m : ℕ) : ℤ) * u by push_cast; ring,
          Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_self,
          zero_mul, add_zero]
    · intro h
      have hdiv : ∃ t : ℤ, 2 * y μ = ((2 * m : ℕ) : ℤ) * t := by
        rcases h with h | h
        · obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h
          exact ⟨2 * t, by rw [ht]; ring⟩
        · have h' : ((y μ - m : ℤ) : ZMod (2 * m)) = 0 := by
            push_cast
            rw [h, sub_self]
          obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h'
          exact ⟨2 * t + 1, by push_cast at ht ⊢; linarith⟩
      obtain ⟨t, ht⟩ := hdiv
      rw [ht, mul_comm, mul_smul]
      exact Γ.zsmul_mem hmem t

/-- `x_μ ↦ x_μ + v_μ` under a translation by `v`. -/
theorem axisCoord_add_mk {m' : ℕ} (hΓ : ∀ γ ∈ Γ, (m' : ℤ) ∣ γ μ) (x : (Fin d → ℤ) ⧸ Γ)
    (v : Fin d → ℤ) :
    axisCoord μ hΓ (x + (v : (Fin d → ℤ) ⧸ Γ)) = axisCoord μ hΓ x + ((v μ : ℤ) : ZMod m') := by
  induction x using QuotientAddGroup.induction_on with
  | H y =>
    rw [← QuotientAddGroup.mk_add, axisCoord_mk, axisCoord_mk, Pi.add_apply]
    push_cast
    rfl

end LatticeGauge

/-! ### The coordinate site reflection as a split reflection -/

namespace CubicalCochain

open LatticeGauge

variable {d n : ℕ} {Γ : AddSubgroup (Fin d → ℤ)} {μ : Fin d} {m : ℕ}
  (hneg : Γ.map (axisNeg μ).toAddMonoidHom = Γ) (hdvd : ∀ γ ∈ Γ, ((2 * m : ℕ) : ℤ) ∣ γ μ)

namespace LatticeReflection

variable (μ) in
/-- **The coordinate site reflection** `x_μ ↦ -x_μ` of `ℤᵈ ⧸ Γ` on the cubical cells. -/
def axisSite : LatticeReflection (X := (Fin d → ℤ) ⧸ Γ)
    (QuotientAddGroup.mk ∘ (Pi.single · 1 : Fin d → Fin d → ℤ)) where
  toFun := axisRefl μ hneg
  dirs := Equiv.refl _
  sign i := if i = μ then -1 else 1
  map_add_step x i := by
    have h := axisRefl_add_single hneg x i
    simp only [Function.comp_apply, Equiv.refl_apply]
    rw [h]
    split_ifs <;> simp
  toFun_toFun := axisRefl_axisRefl hneg
  dirs_dirs _ := rfl
  sign_dirs _ := rfl

theorem axisSite_cellMap (c : CubicalCell ((Fin d → ℤ) ⧸ Γ) (Fin d) n) :
    (axisSite μ hneg).cellMap c =
      ⟨if μ ∈ (c.dirs : Finset (Fin d))
        then axisRefl μ hneg c.site - ((Pi.single μ 1 : Fin d → ℤ) : (Fin d → ℤ) ⧸ Γ)
        else axisRefl μ hneg c.site, c.dirs⟩ := by
  apply CubicalCell.ext
  · simp only [cellMap, axisSite, Equiv.refl_apply, Function.comp_apply]
    split_ifs with h <;> simp [Finset.sum_filter, h]
  · apply Subtype.ext
    simp [cellMap, axisSite, Set.powersetCard.map]

theorem axisSite_orientation (I : Finset (Fin d)) :
    orientation (R := ℤ) (axisSite μ hneg).dirs (axisSite μ hneg).sign I =
      if μ ∈ I then -1 else 1 := by
  have hinv (a b : Fin d) : ¬(a < b ∧ b < a) := fun h ↦ lt_asymm h.1 h.2
  simp only [orientation, axisSite, Equiv.refl_apply, hinv, ite_false, prod_const_one, mul_one]
  simp_rw [apply_ite]
  simp [Finset.prod_ite_eq']

variable [NeZero m] (hmem : ((2 * m : ℕ) : ℤ) • (Pi.single μ 1 : Fin d → ℤ) ∈ Γ)

omit [NeZero m] in
include hdvd in
/-- `2 z ≠ -1` in `ℤ/2m`. -/
theorem axisCoord_ne_neg_sub_one (x : (Fin d → ℤ) ⧸ Γ) :
    -axisCoord μ hdvd x - 1 ≠ axisCoord μ hdvd x := by
  intro h
  have h2 := congrArg (ZMod.castHom (dvd_mul_right 2 m) (ZMod 2)) h
  simp only [map_sub, map_neg, map_one] at h2
  generalize ZMod.castHom (dvd_mul_right 2 m) (ZMod 2) (axisCoord μ hdvd x) = z at h2
  revert z
  decide

include hdvd hmem in
theorem axisSite_cellMap_eq_self_iff (c : CubicalCell ((Fin d → ℤ) ⧸ Γ) (Fin d) n) :
    (axisSite μ hneg).cellMap c = c ↔
      μ ∉ (c.dirs : Finset (Fin d)) ∧
        (axisCoord μ hdvd c.site = 0 ∨ axisCoord μ hdvd c.site = m) := by
  constructor
  · intro h
    have hs := congrArg CubicalCell.site h
    by_cases hμ : μ ∈ (c.dirs : Finset (Fin d))
    · simp only [axisSite_cellMap, hμ, ite_true] at hs
      have h' := congrArg (axisCoord μ hdvd) hs
      rw [axisCoord_sub_single, ite_eq_left rfl, axisCoord_axisRefl] at h'
      exact absurd h' (axisCoord_ne_neg_sub_one hdvd c.site)
    · simp only [axisSite_cellMap, hμ, ite_false] at hs
      exact ⟨hμ, (axisRefl_eq_self_iff hneg hdvd hmem c.site).1 hs⟩
  · rintro ⟨hμ, hx⟩
    rw [axisSite_cellMap, ite_eq_right hμ, (axisRefl_eq_self_iff hneg hdvd hmem c.site).2 hx]

include hdvd hmem in
theorem mem_axisSite_boundary_iff (c : CubicalCell ((Fin d → ℤ) ⧸ Γ) (Fin d) n) :
    c ∈ (axisSite μ hneg).boundary n ↔
      μ ∉ (c.dirs : Finset (Fin d)) ∧
        (axisCoord μ hdvd c.site = 0 ∨ axisCoord μ hdvd c.site = m) := by
  constructor
  · exact fun h ↦ (axisSite_cellMap_eq_self_iff hneg hdvd hmem c).mp h.1
  · intro h
    exact ⟨(axisSite_cellMap_eq_self_iff hneg hdvd hmem c).mpr h,
      by rw [axisSite_orientation, ite_eq_right h.1]⟩

include hdvd hmem in
@[simp]
theorem axisSite_cut : (axisSite μ hneg).cut n = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro c h
  have hμ := ((axisSite_cellMap_eq_self_iff hneg hdvd hmem c).mp h.1).1
  have ho := h.2
  rw [axisSite_orientation, ite_eq_right hμ] at ho
  norm_num at ho

end LatticeReflection

variable [NeZero m] (hmem : ((2 * m : ℕ) : ℤ) • (Pi.single μ 1 : Fin d → ℤ) ∈ Γ)

/-- Cells with relative interior in the open slab `0 < x_μ < m`; cells spanning `μ` can start on
the plane `x_μ = 0`. -/
def axisSiteUpperCells (n : ℕ) : Set (CubicalCell ((Fin d → ℤ) ⧸ Γ) (Fin d) n) :=
  {c | (axisCoord μ hdvd c.site).val < m ∧
    (μ ∉ (c.dirs : Finset (Fin d)) → 0 < (axisCoord μ hdvd c.site).val)}

include hmem in
/-- The upper cells together with the boundary cells form the closed slab `0 ≤ x_μ ≤ m`. -/
theorem mem_axisSite_upper_union_boundary_iff (c : CubicalCell ((Fin d → ℤ) ⧸ Γ) (Fin d) n) :
    c ∈ axisSiteUpperCells hdvd n ∪ (LatticeReflection.axisSite μ hneg).boundary n ↔
      (axisCoord μ hdvd c.site).val ≤ m ∧
        (μ ∈ (c.dirs : Finset (Fin d)) → (axisCoord μ hdvd c.site).val < m) := by
  have hm : m < 2 * m := by have := NeZero.pos m; omega
  have : NeZero (2 * m) := ⟨by omega⟩
  simp only [Set.mem_union, axisSiteUpperCells, Set.mem_ofPred_eq,
    LatticeReflection.mem_axisSite_boundary_iff hneg hdvd hmem, ← ZMod.val_eq_zero,
    ZMod.eq_natCast_iff_val_eq hm]
  by_cases hμ : μ ∈ (c.dirs : Finset (Fin d)) <;>
    simp only [hμ, not_true_eq_false, not_false_eq_true, true_implies, false_implies,
      true_and, false_and, and_true, or_false] <;> omega

/-- The reflection exchanges the two open slabs. -/
theorem axisSite_cellMap_mem_upper_iff (c : CubicalCell ((Fin d → ℤ) ⧸ Γ) (Fin d) n) :
    (LatticeReflection.axisSite μ hneg).cellMap c ∈ axisSiteUpperCells hdvd n ↔
      if μ ∈ (c.dirs : Finset (Fin d)) then m ≤ (axisCoord μ hdvd c.site).val
      else m < (axisCoord μ hdvd c.site).val := by
  have hz := (axisCoord μ hdvd c.site).val_lt
  have hm := NeZero.pos m
  have : NeZero (2 * m) := ⟨by omega⟩
  by_cases hμ : μ ∈ (c.dirs : Finset (Fin d))
  · simp only [LatticeReflection.axisSite_cellMap, hμ, ite_true, axisSiteUpperCells,
      Set.mem_ofPred_eq, not_true_eq_false, false_implies, and_true]
    rw [axisCoord_sub_single, ite_eq_left rfl, axisCoord_axisRefl,
      show -axisCoord μ hdvd c.site - 1 = -1 - axisCoord μ hdvd c.site by ring,
      ZMod.val_neg_one_sub]
    omega
  · simp only [LatticeReflection.axisSite_cellMap, hμ, ite_false, axisSiteUpperCells,
      Set.mem_ofPred_eq, not_false_eq_true, true_implies, axisCoord_axisRefl,
      ZMod.val_neg_eq_ite]
    split_ifs <;> omega

include hmem in
/-- Every face of a cell of the closed slab is in the closed slab. -/
theorem face_mem_axisSite_upper_union_boundary
    {c : CubicalCell ((Fin d → ℤ) ⧸ Γ) (Fin d) (n + 1)}
    (hc : c ∈ axisSiteUpperCells hdvd (n + 1) ∪
      (LatticeReflection.axisSite μ hneg).boundary (n + 1))
    (j : (c.dirs : Finset (Fin d))) (b : Bool) :
    c.face (QuotientAddGroup.mk ∘ (Pi.single · 1)) j b ∈ axisSiteUpperCells hdvd n ∪
      (LatticeReflection.axisSite μ hneg).boundary n := by
  have : NeZero (2 * m) := ⟨by have := NeZero.pos m; omega⟩
  rw [mem_axisSite_upper_union_boundary_iff hneg hdvd hmem] at hc ⊢
  by_cases hj : (j : Fin d) = μ
  · have hμ : μ ∈ (c.dirs : Finset (Fin d)) := hj ▸ j.2
    have hlt := hc.2 hμ
    have hm := NeZero.pos m
    have hadd : (axisCoord μ hdvd c.site + 1).val ≤ m := by
      rw [ZMod.val_add_one_eq_ite, ite_eq_right (by omega)]
      omega
    cases b
    · simp only [CubicalCell.face_site, Bool.false_eq_true, ite_false, CubicalCell.face_dirs,
        hj, Finset.mem_erase, ne_eq, not_true_eq_false, false_and, false_implies, and_true]
      exact hc.1
    · simp only [CubicalCell.face_site, ite_true, Function.comp_apply, hj,
        axisCoord_add_single, CubicalCell.face_dirs, Finset.mem_erase, ne_eq,
        not_true_eq_false, false_and, false_implies, and_true]
      exact hadd
  · have hμj := Ne.symm hj
    cases b <;>
      simp only [CubicalCell.face_site, CubicalCell.face_dirs, Bool.false_eq_true,
        ite_false, ite_true, Function.comp_apply, axisCoord_add_single, hj, add_zero,
        Finset.mem_erase]
    all_goals exact ⟨hc.1, fun h ↦ hc.2 h.2⟩

namespace SplitReflection

variable (μ) in
open Classical in
/-- **The coordinate site reflection** `x_μ ↦ -x_μ` of `ℤᵈ ⧸ Γ` as a split reflection, for
`2m ∣ γ_μ` on `Γ` and `2m e_μ ∈ Γ`: the mirrors are the planes `x_μ = 0` and `x_μ = m`. -/
def axisSite : SplitReflection (X := (Fin d → ℤ) ⧸ Γ)
    (QuotientAddGroup.mk ∘ (Pi.single · 1 : Fin d → Fin d → ℤ)) where
  toLatticeReflection := LatticeReflection.axisSite μ hneg
  upper := axisSiteUpperCells hdvd
  cellMap_not_mem_upper {k} {c} h h' := by
    have hl := (axisSite_cellMap_mem_upper_iff hneg hdvd c).mp h'
    have hu := h.1
    split_ifs at hl <;> omega
  mem_upper_or_cellMap_mem_upper {k} {c} hc := by
    rw [axisSite_cellMap_mem_upper_iff]
    have hm : m < 2 * m := by have := NeZero.pos m; omega
    have : NeZero (2 * m) := ⟨by omega⟩
    rw [Ne, LatticeReflection.axisSite_cellMap_eq_self_iff hneg hdvd hmem,
      ← ZMod.val_eq_zero, ZMod.eq_natCast_iff_val_eq hm] at hc
    by_cases hμ : μ ∈ (c.dirs : Finset (Fin d)) <;>
      simp only [axisSiteUpperCells, Set.mem_ofPred_eq, hμ, not_true_eq_false,
        not_false_eq_true, true_implies, false_implies, true_and, false_and, and_true,
        ite_true, ite_false] at hc ⊢ <;> omega
  incidence_upper hσ hc := by
    by_contra h
    obtain ⟨j, b, rfl⟩ := exists_face_of_coboundary_single_ne_zero h
    exact hc (face_mem_axisSite_upper_union_boundary hneg hdvd hmem hσ j b)
  incidence_cut hσ _ := by
    rw [LatticeReflection.axisSite_cut hneg hdvd hmem] at hσ
    exact absurd hσ (Set.notMem_empty _)
  incidence_not_cut _ hc := by
    rw [LatticeReflection.axisSite_cut hneg hdvd hmem] at hc
    exact absurd hc (Set.notMem_empty _)

end SplitReflection

end CubicalCochain

/-! ### The coordinate mirror as height data -/

namespace AffineSignedPerm.MirrorHeight

open LatticeGauge CubicalCochain CubicalCell MeasureTheory.GibbsMeasure

variable {n : ℕ} {Γ : AddSubgroup (Fin (n + 1) → ℤ)} {μ : Fin (n + 1)} {m : ℕ} [NeZero m]
  (hneg : Γ.map (axisNeg μ).toAddMonoidHom = Γ) (hdvd : ∀ γ ∈ Γ, ((2 * m : ℕ) : ℤ) ∣ γ μ)
  (hmem : ((2 * m : ℕ) : ℤ) • (Pi.single μ 1 : Fin (n + 1) → ℤ) ∈ Γ)

variable (μ) in
open Classical in
/-- **The coordinate mirror `x_μ = 0` of `ℤⁿ⁺¹ ⧸ Γ`** as height data: normal `e_μ`, half period
`2m` and height `2 x_μ mod 4m`, for `2m ∣ γ_μ` on `Γ` and `2m e_μ ∈ Γ`; heights are even, so no
link is cut. -/
noncomputable def axisOf : MirrorHeight (QuotientAddGroup.mk' Γ) where
  photon := SplitReflection.axisSite μ hneg hdvd hmem
  normal := Pi.single μ 1
  normal_dvd := by rw [dotProduct_single_one_self]; exact one_dvd 2
  signedPerm_eq := by
    rw [SignedPerm.reflection_single]
    refine SemidirectProduct.ext (funext fun i ↦ ?_) rfl
    simp [SplitReflection.axisSite, LatticeReflection.axisSite, LatticeReflection.signedPerm,
      Pi.mulSingle_apply]
  period := 2 * m
  period_pos := by have := NeZero.pos m; omega
  height x := 2 * ((axisCoord μ hdvd x).val : ZMod (2 * (2 * m)))
  height_add x v := by
    rw [dotProduct_single_one_self, Int.ediv_one, single_dotProduct, one_mul,
      QuotientAddGroup.mk'_apply, axisCoord_add_mk]
    exact ZMod.two_mul_val_add_intCast _ _
  toFun_eq x := by
    induction x using QuotientAddGroup.induction_on with
    | H y =>
      change axisRefl μ hneg (y : (Fin (n + 1) → ℤ) ⧸ Γ) = _
      rw [ZMod.val_two_mul_val, axisRefl_mk, QuotientAddGroup.mk'_apply,
        ← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq, axisCoord_mk]
      have hv : ((((y μ : ℤ) : ZMod (2 * m)).val : ℕ) : ℤ) = y μ % ((2 * m : ℕ) : ℤ) :=
        ZMod.val_intCast _
      have hq := Int.mul_ediv_add_emod (y μ) ((2 * m : ℕ) : ℤ)
      have hd : -axisNeg μ y + (y - ((2 * (((y μ : ℤ) : ZMod (2 * m)).val : ℕ) : ℕ) : ℤ) •
          (Pi.single μ 1 : Fin (n + 1) → ℤ)) =
          (2 * (y μ / ((2 * m : ℕ) : ℤ))) • (((2 * m : ℕ) : ℤ) • Pi.single μ 1) := by
        funext i
        simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, axisNeg_apply,
          smul_eq_mul]
        rcases eq_or_ne i μ with rfl | hi
        · simp only [ite_true, Pi.single_eq_same, mul_one]
          rw [Nat.cast_mul, hv]
          push_cast at hq ⊢
          linear_combination (-2) * hq
        · simp [hi]
      rw [hd]
      exact Γ.zsmul_mem hmem _
  period_smul := by
    rw [QuotientAddGroup.mk'_apply, ← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq_zero_iff]
    exact hmem
  two_div_le := by
    rw [dotProduct_single_one_self, Int.ediv_one]
    have := NeZero.pos m
    omega
  link_mem_upper x ν h0 h1 h2 := by
    rw [ZMod.val_two_mul_val] at h0 h1 h2
    rw [dotProduct_single_one_self, Int.ediv_one] at h1 h2
    change linkEquiv (x, ν) ∈
      axisSiteUpperCells hdvd 1 ∪ (LatticeReflection.axisSite μ hneg).boundary 1
    rw [mem_axisSite_upper_union_boundary_iff hneg hdvd hmem]
    refine ⟨by change (axisCoord μ hdvd x).val ≤ m; omega, fun hν ↦ ?_⟩
    have hν' : ν = μ := by simpa [eq_comm] using hν
    subst hν'
    rw [Pi.single_eq_same] at h2
    change (axisCoord ν hdvd x).val < m
    omega
  link_mem_cut x ν h := by
    rw [ZMod.val_two_mul_val, dotProduct_single_one_self, Int.ediv_one] at h
    have := (axisCoord μ hdvd x).val_lt
    rcases eq_or_ne ν μ with rfl | hν
    · rw [Pi.single_eq_same] at h
      omega
    · rw [Pi.single_eq_of_ne hν] at h
      omega

end AffineSignedPerm.MirrorHeight
