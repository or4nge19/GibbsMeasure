/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.AxisReflection

/-!
# Coordinate link reflections of quotient lattices

Let `Γ ≤ ℤᵈ` be invariant under the negation of the coordinate `x_μ`, with `2m ∣ γ_μ` on `Γ` and
`2m e_μ ∈ Γ`. The reflection `x_μ ↦ -1 - x_μ` in the link plane `x_μ = -1/2` descends to
`ℤᵈ ⧸ Γ` (`LatticeGauge.axisLinkRefl`); it fixes no site, and its mirrors are the link planes
`x_μ = -1/2` and `x_μ = m - 1/2`. On the cubical cells it is a split reflection
(`CubicalCochain.SplitReflection.axisLink`): the upper cells are those with all vertices in
`0 ≤ x_μ ≤ m - 1`, no cell is fixed with orientation `+1` (no boundary), and the cut cells are the
cells crossing the two mirrors. As height data of a chamber mirror it has normal `e_μ`, half period
`2m` and height `2 x_μ + 1 mod 4m` (`AffineSignedPerm.MirrorHeight.axisLinkOf`). This is the
coordinate link mirror of every lattice split along `e_μ`, e.g. the direction `x₂` of the diagonal
torus `D(a, b, 2m)` cut at half-integer offsets (LP1 §8.3, `c₃ ∈ ℤ + ½`); the cubic tori are the
case `Γ = (2N ℤ)ᵈ` (`MirrorHeight.torusLink`).

## Main definitions

* `LatticeGauge.axisLinkRefl`.
* `CubicalCochain.LatticeReflection.axisLink`, `CubicalCochain.axisLinkUpperCells`,
  `CubicalCochain.SplitReflection.axisLink`.
* `AffineSignedPerm.MirrorHeight.axisLinkOf`.
-/

@[expose] public section

open Finset CubicalCochain

/-! ### The coordinate link reflection of a quotient lattice -/

namespace LatticeGauge

variable {d : ℕ} {Γ : AddSubgroup (Fin d → ℤ)} {μ : Fin d} {m : ℕ}
  (hneg : Γ.map (axisNeg μ).toAddMonoidHom = Γ)

variable (μ) in
/-- **The reflection in the link plane `x_μ = -1/2`** of `ℤᵈ ⧸ Γ`: `x_μ ↦ -1 - x_μ`. -/
def axisLinkRefl (x : (Fin d → ℤ) ⧸ Γ) : (Fin d → ℤ) ⧸ Γ :=
  axisRefl μ hneg x - ((Pi.single μ 1 : Fin d → ℤ) : (Fin d → ℤ) ⧸ Γ)

theorem axisLinkRefl_mk (y : Fin d → ℤ) :
    axisLinkRefl μ hneg (y : (Fin d → ℤ) ⧸ Γ) =
      ((axisNeg μ y - Pi.single μ 1 : Fin d → ℤ) : (Fin d → ℤ) ⧸ Γ) := by
  rw [axisLinkRefl, axisRefl_mk, QuotientAddGroup.mk_sub]

theorem axisLinkRefl_axisLinkRefl (x : (Fin d → ℤ) ⧸ Γ) :
    axisLinkRefl μ hneg (axisLinkRefl μ hneg x) = x := by
  induction x using QuotientAddGroup.induction_on with
  | H y =>
    rw [axisLinkRefl_mk, axisLinkRefl_mk]
    congr 1
    funext i
    simp only [Pi.sub_apply, axisNeg_apply]
    rcases eq_or_ne i μ with rfl | hi
    · simp
    · simp [hi]

theorem axisLinkRefl_add_single (x : (Fin d → ℤ) ⧸ Γ) (i : Fin d) :
    axisLinkRefl μ hneg (x + ((Pi.single i 1 : Fin d → ℤ) : (Fin d → ℤ) ⧸ Γ)) =
      axisLinkRefl μ hneg x +
        (if i = μ then -1 else 1 : ℤ) • ((Pi.single i 1 : Fin d → ℤ) : (Fin d → ℤ) ⧸ Γ) := by
  rw [axisLinkRefl, axisLinkRefl, axisRefl_add_single]
  abel

variable {hdvd : ∀ γ ∈ Γ, ((2 * m : ℕ) : ℤ) ∣ γ μ}

theorem axisCoord_axisLinkRefl (x : (Fin d → ℤ) ⧸ Γ) :
    axisCoord μ hdvd (axisLinkRefl μ hneg x) = -1 - axisCoord μ hdvd x := by
  rw [axisLinkRefl, axisCoord_sub_single, ite_eq_left rfl, axisCoord_axisRefl]
  ring

/-- The link reflection preserves the coordinates `x_ν`, `ν ≠ μ`: a diagonal coordinate in two
directions transverse to `μ`. -/
theorem diagCoord_axisLinkRefl {τ σ : Fin d} {m' : ℕ} {k : ℤ}
    (hd : ∀ γ ∈ Γ, (2 * m' : ℤ) ∣ γ τ - γ σ) (hμτ : μ ≠ τ) (hμσ : μ ≠ σ)
    (x : (Fin d → ℤ) ⧸ Γ) :
    diagCoord τ σ k hd (axisLinkRefl μ hneg x) = diagCoord τ σ k hd x := by
  induction x using QuotientAddGroup.induction_on with
  | H y =>
    rw [axisLinkRefl_mk, diagCoord_mk, diagCoord_mk]
    simp [axisNeg_apply, hμτ.symm, hμσ.symm]

/-- The link reflection preserves an antidiagonal coordinate in two transverse directions. -/
theorem antidiagCoord_axisLinkRefl {τ σ : Fin d} {m' : ℕ} {k : ℤ}
    (hd : ∀ γ ∈ Γ, (2 * m' : ℤ) ∣ γ τ + γ σ) (hμτ : μ ≠ τ) (hμσ : μ ≠ σ)
    (x : (Fin d → ℤ) ⧸ Γ) :
    antidiagCoord τ σ k hd (axisLinkRefl μ hneg x) = antidiagCoord τ σ k hd x := by
  induction x using QuotientAddGroup.induction_on with
  | H y =>
    rw [axisLinkRefl_mk, antidiagCoord_mk, antidiagCoord_mk]
    simp [axisNeg_apply, hμτ.symm, hμσ.symm]

/-- **The link reflection followed by `-e_μ` fixes exactly the sites with `x_μ ≡ -1 mod m`**
(the lower ends of the links crossing the mirrors `x_μ = -1/2` and `x_μ = m - 1/2`). -/
theorem axisLinkRefl_sub_single_eq_self_iff (hdvd : ∀ γ ∈ Γ, ((2 * m : ℕ) : ℤ) ∣ γ μ)
    (hmem : ((2 * m : ℕ) : ℤ) • (Pi.single μ 1 : Fin d → ℤ) ∈ Γ) (x : (Fin d → ℤ) ⧸ Γ) :
    axisLinkRefl μ hneg x - ((Pi.single μ 1 : Fin d → ℤ) : (Fin d → ℤ) ⧸ Γ) = x ↔
      2 * (axisCoord μ hdvd x + 1) = 0 := by
  constructor
  · intro h
    have h' := congrArg (axisCoord μ hdvd) h
    rw [axisCoord_sub_single, ite_eq_left rfl, axisCoord_axisLinkRefl] at h'
    linear_combination -h'
  · intro h
    induction x using QuotientAddGroup.induction_on with
    | H y =>
      rw [axisLinkRefl_mk, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq]
      rw [axisCoord_mk] at h
      have h2 : ((2 * (y μ + 1) : ℤ) : ZMod (2 * m)) = 0 := by push_cast; exact h
      obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h2
      have hv : -(axisNeg μ y - Pi.single μ 1 - Pi.single μ 1) + y =
          t • (((2 * m : ℕ) : ℤ) • (Pi.single μ 1 : Fin d → ℤ)) := by
        funext i
        simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply, axisNeg_apply, Pi.smul_apply,
          smul_eq_mul]
        rcases eq_or_ne i μ with rfl | hi
        · simp only [ite_true, Pi.single_eq_same, mul_one]
          push_cast at ht ⊢
          linear_combination ht
        · simp [hi]
      rw [hv]
      exact Γ.zsmul_mem hmem t

end LatticeGauge

/-! ### The coordinate link reflection as a split reflection -/

namespace CubicalCochain

open LatticeGauge

variable {d n : ℕ} {Γ : AddSubgroup (Fin d → ℤ)} {μ : Fin d} {m : ℕ}
  (hneg : Γ.map (axisNeg μ).toAddMonoidHom = Γ) (hdvd : ∀ γ ∈ Γ, ((2 * m : ℕ) : ℤ) ∣ γ μ)

namespace LatticeReflection

variable (μ) in
/-- **The coordinate link reflection** `x_μ ↦ -1 - x_μ` of `ℤᵈ ⧸ Γ` on the cubical cells. -/
def axisLink : LatticeReflection (X := (Fin d → ℤ) ⧸ Γ)
    (QuotientAddGroup.mk ∘ (Pi.single · 1 : Fin d → Fin d → ℤ)) where
  toFun := axisLinkRefl μ hneg
  dirs := Equiv.refl _
  sign i := if i = μ then -1 else 1
  map_add_step x i := by
    have h := axisLinkRefl_add_single hneg x i
    simp only [Function.comp_apply, Equiv.refl_apply]
    rw [h]
    split_ifs <;> simp
  toFun_toFun := axisLinkRefl_axisLinkRefl hneg
  dirs_dirs _ := rfl
  sign_dirs _ := rfl

theorem axisLink_cellMap (c : CubicalCell ((Fin d → ℤ) ⧸ Γ) (Fin d) n) :
    (axisLink μ hneg).cellMap c =
      ⟨if μ ∈ (c.dirs : Finset (Fin d))
        then axisLinkRefl μ hneg c.site - ((Pi.single μ 1 : Fin d → ℤ) : (Fin d → ℤ) ⧸ Γ)
        else axisLinkRefl μ hneg c.site, c.dirs⟩ := by
  apply CubicalCell.ext
  · simp only [cellMap, axisLink, Equiv.refl_apply, Function.comp_apply]
    split_ifs with h <;> simp [Finset.sum_filter, h]
  · apply Subtype.ext
    simp [cellMap, axisLink, Set.powersetCard.map]

theorem axisLink_orientation (I : Finset (Fin d)) :
    orientation (R := ℤ) (axisLink μ hneg).dirs (axisLink μ hneg).sign I =
      if μ ∈ I then -1 else 1 := by
  have hinv (a b : Fin d) : ¬(a < b ∧ b < a) := fun h ↦ lt_asymm h.1 h.2
  simp only [orientation, axisLink, Equiv.refl_apply, hinv, ite_false, prod_const_one, mul_one]
  simp_rw [apply_ite]
  simp [Finset.prod_ite_eq']

include hdvd in
/-- A cell fixed by the link reflection spans `e_μ`: no site is fixed. -/
theorem mem_dirs_of_axisLink_cellMap_eq_self {c : CubicalCell ((Fin d → ℤ) ⧸ Γ) (Fin d) n}
    (h : (axisLink μ hneg).cellMap c = c) : μ ∈ (c.dirs : Finset (Fin d)) := by
  by_contra hμ
  have hs := congrArg CubicalCell.site h
  simp only [axisLink_cellMap, hμ, ite_false] at hs
  have h' := congrArg (axisCoord μ hdvd) hs
  rw [axisCoord_axisLinkRefl] at h'
  exact axisCoord_ne_neg_sub_one hdvd c.site (by linear_combination h')

include hdvd in
@[simp]
theorem axisLink_boundary : (axisLink μ hneg).boundary n = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro c h
  have hμ := mem_dirs_of_axisLink_cellMap_eq_self hneg hdvd h.1
  have ho := h.2
  rw [axisLink_orientation, ite_eq_left hμ] at ho
  norm_num at ho

include hdvd in
theorem mem_axisLink_cut_iff (c : CubicalCell ((Fin d → ℤ) ⧸ Γ) (Fin d) n) :
    c ∈ (axisLink μ hneg).cut n ↔
      μ ∈ (c.dirs : Finset (Fin d)) ∧
        axisLinkRefl μ hneg c.site - ((Pi.single μ 1 : Fin d → ℤ) : (Fin d → ℤ) ⧸ Γ) = c.site := by
  constructor
  · intro h
    have hμ := mem_dirs_of_axisLink_cellMap_eq_self hneg hdvd h.1
    refine ⟨hμ, ?_⟩
    simpa only [axisLink_cellMap, ite_eq_left hμ] using congrArg CubicalCell.site h.1
  · rintro ⟨hμ, hs⟩
    constructor
    · rw [axisLink_cellMap, ite_eq_left hμ, hs]
    · rw [axisLink_orientation, ite_eq_left hμ]

end LatticeReflection

variable [NeZero m]

/-- Cells with all vertices in the upper half `0 ≤ x_μ ≤ m - 1` of the link reflection. -/
def axisLinkUpperCells (n : ℕ) : Set (CubicalCell ((Fin d → ℤ) ⧸ Γ) (Fin d) n) :=
  {c | (axisCoord μ hdvd c.site).val < m ∧
    (μ ∈ (c.dirs : Finset (Fin d)) → (axisCoord μ hdvd c.site + 1).val < m)}

omit [NeZero m] in
/-- `-1 - z` lies in the upper half iff `z` does not. -/
theorem val_neg_one_sub_lt_iff (z : ZMod (2 * m)) [NeZero (2 * m)] :
    (-1 - z).val < m ↔ ¬z.val < m := by
  rw [ZMod.val_neg_one_sub]
  have hz := z.val_lt
  omega

/-- The link reflection exchanges the upper cells with the cells all of whose vertices are in the
lower half. -/
theorem axisLink_cellMap_mem_upper_iff (c : CubicalCell ((Fin d → ℤ) ⧸ Γ) (Fin d) n) :
    (LatticeReflection.axisLink μ hneg).cellMap c ∈ axisLinkUpperCells hdvd n ↔
      ¬(axisCoord μ hdvd c.site).val < m ∧
        (μ ∈ (c.dirs : Finset (Fin d)) → ¬(axisCoord μ hdvd c.site + 1).val < m) := by
  have : NeZero (2 * m) := ⟨by have := NeZero.pos m; omega⟩
  by_cases hμ : μ ∈ (c.dirs : Finset (Fin d))
  · simp only [LatticeReflection.axisLink_cellMap, hμ, ite_true, axisLinkUpperCells,
      Set.mem_ofPred_eq, true_implies]
    rw [axisCoord_sub_single, ite_eq_left rfl, axisCoord_axisLinkRefl,
      show -1 - axisCoord μ hdvd c.site - 1 + 1 = -1 - axisCoord μ hdvd c.site by ring,
      show -1 - axisCoord μ hdvd c.site - 1 = -1 - (axisCoord μ hdvd c.site + 1) by ring,
      val_neg_one_sub_lt_iff, val_neg_one_sub_lt_iff]
    tauto
  · simp only [LatticeReflection.axisLink_cellMap, hμ, ite_false, axisLinkUpperCells,
      Set.mem_ofPred_eq, false_implies, and_true, axisCoord_axisLinkRefl, val_neg_one_sub_lt_iff]

variable (hmem : ((2 * m : ℕ) : ℤ) • (Pi.single μ 1 : Fin d → ℤ) ∈ Γ)

include hmem in
/-- A cell not fixed by the link reflection has all its vertices in the same half. -/
theorem axisLink_same_half_of_cellMap_ne {c : CubicalCell ((Fin d → ℤ) ⧸ Γ) (Fin d) n}
    (hc : (LatticeReflection.axisLink μ hneg).cellMap c ≠ c)
    (hμ : μ ∈ (c.dirs : Finset (Fin d))) :
    (axisCoord μ hdvd c.site).val < m ↔ (axisCoord μ hdvd c.site + 1).val < m := by
  by_contra h
  have hz := ZMod.two_mul_add_one_eq_zero_of_not_iff h
  apply hc
  rw [LatticeReflection.axisLink_cellMap, ite_eq_left hμ,
    (axisLinkRefl_sub_single_eq_self_iff hneg hdvd hmem c.site).2 hz]

omit [NeZero m] in
/-- The upper half is closed under taking faces. -/
theorem face_mem_axisLinkUpperCells {c : CubicalCell ((Fin d → ℤ) ⧸ Γ) (Fin d) (n + 1)}
    (hc : c ∈ axisLinkUpperCells hdvd (n + 1)) (j : (c.dirs : Finset (Fin d))) (b : Bool) :
    c.face (QuotientAddGroup.mk ∘ (Pi.single · 1)) j b ∈ axisLinkUpperCells hdvd n := by
  have h0 := hc.1
  have h1 := hc.2
  by_cases hj : (j : Fin d) = μ
  · have hμ : μ ∈ (c.dirs : Finset (Fin d)) := hj ▸ j.2
    cases b
    · simp only [axisLinkUpperCells, Set.mem_ofPred_eq, CubicalCell.face_site,
        Bool.false_eq_true, ite_false, CubicalCell.face_dirs, hj, Finset.mem_erase, ne_eq,
        not_true_eq_false, false_and, false_implies, and_true]
      exact h0
    · simp only [axisLinkUpperCells, Set.mem_ofPred_eq, CubicalCell.face_site, ite_true,
        Function.comp_apply, hj, axisCoord_add_single, CubicalCell.face_dirs, Finset.mem_erase,
        ne_eq, not_true_eq_false, false_and, false_implies, and_true]
      exact h1 hμ
  · cases b <;>
      simp only [axisLinkUpperCells, Set.mem_ofPred_eq, CubicalCell.face_site,
        CubicalCell.face_dirs, Bool.false_eq_true, ite_false, ite_true, Function.comp_apply,
        axisCoord_add_single, hj, add_zero, Finset.mem_erase]
    all_goals exact ⟨h0, fun h ↦ h1 h.2⟩

omit [NeZero m] in
include hdvd in
/-- A cell with a cut face is itself cut. -/
theorem mem_axisLink_cut_of_face_mem {c : CubicalCell ((Fin d → ℤ) ⧸ Γ) (Fin d) (n + 1)}
    (j : (c.dirs : Finset (Fin d))) (b : Bool)
    (hc : c.face (QuotientAddGroup.mk ∘ (Pi.single · 1)) j b ∈
      (LatticeReflection.axisLink μ hneg).cut n) :
    c ∈ (LatticeReflection.axisLink μ hneg).cut (n + 1) := by
  rw [LatticeReflection.mem_axisLink_cut_iff hneg hdvd] at hc ⊢
  have hμ : μ ∈ (c.dirs : Finset (Fin d)) := (Finset.mem_erase.mp hc.1).2
  have hj : (j : Fin d) ≠ μ := (Finset.mem_erase.mp hc.1).1.symm
  refine ⟨hμ, ?_⟩
  cases b with
  | false => simpa using hc.2
  | true =>
    have hs := hc.2
    simp only [CubicalCell.face_site, ite_true, Function.comp_apply,
      axisLinkRefl_add_single, hj, ite_false, one_smul] at hs
    rw [add_sub_right_comm] at hs
    exact add_right_cancel hs

namespace SplitReflection

variable (μ) in
open Classical in
/-- **The coordinate link reflection** `x_μ ↦ -1 - x_μ` of `ℤᵈ ⧸ Γ` as a split reflection, for
`2m ∣ γ_μ` on `Γ` and `2m e_μ ∈ Γ`: the mirrors are the link planes `x_μ = -1/2` and
`x_μ = m - 1/2`; no cell is a boundary cell, the cut cells are the cells crossing the mirrors. -/
def axisLink : SplitReflection (X := (Fin d → ℤ) ⧸ Γ)
    (QuotientAddGroup.mk ∘ (Pi.single · 1 : Fin d → Fin d → ℤ)) where
  toLatticeReflection := LatticeReflection.axisLink μ hneg
  upper := axisLinkUpperCells hdvd
  cellMap_not_mem_upper h h' := (axisLink_cellMap_mem_upper_iff hneg hdvd _).mp h' |>.1 h.1
  mem_upper_or_cellMap_mem_upper {k} {c} hc := by
    by_cases h0 : (axisCoord μ hdvd c.site).val < m
    · left
      exact ⟨h0, fun hμ ↦ (axisLink_same_half_of_cellMap_ne hneg hdvd hmem hc hμ).mp h0⟩
    · right
      apply (axisLink_cellMap_mem_upper_iff hneg hdvd c).mpr
      exact ⟨h0, fun hμ h1 ↦ h0 ((axisLink_same_half_of_cellMap_ne hneg hdvd hmem hc hμ).mpr h1)⟩
  incidence_upper {k} {σ} {c} hσ hc := by
    rw [LatticeReflection.axisLink_boundary hneg hdvd, Set.union_empty] at hσ
    by_contra h
    obtain ⟨j, b, rfl⟩ := exists_face_of_coboundary_single_ne_zero h
    exact hc (Or.inl (face_mem_axisLinkUpperCells hdvd hσ j b))
  incidence_cut _ hc := by
    rw [LatticeReflection.axisLink_boundary hneg hdvd] at hc
    exact absurd hc (Set.notMem_empty _)
  incidence_not_cut {k} {σ} {c} hσ hc := by
    by_contra h
    obtain ⟨j, b, rfl⟩ := exists_face_of_coboundary_single_ne_zero h
    exact hσ (mem_axisLink_cut_of_face_mem hneg hdvd j b hc)

end SplitReflection

end CubicalCochain

/-! ### The coordinate link mirror as height data -/

namespace AffineSignedPerm.MirrorHeight

open LatticeGauge CubicalCochain CubicalCell MeasureTheory.GibbsMeasure

variable {n : ℕ} {Γ : AddSubgroup (Fin (n + 1) → ℤ)} {μ : Fin (n + 1)} {m : ℕ} [NeZero m]
  (hneg : Γ.map (axisNeg μ).toAddMonoidHom = Γ) (hdvd : ∀ γ ∈ Γ, ((2 * m : ℕ) : ℤ) ∣ γ μ)
  (hmem : ((2 * m : ℕ) : ℤ) • (Pi.single μ 1 : Fin (n + 1) → ℤ) ∈ Γ)

variable (μ) in
open Classical in
/-- **The coordinate link mirror `x_μ = -1/2` of `ℤⁿ⁺¹ ⧸ Γ`** as height data: normal `e_μ`, half
period `2m` and height `2 x_μ + 1 mod 4m`, for `2m ∣ γ_μ` on `Γ` and `2m e_μ ∈ Γ`; the links
crossing the levels `0` and `2m` (from `x_μ = -1` and from `x_μ = m - 1`) are cut. -/
noncomputable def axisLinkOf : MirrorHeight (QuotientAddGroup.mk' Γ) where
  photon := SplitReflection.axisLink μ hneg hdvd hmem
  normal := Pi.single μ 1
  normal_dvd := by rw [dotProduct_single_one_self]; exact one_dvd 2
  signedPerm_eq := by
    rw [SignedPerm.reflection_single]
    refine SemidirectProduct.ext (funext fun i ↦ ?_) rfl
    simp [SplitReflection.axisLink, LatticeReflection.axisLink, LatticeReflection.signedPerm,
      Pi.mulSingle_apply]
  period := 2 * m
  period_pos := by have := NeZero.pos m; omega
  height x := 2 * ((axisCoord μ hdvd x).val : ZMod (2 * (2 * m))) + 1
  height_add x v := by
    rw [dotProduct_single_one_self, Int.ediv_one, single_dotProduct, one_mul,
      QuotientAddGroup.mk'_apply, axisCoord_add_mk, ZMod.two_mul_val_add_intCast]
    ring
  toFun_eq x := by
    induction x using QuotientAddGroup.induction_on with
    | H y =>
      change axisLinkRefl μ hneg (y : (Fin (n + 1) → ℤ) ⧸ Γ) = _
      rw [ZMod.val_two_mul_val_add_one, axisLinkRefl_mk, QuotientAddGroup.mk'_apply,
        ← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq, axisCoord_mk]
      have hv : ((((y μ : ℤ) : ZMod (2 * m)).val : ℕ) : ℤ) = y μ % ((2 * m : ℕ) : ℤ) :=
        ZMod.val_intCast _
      have hq := Int.mul_ediv_add_emod (y μ) ((2 * m : ℕ) : ℤ)
      have hd : -(axisNeg μ y - Pi.single μ 1) +
          (y - ((2 * (((y μ : ℤ) : ZMod (2 * m)).val : ℕ) + 1 : ℕ) : ℤ) •
            (Pi.single μ 1 : Fin (n + 1) → ℤ)) =
          (2 * (y μ / ((2 * m : ℕ) : ℤ))) • (((2 * m : ℕ) : ℤ) • Pi.single μ 1) := by
        funext i
        simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, axisNeg_apply,
          smul_eq_mul]
        rcases eq_or_ne i μ with rfl | hi
        · simp only [ite_true, Pi.single_eq_same, mul_one]
          rw [Nat.cast_add, Nat.cast_mul, hv]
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
    rw [ZMod.val_two_mul_val_add_one] at h0 h1 h2
    rw [dotProduct_single_one_self, Int.ediv_one] at h1 h2
    change linkEquiv (x, ν) ∈
      axisLinkUpperCells hdvd 1 ∪ (LatticeReflection.axisLink μ hneg).boundary 1
    rw [LatticeReflection.axisLink_boundary hneg hdvd, Set.union_empty]
    refine ⟨by change (axisCoord μ hdvd x).val < m; omega, fun hν ↦ ?_⟩
    have hν' : ν = μ := by simpa [eq_comm] using hν
    subst hν'
    change (axisCoord ν hdvd x + 1).val < m
    rw [Pi.single_eq_same] at h2
    have : NeZero (2 * m) := ⟨by have := NeZero.pos m; omega⟩
    rw [ZMod.val_add_one_eq_ite]
    split_ifs <;> omega
  link_mem_cut x ν h := by
    rw [ZMod.val_two_mul_val_add_one, dotProduct_single_one_self, Int.ediv_one] at h
    change linkEquiv (x, ν) ∈ (LatticeReflection.axisLink μ hneg).cut 1
    rw [LatticeReflection.mem_axisLink_cut_iff hneg hdvd]
    have := (axisCoord μ hdvd x).val_lt
    have hν : ν = μ := by
      by_contra hν
      rw [Pi.single_eq_of_ne hν] at h
      omega
    subst hν
    rw [Pi.single_eq_same] at h
    refine ⟨by simp, ?_⟩
    refine (axisLinkRefl_sub_single_eq_self_iff hneg hdvd hmem x).2 ?_
    have h2 : ((2 * ((axisCoord ν hdvd x).val + 1) : ℕ) : ZMod (2 * m)) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]
      rcases (by omega : (axisCoord ν hdvd x).val + 1 = m ∨
          (axisCoord ν hdvd x).val + 1 = 2 * m) with h' | h'
      · exact ⟨1, by omega⟩
      · exact ⟨2, by omega⟩
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
      ZMod.natCast_zmod_val] using h2

end AffineSignedPerm.MirrorHeight
