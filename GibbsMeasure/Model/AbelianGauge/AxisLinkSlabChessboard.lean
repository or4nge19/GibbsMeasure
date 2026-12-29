/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.AxisLinkReflection
public import GibbsMeasure.Model.AbelianGauge.AxisSlabChessboard

/-!
# The chessboard estimate in a coordinate direction at link planes

Let `Γ ≤ ℤⁿ⁺¹` be invariant under the negation of `x_μ`, with `2m ∣ γ_μ` on `Γ`, `2m e_μ ∈ Γ`
and `m = N g`. The link planes `x_μ = j g - 1/2` cut the lattice into the `2N` slabs
`j g ≤ x_μ ≤ (j + 1) g - 1` (`LatticeGauge.axisLinkSlabSites`, `LatticeGauge.axisLinkSlabCells`);
the translation by `g e_μ` moves the slab `j` to `j + 1` and the reflection in the link mirror
`x_μ = -1/2` (`MirrorHeight.axisLinkOf`) moves it to `2N - 1 - j`. The coordinate seam
(`axisCoordSeam`, the step `-1 → 0` of `x_μ`, a cut link of the mirror) is the seam of the mirror
times the link field of the level gauge `-1` on `0 ≤ x_μ ≤ m - 1`
(`MirrorHeight.axisCoordSeam_eq_linkSeam_mul_axisLevelGauge`), and both this gauge and the gauge
of the translation are constant signs on the slabs. Cauchy–Schwarz at the link mirror (for a
background trivial on the cut links) and the translation invariance of slab-local products give
the one-direction chessboard estimate `‖Z(∏_z T^{-z} Y_z)‖^{2N} ≤ ∏_z ‖Z(Fold Y_z)‖` without
transfer operators (`AffineSignedPerm.norm_chamberFunctional_prod_pow_le_prod_slabFold_axisLink`),
and on the diagonal torus `D(a, b, 2m)` with the antiperiodic background the estimate in the
direction `x₂` at link planes
(`AbelianGauge.norm_chamberFunctional_diagTorus_prod_pow_le_prod_slabFold_axisLink`): the cells of
[LP1] §8.3, whose `x₃` walls are at half-integers (`c₃ ∈ ℤ + ½`).

## Main results

* `AffineSignedPerm.norm_chamberFunctional_axisLinkReflectAut_mul_sq_le`.
* `AffineSignedPerm.norm_chamberFunctional_prod_pow_le_prod_slabFold_axisLink`.
* `AbelianGauge.norm_chamberFunctional_diagTorus_prod_pow_le_prod_slabFold_axisLink`.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), Proposition `thm:slab-chessboard`, `eq:slab-chessboard-rectangular` (the direction `x₃`
  of `D(a, b, c)` at link planes), §8.3 (`c₃ ∈ ℤ + ½`).
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCochain CubicalCell Matrix ExteriorAlgebra AffineSignedPerm
open MeasureTheory.GibbsMeasure (slabPlace slabFold torusPosFinset mem_torusPosFinset
  slabPlace_sub_one norm_pow_prod_le_prod_slabFold)

/-! ### The coordinate seam at the link mirror -/

namespace AffineSignedPerm.MirrorHeight

open LatticeGauge

variable {n : ℕ} {Γ : AddSubgroup (Fin (n + 1) → ℤ)} {μ : Fin (n + 1)} {m : ℕ} [NeZero m]
  (hneg : Γ.map (axisNeg μ).toAddMonoidHom = Γ) (hdvd : ∀ γ ∈ Γ, ((2 * m : ℕ) : ℤ) ∣ γ μ)
  (hmem : ((2 * m : ℕ) : ℤ) • (Pi.single μ 1 : Fin (n + 1) → ℤ) ∈ Γ)

open Classical in
@[simp]
theorem axisLinkOf_period : (axisLinkOf μ hneg hdvd hmem).period = 2 * m :=
  rfl

open Classical in
@[simp]
theorem axisLinkOf_normal : (axisLinkOf μ hneg hdvd hmem).normal = Pi.single μ 1 :=
  rfl

open Classical in
@[simp]
theorem val_axisLinkOf_height (x : (Fin (n + 1) → ℤ) ⧸ Γ) :
    ((axisLinkOf μ hneg hdvd hmem).height x).val = 2 * (axisCoord μ hdvd x).val + 1 :=
  ZMod.val_two_mul_val_add_one _

open Classical in
/-- The seam of the link mirror: `-1` on the `μ`-links starting at `x_μ = m - 1`. -/
theorem axisLinkOf_seam_linkEquiv (x : (Fin (n + 1) → ℤ) ⧸ Γ) (ν : Fin (n + 1)) :
    (axisLinkOf μ hneg hdvd hmem).seam (linkEquiv (x, ν)) =
      if ν = μ ∧ (axisCoord μ hdvd x).val + 1 = m then -1 else 1 := by
  have hs : (linkEquiv (x, ν) : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) 1).site =
      x := rfl
  have hx := (axisCoord μ hdvd x).val_lt
  have hh := val_axisLinkOf_height hneg hdvd hmem x
  rw [seam]
  simp only [Equiv.symm_apply_apply, hs, hh]
  simp only [axisLinkOf_period, axisLinkOf_normal, dotProduct_single_one_self, Int.ediv_one]
  push_cast
  rcases eq_or_ne ν μ with rfl | hν
  · simp only [Pi.single_eq_same, true_and]
    split_ifs <;> first | rfl | omega
  · simp only [Pi.single_eq_of_ne hν, hν, false_and, ↓reduceIte, mul_zero, add_zero]
    split_ifs <;> first | rfl | omega

open Classical in
/-- The gauge of the link mirror is trivial: no site is at height `2m`. -/
theorem axisLinkOf_gauge (x : ((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))) :
    (axisLinkOf μ hneg hdvd hmem).gauge x = 1 := by
  rw [MirrorHeight.gauge]
  refine ite_eq_right fun hx ↦ ?_
  have h1 := hx.1
  rw [val_axisLinkOf_height, axisLinkOf_period] at h1
  omega

end AffineSignedPerm.MirrorHeight

/-! ### The slabs between coordinate link planes -/

namespace LatticeGauge

variable {n : ℕ} {Γ : AddSubgroup (Fin (n + 1) → ℤ)} {μ : Fin (n + 1)} {m : ℕ}
  (hdvd : ∀ γ ∈ Γ, ((2 * m : ℕ) : ℤ) ∣ γ μ)

/-- **The chamber sites of the coordinate link slab `j`**: at the coordinates `j h + i`,
`0 ≤ i < h`, of `x_μ mod 2m`, between the link planes `j h - 1/2` and `(j + 1) h - 1/2`. -/
def axisLinkSlabSites (h j : ℕ) : Set (((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))) :=
  {x | ∃ i : ℕ, i + 1 ≤ h ∧ axisCoord μ hdvd x.1 = ((j * h + i : ℕ) : ZMod (2 * m))}

/-- **The cells of the coordinate link slab `j`**: all their vertices are at coordinates in
`[j h, (j + 1) h - 1]`; the vertex coordinates of a cell at `x` are `x_μ` and
`x_μ + [μ ∈ dirs]`. -/
def axisLinkSlabCells (h j : ℕ) {k : ℕ} :
    Set (CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) k) :=
  open Classical in
  {c | ∃ i : ℕ, i + (if μ ∈ (c.dirs : Finset (Fin (n + 1))) then 1 else 0) + 1 ≤ h ∧
    axisCoord μ hdvd c.site = ((j * h + i : ℕ) : ZMod (2 * m))}

/-- **The translation moves the link slab `j` to the link slab `j + k`** (sites). -/
theorem mem_axisLinkSlabSites_of_shift {g : ℕ} (k j : ℕ)
    {x : ((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))}
    (hx : (siteShift (((k • axisStep μ g : Fin (n + 1) → ℤ) :
      (Fin (n + 1) → ℤ) ⧸ Γ))).symm x ∈ axisLinkSlabSites hdvd g j) :
    x ∈ axisLinkSlabSites hdvd g (j + k) := by
  obtain ⟨i, hih, hx⟩ := hx
  refine ⟨i, hih, ?_⟩
  have h := axisCoord_sub_axisStep hdvd g k x.1
  change axisCoord μ hdvd (x.1 + -_) = _ at hx
  rw [← sub_eq_add_neg, h, sub_eq_iff_eq_add] at hx
  rw [hx]
  push_cast
  ring

/-- **The translation moves the link slab `j` to the link slab `j + k`** (cells). -/
theorem mem_axisLinkSlabCells_of_shift {g : ℕ} (k j : ℕ) {l : ℕ}
    {c : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) l}
    (hc : c ∈ AffineSignedPerm.shiftCells (((k • axisStep μ g :
      Fin (n + 1) → ℤ) : (Fin (n + 1) → ℤ) ⧸ Γ)) (axisLinkSlabCells hdvd g j)) :
    c ∈ axisLinkSlabCells hdvd g (j + k) := by
  obtain ⟨i, hih, hc⟩ := hc
  refine ⟨i, hih, ?_⟩
  have h := axisCoord_sub_axisStep hdvd g k c.site
  rw [h, sub_eq_iff_eq_add] at hc
  rw [hc]
  push_cast
  ring

theorem mem_axisLinkSlabSites_of_add {h N : ℕ} (hm : m = N * h) {j : ℕ}
    {x : ((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))}
    (hx : x ∈ axisLinkSlabSites hdvd h (j + 2 * N)) : x ∈ axisLinkSlabSites hdvd h j := by
  obtain ⟨i, hih, hx⟩ := hx
  refine ⟨i, hih, ?_⟩
  rw [hx, show (j + 2 * N) * h + i = (j * h + i) + 2 * m by rw [hm]; ring, Nat.cast_add,
    ZMod.natCast_self, add_zero]

theorem mem_axisLinkSlabCells_of_add {h N : ℕ} (hm : m = N * h) {j l : ℕ}
    {c : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) l}
    (hc : c ∈ axisLinkSlabCells hdvd h (j + 2 * N)) : c ∈ axisLinkSlabCells hdvd h j := by
  obtain ⟨i, hih, hc⟩ := hc
  refine ⟨i, hih, ?_⟩
  rw [hc, show (j + 2 * N) * h + i = (j * h + i) + 2 * m by rw [hm]; ring, Nat.cast_add,
    ZMod.natCast_self, add_zero]

/-- **The link seam gauge is `-1` on the link slabs below `m`.** -/
theorem axisLevelGauge_linkSeam_of_lt {h N : ℕ} (hm : m = N * h) {j : ℕ} (hj : j + 1 ≤ N)
    {x : ((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))}
    (hx : x ∈ axisLinkSlabSites hdvd h j) :
    axisLevelGauge hdvd (fun z : ZMod (2 * m) ↦ if z.val < m then (-1 : Circle) else 1) x.1 =
      -1 := by
  obtain ⟨i, hih, hx⟩ := hx
  rw [axisLevelGauge, hx, val_slabLevel hm (by omega) (by omega)]
  exact ite_eq_left (slab_lt_of_lt hm hj (by omega))

/-- **The link seam gauge is `1` on the link slabs above `m`.** -/
theorem axisLevelGauge_linkSeam_of_ge {h N : ℕ} (hm : m = N * h) {j : ℕ} (hj : N ≤ j)
    (hj' : j + 1 ≤ 2 * N) {x : ((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))}
    (hx : x ∈ axisLinkSlabSites hdvd h j) :
    axisLevelGauge hdvd (fun z : ZMod (2 * m) ↦ if z.val < m then (-1 : Circle) else 1) x.1 =
      1 := by
  obtain ⟨i, hih, hx⟩ := hx
  rw [axisLevelGauge, hx, val_slabLevel hm hj' (by omega)]
  have h1 : N * h ≤ j * h := Nat.mul_le_mul_right h hj
  exact ite_eq_right (by omega)

/-- **The translation gauge is a constant sign on each link slab.** -/
theorem axisLevelGauge_shift_eq_link {g N : ℕ} (hm : m = N * g) {j : ℕ} (hj : j + 1 ≤ 2 * N)
    {x : ((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))}
    (hx : x ∈ axisLinkSlabSites hdvd g j) :
    axisLevelGauge hdvd (fun z : ZMod (2 * m) ↦
      if 2 * m ≤ z.val + g then (-1 : Circle) else 1) x.1 =
      if j + 1 = 2 * N then -1 else 1 := by
  obtain ⟨i, hih, hx⟩ := hx
  rw [axisLevelGauge, hx, val_slabLevel hm hj (by omega)]
  have h1 : (j + 1) * g ≤ 2 * N * g := Nat.mul_le_mul_right _ hj
  have h2 : 2 * m = 2 * N * g := by rw [hm, mul_assoc]
  by_cases hjN : j + 1 = 2 * N
  · rw [ite_eq_left hjN, ite_eq_left]
    rw [h2, ← hjN, Nat.succ_mul]
    omega
  · rw [ite_eq_right hjN, ite_eq_right]
    have h3 : (j + 2) * g ≤ 2 * N * g := Nat.mul_le_mul_right _ (by omega)
    rw [show j + 2 = j + 1 + 1 from rfl, Nat.succ_mul, Nat.succ_mul] at h3
    omega

end LatticeGauge

/-! ### The link slabs at the link mirror -/

namespace AffineSignedPerm.MirrorHeight

open LatticeGauge

variable {n : ℕ} {Γ : AddSubgroup (Fin (n + 1) → ℤ)} {μ : Fin (n + 1)} {m : ℕ} [NeZero m]
  (hneg : Γ.map (axisNeg μ).toAddMonoidHom = Γ) (hdvd : ∀ γ ∈ Γ, ((2 * m : ℕ) : ℤ) ∣ γ μ)
  (hmem : ((2 * m : ℕ) : ℤ) • (Pi.single μ 1 : Fin (n + 1) → ℤ) ∈ Γ)

open Classical in
/-- **The coordinate seam is the seam of the link mirror times a level gauge**: the gauge `-1` on
the coordinates `0, …, m - 1`. -/
theorem axisCoordSeam_eq_linkSeam_mul_axisLevelGauge :
    axisCoordSeam μ hdvd = (axisLinkOf μ hneg hdvd hmem).seam *
      gaugeLinkField (QuotientAddGroup.mk' Γ)
        (axisLevelGauge hdvd fun z ↦ if z.val < m then -1 else 1) := by
  have hm : m < 2 * m := by have := NeZero.pos m; omega
  have : NeZero (2 * m) := ⟨by omega⟩
  have key : ∀ z : ZMod (2 * m), (if z = -1 then (-1 : Circle) else 1) =
      (if z.val + 1 = m then -1 else 1) *
        ((if z.val < m then (-1 : Circle) else 1)⁻¹ * if (z + 1).val < m then -1 else 1) := by
    intro z
    have hz := z.val_lt
    have h1 : z = -1 ↔ z.val + 1 = 2 * m := by
      rw [eq_neg_iff_add_eq_zero, ← ZMod.val_eq_zero, ZMod.val_add_one_eq_ite]
      split_ifs with h <;> simp [h]
    simp only [h1, ZMod.val_add_one_eq_ite]
    split_ifs <;> first | omega | simp
  funext l
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective l
  rw [Pi.mul_apply, gaugeLinkField_axisLevelGauge_linkEquiv, axisCoordSeam_linkEquiv,
    axisLinkOf_seam_linkEquiv]
  rcases eq_or_ne ν μ with rfl | hν
  · simp only [true_and, ite_true]
    exact key _
  · simp only [hν, false_and, ite_false, add_zero, inv_mul_cancel, one_mul]

open Classical in
/-- **The link reflection moves the link slab `j` to the slab `2N - 1 - j`** (sites). -/
theorem mem_axisLinkSlabSites_of_reflect {h N : ℕ} (hm : m = N * h) {j : ℕ}
    (hj : j + 1 ≤ 2 * N) {x : ((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))}
    (hx : chamberReflect (axisLinkOf μ hneg hdvd hmem).photon.toLatticeReflection x ∈
      axisLinkSlabSites hdvd h j) :
    x ∈ axisLinkSlabSites hdvd h (2 * N - 1 - j) := by
  obtain ⟨i, hih, hx⟩ := hx
  refine ⟨h - 1 - i, by omega, ?_⟩
  change axisCoord μ hdvd (axisLinkRefl μ hneg x.1) = _ at hx
  rw [axisCoord_axisLinkRefl] at hx
  have h1 : (2 * N - 1 - j) * h + j * h + h = 2 * N * h := by
    rw [← Nat.add_mul, ← Nat.succ_mul]
    congr 1
    omega
  have h2 : (2 * N - 1 - j) * h + (h - 1 - i) + (j * h + i + 1) = 2 * m := by
    rw [hm, ← mul_assoc]
    generalize (2 * N - 1 - j) * h = A at h1 ⊢
    generalize j * h = B at h1 ⊢
    generalize 2 * N * h = C at h1 ⊢
    omega
  have h3 : (((2 * N - 1 - j) * h + (h - 1 - i) : ℕ) : ZMod (2 * m)) +
      ((j * h + i : ℕ) : ZMod (2 * m)) + 1 = 0 := by
    rw [show (((2 * N - 1 - j) * h + (h - 1 - i) : ℕ) : ZMod (2 * m)) +
        ((j * h + i : ℕ) : ZMod (2 * m)) + 1 =
        (((2 * N - 1 - j) * h + (h - 1 - i) + (j * h + i + 1) : ℕ) : ZMod (2 * m)) by
      push_cast; ring, h2, ZMod.natCast_self]
  linear_combination -hx - h3

open Classical in
/-- **The link reflection moves the link slab `j` to the slab `2N - 1 - j`** (cells). -/
theorem mem_axisLinkSlabCells_of_reflect {h N : ℕ} (hm : m = N * h) {j : ℕ}
    (hj : j + 1 ≤ 2 * N) {l : ℕ} {c : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) l}
    (hc : (axisLinkOf μ hneg hdvd hmem).photon.toLatticeReflection.cellMap c ∈
      axisLinkSlabCells hdvd h j) :
    c ∈ axisLinkSlabCells hdvd h (2 * N - 1 - j) := by
  obtain ⟨i, hih, hc⟩ := hc
  have hcm : (axisLinkOf μ hneg hdvd hmem).photon.toLatticeReflection.cellMap c =
      ⟨if μ ∈ (c.dirs : Finset (Fin (n + 1)))
        then axisLinkRefl μ hneg c.site -
          ((Pi.single μ 1 : Fin (n + 1) → ℤ) : (Fin (n + 1) → ℤ) ⧸ Γ)
        else axisLinkRefl μ hneg c.site, c.dirs⟩ :=
    LatticeReflection.axisLink_cellMap hneg c
  set t : ℕ := if μ ∈ (c.dirs : Finset (Fin (n + 1))) then 1 else 0 with ht
  have hsite : axisCoord μ hdvd ((axisLinkOf μ hneg hdvd hmem).photon.toLatticeReflection.cellMap
      c).site = -1 - axisCoord μ hdvd c.site - (t : ZMod (2 * m)) := by
    rw [hcm]
    by_cases hμ : μ ∈ (c.dirs : Finset (Fin (n + 1)))
    · simp only [hμ, ite_true, ht]
      rw [axisCoord_sub_single, ite_eq_left rfl, axisCoord_axisLinkRefl, Nat.cast_one]
    · simp only [hμ, ite_false, ht]
      rw [axisCoord_axisLinkRefl, Nat.cast_zero, sub_zero]
  have hdirs : ((axisLinkOf μ hneg hdvd hmem).photon.toLatticeReflection.cellMap c).dirs =
      c.dirs := by
    rw [hcm]
  rw [hdirs] at hih
  rw [hsite] at hc
  refine ⟨h - 1 - i - t, by omega, ?_⟩
  have h1 : (2 * N - 1 - j) * h + j * h + h = 2 * N * h := by
    rw [← Nat.add_mul, ← Nat.succ_mul]
    congr 1
    omega
  have h2 : (2 * N - 1 - j) * h + (h - 1 - i - t) + (j * h + i + t + 1) = 2 * m := by
    rw [hm, ← mul_assoc]
    generalize (2 * N - 1 - j) * h = A at h1 ⊢
    generalize j * h = B at h1 ⊢
    generalize 2 * N * h = C at h1 ⊢
    omega
  have h3 : (((2 * N - 1 - j) * h + (h - 1 - i - t) : ℕ) : ZMod (2 * m)) +
      ((j * h + i : ℕ) : ZMod (2 * m)) + (t : ZMod (2 * m)) + 1 = 0 := by
    rw [show (((2 * N - 1 - j) * h + (h - 1 - i - t) : ℕ) : ZMod (2 * m)) +
        ((j * h + i : ℕ) : ZMod (2 * m)) + (t : ZMod (2 * m)) + 1 =
        (((2 * N - 1 - j) * h + (h - 1 - i - t) + (j * h + i + t + 1) : ℕ) : ZMod (2 * m)) by
      push_cast; ring, h2, ZMod.natCast_self]
  linear_combination -hc - h3

open Classical in
/-- **The link slabs `0, …, N - 1` are upper chamber sites** of the link mirror. -/
theorem mem_upper_of_mem_axisLinkSlabSites {h N : ℕ} (hm : m = N * h) {j : ℕ} (hj : j + 1 ≤ N)
    {x : ((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))}
    (hx : x ∈ axisLinkSlabSites hdvd h j) :
    x ∈ (axisLinkOf μ hneg hdvd hmem).upper := by
  obtain ⟨i, hih, hx⟩ := hx
  left
  rw [val_axisLinkOf_height, axisLinkOf_period, hx, val_slabLevel hm (by omega) (by omega)]
  have := slab_lt_of_lt hm hj (i := i) (by omega)
  omega

open Classical in
/-- **The cells of the link slabs `0, …, N - 1` are upper cells** of the link mirror. -/
theorem mem_upper_of_mem_axisLinkSlabCells {h N : ℕ} (hm : m = N * h) {j : ℕ}
    (hj : j + 1 ≤ N) {l : ℕ} {c : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) l}
    (hc : c ∈ axisLinkSlabCells hdvd h j) :
    c ∈ (axisLinkOf μ hneg hdvd hmem).photon.upper l ∪
      (axisLinkOf μ hneg hdvd hmem).photon.toLatticeReflection.boundary l := by
  obtain ⟨i, hih, hc⟩ := hc
  left
  change c ∈ axisLinkUpperCells hdvd l
  have : NeZero (2 * m) := ⟨by have := NeZero.pos m; omega⟩
  have hv : (axisCoord μ hdvd c.site).val = j * h + i := by
    rw [hc, val_slabLevel hm (by omega) (by omega)]
  have hlt := slab_lt_of_lt hm hj (i := i) (by omega)
  refine ⟨by rw [hv]; exact hlt, fun hμ ↦ ?_⟩
  rw [ZMod.val_add_one_eq_ite, hv]
  simp only [hμ, ite_true] at hih
  have := slab_lt_of_lt hm hj (i := i + 1) (by omega)
  split_ifs <;> omega

end AffineSignedPerm.MirrorHeight

/-! ### Link-slab-local insertions and the chessboard estimate -/

namespace AffineSignedPerm

open LatticeGauge AbelianGauge MirrorHeight

section AxisLinkChessboard

variable {n : ℕ} {Γ : AddSubgroup (Fin (n + 1) → ℤ)} [Fintype ((Fin (n + 1) → ℤ) ⧸ Γ)]
  {μ : Fin (n + 1)} {m : ℕ} [NeZero m]
  (hneg : Γ.map (axisNeg μ).toAddMonoidHom = Γ) (hdvd : ∀ γ ∈ Γ, ((2 * m : ℕ) : ℤ) ∣ γ μ)
  (hmem : ((2 * m : ℕ) : ℤ) • (Pi.single μ 1 : Fin (n + 1) → ℤ) ∈ Γ)
  {s : Type*} [Fintype s] [DecidableEq s]
  [LinearOrder ((((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))) × s)] {r : ℝ}
  {γ : Fin (n + 1) → Matrix s s ℂ} (hγ : ∀ ν, (γ ν).IsHermitian)
  (hγγ : ∀ ν ρ, γ ν * γ ρ + γ ρ * γ ν = if ν = ρ then 2 else 0)

variable (s r) in
open Classical in
/-- **An insertion local in the coordinate link slab `j`**: its cells and its chamber sites are
in the slab. -/
def AxisLinkSlabLocal (h j : ℕ) (G : ConfigEven s (QuotientAddGroup.mk' Γ) r) : Prop :=
  IsLocalIns (axisLinkSlabCells hdvd h j) (axisLinkSlabCells hdvd h j)
    (axisLinkSlabSites hdvd h j) G

omit [NeZero m] [DecidableEq s] in
open Classical in
theorem AxisLinkSlabLocal.shiftAut {g j : ℕ} {G : ConfigEven s (QuotientAddGroup.mk' Γ) r}
    (hG : AxisLinkSlabLocal hdvd s r g j G) (k : ℕ) :
    AxisLinkSlabLocal hdvd s r g (j + k)
      (shiftAut (k • QuotientAddGroup.mk' Γ (axisStep μ g)) G) := by
  have ha : k • QuotientAddGroup.mk' Γ (axisStep μ g) =
      (((k • axisStep μ g : Fin (n + 1) → ℤ)) : (Fin (n + 1) → ℤ) ⧸ Γ) :=
    (map_nsmul (QuotientAddGroup.mk' Γ) k _).symm
  have h := IsLocalIns.shiftAut hG (k • QuotientAddGroup.mk' Γ (axisStep μ g))
  rw [ha] at h ⊢
  exact h.mono (fun c hc ↦ mem_axisLinkSlabCells_of_shift hdvd k j hc)
    (fun c hc ↦ mem_axisLinkSlabCells_of_shift hdvd k j hc)
    (fun x hx ↦ mem_axisLinkSlabSites_of_shift hdvd k j hx)

omit [NeZero m] [DecidableEq s] in
open Classical in
theorem AxisLinkSlabLocal.of_add {h N : ℕ} (hm : m = N * h) {j : ℕ}
    {G : ConfigEven s (QuotientAddGroup.mk' Γ) r}
    (hG : AxisLinkSlabLocal hdvd s r h (j + 2 * N) G) :
    AxisLinkSlabLocal hdvd s r h j G :=
  IsLocalIns.mono (fun _ hc ↦ mem_axisLinkSlabCells_of_add hdvd hm hc)
    (fun _ hc ↦ mem_axisLinkSlabCells_of_add hdvd hm hc)
    (fun _ hx ↦ mem_axisLinkSlabSites_of_add hdvd hm hx) hG

open Classical in
/-- **The reflection of the insertions in the coordinate link mirror `x_μ = -1/2`.** -/
abbrev axisLinkReflectAut : @MulAut (ConfigEven s (QuotientAddGroup.mk' Γ) r)
    (@MulOne.toMul _ (@MulOneClass.toMulOne _ (@Monoid.toMulOneClass _
      (@CommMonoid.toMonoid _ inferInstance)))) :=
  (axisLinkOf μ hneg hdvd hmem).toChamberSplit.refl.reflectAut
    (axisLinkOf μ hneg hdvd hmem).toChamberSplit.normal_dvd (r := r) hγ hγγ

open Classical in
/-- **The reflection of an insertion of the link slab `0` is local in the link slab
`2N - 1`.** -/
theorem AxisLinkSlabLocal.axisLinkReflectAut {h N : ℕ} (hm : m = N * h) (hN : 0 < N)
    {G : ConfigEven s (QuotientAddGroup.mk' Γ) r} (hG : AxisLinkSlabLocal hdvd s r h 0 G) :
    AxisLinkSlabLocal hdvd s r h (2 * N - 1)
      (axisLinkReflectAut hneg hdvd hmem hγ hγγ G) := by
  have h := IsLocalIns.reflectAut (axisLinkOf μ hneg hdvd hmem).toChamberSplit.refl
    (axisLinkOf μ hneg hdvd hmem).toChamberSplit.normal_dvd hγ hγγ hG
  have e : 2 * N - 1 = 2 * N - 1 - 0 := rfl
  rw [e]
  exact h.mono (fun c hc ↦ mem_axisLinkSlabCells_of_reflect hneg hdvd hmem hm (by omega) hc)
    (fun c hc ↦ mem_axisLinkSlabCells_of_reflect hneg hdvd hmem hm (by omega) hc)
    (fun x hx ↦ mem_axisLinkSlabSites_of_reflect hneg hdvd hmem hm (by omega) hx)

open Classical in
/-- **The placed letters are local in their link slab.** -/
theorem axisLinkSlabLocal_slabPlace {g N : ℕ} (hm : m = N * g) (hN : 0 < N)
    [NeZero N] {Y : ZMod (2 * N) → ConfigEven s (QuotientAddGroup.mk' Γ) r}
    (hY : ∀ j, AxisLinkSlabLocal hdvd s r g 0 (Y j)) (z : ZMod (2 * N))
    (a : ZMod (2 * N) × Bool) :
    AxisLinkSlabLocal hdvd s r g z.val (slabPlace (𝒜 := ConfigEven s (QuotientAddGroup.mk' Γ) r)
      (axisShiftAut (s := s) (r := r) μ g) (axisLinkReflectAut hneg hdvd hmem hγ hγγ) Y z a) := by
  obtain ⟨j, b⟩ := a
  cases b
  · simp only [slabPlace, Bool.false_eq_true, ite_false, axisShiftAut_inv_pow]
    have h := (hY j).shiftAut hdvd z.val
    rw [zero_add] at h
    exact h
  · simp only [slabPlace, ite_true, axisShiftAut_inv_pow]
    have h := ((hY j).axisLinkReflectAut hneg hdvd hmem hγ hγγ hm hN).shiftAut hdvd (z.val + 1)
    rw [show 2 * N - 1 + (z.val + 1) = z.val + 2 * N by omega] at h
    exact h.of_add hdvd hm

omit [NeZero m] in
open Classical in
/-- **The translation by one link slab leaves the functional of link-slab-local products
invariant.** -/
theorem chamberFunctional_axisShift_prod_link {g N : ℕ} (hm : m = N * g) (hg : g < 2 * m)
    {τ₀ : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) 1 → Circle}
    (hτ₀T : pullbackLinkField (p := QuotientAddGroup.mk' Γ) (p' := QuotientAddGroup.mk' Γ)
      (LatticeIsometry.translate _ (QuotientAddGroup.mk' Γ (axisStep μ g))) τ₀ = τ₀)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (hr : 0 < r) {ι : Type*} (t : Finset ι)
    (y : ι → ConfigEven s (QuotientAddGroup.mk' Γ) r)
    (hy : ∀ i ∈ t, ∃ j, j + 1 ≤ 2 * N ∧ AxisLinkSlabLocal hdvd s r g j (y i)) :
    chamberFunctional (QuotientAddGroup.mk' Γ) γ w ρ M (τ₀ * axisCoordSeam μ hdvd) r
        (fun c ↦ (shiftAut (QuotientAddGroup.mk' Γ (axisStep μ g)) (∏ i ∈ t, y i) c : _)) =
      chamberFunctional (QuotientAddGroup.mk' Γ) γ w ρ M (τ₀ * axisCoordSeam μ hdvd) r
        (fun c ↦ ((∏ i ∈ t, y i) c : _)) := by
  rw [chamberFunctional_shiftAut γ w ρ M _ hr, pullbackLinkField_mul, hτ₀T,
    show QuotientAddGroup.mk' Γ (axisStep μ g) =
      ((((g : ℤ) • Pi.single μ 1) : Fin (n + 1) → ℤ) : (Fin (n + 1) → ℤ) ⧸ Γ) from rfl,
    pullbackLinkField_axisTranslate_axisCoordSeam hdvd hg, ← mul_assoc,
    chamberFunctional_mul_gaugeLinkField]
  congr 1
  funext c
  rw [Finset.prod_apply]
  refine Finset.prod_induction (fun i ↦ y i c) (fun x ↦ ExteriorAlgebra.map
    (gaugeSubst (s := s) fun z ↦ (axisLevelGauge hdvd (fun l : ZMod (2 * m) ↦
      if 2 * m ≤ l.val + g then (-1 : Circle) else 1) z.1)⁻¹)
      (x : ExteriorAlgebra ℂ ((((((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))) × s) ×ₗ
        Fin 2) → ℂ)) = x) (fun a b ha hb ↦ ?_) ?_ (fun i hi ↦ ?_)
  · change ExteriorAlgebra.map _ (a.1 * b.1) = a.1 * b.1
    rw [map_mul, ha, hb]
  · exact map_one _
  obtain ⟨j, hj, Φ, hΦ, -, hs, he, -⟩ := hy i hi
  rw [hΦ]
  refine map_gaugeSubst_eq_self_of_mem_even (ε := (if j + 1 = 2 * N then -1 else 1)⁻¹)
    (by split_ifs <;> simp) (fun a ha ↦ ?_) (hs _) (he _)
  rw [axisLevelGauge_shift_eq_link hdvd hm hj ha]

open Classical in
/-- **Cauchy–Schwarz at the coordinate link mirror `x_μ = -1/2` on the upper link slabs**, for a
background `τ₀` invariant under the reflection and trivial on the cut links. -/
theorem norm_chamberFunctional_axisLinkReflectAut_mul_sq_le {h N : ℕ} (hm : m = N * h)
    {w : Fin (n + 2) → ℝ} {ρ : ℝ} (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (M : ℝ)
    {τ₀ : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) 1 → Circle}
    (hτ₀ : reflectLinkField (axisLinkOf μ hneg hdvd hmem).photon.toLatticeReflection τ₀ = τ₀)
    (hτ₀cut : ∀ b ∈ (axisLinkOf μ hneg hdvd hmem).photon.toLatticeReflection.cut 1, τ₀ b = 1)
    (hr : 0 < r) {x y : ConfigEven s (QuotientAddGroup.mk' Γ) r}
    (hx : IsLocalIns {c | ∃ j, j + 1 ≤ N ∧ c ∈ axisLinkSlabCells hdvd h j}
      {c | ∃ j, j + 1 ≤ N ∧ c ∈ axisLinkSlabCells hdvd h j}
      {u | ∃ j, j + 1 ≤ N ∧ u ∈ axisLinkSlabSites hdvd h j} x)
    (hy : IsLocalIns {c | ∃ j, j + 1 ≤ N ∧ c ∈ axisLinkSlabCells hdvd h j}
      {c | ∃ j, j + 1 ≤ N ∧ c ∈ axisLinkSlabCells hdvd h j}
      {u | ∃ j, j + 1 ≤ N ∧ u ∈ axisLinkSlabSites hdvd h j} y) :
    ‖chamberFunctional (QuotientAddGroup.mk' Γ) γ w ρ M (τ₀ * axisCoordSeam μ hdvd) r
        (fun c ↦ ((axisLinkReflectAut hneg hdvd hmem hγ hγγ y * x) c : _))‖ ^ 2 ≤
      ‖chamberFunctional (QuotientAddGroup.mk' Γ) γ w ρ M (τ₀ * axisCoordSeam μ hdvd) r
        (fun c ↦ ((axisLinkReflectAut hneg hdvd hmem hγ hγγ x * x) c : _))‖ *
      ‖chamberFunctional (QuotientAddGroup.mk' Γ) γ w ρ M (τ₀ * axisCoordSeam μ hdvd) r
        (fun c ↦ ((axisLinkReflectAut hneg hdvd hmem hγ hγγ y * y) c : _))‖ := by
  have hseam : τ₀ * axisCoordSeam μ hdvd =
      τ₀ * (axisLinkOf μ hneg hdvd hmem).toChamberMirror.seam *
        gaugeLinkField (QuotientAddGroup.mk' Γ) (axisLevelGauge hdvd fun z : ZMod (2 * m) ↦
          if z.val < m then (-1 : Circle) else 1) := by
    rw [axisCoordSeam_eq_linkSeam_mul_axisLevelGauge hneg hdvd hmem, ← mul_assoc]
    rfl
  rw [hseam]
  refine (axisLinkOf μ hneg hdvd hmem).toChamberMirror
    |>.norm_chamberFunctional_reflectAut_mul_sq_le hγ hγγ hw hρ M hτ₀ hτ₀cut hr _
      (fun c hc ↦ ?_) (fun c hc ↦ ?_) (fun u hu ↦ ?_) (ε₁ := (-1)⁻¹) (by simp) (fun u hu ↦ ?_)
      (ε₂ := 1⁻¹) (by simp) (fun u hu ↦ ?_) (mul_one 1) (fun u _ ↦ ?_) (mul_one 1)
      (fun u _ ↦ ?_) hx hy
  · obtain ⟨j, hj, hc⟩ := hc
    exact mem_upper_of_mem_axisLinkSlabCells hneg hdvd hmem hm hj hc
  · obtain ⟨j, hj, hc⟩ := hc
    exact mem_upper_of_mem_axisLinkSlabCells hneg hdvd hmem hm hj hc
  · obtain ⟨j, hj, hu⟩ := hu
    exact mem_upper_of_mem_axisLinkSlabSites hneg hdvd hmem hm hj hu
  · obtain ⟨j, hj, hu⟩ := hu
    rw [axisLevelGauge_linkSeam_of_lt hdvd hm hj hu]
  · obtain ⟨j, hj, hu⟩ := hu
    rw [axisLevelGauge_linkSeam_of_ge hdvd hm (j := 2 * N - 1 - j) (by omega) (by omega)
      (mem_axisLinkSlabSites_of_reflect hneg hdvd hmem hm (by omega) hu)]
  · exact axisLinkOf_gauge hneg hdvd hmem u
  · exact axisLinkOf_gauge hneg hdvd hmem u

omit [Fintype ((Fin (n + 1) → ℤ) ⧸ Γ)] [Fintype s] [DecidableEq s]
  [LinearOrder ((((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))) × s)] in
open Classical in
/-- The reflection in the link mirror reverses the coordinate step. -/
theorem signedPerm_axisLinkOf_smul_axisStep (g : ℕ) :
    (axisLinkOf μ hneg hdvd hmem).toChamberSplit.refl.signedPerm • axisStep μ g =
      -axisStep μ g := by
  have hself (v : Fin (n + 1) → ℤ) (hv : v ⬝ᵥ v ∣ 2) : SignedPerm.reflection v hv • v = -v := by
    rw [SignedPerm.reflection_smul (R := ℤ)]
    simp only [Int.cast_id, Int.ediv_mul_cancel hv]
    rw [two_smul]
    abel
  have hn : (axisLinkOf μ hneg hdvd hmem).toChamberSplit.normal = Pi.single μ 1 := rfl
  rw [axisStep, smul_comm, (axisLinkOf μ hneg hdvd hmem).toChamberSplit.signedPerm_eq, ← hn,
    hself, smul_neg]

omit [LinearOrder ((((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))) × s)] in
open Classical in
/-- **The link reflection inverts the translation by one slab**: `Θ T Θ = T⁻¹`. -/
theorem axisLinkReflectAut_mul_axisShiftAut_mul_axisLinkReflectAut (g : ℕ) :
    axisLinkReflectAut hneg hdvd hmem hγ hγγ * axisShiftAut (s := s) (r := r) μ g *
      axisLinkReflectAut hneg hdvd hmem hγ hγγ = (axisShiftAut (s := s) (r := r) μ g)⁻¹ := by
  have h0 : QuotientAddGroup.mk' Γ (-axisStep μ g) + QuotientAddGroup.mk' Γ (axisStep μ g) =
      0 := by
    rw [← map_add, neg_add_cancel, map_zero]
  have h1 : shiftAut (s := s) (p := QuotientAddGroup.mk' Γ) (r := r)
      (QuotientAddGroup.mk' Γ (-axisStep μ g)) *
      shiftAut (QuotientAddGroup.mk' Γ (axisStep μ g)) = 1 := by
    rw [shiftAut_mul, h0, shiftAut_zero]
  have h4 : (axisLinkOf μ hneg hdvd hmem).toChamberSplit.refl.signedPerm • (-axisStep μ g) =
      axisStep μ g := by
    rw [smul_neg, signedPerm_axisLinkOf_smul_axisStep hneg hdvd hmem, neg_neg]
  have h3 := LatticeReflection.reflectAut_mul_shiftAut_mul_reflectAut
    (axisLinkOf μ hneg hdvd hmem).toChamberSplit.refl (r := r) (s := s)
    (axisLinkOf μ hneg hdvd hmem).toChamberSplit.normal_dvd hγ hγγ (-axisStep μ g)
  -- term mode: rewriting inside the automorphisms of the insertions is slow
  exact (congrArg (fun x ↦ (axisLinkOf μ hneg hdvd hmem).toChamberSplit.refl.reflectAut
    (axisLinkOf μ hneg hdvd hmem).toChamberSplit.normal_dvd
    (r := r) hγ hγγ * x * (axisLinkOf μ hneg hdvd hmem).toChamberSplit.refl.reflectAut
      (axisLinkOf μ hneg hdvd hmem).toChamberSplit.normal_dvd
      (r := r) hγ hγγ) (eq_inv_of_mul_eq_one_left h1).symm).trans
        ((h3.trans (congrArg (shiftAut (s := s) (p := QuotientAddGroup.mk' Γ) (r := r))
          (congrArg (QuotientAddGroup.mk' Γ) h4))).trans (inv_inv _).symm)

open Classical in
/-- **The placed letters of the upper half are local in the upper link slabs.** -/
theorem isLocalIns_prod_axisLinkSlabPlace {g N : ℕ} [NeZero N] (hm : m = N * g)
    {Y : ZMod (2 * N) → ConfigEven s (QuotientAddGroup.mk' Γ) r}
    (hY : ∀ j, AxisLinkSlabLocal hdvd s r g 0 (Y j)) (b : ZMod (2 * N) → ZMod (2 * N) × Bool) :
    IsLocalIns {c | ∃ j, j + 1 ≤ N ∧ c ∈ axisLinkSlabCells hdvd g j}
      {c | ∃ j, j + 1 ≤ N ∧ c ∈ axisLinkSlabCells hdvd g j}
      {u | ∃ j, j + 1 ≤ N ∧ u ∈ axisLinkSlabSites hdvd g j}
      (∏ z ∈ torusPosFinset N, slabPlace (𝒜 := ConfigEven s (QuotientAddGroup.mk' Γ) r)
        (axisShiftAut (s := s) (r := r) μ g)
          (axisLinkReflectAut hneg hdvd hmem hγ hγγ) Y z (b z)) := by
  refine (isLocalIns_prod (torusPosFinset N)
    (R₁ := fun z ↦ axisLinkSlabCells hdvd g z.val)
    (R₂ := fun z ↦ axisLinkSlabCells hdvd g z.val)
    (U := fun z ↦ axisLinkSlabSites hdvd g z.val)
    fun z _ ↦ axisLinkSlabLocal_slabPlace hneg hdvd hmem hγ hγγ hm (NeZero.pos N) hY z
      (b z)).mono ?_ ?_ ?_ <;>
  · intro c hc
    simp only [Set.mem_iUnion] at hc
    obtain ⟨z, hz, hc⟩ := hc
    exact ⟨z.val, Nat.succ_le_of_lt (mem_torusPosFinset.1 hz), hc⟩

open Classical in
/-- **The functional of a product of placed letters is invariant under the translation by one
link slab.** -/
theorem chamberFunctional_axisShiftAut_prod_axisLinkSlabPlace {g N : ℕ} [NeZero N]
    (hm : m = N * g) {w : Fin (n + 2) → ℝ} {ρ : ℝ} (M : ℝ)
    {τ₀ : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) 1 → Circle}
    (hτ₀T : pullbackLinkField (p := QuotientAddGroup.mk' Γ) (p' := QuotientAddGroup.mk' Γ)
      (LatticeIsometry.translate _ (QuotientAddGroup.mk' Γ (axisStep μ g))) τ₀ = τ₀)
    (hr : 0 < r) {Y : ZMod (2 * N) → ConfigEven s (QuotientAddGroup.mk' Γ) r}
    (hY : ∀ j, AxisLinkSlabLocal hdvd s r g 0 (Y j)) (α : ZMod (2 * N) → ZMod (2 * N) × Bool) :
    chamberFunctional (QuotientAddGroup.mk' Γ) γ w ρ M (τ₀ * axisCoordSeam μ hdvd) r
        (fun c ↦ (axisShiftAut (s := s) (r := r) μ g
          (∏ z, slabPlace (𝒜 := ConfigEven s (QuotientAddGroup.mk' Γ) r)
            (axisShiftAut (s := s) (r := r) μ g)
              (axisLinkReflectAut hneg hdvd hmem hγ hγγ) Y z (α z)) c : _)) =
      chamberFunctional (QuotientAddGroup.mk' Γ) γ w ρ M (τ₀ * axisCoordSeam μ hdvd) r
        (fun c ↦ ((∏ z, slabPlace (𝒜 := ConfigEven s (QuotientAddGroup.mk' Γ) r)
          (axisShiftAut (s := s) (r := r) μ g)
            (axisLinkReflectAut hneg hdvd hmem hγ hγγ) Y z (α z)) c : _)) := by
  have hN : 0 < N := NeZero.pos N
  have hg : g < 2 * m := by
    rcases Nat.eq_zero_or_pos g with h0 | h0
    · exact absurd (by rw [hm, h0, mul_zero]) (NeZero.ne m)
    · rw [hm]
      calc g < 2 * g := by omega
        _ ≤ 2 * (N * g) := by have := Nat.le_mul_of_pos_left g hN; omega
  let Zf : ConfigEven s (QuotientAddGroup.mk' Γ) r → ℂ := fun G ↦ chamberFunctional
    (QuotientAddGroup.mk' Γ) γ w ρ M (τ₀ * axisCoordSeam μ hdvd) r (fun c ↦ (G c : _))
  have hTX : (axisShiftAut (s := s) (r := r) μ g)
      (∏ z, slabPlace (𝒜 := ConfigEven s (QuotientAddGroup.mk' Γ) r)
        (axisShiftAut (s := s) (r := r) μ g)
          (axisLinkReflectAut hneg hdvd hmem hγ hγγ) Y z (α z)) =
      ∏ z, slabPlace (𝒜 := ConfigEven s (QuotientAddGroup.mk' Γ) r)
        (axisShiftAut (s := s) (r := r) μ g)
          (axisLinkReflectAut hneg hdvd hmem hγ hγγ) Y (z - 1) (α z) :=
    (map_prod _ _ _).trans (Finset.prod_congr rfl fun z _ ↦
      (slabPlace_sub_one (axisShiftAut_pow hmem hm) Y z (α z)).symm)
  -- term mode: rewriting inside the functional of the insertions is slow
  exact (congrArg Zf hTX).trans ((chamberFunctional_axisShift_prod_link hdvd hm hg hτ₀T w ρ M hr
    Finset.univ _ fun z _ ↦ ⟨(z - 1).val, Nat.succ_le_of_lt (z - 1).val_lt,
      axisLinkSlabLocal_slabPlace hneg hdvd hmem hγ hγγ hm hN hY (z - 1) (α z)⟩).symm.trans
        ((congrArg (fun G ↦ Zf (shiftAut (QuotientAddGroup.mk' Γ (axisStep μ g)) G))
          hTX.symm).trans
            (congrArg Zf (MulAut.apply_inv_self _ (shiftAut (s := s) (p := QuotientAddGroup.mk' Γ)
              (r := r) (QuotientAddGroup.mk' Γ (axisStep μ g))) _))))

open Classical in
/-- **The chessboard estimate in a coordinate direction at link planes** of a lattice with
`2m ∣ γ_μ` on `Γ`, `2m e_μ ∈ Γ`, `m = N g`, invariant under the negation of `x_μ`: for a background
`τ₀` invariant under the reflection in `x_μ = -1/2` and the translation by `g e_μ` and trivial on
the cut links, and even insertions `Y_z` local in the link slab `0 ≤ x_μ ≤ g - 1`,
`‖Z(∏_z T^{-z} Y_z)‖^{2N} ≤ ∏_z ‖Z(Fold Y_z)‖` for the functional `Z` with background
`τ₀ · axisCoordSeam`. -/
theorem norm_chamberFunctional_prod_pow_le_prod_slabFold_axisLink {g N : ℕ} [NeZero N]
    (hm : m = N * g) {w : Fin (n + 2) → ℝ} {ρ : ℝ} (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1)
    (M : ℝ) {τ₀ : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) 1 → Circle}
    (hτ₀ : reflectLinkField (axisLinkOf μ hneg hdvd hmem).photon.toLatticeReflection τ₀ = τ₀)
    (hτ₀cut : ∀ b ∈ (axisLinkOf μ hneg hdvd hmem).photon.toLatticeReflection.cut 1, τ₀ b = 1)
    (hτ₀T : pullbackLinkField (p := QuotientAddGroup.mk' Γ) (p' := QuotientAddGroup.mk' Γ)
      (LatticeIsometry.translate _ (QuotientAddGroup.mk' Γ (axisStep μ g))) τ₀ = τ₀)
    (hr : 0 < r) {Y : ZMod (2 * N) → ConfigEven s (QuotientAddGroup.mk' Γ) r}
    (hY : ∀ j, AxisLinkSlabLocal hdvd s r g 0 (Y j)) :
    ‖chamberFunctional (QuotientAddGroup.mk' Γ) γ w ρ M (τ₀ * axisCoordSeam μ hdvd) r
        (fun c ↦ ((∏ z : ZMod (2 * N),
          ((axisShiftAut (s := s) (r := r) μ g)⁻¹ ^ z.val) (Y z)) c : _))‖ ^ (2 * N) ≤
      ∏ z : ZMod (2 * N), ‖chamberFunctional (QuotientAddGroup.mk' Γ) γ w ρ M
        (τ₀ * axisCoordSeam μ hdvd) r (fun c ↦ (slabFold
          (𝒜 := ConfigEven s (QuotientAddGroup.mk' Γ) r) N
          (axisShiftAut (s := s) (r := r) μ g)
          (axisLinkReflectAut hneg hdvd hmem hγ hγγ) (Y z) c : _))‖ :=
  norm_pow_prod_le_prod_slabFold (axisShiftAut_pow hmem hm)
    ((axisLinkOf μ hneg hdvd hmem).toChamberSplit.refl.reflectAut_mul_self
      (axisLinkOf μ hneg hdvd hmem).toChamberSplit.normal_dvd hγ hγγ)
    (axisLinkReflectAut_mul_axisShiftAut_mul_axisLinkReflectAut hneg hdvd hmem hγ hγγ g)
    (fun G ↦ chamberFunctional (QuotientAddGroup.mk' Γ) γ w ρ M (τ₀ * axisCoordSeam μ hdvd) r
      (fun c ↦ (G c : _))) Y
    (chamberFunctional_axisShiftAut_prod_axisLinkSlabPlace hneg hdvd hmem hγ hγγ hm M hτ₀T hr hY)
    (fun α β ↦ norm_chamberFunctional_axisLinkReflectAut_mul_sq_le hneg hdvd hmem hγ hγγ hm hw hρ
      M hτ₀ hτ₀cut hr (isLocalIns_prod_axisLinkSlabPlace hneg hdvd hmem hγ hγγ hm hY α)
      (isLocalIns_prod_axisLinkSlabPlace hneg hdvd hmem hγ hγγ hm hY β))

end AxisLinkChessboard

end AffineSignedPerm

/-! ### The direction `x₂` of the rectangular diagonal torus `D(a, b, c)` at link planes -/

namespace AffineSignedPerm.MirrorHeight

open LatticeGauge

variable {n : ℕ} {Γ : AddSubgroup (Fin (n + 1) → ℤ)} {μ τ σ : Fin (n + 1)} {m : ℕ} [NeZero m]
  (hneg : Γ.map (axisNeg μ).toAddMonoidHom = Γ) (hdvd : ∀ γ ∈ Γ, ((2 * m : ℕ) : ℤ) ∣ γ μ)
  (hmem : ((2 * m : ℕ) : ℤ) • (Pi.single μ 1 : Fin (n + 1) → ℤ) ∈ Γ)

open Classical in
omit [NeZero m] in
theorem axisLinkOf_refl_sign [NeZero m] (ν : Fin (n + 1)) :
    (axisLinkOf μ hneg hdvd hmem).photon.toLatticeReflection.sign ν = if ν = μ then -1 else 1 :=
  rfl

open Classical in
omit [NeZero m] in
theorem axisLinkOf_refl_dirs [NeZero m] (ν : Fin (n + 1)) :
    (axisLinkOf μ hneg hdvd hmem).photon.toLatticeReflection.dirs ν = ν :=
  rfl

open Classical in
omit [NeZero m] in
theorem axisLinkOf_refl_toFun [NeZero m] (x : (Fin (n + 1) → ℤ) ⧸ Γ) :
    (axisLinkOf μ hneg hdvd hmem).photon.toLatticeReflection.toFun x = axisLinkRefl μ hneg x :=
  rfl

open Classical in
/-- The cut links of the link mirror are links in the direction `μ`. -/
theorem dir_eq_of_mem_axisLinkOf_cut (x : (Fin (n + 1) → ℤ) ⧸ Γ) (ν : Fin (n + 1))
    (h : linkEquiv (x, ν) ∈ (axisLinkOf μ hneg hdvd hmem).photon.toLatticeReflection.cut 1) :
    ν = μ := by
  have h' := ((LatticeReflection.mem_axisLink_cut_iff hneg hdvd _).1 h).1
  simpa [linkEquiv_apply, eq_comm] using h'

open Classical in
/-- The link reflection preserves a transverse diagonal seam. -/
theorem reflectLinkField_axisLinkOf_diagCoordSeam {m' : ℕ}
    (hd : ∀ γ ∈ Γ, (2 * m' : ℤ) ∣ γ τ - γ σ) (hμτ : μ ≠ τ) (hμσ : μ ≠ σ) :
    reflectLinkField (axisLinkOf μ hneg hdvd hmem).photon.toLatticeReflection
        (diagCoordSeam τ σ hd) = diagCoordSeam τ σ hd := by
  funext l
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective l
  rw [reflectLinkField_linkEquiv, diagCoordSeam_linkEquiv, diagCoordSeam_linkEquiv]
  simp only [axisLinkOf_refl_sign, axisLinkOf_refl_dirs, axisLinkOf_refl_toFun]
  rcases eq_or_ne ν μ with rfl | hν
  · simp [hμτ, hμσ]
  · have hne : (1 : ℤˣ) ≠ -1 := by decide
    simp only [hν, ite_false, hne, sub_zero, Units.val_one, zpow_one,
      diagCoord_axisLinkRefl hneg hd hμτ hμσ]

open Classical in
/-- The link reflection preserves a transverse antidiagonal seam. -/
theorem reflectLinkField_axisLinkOf_antidiagCoordSeam {m' : ℕ}
    (hd : ∀ γ ∈ Γ, (2 * m' : ℤ) ∣ γ τ + γ σ) (hμτ : μ ≠ τ) (hμσ : μ ≠ σ) :
    reflectLinkField (axisLinkOf μ hneg hdvd hmem).photon.toLatticeReflection
        (antidiagCoordSeam τ σ hd) = antidiagCoordSeam τ σ hd := by
  funext l
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective l
  rw [reflectLinkField_linkEquiv, antidiagCoordSeam_linkEquiv, antidiagCoordSeam_linkEquiv]
  simp only [axisLinkOf_refl_sign, axisLinkOf_refl_dirs, axisLinkOf_refl_toFun]
  rcases eq_or_ne ν μ with rfl | hν
  · simp [hμτ, hμσ]
  · have hne : (1 : ℤˣ) ≠ -1 := by decide
    simp only [hν, ite_false, hne, sub_zero, Units.val_one, zpow_one,
      antidiagCoord_axisLinkRefl hneg hd hμτ hμσ]

end AffineSignedPerm.MirrorHeight

namespace AbelianGauge

open AffineSignedPerm AffineSignedPerm.MirrorHeight LatticeGauge

section DiagonalTorusAxisLink

variable (a b m : ℕ) [NeZero m]

open Classical in
/-- **The chessboard estimate in the direction `x₂` of `D(a, b, 2m)` at link planes** with the
antiperiodic background, for `m = N · g` and even insertions `Y_z` local in the link slab
`0 ≤ x₂ ≤ g - 1`: `‖Z(∏_z T₂^{-z} Y_z)‖^{2N} ≤ ∏_z ‖Z(Fold₂ Y_z)‖`, the fold through the link
mirror `x₂ = -1/2`. -/
theorem norm_chamberFunctional_diagTorus_prod_pow_le_prod_slabFold_axisLink {g N : ℕ}
    [NeZero N] (hm : m = N * g) [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))]
    {s : Type*} [Fintype s] [DecidableEq s]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)]
    {r : ℝ}
    {γ : Fin 3 → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) {w : Fin 4 → ℝ} {ρ : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (M : ℝ) (hr : 0 < r)
    {Y : ZMod (2 * N) →
      ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    (hY : ∀ j, AxisLinkSlabLocal (dvd_two_of_mem_diagTorus a b (2 * m)) s r g 0 (Y j)) :
    ‖chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
        (diagTorusBackground a b (2 * m) 1 1 1) r
        (fun q ↦ ((∏ z : ZMod (2 * N), ((axisShiftAut (s := s) (r := r) (2 : Fin 3)
          g)⁻¹ ^ z.val) (Y z)) q : _))‖ ^ (2 * N) ≤
      ∏ z : ZMod (2 * N), ‖chamberFunctional
        (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
          (diagTorusBackground a b (2 * m) 1 1 1) r (fun q ↦ (slabFold
          (𝒜 := ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r) N
          (axisShiftAut (s := s) (r := r) (2 : Fin 3) g)
          (axisLinkReflectAut (map_diagTorus_axisNeg a b (2 * m))
            (dvd_two_of_mem_diagTorus a b (2 * m)) (smul_axis_mem_diagTorus a b m) hγ hγγ)
            (Y z) q : _))‖ := by
  have hsplit : diagTorusBackground a b (2 * m) 1 1 1 =
      (diagCoordSeam 0 1 (dvd_sub_of_mem_diagTorus a b (2 * m)) *
        antidiagCoordSeam 0 1 (dvd_add_of_mem_diagTorus a b (2 * m))) *
        axisCoordSeam 2 (dvd_two_of_mem_diagTorus a b (2 * m)) := by
    simp only [diagTorusBackground, zpow_one]
  rw [hsplit]
  refine norm_chamberFunctional_prod_pow_le_prod_slabFold_axisLink
    (map_diagTorus_axisNeg a b (2 * m)) (dvd_two_of_mem_diagTorus a b (2 * m))
    (smul_axis_mem_diagTorus a b m) hγ hγγ hm hw hρ M ?_ ?_ ?_ hr hY
  · rw [reflectLinkField_mul, reflectLinkField_axisLinkOf_diagCoordSeam _ _ _ _ (by decide)
      (by decide), reflectLinkField_axisLinkOf_antidiagCoordSeam _ _ _ _ (by decide)
      (by decide)]
  · intro l hl
    obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective l
    have hν := dir_eq_of_mem_axisLinkOf_cut _ _ _ x ν hl
    subst hν
    rw [Pi.mul_apply, diagCoordSeam_linkEquiv, antidiagCoordSeam_linkEquiv]
    simp
  · rw [pullbackLinkField_mul,
      pullbackLinkField_translate_axisStep_diagCoordSeam _ (by decide) (by decide),
      pullbackLinkField_translate_axisStep_antidiagCoordSeam _ (by decide) (by decide)]

end DiagonalTorusAxisLink

end AbelianGauge
