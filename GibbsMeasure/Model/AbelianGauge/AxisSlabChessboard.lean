/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.AxisReflection
public import GibbsMeasure.Model.AbelianGauge.DiagonalSlabChessboard

/-!
# The chessboard estimate in a coordinate direction of a split lattice

Let `Γ ≤ ℤⁿ⁺¹` be invariant under the negation of `x_μ`, with `2m ∣ γ_μ` on `Γ`, `2m e_μ ∈ Γ`
and `m = N g`. The coordinate `x_μ mod 2m` cuts the lattice into the `2N` open slabs
`j g < x_μ < (j + 1) g` (`LatticeGauge.axisSlabSites`, `LatticeGauge.axisSlabCells`); the
translation by `g e_μ` moves the slab `j` to `j + 1` and the reflection in the coordinate mirror
`x_μ = 0` (`MirrorHeight.axisOf`) moves it to `2N - 1 - j`. The coordinate seam
(`axisCoordSeam`, the step `-1 → 0` of `x_μ`) is the seam of the mirror times the link field of
the level gauge `-1` on `0 ≤ x_μ ≤ m` (`MirrorHeight.axisCoordSeam_eq_seam_mul_axisLevelGauge`),
and the translation moves it by the level gauge `-1` on the `g` levels below `0`
(`LatticeGauge.pullbackLinkField_axisTranslate_axisCoordSeam`); both gauges are constant signs on
the open slabs. As for the diagonal direction (`DiagonalSlabChessboard`), Cauchy–Schwarz at the
mirror and the translation invariance of slab-local products give the one-direction chessboard
estimate `‖Z(∏_z T^{-z} Y_z)‖^{2N} ≤ ∏_z ‖Z(Fold Y_z)‖` without transfer operators
(`AffineSignedPerm.norm_chamberFunctional_prod_pow_le_prod_slabFold_axis`), and on the diagonal
torus `D(a, b, 2m)` with the antiperiodic background, whose diagonal and antidiagonal seams are
invariant under the coordinate reflection and translation, the estimate in the direction `x₂`
(`AbelianGauge.norm_chamberFunctional_diagTorus_prod_pow_le_prod_slabFold_axis`).

## Main results

* `AffineSignedPerm.norm_chamberFunctional_axisReflectAut_mul_sq_le`.
* `AffineSignedPerm.norm_chamberFunctional_prod_pow_le_prod_slabFold_axis`.
* `AbelianGauge.norm_chamberFunctional_diagTorus_prod_pow_le_prod_slabFold_axis`.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), Proposition `thm:slab-chessboard`, `eq:slab-chessboard-rectangular` (the direction `x₃`
  of `D(a, b, c)`, at site planes).
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCochain CubicalCell Matrix ExteriorAlgebra AffineSignedPerm
open MeasureTheory.GibbsMeasure (slabPlace slabFold torusPosFinset mem_torusPosFinset
  slabPlace_sub_one norm_pow_prod_le_prod_slabFold)

/-! ### The coordinate seam at the coordinate mirror -/

namespace AffineSignedPerm.MirrorHeight

open LatticeGauge

variable {n : ℕ} {Γ : AddSubgroup (Fin (n + 1) → ℤ)} {μ : Fin (n + 1)} {m : ℕ} [NeZero m]
  (hneg : Γ.map (axisNeg μ).toAddMonoidHom = Γ) (hdvd : ∀ γ ∈ Γ, ((2 * m : ℕ) : ℤ) ∣ γ μ)
  (hmem : ((2 * m : ℕ) : ℤ) • (Pi.single μ 1 : Fin (n + 1) → ℤ) ∈ Γ)

open Classical in
@[simp]
theorem axisOf_period : (axisOf μ hneg hdvd hmem).period = 2 * m :=
  rfl

open Classical in
@[simp]
theorem axisOf_normal : (axisOf μ hneg hdvd hmem).normal = Pi.single μ 1 :=
  rfl

open Classical in
@[simp]
theorem val_axisOf_height (x : (Fin (n + 1) → ℤ) ⧸ Γ) :
    ((axisOf μ hneg hdvd hmem).height x).val = 2 * (axisCoord μ hdvd x).val :=
  ZMod.val_two_mul_val _

open Classical in
/-- The seam of the coordinate mirror: `-1` on the `μ`-links starting at `x_μ = m`. -/
theorem axisOf_seam_linkEquiv (x : (Fin (n + 1) → ℤ) ⧸ Γ) (ν : Fin (n + 1)) :
    (axisOf μ hneg hdvd hmem).seam (linkEquiv (x, ν)) =
      if ν = μ ∧ axisCoord μ hdvd x = m then -1 else 1 := by
  have hm : m < 2 * m := by have := NeZero.pos m; omega
  have : NeZero (2 * m) := ⟨by omega⟩
  have hs : (linkEquiv (x, ν) : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) 1).site =
      x := rfl
  have hx := (axisCoord μ hdvd x).val_lt
  have hh := val_axisOf_height hneg hdvd hmem x
  rw [seam]
  simp only [Equiv.symm_apply_apply, hs, hh]
  simp only [axisOf_period, axisOf_normal, dotProduct_single_one_self, Int.ediv_one,
    ZMod.eq_natCast_iff_val_eq hm]
  push_cast
  rcases eq_or_ne ν μ with rfl | hν
  · simp only [Pi.single_eq_same, true_and]
    split_ifs <;> first | rfl | omega
  · simp only [Pi.single_eq_of_ne hν, hν, false_and, ↓reduceIte, mul_zero, add_zero]
    split_ifs <;> first | rfl | omega

end AffineSignedPerm.MirrorHeight


/-! ### Coordinate level gauges and coordinate slabs -/

namespace LatticeGauge

variable {n : ℕ} {Γ : AddSubgroup (Fin (n + 1) → ℤ)} {μ : Fin (n + 1)} {m : ℕ}
  (hdvd : ∀ γ ∈ Γ, ((2 * m : ℕ) : ℤ) ∣ γ μ)

/-- **The gauge of a function of the coordinate** `x ↦ f (x_μ mod 2m)`. -/
def axisLevelGauge (f : ZMod (2 * m) → Circle) (x : (Fin (n + 1) → ℤ) ⧸ Γ) : Circle :=
  f (axisCoord μ hdvd x)

/-- The link field of a coordinate level gauge on the link `x → x + e_ν`. -/
theorem gaugeLinkField_axisLevelGauge_linkEquiv (f : ZMod (2 * m) → Circle)
    (x : (Fin (n + 1) → ℤ) ⧸ Γ) (ν : Fin (n + 1)) :
    gaugeLinkField (QuotientAddGroup.mk' Γ) (axisLevelGauge hdvd f) (linkEquiv (x, ν)) =
      (f (axisCoord μ hdvd x))⁻¹ * f (axisCoord μ hdvd x + if ν = μ then 1 else 0) := by
  rw [gaugeLinkField_linkEquiv, axisLevelGauge, axisLevelGauge, QuotientAddGroup.mk'_apply,
    axisCoord_add_single]

/-- **The translation by `g e_μ` moves the coordinate seam by a level gauge**: the gauge `-1` on
the `g` levels below `0`. -/
theorem pullbackLinkField_axisTranslate_axisCoordSeam {g : ℕ} (hg : g < 2 * m) :
    pullbackLinkField (p := QuotientAddGroup.mk' Γ) (p' := QuotientAddGroup.mk' Γ)
        (LatticeIsometry.translate _
          ((((g : ℤ) • Pi.single μ 1 : Fin (n + 1) → ℤ)) : (Fin (n + 1) → ℤ) ⧸ Γ))
        (axisCoordSeam μ hdvd) =
      axisCoordSeam μ hdvd * gaugeLinkField (QuotientAddGroup.mk' Γ)
        (axisLevelGauge hdvd fun z ↦ if 2 * m ≤ z.val + g then -1 else 1) := by
  have : NeZero (2 * m) := ⟨by omega⟩
  funext l
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective l
  rw [pullbackLinkField_translate_linkEquiv, Pi.mul_apply,
    gaugeLinkField_axisLevelGauge_linkEquiv, axisCoordSeam_linkEquiv,
    axisCoordSeam_linkEquiv, axisCoord_add_mk]
  have hv : ((((g : ℤ) • Pi.single μ 1 : Fin (n + 1) → ℤ) μ : ℤ) : ZMod (2 * m)) =
      ((g : ℕ) : ZMod (2 * m)) := by
    simp
  rw [hv]
  set z := axisCoord μ hdvd x
  have hz := z.val_lt
  have hG : ((g : ℕ) : ZMod (2 * m)).val = g := ZMod.val_natCast_of_lt hg
  have hzG : (z + ((g : ℕ) : ZMod (2 * m))).val =
      if z.val + g < 2 * m then z.val + g else z.val + g - 2 * m := by
    split_ifs with h
    · rw [ZMod.val_add_of_lt (by rw [hG]; exact h), hG]
    · rw [ZMod.val_add_of_le (by rw [hG]; omega), hG]
  have : Fact (1 < 2 * m) := ⟨by omega⟩
  have hn1 : (-1 : ZMod (2 * m)).val = 2 * m - 1 := by
    rw [ZMod.neg_val, ite_eq_right one_ne_zero, ZMod.val_one]
  have e1 : z + ((g : ℕ) : ZMod (2 * m)) = -1 ↔
      (z + ((g : ℕ) : ZMod (2 * m))).val = 2 * m - 1 := by
    rw [← hn1]; exact (ZMod.val_injective _).eq_iff.symm
  have e2 : z = -1 ↔ z.val = 2 * m - 1 := by
    rw [← hn1]; exact (ZMod.val_injective _).eq_iff.symm
  rcases eq_or_ne ν μ with rfl | hν
  · simp only [true_and, ite_true, e1, e2, hzG, ZMod.val_add_one_eq_ite]
    split_ifs <;> first | omega | simp
  · simp only [hν, false_and, ite_false, add_zero]
    split_ifs <;> simp

/-- **The chamber sites of the open coordinate slab `j`**: at the coordinates `j h + i`,
`0 < i < h`, of `x_μ mod 2m`. -/
def axisSlabSites (h j : ℕ) : Set (((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))) :=
  {x | ∃ i : ℕ, 1 ≤ i ∧ i + 1 ≤ h ∧ axisCoord μ hdvd x.1 = ((j * h + i : ℕ) : ZMod (2 * m))}

/-- **The cells of the open coordinate slab `j`**: all their vertices are at coordinates in
`(j h, (j + 1) h)`; the vertex coordinates of a cell at `x` are `x_μ` and `x_μ + [μ ∈ dirs]`. -/
def axisSlabCells (h j : ℕ) {k : ℕ} : Set (CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) k) :=
  open Classical in
  {c | ∃ i : ℕ, 1 ≤ i ∧ i + (if μ ∈ (c.dirs : Finset (Fin (n + 1))) then 1 else 0) + 1 ≤ h ∧
    axisCoord μ hdvd c.site = ((j * h + i : ℕ) : ZMod (2 * m))}

variable (μ) in
/-- The translation step `g e_μ`. -/
def axisStep (g : ℕ) : Fin (n + 1) → ℤ := (g : ℤ) • Pi.single μ 1

theorem axisCoord_sub_axisStep (g k : ℕ) (x : (Fin (n + 1) → ℤ) ⧸ Γ) :
    axisCoord μ hdvd (x - ((k • axisStep μ g : Fin (n + 1) → ℤ) : (Fin (n + 1) → ℤ) ⧸ Γ)) =
      axisCoord μ hdvd x - ((k * g : ℕ) : ZMod (2 * m)) := by
  rw [sub_eq_add_neg, ← QuotientAddGroup.mk_neg, axisCoord_add_mk]
  simp [axisStep]
  ring

/-- **The translation moves the slab `j` to the slab `j + k`** (sites). -/
theorem mem_axisSlabSites_of_shift {g : ℕ} (k j : ℕ)
    {x : ((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))}
    (hx : (siteShift (((k • axisStep μ g : Fin (n + 1) → ℤ) :
      (Fin (n + 1) → ℤ) ⧸ Γ))).symm x ∈ axisSlabSites hdvd g j) :
    x ∈ axisSlabSites hdvd g (j + k) := by
  obtain ⟨i, hi1, hih, hx⟩ := hx
  refine ⟨i, hi1, hih, ?_⟩
  have h := axisCoord_sub_axisStep hdvd g k x.1
  change axisCoord μ hdvd (x.1 + -_) = _ at hx
  rw [← sub_eq_add_neg, h, sub_eq_iff_eq_add] at hx
  rw [hx]
  push_cast
  ring

/-- **The translation moves the slab `j` to the slab `j + k`** (cells). -/
theorem mem_axisSlabCells_of_shift {g : ℕ} (k j : ℕ) {l : ℕ}
    {c : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) l}
    (hc : c ∈ AffineSignedPerm.shiftCells (((k • axisStep μ g :
      Fin (n + 1) → ℤ) : (Fin (n + 1) → ℤ) ⧸ Γ)) (axisSlabCells hdvd g j)) :
    c ∈ axisSlabCells hdvd g (j + k) := by
  obtain ⟨i, hi1, hih, hc⟩ := hc
  refine ⟨i, hi1, hih, ?_⟩
  have h := axisCoord_sub_axisStep hdvd g k c.site
  rw [h, sub_eq_iff_eq_add] at hc
  rw [hc]
  push_cast
  ring

theorem mem_axisSlabSites_of_add {h N : ℕ} (hm : m = N * h) {j : ℕ}
    {x : ((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))}
    (hx : x ∈ axisSlabSites hdvd h (j + 2 * N)) : x ∈ axisSlabSites hdvd h j := by
  obtain ⟨i, hi1, hih, hx⟩ := hx
  refine ⟨i, hi1, hih, ?_⟩
  rw [hx, show (j + 2 * N) * h + i = (j * h + i) + 2 * m by rw [hm]; ring, Nat.cast_add,
    ZMod.natCast_self, add_zero]

theorem mem_axisSlabCells_of_add {h N : ℕ} (hm : m = N * h) {j l : ℕ}
    {c : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) l}
    (hc : c ∈ axisSlabCells hdvd h (j + 2 * N)) : c ∈ axisSlabCells hdvd h j := by
  obtain ⟨i, hi1, hih, hc⟩ := hc
  refine ⟨i, hi1, hih, ?_⟩
  rw [hc, show (j + 2 * N) * h + i = (j * h + i) + 2 * m by rw [hm]; ring, Nat.cast_add,
    ZMod.natCast_self, add_zero]

/-- **The coordinate seam gauge is `-1` on the open slabs below `m`.** -/
theorem axisLevelGauge_seam_of_lt {h N : ℕ} (hm : m = N * h) {j : ℕ} (hj : j + 1 ≤ N)
    {x : ((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))} (hx : x ∈ axisSlabSites hdvd h j) :
    axisLevelGauge hdvd (fun z : ZMod (2 * m) ↦ if z.val ≤ m then (-1 : Circle) else 1) x.1 =
      -1 := by
  obtain ⟨i, hi1, hih, hx⟩ := hx
  rw [axisLevelGauge, hx, val_slabLevel hm (by omega) (by omega)]
  exact ite_eq_left (slab_lt_of_lt hm hj (by omega)).le

/-- **The coordinate seam gauge is `1` on the open slabs above `m`.** -/
theorem axisLevelGauge_seam_of_ge {h N : ℕ} (hm : m = N * h) {j : ℕ} (hj : N ≤ j)
    (hj' : j + 1 ≤ 2 * N)
    {x : ((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))} (hx : x ∈ axisSlabSites hdvd h j) :
    axisLevelGauge hdvd (fun z : ZMod (2 * m) ↦ if z.val ≤ m then (-1 : Circle) else 1) x.1 =
      1 := by
  obtain ⟨i, hi1, hih, hx⟩ := hx
  rw [axisLevelGauge, hx, val_slabLevel hm hj' (by omega)]
  exact ite_eq_right (not_le.2 (slab_gt_of_ge hm hj hi1))

/-- **The translation gauge is a constant sign on each open slab.** -/
theorem axisLevelGauge_shift_eq {g N : ℕ} (hm : m = N * g) {j : ℕ} (hj : j + 1 ≤ 2 * N)
    {x : ((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))}
    (hx : x ∈ axisSlabSites hdvd g j) :
    axisLevelGauge hdvd (fun z : ZMod (2 * m) ↦
      if 2 * m ≤ z.val + g then (-1 : Circle) else 1) x.1 =
      if j + 1 = 2 * N then -1 else 1 := by
  obtain ⟨i, hi1, hih, hx⟩ := hx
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

/-! ### The coordinate slabs at the coordinate mirror -/

namespace AffineSignedPerm.MirrorHeight

open LatticeGauge

variable {n : ℕ} {Γ : AddSubgroup (Fin (n + 1) → ℤ)} {μ : Fin (n + 1)} {m : ℕ} [NeZero m]
  (hneg : Γ.map (axisNeg μ).toAddMonoidHom = Γ) (hdvd : ∀ γ ∈ Γ, ((2 * m : ℕ) : ℤ) ∣ γ μ)
  (hmem : ((2 * m : ℕ) : ℤ) • (Pi.single μ 1 : Fin (n + 1) → ℤ) ∈ Γ)

open Classical in
/-- **The coordinate seam is the seam of the coordinate mirror times a level gauge**: the gauge
`-1` on the coordinates `0, …, m`. -/
theorem axisCoordSeam_eq_seam_mul_axisLevelGauge :
    axisCoordSeam μ hdvd = (axisOf μ hneg hdvd hmem).seam *
      gaugeLinkField (QuotientAddGroup.mk' Γ)
        (axisLevelGauge hdvd fun z ↦ if z.val ≤ m then -1 else 1) := by
  have hm : m < 2 * m := by have := NeZero.pos m; omega
  have : NeZero (2 * m) := ⟨by omega⟩
  have key : ∀ z : ZMod (2 * m), (if z = -1 then (-1 : Circle) else 1) =
      (if z = (m : ZMod (2 * m)) then -1 else 1) *
        ((if z.val ≤ m then (-1 : Circle) else 1)⁻¹ * if (z + 1).val ≤ m then -1 else 1) := by
    intro z
    have hz := z.val_lt
    have h1 : z = -1 ↔ z.val + 1 = 2 * m := by
      rw [eq_neg_iff_add_eq_zero, ← ZMod.val_eq_zero, ZMod.val_add_one_eq_ite]
      split_ifs with h <;> simp [h]
    have h2 : z = (m : ZMod (2 * m)) ↔ z.val = m := ZMod.eq_natCast_iff_val_eq hm
    simp only [h1, h2, ZMod.val_add_one_eq_ite]
    split_ifs <;> first | omega | simp
  funext l
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective l
  rw [Pi.mul_apply, gaugeLinkField_axisLevelGauge_linkEquiv, axisCoordSeam_linkEquiv,
    axisOf_seam_linkEquiv]
  rcases eq_or_ne ν μ with rfl | hν
  · simp only [true_and, ite_true]
    exact key _
  · simp only [hν, false_and, ite_false, add_zero, inv_mul_cancel, one_mul]

open Classical in
/-- **The reflection in `x_μ = 0` moves the slab `j` to the slab `2N - 1 - j`** (sites). -/
theorem mem_axisSlabSites_of_reflect {h N : ℕ} (hm : m = N * h) {j : ℕ} (hj : j + 1 ≤ 2 * N)
    {x : ((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))}
    (hx : chamberReflect (axisOf μ hneg hdvd hmem).photon.toLatticeReflection x ∈
      axisSlabSites hdvd h j) :
    x ∈ axisSlabSites hdvd h (2 * N - 1 - j) := by
  obtain ⟨i, hi1, hih, hx⟩ := hx
  refine ⟨h - i, by omega, by omega, ?_⟩
  change axisCoord μ hdvd (axisRefl μ hneg x.1) = _ at hx
  rw [axisCoord_axisRefl, neg_eq_iff_eq_neg] at hx
  rw [hx]
  symm
  apply natCast_eq_neg_of_add_eq
  have h1 : (2 * N - 1 - j) * h + j * h + h = 2 * N * h := by
    rw [← Nat.add_mul, ← Nat.succ_mul]
    congr 1
    omega
  rw [hm, ← mul_assoc]
  have : i ≤ h := by omega
  generalize (2 * N - 1 - j) * h = A at h1 ⊢
  generalize j * h = B at h1 ⊢
  generalize 2 * N * h = C at h1 ⊢
  omega

open Classical in
/-- **The reflection in `x_μ = 0` moves the slab `j` to the slab `2N - 1 - j`** (cells). -/
theorem mem_axisSlabCells_of_reflect {h N : ℕ} (hm : m = N * h) {j : ℕ} (hj : j + 1 ≤ 2 * N)
    {l : ℕ} {c : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) l}
    (hc : (axisOf μ hneg hdvd hmem).photon.toLatticeReflection.cellMap c ∈
      axisSlabCells hdvd h j) :
    c ∈ axisSlabCells hdvd h (2 * N - 1 - j) := by
  obtain ⟨i, hi1, hih, hc⟩ := hc
  have hcm : (axisOf μ hneg hdvd hmem).photon.toLatticeReflection.cellMap c =
      ⟨if μ ∈ (c.dirs : Finset (Fin (n + 1)))
        then axisRefl μ hneg c.site - ((Pi.single μ 1 : Fin (n + 1) → ℤ) : (Fin (n + 1) → ℤ) ⧸ Γ)
        else axisRefl μ hneg c.site, c.dirs⟩ :=
    LatticeReflection.axisSite_cellMap hneg c
  set t : ℕ := if μ ∈ (c.dirs : Finset (Fin (n + 1))) then 1 else 0 with ht
  have hsite : axisCoord μ hdvd ((axisOf μ hneg hdvd hmem).photon.toLatticeReflection.cellMap
      c).site = -axisCoord μ hdvd c.site - (t : ZMod (2 * m)) := by
    rw [hcm]
    by_cases hμ : μ ∈ (c.dirs : Finset (Fin (n + 1)))
    · simp only [hμ, ite_true, ht]
      rw [axisCoord_sub_single, ite_eq_left rfl, axisCoord_axisRefl, Nat.cast_one]
    · simp only [hμ, ite_false, ht]
      rw [axisCoord_axisRefl, Nat.cast_zero, sub_zero]
  have hdirs : ((axisOf μ hneg hdvd hmem).photon.toLatticeReflection.cellMap c).dirs = c.dirs := by
    rw [hcm]
  rw [hdirs] at hih
  rw [hsite, sub_eq_iff_eq_add, neg_eq_iff_eq_neg] at hc
  refine ⟨h - i - t, by omega, by omega, ?_⟩
  rw [show axisCoord μ hdvd c.site = -((j * h + i : ℕ) : ZMod (2 * m)) - (t : ZMod (2 * m)) by
    rw [hc]; ring]
  rw [← neg_add', ← Nat.cast_add]
  symm
  rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add]
  have h1 : (2 * N - 1 - j) * h + j * h + h = 2 * N * h := by
    rw [← Nat.add_mul, ← Nat.succ_mul]
    congr 1
    omega
  have h2 : (2 * N - 1 - j) * h + (h - i - t) + (j * h + i + t) = 2 * m := by
    rw [hm, ← mul_assoc]
    generalize (2 * N - 1 - j) * h = A at h1 ⊢
    generalize j * h = B at h1 ⊢
    generalize 2 * N * h = C at h1 ⊢
    omega
  rw [h2, ZMod.natCast_self]

open Classical in
/-- **The open slabs `0, …, N - 1` are upper chamber sites** of the coordinate mirror. -/
theorem mem_upper_of_mem_axisSlabSites {h N : ℕ} (hm : m = N * h) {j : ℕ} (hj : j + 1 ≤ N)
    {x : ((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))} (hx : x ∈ axisSlabSites hdvd h j) :
    x ∈ (axisOf μ hneg hdvd hmem).upper := by
  obtain ⟨i, hi1, hih, hx⟩ := hx
  left
  rw [val_axisOf_height, axisOf_period, hx, val_slabLevel hm (by omega) (by omega)]
  have := slab_lt_of_lt hm hj (i := i) (by omega)
  omega

open Classical in
/-- **The cells of the open slabs `0, …, N - 1` are upper cells** of the coordinate mirror. -/
theorem mem_upper_of_mem_axisSlabCells {h N : ℕ} (hm : m = N * h) {j : ℕ} (hj : j + 1 ≤ N)
    {l : ℕ} {c : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) l}
    (hc : c ∈ axisSlabCells hdvd h j) :
    c ∈ (axisOf μ hneg hdvd hmem).photon.upper l ∪
      (axisOf μ hneg hdvd hmem).photon.toLatticeReflection.boundary l := by
  obtain ⟨i, hi1, hih, hc⟩ := hc
  left
  change c ∈ axisSiteUpperCells hdvd l
  have hv : (axisCoord μ hdvd c.site).val = j * h + i := by
    rw [hc, val_slabLevel hm (by omega) (by omega)]
  have hlt := slab_lt_of_lt hm hj (i := i) (by omega)
  exact ⟨by rw [hv]; exact hlt, fun _ ↦ by rw [hv]; omega⟩

open Classical in
/-- **The gauge of the coordinate mirror is `1` on the open slabs**: they avoid `x_μ = m`. -/
theorem gauge_axisOf_of_mem_axisSlabSites {h N : ℕ} (hm : m = N * h) {j : ℕ}
    (hj : j + 1 ≤ 2 * N) {x : ((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))}
    (hx : x ∈ axisSlabSites hdvd h j) :
    (axisOf μ hneg hdvd hmem).gauge x = 1 := by
  obtain ⟨i, hi1, hih, hx⟩ := hx
  rw [MirrorHeight.gauge]
  refine ite_eq_right fun hx' ↦ ?_
  have h1 := hx'.1
  rw [val_axisOf_height, axisOf_period, hx, val_slabLevel hm hj (by omega)] at h1
  by_cases hjN : j + 1 ≤ N
  · have := slab_lt_of_lt hm hjN (i := i) (by omega)
    omega
  · have := slab_gt_of_ge hm (by omega : N ≤ j) hi1
    omega

end AffineSignedPerm.MirrorHeight

/-! ### Coordinate-slab-local insertions and the chessboard estimate -/

namespace AffineSignedPerm

open LatticeGauge AbelianGauge MirrorHeight

section AxisChessboard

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
/-- **An insertion local in the open coordinate slab `j`**: its cells and its chamber sites are
in the slab. -/
def AxisSlabLocal (h j : ℕ) (G : ConfigEven s (QuotientAddGroup.mk' Γ) r) : Prop :=
  IsLocalIns (axisSlabCells hdvd h j) (axisSlabCells hdvd h j) (axisSlabSites hdvd h j) G

omit [NeZero m] [DecidableEq s] in
open Classical in
theorem AxisSlabLocal.shiftAut {g j : ℕ} {G : ConfigEven s (QuotientAddGroup.mk' Γ) r}
    (hG : AxisSlabLocal hdvd s r g j G) (k : ℕ) :
    AxisSlabLocal hdvd s r g (j + k)
      (shiftAut (k • QuotientAddGroup.mk' Γ (axisStep μ g)) G) := by
  have ha : k • QuotientAddGroup.mk' Γ (axisStep μ g) =
      (((k • axisStep μ g : Fin (n + 1) → ℤ)) : (Fin (n + 1) → ℤ) ⧸ Γ) :=
    (map_nsmul (QuotientAddGroup.mk' Γ) k _).symm
  have h := IsLocalIns.shiftAut hG (k • QuotientAddGroup.mk' Γ (axisStep μ g))
  rw [ha] at h ⊢
  exact h.mono (fun c hc ↦ mem_axisSlabCells_of_shift hdvd k j hc)
    (fun c hc ↦ mem_axisSlabCells_of_shift hdvd k j hc)
    (fun x hx ↦ mem_axisSlabSites_of_shift hdvd k j hx)

omit [NeZero m] [DecidableEq s] in
open Classical in
theorem AxisSlabLocal.of_add {h N : ℕ} (hm : m = N * h) {j : ℕ}
    {G : ConfigEven s (QuotientAddGroup.mk' Γ) r} (hG : AxisSlabLocal hdvd s r h (j + 2 * N) G) :
    AxisSlabLocal hdvd s r h j G :=
  IsLocalIns.mono (fun _ hc ↦ mem_axisSlabCells_of_add hdvd hm hc)
    (fun _ hc ↦ mem_axisSlabCells_of_add hdvd hm hc)
    (fun _ hx ↦ mem_axisSlabSites_of_add hdvd hm hx) hG

open Classical in
/-- **The reflection of the insertions in the coordinate mirror `x_μ = 0`.** -/
abbrev axisReflectAut : @MulAut (ConfigEven s (QuotientAddGroup.mk' Γ) r)
    (@MulOne.toMul _ (@MulOneClass.toMulOne _ (@Monoid.toMulOneClass _
      (@CommMonoid.toMonoid _ inferInstance)))) :=
  (axisOf μ hneg hdvd hmem).toChamberSplit.refl.reflectAut
    (axisOf μ hneg hdvd hmem).toChamberSplit.normal_dvd (r := r) hγ hγγ

variable (μ) in
open Classical in
/-- **The translation of the insertions down by one coordinate slab.** -/
abbrev axisShiftAut (g : ℕ) : @MulAut (ConfigEven s (QuotientAddGroup.mk' Γ) r)
    (@MulOne.toMul _ (@MulOneClass.toMulOne _ (@Monoid.toMulOneClass _
      (@CommMonoid.toMonoid _ inferInstance)))) :=
  (shiftAut (s := s) (p := QuotientAddGroup.mk' Γ) (r := r)
    (QuotientAddGroup.mk' Γ (axisStep μ g)))⁻¹

omit [NeZero m] [Fintype s] [DecidableEq s]
  [LinearOrder ((((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))) × s)] in
open Classical in
theorem axisShiftAut_inv_pow (g k : ℕ) :
    (axisShiftAut (s := s) (r := r) (Γ := Γ) μ g)⁻¹ ^ k =
      shiftAut (k • QuotientAddGroup.mk' Γ (axisStep μ g)) := by
  rw [axisShiftAut, inv_inv, shiftAut_pow]

open Classical in
/-- **The reflection of a coordinate-slab-local insertion of the slab `0` is local in the slab
`2N - 1`.** -/
theorem AxisSlabLocal.axisReflectAut {h N : ℕ} (hm : m = N * h) (hN : 0 < N)
    {G : ConfigEven s (QuotientAddGroup.mk' Γ) r} (hG : AxisSlabLocal hdvd s r h 0 G) :
    AxisSlabLocal hdvd s r h (2 * N - 1) (axisReflectAut hneg hdvd hmem hγ hγγ G) := by
  have h := IsLocalIns.reflectAut (axisOf μ hneg hdvd hmem).toChamberSplit.refl
    (axisOf μ hneg hdvd hmem).toChamberSplit.normal_dvd hγ hγγ hG
  have e : 2 * N - 1 = 2 * N - 1 - 0 := rfl
  rw [e]
  exact h.mono (fun c hc ↦ mem_axisSlabCells_of_reflect hneg hdvd hmem hm (by omega) hc)
    (fun c hc ↦ mem_axisSlabCells_of_reflect hneg hdvd hmem hm (by omega) hc)
    (fun x hx ↦ mem_axisSlabSites_of_reflect hneg hdvd hmem hm (by omega) hx)

open Classical in
/-- **The placed letters are local in their coordinate slab.** -/
theorem axisSlabLocal_slabPlace {g N : ℕ} (hm : m = N * g) (hN : 0 < N)
    [NeZero N] {Y : ZMod (2 * N) → ConfigEven s (QuotientAddGroup.mk' Γ) r}
    (hY : ∀ j, AxisSlabLocal hdvd s r g 0 (Y j)) (z : ZMod (2 * N)) (a : ZMod (2 * N) × Bool) :
    AxisSlabLocal hdvd s r g z.val (slabPlace (𝒜 := ConfigEven s (QuotientAddGroup.mk' Γ) r)
      (axisShiftAut (s := s) (r := r) μ g) (axisReflectAut hneg hdvd hmem hγ hγγ) Y z a) := by
  obtain ⟨j, b⟩ := a
  cases b
  · simp only [slabPlace, Bool.false_eq_true, ite_false, axisShiftAut_inv_pow]
    have h := (hY j).shiftAut hdvd z.val
    rw [zero_add] at h
    exact h
  · simp only [slabPlace, ite_true, axisShiftAut_inv_pow]
    have h := ((hY j).axisReflectAut hneg hdvd hmem hγ hγγ hm hN).shiftAut hdvd (z.val + 1)
    rw [show 2 * N - 1 + (z.val + 1) = z.val + 2 * N by omega] at h
    exact h.of_add hdvd hm

omit [NeZero m] in
open Classical in
/-- **The translation by one coordinate slab leaves the functional of slab-local products
invariant.** -/
theorem chamberFunctional_axisShift_prod {g N : ℕ} (hm : m = N * g) (hg : g < 2 * m)
    {τ₀ : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) 1 → Circle}
    (hτ₀T : pullbackLinkField (p := QuotientAddGroup.mk' Γ) (p' := QuotientAddGroup.mk' Γ)
      (LatticeIsometry.translate _ (QuotientAddGroup.mk' Γ (axisStep μ g))) τ₀ = τ₀)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (hr : 0 < r) {ι : Type*} (t : Finset ι)
    (y : ι → ConfigEven s (QuotientAddGroup.mk' Γ) r)
    (hy : ∀ i ∈ t, ∃ j, j + 1 ≤ 2 * N ∧ AxisSlabLocal hdvd s r g j (y i)) :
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
  rw [axisLevelGauge_shift_eq hdvd hm hj ha]

omit [Fintype ((Fin (n + 1) → ℤ) ⧸ Γ)] [Fintype s] [DecidableEq s]
  [LinearOrder ((((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))) × s)] in
open Classical in
/-- The coordinate mirror cuts no link. -/
theorem not_mem_cut_axisOf (b : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) 1) :
    b ∉ (axisOf μ hneg hdvd hmem).photon.toLatticeReflection.cut 1 := by
  change b ∉ (LatticeReflection.axisSite μ hneg).cut 1
  rw [LatticeReflection.axisSite_cut hneg hdvd hmem]
  exact Set.notMem_empty b

open Classical in
/-- **Cauchy–Schwarz at the coordinate mirror `x_μ = 0` on the open upper slabs.** -/
theorem norm_chamberFunctional_axisReflectAut_mul_sq_le {h N : ℕ} (hm : m = N * h)
    {w : Fin (n + 2) → ℝ} {ρ : ℝ} (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (M : ℝ)
    {τ₀ : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) 1 → Circle}
    (hτ₀ : reflectLinkField (axisOf μ hneg hdvd hmem).photon.toLatticeReflection τ₀ = τ₀)
    (hr : 0 < r) {x y : ConfigEven s (QuotientAddGroup.mk' Γ) r}
    (hx : IsLocalIns {c | ∃ j, j + 1 ≤ N ∧ c ∈ axisSlabCells hdvd h j}
      {c | ∃ j, j + 1 ≤ N ∧ c ∈ axisSlabCells hdvd h j}
      {u | ∃ j, j + 1 ≤ N ∧ u ∈ axisSlabSites hdvd h j} x)
    (hy : IsLocalIns {c | ∃ j, j + 1 ≤ N ∧ c ∈ axisSlabCells hdvd h j}
      {c | ∃ j, j + 1 ≤ N ∧ c ∈ axisSlabCells hdvd h j}
      {u | ∃ j, j + 1 ≤ N ∧ u ∈ axisSlabSites hdvd h j} y) :
    ‖chamberFunctional (QuotientAddGroup.mk' Γ) γ w ρ M (τ₀ * axisCoordSeam μ hdvd) r
        (fun c ↦ ((axisReflectAut hneg hdvd hmem hγ hγγ y * x) c : _))‖ ^ 2 ≤
      ‖chamberFunctional (QuotientAddGroup.mk' Γ) γ w ρ M (τ₀ * axisCoordSeam μ hdvd) r
        (fun c ↦ ((axisReflectAut hneg hdvd hmem hγ hγγ x * x) c : _))‖ *
      ‖chamberFunctional (QuotientAddGroup.mk' Γ) γ w ρ M (τ₀ * axisCoordSeam μ hdvd) r
        (fun c ↦ ((axisReflectAut hneg hdvd hmem hγ hγγ y * y) c : _))‖ := by
  have hseam : τ₀ * axisCoordSeam μ hdvd =
      τ₀ * (axisOf μ hneg hdvd hmem).toChamberMirror.seam *
        gaugeLinkField (QuotientAddGroup.mk' Γ) (axisLevelGauge hdvd fun z : ZMod (2 * m) ↦
          if z.val ≤ m then (-1 : Circle) else 1) := by
    rw [axisCoordSeam_eq_seam_mul_axisLevelGauge hneg hdvd hmem, ← mul_assoc]
    rfl
  rw [hseam]
  refine (axisOf μ hneg hdvd hmem).toChamberMirror
    |>.norm_chamberFunctional_reflectAut_mul_sq_le hγ hγγ hw hρ M hτ₀
      (fun b hb ↦ (not_mem_cut_axisOf hneg hdvd hmem b hb).elim) hr _
      (fun c hc ↦ ?_) (fun c hc ↦ ?_) (fun u hu ↦ ?_) (ε₁ := (-1)⁻¹) (by simp) (fun u hu ↦ ?_)
      (ε₂ := 1⁻¹) (by simp) (fun u hu ↦ ?_) (mul_one 1) (fun u hu ↦ ?_) (mul_one 1)
      (fun u hu ↦ ?_) hx hy
  · obtain ⟨j, hj, hc⟩ := hc
    exact mem_upper_of_mem_axisSlabCells hneg hdvd hmem hm hj hc
  · obtain ⟨j, hj, hc⟩ := hc
    exact mem_upper_of_mem_axisSlabCells hneg hdvd hmem hm hj hc
  · obtain ⟨j, hj, hu⟩ := hu
    exact mem_upper_of_mem_axisSlabSites hneg hdvd hmem hm hj hu
  · obtain ⟨j, hj, hu⟩ := hu
    rw [axisLevelGauge_seam_of_lt hdvd hm hj hu]
  · obtain ⟨j, hj, hu⟩ := hu
    rw [axisLevelGauge_seam_of_ge hdvd hm (j := 2 * N - 1 - j) (by omega) (by omega)
      (mem_axisSlabSites_of_reflect hneg hdvd hmem hm (by omega) hu)]
  · obtain ⟨j, hj, hu⟩ := hu
    exact gauge_axisOf_of_mem_axisSlabSites hneg hdvd hmem hm (by omega) hu
  · obtain ⟨j, hj, hu⟩ := hu
    exact gauge_axisOf_of_mem_axisSlabSites hneg hdvd hmem hm (j := 2 * N - 1 - j)
      (by omega) (mem_axisSlabSites_of_reflect hneg hdvd hmem hm (by omega) hu)

omit [Fintype ((Fin (n + 1) → ℤ) ⧸ Γ)] [Fintype s] [DecidableEq s]
  [LinearOrder ((((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))) × s)] in
open Classical in
/-- The reflection in the coordinate mirror reverses the coordinate step. -/
theorem signedPerm_axisOf_smul_axisStep (g : ℕ) :
    (axisOf μ hneg hdvd hmem).toChamberSplit.refl.signedPerm • axisStep μ g = -axisStep μ g := by
  have hself (v : Fin (n + 1) → ℤ) (hv : v ⬝ᵥ v ∣ 2) : SignedPerm.reflection v hv • v = -v := by
    rw [SignedPerm.reflection_smul (R := ℤ)]
    simp only [Int.cast_id, Int.ediv_mul_cancel hv]
    rw [two_smul]
    abel
  have hn : (axisOf μ hneg hdvd hmem).toChamberSplit.normal = Pi.single μ 1 := rfl
  rw [axisStep, smul_comm, (axisOf μ hneg hdvd hmem).toChamberSplit.signedPerm_eq, ← hn, hself,
    smul_neg]

omit [NeZero m] [Fintype s] [DecidableEq s]
  [LinearOrder ((((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))) × s)] in
include hmem in
open Classical in
/-- The translation by one coordinate slab has order `2N`: `2N g e_μ = 2m e_μ ∈ Γ`. -/
theorem axisShiftAut_pow {g N : ℕ} (hm : m = N * g) :
    axisShiftAut (s := s) (r := r) (Γ := Γ) μ g ^ (2 * N) = 1 := by
  have ha : (2 * N) • QuotientAddGroup.mk' Γ (axisStep μ g) = 0 := by
    rw [← map_nsmul, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
    convert hmem using 1
    rw [axisStep, ← natCast_zsmul, smul_smul, hm]
    push_cast
    ring_nf
  rw [axisShiftAut, inv_pow, shiftAut_pow, ha, shiftAut_zero, inv_one]

omit [LinearOrder ((((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))) × s)] in
open Classical in
/-- **The reflection inverts the translation by one coordinate slab**: `Θ T Θ = T⁻¹`. -/
theorem axisReflectAut_mul_axisShiftAut_mul_axisReflectAut (g : ℕ) :
    axisReflectAut hneg hdvd hmem hγ hγγ * axisShiftAut (s := s) (r := r) μ g *
      axisReflectAut hneg hdvd hmem hγ hγγ = (axisShiftAut (s := s) (r := r) μ g)⁻¹ := by
  have h0 : QuotientAddGroup.mk' Γ (-axisStep μ g) + QuotientAddGroup.mk' Γ (axisStep μ g) =
      0 := by
    rw [← map_add, neg_add_cancel, map_zero]
  have h1 : shiftAut (s := s) (p := QuotientAddGroup.mk' Γ) (r := r)
      (QuotientAddGroup.mk' Γ (-axisStep μ g)) *
      shiftAut (QuotientAddGroup.mk' Γ (axisStep μ g)) = 1 := by
    rw [shiftAut_mul, h0, shiftAut_zero]
  have h4 : (axisOf μ hneg hdvd hmem).toChamberSplit.refl.signedPerm • (-axisStep μ g) =
      axisStep μ g := by
    rw [smul_neg, signedPerm_axisOf_smul_axisStep hneg hdvd hmem, neg_neg]
  have h3 := LatticeReflection.reflectAut_mul_shiftAut_mul_reflectAut
    (axisOf μ hneg hdvd hmem).toChamberSplit.refl (r := r) (s := s)
    (axisOf μ hneg hdvd hmem).toChamberSplit.normal_dvd hγ hγγ (-axisStep μ g)
  -- term mode: rewriting inside the automorphisms of the insertions is slow
  exact (congrArg (fun x ↦ (axisOf μ hneg hdvd hmem).toChamberSplit.refl.reflectAut
    (axisOf μ hneg hdvd hmem).toChamberSplit.normal_dvd
    (r := r) hγ hγγ * x * (axisOf μ hneg hdvd hmem).toChamberSplit.refl.reflectAut
      (axisOf μ hneg hdvd hmem).toChamberSplit.normal_dvd
      (r := r) hγ hγγ) (eq_inv_of_mul_eq_one_left h1).symm).trans
        ((h3.trans (congrArg (shiftAut (s := s) (p := QuotientAddGroup.mk' Γ) (r := r))
          (congrArg (QuotientAddGroup.mk' Γ) h4))).trans (inv_inv _).symm)

open Classical in
/-- **The placed letters of the upper half are local in the upper open coordinate slabs.** -/
theorem isLocalIns_prod_axisSlabPlace {g N : ℕ} [NeZero N] (hm : m = N * g)
    {Y : ZMod (2 * N) → ConfigEven s (QuotientAddGroup.mk' Γ) r}
    (hY : ∀ j, AxisSlabLocal hdvd s r g 0 (Y j)) (b : ZMod (2 * N) → ZMod (2 * N) × Bool) :
    IsLocalIns {c | ∃ j, j + 1 ≤ N ∧ c ∈ axisSlabCells hdvd g j}
      {c | ∃ j, j + 1 ≤ N ∧ c ∈ axisSlabCells hdvd g j}
      {u | ∃ j, j + 1 ≤ N ∧ u ∈ axisSlabSites hdvd g j}
      (∏ z ∈ torusPosFinset N, slabPlace (𝒜 := ConfigEven s (QuotientAddGroup.mk' Γ) r)
        (axisShiftAut (s := s) (r := r) μ g)
          (axisReflectAut hneg hdvd hmem hγ hγγ) Y z (b z)) := by
  refine (isLocalIns_prod (torusPosFinset N)
    (R₁ := fun z ↦ axisSlabCells hdvd g z.val)
    (R₂ := fun z ↦ axisSlabCells hdvd g z.val)
    (U := fun z ↦ axisSlabSites hdvd g z.val)
    fun z _ ↦ axisSlabLocal_slabPlace hneg hdvd hmem hγ hγγ hm (NeZero.pos N) hY z (b z)).mono
      ?_ ?_ ?_ <;>
  · intro c hc
    simp only [Set.mem_iUnion] at hc
    obtain ⟨z, hz, hc⟩ := hc
    exact ⟨z.val, Nat.succ_le_of_lt (mem_torusPosFinset.1 hz), hc⟩

open Classical in
/-- **The functional of a product of placed letters is invariant under the translation by one
coordinate slab.** -/
theorem chamberFunctional_axisShiftAut_prod_slabPlace {g N : ℕ} [NeZero N]
    (hm : m = N * g) {w : Fin (n + 2) → ℝ} {ρ : ℝ} (M : ℝ)
    {τ₀ : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) 1 → Circle}
    (hτ₀T : pullbackLinkField (p := QuotientAddGroup.mk' Γ) (p' := QuotientAddGroup.mk' Γ)
      (LatticeIsometry.translate _ (QuotientAddGroup.mk' Γ (axisStep μ g))) τ₀ = τ₀)
    (hr : 0 < r) {Y : ZMod (2 * N) → ConfigEven s (QuotientAddGroup.mk' Γ) r}
    (hY : ∀ j, AxisSlabLocal hdvd s r g 0 (Y j)) (α : ZMod (2 * N) → ZMod (2 * N) × Bool) :
    chamberFunctional (QuotientAddGroup.mk' Γ) γ w ρ M (τ₀ * axisCoordSeam μ hdvd) r
        (fun c ↦ (axisShiftAut (s := s) (r := r) μ g
          (∏ z, slabPlace (𝒜 := ConfigEven s (QuotientAddGroup.mk' Γ) r)
            (axisShiftAut (s := s) (r := r) μ g)
              (axisReflectAut hneg hdvd hmem hγ hγγ) Y z (α z)) c : _)) =
      chamberFunctional (QuotientAddGroup.mk' Γ) γ w ρ M (τ₀ * axisCoordSeam μ hdvd) r
        (fun c ↦ ((∏ z, slabPlace (𝒜 := ConfigEven s (QuotientAddGroup.mk' Γ) r)
          (axisShiftAut (s := s) (r := r) μ g)
            (axisReflectAut hneg hdvd hmem hγ hγγ) Y z (α z)) c : _)) := by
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
          (axisReflectAut hneg hdvd hmem hγ hγγ) Y z (α z)) =
      ∏ z, slabPlace (𝒜 := ConfigEven s (QuotientAddGroup.mk' Γ) r)
        (axisShiftAut (s := s) (r := r) μ g)
          (axisReflectAut hneg hdvd hmem hγ hγγ) Y (z - 1) (α z) :=
    (map_prod _ _ _).trans (Finset.prod_congr rfl fun z _ ↦
      (slabPlace_sub_one (axisShiftAut_pow hmem hm) Y z (α z)).symm)
  -- term mode: rewriting inside the functional of the insertions is slow
  exact (congrArg Zf hTX).trans ((chamberFunctional_axisShift_prod hdvd hm hg hτ₀T w ρ M hr
    Finset.univ _ fun z _ ↦ ⟨(z - 1).val, Nat.succ_le_of_lt (z - 1).val_lt,
      axisSlabLocal_slabPlace hneg hdvd hmem hγ hγγ hm hN hY (z - 1) (α z)⟩).symm.trans
        ((congrArg (fun G ↦ Zf (shiftAut (QuotientAddGroup.mk' Γ (axisStep μ g)) G))
          hTX.symm).trans
            (congrArg Zf (MulAut.apply_inv_self _ (shiftAut (s := s) (p := QuotientAddGroup.mk' Γ)
              (r := r) (QuotientAddGroup.mk' Γ (axisStep μ g))) _))))

open Classical in
/-- **The chessboard estimate in a coordinate direction** of a lattice with `2m ∣ γ_μ` on `Γ`,
`2m e_μ ∈ Γ`, `m = N g`, invariant under the negation of `x_μ`: for a background `τ₀`
invariant under the reflection in `x_μ = 0` and the translation by `g e_μ`, and even insertions
`Y_z` local in the open slab `0 < x_μ < g`, `‖Z(∏_z T^{-z} Y_z)‖^{2N} ≤ ∏_z ‖Z(Fold Y_z)‖` for
the functional `Z` with background `τ₀ · axisCoordSeam`. -/
theorem norm_chamberFunctional_prod_pow_le_prod_slabFold_axis {g N : ℕ} [NeZero N]
    (hm : m = N * g) {w : Fin (n + 2) → ℝ} {ρ : ℝ} (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1)
    (M : ℝ) {τ₀ : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) 1 → Circle}
    (hτ₀ : reflectLinkField (axisOf μ hneg hdvd hmem).photon.toLatticeReflection τ₀ = τ₀)
    (hτ₀T : pullbackLinkField (p := QuotientAddGroup.mk' Γ) (p' := QuotientAddGroup.mk' Γ)
      (LatticeIsometry.translate _ (QuotientAddGroup.mk' Γ (axisStep μ g))) τ₀ = τ₀)
    (hr : 0 < r) {Y : ZMod (2 * N) → ConfigEven s (QuotientAddGroup.mk' Γ) r}
    (hY : ∀ j, AxisSlabLocal hdvd s r g 0 (Y j)) :
    ‖chamberFunctional (QuotientAddGroup.mk' Γ) γ w ρ M (τ₀ * axisCoordSeam μ hdvd) r
        (fun c ↦ ((∏ z : ZMod (2 * N),
          ((axisShiftAut (s := s) (r := r) μ g)⁻¹ ^ z.val) (Y z)) c : _))‖ ^ (2 * N) ≤
      ∏ z : ZMod (2 * N), ‖chamberFunctional (QuotientAddGroup.mk' Γ) γ w ρ M
        (τ₀ * axisCoordSeam μ hdvd) r (fun c ↦ (slabFold
          (𝒜 := ConfigEven s (QuotientAddGroup.mk' Γ) r) N
          (axisShiftAut (s := s) (r := r) μ g)
          (axisReflectAut hneg hdvd hmem hγ hγγ) (Y z) c : _))‖ :=
  norm_pow_prod_le_prod_slabFold (axisShiftAut_pow hmem hm)
    ((axisOf μ hneg hdvd hmem).toChamberSplit.refl.reflectAut_mul_self
      (axisOf μ hneg hdvd hmem).toChamberSplit.normal_dvd hγ hγγ)
    (axisReflectAut_mul_axisShiftAut_mul_axisReflectAut hneg hdvd hmem hγ hγγ g)
    (fun G ↦ chamberFunctional (QuotientAddGroup.mk' Γ) γ w ρ M (τ₀ * axisCoordSeam μ hdvd) r
      (fun c ↦ (G c : _))) Y
    (chamberFunctional_axisShiftAut_prod_slabPlace hneg hdvd hmem hγ hγγ hm M hτ₀T hr hY)
    (fun α β ↦ norm_chamberFunctional_axisReflectAut_mul_sq_le hneg hdvd hmem hγ hγγ hm hw hρ M
      hτ₀ hr (isLocalIns_prod_axisSlabPlace hneg hdvd hmem hγ hγγ hm hY α)
      (isLocalIns_prod_axisSlabPlace hneg hdvd hmem hγ hγγ hm hY β))

end AxisChessboard

end AffineSignedPerm

/-! ### The direction `x₂` of the rectangular diagonal torus `D(a, b, c)` -/

namespace LatticeGauge

variable {n : ℕ} {Γ : AddSubgroup (Fin (n + 1) → ℤ)} {μ τ σ : Fin (n + 1)}
  (hneg : Γ.map (axisNeg μ).toAddMonoidHom = Γ)

/-- The coordinate reflection preserves a diagonal coordinate transverse to it. -/
theorem diagCoord_axisRefl {m' : ℕ} {k : ℤ} (hd : ∀ γ ∈ Γ, (2 * m' : ℤ) ∣ γ τ - γ σ)
    (hμτ : μ ≠ τ) (hμσ : μ ≠ σ) (x : (Fin (n + 1) → ℤ) ⧸ Γ) :
    diagCoord τ σ k hd (axisRefl μ hneg x) = diagCoord τ σ k hd x := by
  induction x using QuotientAddGroup.induction_on with
  | H y =>
    rw [axisRefl_mk, diagCoord_mk, diagCoord_mk, axisNeg_apply, axisNeg_apply,
      ite_eq_right hμτ.symm, ite_eq_right hμσ.symm]

/-- The coordinate reflection preserves an antidiagonal coordinate transverse to it. -/
theorem antidiagCoord_axisRefl {m' : ℕ} {k : ℤ} (hd : ∀ γ ∈ Γ, (2 * m' : ℤ) ∣ γ τ + γ σ)
    (hμτ : μ ≠ τ) (hμσ : μ ≠ σ) (x : (Fin (n + 1) → ℤ) ⧸ Γ) :
    antidiagCoord τ σ k hd (axisRefl μ hneg x) = antidiagCoord τ σ k hd x := by
  induction x using QuotientAddGroup.induction_on with
  | H y =>
    rw [axisRefl_mk, antidiagCoord_mk, antidiagCoord_mk, axisNeg_apply, axisNeg_apply,
      ite_eq_right hμτ.symm, ite_eq_right hμσ.symm]

/-- The translation along `e_μ` preserves a transverse diagonal seam. -/
theorem pullbackLinkField_translate_axisStep_diagCoordSeam {m' : ℕ}
    (hd : ∀ γ ∈ Γ, (2 * m' : ℤ) ∣ γ τ - γ σ) (hμτ : μ ≠ τ) (hμσ : μ ≠ σ) (g : ℕ) :
    pullbackLinkField (p := QuotientAddGroup.mk' Γ) (p' := QuotientAddGroup.mk' Γ)
        (LatticeIsometry.translate _ (QuotientAddGroup.mk' Γ (axisStep μ g)))
        (diagCoordSeam τ σ hd) = diagCoordSeam τ σ hd := by
  funext l
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective l
  rw [pullbackLinkField_translate_linkEquiv, diagCoordSeam_linkEquiv, diagCoordSeam_linkEquiv,
    QuotientAddGroup.mk'_apply, diagCoord_add_mk]
  simp [axisStep, Pi.single_eq_of_ne hμτ.symm, Pi.single_eq_of_ne hμσ.symm]

/-- The translation along `e_μ` preserves a transverse antidiagonal seam. -/
theorem pullbackLinkField_translate_axisStep_antidiagCoordSeam {m' : ℕ}
    (hd : ∀ γ ∈ Γ, (2 * m' : ℤ) ∣ γ τ + γ σ) (hμτ : μ ≠ τ) (hμσ : μ ≠ σ) (g : ℕ) :
    pullbackLinkField (p := QuotientAddGroup.mk' Γ) (p' := QuotientAddGroup.mk' Γ)
        (LatticeIsometry.translate _ (QuotientAddGroup.mk' Γ (axisStep μ g)))
        (antidiagCoordSeam τ σ hd) = antidiagCoordSeam τ σ hd := by
  funext l
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective l
  rw [pullbackLinkField_translate_linkEquiv, antidiagCoordSeam_linkEquiv,
    antidiagCoordSeam_linkEquiv, QuotientAddGroup.mk'_apply, antidiagCoord_add_mk]
  simp [axisStep, Pi.single_eq_of_ne hμτ.symm, Pi.single_eq_of_ne hμσ.symm]

end LatticeGauge

namespace AffineSignedPerm.MirrorHeight

open LatticeGauge

variable {n : ℕ} {Γ : AddSubgroup (Fin (n + 1) → ℤ)} {μ τ σ : Fin (n + 1)} {m : ℕ} [NeZero m]
  (hneg : Γ.map (axisNeg μ).toAddMonoidHom = Γ) (hdvd : ∀ γ ∈ Γ, ((2 * m : ℕ) : ℤ) ∣ γ μ)
  (hmem : ((2 * m : ℕ) : ℤ) • (Pi.single μ 1 : Fin (n + 1) → ℤ) ∈ Γ)

open Classical in
omit [NeZero m] in
theorem axisOf_refl_sign [NeZero m] (ν : Fin (n + 1)) :
    (axisOf μ hneg hdvd hmem).photon.toLatticeReflection.sign ν = if ν = μ then -1 else 1 :=
  rfl

open Classical in
omit [NeZero m] in
theorem axisOf_refl_dirs [NeZero m] (ν : Fin (n + 1)) :
    (axisOf μ hneg hdvd hmem).photon.toLatticeReflection.dirs ν = ν :=
  rfl

open Classical in
omit [NeZero m] in
theorem axisOf_refl_toFun [NeZero m] (x : (Fin (n + 1) → ℤ) ⧸ Γ) :
    (axisOf μ hneg hdvd hmem).photon.toLatticeReflection.toFun x = axisRefl μ hneg x :=
  rfl

open Classical in
/-- The coordinate reflection preserves a transverse diagonal seam. -/
theorem reflectLinkField_axisOf_diagCoordSeam {m' : ℕ} (hd : ∀ γ ∈ Γ, (2 * m' : ℤ) ∣ γ τ - γ σ)
    (hμτ : μ ≠ τ) (hμσ : μ ≠ σ) :
    reflectLinkField (axisOf μ hneg hdvd hmem).photon.toLatticeReflection (diagCoordSeam τ σ hd) =
      diagCoordSeam τ σ hd := by
  funext l
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective l
  rw [reflectLinkField_linkEquiv, diagCoordSeam_linkEquiv, diagCoordSeam_linkEquiv]
  simp only [axisOf_refl_sign, axisOf_refl_dirs, axisOf_refl_toFun]
  rcases eq_or_ne ν μ with rfl | hν
  · simp [hμτ, hμσ]
  · have hne : (1 : ℤˣ) ≠ -1 := by decide
    simp only [hν, ite_false, hne, sub_zero, Units.val_one, zpow_one,
      diagCoord_axisRefl hneg hd hμτ hμσ]

open Classical in
/-- The coordinate reflection preserves a transverse antidiagonal seam. -/
theorem reflectLinkField_axisOf_antidiagCoordSeam {m' : ℕ}
    (hd : ∀ γ ∈ Γ, (2 * m' : ℤ) ∣ γ τ + γ σ) (hμτ : μ ≠ τ) (hμσ : μ ≠ σ) :
    reflectLinkField (axisOf μ hneg hdvd hmem).photon.toLatticeReflection
        (antidiagCoordSeam τ σ hd) = antidiagCoordSeam τ σ hd := by
  funext l
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective l
  rw [reflectLinkField_linkEquiv, antidiagCoordSeam_linkEquiv, antidiagCoordSeam_linkEquiv]
  simp only [axisOf_refl_sign, axisOf_refl_dirs, axisOf_refl_toFun]
  rcases eq_or_ne ν μ with rfl | hν
  · simp [hμτ, hμσ]
  · have hne : (1 : ℤˣ) ≠ -1 := by decide
    simp only [hν, ite_false, hne, sub_zero, Units.val_one, zpow_one,
      antidiagCoord_axisRefl hneg hd hμτ hμσ]

end AffineSignedPerm.MirrorHeight

namespace AbelianGauge

open AffineSignedPerm AffineSignedPerm.MirrorHeight LatticeGauge

section DiagonalTorusAxis

variable (a b m : ℕ)

/-- The negation of `x₂` preserves the periods of `D(a, b, c)`. -/
theorem map_diagTorus_axisNeg (c : ℕ) :
    (diagTorus a b c).map (axisNeg (2 : Fin 3)).toAddMonoidHom = diagTorus a b c := by
  ext y
  rw [AddSubgroup.mem_map_equiv, mem_diagTorus, mem_diagTorus]
  have h0 : (axisNeg (2 : Fin 3)).symm y 0 = y 0 := by simp [signedPerm, Pi.mulSingle_apply]
  have h1 : (axisNeg (2 : Fin 3)).symm y 1 = y 1 := by simp [signedPerm, Pi.mulSingle_apply]
  have h2 : (axisNeg (2 : Fin 3)).symm y 2 = -y 2 := by simp [signedPerm, Pi.mulSingle_apply]
  rw [h0, h1, h2, dvd_neg]

/-- `2m e₂` is a period of `D(a, b, 2m)`. -/
theorem smul_axis_mem_diagTorus :
    ((2 * m : ℕ) : ℤ) • (Pi.single (2 : Fin 3) 1 : Fin 3 → ℤ) ∈
      diagTorus a b ((2 * m : ℕ) : ℤ) := by
  rw [mem_diagTorus]
  simp

variable [NeZero m]

open Classical in
/-- **The chessboard estimate in the direction `x₂` of `D(a, b, 2m)`** with the antiperiodic
background, for `m = N · g` and even insertions `Y_z` local in the open slab `0 < x₂ < g`:
`‖Z(∏_z T₂^{-z} Y_z)‖^{2N} ≤ ∏_z ‖Z(Fold₂ Y_z)‖`. -/
theorem norm_chamberFunctional_diagTorus_prod_pow_le_prod_slabFold_axis {g N : ℕ} [NeZero N]
    (hm : m = N * g) [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))]
    {s : Type*} [Fintype s] [DecidableEq s]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)]
    {r : ℝ}
    {γ : Fin 3 → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) {w : Fin 4 → ℝ} {ρ : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (M : ℝ) (hr : 0 < r)
    {Y : ZMod (2 * N) →
      ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    (hY : ∀ j, AxisSlabLocal (dvd_two_of_mem_diagTorus a b (2 * m)) s r g 0 (Y j)) :
    ‖chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
        (diagTorusBackground a b (2 * m) 1 1 1) r
        (fun q ↦ ((∏ z : ZMod (2 * N), ((axisShiftAut (s := s) (r := r) (2 : Fin 3)
          g)⁻¹ ^ z.val) (Y z)) q : _))‖ ^ (2 * N) ≤
      ∏ z : ZMod (2 * N), ‖chamberFunctional
        (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
          (diagTorusBackground a b (2 * m) 1 1 1) r (fun q ↦ (slabFold
          (𝒜 := ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r) N
          (axisShiftAut (s := s) (r := r) (2 : Fin 3) g)
          (axisReflectAut (map_diagTorus_axisNeg a b (2 * m))
            (dvd_two_of_mem_diagTorus a b (2 * m)) (smul_axis_mem_diagTorus a b m) hγ hγγ)
            (Y z) q : _))‖ := by
  have hsplit : diagTorusBackground a b (2 * m) 1 1 1 =
      (diagCoordSeam 0 1 (dvd_sub_of_mem_diagTorus a b (2 * m)) *
        antidiagCoordSeam 0 1 (dvd_add_of_mem_diagTorus a b (2 * m))) *
        axisCoordSeam 2 (dvd_two_of_mem_diagTorus a b (2 * m)) := by
    simp only [diagTorusBackground, zpow_one]
  rw [hsplit]
  refine norm_chamberFunctional_prod_pow_le_prod_slabFold_axis
    (map_diagTorus_axisNeg a b (2 * m)) (dvd_two_of_mem_diagTorus a b (2 * m))
    (smul_axis_mem_diagTorus a b m) hγ hγγ hm hw hρ M ?_ ?_ hr hY
  · rw [reflectLinkField_mul, reflectLinkField_axisOf_diagCoordSeam _ _ _ _ (by decide)
      (by decide), reflectLinkField_axisOf_antidiagCoordSeam _ _ _ _ (by decide) (by decide)]
  · rw [pullbackLinkField_mul,
      pullbackLinkField_translate_axisStep_diagCoordSeam _ (by decide) (by decide),
      pullbackLinkField_translate_axisStep_antidiagCoordSeam _ (by decide) (by decide)]

end DiagonalTorusAxis

end AbelianGauge

end
