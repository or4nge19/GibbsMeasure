/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.ChamberMirrorReflectionPositivity
public import GibbsMeasure.Model.AbelianGauge.ChamberMirrorInvariance

/-!
# The coordinate mirrors of the rectangular torus

On the rectangular torus `∏ᵢ ℤ/Nᵢ` of sides `N : Fin (n + 1) → ℕ` (the coordinate tori
`C(n₁, n₂, n₃)` of LPM1; the cubic torus `(ℤ/L)ⁿ⁺¹` is `N = fun _ ↦ L`), the coordinate mirror
`x_μ = c/2` (`c ∈ ℤ`) and its partner `x_μ = (c + N μ)/2` bound the slab
`c/2 < x_μ < (c + N μ)/2`. Only the side `N μ ≥ 2` of the normal direction enters; every side may
be even or odd. For odd `N μ` exactly one of the two mirrors is a site plane and the other a link
plane (LPM1 §5.3: "its other seam is at `c + n/2`, which belongs to `½ℤ` for both even and odd
`n`"). This file constructs

* the reflection `x_μ ↦ c - x_μ` of the photon cochains (`LatticeReflection.cubicCoord`) and its
  split into the cells of the open slab, the reflected cells, the cells on the mirrors and the cells
  cut by them (`SplitReflection.cubicCoord`, upper cells `cubicUpperCells`, described by the doubled
  height `2 x_μ - c mod 2 N μ`, `cubicHeight`);
* the height data of the mirror (`AffineSignedPerm.MirrorHeight.cubicCoord`): normal `e_μ`, half
  period `N μ` and height `2 x_μ - c mod 2 N μ`;
* reflection positivity and invariance of `chamberLaw` with background `τ₀ · seam`
  (`isReflectionPositiveOn_chamberLaw_cubicCoord`, `measurePreserving_chamberLaw_cubicCoord`), in
  the form of the hypotheses of the eventual torus-to-lattice lemmas.

The projection `ℤⁿ⁺¹ → ∏ᵢ ℤ/Nᵢ` is `cubicProjHom N` (`ChamberMirrorTorus`).

## References

* LPM1 (QED₃ infinite-lattice reflection positivity), §5.3 and Proposition
  `thm:reg-adapted-positivity`.
-/

@[expose] public section

open MeasureTheory CubicalCochain CubicalCell

namespace CubicalCochain

variable {d : ℕ}

/-- **The doubled height** of a site of the rectangular torus of sides `N` over the mirror
`x_μ = c/2`: `2 x_μ - c mod 2 N μ`. -/
def cubicHeight (N : Fin d → ℕ) (μ : Fin d) (c : ℤ) (x : ∀ i, ZMod (N i)) : ZMod (2 * N μ) :=
  2 * ((x μ).val : ZMod (2 * N μ)) - c

namespace LatticeReflection

/-- **The coordinate reflection `x_μ ↦ c - x_μ`** of the rectangular torus of sides `N`, in the
mirror `x_μ = c/2`, on all degrees of cubical cells. -/
def cubicCoord (N : Fin d → ℕ) (μ : Fin d) (c : ℤ) :
    LatticeReflection (X := ∀ i, ZMod (N i)) (Pi.single · 1) where
  toFun x := Function.update x μ (c - x μ)
  dirs := Equiv.refl _
  sign i := if i = μ then -1 else 1
  map_add_step x i := by
    rw [Equiv.refl_apply]
    funext j
    rcases eq_or_ne i μ with rfl | hi
    · rcases eq_or_ne j i with rfl | hj
      · simp only [Pi.add_apply, Function.update_self, Pi.single_eq_same, ↓reduceIte,
          Units.val_neg, Units.val_one, neg_smul, one_smul, Pi.neg_apply]
        ring
      · simp [Function.update_of_ne hj, Pi.single_eq_of_ne hj]
    · rcases eq_or_ne j μ with rfl | hj
      · simp [hi]
      · simp [Function.update_of_ne hj, hi]
  toFun_toFun x := by simp
  dirs_dirs _ := rfl
  sign_dirs _ := rfl

theorem cubicCoord_toFun (N : Fin d → ℕ) (μ : Fin d) (c : ℤ) (x : ∀ i, ZMod (N i)) :
    (cubicCoord N μ c).toFun x = Function.update x μ (c - x μ) := by
  rfl

theorem cubicCoord_dirs (N : Fin d → ℕ) (μ : Fin d) (c : ℤ) :
    (cubicCoord N μ c).dirs = Equiv.refl (Fin d) := by
  rfl

theorem cubicCoord_sign (N : Fin d → ℕ) (μ : Fin d) (c : ℤ) (i : Fin d) :
    (cubicCoord N μ c).sign i = if i = μ then -1 else 1 := by
  rfl

variable {k : ℕ} {N : Fin d → ℕ} {μ : Fin d} {c : ℤ}

/-- The lowest vertex of a reflected cell: the reflected lowest vertex, moved one step back along
`e_μ` for a cell along `e_μ`. -/
theorem cubicCoord_cellMap_site (e : CubicalCell (∀ i, ZMod (N i)) (Fin d) k) :
    ((cubicCoord N μ c).cellMap e).site =
      if μ ∈ (e.dirs : Finset (Fin d)) then (cubicCoord N μ c).toFun e.site - Pi.single μ 1
        else (cubicCoord N μ c).toFun e.site := by
  have hdirs (i : Fin d) :
      (Pi.single ((cubicCoord N μ c).dirs i) 1 : ∀ i, ZMod (N i)) = Pi.single i 1 :=
    rfl
  rw [cellMap_site]
  simp only [cubicCoord_sign, hdirs]
  split_ifs with h <;> simp [Finset.sum_filter, h]

/-- The reflection keeps the directions of a cell. -/
theorem coe_cubicCoord_cellMap_dirs (e : CubicalCell (∀ i, ZMod (N i)) (Fin d) k) :
    (((cubicCoord N μ c).cellMap e).dirs : Finset (Fin d)) = e.dirs := by
  rw [coe_cellMap_dirs, cubicCoord_dirs]
  simp

/-- The orientation sign of the reflection is `-1` on the cells along `e_μ` and `1` on the
others. -/
theorem cubicCoord_orientation (I : Finset (Fin d)) :
    orientation (R := ℤ) (cubicCoord N μ c).dirs (cubicCoord N μ c).sign I =
      if μ ∈ I then -1 else 1 := by
  have hinv (a b : Fin d) : ¬(a < b ∧ b < a) := fun h ↦ lt_asymm h.1 h.2
  simp only [orientation, cubicCoord_dirs, cubicCoord_sign, Equiv.refl_apply, hinv, ite_false,
    Finset.prod_const_one, mul_one]
  simp_rw [apply_ite]
  simp [Finset.prod_ite_eq']

end LatticeReflection

/-! ### Doubled heights -/

section Height

variable {k : ℕ} {N : Fin d → ℕ} {μ : Fin d} [NeZero (N μ)] {c : ℤ}

/-- A unit step along `e_μ` raises the doubled height by `2`. -/
theorem cubicHeight_add_single_self (x : ∀ i, ZMod (N i)) :
    cubicHeight N μ c (x + Pi.single μ 1) = cubicHeight N μ c x + 1 + 1 := by
  have h := ZMod.two_mul_val_add_intCast (x μ) 1
  push_cast at h
  simp only [cubicHeight, Pi.add_apply, Pi.single_eq_same, h]
  ring

omit [NeZero (N μ)] in
/-- A unit step transverse to `e_μ` keeps the doubled height. -/
theorem cubicHeight_add_single_of_ne {j : Fin d} (hj : j ≠ μ) (x : ∀ i, ZMod (N i)) :
    cubicHeight N μ c (x + Pi.single j 1) = cubicHeight N μ c x := by
  simp [cubicHeight, Pi.single_eq_of_ne hj.symm]

/-- The doubled height determines the coordinate `x_μ`. -/
theorem eq_of_cubicHeight_eq {x y : ∀ i, ZMod (N i)}
    (h : cubicHeight N μ c x = cubicHeight N μ c y) : x μ = y μ := by
  have h' := congrArg ZMod.val (sub_left_inj.mp h)
  rw [ZMod.val_two_mul_val, ZMod.val_two_mul_val] at h'
  exact ZMod.val_injective _ (by omega)

/-- The doubled height read mod `N μ`. -/
theorem natCast_val_cubicHeight (x : ∀ i, ZMod (N i)) :
    (((cubicHeight N μ c x).val : ℕ) : ZMod (N μ)) = 2 * x μ - c := by
  rw [← ZMod.cast_eq_val, ← ZMod.castHom_apply (h := dvd_mul_left (N μ) 2)]
  simp only [cubicHeight, map_sub, map_mul, map_ofNat, map_natCast, map_intCast,
    ZMod.natCast_zmod_val]

/-- **The reflection negates the doubled height.** -/
theorem cubicHeight_cubicCoord_toFun (x : ∀ i, ZMod (N i)) :
    cubicHeight N μ c ((LatticeReflection.cubicCoord N μ c).toFun x) = -cubicHeight N μ c x := by
  have hx : (c : ZMod (N μ)) - x μ = ((c - ((x μ).val : ℤ) : ℤ) : ZMod (N μ)) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  simp only [cubicHeight, LatticeReflection.cubicCoord_toFun, Function.update_self, hx,
    ZMod.two_mul_val_intCast]
  push_cast
  ring

/-- **The reflection of cells in doubled heights**: a cell transverse to `e_μ` at height `a` goes
to height `-a`, a cell along `e_μ` from height `a` to `a + 2` goes to the cell from `-a - 2`. -/
theorem cubicHeight_cubicCoord_cellMap (e : CubicalCell (∀ i, ZMod (N i)) (Fin d) k) :
    cubicHeight N μ c ((LatticeReflection.cubicCoord N μ c).cellMap e).site =
      if μ ∈ (e.dirs : Finset (Fin d)) then -(cubicHeight N μ c e.site + 1 + 1)
        else -cubicHeight N μ c e.site := by
  rw [LatticeReflection.cubicCoord_cellMap_site]
  split_ifs
  · have h := cubicHeight_add_single_self (N := N) (μ := μ) (c := c)
      ((LatticeReflection.cubicCoord N μ c).toFun e.site - Pi.single μ 1)
    rw [sub_add_cancel, cubicHeight_cubicCoord_toFun] at h
    linear_combination -h
  · exact cubicHeight_cubicCoord_toFun _

/-- Two steps up in doubled heights, in natural-number coordinates. -/
theorem val_cubicHeight_add_single_self (x : ∀ i, ZMod (N i)) :
    (cubicHeight N μ c (x + Pi.single μ 1)).val =
      if (cubicHeight N μ c x).val + 2 < 2 * N μ then (cubicHeight N μ c x).val + 2
        else (cubicHeight N μ c x).val + 2 - 2 * N μ := by
  rw [cubicHeight_add_single_self]
  have h1 := ZMod.val_add_one_eq_ite (cubicHeight N μ c x)
  have h2 := ZMod.val_add_one_eq_ite (cubicHeight N μ c x + 1)
  have := (cubicHeight N μ c x).val_lt
  split_ifs at h1 h2 ⊢ <;> omega

/-- **The reflection of cells in natural-number doubled heights**: a cell along `e_μ` from height
`a` goes to the cell from `2 N μ - 2 - a` (from `2 N μ - 1` if `a = 2 N μ - 1`), a cell transverse
to `e_μ` at height `a` to the cell at `2 N μ - a` (at `0` if `a = 0`). -/
theorem val_cubicHeight_cubicCoord_cellMap (e : CubicalCell (∀ i, ZMod (N i)) (Fin d) k) :
    (cubicHeight N μ c ((LatticeReflection.cubicCoord N μ c).cellMap e).site).val =
      if μ ∈ (e.dirs : Finset (Fin d)) then
        (if (cubicHeight N μ c e.site).val + 2 ≤ 2 * N μ then
          2 * N μ - 2 - (cubicHeight N μ c e.site).val else 2 * N μ - 1)
      else if (cubicHeight N μ c e.site).val = 0 then 0
        else 2 * N μ - (cubicHeight N μ c e.site).val := by
  rw [cubicHeight_cubicCoord_cellMap]
  have h1 := ZMod.val_add_one_eq_ite (cubicHeight N μ c e.site)
  have h2 := ZMod.val_add_one_eq_ite (cubicHeight N μ c e.site + 1)
  have h3 := ZMod.val_neg_eq_ite (cubicHeight N μ c e.site + 1 + 1)
  have h4 := ZMod.val_neg_eq_ite (cubicHeight N μ c e.site)
  have := (cubicHeight N μ c e.site).val_lt
  split_ifs at h1 h2 h3 h4 ⊢ <;> omega

/-- A cell is fixed by the reflection iff its doubled height is. -/
theorem cubicCoord_cellMap_eq_self_iff_cubicHeight
    (e : CubicalCell (∀ i, ZMod (N i)) (Fin d) k) :
    (LatticeReflection.cubicCoord N μ c).cellMap e = e ↔
      cubicHeight N μ c ((LatticeReflection.cubicCoord N μ c).cellMap e).site =
        cubicHeight N μ c e.site := by
  refine ⟨fun h ↦ by rw [h], fun h ↦ CubicalCell.ext ?_ ?_⟩
  · funext i
    rcases eq_or_ne i μ with rfl | hi
    · exact eq_of_cubicHeight_eq h
    · rw [LatticeReflection.cubicCoord_cellMap_site]
      split_ifs <;>
        simp [LatticeReflection.cubicCoord_toFun, Function.update_of_ne hi,
          Pi.single_eq_of_ne hi]
  · exact Subtype.ext (LatticeReflection.coe_cubicCoord_cellMap_dirs e)

/-- **The cells fixed by the reflection**: the cells along `e_μ` from doubled height `N μ - 1` or
`2 N μ - 1`, and the cells transverse to `e_μ` at doubled height `0` or `N μ`. -/
theorem cubicCoord_cellMap_eq_self_iff (e : CubicalCell (∀ i, ZMod (N i)) (Fin d) k) :
    (LatticeReflection.cubicCoord N μ c).cellMap e = e ↔
      if μ ∈ (e.dirs : Finset (Fin d)) then
        (cubicHeight N μ c e.site).val + 1 = N μ ∨
          (cubicHeight N μ c e.site).val + 1 = 2 * N μ
      else (cubicHeight N μ c e.site).val = 0 ∨ (cubicHeight N μ c e.site).val = N μ := by
  rw [cubicCoord_cellMap_eq_self_iff_cubicHeight, ← (ZMod.val_injective (2 * N μ)).eq_iff,
    val_cubicHeight_cubicCoord_cellMap]
  have := (cubicHeight N μ c e.site).val_lt
  split_ifs <;> omega

/-- **The boundary cells**: the cells transverse to `e_μ` at doubled height `0` or `N μ`, i.e. in
one of the two mirrors `x_μ = c/2`, `x_μ = (c + N μ)/2`. -/
theorem mem_cubicCoord_boundary_iff (e : CubicalCell (∀ i, ZMod (N i)) (Fin d) k) :
    e ∈ (LatticeReflection.cubicCoord N μ c).boundary k ↔
      μ ∉ (e.dirs : Finset (Fin d)) ∧
        ((cubicHeight N μ c e.site).val = 0 ∨ (cubicHeight N μ c e.site).val = N μ) := by
  constructor
  · rintro ⟨h1, h2⟩
    rw [LatticeReflection.cubicCoord_orientation] at h2
    have hμ : μ ∉ (e.dirs : Finset (Fin d)) := fun hμ ↦ by
      rw [ite_eq_left hμ] at h2
      norm_num at h2
    rw [cubicCoord_cellMap_eq_self_iff, ite_eq_right hμ] at h1
    exact ⟨hμ, h1⟩
  · rintro ⟨hμ, h⟩
    refine ⟨(cubicCoord_cellMap_eq_self_iff e).mpr ?_, ?_⟩
    · rwa [ite_eq_right hμ]
    · rw [LatticeReflection.cubicCoord_orientation, ite_eq_right hμ]

/-- **The cut cells**: the cells along `e_μ` from doubled height `N μ - 1` or `2 N μ - 1`, i.e.
crossing one of the two mirrors. -/
theorem mem_cubicCoord_cut_iff (e : CubicalCell (∀ i, ZMod (N i)) (Fin d) k) :
    e ∈ (LatticeReflection.cubicCoord N μ c).cut k ↔
      μ ∈ (e.dirs : Finset (Fin d)) ∧
        ((cubicHeight N μ c e.site).val + 1 = N μ ∨
          (cubicHeight N μ c e.site).val + 1 = 2 * N μ) := by
  constructor
  · rintro ⟨h1, h2⟩
    rw [LatticeReflection.cubicCoord_orientation] at h2
    have hμ : μ ∈ (e.dirs : Finset (Fin d)) := by
      by_contra hμ
      rw [ite_eq_right hμ] at h2
      norm_num at h2
    rw [cubicCoord_cellMap_eq_self_iff, ite_eq_left hμ] at h1
    exact ⟨hμ, h1⟩
  · rintro ⟨hμ, h⟩
    refine ⟨(cubicCoord_cellMap_eq_self_iff e).mpr ?_, ?_⟩
    · rwa [ite_eq_left hμ]
    · rw [LatticeReflection.cubicCoord_orientation, ite_eq_left hμ]

end Height

/-- **The upper cells of the coordinate mirror** `x_μ = c/2` of the rectangular torus of sides
`N`: the cells whose relative interiors lie in the open slab `c/2 < x_μ < (c + N μ)/2`, i.e. in
doubled heights: a cell along `e_μ` from height `a` to `a + 2` with `a + 2 ≤ N μ`, and a cell
transverse to `e_μ` at height `a` with `0 < a < N μ`. -/
def cubicUpperCells (N : Fin d → ℕ) (μ : Fin d) (c : ℤ) (k : ℕ) :
    Set (CubicalCell (∀ i, ZMod (N i)) (Fin d) k) :=
  {e | if μ ∈ (e.dirs : Finset (Fin d)) then (cubicHeight N μ c e.site).val + 2 ≤ N μ
    else 0 < (cubicHeight N μ c e.site).val ∧ (cubicHeight N μ c e.site).val < N μ}

section Upper

variable {k : ℕ} {N : Fin d → ℕ} {μ : Fin d} [NeZero (N μ)] {c : ℤ}

/-- **The closed slab**: the upper and boundary cells are the cells along `e_μ` from doubled
height `a` with `a + 2 ≤ N μ` and the cells transverse to `e_μ` at doubled height `a ≤ N μ`. -/
theorem mem_cubicUpperCells_union_boundary_iff (e : CubicalCell (∀ i, ZMod (N i)) (Fin d) k) :
    e ∈ cubicUpperCells N μ c k ∪ (LatticeReflection.cubicCoord N μ c).boundary k ↔
      if μ ∈ (e.dirs : Finset (Fin d)) then (cubicHeight N μ c e.site).val + 2 ≤ N μ
        else (cubicHeight N μ c e.site).val ≤ N μ := by
  rw [Set.mem_union, mem_cubicCoord_boundary_iff]
  change (if μ ∈ (e.dirs : Finset (Fin d)) then (cubicHeight N μ c e.site).val + 2 ≤ N μ
    else 0 < (cubicHeight N μ c e.site).val ∧ (cubicHeight N μ c e.site).val < N μ) ∨ _ ↔ _
  by_cases hμ : μ ∈ (e.dirs : Finset (Fin d))
  · simp only [hμ, ↓reduceIte, not_true_eq_false, false_and, or_false]
  · simp only [hμ, ↓reduceIte, not_false_eq_true, true_and]
    omega

/-- **The reflected upper cells** in doubled heights. -/
theorem cubicCoord_cellMap_mem_cubicUpperCells_iff
    (e : CubicalCell (∀ i, ZMod (N i)) (Fin d) k) :
    (LatticeReflection.cubicCoord N μ c).cellMap e ∈ cubicUpperCells N μ c k ↔
      if μ ∈ (e.dirs : Finset (Fin d)) then
        N μ ≤ (cubicHeight N μ c e.site).val ∧ (cubicHeight N μ c e.site).val + 2 ≤ 2 * N μ
      else N μ < (cubicHeight N μ c e.site).val := by
  change (if μ ∈ (((LatticeReflection.cubicCoord N μ c).cellMap e).dirs : Finset (Fin d)) then
      _ else _) ↔ _
  rw [LatticeReflection.coe_cubicCoord_cellMap_dirs, val_cubicHeight_cubicCoord_cellMap]
  have := (cubicHeight N μ c e.site).val_lt
  split_ifs <;> omega

omit [NeZero (N μ)] in
/-- A face across a direction other than `e_μ` has the doubled height of its cell. -/
theorem cubicHeight_face_of_ne {e : CubicalCell (∀ i, ZMod (N i)) (Fin d) (k + 1)}
    {j : (e.dirs : Finset (Fin d))} (hj : (j : Fin d) ≠ μ) (b : Bool) :
    cubicHeight N μ c (e.face (Pi.single · 1) j b).site = cubicHeight N μ c e.site := by
  cases b
  · rfl
  · simp [cubicHeight_add_single_of_ne hj]

/-- **The closed slab is closed under faces.** -/
theorem face_mem_cubicUpperCells_union_boundary
    {e : CubicalCell (∀ i, ZMod (N i)) (Fin d) (k + 1)}
    (he : e ∈ cubicUpperCells N μ c (k + 1) ∪
      (LatticeReflection.cubicCoord N μ c).boundary (k + 1))
    (j : (e.dirs : Finset (Fin d))) (b : Bool) :
    e.face (Pi.single · 1) j b ∈
      cubicUpperCells N μ c k ∪ (LatticeReflection.cubicCoord N μ c).boundary k := by
  rw [mem_cubicUpperCells_union_boundary_iff] at he ⊢
  rw [face_dirs]
  by_cases hj : (j : Fin d) = μ
  · have hμ : μ ∈ (e.dirs : Finset (Fin d)) := hj ▸ j.2
    rw [ite_eq_left hμ] at he
    rw [ite_eq_right (by simp [hj])]
    cases b
    · simp only [face_site, Bool.false_eq_true, ↓reduceIte]
      omega
    · simp only [face_site, ↓reduceIte]
      rw [hj, val_cubicHeight_add_single_self]
      split_ifs <;> omega
  · have hmem : μ ∈ (e.dirs : Finset (Fin d)).erase j ↔ μ ∈ (e.dirs : Finset (Fin d)) := by
      simp [Ne.symm hj]
    rw [cubicHeight_face_of_ne hj]
    simpa only [hmem] using he

/-- **A cell with a cut face is cut.** -/
theorem mem_cubicCoord_cut_of_face_mem {e : CubicalCell (∀ i, ZMod (N i)) (Fin d) (k + 1)}
    (j : (e.dirs : Finset (Fin d))) (b : Bool)
    (h : e.face (Pi.single · 1) j b ∈ (LatticeReflection.cubicCoord N μ c).cut k) :
    e ∈ (LatticeReflection.cubicCoord N μ c).cut (k + 1) := by
  rw [mem_cubicCoord_cut_iff] at h ⊢
  rw [face_dirs, Finset.mem_erase] at h
  rw [cubicHeight_face_of_ne h.1.1.symm] at h
  exact ⟨h.1.2, h.2⟩

/-- **A cut cell has incidence `0` with every boundary cell.** For `N μ ≥ 2` no face of a cut
cell is a boundary cell; for `N μ = 1` the two faces of a cut cell across `e_μ` coincide, and its
other faces are along `e_μ`, hence not boundary cells. -/
theorem coboundary_single_eq_zero_of_mem_cut_of_mem_boundary
    {σ : CubicalCell (∀ i, ZMod (N i)) (Fin d) (k + 1)}
    {e : CubicalCell (∀ i, ZMod (N i)) (Fin d) k}
    (hσ : σ ∈ (LatticeReflection.cubicCoord N μ c).cut (k + 1))
    (he : e ∈ (LatticeReflection.cubicCoord N μ c).boundary k) :
    coboundary (Pi.single · 1) k
      (Pi.single e 1 : CubicalCell (∀ i, ZMod (N i)) (Fin d) k → ℤ) σ = 0 := by
  rcases Nat.lt_or_ge (N μ) 2 with hN | hN
  · have hsub : Subsingleton (ZMod (N μ)) :=
      ZMod.subsingleton_iff.mpr (by have := NeZero.pos (N μ); omega)
    rw [mem_cubicCoord_cut_iff] at hσ
    rw [mem_cubicCoord_boundary_iff] at he
    rw [coboundary_eq_sum_faces]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : (j : Fin d) = μ
    · rw [show σ.face (Pi.single · 1) j true = σ.face (Pi.single · 1) j false from
        CubicalCell.ext ?_ rfl, sub_self, mul_zero]
      simp only [face_site, ↓reduceIte, Bool.false_eq_true]
      funext i
      rcases eq_or_ne i μ with rfl | hi
      · exact Subsingleton.elim _ _
      · rw [Pi.add_apply, Pi.single_eq_of_ne (hj ▸ hi), add_zero]
    · have hne (b : Bool) : σ.face (Pi.single · 1) j b ≠ e := fun h ↦ he.1 <| by
        rw [← h, face_dirs]
        exact Finset.mem_erase.mpr ⟨Ne.symm hj, hσ.1⟩
      rw [Pi.single_eq_of_ne (hne true), Pi.single_eq_of_ne (hne false), sub_self, mul_zero]
  · by_contra h
    obtain ⟨j, b, rfl⟩ := exists_face_of_coboundary_single_ne_zero h
    rw [mem_cubicCoord_cut_iff] at hσ
    rw [mem_cubicCoord_boundary_iff, face_dirs] at he
    have hj : (j : Fin d) = μ := by
      by_contra hj
      exact he.1 (Finset.mem_erase.mpr ⟨Ne.symm hj, hσ.1⟩)
    have := (cubicHeight N μ c σ.site).val_lt
    cases b
    · simp only [face_site, Bool.false_eq_true, ↓reduceIte] at he
      omega
    · simp only [face_site, ↓reduceIte] at he
      rw [hj, val_cubicHeight_add_single_self] at he
      by_cases h4 : (cubicHeight N μ c σ.site).val + 2 < 2 * N μ
      · rw [ite_eq_left h4] at he
        omega
      · rw [ite_eq_right h4] at he
        omega

end Upper

namespace SplitReflection

/-- **The coordinate mirror `x_μ = c/2` of the rectangular torus of sides `N` is split** in every
dimension and degree, for every side `N μ ≥ 1` of the normal direction and every `c`. -/
def cubicCoord (N : Fin d → ℕ) (μ : Fin d) [NeZero (N μ)] (c : ℤ) :
    SplitReflection (X := ∀ i, ZMod (N i)) (Pi.single · 1) where
  toLatticeReflection := LatticeReflection.cubicCoord N μ c
  upper := cubicUpperCells N μ c
  cellMap_not_mem_upper {k} {e} h h' := by
    have h₁ : e ∈ cubicUpperCells N μ c k := h
    have h₂ := (cubicCoord_cellMap_mem_cubicUpperCells_iff e).mp h'
    change (if μ ∈ (e.dirs : Finset (Fin d)) then _ else _) at h₁
    split_ifs at h₁ h₂ <;> omega
  mem_upper_or_cellMap_mem_upper {k} {e} he := by
    rw [Ne, cubicCoord_cellMap_eq_self_iff] at he
    rw [cubicCoord_cellMap_mem_cubicUpperCells_iff]
    change (if μ ∈ (e.dirs : Finset (Fin d)) then _ else _) ∨ _
    have := (cubicHeight N μ c e.site).val_lt
    split_ifs at he ⊢ <;> omega
  incidence_upper hσ hc := by
    by_contra h
    obtain ⟨j, b, rfl⟩ := exists_face_of_coboundary_single_ne_zero h
    exact hc (face_mem_cubicUpperCells_union_boundary hσ j b)
  incidence_cut hσ he := coboundary_single_eq_zero_of_mem_cut_of_mem_boundary hσ he
  incidence_not_cut hσ hc := by
    by_contra h
    obtain ⟨j, b, rfl⟩ := exists_face_of_coboundary_single_ne_zero h
    exact hσ (mem_cubicCoord_cut_of_face_mem j b hc)

theorem cubicCoord_toLatticeReflection (N : Fin d → ℕ) (μ : Fin d) [NeZero (N μ)] (c : ℤ) :
    (cubicCoord N μ c).toLatticeReflection = LatticeReflection.cubicCoord N μ c := by
  rfl

theorem cubicCoord_upper (N : Fin d → ℕ) (μ : Fin d) [NeZero (N μ)] (c : ℤ) :
    (cubicCoord N μ c).upper = cubicUpperCells N μ c := by
  rfl

end SplitReflection

namespace LatticeReflection

/-- The linear part of the reflection in `x_μ = c/2` is the reflection in `e_μ^⊥`. -/
theorem signedPerm_cubicCoord (N : Fin d → ℕ) (μ : Fin d) (c : ℤ)
    (h : Pi.single μ (1 : ℤ) ⬝ᵥ Pi.single μ 1 ∣ 2) :
    (cubicCoord N μ c).signedPerm = SignedPerm.reflection (Pi.single μ 1) h := by
  rw [SignedPerm.reflection_single]
  refine SemidirectProduct.ext (funext fun i ↦ ?_) rfl
  simp [cubicCoord, Pi.mulSingle_apply]

end LatticeReflection

end CubicalCochain

namespace AffineSignedPerm.MirrorHeight

variable {n : ℕ}

/-- **The coordinate mirror `x_μ = c/2` of the rectangular torus of sides `N`, `N μ ≥ 2`**, as
height data: normal `e_μ`, half period `N μ` and height `2 x_μ - c mod 2 N μ`. For odd `N μ` one of
its two walls is a site plane and the other a link plane. -/
def cubicCoord (N : Fin (n + 1) → ℕ) (μ : Fin (n + 1)) (hN : 2 ≤ N μ) (c : ℤ) :
    MirrorHeight (cubicProjHom N) :=
  haveI : NeZero (N μ) := ⟨by omega⟩
  { photon := (SplitReflection.cubicCoord N μ c).congrSteps (cubicProjHom_steps N)
    normal := Pi.single μ 1
    normal_dvd := by rw [dotProduct_single_one_self]; exact one_dvd 2
    signedPerm_eq := by
      rw [SplitReflection.congrSteps_signedPerm]
      exact LatticeReflection.signedPerm_cubicCoord N μ c _
    period := N μ
    period_pos := by omega
    height := cubicHeight N μ c
    height_add x v := by
      rw [dotProduct_single_one_self, Int.ediv_one]
      simp only [single_dotProduct, one_mul, cubicHeight, Pi.add_apply, cubicProjHom_apply]
      rw [ZMod.two_mul_val_add_intCast]
      ring
    toFun_eq x := by
      rw [SplitReflection.congrSteps_toFun, cubicProjHom_single]
      change (LatticeReflection.cubicCoord N μ c).toFun x = _
      rw [LatticeReflection.cubicCoord_toFun]
      funext i
      rcases eq_or_ne i μ with rfl | hi
      · rw [Function.update_self, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, natCast_zsmul,
          nsmul_one, natCast_val_cubicHeight]
        ring
      · rw [Function.update_of_ne hi, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_of_ne hi,
          smul_zero, sub_zero]
    period_smul := by
      rw [cubicProjHom_single, ← Pi.single_smul, natCast_zsmul, nsmul_one, ZMod.natCast_self,
        Pi.single_zero]
    two_div_le := by
      rw [dotProduct_single_one_self, Int.ediv_one]
      omega
    link_mem_upper x ν h0 h1 h2 := by
      rw [dotProduct_single_one_self, Int.ediv_one] at h1 h2
      rw [SplitReflection.congrSteps_upper, SplitReflection.congrSteps_boundary]
      change linkEquiv (x, ν) ∈
        cubicUpperCells N μ c 1 ∪ (LatticeReflection.cubicCoord N μ c).boundary 1
      rw [mem_cubicUpperCells_union_boundary_iff]
      rcases eq_or_ne ν μ with rfl | hν
      · rw [Pi.single_eq_same] at h2
        rw [ite_eq_left (by simp)]
        change (cubicHeight N ν c x).val + 2 ≤ N ν
        omega
      · rw [ite_eq_right (by simpa using hν.symm)]
        change (cubicHeight N μ c x).val ≤ N μ
        omega
    link_mem_cut x ν h := by
      rw [dotProduct_single_one_self, Int.ediv_one] at h
      rw [SplitReflection.congrSteps_cut]
      change linkEquiv (x, ν) ∈ (LatticeReflection.cubicCoord N μ c).cut 1
      rw [mem_cubicCoord_cut_iff]
      have := (cubicHeight N μ c x).val_lt
      rcases eq_or_ne ν μ with rfl | hν
      · rw [Pi.single_eq_same] at h
        refine ⟨by simp, ?_⟩
        change (cubicHeight N ν c x).val + 1 = N ν ∨ (cubicHeight N ν c x).val + 1 = 2 * N ν
        omega
      · rw [Pi.single_eq_of_ne hν] at h
        omega }

/-- The photon reflection of the mirror `x_μ = c/2` is the split coordinate reflection. -/
theorem cubicCoord_photon (N : Fin (n + 1) → ℕ) (μ : Fin (n + 1)) [NeZero (N μ)]
    (hN : 2 ≤ N μ) (c : ℤ) :
    (cubicCoord N μ hN c).photon =
      (SplitReflection.cubicCoord N μ c).congrSteps (cubicProjHom_steps N) := by
  rfl

/-- The normal of the mirror `x_μ = c/2` is `e_μ`. -/
@[simp]
theorem cubicCoord_normal (N : Fin (n + 1) → ℕ) (μ : Fin (n + 1)) (hN : 2 ≤ N μ) (c : ℤ) :
    (cubicCoord N μ hN c).normal = Pi.single μ 1 :=
  rfl

/-- The half period of the heights is the side `N μ` of the normal direction. -/
@[simp]
theorem cubicCoord_period (N : Fin (n + 1) → ℕ) (μ : Fin (n + 1)) (hN : 2 ≤ N μ) (c : ℤ) :
    (cubicCoord N μ hN c).period = N μ :=
  rfl

/-- The height is the doubled height `2 x_μ - c mod 2 N μ`. -/
theorem cubicCoord_height (N : Fin (n + 1) → ℕ) (μ : Fin (n + 1)) (hN : 2 ≤ N μ) (c : ℤ)
    (x : ∀ i, ZMod (N i)) :
    (cubicCoord N μ hN c).height x = (cubicHeight N μ c x : ZMod (2 * N μ)) :=
  rfl

variable {s : Type*} [Fintype s] [DecidableEq s] {σ : Fin (n + 1) → Matrix s s ℂ}
  {w : Fin (n + 2) → ℝ} {ρ : ℝ} {r : ℝ}

/-- **Reflection positivity at the coordinate mirror `x_μ = c/2` of the rectangular torus of sides
`N`, `N μ ≥ 2`**: for a background `τ₀` invariant under the reflection and trivial on the cut
links, the field strength of `chamberLaw` with background `τ₀ · seam` is reflection positive on
the observables of the upper cells. -/
theorem isReflectionPositiveOn_chamberLaw_cubicCoord (N : Fin (n + 1) → ℕ) [∀ i, NeZero (N i)]
    (μ : Fin (n + 1)) (hN : 2 ≤ N μ) (c : ℤ) (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) (hw : ∀ i, 0 ≤ w i)
    (hρ : |ρ| ≤ 1) (M : ℝ)
    {τ₀ : CubicalCell (∀ i, ZMod (N i)) (Fin (n + 1)) 1 → Circle}
    (hτ₀ : reflectLinkField (cubicCoord N μ hN c).photon.toLatticeReflection τ₀ = τ₀)
    (hτ₀cut : ∀ b ∈ (cubicCoord N μ hN c).photon.toLatticeReflection.cut 1, τ₀ b = 1)
    (hr : 0 < r) :
    RandomField.IsReflectionPositiveOn
      ((AbelianGauge.chamberLaw (cubicProjHom N) σ w ρ M
        (τ₀ * (cubicCoord N μ hN c).seam) r).map (AbelianGauge.fieldStrength _ r 1))
      (pullback (R := ℝ) (LatticeReflection.cubicCoord N μ c).toFun
        (LatticeReflection.cubicCoord N μ c).dirs (LatticeReflection.cubicCoord N μ c).sign
        (Pi.single · 1) 2)
      (cubicUpperCells N μ c 2) := by
  have h :=
    (cubicCoord N μ hN c).toChamberMirror.isReflectionPositiveOn_map_fieldStrength_chamberLaw
      hσ hσσ hw hρ M hτ₀ hτ₀cut hr
  simp only [toChamberMirror_photon, toChamberMirror_seam, cubicCoord_photon,
    SplitReflection.congrSteps_toFun, SplitReflection.congrSteps_dirs,
    SplitReflection.congrSteps_sign, SplitReflection.congrSteps_upper,
    SplitReflection.congrSteps_boundary, SplitReflection.cubicCoord_upper] at h
  rw [show pullback (R := ℝ) _ _ _ (fun μ ↦ cubicProjHom N (Pi.single μ 1)) (1 + 1)
    = pullback (R := ℝ) _ _ _ (Pi.single · 1) 2 from
      congrArg (pullback (R := ℝ) _ _ _ · 2) (cubicProjHom_steps N).symm] at h
  exact h.mono Set.subset_union_left

/-- **Invariance at the coordinate mirror `x_μ = c/2` of the rectangular torus of sides `N`,
`N μ ≥ 2`**: for a reflection-invariant background `τ₀`, the reflection preserves the
field-strength law of `chamberLaw` with background `τ₀ · seam`. -/
theorem measurePreserving_chamberLaw_cubicCoord (N : Fin (n + 1) → ℕ) [∀ i, NeZero (N i)]
    (μ : Fin (n + 1)) (hN : 2 ≤ N μ) (c : ℤ) (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) (M : ℝ)
    {τ₀ : CubicalCell (∀ i, ZMod (N i)) (Fin (n + 1)) 1 → Circle}
    (hτ₀ : reflectLinkField (cubicCoord N μ hN c).photon.toLatticeReflection τ₀ = τ₀)
    (hr : 0 < r) :
    MeasurePreserving
      (pullback (R := ℝ) (LatticeReflection.cubicCoord N μ c).toFun
        (LatticeReflection.cubicCoord N μ c).dirs (LatticeReflection.cubicCoord N μ c).sign
        (Pi.single · 1) 2)
      ((AbelianGauge.chamberLaw (cubicProjHom N) σ w ρ M
        (τ₀ * (cubicCoord N μ hN c).seam) r).map (AbelianGauge.fieldStrength _ r 1))
      ((AbelianGauge.chamberLaw (cubicProjHom N) σ w ρ M
        (τ₀ * (cubicCoord N μ hN c).seam) r).map (AbelianGauge.fieldStrength _ r 1)) := by
  have h := (cubicCoord N μ hN c).measurePreserving_pullback_map_fieldStrength_chamberLaw hσ hσσ
    w ρ M hτ₀ hr
  simp only [cubicCoord_photon, SplitReflection.congrSteps_toFun,
    SplitReflection.congrSteps_dirs, SplitReflection.congrSteps_sign] at h
  rwa [show pullback (R := ℝ) _ _ _ (fun μ ↦ cubicProjHom N (Pi.single μ 1)) (1 + 1)
    = pullback (R := ℝ) _ _ _ (Pi.single · 1) 2 from
      congrArg (pullback (R := ℝ) _ _ _ · 2) (cubicProjHom_steps N).symm] at h

end AffineSignedPerm.MirrorHeight
