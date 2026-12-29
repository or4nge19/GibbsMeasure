/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.HalfCellTorus
public import GibbsMeasure.Model.AbelianGauge.CubicCharacter
public import GibbsMeasure.Model.AbelianGauge.ReferenceHalfCell
public import GibbsMeasure.Specification.RandomField.CochainSymmetry
public import GibbsMeasure.Specification.ReflectionPositivity.Complex
public import GibbsMeasure.Specification.ReflectionPositivity.WallChessboard

/-!
# The walls of the half-integer cells

On the rectangular torus `∏ μ, ℤ/(K μ p)` with `2 K μ` cells of width `p/2` per direction, the
wall `w ∈ ℤ/2K μ` of the direction `μ` is the plane `x_μ = w p / 2` (a site plane for even `w`, a
link plane for odd `w` and odd `p`). The coordinate reflection in this wall (`halfWallRefl`,
`LatticeReflection.cubicCoord _ μ (w p)`) carries the cell `z` to the cell `2w - 1 - z`
(`halfWallMirrorIndex`, `halfCellWallMirror`): composed with the wall map of the cell `z` it is the
wall map of the cell `2w - 1 - z`, with the signs (`halfWallRefl_toFun_halfWall`), so the copy in
the mirrored cell is the copy of the reflected field (`halfCellCopy_halfCellWallMirror`), and a
product of copies over all cells splits at the wall (`prod_halfCellCopy_wall_split`). The copies in
the cells `w, …, w + K μ - 1` above the wall (`halfCellsAbove`) read only the upper cells of the
mirror (`halfCellCopy_congr_of_eqOn_wall`). Distinct cells read distinct plaquettes
(`halfWallCell_injOn`), so the products of copies of base-cell observables are integrable against
the chamber weight (`integrable_photonFermionWeight_mul_prod_halfCellCopy`), and the unnormalized
functional obeys the Cauchy–Schwarz inequality at every mirror
(`sq_halfTorusFunctional_reflect_le`, from the reflection positivity of `CubicCharacter`).

These are the inputs of the fold positivity (`HalfCellFold`) and of the chessboard estimate
(`HalfCellChessboard`).

## References

* [VT] *Volume transfer and component cumulants for lattice QED in three dimensions*
  (`QED3/Submanuscripts/Volume transfer (VT1)/VTM1.tex`), §3.1, L586–621.
* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex`), §5.3.
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCochain CubicalCell Finset

namespace AbelianGauge

variable (p : ℕ) (K : Fin 3 → ℕ)

/-! ### The wall maps -/

theorem halfWall_dirs (κ : ∀ ν, Fin (2 * K ν)) : (halfWall p K κ).dirs = Equiv.refl _ :=
  rfl

theorem halfWall_sign_apply (κ : ∀ ν, Fin (2 * K ν)) (i : Fin 3) :
    (halfWall p K κ).sign i = if Even (κ i : ℕ) then 1 else -1 :=
  rfl

theorem halfWall_toFun_apply (κ : ∀ ν, Fin (2 * K ν)) (x : ∀ i, ZMod (K i * p)) (i : Fin 3) :
    (halfWall p K κ).toFun x i = halfWallCoord p K i (κ i) (x i) :=
  rfl

theorem natCast_val_intCast_of_nonneg_of_lt {n : ℕ} [NeZero n] {Y : ℤ} (h0 : 0 ≤ Y)
    (hn : Y < n) : (((Y : ZMod n).val : ℕ) : ℤ) = Y := by
  rw [ZMod.val_intCast, Int.emod_eq_of_lt h0 hn]

theorem measurable_halfCellCopy_field (κ : ∀ ν, Fin (2 * K ν)) :
    Measurable fun F : CubicalCell (∀ i, ZMod (K i * p)) (Fin 3) 2 → ℝ ↦
      RandomField.periodicExtension (cubicProjHom fun μ ↦ K μ * p) 2
        (pullback (R := ℝ) (halfWall p K κ).toFun (halfWall p K κ).dirs (halfWall p K κ).sign
          (fun μ ↦ (Pi.single μ 1 : ∀ i, ZMod (K i * p))) 2 F) := by
  refine measurable_pi_iff.2 fun σ ↦ ?_
  simp only [RandomField.periodicExtension_apply, pullback_apply]
  exact measurable_const.mul (measurable_pi_apply _)

theorem measurable_halfCellCopy {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ}
    (hO : Measurable O) (κ : ∀ ν, Fin (2 * K ν)) : Measurable (halfCellCopy p K κ O) :=
  hO.comp (measurable_halfCellCopy_field p K κ)



/-- **The wall map of the cell `J`** is `x ↦ ±x + ⌈J/2⌉ p`, `+` for even `J`. -/
theorem halfWallCoord_eq (μ : Fin 3) (J : ℕ) (x : ZMod (K μ * p)) :
    halfWallCoord p K μ J x = (if Even J then x else -x) + (((J + 1) / 2 * p : ℕ) : ZMod _) := by
  unfold halfWallCoord
  obtain ⟨i, hi | hi⟩ := Nat.even_or_odd' J
  · have hJ : Even J := ⟨i, by omega⟩
    rw [ite_eq_left hJ, ite_eq_left hJ, show (J + 1) / 2 = J / 2 by omega]
  · have hJ : ¬Even J := by
      rw [Nat.not_even_iff_odd]
      exact ⟨i, hi⟩
    rw [ite_eq_right hJ, ite_eq_right hJ, show (J + 1) / 2 = J / 2 + 1 by omega]
    ring

variable {K}

/-- **The cell mirrored in the wall `w`**: `z ↦ 2w - 1 - z` in `ℤ/2K`. -/
def halfWallMirrorIndex {n : ℕ} [NeZero n] (w : ZMod (2 * n)) (J : Fin (2 * n)) : Fin (2 * n) :=
  ⟨(2 * w - 1 - (J : ZMod (2 * n))).val, ZMod.val_lt _⟩

theorem natCast_halfWallMirrorIndex {n : ℕ} [NeZero n] (w : ZMod (2 * n)) (J : Fin (2 * n)) :
    ((halfWallMirrorIndex w J : ℕ) : ZMod (2 * n)) = 2 * w - 1 - (J : ZMod (2 * n)) := by
  rw [halfWallMirrorIndex, Fin.val_mk, ZMod.natCast_zmod_val]

theorem halfWallMirrorIndex_halfWallMirrorIndex {n : ℕ} [NeZero n] (w : ZMod (2 * n))
    (J : Fin (2 * n)) : halfWallMirrorIndex w (halfWallMirrorIndex w J) = J := by
  refine Fin.ext ?_
  have h := natCast_halfWallMirrorIndex w (halfWallMirrorIndex w J)
  rw [natCast_halfWallMirrorIndex w J, show 2 * w - 1 - (2 * w - 1 - (J : ZMod (2 * n))) =
    ((J : ℕ) : ZMod (2 * n)) by ring] at h
  have h' := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt (halfWallMirrorIndex w _).isLt,
    ZMod.val_natCast_of_lt J.isLt] at h'

/-- The parity of the mirrored cell is the opposite parity. -/
theorem even_halfWallMirrorIndex_iff {n : ℕ} [NeZero n] (w : ZMod (2 * n)) (J : Fin (2 * n)) :
    Even (halfWallMirrorIndex w J : ℕ) ↔ ¬Even (J : ℕ) := by
  have h := natCast_halfWallMirrorIndex w J
  -- the integer relation `J' + J + 1 ≡ 2 w (mod 2n)`
  have hrel : ((((halfWallMirrorIndex w J : ℕ) + (J : ℕ) + 1 : ℕ) : ℤ) : ZMod (2 * n)) =
      ((2 * w.val : ℕ) : ℤ) := by
    push_cast
    rw [h, ZMod.natCast_zmod_val]
    ring
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hrel
  obtain ⟨m, hm⟩ := hrel
  have h2 : (2 : ℤ) ∣ ((halfWallMirrorIndex w J : ℕ) + (J : ℕ) + 1 : ℕ) := by
    refine ⟨w.val - n * m, ?_⟩
    push_cast at hm ⊢
    linear_combination -hm
  rw [Nat.even_iff, Nat.even_iff]
  omega

/-- **The sum of the half-indices of a cell and its mirror is the wall** (mod `K`):
`⌈J/2⌉ p + ⌈J'/2⌉ p = w p` in `ℤ/(K p)`. -/
theorem halfWallMirrorIndex_ceil_add (μ : Fin 3) [NeZero (K μ)] (w : ZMod (2 * K μ))
    (J : Fin (2 * K μ)) :
    ((((J : ℕ) + 1) / 2 * p : ℕ) : ZMod (K μ * p)) +
        ((((halfWallMirrorIndex w J : ℕ) + 1) / 2 * p : ℕ) : ZMod (K μ * p)) =
      ((w.val * p : ℕ) : ZMod (K μ * p)) := by
  set J' := (halfWallMirrorIndex w J : ℕ)
  have h := natCast_halfWallMirrorIndex w J
  have hrel : (((J' + (J : ℕ) + 1 : ℕ) : ℤ) : ZMod (2 * K μ)) = ((2 * w.val : ℕ) : ℤ) := by
    push_cast
    rw [h, ZMod.natCast_zmod_val]
    ring
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hrel
  obtain ⟨m, hm⟩ := hrel
  have hpar := (even_halfWallMirrorIndex_iff w J)
  -- exactly one of `J`, `J'` is odd, so `⌈J/2⌉ + ⌈J'/2⌉ = (J + J' + 1)/2 = w + K m`
  have hsum : (((((J : ℕ) + 1) / 2 + (J' + 1) / 2 : ℕ) : ℤ)) = w.val - K μ * m := by
    have hJ'J : Even J' ↔ ¬Even (J : ℕ) := hpar
    rw [Nat.even_iff, Nat.even_iff] at hJ'J
    have hm' : (2 * w.val : ℤ) - ((J' : ℤ) + ((J : ℕ) : ℤ) + 1) = 2 * ((K μ : ℤ) * m) := by
      push_cast at hm
      linear_combination hm
    push_cast
    omega
  have hz : ((K μ : ℕ) : ZMod (K μ * p)) * (p : ZMod (K μ * p)) = 0 := by
    rw [← Nat.cast_mul, ZMod.natCast_self]
  have hcast : ((((J : ℕ) + 1) / 2 : ℕ) + ((J' + 1) / 2 : ℕ) : ZMod (K μ * p)) * p =
      ((w.val : ZMod (K μ * p)) - (K μ : ZMod (K μ * p)) * m) * p := by
    have := congrArg (fun z : ℤ ↦ (z : ZMod (K μ * p))) hsum
    simp only [Nat.cast_add, Int.cast_add, Int.cast_natCast, Int.cast_sub, Int.cast_mul] at this
    rw [this]
  simp only [Nat.cast_mul]
  linear_combination hcast - (m : ZMod (K μ * p)) * hz

/-- **The reflection in the wall `w` carries the wall map of the cell `J` to that of the mirrored
cell**: `w p - h_J(x) = h_{2w-1-J}(x)`. -/
theorem sub_halfWallCoord_eq (μ : Fin 3) [NeZero (K μ)] (w : ZMod (2 * K μ)) (J : Fin (2 * K μ))
    (x : ZMod (K μ * p)) :
    ((w.val * p : ℕ) : ZMod (K μ * p)) - halfWallCoord p K μ J x =
      halfWallCoord p K μ (halfWallMirrorIndex w J) x := by
  rw [halfWallCoord_eq, halfWallCoord_eq, ← halfWallMirrorIndex_ceil_add p μ w J]
  by_cases hJ : Even (J : ℕ)
  · rw [ite_eq_left hJ, ite_eq_right ((even_halfWallMirrorIndex_iff w J).not.2 (not_not.2 hJ))]
    ring
  · rw [ite_eq_right hJ, ite_eq_left ((even_halfWallMirrorIndex_iff w J).2 hJ)]
    ring

/-! ### The reflection in a wall -/

variable (K)

/-- **The cell mirrored in the wall `w` of the direction `μ`**. -/
def halfCellWallMirror (μ : Fin 3) [NeZero (K μ)] (w : ZMod (2 * K μ)) (κ : ∀ ν, Fin (2 * K ν)) :
    ∀ ν, Fin (2 * K ν) :=
  Function.update κ μ (halfWallMirrorIndex w (κ μ))

theorem halfCellWallMirror_apply_self (μ : Fin 3) [NeZero (K μ)] (w : ZMod (2 * K μ))
    (κ : ∀ ν, Fin (2 * K ν)) : halfCellWallMirror K μ w κ μ = halfWallMirrorIndex w (κ μ) := by
  simp [halfCellWallMirror]

theorem halfCellWallMirror_apply_of_ne {μ ν : Fin 3} [NeZero (K μ)] (h : ν ≠ μ)
    (w : ZMod (2 * K μ)) (κ : ∀ ν, Fin (2 * K ν)) : halfCellWallMirror K μ w κ ν = κ ν := by
  simp [halfCellWallMirror, Function.update_of_ne h]

theorem halfCellWallMirror_halfCellWallMirror (μ : Fin 3) [NeZero (K μ)] (w : ZMod (2 * K μ))
    (κ : ∀ ν, Fin (2 * K ν)) : halfCellWallMirror K μ w (halfCellWallMirror K μ w κ) = κ := by
  funext ν
  rcases eq_or_ne ν μ with rfl | h
  · rw [halfCellWallMirror_apply_self, halfCellWallMirror_apply_self,
      halfWallMirrorIndex_halfWallMirrorIndex]
  · rw [halfCellWallMirror_apply_of_ne K h, halfCellWallMirror_apply_of_ne K h]

/-- **The reflection in the wall `w`**: `x_μ ↦ w p - x_μ`. -/
abbrev halfWallRefl (μ : Fin 3) [NeZero (K μ)] (w : ZMod (2 * K μ)) :
    LatticeReflection (X := ∀ i, ZMod (K i * p)) (Pi.single · 1) :=
  LatticeReflection.cubicCoord (fun i ↦ K i * p) μ ((w.val * p : ℕ) : ℤ)

/-- **The reflection in a wall composed with the wall map of a cell is the wall map of the
mirrored cell.** -/
theorem halfWallRefl_toFun_halfWall (μ : Fin 3) [NeZero (K μ)] (w : ZMod (2 * K μ))
    (κ : ∀ ν, Fin (2 * K ν)) (x : ∀ i, ZMod (K i * p)) :
    (halfWallRefl p K μ w).toFun ((halfWall p K κ).toFun x) =
      (halfWall p K (halfCellWallMirror K μ w κ)).toFun x := by
  funext ν
  rw [LatticeReflection.cubicCoord_toFun]
  rcases eq_or_ne ν μ with rfl | h
  · rw [Function.update_self, Int.cast_natCast, halfWall_toFun_apply, halfWall_toFun_apply,
      halfCellWallMirror_apply_self, sub_halfWallCoord_eq]
  · rw [Function.update_of_ne h, halfWall_toFun_apply, halfWall_toFun_apply,
      halfCellWallMirror_apply_of_ne K h]

theorem halfWall_sign_mul_halfWallRefl_sign (μ : Fin 3) [NeZero (K μ)] (w : ZMod (2 * K μ))
    (κ : ∀ ν, Fin (2 * K ν)) (i : Fin 3) :
    (halfWall p K κ).sign i * (halfWallRefl p K μ w).sign ((halfWall p K κ).dirs i) =
      (halfWall p K (halfCellWallMirror K μ w κ)).sign i := by
  rw [halfWall_sign_apply, halfWall_sign_apply, halfWall_dirs, Equiv.refl_apply,
    LatticeReflection.cubicCoord_sign]
  rcases eq_or_ne i μ with rfl | h
  · have he := even_halfWallMirrorIndex_iff w (κ i)
    rw [halfCellWallMirror_apply_self, ite_eq_left rfl]
    by_cases hk : Even (κ i : ℕ)
    · rw [ite_eq_left hk, ite_eq_right (he.not.2 (not_not.2 hk))]
      simp
    · rw [ite_eq_right hk, ite_eq_left (he.2 hk)]
      simp
  · rw [halfCellWallMirror_apply_of_ne K h, ite_eq_right h, mul_one]

/-- **The copy in the cell mirrored in a wall is the copy of the reflected field.** -/
theorem halfCellCopy_halfCellWallMirror (μ : Fin 3) [NeZero (K μ)] (w : ZMod (2 * K μ))
    (κ : ∀ ν, Fin (2 * K ν)) (O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ)
    (F : CubicalCell (∀ i, ZMod (K i * p)) (Fin 3) 2 → ℝ) :
    halfCellCopy p K (halfCellWallMirror K μ w κ) O F =
      halfCellCopy p K κ O (pullback (R := ℝ) (halfWallRefl p K μ w).toFun
        (halfWallRefl p K μ w).dirs (halfWallRefl p K μ w).sign (Pi.single · 1) 2 F) := by
  have h1 : (halfWallRefl p K μ w).toFun ∘ (halfWall p K κ).toFun =
      (halfWall p K (halfCellWallMirror K μ w κ)).toFun :=
    funext (halfWallRefl_toFun_halfWall p K μ w κ)
  have h2 : (halfWall p K κ).dirs.trans (halfWallRefl p K μ w).dirs =
      (halfWall p K (halfCellWallMirror K μ w κ)).dirs :=
    Equiv.ext fun _ ↦ rfl
  have h3 : (fun i ↦ (halfWall p K κ).sign i *
      (halfWallRefl p K μ w).sign ((halfWall p K κ).dirs i)) =
      (halfWall p K (halfCellWallMirror K μ w κ)).sign :=
    funext (halfWall_sign_mul_halfWallRefl_sign p K μ w κ)
  simp only [halfCellCopy]
  rw [CubicalCochain.pullback_pullback (halfWallRefl p K μ w).map_add_step, h1, h2, h3]

/-! ### The cells read by a copy -/

/-- **The torus plaquette read by the copy in the cell `κ` at the plaquette `σ`** of the covering
lattice. -/
def halfWallCell (κ : ∀ ν, Fin (2 * K ν)) (σ : CubicalCell (Fin 3 → ℤ) (Fin 3) 2) :
    CubicalCell (∀ i, ZMod (K i * p)) (Fin 3) 2 :=
  ⟨(halfWall p K κ).toFun (cubicProjHom (fun i ↦ K i * p) σ.site) -
      ∑ i ∈ (σ.dirs : Finset (Fin 3)) with (halfWall p K κ).sign i = -1,
        (Pi.single ((halfWall p K κ).dirs i) 1 : ∀ i, ZMod (K i * p)),
    Set.powersetCard.map 2 (halfWall p K κ).dirs.toEmbedding σ.dirs⟩

/-- The copy in the cell `κ` reads the torus field at `halfWallCell κ σ`, with a sign. -/
theorem periodicExtension_pullback_halfWall (κ : ∀ ν, Fin (2 * K ν))
    (F : CubicalCell (∀ i, ZMod (K i * p)) (Fin 3) 2 → ℝ) (σ : CubicalCell (Fin 3 → ℤ) (Fin 3) 2) :
    RandomField.periodicExtension (cubicProjHom fun μ ↦ K μ * p) 2
        (pullback (R := ℝ) (halfWall p K κ).toFun (halfWall p K κ).dirs (halfWall p K κ).sign
          (fun μ ↦ (Pi.single μ 1 : ∀ i, ZMod (K i * p))) 2 F) σ =
      orientation (halfWall p K κ).dirs (halfWall p K κ).sign (σ.dirs : Finset (Fin 3)) *
        F (halfWallCell p K κ σ) := by
  rw [RandomField.periodicExtension_apply, pullback_apply]
  rfl

theorem halfWallCell_dirs (κ : ∀ ν, Fin (2 * K ν)) (σ : CubicalCell (Fin 3 → ℤ) (Fin 3) 2) :
    ((halfWallCell p K κ σ).dirs : Finset (Fin 3)) = σ.dirs := by
  simp [halfWallCell, Set.powersetCard.val_map, halfWall_dirs]

theorem halfWallCell_site_apply (κ : ∀ ν, Fin (2 * K ν)) (σ : CubicalCell (Fin 3 → ℤ) (Fin 3) 2)
    (μ : Fin 3) :
    (halfWallCell p K κ σ).site μ = halfWallCoord p K μ (κ μ) ((σ.site μ : ℤ) : ZMod (K μ * p)) -
      if μ ∈ (σ.dirs : Finset (Fin 3)) ∧ ¬Even (κ μ : ℕ) then 1 else 0 := by
  classical
  have hsign : ∀ i, (halfWall p K κ).sign i = -1 ↔ ¬Even (κ i : ℕ) := fun i ↦ by
    rw [halfWall_sign_apply]
    split_ifs with h <;> simp [h]
  change ((halfWall p K κ).toFun (cubicProjHom (fun i ↦ K i * p) σ.site) -
      ∑ i ∈ (σ.dirs : Finset (Fin 3)) with (halfWall p K κ).sign i = -1,
        (Pi.single ((halfWall p K κ).dirs i) 1 : ∀ i, ZMod (K i * p))) μ = _
  rw [Pi.sub_apply, halfWall_toFun_apply, cubicProjHom_apply]
  simp only [halfWall_dirs, Equiv.refl_apply]
  congr 1
  set S := (σ.dirs : Finset (Fin 3)).filter fun i ↦ (halfWall p K κ).sign i = -1 with hS
  have hmem : μ ∈ S ↔ μ ∈ (σ.dirs : Finset (Fin 3)) ∧ ¬Even (κ μ : ℕ) := by
    rw [hS, Finset.mem_filter, hsign]
  have hsum : (∑ i ∈ S, (Pi.single i 1 : ∀ i, ZMod (K i * p))) =
      cubicProjHom (fun i ↦ K i * p) (∑ i ∈ S, Pi.single i 1) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (cubicProjHom_single _ i).symm
  refine (congrFun hsum μ).trans ?_
  rw [cubicProjHom_apply, Finset.sum_apply]
  simp only [Pi.single_apply, Finset.sum_ite_eq]
  by_cases hμS : μ ∈ S
  · rw [ite_eq_left hμS, ite_eq_left (hmem.1 hμS), Int.cast_one]
  · rw [ite_eq_right hμS, ite_eq_right (fun h ↦ hμS (hmem.2 h)), Int.cast_zero]

/-- **The local position of a plaquette of the base cell in the cell `κ`**: the coordinate `Y` of
its image in the direction `μ` lies in the cell, `0 ≤ 2Y - κ_μ p ≤ p` (strictly inside for a
plaquette transverse to `μ`). -/
theorem exists_halfWallCell_site [∀ i, NeZero (K i * p)] (μ : Fin 3) (κ : ∀ ν, Fin (2 * K ν))
    {σ : CubicalCell (Fin 3 → ℤ) (Fin 3) 2} (hσ : σ ∈ baseCellPlaquettes p) :
    ∃ Y : ℤ, (halfWallCell p K κ σ).site μ = (Y : ZMod (K μ * p)) ∧ 0 ≤ Y ∧
      Y < ((K μ * p : ℕ) : ℤ) ∧
      (μ ∈ (σ.dirs : Finset (Fin 3)) →
        0 ≤ 2 * Y - ((κ μ : ℕ) * p : ℕ) ∧ 2 * Y - ((κ μ : ℕ) * p : ℕ) + 2 ≤ p) ∧
      (μ ∉ (σ.dirs : Finset (Fin 3)) →
        0 < 2 * Y - ((κ μ : ℕ) * p : ℕ) ∧ 2 * Y - ((κ μ : ℕ) * p : ℕ) < p) := by
  obtain ⟨hs1, hs2⟩ := hσ μ
  have hJ := (κ μ).isLt
  rw [halfWallCell_site_apply]
  generalize hs : σ.site μ = s at hs1 hs2
  generalize hJdef : ((κ μ : Fin (2 * K μ)) : ℕ) = J at hJ ⊢
  have hle : ∀ i, 2 * i < 2 * K μ → ((i * p : ℕ) : ℤ) + p ≤ ((K μ * p : ℕ) : ℤ) := fun i hi ↦ by
    have := Nat.mul_le_mul_right p (show i + 1 ≤ K μ by omega)
    push_cast at this ⊢
    linarith
  obtain ⟨i, hi | hi⟩ := Nat.even_or_odd' J
  · have hJe : Even J := ⟨i, by omega⟩
    have hJp : ((J * p : ℕ) : ℤ) = 2 * ((i * p : ℕ) : ℤ) := by rw [hi]; push_cast; ring
    have hl := hle i (by omega)
    have ha0 : 0 ≤ ((i * p : ℕ) : ℤ) := Nat.cast_nonneg _
    refine ⟨s + ((i * p : ℕ) : ℤ), ?_, ?_, ?_, ?_, ?_⟩
    · rw [halfWallCoord, ite_eq_left hJe, show J / 2 = i by omega]
      simp [hJe]
    · by_cases hμ : μ ∈ (σ.dirs : Finset (Fin 3))
      · have := (hs1 hμ).1; omega
      · have := (hs2 hμ).1; omega
    · rw [hJp] at *
      generalize ((i * p : ℕ) : ℤ) = a at *
      generalize ((K μ * p : ℕ) : ℤ) = n at *
      by_cases hμ : μ ∈ (σ.dirs : Finset (Fin 3))
      · have := hs1 hμ; omega
      · have := hs2 hμ; omega
    · intro hμ
      rw [hJp]
      have := hs1 hμ
      omega
    · intro hμ
      rw [hJp]
      have := hs2 hμ
      omega
  · have hJo : ¬Even J := by
      rw [Nat.not_even_iff_odd]
      exact ⟨i, hi⟩
    have hJp : ((J * p : ℕ) : ℤ) = 2 * ((i * p : ℕ) : ℤ) + p := by rw [hi]; push_cast; ring
    have hl := hle i (by omega)
    have ha0 : 0 ≤ ((i * p : ℕ) : ℤ) := Nat.cast_nonneg _
    by_cases hμ : μ ∈ (σ.dirs : Finset (Fin 3))
    · obtain ⟨h1, h2⟩ := hs1 hμ
      refine ⟨((i * p : ℕ) : ℤ) + p - s - 1, ?_, by omega, by omega, fun _ ↦ ?_,
        fun h ↦ absurd hμ h⟩
      · rw [halfWallCoord, ite_eq_right hJo, show J / 2 + 1 = i + 1 by omega,
          ite_eq_left ⟨hμ, hJo⟩]
        push_cast
        ring
      · rw [hJp]
        omega
    · obtain ⟨h1, h2⟩ := hs2 hμ
      refine ⟨((i * p : ℕ) : ℤ) + p - s, ?_, by omega, by omega, fun h ↦ absurd h hμ, fun _ ↦ ?_⟩
      · rw [halfWallCoord, ite_eq_right hJo, show J / 2 + 1 = i + 1 by omega,
          ite_eq_right (fun h ↦ hμ h.1)]
        push_cast
        ring
      · rw [hJp]
        omega

/-- **The copies in the cells above a wall read only the upper cells of its mirror**: the
plaquette of the base cell lands, through the wall map of a cell `κ` with
`κ_μ ∈ {w, …, w + K μ - 1}`, in the open slab between the wall `w` and the wall `w + K μ`. -/
theorem halfWallCell_mem_cubicUpperCells_wall [∀ i, NeZero (K i * p)] (μ : Fin 3) [NeZero (K μ)]
    (w : ZMod (2 * K μ)) (κ : ∀ ν, Fin (2 * K ν))
    (hκ : (((κ μ : ℕ) : ZMod (2 * K μ)) - w).val < K μ) {σ : CubicalCell (Fin 3 → ℤ) (Fin 3) 2}
    (hσ : σ ∈ baseCellPlaquettes p) :
    halfWallCell p K κ σ ∈ cubicUpperCells (fun i ↦ K i * p) μ ((w.val * p : ℕ) : ℤ) 2 := by
  obtain ⟨Y, hY, hY0, hYn, hsp, htr⟩ := exists_halfWallCell_site p K μ κ hσ
  set t := (((κ μ : ℕ) : ZMod (2 * K μ)) - w).val with ht
  set J := (κ μ : ℕ) with hJ
  -- the doubled height relative to the wall is the local position plus `t p`
  have hm : ∃ m : ℤ, (J : ℤ) - w.val - t = 2 * K μ * m := by
    have h : (((J : ℤ) - w.val - t : ℤ) : ZMod (2 * K μ)) = 0 := by
      push_cast
      rw [ht, ZMod.natCast_val, ZMod.cast_id', id, ZMod.natCast_zmod_val]
      ring
    obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h
    exact ⟨m, by push_cast at hm; linarith⟩
  obtain ⟨m, hm⟩ := hm
  have hval : ((cubicHeight (fun i ↦ K i * p) μ ((w.val * p : ℕ) : ℤ)
      (halfWallCell p K κ σ).site).val : ℤ) = 2 * Y - ((J * p : ℕ) : ℤ) + t * p := by
    have hYv : (((halfWallCell p K κ σ).site μ).val : ℤ) = Y := by
      rw [hY]
      exact natCast_val_intCast_of_nonneg_of_lt hY0 hYn
    have hcast : cubicHeight (fun i ↦ K i * p) μ ((w.val * p : ℕ) : ℤ) (halfWallCell p K κ σ).site
        = ((2 * Y - ((J * p : ℕ) : ℤ) + t * p : ℤ) : ZMod (2 * (K μ * p))) := by
      have hv : ((((halfWallCell p K κ σ).site μ).val : ℕ) : ZMod (2 * (K μ * p))) =
          ((Y : ℤ) : ZMod (2 * (K μ * p))) := by
        rw [← Int.cast_natCast, hYv]
      rw [cubicHeight]
      rw [hv, ← sub_eq_zero]
      have hz : ((2 * (K μ * p) : ℕ) : ZMod (2 * (K μ * p))) = 0 := ZMod.natCast_self _
      have hdiff : ((w.val * p : ℕ) : ℤ) = (J * p : ℕ) - t * p - 2 * (K μ * p) * m := by
        push_cast
        linear_combination -(p : ℤ) * hm
      rw [show (((w.val * p : ℕ) : ℤ) : ZMod (2 * (K μ * p))) =
        (((J * p : ℕ) - t * p - 2 * (K μ * p) * m : ℤ) : ZMod _) from by rw [hdiff]]
      push_cast at hz ⊢
      linear_combination (m : ZMod (2 * (K μ * p))) * hz
    rw [hcast]
    have htp0 : (0 : ℤ) ≤ (t : ℤ) * p := by positivity
    have hKp : (0 : ℤ) ≤ (K μ : ℤ) * p := by positivity
    have htK : t + 1 ≤ K μ := by omega
    have htKp := Nat.mul_le_mul_right p htK
    refine natCast_val_intCast_of_nonneg_of_lt ?_ ?_
    · by_cases hμ : μ ∈ (σ.dirs : Finset (Fin 3))
      · have := (hsp hμ).1
        linarith
      · have := (htr hμ).1
        linarith
    · push_cast
      by_cases hμ : μ ∈ (σ.dirs : Finset (Fin 3))
      · have := (hsp hμ).2
        push_cast at this
        nlinarith
      · have := (htr hμ).2
        push_cast at this
        nlinarith
  change (if μ ∈ ((halfWallCell p K κ σ).dirs : Finset (Fin 3)) then _ else _)
  rw [halfWallCell_dirs]
  have htK : t + 1 ≤ K μ := by omega
  have htp : ((t * p : ℕ) : ℤ) + p ≤ ((K μ * p : ℕ) : ℤ) := by
    have := Nat.mul_le_mul_right p htK
    push_cast at this ⊢
    linarith
  have ht0 : 0 ≤ ((t * p : ℕ) : ℤ) := Nat.cast_nonneg _
  rw [show (t : ℤ) * p = ((t * p : ℕ) : ℤ) by push_cast; ring] at hval
  generalize ((cubicHeight (fun i ↦ K i * p) μ ((w.val * p : ℕ) : ℤ)
    (halfWallCell p K κ σ).site).val) = v at hval ⊢
  generalize ((t * p : ℕ) : ℤ) = a at hval htp ht0
  generalize ((J * p : ℕ) : ℤ) = b at hval hsp htr
  change (if _ then v + 2 ≤ K μ * p else 0 < v ∧ v < K μ * p)
  generalize K μ * p = n at htp ⊢
  split_ifs with hμ
  · have := hsp hμ; omega
  · have := htr hμ; omega

/-- **The copies in the cells above a wall read only the upper cells of its mirror.** -/
theorem halfCellCopy_congr_of_eqOn_wall [∀ i, NeZero (K i * p)] (μ : Fin 3) [NeZero (K μ)]
    (w : ZMod (2 * K μ)) (κ : ∀ ν, Fin (2 * K ν))
    (hκ : (((κ μ : ℕ) : ZMod (2 * K μ)) - w).val < K μ)
    {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ}
    (hO : ∀ G G', (∀ σ ∈ baseCellPlaquettes p, G σ = G' σ) → O G = O G')
    {F F' : CubicalCell (∀ i, ZMod (K i * p)) (Fin 3) 2 → ℝ}
    (h : ∀ τ ∈ cubicUpperCells (fun i ↦ K i * p) μ ((w.val * p : ℕ) : ℤ) 2, F τ = F' τ) :
    halfCellCopy p K κ O F = halfCellCopy p K κ O F' := by
  refine hO _ _ fun σ hσ ↦ ?_
  rw [periodicExtension_pullback_halfWall, periodicExtension_pullback_halfWall,
    h _ (halfWallCell_mem_cubicUpperCells_wall p K μ w κ hκ hσ)]

/-! ### The products of copies are integrable -/

/-- **Distinct cells read distinct plaquettes**: the plaquettes of the base cell read in the cells
`κ` are distinct for distinct `(κ, σ)`. -/
theorem halfWallCell_injOn [∀ i, NeZero (K i * p)] {κ κ' : ∀ ν, Fin (2 * K ν)}
    {σ σ' : CubicalCell (Fin 3 → ℤ) (Fin 3) 2} (hσ : σ ∈ baseCellPlaquettes p)
    (hσ' : σ' ∈ baseCellPlaquettes p) (h : halfWallCell p K κ σ = halfWallCell p K κ' σ') :
    κ = κ' ∧ σ = σ' := by
  have hd : (σ.dirs : Finset (Fin 3)) = σ'.dirs := by
    rw [← halfWallCell_dirs p K κ σ, ← halfWallCell_dirs p K κ' σ', h]
  have hsite : ∀ μ, (halfWallCell p K κ σ).site μ = (halfWallCell p K κ' σ').site μ :=
    fun μ ↦ by rw [h]
  have hκ : κ = κ' := by
    funext μ
    have hn := NeZero.pos (K μ * p)
    have hp : 0 < p := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hn
    obtain ⟨Y, hY, hY0, hYn, hsp, htr⟩ := exists_halfWallCell_site p K μ κ hσ
    obtain ⟨Y', hY', hY0', hYn', hsp', htr'⟩ := exists_halfWallCell_site p K μ κ' hσ'
    have hYY : Y = Y' := by
      have e := hsite μ
      rw [hY, hY'] at e
      have h1 := natCast_val_intCast_of_nonneg_of_lt hY0 hYn
      have h2 := natCast_val_intCast_of_nonneg_of_lt hY0' hYn'
      rw [e] at h1
      linarith
    subst hYY
    refine Fin.ext ?_
    by_contra hne
    have hp' : (0 : ℤ) < p := by exact_mod_cast hp
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hm := Nat.mul_le_mul_right p (show (κ μ : ℕ) + 1 ≤ κ' μ from hlt)
      have hm' : ((κ μ : ℕ) : ℤ) * p + p ≤ ((κ' μ : ℕ) : ℤ) * p := by
        exact_mod_cast (by linarith [hm] : (κ μ : ℕ) * p + p ≤ (κ' μ : ℕ) * p)
      by_cases hμ : μ ∈ (σ.dirs : Finset (Fin 3))
      · have a := hsp hμ
        have b := hsp' (hd ▸ hμ)
        push_cast at a b
        linarith [a.2, b.1]
      · have a := htr hμ
        have b := htr' (hd ▸ hμ)
        push_cast at a b
        linarith [a.2, b.1]
    · have hm := Nat.mul_le_mul_right p (show (κ' μ : ℕ) + 1 ≤ κ μ from hlt)
      have hm' : ((κ' μ : ℕ) : ℤ) * p + p ≤ ((κ μ : ℕ) : ℤ) * p := by
        exact_mod_cast (by linarith [hm] : (κ' μ : ℕ) * p + p ≤ (κ μ : ℕ) * p)
      by_cases hμ : μ ∈ (σ.dirs : Finset (Fin 3))
      · have a := hsp hμ
        have b := hsp' (hd ▸ hμ)
        push_cast at a b
        linarith [a.1, b.2]
      · have a := htr hμ
        have b := htr' (hd ▸ hμ)
        push_cast at a b
        linarith [a.1, b.2]
  subst hκ
  refine ⟨rfl, CubicalCell.ext (funext fun μ ↦ ?_) (Subtype.ext hd)⟩
  have e := hsite μ
  rw [halfWallCell_site_apply, halfWallCell_site_apply, hd, sub_left_inj, halfWallCoord_eq,
    halfWallCoord_eq, add_left_inj] at e
  have hs : ((σ.site μ : ℤ) : ZMod (K μ * p)) = ((σ'.site μ : ℤ) : ZMod (K μ * p)) := by
    split_ifs at e
    · exact e
    · exact neg_injective e
  have hn := NeZero.pos (K μ * p)
  have hK : 1 ≤ K μ := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hn
  have hpN : (p : ℤ) ≤ ((K μ * p : ℕ) : ℤ) := by
    have := Nat.mul_le_mul_right p hK
    push_cast at this ⊢
    linarith
  have hb : ∀ τ ∈ baseCellPlaquettes p, 0 ≤ τ.site μ ∧ 2 * τ.site μ < p := fun τ hτ ↦ by
    obtain ⟨h1, h2⟩ := hτ μ
    by_cases hμ : μ ∈ (τ.dirs : Finset (Fin 3))
    · have := h1 hμ; omega
    · have := h2 hμ; omega
  obtain ⟨a0, a1⟩ := hb σ hσ
  obtain ⟨b0, b1⟩ := hb σ' hσ'
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hs
  exact (sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd hs (by rw [abs_lt]; constructor <;> omega))).symm

/-- **The plaquettes read by all the copies are counted once**:
`∑_κ ∑_{σ ∈ base cell} F(read κ σ)² ≤ ∑_τ F τ²`. -/
theorem sum_sum_halfWallCell_sq_le [∀ i, NeZero (K i * p)]
    (F : CubicalCell (∀ i, ZMod (K i * p)) (Fin 3) 2 → ℝ) :
    ∑ κ : ∀ ν, Fin (2 * K ν), ∑ σ ∈ (finite_baseCellPlaquettes p).toFinset,
        F (halfWallCell p K κ σ) ^ 2 ≤ ∑ τ, F τ ^ 2 := by
  classical
  have himg := Finset.sum_image (s := Finset.univ ×ˢ (finite_baseCellPlaquettes p).toFinset)
    (f := fun τ ↦ F τ ^ 2) (g := fun q ↦ halfWallCell p K q.1 q.2) (by
      rintro ⟨κ, σ⟩ hq ⟨κ', σ'⟩ hq' he
      simp only [Finset.coe_product, Set.mem_prod, Finset.coe_univ, Set.mem_univ, true_and,
        Set.Finite.coe_toFinset] at hq hq'
      obtain ⟨h1, h2⟩ := halfWallCell_injOn p K hq hq' he
      exact Prod.ext h1 h2)
  beta_reduce at himg
  rw [← Finset.sum_product' (f := fun κ σ ↦ F (halfWallCell p K κ σ) ^ 2), ← himg]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _

/-- **The growth of a copy**: `|copy_κ O (F)| ≤ C e^{(1/2 - ε) ∑_{σ ∈ base cell} F(read κ σ)²}`. -/
theorem exists_abs_halfCellCopy_le {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ}
    (hO : IsHalfCellObservable p O) :
    ∃ C ε : ℝ, 0 ≤ C ∧ 0 < ε ∧ ε ≤ 1 / 2 ∧ ∀ (κ : ∀ ν, Fin (2 * K ν)) F,
      |halfCellCopy p K κ O F| ≤ C * Real.exp ((1 / 2 - ε) *
        ∑ σ ∈ (finite_baseCellPlaquettes p).toFinset, F (halfWallCell p K κ σ) ^ 2) := by
  classical
  obtain ⟨C, ε, hC, hε, hε2, hb⟩ := hO.growth
  refine ⟨C, ε, hC, hε, hε2, fun κ F ↦ ?_⟩
  refine (hb _).trans_eq ?_
  congr 3
  rw [tsum_eq_sum (s := (finite_baseCellPlaquettes p).toFinset) fun σ hσ ↦
    Set.indicator_of_notMem (by rwa [Set.Finite.mem_toFinset] at hσ) _]
  refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  rw [Set.indicator_of_mem ((Set.Finite.mem_toFinset _).1 hσ), periodicExtension_pullback_halfWall,
    mul_pow, sq (orientation _ _ _), orientation_mul_orientation, one_mul]

/-- **The products of copies of base-cell observables are integrable** against the chamber
weight: each plaquette is read once, with growth `< 1/2`. -/
theorem integrable_photonFermionWeight_mul_prod_halfCellCopy [∀ μ, NeZero (K μ * p)]
    (w : Fin 4 → ℝ) (ρ M : ℝ) {r : ℝ} (hr : 0 < r)
    {O : (∀ ν, Fin (2 * K ν)) → (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ}
    (hO : ∀ κ, IsHalfCellObservable p (O κ)) :
    Integrable fun c : Configuration (fun μ ↦ cubicProjHom (fun i ↦ K i * p) (Pi.single μ 1)) r 1 ↦
      photonFermionWeight (cubicProjHom fun i ↦ K i * p) Matrix.pauli w ρ M
          (cubicBackground (fun i ↦ K i * p) 1) c *
        ∏ κ, halfCellCopy p K κ (O κ) (fieldStrength _ r 1 c) := by
  classical
  choose C ε hC hε hε2 hb using fun κ ↦ exists_abs_halfCellCopy_le p K (hO κ)
  have hne : (Finset.univ : Finset (∀ ν, Fin (2 * K ν))).Nonempty := by
    refine ⟨fun ν ↦ ⟨0, ?_⟩, Finset.mem_univ _⟩
    have hn := NeZero.pos (K ν * p)
    have : 0 < K ν := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hn
    omega
  set ε₀ := Finset.univ.inf' hne ε with hε₀
  have hε₀pos : 0 < ε₀ := (Finset.lt_inf'_iff hne).2 fun κ _ ↦ hε κ
  have hε₀le : ∀ κ, ε₀ ≤ ε κ := fun κ ↦ Finset.inf'_le _ (Finset.mem_univ κ)
  have hε₀2 : ε₀ ≤ 1 / 2 := (hε₀le (hne.choose)).trans (hε2 _)
  obtain ⟨D, hD⟩ := exists_normSq_det_chamberDirac_le (cubicProjHom fun i ↦ K i * p)
    Matrix.pauli w ρ M
  have hD0 : 0 ≤ D := (Complex.normSq_nonneg _).trans (hD 1)
  refine integrable_of_norm_le_exp_neg_mul_sum_sq_fieldStrength
    ((((measurable_photonFermionWeight _ _ w ρ M _).mul ((Finset.measurable_prod _ fun κ _ ↦
      measurable_halfCellCopy p K (hO κ).measurable κ).comp
        measurable_fieldStrength))).aestronglyMeasurable) hε₀pos hr
    (C := D * ∏ κ, C κ) fun c ↦ ?_
  set F := fieldStrength (fun μ ↦ cubicProjHom (fun i ↦ K i * p) (Pi.single μ 1)) r 1 c
  set Q : (∀ ν, Fin (2 * K ν)) → ℝ := fun κ ↦
    ∑ σ ∈ (finite_baseCellPlaquettes p).toFinset, F (halfWallCell p K κ σ) ^ 2 with hQ
  have hQ0 : ∀ κ, 0 ≤ Q κ := fun κ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hQsum : ∑ κ, Q κ ≤ ∑ τ, F τ ^ 2 := sum_sum_halfWallCell_sq_le p K F
  have hS0 : 0 ≤ ∑ τ, F τ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hprod : |∏ κ, halfCellCopy p K κ (O κ) F| ≤
      (∏ κ, C κ) * Real.exp ((1 / 2 - ε₀) * ∑ τ, F τ ^ 2) := by
    rw [Finset.abs_prod]
    calc ∏ κ, |halfCellCopy p K κ (O κ) F|
        ≤ ∏ κ, (C κ * Real.exp ((1 / 2 - ε₀) * Q κ)) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun κ _ ↦ (hb κ κ F).trans
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
              (by linarith [hε₀le κ]) (hQ0 κ))) (hC κ))
      _ = (∏ κ, C κ) * Real.exp ((1 / 2 - ε₀) * ∑ κ, Q κ) := by
          rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.mul_sum]
      _ ≤ (∏ κ, C κ) * Real.exp ((1 / 2 - ε₀) * ∑ τ, F τ ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hQsum
            (by linarith))) (Finset.prod_nonneg fun κ _ ↦ hC κ)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (photonFermionWeight_nonneg _ _ _ _ _ _ c)]
  have hw : photonFermionWeight (cubicProjHom fun i ↦ K i * p) Matrix.pauli w ρ M
      (cubicBackground (fun i ↦ K i * p) 1) c ≤ D * Real.exp (-(∑ τ, F τ ^ 2) / 2) := by
    rw [photonFermionWeight, mul_comm]
    exact mul_le_mul_of_nonneg_right (hD _) (Real.exp_pos _).le
  calc photonFermionWeight (cubicProjHom fun i ↦ K i * p) Matrix.pauli w ρ M
        (cubicBackground (fun i ↦ K i * p) 1) c * |∏ κ, halfCellCopy p K κ (O κ) F|
      ≤ (D * Real.exp (-(∑ τ, F τ ^ 2) / 2)) *
          ((∏ κ, C κ) * Real.exp ((1 / 2 - ε₀) * ∑ τ, F τ ^ 2)) :=
        mul_le_mul hw hprod (abs_nonneg _) (by positivity)
    _ = D * (∏ κ, C κ) * Real.exp (-(ε₀ * ∑ τ, F τ ^ 2)) := by
        rw [show D * Real.exp (-(∑ τ, F τ ^ 2) / 2) *
            ((∏ κ, C κ) * Real.exp ((1 / 2 - ε₀) * ∑ τ, F τ ^ 2)) =
          D * (∏ κ, C κ) * (Real.exp (-(∑ τ, F τ ^ 2) / 2) *
            Real.exp ((1 / 2 - ε₀) * ∑ τ, F τ ^ 2)) by ring, ← Real.exp_add]
        congr 2
        ring

/-! ### The Cauchy–Schwarz inequality at a wall -/

/-- **The Cauchy–Schwarz inequality at a coordinate mirror** for the unnormalized functional of the
antiperiodic chamber weight: for real observables `G₁`, `G₂` of the upper cells of the mirror
`x_μ = c₀/2` with integrable reflected products,
`Z[G₁ · G₂ ∘ θ]² ≤ Z[G₁ · G₁ ∘ θ] Z[G₂ · G₂ ∘ θ]`. -/
theorem sq_halfTorusFunctional_reflect_le [∀ μ, NeZero (K μ * p)] {w : Fin 4 → ℝ}
    (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ : |ρ| < 1) (M : ℝ) {r : ℝ} (hr : 0 < r) (μ : Fin 3)
    (c₀ : ℤ) {G₁ G₂ : (CubicalCell (∀ i, ZMod (K i * p)) (Fin 3) 2 → ℝ) → ℝ}
    (hG₁ : Measurable G₁) (hG₂ : Measurable G₂)
    (hd₁ : DependsOn G₁ (cubicUpperCells (fun i ↦ K i * p) μ c₀ 2))
    (hd₂ : DependsOn G₂ (cubicUpperCells (fun i ↦ K i * p) μ c₀ 2))
    (hi : ∀ G G' : (CubicalCell (∀ i, ZMod (K i * p)) (Fin 3) 2 → ℝ) → ℝ,
      (G = G₁ ∨ G = G₂) → (G' = G₁ ∨ G' = G₂) →
      Integrable fun c : Configuration
          (fun ν ↦ cubicProjHom (fun i ↦ K i * p) (Pi.single ν 1)) r 1 ↦
        photonFermionWeight (cubicProjHom fun i ↦ K i * p) Matrix.pauli w ρ M
            (cubicBackground (fun i ↦ K i * p) 1) c *
          (G (fieldStrength _ r 1 c) * G' (pullback (R := ℝ)
            (LatticeReflection.cubicCoord (fun i ↦ K i * p) μ c₀).toFun
            (LatticeReflection.cubicCoord (fun i ↦ K i * p) μ c₀).dirs
            (LatticeReflection.cubicCoord (fun i ↦ K i * p) μ c₀).sign (Pi.single · 1) 2
            (fieldStrength _ r 1 c)))) :
    halfTorusFunctional p K w ρ M r (fun F ↦ G₁ F * G₂ (pullback (R := ℝ)
        (LatticeReflection.cubicCoord (fun i ↦ K i * p) μ c₀).toFun
        (LatticeReflection.cubicCoord (fun i ↦ K i * p) μ c₀).dirs
        (LatticeReflection.cubicCoord (fun i ↦ K i * p) μ c₀).sign (Pi.single · 1) 2 F)) ^ 2 ≤
      halfTorusFunctional p K w ρ M r (fun F ↦ G₁ F * G₁ (pullback (R := ℝ)
        (LatticeReflection.cubicCoord (fun i ↦ K i * p) μ c₀).toFun
        (LatticeReflection.cubicCoord (fun i ↦ K i * p) μ c₀).dirs
        (LatticeReflection.cubicCoord (fun i ↦ K i * p) μ c₀).sign (Pi.single · 1) 2 F)) *
      halfTorusFunctional p K w ρ M r (fun F ↦ G₂ F * G₂ (pullback (R := ℝ)
        (LatticeReflection.cubicCoord (fun i ↦ K i * p) μ c₀).toFun
        (LatticeReflection.cubicCoord (fun i ↦ K i * p) μ c₀).dirs
        (LatticeReflection.cubicCoord (fun i ↦ K i * p) μ c₀).sign (Pi.single · 1) 2 F)) := by
  classical
  set N : Fin 3 → ℕ := fun i ↦ K i * p with hN
  set θ := pullback (R := ℝ) (LatticeReflection.cubicCoord N μ c₀).toFun
    (LatticeReflection.cubicCoord N μ c₀).dirs (LatticeReflection.cubicCoord N μ c₀).sign
    (Pi.single · 1) 2 with hθ
  set Law := chamberLaw (cubicProjHom N) Matrix.pauli w ρ M (cubicBackground N 1) r with hLaw
  set fs := fieldStrength (fun ν ↦ cubicProjHom N (Pi.single ν 1)) r 1 with hfs
  set ν := Law.map fs with hν
  have hZ := integral_photonFermionWeight_pos (cubicProjHom N) Matrix.pauli w ρ M
    (cubicBackground N 1) hr Matrix.pauli_mul_add_pauli_mul (fun i ↦ (hw i).ne')
    ((sq_lt_one_iff_abs_lt_one ρ).2 hρ).ne
  set Zp := ∫ c : Configuration (fun ν ↦ cubicProjHom N (Pi.single ν 1)) r 1,
    photonFermionWeight (cubicProjHom N) Matrix.pauli w ρ M (cubicBackground N 1) c with hZp
  have : IsProbabilityMeasure Law := isProbabilityMeasure_chamberLaw _ _ _ _ _ _ hr
    Matrix.pauli_mul_add_pauli_mul (fun i ↦ (hw i).ne') ((sq_lt_one_iff_abs_lt_one ρ).2 hρ).ne
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff measurable_fieldStrength.aemeasurable).2 ‹_›
  have hθm : Measurable θ := by
    refine measurable_pi_iff.2 fun σ ↦ ?_
    simp only [hθ, pullback_apply]
    exact measurable_const.mul (measurable_pi_apply _)
  have hθθ : ∀ F, θ (θ F) = F := fun F ↦ LatticeReflection.pullback_pullback _ F
  have hinv : MeasurePreserving θ ν ν :=
    measurePreserving_chamberLaw_cubicBackground_cubicCoord (N := N) (σ := Matrix.pauli)
      (w := w) (ρ := ρ) (r := r) 1 μ c₀ (by simp) Matrix.isHermitian_pauli
      Matrix.pauli_mul_add_pauli_mul M hr
  have hRP := isReflectionPositiveOn_chamberLaw_cubicBackground_cubicCoord (N := N)
    (σ := Matrix.pauli) (w := w) (ρ := ρ) (r := r) 1 μ c₀ (by simp) Matrix.isHermitian_pauli
    Matrix.pauli_mul_add_pauli_mul (fun i ↦ (hw i).le) hρ.le M hr
  -- the functional of a bounded measurable observable is `Zp` times its expectation
  have hfun : ∀ h : (CubicalCell (∀ i, ZMod (N i)) (Fin 3) 2 → ℝ) → ℝ, Measurable h →
      halfTorusFunctional p K w ρ M r h = Zp * ∫ F, h F ∂ν := by
    intro h hh
    rw [hν, integral_map measurable_fieldStrength.aemeasurable hh.aestronglyMeasurable, hLaw,
      integral_chamberLaw]
    simp only [smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hZ.ne', one_mul]
    rfl
  -- the truncations
  set cl : ℕ → ℝ → ℝ := fun T a ↦ max (-(T : ℝ)) (min T a) with hcl
  have hclm : ∀ T, Continuous (cl T) := fun T ↦
    continuous_const.max (continuous_const.min continuous_id)
  have hclT : ∀ T : ℕ, ∀ a : ℝ, |cl T a| ≤ T := fun T a ↦
    abs_le.2 ⟨le_max_left _ _, max_le (by have : (0 : ℝ) ≤ T := Nat.cast_nonneg T; linarith)
      (min_le_left _ _)⟩
  have hcla : ∀ T : ℕ, ∀ a : ℝ, |cl T a| ≤ |a| := fun T a ↦ by
    have hT : (0 : ℝ) ≤ T := Nat.cast_nonneg T
    rw [abs_le]
    constructor
    · rcases le_total (T : ℝ) a with h | h
      · simp only [hcl, min_eq_left h]
        exact le_max_of_le_right (by linarith [abs_nonneg a])
      · simp only [hcl, min_eq_right h]
        exact le_max_of_le_right (neg_abs_le a)
    · refine max_le (by linarith [abs_nonneg a]) ?_
      rcases le_total (T : ℝ) a with h | h
      · rw [min_eq_left h]
        linarith [le_abs_self a]
      · rw [min_eq_right h]
        exact le_abs_self a
  have hcleq : ∀ T : ℕ, ∀ a : ℝ, |a| ≤ T → cl T a = a := fun T a h ↦ by
    simp only [hcl]
    rw [min_eq_right ((le_abs_self a).trans h), max_eq_right (by linarith [neg_abs_le a])]
  -- the bounded observables of the upper cells
  have hbd : ∀ (G : (CubicalCell (∀ i, ZMod (N i)) (Fin 3) 2 → ℝ) → ℝ), Measurable G →
      DependsOn G (cubicUpperCells N μ c₀ 2) → ∀ T,
        (fun F ↦ ((cl T (G F) : ℝ) : ℂ)) ∈
          RandomField.boundedObservables (E := ℝ) (cubicUpperCells N μ c₀ 2) := by
    intro G hG hd T
    refine ⟨(Complex.measurable_ofReal.comp
      ((hclm T).measurable.comp hG)).cylinderEvents_of_dependsOn
        fun F F' h ↦ by simp only [Function.comp_apply, hd h], T, fun F ↦ ?_⟩
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hclT T _
  -- Cauchy–Schwarz for the truncations, on the configurations
  set Zt : ℕ → ((CubicalCell (∀ i, ZMod (N i)) (Fin 3) 2 → ℝ) → ℝ) →
      ((CubicalCell (∀ i, ZMod (N i)) (Fin 3) 2 → ℝ) → ℝ) → ℝ :=
    fun T G G' ↦ halfTorusFunctional p K w ρ M r (fun F ↦ cl T (G F) * cl T (G' (θ F))) with hZt
  have hcsT : ∀ T, Zt T G₁ G₂ ^ 2 ≤ Zt T G₁ G₁ * Zt T G₂ G₂ := by
    intro T
    have hform : ∀ G G' : (CubicalCell (∀ i, ZMod (N i)) (Fin 3) 2 → ℝ) → ℝ, Measurable G →
        Measurable G' → RandomField.reflectedForm ν θ (fun F ↦ ((cl T (G' F) : ℝ) : ℂ))
          (fun F ↦ ((cl T (G F) : ℝ) : ℂ)) =
          (((∫ F, cl T (G F) * cl T (G' (θ F)) ∂ν) : ℝ) : ℂ) := by
      intro G G' hG hG'
      rw [RandomField.reflectedForm, ← integral_complex_ofReal]
      refine integral_congr_ae (Filter.Eventually.of_forall fun F ↦ ?_)
      simp only [Complex.conj_ofReal, Complex.ofReal_mul]
      ring
    have h := hRP.norm_reflectedForm_sq_le hθm hinv hθθ (hbd G₂ hG₂ hd₂ T) (hbd G₁ hG₁ hd₁ T)
    rw [hform G₁ G₂ hG₁ hG₂, hform G₂ G₂ hG₂ hG₂, hform G₁ G₁ hG₁ hG₁, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, Complex.ofReal_re, Complex.ofReal_re] at h
    have hm : ∀ G G' : (CubicalCell (∀ i, ZMod (N i)) (Fin 3) 2 → ℝ) → ℝ, Measurable G →
        Measurable G' → Measurable fun F ↦ cl T (G F) * cl T (G' (θ F)) := fun G G' hG hG' ↦
      ((hclm T).measurable.comp hG).mul ((hclm T).measurable.comp (hG'.comp hθm))
    simp only [hZt]
    rw [hfun _ (hm _ _ hG₁ hG₂), hfun _ (hm _ _ hG₁ hG₁), hfun _ (hm _ _ hG₂ hG₂)]
    have hZ0 : 0 ≤ Zp := hZ.le
    calc (Zp * ∫ F, cl T (G₁ F) * cl T (G₂ (θ F)) ∂ν) ^ 2
        = Zp ^ 2 * (∫ F, cl T (G₁ F) * cl T (G₂ (θ F)) ∂ν) ^ 2 := by ring
      _ ≤ Zp ^ 2 * ((∫ F, cl T (G₂ F) * cl T (G₂ (θ F)) ∂ν) *
          ∫ F, cl T (G₁ F) * cl T (G₁ (θ F)) ∂ν) :=
          mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ = (Zp * ∫ F, cl T (G₁ F) * cl T (G₁ (θ F)) ∂ν) *
          (Zp * ∫ F, cl T (G₂ F) * cl T (G₂ (θ F)) ∂ν) := by ring
  -- the limits of the truncations
  have hlim : ∀ G G' : (CubicalCell (∀ i, ZMod (N i)) (Fin 3) 2 → ℝ) → ℝ,
      (G = G₁ ∨ G = G₂) → (G' = G₁ ∨ G' = G₂) →
      Filter.Tendsto (fun T ↦ Zt T G G') Filter.atTop
        (nhds (halfTorusFunctional p K w ρ M r (fun F ↦ G F * G' (θ F)))) := by
    intro G G' hG hG'
    have hGm : Measurable G := by rcases hG with rfl | rfl <;> assumption
    have hG'm : Measurable G' := by rcases hG' with rfl | rfl <;> assumption
    have hint := hi G G' hG hG'
    refine tendsto_integral_of_dominated_convergence _ (fun T ↦ ?_) hint.norm
      (fun T ↦ Filter.Eventually.of_forall fun c ↦ ?_) (Filter.Eventually.of_forall fun c ↦ ?_)
    · exact ((measurable_photonFermionWeight _ _ w ρ M _).mul
        ((((hclm T).measurable.comp hGm).mul ((hclm T).measurable.comp (hG'm.comp hθm))).comp
          measurable_fieldStrength)).aestronglyMeasurable
    · simp only [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hcla T _) (hcla T _) (abs_nonneg _)
        (abs_nonneg _)) (abs_nonneg _)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop
        ⌈|G (fs c)| + |G' (θ (fs c))|⌉₊] with T hT
      have hT' : |G (fs c)| + |G' (θ (fs c))| ≤ T :=
        (Nat.le_ceil _).trans (by exact_mod_cast hT)
      rw [hcleq T _ (by linarith [abs_nonneg (G' (θ (fs c)))]),
        hcleq T _ (by linarith [abs_nonneg (G (fs c))])]
  exact le_of_tendsto_of_tendsto' ((hlim G₁ G₂ (Or.inl rfl) (Or.inr rfl)).pow 2)
    ((hlim G₁ G₁ (Or.inl rfl) (Or.inl rfl)).mul (hlim G₂ G₂ (Or.inr rfl) (Or.inr rfl))) hcsT

/-! ### The products of the copies split at a wall -/

/-- **The cells above the wall `w`**: `w, …, w + K μ - 1` in the direction `μ`. -/
def halfCellsAbove (μ : Fin 3) [NeZero (K μ)] (w : ZMod (2 * K μ)) :
    Finset (∀ ν, Fin (2 * K ν)) :=
  Finset.univ.filter fun κ ↦ (((κ μ : ℕ) : ZMod (2 * K μ)) - w).val < K μ

theorem mem_halfCellsAbove {μ : Fin 3} [NeZero (K μ)] {w : ZMod (2 * K μ)}
    {κ : ∀ ν, Fin (2 * K ν)} :
    κ ∈ halfCellsAbove K μ w ↔ (((κ μ : ℕ) : ZMod (2 * K μ)) - w).val < K μ := by
  simp [halfCellsAbove]

theorem mem_halfCellsAbove_halfCellWallMirror {μ : Fin 3} [NeZero (K μ)] {w : ZMod (2 * K μ)}
    {κ : ∀ ν, Fin (2 * K ν)} :
    halfCellWallMirror K μ w κ ∈ halfCellsAbove K μ w ↔ κ ∉ halfCellsAbove K μ w := by
  rw [mem_halfCellsAbove, mem_halfCellsAbove, halfCellWallMirror_apply_self,
    natCast_halfWallMirrorIndex]
  exact MeasureTheory.GibbsMeasure.val_sub_lt_iff_reflect w _

/-- **A product of copies over all cells splits at a wall** into the copies above the wall and
the reflection of the copies of the mirrored observables above the wall. -/
theorem prod_halfCellCopy_wall_split (μ : Fin 3) [NeZero (K μ)] (w : ZMod (2 * K μ))
    (Y : (∀ ν, Fin (2 * K ν)) → (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ)
    (F : CubicalCell (∀ i, ZMod (K i * p)) (Fin 3) 2 → ℝ) :
    ∏ κ, halfCellCopy p K κ (Y κ) F =
      (∏ κ ∈ halfCellsAbove K μ w, halfCellCopy p K κ (Y κ) F) *
        ∏ κ ∈ halfCellsAbove K μ w, halfCellCopy p K κ (Y (halfCellWallMirror K μ w κ))
          (pullback (R := ℝ) (halfWallRefl p K μ w).toFun (halfWallRefl p K μ w).dirs
            (halfWallRefl p K μ w).sign (Pi.single · 1) 2 F) := by
  classical
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
    (fun κ : ∀ ν, Fin (2 * K ν) ↦ (((κ μ : ℕ) : ZMod (2 * K μ)) - w).val < K μ)]
  congr 1
  refine Finset.prod_nbij' (halfCellWallMirror K μ w) (halfCellWallMirror K μ w) ?_ ?_ ?_ ?_ ?_
  · intro κ hκ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hκ
    exact (mem_halfCellsAbove_halfCellWallMirror K).2 fun h ↦ hκ ((mem_halfCellsAbove K).1 h)
  · intro κ hκ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro h
    exact ((mem_halfCellsAbove_halfCellWallMirror K).1 ((mem_halfCellsAbove K).2 h)) hκ
  · intro κ _
    exact halfCellWallMirror_halfCellWallMirror K μ w κ
  · intro κ _
    exact halfCellWallMirror_halfCellWallMirror K μ w κ
  · intro κ _
    rw [← halfCellCopy_halfCellWallMirror, halfCellWallMirror_halfCellWallMirror]

/-- **The product of the copies of a family over two halves of a wall is integrable**: the copies
above the wall of one family times the reflected copies above the wall of another. -/
theorem integrable_prod_halfCellsAbove_mul [∀ ν, NeZero (K ν * p)] (w : Fin 4 → ℝ) (ρ M : ℝ)
    {r : ℝ} (hr : 0 < r) (μ : Fin 3) [NeZero (K μ)] (w' : ZMod (2 * K μ))
    {Xg Xg' : (∀ ν, Fin (2 * K ν)) → (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ}
    (hXg : ∀ κ, IsHalfCellObservable p (Xg κ)) (hXg' : ∀ κ, IsHalfCellObservable p (Xg' κ)) :
    Integrable fun c : Configuration (fun ν ↦ cubicProjHom (fun i ↦ K i * p) (Pi.single ν 1)) r 1 ↦
      photonFermionWeight (cubicProjHom fun i ↦ K i * p) Matrix.pauli w ρ M
          (cubicBackground (fun i ↦ K i * p) 1) c *
        ((∏ κ ∈ halfCellsAbove K μ w', halfCellCopy p K κ (Xg κ) (fieldStrength _ r 1 c)) *
          ∏ κ ∈ halfCellsAbove K μ w', halfCellCopy p K κ (Xg' κ)
            (pullback (R := ℝ) (halfWallRefl p K μ w').toFun (halfWallRefl p K μ w').dirs
              (halfWallRefl p K μ w').sign (Pi.single · 1) 2 (fieldStrength _ r 1 c))) := by
  classical
  set Y : (∀ ν, Fin (2 * K ν)) → (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ := fun κ ↦
    if κ ∈ halfCellsAbove K μ w' then Xg κ else Xg' (halfCellWallMirror K μ w' κ) with hY
  have hYO : ∀ κ, IsHalfCellObservable p (Y κ) := fun κ ↦ by
    simp only [hY]
    split_ifs
    · exact hXg κ
    · exact hXg' _
  refine (integrable_photonFermionWeight_mul_prod_halfCellCopy p K w ρ M hr hYO).congr
    (Filter.Eventually.of_forall fun c ↦ ?_)
  simp only
  congr 1
  rw [prod_halfCellCopy_wall_split p K μ w' Y]
  congr 1
  · exact Finset.prod_congr rfl fun κ hκ ↦ by simp only [hY, ite_eq_left hκ]
  · refine Finset.prod_congr rfl fun κ hκ ↦ ?_
    have hm : halfCellWallMirror K μ w' κ ∉ halfCellsAbove K μ w' := fun h ↦
      ((mem_halfCellsAbove_halfCellWallMirror K).1 h) hκ
    simp only [hY, ite_eq_right hm, halfCellWallMirror_halfCellWallMirror]


end AbelianGauge
