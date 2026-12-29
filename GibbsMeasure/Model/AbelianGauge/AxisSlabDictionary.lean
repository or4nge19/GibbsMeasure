/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.AdmissibleCellArray
public import GibbsMeasure.Model.AbelianGauge.ElongatedTorusChessboard
public import GibbsMeasure.Model.AbelianGauge.SlabChamberChessboard
public import GibbsMeasure.Model.AbelianGauge.TranslationGauge

/-!
# The bosonic dictionary of the thick slabs and the slabs of the direction `x₁`

The coordinate chessboard estimates read the thick slab `J` of a direction `μ` of `∏ᵢ ℤ/mᵢ`
through its labels `Fin (2L + 2) ×ₗ SlabIndex` (`thickFrameSite`, `slabBlockEquiv`,
`sliceIsometry`); the reductions along `x₁` read their insertions on the slabs of the plane
cylinder `ℤ³ ⧸ S` through `readSlab`. This file proves the bosonic halves of both readings.

* `slabBlockEquiv_thickEquiv_thickHalf`, `signedPerm_sliceIsometry_zero`: the chamber with spin of
  a thick label in the time-slice presentation; the presentation of the direction `0` has the
  identity linear part. `pairMap_slabTwist_single`: the twist `slabTwist` of the upper half-slabs
  is diagonal on the generators.
* `agreeOn_move_shiftData`, `agreeOn_move_reflData`: **the bosonic dictionary**: on the cells of
  the open thick slab `I` of a direction `μ`, the link phases and the field moved from the thick
  slab `J` (`movePhase`, `moveField`) are the data translated by `(e_J - e_I) e_μ` for an odd `J`
  (`shiftData`) and reflected by `x_μ ↦ e_I + e_J' + 1 - x_μ` for an even `J` (`reflData` of
  `LatticeReflection.cubicCoord`; `e_I` the lowest, `e_J'` the highest time of a thick slab). So
  the layer moves of a cell array are its cell integrands at the translated or reflected
  configuration (`IsCellArray.layerMove_apply_of_odd`, `IsCellArray.layerMove_apply_of_even`,
  `IsCellArray.layerMove_cellData`).
* `readSlab_add`, `readSlab_axisStep`, `slabMirrorVar_readSlab`: **the plane side of the bosonic
  dictionary**: the slab at `s + v` of torus variables is the slab at `s` of their translate by
  `π v`, and the mirror of a slab is the slab of the reflected variables (every coordinate torus
  is invariant under the negation of `x₁`, `map_axisNeg_frameLattice_coordFrame`), with `r` added
  on the reversed links: a representative of the reflected configuration
  (`mk_reflectRep_add_integerShift`).
* `chamberFunctional_shiftAut_single_eq`: **the C-side seam**: on `∏ᵢ ℤ/mᵢ` with the
  antiperiodic background, the translation by `e_μ` keeps the chamber functional of an even
  insertion with fermion fields off the site plane `x_μ = -1`.
-/

@[expose] public section

open CubicalCochain CubicalCell AffineSignedPerm LatticeGauge ExteriorAlgebra

namespace AbelianGauge

/-! ### The thick labels of the time-slice presentation -/

section TimeSlice

variable {n : ℕ} {m : Fin (n + 1) → ℕ} [∀ i, NeZero (m i)] {s : Type*} [Fintype s]
  (μ : Fin (n + 1)) {k N L : ℕ} (hk : k + 2 = (2 * N + 2) * (L + 1))
  {e : Fin (k + 2) ≃ ZMod (m μ)}

/-- **The chamber with spin of a thick label** in the time-slice presentation: the half `h` of the
slab `p` of the thick slab `J`. -/
theorem slabBlockEquiv_thickEquiv_thickHalf (J : Fin (2 * N + 2)) (p : Fin (L + 1)) (h : Fin 2)
    (a : SlabIndex s n (SliceSpace m μ)) :
    slabBlockEquiv (1 : ZMod (m μ)) s e (thickEquiv (SlabIndex s n (SliceSpace m μ))
      (two_mul_add_eq_of_eq hk) (toLex (J, toLex (thickHalf L (p, h), a)))) =
      (slabChamber (1 : ZMod (m μ)) e (thickSlab hk J p, h) (slabLabel a).1, (slabLabel a).2) := by
  rw [thickEquiv_apply, thickCut_thickHalf hk]
  simp [slabBlockEquiv, pairEquiv, slabEquiv_apply]

/-- The time-slice presentation of the direction `0` has the identity linear part. -/
theorem signedPerm_sliceIsometry_zero (m : Fin (n + 1) → ℕ) :
    (sliceIsometry m 0).signedPerm = 1 := by
  refine SemidirectProduct.ext ?_ ?_
  · funext j
    rfl
  · refine Equiv.ext fun i ↦ ?_
    change sliceDirs 0 i = i
    induction i using Fin.cases with
    | zero => exact sliceDirs_zero 0
    | succ j => rw [sliceDirs_succ, Fin.succAbove_zero]

end TimeSlice

/-! ### The twist of the upper half-slabs on a generator -/

section Twist

/-- **The twist of the upper half-slabs on a generator**: `slabTwist` is diagonal. -/
theorem pairMap_slabTwist_single {n : ℕ} {T Y s : Type*} [DecidableEq T] [DecidableEq Y]
    [DecidableEq s] [Fintype T] [Fintype Y] [Fintype s]
    [LinearOrder (((T × Y) × SignedPerm (Fin (n + 1))) × s)] (ev : s → ℝ)
    (q : (((T × Y) × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2) :
    pairMap (slabTwist ev) (slabTwist ev) (Pi.single q 1) =
      slabTwist ev (ofLex q).1 (ofLex q).1 • Pi.single q 1 := by
  obtain ⟨⟨x, c⟩, rfl⟩ := toLex.surjective q
  have hoff : ∀ y, y ≠ x → slabTwist ev y x = 0 := fun y hy ↦ Matrix.diagonal_apply_ne _ hy
  have hc : c = 0 ∨ c = 1 := by fin_cases c <;> simp
  rcases hc with rfl | rfl
  · rw [pairMap_single_zero, Finset.sum_eq_single x (fun y _ hy ↦ by rw [hoff y hy, zero_smul])
      (by simp), ofLex_toLex]
  · rw [pairMap_single_one, Finset.sum_eq_single x (fun y _ hy ↦ by rw [hoff y hy, zero_smul])
      (by simp), ofLex_toLex]

end Twist

/-! ### The bosonic dictionary: the moves of the cubic slabs are translations and reflections -/

section MoveIsometry

/-- **The times of a thick slab go up by one** from its lowest time. -/
theorem thickTimes_eq_add_of_finRotate {M k K L : ℕ} (hk : k + 2 = (K + 2) * (L + 1))
    {e : Fin (k + 2) ≃ ZMod M} (he : ∀ i, e (finRotate (k + 2) i) + 1 = e i) (J : Fin (K + 2))
    (l : Fin (L + 1)) : thickTimes hk e (J, l) = thickTimes hk e (J, 0) + ((l : ℕ) : ZMod M) := by
  rw [thickTimes_apply, thickTimes_apply, apply_eq_apply_zero_sub he,
    apply_eq_apply_zero_sub he (thickSlab hk J _), val_thickSlab, val_thickSlab, Fin.val_rev,
    Fin.rev_zero, Fin.val_last]
  have hl := l.isLt
  rw [show L + 1 - ((l : ℕ) + 1) = L - l by omega]
  push_cast [Nat.cast_sub (by omega : (l : ℕ) ≤ L)]
  ring

variable {n : ℕ} (m : Fin (n + 1) → ℕ) (μ : Fin (n + 1))

/-- **The slice presentation is covariant under the time translations.** -/
theorem sliceIsometry_cellMap_time_add {d : ℕ} (δ : ZMod (m μ))
    (c : CubicalCell (ZMod (m μ) × SliceSpace m μ) (Fin (n + 1)) d) :
    (sliceIsometry m μ).cellMap ⟨(c.site.1 + δ, c.site.2), c.dirs⟩ =
      ⟨((sliceIsometry m μ).cellMap c).site + Pi.single μ δ,
        ((sliceIsometry m μ).cellMap c).dirs⟩ := by
  rw [sliceIsometry_cellMap, sliceIsometry_cellMap]
  refine CubicalCell.ext ?_ rfl
  funext i
  induction i using Fin.succAboveCases μ with
  | x => simp
  | p j => simp [Fin.succAbove_ne]

theorem notMem_dirs_sliceIsometry_cellMap_spatialCell {d : ℕ} (t : ZMod (m μ))
    (b : CubicalCell (SliceSpace m μ) (Fin n) d) :
    μ ∉ (((sliceIsometry m μ).cellMap (spatialCell t b)).dirs : Finset (Fin (n + 1))) := by
  rw [sliceIsometry_cellMap]
  change μ ∉ Finset.map (sliceDirs μ).toEmbedding (Finset.map (Fin.succEmb n) _)
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, Fin.coe_succEmb, not_exists, not_and]
  rintro _ ⟨j, -, rfl⟩
  rw [sliceDirs_succ]
  exact Fin.succAbove_ne μ j

theorem mem_dirs_sliceIsometry_cellMap_temporalCell {d : ℕ} (t : ZMod (m μ))
    (b : CubicalCell (SliceSpace m μ) (Fin n) d) :
    μ ∈ (((sliceIsometry m μ).cellMap (temporalCell t b)).dirs : Finset (Fin (n + 1))) := by
  rw [sliceIsometry_cellMap]
  change μ ∈ Finset.map (sliceDirs μ).toEmbedding (insert 0 _)
  exact Finset.mem_map.2 ⟨0, Finset.mem_insert_self _ _, sliceDirs_zero μ⟩

/-- **The coordinate reflection `x_μ ↦ c - x_μ` on the spatial cells of the slices**: the
slice at the time `t` goes to the slice at `c - t`. -/
theorem cubicCoord_cellMap_sliceIsometry_spatialCell {d : ℕ} (c : ℤ) (t : ZMod (m μ))
    (b : CubicalCell (SliceSpace m μ) (Fin n) d) :
    (LatticeReflection.cubicCoord m μ c).cellMap ((sliceIsometry m μ).cellMap (spatialCell t b)) =
      (sliceIsometry m μ).cellMap (spatialCell ((c : ZMod (m μ)) - t) b) := by
  refine CubicalCell.ext ?_ (Subtype.ext ?_)
  · rw [LatticeReflection.cubicCoord_cellMap_site, ite_eq_right
      (notMem_dirs_sliceIsometry_cellMap_spatialCell m μ t b),
      LatticeReflection.cubicCoord_toFun, sliceIsometry_cellMap, sliceIsometry_cellMap]
    change Function.update (Fin.insertNth (α := fun i ↦ ZMod (m i)) μ t b.site) μ
      ((c : ZMod (m μ)) - Fin.insertNth (α := fun i ↦ ZMod (m i)) μ t b.site μ) = _
    rw [Fin.insertNth_apply_same, Fin.update_insertNth]
    rfl
  · rw [LatticeReflection.coe_cubicCoord_cellMap_dirs]
    rfl

/-- **The coordinate reflection `x_μ ↦ c - x_μ` on the temporal cells of the slices**: the step
from `t` to `t + 1` goes to the step from `c - t - 1` to `c - t`. -/
theorem cubicCoord_cellMap_sliceIsometry_temporalCell {d : ℕ} (c : ℤ) (t : ZMod (m μ))
    (b : CubicalCell (SliceSpace m μ) (Fin n) d) :
    (LatticeReflection.cubicCoord m μ c).cellMap
        ((sliceIsometry m μ).cellMap (temporalCell t b)) =
      (sliceIsometry m μ).cellMap (temporalCell ((c : ZMod (m μ)) - t - 1) b) := by
  refine CubicalCell.ext ?_ (Subtype.ext ?_)
  · rw [LatticeReflection.cubicCoord_cellMap_site, ite_eq_left
      (mem_dirs_sliceIsometry_cellMap_temporalCell m μ t b),
      LatticeReflection.cubicCoord_toFun, sliceIsometry_cellMap, sliceIsometry_cellMap]
    change Function.update (Fin.insertNth (α := fun i ↦ ZMod (m i)) μ t b.site) μ
      ((c : ZMod (m μ)) - Fin.insertNth (α := fun i ↦ ZMod (m i)) μ t b.site μ) -
        Pi.single μ 1 = Fin.insertNth (α := fun i ↦ ZMod (m i)) μ ((c : ZMod (m μ)) - t - 1) b.site
    rw [Fin.insertNth_apply_same, Fin.update_insertNth]
    funext i
    induction i using Fin.succAboveCases μ with
    | x => simp
    | p j => simp [Fin.succAbove_ne]
  · rw [LatticeReflection.coe_cubicCoord_cellMap_dirs]
    rfl

end MoveIsometry

section MovePhase

variable {n : ℕ} (m : Fin (n + 1) → ℕ) (μ : Fin (n + 1)) {k N L : ℕ}
  (hk : k + 2 = (2 * N + 2) * (L + 1)) (e : Fin (k + 2) ≃ ZMod (m μ)) {r : ℝ}

/-- The time of a cell of the open slab `I`: its time is the step `l` of `I`. -/
theorem thickTimes_symm_fst_eq {I : Fin (2 * N + 2)} {t : ZMod (m μ)}
    (h : ((thickTimes hk e).symm t).1 = I) :
    thickTimes hk e (I, ((thickTimes hk e).symm t).2) = t := by
  rw [← h, Prod.mk.eta, Equiv.apply_symm_apply]

/-- **The phases of the open slab `I` read from the slab data of the thick slab `J`** are the
phases of the time translate by `e_J - e_I` (`e_J` the lowest time of `J`). -/
theorem slicePhaseOf_cubicSlabPhase (he : ∀ i, e (finRotate (k + 2) i) + 1 = e i)
    (I J : Fin (2 * N + 2)) (θ : CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 1 → AddCircle r)
    {c : CubicalCell (ZMod (m μ) × SliceSpace m μ) (Fin (n + 1)) 1}
    (hc : (sliceIsometry m μ).cellMap c ∈ thickPlaquettes μ hk e I) :
    slicePhaseOf m μ hk e I (cubicSlabPhase m μ hk e J θ) c =
      slicePhasePullback m μ θ ⟨(c.site.1 + (thickTimes hk e (J, 0) - thickTimes hk e (I, 0)),
        c.site.2), c.dirs⟩ := by
  obtain ⟨x, rfl⟩ :=
    (cellEquiv (T := ZMod (m μ)) (Y := SliceSpace m μ) (n := n) (k := 0)).surjective c
  rcases x with ⟨t, b⟩ | ⟨t, b⟩
  · simp only [cellEquiv_inl] at hc ⊢
    rw [cellMap_spatialCell_mem_thickPlaquettes_iff, mem_thickInterior_iff] at hc
    rw [slicePhaseOf_spatialCell, ite_eq_left hc]
    change slicePhasePullback m μ θ (spatialCell (slabTime (1 : ZMod (m μ)) (thickTimes hk e) J
      ((thickTimes hk e).symm t).2.castSucc) b) = slicePhasePullback m μ θ (spatialCell
        (t + (thickTimes hk e (J, 0) - thickTimes hk e (I, 0))) b)
    nth_rw 2 [← thickTimes_symm_fst_eq m μ hk e hc.1]
    rw [slabTime_castSucc, thickTimes_eq_add_of_finRotate hk he,
      thickTimes_eq_add_of_finRotate hk he I]
    congr 2
    abel
  · simp only [cellEquiv_inr] at hc ⊢
    rw [cellMap_temporalCell_mem_thickPlaquettes_iff, mem_stepTimes_iff] at hc
    rw [slicePhaseOf_temporalCell, ite_eq_left hc]
    change slicePhasePullback m μ θ (temporalCell (thickTimes hk e (J,
      ((thickTimes hk e).symm t).2)) b) = slicePhasePullback m μ θ (temporalCell
        (t + (thickTimes hk e (J, 0) - thickTimes hk e (I, 0))) b)
    nth_rw 2 [← thickTimes_symm_fst_eq m μ hk e hc]
    rw [thickTimes_eq_add_of_finRotate hk he, thickTimes_eq_add_of_finRotate hk he I]
    congr 2
    abel

/-- **The phases of the open slab `I` read from the reflected slab data of the thick slab `J`**
are the phases of the reflection `x_μ ↦ c - x_μ`, `c = e_I + e_J' + 1` (`e_I` the lowest time
of `I`, `e_J'` the highest time of `J`): `θ` at the reflected spatial cell, `-θ` at the reflected
temporal cell. -/
theorem slicePhaseOf_reflectSlabPhaseData_cubicSlabPhase
    (he : ∀ i, e (finRotate (k + 2) i) + 1 = e i) (I J : Fin (2 * N + 2)) {c₀ : ℤ}
    (hc₀ : (c₀ : ZMod (m μ)) = thickTimes hk e (I, 0) + thickTimes hk e (J, Fin.last L) + 1)
    (θ : CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 1 → AddCircle r) (t : ZMod (m μ)) :
    (∀ b : CubicalCell (SliceSpace m μ) (Fin n) 1,
      (sliceIsometry m μ).cellMap (spatialCell t b) ∈ thickPlaquettes μ hk e I →
      slicePhaseOf m μ hk e I (reflectSlabPhaseData (cubicSlabPhase m μ hk e J θ))
        (spatialCell t b) = slicePhasePullback m μ θ (spatialCell ((c₀ : ZMod (m μ)) - t) b)) ∧
    ∀ b : CubicalCell (SliceSpace m μ) (Fin n) 0,
      (sliceIsometry m μ).cellMap (temporalCell t b) ∈ thickPlaquettes μ hk e I →
      slicePhaseOf m μ hk e I (reflectSlabPhaseData (cubicSlabPhase m μ hk e J θ))
        (temporalCell t b) =
          -slicePhasePullback m μ θ (temporalCell ((c₀ : ZMod (m μ)) - t - 1) b) := by
  have hrev (l : Fin (L + 1)) : thickTimes hk e (J, l.rev) =
      (c₀ : ZMod (m μ)) - thickTimes hk e (I, l) - 1 := by
    rw [hc₀, thickTimes_eq_add_of_finRotate hk he J l.rev, thickTimes_eq_add_of_finRotate hk he I l,
      thickTimes_eq_add_of_finRotate hk he J (Fin.last L), Fin.val_rev, Fin.val_last]
    have hl := l.isLt
    rw [show L + 1 - ((l : ℕ) + 1) = L - l by omega]
    push_cast [Nat.cast_sub (by omega : (l : ℕ) ≤ L)]
    ring
  refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · rw [cellMap_spatialCell_mem_thickPlaquettes_iff, mem_thickInterior_iff] at hb
    rw [slicePhaseOf_spatialCell, ite_eq_left hb]
    change slicePhasePullback m μ θ (spatialCell (slabTime (1 : ZMod (m μ)) (thickTimes hk e) J
      ((thickTimes hk e).symm t).2.castSucc.rev) b) = _
    rw [Fin.rev_castSucc, slabTime_succ (fun j l ↦ thickTimes_castSucc_add 1 hk he j l), hrev,
      thickTimes_symm_fst_eq m μ hk e hb.1, sub_add_cancel]
  · rw [cellMap_temporalCell_mem_thickPlaquettes_iff, mem_stepTimes_iff] at hb
    rw [slicePhaseOf_temporalCell, ite_eq_left hb]
    change -slicePhasePullback m μ θ (temporalCell (thickTimes hk e (J,
      ((thickTimes hk e).symm t).2.rev)) b) = _
    rw [hrev, thickTimes_symm_fst_eq m μ hk e hb]

/-- **The field of the open slab `I` read from the slab data of the thick slab `J`** is the
field of the time translate by `e_J - e_I`. -/
theorem sliceFieldOf_cubicSlabField (he : ∀ i, e (finRotate (k + 2) i) + 1 = e i)
    (I J : Fin (2 * N + 2)) (β : CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 2 → ℝ)
    {c : CubicalCell (ZMod (m μ) × SliceSpace m μ) (Fin (n + 1)) 2}
    (hc : (sliceIsometry m μ).cellMap c ∈ thickPlaquettes μ hk e I) :
    sliceFieldOf m μ hk e I (cubicSlabField m μ hk e J β) c =
      slicePullback m μ β ⟨(c.site.1 + (thickTimes hk e (J, 0) - thickTimes hk e (I, 0)),
        c.site.2), c.dirs⟩ := by
  obtain ⟨x, rfl⟩ :=
    (cellEquiv (T := ZMod (m μ)) (Y := SliceSpace m μ) (n := n) (k := 1)).surjective c
  rcases x with ⟨t, b⟩ | ⟨t, b⟩
  · simp only [cellEquiv_inl] at hc ⊢
    rw [cellMap_spatialCell_mem_thickPlaquettes_iff, mem_thickInterior_iff] at hc
    rw [sliceFieldOf_spatialCell, ite_eq_left hc]
    change slicePullback m μ β (spatialCell (slabTime (1 : ZMod (m μ)) (thickTimes hk e) J
      ((thickTimes hk e).symm t).2.castSucc) b) = slicePullback m μ β (spatialCell
        (t + (thickTimes hk e (J, 0) - thickTimes hk e (I, 0))) b)
    nth_rw 2 [← thickTimes_symm_fst_eq m μ hk e hc.1]
    rw [slabTime_castSucc, thickTimes_eq_add_of_finRotate hk he,
      thickTimes_eq_add_of_finRotate hk he I]
    congr 2
    abel
  · simp only [cellEquiv_inr] at hc ⊢
    rw [cellMap_temporalCell_mem_thickPlaquettes_iff, mem_stepTimes_iff] at hc
    rw [sliceFieldOf_temporalCell, ite_eq_left hc]
    change slicePullback m μ β (temporalCell (thickTimes hk e (J,
      ((thickTimes hk e).symm t).2)) b) = slicePullback m μ β (temporalCell
        (t + (thickTimes hk e (J, 0) - thickTimes hk e (I, 0))) b)
    nth_rw 2 [← thickTimes_symm_fst_eq m μ hk e hc]
    rw [thickTimes_eq_add_of_finRotate hk he, thickTimes_eq_add_of_finRotate hk he I]
    congr 2
    abel

/-- **The field of the open slab `I` read from the reflected slab data of the thick slab `J`**
is the field of the reflection `x_μ ↦ c - x_μ`, `c = e_I + e_J' + 1`: `β` at the reflected
spatial plaquette, `-β` at the reflected temporal plaquette. -/
theorem sliceFieldOf_reflectSlabFieldData_cubicSlabField
    (he : ∀ i, e (finRotate (k + 2) i) + 1 = e i) (I J : Fin (2 * N + 2)) {c₀ : ℤ}
    (hc₀ : (c₀ : ZMod (m μ)) = thickTimes hk e (I, 0) + thickTimes hk e (J, Fin.last L) + 1)
    (β : CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 2 → ℝ) (t : ZMod (m μ)) :
    (∀ b : CubicalCell (SliceSpace m μ) (Fin n) 2,
      (sliceIsometry m μ).cellMap (spatialCell t b) ∈ thickPlaquettes μ hk e I →
      sliceFieldOf m μ hk e I (reflectSlabFieldData (cubicSlabField m μ hk e J β))
        (spatialCell t b) = slicePullback m μ β (spatialCell ((c₀ : ZMod (m μ)) - t) b)) ∧
    ∀ b : CubicalCell (SliceSpace m μ) (Fin n) 1,
      (sliceIsometry m μ).cellMap (temporalCell t b) ∈ thickPlaquettes μ hk e I →
      sliceFieldOf m μ hk e I (reflectSlabFieldData (cubicSlabField m μ hk e J β))
        (temporalCell t b) =
          -slicePullback m μ β (temporalCell ((c₀ : ZMod (m μ)) - t - 1) b) := by
  have hrev (l : Fin (L + 1)) : thickTimes hk e (J, l.rev) =
      (c₀ : ZMod (m μ)) - thickTimes hk e (I, l) - 1 := by
    rw [hc₀, thickTimes_eq_add_of_finRotate hk he J l.rev, thickTimes_eq_add_of_finRotate hk he I l,
      thickTimes_eq_add_of_finRotate hk he J (Fin.last L), Fin.val_rev, Fin.val_last]
    have hl := l.isLt
    rw [show L + 1 - ((l : ℕ) + 1) = L - l by omega]
    push_cast [Nat.cast_sub (by omega : (l : ℕ) ≤ L)]
    ring
  refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · rw [cellMap_spatialCell_mem_thickPlaquettes_iff, mem_thickInterior_iff] at hb
    rw [sliceFieldOf_spatialCell, ite_eq_left hb]
    change slicePullback m μ β (spatialCell (slabTime (1 : ZMod (m μ)) (thickTimes hk e) J
      ((thickTimes hk e).symm t).2.castSucc.rev) b) = _
    rw [Fin.rev_castSucc, slabTime_succ (fun j l ↦ thickTimes_castSucc_add 1 hk he j l), hrev,
      thickTimes_symm_fst_eq m μ hk e hb.1, sub_add_cancel]
  · rw [cellMap_temporalCell_mem_thickPlaquettes_iff, mem_stepTimes_iff] at hb
    rw [sliceFieldOf_temporalCell, ite_eq_left hb]
    change -slicePullback m μ β (temporalCell (thickTimes hk e (J,
      ((thickTimes hk e).symm t).2.rev)) b) = _
    rw [hrev, thickTimes_symm_fst_eq m μ hk e hb]

end MovePhase

section Moves

variable {n : ℕ} {m : Fin (n + 1) → ℕ} {k N L : Fin (n + 1) → ℕ}
  (hk : ∀ μ, k μ + 2 = (2 * N μ + 2) * (L μ + 1)) (e : ∀ μ, Fin (k μ + 2) ≃ ZMod (m μ))

/-- **The move from an odd thick slab is a translation on the open slab**: for an odd `J`, the
link phases and the field moved from the thick slab `J` to the thick slab `I` of the direction
`μ` agree on the cells of the open slab `I` with the data translated by `(e_J - e_I) e_μ`
(`shiftData`; `e_J` the lowest time of `J`). -/
theorem agreeOn_move_shiftData {μ : Fin (n + 1)}
    (he : ∀ i, e μ (finRotate (k μ + 2) i) + 1 = e μ i) {r : ℝ} (I J : Fin (2 * N μ + 2))
    (hJ : (J : ℕ) % 2 = 1) (q : CubicData m r) :
    AgreeOn (thickPlaquettes μ (hk μ) (e μ) I) (thickPlaquettes μ (hk μ) (e μ) I)
      (movePhase hk e μ I J q.1, moveField hk e μ I J q.2)
      (shiftData (Pi.single μ (thickTimes (hk μ) (e μ) (J, 0) -
        thickTimes (hk μ) (e μ) (I, 0))) q) := by
  have hJ' : ¬(J : ℕ) % 2 = 0 := by omega
  refine ⟨fun b hb ↦ ?_, fun σ hσ ↦ ?_⟩
  · obtain ⟨c, rfl⟩ := ((sliceIsometry m μ).cellEquiv 1).surjective b
    rw [LatticeIsometry.cellEquiv_apply] at hb ⊢
    change slabPhaseCubic m μ (hk μ) (e μ) I (if (J : ℕ) % 2 = 0 then _ else _) _ =
      q.1 ⟨_ + _, _⟩
    rw [ite_eq_right hJ', slabPhaseCubic_cellMap,
      slicePhaseOf_cubicSlabPhase m μ (hk μ) (e μ) he I J q.1 hb, slicePhasePullback, smul_smul,
      LatticeIsometry.orientation_mul_self, one_smul, sliceIsometry_cellMap_time_add]
  · obtain ⟨c, rfl⟩ := ((sliceIsometry m μ).cellEquiv 2).surjective σ
    rw [LatticeIsometry.cellEquiv_apply] at hσ ⊢
    change slabFieldCubic m μ (hk μ) (e μ) I (if (J : ℕ) % 2 = 0 then _ else _) _ =
      q.2 ⟨_ + _, _⟩
    rw [ite_eq_right hJ', slabFieldCubic_cellMap,
      sliceFieldOf_cubicSlabField m μ (hk μ) (e μ) he I J q.2 hσ, slicePullback,
      LatticeIsometry.pullback_eq, ← mul_assoc, LatticeIsometry.orientation_mul_self, one_mul,
      sliceIsometry_cellMap_time_add]

/-- **The move from an even thick slab is a reflection on the open slab**: for an even `J`, the
link phases and the field moved from the thick slab `J` to the thick slab `I` of the direction
`μ` agree on the cells of the open slab `I` with the data reflected by `x_μ ↦ c - x_μ`
(`reflData` of `LatticeReflection.cubicCoord`), `c = e_I + e_J' + 1` (`e_I` the lowest time of
`I`, `e_J'` the highest time of `J`; every residue is an integer cast,
`ZMod.intCast_surjective`). -/
theorem agreeOn_move_reflData {μ : Fin (n + 1)}
    (he : ∀ i, e μ (finRotate (k μ + 2) i) + 1 = e μ i) {r : ℝ} (I J : Fin (2 * N μ + 2))
    (hJ : (J : ℕ) % 2 = 0) {c₀ : ℤ} (hc₀ : (c₀ : ZMod (m μ)) = thickTimes (hk μ) (e μ) (I, 0) +
      thickTimes (hk μ) (e μ) (J, Fin.last (L μ)) + 1) (q : CubicData m r) :
    AgreeOn (thickPlaquettes μ (hk μ) (e μ) I) (thickPlaquettes μ (hk μ) (e μ) I)
      (movePhase hk e μ I J q.1, moveField hk e μ I J q.2)
      (reflData ((LatticeReflection.cubicCoord m μ c₀).congrSteps (cubicProjHom_steps m)) q) := by
  have hP := slicePhaseOf_reflectSlabPhaseData_cubicSlabPhase m μ (hk μ) (e μ) he I J hc₀ q.1
  have hF := sliceFieldOf_reflectSlabFieldData_cubicSlabField m μ (hk μ) (e μ) he I J hc₀ q.2
  have ho {d : ℕ} (t t' : ZMod (m μ)) (y : CubicalCell (SliceSpace m μ) (Fin n) d) (R : Type)
      [CommRing R] :
      orientation (R := R) (sliceIsometry m μ).dirs (sliceIsometry m μ).sign
          ((spatialCell t y).dirs : Finset (Fin (n + 1))) *
        orientation (R := R) (sliceIsometry m μ).dirs (sliceIsometry m μ).sign
          ((spatialCell t' y).dirs : Finset (Fin (n + 1))) = 1 ∧
      orientation (R := R) (sliceIsometry m μ).dirs (sliceIsometry m μ).sign
          ((temporalCell t y).dirs : Finset (Fin (n + 1))) *
        orientation (R := R) (sliceIsometry m μ).dirs (sliceIsometry m μ).sign
          ((temporalCell t' y).dirs : Finset (Fin (n + 1))) = 1 :=
    ⟨(sliceIsometry m μ).orientation_mul_self _, (sliceIsometry m μ).orientation_mul_self _⟩
  refine ⟨fun b hb ↦ ?_, fun σ hσ ↦ ?_⟩
  · obtain ⟨c, rfl⟩ := ((sliceIsometry m μ).cellEquiv 1).surjective b
    rw [LatticeIsometry.cellEquiv_apply] at hb ⊢
    obtain ⟨x, rfl⟩ :=
      (cellEquiv (T := ZMod (m μ)) (Y := SliceSpace m μ) (n := n) (k := 0)).surjective c
    rcases x with ⟨t, y⟩ | ⟨t, y⟩
    · simp only [cellEquiv_inl] at hb ⊢
      change slabPhaseCubic m μ (hk μ) (e μ) I (if (J : ℕ) % 2 = 0 then _ else _) _ =
        orientation (R := ℤ) _ _ _ • q.1 _
      rw [ite_eq_left hJ, slabPhaseCubic_cellMap, (hP t).1 y hb, slicePhasePullback, smul_smul,
        (ho t _ y ℤ).1, one_smul,
        LatticeReflection.congrSteps_dirs, LatticeReflection.congrSteps_sign,
        LatticeReflection.cubicCoord_orientation,
        ite_eq_right (notMem_dirs_sliceIsometry_cellMap_spatialCell m μ t y), one_smul,
        LatticeReflection.congrSteps_cellMap, cubicCoord_cellMap_sliceIsometry_spatialCell]
    · simp only [cellEquiv_inr] at hb ⊢
      change slabPhaseCubic m μ (hk μ) (e μ) I (if (J : ℕ) % 2 = 0 then _ else _) _ =
        orientation (R := ℤ) _ _ _ • q.1 _
      rw [ite_eq_left hJ, slabPhaseCubic_cellMap, (hP t).2 y hb, slicePhasePullback, smul_neg,
        smul_smul, (ho t _ y ℤ).2, one_smul,
        LatticeReflection.congrSteps_dirs, LatticeReflection.congrSteps_sign,
        LatticeReflection.cubicCoord_orientation,
        ite_eq_left (mem_dirs_sliceIsometry_cellMap_temporalCell m μ t y), neg_one_smul,
        LatticeReflection.congrSteps_cellMap, cubicCoord_cellMap_sliceIsometry_temporalCell]
  · obtain ⟨c, rfl⟩ := ((sliceIsometry m μ).cellEquiv 2).surjective σ
    rw [LatticeIsometry.cellEquiv_apply] at hσ ⊢
    obtain ⟨x, rfl⟩ :=
      (cellEquiv (T := ZMod (m μ)) (Y := SliceSpace m μ) (n := n) (k := 1)).surjective c
    rcases x with ⟨t, y⟩ | ⟨t, y⟩
    · simp only [cellEquiv_inl] at hσ ⊢
      change slabFieldCubic m μ (hk μ) (e μ) I (if (J : ℕ) % 2 = 0 then _ else _) _ =
        orientation (R := ℝ) _ _ _ * q.2 _
      rw [ite_eq_left hJ, slabFieldCubic_cellMap, (hF t).1 y hσ, slicePullback,
        LatticeIsometry.pullback_eq, ← mul_assoc, (ho t _ y ℝ).1, one_mul,
        LatticeReflection.congrSteps_dirs,
        LatticeReflection.congrSteps_sign,
        ← LatticeReflection.intCast_orientation (LatticeReflection.cubicCoord m μ c₀),
        LatticeReflection.cubicCoord_orientation,
        ite_eq_right (notMem_dirs_sliceIsometry_cellMap_spatialCell m μ t y), Int.cast_one,
        one_mul, LatticeReflection.congrSteps_cellMap,
        cubicCoord_cellMap_sliceIsometry_spatialCell]
    · simp only [cellEquiv_inr] at hσ ⊢
      change slabFieldCubic m μ (hk μ) (e μ) I (if (J : ℕ) % 2 = 0 then _ else _) _ =
        orientation (R := ℝ) _ _ _ * q.2 _
      rw [ite_eq_left hJ, slabFieldCubic_cellMap, (hF t).2 y hσ, slicePullback,
        LatticeIsometry.pullback_eq, mul_neg, ← mul_assoc, (ho t _ y ℝ).2, one_mul,
        LatticeReflection.congrSteps_dirs,
        LatticeReflection.congrSteps_sign,
        ← LatticeReflection.intCast_orientation (LatticeReflection.cubicCoord m μ c₀),
        LatticeReflection.cubicCoord_orientation,
        ite_eq_left (mem_dirs_sliceIsometry_cellMap_temporalCell m μ t y), Int.cast_neg,
        Int.cast_one, neg_one_mul, LatticeReflection.congrSteps_cellMap,
        cubicCoord_cellMap_sliceIsometry_temporalCell]

end Moves

section CellArrayMove

variable {n : ℕ} {m : Fin (n + 1) → ℕ} [∀ i, NeZero (m i)] {s : Type*} [Fintype s]
  [DecidableEq s] {k N L : Fin (n + 1) → ℕ} {hk : ∀ μ, k μ + 2 = (2 * N μ + 2) * (L μ + 1)}
  {e : ∀ μ, Fin (k μ + 2) ≃ ZMod (m μ)} {ev : s → ℝ} {S S' : Fin (n + 1) → Matrix s s ℂ}
  [LinearOrder (((∀ i, ZMod (m i)) × SignedPerm (Fin (n + 1))) × s)] {r : ℝ}
  {G : (∀ ν, Fin (2 * N ν + 2)) → CubicData m r → CubicEven m s}

omit [∀ i, NeZero (m i)] [Fintype s] [DecidableEq s]
  [LinearOrder (((∀ i, ZMod (m i)) × SignedPerm (Fin (n + 1))) × s)] in
theorem cellPlaquettes_update_subset_thickPlaquettes {d : ℕ} (μ : Fin (n + 1))
    (I : Fin (2 * N μ + 2)) (κ : ∀ ν, Fin (2 * N ν + 2)) :
    cellPlaquettes (d := d) hk e (Function.update κ μ I) ⊆ thickPlaquettes μ (hk μ) (e μ) I :=
  fun σ hσ ↦ by
    have h := hσ μ
    rwa [Function.update_self] at h

/-- **The layer move of a cell array at an odd target layer is the cell integrand of the
translated data**: the cell `κ` of `R_μ^I G`, `κ_μ` odd, is the integrand of the cell of the
layer `I` of its column at the data translated by `(e_{κ_μ} - e_I) e_μ`, moved by `thickMove`. -/
theorem IsCellArray.layerMove_apply_of_odd (hG : IsCellArray s hk e G) {μ : Fin (n + 1)}
    (he : ∀ i, e μ (finRotate (k μ + 2) i) + 1 = e μ i) (I : Fin (2 * N μ + 2))
    (κ : ∀ ν, Fin (2 * N ν + 2)) (hκ : (κ μ : ℕ) % 2 = 1) (q : CubicData m r) :
    MeasureTheory.GibbsMeasure.layerMove (fieldCellMoves hk e ev S S') μ I G κ q =
      thickEvenMove μ (hk μ) (e μ) ev (S μ) (S' μ) I (κ μ) (G (Function.update κ μ I)
        (shiftData (Pi.single μ (thickTimes (hk μ) (e μ) (κ μ, 0) -
          thickTimes (hk μ) (e μ) (I, 0))) q)) := by
  have h := agreeOn_move_shiftData hk e he I (κ μ) hκ q
  change thickEvenMove μ (hk μ) (e μ) ev (S μ) (S' μ) I (κ μ) (G (Function.update κ μ I)
    (movePhase hk e μ I (κ μ) q.1, moveField hk e μ I (κ μ) q.2)) = _
  rw [hG.eq_of_eqOn _ _ _ (fun b hb ↦ h.1 b (cellPlaquettes_update_subset_thickPlaquettes μ I κ hb))
    (fun σ hσ ↦ h.2 σ (cellPlaquettes_update_subset_thickPlaquettes μ I κ hσ))]

/-- **The layer move of a cell array at an even target layer is the cell integrand of the
reflected data**: the cell `κ` of `R_μ^I G`, `κ_μ` even, is the integrand of the cell of the
layer `I` of its column at the data reflected by `x_μ ↦ c - x_μ`,
`c = e_I + e_{κ_μ}' + 1`, moved by `thickMove`. -/
theorem IsCellArray.layerMove_apply_of_even (hG : IsCellArray s hk e G) {μ : Fin (n + 1)}
    (he : ∀ i, e μ (finRotate (k μ + 2) i) + 1 = e μ i) (I : Fin (2 * N μ + 2))
    (κ : ∀ ν, Fin (2 * N ν + 2)) (hκ : (κ μ : ℕ) % 2 = 0) {c₀ : ℤ}
    (hc₀ : (c₀ : ZMod (m μ)) = thickTimes (hk μ) (e μ) (I, 0) +
      thickTimes (hk μ) (e μ) (κ μ, Fin.last (L μ)) + 1) (q : CubicData m r) :
    MeasureTheory.GibbsMeasure.layerMove (fieldCellMoves hk e ev S S') μ I G κ q =
      thickEvenMove μ (hk μ) (e μ) ev (S μ) (S' μ) I (κ μ) (G (Function.update κ μ I)
        (reflData ((LatticeReflection.cubicCoord m μ c₀).congrSteps (cubicProjHom_steps m))
          q)) := by
  have h := agreeOn_move_reflData hk e he I (κ μ) hκ hc₀ q
  change thickEvenMove μ (hk μ) (e μ) ev (S μ) (S' μ) I (κ μ) (G (Function.update κ μ I)
    (movePhase hk e μ I (κ μ) q.1, moveField hk e μ I (κ μ) q.2)) = _
  rw [hG.eq_of_eqOn _ _ _ (fun b hb ↦ h.1 b (cellPlaquettes_update_subset_thickPlaquettes μ I κ hb))
    (fun σ hσ ↦ h.2 σ (cellPlaquettes_update_subset_thickPlaquettes μ I κ hσ))]

/-- **The layer moves of a cell array on a configuration**: at an odd target layer the cell
integrand of the translated configuration, at an even one that of the reflected configuration. -/
theorem IsCellArray.layerMove_cellData (hG : IsCellArray s hk e G) {μ : Fin (n + 1)}
    (he : ∀ i, e μ (finRotate (k μ + 2) i) + 1 = e μ i) (I : Fin (2 * N μ + 2))
    (κ : ∀ ν, Fin (2 * N ν + 2)) (c : Configuration (fun i ↦ cubicProjHom m (Pi.single i 1)) r 1) :
    ((κ μ : ℕ) % 2 = 1 →
      MeasureTheory.GibbsMeasure.layerMove (fieldCellMoves hk e ev S S') μ I G κ (cellData c) =
        thickEvenMove μ (hk μ) (e μ) ev (S μ) (S' μ) I (κ μ) (G (Function.update κ μ I)
          (cellData (pullbackConfig (LatticeIsometry.translate _ (Pi.single μ
            (thickTimes (hk μ) (e μ) (κ μ, 0) - thickTimes (hk μ) (e μ) (I, 0)))) r 1 c)))) ∧
    ∀ c₀ : ℤ, (c₀ : ZMod (m μ)) = thickTimes (hk μ) (e μ) (I, 0) +
        thickTimes (hk μ) (e μ) (κ μ, Fin.last (L μ)) + 1 → (κ μ : ℕ) % 2 = 0 →
      MeasureTheory.GibbsMeasure.layerMove (fieldCellMoves hk e ev S S') μ I G κ (cellData c) =
        thickEvenMove μ (hk μ) (e μ) ev (S μ) (S' μ) I (κ μ) (G (Function.update κ μ I)
          (cellData (reflect ((LatticeReflection.cubicCoord m μ c₀).congrSteps
            (cubicProjHom_steps m)) r 1 c))) := by
  refine ⟨fun hκ ↦ ?_, fun c₀ hc₀ hκ ↦ ?_⟩
  · rw [cellData_pullbackConfig_translate]
    exact hG.layerMove_apply_of_odd he I κ hκ _
  · rw [cellData_reflect]
    exact hG.layerMove_apply_of_even he I κ hκ hc₀ _

end CellArrayMove

end AbelianGauge

/-! ### Slabs read at translated and reflected positions -/

namespace CubicalCochain

open CubicalCell

section ReadMove

variable {X T ι : Type*} [AddCommGroup X] [AddCommGroup T] (π : X →+ T) {h : X →+ ℤ}
  {e : ι → X} (hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite) [Fintype ι] (δ : ℤ)

omit [Fintype ι] in
/-- The torus cell of a translate is the translate of the torus cell by the projection. -/
theorem cellProj_cellTranslate {k : ℕ} (v : X) (c : CubicalCell X ι k) :
    cellProj π (cellTranslate v c) = cellTranslate (π v) (cellProj π c) :=
  CubicalCell.ext (map_add π _ _) rfl

/-- **A slab read at `s + v` is the slab read at `s` of the torus variables translated by
`π v`.** -/
theorem readCells_add {M : Type*} (s v : X) (o H : ℤ) {n : ℕ} (u : CubicalCell T ι n → M) :
    readCells π e hfin δ (s + v) o H u =
      readCells π e hfin δ s o H (u ∘ cellTranslate (π v)) := by
  funext c
  rw [readCells, readCells, Function.comp_apply, ← cellProj_cellTranslate,
    cellTranslate_cellTranslate]

/-- **The slab at `s + v` of torus variables is the slab at `s` of their translate by `π v`.** -/
theorem readSlab_add {M₁ M₂ : Type*} {k : ℕ} (s v : X) (o H : ℤ)
    (p : (CubicalCell T ι k → M₁) × (CubicalCell T ι (k + 1) → M₂)) :
    readSlab π e hfin δ (s + v) o H p =
      readSlab π e hfin δ s o H (p.1 ∘ cellTranslate (π v), p.2 ∘ cellTranslate (π v)) :=
  Prod.ext (readCells_add π hfin δ s v o H p.1) (readCells_add π hfin δ s v o H p.2)

end ReadMove

section ReadMirror

variable {X T ι : Type*} [AddCommGroup X] [AddCommGroup T] [LinearOrder ι] [Fintype ι]
  {π : X →+ T} {e : ι → X} {e' : ι → T} (θ : LatticeReflection e) (θ' : LatticeReflection e')
  {s s' : X} (he : ∀ i, π (e i) = e' i) (hdirs : θ.dirs = θ'.dirs) (hsign : θ.sign = θ'.sign)
  (hss : ∀ x, π (θ.toFun x + s') = θ'.toFun (π (x + s)))

omit [LinearOrder ι] [Fintype ι] in
include he hdirs hsign hss in
/-- **Reflected cells read on a torus**: for a torus reflection `θ'` with the directions and
signs of `θ` and `π (θ x + s') = θ' (π (x + s))`, the cell `θ c` read at `s'` is `θ'` of the
cell `c` read at `s`. -/
theorem cellProj_cellTranslate_cellMap {n : ℕ} (c : CubicalCell X ι n) :
    cellProj π (cellTranslate s' (θ.cellMap c)) =
      θ'.cellMap (cellProj π (cellTranslate s c)) := by
  apply CubicalCell.ext
  · simp only [cellProj_site, cellTranslate_site, LatticeReflection.cellMap_site,
      cellProj_dirs, cellTranslate_dirs]
    rw [sub_add_eq_add_sub, map_sub, hss, map_sum]
    simp only [he, hdirs, hsign]
  · ext1
    simp only [cellProj_dirs, cellTranslate_dirs, LatticeReflection.coe_cellMap_dirs, hdirs]

omit [Fintype ι] in
include hdirs hsign in
/-- The orientation sign of a read cell under a reflection with the same directions and signs. -/
theorem cellSign_cellProj_cellTranslate {n : ℕ} (c : CubicalCell X ι n) :
    cellSign θ' (cellProj π (cellTranslate s c)) = cellSign θ c := by
  simp only [cellSign, cellProj_dirs, cellTranslate_dirs, hdirs, hsign]

end ReadMirror

end CubicalCochain

namespace LatticeGauge

variable {d : ℕ} {Γ : AddSubgroup (Fin d → ℤ)} {μ : Fin d}
  (hneg : Γ.map (axisNeg μ).toAddMonoidHom = Γ)

/-- **The coordinate reflection reverses the translations along its axis.** -/
theorem axisRefl_add_zsmul_single (x : (Fin d → ℤ) ⧸ Γ) (c : ℤ) :
    axisRefl μ hneg (x + ((c • Pi.single μ 1 : Fin d → ℤ) : (Fin d → ℤ) ⧸ Γ)) =
      axisRefl μ hneg x - ((c • Pi.single μ 1 : Fin d → ℤ) : (Fin d → ℤ) ⧸ Γ) := by
  rw [map_add, axisRefl_mk, sub_eq_add_neg, ← QuotientAddGroup.mk_neg]
  congr 2
  funext j
  rw [axisNeg_apply]
  by_cases hj : j = μ
  · subst hj
    simp
  · simp [hj]

/-- **A coordinate torus is invariant under the negation of a coordinate.** -/
theorem map_axisNeg_frameLattice_coordFrame {d : ℕ} (μ : Fin d) (p : Fin d → ℤ) :
    (frameLattice coordFrame p).map (axisNeg μ).toAddMonoidHom = frameLattice coordFrame p := by
  have hmem : ∀ v ∈ frameLattice coordFrame p, axisNeg μ v ∈ frameLattice coordFrame p :=
    fun v hv a ↦ by
      have h := hv a
      rw [dotInt_coordFrame] at h ⊢
      rw [axisNeg_apply]
      split_ifs
      · exact (dvd_neg).2 h
      · exact h
  have hinv : ∀ v : Fin d → ℤ, axisNeg μ (axisNeg μ v) = v := fun v ↦ by
    funext i
    rw [axisNeg_apply, axisNeg_apply]
    split_ifs <;> simp
  ext v
  refine ⟨fun ⟨u, hu, huv⟩ ↦ huv ▸ hmem u hu, fun hv ↦ ⟨axisNeg μ v, hmem v hv, hinv v⟩⟩

end LatticeGauge

namespace CubicalCochain.LatticeReflection

open LatticeGauge

variable {d : ℕ} {Γ : AddSubgroup (Fin d → ℤ)} {μ : Fin d}
  (hneg : Γ.map (axisNeg μ).toAddMonoidHom = Γ)

variable (μ) in
/-- The coordinate site reflection reverses the translations along its axis. -/
theorem axisSite_toFun_add_zsmul_single (x : (Fin d → ℤ) ⧸ Γ) (c : ℤ) :
    (LatticeReflection.axisSite μ hneg).toFun
        (x + ((c • Pi.single μ 1 : Fin d → ℤ) : (Fin d → ℤ) ⧸ Γ)) =
      (LatticeReflection.axisSite μ hneg).toFun x -
        ((c • Pi.single μ 1 : Fin d → ℤ) : (Fin d → ℤ) ⧸ Γ) :=
  LatticeGauge.axisRefl_add_zsmul_single hneg x c

end CubicalCochain.LatticeReflection

namespace AbelianGauge

section MirrorRep

variable {X ι : Type*} [AddCommGroup X] [LinearOrder ι] [Fintype ι] {e : ι → X} {r : ℝ} {k : ℕ}

/-- **A reflected representative shifted by an integer cochain represents the reflected
configuration.** -/
theorem mk_reflectRep_add_integerShift (θ : LatticeReflection e) (n : CubicalCell X ι k → ℤ)
    (q : (CubicalCell X ι k → ℝ) × cocycles ℤ e (k + 1)) :
    ((reflectRep θ k q + integerShift e r k n : (CubicalCell X ι k → ℝ) × cocycles ℤ e (k + 1)) :
      Configuration e r k) = reflect θ r k (q : Configuration e r k) := by
  rw [QuotientAddGroup.mk_add,
    (QuotientAddGroup.eq_zero_iff _).2 (AddMonoidHom.mem_range.2 ⟨n, rfl⟩), add_zero, reflect_mk]

end MirrorRep

section ReadMirror

variable {X T ι : Type*} [AddCommGroup X] [AddCommGroup T] [LinearOrder ι] [Fintype ι]
  {π : X →+ T} {h : X →+ ℤ} {e : ι → X} {hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite} {δ : ℤ}
  {e' : ι → T} (θ : LatticeReflection e) (θ' : LatticeReflection e') {s s' : X}
  (he : ∀ i, π (e i) = e' i) (hdirs : θ.dirs = θ'.dirs) (hsign : θ.sign = θ'.sign)
  (hss : ∀ x, π (θ.toFun x + s') = θ'.toFun (π (x + s)))

include he hdirs hsign hss in
/-- **The mirror of a slab read on a torus is a slab read on the torus**: for a torus
reflection `θ'` compatible with `θ` (`cellProj_cellTranslate_cellMap`), the reflected variables
(`slabMirrorVar θ`) of the slab at `s'` of `(A, z)` are the slab at `s` of the representative
`θ'* (A, z) + r n`, `n` the indicator of the cells reversed by `θ'` (closed, so `z` is
unchanged: `mk_reflectRep_add_integerShift`). -/
theorem slabMirrorVar_readSlab (r : ℝ) {a : ℤ} (hθ : ∀ x, h (θ.toFun x) = 2 * a - h x)
    {o H o' H' : ℤ} (hoH : o + H' = 2 * a) (hHo : H + o' = 2 * a) {k : ℕ}
    (q : (CubicalCell T ι k → ℝ) × cocycles ℤ e' (k + 1)) :
    slabMirrorVar θ r hθ hoH hHo (readSlab π e hfin δ s' o' H' (q.1, q.2)) =
      readSlab π e hfin δ s o H
        ((reflectRep θ' k q + integerShift e' r k fun b ↦ if cellSign θ' b = -1 then 1 else 0).1,
          (reflectRep θ' k q +
            integerShift e' r k fun b ↦ if cellSign θ' b = -1 then 1 else 0).2) := by
  have hd : coboundary e' k (fun b : CubicalCell T ι k ↦
      if cellSign θ' b = -1 then (1 : ℤ) else 0) = 0 :=
    coboundary_eq_zero_of_dirs fun c c' hcc ↦ by simp only [cellSign, hcc]
  refine Prod.ext (funext fun c ↦ ?_) (funext fun σ ↦ ?_)
  · change mirrorPotential θ r c.1 (q.1 (cellProj π (cellTranslate s' (θ.cellMap c.1)))) =
      pullback θ'.toFun θ'.dirs θ'.sign e' k q.1 (cellProj π (cellTranslate s c.1)) +
        r * ((if cellSign θ' (cellProj π (cellTranslate s c.1)) = -1 then 1 else 0 : ℤ) : ℝ)
    rw [cellProj_cellTranslate_cellMap θ θ' he hdirs hsign hss, θ'.pullback_eq, mirrorPotential,
      ← cellSign_cellProj_cellTranslate (π := π) (s := s) θ θ' hdirs hsign c.1,
      ← θ'.intCast_orientation]
    split_ifs <;> push_cast <;> ring
  · change (cellSign θ σ.1 : ℤ) * (q.2 : CubicalCell T ι (k + 1) → ℤ)
        (cellProj π (cellTranslate s' (θ.cellMap σ.1))) =
      pullback θ'.toFun θ'.dirs θ'.sign e' (k + 1) (q.2 : CubicalCell T ι (k + 1) → ℤ)
          (cellProj π (cellTranslate s σ.1)) +
        -coboundary e' k (fun b : CubicalCell T ι k ↦
          if cellSign θ' b = -1 then (1 : ℤ) else 0) (cellProj π (cellTranslate s σ.1))
    rw [hd, Pi.zero_apply, neg_zero, add_zero, θ'.pullback_eq,
      cellProj_cellTranslate_cellMap θ θ' he hdirs hsign hss,
      ← cellSign_cellProj_cellTranslate (π := π) (s := s) θ θ' hdirs hsign σ.1]

end ReadMirror

section PlaneMirror

variable {S Γ : AddSubgroup (Fin 3 → ℤ)} (hS : ∀ v ∈ S, axisNormal ⬝ᵥ v = 0) (hSΓ : S ≤ Γ)
  (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite) (r : ℝ) {t : ℤ}
  (hneg : Γ.map (axisNeg 0).toAddMonoidHom = Γ)

include hneg in
/-- **The reflection of the cylinder in `x₁ = 0` projects to that of the torus.** -/
theorem planeProj_planeRefl_axisNormal (x : PlaneCylinder S) :
    planeProj hSΓ ((planeRefl axisNormal_dvd_two hS).toFun x) =
      axisRefl 0 hneg (planeProj hSΓ x) := by
  rw [planeRefl_axisNormal_eq_axisSite hS (map_axisNeg_zero_eq fun v hv ↦
    (axisNormal_dotProduct v).symm.trans (hS v hv))]
  induction x using QuotientAddGroup.induction_on with
  | H y => rfl

/-- The projection of the step `u e₁` of the cylinder. -/
theorem planeProj_axisStep (u : ℤ) :
    planeProj hSΓ (axisStep (S := S) u) =
      ((u • Pi.single 0 1 : Fin 3 → ℤ) : (Fin 3 → ℤ) ⧸ Γ) :=
  rfl

/-- The steps along `e₁` of the cylinder are additive. -/
theorem axisStep_add (u u' : ℤ) :
    axisStep (S := S) (u + u') = axisStep u + axisStep u' := by
  rw [axisStep, axisStep, axisStep, add_smul, map_add]

include hneg in
/-- The slab reflection has the directions of the torus reflection `x₁ ↦ c - x₁`. -/
theorem axisSlabRefl_dirs_eq (c : ℤ) :
    (axisSlabRefl hS t).dirs = ((LatticeReflection.axisSite 0 hneg).translate
      (((c • Pi.single 0 1 : Fin 3 → ℤ)) : (Fin 3 → ℤ) ⧸ Γ)
        fun x ↦ LatticeReflection.axisSite_toFun_add_zsmul_single 0 hneg x c).dirs := by
  exact (congrArg LatticeReflection.dirs (planeRefl_axisNormal_eq_axisSite hS
    (map_axisNeg_zero_eq fun v hv ↦ (axisNormal_dotProduct v).symm.trans (hS v hv)))).trans rfl

include hneg in
/-- The slab reflection has the signs of the torus reflection `x₁ ↦ c - x₁`. -/
theorem axisSlabRefl_sign_eq (c : ℤ) :
    (axisSlabRefl hS t).sign = ((LatticeReflection.axisSite 0 hneg).translate
      (((c • Pi.single 0 1 : Fin 3 → ℤ)) : (Fin 3 → ℤ) ⧸ Γ)
        fun x ↦ LatticeReflection.axisSite_toFun_add_zsmul_single 0 hneg x c).sign := by
  exact (congrArg LatticeReflection.sign (planeRefl_axisNormal_eq_axisSite hS
    (map_axisNeg_zero_eq fun v hv ↦ (axisNormal_dotProduct v).symm.trans (hS v hv)))).trans rfl

/-- **The slab reflection read at `u' e₁` is the torus reflection `x₁ ↦ t + u + u' - x₁` read at
`u e₁`.** -/
theorem planeProj_axisSlabRefl_add (u u' : ℤ) (x : PlaneCylinder S) :
    planeProj hSΓ ((axisSlabRefl hS t).toFun x + axisStep u') =
      ((LatticeReflection.axisSite 0 hneg).translate
        ((((t + u + u') • Pi.single 0 1 : Fin 3 → ℤ)) : (Fin 3 → ℤ) ⧸ Γ)
          fun x ↦ LatticeReflection.axisSite_toFun_add_zsmul_single 0 hneg x _).toFun
        (planeProj hSΓ (x + axisStep u)) := by
  change planeProj hSΓ ((planeRefl axisNormal_dvd_two hS).toFun x + axisStep t + axisStep u') =
    axisRefl 0 hneg (planeProj hSΓ (x + axisStep u)) +
      (((t + u + u') • Pi.single 0 1 : Fin 3 → ℤ) : (Fin 3 → ℤ) ⧸ Γ)
  rw [map_add, map_add, map_add, planeProj_planeRefl_axisNormal hS hSΓ hneg,
    planeProj_axisStep hSΓ u, axisRefl_add_zsmul_single, planeProj_axisStep hSΓ u', add_smul,
    add_smul, QuotientAddGroup.mk_add, QuotientAddGroup.mk_add]
  change axisRefl 0 hneg (planeProj hSΓ x) + ((t • Pi.single 0 1 : Fin 3 → ℤ) : (Fin 3 → ℤ) ⧸ Γ) +
    _ = _
  abel

/-- **The plane side of the bosonic dictionary, translated slabs**: the slab at `u' e₁` of
torus variables is the slab at `u e₁` of their translate by `(u' - u) e₁`. -/
theorem readSlab_axisStep {M₁ M₂ : Type*} {k : ℕ} (δ : ℤ) (u u' o H : ℤ)
    (p : (CubicalCell ((Fin 3 → ℤ) ⧸ Γ) (Fin 3) k → M₁) ×
      (CubicalCell ((Fin 3 → ℤ) ⧸ Γ) (Fin 3) (k + 1) → M₂)) :
    readSlab (planeProj hSΓ) (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin δ (axisStep u') o
        H p =
      readSlab (planeProj hSΓ) (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin δ (axisStep u) o H
        (p.1 ∘ cellTranslate (((u' - u) • Pi.single 0 1 : Fin 3 → ℤ) : (Fin 3 → ℤ) ⧸ Γ),
          p.2 ∘ cellTranslate (((u' - u) • Pi.single 0 1 : Fin 3 → ℤ) : (Fin 3 → ℤ) ⧸ Γ)) := by
  have hstep : axisStep (S := S) u' = axisStep u + axisStep (u' - u) := by
    rw [← axisStep_add, add_sub_cancel]
  rw [hstep, readSlab_add]
  rfl

end PlaneMirror

end AbelianGauge

/-! ### The C-side seam: translating a cell array by one step -/

/-- In `ZMod n`, `-1` has the largest value: `a.val < (-1).val ↔ a ≠ -1`. -/
theorem ZMod.val_lt_val_neg_one_iff {n : ℕ} [NeZero n] (a : ZMod n) :
    a.val < (-1 : ZMod n).val ↔ a ≠ -1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  rw [ZMod.val_neg_one, Ne, ← (ZMod.val_injective _).eq_iff, ZMod.val_neg_one]
  have := ZMod.val_lt a
  omega

namespace AbelianGauge

section Seam

variable {n : ℕ} {m : Fin (n + 1) → ℕ} [∀ i, NeZero (m i)]

/-- The gauge of the translation by `-e_μ` is `-1` off the site plane `x_μ = -1`. -/
theorem translateGauge_neg_single_of_ne (μ : Fin (n + 1)) {x : ∀ i, ZMod (m i)}
    (hx : x μ ≠ -1) : translateGauge m 1 (-Pi.single μ 1) x = -1 := by
  rw [translateGauge, Finset.prod_eq_single μ (fun ν _ hν ↦ ?_)
    (fun h ↦ absurd (Finset.mem_univ μ) h)]
  · simp [(ZMod.val_lt_val_neg_one_iff _).2 hx]
  · simp [Pi.single_eq_of_ne hν]

/-- **The antiperiodic background translated by `e_μ`** is the background up to the gauge of
`-e_μ` (`cubicBackground_translate`). -/
theorem pullbackLinkField_translate_single_cubicBackground (μ : Fin (n + 1)) :
    pullbackLinkField (LatticeIsometry.translate (fun ν ↦ cubicProjHom m (Pi.single ν 1))
        (Pi.single μ 1)) (cubicBackground m 1) =
      cubicBackground m 1 *
        gaugeLinkField (cubicProjHom m) (translateGauge m 1 (-Pi.single μ 1)) := by
  rw [← cubicBackground_translate m 1 (cubicProjHom_single m) (-Pi.single μ 1)]
  funext b
  rw [pullbackLinkField, cellMap_translate, orientation_translate, zpow_one, neg_neg]

variable {s : Type*} [DecidableEq s] [Fintype s]
  [LinearOrder (((∀ i, ZMod (m i)) × SignedPerm (Fin (n + 1))) × s)] {r : ℝ}

/-- **The C-side seam**: on `∏ᵢ ℤ/mᵢ` with the antiperiodic background, an even insertion with
fermion fields off the site plane `x_μ = -1` has the chamber functional of its translate by
`e_μ`: the gauge of `-e_μ` is the constant sign `-1` on its fields
(`chamberFunctional_shiftAut_eq_gaugeAut`, `map_gaugeSubst_eq_self_of_mem_even`). -/
theorem chamberFunctional_shiftAut_single_eq (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (hr : 0 < r) (μ : Fin (n + 1))
    {A : Set (((∀ i, ZMod (m i)) × SignedPerm (Fin (n + 1))) × s)} (hA : ∀ y ∈ A, y.1.1 μ ≠ -1)
    {G : ConfigEven s (cubicProjHom m) r}
    (hG : ∀ c, (G c : ExteriorAlgebra ℂ _) ∈ supportAlg ℂ A) :
    chamberFunctional (cubicProjHom m) γ w ρ M (cubicBackground m 1) r
        (fun c ↦ (shiftAut (Pi.single μ 1) G c : ExteriorAlgebra ℂ _)) =
      chamberFunctional (cubicProjHom m) γ w ρ M (cubicBackground m 1) r
        (fun c ↦ (G c : ExteriorAlgebra ℂ _)) := by
  rw [chamberFunctional_shiftAut_eq_gaugeAut γ w ρ M hr
    (pullbackLinkField_translate_single_cubicBackground μ)]
  have hg : gaugeAut s (cubicProjHom m) r (translateGauge m 1 (-Pi.single μ 1)) G = G := by
    funext c
    refine Subtype.ext ?_
    rw [gaugeAut_apply]
    refine map_gaugeSubst_eq_self_of_mem_even (ε := -1) (by simp) (fun y hy ↦ ?_) (hG c) (G c).2
    rw [translateGauge_neg_single_of_ne μ (hA y hy), inv_neg_one]
  rw [hg]

end Seam

end AbelianGauge
