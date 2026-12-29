/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.HalfTorusSlab
public import GibbsMeasure.Model.AbelianGauge.SlabChamberHeights
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.IsometryInverse

/-!
# Half-cell copies as insertions of the time slabs

Read along a coordinate direction `μ`, the cells of half-integer width `p/2` of the torus
`∏ ν, ℤ/(K ν p)` are columns of time slabs of the time-slice torus `ℤ/(K μ p) × Y`
(`HalfTorusSlab`): the cell `κ` with `κ_μ = 2i` occupies the times `ip, …, ip + x₀`, the cell
with `κ_μ = 2i + 1` the times `ip + x₀ + 1, …, (i + 1)p`, `p = 2x₀ + 1`, and the step from
`ip + x₀` to `ip + x₀ + 1` crosses the link plane between them.

* **The covering map of a row of cells** (`halfSliceCover`): for the transverse cell indices `κ⊥`,
  `x ↦ (x_μ, (wall maps of κ⊥)(x_⊥)) : ℤ³ → ℤ × Y`, cubical along `(sliceDirs μ)⁻¹` with the
  signs of the transverse walls (`halfSliceCover_add_single`); it does not depend on the time side
  `K μ`.
* **The time map of a cell** (`halfSliceTime`): `(t, y) ↦ (wall map of κ_μ)(t), y)`, a translation
  by `ip` or the reflection `t ↦ (i + 1)p - t` (`halfSliceTime_add_step`).
* **The copy of a base-cell observable as a pullback** (`halfCellCopy_symm_eq`): read through the
  time-slice torus, the copy in the cell `κ = (κ_μ, κ⊥)` is
  `O(Φ_{κ⊥}* (T_{κ_μ}* F))`, `Φ` the covering map and `T` the time map, by the functoriality of
  the oriented pullbacks (`CubicalCochain.pullback_pullback`).

## References

* [VT] *Volume transfer and component cumulants for lattice QED in three dimensions*
  (`VTM1.tex`), §3.1, L482–486, `eq:transfer-fold-trace`.
-/

@[expose] public section

open Finset CubicalCochain CubicalCell AffineSignedPerm

namespace AbelianGauge

/-! ### The covering map of a row of cells -/

section Cover

variable (p : ℕ) (μ : Fin 3) {Kt : Fin 2 → ℕ}

/-- **The covering map of a row of cells**: for the transverse cell indices `κ⊥`, the time
coordinate `x_μ` and the transverse wall maps, `ℤ³ → ℤ × ∏ⱼ ℤ/(Kt j p)`. -/
def halfSliceCover (κt : ∀ j, Fin (2 * Kt j)) (x : Fin 3 → ℤ) :
    ℤ × (∀ j : Fin 2, ZMod (Kt j * p)) :=
  (x μ, fun j ↦ halfWallCoord p (fun _ ↦ Kt j) 0 (κt j) (x (μ.succAbove j)))

/-- The signs of the covering map: `1` on the time direction, the sign of the transverse wall map
on the others. -/
def halfSliceSign (κt : ∀ j, Fin (2 * Kt j)) (ν : Fin 3) : ℤˣ :=
  Fin.cases 1 (fun j ↦ if Even (κt j : ℕ) then 1 else -1) ((sliceDirs μ).symm ν)

/-- The unit steps of `ℤ × ∏ⱼ ℤ/(Kt j p)`. -/
abbrev halfSliceSteps (Kt : Fin 2 → ℕ) : Fin 3 → ℤ × (∀ j : Fin 2, ZMod (Kt j * p)) :=
  timeSteps (1 : ℤ) fun j ↦ Pi.single j 1

/-- **The covering map is cubical** along `(sliceDirs μ)⁻¹` with the signs `halfSliceSign`. -/
theorem halfSliceCover_add_single (κt : ∀ j, Fin (2 * Kt j)) (x : Fin 3 → ℤ) (ν : Fin 3) :
    halfSliceCover p μ κt (x + Pi.single ν 1) = halfSliceCover p μ κt x +
      ((halfSliceSign μ κt ν : ℤˣ) : ℤ) • halfSliceSteps p Kt ((sliceDirs μ).symm ν) := by
  obtain ⟨i, rfl⟩ := (sliceDirs μ).surjective ν
  rw [halfSliceSign, Equiv.symm_apply_apply]
  induction i using Fin.cases with
  | zero =>
    rw [sliceDirs_zero]
    refine Prod.ext ?_ (funext fun j ↦ ?_)
    · simp [halfSliceCover]
    · simp [halfSliceCover, Fin.succAbove_ne]
  | succ j' =>
    rw [sliceDirs_succ]
    refine Prod.ext ?_ (funext fun j ↦ ?_)
    · simp [halfSliceCover, Pi.single_apply, (Fin.succAbove_ne μ j').symm]
    · simp only [halfSliceCover, Fin.cases_succ, timeSteps_succ, Prod.snd_add, Prod.smul_snd,
        Pi.add_apply, Pi.smul_apply, Pi.add_apply]
      rcases eq_or_ne j j' with rfl | hj
      · rw [Pi.single_eq_same, Pi.single_eq_same, Int.cast_add, Int.cast_one,
          halfWallCoord_add_one]
        split_ifs <;> simp
      · rw [Pi.single_eq_of_ne (Fin.succAbove_right_injective.ne hj), Pi.single_eq_of_ne hj]
        simp

end Cover

/-! ### The time map of a cell -/

section Time

variable (p : ℕ) (K : Fin 3 → ℕ) (μ : Fin 3)

/-- **The time map of the cells `κ_μ = J`**: `(t, y) ↦ (w_J(t), y)`, `w_J` the wall map of the
coordinate (`x ↦ x + ip` for `J = 2i`, `x ↦ (i + 1)p - x` for `J = 2i + 1`). -/
def halfSliceTime (J : ℕ) (q : ℤ × SliceSpace (fun ν ↦ K ν * p) μ) :
    ZMod (K μ * p) × SliceSpace (fun ν ↦ K ν * p) μ :=
  (halfWallCoord p K μ J (q.1 : ZMod (K μ * p)), q.2)

/-- The signs of the time map: the sign of the wall map on the time direction, `1` on the others.
-/
def halfSliceTimeSign (J : ℕ) : Fin 3 → ℤˣ :=
  Fin.cases (if Even J then 1 else -1) fun _ ↦ 1

/-- **The time map is cubical** along the identity with the signs `halfSliceTimeSign`. -/
theorem halfSliceTime_add_step (J : ℕ) (q : ℤ × SliceSpace (fun ν ↦ K ν * p) μ) (i : Fin 3) :
    halfSliceTime p K μ J (q + timeSteps (1 : ℤ) (fun j ↦ Pi.single j 1) i) =
      halfSliceTime p K μ J q + ((halfSliceTimeSign J i : ℤˣ) : ℤ) •
        (fun i ↦ timeHom (1 : ZMod ((fun ν ↦ K ν * p) μ)) (sliceSteps (fun ν ↦ K ν * p) μ)
          (Pi.single i 1)) (Equiv.refl (Fin 3) i) := by
  simp only [Equiv.refl_apply, timeHom_single]
  induction i using Fin.cases with
  | zero =>
    refine Prod.ext ?_ ?_
    · simp only [halfSliceTime, timeSteps_zero, Prod.fst_add, halfSliceTimeSign, Fin.cases_zero,
        Prod.smul_fst, Int.cast_add, Int.cast_one, halfWallCoord_add_one]
      split_ifs <;> simp
    · simp [halfSliceTime, timeSteps]
  | succ j =>
    refine Prod.ext ?_ ?_
    · simp [halfSliceTime, timeSteps]
    · simp [halfSliceTime, timeSteps, halfSliceTimeSign, sliceSteps]

end Time

/-! ### The copy of a base-cell observable as a pullback -/

section Copy

variable (p : ℕ) (K : Fin 3 → ℕ) (μ : Fin 3)

/-- The inverse of the slice isometry is cubical along `(sliceDirs μ)⁻¹`, in the unit steps of the
torus. -/
theorem sliceIsometry_invFun_add_single (y : ∀ i, ZMod (K i * p)) (i : Fin 3) :
    (sliceIsometry (fun ν ↦ K ν * p) μ).invFun (y + Pi.single i 1) =
      (sliceIsometry (fun ν ↦ K ν * p) μ).invFun y + ((1 : ℤˣ) : ℤ) •
        (fun i ↦ timeHom (1 : ZMod ((fun ν ↦ K ν * p) μ)) (sliceSteps (fun ν ↦ K ν * p) μ)
          (Pi.single i 1)) ((sliceIsometry (fun ν ↦ K ν * p) μ).dirs.symm i) := by
  have h := (sliceIsometry (fun ν ↦ K ν * p) μ).invFun_add_step rfl y i
  simp only [cubicProjHom_single] at h
  exact h

/-- **The copy in the cell `κ = (κ_μ, κ⊥)` read through the time-slice torus** is the pullback
along the covering map of the row `κ⊥` of the pullback along the time map of `κ_μ`:
`O^{(κ)}((φ*)⁻¹ F) = O(Φ_{κ⊥}* (T_{κ_μ}* F))`. -/
theorem halfCellCopy_symm_eq [∀ ν, NeZero (K ν * p)] (κμ : Fin (2 * K μ))
    (κt : ∀ j, Fin (2 * K (μ.succAbove j))) (O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ)
    (F : CubicalCell (ZMod (K μ * p) × SliceSpace (fun ν ↦ K ν * p) μ) (Fin 3) 2 → ℝ) :
    halfCellCopy p K (Fin.insertNth μ κμ κt) O
        (((sliceIsometry (fun ν ↦ K ν * p) μ).pullbackEquiv ℝ 2).symm F) =
      O (pullback (halfSliceCover p μ κt) (sliceDirs μ).symm (halfSliceSign μ κt)
        (halfSliceSteps p fun j ↦ K (μ.succAbove j)) 2
        (pullback (halfSliceTime p K μ κμ) (Equiv.refl _) (halfSliceTimeSign κμ)
          (fun i ↦ timeHom (1 : ZMod ((fun ν ↦ K ν * p) μ)) (sliceSteps (fun ν ↦ K ν * p) μ)
            (Pi.single i 1)) 2 F)) := by
  set κ : ∀ ν, Fin (2 * K ν) := Fin.insertNth μ κμ κt with hκ
  have hκμ : κ μ = κμ := Fin.insertNth_apply_same _ _ _
  have hκt : ∀ j, κ (μ.succAbove j) = κt j := fun j ↦ Fin.insertNth_apply_succAbove _ _ _ _
  unfold halfCellCopy
  refine congrArg O ?_
  rw [RandomField.periodicExtension_eq_pullback
      (e' := fun ν ↦ (Pi.single ν 1 : ∀ i, ZMod (K i * p))),
    LatticeIsometry.pullbackEquiv_symm_eq_pullback _ rfl,
    pullback_pullback (halfWall p K κ).map_add_step,
    pullback_pullback (sliceIsometry_invFun_add_single p K μ),
    pullback_pullback (halfSliceTime_add_step p K μ κμ)]
  have hf : ((sliceIsometry (fun ν ↦ K ν * p) μ).invFun ∘ ((halfWall p K κ).toFun ∘
      ⇑(cubicProjHom fun μ ↦ K μ * p))) = halfSliceTime p K μ κμ ∘ halfSliceCover p μ κt := by
    funext x
    refine Prod.ext ?_ (funext fun j ↦ ?_)
    · change halfWallCoord p K μ (κ μ) _ = halfWallCoord p K μ κμ _
      rw [hκμ, cubicProjHom_apply]
      rfl
    · change halfWallCoord p K (μ.succAbove j) (κ (μ.succAbove j)) _ = _
      rw [hκt, cubicProjHom_apply]
      rfl
  have hσ : ((Equiv.refl (Fin 3)).trans (halfWall p K κ).dirs).trans
      (sliceIsometry (fun ν ↦ K ν * p) μ).dirs.symm = (sliceDirs μ).symm.trans (Equiv.refl _) :=
    Equiv.ext fun _ ↦ rfl
  have hs : (fun i ↦ (1 * (halfWall p K κ).sign ((Equiv.refl (Fin 3)) i)) *
      (fun _ ↦ (1 : ℤˣ)) (((Equiv.refl (Fin 3)).trans (halfWall p K κ).dirs) i)) =
      fun i ↦ halfSliceSign μ κt i * halfSliceTimeSign κμ ((sliceDirs μ).symm i) := by
    funext ν
    obtain ⟨i, rfl⟩ := (sliceDirs μ).surjective ν
    rw [halfSliceSign, Equiv.symm_apply_apply]
    induction i using Fin.cases with
    | zero =>
      simp only [sliceDirs_zero, halfWall, hκμ, halfSliceTimeSign, Fin.cases_zero,
        Equiv.refl_apply, one_mul, mul_one]
    | succ j =>
      simp only [sliceDirs_succ, halfWall, hκt, halfSliceTimeSign, Fin.cases_succ,
        Equiv.refl_apply, one_mul, mul_one]
  rw [hf, hσ, hs]

end Copy

end AbelianGauge
