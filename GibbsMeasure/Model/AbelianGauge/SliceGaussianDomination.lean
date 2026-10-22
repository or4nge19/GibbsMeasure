/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SliceDeterminant
public import GibbsMeasure.Model.AbelianGauge.ChamberLawIsometry
public import GibbsMeasure.Model.AbelianGauge.CubicBackground

/-!
# Gaussian domination of the photon–chamber-fermion law from the slab trace

On the rectangular torus `X = ∏ᵢ ℤ/mᵢ` with the antiperiodic background (`cubicBackground m 1`),
each coordinate direction `μ` is a time direction: `X ≅ ℤ/m_μ × ∏_{j} ℤ/m_{μ.succAbove j}`
(`sliceIsometry`), and the pulled-back background is a slab background with the seam at the time
`-1` (`pullbackLinkField_cubicBackground`). The external-field trace of the chamber fermions
(`integral_exp_mul_det_chamberDirac_eq_trace`) then gives [LP] `eq:slab-external-trace` on `X`
(`toReal_shiftedPartition_eq_trace`), the hypothesis `htr` of
`isGaussianDominated_map_fieldStrength_chamberLaw_of_trace_eq`.

## References

* [LP] *Infinite-lattice reflection positivity for lattice QED in three dimensions* (paper host,
  `LPM1`), §5.1 `eq:slab-external-trace`, `eq:slab-slice-determinant`, Proposition
  `thm:slab-gaussian`.
-/

@[expose] public section

open MeasureTheory Matrix CubicalCochain CubicalCell AffineSignedPerm

namespace AbelianGauge

/-! ### A coordinate direction as the time direction -/

section Lattice

variable {n : ℕ} (m : Fin (n + 1) → ℕ) (μ : Fin (n + 1))

/-- The spatial lattice of the time direction `μ`: the other coordinates. -/
abbrev SliceSpace := ∀ j : Fin n, ZMod (m (μ.succAbove j))

/-- The spatial unit steps of the time direction `μ`. -/
def sliceSteps : Fin n → SliceSpace m μ := fun j ↦ Pi.single j 1

/-- The directions of `ℤ/m_μ × ∏ⱼ ℤ/m_{μ.succAbove j}` as directions of `X`: `0 ↦ μ`,
`j + 1 ↦ μ.succAbove j`. -/
def sliceDirs : Fin (n + 1) ≃ Fin (n + 1) :=
  (finSuccEquiv n).trans (finSuccEquiv' μ).symm

@[simp]
theorem sliceDirs_zero : sliceDirs μ 0 = μ := by
  simp [sliceDirs]

@[simp]
theorem sliceDirs_succ (j : Fin n) : sliceDirs μ j.succ = μ.succAbove j := by
  simp [sliceDirs]

theorem cubicProjHom_single (ν : Fin (n + 1)) :
    cubicProjHom m (Pi.single ν 1) = Pi.single (M := fun i ↦ ZMod (m i)) ν 1 := by
  funext i
  rcases eq_or_ne i ν with rfl | h <;> simp [cubicProjHom, *]

theorem insertNth_add_single_same (t : ZMod (m μ)) (y : SliceSpace m μ) :
    Fin.insertNth (α := fun i ↦ ZMod (m i)) μ (t + 1) y =
      Fin.insertNth (α := fun i ↦ ZMod (m i)) μ t y + Pi.single (M := fun i ↦ ZMod (m i)) μ 1 := by
  funext i
  induction i using Fin.succAboveCases μ with
  | x => simp
  | p j => simp [Fin.succAbove_ne]

theorem insertNth_add_single_succAbove (t : ZMod (m μ)) (y : SliceSpace m μ) (j : Fin n) :
    Fin.insertNth (α := fun i ↦ ZMod (m i)) μ t (y + Pi.single j 1) =
      Fin.insertNth (α := fun i ↦ ZMod (m i)) μ t y +
        Pi.single (M := fun i ↦ ZMod (m i)) (μ.succAbove j) 1 := by
  funext i
  induction i using Fin.succAboveCases μ with
  | x => simp [(Fin.succAbove_ne μ j).symm]
  | p k =>
    rcases eq_or_ne k j with rfl | h
    · simp
    · simp [h, Fin.succAbove_right_injective.ne h]

/-- **The coordinate direction `μ` as the time direction**: the lattice isometry
`ℤ/m_μ × ∏ⱼ ℤ/m_{μ.succAbove j} ≅ X`, `(t, y) ↦ Fin.insertNth μ t y`. -/
def sliceIsometry :
    LatticeIsometry (fun i ↦ timeHom (1 : ZMod (m μ)) (sliceSteps m μ) (Pi.single i 1))
      (fun i ↦ cubicProjHom m (Pi.single i 1)) where
  toEquiv := Fin.insertNthEquiv (fun i ↦ ZMod (m i)) μ
  dirs := sliceDirs μ
  sign := 1
  map_add_step x i := by
    rw [timeHom_single, cubicProjHom_single]
    change Fin.insertNth (α := fun i ↦ ZMod (m i)) μ (x + timeSteps 1 (sliceSteps m μ) i).1
      (x + timeSteps 1 (sliceSteps m μ) i).2 = Fin.insertNth (α := fun i ↦ ZMod (m i)) μ x.1 x.2 +
        ((1 : ℤˣ) : ℤ) • Pi.single (M := fun i ↦ ZMod (m i)) (sliceDirs μ i) 1
    rw [Units.val_one, one_smul]
    induction i using Fin.cases with
    | zero =>
      rw [timeSteps_zero, Prod.fst_add, Prod.snd_add, add_zero, sliceDirs_zero]
      exact insertNth_add_single_same m μ x.1 x.2
    | succ j =>
      rw [timeSteps_succ, Prod.fst_add, Prod.snd_add, add_zero, sliceDirs_succ]
      exact insertNth_add_single_succAbove m μ x.1 x.2 j

theorem sliceIsometry_toFun (x : ZMod (m μ) × SliceSpace m μ) :
    (sliceIsometry m μ).toFun x = Fin.insertNth (α := fun i ↦ ZMod (m i)) μ x.1 x.2 :=
  rfl

theorem sliceIsometry_cellMap {k : ℕ}
    (c : CubicalCell (ZMod (m μ) × SliceSpace m μ) (Fin (n + 1)) k) :
    (sliceIsometry m μ).cellMap c = ⟨Fin.insertNth (α := fun i ↦ ZMod (m i)) μ c.site.1 c.site.2,
      Set.powersetCard.map k (sliceDirs μ).toEmbedding c.dirs⟩ := by
  refine CubicalCell.ext ?_ rfl
  rw [LatticeIsometry.cellMap_site]
  simp [sliceIsometry]
  rfl

theorem orientation_sliceIsometry_singleton (ν : Fin (n + 1)) :
    orientation (R := ℤ) (sliceIsometry m μ).dirs (sliceIsometry m μ).sign
      ({ν} : Finset (Fin (n + 1))) = 1 := by
  simp [orientation, sliceIsometry]

/-- The spatial background of the antiperiodic torus on the slices: `-1` on the links crossing
the seam `y_j = -1 → 0`. -/
noncomputable def sliceBackground (b : CubicalCell (SliceSpace m μ) (Fin n) 1) : Circle :=
  if (linkEquiv.symm b).1 (linkEquiv.symm b).2 = -1 then -1 else 1

theorem cubicBackground_one_linkEquiv (x : ∀ i, ZMod (m i)) (ν : Fin (n + 1)) :
    cubicBackground m 1 (linkEquiv (x, ν)) = if x ν = -1 then -1 else 1 := by
  simp only [cubicBackground]
  split_ifs with h <;> simp [seam, linkEquiv_apply, h]

/-- **The antiperiodic background is a slab background** in every time direction, with the seam
at the time `-1`. -/
theorem pullbackLinkField_cubicBackground :
    pullbackLinkField (sliceIsometry m μ) (cubicBackground m 1) =
      slabBackground (sliceBackground m μ) (-1) := by
  funext b
  obtain ⟨⟨x, i⟩, rfl⟩ := linkEquiv.surjective b
  rw [pullbackLinkField_linkEquiv]
  have hs : (sliceIsometry m μ).sign i = 1 := rfl
  rw [hs, ite_eq_right (by decide), sub_zero, Units.val_one, zpow_one,
    cubicBackground_one_linkEquiv, sliceIsometry_toFun]
  induction i using Fin.cases with
  | zero =>
    rw [slabBackground_linkEquiv_zero]
    change (if Fin.insertNth (α := fun i ↦ ZMod (m i)) μ x.1 x.2 (sliceDirs μ 0) = -1 then _
      else _) = _
    rw [sliceDirs_zero, Fin.insertNth_apply_same]
  | succ j =>
    rw [slabBackground_linkEquiv_succ, sliceBackground, Equiv.symm_apply_apply]
    change (if Fin.insertNth (α := fun i ↦ ZMod (m i)) μ x.1 x.2 (sliceDirs μ j.succ) = -1 then _
      else _) = _
    rw [sliceDirs_succ, Fin.insertNth_apply_succAbove]

end Lattice

/-! ### The time and electric slices along the time direction -/

section Slices

variable {n : ℕ} (m : Fin (n + 1) → ℕ) (μ : Fin (n + 1))

/-- The pullback of a plaquette field to the slices of the time direction `μ`. -/
noncomputable def slicePullback (β : CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 2 → ℝ) :
    CubicalCell (ZMod (m μ) × SliceSpace m μ) (Fin (n + 1)) 2 → ℝ :=
  pullback (sliceIsometry m μ).toFun (sliceIsometry m μ).dirs (sliceIsometry m μ).sign
    (fun i ↦ cubicProjHom m (Pi.single i 1)) 2 β

theorem slicePullback_temporalCell (β : CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 2 → ℝ)
    (t : ZMod (m μ)) (b : CubicalCell (SliceSpace m μ) (Fin n) 1) :
    slicePullback m μ β (temporalCell t b) =
      orientation (sliceIsometry m μ).dirs (sliceIsometry m μ).sign
        ((temporalCell t b).dirs : Finset (Fin (n + 1))) *
        β ⟨Fin.insertNth (α := fun i ↦ ZMod (m i)) μ t b.site,
          Set.powersetCard.map 2 (sliceDirs μ).toEmbedding (temporalCell t b).dirs⟩ := by
  rw [slicePullback, LatticeIsometry.pullback_eq, sliceIsometry_cellMap]
  rfl

theorem slicePullback_spatialCell (β : CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 2 → ℝ)
    (t : ZMod (m μ)) (b : CubicalCell (SliceSpace m μ) (Fin n) 2) :
    slicePullback m μ β (spatialCell t b) =
      orientation (sliceIsometry m μ).dirs (sliceIsometry m μ).sign
        ((spatialCell t b).dirs : Finset (Fin (n + 1))) *
        β ⟨Fin.insertNth (α := fun i ↦ ZMod (m i)) μ t b.site,
          Set.powersetCard.map 2 (sliceDirs μ).toEmbedding (spatialCell t b).dirs⟩ := by
  rw [slicePullback, LatticeIsometry.pullback_eq, sliceIsometry_cellMap]
  rfl

theorem mem_map_temporalCell (t : ZMod (m μ)) (b : CubicalCell (SliceSpace m μ) (Fin n) 1) :
    μ ∈ ((Set.powersetCard.map 2 (sliceDirs μ).toEmbedding (temporalCell t b).dirs :
      Set.powersetCard (Fin (n + 1)) 2) : Finset (Fin (n + 1))) := by
  change μ ∈ Finset.map (sliceDirs μ).toEmbedding (insert 0 _)
  exact Finset.mem_map.2 ⟨0, Finset.mem_insert_self _ _, sliceDirs_zero μ⟩

theorem notMem_map_spatialCell (t : ZMod (m μ)) (b : CubicalCell (SliceSpace m μ) (Fin n) 2) :
    μ ∉ ((Set.powersetCard.map 2 (sliceDirs μ).toEmbedding (spatialCell t b).dirs :
      Set.powersetCard (Fin (n + 1)) 2) : Finset (Fin (n + 1))) := by
  change μ ∉ Finset.map (sliceDirs μ).toEmbedding (Finset.map (Fin.succEmb n) _)
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, Fin.coe_succEmb, not_exists, not_and]
  rintro _ ⟨j, -, rfl⟩
  rw [sliceDirs_succ]
  exact Fin.succAbove_ne μ j

/-- **The electric slice at the time `t`** pulls back to the temporal slice at `t`: the
temporal slices at the other times vanish. -/
theorem temporalSlice_slicePullback_electricSlice
    (β : CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 2 → ℝ) (t t' : ZMod (m μ)) :
    temporalSlice t (slicePullback m μ (RandomField.electricSlice μ t' β)) =
      if t = t' then temporalSlice t (slicePullback m μ β) else 0 := by
  funext b
  simp only [temporalSlice, slicePullback_temporalCell, RandomField.electricSlice,
    mem_map_temporalCell, true_and, Fin.insertNth_apply_same]
  split_ifs with h <;> simp [temporalSlice, slicePullback_temporalCell]

theorem sum_temporalSlice_slicePullback_electricSlice [NeZero (m μ)]
    (β : CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 2 → ℝ) (t' : ZMod (m μ)) :
    ∑ t, temporalSlice t (slicePullback m μ (RandomField.electricSlice μ t' β)) =
      temporalSlice t' (slicePullback m μ β) := by
  simp only [temporalSlice_slicePullback_electricSlice, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

/-- **The time slice at the time `t`** pulls back to a field with the spatial slice of `β` at `t`
at every time. -/
theorem spatialSlice_slicePullback_timeSlice
    (β : CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 2 → ℝ) (t t' : ZMod (m μ)) :
    spatialSlice t (slicePullback m μ (RandomField.timeSlice μ t' β)) =
      spatialSlice t' (slicePullback m μ β) := by
  funext b
  simp only [spatialSlice, slicePullback_spatialCell, RandomField.timeSlice,
    notMem_map_spatialCell, ite_false, Fin.update_insertNth]
  rfl

end Slices

end AbelianGauge
