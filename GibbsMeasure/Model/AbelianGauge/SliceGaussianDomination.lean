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
`-1` (`pullbackLinkField_sliceIsometry_cubicBackground`). The external-field trace of the chamber
fermions (`integral_exp_mul_det_chamberDirac_eq_trace'`) then gives [LP] `eq:slab-external-trace`
on `X` (`toReal_shiftedPartition_eq_trace`), the hypothesis `htr` of
`isGaussianDominated_map_fieldStrength_chamberLaw_of_trace_eq`, and hence the coordinate Gaussian
domination of the photon–chamber-fermion law with all flux sectors
(`isGaussianDominated_map_fieldStrength_chamberLaw_cubicBackground`, [LP] Proposition
`thm:slab-gaussian`). Without external field the trace is the pressure trace
`Z = c₀^{m_μ} tr ((X X⋆)^{m_μ})` (`toReal_shiftedPartition_zero_eq_trace`, [LP]
`eq:slab-pressure-trace`).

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
theorem pullbackLinkField_sliceIsometry_cubicBackground :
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

/-- `sum_temporalSlice_slicePullback_electricSlice` in the degree `0 + 1` of the slice
operators. -/
theorem sum_temporalSlice_slicePullback_electricSlice' [NeZero (m μ)]
    (β : CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 2 → ℝ) (t' : ZMod (m μ)) :
    ∑ t, temporalSlice (k := 0 + 1) t (slicePullback m μ (RandomField.electricSlice μ t' β)) =
      temporalSlice (k := 0 + 1) t' (slicePullback m μ β) :=
  sum_temporalSlice_slicePullback_electricSlice m μ β t'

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

/-! ### The external-field trace on the rectangular torus -/

section Trace

/-- **The decreasing enumeration** `j ↦ -j` of `ℤ/N`. -/
def decreasingEquiv (N : ℕ) [NeZero N] : Fin N ≃ ZMod N :=
  (ZMod.finEquiv N).toEquiv.trans (Equiv.neg _)

theorem decreasingEquiv_finRotate (N : ℕ) [NeZero N] (j : Fin N) :
    decreasingEquiv N (finRotate N j) + 1 = decreasingEquiv N j := by
  rw [finRotate_apply]
  simp only [decreasingEquiv, Equiv.trans_apply, RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv,
    Equiv.neg_apply, map_add, map_one]
  ring

/-- **The partition function as an integral of a complex integrand.** -/
theorem ofReal_toReal_shiftedPartition {Ω S : Type*} [MeasurableSpace Ω] [Fintype S]
    (ν : Measure Ω) {F : Ω → S → ℝ} (hF : Measurable F) {w : Ω → ℝ} (hw : Measurable w)
    (hw0 : ∀ x, 0 ≤ w x) (β : S → ℝ) :
    ((RandomField.shiftedPartition ν F w β).toReal : ℂ) =
      ∫ x, ((Real.exp (-(∑ s, (F x s + β s) ^ 2) / 2) * w x : ℝ) : ℂ) ∂ν := by
  rw [RandomField.shiftedPartition, integral_complex_ofReal,
    ← integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun x ↦ mul_nonneg (Real.exp_pos _).le (hw0 x))]
  exact ((Real.measurable_exp.comp ((Finset.measurable_sum _ fun b _ ↦
    ((measurable_pi_apply b).comp hF |>.add_const _).pow_const 2).neg.div_const 2)).mul
      hw).aestronglyMeasurable

/-- The configuration integrals over equal steps agree. -/
theorem integral_configuration_congr {X ι : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι]
    [Fintype ι] {e₁ e₂ : ι → X} (h : e₁ = e₂) {r : ℝ}
    (G : (CubicalCell X ι 2 → ℝ) → (CubicalCell X ι 1 → Circle) → ℂ) :
    ∫ c : Configuration e₁ r 1, G (fieldStrength e₁ r 1 c) (linkField c) =
      ∫ c : Configuration e₂ r 1, G (fieldStrength e₂ r 1 c) (linkField c) := by
  subst h
  rfl

variable {n : ℕ} {m : Fin (n + 1) → ℕ} [∀ i, NeZero (m i)] {s : Type*} [Fintype s]
  [DecidableEq s]

open scoped InnerProductSpace in
/-- **[LP] `eq:slab-external-trace` on the rectangular torus** in the time direction `μ`,
`m_μ ≥ 2`: for a Hermitian Clifford family `σ`, nonnegative crossing weights `w₀, w_{n+1}`,
`|ρ| ≤ 1`, the antiperiodic background, and a unitary frame `V` diagonalizing the time spin
matrix `diag(σ₀, -σ₀)` with signs `ev`,

`Z(β) = ((2π)^{|Y¹|/2} r^{|Y⁰|})^{m_μ} tr (∏ⱼ U_{t_j} X_{t_j} X_{t_j}⋆)`,

`t_j = -j` the decreasing times, `X_t` the slice operator of the magnetic part of the time slice
of `β` at `t` (`RandomField.timeSlice`, pulled back) and `U_t` the translation by the electric
slice of `β` at `t` (`RandomField.electricSlice`): the form `htr` of
`isGaussianDominated_map_fieldStrength_chamberLaw_of_trace_eq`. -/
theorem toReal_shiftedPartition_eq_trace {σ : Fin (n + 1) → Matrix s s ℂ}
    (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) {w : Fin (n + 2) → ℝ}
    (hw0 : 0 ≤ w 0) (hwl : 0 ≤ w (Fin.last (n + 1))) {ρ : ℝ} (hρ : |ρ| ≤ 1) (M : ℝ) {r : ℝ}
    (hr : 0 < r) (μ : Fin (n + 1)) (hm : 2 ≤ m μ) (V : unitaryGroup (s ⊕ s) ℂ)
    {ev : s ⊕ s → ℝ}
    (hV : star (V : Matrix (s ⊕ s) (s ⊕ s) ℂ) * fromBlocks (σ 0) 0 0 (-σ 0) *
      (V : Matrix (s ⊕ s) (s ⊕ s) ℂ) = diagonal fun a ↦ (ev a : ℂ))
    (hev : ∀ a, ev a = 1 ∨ ev a = -1)
    [MeasurableSpace (Finset (SlabIndex (s ⊕ s) n (SliceSpace m μ) ×ₗ Fin 2))]
    [MeasurableSingletonClass (Finset (SlabIndex (s ⊕ s) n (SliceSpace m μ) ×ₗ Fin 2))]
    {κ : Type*} (c : HilbertBasis κ ℂ (Lp ℂ 2 (sliceMeasure (sliceSteps m μ) r (0 + 1)
      (Finset (SlabIndex (s ⊕ s) n (SliceSpace m μ) ×ₗ Fin 2)))))
    (β : CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 2 → ℝ) :
    ((RandomField.shiftedPartition volume
        (fieldStrength (fun ν ↦ cubicProjHom m (Pi.single ν 1)) r 1)
        (chamberWeight (cubicProjHom m) σ w ρ M (cubicBackground m 1) (r := r)) β).toReal : ℂ) =
      (((√(2 * Real.pi) ^ Fintype.card (CubicalCell (SliceSpace m μ) (Fin n) 1) *
          r ^ Fintype.card (CubicalCell (SliceSpace m μ) (Fin n) 0)) ^ m μ : ℝ) : ℂ) *
        ∑' j, ⟪c j, (List.ofFn fun i ↦
          (sliceTranslation (Finset (SlabIndex (s ⊕ s) n (SliceSpace m μ) ×ₗ Fin 2)) hr
            (realShift (sliceSteps m μ) r (0 + 1) (∑ t, temporalSlice t
              (slicePullback m μ (RandomField.electricSlice μ (decreasingEquiv (m μ) i) β)))) :
            Lp ℂ 2 (sliceMeasure (sliceSteps m μ) r (0 + 1)
              (Finset (SlabIndex (s ⊕ s) n (SliceSpace m μ) ×ₗ Fin 2))) →L[ℂ]
              Lp ℂ 2 (sliceMeasure (sliceSteps m μ) r (0 + 1)
                (Finset (SlabIndex (s ⊕ s) n (SliceSpace m μ) ×ₗ Fin 2)))) *
          (sliceX (sliceSteps m μ) r 0 (slabCharge (s ⊕ s)) 0 (spatialSlice 0
              (slicePullback m μ (RandomField.timeSlice μ (decreasingEquiv (m μ) i) β)))
              (slabMatrix (1 : ZMod (m μ)) (sliceSteps m μ)
                (fun ν ↦ star (V : Matrix (s ⊕ s) (s ⊕ s) ℂ) * fromBlocks (σ ν) 0 0 (-σ ν) *
                  (V : Matrix (s ⊕ s) (s ⊕ s) ℂ)) w ρ M ev (sliceBackground m μ)) ∘L
            ContinuousLinearMap.adjoint (sliceX (sliceSteps m μ) r 0 (slabCharge (s ⊕ s)) 0
              (spatialSlice 0
                (slicePullback m μ (RandomField.timeSlice μ (decreasingEquiv (m μ) i) β)))
              (slabMatrix (1 : ZMod (m μ)) (sliceSteps m μ)
                (fun ν ↦ star (V : Matrix (s ⊕ s) (s ⊕ s) ℂ) * fromBlocks (σ ν) 0 0 (-σ ν) *
                  (V : Matrix (s ⊕ s) (s ⊕ s) ℂ)) w ρ M ev (sliceBackground m μ))))).prod
            (c j)⟫_ℂ := by
  have hγ' : ∀ ν, (star (V : Matrix (s ⊕ s) (s ⊕ s) ℂ) * fromBlocks (σ ν) 0 0 (-σ ν) *
      (V : Matrix (s ⊕ s) (s ⊕ s) ℂ)).IsHermitian :=
    isHermitian_conj (fun ν ↦ (hσ ν).fromBlocks (by simp) (hσ ν).neg) V
  have hγγ' := clifford_conj (fromBlocks_neg_anticomm hσσ) V
  have h1 := shiftedPartition_pullback (sliceIsometry m μ) hσ hσσ w ρ M (cubicBackground m 1) hr β
  rw [pullbackLinkField_sliceIsometry_cubicBackground] at h1
  refine Eq.trans (congrArg (fun z : ENNReal ↦ ((z.toReal : ℝ) : ℂ)) h1.symm) ?_
  refine Eq.trans (ofReal_toReal_shiftedPartition volume measurable_fieldStrength
    (measurable_normSq_det_chamberDirac_linkField (timeHom (1 : ZMod (m μ)) (sliceSteps m μ)) σ w
      ρ M (slabBackground (sliceBackground m μ) (-1 : ZMod (m μ))))
    (fun _ ↦ Complex.normSq_nonneg _) _) ?_
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun c ↦ ?_)) (Eq.trans
    (integral_configuration_congr (fun_timeHom_single (1 : ZMod (m μ)) (sliceSteps m μ))
      (G := fun F u ↦ (Real.exp (-(∑ b, (F b + slicePullback m μ β b) ^ 2) / 2) : ℂ) *
        det (chamberDirac (timeHom (1 : ZMod (m μ)) (sliceSteps m μ))
          (fun ν ↦ star (V : Matrix (s ⊕ s) (s ⊕ s) ℂ) * fromBlocks (σ ν) 0 0 (-σ ν) *
            (V : Matrix (s ⊕ s) (s ⊕ s) ℂ)) w ρ M
          (slabBackground (sliceBackground m μ) (-1 : ZMod (m μ)) * u)))) ?_)
  · change ((Real.exp _ * Complex.normSq (det (chamberDirac _ σ w ρ M (_ * linkField c))) :
      ℝ) : ℂ) = _
    rw [Complex.ofReal_mul, ← det_chamberDirac_fromBlocks_neg_eq_normSq _ w ρ M _ hσ,
      det_chamberDirac_conj]
    rfl
  · refine (integral_exp_mul_det_chamberDirac_eq_trace' (1 : ZMod (m μ)) (sliceSteps m μ) hr hm
      (decreasingEquiv (m μ)) (decreasingEquiv_finRotate _) hγ' hγγ' hV hev hw0 hwl hρ M
      (sliceBackground m μ) (-1) (slicePullback m μ β) c).trans ?_
    simp only [sum_temporalSlice_slicePullback_electricSlice',
      spatialSlice_slicePullback_timeSlice]

omit [DecidableEq s] in
theorem sliceTranslation_slicePullback_zero (μ : Fin (n + 1)) {I : Type*} [Finite I]
    [MeasurableSpace I] [MeasurableSingletonClass I] {r : ℝ} (hr : 0 < r) :
    sliceTranslation I hr (realShift (sliceSteps m μ) r (0 + 1)
      (∑ t, temporalSlice t (slicePullback m μ 0))) = 1 := by
  have h0 : slicePullback m μ 0 = 0 := map_zero _
  have h2 : realShift (sliceSteps m μ) r (0 + 1)
      (∑ t, temporalSlice (k := 0 + 1) t (slicePullback m μ 0)) = 0 := by
    rw [h0]
    have h1 (t : ZMod (m μ)) : temporalSlice (k := 0 + 1) t
        (0 : CubicalCell (ZMod (m μ) × SliceSpace m μ) (Fin (n + 1)) (0 + 1 + 1) → ℝ) = 0 :=
      rfl
    simp only [h1, Finset.sum_const_zero, map_zero]
  exact (congrArg (sliceTranslation I hr) h2).trans (sliceTranslation_zero hr)

omit [∀ i, NeZero (m i)] [DecidableEq s] in
theorem electricSlice_zero (μ : Fin (n + 1)) (t : ZMod (m μ)) :
    RandomField.electricSlice μ t (0 : CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 2 → ℝ) = 0 := by
  funext c
  simp [RandomField.electricSlice]

open scoped InnerProductSpace in
/-- **The pressure trace** ([LP] `eq:slab-pressure-trace`, VTM1 (28)): without external field the
partition function of the rectangular torus is `Z = c₀^{m_μ} tr ((X X⋆)^{m_μ})`, with the slice
operator `X` of the zero field, which depends only on the cross-section, and the constant
`c₀ = (2π)^{|Y¹|/2} r^{|Y⁰|}` of the measures. -/
theorem toReal_shiftedPartition_zero_eq_trace {σ : Fin (n + 1) → Matrix s s ℂ}
    (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) {w : Fin (n + 2) → ℝ}
    (hw0 : 0 ≤ w 0) (hwl : 0 ≤ w (Fin.last (n + 1))) {ρ : ℝ} (hρ : |ρ| ≤ 1) (M : ℝ) {r : ℝ}
    (hr : 0 < r) (μ : Fin (n + 1)) (hm : 2 ≤ m μ) (V : unitaryGroup (s ⊕ s) ℂ)
    {ev : s ⊕ s → ℝ}
    (hV : star (V : Matrix (s ⊕ s) (s ⊕ s) ℂ) * fromBlocks (σ 0) 0 0 (-σ 0) *
      (V : Matrix (s ⊕ s) (s ⊕ s) ℂ) = diagonal fun a ↦ (ev a : ℂ))
    (hev : ∀ a, ev a = 1 ∨ ev a = -1)
    [MeasurableSpace (Finset (SlabIndex (s ⊕ s) n (SliceSpace m μ) ×ₗ Fin 2))]
    [MeasurableSingletonClass (Finset (SlabIndex (s ⊕ s) n (SliceSpace m μ) ×ₗ Fin 2))]
    {κ : Type*} (c : HilbertBasis κ ℂ (Lp ℂ 2 (sliceMeasure (sliceSteps m μ) r (0 + 1)
      (Finset (SlabIndex (s ⊕ s) n (SliceSpace m μ) ×ₗ Fin 2))))) :
    ((RandomField.shiftedPartition volume
        (fieldStrength (fun ν ↦ cubicProjHom m (Pi.single ν 1)) r 1)
        (chamberWeight (cubicProjHom m) σ w ρ M (cubicBackground m 1) (r := r)) 0).toReal : ℂ) =
      (((√(2 * Real.pi) ^ Fintype.card (CubicalCell (SliceSpace m μ) (Fin n) 1) *
          r ^ Fintype.card (CubicalCell (SliceSpace m μ) (Fin n) 0)) ^ m μ : ℝ) : ℂ) *
        ∑' j, ⟪c j, (List.ofFn fun _ : Fin (m μ) ↦
          sliceX (sliceSteps m μ) r 0 (slabCharge (s ⊕ s)) 0 (spatialSlice 0 (slicePullback m μ 0))
              (slabMatrix (1 : ZMod (m μ)) (sliceSteps m μ)
                (fun ν ↦ star (V : Matrix (s ⊕ s) (s ⊕ s) ℂ) * fromBlocks (σ ν) 0 0 (-σ ν) *
                  (V : Matrix (s ⊕ s) (s ⊕ s) ℂ)) w ρ M ev (sliceBackground m μ)) ∘L
            ContinuousLinearMap.adjoint (sliceX (sliceSteps m μ) r 0 (slabCharge (s ⊕ s)) 0
              (spatialSlice 0 (slicePullback m μ 0))
              (slabMatrix (1 : ZMod (m μ)) (sliceSteps m μ)
                (fun ν ↦ star (V : Matrix (s ⊕ s) (s ⊕ s) ℂ) * fromBlocks (σ ν) 0 0 (-σ ν) *
                  (V : Matrix (s ⊕ s) (s ⊕ s) ℂ)) w ρ M ev (sliceBackground m μ)))).prod
            (c j)⟫_ℂ := by
  refine (toReal_shiftedPartition_eq_trace hσ hσσ hw0 hwl hρ M hr μ hm V hV hev c 0).trans ?_
  have h1 := sliceTranslation_slicePullback_zero (m := m) μ
    (I := Finset (SlabIndex (s ⊕ s) n (SliceSpace m μ) ×ₗ Fin 2)) hr
  simp only [electricSlice_zero, RandomField.timeSlice_zero, h1, OneMemClass.coe_one, one_mul]

end Trace

/-! ### Gaussian domination -/

section GaussianDomination

variable {n : ℕ} {m : Fin (n + 1) → ℕ} [∀ i, NeZero (m i)] {s : Type*} [Fintype s]
  [DecidableEq s]

/-- **Coordinate Gaussian domination of the photon–chamber-fermion law** ([LP] Proposition
`thm:slab-gaussian`, [M] Theorem 9.2, with every flux sector): on the rectangular torus
`∏ᵢ ℤ/mᵢ` with the antiperiodic background, for a Hermitian Clifford family `σ`, nonzero weights
with `w₀, w_{n+1} ≥ 0`, `|ρ| < 1`, and distinct directions `l` with `2 + |l| > d` and
`m_μ ≥ 2` for `μ ∈ l`, the field-strength law of `chamberLaw` is Gaussian dominated with constant
`1/2`: `∫ e^{⟨β, F⟩} ≤ e^{‖β‖²/2}`. The trace hypothesis of
`isGaussianDominated_map_fieldStrength_chamberLaw_of_trace_eq` is
`toReal_shiftedPartition_eq_trace`. -/
theorem isGaussianDominated_map_fieldStrength_chamberLaw_cubicBackground
    {σ : Fin (n + 1) → Matrix s s ℂ} (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) {w : Fin (n + 2) → ℝ}
    (hw : ∀ i, w i ≠ 0) (hw0 : 0 ≤ w 0) (hwl : 0 ≤ w (Fin.last (n + 1))) {ρ : ℝ}
    (hρ : |ρ| < 1) (M : ℝ) {r : ℝ} (hr : 0 < r) {l : List (Fin (n + 1))} (hl : l.Nodup)
    (hk : n + 1 < 2 + l.length) (hm : ∀ μ ∈ l, 2 ≤ m μ) :
    RandomField.IsGaussianDominated (1 / 2)
      ((chamberLaw (cubicProjHom m) σ w ρ M (cubicBackground m 1) r).map
        (fieldStrength (fun μ ↦ cubicProjHom m (Pi.single μ 1)) r 1)) := by
  obtain ⟨V, ev, hV, hev⟩ := exists_unitary_conj_diagonal
    (γ := fun ν ↦ fromBlocks (σ ν) 0 0 (-σ ν))
    (fun ν ↦ (hσ ν).fromBlocks (by simp) (hσ ν).neg) (fromBlocks_neg_anticomm hσσ)
  let _ (μ : Fin (n + 1)) :
      MeasurableSpace (Finset (SlabIndex (s ⊕ s) n (SliceSpace m μ) ×ₗ Fin 2)) := ⊤
  have (μ : Fin (n + 1)) :
      MeasurableSingletonClass (Finset (SlabIndex (s ⊕ s) n (SliceSpace m μ) ×ₗ Fin 2)) :=
    ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  have hρ2 : ρ ^ 2 ≠ 1 := by
    intro h
    have := abs_lt.1 hρ
    nlinarith
  have hb (μ : Fin (n + 1)) := exists_hilbertBasis ℂ (Lp ℂ 2 (sliceMeasure (sliceSteps m μ) r
    (0 + 1) (Finset (SlabIndex (s ⊕ s) n (SliceSpace m μ) ×ₗ Fin 2))))
  have hNC (μ : Fin (n + 1)) := exists_norm_slabMatrix_le (1 : ZMod (m μ)) (sliceSteps m μ)
    (fun ν ↦ star (V : Matrix (s ⊕ s) (s ⊕ s) ℂ) * fromBlocks (σ ν) 0 0 (-σ ν) *
      (V : Matrix (s ⊕ s) (s ⊕ s) ℂ)) w ρ M ev (sliceBackground m μ) (r := r)
  refine isGaussianDominated_map_fieldStrength_chamberLaw_of_trace_eq (cubicProjHom m) σ w ρ M
    (cubicBackground m 1) hr hσσ hw hρ2 hl hk (fun μ ↦ decreasingEquiv (m μ))
    (fun μ ↦ (hb μ).choose_spec.choose) (fun μ ↦ (hb μ).choose_spec.choose)
    (fun μ ↦ (√(2 * Real.pi) ^ Fintype.card (CubicalCell (SliceSpace m μ) (Fin n) 1) *
      r ^ Fintype.card (CubicalCell (SliceSpace m μ) (Fin n) 0)) ^ m μ)
    (fun μ ↦ by positivity)
    (fun μ β ↦ sliceTranslation (Finset (SlabIndex (s ⊕ s) n (SliceSpace m μ) ×ₗ Fin 2)) hr
      (realShift (sliceSteps m μ) r (0 + 1) (∑ t, temporalSlice t (slicePullback m μ β))))
    (fun μ ↦ sliceTranslation_slicePullback_zero μ hr)
    (fun μ β ↦ sliceX (sliceSteps m μ) r 0 (slabCharge (s ⊕ s)) 0
      (spatialSlice 0 (slicePullback m μ β)) (slabMatrix (1 : ZMod (m μ)) (sliceSteps m μ)
        (fun ν ↦ star (V : Matrix (s ⊕ s) (s ⊕ s) ℂ) * fromBlocks (σ ν) 0 0 (-σ ν) *
          (V : Matrix (s ⊕ s) (s ⊕ s) ℂ)) w ρ M ev (sliceBackground m μ)))
    (fun μ β ↦ ?_) (fun μ hμ β ↦ ?_)
  · have := sigmaFinite_sliceMeasure (e := sliceSteps m μ) (k := 0 + 1)
      (I := Finset (SlabIndex (s ⊕ s) n (SliceSpace m μ) ×ₗ Fin 2)) hr
    have hN := measurable_slabMatrix_apply (1 : ZMod (m μ)) (sliceSteps m μ)
      (fun ν ↦ star (V : Matrix (s ⊕ s) (s ⊕ s) ℂ) * fromBlocks (σ ν) 0 0 (-σ ν) *
        (V : Matrix (s ⊕ s) (s ⊕ s) ℂ)) w ρ M ev (sliceBackground m μ) (r := r)
    have hk := memLp_halfKernelMul hr (slabCharge (s ⊕ s)) 0
      (spatialSlice 0 (slicePullback m μ β)) hN (hNC μ).choose_spec
    exact tsum_enorm_apply_sq_ne_top_of_hasL2Kernel (hasL2Kernel_sliceX hk) hk _
  · exact toReal_shiftedPartition_eq_trace hσ hσσ hw0 hwl hρ.le M hr μ (hm μ hμ) V hV hev _ β

end GaussianDomination

end AbelianGauge
