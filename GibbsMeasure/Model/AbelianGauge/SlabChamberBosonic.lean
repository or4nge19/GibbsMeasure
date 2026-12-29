/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SlabChamberChessboard
public import GibbsMeasure.Model.AbelianGauge.SlabChamberThickInsertion

/-!
# The photon fields of the cells of a rectangular torus

On the rectangular torus `∏ᵢ ℤ/mᵢ`, cut every coordinate direction `μ` into thick slabs. In the
direction `μ` the thick slab `J` carries, through the time-slice torus of `sliceIsometry m μ`, the
**slab data** of a configuration (`cubicSlabData`): its slices, temporal phases and electric
fields. Its field strengths (`slabFieldDataOf`: the magnetic fields of the slices and the electric
fields of the steps) are the slices of the pulled-back field strength
(`slabFieldDataOf_cubicSlabData`, `cubicSlabField`).

* **The fold in a coordinate direction with configuration-dependent insertions**
  (`norm_chamberFunctional_cubic_thick_pow_le_prod_fold_of_growth`, [LP] `eq:slab-fold-holder`):
  insertions of the thick slabs depending on their slab data, of the growth class
  `eq:slab-integrand-growth`.
* **The plaquettes of the open thick slab `J`** (`thickPlaquettes`: the temporal plaquettes of its
  steps and the spatial plaquettes at its interior times) and of the open cell `κ`
  (`cellPlaquettes`, [LP] the plaquettes of `Q_κ`).
* **The reconstruction** of a field on the plaquettes of the open slab from slab field data
  (`slabFieldCubic`): it recovers a field from its slab field data on the plaquettes of the open
  slab (`slabFieldCubic_cubicSlabField`).

## References

* [LP] *Infinite-lattice reflection positivity for lattice QED in three dimensions* (paper host,
  `LPM1`), §4 `eq:slab-cells`, `eq:slab-integrand-growth`, Proposition `prop:slab-fold-holder`.
-/

@[expose] public section

open MeasureTheory Matrix CubicalCochain CubicalCell AffineSignedPerm ExteriorAlgebra

namespace AbelianGauge

/-! ### The fold in a coordinate direction with configuration-dependent insertions -/

section Fold

variable {n : ℕ} {m : Fin (n + 1) → ℕ} [∀ i, NeZero (m i)] {s : Type*} [Fintype s]
  [DecidableEq s]

/-- **The slab data of the thick slab `J` of the direction `μ`** of a configuration of
`∏ᵢ ℤ/mᵢ`: the slab data of its pullback to the time-slice torus. -/
noncomputable def cubicSlabData (μ : Fin (n + 1)) {k N L : ℕ}
    (hk : k + 2 = (2 * N + 2) * (L + 1)) (e : Fin (k + 2) ≃ ZMod (m μ)) {r : ℝ}
    (J : Fin (2 * N + 2)) (c : Configuration (fun i ↦ cubicProjHom m (Pi.single i 1)) r 1) :
    SlabData (sliceSteps m μ) r L :=
  restrictSlab (1 : ZMod (m μ)) (sliceSteps m μ) r (thickTimes hk e) J
    (sliceData 1 (sliceSteps m μ) r (configurationCongr r 1 (fun_timeHom_single 1 (sliceSteps m μ))
      (pullbackConfig (sliceIsometry m μ) r 1 c)))

/-- **The fold inequality on `∏ᵢ ℤ/mᵢ` in the direction `μ` for insertions depending on the slab
data** ([LP] `eq:slab-fold-holder` in every coordinate direction): for even insertions `X J (D)`
of the thick slabs of the direction `μ`, functions of their slab data `D` with measurable
coefficients of growth at most `C e^{(1/2 - ε) ∑ F²}`, `ε > 0`, in the field strength of the open
slab ([LP] `eq:slab-integrand-growth`), not involving their lowest half-slabs,

`|Z_𝕋[X]|^{2N+2} ≤ ∏ᵢ |Z_𝕋[fold_i X]|` (`foldInsertion`). -/
theorem norm_chamberFunctional_cubic_thick_pow_le_prod_fold_of_growth (μ : Fin (n + 1))
    [LinearOrder (((ZMod (m μ) × SliceSpace m μ) × SignedPerm (Fin (n + 1))) × s)]
    [LinearOrder (((∀ i, ZMod (m i)) × SignedPerm (Fin (n + 1))) × s)] {r : ℝ} (hr : 0 < r)
    {k N L : ℕ} (hk : k + 2 = (2 * N + 2) * (L + 1)) (e : Fin (k + 2) ≃ ZMod (m μ))
    (he : ∀ i, e (finRotate (k + 2) i) + 1 = e i) (he' : e (Fin.last (k + 1)) = -1)
    {γ : Fin (n + 1) → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) {ev : s → ℝ}
    (hγ0 : γ 0 = diagonal fun σ ↦ (ev σ : ℂ)) (hev : ∀ σ, ev σ = 1 ∨ ev σ = -1)
    {w : Fin (n + 2) → ℝ} (hw0 : 0 ≤ w 0) {ρ : ℝ} (hρ : |ρ| ≤ 1) (M : ℝ)
    (X : Fin (2 * N + 2) → SlabData (sliceSteps m μ) r L →
      ExteriorAlgebra ℂ ((Fin (2 * L + 1 + 1) ×ₗ SlabIndex s n (SliceSpace m μ)) ×ₗ Fin 2 → ℂ))
    (hX : ∀ J D, X J D ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ
      ((Fin (2 * L + 1 + 1) ×ₗ SlabIndex s n (SliceSpace m μ)) ×ₗ Fin 2 → ℂ)))
    (hXs : ∀ J D, ExteriorAlgebra.map (pairMap
      (lastSign ℂ (SlabIndex s n (SliceSpace m μ)) (2 * L))
      (lastSign ℂ (SlabIndex s n (SliceSpace m μ)) (2 * L))) (X J D) = X J D)
    (hXm : ∀ J S, Measurable fun D ↦ (Pi.basisFun ℂ _).ExteriorAlgebra.repr (X J D) S)
    (hXg : ∀ J, ∃ C ε : ℝ, 0 < ε ∧ ∀ D S, ‖(Pi.basisFun ℂ _).ExteriorAlgebra.repr (X J D) S‖ ≤
      C * Real.exp ((1 / 2 - ε) * slabInteriorFieldSq D))
    {S S' : Matrix s s ℂ} (hSS' : S * S' = 1)
    (hS : ∀ v, S * spinMatrix γ v * S' = spinMatrix γ ((sliceIsometry m μ).signedPerm • v))
    [MeasurableSpace (Finset (SlabIndex s n (SliceSpace m μ) ×ₗ Fin 2))]
    [MeasurableSingletonClass (Finset (SlabIndex s n (SliceSpace m μ) ×ₗ Fin 2))] :
    ‖chamberFunctional (cubicProjHom m) γ w ρ M (cubicBackground m 1) r (fun c ↦
      (List.ofFn fun J ↦ ExteriorAlgebra.map (thickCubicEmb μ hk e ev S S' J)
        (X J (cubicSlabData μ hk e J c))).prod)‖ ^ (2 * (N + 1)) ≤
      ∏ i, ‖chamberFunctional (cubicProjHom m) γ w ρ M (cubicBackground m 1) r (fun c ↦
        (List.ofFn fun J ↦ ExteriorAlgebra.map (thickCubicEmb μ hk e ev S S' J)
          (foldInsertion (sliceSteps m μ) s X i J (cubicSlabData μ hk e J c))).prod)‖ := by
  have hZ (G : Configuration (fun i ↦ timeHom (1 : ZMod (m μ)) (sliceSteps m μ) (Pi.single i 1))
      r 1 → ExteriorAlgebra ℂ ((((ZMod (m μ) × SliceSpace m μ) × SignedPerm (Fin (n + 1))) × s)
        ×ₗ Fin 2 → ℂ)) :
      chamberFunctional (cubicProjHom m) γ w ρ M (cubicBackground m 1) r (fun c ↦
        ExteriorAlgebra.map (isometrySubst (sliceIsometry m μ) S S')
          (G (pullbackConfig (sliceIsometry m μ) r 1 c))) =
      chamberFunctional (timeHom (1 : ZMod (m μ)) (sliceSteps m μ)) γ w ρ M
        (slabBackground (sliceBackground m μ) (e (Fin.last (k + 1)))) r G := by
    rw [he', ← pullbackLinkField_sliceIsometry_cubicBackground]
    exact (chamberFunctional_pullbackConfig (sliceIsometry m μ) w ρ M (cubicBackground m 1) hr
      hSS' hS G).symm
  have key (Y : Fin (2 * N + 2) → SlabData (sliceSteps m μ) r L →
      ExteriorAlgebra ℂ ((Fin (2 * L + 1 + 1) ×ₗ SlabIndex s n (SliceSpace m μ)) ×ₗ Fin 2 → ℂ)) :
      chamberFunctional (cubicProjHom m) γ w ρ M (cubicBackground m 1) r (fun c ↦
        (List.ofFn fun J ↦ ExteriorAlgebra.map (thickCubicEmb μ hk e ev S S' J)
          (Y J (cubicSlabData μ hk e J c))).prod) =
      chamberFunctional (timeHom (1 : ZMod (m μ)) (sliceSteps m μ)) γ w ρ M
        (slabBackground (sliceBackground m μ) (e (Fin.last (k + 1)))) r (fun c' ↦
        (List.ofFn fun J ↦ ExteriorAlgebra.map
          (thickSlabEmb (1 : ZMod (m μ)) e ev (two_mul_add_eq_of_eq hk) J)
          (Y J (restrictSlab (1 : ZMod (m μ)) (sliceSteps m μ) r (thickTimes hk e) J
          (sliceData 1 (sliceSteps m μ) r
          (configurationCongr r 1 (fun_timeHom_single 1 (sliceSteps m μ)) c'))))).prod) := by
    rw [← hZ]
    exact congrArg _ (funext fun c ↦ prod_ofFn_map_thickCubicEmb ev μ hk e S S' _)
  rw [key X]
  refine (norm_chamberFunctional_thick_pow_le_prod_fold_of_growth (1 : ZMod (m μ))
    (sliceSteps m μ) hr hk e he hγ hγγ hγ0 hev hw0 hρ M (sliceBackground m μ) X hX hXs hXm
      hXg).trans (le_of_eq (Finset.prod_congr rfl fun i _ ↦ ?_))
  rw [key]

end Fold

/-! ### Slab field data -/

section FieldData

variable {Y : Type*} [AddCommGroup Y] [Fintype Y] {n : ℕ} {e' : Fin n → Y} {r : ℝ} {L : ℕ}

variable (Y n L) in
/-- **The field-strength data of a slab of `L + 1` steps**: the magnetic fields of its `L + 2`
slices and the electric fields of its `L + 1` steps. -/
abbrev SlabFieldData :=
  (Fin (L + 2) → CubicalCell Y (Fin n) 2 → ℝ) × (Fin (L + 1) → CubicalCell Y (Fin n) 1 → ℝ)

/-- **The field strengths of the slab data**: `F` of the slices and the electric fields. -/
noncomputable def slabFieldDataOf (D : SlabData e' r L) : SlabFieldData Y n L :=
  (fun m ↦ fieldStrength e' r 1 (D.1 m), D.2.2)

/-- **The reflection of slab field data**: the slices in the reverse order and the electric
fields reversed and negated. -/
def reflectSlabFieldData (a : SlabFieldData Y n L) : SlabFieldData Y n L :=
  (fun m ↦ a.1 m.rev, fun l ↦ -a.2 l.rev)

omit [Fintype Y] in
theorem slabFieldDataOf_reflectSlabData (D : SlabData e' r L) :
    slabFieldDataOf (reflectSlabData D) = reflectSlabFieldData (slabFieldDataOf D) :=
  rfl

variable (Y n L) in
/-- **The square sum of the interior field strengths** of slab field data: the magnetic fields of
the interior slices and the electric fields. -/
def slabFieldInteriorSq (a : SlabFieldData Y n L) : ℝ :=
  ∑ l : Fin L, ∑ q, a.1 l.succ.castSucc q ^ 2 + ∑ l, ∑ b, a.2 l b ^ 2

theorem slabFieldInteriorSq_slabFieldDataOf (D : SlabData e' r L) :
    slabFieldInteriorSq Y n L (slabFieldDataOf D) = slabInteriorFieldSq D :=
  rfl

omit [AddCommGroup Y] in
theorem slabFieldInteriorSq_reflect (a : SlabFieldData Y n L) :
    slabFieldInteriorSq Y n L (reflectSlabFieldData a) = slabFieldInteriorSq Y n L a := by
  unfold slabFieldInteriorSq reflectSlabFieldData
  have h (l : Fin L) : (l.succ.castSucc : Fin (L + 2)).rev = l.rev.succ.castSucc := by
    ext
    simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]
    omega
  simp only [h, Pi.neg_apply, neg_sq]
  congr 1
  · exact Fintype.sum_equiv Fin.revPerm _ _ fun l ↦ rfl
  · exact Fintype.sum_equiv Fin.revPerm _ _ fun l ↦ rfl

omit [AddCommGroup Y] [Fintype Y] in
theorem measurable_reflectSlabFieldData :
    Measurable (reflectSlabFieldData (Y := Y) (n := n) (L := L)) :=
  Measurable.prodMk (measurable_pi_iff.2 fun i ↦ (measurable_pi_apply i.rev).comp measurable_fst)
    (measurable_pi_iff.2 fun l ↦ ((measurable_pi_apply l.rev).comp measurable_snd).neg)

omit [Fintype Y] in
theorem measurable_slabFieldDataOf [Finite Y] :
    Measurable (slabFieldDataOf (e' := e') (r := r) (L := L)) := by
  refine Measurable.prodMk (measurable_pi_iff.2 fun m ↦ ?_) measurable_snd.snd
  exact measurable_fieldStrength.comp ((measurable_pi_apply m).comp measurable_fst)

end FieldData

/-! ### Slab phase data -/

section PhaseData

variable {Y : Type*} [AddCommGroup Y] [Fintype Y] {n : ℕ} {e' : Fin n → Y} {r : ℝ} {L : ℕ}

variable (Y n r L) in
/-- **The phase data of a slab of `L + 1` steps**: the link phases of its `L + 2` slices and the
temporal phases of its `L + 1` steps. -/
abbrev SlabPhaseData :=
  (Fin (L + 2) → CubicalCell Y (Fin n) 1 → AddCircle r) ×
    (Fin (L + 1) → CubicalCell Y (Fin n) 0 → AddCircle r)

/-- **The phases of the slab data**: the phases of the slices and the temporal phases. -/
noncomputable def slabPhaseDataOf (D : SlabData e' r L) : SlabPhaseData Y n r L :=
  (fun i ↦ phase e' r 1 (D.1 i), D.2.1)

/-- **The reflection of slab phase data**: the slices in the reverse order and the temporal
phases reversed and negated. -/
def reflectSlabPhaseData (a : SlabPhaseData Y n r L) : SlabPhaseData Y n r L :=
  (fun i ↦ a.1 i.rev, fun l ↦ -a.2 l.rev)

omit [Fintype Y] in
theorem slabPhaseDataOf_reflectSlabData (D : SlabData e' r L) :
    slabPhaseDataOf (reflectSlabData D) = reflectSlabPhaseData (slabPhaseDataOf D) :=
  rfl

omit [AddCommGroup Y] [Fintype Y] in
theorem measurable_reflectSlabPhaseData :
    Measurable (reflectSlabPhaseData (Y := Y) (n := n) (r := r) (L := L)) :=
  Measurable.prodMk (measurable_pi_iff.2 fun i ↦ (measurable_pi_apply i.rev).comp measurable_fst)
    (measurable_pi_iff.2 fun l ↦ ((measurable_pi_apply l.rev).comp measurable_snd).neg)

omit [Fintype Y] in
theorem measurable_slabPhaseDataOf [Finite Y] :
    Measurable (slabPhaseDataOf (e' := e') (r := r) (L := L)) := by
  refine Measurable.prodMk (measurable_pi_iff.2 fun i ↦ ?_) measurable_snd.fst
  exact measurable_phase.comp ((measurable_pi_apply i).comp measurable_fst)

end PhaseData

/-! ### The plaquettes of the open thick slabs and cells -/

section Plaquettes

variable {T : Type*} {k K L : ℕ} (hk : k + 2 = (K + 2) * (L + 1)) (e : Fin (k + 2) ≃ T)

/-- **The step times of the thick slab `J`**: the bottoms `e i` of its steps. -/
def stepTimes (J : Fin (K + 2)) : Set T :=
  {t | ∃ p : Fin (L + 1), e (thickSlab hk J p) = t}

theorem mem_stepTimes_iff {J : Fin (K + 2)} {t : T} :
    t ∈ stepTimes hk e J ↔ ((thickTimes hk e).symm t).1 = J := by
  constructor
  · rintro ⟨p, rfl⟩
    rw [show e (thickSlab hk J p) = thickTimes hk e (J, p.rev) by
      rw [thickTimes_apply, Fin.rev_rev], Equiv.symm_apply_apply]
  · intro h
    refine ⟨((thickTimes hk e).symm t).2.rev, ?_⟩
    rw [← h, ← thickTimes_apply, Prod.mk.eta, Equiv.apply_symm_apply]

theorem mem_thickInterior_iff {J : Fin (K + 2)} {t : T} :
    t ∈ thickInterior hk e J ↔
      ((thickTimes hk e).symm t).1 = J ∧ ((thickTimes hk e).symm t).2 ≠ 0 := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [show e (thickSlab hk J p) = thickTimes hk e (J, p.rev) by
      rw [thickTimes_apply, Fin.rev_rev], Equiv.symm_apply_apply]
    refine ⟨rfl, fun h ↦ hp ?_⟩
    change p.rev = 0 at h
    rw [← Fin.rev_rev p, h, Fin.rev_zero]
  · rintro ⟨h, h0⟩
    refine ⟨((thickTimes hk e).symm t).2.rev, fun h' ↦ h0 ?_, ?_⟩
    · rw [← Fin.rev_rev ((thickTimes hk e).symm t).2, h', Fin.rev_last]
    · rw [← h, ← thickTimes_apply, Prod.mk.eta, Equiv.apply_symm_apply]

theorem thickInterior_subset_stepTimes (J : Fin (K + 2)) :
    thickInterior hk e J ⊆ stepTimes hk e J :=
  fun _ ht ↦ (mem_stepTimes_iff hk e).2 ((mem_thickInterior_iff hk e).1 ht).1

variable {n : ℕ} {m : Fin (n + 1) → ℕ}

/-- **The `d`-cells of the open thick slab `J` of the direction `μ`** (its plaquettes for
`d = 2`, its links for `d = 1`): the temporal cells of its steps and the spatial cells at its
interior times. -/
def thickPlaquettes {d : ℕ} (μ : Fin (n + 1)) (hk : k + 2 = (K + 2) * (L + 1))
    (e : Fin (k + 2) ≃ ZMod (m μ)) (J : Fin (K + 2)) :
    Set (CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) d) :=
  {σ | (μ ∈ (σ.dirs : Finset (Fin (n + 1))) → σ.site μ ∈ stepTimes hk e J) ∧
    (μ ∉ (σ.dirs : Finset (Fin (n + 1))) → σ.site μ ∈ thickInterior hk e J)}

theorem thickPlaquettes_disjoint {d : ℕ} (μ : Fin (n + 1)) (hk : k + 2 = (K + 2) * (L + 1))
    (e : Fin (k + 2) ≃ ZMod (m μ)) {J J' : Fin (K + 2)} {σ : CubicalCell (∀ i, ZMod (m i))
      (Fin (n + 1)) d} (h : σ ∈ thickPlaquettes μ hk e J) (h' : σ ∈ thickPlaquettes μ hk e J') :
    J = J' := by
  by_cases hμ : μ ∈ (σ.dirs : Finset (Fin (n + 1)))
  · exact ((mem_stepTimes_iff hk e).1 (h.1 hμ)).symm.trans ((mem_stepTimes_iff hk e).1 (h'.1 hμ))
  · exact ((mem_thickInterior_iff hk e).1 (h.2 hμ)).1.symm.trans
      ((mem_thickInterior_iff hk e).1 (h'.2 hμ)).1

end Plaquettes

/-! ### The slab field data of a plaquette field and its reconstruction -/

section Reconstruction

variable {n : ℕ} (m : Fin (n + 1) → ℕ) (μ : Fin (n + 1)) {k N L : ℕ}
  (hk : k + 2 = (2 * N + 2) * (L + 1)) (e : Fin (k + 2) ≃ ZMod (m μ))

/-- **The slab field data of the thick slab `J` of a plaquette field `β`** of `∏ᵢ ℤ/mᵢ`: the
spatial slices of its pullback at the times of the slab and its temporal slices at the steps. -/
noncomputable def cubicSlabField (J : Fin (2 * N + 2))
    (β : CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 2 → ℝ) : SlabFieldData (SliceSpace m μ) n L :=
  (fun i ↦ spatialSlice (slabTime (1 : ZMod (m μ)) (thickTimes hk e) J i) (slicePullback m μ β),
    fun l ↦ temporalSlice (thickTimes hk e (J, l)) (slicePullback m μ β))

/-- **The field strengths of the slab data of a configuration are the slab field data of its
field strength.** -/
theorem slabFieldDataOf_cubicSlabData {r : ℝ} (J : Fin (2 * N + 2))
    (c : Configuration (fun i ↦ cubicProjHom m (Pi.single i 1)) r 1) :
    slabFieldDataOf (cubicSlabData μ hk e J c) =
      cubicSlabField m μ hk e J (fieldStrength _ r 1 c) := by
  refine Prod.ext (funext fun i ↦ ?_) (funext fun l ↦ ?_)
  · change fieldStrength _ r 1 (configurationSlice 1 (sliceSteps m μ) r 1 _ _) = _
    rw [fieldStrength_configurationSlice, fieldStrength_configurationCongr,
      fieldStrength_pullbackConfig]
    rfl
  · change temporalSlice _ (fieldStrength _ r 1 (configurationCongr r 1 _ _)) = _
    rw [fieldStrength_configurationCongr, fieldStrength_pullbackConfig]
    rfl

/-- **The field on the plaquettes of the slice torus of the slab field data of the thick slab
`J`**: the magnetic field of the slice at an interior time, the electric field at a step, `0`
elsewhere. -/
noncomputable def sliceFieldOf (J : Fin (2 * N + 2)) (a : SlabFieldData (SliceSpace m μ) n L) :
    CubicalCell (ZMod (m μ) × SliceSpace m μ) (Fin (n + 1)) 2 → ℝ := fun c ↦
  Sum.elim
    (fun p ↦ if ((thickTimes hk e).symm p.1).1 = J ∧ ((thickTimes hk e).symm p.1).2 ≠ 0 then
      a.1 ((thickTimes hk e).symm p.1).2.castSucc p.2 else 0)
    (fun p ↦ if ((thickTimes hk e).symm p.1).1 = J then
      a.2 ((thickTimes hk e).symm p.1).2 p.2 else 0)
    ((cellEquiv (T := ZMod (m μ)) (Y := SliceSpace m μ) (n := n) (k := 1)).symm c)

/-- **The reconstruction of a plaquette field from slab field data** of the thick slab `J` of the
direction `μ`: the field on the slice torus pushed forward to `∏ᵢ ℤ/mᵢ`. -/
noncomputable def slabFieldCubic (J : Fin (2 * N + 2)) (a : SlabFieldData (SliceSpace m μ) n L) :
    CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 2 → ℝ :=
  ((sliceIsometry m μ).pullbackEquiv ℝ 2).symm (sliceFieldOf m μ hk e J a)

theorem slabFieldCubic_cellMap (J : Fin (2 * N + 2)) (a : SlabFieldData (SliceSpace m μ) n L)
    (c : CubicalCell (ZMod (m μ) × SliceSpace m μ) (Fin (n + 1)) 2) :
    slabFieldCubic m μ hk e J a ((sliceIsometry m μ).cellMap c) =
      orientation (sliceIsometry m μ).dirs (sliceIsometry m μ).sign (c.dirs : Finset (Fin (n + 1)))
        * sliceFieldOf m μ hk e J a c := by
  rw [slabFieldCubic, LatticeIsometry.pullbackEquiv_symm_apply, LatticeIsometry.cellInv_cellMap]

theorem site_cellMap_sliceIsometry {d : ℕ}
    (c : CubicalCell (ZMod (m μ) × SliceSpace m μ) (Fin (n + 1)) d) :
    ((sliceIsometry m μ).cellMap c).site μ = c.site.1 := by
  rw [sliceIsometry_cellMap]
  change Fin.insertNth (α := fun i ↦ ZMod (m i)) μ c.site.1 c.site.2 μ = _
  exact Fin.insertNth_apply_same _ _ _

/-- **The reconstruction recovers a field on the plaquettes of the open slab** from its slab field
data. -/
theorem slabFieldCubic_cubicSlabField (J : Fin (2 * N + 2))
    (β : CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 2 → ℝ)
    {σ : CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 2}
    (hσ : σ ∈ thickPlaquettes μ hk e J) :
    slabFieldCubic m μ hk e J (cubicSlabField m μ hk e J β) σ = β σ := by
  obtain ⟨c, rfl⟩ := ((sliceIsometry m μ).cellEquiv 2).surjective σ
  rw [LatticeIsometry.cellEquiv_apply] at hσ ⊢
  rw [slabFieldCubic_cellMap]
  have hsite := site_cellMap_sliceIsometry m μ c
  have ho := LatticeIsometry.orientation_mul_self (R := ℝ) (sliceIsometry m μ)
    (c.dirs : Finset (Fin (n + 1)))
  obtain ⟨x, rfl⟩ :=
    (cellEquiv (T := ZMod (m μ)) (Y := SliceSpace m μ) (n := n) (k := 1)).surjective c
  rcases x with ⟨t, b⟩ | ⟨t, b⟩
  · simp only [cellEquiv_inl] at hsite ho hσ ⊢
    have ht : t ∈ thickInterior hk e J := by
      have h := hσ.2 (by rw [sliceIsometry_cellMap]; exact notMem_map_spatialCell m μ t b)
      rwa [hsite] at h
    rw [mem_thickInterior_iff] at ht
    have hx : sliceFieldOf m μ hk e J (cubicSlabField m μ hk e J β) (spatialCell t b) =
        slicePullback m μ β (spatialCell t b) := by
      unfold sliceFieldOf
      rw [show spatialCell t b = cellEquiv (.inl (t, b)) from rfl, Equiv.symm_apply_apply,
        Sum.elim_inl]
      dsimp only
      rw [ite_eq_left ht, cubicSlabField]
      dsimp only
      rw [slabTime_castSucc, ← ht.1, Prod.mk.eta, Equiv.apply_symm_apply]
      rfl
    rw [hx, slicePullback, LatticeIsometry.pullback_eq, ← mul_assoc, ho, one_mul]
  · simp only [cellEquiv_inr] at hsite ho hσ ⊢
    have ht : t ∈ stepTimes hk e J := by
      have h := hσ.1 (by rw [sliceIsometry_cellMap]; exact mem_map_temporalCell m μ t b)
      rwa [hsite] at h
    rw [mem_stepTimes_iff] at ht
    have hx : sliceFieldOf m μ hk e J (cubicSlabField m μ hk e J β) (temporalCell t b) =
        slicePullback m μ β (temporalCell t b) := by
      unfold sliceFieldOf
      rw [show temporalCell t b = cellEquiv (.inr (t, b)) from rfl, Equiv.symm_apply_apply,
        Sum.elim_inr]
      dsimp only
      rw [ite_eq_left ht, cubicSlabField]
      dsimp only
      rw [← ht, Prod.mk.eta, Equiv.apply_symm_apply]
      rfl
    rw [hx, slicePullback, LatticeIsometry.pullback_eq, ← mul_assoc, ho, one_mul]

end Reconstruction

/-! ### Slice cells and the plaquettes of the open slabs -/

section SliceCells

variable {n : ℕ} (m : Fin (n + 1) → ℕ) (μ : Fin (n + 1))

theorem dirs_cellMap_spatialCell {d : ℕ} (t t' : ZMod (m μ))
    (b : CubicalCell (SliceSpace m μ) (Fin n) d) :
    ((sliceIsometry m μ).cellMap (spatialCell t b)).dirs =
      ((sliceIsometry m μ).cellMap (spatialCell t' b)).dirs := by
  rw [sliceIsometry_cellMap, sliceIsometry_cellMap]
  rfl

theorem dirs_cellMap_temporalCell {d : ℕ} (t t' : ZMod (m μ))
    (b : CubicalCell (SliceSpace m μ) (Fin n) d) :
    ((sliceIsometry m μ).cellMap (temporalCell t b)).dirs =
      ((sliceIsometry m μ).cellMap (temporalCell t' b)).dirs := by
  rw [sliceIsometry_cellMap, sliceIsometry_cellMap]
  rfl

theorem site_cellMap_of_ne {ν : Fin (n + 1)} (hν : ν ≠ μ) {k : ℕ}
    (c c' : CubicalCell (ZMod (m μ) × SliceSpace m μ) (Fin (n + 1)) k) (h : c.site.2 = c'.site.2) :
    ((sliceIsometry m μ).cellMap c).site ν = ((sliceIsometry m μ).cellMap c').site ν := by
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hν
  rw [sliceIsometry_cellMap, sliceIsometry_cellMap]
  change Fin.insertNth (α := fun i ↦ ZMod (m i)) μ c.site.1 c.site.2 (μ.succAbove j) =
    Fin.insertNth (α := fun i ↦ ZMod (m i)) μ c'.site.1 c'.site.2 (μ.succAbove j)
  rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove, h]

variable {k K L : ℕ}

/-- Two cells with the same coordinate `ν` and the same directions lie in the same open thick
slabs of the direction `ν`. -/
theorem mem_thickPlaquettes_congr {ν : Fin (n + 1)} (hk : k + 2 = (K + 2) * (L + 1))
    (e : Fin (k + 2) ≃ ZMod (m ν)) (J : Fin (K + 2)) {d : ℕ}
    {σ σ' : CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) d} (hs : σ.site ν = σ'.site ν)
    (hd : σ.dirs = σ'.dirs) : σ ∈ thickPlaquettes ν hk e J ↔ σ' ∈ thickPlaquettes ν hk e J := by
  simp only [thickPlaquettes, Set.mem_ofPred_eq, hs, hd]

theorem cellMap_spatialCell_mem_thickPlaquettes_iff (hk : k + 2 = (K + 2) * (L + 1))
    (e : Fin (k + 2) ≃ ZMod (m μ)) (J : Fin (K + 2)) (t : ZMod (m μ)) {d : ℕ}
    (b : CubicalCell (SliceSpace m μ) (Fin n) d) :
    (sliceIsometry m μ).cellMap (spatialCell t b) ∈ thickPlaquettes μ hk e J ↔
      t ∈ thickInterior hk e J := by
  have hμ : μ ∉ (((sliceIsometry m μ).cellMap (spatialCell t b)).dirs : Finset (Fin (n + 1))) := by
    rw [sliceIsometry_cellMap]
    change μ ∉ Finset.map (sliceDirs μ).toEmbedding (Finset.map (Fin.succEmb n) _)
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, Fin.coe_succEmb, not_exists, not_and]
    rintro _ ⟨j, -, rfl⟩
    rw [sliceDirs_succ]
    exact Fin.succAbove_ne μ j
  have hs := site_cellMap_sliceIsometry m μ (spatialCell t b)
  constructor
  · intro h
    have := h.2 hμ
    rwa [hs] at this
  · intro ht
    refine ⟨fun h ↦ absurd h hμ, fun _ ↦ ?_⟩
    rw [hs]
    exact ht

theorem cellMap_temporalCell_mem_thickPlaquettes_iff (hk : k + 2 = (K + 2) * (L + 1))
    (e : Fin (k + 2) ≃ ZMod (m μ)) (J : Fin (K + 2)) (t : ZMod (m μ)) {d : ℕ}
    (b : CubicalCell (SliceSpace m μ) (Fin n) d) :
    (sliceIsometry m μ).cellMap (temporalCell t b) ∈ thickPlaquettes μ hk e J ↔
      t ∈ stepTimes hk e J := by
  have hμ : μ ∈ (((sliceIsometry m μ).cellMap (temporalCell t b)).dirs : Finset (Fin (n + 1))) := by
    rw [sliceIsometry_cellMap]
    change μ ∈ Finset.map (sliceDirs μ).toEmbedding (insert 0 _)
    exact Finset.mem_map.2 ⟨0, Finset.mem_insert_self _ _, sliceDirs_zero μ⟩
  have hs := site_cellMap_sliceIsometry m μ (temporalCell t b)
  constructor
  · intro h
    have := h.1 hμ
    rwa [hs] at this
  · intro ht
    refine ⟨fun _ ↦ ?_, fun h ↦ absurd hμ h⟩
    rw [hs]
    exact ht

theorem slabTime_mem_thickInterior {T : Type*} [AddCommGroup T] (hk : k + 2 = (K + 2) * (L + 1))
    (e : Fin (k + 2) ≃ T) (τ : T) (J : Fin (K + 2)) {i : Fin (L + 2)} (h0 : i ≠ 0)
    (hl : i ≠ Fin.last (L + 1)) : slabTime τ (thickTimes hk e) J i ∈ thickInterior hk e J := by
  obtain ⟨l, rfl⟩ := Fin.exists_castSucc_eq.2 hl
  rw [slabTime_castSucc, mem_thickInterior_iff, Equiv.symm_apply_apply]
  refine ⟨rfl, fun h ↦ h0 ?_⟩
  change l = 0 at h
  rw [h, Fin.castSucc_zero]

theorem thickTimes_mem_stepTimes {T : Type*} (hk : k + 2 = (K + 2) * (L + 1))
    (e : Fin (k + 2) ≃ T) (J : Fin (K + 2)) (l : Fin (L + 1)) :
    thickTimes hk e (J, l) ∈ stepTimes hk e J := by
  rw [mem_stepTimes_iff, Equiv.symm_apply_apply]

end SliceCells

/-! ### The slab fields on the slice cells and their square sums -/

section SumSq

variable {n : ℕ} (m : Fin (n + 1) → ℕ) (μ : Fin (n + 1)) {k N L : ℕ}
  (hk : k + 2 = (2 * N + 2) * (L + 1)) (e : Fin (k + 2) ≃ ZMod (m μ))

theorem sliceFieldOf_spatialCell (J : Fin (2 * N + 2)) (a : SlabFieldData (SliceSpace m μ) n L)
    (t : ZMod (m μ)) (b : CubicalCell (SliceSpace m μ) (Fin n) 2) :
    sliceFieldOf m μ hk e J a (spatialCell t b) =
      if ((thickTimes hk e).symm t).1 = J ∧ ((thickTimes hk e).symm t).2 ≠ 0 then
        a.1 ((thickTimes hk e).symm t).2.castSucc b else 0 := by
  unfold sliceFieldOf
  rw [show spatialCell t b = cellEquiv (.inl (t, b)) from rfl, Equiv.symm_apply_apply]
  rfl

theorem sliceFieldOf_temporalCell (J : Fin (2 * N + 2)) (a : SlabFieldData (SliceSpace m μ) n L)
    (t : ZMod (m μ)) (b : CubicalCell (SliceSpace m μ) (Fin n) 1) :
    sliceFieldOf m μ hk e J a (temporalCell t b) =
      if ((thickTimes hk e).symm t).1 = J then a.2 ((thickTimes hk e).symm t).2 b else 0 := by
  unfold sliceFieldOf
  rw [show temporalCell t b = cellEquiv (.inr (t, b)) from rfl, Equiv.symm_apply_apply]
  rfl

theorem cubicSlabField_fst_apply (J : Fin (2 * N + 2))
    (β : CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 2 → ℝ) (i : Fin (L + 2))
    (b : CubicalCell (SliceSpace m μ) (Fin n) 2) :
    (cubicSlabField m μ hk e J β).1 i b =
      orientation (sliceIsometry m μ).dirs (sliceIsometry m μ).sign
        ((spatialCell (slabTime (1 : ZMod (m μ)) (thickTimes hk e) J i) b).dirs :
          Finset (Fin (n + 1))) *
        β ((sliceIsometry m μ).cellMap
          (spatialCell (slabTime (1 : ZMod (m μ)) (thickTimes hk e) J i) b)) := by
  change slicePullback m μ β _ = _
  rw [slicePullback, LatticeIsometry.pullback_eq]

theorem cubicSlabField_snd_apply (J : Fin (2 * N + 2))
    (β : CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 2 → ℝ) (l : Fin (L + 1))
    (b : CubicalCell (SliceSpace m μ) (Fin n) 1) :
    (cubicSlabField m μ hk e J β).2 l b =
      orientation (sliceIsometry m μ).dirs (sliceIsometry m μ).sign
        ((temporalCell (thickTimes hk e (J, l)) b).dirs : Finset (Fin (n + 1))) *
        β ((sliceIsometry m μ).cellMap (temporalCell (thickTimes hk e (J, l)) b)) := by
  change slicePullback m μ β _ = _
  rw [slicePullback, LatticeIsometry.pullback_eq]

/-- **The reconstructed field vanishes off the plaquettes of the open slab.** -/
theorem slabFieldCubic_eq_zero_of_notMem (J : Fin (2 * N + 2))
    (a : SlabFieldData (SliceSpace m μ) n L) {σ : CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 2}
    (hσ : σ ∉ thickPlaquettes μ hk e J) : slabFieldCubic m μ hk e J a σ = 0 := by
  obtain ⟨c, rfl⟩ := ((sliceIsometry m μ).cellEquiv 2).surjective σ
  rw [LatticeIsometry.cellEquiv_apply] at hσ ⊢
  rw [slabFieldCubic_cellMap]
  obtain ⟨x, rfl⟩ :=
    (cellEquiv (T := ZMod (m μ)) (Y := SliceSpace m μ) (n := n) (k := 1)).surjective c
  rcases x with ⟨t, b⟩ | ⟨t, b⟩
  · simp only [cellEquiv_inl] at hσ ⊢
    rw [cellMap_spatialCell_mem_thickPlaquettes_iff, mem_thickInterior_iff] at hσ
    rw [sliceFieldOf_spatialCell, ite_eq_right hσ, mul_zero]
  · simp only [cellEquiv_inr] at hσ ⊢
    rw [cellMap_temporalCell_mem_thickPlaquettes_iff, mem_stepTimes_iff] at hσ
    rw [sliceFieldOf_temporalCell, ite_eq_right hσ, mul_zero]

/-- **The square sum of the reconstructed field is the interior square sum of the slab field
data.** -/
theorem sum_sq_slabFieldCubic [∀ i, NeZero (m i)] (J : Fin (2 * N + 2))
    (a : SlabFieldData (SliceSpace m μ) n L) :
    ∑ σ, slabFieldCubic m μ hk e J a σ ^ 2 = slabFieldInteriorSq (SliceSpace m μ) n L a := by
  rw [← ((sliceIsometry m μ).cellEquiv 2).sum_comp]
  have ho (c : CubicalCell (ZMod (m μ) × SliceSpace m μ) (Fin (n + 1)) 2) :
      slabFieldCubic m μ hk e J a ((sliceIsometry m μ).cellEquiv 2 c) ^ 2 =
        sliceFieldOf m μ hk e J a c ^ 2 := by
    rw [LatticeIsometry.cellEquiv_apply, slabFieldCubic_cellMap, mul_pow, sq (orientation _ _ _),
      LatticeIsometry.orientation_mul_self, one_mul]
  simp only [ho]
  rw [← (cellEquiv (T := ZMod (m μ)) (Y := SliceSpace m μ) (n := n) (k := 1)).sum_comp,
    Fintype.sum_sum_type]
  simp only [cellEquiv_inl, cellEquiv_inr, sliceFieldOf_spatialCell, sliceFieldOf_temporalCell,
    Fintype.sum_prod_type]
  rw [← (thickTimes hk e).sum_comp, ← (thickTimes hk e).sum_comp]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, ite_pow, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow]
  rw [Finset.sum_eq_single J (fun J' _ hJ' ↦ by simp [hJ']) (by simp),
    Finset.sum_eq_single J (fun J' _ hJ' ↦ by simp [hJ']) (by simp), slabFieldInteriorSq]
  simp only [true_and]
  congr 1
  rw [Fin.sum_univ_succ]
  simp [Fin.succ_ne_zero]

end SumSq

/-! ### The slab phase data of a link phase field and its reconstruction -/

section PhaseReconstruction

variable {n : ℕ} (m : Fin (n + 1) → ℕ) (μ : Fin (n + 1)) {k N L : ℕ}
  (hk : k + 2 = (2 * N + 2) * (L + 1)) (e : Fin (k + 2) ≃ ZMod (m μ)) {r : ℝ}

/-- The pullback of a link phase field to the slices of the time direction `μ`. -/
noncomputable def slicePhasePullback
    (θ : CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 1 → AddCircle r) :
    CubicalCell (ZMod (m μ) × SliceSpace m μ) (Fin (n + 1)) 1 → AddCircle r := fun c ↦
  orientation (R := ℤ) (sliceIsometry m μ).dirs (sliceIsometry m μ).sign
    (c.dirs : Finset (Fin (n + 1))) • θ ((sliceIsometry m μ).cellMap c)

/-- **The slab phase data of the thick slab `J` of a link phase field `θ`** of `∏ᵢ ℤ/mᵢ`: the
spatial slices of its pullback at the times of the slab and its temporal slices at the steps. -/
noncomputable def cubicSlabPhase (J : Fin (2 * N + 2))
    (θ : CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 1 → AddCircle r) :
    SlabPhaseData (SliceSpace m μ) n r L :=
  (fun i ↦ spatialSlice (slabTime (1 : ZMod (m μ)) (thickTimes hk e) J i)
      (slicePhasePullback m μ θ),
    fun l ↦ temporalSlice (thickTimes hk e (J, l)) (slicePhasePullback m μ θ))

/-- **The phases of the slab data of a configuration are the slab phase data of its phases.** -/
theorem slabPhaseDataOf_cubicSlabData (J : Fin (2 * N + 2))
    (c : Configuration (fun i ↦ cubicProjHom m (Pi.single i 1)) r 1) :
    slabPhaseDataOf (cubicSlabData μ hk e J c) =
      cubicSlabPhase m μ hk e J (phase _ r 1 c) := by
  refine Prod.ext (funext fun i ↦ ?_) (funext fun l ↦ ?_)
  · change phase _ r 1 (configurationSlice 1 (sliceSteps m μ) r 1 _ _) = _
    rw [phase_configurationSlice, phase_configurationCongr]
    exact funext fun b ↦ phase_pullbackConfig _ _ _
  · change temporalSlice _ (phase _ r 1 (configurationCongr r 1 _ _)) = _
    rw [phase_configurationCongr]
    exact funext fun b ↦ phase_pullbackConfig _ _ _

/-- **The link phases on the slice torus of the slab phase data of the thick slab `J`**: the
phase of the slice at an interior time, the temporal phase at a step, `0` elsewhere. -/
noncomputable def slicePhaseOf (J : Fin (2 * N + 2)) (a : SlabPhaseData (SliceSpace m μ) n r L) :
    CubicalCell (ZMod (m μ) × SliceSpace m μ) (Fin (n + 1)) 1 → AddCircle r := fun c ↦
  Sum.elim
    (fun p ↦ if ((thickTimes hk e).symm p.1).1 = J ∧ ((thickTimes hk e).symm p.1).2 ≠ 0 then
      a.1 ((thickTimes hk e).symm p.1).2.castSucc p.2 else 0)
    (fun p ↦ if ((thickTimes hk e).symm p.1).1 = J then
      a.2 ((thickTimes hk e).symm p.1).2 p.2 else 0)
    ((cellEquiv (T := ZMod (m μ)) (Y := SliceSpace m μ) (n := n) (k := 0)).symm c)

/-- **The reconstruction of a link phase field from slab phase data** of the thick slab `J` of
the direction `μ`: the phases on the slice torus pushed forward to `∏ᵢ ℤ/mᵢ`. -/
noncomputable def slabPhaseCubic (J : Fin (2 * N + 2)) (a : SlabPhaseData (SliceSpace m μ) n r L) :
    CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 1 → AddCircle r := fun b ↦
  orientation (R := ℤ) (sliceIsometry m μ).dirs (sliceIsometry m μ).sign
    (((sliceIsometry m μ).cellInv b).dirs : Finset (Fin (n + 1))) •
    slicePhaseOf m μ hk e J a ((sliceIsometry m μ).cellInv b)

theorem slabPhaseCubic_cellMap (J : Fin (2 * N + 2)) (a : SlabPhaseData (SliceSpace m μ) n r L)
    (c : CubicalCell (ZMod (m μ) × SliceSpace m μ) (Fin (n + 1)) 1) :
    slabPhaseCubic m μ hk e J a ((sliceIsometry m μ).cellMap c) =
      orientation (R := ℤ) (sliceIsometry m μ).dirs (sliceIsometry m μ).sign
        (c.dirs : Finset (Fin (n + 1))) • slicePhaseOf m μ hk e J a c := by
  simp only [slabPhaseCubic, LatticeIsometry.cellInv_cellMap]

theorem slicePhaseOf_spatialCell (J : Fin (2 * N + 2)) (a : SlabPhaseData (SliceSpace m μ) n r L)
    (t : ZMod (m μ)) (b : CubicalCell (SliceSpace m μ) (Fin n) 1) :
    slicePhaseOf m μ hk e J a (spatialCell t b) =
      if ((thickTimes hk e).symm t).1 = J ∧ ((thickTimes hk e).symm t).2 ≠ 0 then
        a.1 ((thickTimes hk e).symm t).2.castSucc b else 0 := by
  unfold slicePhaseOf
  rw [show spatialCell t b = cellEquiv (.inl (t, b)) from rfl, Equiv.symm_apply_apply]
  rfl

theorem slicePhaseOf_temporalCell (J : Fin (2 * N + 2)) (a : SlabPhaseData (SliceSpace m μ) n r L)
    (t : ZMod (m μ)) (b : CubicalCell (SliceSpace m μ) (Fin n) 0) :
    slicePhaseOf m μ hk e J a (temporalCell t b) =
      if ((thickTimes hk e).symm t).1 = J then a.2 ((thickTimes hk e).symm t).2 b else 0 := by
  unfold slicePhaseOf
  rw [show temporalCell t b = cellEquiv (.inr (t, b)) from rfl, Equiv.symm_apply_apply]
  rfl

/-- **The reconstruction recovers a link phase field on the links of the open slab** from its
slab phase data. -/
theorem slabPhaseCubic_cubicSlabPhase (J : Fin (2 * N + 2))
    (θ : CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 1 → AddCircle r)
    {b : CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 1}
    (hb : b ∈ thickPlaquettes μ hk e J) :
    slabPhaseCubic m μ hk e J (cubicSlabPhase m μ hk e J θ) b = θ b := by
  obtain ⟨c, rfl⟩ := ((sliceIsometry m μ).cellEquiv 1).surjective b
  rw [LatticeIsometry.cellEquiv_apply] at hb ⊢
  rw [slabPhaseCubic_cellMap]
  have hx : slicePhaseOf m μ hk e J (cubicSlabPhase m μ hk e J θ) c =
      slicePhasePullback m μ θ c := by
    obtain ⟨x, rfl⟩ :=
      (cellEquiv (T := ZMod (m μ)) (Y := SliceSpace m μ) (n := n) (k := 0)).surjective c
    rcases x with ⟨t, b⟩ | ⟨t, b⟩
    · simp only [cellEquiv_inl] at hb ⊢
      rw [cellMap_spatialCell_mem_thickPlaquettes_iff, mem_thickInterior_iff] at hb
      rw [slicePhaseOf_spatialCell, ite_eq_left hb]
      change slicePhasePullback m μ θ
        (spatialCell (slabTime (1 : ZMod (m μ)) (thickTimes hk e) J _) b) = _
      rw [slabTime_castSucc, ← hb.1, Prod.mk.eta, Equiv.apply_symm_apply]
    · simp only [cellEquiv_inr] at hb ⊢
      rw [cellMap_temporalCell_mem_thickPlaquettes_iff, mem_stepTimes_iff] at hb
      rw [slicePhaseOf_temporalCell, ite_eq_left hb]
      change slicePhasePullback m μ θ (temporalCell (thickTimes hk e (J, _)) b) = _
      rw [← hb, Prod.mk.eta, Equiv.apply_symm_apply]
  rw [hx, slicePhasePullback, smul_smul,
    LatticeIsometry.orientation_mul_self (R := ℤ) (sliceIsometry m μ), one_smul]

theorem measurable_slicePhaseOf_apply (J : Fin (2 * N + 2))
    (c : CubicalCell (ZMod (m μ) × SliceSpace m μ) (Fin (n + 1)) 1) :
    Measurable fun a : SlabPhaseData (SliceSpace m μ) n r L ↦ slicePhaseOf m μ hk e J a c := by
  unfold slicePhaseOf
  rcases (cellEquiv (T := ZMod (m μ)) (Y := SliceSpace m μ) (n := n) (k := 0)).symm c
    with p | p
  · simp only [Sum.elim_inl]
    split_ifs
    · exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp measurable_fst)
    · exact measurable_const
  · simp only [Sum.elim_inr]
    split_ifs
    · exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp measurable_snd)
    · exact measurable_const

theorem measurable_slabPhaseCubic (J : Fin (2 * N + 2)) :
    Measurable (slabPhaseCubic (r := r) (L := L) m μ hk e J) :=
  measurable_pi_iff.2 fun _ ↦
    (continuous_zsmul _).measurable.comp (measurable_slicePhaseOf_apply m μ hk e J _)

theorem measurable_cubicSlabPhase (J : Fin (2 * N + 2)) :
    Measurable (cubicSlabPhase (r := r) (L := L) m μ hk e J) :=
  (measurable_pi_iff.2 fun _ ↦ measurable_pi_iff.2 fun _ ↦
      (continuous_zsmul _).measurable.comp (measurable_pi_apply _)).prodMk
    (measurable_pi_iff.2 fun _ ↦ measurable_pi_iff.2 fun _ ↦
      (continuous_zsmul _).measurable.comp (measurable_pi_apply _))

end PhaseReconstruction

/-! ### The plaquettes of the open cells and the moves of the plaquette fields -/

section Cells

variable {n : ℕ} {m : Fin (n + 1) → ℕ} {k N L : Fin (n + 1) → ℕ}
  (hk : ∀ μ, k μ + 2 = (2 * N μ + 2) * (L μ + 1)) (e : ∀ μ, Fin (k μ + 2) ≃ ZMod (m μ))

/-- **The `d`-cells of the open cell `κ`** ([LP] `eq:slab-cells`; its plaquettes for `d = 2`,
its links for `d = 1`): in every direction, the `d`-cells of the open thick slab `κ μ`. -/
def cellPlaquettes {d : ℕ} (κ : ∀ μ, Fin (2 * N μ + 2)) :
    Set (CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) d) :=
  {σ | ∀ μ, σ ∈ thickPlaquettes μ (hk μ) (e μ) (κ μ)}

/-- The open cells have disjoint plaquettes. -/
theorem eq_of_mem_cellPlaquettes {κ κ' : ∀ μ, Fin (2 * N μ + 2)} {d : ℕ}
    {σ : CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) d} (h : σ ∈ cellPlaquettes hk e κ)
    (h' : σ ∈ cellPlaquettes hk e κ') : κ = κ' :=
  funext fun μ ↦ thickPlaquettes_disjoint μ (hk μ) (e μ) (h μ) (h' μ)

/-- **The move of a plaquette field from the thick slab `J` to the thick slab `I`** of the
direction `μ`: the slab field data of `J`, reflected for an even `J`, reconstructed in `I`. -/
noncomputable def moveField (μ : Fin (n + 1)) (I J : Fin (2 * N μ + 2))
    (β : CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 2 → ℝ) :
    CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 2 → ℝ :=
  slabFieldCubic m μ (hk μ) (e μ) I (if (J : ℕ) % 2 = 0 then
    reflectSlabFieldData (cubicSlabField m μ (hk μ) (e μ) J β) else
      cubicSlabField m μ (hk μ) (e μ) J β)

/-- **The moved field on the plaquettes of the moved cell depends only on the field on the
plaquettes of the cell**: the move keeps the other coordinates of the plaquettes. -/
theorem moveField_eq_of_eqOn (μ : Fin (n + 1)) {κ : ∀ ν, Fin (2 * N ν + 2)}
    (I : Fin (2 * N μ + 2)) {β β' : CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 2 → ℝ}
    (h : ∀ σ ∈ cellPlaquettes hk e κ, β σ = β' σ)
    {σ : CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 2}
    (hσ : σ ∈ cellPlaquettes hk e (Function.update κ μ I)) :
    moveField hk e μ I (κ μ) β σ = moveField hk e μ I (κ μ) β' σ := by
  obtain ⟨c, rfl⟩ := ((sliceIsometry m μ).cellEquiv 2).surjective σ
  rw [LatticeIsometry.cellEquiv_apply] at hσ ⊢
  simp only [moveField, slabFieldCubic_cellMap]
  congr 1
  have hν : ∀ ν, ν ≠ μ → (sliceIsometry m μ).cellMap c ∈ thickPlaquettes ν (hk ν) (e ν) (κ ν) :=
    fun ν hνμ ↦ by
      have := hσ ν
      rwa [Function.update_of_ne hνμ] at this
  obtain ⟨x, rfl⟩ :=
    (cellEquiv (T := ZMod (m μ)) (Y := SliceSpace m μ) (n := n) (k := 1)).surjective c
  rcases x with ⟨t, b⟩ | ⟨t, b⟩
  · simp only [cellEquiv_inl] at hν ⊢
    have hA (i : Fin (L μ + 2)) (h0 : i ≠ 0) (hl : i ≠ Fin.last _) :
        (cubicSlabField m μ (hk μ) (e μ) (κ μ) β).1 i b =
          (cubicSlabField m μ (hk μ) (e μ) (κ μ) β').1 i b := by
      rw [cubicSlabField_fst_apply, cubicSlabField_fst_apply, h]
      intro ν
      rcases eq_or_ne ν μ with rfl | hνμ
      · rw [cellMap_spatialCell_mem_thickPlaquettes_iff]
        exact slabTime_mem_thickInterior (hk ν) (e ν) 1 (κ ν) h0 hl
      · exact (mem_thickPlaquettes_congr m (hk ν) (e ν) (κ ν)
          (site_cellMap_of_ne m μ hνμ
            (spatialCell (slabTime 1 (thickTimes (hk μ) (e μ)) (κ μ) i) b) (spatialCell t b) rfl)
          (dirs_cellMap_spatialCell m μ _ t b)).2 (hν ν hνμ)
    have hρ (i : Fin (L μ + 2)) (h0 : i ≠ 0) (hl : i ≠ Fin.last _) :
        (if ((κ μ : Fin (2 * N μ + 2)) : ℕ) % 2 = 0 then
          reflectSlabFieldData (cubicSlabField m μ (hk μ) (e μ) (κ μ) β) else
            cubicSlabField m μ (hk μ) (e μ) (κ μ) β).1 i b =
        (if ((κ μ : Fin (2 * N μ + 2)) : ℕ) % 2 = 0 then
          reflectSlabFieldData (cubicSlabField m μ (hk μ) (e μ) (κ μ) β') else
            cubicSlabField m μ (hk μ) (e μ) (κ μ) β').1 i b := by
      split_ifs
      · refine hA i.rev (fun h' ↦ hl ?_) (fun h' ↦ h0 ?_)
        · rw [← Fin.rev_rev i, h', Fin.rev_zero]
        · rw [← Fin.rev_rev i, h', Fin.rev_last]
      · exact hA i h0 hl
    rw [sliceFieldOf_spatialCell, sliceFieldOf_spatialCell]
    by_cases hc : ((thickTimes (hk μ) (e μ)).symm t).1 = I ∧
      ((thickTimes (hk μ) (e μ)).symm t).2 ≠ 0
    · rw [ite_eq_left hc, ite_eq_left hc]
      exact hρ _ (fun h' ↦ hc.2 (Fin.castSucc_eq_zero_iff.1 h')) (Fin.castSucc_lt_last _).ne
    · rw [ite_eq_right hc, ite_eq_right hc]
  · simp only [cellEquiv_inr] at hν ⊢
    have hA (l : Fin (L μ + 1)) :
        (cubicSlabField m μ (hk μ) (e μ) (κ μ) β).2 l b =
          (cubicSlabField m μ (hk μ) (e μ) (κ μ) β').2 l b := by
      rw [cubicSlabField_snd_apply, cubicSlabField_snd_apply, h]
      intro ν
      rcases eq_or_ne ν μ with rfl | hνμ
      · rw [cellMap_temporalCell_mem_thickPlaquettes_iff]
        exact thickTimes_mem_stepTimes (hk ν) (e ν) (κ ν) l
      · exact (mem_thickPlaquettes_congr m (hk ν) (e ν) (κ ν)
          (site_cellMap_of_ne m μ hνμ (temporalCell (thickTimes (hk μ) (e μ) (κ μ, l)) b)
            (temporalCell t b) rfl)
          (dirs_cellMap_temporalCell m μ _ t b)).2 (hν ν hνμ)
    rw [sliceFieldOf_temporalCell, sliceFieldOf_temporalCell]
    by_cases hc : ((thickTimes (hk μ) (e μ)).symm t).1 = I
    · rw [ite_eq_left hc, ite_eq_left hc]
      split_ifs
      · simp only [reflectSlabFieldData, Pi.neg_apply, hA]
      · exact hA _
    · rw [ite_eq_right hc, ite_eq_right hc]

/-- **The move of a link phase field from the thick slab `J` to the thick slab `I`** of the
direction `μ`: the slab phase data of `J`, reflected for an even `J`, reconstructed in `I`. -/
noncomputable def movePhase {r : ℝ} (μ : Fin (n + 1)) (I J : Fin (2 * N μ + 2))
    (θ : CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 1 → AddCircle r) :
    CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 1 → AddCircle r :=
  slabPhaseCubic m μ (hk μ) (e μ) I (if (J : ℕ) % 2 = 0 then
    reflectSlabPhaseData (cubicSlabPhase m μ (hk μ) (e μ) J θ) else
      cubicSlabPhase m μ (hk μ) (e μ) J θ)

/-- **The moved phases on the links of the moved cell depend only on the phases on the links of
the cell**: the move keeps the other coordinates of the links. -/
theorem movePhase_eq_of_eqOn {r : ℝ} (μ : Fin (n + 1)) {κ : ∀ ν, Fin (2 * N ν + 2)}
    (I : Fin (2 * N μ + 2)) {θ θ' : CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 1 → AddCircle r}
    (h : ∀ b ∈ cellPlaquettes hk e κ, θ b = θ' b)
    {b : CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 1}
    (hb : b ∈ cellPlaquettes hk e (Function.update κ μ I)) :
    movePhase hk e μ I (κ μ) θ b = movePhase hk e μ I (κ μ) θ' b := by
  obtain ⟨c, rfl⟩ := ((sliceIsometry m μ).cellEquiv 1).surjective b
  rw [LatticeIsometry.cellEquiv_apply] at hb ⊢
  simp only [movePhase, slabPhaseCubic_cellMap]
  congr 1
  have hν : ∀ ν, ν ≠ μ → (sliceIsometry m μ).cellMap c ∈ thickPlaquettes ν (hk ν) (e ν) (κ ν) :=
    fun ν hνμ ↦ by
      have := hb ν
      rwa [Function.update_of_ne hνμ] at this
  obtain ⟨x, rfl⟩ :=
    (cellEquiv (T := ZMod (m μ)) (Y := SliceSpace m μ) (n := n) (k := 0)).surjective c
  rcases x with ⟨t, b⟩ | ⟨t, b⟩
  · simp only [cellEquiv_inl] at hν ⊢
    have hA (i : Fin (L μ + 2)) (h0 : i ≠ 0) (hl : i ≠ Fin.last _) :
        (cubicSlabPhase m μ (hk μ) (e μ) (κ μ) θ).1 i b =
          (cubicSlabPhase m μ (hk μ) (e μ) (κ μ) θ').1 i b := by
      change slicePhasePullback m μ θ _ = slicePhasePullback m μ θ' _
      unfold slicePhasePullback
      rw [h]
      intro ν
      rcases eq_or_ne ν μ with rfl | hνμ
      · rw [cellMap_spatialCell_mem_thickPlaquettes_iff]
        exact slabTime_mem_thickInterior (hk ν) (e ν) 1 (κ ν) h0 hl
      · exact (mem_thickPlaquettes_congr m (hk ν) (e ν) (κ ν)
          (site_cellMap_of_ne m μ hνμ
            (spatialCell (slabTime 1 (thickTimes (hk μ) (e μ)) (κ μ) i) b) (spatialCell t b) rfl)
          (dirs_cellMap_spatialCell m μ _ t b)).2 (hν ν hνμ)
    have hρ (i : Fin (L μ + 2)) (h0 : i ≠ 0) (hl : i ≠ Fin.last _) :
        (if ((κ μ : Fin (2 * N μ + 2)) : ℕ) % 2 = 0 then
          reflectSlabPhaseData (cubicSlabPhase m μ (hk μ) (e μ) (κ μ) θ) else
            cubicSlabPhase m μ (hk μ) (e μ) (κ μ) θ).1 i b =
        (if ((κ μ : Fin (2 * N μ + 2)) : ℕ) % 2 = 0 then
          reflectSlabPhaseData (cubicSlabPhase m μ (hk μ) (e μ) (κ μ) θ') else
            cubicSlabPhase m μ (hk μ) (e μ) (κ μ) θ').1 i b := by
      split_ifs
      · refine hA i.rev (fun h' ↦ hl ?_) (fun h' ↦ h0 ?_)
        · rw [← Fin.rev_rev i, h', Fin.rev_zero]
        · rw [← Fin.rev_rev i, h', Fin.rev_last]
      · exact hA i h0 hl
    rw [slicePhaseOf_spatialCell, slicePhaseOf_spatialCell]
    by_cases hc : ((thickTimes (hk μ) (e μ)).symm t).1 = I ∧
      ((thickTimes (hk μ) (e μ)).symm t).2 ≠ 0
    · rw [ite_eq_left hc, ite_eq_left hc]
      exact hρ _ (fun h' ↦ hc.2 (Fin.castSucc_eq_zero_iff.1 h')) (Fin.castSucc_lt_last _).ne
    · rw [ite_eq_right hc, ite_eq_right hc]
  · simp only [cellEquiv_inr] at hν ⊢
    have hA (l : Fin (L μ + 1)) :
        (cubicSlabPhase m μ (hk μ) (e μ) (κ μ) θ).2 l b =
          (cubicSlabPhase m μ (hk μ) (e μ) (κ μ) θ').2 l b := by
      change slicePhasePullback m μ θ _ = slicePhasePullback m μ θ' _
      unfold slicePhasePullback
      rw [h]
      intro ν
      rcases eq_or_ne ν μ with rfl | hνμ
      · rw [cellMap_temporalCell_mem_thickPlaquettes_iff]
        exact thickTimes_mem_stepTimes (hk ν) (e ν) (κ ν) l
      · exact (mem_thickPlaquettes_congr m (hk ν) (e ν) (κ ν)
          (site_cellMap_of_ne m μ hνμ (temporalCell (thickTimes (hk μ) (e μ) (κ μ, l)) b)
            (temporalCell t b) rfl)
          (dirs_cellMap_temporalCell m μ _ t b)).2 (hν ν hνμ)
    rw [slicePhaseOf_temporalCell, slicePhaseOf_temporalCell]
    by_cases hc : ((thickTimes (hk μ) (e μ)).symm t).1 = I
    · rw [ite_eq_left hc, ite_eq_left hc]
      split_ifs
      · simp only [reflectSlabPhaseData, Pi.neg_apply, hA]
      · exact hA _
    · rw [ite_eq_right hc, ite_eq_right hc]

variable [∀ i, NeZero (m i)]

/-- **The square sum of a plaquette field on the plaquettes of the open cell `κ`.** -/
noncomputable def cellFieldSq (κ : ∀ μ, Fin (2 * N μ + 2))
    (β : CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 2 → ℝ) : ℝ :=
  ∑ σ, (cellPlaquettes hk e κ).indicator (fun σ ↦ β σ ^ 2) σ

theorem cellFieldSq_nonneg (κ : ∀ μ, Fin (2 * N μ + 2))
    (β : CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 2 → ℝ) : 0 ≤ cellFieldSq hk e κ β :=
  Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _

/-- **The cells have disjoint plaquettes**: their square sums add up to at most the square sum
of the field. -/
theorem sum_cellFieldSq_le (β : CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 2 → ℝ) :
    ∑ κ, cellFieldSq hk e κ β ≤ ∑ σ, β σ ^ 2 := by
  unfold cellFieldSq
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun σ _ ↦ ?_
  by_cases h : ∃ κ, σ ∈ cellPlaquettes hk e κ
  · obtain ⟨κ₀, h₀⟩ := h
    rw [Finset.sum_eq_single κ₀ (fun κ _ hκ ↦ Set.indicator_of_notMem
      (fun h' ↦ hκ (eq_of_mem_cellPlaquettes hk e h' h₀)) _) (by simp),
      Set.indicator_of_mem h₀]
  · push Not at h
    rw [Finset.sum_eq_zero fun κ _ ↦ Set.indicator_of_notMem (h κ) _]
    exact sq_nonneg _

/-- **The move does not increase the square sum on the cell plaquettes.** -/
theorem cellFieldSq_moveField_le (μ : Fin (n + 1)) (κ : ∀ ν, Fin (2 * N ν + 2))
    (I : Fin (2 * N μ + 2)) (β : CubicalCell (∀ i, ZMod (m i)) (Fin (n + 1)) 2 → ℝ) :
    cellFieldSq hk e (Function.update κ μ I) (moveField hk e μ I (κ μ) β) ≤
      cellFieldSq hk e κ β := by
  set β₀ := (cellPlaquettes hk e κ).indicator β with hβ₀
  have h1 : cellFieldSq hk e (Function.update κ μ I) (moveField hk e μ I (κ μ) β) =
      cellFieldSq hk e (Function.update κ μ I) (moveField hk e μ I (κ μ) β₀) := by
    unfold cellFieldSq
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    by_cases hσ : σ ∈ cellPlaquettes hk e (Function.update κ μ I)
    · rw [Set.indicator_of_mem hσ, Set.indicator_of_mem hσ, moveField_eq_of_eqOn hk e μ I
        (β' := β₀) (fun σ' hσ' ↦ (Set.indicator_of_mem hσ' β).symm) hσ]
    · rw [Set.indicator_of_notMem hσ, Set.indicator_of_notMem hσ]
  rw [h1]
  calc _ ≤ ∑ σ, moveField hk e μ I (κ μ) β₀ σ ^ 2 :=
        Finset.sum_le_sum fun σ _ ↦ Set.indicator_le_self' (fun _ _ ↦ sq_nonneg _) σ
    _ = slabFieldInteriorSq (SliceSpace m μ) n (L μ)
          (cubicSlabField m μ (hk μ) (e μ) (κ μ) β₀) := by
        rw [moveField, sum_sq_slabFieldCubic]
        split_ifs
        · exact slabFieldInteriorSq_reflect _
        · rfl
    _ = ∑ σ, slabFieldCubic m μ (hk μ) (e μ) (κ μ)
          (cubicSlabField m μ (hk μ) (e μ) (κ μ) β₀) σ ^ 2 :=
        (sum_sq_slabFieldCubic m μ (hk μ) (e μ) _ _).symm
    _ ≤ ∑ σ, β₀ σ ^ 2 := Finset.sum_le_sum fun σ _ ↦ by
        by_cases hσ : σ ∈ thickPlaquettes μ (hk μ) (e μ) (κ μ)
        · rw [slabFieldCubic_cubicSlabField m μ (hk μ) (e μ) _ _ hσ]
        · rw [slabFieldCubic_eq_zero_of_notMem m μ (hk μ) (e μ) _ _ hσ, sq, zero_mul]
          exact sq_nonneg _
    _ = cellFieldSq hk e κ β := Finset.sum_congr rfl fun σ _ ↦ by
        by_cases hσ : σ ∈ cellPlaquettes hk e κ
        · rw [hβ₀, Set.indicator_of_mem hσ, Set.indicator_of_mem hσ]
        · rw [hβ₀, Set.indicator_of_notMem hσ, Set.indicator_of_notMem hσ, sq, zero_mul]

end Cells

/-! ### Measurability -/

section Measurable

variable {n : ℕ} (m : Fin (n + 1) → ℕ) (μ : Fin (n + 1)) {k N L : ℕ}
  (hk : k + 2 = (2 * N + 2) * (L + 1)) (e : Fin (k + 2) ≃ ZMod (m μ))

theorem measurable_sliceFieldOf_apply (J : Fin (2 * N + 2))
    (c : CubicalCell (ZMod (m μ) × SliceSpace m μ) (Fin (n + 1)) 2) :
    Measurable fun a : SlabFieldData (SliceSpace m μ) n L ↦ sliceFieldOf m μ hk e J a c := by
  unfold sliceFieldOf
  rcases (cellEquiv (T := ZMod (m μ)) (Y := SliceSpace m μ) (n := n) (k := 1)).symm c
    with p | p
  · simp only [Sum.elim_inl]
    split_ifs
    · exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp measurable_fst)
    · exact measurable_const
  · simp only [Sum.elim_inr]
    split_ifs
    · exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp measurable_snd)
    · exact measurable_const

theorem measurable_slabFieldCubic (J : Fin (2 * N + 2)) :
    Measurable (slabFieldCubic (L := L) m μ hk e J) := by
  refine measurable_pi_iff.2 fun σ ↦ ?_
  simp only [slabFieldCubic, LatticeIsometry.pullbackEquiv_symm_apply]
  exact (measurable_sliceFieldOf_apply m μ hk e J _).const_mul _

theorem measurable_cubicSlabField (J : Fin (2 * N + 2)) :
    Measurable (cubicSlabField (L := L) m μ hk e J) := by
  have h1 (i : Fin (L + 2)) (b : CubicalCell (SliceSpace m μ) (Fin n) 2) :
      Measurable fun β ↦ (cubicSlabField (L := L) m μ hk e J β).1 i b := by
    simp only [cubicSlabField_fst_apply]
    exact (measurable_pi_apply _).const_mul _
  have h2 (l : Fin (L + 1)) (b : CubicalCell (SliceSpace m μ) (Fin n) 1) :
      Measurable fun β ↦ (cubicSlabField (L := L) m μ hk e J β).2 l b := by
    simp only [cubicSlabField_snd_apply]
    exact (measurable_pi_apply _).const_mul _
  exact (measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 (h1 i)).prodMk
    (measurable_pi_iff.2 fun l ↦ measurable_pi_iff.2 (h2 l))

end Measurable

theorem measurable_moveField {n : ℕ} {m : Fin (n + 1) → ℕ} {k N L : Fin (n + 1) → ℕ}
    (hk : ∀ μ, k μ + 2 = (2 * N μ + 2) * (L μ + 1)) (e : ∀ μ, Fin (k μ + 2) ≃ ZMod (m μ))
    (μ : Fin (n + 1)) (I J : Fin (2 * N μ + 2)) : Measurable (moveField hk e μ I J) := by
  unfold moveField
  split_ifs
  · exact (measurable_slabFieldCubic m μ (hk μ) (e μ) I).comp
      (measurable_reflectSlabFieldData.comp (measurable_cubicSlabField m μ (hk μ) (e μ) J))
  · exact (measurable_slabFieldCubic m μ (hk μ) (e μ) I).comp
      (measurable_cubicSlabField m μ (hk μ) (e μ) J)

theorem measurable_movePhase {n : ℕ} {m : Fin (n + 1) → ℕ} {k N L : Fin (n + 1) → ℕ}
    (hk : ∀ μ, k μ + 2 = (2 * N μ + 2) * (L μ + 1)) (e : ∀ μ, Fin (k μ + 2) ≃ ZMod (m μ))
    {r : ℝ} (μ : Fin (n + 1)) (I J : Fin (2 * N μ + 2)) :
    Measurable (movePhase (r := r) hk e μ I J) := by
  unfold movePhase
  split_ifs
  · exact (measurable_slabPhaseCubic m μ (hk μ) (e μ) I).comp
      (measurable_reflectSlabPhaseData.comp (measurable_cubicSlabPhase m μ (hk μ) (e μ) J))
  · exact (measurable_slabPhaseCubic m μ (hk μ) (e μ) I).comp
      (measurable_cubicSlabPhase m μ (hk μ) (e μ) J)

end AbelianGauge
