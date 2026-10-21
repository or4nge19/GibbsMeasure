/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.FibreDensity
public import GibbsMeasure.Model.AbelianGauge.ReflectionPositivity
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.TimeSlice

/-!
# Time slices of the configurations of a lattice gauge field on a product

Let `T × Y` be a product lattice with the time step `τ` and the spatial steps `e'`
(`CubicalCochain.timeSteps`). A configuration of an abelian lattice gauge field on `T × Y` has,
at each time `t`, a **spatial slice** — the configuration of its spatial potentials and spatial
integer fluxes, a configuration on `Y` (`configurationSlice`) — and **temporal phases** on the
temporal links `[t, t + τ] × v` (`temporalPhase`). Its field strength restricts to the field
strength of the slice on the spatial plaquettes (`fieldStrength_configurationSlice`).

The integer data of a configuration on `T × Y` split in the same way: a closed integer
`2`-cochain `z` on `T × Y` is a family of closed spatial fluxes `m t = z^mag_t` and of electric
integers `nn t = z^el_t` on the spatial links with `m (t + τ) - m t = d (nn t)`
(`cocycleSliceEquiv`, the closedness of `z` on the temporal cubes,
`CubicalCochain.coboundary_temporalCell`).

## References

* [LP] *Reflection positivity for chamber QED on the infinite lattice* (paper host, `LPM1`), §5.1:
  `eq:slab-slice-curvatures`.
-/

@[expose] public section

open MeasureTheory CubicalCochain Set
open scoped ENNReal

namespace AbelianGauge

variable {T Y : Type*} [AddCommGroup T] [AddCommGroup Y] {n : ℕ} {τ : T} {e' : Fin n → Y}
  {r : ℝ} {k : ℕ}

/-! ### Slices of cochains and cocycles -/

theorem coboundary_spatialSlice {R : Type*} [CommRing R]
    (u : CubicalCell (T × Y) (Fin (n + 1)) k → R) (t : T) :
    coboundary e' k (spatialSlice t u) = spatialSlice t (coboundary (timeSteps τ e') k u) :=
  funext fun c ↦ (coboundary_spatialCell τ e' u t c).symm

variable (τ e') in
/-- **The spatial slice of a closed cochain** is closed. -/
def spatialSliceCocycle (t : T) :
    cocycles ℤ (timeSteps τ e') (k + 1) →+ cocycles ℤ e' (k + 1) where
  toFun z := ⟨spatialSlice t (z : CubicalCell (T × Y) (Fin (n + 1)) (k + 1) → ℤ), by
    rw [mem_cocycles_iff, coboundary_spatialSlice (τ := τ), mem_cocycles_iff.1 z.2]
    rfl⟩
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp]
theorem coe_spatialSliceCocycle (t : T) (z : cocycles ℤ (timeSteps τ e') (k + 1)) :
    (spatialSliceCocycle τ e' t z : CubicalCell Y (Fin n) (k + 1) → ℤ) =
      spatialSlice t (z : CubicalCell (T × Y) (Fin (n + 1)) (k + 1) → ℤ) :=
  rfl

variable (τ e' k) in
/-- The spatial slice of a representative `(A, z)` of a configuration. -/
def spatialSliceRep (t : T) :
    (CubicalCell (T × Y) (Fin (n + 1)) k → ℝ) × cocycles ℤ (timeSteps τ e') (k + 1) →+
      (CubicalCell Y (Fin n) k → ℝ) × cocycles ℤ e' (k + 1) where
  toFun p := (spatialSlice t p.1, spatialSliceCocycle τ e' t p.2)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem spatialSliceRep_integerShift (t : T) (m : CubicalCell (T × Y) (Fin (n + 1)) k → ℤ) :
    spatialSliceRep τ e' k t (integerShift (timeSteps τ e') r k m) =
      integerShift e' r k (spatialSlice t m) := by
  refine Prod.ext rfl (Subtype.ext ?_)
  change spatialSlice t (-coboundary (timeSteps τ e') k m) = -coboundary e' k (spatialSlice t m)
  rw [coboundary_spatialSlice (τ := τ)]
  rfl

variable (τ e' r k) in
/-- **The spatial slice of a configuration** at the time `t`, a configuration on `Y`. -/
def configurationSlice (t : T) :
    Configuration (timeSteps τ e') r k →+ Configuration e' r k :=
  QuotientAddGroup.map _ _ (spatialSliceRep τ e' k t) (by
    rintro _ ⟨m, rfl⟩
    exact ⟨spatialSlice t m, (spatialSliceRep_integerShift t m).symm⟩)

@[simp]
theorem configurationSlice_mk (t : T)
    (p : (CubicalCell (T × Y) (Fin (n + 1)) k → ℝ) × cocycles ℤ (timeSteps τ e') (k + 1)) :
    configurationSlice τ e' r k t (p : Configuration (timeSteps τ e') r k) =
      ((spatialSlice t p.1, spatialSliceCocycle τ e' t p.2) : Configuration e' r k) :=
  QuotientAddGroup.map_mk _ _ _ _ p

/-- **The field strength of a slice** is the slice of the field strength. -/
theorem fieldStrength_configurationSlice (t : T) (c : Configuration (timeSteps τ e') r k) :
    fieldStrength e' r k (configurationSlice τ e' r k t c) =
      spatialSlice t (fieldStrength (timeSteps τ e') r k c) := by
  induction c using QuotientAddGroup.induction_on with
  | H p =>
    rw [configurationSlice_mk, fieldStrength_mk, fieldStrength_mk,
      coboundary_spatialSlice (τ := τ)]
    rfl

/-- The phases of a slice are the slice of the phases. -/
theorem phase_configurationSlice (t : T) (c : Configuration (timeSteps τ e') r k) :
    phase e' r k (configurationSlice τ e' r k t c) =
      spatialSlice t (phase (timeSteps τ e') r k c) := by
  induction c using QuotientAddGroup.induction_on with
  | H p =>
    rw [configurationSlice_mk, phase_mk, phase_mk]
    rfl

variable (τ e' r) in
/-- **The temporal phases** of a configuration at the time `t`: its phases on the temporal links
`[t, t + τ] × v`. -/
def temporalPhase (t : T) (c : Configuration (timeSteps τ e') r 1) :
    CubicalCell Y (Fin n) 0 → AddCircle r :=
  temporalSlice t (phase (timeSteps τ e') r 1 c)

/-! ### The integer data in time slices -/

variable (τ e') in
/-- The slices `(z^mag_t, z^el_t)` of a closed integer `2`-cochain on `T × Y` satisfy
`z^mag_{t + τ} - z^mag_t = d z^el_t`. -/
def IsSliceFlux (q : (T → cocycles ℤ e' 2) × (T → CubicalCell Y (Fin n) 1 → ℤ)) : Prop :=
  ∀ t, ((q.1 (t + τ) : CubicalCell Y (Fin n) 2 → ℤ) - q.1 t) = coboundary e' 1 (q.2 t)

/-- The integer `2`-cochain on `T × Y` with given spatial and temporal slices. -/
noncomputable def glueFlux (q : (T → cocycles ℤ e' 2) × (T → CubicalCell Y (Fin n) 1 → ℤ)) :
    CubicalCell (T × Y) (Fin (n + 1)) 2 → ℤ :=
  fun c ↦ Sum.elim (fun p : T × CubicalCell Y (Fin n) 2 ↦ (q.1 p.1 : _ → ℤ) p.2)
    (fun p : T × CubicalCell Y (Fin n) 1 ↦ q.2 p.1 p.2) (cellEquiv.symm c)

omit [AddCommGroup T] in
@[simp]
theorem spatialSlice_glueFlux (q : (T → cocycles ℤ e' 2) × (T → CubicalCell Y (Fin n) 1 → ℤ))
    (t : T) : spatialSlice t (glueFlux q) = q.1 t := by
  funext c
  simp only [spatialSlice, glueFlux, ← cellEquiv_inl, Equiv.symm_apply_apply, Sum.elim_inl]

omit [AddCommGroup T] in
@[simp]
theorem temporalSlice_glueFlux (q : (T → cocycles ℤ e' 2) × (T → CubicalCell Y (Fin n) 1 → ℤ))
    (t : T) : temporalSlice t (glueFlux q) = q.2 t := by
  funext c
  simp only [temporalSlice, glueFlux, ← cellEquiv_inr, Equiv.symm_apply_apply, Sum.elim_inr]

theorem coboundary_glueFlux_eq_zero_iff
    (q : (T → cocycles ℤ e' 2) × (T → CubicalCell Y (Fin n) 1 → ℤ)) :
    coboundary (timeSteps τ e') 2 (glueFlux q) = 0 ↔ IsSliceFlux τ e' q := by
  constructor
  · intro h t
    funext c
    have := congrFun h (temporalCell t c)
    rw [coboundary_temporalCell, spatialSlice_glueFlux, spatialSlice_glueFlux,
      temporalSlice_glueFlux, Pi.zero_apply, sub_eq_zero] at this
    exact this
  · intro h
    funext c
    obtain ⟨⟨t, c'⟩ | ⟨t, c'⟩, rfl⟩ := cellEquiv.surjective c
    · rw [cellEquiv_inl, coboundary_spatialCell, spatialSlice_glueFlux, Pi.zero_apply]
      exact congrFun (mem_cocycles_iff.1 (q.1 t).2) c'
    · rw [cellEquiv_inr, coboundary_temporalCell, spatialSlice_glueFlux, spatialSlice_glueFlux,
        temporalSlice_glueFlux, Pi.zero_apply, sub_eq_zero]
      exact congrFun (h t) c'

theorem glueFlux_spatialSlice_temporalSlice (z : CubicalCell (T × Y) (Fin (n + 1)) 2 → ℤ)
    (hz : coboundary (timeSteps τ e') 2 z = 0) :
    glueFlux (fun t ↦ spatialSliceCocycle τ e' t ⟨z, mem_cocycles_iff.2 hz⟩,
      fun t ↦ temporalSlice t z) = z := by
  funext c
  obtain ⟨⟨t, c'⟩ | ⟨t, c'⟩, rfl⟩ := cellEquiv.surjective c
  · simp only [glueFlux, Equiv.symm_apply_apply, Sum.elim_inl, coe_spatialSliceCocycle]
    rfl
  · simp only [glueFlux, Equiv.symm_apply_apply, Sum.elim_inr]
    rfl

variable (τ e') in
/-- **The integer fluxes in time slices**: a closed integer `2`-cochain on `T × Y` is the same as
closed spatial fluxes `z^mag_t` and electric integers `z^el_t` with
`z^mag_{t + τ} - z^mag_t = d z^el_t`. -/
noncomputable def cocycleSliceEquiv :
    cocycles ℤ (timeSteps τ e') 2 ≃
      {q : (T → cocycles ℤ e' 2) × (T → CubicalCell Y (Fin n) 1 → ℤ) // IsSliceFlux τ e' q} where
  toFun z := ⟨(fun t ↦ spatialSliceCocycle τ e' t z, fun t ↦ temporalSlice t
      (z : CubicalCell (T × Y) (Fin (n + 1)) 2 → ℤ)), by
    rw [← coboundary_glueFlux_eq_zero_iff, glueFlux_spatialSlice_temporalSlice _
      (mem_cocycles_iff.1 z.2)]
    exact mem_cocycles_iff.1 z.2⟩
  invFun q := ⟨glueFlux q.1, mem_cocycles_iff.2 ((coboundary_glueFlux_eq_zero_iff _).2 q.2)⟩
  left_inv z := Subtype.ext (glueFlux_spatialSlice_temporalSlice _ (mem_cocycles_iff.1 z.2))
  right_inv q := by
    obtain ⟨⟨m, nn⟩, hq⟩ := q
    refine Subtype.ext (Prod.ext (funext fun t ↦ Subtype.ext ?_) (funext fun t ↦ ?_))
    · exact spatialSlice_glueFlux (m, nn) t
    · exact temporalSlice_glueFlux (m, nn) t

/-! ### The configuration measure in time slices -/

/-- **Currying a product of copies of a finite measure**: under `ν^{J × ι}` the rows
`i ↦ x (j, i)` are independent with law `ν^ι` (the probability case is
`MeasureTheory.map_curry_pi`). -/
theorem map_curry_pi_of_isFiniteMeasure {E : Type*} [MeasurableSpace E] (J ι : Type*) [Fintype J]
    [Fintype ι] (ν : Measure E) [IsFiniteMeasure ν] :
    (Measure.pi fun _ : J × ι ↦ ν).map (fun x j i ↦ x (j, i))
      = Measure.pi fun _ : J ↦ Measure.pi fun _ : ι ↦ ν := by
  classical
  have hmeas : Measurable fun x : J × ι → E ↦ fun j i ↦ x (j, i) :=
    Measurable.of_eval fun j ↦ Measurable.of_eval fun i ↦ measurable_pi_apply (j, i)
  set C : Set (Set (ι → E)) :=
    Set.pi univ '' Set.pi univ fun _ : ι ↦ {s : Set E | MeasurableSet s} with hC
  have huniv : (univ : Set (ι → E)) ∈ C :=
    ⟨fun _ ↦ univ, fun i _ ↦ MeasurableSet.univ, Set.pi_univ _⟩
  have hspan : (Measure.pi fun _ : ι ↦ ν).FiniteSpanningSetsIn C :=
    { set := fun _ ↦ univ
      set_mem := fun _ ↦ huniv
      finite := fun _ ↦ measure_lt_top _ _
      spanning := Set.iUnion_const _ }
  refine (Measure.pi_eq_generateFrom (C := fun _ : J ↦ C) (fun _ ↦ _root_.generateFrom_pi)
    (fun _ ↦ _root_.isPiSystem_pi) (fun _ ↦ hspan) fun S hS ↦ ?_).symm
  choose B hB hSB using hS
  have hBmeas : ∀ j i, MeasurableSet (B j i) := fun j i ↦ hB j i (mem_univ i)
  have hpre : (fun x : J × ι → E ↦ fun j i ↦ x (j, i)) ⁻¹' (univ.pi S)
      = univ.pi fun p : J × ι ↦ B p.1 p.2 := by
    ext x
    simp only [mem_preimage, mem_univ_pi, Prod.forall]
    constructor
    · intro h j i
      have hj := h j
      rw [← hSB j, mem_univ_pi] at hj
      exact hj i
    · intro h j
      rw [← hSB j, mem_univ_pi]
      exact fun i ↦ h j i
  rw [Measure.map_apply hmeas
      (MeasurableSet.univ_pi fun j ↦ hSB j ▸ MeasurableSet.univ_pi (hBmeas j)),
    hpre, Measure.pi_pi, Fintype.prod_prod_type]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [← hSB j, Measure.pi_pi]

theorem measurePreserving_curry_pi {E : Type*} [MeasurableSpace E] (J ι : Type*) [Fintype J]
    [Fintype ι] (ν : Measure E) [IsFiniteMeasure ν] :
    MeasurePreserving (MeasurableEquiv.curry J ι E) (Measure.pi fun _ : J × ι ↦ ν)
      (Measure.pi fun _ : J ↦ Measure.pi fun _ : ι ↦ ν) :=
  ⟨(MeasurableEquiv.curry J ι E).measurable, map_curry_pi_of_isFiniteMeasure J ι ν⟩

variable (r) in
/-- Lebesgue measure on `[0, r)`. -/
noncomputable abbrev boxMeasure₁ : Measure ℝ := volume.restrict (Ico 0 r)

/-- **The real cochains of `T × Y` in time slices**: a real `1`-cochain is its spatial slices on
`T × Y¹` and its temporal slices on `T × Y⁰`. -/
noncomputable def realSliceEquiv :
    (CubicalCell (T × Y) (Fin (n + 1)) 1 → ℝ) ≃ᵐ
      (T × CubicalCell Y (Fin n) 1 → ℝ) × (T × CubicalCell Y (Fin n) 0 → ℝ) :=
  (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) cellEquiv).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi fun _ ↦ ℝ)

omit [AddCommGroup T] [AddCommGroup Y] in
theorem realSliceEquiv_symm_apply_spatialCell
    (p : (T × CubicalCell Y (Fin n) 1 → ℝ) × (T × CubicalCell Y (Fin n) 0 → ℝ)) (t : T)
    (c : CubicalCell Y (Fin n) 1) :
    (realSliceEquiv (T := T) (Y := Y) (n := n)).symm p (spatialCell t c) = p.1 (t, c) := by
  change (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) cellEquiv)
    ((MeasurableEquiv.sumPiEquivProdPi fun _ ↦ ℝ).symm p) (cellEquiv (.inl (t, c))) = _
  rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  rfl

omit [AddCommGroup T] [AddCommGroup Y] in
theorem realSliceEquiv_symm_apply_temporalCell
    (p : (T × CubicalCell Y (Fin n) 1 → ℝ) × (T × CubicalCell Y (Fin n) 0 → ℝ)) (t : T)
    (c : CubicalCell Y (Fin n) 0) :
    (realSliceEquiv (T := T) (Y := Y) (n := n)).symm p (temporalCell t c) = p.2 (t, c) := by
  change (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) cellEquiv)
    ((MeasurableEquiv.sumPiEquivProdPi fun _ ↦ ℝ).symm p) (cellEquiv (.inr (t, c))) = _
  rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  rfl

omit [AddCommGroup T] [AddCommGroup Y] in
theorem measurePreserving_realSliceEquiv [Fintype T] [Fintype Y] (ν : Measure ℝ)
    [SigmaFinite ν] :
    MeasurePreserving (realSliceEquiv (T := T) (Y := Y) (n := n)) (Measure.pi fun _ ↦ ν)
      ((Measure.pi fun _ ↦ ν).prod (Measure.pi fun _ ↦ ν)) :=
  (measurePreserving_piCongrLeft (fun _ ↦ ν) cellEquiv).symm.trans
    (measurePreserving_sumPiEquivProdPi fun _ ↦ ν)

/-- **The configuration integral in time slices** ([LP] §5.1): a configuration on `T × Y` is a
real `1`-cochain in `[0, r)` on every link, cut into spatial and temporal slices, and closed
integer fluxes, cut into closed spatial fluxes `z^mag_t` and electric integers `z^el_t` with
`z^mag_{t + τ} - z^mag_t = d z^el_t`:

`∫ Φ = ∑_{(z^mag, z^el) slice fluxes} ∫_{[0, r)^{T × Y¹}} ∫_{[0, r)^{T × Y⁰}} Φ`. -/
theorem lintegral_eq_tsum_isSliceFlux [Fintype T] [Fintype Y]
    {Φ : Configuration (timeSteps τ e') r 1 → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ c, Φ c = ∑' q : (T → cocycles ℤ e' 2) × (T → CubicalCell Y (Fin n) 1 → ℤ),
      {q | IsSliceFlux τ e' q}.indicator (fun q ↦
        ∫⁻ p, Φ (mkU (timeSteps τ e') r 1
          ((realSliceEquiv (T := T) (Y := Y) (n := n)).symm p, glueFlux q))
          ∂((Measure.pi fun _ ↦ boxMeasure₁ r).prod (Measure.pi fun _ ↦ boxMeasure₁ r))) q := by
  classical
  rw [lintegral_eq_tsum hΦ]
  -- the box integral in time slices
  have hbox : ∀ z : cocycles ℤ (timeSteps τ e') (1 + 1),
      ∫⁻ (A : CubicalCell (T × Y) (Fin (n + 1)) 1 → ℝ) in univ.pi fun _ ↦ Ico 0 r,
        Φ ((A, z) : Configuration (timeSteps τ e') r 1) =
      ∫⁻ p, Φ (mkU (timeSteps τ e') r 1 ((realSliceEquiv (T := T) (Y := Y) (n := n)).symm p,
          (z : CubicalCell (T × Y) (Fin (n + 1)) 2 → ℤ)))
          ∂((Measure.pi fun _ ↦ boxMeasure₁ r).prod (Measure.pi fun _ ↦ boxMeasure₁ r)) := by
    intro z
    rw [volume_pi, Measure.restrict_pi_pi]
    have hmp :=
      measurePreserving_realSliceEquiv (T := T) (Y := Y) (n := n) (boxMeasure₁ r)
    rw [← hmp.symm.lintegral_comp_emb
      (realSliceEquiv (T := T) (Y := Y) (n := n)).symm.measurableEmbedding]
    simp only [mkU_coe]
  simp only [hbox]
  -- the fluxes in time slices
  rw [← (cocycleSliceEquiv τ e').symm.tsum_eq]
  rw [← tsum_subtype (s := {q | IsSliceFlux τ e' q})]
  rfl

/-- **The configuration integral in time slices**, for integrable functions. -/
theorem integral_eq_tsum_isSliceFlux [Fintype T] [Fintype Y] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {Φ : Configuration (timeSteps τ e') r 1 → E}
    (hΦ : Integrable Φ) :
    ∫ c, Φ c = ∑' q : (T → cocycles ℤ e' 2) × (T → CubicalCell Y (Fin n) 1 → ℤ),
      {q | IsSliceFlux τ e' q}.indicator (fun q ↦
        ∫ p, Φ (mkU (timeSteps τ e') r 1
          ((realSliceEquiv (T := T) (Y := Y) (n := n)).symm p, glueFlux q))
          ∂((Measure.pi fun _ ↦ boxMeasure₁ r).prod (Measure.pi fun _ ↦ boxMeasure₁ r))) q := by
  classical
  rw [integral_eq_tsum hΦ]
  have hbox : ∀ z : cocycles ℤ (timeSteps τ e') (1 + 1),
      ∫ (A : CubicalCell (T × Y) (Fin (n + 1)) 1 → ℝ) in univ.pi fun _ ↦ Ico 0 r,
        Φ ((A, z) : Configuration (timeSteps τ e') r 1) =
      ∫ p, Φ (mkU (timeSteps τ e') r 1 ((realSliceEquiv (T := T) (Y := Y) (n := n)).symm p,
          (z : CubicalCell (T × Y) (Fin (n + 1)) 2 → ℤ)))
          ∂((Measure.pi fun _ ↦ boxMeasure₁ r).prod (Measure.pi fun _ ↦ boxMeasure₁ r)) := by
    intro z
    rw [volume_pi, Measure.restrict_pi_pi]
    have hmp :=
      measurePreserving_realSliceEquiv (T := T) (Y := Y) (n := n) (boxMeasure₁ r)
    rw [← hmp.symm.integral_comp
      (realSliceEquiv (T := T) (Y := Y) (n := n)).symm.measurableEmbedding]
    simp only [mkU_coe]
  simp only [hbox]
  rw [← (cocycleSliceEquiv τ e').symm.tsum_eq]
  rw [← tsum_subtype (s := {q | IsSliceFlux τ e' q})]
  rfl

/-! ### The assembled configuration -/

omit [AddCommGroup T] [AddCommGroup Y] in
theorem spatialSlice_realSliceEquiv_symm
    (p : (T × CubicalCell Y (Fin n) 1 → ℝ) × (T × CubicalCell Y (Fin n) 0 → ℝ)) (t : T) :
    spatialSlice t ((realSliceEquiv (T := T) (Y := Y) (n := n)).symm p) = fun c ↦ p.1 (t, c) :=
  funext fun c ↦ realSliceEquiv_symm_apply_spatialCell p t c

omit [AddCommGroup T] [AddCommGroup Y] in
theorem temporalSlice_realSliceEquiv_symm
    (p : (T × CubicalCell Y (Fin n) 1 → ℝ) × (T × CubicalCell Y (Fin n) 0 → ℝ)) (t : T) :
    temporalSlice t ((realSliceEquiv (T := T) (Y := Y) (n := n)).symm p) = fun c ↦ p.2 (t, c) :=
  funext fun c ↦ realSliceEquiv_symm_apply_temporalCell p t c

theorem mkU_glueFlux_eq [Fintype T] [Fintype Y]
    {q : (T → cocycles ℤ e' 2) × (T → CubicalCell Y (Fin n) 1 → ℤ)}
    (hq : IsSliceFlux τ e' q) (A : CubicalCell (T × Y) (Fin (n + 1)) 1 → ℝ) :
    mkU (timeSteps τ e') r 1 (A, glueFlux q) =
      ((A, (⟨glueFlux q, mem_cocycles_iff.2 ((coboundary_glueFlux_eq_zero_iff q).2 hq)⟩ :
        cocycles ℤ (timeSteps τ e') (1 + 1))) : Configuration (timeSteps τ e') r 1) := by
  unfold mkU
  rw [dite_eq_left ((coboundary_glueFlux_eq_zero_iff q).2 hq)]

/-- **The spatial slices of the assembled configuration** are `[A_t, z^mag_t]`. -/
theorem configurationSlice_mkU_glueFlux [Fintype T] [Fintype Y]
    {q : (T → cocycles ℤ e' 2) × (T → CubicalCell Y (Fin n) 1 → ℤ)} (hq : IsSliceFlux τ e' q)
    (p : (T × CubicalCell Y (Fin n) 1 → ℝ) × (T × CubicalCell Y (Fin n) 0 → ℝ)) (t : T) :
    configurationSlice τ e' r 1 t (mkU (timeSteps τ e') r 1
      ((realSliceEquiv (T := T) (Y := Y) (n := n)).symm p, glueFlux q)) =
      (((fun c ↦ p.1 (t, c)), q.1 t) : Configuration e' r 1) := by
  rw [mkU_glueFlux_eq hq, configurationSlice_mk, spatialSlice_realSliceEquiv_symm]
  congr 2
  exact Subtype.ext (spatialSlice_glueFlux q t)

/-- **The temporal phases of the assembled configuration** are the classes of `a_t`. -/
theorem temporalPhase_mkU_glueFlux [Fintype T] [Fintype Y]
    {q : (T → cocycles ℤ e' 2) × (T → CubicalCell Y (Fin n) 1 → ℤ)} (hq : IsSliceFlux τ e' q)
    (p : (T × CubicalCell Y (Fin n) 1 → ℝ) × (T × CubicalCell Y (Fin n) 0 → ℝ)) (t : T) :
    temporalPhase τ e' r t (mkU (timeSteps τ e') r 1
      ((realSliceEquiv (T := T) (Y := Y) (n := n)).symm p, glueFlux q)) =
      fun c ↦ ((p.2 (t, c) : ℝ) : AddCircle r) := by
  rw [mkU_glueFlux_eq hq, temporalPhase, phase_mk]
  funext c
  exact congrArg _ (realSliceEquiv_symm_apply_temporalCell p t c)

/-- **The magnetic field strength of the assembled configuration** at the time `t` is the field
strength of the slice `[A_t, z^mag_t]`. -/
theorem spatialSlice_fieldStrength_mkU_glueFlux [Fintype T] [Fintype Y]
    {q : (T → cocycles ℤ e' 2) × (T → CubicalCell Y (Fin n) 1 → ℤ)} (hq : IsSliceFlux τ e' q)
    (p : (T × CubicalCell Y (Fin n) 1 → ℝ) × (T × CubicalCell Y (Fin n) 0 → ℝ)) (t : T) :
    spatialSlice t (fieldStrength (timeSteps τ e') r 1 (mkU (timeSteps τ e') r 1
      ((realSliceEquiv (T := T) (Y := Y) (n := n)).symm p, glueFlux q))) =
      fieldStrength e' r 1 (((fun c ↦ p.1 (t, c)), q.1 t) : Configuration e' r 1) := by
  rw [← fieldStrength_configurationSlice, configurationSlice_mkU_glueFlux hq]

/-- **The electric field strength of the assembled configuration** at the time `t`:
`F^el_t = A_{t + τ} - A_t - d a_t + r z^el_t`. -/
theorem temporalSlice_fieldStrength_mkU_glueFlux [Fintype T] [Fintype Y]
    {q : (T → cocycles ℤ e' 2) × (T → CubicalCell Y (Fin n) 1 → ℤ)} (hq : IsSliceFlux τ e' q)
    (p : (T × CubicalCell Y (Fin n) 1 → ℝ) × (T × CubicalCell Y (Fin n) 0 → ℝ)) (t : T) :
    temporalSlice t (fieldStrength (timeSteps τ e') r 1 (mkU (timeSteps τ e') r 1
      ((realSliceEquiv (T := T) (Y := Y) (n := n)).symm p, glueFlux q))) =
      fun b ↦ p.1 (t + τ, b) - p.1 (t, b) - coboundary e' 0 (fun c ↦ p.2 (t, c)) b +
        r * q.2 t b := by
  rw [mkU_glueFlux_eq hq, fieldStrength_mk]
  funext b
  change coboundary (timeSteps τ e') 1 ((realSliceEquiv (T := T) (Y := Y) (n := n)).symm p)
      (temporalCell t b) + r * (glueFlux q (temporalCell t b) : ℝ) = _
  rw [coboundary_temporalCell, spatialSlice_realSliceEquiv_symm, spatialSlice_realSliceEquiv_symm,
    temporalSlice_realSliceEquiv_symm]
  have h := congrFun (temporalSlice_glueFlux q t) b
  simp only [temporalSlice] at h
  rw [h]

omit [AddCommGroup T] [AddCommGroup Y] in
/-- A sum over the plaquettes of `T × Y` in time slices. -/
theorem sum_plaquette_eq [Fintype T] [Fintype Y] {M : Type*} [AddCommMonoid M]
    (f : CubicalCell (T × Y) (Fin (n + 1)) 2 → M) :
    ∑ σ, f σ = ∑ t, (∑ σ, f (spatialCell t σ) + ∑ b, f (temporalCell t b)) := by
  rw [← (cellEquiv (T := T) (Y := Y) (n := n) (k := 1)).sum_comp, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  rfl

end AbelianGauge
