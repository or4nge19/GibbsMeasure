/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SlicePath
public import GibbsMeasure.Mathlib.MeasureTheory.Constructions.PiSigma

/-!
# The configuration integral over the paths with electric integers

A configuration of an abelian lattice gauge field on `T × Y` is, time by time, a slice
configuration `s_t` of the spatial torus `Y`, temporal potentials `a_t ∈ [0, r)^{Y⁰}` and electric
integers `k_t` on the spatial links, subject to the closedness of the integer flux on the cubes
`[t, t + τ] × σ`: `z_{t + τ} - z_t = d k_t` (`IsStep`, with the box representatives `(A_t, z_t)`
of the slices). Its electric field strength at the time `t` is
`F^el_t = A_{t + τ} - A_t - d a_t + r k_t` (`stepField`).

The **path variables** of a time are `(s_t, a_t, k_t)`, with the measure `timeMeasure`: the
configuration measure of the slice, Lebesgue measure on `[0, r)^{Y⁰}` and counting measure on the
electric integers. The configuration integral is the integral over the closed paths
(`lintegral_eq_setLIntegral_closedPath`, [LP] §5.1):

`∫ Ψ(s, [a], F^el) = ∫_{closed paths} Ψ(s, [a], F^el)`,

for every function `Ψ` of the slices, the temporal phases and the electric fields **jointly**:
the electric integers are path variables, and summing them at fixed slices and potentials is the
fibre sum of the electric factors (`tsum_isStep_eq_fibreDensity`). For product integrands
`Ψ(s, θ) ∏ₜ hₜ(F^el_t)` this is `lintegral_eq_lintegral_slicePath`; the joint form is the one of
a slab integrand, which depends on all the electric fields of its slab at once.

## Main results

* `stepField`, `IsStep`, `tsum_isStep_eq_fibreDensity`: the electric fields of a step, and the
  sum over the electric integers of a step as the fibre density.
* `sliceData`, `pathData`, `IsClosedPath`, `timeMeasure`: the slice data of a configuration and
  of a path, and the measure of the path variables.
* `lintegral_eq_setLIntegral_closedPath`: the configuration integral as the integral over the
  closed paths, for measurable `Ψ ≥ 0`; `map_sliceData_eq`: the identity of measures;
  `integral_eq_setIntegral_closedPath`: for every measurable `Ψ` with values in a Banach space.
* **Slabs of different heights**: the times cut into slabs `j` of `L j + 1` steps,
  `e : (Σ j, Fin (L j + 1)) ≃ T` (`slabTimeSigma`, `restrictSlabSigma`; equal heights are
  `slabTime`, `restrictSlab`, `slabTimeSigma_sigmaEquivProd`), and the configuration integral
  grouped by slabs (`lintegral_eq_lintegral_slabsDataSigma`, `integral_eq_integral_slabsDataSigma`):
  the integral over the closed families of slabs, each slab with its lower mirror and interior
  variables (`slabAssembleSigmaEquiv`, measure preserving).

## References

* [LP] *Infinite-lattice reflection positivity for lattice QED in three dimensions* (paper host,
  `LPM1`), §4 `eq:slab-kernel` (the interior variables of a slab), §5.1 (the unfolded path
  variables).
-/

@[expose] public section

open MeasureTheory CubicalCochain CubicalCell Set
open scoped ENNReal

namespace AbelianGauge

/-! ### The steps between slices -/

section Step

variable {Y : Type*} [AddCommGroup Y] [Fintype Y] {n : ℕ} {e' : Fin n → Y} {r : ℝ}

variable (e' r) in
/-- **The electric field of a step** from the slice `s` to the slice `s'`, with the temporal
potentials `a` and the electric integers `k`: `A' - A - d a + r k`, `(A, z)` and `(A', z')` the box
representatives of `s` and `s'` (`boxRep`). -/
noncomputable def stepField (s s' : Configuration e' r 1) (a : CubicalCell Y (Fin n) 0 → ℝ)
    (k : CubicalCell Y (Fin n) 1 → ℤ) : CubicalCell Y (Fin n) 1 → ℝ :=
  fun b ↦ (boxRep e' r 1 s').1 b - (boxRep e' r 1 s).1 b - coboundary e' 0 a b + r * k b

variable (e' r) in
/-- **A closed step**: the electric integers `k` of a step from `s` to `s'` have `d k = z' - z`,
the closedness of the integer flux on the cubes of the step. -/
def IsStep (s s' : Configuration e' r 1) (k : CubicalCell Y (Fin n) 1 → ℤ) : Prop :=
  ((boxRep e' r 1 s').2 : CubicalCell Y (Fin n) (1 + 1) → ℤ) - (boxRep e' r 1 s).2 =
    coboundary e' 1 k

/-- **The electric integers of a step sum to the fibre density**:
`∑_{k closed} h(A' - A - d a + r k) = h^♯(s' - s - [d a, 0])`. -/
theorem tsum_isStep_eq_fibreDensity (hr : r ≠ 0) (h : (CubicalCell Y (Fin n) 1 → ℝ) → ℝ≥0∞)
    (s s' : Configuration e' r 1) (a : CubicalCell Y (Fin n) 0 → ℝ) :
    ∑' k, (open Classical in if IsStep e' r s s' k then h (stepField e' r s s' a k) else 0) =
      fibreDensity e' r 1 h (s' - s - realShift e' r 1 (coboundary e' 0 a)) := by
  classical
  have hrep : s' - s - realShift e' r 1 (coboundary e' 0 a) =
      ((fun b ↦ (boxRep e' r 1 s').1 b - (boxRep e' r 1 s).1 b - coboundary e' 0 a b,
        (boxRep e' r 1 s').2 - (boxRep e' r 1 s).2) : Configuration e' r 1) := by
    conv_lhs => rw [← mk_boxRep s', ← mk_boxRep s]
    rw [realShift_apply, ← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_sub]
    congr 1
    refine Prod.ext ?_ ?_
    · funext b
      simp
    · simp
  rw [hrep, fibreDensity_mk hr]
  refine tsum_congr fun k ↦ ?_
  by_cases hk : IsStep e' r s s' k
  · rw [ite_eq_left hk, ite_eq_left (by simpa only [IsStep, AddSubgroupClass.coe_sub] using hk)]
    rfl
  · rw [ite_eq_right hk, ite_eq_right (by simpa only [IsStep, AddSubgroupClass.coe_sub] using hk)]

omit [Fintype Y] in
theorem measurable_stepField [Finite Y] (hr : r ≠ 0) :
    Measurable fun q : (Configuration e' r 1 × Configuration e' r 1) ×
        ((CubicalCell Y (Fin n) 0 → ℝ) × (CubicalCell Y (Fin n) 1 → ℤ)) ↦
      stepField e' r q.1.1 q.1.2 q.2.1 q.2.2 := by
  have hb := measurable_boxRep (e := e') (k := 1) hr
  have hcob : Measurable (coboundary (R := ℝ) e' 0) :=
    (coboundaryₗ ℝ (R := ℝ) e' 0).continuous_of_finiteDimensional.measurable
  refine Measurable.of_eval fun b ↦ ?_
  have h1 : Measurable fun q : (Configuration e' r 1 × Configuration e' r 1) ×
      ((CubicalCell Y (Fin n) 0 → ℝ) × (CubicalCell Y (Fin n) 1 → ℤ)) ↦
        (boxRep e' r 1 q.1.2).1 b :=
    (measurable_pi_apply b).comp (measurable_fst.comp (hb.comp measurable_fst.snd))
  have h2 : Measurable fun q : (Configuration e' r 1 × Configuration e' r 1) ×
      ((CubicalCell Y (Fin n) 0 → ℝ) × (CubicalCell Y (Fin n) 1 → ℤ)) ↦
        (boxRep e' r 1 q.1.1).1 b :=
    (measurable_pi_apply b).comp (measurable_fst.comp (hb.comp measurable_fst.fst))
  have h3 : Measurable fun q : (Configuration e' r 1 × Configuration e' r 1) ×
      ((CubicalCell Y (Fin n) 0 → ℝ) × (CubicalCell Y (Fin n) 1 → ℤ)) ↦
        coboundary e' 0 q.2.1 b :=
    (measurable_pi_apply b).comp (hcob.comp measurable_snd.fst)
  have h4 : Measurable fun q : (Configuration e' r 1 × Configuration e' r 1) ×
      ((CubicalCell Y (Fin n) 0 → ℝ) × (CubicalCell Y (Fin n) 1 → ℤ)) ↦ (q.2.2 b : ℝ) :=
    (measurable_of_countable fun k : CubicalCell Y (Fin n) 1 → ℤ ↦ (k b : ℝ)).comp
      measurable_snd.snd
  exact ((h1.sub h2).sub h3).add (measurable_const.mul h4)

omit [Fintype Y] in
theorem measurableSet_isStep [Finite Y] (hr : r ≠ 0) :
    MeasurableSet {q : (Configuration e' r 1 × Configuration e' r 1) ×
        (CubicalCell Y (Fin n) 1 → ℤ) | IsStep e' r q.1.1 q.1.2 q.2} := by
  have hb := measurable_boxRep (e := e') (k := 1) hr
  have hz : Measurable fun s : Configuration e' r 1 ↦
      ((boxRep e' r 1 s).2 : CubicalCell Y (Fin n) (1 + 1) → ℤ) :=
    measurable_subtype_coe.comp (measurable_snd.comp hb)
  exact measurableSet_eq_fun ((hz.comp measurable_fst.snd).sub (hz.comp measurable_fst.fst))
    ((measurable_of_countable _).comp measurable_snd)

end Step

/-! ### The path variables -/

section Path

variable {T Y : Type*} [AddCommGroup T] [AddCommGroup Y] {n : ℕ} {τ : T} {e' : Fin n → Y}
  {r : ℝ}

variable (e' r) in
/-- **The path variables of one time**: the slice configuration `s_t`, the temporal potentials
`a_t` and the electric integers `k_t`. -/
abbrev TimeVar :=
  Configuration e' r 1 × ((CubicalCell Y (Fin n) 0 → ℝ) × (CubicalCell Y (Fin n) 1 → ℤ))

variable (T e' r) in
/-- **The slice data**: slices, temporal phases and electric field strengths at every time. -/
abbrev SliceData :=
  (T → Configuration e' r 1) × (T → CubicalCell Y (Fin n) 0 → AddCircle r) ×
    (T → CubicalCell Y (Fin n) 1 → ℝ)

variable (e' r) in
/-- **The measure of the path variables of one time**: the configuration measure of the slice,
Lebesgue measure on `[0, r)^{Y⁰}` and counting measure on the electric integers. -/
noncomputable abbrev timeMeasure [Fintype Y] : Measure (TimeVar e' r) :=
  volume.prod ((Measure.pi fun _ ↦ boxMeasure₁ r).prod Measure.count)

variable (τ e' r) in
/-- **The slice data of a configuration**: its slices, temporal phases and electric field
strengths. -/
noncomputable def sliceData (c : Configuration (timeSteps τ e') r 1) : SliceData T e' r :=
  (fun t ↦ configurationSlice τ e' r 1 t c, fun t ↦ temporalPhase τ e' r t c,
    fun t ↦ temporalSlice t (fieldStrength (timeSteps τ e') r 1 c))

variable (τ e' r) in
/-- **A closed path**: every step is closed (`IsStep`). -/
def IsClosedPath (p : T → TimeVar e' r) : Prop :=
  ∀ t, IsStep e' r (p t).1 (p (t + τ)).1 (p t).2.2

variable (τ e' r) in
/-- **The slice data of a path**: the slices, the phases of the temporal potentials, and the
electric fields of the steps (`stepField`). -/
noncomputable def pathData (p : T → TimeVar e' r) : SliceData T e' r :=
  (fun t ↦ (p t).1, fun t v ↦ ((p t).2.1 v : AddCircle r),
    fun t ↦ stepField e' r (p t).1 (p (t + τ)).1 (p t).2.1 (p t).2.2)

theorem measurable_sliceData [Finite T] [Finite Y] : Measurable (sliceData (T := T) τ e' r) :=
  (Measurable.of_eval fun t ↦ measurable_configurationSlice t).prodMk
    ((Measurable.of_eval fun t ↦ measurable_temporalPhase t).prodMk
      (Measurable.of_eval fun t ↦ measurable_temporalSlice_fieldStrength t))

theorem measurable_pathData [Finite Y] (hr : r ≠ 0) : Measurable (pathData (T := T) τ e' r) := by
  refine (Measurable.of_eval fun t ↦ (measurable_pi_apply t).fst).prodMk
    ((Measurable.of_eval fun t ↦ Measurable.of_eval fun v ↦ AddCircle.measurable_mk'.comp
      ((measurable_pi_apply v).comp (measurable_pi_apply t).snd.fst)).prodMk
      (Measurable.of_eval fun t ↦ ?_))
  exact (measurable_stepField (e' := e') hr).comp
    (f := fun p : T → TimeVar e' r ↦ (((p t).1, (p (t + τ)).1), (p t).2)) (by fun_prop)

theorem measurableSet_isClosedPath [Finite T] [Finite Y] (hr : r ≠ 0) :
    MeasurableSet {p : T → TimeVar e' r | IsClosedPath τ e' r p} := by
  simp only [IsClosedPath, ofPred_forall]
  exact MeasurableSet.iInter fun t ↦ (measurableSet_isStep (e' := e') hr).preimage
    (f := fun p : T → TimeVar e' r ↦ (((p t).1, (p (t + τ)).1), (p t).2.2)) (by fun_prop)

end Path

/-! ### The configuration integral over the closed paths -/

section Integral

variable {T Y : Type*} [AddCommGroup T] [AddCommGroup Y] [Fintype T] [Fintype Y] {n : ℕ}
  {τ : T} {e' : Fin n → Y} {r : ℝ}

omit [AddCommGroup T] in
/-- The path integral in coordinates: slices, potentials, and a sum over the electric integers. -/
theorem lintegral_pi_timeMeasure (hr : 0 < r) {G : (T → TimeVar e' r) → ℝ≥0∞}
    (hG : Measurable G) :
    ∫⁻ p, G p ∂(Measure.pi fun _ : T ↦ timeMeasure e' r) =
      ∫⁻ s, ∫⁻ a, ∑' k : T → CubicalCell Y (Fin n) 1 → ℤ, G (fun t ↦ (s t, (a t, k t)))
        ∂(Measure.pi fun _ : T ↦ Measure.pi fun _ ↦ boxMeasure₁ r)
        ∂(Measure.pi fun _ : T ↦ (volume : Measure (Configuration e' r 1))) := by
  have hσ := sigmaFinite_volume_configuration (e := e') (k := 1) hr
  set e₁ := MeasurableEquiv.arrowProdEquivProdArrow (Configuration e' r 1)
    ((CubicalCell Y (Fin n) 0 → ℝ) × (CubicalCell Y (Fin n) 1 → ℤ)) T
  set e₂ := MeasurableEquiv.arrowProdEquivProdArrow (CubicalCell Y (Fin n) 0 → ℝ)
    (CubicalCell Y (Fin n) 1 → ℤ) T
  have h₁ := measurePreserving_arrowProdEquivProdArrow (Configuration e' r 1)
    ((CubicalCell Y (Fin n) 0 → ℝ) × (CubicalCell Y (Fin n) 1 → ℤ)) T (fun _ ↦ volume)
    (fun _ ↦ (Measure.pi fun _ ↦ boxMeasure₁ r).prod Measure.count)
  have h₂ := measurePreserving_arrowProdEquivProdArrow (CubicalCell Y (Fin n) 0 → ℝ)
    (CubicalCell Y (Fin n) 1 → ℤ) T (fun _ ↦ Measure.pi fun _ ↦ boxMeasure₁ r)
    (fun _ ↦ Measure.count)
  rw [Measure.pi_count] at h₂
  rw [← h₁.symm.lintegral_comp_emb e₁.symm.measurableEmbedding,
    lintegral_prod (fun q ↦ G (e₁.symm q)) (hG.comp e₁.symm.measurable).aemeasurable]
  refine lintegral_congr fun s ↦ ?_
  rw [← h₂.symm.lintegral_comp_emb e₂.symm.measurableEmbedding,
    lintegral_prod (fun q ↦ G (e₁.symm (s, e₂.symm q)))
      (hG.comp (e₁.symm.measurable.comp (measurable_const.prodMk e₂.symm.measurable))).aemeasurable]
  refine lintegral_congr fun a ↦ ?_
  rw [lintegral_count]
  rfl

/-- **The configuration integral as the integral over the closed paths** ([LP] §5.1): for every
measurable `Ψ ≥ 0` of the slices, the temporal phases and the electric fields,
`∫ Ψ(sliceData c) dc = ∫_{closed paths} Ψ(pathData p) dp`, the path variables `(s_t, a_t, k_t)` with
`timeMeasure`. -/
theorem lintegral_eq_setLIntegral_closedPath (hr : 0 < r) {Ψ : SliceData T e' r → ℝ≥0∞}
    (hΨ : Measurable Ψ) :
    ∫⁻ c, Ψ (sliceData τ e' r c) =
      ∫⁻ p in {p | IsClosedPath τ e' r p}, Ψ (pathData τ e' r p)
        ∂(Measure.pi fun _ : T ↦ timeMeasure e' r) := by
  classical
  have hS : MeasurableSet {p : T → TimeVar e' r | IsClosedPath τ e' r p} :=
    measurableSet_isClosedPath hr.ne'
  set G : (T → TimeVar e' r) → ℝ≥0∞ := {p : T → TimeVar e' r | IsClosedPath τ e' r p}.indicator
    fun p ↦ Ψ (pathData τ e' r p) with hGdef
  have hG : Measurable G := (hΨ.comp (measurable_pathData hr.ne')).indicator hS
  rw [← lintegral_indicator hS, lintegral_pi_timeMeasure hr hG]
  -- the integrand at given slice fluxes
  set H : (T → cocycles ℤ e' 2) × (T → CubicalCell Y (Fin n) 1 → ℤ) →
      (T → CubicalCell Y (Fin n) 1 → ℝ) → (T → CubicalCell Y (Fin n) 0 → ℝ) → ℝ≥0∞ :=
    fun q A a ↦ Ψ (fun t ↦ ((A t, q.1 t) : Configuration e' r 1),
      fun t v ↦ (a t v : AddCircle r),
      fun t b ↦ A (t + τ) b - A t b - coboundary e' 0 (a t) b + r * q.2 t b) with hHdef
  have hHm : ∀ q, Measurable fun p : (T → CubicalCell Y (Fin n) 1 → ℝ) ×
      (T → CubicalCell Y (Fin n) 0 → ℝ) ↦ H q p.1 p.2 := fun q ↦ by
    have hcob : Measurable (coboundary (R := ℝ) e' 0) :=
      (coboundaryₗ ℝ (R := ℝ) e' 0).continuous_of_finiteDimensional.measurable
    refine hΨ.comp ((Measurable.of_eval fun t ↦ measurable_mk.comp
      (((measurable_pi_apply t).comp measurable_fst).prodMk measurable_const)).prodMk
      ((Measurable.of_eval fun t ↦ Measurable.of_eval fun v ↦ AddCircle.measurable_mk'.comp
        ((measurable_pi_apply v).comp ((measurable_pi_apply t).comp measurable_snd))).prodMk
      (Measurable.of_eval fun t ↦ Measurable.of_eval fun b ↦ ?_)))
    have h1 : Measurable fun p : (T → CubicalCell Y (Fin n) 1 → ℝ) ×
        (T → CubicalCell Y (Fin n) 0 → ℝ) ↦ coboundary e' 0 (p.2 t) b :=
      (measurable_pi_apply b).comp (hcob.comp ((measurable_pi_apply t).comp measurable_snd))
    have h2 : Measurable fun p : (T → CubicalCell Y (Fin n) 1 → ℝ) ×
        (T → CubicalCell Y (Fin n) 0 → ℝ) ↦ p.1 (t + τ) b - p.1 t b := by fun_prop
    exact (h2.sub h1).add_const _
  have hbox : ∀ (z : T → cocycles ℤ e' 2) (A : T → CubicalCell Y (Fin n) 1 → ℝ),
      (∀ t, A t ∈ univ.pi fun _ ↦ Ico 0 r) → ∀ a k,
      G (fun t ↦ (((A t, z t) : Configuration e' r 1), (a t, k t))) =
        {q | IsSliceFlux τ e' q}.indicator (fun q ↦ H q A a) (z, k) := by
    intro z A hA a k
    have hrep : ∀ t, boxRep e' r 1 ((A t, z t) : Configuration e' r 1) = (A t, z t) :=
      fun t ↦ boxRep_mk_of_mem hr (hA t) (z t)
    have hcl : IsClosedPath τ e' r (fun t ↦ (((A t, z t) : Configuration e' r 1), (a t, k t))) ↔
        IsSliceFlux τ e' (z, k) := by
      simp only [IsClosedPath, IsStep, hrep, IsSliceFlux]
    by_cases h : IsSliceFlux τ e' (z, k)
    · rw [hGdef, indicator_of_mem (show _ ∈ {p | IsClosedPath τ e' r p} from hcl.2 h),
        indicator_of_mem (show (z, k) ∈ {q | IsSliceFlux τ e' q} from h)]
      simp only [hHdef, pathData]
      congr 1
      refine Prod.ext rfl (Prod.ext rfl ?_)
      funext t b
      change (boxRep e' r 1 ((A (t + τ), z (t + τ)) : Configuration e' r 1)).1 b -
        (boxRep e' r 1 ((A t, z t) : Configuration e' r 1)).1 b - coboundary e' 0 (a t) b +
          r * k t b = _
      rw [hrep, hrep]
    · rw [hGdef, indicator_of_notMem (show _ ∉ {p | IsClosedPath τ e' r p} from mt hcl.1 h),
        indicator_of_notMem (show (z, k) ∉ {q | IsSliceFlux τ e' q} from h)]
  set PA := Measure.pi fun _ : T ↦ Measure.pi fun _ : CubicalCell Y (Fin n) 1 ↦ boxMeasure₁ r
  set Pa := Measure.pi fun _ : T ↦ Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r
  -- the configuration side, flux by flux
  have hglue : ∀ q, IsSliceFlux τ e' q → ∀ pp : (T × CubicalCell Y (Fin n) 1 → ℝ) ×
      (T × CubicalCell Y (Fin n) 0 → ℝ), sliceData τ e' r (mkU (timeSteps τ e') r 1
        ((realSliceEquiv (T := T) (Y := Y) (n := n)).symm pp, glueFlux q)) =
      (fun t ↦ (((fun c ↦ pp.1 (t, c)), q.1 t) : Configuration e' r 1),
        fun t c ↦ ((pp.2 (t, c) : ℝ) : AddCircle r),
        fun t b ↦ pp.1 (t + τ, b) - pp.1 (t, b) - coboundary e' 0 (fun c ↦ pp.2 (t, c)) b +
          r * q.2 t b) := fun q hq pp ↦
    Prod.ext (funext fun t ↦ configurationSlice_mkU_glueFlux hq pp t)
      (Prod.ext (funext fun t ↦ temporalPhase_mkU_glueFlux hq pp t)
        (funext fun t ↦ temporalSlice_fieldStrength_mkU_glueFlux hq pp t))
  have hcur := (measurePreserving_curry_pi T (CubicalCell Y (Fin n) 1) (boxMeasure₁ r)).prod
    (measurePreserving_curry_pi T (CubicalCell Y (Fin n) 0) (boxMeasure₁ r))
  have hemb := (MeasurableEquiv.prodCongr (MeasurableEquiv.curry T (CubicalCell Y (Fin n) 1) ℝ)
    (MeasurableEquiv.curry T (CubicalCell Y (Fin n) 0) ℝ)).measurableEmbedding
  have hL : ∀ q, {q | IsSliceFlux τ e' q}.indicator (fun q ↦ ∫⁻ pp, Ψ (sliceData τ e' r
      (mkU (timeSteps τ e') r 1 ((realSliceEquiv (T := T) (Y := Y) (n := n)).symm pp,
        glueFlux q))) ∂((Measure.pi fun _ ↦ boxMeasure₁ r).prod
          (Measure.pi fun _ ↦ boxMeasure₁ r))) q =
      ∫⁻ A, ∫⁻ a, {q | IsSliceFlux τ e' q}.indicator (fun q ↦ H q A a) q ∂Pa ∂PA := by
    intro q
    by_cases hq : IsSliceFlux τ e' q
    · simp only [indicator_of_mem (show q ∈ {q | IsSliceFlux τ e' q} from hq), hglue q hq]
      rw [← lintegral_prod (fun x ↦ H q x.1 x.2) (hHm q).aemeasurable,
        ← hcur.lintegral_comp_emb hemb]
      rfl
    · simp only [indicator_of_notMem (show q ∉ {q | IsSliceFlux τ e' q} from hq), lintegral_zero]
  rw [lintegral_eq_tsum_isSliceFlux (Φ := fun c ↦ Ψ (sliceData τ e' r c))
    (hΨ.comp measurable_sliceData)]
  simp only [hL]
  rw [ENNReal.tsum_prod']
  -- the path side
  have hF : Measurable fun x : (T → Configuration e' r 1) × (T → CubicalCell Y (Fin n) 0 → ℝ) ↦
      ∑' k : T → CubicalCell Y (Fin n) 1 → ℤ, G (fun t ↦ (x.1 t, (x.2 t, k t))) :=
    Measurable.tsum fun k ↦ hG.comp (Measurable.of_eval fun t ↦
      ((measurable_pi_apply t).comp measurable_fst).prodMk
        (((measurable_pi_apply t).comp measurable_snd).prodMk measurable_const))
  rw [lintegral_pi_eq_tsum hr hF.lintegral_prod_right']
  refine tsum_congr fun z ↦ ?_
  have hHk : ∀ k, Measurable fun x : (T → CubicalCell Y (Fin n) 1 → ℝ) ×
      (T → CubicalCell Y (Fin n) 0 → ℝ) ↦
        {q | IsSliceFlux τ e' q}.indicator (fun q ↦ H q x.1 x.2) (z, k) := fun k ↦ by
    by_cases h : IsSliceFlux τ e' (z, k)
    · simp only [indicator_of_mem (show (z, k) ∈ {q | IsSliceFlux τ e' q} from h)]
      exact hHm (z, k)
    · simp only [indicator_of_notMem (show (z, k) ∉ {q | IsSliceFlux τ e' q} from h)]
      exact measurable_const
  have hPA : (Measure.pi fun _ : T ↦ (volume : Measure (CubicalCell Y (Fin n) 1 → ℝ)).restrict
      (univ.pi fun _ ↦ Ico 0 r)) = (Measure.pi fun _ : T ↦
        (volume : Measure (CubicalCell Y (Fin n) 1 → ℝ))).restrict
          (univ.pi fun _ ↦ univ.pi fun _ ↦ Ico 0 r) := (Measure.restrict_pi_pi _ _).symm
  have hPA' : PA = Measure.pi fun _ : T ↦ (volume : Measure (CubicalCell Y (Fin n) 1 → ℝ)).restrict
      (univ.pi fun _ ↦ Ico 0 r) := by
    simp only [PA, volume_pi, Measure.restrict_pi_pi]
  rw [hPA, setLIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ MeasurableSet.univ_pi fun _ ↦
    measurableSet_Ico) (g := fun A ↦ ∫⁻ a, ∑' k, {q | IsSliceFlux τ e' q}.indicator
      (fun q ↦ H q A a) (z, k) ∂Pa) fun A hA ↦ ?_, ← hPA, ← hPA']
  · have h1 : ∀ A, ∫⁻ a, ∑' k, {q | IsSliceFlux τ e' q}.indicator (fun q ↦ H q A a) (z, k) ∂Pa =
        ∑' k, ∫⁻ a, {q | IsSliceFlux τ e' q}.indicator (fun q ↦ H q A a) (z, k) ∂Pa :=
      fun A ↦ lintegral_tsum fun k ↦
        ((hHk k).comp (measurable_const.prodMk measurable_id) :
          Measurable fun a ↦ {q | IsSliceFlux τ e' q}.indicator (fun q ↦ H q A a)
            (z, k)).aemeasurable
    simp only [h1]
    rw [lintegral_tsum fun k ↦ (hHk k).lintegral_prod_right'.aemeasurable]
  · exact lintegral_congr fun a ↦ tsum_congr fun k ↦
      hbox z A (fun t ↦ hA t (mem_univ t)) a k

/-- **The path integral as an identity of measures**: the law of the slice data under the
configuration measure is the law of the slice data of the closed paths. -/
theorem map_sliceData_eq (hr : 0 < r) :
    (volume : Measure (Configuration (timeSteps τ e') r 1)).map (sliceData τ e' r) =
      ((Measure.pi fun _ : T ↦ timeMeasure e' r).restrict
        {p | IsClosedPath τ e' r p}).map (pathData τ e' r) := by
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  rw [lintegral_map hf measurable_sliceData, lintegral_map hf (measurable_pathData hr.ne'),
    lintegral_eq_setLIntegral_closedPath hr hf]

/-- **The configuration integral as the integral over the closed paths**, for every strongly
measurable `Ψ` with values in a Banach space: `∫ Ψ(sliceData c) dc = ∫_{closed} Ψ(pathData p) dp`
(both sides are `0` when not integrable). -/
theorem integral_eq_setIntegral_closedPath (hr : 0 < r) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Ψ : SliceData T e' r → E} (hΨ : StronglyMeasurable Ψ) :
    ∫ c, Ψ (sliceData τ e' r c) =
      ∫ p in {p | IsClosedPath τ e' r p}, Ψ (pathData τ e' r p)
        ∂(Measure.pi fun _ : T ↦ timeMeasure e' r) := by
  rw [← integral_map measurable_sliceData.aemeasurable hΨ.aestronglyMeasurable,
    map_sliceData_eq hr,
    integral_map (measurable_pathData hr.ne').aemeasurable hΨ.aestronglyMeasurable]

end Integral

/-! ### Slabs -/

section Slab

variable {Y : Type*} [AddCommGroup Y] {n : ℕ} {e' : Fin n → Y} {r : ℝ} {L : ℕ}

variable (e' r L) in
/-- **The interior variables of a slab of `L + 1` steps**: the temporal potentials and electric
integers of its first step, and the path variables of its `L` interior times. -/
abbrev SlabVar :=
  ((CubicalCell Y (Fin n) 0 → ℝ) × (CubicalCell Y (Fin n) 1 → ℤ)) × (Fin L → TimeVar e' r)

variable (e' r L) in
/-- **The data of a slab of `L + 1` steps**: its `L + 2` slices (the lower mirror `0` and the
upper mirror `L + 1`), and the temporal phases and electric fields of its steps. -/
abbrev SlabData :=
  (Fin (L + 2) → Configuration e' r 1) × (Fin (L + 1) → CubicalCell Y (Fin n) 0 → AddCircle r) ×
    (Fin (L + 1) → CubicalCell Y (Fin n) 1 → ℝ)

variable (e' r L) in
/-- The measure of the interior variables of a slab. -/
noncomputable abbrev slabMeasure [Fintype Y] : Measure (SlabVar e' r L) :=
  ((Measure.pi fun _ ↦ boxMeasure₁ r).prod Measure.count).prod
    (Measure.pi fun _ ↦ timeMeasure e' r)

theorem sigmaFinite_timeMeasure [Fintype Y] (hr : 0 < r) : SigmaFinite (timeMeasure e' r) := by
  have := sigmaFinite_volume_configuration (e := e') (k := 1) hr
  exact Measure.prod.instSigmaFinite

theorem sigmaFinite_slabMeasure [Fintype Y] (hr : 0 < r) : SigmaFinite (slabMeasure e' r L) := by
  have := sigmaFinite_timeMeasure (e' := e') hr
  exact Measure.prod.instSigmaFinite

/-- **The path variables of the times of a slab** with the lower mirror `x`. -/
def slabPath (x : Configuration e' r 1) (w : SlabVar e' r L) : Fin (L + 1) → TimeVar e' r :=
  Fin.cons (x, w.1) w.2

/-- **The slices of a slab** with the lower mirror `x` and the upper mirror `x'`. -/
def slabSlices (x : Configuration e' r 1) (w : SlabVar e' r L) (x' : Configuration e' r 1) :
    Fin (L + 2) → Configuration e' r 1 :=
  Fin.snoc (α := fun _ ↦ Configuration e' r 1) (fun l ↦ (slabPath x w l).1) x'

variable (e' r) in
/-- **A closed slab**: every step of the slab is closed (`IsStep`). -/
def IsClosedSlab (x : Configuration e' r 1) (w : SlabVar e' r L) (x' : Configuration e' r 1) :
    Prop :=
  ∀ l : Fin (L + 1), IsStep e' r (slabSlices x w x' l.castSucc) (slabSlices x w x' l.succ)
    (slabPath x w l).2.2

/-- **The data of a slab** with the mirrors `x` and `x'`: its slices, the phases of its temporal
potentials and the electric fields of its steps. -/
noncomputable def slabData (x : Configuration e' r 1) (w : SlabVar e' r L)
    (x' : Configuration e' r 1) : SlabData e' r L :=
  (slabSlices x w x', fun l v ↦ ((slabPath x w l).2.1 v : AddCircle r),
    fun l ↦ stepField e' r (slabSlices x w x' l.castSucc) (slabSlices x w x' l.succ)
      (slabPath x w l).2.1 (slabPath x w l).2.2)

theorem measurable_slabPath :
    Measurable fun u : Configuration e' r 1 × SlabVar e' r L ↦ slabPath u.1 u.2 := by
  refine Measurable.of_eval fun l ↦ ?_
  induction l using Fin.cases with
  | zero => exact measurable_fst.prodMk measurable_snd.fst
  | succ l => exact (measurable_pi_apply l).comp measurable_snd.snd

theorem measurable_slabSlices :
    Measurable fun u : (Configuration e' r 1 × SlabVar e' r L) × Configuration e' r 1 ↦
      slabSlices u.1.1 u.1.2 u.2 := by
  refine Measurable.of_eval fun m ↦ ?_
  induction m using Fin.lastCases with
  | last =>
    simp only [slabSlices, Fin.snoc_last]
    exact measurable_snd
  | cast l =>
    simp only [slabSlices, Fin.snoc_castSucc]
    exact ((measurable_pi_apply l).comp (measurable_slabPath.comp measurable_fst)).fst

theorem measurable_slabData [Finite Y] (hr : r ≠ 0) :
    Measurable fun u : (Configuration e' r 1 × SlabVar e' r L) × Configuration e' r 1 ↦
      slabData u.1.1 u.1.2 u.2 := by
  have hP := measurable_slabPath (e' := e') (r := r) (L := L)
  have hS := measurable_slabSlices (e' := e') (r := r) (L := L)
  have hl : ∀ l : Fin (L + 1), Measurable fun u : (Configuration e' r 1 × SlabVar e' r L) ×
      Configuration e' r 1 ↦ slabPath u.1.1 u.1.2 l := fun l ↦
    (measurable_pi_apply l).comp (hP.comp measurable_fst)
  have h2 : Measurable fun u : (Configuration e' r 1 × SlabVar e' r L) × Configuration e' r 1 ↦
      fun (l : Fin (L + 1)) (v : CubicalCell Y (Fin n) 0) ↦
        ((slabPath u.1.1 u.1.2 l).2.1 v : AddCircle r) :=
    Measurable.of_eval fun l ↦ Measurable.of_eval fun v ↦ AddCircle.measurable_mk'.comp
      ((measurable_pi_apply v).comp (hl l).snd.fst)
  have h3 : Measurable fun u : (Configuration e' r 1 × SlabVar e' r L) × Configuration e' r 1 ↦
      fun l : Fin (L + 1) ↦ stepField e' r (slabSlices u.1.1 u.1.2 u.2 l.castSucc)
        (slabSlices u.1.1 u.1.2 u.2 l.succ) (slabPath u.1.1 u.1.2 l).2.1
        (slabPath u.1.1 u.1.2 l).2.2 :=
    Measurable.of_eval fun l ↦ (measurable_stepField (e' := e') hr).comp
      (f := fun u : (Configuration e' r 1 × SlabVar e' r L) × Configuration e' r 1 ↦
        ((slabSlices u.1.1 u.1.2 u.2 l.castSucc, slabSlices u.1.1 u.1.2 u.2 l.succ),
          (slabPath u.1.1 u.1.2 l).2))
      ((((measurable_pi_apply l.castSucc).comp hS).prodMk
        ((measurable_pi_apply l.succ).comp hS)).prodMk (hl l).snd)
  exact hS.prodMk (h2.prodMk h3)

theorem measurableSet_isClosedSlab [Finite Y] (hr : r ≠ 0) :
    MeasurableSet {u : (Configuration e' r 1 × SlabVar e' r L) × Configuration e' r 1 |
      IsClosedSlab e' r u.1.1 u.1.2 u.2} := by
  have hP := measurable_slabPath (e' := e') (r := r) (L := L)
  have hS := measurable_slabSlices (e' := e') (r := r) (L := L)
  have hl : ∀ l : Fin (L + 1), Measurable fun u : (Configuration e' r 1 × SlabVar e' r L) ×
      Configuration e' r 1 ↦ (slabPath u.1.1 u.1.2 l).2.2 := fun l ↦
    ((measurable_pi_apply l).comp (hP.comp measurable_fst)).snd.snd
  have h : {u : (Configuration e' r 1 × SlabVar e' r L) × Configuration e' r 1 |
      IsClosedSlab e' r u.1.1 u.1.2 u.2} = ⋂ l : Fin (L + 1),
        (fun u : (Configuration e' r 1 × SlabVar e' r L) × Configuration e' r 1 ↦
          ((slabSlices u.1.1 u.1.2 u.2 l.castSucc, slabSlices u.1.1 u.1.2 u.2 l.succ),
            (slabPath u.1.1 u.1.2 l).2.2)) ⁻¹'
          {q | IsStep e' r q.1.1 q.1.2 q.2} := by
    ext u
    simp [IsClosedSlab]
  rw [h]
  exact MeasurableSet.iInter fun l ↦ (measurableSet_isStep (e' := e') hr).preimage
    ((((measurable_pi_apply l.castSucc).comp hS).prodMk
      ((measurable_pi_apply l.succ).comp hS)).prodMk (hl l))

end Slab

/-! ### The paths of a torus grouped by slabs -/

section Torus

variable {T Y : Type*} [AddCommGroup T] [AddCommGroup Y] {n : ℕ} {τ : T} {e' : Fin n → Y}
  {r : ℝ} {R L : ℕ}

variable (τ) in
/-- **The times of the slab `j`**: `e (j, l)` for `l ≤ L`, and its upper mirror `e (j, L) + τ`. -/
def slabTime (e : Fin R × Fin (L + 1) ≃ T) (j : Fin R) : Fin (L + 2) → T :=
  Fin.snoc (α := fun _ ↦ T) (fun l ↦ e (j, l)) (e (j, Fin.last L) + τ)

omit [AddCommGroup Y] in
theorem slabTime_castSucc (e : Fin R × Fin (L + 1) ≃ T) (j : Fin R) (l : Fin (L + 1)) :
    slabTime τ e j l.castSucc = e (j, l) := by
  simp [slabTime]

omit [AddCommGroup Y] in
/-- The steps of a slab go up by `τ`. -/
theorem slabTime_succ {e : Fin R × Fin (L + 1) ≃ T}
    (he : ∀ j (l : Fin L), e (j, l.castSucc) + τ = e (j, l.succ)) (j : Fin R) (l : Fin (L + 1)) :
    slabTime τ e j l.succ = e (j, l) + τ := by
  induction l using Fin.lastCases with
  | last => simp [slabTime]
  | cast l =>
    rw [Fin.succ_castSucc, slabTime_castSucc, he]

variable (τ e' r) in
/-- **The restriction of slice data to the slab `j`**: the slices at the times of the slab, and
the temporal phases and electric fields of its steps. -/
def restrictSlab (e : Fin R × Fin (L + 1) ≃ T) (j : Fin R) (D : SliceData T e' r) :
    SlabData e' r L :=
  (fun l ↦ D.1 (slabTime τ e j l), fun l ↦ D.2.1 (e (j, l)), fun l ↦ D.2.2 (e (j, l)))

variable (e' r L) in
/-- **A slab as a lower mirror and interior variables**:
`(x, w) ↦ slabPath x w`. -/
def slabVarEquiv : Configuration e' r 1 × SlabVar e' r L ≃ᵐ (Fin (L + 1) → TimeVar e' r) :=
  MeasurableEquiv.prodAssoc.symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ ↦ TimeVar e' r) 0).symm

omit [AddCommGroup T] in
theorem slabVarEquiv_apply (x : Configuration e' r 1) (w : SlabVar e' r L) :
    slabVarEquiv e' r L (x, w) = slabPath x w := by
  obtain ⟨w₁, w₂⟩ := w
  funext l
  induction l using Fin.cases with
  | zero => simp [slabVarEquiv, slabPath, MeasurableEquiv.piFinSuccAbove]; rfl
  | succ l => simp [slabVarEquiv, slabPath, MeasurableEquiv.piFinSuccAbove]; rfl

omit [AddCommGroup T] in
theorem measurePreserving_slabVarEquiv [Fintype Y] (hr : 0 < r) :
    MeasurePreserving (slabVarEquiv e' r L)
      ((volume : Measure (Configuration e' r 1)).prod (slabMeasure e' r L))
      (Measure.pi fun _ ↦ timeMeasure e' r) := by
  have hσ := sigmaFinite_volume_configuration (e := e') (k := 1) hr
  exact (measurePreserving_piFinSuccAbove (fun _ ↦ timeMeasure e' r) 0).symm.comp
    (measurePreserving_prodAssoc _ _ _).symm

end Torus

/-! ### Slabs of different heights -/

section TorusSigma

variable {T Y : Type*} [AddCommGroup T] [AddCommGroup Y] {n : ℕ} {τ : T} {e' : Fin n → Y}
  {r : ℝ} {R : ℕ} {L : Fin R → ℕ}

variable (τ) in
/-- **The times of the slab `j`** of `R` slabs of heights `L j + 1`: `e ⟨j, l⟩` for `l ≤ L j`,
and its upper mirror `e ⟨j, L j⟩ + τ`. For equal heights this is `slabTime`
(`slabTimeSigma_sigmaEquivProd`). -/
def slabTimeSigma (e : (Σ j : Fin R, Fin (L j + 1)) ≃ T) (j : Fin R) : Fin (L j + 2) → T :=
  Fin.snoc (α := fun _ ↦ T) (fun l ↦ e ⟨j, l⟩) (e ⟨j, Fin.last (L j)⟩ + τ)

omit [AddCommGroup Y] in
theorem slabTimeSigma_castSucc (e : (Σ j : Fin R, Fin (L j + 1)) ≃ T) (j : Fin R)
    (l : Fin (L j + 1)) : slabTimeSigma τ e j l.castSucc = e ⟨j, l⟩ := by
  simp [slabTimeSigma]

omit [AddCommGroup Y] in
/-- The steps of a slab go up by `τ`. -/
theorem slabTimeSigma_succ {e : (Σ j : Fin R, Fin (L j + 1)) ≃ T}
    (he : ∀ j (l : Fin (L j)), e ⟨j, l.castSucc⟩ + τ = e ⟨j, l.succ⟩) (j : Fin R)
    (l : Fin (L j + 1)) : slabTimeSigma τ e j l.succ = e ⟨j, l⟩ + τ := by
  induction l using Fin.lastCases with
  | last => simp [slabTimeSigma]
  | cast l =>
    rw [Fin.succ_castSucc, slabTimeSigma_castSucc, he]

omit [AddCommGroup Y] in
/-- **Equal heights**: the times of the slabs of `Fin R × Fin (L + 1) ≃ T`. -/
theorem slabTimeSigma_sigmaEquivProd {L : ℕ} (e : Fin R × Fin (L + 1) ≃ T) (j : Fin R) :
    slabTimeSigma (L := fun _ ↦ L) τ ((Equiv.sigmaEquivProd _ _).trans e) j = slabTime τ e j :=
  rfl

variable (τ e' r) in
/-- **The restriction of slice data to the slab `j`** of slabs of different heights. -/
def restrictSlabSigma (e : (Σ j : Fin R, Fin (L j + 1)) ≃ T) (j : Fin R) (D : SliceData T e' r) :
    SlabData e' r (L j) :=
  (fun l ↦ D.1 (slabTimeSigma τ e j l), fun l ↦ D.2.1 (e ⟨j, l⟩), fun l ↦ D.2.2 (e ⟨j, l⟩))

/-- **Equal heights**: the restriction to the slabs of `Fin R × Fin (L + 1) ≃ T`. -/
theorem restrictSlabSigma_sigmaEquivProd {L : ℕ} (e : Fin R × Fin (L + 1) ≃ T) (j : Fin R)
    (D : SliceData T e' r) :
    restrictSlabSigma (L := fun _ ↦ L) τ e' r ((Equiv.sigmaEquivProd _ _).trans e) j D =
      restrictSlab τ e' r e j D :=
  rfl

/-- **The paths of the torus assembled from slabs of different heights**: the lower mirror and the
interior variables of each slab `j`, placed at the times `e ⟨j, ·⟩`. -/
def slabAssembleSigma (e : (Σ j : Fin R, Fin (L j + 1)) ≃ T)
    (q : (j : Fin R) → Configuration e' r 1 × SlabVar e' r (L j)) : T → TimeVar e' r :=
  fun t ↦ slabPath (q (e.symm t).1).1 (q (e.symm t).1).2 (e.symm t).2

omit [AddCommGroup T] in
theorem slabAssembleSigma_apply (e : (Σ j : Fin R, Fin (L j + 1)) ≃ T)
    (q : (j : Fin R) → Configuration e' r 1 × SlabVar e' r (L j)) (j : Fin R)
    (l : Fin (L j + 1)) : slabAssembleSigma e q (e ⟨j, l⟩) = slabPath (q j).1 (q j).2 l := by
  unfold slabAssembleSigma
  rw [Equiv.symm_apply_apply]

/-- **The slices of an assembled path at the times of a slab** are the slices of the slab, with
the lower mirror of the slab above as its upper mirror. -/
theorem slabAssembleSigma_slabTime {e : (Σ j : Fin R, Fin (L j + 1)) ≃ T}
    (he : ∀ j, e ⟨j, Fin.last (L j)⟩ + τ = e ⟨(finRotate R).symm j, 0⟩)
    (q : (j : Fin R) → Configuration e' r 1 × SlabVar e' r (L j)) (j : Fin R)
    (m : Fin (L j + 2)) :
    (slabAssembleSigma e q (slabTimeSigma τ e j m)).1 =
      slabSlices (q j).1 (q j).2 (q ((finRotate R).symm j)).1 m := by
  induction m using Fin.lastCases with
  | last =>
    simp only [slabTimeSigma, Fin.snoc_last, he, slabAssembleSigma_apply, slabSlices]
    rfl
  | cast l =>
    rw [slabTimeSigma_castSucc, slabAssembleSigma_apply]
    simp [slabSlices]

/-- **The slab data of an assembled path** are the data of its slabs. -/
theorem restrictSlabSigma_pathData_slabAssemble {e : (Σ j : Fin R, Fin (L j + 1)) ≃ T}
    (he₁ : ∀ j (l : Fin (L j)), e ⟨j, l.castSucc⟩ + τ = e ⟨j, l.succ⟩)
    (he₂ : ∀ j, e ⟨j, Fin.last (L j)⟩ + τ = e ⟨(finRotate R).symm j, 0⟩)
    (q : (j : Fin R) → Configuration e' r 1 × SlabVar e' r (L j)) (j : Fin R) :
    restrictSlabSigma τ e' r e j (pathData τ e' r (slabAssembleSigma e q)) =
      slabData (q j).1 (q j).2 (q ((finRotate R).symm j)).1 := by
  have hs := slabAssembleSigma_slabTime he₂ q j
  refine Prod.ext (funext fun m ↦ hs m) (Prod.ext (funext fun l ↦ ?_) (funext fun l ↦ ?_))
  · simp [restrictSlabSigma, pathData, slabData, slabAssembleSigma_apply]
  · change stepField e' r (slabAssembleSigma e q (e ⟨j, l⟩)).1
        (slabAssembleSigma e q (e ⟨j, l⟩ + τ)).1
        (slabAssembleSigma e q (e ⟨j, l⟩)).2.1 (slabAssembleSigma e q (e ⟨j, l⟩)).2.2 =
      stepField e' r (slabSlices (q j).1 (q j).2 (q ((finRotate R).symm j)).1 l.castSucc)
        (slabSlices (q j).1 (q j).2 (q ((finRotate R).symm j)).1 l.succ)
        (slabPath (q j).1 (q j).2 l).2.1 (slabPath (q j).1 (q j).2 l).2.2
    rw [← hs l.succ, slabTimeSigma_succ he₁, ← hs l.castSucc, slabTimeSigma_castSucc,
      slabAssembleSigma_apply]

/-- **An assembled path is closed if and only if all its slabs are closed.** -/
theorem isClosedPath_slabAssembleSigma_iff {e : (Σ j : Fin R, Fin (L j + 1)) ≃ T}
    (he₁ : ∀ j (l : Fin (L j)), e ⟨j, l.castSucc⟩ + τ = e ⟨j, l.succ⟩)
    (he₂ : ∀ j, e ⟨j, Fin.last (L j)⟩ + τ = e ⟨(finRotate R).symm j, 0⟩)
    (q : (j : Fin R) → Configuration e' r 1 × SlabVar e' r (L j)) :
    IsClosedPath τ e' r (slabAssembleSigma e q) ↔
      ∀ j, IsClosedSlab e' r (q j).1 (q j).2 (q ((finRotate R).symm j)).1 := by
  have key : ∀ j (l : Fin (L j + 1)), IsStep e' r (slabAssembleSigma e q (e ⟨j, l⟩)).1
      (slabAssembleSigma e q (e ⟨j, l⟩ + τ)).1 (slabAssembleSigma e q (e ⟨j, l⟩)).2.2 ↔
      IsStep e' r (slabSlices (q j).1 (q j).2 (q ((finRotate R).symm j)).1 l.castSucc)
        (slabSlices (q j).1 (q j).2 (q ((finRotate R).symm j)).1 l.succ)
        (slabPath (q j).1 (q j).2 l).2.2 := fun j l ↦ by
    rw [← slabAssembleSigma_slabTime he₂ q j l.succ, slabTimeSigma_succ he₁,
      ← slabAssembleSigma_slabTime he₂ q j l.castSucc, slabTimeSigma_castSucc,
      slabAssembleSigma_apply]
  constructor
  · intro h j l
    exact (key j l).1 (h (e ⟨j, l⟩))
  · intro h t
    obtain ⟨⟨j, l⟩, rfl⟩ := e.surjective t
    exact (key j l).2 (h j l)

variable (e' r) in
/-- **The paths of the torus grouped by slabs of different heights**, as a measurable equivalence
(`coe_slabAssembleSigmaEquiv`: it is `slabAssembleSigma`). -/
def slabAssembleSigmaEquiv (e : (Σ j : Fin R, Fin (L j + 1)) ≃ T) :
    ((j : Fin R) → Configuration e' r 1 × SlabVar e' r (L j)) ≃ᵐ (T → TimeVar e' r) :=
  (MeasurableEquiv.piCongrRight fun j ↦ slabVarEquiv e' r (L j)).trans
    ((MeasurableEquiv.piCurry fun j (_ : Fin (L j + 1)) ↦ TimeVar e' r).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ ↦ TimeVar e' r) e))

omit [AddCommGroup T] in
theorem coe_slabAssembleSigmaEquiv (e : (Σ j : Fin R, Fin (L j + 1)) ≃ T) :
    ⇑(slabAssembleSigmaEquiv e' r e) = slabAssembleSigma e := by
  funext q t
  obtain ⟨⟨j, l⟩, rfl⟩ := e.surjective t
  rw [slabAssembleSigma_apply]
  simp only [slabAssembleSigmaEquiv, MeasurableEquiv.trans_apply,
    MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  simp only [MeasurableEquiv.piCongrRight, MeasurableEquiv.coe_piCurry_symm]
  exact congrFun (slabVarEquiv_apply (q j).1 (q j).2) l

omit [AddCommGroup T] in
theorem measurePreserving_slabAssembleSigmaEquiv [Fintype T] [Fintype Y] (hr : 0 < r)
    (e : (Σ j : Fin R, Fin (L j + 1)) ≃ T) :
    MeasurePreserving (slabAssembleSigmaEquiv e' r e)
      (Measure.pi fun j : Fin R ↦
        (volume : Measure (Configuration e' r 1)).prod (slabMeasure e' r (L j)))
      (Measure.pi fun _ : T ↦ timeMeasure e' r) := by
  have hσ := sigmaFinite_volume_configuration (e := e') (k := 1) hr
  have := sigmaFinite_timeMeasure (e' := e') hr
  have h1 := measurePreserving_pi (fun j : Fin R ↦
    (volume : Measure (Configuration e' r 1)).prod (slabMeasure e' r (L j)))
    (fun j ↦ Measure.pi fun _ : Fin (L j + 1) ↦ timeMeasure e' r)
    (fun _ ↦ measurePreserving_slabVarEquiv hr)
  have h2 := (measurePreserving_piCurry_pi (fun j : Fin R ↦ Fin (L j + 1))
    (timeMeasure e' r)).symm
  have h3 := measurePreserving_piCongrLeft (fun _ : T ↦ timeMeasure e' r) e
  exact h3.comp (h2.comp h1)

end TorusSigma

/-! ### The configuration integral grouped by slabs -/

section SlabIntegral

variable {T Y : Type*} [AddCommGroup T] [AddCommGroup Y] [Fintype T] [Fintype Y] {n : ℕ}
  {τ : T} {e' : Fin n → Y} {r : ℝ} {R : ℕ} {L : Fin R → ℕ}

omit [Fintype T] [Fintype Y] in
theorem measurable_restrictSlabSigma (e : (Σ j : Fin R, Fin (L j + 1)) ≃ T) :
    Measurable fun D : SliceData T e' r ↦ fun j ↦ restrictSlabSigma τ e' r e j D := by
  refine measurable_pi_iff.2 fun j ↦ ?_
  exact (Measurable.of_eval fun l ↦ (measurable_pi_apply _).comp measurable_fst).prodMk
    ((Measurable.of_eval fun l ↦ (measurable_pi_apply _).comp measurable_snd.fst).prodMk
      (Measurable.of_eval fun l ↦ (measurable_pi_apply _).comp measurable_snd.snd))

variable (e' r) in
/-- **The closed families of slabs**: the slab `j` with the lower mirror `(q j).1`, the interior
variables `(q j).2` and the lower mirror of the slab above as its upper mirror is closed. -/
def ClosedSlabsSigma (q : (j : Fin R) → Configuration e' r 1 × SlabVar e' r (L j)) : Prop :=
  ∀ j, IsClosedSlab e' r (q j).1 (q j).2 (q ((finRotate R).symm j)).1

/-- The data of the slabs of a family of slabs. -/
noncomputable def slabsDataSigma (q : (j : Fin R) → Configuration e' r 1 × SlabVar e' r (L j)) :
    (j : Fin R) → SlabData e' r (L j) :=
  fun j ↦ slabData (q j).1 (q j).2 (q ((finRotate R).symm j)).1

omit [Fintype T] [Fintype Y] in
/-- The assembled integrand: on a family of closed slabs, the integrand of the slab data. -/
theorem indicator_closedPath_slabAssembleSigma {e : (Σ j : Fin R, Fin (L j + 1)) ≃ T}
    (he₁ : ∀ j (l : Fin (L j)), e ⟨j, l.castSucc⟩ + τ = e ⟨j, l.succ⟩)
    (he₂ : ∀ j, e ⟨j, Fin.last (L j)⟩ + τ = e ⟨(finRotate R).symm j, 0⟩) {E : Type*} [Zero E]
    (F : ((j : Fin R) → SlabData e' r (L j)) → E)
    (q : (j : Fin R) → Configuration e' r 1 × SlabVar e' r (L j)) :
    {p | IsClosedPath τ e' r p}.indicator
        (fun p ↦ F fun j ↦ restrictSlabSigma τ e' r e j (pathData τ e' r p))
        (slabAssembleSigma e q) =
      {q | ClosedSlabsSigma e' r q}.indicator (fun q ↦ F (slabsDataSigma q)) q := by
  have hF : (F fun j ↦ restrictSlabSigma τ e' r e j (pathData τ e' r (slabAssembleSigma e q))) =
      F (slabsDataSigma q) :=
    congrArg F (funext fun j ↦ restrictSlabSigma_pathData_slabAssemble he₁ he₂ q j)
  by_cases h : ClosedSlabsSigma e' r q
  · rw [indicator_of_mem (show slabAssembleSigma e q ∈ {p | IsClosedPath τ e' r p} from
      (isClosedPath_slabAssembleSigma_iff he₁ he₂ q).2 h),
      indicator_of_mem (show q ∈ {q | ClosedSlabsSigma e' r q} from h), hF]
  · rw [indicator_of_notMem (show slabAssembleSigma e q ∉ {p | IsClosedPath τ e' r p} from
      mt (isClosedPath_slabAssembleSigma_iff he₁ he₂ q).1 h),
      indicator_of_notMem (show q ∉ {q | ClosedSlabsSigma e' r q} from h)]

/-- **The configuration integral grouped by slabs of different heights**, for measurable
`F ≥ 0` of the slab data: `∫ F(restrictions of the slice data) = ∫_{closed slabs} F(slab data)`,
the slab `j` with the lower mirror of the slab `j - 1` above it as its upper mirror. -/
theorem lintegral_eq_lintegral_slabsDataSigma (hr : 0 < r)
    {e : (Σ j : Fin R, Fin (L j + 1)) ≃ T}
    (he₁ : ∀ j (l : Fin (L j)), e ⟨j, l.castSucc⟩ + τ = e ⟨j, l.succ⟩)
    (he₂ : ∀ j, e ⟨j, Fin.last (L j)⟩ + τ = e ⟨(finRotate R).symm j, 0⟩)
    {F : ((j : Fin R) → SlabData e' r (L j)) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ c, F (fun j ↦ restrictSlabSigma τ e' r e j (sliceData τ e' r c)) =
      ∫⁻ q, {q | ClosedSlabsSigma e' r q}.indicator (fun q ↦ F (slabsDataSigma q)) q
        ∂(Measure.pi fun j : Fin R ↦
          (volume : Measure (Configuration e' r 1)).prod (slabMeasure e' r (L j))) := by
  rw [lintegral_eq_setLIntegral_closedPath (τ := τ)
      (Ψ := fun D ↦ F fun j ↦ restrictSlabSigma τ e' r e j D) hr
      (hF.comp (measurable_restrictSlabSigma (τ := τ) e)),
    ← lintegral_indicator (measurableSet_isClosedPath hr.ne'),
    ← (measurePreserving_slabAssembleSigmaEquiv hr e).lintegral_comp_emb
      (slabAssembleSigmaEquiv e' r e).measurableEmbedding, coe_slabAssembleSigmaEquiv]
  exact lintegral_congr fun q ↦ indicator_closedPath_slabAssembleSigma he₁ he₂ F q

/-- **The configuration integral grouped by slabs of different heights**, for every strongly
measurable `F` of the slab data with values in a Banach space. -/
theorem integral_eq_integral_slabsDataSigma (hr : 0 < r) {e : (Σ j : Fin R, Fin (L j + 1)) ≃ T}
    (he₁ : ∀ j (l : Fin (L j)), e ⟨j, l.castSucc⟩ + τ = e ⟨j, l.succ⟩)
    (he₂ : ∀ j, e ⟨j, Fin.last (L j)⟩ + τ = e ⟨(finRotate R).symm j, 0⟩) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ((j : Fin R) → SlabData e' r (L j)) → E}
    (hF : StronglyMeasurable F) :
    ∫ c, F (fun j ↦ restrictSlabSigma τ e' r e j (sliceData τ e' r c)) =
      ∫ q, {q | ClosedSlabsSigma e' r q}.indicator (fun q ↦ F (slabsDataSigma q)) q
        ∂(Measure.pi fun j : Fin R ↦
          (volume : Measure (Configuration e' r 1)).prod (slabMeasure e' r (L j))) := by
  rw [integral_eq_setIntegral_closedPath (τ := τ)
      (Ψ := fun D ↦ F fun j ↦ restrictSlabSigma τ e' r e j D) hr
      (hF.comp_measurable (measurable_restrictSlabSigma (τ := τ) e)),
    ← integral_indicator (measurableSet_isClosedPath hr.ne'),
    ← (measurePreserving_slabAssembleSigmaEquiv hr e).integral_comp', coe_slabAssembleSigmaEquiv]
  exact integral_congr_ae (ae_of_all _ fun q ↦
    indicator_closedPath_slabAssembleSigma he₁ he₂ F q)

end SlabIntegral

end AbelianGauge
