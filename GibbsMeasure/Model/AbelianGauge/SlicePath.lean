/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.TimeSlice
public import GibbsMeasure.Model.AbelianGauge.SliceTransfer
public import GibbsMeasure.Mathlib.Probability.Kernel.CountableMatrix

/-!
# The configuration integral as a path integral over slice configurations

A configuration of an abelian lattice gauge field on `T × Y` has, at each time `t`, the slice
configuration `s_t = [A_t, z^mag_t]` of the spatial torus `Y` (`configurationSlice`), the temporal
phases `[a_t]` (`temporalPhase`) and the electric field strength
`F^el_t = A_{t + τ} - A_t - d a_t + r z^el_t`. Given the slices and the temporal potentials, the
electric integers range over the integer `1`-cochains `n` with `d n = z^mag_{t + τ} - z^mag_t`, and
summing a function of `F^el_t` over them is the fibre density on the slice configurations
(`fibreDensity_mk`). Hence, for measurable `Ψ, h_t ≥ 0`
(`lintegral_eq_lintegral_slicePath`, [LP] §5.1),

`∫ Ψ(s, [a]) ∏ₜ hₜ(F^el_t) = ∫_{s ∈ G^T} ∫_{a ∈ [0, r)^{T × Y⁰}} Ψ(s, [a])
  ∏ₜ hₜ^♯(s_{t + τ} - s_t - [d a_t, 0])`,

`G` the configurations of the slice. This is the path integral of the transfer-matrix
construction: the electric factors become translation kernels on `G` between consecutive slices.

## Main results

* `sigmaFinite_volume_configuration`: the configuration measure is `σ`-finite for `r > 0` (one
  box for each closed integer flux).
* `lintegral_pi_eq_tsum`: `∫_{G^T} F = ∑_{z : T → Z} ∫_{[0, r)^{T × k-cells}} F([A_t, z_t])`.
* `lintegral_eq_lintegral_slicePath`, and for complex observables
  `integral_eq_integral_slicePath`, from the identity of measures
  `map_withDensity_eq_map_withDensity_slicePath`.
* `integral_eq_integral_slicePath_cfibreDensity`: the same with complex electric factors `hₜ` and
  their complex fibre densities (`cfibreDensity`), through the nonnegative parts of the `hₜ`.

## References

* [LP] *Infinite-lattice reflection positivity for lattice QED in three dimensions* (paper host,
  `LPM1`), §5.1: the unfolded path variables and the conversion to `eq:slab-external-trace`.
-/

@[expose] public section

open MeasureTheory CubicalCochain CubicalCell Set
open scoped ENNReal

namespace AbelianGauge

section SigmaFinite

variable {X ι : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι] {e : ι → X}
  {r : ℝ} {k : ℕ}

omit [Fintype X] in
/-- The box representative of a configuration with representative in the box is itself. -/
theorem boxRep_mk_of_mem (hr : 0 < r) {A : CubicalCell X ι k → ℝ}
    (hA : A ∈ univ.pi fun _ ↦ Ico 0 r) (z : cocycles ℤ e (k + 1)) :
    boxRep e r k ((A, z) : Configuration e r k) = (A, z) := by
  rw [boxRep_mk hr.ne']
  have h0 : boxShift r A = 0 := by
    funext b
    have hb := hA b (mem_univ b)
    simp only [boxShift, Pi.zero_apply, neg_eq_zero, Int.floor_eq_zero_iff]
    exact ⟨div_nonneg hb.1 hr.le, (div_lt_one hr).2 hb.2⟩
  rw [h0, map_zero, add_zero]

/-- **One flux sector has the volume of the box.** -/
theorem volume_setOf_boxRep_snd_eq (hr : 0 < r) (z : cocycles ℤ e (k + 1)) :
    volume {c : Configuration e r k | (boxRep e r k c).2 = z} =
      volume (univ.pi fun _ : CubicalCell X ι k ↦ Ico (0 : ℝ) r) := by
  have hS : MeasurableSet {c : Configuration e r k | (boxRep e r k c).2 = z} :=
    (measurable_snd.comp (measurable_boxRep hr.ne')) (measurableSet_singleton z)
  rw [volume_eq, Measure.map_apply measurable_mk hS, Measure.prod_apply (measurable_mk hS),
    ← setLIntegral_one]
  · refine setLIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico)
      fun A hA ↦ ?_
    have : Prod.mk A ⁻¹' (QuotientAddGroup.mk ⁻¹'
        {c : Configuration e r k | (boxRep e r k c).2 = z}) = {z} := by
      ext z'
      simp only [mem_preimage, mem_ofPred_eq, boxRep_mk_of_mem hr hA, mem_singleton_iff]
    rw [this, Measure.count_singleton]

/-- **The configuration measure is `σ`-finite**: one box for each closed integer flux. -/
theorem sigmaFinite_volume_configuration (hr : 0 < r) :
    SigmaFinite (volume : Measure (Configuration e r k)) := by
  refine Measure.sigmaFinite_of_countable (S := range fun z : cocycles ℤ e (k + 1) ↦
    {c : Configuration e r k | (boxRep e r k c).2 = z}) (countable_range _) ?_ ?_
  · rintro _ ⟨z, rfl⟩
    rw [volume_setOf_boxRep_snd_eq hr, volume_box hr]
    exact ENNReal.ofReal_lt_top
  · ext c
    simp only [sUnion_range, mem_iUnion, mem_ofPred_eq, mem_univ, iff_true]
    exact ⟨_, rfl⟩

/-- **The integral over the paths of configurations**:
`∫_{G^T} F = ∑_{z : T → Z} ∫_{[0, r)^{T × k-cells}} F(t ↦ [A_t, z_t])`. -/
theorem lintegral_pi_eq_tsum {T : Type*} [Fintype T] (hr : 0 < r)
    {F : (T → Configuration e r k) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ s, F s ∂(Measure.pi fun _ ↦ volume) =
      ∑' z : T → cocycles ℤ e (k + 1), ∫⁻ A : T → CubicalCell X ι k → ℝ,
        F (fun t ↦ ((A t, z t) : Configuration e r k))
        ∂(Measure.pi fun _ : T ↦ volume.restrict (univ.pi fun _ ↦ Ico 0 r)) := by
  have := sigmaFinite_volume_configuration (e := e) (k := k) hr
  set B : Measure (CubicalCell X ι k → ℝ) := volume.restrict (univ.pi fun _ ↦ Ico 0 r)
  have hpi : (Measure.pi fun _ : T ↦ (volume : Measure (Configuration e r k))) =
      (Measure.pi fun _ : T ↦ B.prod (Measure.count : Measure (cocycles ℤ e (k + 1)))).map
        (fun x t ↦ (x t : Configuration e r k)) :=
    (Measure.pi_map_pi (fun _ ↦ measurable_mk.aemeasurable)).symm
  have hmk : Measurable fun x : T → (CubicalCell X ι k → ℝ) × cocycles ℤ e (k + 1) ↦
      fun t ↦ (x t : Configuration e r k) :=
    Measurable.of_eval fun t ↦ measurable_mk.comp (measurable_pi_apply t)
  have hmp := measurePreserving_arrowProdEquivProdArrow (CubicalCell X ι k → ℝ)
    (cocycles ℤ e (k + 1)) T (fun _ ↦ B) (fun _ ↦ Measure.count)
  rw [hpi, lintegral_map hF hmk, ← hmp.symm.lintegral_comp_emb
    (MeasurableEquiv.arrowProdEquivProdArrow _ _ T).symm.measurableEmbedding,
    Measure.pi_count]
  refine (lintegral_prod_symm _ ((hF.comp hmk).comp
    (MeasurableEquiv.arrowProdEquivProdArrow _ _ T).symm.measurable).aemeasurable).trans ?_
  rw [lintegral_count]
  rfl

end SigmaFinite

/-! ### Slices of configurations are measurable -/

section Path

variable {T Y : Type*} [AddCommGroup T] [AddCommGroup Y] {n : ℕ} {τ : T}
  {e' : Fin n → Y} {r : ℝ} {k : ℕ}

theorem measurable_configurationSlice [Finite T] [Finite Y] (t : T) :
    Measurable (configurationSlice τ e' r k t) := by
  refine measurable_from_quotient.2 ?_
  change Measurable fun p : (CubicalCell (T × Y) (Fin (n + 1)) k → ℝ) ×
      cocycles ℤ (timeSteps τ e') (k + 1) ↦
    ((spatialSlice t p.1, spatialSliceCocycle τ e' t p.2) : Configuration e' r k)
  exact measurable_mk.comp ((Measurable.of_eval fun c ↦
    (measurable_pi_apply _).comp measurable_fst).prodMk
      ((measurable_of_countable _).comp measurable_snd))

theorem measurable_temporalPhase [Finite T] [Finite Y] (t : T) :
    Measurable (temporalPhase τ e' r t) :=
  Measurable.of_eval fun c ↦ (measurable_pi_apply (temporalCell t c)).comp measurable_phase

theorem measurable_temporalSlice_fieldStrength [Finite T] [Finite Y] (t : T) :
    Measurable fun c : Configuration (timeSteps τ e') r 1 ↦
      temporalSlice t (fieldStrength (timeSteps τ e') r 1 c) :=
  Measurable.of_eval fun c ↦
    (measurable_pi_apply (temporalCell t c)).comp measurable_fieldStrength

/-- The integrand of the path integral is measurable. -/
theorem measurable_slicePath_integrand [Fintype T] [Fintype Y] (hr : 0 < r)
    {Ψ : (T → Configuration e' r 1) → (T → CubicalCell Y (Fin n) 0 → AddCircle r) → ℝ≥0∞}
    (hΨ : Measurable (Function.uncurry Ψ)) {h : T → (CubicalCell Y (Fin n) 1 → ℝ) → ℝ≥0∞}
    (hh : ∀ t, Measurable (h t)) :
    Measurable fun p : (T → Configuration e' r 1) × (T × CubicalCell Y (Fin n) 0 → ℝ) ↦
      Ψ p.1 (fun t v ↦ (p.2 (t, v) : AddCircle r)) * ∏ t, fibreDensity e' r 1 (h t)
        (p.1 (t + τ) - p.1 t - realShift e' r 1 (coboundary e' 0 fun v ↦ p.2 (t, v))) := by
  have hsub := measurable_sub_configuration (e := e') (k := 1) hr.ne'
  refine (hΨ.comp (measurable_fst.prodMk (Measurable.of_eval fun t ↦ Measurable.of_eval
    fun v ↦ AddCircle.measurable_mk'.comp ((measurable_pi_apply (t, v)).comp
      measurable_snd)))).mul (Finset.measurable_prod _ fun t _ ↦ ?_)
  have h1 : Measurable fun p : (T → Configuration e' r 1) × (T × CubicalCell Y (Fin n) 0 → ℝ) ↦
      p.1 (t + τ) - p.1 t := by
    exact hsub.comp (f := fun p : (T → Configuration e' r 1) × (T × CubicalCell Y (Fin n) 0 → ℝ) ↦
      (p.1 (t + τ), p.1 t)) (by fun_prop)
  have h2 : Measurable fun p : (T → Configuration e' r 1) × (T × CubicalCell Y (Fin n) 0 → ℝ) ↦
      realShift e' r 1 (coboundary e' 0 fun v ↦ p.2 (t, v)) :=
    (measurable_realShift (e := e') (r := r) (k := 1)).comp
      ((coboundaryₗ ℝ (R := ℝ) e' 0).continuous_of_finiteDimensional.measurable.comp
        (Measurable.of_eval fun v ↦ (measurable_pi_apply (t, v)).comp measurable_snd))
  have := (measurable_fibreDensity (hh t)).comp (hsub.comp (h1.prodMk h2))
  exact this

/-- **The configuration integral as a path integral over the slice configurations** ([LP] §5.1):
for measurable `Ψ, hₜ ≥ 0`,
`∫ Ψ(s, [a]) ∏ₜ hₜ(F^el_t) = ∫_{s ∈ G^T} ∫_{a ∈ [0, r)^{T × Y⁰}} Ψ(s, [a])
  ∏ₜ hₜ^♯(s_{t + τ} - s_t - [d a_t, 0])`. -/
theorem lintegral_eq_lintegral_slicePath [Fintype T] [Fintype Y] (hr : 0 < r)
    {Ψ : (T → Configuration e' r 1) → (T → CubicalCell Y (Fin n) 0 → AddCircle r) → ℝ≥0∞}
    (hΨ : Measurable (Function.uncurry Ψ)) {h : T → (CubicalCell Y (Fin n) 1 → ℝ) → ℝ≥0∞}
    (hh : ∀ t, Measurable (h t)) :
    ∫⁻ c : Configuration (timeSteps τ e') r 1,
        Ψ (fun t ↦ configurationSlice τ e' r 1 t c) (fun t ↦ temporalPhase τ e' r t c) *
          ∏ t, h t (temporalSlice t (fieldStrength (timeSteps τ e') r 1 c)) =
      ∫⁻ s : T → Configuration e' r 1, ∫⁻ a : T × CubicalCell Y (Fin n) 0 → ℝ,
        Ψ s (fun t v ↦ (a (t, v) : AddCircle r)) * ∏ t, fibreDensity e' r 1 (h t)
          (s (t + τ) - s t - realShift e' r 1 (coboundary e' 0 fun v ↦ a (t, v)))
        ∂(Measure.pi fun _ ↦ boxMeasure₁ r) ∂(Measure.pi fun _ ↦ volume) := by
  classical
  have hΦ : Measurable fun c : Configuration (timeSteps τ e') r 1 ↦
      Ψ (fun t ↦ configurationSlice τ e' r 1 t c) (fun t ↦ temporalPhase τ e' r t c) *
        ∏ t, h t (temporalSlice t (fieldStrength (timeSteps τ e') r 1 c)) :=
    (hΨ.comp ((Measurable.of_eval fun t ↦ measurable_configurationSlice t).prodMk
      (Measurable.of_eval fun t ↦ measurable_temporalPhase t))).mul
      (Finset.measurable_prod _ fun t _ ↦ (hh t).comp (measurable_temporalSlice_fieldStrength t))
  have hG := measurable_slicePath_integrand (τ := τ) hr hΨ hh
  rw [lintegral_eq_tsum_isSliceFlux hΦ, lintegral_pi_eq_tsum hr hG.lintegral_prod_right']
  -- the integrand at a representative path, as a sum over the electric integers
  set H : (T → cocycles ℤ e' 2) × (T → CubicalCell Y (Fin n) 1 → ℤ) →
      (T → CubicalCell Y (Fin n) 1 → ℝ) → (T × CubicalCell Y (Fin n) 0 → ℝ) → ℝ≥0∞ :=
    fun q A a ↦ Ψ (fun t ↦ ((A t, q.1 t) : Configuration e' r 1))
      (fun t v ↦ (a (t, v) : AddCircle r)) * ∏ t,
        if ((q.1 (t + τ) : CubicalCell Y (Fin n) 2 → ℤ) - q.1 t) = coboundary e' 1 (q.2 t) then
          h t (fun b ↦ A (t + τ) b - A t b - coboundary e' 0 (fun v ↦ a (t, v)) b +
            r * q.2 t b) else 0 with hHdef
  have hexp : ∀ (z : T → cocycles ℤ e' 2) (A : T → CubicalCell Y (Fin n) 1 → ℝ)
      (a : T × CubicalCell Y (Fin n) 0 → ℝ),
      Ψ (fun t ↦ ((A t, z t) : Configuration e' r 1)) (fun t v ↦ (a (t, v) : AddCircle r)) *
        ∏ t, fibreDensity e' r 1 (h t)
          (((A (t + τ), z (t + τ)) : Configuration e' r 1) - ((A t, z t) : Configuration e' r 1) -
            realShift e' r 1 (coboundary e' 0 fun v ↦ a (t, v))) =
        ∑' nn : T → CubicalCell Y (Fin n) 1 → ℤ, H (z, nn) A a := fun z A a ↦ by
    simp only [hHdef]
    rw [ENNReal.tsum_mul_left]
    congr 1
    rw [ENNReal.tsum_pi_prod_eq_prod_tsum (fun t (m : CubicalCell Y (Fin n) 1 → ℤ) ↦
      if ((z (t + τ) : CubicalCell Y (Fin n) 2 → ℤ) - z t) = coboundary e' 1 m then
        h t (fun b ↦ A (t + τ) b - A t b - coboundary e' 0 (fun v ↦ a (t, v)) b + r * m b)
      else 0)]
    congr 1
    funext t
    rw [realShift_apply, ← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_sub, Prod.mk_sub_mk,
      Prod.mk_sub_mk, fibreDensity_mk hr.ne']
    refine tsum_congr fun m ↦ ?_
    simp only [AddSubgroupClass.coe_sub, sub_zero, Pi.sub_apply]
  have hcob : Measurable (coboundary (R := ℝ) e' 0) :=
    (coboundaryₗ ℝ (R := ℝ) e' 0).continuous_of_finiteDimensional.measurable
  have hHm : ∀ q, Measurable fun p : (T → CubicalCell Y (Fin n) 1 → ℝ) ×
      (T × CubicalCell Y (Fin n) 0 → ℝ) ↦ H q p.1 p.2 := fun q ↦ by
    simp only [hHdef]
    refine (hΨ.comp ((Measurable.of_eval fun t ↦ measurable_mk.comp
      (((measurable_pi_apply t).comp measurable_fst).prodMk measurable_const)).prodMk
      (Measurable.of_eval fun t ↦ Measurable.of_eval fun v ↦ AddCircle.measurable_mk'.comp
        ((measurable_pi_apply (t, v)).comp measurable_snd)))).mul
      (Finset.measurable_prod _ fun t _ ↦ ?_)
    by_cases hc : ((q.1 (t + τ) : CubicalCell Y (Fin n) 2 → ℤ) - q.1 t) =
      coboundary e' 1 (q.2 t)
    · simp only [hc, ite_true]
      refine (hh t).comp (Measurable.of_eval fun b ↦ ?_)
      have hb : Measurable fun p : (T → CubicalCell Y (Fin n) 1 → ℝ) ×
          (T × CubicalCell Y (Fin n) 0 → ℝ) ↦ coboundary e' 0 (fun v ↦ p.2 (t, v)) b :=
        (measurable_pi_apply b).comp (hcob.comp (Measurable.of_eval fun v ↦
          (measurable_pi_apply (t, v)).comp measurable_snd))
      fun_prop
    · simp only [hc, ite_false]
      exact measurable_const
  set PA := Measure.pi fun _ : T ↦
    (volume.restrict (univ.pi fun _ : CubicalCell Y (Fin n) 1 ↦ Ico (0 : ℝ) r))
  set Pa := Measure.pi fun _ : T × CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r
  have h1 : ∀ (z : T → cocycles ℤ e' 2) (A : T → CubicalCell Y (Fin n) 1 → ℝ),
      ∫⁻ a, ∑' nn, H (z, nn) A a ∂Pa = ∑' nn, ∫⁻ a, H (z, nn) A a ∂Pa := fun z A ↦
    lintegral_tsum fun nn ↦
      ((hHm (z, nn)).comp (measurable_const.prodMk measurable_id)).aemeasurable
  have h2 : ∀ z : T → cocycles ℤ e' 2,
      ∫⁻ A, ∑' nn, ∫⁻ a, H (z, nn) A a ∂Pa ∂PA = ∑' nn, ∫⁻ A, ∫⁻ a, H (z, nn) A a ∂Pa ∂PA :=
    fun z ↦ lintegral_tsum fun nn ↦ (hHm (z, nn)).lintegral_prod_right'.aemeasurable
  simp only [hexp, h1, h2]
  rw [← ENNReal.tsum_prod]
  refine tsum_congr fun q ↦ ?_
  by_cases hq : IsSliceFlux τ e' q
  · rw [indicator_of_mem hq]
    have hq' : ∀ t, ((q.1 (t + τ) : CubicalCell Y (Fin n) 2 → ℤ) - q.1 t) =
        coboundary e' 1 (q.2 t) := hq
    simp only [configurationSlice_mkU_glueFlux hq, temporalPhase_mkU_glueFlux hq,
      temporalSlice_fieldStrength_mkU_glueFlux hq, hHdef, hq', ite_true]
    set K : (T → CubicalCell Y (Fin n) 1 → ℝ) → (T × CubicalCell Y (Fin n) 0 → ℝ) → ℝ≥0∞ :=
      fun A a ↦ Ψ (fun t ↦ ((A t, q.1 t) : Configuration e' r 1))
        (fun t v ↦ (a (t, v) : AddCircle r)) * ∏ t,
          h t (fun b ↦ A (t + τ) b - A t b - coboundary e' 0 (fun v ↦ a (t, v)) b +
            r * q.2 t b) with hKdef
    have hK : Measurable fun p : (T → CubicalCell Y (Fin n) 1 → ℝ) ×
        (T × CubicalCell Y (Fin n) 0 → ℝ) ↦ K p.1 p.2 := by
      have := hHm q
      simp only [hHdef, hq', ite_true] at this
      exact this
    have hKc : Measurable fun p : (T × CubicalCell Y (Fin n) 1 → ℝ) ×
        (T × CubicalCell Y (Fin n) 0 → ℝ) ↦
          K (MeasurableEquiv.curry T (CubicalCell Y (Fin n) 1) ℝ p.1) p.2 := by
      have := hK.comp ((MeasurableEquiv.curry T (CubicalCell Y (Fin n) 1) ℝ).measurable.prodMap
        measurable_id)
      exact this
    have hPA : PA = Measure.pi fun _ : T ↦ Measure.pi fun _ : CubicalCell Y (Fin n) 1 ↦
        boxMeasure₁ r := by
      simp only [PA, volume_pi, Measure.restrict_pi_pi]
    refine (lintegral_congr fun p : (T × CubicalCell Y (Fin n) 1 → ℝ) ×
      (T × CubicalCell Y (Fin n) 0 → ℝ) ↦ (show _ = K (MeasurableEquiv.curry T
        (CubicalCell Y (Fin n) 1) ℝ p.1) p.2 from rfl)).trans ?_
    rw [lintegral_prod _ hKc.aemeasurable, hPA]
    exact (measurePreserving_curry_pi T (CubicalCell Y (Fin n) 1)
      (boxMeasure₁ r)).lintegral_comp_emb (MeasurableEquiv.curry _ _ _).measurableEmbedding
      (fun A ↦ ∫⁻ a, K A a ∂Pa)
  · rw [indicator_of_notMem hq]
    obtain ⟨t, ht⟩ := not_forall.1 hq
    have h0 : ∀ A a, H q A a = 0 := fun A a ↦ by
      simp only [hHdef]
      rw [Finset.prod_eq_zero (Finset.mem_univ t) (ite_eq_right_iff.2 fun h ↦ absurd h ht),
        mul_zero]
    simp only [h0, lintegral_zero]

omit [AddCommGroup T] [AddCommGroup Y] in
theorem indicator_preimage_eq_mul {α β : Type*} (f : α → β) (A : Set β) (w : α → ℝ≥0∞) (x : α) :
    (f ⁻¹' A).indicator w x = A.indicator 1 (f x) * w x := by
  by_cases h : f x ∈ A
  · rw [indicator_of_mem (by exact h), indicator_of_mem h, Pi.one_apply, one_mul]
  · rw [indicator_of_notMem (by exact h), indicator_of_notMem h, zero_mul]

/-- **The path integral as an identity of measures**: the image of
`∏ₜ hₜ(F^el_t) · vol` under `c ↦ (slices, temporal phases)` is the image of
`∏ₜ hₜ^♯(s_{t + τ} - s_t - [d a_t, 0]) · (vol^T ⊗ [0, r)^{T × Y⁰})` under `(s, a) ↦ (s, [a])`. -/
theorem map_withDensity_eq_map_withDensity_slicePath [Fintype T] [Fintype Y] (hr : 0 < r)
    {h : T → (CubicalCell Y (Fin n) 1 → ℝ) → ℝ≥0∞} (hh : ∀ t, Measurable (h t)) :
    ((volume : Measure (Configuration (timeSteps τ e') r 1)).withDensity fun c ↦
        ∏ t, h t (temporalSlice t (fieldStrength (timeSteps τ e') r 1 c))).map
      (fun c ↦ ((fun t ↦ configurationSlice τ e' r 1 t c), fun t ↦ temporalPhase τ e' r t c)) =
    (((Measure.pi fun _ : T ↦ (volume : Measure (Configuration e' r 1))).prod
        (Measure.pi fun _ : T × CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r)).withDensity
        fun p ↦ ∏ t, fibreDensity e' r 1 (h t)
          (p.1 (t + τ) - p.1 t - realShift e' r 1 (coboundary e' 0 fun v ↦ p.2 (t, v)))).map
      (fun p ↦ (p.1, fun t v ↦ (p.2 (t, v) : AddCircle r))) := by
  have hPL : Measurable fun c : Configuration (timeSteps τ e') r 1 ↦
      ((fun t ↦ configurationSlice τ e' r 1 t c), fun t ↦ temporalPhase τ e' r t c) :=
    (Measurable.of_eval fun t ↦ measurable_configurationSlice t).prodMk
      (Measurable.of_eval fun t ↦ measurable_temporalPhase t)
  have hPR : Measurable fun p : (T → Configuration e' r 1) × (T × CubicalCell Y (Fin n) 0 → ℝ) ↦
      (p.1, fun t v ↦ (p.2 (t, v) : AddCircle r)) :=
    measurable_fst.prodMk (Measurable.of_eval fun t ↦ Measurable.of_eval fun v ↦
      AddCircle.measurable_mk'.comp ((measurable_pi_apply (t, v)).comp measurable_snd))
  have hwL : Measurable fun c : Configuration (timeSteps τ e') r 1 ↦
      ∏ t, h t (temporalSlice t (fieldStrength (timeSteps τ e') r 1 c)) :=
    Finset.measurable_prod _ fun t _ ↦ (hh t).comp (measurable_temporalSlice_fieldStrength t)
  have hwR := measurable_slicePath_integrand (τ := τ) (e' := e')
    (Ψ := fun _ _ ↦ (1 : ℝ≥0∞)) hr measurable_const hh
  simp only [one_mul] at hwR
  ext A hA
  rw [Measure.map_apply hPL hA, Measure.map_apply hPR hA, withDensity_apply _ (hPL hA),
    withDensity_apply _ (hPR hA), ← lintegral_indicator (hPL hA),
    ← lintegral_indicator (hPR hA)]
  simp only [indicator_preimage_eq_mul]
  have hΨ : Measurable (Function.uncurry fun s θ ↦ A.indicator
      (1 : (T → Configuration e' r 1) × (T → CubicalCell Y (Fin n) 0 → AddCircle r) → ℝ≥0∞)
        (s, θ)) := (measurable_one.indicator hA)
  rw [lintegral_eq_lintegral_slicePath hr hΨ hh, lintegral_prod _
    ((measurable_slicePath_integrand (τ := τ) hr hΨ hh)).aemeasurable]

/-- **The configuration integral as a path integral, for complex observables** ([LP] §5.1):
for measurable `Ψ` and `hₜ`, with finite `hₜ` and `hₜ^♯`,
`∫ Ψ(s, [a]) ∏ₜ hₜ(F^el_t) = ∫_{(s, a)} Ψ(s, [a]) ∏ₜ hₜ^♯(s_{t + τ} - s_t - [d a_t, 0])`. -/
theorem integral_eq_integral_slicePath [Fintype T] [Fintype Y] (hr : 0 < r)
    {Ψ : (T → Configuration e' r 1) × (T → CubicalCell Y (Fin n) 0 → AddCircle r) → ℂ}
    (hΨ : Measurable Ψ) {h : T → (CubicalCell Y (Fin n) 1 → ℝ) → ℝ≥0∞}
    (hh : ∀ t, Measurable (h t)) (hfin : ∀ t E, h t E ≠ ∞)
    (hfd : ∀ t c, fibreDensity e' r 1 (h t) c ≠ ∞) :
    ∫ c : Configuration (timeSteps τ e') r 1,
        Ψ ((fun t ↦ configurationSlice τ e' r 1 t c), fun t ↦ temporalPhase τ e' r t c) *
          ∏ t, (h t (temporalSlice t (fieldStrength (timeSteps τ e') r 1 c))).toReal =
      ∫ p, Ψ (p.1, fun t v ↦ (p.2 (t, v) : AddCircle r)) * ∏ t, (fibreDensity e' r 1 (h t)
          (p.1 (t + τ) - p.1 t - realShift e' r 1 (coboundary e' 0 fun v ↦ p.2 (t, v)))).toReal
        ∂((Measure.pi fun _ : T ↦ (volume : Measure (Configuration e' r 1))).prod
          (Measure.pi fun _ : T × CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r)) := by
  have hPL : Measurable fun c : Configuration (timeSteps τ e') r 1 ↦
      ((fun t ↦ configurationSlice τ e' r 1 t c), fun t ↦ temporalPhase τ e' r t c) :=
    (Measurable.of_eval fun t ↦ measurable_configurationSlice t).prodMk
      (Measurable.of_eval fun t ↦ measurable_temporalPhase t)
  have hPR : Measurable fun p : (T → Configuration e' r 1) × (T × CubicalCell Y (Fin n) 0 → ℝ) ↦
      (p.1, fun t v ↦ (p.2 (t, v) : AddCircle r)) :=
    measurable_fst.prodMk (Measurable.of_eval fun t ↦ Measurable.of_eval fun v ↦
      AddCircle.measurable_mk'.comp ((measurable_pi_apply (t, v)).comp measurable_snd))
  have hwL : Measurable fun c : Configuration (timeSteps τ e') r 1 ↦
      ∏ t, h t (temporalSlice t (fieldStrength (timeSteps τ e') r 1 c)) :=
    Finset.measurable_prod _ fun t _ ↦ (hh t).comp (measurable_temporalSlice_fieldStrength t)
  have hwR := measurable_slicePath_integrand (τ := τ) (e' := e')
    (Ψ := fun _ _ ↦ (1 : ℝ≥0∞)) hr measurable_const hh
  simp only [one_mul] at hwR
  have hmeq := map_withDensity_eq_map_withDensity_slicePath (τ := τ) (e' := e') hr hh
  have hL : ∫ x, Ψ x ∂(((volume : Measure (Configuration (timeSteps τ e') r 1)).withDensity fun c ↦
        ∏ t, h t (temporalSlice t (fieldStrength (timeSteps τ e') r 1 c))).map
      (fun c ↦ ((fun t ↦ configurationSlice τ e' r 1 t c), fun t ↦ temporalPhase τ e' r t c))) =
      ∫ c : Configuration (timeSteps τ e') r 1,
        Ψ ((fun t ↦ configurationSlice τ e' r 1 t c), fun t ↦ temporalPhase τ e' r t c) *
          ∏ t, (h t (temporalSlice t (fieldStrength (timeSteps τ e') r 1 c))).toReal := by
    rw [integral_map hPL.aemeasurable hΨ.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hwL (ae_of_all _ fun c ↦
        (ENNReal.prod_ne_top fun t _ ↦ hfin t _).lt_top)]
    refine integral_congr_ae (ae_of_all _ fun c ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_prod, Complex.real_smul, mul_comm]
  have hR : ∫ x, Ψ x ∂((((Measure.pi fun _ : T ↦ (volume : Measure (Configuration e' r 1))).prod
        (Measure.pi fun _ : T × CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r)).withDensity
        fun p ↦ ∏ t, fibreDensity e' r 1 (h t)
          (p.1 (t + τ) - p.1 t - realShift e' r 1 (coboundary e' 0 fun v ↦ p.2 (t, v)))).map
      (fun p ↦ (p.1, fun t v ↦ (p.2 (t, v) : AddCircle r)))) =
      ∫ p, Ψ (p.1, fun t v ↦ (p.2 (t, v) : AddCircle r)) * ∏ t, (fibreDensity e' r 1 (h t)
          (p.1 (t + τ) - p.1 t - realShift e' r 1 (coboundary e' 0 fun v ↦ p.2 (t, v)))).toReal
        ∂((Measure.pi fun _ : T ↦ (volume : Measure (Configuration e' r 1))).prod
          (Measure.pi fun _ : T × CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r)) := by
    rw [integral_map hPR.aemeasurable hΨ.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hwR (ae_of_all _ fun p ↦
        (ENNReal.prod_ne_top fun t _ ↦ hfd t _).lt_top)]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_prod, Complex.real_smul, mul_comm]
  rw [← hL, ← hR, hmeq]

theorem measurable_slicePath_step [Finite Y] (hr : 0 < r) (t : T) :
    Measurable fun p : (T → Configuration e' r 1) × (T × CubicalCell Y (Fin n) 0 → ℝ) ↦
      p.1 (t + τ) - p.1 t - realShift e' r 1 (coboundary e' 0 fun v ↦ p.2 (t, v)) := by
  have := Fintype.ofFinite Y
  have hsub := measurable_sub_configuration (e := e') (k := 1) hr.ne'
  have h1 : Measurable fun p : (T → Configuration e' r 1) × (T × CubicalCell Y (Fin n) 0 → ℝ) ↦
      p.1 (t + τ) - p.1 t :=
    hsub.comp (f := fun p : (T → Configuration e' r 1) × (T × CubicalCell Y (Fin n) 0 → ℝ) ↦
      (p.1 (t + τ), p.1 t)) (by fun_prop)
  have h2 : Measurable fun p : (T → Configuration e' r 1) × (T × CubicalCell Y (Fin n) 0 → ℝ) ↦
      realShift e' r 1 (coboundary e' 0 fun v ↦ p.2 (t, v)) :=
    (measurable_realShift (e := e') (r := r) (k := 1)).comp
      ((coboundaryₗ ℝ (R := ℝ) e' 0).continuous_of_finiteDimensional.measurable.comp
        (Measurable.of_eval fun v ↦ (measurable_pi_apply (t, v)).comp measurable_snd))
  exact hsub.comp (h1.prodMk h2)

/-- **The configuration integral as a path integral, with complex electric factors** ([LP] §5.1;
the twisted electric kernels of [TP] `eq:interacting-zero-flux-Bloch`): for measurable `Ψ` and
measurable complex `hₜ` with finite `‖hₜ‖^♯`, if `‖Ψ‖ ∏ₜ ‖hₜ(F^el_t)‖` has finite integral, then

`∫ Ψ(s, [a]) ∏ₜ hₜ(F^el_t) = ∫_{(s, a)} Ψ(s, [a]) ∏ₜ hₜ^♯(s_{t + τ} - s_t - [d a_t, 0])`,

with the complex fibre densities `cfibreDensity`. The nonnegative parts of the `hₜ`
(`Complex.nnPart`) reduce it to `integral_eq_integral_slicePath`. -/
theorem integral_eq_integral_slicePath_cfibreDensity [Fintype T] [Fintype Y] (hr : 0 < r)
    {Ψ : (T → Configuration e' r 1) × (T → CubicalCell Y (Fin n) 0 → AddCircle r) → ℂ}
    (hΨ : Measurable Ψ) {h : T → (CubicalCell Y (Fin n) 1 → ℝ) → ℂ}
    (hh : ∀ t, Measurable (h t)) (hfd : ∀ t c, fibreDensity e' r 1 (fun x ↦ ‖h t x‖ₑ) c ≠ ∞)
    (hint : ∫⁻ c : Configuration (timeSteps τ e') r 1,
      ‖Ψ ((fun t ↦ configurationSlice τ e' r 1 t c), fun t ↦ temporalPhase τ e' r t c)‖ₑ *
        ∏ t, ‖h t (temporalSlice t (fieldStrength (timeSteps τ e') r 1 c))‖ₑ ≠ ∞) :
    ∫ c : Configuration (timeSteps τ e') r 1,
        Ψ ((fun t ↦ configurationSlice τ e' r 1 t c), fun t ↦ temporalPhase τ e' r t c) *
          ∏ t, h t (temporalSlice t (fieldStrength (timeSteps τ e') r 1 c)) =
      ∫ p, Ψ (p.1, fun t v ↦ (p.2 (t, v) : AddCircle r)) * ∏ t, cfibreDensity e' r 1 (h t)
          (p.1 (t + τ) - p.1 t - realShift e' r 1 (coboundary e' 0 fun v ↦ p.2 (t, v)))
        ∂((Measure.pi fun _ : T ↦ (volume : Measure (Configuration e' r 1))).prod
          (Measure.pi fun _ : T × CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r)) := by
  classical
  set P : T → Fin 4 → (CubicalCell Y (Fin n) 1 → ℝ) → ℝ≥0∞ :=
    fun t j x ↦ Complex.nnPart (h t x) j with hPdef
  have hPm : ∀ t j, Measurable (P t j) := fun t j ↦ (Complex.measurable_nnPart j).comp (hh t)
  have hPfin : ∀ t j x, P t j x ≠ ∞ := fun t j x ↦ Complex.nnPart_ne_top _ _
  have hPle : ∀ t j x, P t j x ≤ ‖h t x‖ₑ := fun t j x ↦ Complex.nnPart_le_enorm _ _
  have hPfd : ∀ t j c, fibreDensity e' r 1 (P t j) c ≠ ∞ := fun t j c ↦
    ne_top_of_le_ne_top (hfd t c) (fibreDensity_mono hr.ne' (hPle t j) c)
  set sl : Configuration (timeSteps τ e') r 1 →
      (T → Configuration e' r 1) × (T → CubicalCell Y (Fin n) 0 → AddCircle r) :=
    fun c ↦ ((fun t ↦ configurationSlice τ e' r 1 t c), fun t ↦ temporalPhase τ e' r t c)
  have hsl : Measurable sl :=
    (Measurable.of_eval fun t ↦ measurable_configurationSlice t).prodMk
      (Measurable.of_eval fun t ↦ measurable_temporalPhase t)
  set E : T → Configuration (timeSteps τ e') r 1 → CubicalCell Y (Fin n) 1 → ℝ :=
    fun t c ↦ temporalSlice t (fieldStrength (timeSteps τ e') r 1 c)
  have hE : ∀ t, Measurable (E t) := fun t ↦ measurable_temporalSlice_fieldStrength t
  set pr : (T → Configuration e' r 1) × (T × CubicalCell Y (Fin n) 0 → ℝ) →
      (T → Configuration e' r 1) × (T → CubicalCell Y (Fin n) 0 → AddCircle r) :=
    fun p ↦ (p.1, fun t v ↦ (p.2 (t, v) : AddCircle r))
  have hpr : Measurable pr :=
    measurable_fst.prodMk (Measurable.of_eval fun t ↦ Measurable.of_eval fun v ↦
      AddCircle.measurable_mk'.comp ((measurable_pi_apply (t, v)).comp measurable_snd))
  set x : T → (T → Configuration e' r 1) × (T × CubicalCell Y (Fin n) 0 → ℝ) →
      Configuration e' r 1 :=
    fun t p ↦ p.1 (t + τ) - p.1 t - realShift e' r 1 (coboundary e' 0 fun v ↦ p.2 (t, v))
  have hx : ∀ t, Measurable (x t) := fun t ↦ measurable_slicePath_step hr t
  set μP := (Measure.pi fun _ : T ↦ (volume : Measure (Configuration e' r 1))).prod
    (Measure.pi fun _ : T × CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r)
  -- the expansions into the nonnegative parts
  have hexpL : ∀ c, Ψ (sl c) * ∏ t, h t (E t c) = ∑ f : T → Fin 4,
      (∏ t, Complex.nnPartCoeff (f t)) *
        (Ψ (sl c) * ((∏ t, (P t (f t) (E t c)).toReal : ℝ) : ℂ)) := fun c ↦ by
    conv_lhs => rw [show (∏ t, h t (E t c)) = ∏ t, ∑ j, Complex.nnPartCoeff j *
        ((P t j (E t c)).toReal : ℂ) from Finset.prod_congr rfl fun t _ ↦
          (Complex.sum_nnPartCoeff_mul_nnPart _).symm]
    rw [Fintype.prod_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [Finset.prod_mul_distrib, Complex.ofReal_prod]
    ring
  have hexpR : ∀ p, Ψ (pr p) * ∏ t, cfibreDensity e' r 1 (h t) (x t p) = ∑ f : T → Fin 4,
      (∏ t, Complex.nnPartCoeff (f t)) *
        (Ψ (pr p) * ((∏ t, (fibreDensity e' r 1 (P t (f t)) (x t p)).toReal : ℝ) : ℂ)) :=
    fun p ↦ by
      conv_lhs => rw [show (∏ t, cfibreDensity e' r 1 (h t) (x t p)) = ∏ t, ∑ j,
          Complex.nnPartCoeff j * ((fibreDensity e' r 1 (P t j) (x t p)).toReal : ℂ) from
        Finset.prod_congr rfl fun t _ ↦ cfibreDensity_eq_sum_nnPart hr.ne' _ (hfd t _)]
      rw [Fintype.prod_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      rw [Finset.prod_mul_distrib, Complex.ofReal_prod]
      ring
  -- integrability of the terms
  have hnormL : ∀ (f : T → Fin 4) c,
      ‖Ψ (sl c) * ((∏ t, (P t (f t) (E t c)).toReal : ℝ) : ℂ)‖ₑ =
        ‖Ψ (sl c)‖ₑ * ∏ t, P t (f t) (E t c) := fun f c ↦ by
    rw [enorm_mul, enorm_complex_ofReal, abs_of_nonneg (Finset.prod_nonneg fun t _ ↦
      ENNReal.toReal_nonneg), ENNReal.ofReal_prod_of_nonneg fun t _ ↦ ENNReal.toReal_nonneg]
    simp only [ENNReal.ofReal_toReal (hPfin _ _ _)]
  have hintL : ∀ f : T → Fin 4, Integrable fun c ↦
      Ψ (sl c) * ((∏ t, (P t (f t) (E t c)).toReal : ℝ) : ℂ) := fun f ↦ by
    refine ⟨((hΨ.comp hsl).mul (Complex.measurable_ofReal.comp (Finset.measurable_prod _
      fun t _ ↦ ((hPm t (f t)).comp (hE t)).ennreal_toReal))).aestronglyMeasurable, ?_⟩
    refine (lintegral_mono fun c ↦ ?_).trans_lt hint.lt_top
    rw [hnormL]
    exact mul_le_mul_right (Finset.prod_le_prod fun t _ ↦ hPle t (f t) _) _
  have hintR : ∀ f : T → Fin 4, Integrable (fun p ↦
      Ψ (pr p) * ((∏ t, (fibreDensity e' r 1 (P t (f t)) (x t p)).toReal : ℝ) : ℂ)) μP :=
    fun f ↦ by
      refine ⟨((hΨ.comp hpr).mul (Complex.measurable_ofReal.comp (Finset.measurable_prod _
        fun t _ ↦ ((measurable_fibreDensity (hPm t (f t))).comp (hx t)).ennreal_toReal))
        ).aestronglyMeasurable, ?_⟩
      have hΨ' : Measurable (Function.uncurry fun (s : T → Configuration e' r 1)
          (θ : T → CubicalCell Y (Fin n) 0 → AddCircle r) ↦ ‖Ψ (s, θ)‖ₑ) := hΨ.enorm
      have hpath := lintegral_eq_lintegral_slicePath (τ := τ) hr hΨ'
        (h := fun t ↦ P t (f t)) fun t ↦ hPm t (f t)
      rw [← lintegral_prod _ (measurable_slicePath_integrand (τ := τ) hr hΨ'
        fun t ↦ hPm t (f t)).aemeasurable] at hpath
      have heq : ∀ p, ‖Ψ (pr p) * ((∏ t, (fibreDensity e' r 1 (P t (f t)) (x t p)).toReal : ℝ) :
          ℂ)‖ₑ = ‖Ψ (pr p)‖ₑ * ∏ t, fibreDensity e' r 1 (P t (f t)) (x t p) := fun p ↦ by
        rw [enorm_mul, enorm_complex_ofReal, abs_of_nonneg (Finset.prod_nonneg fun t _ ↦
          ENNReal.toReal_nonneg), ENNReal.ofReal_prod_of_nonneg fun t _ ↦ ENNReal.toReal_nonneg]
        simp only [ENNReal.ofReal_toReal (hPfd _ _ _)]
      change ∫⁻ p, ‖Ψ (pr p) * ((∏ t, (fibreDensity e' r 1 (P t (f t)) (x t p)).toReal : ℝ) :
        ℂ)‖ₑ ∂μP < ∞
      simp only [heq]
      change ∫⁻ p, ‖Ψ (p.1, fun t v ↦ (p.2 (t, v) : AddCircle r))‖ₑ * ∏ t, fibreDensity e' r 1
        (P t (f t)) (p.1 (t + τ) - p.1 t - realShift e' r 1 (coboundary e' 0 fun v ↦ p.2 (t, v)))
          ∂μP < ∞
      rw [← hpath]
      refine (lintegral_mono fun c ↦ ?_).trans_lt hint.lt_top
      exact mul_le_mul_right (Finset.prod_le_prod fun t _ ↦ hPle t (f t) _) _
  -- assemble
  change ∫ c, Ψ (sl c) * ∏ t, h t (E t c) = ∫ p, Ψ (pr p) * ∏ t,
    cfibreDensity e' r 1 (h t) (x t p) ∂μP
  simp only [hexpL, hexpR]
  rw [integral_finsetSum _ fun f _ ↦ (hintL f).const_mul _,
    integral_finsetSum _ fun f _ ↦ (hintR f).const_mul _]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [integral_const_mul, integral_const_mul]
  congr 1
  exact integral_eq_integral_slicePath (τ := τ) hr hΨ (h := fun t ↦ P t (f t))
    (fun t ↦ hPm t (f t)) (fun t ↦ hPfin t (f t)) fun t ↦ hPfd t (f t)

end Path

end AbelianGauge
