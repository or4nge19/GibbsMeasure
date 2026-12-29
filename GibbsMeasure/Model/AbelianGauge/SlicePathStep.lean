/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SlicePath
public import GibbsMeasure.Model.AbelianGauge.FluxSectorPath

/-!
# The slice path integral with step weights depending on the slices

`SlicePath` writes `∫ Ψ(s, [a]) ∏ₜ hₜ(F^el_t)` as a path integral with the fibre densities `hₜ^♯`
between consecutive slices. A local insertion at a link plane reads, at its step `t`, the electric
field `F^el_t` together with the two slices `s_t`, `s_{t + τ}` and the temporal phases `[a_t]`: the
inserted kernel of [LP1, eq:diag-kernel-insertion] at the path variables is
`G[k](A_t + d a_t + F^el_t, A_t, a_t)` (`liftRead_latticeInsKernel_eq`). This file extends the path
integral to **step weights** `hₜ(s_t, s_{t + τ}, [a_t], F^el_t)`: given the slices and the temporal
potentials the electric integers range over the fibre of each step, and the step weight is summed
over that fibre with its slice arguments fixed,

`∫ Ψ(s, [a]) ∏ₜ hₜ(s_t, s_{t + τ}, [a_t], F^el_t) =
  ∫_{s ∈ G^T} ∫_{a ∈ [0, r)^{T × Y⁰}} Ψ(s, [a])
    ∏ₜ hₜ(s_t, s_{t + τ}, [a_t], ·)^♯(s_{t + τ} - s_t - [d a_t, 0])`

(`lintegral_eq_lintegral_slicePath_step`). This is the bosonic half of the path integral behind
[LP1, eq:diag-mixed-trace]; `lintegral_eq_lintegral_slicePath` is the case of step weights not
reading the slices.

## Main results

* `measurable_fibreDensity_uncurry`: the fibre density of a measurable family is jointly
  measurable (through the box representatives).
* `lintegral_eq_lintegral_slicePath_step`; the identity of measures
  `map_withDensity_eq_map_withDensity_slicePath_step`; for complex observables
  `integral_eq_integral_slicePath_step` and, with complex step weights and complex fibre densities,
  `integral_eq_integral_slicePath_step_cfibreDensity`, and its path side is integrable
  (`integrable_slicePath_step_cfibreDensity`).
* `integral_eq_integral_sectorPath_slice_step`: on `T × ∏ ℤ/mᵢ`, the same over the σ₀-unfolded
  paths of [LP1, §5.1], the step weights periodized over `Γ_s` at the slices `[A_t, s(w)]`.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §5.1 and §7.2 (proof of prop:diag-coordinate-insertions).
-/

@[expose] public section

open MeasureTheory CubicalCochain CubicalCell Set
open scoped ENNReal

namespace AbelianGauge

section Family

variable {X ι : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι] {e : ι → X}
  {r : ℝ} {k : ℕ}

/-- **The fibre density of a measurable family is jointly measurable**: through the box
representatives, `h_p^♯(c) = ∑_{n : d n = z} h_p(A + r n)` at `(A, z) = boxRep c`. -/
theorem measurable_fibreDensity_uncurry (hr : r ≠ 0) {P : Type*} [MeasurableSpace P]
    {h : P → (CubicalCell X ι k → ℝ) → ℝ≥0∞} (hh : Measurable (Function.uncurry h)) :
    Measurable fun q : P × Configuration e r k ↦ fibreDensity e r k (h q.1) q.2 := by
  have hrep : ∀ q : P × Configuration e r k, fibreDensity e r k (h q.1) q.2 =
      ∑' n : CubicalCell X ι k → ℤ,
        if ((boxRep e r k q.2).2 : CubicalCell X ι (k + 1) → ℤ) = coboundary e k n then
          h q.1 (fun b ↦ (boxRep e r k q.2).1 b + r * n b) else 0 := fun q ↦ by
    conv_lhs => rw [← mk_boxRep (e := e) (r := r) (k := k) q.2]
    exact fibreDensity_mk hr (h q.1) _ _
  simp only [hrep]
  have hb := measurable_boxRep (e := e) (k := k) hr
  refine Measurable.tsum fun n ↦ Measurable.ite ?_ ?_ measurable_const
  · exact measurableSet_eq_fun ((measurable_of_countable _).comp
      (measurable_snd.comp (hb.comp measurable_snd))) measurable_const
  · refine hh.comp (measurable_fst.prodMk (measurable_pi_iff.2 fun b ↦ ?_))
    exact ((measurable_pi_apply b).comp (measurable_fst.comp (hb.comp measurable_snd))).add
      measurable_const

end Family

section Path

variable {T Y : Type*} [AddCommGroup T] [AddCommGroup Y] {n : ℕ} {τ : T}
  {e' : Fin n → Y} {r : ℝ}

theorem measurable_slicePath_step_integrand [Fintype T] [Fintype Y] (hr : 0 < r)
    {Ψ : (T → Configuration e' r 1) → (T → CubicalCell Y (Fin n) 0 → AddCircle r) → ℝ≥0∞}
    (hΨ : Measurable (Function.uncurry Ψ))
    {h : T → ((Configuration e' r 1 × Configuration e' r 1) ×
      (CubicalCell Y (Fin n) 0 → AddCircle r)) → (CubicalCell Y (Fin n) 1 → ℝ) → ℝ≥0∞}
    (hh : ∀ t, Measurable (Function.uncurry (h t))) :
    Measurable fun p : (T → Configuration e' r 1) × (T × CubicalCell Y (Fin n) 0 → ℝ) ↦
      Ψ p.1 (fun t v ↦ (p.2 (t, v) : AddCircle r)) * ∏ t, fibreDensity e' r 1
        (h t ((p.1 t, p.1 (t + τ)), fun v ↦ (p.2 (t, v) : AddCircle r)))
        (p.1 (t + τ) - p.1 t - realShift e' r 1 (coboundary e' 0 fun v ↦ p.2 (t, v))) := by
  have hθ : Measurable fun p : (T → Configuration e' r 1) × (T × CubicalCell Y (Fin n) 0 → ℝ) ↦
      fun t (v : CubicalCell Y (Fin n) 0) ↦ (p.2 (t, v) : AddCircle r) :=
    Measurable.of_eval fun t ↦ Measurable.of_eval fun v ↦
      AddCircle.measurable_mk'.comp ((measurable_pi_apply (t, v)).comp measurable_snd)
  refine (hΨ.comp (measurable_fst.prodMk hθ)).mul (Finset.measurable_prod _ fun t _ ↦ ?_)
  have hf := measurable_fibreDensity_uncurry (e := e') (k := 1) hr.ne' (hh t)
  refine hf.comp (Measurable.prodMk ?_ (measurable_slicePath_step hr t))
  exact (((measurable_pi_apply t).comp measurable_fst).prodMk
    ((measurable_pi_apply (t + τ)).comp measurable_fst)).prodMk ((measurable_pi_apply t).comp hθ)

/-- **The configuration integral as a path integral, with step weights reading the slices**
([LP1, §5.1, §7.2]): for measurable `Ψ, hₜ ≥ 0`,
`∫ Ψ(s, [a]) ∏ₜ hₜ(s_t, s_{t + τ}, [a_t], F^el_t) = ∫_{s ∈ G^T} ∫_{a ∈ [0, r)^{T × Y⁰}} Ψ(s, [a])
  ∏ₜ hₜ(s_t, s_{t + τ}, [a_t], ·)^♯(s_{t + τ} - s_t - [d a_t, 0])`. -/
theorem lintegral_eq_lintegral_slicePath_step [Fintype T] [Fintype Y] (hr : 0 < r)
    {Ψ : (T → Configuration e' r 1) → (T → CubicalCell Y (Fin n) 0 → AddCircle r) → ℝ≥0∞}
    (hΨ : Measurable (Function.uncurry Ψ))
    {h : T → ((Configuration e' r 1 × Configuration e' r 1) ×
      (CubicalCell Y (Fin n) 0 → AddCircle r)) → (CubicalCell Y (Fin n) 1 → ℝ) → ℝ≥0∞}
    (hh : ∀ t, Measurable (Function.uncurry (h t))) :
    ∫⁻ c : Configuration (timeSteps τ e') r 1,
        Ψ (fun t ↦ configurationSlice τ e' r 1 t c) (fun t ↦ temporalPhase τ e' r t c) *
          ∏ t, h t ((configurationSlice τ e' r 1 t c, configurationSlice τ e' r 1 (t + τ) c),
            temporalPhase τ e' r t c) (temporalSlice t (fieldStrength (timeSteps τ e') r 1 c)) =
      ∫⁻ s : T → Configuration e' r 1, ∫⁻ a : T × CubicalCell Y (Fin n) 0 → ℝ,
        Ψ s (fun t v ↦ (a (t, v) : AddCircle r)) * ∏ t, fibreDensity e' r 1
          (h t ((s t, s (t + τ)), fun v ↦ (a (t, v) : AddCircle r)))
          (s (t + τ) - s t - realShift e' r 1 (coboundary e' 0 fun v ↦ a (t, v)))
        ∂(Measure.pi fun _ ↦ boxMeasure₁ r) ∂(Measure.pi fun _ ↦ volume) := by
  classical
  have hsl : ∀ t, Measurable fun c : Configuration (timeSteps τ e') r 1 ↦
      ((configurationSlice τ e' r 1 t c, configurationSlice τ e' r 1 (t + τ) c),
        temporalPhase τ e' r t c) := fun t ↦
    ((measurable_configurationSlice t).prodMk (measurable_configurationSlice (t + τ))).prodMk
      (measurable_temporalPhase t)
  have hΦ : Measurable fun c : Configuration (timeSteps τ e') r 1 ↦
      Ψ (fun t ↦ configurationSlice τ e' r 1 t c) (fun t ↦ temporalPhase τ e' r t c) *
        ∏ t, h t ((configurationSlice τ e' r 1 t c, configurationSlice τ e' r 1 (t + τ) c),
          temporalPhase τ e' r t c) (temporalSlice t (fieldStrength (timeSteps τ e') r 1 c)) :=
    (hΨ.comp ((Measurable.of_eval fun t ↦ measurable_configurationSlice t).prodMk
      (Measurable.of_eval fun t ↦ measurable_temporalPhase t))).mul
      (Finset.measurable_prod _ fun t _ ↦ (hh t).comp
        ((hsl t).prodMk (measurable_temporalSlice_fieldStrength t)))
  have hG := measurable_slicePath_step_integrand (τ := τ) hr hΨ hh
  rw [lintegral_eq_tsum_isSliceFlux hΦ, lintegral_pi_eq_tsum hr hG.lintegral_prod_right']
  -- the integrand at a representative path, as a sum over the electric integers
  set H : (T → cocycles ℤ e' 2) × (T → CubicalCell Y (Fin n) 1 → ℤ) →
      (T → CubicalCell Y (Fin n) 1 → ℝ) → (T × CubicalCell Y (Fin n) 0 → ℝ) → ℝ≥0∞ :=
    fun q A a ↦ Ψ (fun t ↦ ((A t, q.1 t) : Configuration e' r 1))
      (fun t v ↦ (a (t, v) : AddCircle r)) * ∏ t,
        if ((q.1 (t + τ) : CubicalCell Y (Fin n) 2 → ℤ) - q.1 t) = coboundary e' 1 (q.2 t) then
          h t ((((A t, q.1 t) : Configuration e' r 1),
            ((A (t + τ), q.1 (t + τ)) : Configuration e' r 1)),
              fun v ↦ (a (t, v) : AddCircle r))
            (fun b ↦ A (t + τ) b - A t b - coboundary e' 0 (fun v ↦ a (t, v)) b + r * q.2 t b)
        else 0 with hHdef
  have hexp : ∀ (z : T → cocycles ℤ e' 2) (A : T → CubicalCell Y (Fin n) 1 → ℝ)
      (a : T × CubicalCell Y (Fin n) 0 → ℝ),
      Ψ (fun t ↦ ((A t, z t) : Configuration e' r 1)) (fun t v ↦ (a (t, v) : AddCircle r)) *
        ∏ t, fibreDensity e' r 1 (h t ((((A t, z t) : Configuration e' r 1),
            ((A (t + τ), z (t + τ)) : Configuration e' r 1)), fun v ↦ (a (t, v) : AddCircle r)))
          (((A (t + τ), z (t + τ)) : Configuration e' r 1) - ((A t, z t) : Configuration e' r 1) -
            realShift e' r 1 (coboundary e' 0 fun v ↦ a (t, v))) =
        ∑' nn : T → CubicalCell Y (Fin n) 1 → ℤ, H (z, nn) A a := fun z A a ↦ by
    simp only [hHdef]
    rw [ENNReal.tsum_mul_left]
    congr 1
    rw [ENNReal.tsum_pi_prod_eq_prod_tsum (fun t (m : CubicalCell Y (Fin n) 1 → ℤ) ↦
      if ((z (t + τ) : CubicalCell Y (Fin n) 2 → ℤ) - z t) = coboundary e' 1 m then
        h t ((((A t, z t) : Configuration e' r 1),
          ((A (t + τ), z (t + τ)) : Configuration e' r 1)), fun v ↦ (a (t, v) : AddCircle r))
          (fun b ↦ A (t + τ) b - A t b - coboundary e' 0 (fun v ↦ a (t, v)) b + r * m b)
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
    have hθ : Measurable fun p : (T → CubicalCell Y (Fin n) 1 → ℝ) ×
        (T × CubicalCell Y (Fin n) 0 → ℝ) ↦
          fun t (v : CubicalCell Y (Fin n) 0) ↦ (p.2 (t, v) : AddCircle r) :=
      Measurable.of_eval fun t ↦ Measurable.of_eval fun v ↦ AddCircle.measurable_mk'.comp
        ((measurable_pi_apply (t, v)).comp measurable_snd)
    have hs : ∀ t, Measurable fun p : (T → CubicalCell Y (Fin n) 1 → ℝ) ×
        (T × CubicalCell Y (Fin n) 0 → ℝ) ↦ ((p.1 t, q.1 t) : Configuration e' r 1) := fun t ↦
      measurable_mk.comp (((measurable_pi_apply t).comp measurable_fst).prodMk measurable_const)
    refine (hΨ.comp ((Measurable.of_eval fun t ↦ hs t).prodMk hθ)).mul
      (Finset.measurable_prod _ fun t _ ↦ ?_)
    by_cases hc : ((q.1 (t + τ) : CubicalCell Y (Fin n) 2 → ℤ) - q.1 t) =
      coboundary e' 1 (q.2 t)
    · simp only [hc, ite_true]
      refine (hh t).comp (Measurable.prodMk (((hs t).prodMk (hs (t + τ))).prodMk
        ((measurable_pi_apply t).comp hθ)) (Measurable.of_eval fun b ↦ ?_))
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
          h t ((((A t, q.1 t) : Configuration e' r 1),
            ((A (t + τ), q.1 (t + τ)) : Configuration e' r 1)),
              fun v ↦ (a (t, v) : AddCircle r))
            (fun b ↦ A (t + τ) b - A t b - coboundary e' 0 (fun v ↦ a (t, v)) b +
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

/-- **The step-weight path integral as an identity of measures**: the image of
`∏ₜ hₜ(s_t, s_{t + τ}, [a_t], F^el_t) · vol` under `c ↦ (slices, temporal phases)` is the image of
`∏ₜ hₜ(s_t, s_{t + τ}, [a_t], ·)^♯(s_{t + τ} - s_t - [d a_t, 0]) · (vol^T ⊗ [0, r)^{T × Y⁰})` under
`(s, a) ↦ (s, [a])`. -/
theorem map_withDensity_eq_map_withDensity_slicePath_step [Fintype T] [Fintype Y] (hr : 0 < r)
    {h : T → ((Configuration e' r 1 × Configuration e' r 1) ×
      (CubicalCell Y (Fin n) 0 → AddCircle r)) → (CubicalCell Y (Fin n) 1 → ℝ) → ℝ≥0∞}
    (hh : ∀ t, Measurable (Function.uncurry (h t))) :
    ((volume : Measure (Configuration (timeSteps τ e') r 1)).withDensity fun c ↦
        ∏ t, h t ((configurationSlice τ e' r 1 t c, configurationSlice τ e' r 1 (t + τ) c),
          temporalPhase τ e' r t c) (temporalSlice t (fieldStrength (timeSteps τ e') r 1 c))).map
      (fun c ↦ ((fun t ↦ configurationSlice τ e' r 1 t c), fun t ↦ temporalPhase τ e' r t c)) =
    (((Measure.pi fun _ : T ↦ (volume : Measure (Configuration e' r 1))).prod
        (Measure.pi fun _ : T × CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r)).withDensity
        fun p ↦ ∏ t, fibreDensity e' r 1
          (h t ((p.1 t, p.1 (t + τ)), fun v ↦ (p.2 (t, v) : AddCircle r)))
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
  ext A hA
  rw [Measure.map_apply hPL hA, Measure.map_apply hPR hA, withDensity_apply _ (hPL hA),
    withDensity_apply _ (hPR hA), ← lintegral_indicator (hPL hA),
    ← lintegral_indicator (hPR hA)]
  simp only [indicator_preimage_eq_mul]
  have hΨ : Measurable (Function.uncurry fun s θ ↦ A.indicator
      (1 : (T → Configuration e' r 1) × (T → CubicalCell Y (Fin n) 0 → AddCircle r) → ℝ≥0∞)
        (s, θ)) := (measurable_one.indicator hA)
  rw [lintegral_eq_lintegral_slicePath_step hr hΨ hh, lintegral_prod _
    ((measurable_slicePath_step_integrand (τ := τ) hr hΨ hh)).aemeasurable]

/-- **The step-weight path integral for complex observables** with real step weights: for
measurable `Ψ` and finite `hₜ ≥ 0` with finite fibre densities,
`∫ Ψ(s, [a]) ∏ₜ hₜ(s_t, s_{t + τ}, [a_t], F^el_t) =
  ∫_{(s, a)} Ψ(s, [a]) ∏ₜ hₜ(s_t, s_{t + τ}, [a_t], ·)^♯(s_{t + τ} - s_t - [d a_t, 0])`. -/
theorem integral_eq_integral_slicePath_step [Fintype T] [Fintype Y] (hr : 0 < r)
    {Ψ : (T → Configuration e' r 1) × (T → CubicalCell Y (Fin n) 0 → AddCircle r) → ℂ}
    (hΨ : Measurable Ψ)
    {h : T → ((Configuration e' r 1 × Configuration e' r 1) ×
      (CubicalCell Y (Fin n) 0 → AddCircle r)) → (CubicalCell Y (Fin n) 1 → ℝ) → ℝ≥0∞}
    (hh : ∀ t, Measurable (Function.uncurry (h t))) (hfin : ∀ t q E, h t q E ≠ ∞)
    (hfd : ∀ t q c, fibreDensity e' r 1 (h t q) c ≠ ∞) :
    ∫ c : Configuration (timeSteps τ e') r 1,
        Ψ ((fun t ↦ configurationSlice τ e' r 1 t c), fun t ↦ temporalPhase τ e' r t c) *
          ∏ t, (h t ((configurationSlice τ e' r 1 t c, configurationSlice τ e' r 1 (t + τ) c),
            temporalPhase τ e' r t c)
              (temporalSlice t (fieldStrength (timeSteps τ e') r 1 c))).toReal =
      ∫ p, Ψ (p.1, fun t v ↦ (p.2 (t, v) : AddCircle r)) * ∏ t, (fibreDensity e' r 1
          (h t ((p.1 t, p.1 (t + τ)), fun v ↦ (p.2 (t, v) : AddCircle r)))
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
      ∏ t, h t ((configurationSlice τ e' r 1 t c, configurationSlice τ e' r 1 (t + τ) c),
        temporalPhase τ e' r t c) (temporalSlice t (fieldStrength (timeSteps τ e') r 1 c)) :=
    Finset.measurable_prod _ fun t _ ↦ (hh t).comp
      ((((measurable_configurationSlice t).prodMk (measurable_configurationSlice (t + τ))).prodMk
        (measurable_temporalPhase t)).prodMk (measurable_temporalSlice_fieldStrength t))
  have hwR := measurable_slicePath_step_integrand (τ := τ) (e' := e')
    (Ψ := fun _ _ ↦ (1 : ℝ≥0∞)) hr measurable_const hh
  simp only [one_mul] at hwR
  have hmeq := map_withDensity_eq_map_withDensity_slicePath_step (τ := τ) (e' := e') hr hh
  have hL : ∫ x, Ψ x ∂(((volume : Measure (Configuration (timeSteps τ e') r 1)).withDensity
        fun c ↦ ∏ t, h t ((configurationSlice τ e' r 1 t c,
          configurationSlice τ e' r 1 (t + τ) c), temporalPhase τ e' r t c)
            (temporalSlice t (fieldStrength (timeSteps τ e') r 1 c))).map
      (fun c ↦ ((fun t ↦ configurationSlice τ e' r 1 t c), fun t ↦ temporalPhase τ e' r t c))) =
      ∫ c : Configuration (timeSteps τ e') r 1,
        Ψ ((fun t ↦ configurationSlice τ e' r 1 t c), fun t ↦ temporalPhase τ e' r t c) *
          ∏ t, (h t ((configurationSlice τ e' r 1 t c, configurationSlice τ e' r 1 (t + τ) c),
            temporalPhase τ e' r t c)
              (temporalSlice t (fieldStrength (timeSteps τ e') r 1 c))).toReal := by
    rw [integral_map hPL.aemeasurable hΨ.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hwL (ae_of_all _ fun c ↦
        (ENNReal.prod_ne_top fun t _ ↦ hfin t _ _).lt_top)]
    refine integral_congr_ae (ae_of_all _ fun c ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_prod, Complex.real_smul, mul_comm]
  have hR : ∫ x, Ψ x ∂((((Measure.pi fun _ : T ↦ (volume : Measure (Configuration e' r 1))).prod
        (Measure.pi fun _ : T × CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r)).withDensity
        fun p ↦ ∏ t, fibreDensity e' r 1
          (h t ((p.1 t, p.1 (t + τ)), fun v ↦ (p.2 (t, v) : AddCircle r)))
          (p.1 (t + τ) - p.1 t - realShift e' r 1 (coboundary e' 0 fun v ↦ p.2 (t, v)))).map
      (fun p ↦ (p.1, fun t v ↦ (p.2 (t, v) : AddCircle r)))) =
      ∫ p, Ψ (p.1, fun t v ↦ (p.2 (t, v) : AddCircle r)) * ∏ t, (fibreDensity e' r 1
          (h t ((p.1 t, p.1 (t + τ)), fun v ↦ (p.2 (t, v) : AddCircle r)))
          (p.1 (t + τ) - p.1 t - realShift e' r 1 (coboundary e' 0 fun v ↦ p.2 (t, v)))).toReal
        ∂((Measure.pi fun _ : T ↦ (volume : Measure (Configuration e' r 1))).prod
          (Measure.pi fun _ : T × CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r)) := by
    rw [integral_map hPR.aemeasurable hΨ.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hwR (ae_of_all _ fun p ↦
        (ENNReal.prod_ne_top fun t _ ↦ hfd t _ _).lt_top)]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_prod, Complex.real_smul, mul_comm]
  rw [← hL, ← hR, hmeq]

/-- **The step-weight path integral with complex step weights** ([LP1, §5.1, §7.2]): for
measurable `Ψ` and measurable complex `hₜ` with finite `‖hₜ(q, ·)‖^♯`, if
`‖Ψ‖ ∏ₜ ‖hₜ(s_t, s_{t + τ}, [a_t], F^el_t)‖` has finite integral, then
`∫ Ψ(s, [a]) ∏ₜ hₜ(s_t, s_{t + τ}, [a_t], F^el_t) =
  ∫_{(s, a)} Ψ(s, [a]) ∏ₜ hₜ(s_t, s_{t + τ}, [a_t], ·)^♯(s_{t + τ} - s_t - [d a_t, 0])`,
with the complex fibre densities; the nonnegative parts of the `hₜ` (`Complex.nnPart`) reduce it to
`integral_eq_integral_slicePath_step`. -/
theorem integral_eq_integral_slicePath_step_cfibreDensity [Fintype T] [Fintype Y] (hr : 0 < r)
    {Ψ : (T → Configuration e' r 1) × (T → CubicalCell Y (Fin n) 0 → AddCircle r) → ℂ}
    (hΨ : Measurable Ψ)
    {h : T → ((Configuration e' r 1 × Configuration e' r 1) ×
      (CubicalCell Y (Fin n) 0 → AddCircle r)) → (CubicalCell Y (Fin n) 1 → ℝ) → ℂ}
    (hh : ∀ t, Measurable (Function.uncurry (h t)))
    (hfd : ∀ t q c, fibreDensity e' r 1 (fun x ↦ ‖h t q x‖ₑ) c ≠ ∞)
    (hint : ∫⁻ c : Configuration (timeSteps τ e') r 1,
      ‖Ψ ((fun t ↦ configurationSlice τ e' r 1 t c), fun t ↦ temporalPhase τ e' r t c)‖ₑ *
        ∏ t, ‖h t ((configurationSlice τ e' r 1 t c, configurationSlice τ e' r 1 (t + τ) c),
          temporalPhase τ e' r t c) (temporalSlice t (fieldStrength (timeSteps τ e') r 1 c))‖ₑ ≠
            ∞) :
    ∫ c : Configuration (timeSteps τ e') r 1,
        Ψ ((fun t ↦ configurationSlice τ e' r 1 t c), fun t ↦ temporalPhase τ e' r t c) *
          ∏ t, h t ((configurationSlice τ e' r 1 t c, configurationSlice τ e' r 1 (t + τ) c),
            temporalPhase τ e' r t c) (temporalSlice t (fieldStrength (timeSteps τ e') r 1 c)) =
      ∫ p, Ψ (p.1, fun t v ↦ (p.2 (t, v) : AddCircle r)) * ∏ t, cfibreDensity e' r 1
          (h t ((p.1 t, p.1 (t + τ)), fun v ↦ (p.2 (t, v) : AddCircle r)))
          (p.1 (t + τ) - p.1 t - realShift e' r 1 (coboundary e' 0 fun v ↦ p.2 (t, v)))
        ∂((Measure.pi fun _ : T ↦ (volume : Measure (Configuration e' r 1))).prod
          (Measure.pi fun _ : T × CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r)) := by
  classical
  set P : T → Fin 4 → ((Configuration e' r 1 × Configuration e' r 1) ×
      (CubicalCell Y (Fin n) 0 → AddCircle r)) → (CubicalCell Y (Fin n) 1 → ℝ) → ℝ≥0∞ :=
    fun t j q x ↦ Complex.nnPart (h t q x) j with hPdef
  have hPm : ∀ t j, Measurable (Function.uncurry (P t j)) := fun t j ↦
    (Complex.measurable_nnPart j).comp (hh t)
  have hPfin : ∀ t j q x, P t j q x ≠ ∞ := fun t j q x ↦ Complex.nnPart_ne_top _ _
  have hPle : ∀ t j q x, P t j q x ≤ ‖h t q x‖ₑ := fun t j q x ↦ Complex.nnPart_le_enorm _ _
  have hPfd : ∀ t j q c, fibreDensity e' r 1 (P t j q) c ≠ ∞ := fun t j q c ↦
    ne_top_of_le_ne_top (hfd t q c) (fibreDensity_mono hr.ne' (hPle t j q) c)
  set sl : Configuration (timeSteps τ e') r 1 →
      (T → Configuration e' r 1) × (T → CubicalCell Y (Fin n) 0 → AddCircle r) :=
    fun c ↦ ((fun t ↦ configurationSlice τ e' r 1 t c), fun t ↦ temporalPhase τ e' r t c)
  have hsl : Measurable sl :=
    (Measurable.of_eval fun t ↦ measurable_configurationSlice t).prodMk
      (Measurable.of_eval fun t ↦ measurable_temporalPhase t)
  set Q : T → Configuration (timeSteps τ e') r 1 → ((Configuration e' r 1 × Configuration e' r 1) ×
      (CubicalCell Y (Fin n) 0 → AddCircle r)) × (CubicalCell Y (Fin n) 1 → ℝ) :=
    fun t c ↦ (((configurationSlice τ e' r 1 t c, configurationSlice τ e' r 1 (t + τ) c),
      temporalPhase τ e' r t c), temporalSlice t (fieldStrength (timeSteps τ e') r 1 c))
  have hQ : ∀ t, Measurable (Q t) := fun t ↦
    (((measurable_configurationSlice t).prodMk (measurable_configurationSlice (t + τ))).prodMk
      (measurable_temporalPhase t)).prodMk (measurable_temporalSlice_fieldStrength t)
  set pr : (T → Configuration e' r 1) × (T × CubicalCell Y (Fin n) 0 → ℝ) →
      (T → Configuration e' r 1) × (T → CubicalCell Y (Fin n) 0 → AddCircle r) :=
    fun p ↦ (p.1, fun t v ↦ (p.2 (t, v) : AddCircle r))
  have hpr : Measurable pr :=
    measurable_fst.prodMk (Measurable.of_eval fun t ↦ Measurable.of_eval fun v ↦
      AddCircle.measurable_mk'.comp ((measurable_pi_apply (t, v)).comp measurable_snd))
  set R : T → (T → Configuration e' r 1) × (T × CubicalCell Y (Fin n) 0 → ℝ) →
      ((Configuration e' r 1 × Configuration e' r 1) × (CubicalCell Y (Fin n) 0 → AddCircle r)) ×
        Configuration e' r 1 :=
    fun t p ↦ (((p.1 t, p.1 (t + τ)), fun v ↦ (p.2 (t, v) : AddCircle r)),
      p.1 (t + τ) - p.1 t - realShift e' r 1 (coboundary e' 0 fun v ↦ p.2 (t, v)))
  have hR : ∀ t, Measurable (R t) := fun t ↦
    ((((measurable_pi_apply t).comp measurable_fst).prodMk
      ((measurable_pi_apply (t + τ)).comp measurable_fst)).prodMk
      ((measurable_pi_apply t).comp (Measurable.of_eval fun t ↦ Measurable.of_eval fun v ↦
        AddCircle.measurable_mk'.comp ((measurable_pi_apply (t, v)).comp measurable_snd)))).prodMk
      (measurable_slicePath_step hr t)
  set μP := (Measure.pi fun _ : T ↦ (volume : Measure (Configuration e' r 1))).prod
    (Measure.pi fun _ : T × CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r)
  -- the expansions into the nonnegative parts
  have hexpL : ∀ c, Ψ (sl c) * ∏ t, h t (Q t c).1 (Q t c).2 = ∑ f : T → Fin 4,
      (∏ t, Complex.nnPartCoeff (f t)) *
        (Ψ (sl c) * ((∏ t, (P t (f t) (Q t c).1 (Q t c).2).toReal : ℝ) : ℂ)) := fun c ↦ by
    conv_lhs => rw [show (∏ t, h t (Q t c).1 (Q t c).2) = ∏ t, ∑ j, Complex.nnPartCoeff j *
        ((P t j (Q t c).1 (Q t c).2).toReal : ℂ) from Finset.prod_congr rfl fun t _ ↦
          (Complex.sum_nnPartCoeff_mul_nnPart _).symm]
    rw [Fintype.prod_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [Finset.prod_mul_distrib, Complex.ofReal_prod]
    ring
  have hexpR : ∀ p, Ψ (pr p) * ∏ t, cfibreDensity e' r 1 (h t (R t p).1) (R t p).2 =
      ∑ f : T → Fin 4, (∏ t, Complex.nnPartCoeff (f t)) *
        (Ψ (pr p) * ((∏ t, (fibreDensity e' r 1 (P t (f t) (R t p).1) (R t p).2).toReal : ℝ) :
          ℂ)) := fun p ↦ by
    conv_lhs => rw [show (∏ t, cfibreDensity e' r 1 (h t (R t p).1) (R t p).2) = ∏ t, ∑ j,
        Complex.nnPartCoeff j * ((fibreDensity e' r 1 (P t j (R t p).1) (R t p).2).toReal : ℂ)
      from Finset.prod_congr rfl fun t _ ↦ cfibreDensity_eq_sum_nnPart hr.ne' _ (hfd t _ _)]
    rw [Fintype.prod_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [Finset.prod_mul_distrib, Complex.ofReal_prod]
    ring
  -- integrability of the terms
  have hnormL : ∀ (f : T → Fin 4) c,
      ‖Ψ (sl c) * ((∏ t, (P t (f t) (Q t c).1 (Q t c).2).toReal : ℝ) : ℂ)‖ₑ =
        ‖Ψ (sl c)‖ₑ * ∏ t, P t (f t) (Q t c).1 (Q t c).2 := fun f c ↦ by
    rw [enorm_mul, enorm_complex_ofReal, abs_of_nonneg (Finset.prod_nonneg fun t _ ↦
      ENNReal.toReal_nonneg), ENNReal.ofReal_prod_of_nonneg fun t _ ↦ ENNReal.toReal_nonneg]
    simp only [ENNReal.ofReal_toReal (hPfin _ _ _ _)]
  have hintL : ∀ f : T → Fin 4, Integrable fun c ↦
      Ψ (sl c) * ((∏ t, (P t (f t) (Q t c).1 (Q t c).2).toReal : ℝ) : ℂ) := fun f ↦ by
    refine ⟨((hΨ.comp hsl).mul (Complex.measurable_ofReal.comp (Finset.measurable_prod _
      fun t _ ↦ ((hPm t (f t)).comp (hQ t)).ennreal_toReal))).aestronglyMeasurable, ?_⟩
    refine (lintegral_mono fun c ↦ ?_).trans_lt hint.lt_top
    rw [hnormL]
    exact mul_le_mul_right (Finset.prod_le_prod fun t _ ↦ hPle t (f t) _ _) _
  have hintR : ∀ f : T → Fin 4, Integrable (fun p ↦
      Ψ (pr p) * ((∏ t, (fibreDensity e' r 1 (P t (f t) (R t p).1) (R t p).2).toReal : ℝ) : ℂ))
      μP := fun f ↦ by
    have hfm : ∀ t, Measurable fun p ↦ fibreDensity e' r 1 (P t (f t) (R t p).1) (R t p).2 :=
      fun t ↦ (measurable_fibreDensity_uncurry (e := e') (k := 1) hr.ne' (hPm t (f t))).comp
        (hR t)
    refine ⟨((hΨ.comp hpr).mul (Complex.measurable_ofReal.comp (Finset.measurable_prod _
      fun t _ ↦ (hfm t).ennreal_toReal))).aestronglyMeasurable, ?_⟩
    have hΨ' : Measurable (Function.uncurry fun (s : T → Configuration e' r 1)
        (θ : T → CubicalCell Y (Fin n) 0 → AddCircle r) ↦ ‖Ψ (s, θ)‖ₑ) := hΨ.enorm
    have hpath := lintegral_eq_lintegral_slicePath_step (τ := τ) hr hΨ'
      (h := fun t ↦ P t (f t)) fun t ↦ hPm t (f t)
    rw [← lintegral_prod _ (measurable_slicePath_step_integrand (τ := τ) hr hΨ'
      fun t ↦ hPm t (f t)).aemeasurable] at hpath
    have heq : ∀ p, ‖Ψ (pr p) * ((∏ t, (fibreDensity e' r 1 (P t (f t) (R t p).1)
        (R t p).2).toReal : ℝ) : ℂ)‖ₑ =
        ‖Ψ (pr p)‖ₑ * ∏ t, fibreDensity e' r 1 (P t (f t) (R t p).1) (R t p).2 := fun p ↦ by
      rw [enorm_mul, enorm_complex_ofReal, abs_of_nonneg (Finset.prod_nonneg fun t _ ↦
        ENNReal.toReal_nonneg), ENNReal.ofReal_prod_of_nonneg fun t _ ↦ ENNReal.toReal_nonneg]
      simp only [ENNReal.ofReal_toReal (hPfd _ _ _ _)]
    change ∫⁻ p, ‖Ψ (pr p) * ((∏ t, (fibreDensity e' r 1 (P t (f t) (R t p).1)
      (R t p).2).toReal : ℝ) : ℂ)‖ₑ ∂μP < ∞
    simp only [heq]
    change ∫⁻ p, ‖Ψ (p.1, fun t v ↦ (p.2 (t, v) : AddCircle r))‖ₑ * ∏ t, fibreDensity e' r 1
      (P t (f t) ((p.1 t, p.1 (t + τ)), fun v ↦ (p.2 (t, v) : AddCircle r)))
      (p.1 (t + τ) - p.1 t - realShift e' r 1 (coboundary e' 0 fun v ↦ p.2 (t, v))) ∂μP < ∞
    rw [← hpath]
    refine (lintegral_mono fun c ↦ ?_).trans_lt hint.lt_top
    exact mul_le_mul_right (Finset.prod_le_prod fun t _ ↦ hPle t (f t) _ _) _
  -- assemble
  change ∫ c, Ψ (sl c) * ∏ t, h t (Q t c).1 (Q t c).2 = ∫ p, Ψ (pr p) * ∏ t,
    cfibreDensity e' r 1 (h t (R t p).1) (R t p).2 ∂μP
  simp only [hexpL, hexpR]
  rw [integral_finsetSum _ fun f _ ↦ (hintL f).const_mul _,
    integral_finsetSum _ fun f _ ↦ (hintR f).const_mul _]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [integral_const_mul, integral_const_mul]
  congr 1
  exact integral_eq_integral_slicePath_step (τ := τ) hr hΨ (h := fun t ↦ P t (f t))
    (fun t ↦ hPm t (f t)) (fun t ↦ hPfin t (f t)) fun t ↦ hPfd t (f t)

/-- **The path side of the step-weight path integral is integrable** under the hypotheses of
`integral_eq_integral_slicePath_step_cfibreDensity`: `‖h^♯‖ ≤ ‖h‖^♯` and the path integral of the
norms is the configuration integral `hint` (`lintegral_eq_lintegral_slicePath_step`). -/
theorem integrable_slicePath_step_cfibreDensity [Fintype T] [Fintype Y] (hr : 0 < r)
    {Ψ : (T → Configuration e' r 1) × (T → CubicalCell Y (Fin n) 0 → AddCircle r) → ℂ}
    (hΨ : Measurable Ψ)
    {h : T → ((Configuration e' r 1 × Configuration e' r 1) ×
      (CubicalCell Y (Fin n) 0 → AddCircle r)) → (CubicalCell Y (Fin n) 1 → ℝ) → ℂ}
    (hh : ∀ t, Measurable (Function.uncurry (h t)))
    (hfd : ∀ t q c, fibreDensity e' r 1 (fun x ↦ ‖h t q x‖ₑ) c ≠ ∞)
    (hint : ∫⁻ c : Configuration (timeSteps τ e') r 1,
      ‖Ψ ((fun t ↦ configurationSlice τ e' r 1 t c), fun t ↦ temporalPhase τ e' r t c)‖ₑ *
        ∏ t, ‖h t ((configurationSlice τ e' r 1 t c, configurationSlice τ e' r 1 (t + τ) c),
          temporalPhase τ e' r t c) (temporalSlice t (fieldStrength (timeSteps τ e') r 1 c))‖ₑ ≠
            ∞) :
    Integrable (fun p : (T → Configuration e' r 1) × (T × CubicalCell Y (Fin n) 0 → ℝ) ↦
      Ψ (p.1, fun t v ↦ (p.2 (t, v) : AddCircle r)) * ∏ t, cfibreDensity e' r 1
        (h t ((p.1 t, p.1 (t + τ)), fun v ↦ (p.2 (t, v) : AddCircle r)))
        (p.1 (t + τ) - p.1 t - realShift e' r 1 (coboundary e' 0 fun v ↦ p.2 (t, v))))
      ((Measure.pi fun _ : T ↦ (volume : Measure (Configuration e' r 1))).prod
        (Measure.pi fun _ : T × CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r)) := by
  classical
  have hθ : Measurable fun p : (T → Configuration e' r 1) × (T × CubicalCell Y (Fin n) 0 → ℝ) ↦
      fun t (v : CubicalCell Y (Fin n) 0) ↦ (p.2 (t, v) : AddCircle r) :=
    Measurable.of_eval fun t ↦ Measurable.of_eval fun v ↦
      AddCircle.measurable_mk'.comp ((measurable_pi_apply (t, v)).comp measurable_snd)
  have hq : ∀ t, Measurable fun p : (T → Configuration e' r 1) × (T × CubicalCell Y (Fin n) 0 → ℝ)
      ↦ (((p.1 t, p.1 (t + τ)), fun v ↦ (p.2 (t, v) : AddCircle r)),
        p.1 (t + τ) - p.1 t - realShift e' r 1 (coboundary e' 0 fun v ↦ p.2 (t, v))) := fun t ↦
    ((((measurable_pi_apply t).comp measurable_fst).prodMk
      ((measurable_pi_apply (t + τ)).comp measurable_fst)).prodMk
        ((measurable_pi_apply t).comp hθ)).prodMk (measurable_slicePath_step hr t)
  have hcm : ∀ t, Measurable fun p : (T → Configuration e' r 1) × (T × CubicalCell Y (Fin n) 0 → ℝ)
      ↦ cfibreDensity e' r 1 (h t ((p.1 t, p.1 (t + τ)), fun v ↦ (p.2 (t, v) : AddCircle r)))
        (p.1 (t + τ) - p.1 t - realShift e' r 1 (coboundary e' 0 fun v ↦ p.2 (t, v))) := fun t ↦ by
    simp only [cfibreDensity_eq_sum_nnPart hr.ne' _ (hfd t _ _)]
    exact Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (Complex.measurable_ofReal.comp
      ((measurable_fibreDensity_uncurry (e := e') (k := 1)
        (h := fun q x ↦ Complex.nnPart (h t q x) j) hr.ne'
        ((Complex.measurable_nnPart j).comp (hh t))).comp (hq t)).ennreal_toReal)
  refine ⟨((hΨ.comp (measurable_fst.prodMk hθ)).mul
    (Finset.measurable_prod _ fun t _ ↦ hcm t)).aestronglyMeasurable, ?_⟩
  have hΨ' : Measurable (Function.uncurry fun (s : T → Configuration e' r 1)
      (θ : T → CubicalCell Y (Fin n) 0 → AddCircle r) ↦ ‖Ψ (s, θ)‖ₑ) := hΨ.enorm
  have hh' : ∀ t, Measurable (Function.uncurry fun q x ↦ ‖h t q x‖ₑ) := fun t ↦ (hh t).enorm
  have hpath := lintegral_eq_lintegral_slicePath_step (τ := τ) hr hΨ' hh'
  rw [← lintegral_prod _ (measurable_slicePath_step_integrand (τ := τ) hr hΨ' hh').aemeasurable]
    at hpath
  refine (lintegral_mono fun p ↦ ?_).trans_lt (hpath ▸ hint.lt_top)
  rw [enorm_mul]
  refine mul_le_mul_right (le_trans (le_of_eq ?_)
    (Finset.prod_le_prod fun t _ ↦ enorm_cfibreDensity_le hr.ne' _ _)) _
  simp [enorm_eq_nnnorm, nnnorm_prod]

end Path

/-! ### The σ₀-unfolded paths -/

section Torus

variable {T : Type*} [AddCommGroup T] [Fintype T] [Nonempty T] {τ : T} {d : ℕ}
  {m : Fin d → ℕ} [∀ i, NeZero (m i)] {r : ℝ}
  (s : (Set.powersetCard (Fin d) 2 → ℤ) →+ cocycles ℤ (torusSteps m) 2)
  (hs : ∀ w, periods 0 ((s w : cocycles ℤ (torusSteps m) 2) :
    CubicalCell (∀ i, ZMod (m i)) (Fin d) 2 → ℤ) = w)

/-- **The configuration integral over the σ₀-unfolded paths, with step weights reading the
slices** ([LP1, §5.1, §7.2]): on `T × ∏ ℤ/mᵢ` with time step `τ` generating `T`, under the
hypotheses of `integral_eq_integral_slicePath_step_cfibreDensity`,

`∫ Ψ(s, [a]) ∏ₜ hₜ(s_t, s_{t + τ}, [a_t], F^el_t) = ∫_{(w, [A], a)} Ψ([A_t, s(w)], [a])
  ∏ₜ hₜ([A_t, s(w)], [A_{t + τ}, s(w)], [a_t], ·)^♯([A_{t + τ} - A_t, 0] - [d a_t, 0])`:

the step weights are periodized over the closed shifts `Γ_s` with the slices of the σ₀-unfolded
path as their arguments. -/
theorem integral_eq_integral_sectorPath_slice_step (hr : 0 < r)
    (hτ : ∀ t : T, ∃ j : ℕ, t = j • τ)
    {Ψ : (T → Configuration (torusSteps m) r 1) ×
      (T → CubicalCell (∀ i, ZMod (m i)) (Fin d) 0 → AddCircle r) → ℂ}
    (hΨ : Measurable Ψ)
    {h : T → ((Configuration (torusSteps m) r 1 × Configuration (torusSteps m) r 1) ×
      (CubicalCell (∀ i, ZMod (m i)) (Fin d) 0 → AddCircle r)) →
        (CubicalCell (∀ i, ZMod (m i)) (Fin d) 1 → ℝ) → ℂ}
    (hh : ∀ t, Measurable (Function.uncurry (h t)))
    (hfd : ∀ t q c, fibreDensity (torusSteps m) r 1 (fun x ↦ ‖h t q x‖ₑ) c ≠ ∞)
    (hint : ∫⁻ c : Configuration (timeSteps τ (torusSteps m)) r 1,
      ‖Ψ ((fun t ↦ configurationSlice τ (torusSteps m) r 1 t c),
        fun t ↦ temporalPhase τ (torusSteps m) r t c)‖ₑ *
        ∏ t, ‖h t ((configurationSlice τ (torusSteps m) r 1 t c,
          configurationSlice τ (torusSteps m) r 1 (t + τ) c),
            temporalPhase τ (torusSteps m) r t c)
              (temporalSlice t (fieldStrength (timeSteps τ (torusSteps m)) r 1 c))‖ₑ ≠ ∞) :
    ∫ c : Configuration (timeSteps τ (torusSteps m)) r 1,
        Ψ ((fun t ↦ configurationSlice τ (torusSteps m) r 1 t c),
            fun t ↦ temporalPhase τ (torusSteps m) r t c) *
          ∏ t, h t ((configurationSlice τ (torusSteps m) r 1 t c,
            configurationSlice τ (torusSteps m) r 1 (t + τ) c),
              temporalPhase τ (torusSteps m) r t c)
                (temporalSlice t (fieldStrength (timeSteps τ (torusSteps m)) r 1 c)) =
      ∫ p, Ψ (sectorPath T r s hs p.1, fun t v ↦ (p.2 (t, v) : AddCircle r)) *
        ∏ t, cfibreDensity (torusSteps m) r 1
          (h t ((sectorPath T r s hs p.1 t, sectorPath T r s hs p.1 (t + τ)),
            fun v ↦ (p.2 (t, v) : AddCircle r)))
          (quotientRealShift (torusSteps m) r 1 (p.1.2 (t + τ) - p.1.2 t) -
            realShift (torusSteps m) r 1 (coboundary (torusSteps m) 0 fun v ↦ p.2 (t, v)))
        ∂(((Measure.count : Measure (Set.powersetCard (Fin d) 2 → ℤ)).prod
          (Measure.pi fun _ : T ↦ (volume : Measure (ClosedShiftQuotient (torusSteps m) r 1)))).prod
            (Measure.pi fun _ : T × CubicalCell (∀ i, ZMod (m i)) (Fin d) 0 ↦ boxMeasure₁ r)) := by
  rw [integral_eq_integral_slicePath_step_cfibreDensity hr hΨ hh hfd hint,
    integral_eq_integral_sectorPath s hs hr _ fun p hp ↦ ?_]
  · simp only [sectorPath_add_sub_sub]
  · obtain ⟨t, ht⟩ := exists_fluxSector_ne_of_notMem s hs hτ hp
      fun t ↦ coboundary (torusSteps m) 0 fun v ↦ p.2 (t, v)
    rw [Finset.prod_eq_zero (Finset.mem_univ t) (cfibreDensity_eq_zero_of_fluxSector_ne_zero ht),
      mul_zero]

end Torus

end AbelianGauge
