/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.MeasureTheory.Topology
public import Mathlib.MeasureTheory.Integral.Marginal
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The zero set of an analytic function is null

An analytic function on a preconnected open set of a finite-dimensional space which does not
vanish identically vanishes only on a null set. This file owns the statement in four forms:

* `AnalyticOnNhd.ae_restrict_ne_zero`: one variable, any measure without atoms, on a preconnected
  measurable set (the zeros are isolated);
* `AnalyticOnNhd.ae_restrict_pi_ne_zero`: on a box `∏ i, s i` of preconnected measurable sets
  of a nontrivially normed field, for a product of sigma-finite measures without atoms;
* `AnalyticOnNhd.measure_pi_inter_preimage_zero`: on a preconnected open set of `ι → 𝕜`, `𝕜`
  locally connected, for a product of sigma-finite measures without atoms;
* `AnalyticOnNhd.addHaar_inter_preimage_zero`: on a preconnected open set of a finite-dimensional
  real normed space, for an additive Haar measure.

The box form integrates one coordinate at a time (`MeasureTheory.lmarginal`): the marginals of
the indicator of the zero set vanish at every point of the box where the function does not, by
the one-variable statement on each coordinate line. The open form follows on small boxes from
the identity theorem (`AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero`), and the
Haar form in a linear chart.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology

namespace AnalyticOnNhd

/-- **The zeros of an analytic function of one variable are null**: a function analytic on a
preconnected measurable set `U` of a nontrivially normed field, nonzero at a point of `U`, is
nonzero almost everywhere on `U` for every measure without atoms. -/
theorem ae_restrict_ne_zero {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [SecondCountableTopology 𝕜] [MeasurableSpace 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {f : 𝕜 → E} {U : Set 𝕜} (hf : AnalyticOnNhd 𝕜 f U) (hU : IsPreconnected U)
    (hUm : MeasurableSet U) {a : 𝕜} (ha : a ∈ U) (hfa : f a ≠ 0) (μ : Measure 𝕜)
    [NullSingletonClass μ] : ∀ᵐ x ∂μ.restrict U, f x ≠ 0 := by
  rcases hf.eqOn_zero_or_eventually_ne_zero_of_preconnected hU with hz | hn
  · exact (hfa (hz ha)).elim
  · exact ae_restrict_le_codiscreteWithin hUm hn

/-- **The zero set of an analytic function on a box is null**: a function analytic on a box
`∏ i, s i` of preconnected measurable sets of a nontrivially normed field, nonzero at a point
of the box, is nonzero almost everywhere on the box for every product of sigma-finite measures
without atoms. -/
theorem ae_restrict_pi_ne_zero {𝕜 ι E : Type*} [NontriviallyNormedField 𝕜]
    [SecondCountableTopology 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (μ : ι → Measure 𝕜) [∀ i, SigmaFinite (μ i)]
    [∀ i, NullSingletonClass (μ i)] {s : ι → Set 𝕜} (hs : ∀ i, IsPreconnected (s i))
    (hsm : ∀ i, MeasurableSet (s i)) {f : (ι → 𝕜) → E} (hf : AnalyticOnNhd 𝕜 f (univ.pi s))
    {a : ι → 𝕜} (ha : a ∈ univ.pi s) (hfa : f a ≠ 0) :
    ∀ᵐ x ∂(Measure.pi μ).restrict (univ.pi s), f x ≠ 0 := by
  classical
  have hbox : MeasurableSet (univ.pi s) := MeasurableSet.univ_pi hsm
  obtain ⟨u, hu, huS⟩ := continuousOn_iff_isClosed.1 hf.continuousOn {0} isClosed_singleton
  have hZ : MeasurableSet (f ⁻¹' {0} ∩ univ.pi s) := by
    rw [huS]
    exact hu.measurableSet.inter hbox
  have hF : Measurable ((f ⁻¹' {0} ∩ univ.pi s).indicator (1 : (ι → 𝕜) → ENNReal)) :=
    measurable_one.indicator hZ
  have key : ∀ t : Finset ι, ∀ x ∈ univ.pi s, f x ≠ 0 →
      lmarginal (fun i ↦ (μ i).restrict (s i)) t
        ((f ⁻¹' {0} ∩ univ.pi s).indicator (1 : (ι → 𝕜) → ENNReal)) x = 0 := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro x _ hx
      rw [lmarginal_empty]
      exact Set.indicator_of_notMem
        (s := f ⁻¹' {0} ∩ univ.pi s) (a := x) (fun h ↦ hx h.1) _
    | insert i t hi ih =>
      intro x hxs hx
      have hmem : ∀ r ∈ s i, Function.update x i r ∈ univ.pi s := fun r hr ↦
        Set.mem_univ_pi.2 fun j ↦ by
          by_cases hj : j = i
          · rw [hj, Function.update_self]
            exact hr
          · rw [Function.update_of_ne hj]
            exact Set.mem_univ_pi.1 hxs j
      have hup : AnalyticOnNhd 𝕜 (fun r : 𝕜 ↦ Function.update x i r) (s i) :=
        AnalyticOnNhd.pi (f := fun j (r : 𝕜) ↦ Function.update x i r j) fun j ↦ by
          by_cases hj : j = i
          · simp only [hj, Function.update_self]
            exact analyticOnNhd_id
          · simp only [Function.update_of_ne hj]
            exact analyticOnNhd_const
      have hx0 : f (Function.update x i (x i)) ≠ 0 := by
        rw [Function.update_eq_self]
        exact hx
      have h1 : ∀ᵐ r ∂(μ i).restrict (s i), f (Function.update x i r) ≠ 0 :=
        (hf.comp hup hmem).ae_restrict_ne_zero (hs i) (hsm i) (Set.mem_univ_pi.1 hxs i) hx0 (μ i)
      have h2 : ∀ᵐ r ∂(μ i).restrict (s i), r ∈ s i := ae_restrict_mem (hsm i)
      rw [lmarginal_insert _ hF hi]
      refine (lintegral_congr_ae ?_).trans lintegral_zero
      filter_upwards [h1, h2] with r hr1 hr2
      exact ih (Function.update x i r) (hmem r hr2) hr1
  have h0 : ∫⁻ x, (f ⁻¹' {0} ∩ univ.pi s).indicator (1 : (ι → 𝕜) → ENNReal) x
      ∂Measure.pi (fun i ↦ (μ i).restrict (s i)) = 0 := by
    rw [lintegral_eq_lmarginal_univ a]
    exact key Finset.univ a ha hfa
  rw [lintegral_indicator_one hZ, ← Measure.restrict_pi_pi, Measure.restrict_apply' hbox] at h0
  rw [ae_iff, Measure.restrict_apply' hbox]
  refine measure_mono_null (fun x hx ↦ ?_) h0
  exact ⟨⟨Set.mem_preimage.2 (Set.mem_singleton_iff.2 (Classical.byContradiction fun h ↦ hx.1 h)),
    hx.2⟩, hx.2⟩

/-- **The zero set of an analytic function of several variables is null**: for a function
analytic on a preconnected open set `U` of `ι → 𝕜`, `𝕜` a locally connected nontrivially normed
field, which is nonzero at a point of `U`, the zero set in `U` is null for every product of
sigma-finite measures without atoms. -/
theorem measure_pi_inter_preimage_zero {𝕜 ι E : Type*} [NontriviallyNormedField 𝕜]
    [SecondCountableTopology 𝕜] [LocallyConnectedSpace 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    [Fintype ι] [NormedAddCommGroup E] [NormedSpace 𝕜 E] (μ : ι → Measure 𝕜)
    [∀ i, SigmaFinite (μ i)] [∀ i, NullSingletonClass (μ i)] {U : Set (ι → 𝕜)} (hUo : IsOpen U)
    (hU : IsPreconnected U) {f : (ι → 𝕜) → E} (hf : AnalyticOnNhd 𝕜 f U) {a : ι → 𝕜}
    (ha : a ∈ U) (hfa : f a ≠ 0) : Measure.pi μ (U ∩ f ⁻¹' {0}) = 0 := by
  refine measure_null_of_locally_null _ fun x hx ↦ ?_
  obtain ⟨v, hv, hvU⟩ := isOpen_pi_iff'.1 hUo x hx.1
  have hWo : ∀ i, IsOpen (connectedComponentIn (v i) (x i)) := fun i ↦
    (hv i).1.connectedComponentIn
  have hWU : univ.pi (fun i ↦ connectedComponentIn (v i) (x i)) ⊆ U :=
    (Set.pi_mono fun i _ ↦ connectedComponentIn_subset (v i) (x i)).trans hvU
  have hxW : x ∈ univ.pi (fun i ↦ connectedComponentIn (v i) (x i)) :=
    Set.mem_univ_pi.2 fun i ↦ mem_connectedComponentIn (hv i).2
  have hWn : univ.pi (fun i ↦ connectedComponentIn (v i) (x i)) ∈ 𝓝 x :=
    (isOpen_set_pi finite_univ fun i _ ↦ hWo i).mem_nhds hxW
  have hWm : MeasurableSet (univ.pi fun i ↦ connectedComponentIn (v i) (x i)) :=
    MeasurableSet.univ_pi fun i ↦ (hWo i).measurableSet
  have hne : ∃ᶠ y in 𝓝 x, ¬ f y = 0 := not_eventually.1 fun h ↦
    hfa (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU hx.1 h ha)
  obtain ⟨y, hy, hyW⟩ := (hne.and_eventually (eventually_mem_set.2 hWn)).exists
  have hae := (ae_restrict_iff' hWm).1 ((hf.mono hWU).ae_restrict_pi_ne_zero μ
    (fun i ↦ isPreconnected_connectedComponentIn) (fun i ↦ (hWo i).measurableSet) hyW hy)
  refine ⟨(U ∩ f ⁻¹' {0}) ∩ univ.pi (fun i ↦ connectedComponentIn (v i) (x i)),
    inter_mem_nhdsWithin _ hWn, measure_mono_null (fun z hz ↦ ?_) (ae_iff.1 hae)⟩
  exact fun h ↦ h hz.2 (Set.mem_singleton_iff.1 (Set.mem_preimage.1 hz.1.2))

/-- **The zero set of a real-analytic function is Lebesgue null**: for a function analytic on
a preconnected open set `U` of a finite-dimensional real normed space, nonzero at a point of
`U`, the zero set in `U` is null for every additive Haar measure. A function analytic over `ℂ`
is analytic over `ℝ` (`AnalyticOnNhd.restrictScalars`). -/
theorem addHaar_inter_preimage_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (μ : Measure E) [μ.IsAddHaarMeasure] {U : Set E} (hUo : IsOpen U)
    (hU : IsPreconnected U) {f : E → F} (hf : AnalyticOnNhd ℝ f U) {a : E} (ha : a ∈ U)
    (hfa : f a ≠ 0) : μ (U ∩ f ⁻¹' {0}) = 0 := by
  obtain ⟨e⟩ : Nonempty (E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ)) :=
    ⟨ContinuousLinearEquiv.ofFinrankEq (by simp)⟩
  have hν : μ.map e ≪ Measure.pi fun _ : Fin (Module.finrank ℝ E) ↦ (volume : Measure ℝ) :=
    Measure.absolutelyContinuous_isAddHaarMeasure _ _
  have hVU : e '' U = e.symm ⁻¹' U := Set.ext fun y ↦
    ⟨fun ⟨x, hx, hxy⟩ ↦ by
      rw [← hxy]
      exact (congrArg (· ∈ U) (e.symm_apply_apply x)).mpr hx,
    fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩⟩
  have hVo : IsOpen (e.symm ⁻¹' U) := hUo.preimage e.symm.continuous
  have hVc : IsPreconnected (e.symm ⁻¹' U) := by
    rw [← hVU]
    exact hU.image e e.continuous.continuousOn
  have hg : AnalyticOnNhd ℝ (fun y ↦ f (e.symm y)) (e.symm ⁻¹' U) :=
    hf.comp ((e.symm : (Fin (Module.finrank ℝ E) → ℝ) →L[ℝ] E).analyticOnNhd _) fun _ hy ↦ hy
  have hga : f (e.symm (e a)) ≠ 0 := by
    rw [e.symm_apply_apply]
    exact hfa
  have haV : e a ∈ e.symm ⁻¹' U := (congrArg (· ∈ U) (e.symm_apply_apply a)).mpr ha
  have h0 := hν (hg.measure_pi_inter_preimage_zero (fun _ ↦ volume) hVo hVc haV hga)
  refine measure_mono_null (fun x hx ↦ ?_)
    (nonpos_iff_eq_zero.1 ((Measure.le_map_apply e.continuous.aemeasurable _).trans_eq h0))
  exact ⟨(congrArg (· ∈ U) (e.symm_apply_apply x)).mpr hx.1,
    (congrArg (fun z ↦ f z = 0) (e.symm_apply_apply x)).mpr hx.2⟩

end AnalyticOnNhd

/-- WITNESS (the box form at non-constant data): the zeros `{x 0 = x 1}` of
`x ↦ x 0 - x 1` in the closed unit square are null for the product of two Lebesgue measures;
the function vanishes on the diagonal and is nonzero at `(1, 0)`. -/
example : ∀ᵐ x ∂(Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)).restrict
    (univ.pi fun _ : Fin 2 ↦ Icc (0 : ℝ) 1), x 0 - x 1 ≠ 0 :=
  AnalyticOnNhd.ae_restrict_pi_ne_zero (fun _ : Fin 2 ↦ (volume : Measure ℝ))
    (fun _ ↦ isPreconnected_Icc) (fun _ ↦ measurableSet_Icc)
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).analyticOnNhd _).sub
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).analyticOnNhd _))
    (a := ![1, 0]) (Set.mem_univ_pi.2 fun i ↦ by fin_cases i <;> simp) (by simp)

/-- WITNESS (the Haar form at non-constant data): the two coordinate hyperplanes, the zero
set of `x ↦ x 0 * x 1`, are Lebesgue null in `Fin 2 → ℝ`. -/
example : (Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ))
    (univ ∩ (fun x : Fin 2 → ℝ ↦ x 0 * x 1) ⁻¹' {0}) = 0 :=
  AnalyticOnNhd.addHaar_inter_preimage_zero _ isOpen_univ isPreconnected_univ
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).analyticOnNhd _).mul
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).analyticOnNhd _))
    (a := fun _ ↦ 1) (mem_univ _) (by simp)

/-! ### Axiom guards -/

/-- info:
'AnalyticOnNhd.ae_restrict_ne_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AnalyticOnNhd.ae_restrict_ne_zero

/-- info:
'AnalyticOnNhd.ae_restrict_pi_ne_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AnalyticOnNhd.ae_restrict_pi_ne_zero

/-- info:
'AnalyticOnNhd.measure_pi_inter_preimage_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AnalyticOnNhd.measure_pi_inter_preimage_zero

/-- info:
'AnalyticOnNhd.addHaar_inter_preimage_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AnalyticOnNhd.addHaar_inter_preimage_zero
