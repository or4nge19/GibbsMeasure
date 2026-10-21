/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SliceKernel
public import GibbsMeasure.Model.AbelianGauge.SlicePath
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.Separable
public import GibbsMeasure.Mathlib.MeasureTheory.Function.L2Kernel.Trace

/-!
# The slice transfer operators

On the configurations `G = Configuration e r (k + 1)` of a slice, with fermion modes in finite
sets `I` (a link plane) and `J` (a site plane), the slice Hilbert spaces are `L²(G × I)` and
`L²(G × J)`, `G × I` carrying the configuration measure times counting measure. This file defines
the operators of [LP] `eq:slab-electric-operators`–`eq:slab-shifted-hs` on them:

* `sliceX ζ b N`: the operator `X_b = K^{1/2} M_b : L²(G × J) → L²(G × I)` with the kernel
  `κ_{ζ_i}(c - c') e^{-‖F(c') + b‖²/4} N(c')_{ij}` (`halfKernelMul`), `κ_ζ = halfKernel ζ` the
  half electric kernel of the charge `ζ_i` of the mode `i`, `b` a real magnetic perturbation and
  `N` a bounded measurable matrix of half-slab amplitudes; it has this kernel
  (`hasL2Kernel_sliceX`) and is Hilbert–Schmidt.
* `sliceTranslation s`: the unitary translation `Φ(c, i) ↦ Φ(c + s, i)`, the operator
  `e^{i⟨β, E⟩}` of a real electric field `β` for `s = [β, 0]`.
* `hasL2Kernel_sliceQ`: **the kernel of `X_{b'}⋆ U_s X_b`** is
  `((c', j'), (c, j)) ↦ ∑ᵢ conj (w'(c')_{ij'}) gaugeAverage ζᵢ g₁^♯ (c' - c + s) w(c)_{ij}`,
  `w = e^{-‖F + b‖²/4} N`: the two half kernels compose to the electric kernel
  (`integral_halfKernel_mul_halfKernel`).

## References

* [LP] *Infinite-lattice reflection positivity for lattice QED in three dimensions* (paper host,
  `LPM1`), §5.1: `eq:slab-electric-operators`, `eq:slab-electric-square-root`,
  `eq:slab-magnetic-multiplier`, `eq:slab-shifted-hs`, `eq:slab-external-trace`.
-/

@[expose] public section

open MeasureTheory CubicalCochain Set Real
open scoped ENNReal NNReal ComplexConjugate

namespace AbelianGauge

variable {X ι : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι] {e : ι → X}
  {r : ℝ} {k : ℕ}

/-! ### The slice Hilbert spaces -/

section Space

variable {I : Type*} [MeasurableSpace I] [MeasurableSingletonClass I]

variable (e r k I) in
/-- The measure of the slice Hilbert space `L²(G × I)`: the configuration measure times counting
measure on the modes. -/
noncomputable abbrev sliceMeasure : Measure (Configuration e r k × I) :=
  (volume : Measure (Configuration e r k)).prod Measure.count

theorem sigmaFinite_sliceMeasure [Finite I] (hr : 0 < r) : SigmaFinite (sliceMeasure e r k I) := by
  have := sigmaFinite_volume_configuration (e := e) (k := k) hr
  infer_instance

/-- **The integral over the slice space is a sum over the modes**. -/
theorem integral_sliceMeasure [Fintype I] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (hr : 0 < r) {f : Configuration e r k × I → E}
    (hf : Integrable f (sliceMeasure e r k I)) :
    ∫ p, f p ∂(sliceMeasure e r k I) = ∑ i, ∫ c, f (c, i) := by
  have := sigmaFinite_volume_configuration (e := e) (k := k) hr
  rw [integral_prod_symm f hf, integral_fintype (μ := Measure.count)
    (f := fun i ↦ ∫ c, f (c, i)) hf.integral_prod_right]
  simp [measureReal_def]

/-- A function on the slice space is integrable if each of its mode components is. -/
theorem integrable_sliceMeasure [Finite I] {E : Type*} [NormedAddCommGroup E] (hr : 0 < r)
    {f : Configuration e r k × I → E} (hf : AEStronglyMeasurable f (sliceMeasure e r k I))
    (h : ∀ i, Integrable fun c ↦ f (c, i)) : Integrable f (sliceMeasure e r k I) := by
  have := sigmaFinite_volume_configuration (e := e) (k := k) hr
  exact (integrable_prod_iff' hf).2 ⟨ae_of_all _ h, Integrable.of_finite⟩

/-! ### Translations -/

omit [MeasurableSingletonClass I] in
/-- The translation `(c, i) ↦ (c + s, i)` preserves the slice measure. -/
theorem measurePreserving_sliceShift [Finite I] (hr : 0 < r) (s : Configuration e r k) :
    MeasurePreserving (fun p : Configuration e r k × I ↦ (p.1 + s, p.2))
      (sliceMeasure e r k I) (sliceMeasure e r k I) := by
  have := sigmaFinite_volume_configuration (e := e) (k := k) hr
  exact (measurePreserving_add_right hr s).prod (MeasurePreserving.id _)

omit [MeasurableSingletonClass I] in
theorem compMeasurePreserving_sliceShift_comp [Finite I] (hr : 0 < r) (s s' : Configuration e r k)
    (f : Lp ℂ 2 (sliceMeasure e r k I)) :
    Lp.compMeasurePreserving _ (measurePreserving_sliceShift hr s)
        (Lp.compMeasurePreserving _ (measurePreserving_sliceShift hr s') f) =
      Lp.compMeasurePreserving _ (measurePreserving_sliceShift hr (s + s')) f := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_compMeasurePreserving
      (Lp.compMeasurePreserving _ (measurePreserving_sliceShift hr s') f)
      (measurePreserving_sliceShift hr s),
    (measurePreserving_sliceShift hr s).quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_compMeasurePreserving f (measurePreserving_sliceShift hr s')),
    Lp.coeFn_compMeasurePreserving f (measurePreserving_sliceShift hr (s + s'))] with p h1 h2 h3
  simp only [Function.comp_apply] at h1 h2 h3
  rw [h1, h2, h3]
  simp [add_assoc, add_comm s]

omit [MeasurableSingletonClass I] in
theorem compMeasurePreserving_sliceShift_zero [Finite I] (hr : 0 < r)
    (f : Lp ℂ 2 (sliceMeasure e r k I)) :
    Lp.compMeasurePreserving _ (measurePreserving_sliceShift hr 0) f = f := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_compMeasurePreserving f (measurePreserving_sliceShift hr 0)] with p h
  rw [h]
  simp

omit [MeasurableSingletonClass I] in
theorem compMeasurePreserving_sliceShift_congr [Finite I] (hr : 0 < r)
    {s s' : Configuration e r k} (h : s = s') (f : Lp ℂ 2 (sliceMeasure e r k I)) :
    Lp.compMeasurePreserving _ (measurePreserving_sliceShift hr s) f =
      Lp.compMeasurePreserving _ (measurePreserving_sliceShift hr s') f := by
  subst h
  rfl

omit [MeasurableSingletonClass I] in
theorem compMeasurePreservingₗᵢ_sliceShift_apply [Finite I] (hr : 0 < r)
    (s : Configuration e r k) (f : Lp ℂ 2 (sliceMeasure e r k I)) :
    Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ _ (measurePreserving_sliceShift hr s) f =
      Lp.compMeasurePreserving _ (measurePreserving_sliceShift hr s) f :=
  rfl

omit [MeasurableSingletonClass I] in
theorem sliceShift_comp_sliceShift_eq_id [Finite I] (hr : 0 < r) (s s' : Configuration e r k)
    (h : s + s' = 0) :
    (Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ _
      (measurePreserving_sliceShift (I := I) hr s)).toLinearMap.comp
      (Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ _
        (measurePreserving_sliceShift hr s')).toLinearMap = LinearMap.id := by
  refine LinearMap.ext fun f ↦ ?_
  rw [LinearMap.comp_apply, LinearIsometry.coe_toLinearMap, LinearIsometry.coe_toLinearMap,
    compMeasurePreservingₗᵢ_sliceShift_apply hr, compMeasurePreservingₗᵢ_sliceShift_apply hr,
    compMeasurePreserving_sliceShift_comp hr, LinearMap.id_apply,
    compMeasurePreserving_sliceShift_congr hr h f, compMeasurePreserving_sliceShift_zero hr]

variable (I) in
/-- **The translation of the slice space** `Φ(c, i) ↦ Φ(c + s, i)` as a linear isometry
equivalence. -/
noncomputable def sliceTranslationEquiv [Finite I] (hr : 0 < r) (s : Configuration e r k) :
    Lp ℂ 2 (sliceMeasure e r k I) ≃ₗᵢ[ℂ] Lp ℂ 2 (sliceMeasure e r k I) :=
  LinearIsometryEquiv.ofLinearIsometry
    (Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_sliceShift hr s))
    (Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_sliceShift hr (-s))).toLinearMap
    (sliceShift_comp_sliceShift_eq_id hr s (-s) (add_neg_cancel s))
    (sliceShift_comp_sliceShift_eq_id hr (-s) s (neg_add_cancel s))

variable (I) in
/-- **The translation unitary** `Φ(c, i) ↦ Φ(c + s, i)` of the slice space; for `s = [β, 0]` it is
the operator `e^{i⟨β, E⟩}` of a real electric field `β` ([LP] `eq:slab-external-trace`). -/
noncomputable def sliceTranslation [Finite I] (hr : 0 < r) (s : Configuration e r k) :
    unitary (Lp ℂ 2 (sliceMeasure e r k I) →L[ℂ] Lp ℂ 2 (sliceMeasure e r k I)) :=
  Unitary.linearIsometryEquiv.symm (sliceTranslationEquiv I hr s)

omit [MeasurableSingletonClass I] in
theorem sliceTranslation_apply [Finite I] (hr : 0 < r) (s : Configuration e r k)
    (f : Lp ℂ 2 (sliceMeasure e r k I)) :
    (sliceTranslation I hr s : Lp ℂ 2 (sliceMeasure e r k I) →L[ℂ]
      Lp ℂ 2 (sliceMeasure e r k I)) f =
      Lp.compMeasurePreserving _ (measurePreserving_sliceShift hr s) f :=
  rfl

omit [MeasurableSingletonClass I] in
theorem coeFn_sliceTranslation [Finite I] (hr : 0 < r) (s : Configuration e r k)
    (f : Lp ℂ 2 (sliceMeasure e r k I)) :
    ((sliceTranslation I hr s : Lp ℂ 2 (sliceMeasure e r k I) →L[ℂ]
      Lp ℂ 2 (sliceMeasure e r k I)) f : Configuration e r k × I → ℂ) =ᵐ[sliceMeasure e r k I]
        fun p ↦ f (p.1 + s, p.2) := by
  rw [sliceTranslation_apply]
  exact Lp.coeFn_compMeasurePreserving f (measurePreserving_sliceShift hr s)

omit [MeasurableSingletonClass I] in
theorem sliceTranslation_zero [Finite I] (hr : 0 < r) :
    sliceTranslation I hr (0 : Configuration e r k) = 1 := by
  refine Subtype.ext (ContinuousLinearMap.ext fun f ↦ ?_)
  refine (sliceTranslation_apply hr 0 f).trans ((compMeasurePreserving_sliceShift_zero hr f).trans
    ?_)
  exact (one_apply_eq_self f).symm

omit [MeasurableSingletonClass I] in
/-- **A translation after a kernel operator** has the translated kernel. -/
theorem HasL2Kernel.sliceTranslation_comp [Finite I] {Z : Type*} [MeasurableSpace Z]
    {ρ : Measure Z} (hr : 0 < r) (s : Configuration e r k)
    {T : Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 (sliceMeasure e r k I)} {K : (Configuration e r k × I) × Z → ℂ}
    (hT : HasL2Kernel T K) :
    HasL2Kernel ((sliceTranslation I hr s : Lp ℂ 2 (sliceMeasure e r k I) →L[ℂ]
      Lp ℂ 2 (sliceMeasure e r k I)) ∘L T)
      fun p : (Configuration e r k × I) × Z ↦ K ((p.1.1 + s, p.1.2), p.2) := fun f ↦ by
  filter_upwards [coeFn_sliceTranslation hr s (T f),
    (measurePreserving_sliceShift hr s).quasiMeasurePreserving.ae_eq_comp (hT f)] with p h1 h2
  rw [ContinuousLinearMap.comp_apply, h1]
  exact h2

end Space

end AbelianGauge
