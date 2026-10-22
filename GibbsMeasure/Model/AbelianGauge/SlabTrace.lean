/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SlabPath
public import GibbsMeasure.Model.AbelianGauge.SliceOperator
public import GibbsMeasure.Mathlib.MeasureTheory.Function.L2Kernel.Trace
public import GibbsMeasure.Mathlib.MeasureTheory.Integral.PiProdCount
public import GibbsMeasure.Mathlib.MeasureTheory.Constructions.PiWithDensity
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.TraceListProd

/-!
# Slab kernels and the slab trace formula

On the photon lattice `T × Y` with time step `τ`, cut the times into `R` slabs of `L + 1` steps.
A **slab integrand** is a matrix-valued function `G(D)` of the data `D` of one slab (`SlabData`:
its `L + 2` slices, the temporal phases and the electric fields of its steps), with rows the
modes at its upper mirror and columns the modes at its lower mirror. Its **slab kernel** on the
mirror space `G × J` (slice configurations times modes, `sliceMeasure`) is the integral over the
interior variables of the slab (`SlabVar`: the temporal potentials and electric integers of its
steps and the slices, potentials and electric integers of its interior times), restricted to the
closed slabs (`IsClosedSlab`):

`𝔖[G]((x', I'), (x, I)) = ∫_{w closed} G(slab data of (x, w, x'))_{I' I} dw` (`slabKernel`),

and `𝔖[G]` is the integral operator with this kernel (`slabOp`). This is [LP] `eq:slab-kernel` in
the coordinate time-slice framework: the Maxwell weights and the fermion matrices of the slab are
part of `G`, and the electric integers of the slab are summed jointly with all its other interior
variables (Fubini over the slab interior, the parametrised electric fibre sums).

## Main results

* `slabKernel`, `slabAbsKernel`, `slabOp`; `memLp_slabKernel`, `hasL2Kernel_slabOp`: if the
  absolute kernel `∫_{w closed} |G_{I' I}|` is square integrable, `𝔖[G]` is Hilbert–Schmidt with
  the kernel `slabKernel G`.
* `integral_trace_eq_tsum_inner_slabOp`: **the slab trace formula** ([LP] `eq:slab-trace`, the
  coordinate case): for `R ≥ 2` slabs with square-integrable absolute kernels,
  `∫ tr (G₀(D₀) G₁(D₁) ⋯ G_{R-1}(D_{R-1})) = Tr (𝔖[G₀] 𝔖[G₁] ⋯ 𝔖[G_{R-1}])`,
  `D_j` the data of the slab `j` of the configuration, the slabs going down the time.

## References

* [LP] *Infinite-lattice reflection positivity for lattice QED in three dimensions* (paper host,
  `LPM1`), §4: `eq:slab-kernel`, Proposition `thm:slab-operators` (`eq:slab-trace`).
-/

@[expose] public section

open MeasureTheory CubicalCochain CubicalCell Set
open scoped ENNReal InnerProductSpace

namespace AbelianGauge

/-! ### The slab kernel -/

section Kernel

variable {Y : Type*} [AddCommGroup Y] [Fintype Y] {n : ℕ} {e' : Fin n → Y} {r : ℝ} {L : ℕ}
  {J : Type*} [MeasurableSpace J] [MeasurableSingletonClass J]

/-- **The slab kernel** of a slab integrand `G` ([LP] `eq:slab-kernel`): at the upper mirror
`(x', I')` and the lower mirror `(x, I)`, the integral over the closed interior variables `w` of
`G(slab data of (x, w, x'))_{I' I}`. -/
noncomputable def slabKernel (G : SlabData e' r L → Matrix J J ℂ) :
    (Configuration e' r 1 × J) × (Configuration e' r 1 × J) → ℂ :=
  fun p ↦ ∫ w, {w | IsClosedSlab e' r p.2.1 w p.1.1}.indicator
    (fun w ↦ G (slabData p.2.1 w p.1.1) p.1.2 p.2.2) w ∂slabMeasure e' r L

/-- **The absolute slab kernel**: `∫_{w closed} ‖G(slab data of (x, w, x'))_{I' I}‖`. -/
noncomputable def slabAbsKernel (G : SlabData e' r L → Matrix J J ℂ) :
    (Configuration e' r 1 × J) × (Configuration e' r 1 × J) → ℝ≥0∞ :=
  fun p ↦ ∫⁻ w, {w | IsClosedSlab e' r p.2.1 w p.1.1}.indicator
    (fun w ↦ ‖G (slabData p.2.1 w p.1.1) p.1.2 p.2.2‖ₑ) w ∂slabMeasure e' r L

open Classical in
/-- **The slab operator** `𝔖[G]` on the mirror space `L²(G × J)`, with the kernel `slabKernel G`
(`0` if the kernel is not square integrable, `hasL2Kernel_slabOp`). -/
noncomputable def slabOp [Finite J] (G : SlabData e' r L → Matrix J J ℂ) :
    Lp ℂ 2 (sliceMeasure e' r 1 J) →L[ℂ] Lp ℂ 2 (sliceMeasure e' r 1 J) :=
  if h : MemLp (slabKernel G) 2 ((sliceMeasure e' r 1 J).prod (sliceMeasure e' r 1 J)) then
    integralOperator _ h
  else 0

omit [Fintype Y] in
theorem measurable_slabIntegrand [Finite Y] [Finite J] (hr : r ≠ 0)
    {G : SlabData e' r L → Matrix J J ℂ} (hG : ∀ i j, Measurable fun D ↦ G D i j) :
    Measurable fun q : ((Configuration e' r 1 × J) × (Configuration e' r 1 × J)) ×
        SlabVar e' r L ↦
      {w | IsClosedSlab e' r q.1.2.1 w q.1.1.1}.indicator
        (fun w ↦ G (slabData q.1.2.1 w q.1.1.1) q.1.1.2 q.1.2.2) q.2 := by
  have hD := measurable_slabData (e' := e') (L := L) hr
  have hu : Measurable fun q : ((Configuration e' r 1 × J) × (Configuration e' r 1 × J)) ×
      SlabVar e' r L ↦ ((q.1.2.1, q.2), q.1.1.1) := by fun_prop
  have hGm : Measurable fun q : ((Configuration e' r 1 × J) × (Configuration e' r 1 × J)) ×
      SlabVar e' r L ↦ G (slabData q.1.2.1 q.2 q.1.1.1) q.1.1.2 q.1.2.2 := by
    have h : Measurable fun v : ((Configuration e' r 1 × SlabVar e' r L) ×
        Configuration e' r 1) × (J × J) ↦ G (slabData v.1.1.1 v.1.1.2 v.1.2) v.2.1 v.2.2 :=
      measurable_from_prod_countable_left fun ij ↦ (hG ij.1 ij.2).comp hD
    exact h.comp (f := fun q : ((Configuration e' r 1 × J) × (Configuration e' r 1 × J)) ×
      SlabVar e' r L ↦ (((q.1.2.1, q.2), q.1.1.1), (q.1.1.2, q.1.2.2))) (by fun_prop)
  have hS := (measurableSet_isClosedSlab (e' := e') (L := L) hr).preimage hu
  exact hGm.indicator hS

theorem measurable_slabAbsKernel [Finite J] (hr : 0 < r) {G : SlabData e' r L → Matrix J J ℂ}
    (hG : ∀ i j, Measurable fun D ↦ G D i j) : Measurable (slabAbsKernel G) := by
  have : SFinite (slabMeasure e' r L) :=
    @instSFiniteOfSigmaFinite _ _ _ (sigmaFinite_slabMeasure (e' := e') (L := L) hr)
  have h := (measurable_slabIntegrand hr.ne' hG).enorm
  have h' := h.lintegral_prod_right' (ν := slabMeasure e' r L)
  convert h' using 1
  funext p
  refine lintegral_congr fun w ↦ ?_
  simp only [enorm_indicator_eq_indicator_enorm]

theorem stronglyMeasurable_slabKernel [Finite J] (hr : 0 < r) {G : SlabData e' r L → Matrix J J ℂ}
    (hG : ∀ i j, Measurable fun D ↦ G D i j) : StronglyMeasurable (slabKernel G) := by
  have : SFinite (slabMeasure e' r L) :=
    @instSFiniteOfSigmaFinite _ _ _ (sigmaFinite_slabMeasure (e' := e') (L := L) hr)
  exact (measurable_slabIntegrand hr.ne' hG).stronglyMeasurable.integral_prod_right'
    (ν := slabMeasure e' r L)

omit [MeasurableSpace J] [MeasurableSingletonClass J] in
theorem enorm_slabKernel_le (G : SlabData e' r L → Matrix J J ℂ)
    (p : (Configuration e' r 1 × J) × (Configuration e' r 1 × J)) :
    ‖slabKernel G p‖ₑ ≤ slabAbsKernel G p := by
  refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
  refine lintegral_congr fun w ↦ ?_
  rw [enorm_indicator_eq_indicator_enorm]

/-- **The slab kernel is square integrable** if the absolute slab kernel is. -/
theorem memLp_slabKernel [Finite J] (hr : 0 < r) {G : SlabData e' r L → Matrix J J ℂ}
    (hG : ∀ i j, Measurable fun D ↦ G D i j)
    (h2 : ∫⁻ p, slabAbsKernel G p ^ 2 ∂((sliceMeasure e' r 1 J).prod (sliceMeasure e' r 1 J)) ≠
      ∞) :
    MemLp (slabKernel G) 2 ((sliceMeasure e' r 1 J).prod (sliceMeasure e' r 1 J)) :=
  L2Kernel.memLp_two_of_lintegral_ne_top
    (stronglyMeasurable_slabKernel hr hG).aestronglyMeasurable
    (ne_top_of_le_ne_top h2 (lintegral_mono fun p ↦
      pow_le_pow_left₀ (zero_le) (enorm_slabKernel_le G p) 2))

/-- **`𝔖[G]` has the slab kernel** when the absolute slab kernel is square integrable. -/
theorem hasL2Kernel_slabOp [Finite J] (hr : 0 < r) {G : SlabData e' r L → Matrix J J ℂ}
    (hG : ∀ i j, Measurable fun D ↦ G D i j)
    (h2 : ∫⁻ p, slabAbsKernel G p ^ 2 ∂((sliceMeasure e' r 1 J).prod (sliceMeasure e' r 1 J)) ≠
      ∞) :
    HasL2Kernel (slabOp G) (slabKernel G) := by
  classical
  have h := memLp_slabKernel hr hG h2
  rw [slabOp, dite_eq_left h]
  exact hasL2Kernel_integralOperator _ h

end Kernel

end AbelianGauge
