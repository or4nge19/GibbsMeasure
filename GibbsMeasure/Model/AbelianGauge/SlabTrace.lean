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
* `integral_trace_eq_tsum_inner_slabOp_sigma`: **the slab trace formula** ([LP] `eq:slab-trace`,
  the coordinate case) for `R ≥ 2` slabs of different heights `L j + 1` with square-integrable
  absolute kernels, `∫ tr (G₀(D₀) G₁(D₁) ⋯ G_{R-1}(D_{R-1})) = Tr (𝔖[G₀] 𝔖[G₁] ⋯ 𝔖[G_{R-1}])`,
  `D_j` the data of the slab `j` of the configuration, the slabs going down the time; the slab
  operators of slabs of different heights act on the same mirror space. Equal heights:
  `integral_trace_eq_tsum_inner_slabOp`.

## Scope

The fermions enter through `G`: for the chamber law, `G_j` is the slab fermion matrix of the
slab (`ExteriorAlgebra.slabFermionMatrix`) times its Maxwell weight. For scalar insertions the
regrouping of the chamber weight into slab matrices is done on the chains of levels of a cylinder
(`AbelianGauge.integral_photonFermionWeight_eq_tsum_inner`, `Model/AbelianGauge/ChamberChainTrace`,
through `AffineSignedPerm.det_chamberDirac_eq_trace_chainFock`). With Grassmann insertions
(the class `𝓘_Ξ` of [LP1] `eq:slab-trace`) the Berezin integral is not transported along the
relabeling `slabEquiv` and the twist `slabTwist` (`submatrix_slabTwist_mul_chamberDirac`); this
is owed (W103).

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

/-! ### The slab trace formula -/

section Trace

variable {T Y : Type*} [AddCommGroup T] [AddCommGroup Y] [Fintype T] [Fintype Y] {n : ℕ}
  {τ : T} {e' : Fin n → Y} {r : ℝ} {m : ℕ} {L : Fin (m + 2) → ℕ} {J : Type*} [Fintype J]
  [DecidableEq J] [MeasurableSpace J] [MeasurableSingletonClass J]

variable (e' r) in
/-- **The slab integrand of the slab `j` along the modes `I`**, at the lower mirrors `x` of the
slabs and the interior variables `w` of the slab `j` (of height `L j + 1`): the entry
`(I j, I (j + 1))` of `G j` at the data of the slab, on the closed slabs. Its integral over `w` is
the slab kernel (`integral_slabFactor`). -/
noncomputable def slabFactor (G : (j : Fin (m + 2)) → SlabData e' r (L j) → Matrix J J ℂ)
    (I : Fin (m + 2) → J) (x : Fin (m + 2) → Configuration e' r 1) (j : Fin (m + 2))
    (w : SlabVar e' r (L j)) : ℂ :=
  {w | IsClosedSlab e' r (x j) w (x ((finRotate (m + 2)).symm j))}.indicator
    (fun w ↦ G j (slabData (x j) w (x ((finRotate (m + 2)).symm j))) (I j)
      (I (finRotate (m + 2) j))) w

omit [Fintype T] [Fintype J] [DecidableEq J] [MeasurableSpace J] [MeasurableSingletonClass J]
  [AddCommGroup T] in
theorem integral_slabFactor (G : (j : Fin (m + 2)) → SlabData e' r (L j) → Matrix J J ℂ)
    (I : Fin (m + 2) → J) (x : Fin (m + 2) → Configuration e' r 1) (j : Fin (m + 2)) :
    ∫ w, slabFactor e' r G I x j w ∂slabMeasure e' r (L j) =
      slabKernel (G j) ((x ((finRotate (m + 2)).symm j), I j), (x j, I (finRotate (m + 2) j))) :=
  rfl

omit [Fintype T] [Fintype J] [DecidableEq J] [MeasurableSpace J] [MeasurableSingletonClass J]
  [AddCommGroup T] in
theorem lintegral_enorm_slabFactor (G : (j : Fin (m + 2)) → SlabData e' r (L j) → Matrix J J ℂ)
    (I : Fin (m + 2) → J) (x : Fin (m + 2) → Configuration e' r 1) (j : Fin (m + 2)) :
    ∫⁻ w, ‖slabFactor e' r G I x j w‖ₑ ∂slabMeasure e' r (L j) =
      slabAbsKernel (G j)
        ((x ((finRotate (m + 2)).symm j), I j), (x j, I (finRotate (m + 2) j))) := by
  refine lintegral_congr fun w ↦ ?_
  rw [slabFactor, enorm_indicator_eq_indicator_enorm]

omit [Fintype T] [Fintype Y] [AddCommGroup T] [MeasurableSpace J] [MeasurableSingletonClass J]
  in
/-- **The closed integrand as a sum over the modes**: on the families of slabs, the trace of the
product of the slab integrands at the closed slabs is `∑_I ∏ⱼ slabFactor`. -/
theorem indicator_trace_eq_sum_prod_slabFactor
    (G : (j : Fin (m + 2)) → SlabData e' r (L j) → Matrix J J ℂ)
    (q : (j : Fin (m + 2)) → Configuration e' r 1 × SlabVar e' r (L j)) :
    {q | ClosedSlabsSigma e' r q}.indicator
        (fun q ↦ Matrix.trace (List.ofFn fun j ↦ G j (slabsDataSigma q j)).prod) q =
      ∑ I : Fin (m + 2) → J, ∏ j, slabFactor e' r G I (fun j ↦ (q j).1) j (q j).2 := by
  classical
  by_cases h : ClosedSlabsSigma e' r q
  · rw [indicator_of_mem (show q ∈ {q | ClosedSlabsSigma e' r q} from h),
      Matrix.trace_list_ofFn_prod]
    refine Finset.sum_congr rfl fun I _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
    rw [slabFactor, indicator_of_mem (show (q j).2 ∈ {w | IsClosedSlab e' r (q j).1 w
      (q ((finRotate (m + 2)).symm j)).1} from h j)]
    rfl
  · rw [indicator_of_notMem (show q ∉ {q | ClosedSlabsSigma e' r q} from h)]
    obtain ⟨j, hj⟩ := not_forall.1 h
    refine (Finset.sum_eq_zero fun I _ ↦ Finset.prod_eq_zero (Finset.mem_univ j) ?_).symm
    rw [slabFactor, indicator_of_notMem (show (q j).2 ∉ {w | IsClosedSlab e' r (q j).1 w
      (q ((finRotate (m + 2)).symm j)).1} from hj)]

omit [Fintype T] [Fintype Y] [AddCommGroup T] [Fintype J] [DecidableEq J] in
theorem measurable_slabFactor [Finite Y] [Finite J] (hr : r ≠ 0)
    {G : (j : Fin (m + 2)) → SlabData e' r (L j) → Matrix J J ℂ}
    (hG : ∀ j i i', Measurable fun D ↦ G j D i i') (I : Fin (m + 2) → J) (j : Fin (m + 2)) :
    Measurable fun p : (Fin (m + 2) → Configuration e' r 1) ×
        ((j : Fin (m + 2)) → SlabVar e' r (L j)) ↦
      slabFactor e' r G I p.1 j (p.2 j) :=
  (measurable_slabIntegrand hr (hG j)).comp
    (f := fun p : (Fin (m + 2) → Configuration e' r 1) ×
        ((j : Fin (m + 2)) → SlabVar e' r (L j)) ↦
      (((p.1 ((finRotate (m + 2)).symm j), I j), (p.1 j, I (finRotate (m + 2) j))), p.2 j))
    (by fun_prop)

omit [Fintype T] [Fintype Y] [AddCommGroup T] [Fintype J] [DecidableEq J] in
theorem measurable_slabFactor_apply [Finite Y] [Finite J] (hr : r ≠ 0)
    {G : (j : Fin (m + 2)) → SlabData e' r (L j) → Matrix J J ℂ}
    (hG : ∀ j i i', Measurable fun D ↦ G j D i i') (I : Fin (m + 2) → J)
    (x : Fin (m + 2) → Configuration e' r 1) (j : Fin (m + 2)) :
    Measurable (slabFactor e' r G I x j) :=
  (measurable_slabIntegrand hr (hG j)).comp
    (f := fun w : SlabVar e' r (L j) ↦
      (((x ((finRotate (m + 2)).symm j), I j), (x j, I (finRotate (m + 2) j))), w))
    (by fun_prop)

omit [Fintype T] [AddCommGroup T] [DecidableEq J] [Fintype J] in
/-- **A cyclic product of kernels along fixed modes** is at most the cyclic integral over the
mirror space. -/
theorem lintegral_cyclicKernel_modes_le [Finite J] (hr : 0 < r)
    {κ : Fin (m + 2) → (Configuration e' r 1 × J) × (Configuration e' r 1 × J) → ℝ≥0∞}
    (hκ : ∀ j, Measurable (κ j)) (I : Fin (m + 2) → J) :
    ∫⁻ z, ∏ j, κ j ((z j, I j), (z (finRotate (m + 2) j), I (finRotate (m + 2) j)))
        ∂(Measure.pi fun _ ↦ (volume : Measure (Configuration e' r 1))) ≤
      ∫⁻ y, cyclicKernel κ y ∂(Measure.pi fun _ ↦ sliceMeasure e' r 1 J) := by
  classical
  have := Fintype.ofFinite J
  have := sigmaFinite_volume_configuration (e := e') (k := 1) hr
  have hm : Measurable (cyclicKernel κ) := Finset.measurable_prod _ fun j _ ↦
    (hκ j).comp ((measurable_pi_apply j).prodMk (measurable_pi_apply _))
  rw [lintegral_pi_prod_count hm]
  exact lintegral_mono fun z ↦ Finset.single_le_sum (f := fun I' : Fin (m + 2) → J ↦
    cyclicKernel κ fun i ↦ (z i, I' i)) (fun _ _ ↦ zero_le) (Finset.mem_univ I)

omit [Fintype T] [AddCommGroup T] [DecidableEq J] [Fintype J] in
/-- **The slab factors along fixed modes are jointly integrable** over the lower mirrors and the
interior variables, if the absolute slab kernels are square integrable. -/
theorem integrable_prod_slabFactor [Finite J] (hr : 0 < r)
    {G : (j : Fin (m + 2)) → SlabData e' r (L j) → Matrix J J ℂ}
    (hG : ∀ j i i', Measurable fun D ↦ G j D i i')
    (h2 : ∀ j, ∫⁻ p, slabAbsKernel (G j) p ^ 2
      ∂((sliceMeasure e' r 1 J).prod (sliceMeasure e' r 1 J)) ≠ ∞) (I : Fin (m + 2) → J) :
    Integrable (fun p : (Fin (m + 2) → Configuration e' r 1) ×
        ((j : Fin (m + 2)) → SlabVar e' r (L j)) ↦ ∏ j, slabFactor e' r G I p.1 j (p.2 j))
      ((Measure.pi fun _ ↦ (volume : Measure (Configuration e' r 1))).prod
        (Measure.pi fun j ↦ slabMeasure e' r (L j))) := by
  have := sigmaFinite_volume_configuration (e := e') (k := 1) hr
  have := fun j ↦ sigmaFinite_slabMeasure (e' := e') (L := L j) hr
  have := sigmaFinite_sliceMeasure (e := e') (k := 1) (I := J) hr
  have hm := fun j ↦ measurable_slabFactor hr.ne' hG I j
  refine ⟨(Finset.measurable_prod _ fun j _ ↦ hm j).aestronglyMeasurable, ?_⟩
  have hprod : ∀ p : (Fin (m + 2) → Configuration e' r 1) ×
      ((j : Fin (m + 2)) → SlabVar e' r (L j)),
      ‖∏ j, slabFactor e' r G I p.1 j (p.2 j)‖ₑ = ∏ j, ‖slabFactor e' r G I p.1 j (p.2 j)‖ₑ :=
    fun p ↦ by
      rw [← ofReal_norm, norm_prod, ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ norm_nonneg _]
      simp only [ofReal_norm]
  rw [HasFiniteIntegral]
  simp only [hprod]
  have hmeas : Measurable fun p : (Fin (m + 2) → Configuration e' r 1) ×
      ((j : Fin (m + 2)) → SlabVar e' r (L j)) ↦ ∏ j, ‖slabFactor e' r G I p.1 j (p.2 j)‖ₑ :=
    Finset.measurable_prod _ fun j _ ↦ (hm j).enorm
  rw [lintegral_prod _ hmeas.aemeasurable]
  have hpi : ∀ x : Fin (m + 2) → Configuration e' r 1,
      ∫⁻ w, ∏ j, ‖slabFactor e' r G I x j (w j)‖ₑ ∂(Measure.pi fun j ↦ slabMeasure e' r (L j)) =
        ∏ j, slabAbsKernel (G j)
          ((x ((finRotate (m + 2)).symm j), I j), (x j, I (finRotate (m + 2) j))) := fun x ↦ by
    rw [lintegral_pi_prod (fun j ↦ slabMeasure e' r (L j))
      (g := fun j w ↦ ‖slabFactor e' r G I x j w‖ₑ)
      fun j ↦ (measurable_slabFactor_apply hr.ne' hG I x j).enorm]
    exact Finset.prod_congr rfl fun j _ ↦ lintegral_enorm_slabFactor G I x j
  simp only [hpi]
  rw [lintegral_pi_comp_equiv (finRotate (m + 2))]
  simp only [Equiv.apply_symm_apply]
  exact (lintegral_cyclicKernel_modes_le hr (fun j ↦ measurable_slabAbsKernel hr (hG j)) I).trans_lt
    (lintegral_cyclicKernel_lt_top _ (fun j ↦ measurable_slabAbsKernel hr (hG j)) h2)

/-- **The slab trace formula for slabs of different heights** ([LP] `eq:slab-trace`, in the
coordinate time-slice framework): cut the times into `m + 2` slabs, the slab `j` of `L j + 1`
steps at the times `e ⟨j, 0⟩ < ⋯ < e ⟨j, L j⟩` and above the slab `j + 1`. For slab integrands
`G j` with square-integrable absolute slab kernels, in every countable Hilbert basis of the
mirror space `L²(G × J)`,

`∫ tr (G₀(D₀) G₁(D₁) ⋯ G_{m+1}(D_{m+1})) = Tr (𝔖[G₀] 𝔖[G₁] ⋯ 𝔖[G_{m+1}])`,

`D_j` the data of the slab `j` of the configuration (`restrictSlabSigma`). The proof is Fubini over
the interior variables of the slabs (`integral_eq_integral_slabsDataSigma`, the electric integers
summed jointly with the other interior variables) and the cyclic trace formula of kernel operators
(`MeasureTheory.tsum_inner_list_prod_apply_eq_integral_cyclicKernel`). The equal heights are
`integral_trace_eq_tsum_inner_slabOp`. -/
theorem integral_trace_eq_tsum_inner_slabOp_sigma (hr : 0 < r)
    {e : (Σ j : Fin (m + 2), Fin (L j + 1)) ≃ T}
    (he₁ : ∀ j (l : Fin (L j)), e ⟨j, l.castSucc⟩ + τ = e ⟨j, l.succ⟩)
    (he₂ : ∀ j, e ⟨j, Fin.last (L j)⟩ + τ = e ⟨(finRotate (m + 2)).symm j, 0⟩)
    {G : (j : Fin (m + 2)) → SlabData e' r (L j) → Matrix J J ℂ}
    (hG : ∀ j i i', Measurable fun D ↦ G j D i i')
    (h2 : ∀ j, ∫⁻ p, slabAbsKernel (G j) p ^ 2
      ∂((sliceMeasure e' r 1 J).prod (sliceMeasure e' r 1 J)) ≠ ∞)
    {κ : Type*} [Countable κ] (b : HilbertBasis κ ℂ (Lp ℂ 2 (sliceMeasure e' r 1 J))) :
    ∫ c, Matrix.trace (List.ofFn fun j ↦
        G j (restrictSlabSigma τ e' r e j (sliceData τ e' r c))).prod =
      ∑' k, ⟪b k, (List.ofFn fun j ↦ slabOp (G j)).prod (b k)⟫_ℂ := by
  have := sigmaFinite_volume_configuration (e := e') (k := 1) hr
  have := fun j ↦ sigmaFinite_slabMeasure (e' := e') (L := L j) hr
  have := sigmaFinite_sliceMeasure (e := e') (k := 1) (I := J) hr
  -- the right side: the cyclic kernel integral
  rw [tsum_inner_list_prod_apply_eq_integral_cyclicKernel (fun j ↦ slabOp (G j))
      (fun j ↦ slabKernel (G j)) (fun j ↦ hasL2Kernel_slabOp hr (hG j) (h2 j))
      (fun j ↦ memLp_slabKernel hr (hG j) (h2 j))
      (fun j ↦ stronglyMeasurable_slabKernel hr (hG j)) b,
    integral_pi_prod_count (integrable_cyclicKernel (fun j ↦ memLp_slabKernel hr (hG j) (h2 j))
      (fun j ↦ stronglyMeasurable_slabKernel hr (hG j))),
    integral_pi_comp_equiv (finRotate (m + 2)).symm]
  -- the left side: grouped by slabs
  have hF : StronglyMeasurable fun D : (j : Fin (m + 2)) → SlabData e' r (L j) ↦
      Matrix.trace (List.ofFn fun j ↦ G j (D j)).prod := by
    have h : (fun D : (j : Fin (m + 2)) → SlabData e' r (L j) ↦
        Matrix.trace (List.ofFn fun j ↦ G j (D j)).prod) = fun D ↦
          ∑ I : Fin (m + 2) → J, ∏ j, G j (D j) (I j) (I (finRotate (m + 2) j)) :=
      funext fun D ↦ Matrix.trace_list_ofFn_prod _
    rw [h]
    exact (Finset.measurable_sum _ fun I _ ↦ Finset.measurable_prod _ fun j _ ↦
      (hG j _ _).comp (measurable_pi_apply j)).stronglyMeasurable
  rw [integral_eq_integral_slabsDataSigma hr he₁ he₂ hF]
  simp only [indicator_trace_eq_sum_prod_slabFactor]
  -- regroup the families of slabs into lower mirrors and interior variables
  have hE := measurePreserving_piProdEquivProdPi (fun j : Fin (m + 2) ↦ SlabVar e' r (L j))
    (fun _ ↦ (volume : Measure (Configuration e' r 1))) (fun j ↦ slabMeasure e' r (L j))
  rw [← hE.symm.integral_comp (MeasurableEquiv.piProdEquivProdPi _).symm.measurableEmbedding]
  change ∫ p, ∑ I : Fin (m + 2) → J, ∏ j, slabFactor e' r G I p.1 j (p.2 j)
    ∂((Measure.pi fun _ ↦ (volume : Measure (Configuration e' r 1))).prod
      (Measure.pi fun j ↦ slabMeasure e' r (L j))) = _
  have hpt : ∀ (x : Fin (m + 2) → Configuration e' r 1) (I : Fin (m + 2) → J),
      cyclicKernel (fun j ↦ slabKernel (G j)) (fun i ↦ (x ((finRotate (m + 2)).symm i), I i)) =
        ∫ w, ∏ j, slabFactor e' r G I x j (w j) ∂(Measure.pi fun j ↦ slabMeasure e' r (L j)) := by
    intro x I
    rw [integral_fintype_prod_eq_prod (f := fun j w ↦ slabFactor e' r G I x j w)]
    simp only [cyclicKernel, integral_slabFactor, Equiv.symm_apply_apply]
  simp only [hpt]
  rw [integral_finsetSum _ fun I _ ↦ integrable_prod_slabFactor hr hG h2 I,
    integral_finsetSum _ fun I _ ↦ (integrable_prod_slabFactor hr hG h2 I).integral_prod_left]
  exact Finset.sum_congr rfl fun I _ ↦ integral_prod _ (integrable_prod_slabFactor hr hG h2 I)

/-- **The slab trace formula** ([LP] `eq:slab-trace`, in the coordinate time-slice framework):
cut the times into `m + 2` slabs of `L + 1` steps, the slab `j` at the times `e (j, 0) < ⋯ <
e (j, L)` and above the slab `j + 1`. For slab integrands `G j` with square-integrable absolute
slab kernels, in every countable Hilbert basis of the mirror space `L²(G × J)`,

`∫ tr (G₀(D₀) G₁(D₁) ⋯ G_{m+1}(D_{m+1})) = Tr (𝔖[G₀] 𝔖[G₁] ⋯ 𝔖[G_{m+1}])`,

`D_j` the data of the slab `j` of the configuration (`restrictSlab`): the equal heights of
`integral_trace_eq_tsum_inner_slabOp_sigma`. -/
theorem integral_trace_eq_tsum_inner_slabOp {L : ℕ} (hr : 0 < r)
    {e : Fin (m + 2) × Fin (L + 1) ≃ T}
    (he₁ : ∀ j (l : Fin L), e (j, l.castSucc) + τ = e (j, l.succ))
    (he₂ : ∀ j, e (finRotate (m + 2) j, Fin.last L) + τ = e (j, 0))
    {G : Fin (m + 2) → SlabData e' r L → Matrix J J ℂ}
    (hG : ∀ j i i', Measurable fun D ↦ G j D i i')
    (h2 : ∀ j, ∫⁻ p, slabAbsKernel (G j) p ^ 2
      ∂((sliceMeasure e' r 1 J).prod (sliceMeasure e' r 1 J)) ≠ ∞)
    {κ : Type*} [Countable κ] (b : HilbertBasis κ ℂ (Lp ℂ 2 (sliceMeasure e' r 1 J))) :
    ∫ c, Matrix.trace (List.ofFn fun j ↦ G j (restrictSlab τ e' r e j (sliceData τ e' r c))).prod =
      ∑' k, ⟪b k, (List.ofFn fun j ↦ slabOp (G j)).prod (b k)⟫_ℂ :=
  integral_trace_eq_tsum_inner_slabOp_sigma (L := fun _ ↦ L)
    (e := (Equiv.sigmaEquivProd _ _).trans e) hr (fun j l ↦ he₁ j l)
    (fun j ↦ by
      have h := he₂ ((finRotate (m + 2)).symm j)
      rw [Equiv.apply_symm_apply] at h
      exact h) hG h2 b

end Trace

end AbelianGauge
