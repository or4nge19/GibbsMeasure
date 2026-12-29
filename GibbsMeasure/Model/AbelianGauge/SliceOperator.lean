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
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# The slice transfer operators

On the configurations `G = Configuration e r (k + 1)` of a slice, with fermion modes in finite
sets `I` (a link plane) and `J` (a site plane), the slice Hilbert spaces are `L²(G × I)` and
`L²(G × J)`, `G × I` carrying the configuration measure times counting measure. This file defines
the operators of [LP] `eq:slab-electric-operators`–`eq:slab-shifted-hs` on them:

* `sliceX ζ w b N`: the operator `r^{-v/2} X_b = e^{-|E - w|²/4} P_G M_b : L²(G × J) → L²(G × I)`
  (`X_b = K_w^{1/2} M_b` of [LP], `K^{1/2} = r^{v/2} e^{-|E|²/4} P_G`, `v` the number of gauge
  parameters) with the kernel
  `κ_{ζ_i, w}(c - c') e^{-‖F(c') + b‖²/4} N(c')_{ij}` (`halfKernelMul`), `κ_{ζ, w} = halfKernel ζ w`
  the half electric kernel of the charge `ζ_i` of the mode `i` with the Bloch twist `w` (`w = 0`:
  no twist), `b` a real magnetic perturbation and `N` a bounded measurable matrix of half-slab
  amplitudes; it has this kernel (`hasL2Kernel_sliceX`) and is Hilbert–Schmidt.
* `sliceTranslation s`: the unitary translation `Φ(c, i) ↦ Φ(c + s, i)`, the operator
  `e^{i⟨β, E⟩}` of a real electric field `β` for `s = [β, 0]`.
* `hasL2Kernel_sliceQ`: **the kernel of `X_{b'}⋆ U_s X_b`** is
  `((c', j'), (c, j)) ↦ ∑ᵢ conj (w'(c')_{ij'}) electricKernel ζᵢ w (c' - c + s) w(c)_{ij}`,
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

omit [Fintype X] in
/-- **The configurations form a countably generated measurable space**: the σ-algebra is the
pullback of that of the box representatives, `mk ∘ boxRep = id`. -/
theorem countablyGenerated_configuration [Finite X] (hr : r ≠ 0) :
    MeasurableSpace.CountablyGenerated (Configuration e r k) := by
  have h : (inferInstance : MeasurableSpace (Configuration e r k)) =
      MeasurableSpace.comap (boxRep e r k) inferInstance := by
    refine le_antisymm (fun s hs ↦ ⟨QuotientAddGroup.mk ⁻¹' s, measurable_mk hs, ?_⟩)
      (measurable_boxRep hr).comap_le
    ext c
    simp [mk_boxRep]
  have hc := MeasurableSpace.CountablyGenerated.comap (boxRep e r k)
  rw [← h] at hc
  exact hc

/-- **The slice Hilbert space has a countable Hilbert basis**: the configuration space is
countably generated and the slice measure `s`-finite, so `L²(G × I)` is separable. -/
theorem exists_countable_hilbertBasis_slice [Finite I] (hr : 0 < r) :
    ∃ (w : Set (Lp ℂ 2 (sliceMeasure e r k I))) (_ : Countable w),
      Nonempty (HilbertBasis w ℂ (Lp ℂ 2 (sliceMeasure e r k I))) := by
  have := countablyGenerated_configuration (e := e) (k := k) hr.ne'
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  have : MeasurableSpace.CountablyGenerated (Configuration e r k × I) := inferInstance
  have : SFinite (sliceMeasure e r k I) := inferInstance
  have : MeasureTheory.IsSeparable (sliceMeasure e r k I) := inferInstance
  have : SecondCountableTopology (Lp ℂ 2 (sliceMeasure e r k I)) :=
    MeasureTheory.Lp.SecondCountableTopology
  exact exists_countable_hilbertBasis ℂ _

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

omit [MeasurableSingletonClass I] in
/-- Conjugating by a slice translation translates both variables of the kernel. -/
theorem HasL2Kernel.conj_sliceTranslation [Finite I] (hr : 0 < r)
    (s : Configuration e r k)
    {T : Lp ℂ 2 (sliceMeasure e r k I) →L[ℂ] Lp ℂ 2 (sliceMeasure e r k I)}
    {K : (Configuration e r k × I) × (Configuration e r k × I) → ℂ}
    (hT : HasL2Kernel T K) :
    HasL2Kernel ((sliceTranslation I hr s : Lp ℂ 2 (sliceMeasure e r k I) →L[ℂ]
        Lp ℂ 2 (sliceMeasure e r k I)) ∘L T ∘L
      (sliceTranslation I hr (-s) : Lp ℂ 2 (sliceMeasure e r k I) →L[ℂ]
        Lp ℂ 2 (sliceMeasure e r k I)))
      fun p ↦ K ((p.1.1 + s, p.1.2), (p.2.1 + s, p.2.2)) := by
  let g : (Configuration e r k × I) ≃ᵐ (Configuration e r k × I) :=
    { toFun := fun p ↦ (p.1 + s, p.2)
      invFun := fun p ↦ (p.1 + -s, p.2)
      left_inv := by intro p; simp
      right_inv := by intro p; simp
      measurable_toFun := (measurePreserving_sliceShift hr s).measurable
      measurable_invFun := (measurePreserving_sliceShift hr (-s)).measurable }
  have hg : MeasurePreserving g (sliceMeasure e r k I) (sliceMeasure e r k I) :=
    measurePreserving_sliceShift hr s
  exact hT.conj_measurePreserving g hg

end Space

/-! ### Bounds on the half kernel -/

theorem exists_norm_halfKernel_le (hr : 0 < r) :
    ∃ M : ℝ, ∀ (ζ : CubicalCell X ι k → ℤ) (w : CubicalCell X ι (k + 1) → ℝ)
      (c : Configuration e r (k + 1)), ‖halfKernel e r k ζ w c‖ ≤ M := by
  have ht : (1 / 2 : ℝ≥0) ≠ 0 := by norm_num
  set M := ((√(2 * π * (1 / 2 : ℝ≥0)))⁻¹ * (2 + √(2 * π * (1 / 2 : ℝ≥0)) / r)) ^
    Fintype.card (CubicalCell X ι (k + 1))
  refine ⟨M, fun ζ w c ↦ ?_⟩
  have h := enorm_gaugeAverage_le (e := e) hr ζ
    (f := blochFibre e r (k + 1) (1 / 2) w) (K := ENNReal.ofReal M)
    (fun c ↦ by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal ((norm_blochFibre_le hr ht w c).trans (heatFibre_le hr ht c)))
    c
  rw [← ofReal_norm] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h

theorem lintegral_enorm_halfKernel_le (hr : 0 < r) (ζ : CubicalCell X ι k → ℤ)
    (w : CubicalCell X ι (k + 1) → ℝ) : ∫⁻ c, ‖halfKernel e r k ζ w c‖ₑ ≤ 1 :=
  (lintegral_enorm_gaugeAverage_le hr ζ (measurable_blochFibre hr (by norm_num) w)).trans
    (lintegral_enorm_blochFibre_le hr (by norm_num) w)

theorem integrable_halfKernel (hr : 0 < r) (ζ : CubicalCell X ι k → ℤ)
    (w : CubicalCell X ι (k + 1) → ℝ) : Integrable (halfKernel e r k ζ w) :=
  ⟨(measurable_halfKernel hr ζ w).aestronglyMeasurable,
    (lintegral_enorm_halfKernel_le hr ζ w).trans_lt ENNReal.one_lt_top⟩

/-! ### The slice operators -/

section Operators

variable {I J : Type*} [MeasurableSpace I] [MeasurableSpace J]

variable (e r k) in
/-- **The magnetic weight** `w(c) = e^{-‖F(c) + b‖²/4} N(c)` of a slice configuration, with the
matrix `N` of half-slab amplitudes ([LP] `eq:slab-magnetic-multiplier`). -/
noncomputable def magneticWeight (b : CubicalCell X ι (k + 1 + 1) → ℝ)
    (N : Configuration e r (k + 1) → Matrix I J ℂ) (c : Configuration e r (k + 1)) (i : I)
    (j : J) : ℂ :=
  (Real.exp (-(∑ σ, (fieldStrength e r (k + 1) c σ + b σ) ^ 2) / 4) : ℂ) * N c i j

omit [MeasurableSpace I] [MeasurableSpace J] in
theorem measurable_magneticWeight (b : CubicalCell X ι (k + 1 + 1) → ℝ)
    {N : Configuration e r (k + 1) → Matrix I J ℂ} (hN : ∀ i j, Measurable fun c ↦ N c i j)
    (i : I) (j : J) : Measurable fun c ↦ magneticWeight e r k b N c i j :=
  (Complex.measurable_ofReal.comp (measurable_exp.comp ((Finset.measurable_sum _
    fun σ _ ↦ (((measurable_pi_apply σ).comp measurable_fieldStrength).add_const _).pow_const
      2).neg.div_const 4))).mul (hN i j)

omit [MeasurableSpace I] [MeasurableSpace J] in
theorem norm_magneticWeight_le (b : CubicalCell X ι (k + 1 + 1) → ℝ)
    {N : Configuration e r (k + 1) → Matrix I J ℂ} {C : ℝ} (hNC : ∀ c i j, ‖N c i j‖ ≤ C)
    (c : Configuration e r (k + 1)) (i : I) (j : J) : ‖magneticWeight e r k b N c i j‖ ≤ C := by
  rw [magneticWeight, norm_mul, Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le]
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hNC c i j)
  rw [exp_le_one_iff, neg_div]
  exact neg_nonpos.2 (by positivity)

omit [MeasurableSpace I] [MeasurableSpace J] in
/-- The magnetic weights of bounded measurable amplitudes are essentially bounded. -/
theorem memLp_top_magneticWeight (b : CubicalCell X ι (k + 1 + 1) → ℝ)
    {N : Configuration e r (k + 1) → Matrix I J ℂ} (hN : ∀ i j, Measurable fun c ↦ N c i j)
    {C : ℝ} (hNC : ∀ c i j, ‖N c i j‖ ≤ C) (i : I) (j : J) :
    MemLp (fun c ↦ magneticWeight e r k b N c i j) ∞ :=
  Lp.memLp_top_of_norm_le (measurable_magneticWeight b hN i j).aestronglyMeasurable
    fun c ↦ norm_magneticWeight_le b hNC c i j

variable (e r k) in
/-- **The kernel of `X_b = K_w^{1/2} M_b`**: `((c, i), (c', j)) ↦ κ_{ζ_i, w}(c - c') m(c')_{ij}`,
`m` the magnetic weight. -/
noncomputable def halfKernelMul (ζ : I → CubicalCell X ι k → ℤ)
    (w : CubicalCell X ι (k + 1) → ℝ) (b : CubicalCell X ι (k + 1 + 1) → ℝ)
    (N : Configuration e r (k + 1) → Matrix I J ℂ)
    (p : (Configuration e r (k + 1) × I) × (Configuration e r (k + 1) × J)) : ℂ :=
  halfKernel e r k (ζ p.1.2) w (p.1.1 - p.2.1) * magneticWeight e r k b N p.2.1 p.1.2 p.2.2

theorem measurable_halfKernelMul [Countable I] [MeasurableSingletonClass I] [Countable J]
    [MeasurableSingletonClass J] (hr : 0 < r) (ζ : I → CubicalCell X ι k → ℤ)
    (w : CubicalCell X ι (k + 1) → ℝ)
    (b : CubicalCell X ι (k + 1 + 1) → ℝ) {N : Configuration e r (k + 1) → Matrix I J ℂ}
    (hN : ∀ i j, Measurable fun c ↦ N c i j) : Measurable (halfKernelMul e r k ζ w b N) := by
  have hsub := measurable_sub_configuration (e := e) (k := k + 1) hr.ne'
  have hκ : Measurable fun q : Configuration e r (k + 1) × I ↦ halfKernel e r k (ζ q.2) w q.1 :=
    measurable_from_prod_countable_left fun i ↦ measurable_halfKernel hr (ζ i) w
  have hw : Measurable fun q : Configuration e r (k + 1) × I × J ↦
      magneticWeight e r k b N q.1 q.2.1 q.2.2 :=
    measurable_from_prod_countable_left fun ij ↦ measurable_magneticWeight b hN ij.1 ij.2
  have h1 : Measurable fun p : (Configuration e r (k + 1) × I) × (Configuration e r (k + 1) × J) ↦
      p.1.1 - p.2.1 :=
    hsub.comp (f := fun p : (Configuration e r (k + 1) × I) × (Configuration e r (k + 1) × J) ↦
      (p.1.1, p.2.1)) (by fun_prop)
  have h2 : Measurable fun p : (Configuration e r (k + 1) × I) × (Configuration e r (k + 1) × J) ↦
      halfKernel e r k (ζ p.1.2) w (p.1.1 - p.2.1) :=
    hκ.comp (f := fun p : (Configuration e r (k + 1) × I) × (Configuration e r (k + 1) × J) ↦
      (p.1.1 - p.2.1, p.1.2)) (h1.prodMk (by fun_prop))
  have h3 : Measurable fun p : (Configuration e r (k + 1) × I) × (Configuration e r (k + 1) × J) ↦
      magneticWeight e r k b N p.2.1 p.1.2 p.2.2 :=
    hw.comp (f := fun p : (Configuration e r (k + 1) × I) × (Configuration e r (k + 1) × J) ↦
      (p.2.1, p.1.2, p.2.2)) (by fun_prop)
  exact h2.mul h3

theorem memLp_halfKernelMul [Finite I] [MeasurableSingletonClass I] [Finite J]
    [MeasurableSingletonClass J] (hr : 0 < r) (ζ : I → CubicalCell X ι k → ℤ)
    (w : CubicalCell X ι (k + 1) → ℝ)
    (b : CubicalCell X ι (k + 1 + 1) → ℝ) {N : Configuration e r (k + 1) → Matrix I J ℂ}
    (hN : ∀ i j, Measurable fun c ↦ N c i j) {C : ℝ} (hNC : ∀ c i j, ‖N c i j‖ ≤ C) :
    MemLp (halfKernelMul e r k ζ w b N) 2
      ((sliceMeasure e r (k + 1) I).prod (sliceMeasure e r (k + 1) J)) :=
  have hM := exists_norm_halfKernel_le (e := e) (k := k) hr
  memLp_halfKernel_mul_magnetic (C := ENNReal.ofReal C) hr
    (κ := fun i ↦ halfKernel e r k (ζ i) w) (fun i ↦ measurable_halfKernel hr (ζ i) w)
    (K := ENNReal.ofReal hM.choose) ENNReal.ofReal_ne_top
    (fun i c ↦ by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hM.choose_spec (ζ i) w c))
    (fun i ↦ lintegral_enorm_halfKernel_le hr (ζ i) w) b hN ENNReal.ofReal_ne_top
    fun c i j ↦ by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hNC c i j)

open scoped Classical in
variable (e r k) in
/-- **The slice operator** `r^{-v/2} X_b : L²(G × J) → L²(G × I)`, `X_b = K^{1/2} M_b` of
[LP] `eq:slab-magnetic-multiplier` (`K^{1/2} = r^{v/2} e^{-|E|²/4} P_G`,
eq:slab-electric-square-root; `v` the number of gauge parameters), with the kernel
`halfKernelMul` (`0` if the kernel is not square
integrable, which does not happen for bounded measurable `N`, `memLp_halfKernelMul`). -/
noncomputable def sliceX [Finite I] [MeasurableSingletonClass I] [Finite J]
    [MeasurableSingletonClass J] (ζ : I → CubicalCell X ι k → ℤ) (w : CubicalCell X ι (k + 1) → ℝ)
    (b : CubicalCell X ι (k + 1 + 1) → ℝ) (N : Configuration e r (k + 1) → Matrix I J ℂ) :
    Lp ℂ 2 (sliceMeasure e r (k + 1) J) →L[ℂ] Lp ℂ 2 (sliceMeasure e r (k + 1) I) :=
  if h : MemLp (halfKernelMul e r k ζ w b N) 2
      ((sliceMeasure e r (k + 1) I).prod (sliceMeasure e r (k + 1) J)) then
    integralOperator _ h
  else 0

theorem sliceX_eq [Finite I] [MeasurableSingletonClass I] [Finite J] [MeasurableSingletonClass J]
    {ζ : I → CubicalCell X ι k → ℤ} {w : CubicalCell X ι (k + 1) → ℝ}
    {b : CubicalCell X ι (k + 1 + 1) → ℝ} {N : Configuration e r (k + 1) → Matrix I J ℂ}
    (h : MemLp (halfKernelMul e r k ζ w b N) 2
      ((sliceMeasure e r (k + 1) I).prod (sliceMeasure e r (k + 1) J))) :
    sliceX e r k ζ w b N = integralOperator _ h := by
  classical
  unfold sliceX
  rw [dite_eq_left h]

theorem HasL2Kernel.congr_op {Y' X' : Type*} [MeasurableSpace X'] [MeasurableSpace Y']
    {μ' : Measure X'} {ν' : Measure Y'} {T T' : Lp ℂ 2 μ' →L[ℂ] Lp ℂ 2 ν'} {K : Y' × X' → ℂ}
    (h : T = T') (hT : HasL2Kernel T K) : HasL2Kernel T' K :=
  h ▸ hT

theorem HasL2Kernel.congr_kernel {Y' X' : Type*} [MeasurableSpace X'] [MeasurableSpace Y']
    {μ' : Measure X'} {ν' : Measure Y'} {T : Lp ℂ 2 μ' →L[ℂ] Lp ℂ 2 ν'} {K K' : Y' × X' → ℂ}
    (h : K = K') (hT : HasL2Kernel T K) : HasL2Kernel T K' :=
  h ▸ hT

theorem hasL2Kernel_sliceX [Finite I] [MeasurableSingletonClass I] [Finite J]
    [MeasurableSingletonClass J] {ζ : I → CubicalCell X ι k → ℤ} {w : CubicalCell X ι (k + 1) → ℝ}
    {b : CubicalCell X ι (k + 1 + 1) → ℝ} {N : Configuration e r (k + 1) → Matrix I J ℂ}
    (h : MemLp (halfKernelMul e r k ζ w b N) 2
      ((sliceMeasure e r (k + 1) I).prod (sliceMeasure e r (k + 1) J))) :
    HasL2Kernel (sliceX e r k ζ w b N) (halfKernelMul e r k ζ w b N) :=
  (sliceX_eq h).symm ▸ hasL2Kernel_integralOperator _ h

/-- **The half kernels compose to the electric kernel** at any two points:
`∫ κ_ζ(a - c) κ_ζ(c - d) dc = gaugeAverage ζ g₁^♯ (a - d)`. -/
theorem integral_halfKernel_sub_mul_halfKernel_sub (hr : 0 < r) (ζ : CubicalCell X ι k → ℤ)
    (w : CubicalCell X ι (k + 1) → ℝ)
    (a d : Configuration e r (k + 1)) :
    ∫ c, halfKernel e r k ζ w (a - c) * halfKernel e r k ζ w (c - d) =
      electricKernel e r k ζ w (a - d) := by
  have hsub := measurable_sub_configuration (e := e) (k := k + 1) hr.ne'
  have hφ : AEStronglyMeasurable
      (fun c ↦ halfKernel e r k ζ w (a - c) * halfKernel e r k ζ w (c - d)) volume :=
    (((measurable_halfKernel hr ζ w).comp (hsub.comp (f := fun c ↦ (a, c)) (by fun_prop))).mul
      ((measurable_halfKernel hr ζ w).comp (hsub.comp (f := fun c ↦ (c, d))
        (by fun_prop)))).aestronglyMeasurable
  rw [← integral_add_right_configuration hr hφ d, ← integral_halfKernel_mul_halfKernel hr ζ w]
  refine integral_congr_ae (ae_of_all _ fun c ↦ ?_)
  simp only [add_sub_cancel_right]
  congr 2
  abel

variable (e r k) in
/-- **The kernel of `X_{b'}⋆ U_s X_b`**: `((c', j'), (c, j)) ↦
∑ᵢ conj (w'(c')_{ij'}) gaugeAverage ζᵢ g₁^♯ (c' - c + s) w(c)_{ij}`. -/
noncomputable def sliceQKernel [Fintype I] (ζ : I → CubicalCell X ι k → ℤ)
    (w : CubicalCell X ι (k + 1) → ℝ)
    (b' b : CubicalCell X ι (k + 1 + 1) → ℝ) (N' N : Configuration e r (k + 1) → Matrix I J ℂ)
    (s : Configuration e r (k + 1))
    (p : (Configuration e r (k + 1) × J) × (Configuration e r (k + 1) × J)) : ℂ :=
  ∑ i, conj (magneticWeight e r k b' N' p.1.1 i p.1.2) *
    electricKernel e r k (ζ i) w (p.1.1 - p.2.1 + s) * magneticWeight e r k b N p.2.1 i p.2.2

omit [MeasurableSpace I] in
theorem measurable_sliceQKernel [Fintype I] [Countable J] [MeasurableSingletonClass J]
    (hr : 0 < r) (ζ : I → CubicalCell X ι k → ℤ)
    (w : CubicalCell X ι (k + 1) → ℝ) (b' b : CubicalCell X ι (k + 1 + 1) → ℝ)
    {N' N : Configuration e r (k + 1) → Matrix I J ℂ} (hN' : ∀ i j, Measurable fun c ↦ N' c i j)
    (hN : ∀ i j, Measurable fun c ↦ N c i j) (s : Configuration e r (k + 1)) :
    Measurable (sliceQKernel e r k ζ w b' b N' N s) := by
  have hsub := measurable_sub_configuration (e := e) (k := k + 1) hr.ne'
  refine Finset.measurable_sum _ fun i _ ↦ ?_
  have hw' : Measurable fun q : Configuration e r (k + 1) × J ↦
      magneticWeight e r k b' N' q.1 i q.2 :=
    measurable_from_prod_countable_left fun j ↦ measurable_magneticWeight b' hN' i j
  have hw : Measurable fun q : Configuration e r (k + 1) × J ↦
      magneticWeight e r k b N q.1 i q.2 :=
    measurable_from_prod_countable_left fun j ↦ measurable_magneticWeight b hN i j
  have hE : Measurable fun p : (Configuration e r (k + 1) × J) × (Configuration e r (k + 1) × J) ↦
      electricKernel e r k (ζ i) w (p.1.1 - p.2.1 + s) :=
    (measurable_electricKernel hr (ζ i) w).comp ((measurePreserving_add_right hr s).measurable.comp
      (hsub.comp (f := fun p : (Configuration e r (k + 1) × J) × (Configuration e r (k + 1) × J) ↦
        (p.1.1, p.2.1)) (by fun_prop)))
  exact ((Complex.continuous_conj.measurable.comp (hw'.comp measurable_fst)).mul hE).mul
    (hw.comp measurable_snd)

/-- **The composed kernel of `X_{b'}⋆ U_s X_b`** is `sliceQKernel`: the two half kernels compose to
the electric kernel (`integral_halfKernel_sub_mul_halfKernel_sub`, with `conj κ(x) = κ(-x)`). -/
theorem integral_conj_halfKernelMul_mul [Fintype I] [MeasurableSingletonClass I]
    [Countable J] [MeasurableSingletonClass J] (hr : 0 < r) (ζ : I → CubicalCell X ι k → ℤ)
    (w : CubicalCell X ι (k + 1) → ℝ)
    (b' b : CubicalCell X ι (k + 1 + 1) → ℝ) {N' N : Configuration e r (k + 1) → Matrix I J ℂ}
    (hN' : ∀ i j, Measurable fun c ↦ N' c i j) (hN : ∀ i j, Measurable fun c ↦ N c i j)
    {C : ℝ} (hNC' : ∀ c i j, ‖N' c i j‖ ≤ C) (s : Configuration e r (k + 1))
    (p : (Configuration e r (k + 1) × J) × (Configuration e r (k + 1) × J)) :
    ∫ z, conj (halfKernelMul e r k ζ w b' N' (z, p.1)) *
        halfKernelMul e r k ζ w b N ((z.1 + s, z.2), p.2) ∂(sliceMeasure e r (k + 1) I) =
      sliceQKernel e r k ζ w b' b N' N s p := by
  obtain ⟨M, hM⟩ := exists_norm_halfKernel_le (e := e) (k := k) hr
  have hsub := measurable_sub_configuration (e := e) (k := k + 1) hr.ne'
  have hm := measurable_halfKernelMul hr ζ w b hN
  have hm' := measurable_halfKernelMul hr ζ w b' hN'
  have hint : ∀ i, Integrable fun c ↦ conj (halfKernelMul e r k ζ w b' N' ((c, i), p.1)) *
      halfKernelMul e r k ζ w b N ((c + s, i), p.2) := fun i ↦ by
    refine Integrable.bdd_mul (c := M * C) ?_ ?_ (ae_of_all _ fun c ↦ ?_)
    · simp only [halfKernelMul]
      refine Integrable.mul_const ?_ _
      have h := (measurePreserving_add_right hr (s - p.2.1)).integrable_comp_of_integrable
        (integrable_halfKernel (e := e) hr (ζ i) w)
      refine h.congr (ae_of_all _ fun c ↦ ?_)
      simp only [Function.comp_apply]
      congr 1
      abel
    · exact (Complex.continuous_conj.measurable.comp (hm'.comp (f := fun c ↦ ((c, i), p.1))
        (by fun_prop))).aestronglyMeasurable
    · simp only [halfKernelMul, RCLike.norm_conj, norm_mul]
      exact mul_le_mul (hM _ _ _) (norm_magneticWeight_le b' hNC' _ _ _) (norm_nonneg _)
        ((norm_nonneg _).trans (hM (ζ i) w 0))
  rw [integral_sliceMeasure hr (integrable_sliceMeasure hr ?_ hint)]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : ∀ c, conj (halfKernelMul e r k ζ w b' N' ((c, i), p.1)) *
        halfKernelMul e r k ζ w b N ((c + s, i), p.2) =
          (conj (magneticWeight e r k b' N' p.1.1 i p.1.2) *
            magneticWeight e r k b N p.2.1 i p.2.2) *
            (halfKernel e r k (ζ i) w (p.1.1 - c) * halfKernel e r k (ζ i) w (c - (p.2.1 - s))) :=
      fun c ↦ by
        simp only [halfKernelMul, map_mul, conj_halfKernel hr, neg_sub]
        rw [show c + s - p.2.1 = c - (p.2.1 - s) by abel]
        ring
    simp only [h1, integral_const_mul, integral_halfKernel_sub_mul_halfKernel_sub hr]
    rw [show p.1.1 - (p.2.1 - s) = p.1.1 - p.2.1 + s by abel]
    ring
  · exact ((Complex.continuous_conj.measurable.comp (hm'.comp
      (f := fun z : Configuration e r (k + 1) × I ↦ (z, p.1)) (by fun_prop))).mul
      (hm.comp (f := fun z : Configuration e r (k + 1) × I ↦ ((z.1 + s, z.2), p.2))
        (((measurePreserving_add_right hr s).measurable.comp measurable_fst).prodMk
          measurable_snd |>.prodMk measurable_const))).aestronglyMeasurable

/-- **The kernel of `Q = X_{b'}⋆ U_s X_b`** ([LP] `eq:slab-external-trace`):
`((c', j'), (c, j)) ↦ ∑ᵢ conj (w'(c')_{ij'}) gaugeAverage ζᵢ g₁^♯ (c' - c + s) w(c)_{ij}`. -/
theorem hasL2Kernel_sliceQ [Fintype I] [MeasurableSingletonClass I] [Finite J]
    [MeasurableSingletonClass J] (hr : 0 < r) (ζ : I → CubicalCell X ι k → ℤ)
    (w : CubicalCell X ι (k + 1) → ℝ)
    (b' b : CubicalCell X ι (k + 1 + 1) → ℝ) {N' N : Configuration e r (k + 1) → Matrix I J ℂ}
    (hN' : ∀ i j, Measurable fun c ↦ N' c i j) (hN : ∀ i j, Measurable fun c ↦ N c i j)
    {C : ℝ} (hNC' : ∀ c i j, ‖N' c i j‖ ≤ C) (hNC : ∀ c i j, ‖N c i j‖ ≤ C)
    (s : Configuration e r (k + 1)) :
    HasL2Kernel (ContinuousLinearMap.adjoint (sliceX e r k ζ w b' N') ∘L
      ((sliceTranslation I hr s : Lp ℂ 2 (sliceMeasure e r (k + 1) I) →L[ℂ]
        Lp ℂ 2 (sliceMeasure e r (k + 1) I)) ∘L sliceX e r k ζ w b N))
      (sliceQKernel e r k ζ w b' b N' N s) ∧
    MemLp (sliceQKernel e r k ζ w b' b N' N s) 2
      ((sliceMeasure e r (k + 1) J).prod (sliceMeasure e r (k + 1) J)) := by
  have := sigmaFinite_volume_configuration (e := e) (k := k + 1) hr
  have h' := memLp_halfKernelMul hr ζ w b' hN' hNC'
  have h := memLp_halfKernelMul hr ζ w b hN hNC
  have hk₁ : MemLp (fun p : (Configuration e r (k + 1) × I) × (Configuration e r (k + 1) × J) ↦
      halfKernelMul e r k ζ w b N ((p.1.1 + s, p.1.2), p.2)) 2
      ((sliceMeasure e r (k + 1) I).prod (sliceMeasure e r (k + 1) J)) :=
    h.comp_measurePreserving ((measurePreserving_sliceShift hr s).prod (MeasurePreserving.id _))
  have hk₂ := memLp_adjointKernel h'
  have heq : (fun p : (Configuration e r (k + 1) × J) × (Configuration e r (k + 1) × J) ↦
      ∫ y, conj (halfKernelMul e r k ζ w b' N' (y, p.1)) *
        halfKernelMul e r k ζ w b N ((y.1 + s, y.2), p.2) ∂(sliceMeasure e r (k + 1) I)) =
      sliceQKernel e r k ζ w b' b N' N s :=
    funext fun p ↦ integral_conj_halfKernelMul_mul hr ζ w b' b hN' hN hNC' s p
  have hm₁ : StronglyMeasurable fun p : (Configuration e r (k + 1) × I) ×
      (Configuration e r (k + 1) × J) ↦ halfKernelMul e r k ζ w b N ((p.1.1 + s, p.1.2), p.2) :=
    ((measurable_halfKernelMul hr ζ w b hN).comp (f := fun p : (Configuration e r (k + 1) × I) ×
      (Configuration e r (k + 1) × J) ↦ ((p.1.1 + s, p.1.2), p.2))
      ((((measurePreserving_add_right hr s).measurable.comp (measurable_fst.comp
        measurable_fst)).prodMk (measurable_snd.comp measurable_fst)).prodMk
          measurable_snd)).stronglyMeasurable
  have hm₂ : StronglyMeasurable fun p : (Configuration e r (k + 1) × J) ×
      (Configuration e r (k + 1) × I) ↦ conj (halfKernelMul e r k ζ w b' N' (p.2, p.1)) :=
    (Complex.continuous_conj.measurable.comp ((measurable_halfKernelMul hr ζ w b' hN').comp
      measurable_swap)).stronglyMeasurable
  refine ⟨?_, heq ▸ memLp_integral_mul_kernel hk₁ hk₂ hm₁ hm₂⟩
  have hS := hasL2Kernel_integralOperator _ hk₂
  have hXa : HasL2Kernel (ContinuousLinearMap.adjoint (sliceX e r k ζ w b' N'))
      fun p ↦ conj (halfKernelMul e r k ζ w b' N' (p.2, p.1)) :=
    HasL2Kernel.congr_op ((hasL2Kernel_sliceX h').eq_adjoint hS h') hS
  have hc := MeasureTheory.HasL2Kernel.comp
    (HasL2Kernel.sliceTranslation_comp hr s (hasL2Kernel_sliceX h)) hXa hk₁ hk₂
  exact HasL2Kernel.congr_kernel heq hc

end Operators

end AbelianGauge
