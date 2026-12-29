/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SliceOperator
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.WeakIntegral
public import GibbsMeasure.Mathlib.Analysis.Convolution.Young
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.RepresentationTheory.Invariants

/-!
# Translation integrals on the slice space are convolutions

The configurations `G = Configuration e r k` form an abelian group whose measure is invariant
under translations and negation (`isAddLeftInvariant_volume`, `isNegInvariant_volume`), with
measurable group operations (`measurableAdd₂_configuration`, `measurableNeg_configuration`), for
a positive period `r`. On the slice space `L²(G × I)` the translations `τ_y Φ(c, i) = Φ(c + y, i)`
(`sliceTranslation`) are unitary with jointly measurable matrix coefficients
(`inner_sliceTranslation`, `stronglyMeasurable_inner_sliceTranslation`).

* `sliceConvolution κ`: the convolution `(Φ ⋆ κ)(c, i) = ∫ Φ(t, i) κ_i(c - t) dt` with an
  integrable kernel `κ_i` on every mode `i`, Young's operator `MeasureTheory.Lp.convolutionL` on
  every mode (`coeFn_sliceConvolution`); for `κ_i ∈ L¹ ∩ L²` it has the kernel
  `((c, i), (t, j)) ↦ [i = j] κ_i(c - t)` (`hasL2Kernel_sliceConvolution`).
* `weakIntegral_fibreMatrix_diagonal_sliceTranslation`: **the weak integral
  `∫ (1 ⊗ diag H(y)) τ_y dy` of the translations with mode weights `H_i` against integrable
  densities is the convolution with `H_i(-·)`** (Fubini along the shear `(y, p) ↦ (y, p + y)`,
  `integrable_conj_mul_sliceShift_mul`). The mode weights act as a diagonal matrix on the fibres
  (`MeasureTheory.Lp.fibreMatrix`): the gauge unitaries `U_G(a) = u(a) τ_{-[d a]}` of
  [LP1, eq:slab-electric-operators] carry the characters of the mode charges in `u(a)`.
* `weakIntegral_fibreMatrix_diagonal_sliceTranslation_of_density`: for any parameter space,
  `∫ (1 ⊗ diag h(ω)) τ_{s(ω)} dμ(ω)` is the convolution with `H_i(-·)` when the images of the
  complex measures `h_i dμ` under `s` have the densities `H_i`.
* `weakIntegral_fibreMatrix_diagonal_sliceTranslation_realShift`: for densities `h_i` on the real
  cochains, integrable with finite fibre sums `‖h_i‖^♯`, the densities of the images under
  `realShift` are the fibre densities `h_i^♯` (the unfolding identity
  `integral_mul_cfibreDensity`), so `∫ (1 ⊗ diag h(u)) τ_{[u]} du` is the convolution with
  `h_i^♯(-·)`.
* `hasL2Kernel_weakIntegral_sliceTranslation`: hence, for `‖h_i‖^♯` bounded,
  `∫ (1 ⊗ diag h(u)) τ_{[u]} du` has the kernel `((c, i), (c', j)) ↦ [i = j] h_i^♯(c' - c)`.
  This is the kernel form of the electric functions `g(E)` of [LP1, §5.1] (`e^{i⟨β, E⟩}` is the
  translation by `[β]`), the first step of the identification of the regularized realisations
  `e^{-s|E_S|²} X_Ξ e^{-s|E_S|²}` with their continuous kernels
  [LP1, eq:diag-operator-insertions].
* `weakIntegral_fibreMatrix_diagonal_sliceTranslation_comp`: **the composition of two translation
  integrals is the translation integral over the product of the parameter spaces**, with the
  products of the mode weights and the sums of the translations (`sliceTranslation_comp`,
  `sliceTranslation_comp_fibreMatrix`: the translations form a group commuting with the matrices
  on the modes). If one factor has a density `H`, so has the product:
  `y ↦ ∫ H(y - s'(ω')) h'(ω') dμ'(ω')` (`integral_mul_integral_mul_sub`,
  `integrable_integral_mul_sub`). In particular two slice convolutions compose by the
  convolution of their kernels (`sliceConvolution_comp_sliceConvolution`).
* `hasL2Kernel_weakIntegral_heat`: the heat operator `e^{-t|E|²/2} = ∫ g_t(u) τ_{[u]} du` has the
  heat kernel `[i = j] g_t^♯(c' - c)` (`heatFibre`).
* `sliceGaugeProjection ζ`: the gauge projection `P_G = r^{-v} ∫_{[0, r)^{k-cells}} U_G(a) da` of
  [LP1, eq:slab-electric-operators], `U_G(a) = u(a) τ_{-[d a, 0]}`, the mode `i` carrying the
  character of its integer charge `ζ_i`. It is a translation integral with mode weights and no
  density; after a translation integral with a density it is one
  (`weakIntegral_smul_sliceTranslation_comp_sliceGaugeProjection_eq`,
  `weakIntegral_fibreMatrix_diagonal_sliceTranslation_gauge`):
  `weakIntegral_smul_sliceTranslation_comp_sliceGaugeProjection`: **`(∫ h(u) τ_{[u]} du) P_G` is the
  convolution with the gauge averages `gaugeAverage ζ_i (h^♯(-·))`**, with the kernel
  `[i = j] gaugeAverage ζ_i (h^♯(-·)) (c - c')`
  (`hasL2Kernel_weakIntegral_smul_sliceTranslation_comp_sliceGaugeProjection`; the gauge averages
  are in `L¹ ∩ L²`, `integrable_gaugeAverage_cfibreDensity`, `memLp_gaugeAverage_cfibreDensity`).
* `hasL2Kernel_halfKernel`: **the half electric kernel `κ_{ζ_i, w} = halfKernel ζ_i w` of `sliceX`
  is the kernel of the operator `(∫ g_{1/2}(u) e^{-i⟨w, u⟩} τ_{[u]} du) P_G`**, `r^{-v/2} K_w^{1/2}`
  of [LP1, eq:slab-electric-square-root] in translation form.
* `sliceX_eq_comp_fibreMatrixMul`: **the slice operator factors as `X_b = (T_{1/2, w} P_G) M_b`**,
  `M_b` the multiplication by the magnetic weight (`MeasureTheory.Lp.fibreMatrixMul`), by the
  uniqueness of kernels (`MeasureTheory.HasL2Kernel.comp_fibreMatrixMul`,
  `memLp_sliceConvolutionKernel_row`).
* `sliceGaugeUnitary ζ a`: the gauge unitaries `U_G(a) = u(a) τ_{-[d a, 0]}`, a unitary
  representation of the gauge parameters (`sliceGaugeRepresentation`, `adjoint_sliceGaugeUnitary`),
  `r`-periodic in each of them. `sliceGaugeProjection_eq_starProjection`: **`P_G` is the orthogonal
  projection onto the invariant vectors of this representation** ([LP1, §5.1]): it fixes them
  (`sliceGaugeProjection_apply_eq_self`), its range is invariant
  (`sliceGaugeUnitary_sliceGaugeProjection`, by the translation invariance of the box average), and
  it is self-adjoint (`adjoint_sliceGaugeProjection`, by the reflection invariance).

## Searches

Mathlib `d13f23b7` has no convolution operator on `L^p`; the carrier has Young's operator
`MeasureTheory.Lp.convolutionL` on `L²(G)` (`GibbsMeasure/Mathlib/Analysis/Convolution/Young`),
used here on every mode through `MeasureTheory.Lp.fibre` / `MeasureTheory.Lp.ofFibre`. The
measurable and invariant group structure of the configurations was only available as
`measurable_sub_configuration`, `measurePreserving_add_right` and `measurePreserving_neg`.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §5.1 (the electric operators on the real slice quotient `H^l`), §7.1
  (`eq:diag-operator-insertions`, `eq:diag-regularized-kernel`).
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCochain Set
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate Convolution

namespace AbelianGauge

variable {X ι : Type*} [AddCommGroup X] [LinearOrder ι] [Fintype ι] {e : ι → X} {r : ℝ} {k : ℕ}

/-! ### The configuration group -/

section Group

/-- **Negation of configurations is measurable** (`r > 0`). -/
theorem measurableNeg_configuration [Finite X] (hr : 0 < r) :
    MeasurableNeg (Configuration e r k) :=
  have := Fintype.ofFinite X
  ⟨(measurePreserving_neg hr).measurable⟩

/-- **Addition of configurations is jointly measurable** (`r > 0`). -/
theorem measurableAdd₂_configuration [Finite X] (hr : 0 < r) :
    MeasurableAdd₂ (Configuration e r k) := by
  have := Fintype.ofFinite X
  refine ⟨?_⟩
  have h : (fun p : Configuration e r k × Configuration e r k ↦ p.1 + p.2) =
      (fun p ↦ p.1 - p.2) ∘ fun p ↦ (p.1, -p.2) := funext fun p ↦ (sub_neg_eq_add _ _).symm
  rw [h]
  exact (measurable_sub_configuration hr.ne').comp
    (measurable_fst.prodMk ((measurePreserving_neg hr).measurable.comp measurable_snd))

/-- **The configuration measure is invariant under left translations** (`r > 0`). -/
theorem isAddLeftInvariant_volume [Fintype X] (hr : 0 < r) :
    (volume : Measure (Configuration e r k)).IsAddLeftInvariant :=
  ⟨fun c ↦ by
    have h : (fun x : Configuration e r k ↦ c + x) = (· + c) := funext fun x ↦ add_comm c x
    rw [h]
    exact (measurePreserving_add_right hr c).map_eq⟩

/-- **The configuration measure is invariant under negation** (`r > 0`). -/
theorem isNegInvariant_volume [Fintype X] (hr : 0 < r) :
    (volume : Measure (Configuration e r k)).IsNegInvariant :=
  ⟨(measurePreserving_neg hr).map_eq⟩

end Group

/-! ### Translations and convolutions on the slice space -/

section Translation

variable [Fintype X] {I : Type*} [MeasurableSpace I] [MeasurableSingletonClass I] [Finite I]

omit [MeasurableSingletonClass I] in
/-- The translations are isometric. -/
theorem norm_sliceTranslation_apply (hr : 0 < r) (y : Configuration e r k)
    (ψ : Lp ℂ 2 (sliceMeasure e r k I)) :
    ‖(sliceTranslation I hr y : Lp ℂ 2 (sliceMeasure e r k I) →L[ℂ]
      Lp ℂ 2 (sliceMeasure e r k I)) ψ‖ = ‖ψ‖ := by
  rw [sliceTranslation_apply, Lp.norm_compMeasurePreserving]

omit [MeasurableSingletonClass I] in
/-- **The matrix coefficients of a translation**: `⟪φ, τ_y ψ⟫ = ∫ conj φ(p) ψ(p + y)`. -/
theorem inner_sliceTranslation (hr : 0 < r) (φ ψ : Lp ℂ 2 (sliceMeasure e r k I))
    (y : Configuration e r k) :
    ⟪φ, (sliceTranslation I hr y : Lp ℂ 2 (sliceMeasure e r k I) →L[ℂ]
      Lp ℂ 2 (sliceMeasure e r k I)) ψ⟫_ℂ =
      ∫ p, conj (φ p) * ψ (p.1 + y, p.2) ∂(sliceMeasure e r k I) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_sliceTranslation hr y ψ] with p hp
  rw [hp, RCLike.inner_apply']

/-- **The translations are weakly measurable**: Fubini for the jointly measurable integrand
`(y, p) ↦ conj φ(p) ψ(p + y)`. -/
theorem stronglyMeasurable_inner_sliceTranslation (hr : 0 < r)
    (φ ψ : Lp ℂ 2 (sliceMeasure e r k I)) :
    StronglyMeasurable fun y : Configuration e r k ↦
      ⟪φ, (sliceTranslation I hr y : Lp ℂ 2 (sliceMeasure e r k I) →L[ℂ]
        Lp ℂ 2 (sliceMeasure e r k I)) ψ⟫_ℂ := by
  have := sigmaFinite_sliceMeasure (e := e) (k := k) (I := I) hr
  have := measurableAdd₂_configuration (e := e) (k := k) hr
  set φ' := (Lp.aestronglyMeasurable φ).mk φ
  set ψ' := (Lp.aestronglyMeasurable ψ).mk ψ
  have hshift : Measurable fun q : Configuration e r k × (Configuration e r k × I) ↦
      (q.2.1 + q.1, q.2.2) :=
    ((measurable_fst.comp measurable_snd).add measurable_fst).prodMk
      (measurable_snd.comp measurable_snd)
  have hF : StronglyMeasurable (Function.uncurry fun (y : Configuration e r k)
      (p : Configuration e r k × I) ↦ conj (φ' p) * ψ' (p.1 + y, p.2)) :=
    ((Lp.aestronglyMeasurable φ).stronglyMeasurable_mk.comp_measurable measurable_snd).star.mul
      ((Lp.aestronglyMeasurable ψ).stronglyMeasurable_mk.comp_measurable hshift)
  have he : (fun y : Configuration e r k ↦
      ⟪φ, (sliceTranslation I hr y : Lp ℂ 2 (sliceMeasure e r k I) →L[ℂ]
        Lp ℂ 2 (sliceMeasure e r k I)) ψ⟫_ℂ) =
      fun y ↦ ∫ p, conj (φ' p) * ψ' (p.1 + y, p.2) ∂(sliceMeasure e r k I) := by
    funext y
    rw [inner_sliceTranslation hr]
    refine integral_congr_ae ?_
    filter_upwards [(Lp.aestronglyMeasurable φ).ae_eq_mk,
      (measurePreserving_sliceShift hr y).quasiMeasurePreserving.ae_eq_comp
        (Lp.aestronglyMeasurable ψ).ae_eq_mk] with p h₁ h₂
    simp only [Function.comp_apply] at h₂
    rw [h₁, h₂]
  rw [he]
  exact hF.integral_prod_right


omit [MeasurableSingletonClass I] in
theorem norm_sliceTranslation_le (hr : 0 < r) (y : Configuration e r k) :
    ‖(sliceTranslation I hr y : Lp ℂ 2 (sliceMeasure e r k I) →L[ℂ]
      Lp ℂ 2 (sliceMeasure e r k I))‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ ↦ by
    rw [norm_sliceTranslation_apply, one_mul]

open Classical in
variable (e r k I) in
/-- **The slice convolution** `(Φ ⋆ κ)(c, i) = ∫ Φ(t, i) κ_i(c - t) dt` with an integrable kernel
`κ_i` on every mode `i`: Young's operator `Lp.convolutionL` on every mode (`0` unless every `κ_i`
is integrable). -/
def sliceConvolution [Fintype I] (κ : I → Configuration e r k → ℂ) :
    Lp ℂ 2 (sliceMeasure e r k I) →L[ℂ] Lp ℂ 2 (sliceMeasure e r k I) :=
  if hr : 0 < r then
    if hκ : ∀ i, Integrable (κ i) then
      haveI := sigmaFinite_volume_configuration (e := e) (k := k) hr
      haveI := measurableAdd₂_configuration (e := e) (k := k) hr
      haveI := measurableNeg_configuration (e := e) (k := k) hr
      haveI := isAddLeftInvariant_volume (e := e) (k := k) hr
      haveI := isNegInvariant_volume (e := e) (k := k) hr
      ∑ i, Lp.ofFibre ℂ i ∘L Lp.convolutionL (ContinuousLinearMap.lsmul ℂ ℂ) (κ i) (hκ i) ∘L
        Lp.fibre ℂ i
    else 0
  else 0

/-- **The slice convolution acts fibrewise**: `(Φ ⋆ κ)(c, i) = ∫ Φ(t, i) κ_i(c - t) dt` almost
everywhere. -/
theorem coeFn_sliceConvolution [Fintype I] (hr : 0 < r) {κ : I → Configuration e r k → ℂ}
    (hκ : ∀ i, Integrable (κ i)) (ψ : Lp ℂ 2 (sliceMeasure e r k I)) :
    ∀ᵐ p ∂(sliceMeasure e r k I),
      sliceConvolution e r k I κ ψ p = ∫ t, ψ (t, p.2) * κ p.2 (p.1 - t) := by
  classical
  have := sigmaFinite_volume_configuration (e := e) (k := k) hr
  have := measurableAdd₂_configuration (e := e) (k := k) hr
  have := measurableNeg_configuration (e := e) (k := k) hr
  have := isAddLeftInvariant_volume (e := e) (k := k) hr
  have := isNegInvariant_volume (e := e) (k := k) hr
  have hfib (j : I) : Lp.fibre ℂ j (sliceConvolution e r k I κ ψ) =
      Lp.convolutionL (ContinuousLinearMap.lsmul ℂ ℂ) (κ j) (hκ j) (Lp.fibre ℂ j ψ) := by
    simp only [sliceConvolution, dite_eq_left hr, dite_eq_left hκ, sum_apply,
      ContinuousLinearMap.comp_apply, map_sum, Lp.fibre_ofFibre, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  refine ae_prod_count_iff.2 fun j ↦ ?_
  filter_upwards [Lp.coeFn_fibre (𝕜 := ℂ) j (sliceConvolution e r k I κ ψ),
    Lp.coeFn_convolutionL (ContinuousLinearMap.lsmul ℂ ℂ) _ (hκ j) (Lp.fibre ℂ j ψ)] with c h₁ h₂
  rw [← h₁, hfib, h₂, convolution_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_fibre (𝕜 := ℂ) j ψ] with t ht
  rw [ContinuousLinearMap.lsmul_apply, ht, smul_eq_mul]

/-- **The rows of a slice convolution kernel are square integrable**: for `κ_i ∈ L²`,
`q ↦ [i = q₂] κ_i(c - q₁)` is in `L²(G × I)`. -/
theorem memLp_sliceConvolutionKernel_row [DecidableEq I] (hr : 0 < r)
    {κ : I → Configuration e r k → ℂ} (hκ2 : ∀ i, MemLp (κ i) 2) (p : Configuration e r k × I) :
    MemLp (fun q : Configuration e r k × I ↦ if p.2 = q.2 then κ p.2 (p.1 - q.1) else 0) 2
      (sliceMeasure e r k I) := by
  have := measurableAdd₂_configuration (e := e) (k := k) hr
  have := measurableNeg_configuration (e := e) (k := k) hr
  have := isAddLeftInvariant_volume (e := e) (k := k) hr
  have := isNegInvariant_volume (e := e) (k := k) hr
  have h := (((hκ2 p.2).comp_measurePreserving
    (Measure.measurePreserving_sub_left volume p.1)).comp_fst
      (Measure.count : Measure I)).indicator (measurable_snd (measurableSet_singleton p.2)).nullMeasurableSet
  convert h using 1
  funext q
  by_cases hq : p.2 = q.2
  · rw [ite_eq_left hq, Set.indicator_of_mem (by simp [hq])]
    rfl
  · rw [ite_eq_right hq, Set.indicator_of_notMem (by simpa [eq_comm] using hq)]

/-- **The kernel of the slice convolution** with `κ_i ∈ L¹ ∩ L²`:
`((c, i), (t, j)) ↦ [i = j] κ_i(c - t)`. -/
theorem hasL2Kernel_sliceConvolution [Fintype I] [DecidableEq I] (hr : 0 < r)
    {κ : I → Configuration e r k → ℂ} (hκ : ∀ i, Integrable (κ i)) (hκ2 : ∀ i, MemLp (κ i) 2) :
    HasL2Kernel (sliceConvolution e r k I κ)
      fun q ↦ if q.1.2 = q.2.2 then κ q.1.2 (q.1.1 - q.2.1) else 0 := by
  have := sigmaFinite_volume_configuration (e := e) (k := k) hr
  have := measurableAdd₂_configuration (e := e) (k := k) hr
  have := measurableNeg_configuration (e := e) (k := k) hr
  have := isAddLeftInvariant_volume (e := e) (k := k) hr
  have := isNegInvariant_volume (e := e) (k := k) hr
  intro ψ
  filter_upwards [coeFn_sliceConvolution hr hκ ψ] with p hp
  rw [hp]
  have hrow := memLp_sliceConvolutionKernel_row hr hκ2 p
  have hi : Integrable (fun q ↦ (if p.2 = q.2 then κ p.2 (p.1 - q.1) else 0) * ψ q)
      (sliceMeasure e r k I) := hrow.integrable_mul (Lp.memLp ψ)
  rw [integral_sliceMeasure hr hi, Finset.sum_eq_single p.2 (fun i _ hi ↦ by simp [Ne.symm hi])
    (by simp)]
  simp only [ite_true]
  exact integral_congr_ae (ae_of_all _ fun t ↦ mul_comm _ _)

/-- **The matrix coefficients of a translation with mode weights**:
`⟪φ, (1 ⊗ diag w) τ_y ψ⟫ = ∫ conj φ(p) ψ(p + y) w_{p₂}`. -/
theorem inner_fibreMatrix_diagonal_sliceTranslation [Fintype I] [DecidableEq I] (hr : 0 < r)
    (w : I → ℂ) (φ ψ : Lp ℂ 2 (sliceMeasure e r k I)) (y : Configuration e r k) :
    ⟪φ, (Lp.fibreMatrix (Matrix.diagonal w) ∘L (sliceTranslation I hr y :
      Lp ℂ 2 (sliceMeasure e r k I) →L[ℂ] Lp ℂ 2 (sliceMeasure e r k I))) ψ⟫_ℂ =
      ∫ p, conj (φ p) * (ψ (p.1 + y, p.2) * w p.2) ∂(sliceMeasure e r k I) := by
  have := sigmaFinite_volume_configuration (e := e) (k := k) hr
  have hT : ∀ᵐ c ∂(volume : Measure (Configuration e r k)), ∀ j,
      (sliceTranslation I hr y : Lp ℂ 2 (sliceMeasure e r k I) →L[ℂ]
        Lp ℂ 2 (sliceMeasure e r k I)) ψ (c, j) = ψ (c + y, j) :=
    ae_all_iff.2 (ae_prod_count_iff.1 (coeFn_sliceTranslation hr y ψ))
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_fibreMatrix (Matrix.diagonal w) ((sliceTranslation I hr y :
      Lp ℂ 2 (sliceMeasure e r k I) →L[ℂ] Lp ℂ 2 (sliceMeasure e r k I)) ψ),
    Measure.quasiMeasurePreserving_fst.ae hT] with p h1 h2
  rw [RCLike.inner_apply', ContinuousLinearMap.comp_apply, h1, Finset.sum_eq_single p.2
    (fun j _ hj ↦ by rw [Matrix.diagonal_apply_ne _ (Ne.symm hj), zero_smul]) (by simp),
    Matrix.diagonal_apply_eq, h2 p.2, smul_eq_mul, mul_comm (w p.2)]

/-- **Translations with integrable mode weights are weakly integrable**:
`ω ↦ (1 ⊗ diag h(ω)) τ_{s(ω)}` for a measurable `s` and integrable weights `h_i`. -/
theorem weakIntegrable_fibreMatrix_diagonal_sliceTranslation [Fintype I] [DecidableEq I]
    (hr : 0 < r) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {s : Ω → Configuration e r k}
    (hs : Measurable s) {h : I → Ω → ℂ} (hh : ∀ i, Integrable (h i) μ) :
    ContinuousLinearMap.WeakIntegrable (fun ω ↦ Lp.fibreMatrix (Matrix.diagonal fun i ↦ h i ω) ∘L
      (sliceTranslation I hr (s ω) : Lp ℂ 2 (sliceMeasure e r k I) →L[ℂ]
        Lp ℂ 2 (sliceMeasure e r k I))) μ :=
  .of_bound (integrable_finsetSum _ fun i _ ↦ (hh i).norm) (ae_of_all _ fun ω ↦
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
      (norm_sliceTranslation_le hr _))).trans (Lp.norm_fibreMatrix_diagonal_le _)) fun φ ψ ↦ by
    simp only [Lp.inner_fibreMatrix_diagonal_comp]
    refine Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ (hh i).aestronglyMeasurable.mul ?_
    exact ((stronglyMeasurable_inner_sliceTranslation hr _ ψ).measurable.comp
      hs).aestronglyMeasurable

/-- Scalar densities give weakly integrable translation families without operator-norm
measurability. -/
theorem weakIntegrable_smul_sliceTranslation (hr : 0 < r)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {s : Ω → Configuration e r k}
    (hs : Measurable s) {h : Ω → ℂ} (hh : Integrable h μ) :
    ContinuousLinearMap.WeakIntegrable (fun ω ↦ h ω • (sliceTranslation I hr (s ω) :
      Lp ℂ 2 (sliceMeasure e r k I) →L[ℂ] Lp ℂ 2 (sliceMeasure e r k I))) μ := by
  classical
  have := Fintype.ofFinite I
  simpa only [Lp.fibreMatrix_diagonal_const_comp] using
    weakIntegrable_fibreMatrix_diagonal_sliceTranslation (I := I) hr hs (fun _ ↦ hh)

/-- **A scalar translation integral has constant mode weights**:
`∫ h(u) τ_{s(u)} dμ = ∫ (1 ⊗ diag h(u)) τ_{s(u)} dμ`. -/
theorem weakIntegral_smul_sliceTranslation_eq [Fintype I] [DecidableEq I] (hr : 0 < r)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (s : Ω → Configuration e r k) (h : Ω → ℂ) :
    ContinuousLinearMap.weakIntegral μ (fun u ↦ h u •
        (sliceTranslation I hr (s u) :
          Lp ℂ 2 (sliceMeasure e r k I) →L[ℂ] Lp ℂ 2 (sliceMeasure e r k I))) =
      ContinuousLinearMap.weakIntegral μ fun u ↦ Lp.fibreMatrix (Matrix.diagonal fun _ : I ↦ h u) ∘L
        (sliceTranslation I hr (s u) :
          Lp ℂ 2 (sliceMeasure e r k I) →L[ℂ] Lp ℂ 2 (sliceMeasure e r k I)) := by
  have e1 : (fun u ↦ h u • (sliceTranslation I hr (s u) :
        Lp ℂ 2 (sliceMeasure e r k I) →L[ℂ] Lp ℂ 2 (sliceMeasure e r k I))) =
      fun u ↦ Lp.fibreMatrix (Matrix.diagonal fun _ : I ↦ h u) ∘L
        (sliceTranslation I hr (s u) :
          Lp ℂ 2 (sliceMeasure e r k I) →L[ℂ] Lp ℂ 2 (sliceMeasure e r k I)) :=
    funext fun u ↦ (Lp.fibreMatrix_diagonal_const_comp _ _).symm
  rw [e1]

/-- **The integrand of the convolution identity is integrable** on `G × (G × I)`:
`(y, p) ↦ conj φ(p) ψ(p + y) H_{p₂}(y)`, dominated by `h(y) (|φ(p)|² + |ψ(p + y)|²)` with
`h = ∑ᵢ |H_i|`. -/
theorem integrable_conj_mul_sliceShift_mul (hr : 0 < r)
    {H : I → Configuration e r k → ℂ} (hH : ∀ i, Integrable (H i))
    (φ ψ : Lp ℂ 2 (sliceMeasure e r k I)) :
    Integrable (Function.uncurry fun (y : Configuration e r k) (p : Configuration e r k × I) ↦
      conj (φ p) * (ψ (p.1 + y, p.2) * H p.2 y)) (volume.prod (sliceMeasure e r k I)) := by
  classical
  have := Fintype.ofFinite I
  have := sigmaFinite_volume_configuration (e := e) (k := k) hr
  have := sigmaFinite_sliceMeasure (e := e) (k := k) (I := I) hr
  have := measurableAdd₂_configuration (e := e) (k := k) hr
  have hσ : MeasurePreserving (fun q : Configuration e r k × (Configuration e r k × I) ↦
      (q.1, (q.2.1 + q.1, q.2.2))) (volume.prod (sliceMeasure e r k I))
        (volume.prod (sliceMeasure e r k I)) :=
    (MeasurePreserving.id volume).skew_product
      (((measurable_fst.comp measurable_snd).add measurable_fst).prodMk
        (measurable_snd.comp measurable_snd))
      (ae_of_all _ fun y ↦ (measurePreserving_sliceShift hr y).map_eq)
  have hφ2 := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable φ)).1 (Lp.memLp φ)
  have hψ2 := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable ψ)).1 (Lp.memLp ψ)
  have hHs : Integrable fun y ↦ ∑ i, ‖H i y‖ := integrable_finsetSum _ fun i _ ↦ (hH i).norm
  have hD1 := hHs.mul_prod hφ2
  have hD2 := (hσ.integrable_comp (hHs.mul_prod hψ2).aestronglyMeasurable).2 (hHs.mul_prod hψ2)
  have hHm : AEStronglyMeasurable (fun q : Configuration e r k × (Configuration e r k × I) ↦
      H q.2.2 q.1) (volume.prod (sliceMeasure e r k I)) := by
    have he : (fun q : Configuration e r k × (Configuration e r k × I) ↦ H q.2.2 q.1) =
        fun q ↦ ∑ i, {q : Configuration e r k × (Configuration e r k × I) | q.2.2 = i}.indicator
          (fun q ↦ H i q.1) q := funext fun q ↦ by simp [Set.indicator_apply]
    rw [he]
    exact Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
      (hH i).aestronglyMeasurable.comp_fst.indicator
        (measurable_snd.comp measurable_snd (measurableSet_singleton i))
  refine (hD1.add hD2).mono' ?_ (ae_of_all _ fun ⟨y, p⟩ ↦ ?_)
  · exact (Lp.aestronglyMeasurable φ).comp_snd.star.mul
      ((((Lp.aestronglyMeasurable ψ).comp_snd.comp_measurePreserving hσ)).mul hHm)
  · simp only [Function.uncurry_apply_pair, Function.comp_apply, Pi.add_apply, norm_mul,
      RCLike.norm_conj]
    have hle : ‖H p.2 y‖ ≤ ∑ i, ‖H i y‖ :=
      Finset.single_le_sum (fun i _ ↦ norm_nonneg (H i y)) (Finset.mem_univ p.2)
    have hs0 : 0 ≤ ∑ i, ‖H i y‖ := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
    have h1 : ‖φ p‖ * (‖ψ (p.1 + y, p.2)‖ * ‖H p.2 y‖) ≤
        ‖φ p‖ * ‖ψ (p.1 + y, p.2)‖ * ∑ i, ‖H i y‖ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left hle (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    nlinarith [mul_nonneg hs0 (sq_nonneg (‖φ p‖ - ‖ψ (p.1 + y, p.2)‖)),
      mul_nonneg hs0 (mul_nonneg (norm_nonneg (φ p)) (norm_nonneg (ψ (p.1 + y, p.2))))]

/-- **The matrix coefficients of a slice convolution** with `H_i(-·)`:
`⟪φ, ψ ⋆ H(-·)⟫ = ∫_p ∫_y conj φ(p) ψ(p + y) H_{p₂}(y)`. -/
theorem inner_sliceConvolution_neg [Fintype I] (hr : 0 < r) {H : I → Configuration e r k → ℂ}
    (hH : ∀ i, Integrable (H i)) (φ ψ : Lp ℂ 2 (sliceMeasure e r k I)) :
    ⟪φ, sliceConvolution e r k I (fun i z ↦ H i (-z)) ψ⟫_ℂ =
      ∫ p, ∫ y, conj (φ p) * (ψ (p.1 + y, p.2) * H p.2 y) ∂volume ∂(sliceMeasure e r k I) := by
  have := measurableAdd₂_configuration (e := e) (k := k) hr
  have := measurableNeg_configuration (e := e) (k := k) hr
  have := isAddLeftInvariant_volume (e := e) (k := k) hr
  have := isNegInvariant_volume (e := e) (k := k) hr
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_sliceConvolution hr (fun i ↦ (hH i).comp_neg) ψ] with p hp
  rw [RCLike.inner_apply', hp, integral_const_mul]
  refine congrArg _
    ((integral_add_left_eq_self (fun t ↦ ψ (t, p.2) * H p.2 (-(p.1 - t))) p.1).symm.trans
      (integral_congr_ae (ae_of_all _ fun y ↦ ?_)))
  simp only
  rw [show -(p.1 - (p.1 + y)) = y by abel]

/-- **Translations integrated against mode densities are a convolution**:
`∫ (1 ⊗ diag H(y)) τ_y dy` is `Φ ↦ Φ ⋆ H(-·)`, `(τ_y Φ)(c, i) = Φ(c + y, i)`. -/
theorem weakIntegral_fibreMatrix_diagonal_sliceTranslation [Fintype I] [DecidableEq I]
    (hr : 0 < r) {H : I → Configuration e r k → ℂ} (hH : ∀ i, Integrable (H i)) :
    ContinuousLinearMap.weakIntegral volume (fun y ↦ Lp.fibreMatrix (Matrix.diagonal fun i ↦ H i y)
      ∘L (sliceTranslation I hr y : Lp ℂ 2 (sliceMeasure e r k I) →L[ℂ]
        Lp ℂ 2 (sliceMeasure e r k I))) =
      sliceConvolution e r k I fun i z ↦ H i (-z) := by
  have hA : ContinuousLinearMap.WeakIntegrable (fun y ↦
      Lp.fibreMatrix (Matrix.diagonal fun i ↦ H i y) ∘L (sliceTranslation I hr y :
        Lp ℂ 2 (sliceMeasure e r k I) →L[ℂ] Lp ℂ 2 (sliceMeasure e r k I))) volume :=
    weakIntegrable_fibreMatrix_diagonal_sliceTranslation hr measurable_id hH
  refine (ContinuousLinearMap.eq_weakIntegral_of_inner hA fun φ ψ ↦ ?_).symm
  refine (inner_sliceConvolution_neg hr hH φ ψ).trans ((integral_integral_swap
    (integrable_conj_mul_sliceShift_mul hr hH φ ψ)).symm.trans
      (integral_congr_ae (ae_of_all _ fun y ↦ ?_)))
  exact (inner_fibreMatrix_diagonal_sliceTranslation hr (fun i ↦ H i y) φ ψ y).symm

/-- **A translation integral with mode densities is a convolution**: if the images of the
complex measures `h_i(ω) dμ(ω)` under `s` have the integrable densities `H_i` on the
configurations, `∫ F H_i = ∫ F(s(ω)) h_i(ω) dμ(ω)` for bounded measurable `F`, then
`∫ (1 ⊗ diag h(ω)) τ_{s(ω)} dμ(ω)` is the slice convolution with `H_i(-·)`. -/
theorem weakIntegral_fibreMatrix_diagonal_sliceTranslation_of_density [Fintype I]
    [DecidableEq I] (hr : 0 < r) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s : Ω → Configuration e r k} (hs : Measurable s) {h : I → Ω → ℂ}
    (hh : ∀ i, Integrable (h i) μ) {H : I → Configuration e r k → ℂ} (hH : ∀ i, Integrable (H i))
    (hd : ∀ i (F : Configuration e r k → ℂ) (C : ℝ), Measurable F → (∀ y, ‖F y‖ ≤ C) →
      ∫ y, F y * H i y = ∫ ω, F (s ω) * h i ω ∂μ) :
    ContinuousLinearMap.weakIntegral μ (fun ω ↦ Lp.fibreMatrix (Matrix.diagonal fun i ↦ h i ω) ∘L
      (sliceTranslation I hr (s ω) : Lp ℂ 2 (sliceMeasure e r k I) →L[ℂ]
        Lp ℂ 2 (sliceMeasure e r k I))) =
      sliceConvolution e r k I fun i z ↦ H i (-z) := by
  have hA : ContinuousLinearMap.WeakIntegrable (fun y ↦
      Lp.fibreMatrix (Matrix.diagonal fun i ↦ H i y) ∘L (sliceTranslation I hr y :
        Lp ℂ 2 (sliceMeasure e r k I) →L[ℂ] Lp ℂ 2 (sliceMeasure e r k I))) volume :=
    weakIntegrable_fibreMatrix_diagonal_sliceTranslation hr measurable_id hH
  refine Eq.trans ?_ (weakIntegral_fibreMatrix_diagonal_sliceTranslation hr hH)
  refine (ContinuousLinearMap.eq_weakIntegral_of_inner
    (weakIntegrable_fibreMatrix_diagonal_sliceTranslation hr hs hh) fun φ ψ ↦ ?_).symm
  have hF (i : I) := stronglyMeasurable_inner_sliceTranslation hr
    (Lp.ofFibre ℂ i (Lp.fibre ℂ i φ)) ψ
  have hFC (i : I) (y : Configuration e r k) : ‖⟪Lp.ofFibre ℂ i (Lp.fibre ℂ i φ),
      (sliceTranslation I hr y : Lp ℂ 2 (sliceMeasure e r k I) →L[ℂ]
        Lp ℂ 2 (sliceMeasure e r k I)) ψ⟫_ℂ‖ ≤ ‖Lp.ofFibre ℂ i (Lp.fibre ℂ i φ)‖ * ‖ψ‖ :=
    (norm_inner_le_norm _ _).trans_eq (by rw [norm_sliceTranslation_apply])
  have e1 (y : Configuration e r k) : ⟪φ, (Lp.fibreMatrix (Matrix.diagonal fun i ↦ H i y) ∘L
      (sliceTranslation I hr y : Lp ℂ 2 (sliceMeasure e r k I) →L[ℂ]
        Lp ℂ 2 (sliceMeasure e r k I))) ψ⟫_ℂ = ∑ i, H i y * ⟪Lp.ofFibre ℂ i (Lp.fibre ℂ i φ),
      (sliceTranslation I hr y : Lp ℂ 2 (sliceMeasure e r k I) →L[ℂ]
        Lp ℂ 2 (sliceMeasure e r k I)) ψ⟫_ℂ :=
    Lp.inner_fibreMatrix_diagonal_comp (fun i ↦ H i y) _ φ ψ
  have e2 (ω : Ω) : ⟪φ, (Lp.fibreMatrix (Matrix.diagonal fun i ↦ h i ω) ∘L
      (sliceTranslation I hr (s ω) : Lp ℂ 2 (sliceMeasure e r k I) →L[ℂ]
        Lp ℂ 2 (sliceMeasure e r k I))) ψ⟫_ℂ = ∑ i, h i ω * ⟪Lp.ofFibre ℂ i (Lp.fibre ℂ i φ),
      (sliceTranslation I hr (s ω) : Lp ℂ 2 (sliceMeasure e r k I) →L[ℂ]
        Lp ℂ 2 (sliceMeasure e r k I)) ψ⟫_ℂ :=
    Lp.inner_fibreMatrix_diagonal_comp (fun i ↦ h i ω) _ φ ψ
  refine (ContinuousLinearMap.inner_weakIntegral hA φ ψ).trans
    (((integral_congr_ae (ae_of_all _ e1)).trans ?_).trans
      (integral_congr_ae (ae_of_all _ e2)).symm)
  refine (integral_finsetSum _ fun i _ ↦ (hH i).mul_bdd (hF i).aestronglyMeasurable
      (ae_of_all _ (hFC i))).trans (Eq.trans ?_ (integral_finsetSum _ fun i _ ↦
        (hh i).mul_bdd ((hF i).measurable.comp hs).aestronglyMeasurable
          (ae_of_all _ fun ω ↦ hFC i (s ω))).symm)
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine ((integral_congr_ae (ae_of_all _ fun y ↦ mul_comm _ _)).trans
    (hd i _ _ (hF i).measurable (hFC i))).trans
      (integral_congr_ae (ae_of_all _ fun ω ↦ mul_comm _ _))

/-! ### Composition of translation integrals -/

omit [MeasurableSingletonClass I] in
/-- **The translations form a group**: `τ_y τ_{y'} = τ_{y + y'}`. -/
theorem sliceTranslation_comp (hr : 0 < r) (y y' : Configuration e r k) :
    (sliceTranslation I hr y : Lp ℂ 2 (sliceMeasure e r k I) →L[ℂ]
      Lp ℂ 2 (sliceMeasure e r k I)) ∘L (sliceTranslation I hr y' :
        Lp ℂ 2 (sliceMeasure e r k I) →L[ℂ] Lp ℂ 2 (sliceMeasure e r k I)) =
      (sliceTranslation I hr (y + y') : Lp ℂ 2 (sliceMeasure e r k I) →L[ℂ]
        Lp ℂ 2 (sliceMeasure e r k I)) := by
  ext1 f
  simp only [ContinuousLinearMap.comp_apply, sliceTranslation_apply]
  exact compMeasurePreserving_sliceShift_comp hr y y' f

omit [MeasurableSingletonClass I] in
/-- **The adjoint of a translation is the opposite translation**: `τ_y† = τ_{-y}`. -/
theorem adjoint_sliceTranslation (hr : 0 < r) (y : Configuration e r k) :
    ContinuousLinearMap.adjoint (sliceTranslation I hr y : Lp ℂ 2 (sliceMeasure e r k I) →L[ℂ]
      Lp ℂ 2 (sliceMeasure e r k I)) = sliceTranslation I hr (-y) :=
  ContinuousLinearMap.adjoint_eq_of_mem_unitary (sliceTranslation I hr y).2 (by
    simp only [sliceTranslation_comp, add_neg_cancel, sliceTranslation_zero, OneMemClass.coe_one])

/-- **A matrix on the modes commutes with the translations.** -/
theorem sliceTranslation_comp_fibreMatrix [Fintype I] (hr : 0 < r) (y : Configuration e r k)
    (M : Matrix I I ℂ) :
    (sliceTranslation I hr y : Lp ℂ 2 (sliceMeasure e r k I) →L[ℂ]
      Lp ℂ 2 (sliceMeasure e r k I)) ∘L Lp.fibreMatrix M =
      Lp.fibreMatrix M ∘L (sliceTranslation I hr y : Lp ℂ 2 (sliceMeasure e r k I) →L[ℂ]
        Lp ℂ 2 (sliceMeasure e r k I)) := by
  have := sigmaFinite_volume_configuration (e := e) (k := k) hr
  ext f : 1
  refine Lp.ext ?_
  have hmp := measurePreserving_sliceShift (I := I) hr y
  have hT : ∀ᵐ c ∂(volume : Measure (Configuration e r k)), ∀ j,
      (sliceTranslation I hr y : Lp ℂ 2 (sliceMeasure e r k I) →L[ℂ]
        Lp ℂ 2 (sliceMeasure e r k I)) f (c, j) = f (c + y, j) :=
    ae_all_iff.2 (ae_prod_count_iff.1 (coeFn_sliceTranslation hr y f))
  filter_upwards [coeFn_sliceTranslation hr y (Lp.fibreMatrix M f),
    hmp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_fibreMatrix M f),
    Lp.coeFn_fibreMatrix M ((sliceTranslation I hr y : Lp ℂ 2 (sliceMeasure e r k I) →L[ℂ]
      Lp ℂ 2 (sliceMeasure e r k I)) f),
    Measure.quasiMeasurePreserving_fst.ae hT] with q h1 h2 h3 h4
  simp only [Function.comp_apply] at h2
  exact h1.trans (h2.trans ((Finset.sum_congr rfl fun j _ ↦ by rw [h4 j]).trans h3.symm))

/-- **Translations with mode weights compose**:
`((1 ⊗ diag w) τ_y) ((1 ⊗ diag w') τ_{y'}) = (1 ⊗ diag (w w')) τ_{y + y'}`. -/
theorem fibreMatrix_diagonal_sliceTranslation_comp [Fintype I] [DecidableEq I] (hr : 0 < r)
    (w w' : I → ℂ) (y y' : Configuration e r k) :
    (Lp.fibreMatrix (Matrix.diagonal w) ∘L (sliceTranslation I hr y :
      Lp ℂ 2 (sliceMeasure e r k I) →L[ℂ] Lp ℂ 2 (sliceMeasure e r k I))) ∘L
      (Lp.fibreMatrix (Matrix.diagonal w') ∘L (sliceTranslation I hr y' :
        Lp ℂ 2 (sliceMeasure e r k I) →L[ℂ] Lp ℂ 2 (sliceMeasure e r k I))) =
      Lp.fibreMatrix (Matrix.diagonal fun i ↦ w i * w' i) ∘L (sliceTranslation I hr (y + y') :
        Lp ℂ 2 (sliceMeasure e r k I) →L[ℂ] Lp ℂ 2 (sliceMeasure e r k I)) := by
  ext1 f
  have h1 := congrArg (fun T ↦ T ((sliceTranslation I hr y' : Lp ℂ 2 (sliceMeasure e r k I) →L[ℂ]
    Lp ℂ 2 (sliceMeasure e r k I)) f)) (sliceTranslation_comp_fibreMatrix hr y
      (Matrix.diagonal w'))
  have h2 := congrArg (fun T ↦ T f) (sliceTranslation_comp (I := I) hr y y')
  have h3 := congrArg (fun T ↦ T ((sliceTranslation I hr (y + y') :
    Lp ℂ 2 (sliceMeasure e r k I) →L[ℂ] Lp ℂ 2 (sliceMeasure e r k I)) f))
      (Lp.fibreMatrix_mul (E := ℂ) (μ := (volume : Measure (Configuration e r k)))
        (Matrix.diagonal w) (Matrix.diagonal w'))
  exact (congrArg (Lp.fibreMatrix (Matrix.diagonal w)) (h1.trans
    (congrArg (Lp.fibreMatrix (Matrix.diagonal w')) h2))).trans (h3.symm.trans
      (congrArg (fun M ↦ Lp.fibreMatrix M ((sliceTranslation I hr (y + y') :
        Lp ℂ 2 (sliceMeasure e r k I) →L[ℂ] Lp ℂ 2 (sliceMeasure e r k I)) f))
          (Matrix.diagonal_mul_diagonal w w')))

/-- **The composition of two translation integrals** is the translation integral over the
product of the parameter spaces, with the products of the mode weights and the sums of the
translations:
`(∫ (1 ⊗ diag h(ω)) τ_{s(ω)} dμ) (∫ (1 ⊗ diag h'(ω')) τ_{s'(ω')} dμ') =
  ∫ (1 ⊗ diag (h(ω) h'(ω'))) τ_{s(ω) + s'(ω')} d(μ × μ')`. -/
theorem weakIntegral_fibreMatrix_diagonal_sliceTranslation_comp [Fintype I] [DecidableEq I]
    (hr : 0 < r) {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω}
    {μ' : Measure Ω'} [SFinite μ] [SFinite μ'] {s : Ω → Configuration e r k}
    {s' : Ω' → Configuration e r k} (hs : Measurable s) (hs' : Measurable s') {h : I → Ω → ℂ}
    {h' : I → Ω' → ℂ} (hh : ∀ i, Integrable (h i) μ) (hh' : ∀ i, Integrable (h' i) μ') :
    ContinuousLinearMap.weakIntegral μ (fun ω ↦ Lp.fibreMatrix (Matrix.diagonal fun i ↦ h i ω) ∘L
      (sliceTranslation I hr (s ω) : Lp ℂ 2 (sliceMeasure e r k I) →L[ℂ]
        Lp ℂ 2 (sliceMeasure e r k I))) ∘L
      ContinuousLinearMap.weakIntegral μ' (fun ω' ↦
        Lp.fibreMatrix (Matrix.diagonal fun i ↦ h' i ω') ∘L
          (sliceTranslation I hr (s' ω') : Lp ℂ 2 (sliceMeasure e r k I) →L[ℂ]
            Lp ℂ 2 (sliceMeasure e r k I))) =
      ContinuousLinearMap.weakIntegral (μ.prod μ') (fun ω ↦
        Lp.fibreMatrix (Matrix.diagonal fun i ↦ h i ω.1 * h' i ω.2) ∘L
          (sliceTranslation I hr (s ω.1 + s' ω.2) : Lp ℂ 2 (sliceMeasure e r k I) →L[ℂ]
            Lp ℂ 2 (sliceMeasure e r k I))) := by
  have := measurableAdd₂_configuration (e := e) (k := k) hr
  have hA := weakIntegrable_fibreMatrix_diagonal_sliceTranslation (I := I) hr hs hh
  have hA' := weakIntegrable_fibreMatrix_diagonal_sliceTranslation (I := I) hr hs' hh'
  have hB : ContinuousLinearMap.WeakIntegrable (fun ω : Ω × Ω' ↦
      Lp.fibreMatrix (Matrix.diagonal fun i ↦ h i ω.1 * h' i ω.2) ∘L
        (sliceTranslation I hr (s ω.1 + s' ω.2) : Lp ℂ 2 (sliceMeasure e r k I) →L[ℂ]
          Lp ℂ 2 (sliceMeasure e r k I))) (μ.prod μ') :=
    weakIntegrable_fibreMatrix_diagonal_sliceTranslation hr
      ((hs.comp measurable_fst).add (hs'.comp measurable_snd)) fun i ↦ (hh i).mul_prod (hh' i)
  have hcomp (ω : Ω × Ω') := fibreMatrix_diagonal_sliceTranslation_comp hr
    (fun i ↦ h i ω.1) (fun i ↦ h' i ω.2) (s ω.1) (s' ω.2)
  have hm φ ψ : AEStronglyMeasurable (fun ω : Ω × Ω' ↦
      ⟪φ, (Lp.fibreMatrix (Matrix.diagonal fun i ↦ h i ω.1) ∘L
        (sliceTranslation I hr (s ω.1) : Lp ℂ 2 (sliceMeasure e r k I) →L[ℂ]
          Lp ℂ 2 (sliceMeasure e r k I)))
        ((Lp.fibreMatrix (Matrix.diagonal fun i ↦ h' i ω.2) ∘L
          (sliceTranslation I hr (s' ω.2) : Lp ℂ 2 (sliceMeasure e r k I) →L[ℂ]
            Lp ℂ 2 (sliceMeasure e r k I))) ψ)⟫_ℂ) (μ.prod μ') := by
    simpa only [← ContinuousLinearMap.comp_apply, hcomp] using
      hB.aestronglyMeasurable_inner φ ψ
  refine (ContinuousLinearMap.weakIntegral_comp_weakIntegral hA hA' hm).trans ?_
  exact congrArg (fun A : Ω × Ω' → Lp ℂ 2 (sliceMeasure e r k I) →L[ℂ]
      Lp ℂ 2 (sliceMeasure e r k I) ↦ ContinuousLinearMap.weakIntegral (μ.prod μ') A)
    (funext hcomp)

/-- **The composition of two scalar translation integrals** is the scalar translation integral
over the product of the parameter spaces, with the products of the densities and the sums of the
translations: `(∫ h(ω) τ_{s(ω)} dμ) (∫ h'(ω') τ_{s'(ω')} dμ') =
∫ h(ω) h'(ω') τ_{s(ω) + s'(ω')} d(μ × μ')`. -/
theorem weakIntegral_smul_sliceTranslation_comp (hr : 0 < r)
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {μ' : Measure Ω'}
    [SFinite μ] [SFinite μ'] {s : Ω → Configuration e r k} {s' : Ω' → Configuration e r k}
    (hs : Measurable s) (hs' : Measurable s') {h : Ω → ℂ} {h' : Ω' → ℂ} (hh : Integrable h μ)
    (hh' : Integrable h' μ') :
    ContinuousLinearMap.weakIntegral μ (fun ω ↦ h ω • (sliceTranslation I hr (s ω) :
        Lp ℂ 2 (sliceMeasure e r k I) →L[ℂ] Lp ℂ 2 (sliceMeasure e r k I))) ∘L
      ContinuousLinearMap.weakIntegral μ' (fun ω' ↦ h' ω' • (sliceTranslation I hr (s' ω') :
        Lp ℂ 2 (sliceMeasure e r k I) →L[ℂ] Lp ℂ 2 (sliceMeasure e r k I))) =
      ContinuousLinearMap.weakIntegral (μ.prod μ') (fun ω ↦ (h ω.1 * h' ω.2) •
        (sliceTranslation I hr (s ω.1 + s' ω.2) :
          Lp ℂ 2 (sliceMeasure e r k I) →L[ℂ] Lp ℂ 2 (sliceMeasure e r k I))) := by
  classical
  have := Fintype.ofFinite I
  refine (congrArg₂ (· ∘L ·) (weakIntegral_smul_sliceTranslation_eq (I := I) hr s h)
    (weakIntegral_smul_sliceTranslation_eq (I := I) hr s' h')).trans ?_
  refine (weakIntegral_fibreMatrix_diagonal_sliceTranslation_comp hr hs hs' (fun _ ↦ hh)
    fun _ ↦ hh').trans ?_
  exact (weakIntegral_smul_sliceTranslation_eq (I := I) hr (fun ω : Ω × Ω' ↦ s ω.1 + s' ω.2)
    _).symm

/-- **A translated density against the weights of the translations is integrable**:
`(ω', y) ↦ h'(ω') H(y - s'(ω'))` on `μ' × G` (the shear `(ω', y) ↦ (ω', y - s'(ω'))` preserves
the measure). -/
theorem integrable_mul_sub_prod (hr : 0 < r) {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'}
    [SFinite μ'] {s' : Ω' → Configuration e r k} (hs' : Measurable s') {h' : Ω' → ℂ}
    (hh' : Integrable h' μ') {H : Configuration e r k → ℂ} (hH : Integrable H) :
    Integrable (fun q : Ω' × Configuration e r k ↦ h' q.1 * H (q.2 - s' q.1)) (μ'.prod volume) := by
  have := sigmaFinite_volume_configuration (e := e) (k := k) hr
  have := measurableAdd₂_configuration (e := e) (k := k) hr
  have := measurableNeg_configuration (e := e) (k := k) hr
  have := isAddRightInvariant_volume (e := e) (k := k) hr
  have hS : MeasurePreserving (fun q : Ω' × Configuration e r k ↦ (q.1, q.2 - s' q.1))
      (μ'.prod volume) (μ'.prod volume) :=
    (MeasurePreserving.id μ').skew_product (measurable_snd.sub (hs'.comp measurable_fst))
      (ae_of_all _ fun ω' ↦ (measurePreserving_sub_right volume (s' ω')).map_eq)
  exact (hS.integrable_comp (hh'.mul_prod hH).aestronglyMeasurable).2 (hh'.mul_prod hH)

/-- **The density of a sum of translation parameters is integrable**:
`y ↦ ∫ H(y - s'(ω')) h'(ω') dμ'(ω')`. -/
theorem integrable_integral_mul_sub (hr : 0 < r) {Ω' : Type*} [MeasurableSpace Ω']
    {μ' : Measure Ω'} [SFinite μ'] {s' : Ω' → Configuration e r k} (hs' : Measurable s')
    {h' : Ω' → ℂ} (hh' : Integrable h' μ') {H : Configuration e r k → ℂ} (hH : Integrable H) :
    Integrable fun y ↦ ∫ ω', H (y - s' ω') * h' ω' ∂μ' := by
  have := sigmaFinite_volume_configuration (e := e) (k := k) hr
  exact (integrable_mul_sub_prod hr hs' hh' hH).integral_prod_right.congr
    (ae_of_all _ fun y ↦ integral_congr_ae (ae_of_all _ fun ω' ↦ mul_comm _ _))

/-- **The density of a sum of translation parameters**: if the image of `h dμ` under `s` has the
density `H`, then the image of `h(ω) h'(ω') d(μ × μ')` under `(ω, ω') ↦ s(ω) + s'(ω')` has the
density `y ↦ ∫ H(y - s'(ω')) h'(ω') dμ'(ω')`:
`∫ F(y) ∫ H(y - s'(ω')) h'(ω') dμ'(ω') dy = ∫ F(s(ω) + s'(ω')) h(ω) h'(ω') d(μ × μ')` for
bounded measurable `F`. -/
theorem integral_mul_integral_mul_sub (hr : 0 < r) {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {μ : Measure Ω} {μ' : Measure Ω'} [SFinite μ] [SFinite μ']
    {s : Ω → Configuration e r k} {s' : Ω' → Configuration e r k} (hs : Measurable s)
    (hs' : Measurable s') {h : Ω → ℂ} {h' : Ω' → ℂ} (hh : Integrable h μ)
    (hh' : Integrable h' μ') {H : Configuration e r k → ℂ} (hH : Integrable H)
    (hd : ∀ (F : Configuration e r k → ℂ) (C : ℝ), Measurable F → (∀ y, ‖F y‖ ≤ C) →
      ∫ y, F y * H y = ∫ ω, F (s ω) * h ω ∂μ)
    {F : Configuration e r k → ℂ} {C : ℝ} (hF : Measurable F) (hFC : ∀ y, ‖F y‖ ≤ C) :
    ∫ y, F y * ∫ ω', H (y - s' ω') * h' ω' ∂μ' =
      ∫ ω, F (s ω.1 + s' ω.2) * (h ω.1 * h' ω.2) ∂μ.prod μ' := by
  have := sigmaFinite_volume_configuration (e := e) (k := k) hr
  have := measurableAdd₂_configuration (e := e) (k := k) hr
  have := isAddRightInvariant_volume (e := e) (k := k) hr
  have hP : Integrable (fun ω : Ω × Ω' ↦ F (s ω.1 + s' ω.2) * (h ω.1 * h' ω.2)) (μ.prod μ') :=
    (hh.mul_prod hh').bdd_mul (c := C)
      (hF.comp ((hs.comp measurable_fst).add (hs'.comp measurable_snd))).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ hFC _)
  have hI2 : Integrable (Function.uncurry fun (ω' : Ω') (y : Configuration e r k) ↦
      F y * (h' ω' * H (y - s' ω'))) (μ'.prod volume) :=
    (integrable_mul_sub_prod hr hs' hh' hH).bdd_mul (c := C)
      (hF.comp measurable_snd).aestronglyMeasurable (ae_of_all _ fun q ↦ hFC _)
  have h1 (ω' : Ω') : ∫ y, F y * (h' ω' * H (y - s' ω')) =
      ∫ ω, F (s ω + s' ω') * (h ω * h' ω') ∂μ := by
    have hd' := hd (fun y ↦ F (y + s' ω')) C (hF.comp (measurable_add_const _))
      (fun y ↦ hFC _)
    calc ∫ y, F y * (h' ω' * H (y - s' ω')) = (∫ y, F y * H (y - s' ω')) * h' ω' := by
          rw [← integral_mul_const]
          exact integral_congr_ae (ae_of_all _ fun y ↦ by ring)
      _ = (∫ y, F (y + s' ω') * H y) * h' ω' := by
          refine congrArg (· * h' ω') ((integral_add_right_eq_self
            (fun y ↦ F y * H (y - s' ω')) (s' ω')).symm.trans ?_)
          exact integral_congr_ae (ae_of_all _ fun y ↦ by simp only [add_sub_cancel_right])
      _ = (∫ ω, F (s ω + s' ω') * h ω ∂μ) * h' ω' := by rw [hd']
      _ = ∫ ω, F (s ω + s' ω') * (h ω * h' ω') ∂μ := by
          rw [← integral_mul_const]
          exact integral_congr_ae (ae_of_all _ fun ω ↦ by ring)
  refine Eq.trans ?_ (integral_prod_symm _ hP).symm
  refine Eq.trans ?_ (integral_congr_ae (ae_of_all _ h1))
  refine Eq.trans ?_ (integral_integral_swap hI2).symm
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  refine (integral_const_mul _ _).symm.trans ?_
  exact integral_congr_ae (ae_of_all _ fun ω' ↦ by ring)

/-- **The slice convolutions compose by convolution of their kernels**:
`(Φ ⋆ κ') ⋆ κ = Φ ⋆ (κ ⋆ κ')`, `(κ ⋆ κ')_i(z) = ∫ κ_i(z - t) κ'_i(t) dt`: the composition of two
translation integrals with densities is the translation integral of the convolved density. -/
theorem sliceConvolution_comp_sliceConvolution [Fintype I] (hr : 0 < r)
    {κ κ' : I → Configuration e r k → ℂ} (hκ : ∀ i, Integrable (κ i))
    (hκ' : ∀ i, Integrable (κ' i)) :
    sliceConvolution e r k I κ ∘L sliceConvolution e r k I κ' =
      sliceConvolution e r k I fun i z ↦ ∫ t, κ i (z - t) * κ' i t := by
  classical
  have := sigmaFinite_volume_configuration (e := e) (k := k) hr
  have := measurableAdd₂_configuration (e := e) (k := k) hr
  have := measurableNeg_configuration (e := e) (k := k) hr
  have := isNegInvariant_volume (e := e) (k := k) hr
  have hn (i : I) : Integrable fun y ↦ κ i (-y) := (hκ i).comp_neg
  have hn' (i : I) : Integrable fun y ↦ κ' i (-y) := (hκ' i).comp_neg
  have e1 := weakIntegral_fibreMatrix_diagonal_sliceTranslation (I := I) hr hn
  have e2 := weakIntegral_fibreMatrix_diagonal_sliceTranslation (I := I) hr hn'
  simp only [neg_neg] at e1 e2
  refine (congrArg₂ (· ∘L ·) e1.symm e2.symm).trans ?_
  refine (weakIntegral_fibreMatrix_diagonal_sliceTranslation_comp hr (s := fun y ↦ y)
    (s' := fun y ↦ y) measurable_id' measurable_id' hn hn').trans ?_
  refine (weakIntegral_fibreMatrix_diagonal_sliceTranslation_of_density hr
    (measurable_fst.add measurable_snd) (fun i ↦ (hn i).mul_prod (hn' i))
    (fun i ↦ integrable_integral_mul_sub hr measurable_id' (hn' i) (hn i))
    fun i F C hF hFC ↦ integral_mul_integral_mul_sub hr measurable_id' measurable_id' (hn i)
      (hn' i) (hn i) (fun _ _ _ _ ↦ rfl) hF hFC).trans ?_
  refine congrArg (sliceConvolution e r k I) (funext fun i ↦ funext fun z ↦ ?_)
  refine (integral_neg_eq_self _ _).symm.trans (integral_congr_ae (ae_of_all _ fun t ↦ ?_))
  simp only [neg_neg]
  congr 2
  abel

/-- **The fibre density of an integrable function with a finite fibre sum is integrable.** -/
theorem integrable_cfibreDensity (hr : 0 < r) {h : (CubicalCell X ι k → ℝ) → ℂ}
    (hh : Measurable h) (hint : ∫⁻ x, ‖h x‖ₑ ≠ ∞)
    (hfin : ∀ c, fibreDensity e r k (fun x ↦ ‖h x‖ₑ) c ≠ ∞) :
    Integrable (cfibreDensity e r k h) :=
  ⟨(measurable_cfibreDensity hr.ne' hh hfin).aestronglyMeasurable,
    ((lintegral_mono fun c ↦ enorm_cfibreDensity_le hr.ne' h c).trans_eq
      (lintegral_fibreDensity hr hh.enorm)).trans_lt hint.lt_top⟩

/-- **A bounded integrable function on the configurations is square integrable**:
`∫ |κ|² ≤ K ∫ |κ|`. -/
theorem memLp_two_of_enorm_le (hr : 0 < r) {κ : Configuration e r k → ℂ} (hκ : Measurable κ)
    {K : ℝ≥0∞} (hK : K ≠ ∞) (hb : ∀ c, ‖κ c‖ₑ ≤ K) (hint : ∫⁻ c, ‖κ c‖ₑ ≠ ∞) : MemLp κ 2 :=
  memLp_two_of_lintegral_enorm_sq_ne_top hκ.aestronglyMeasurable
    (ne_top_of_le_ne_top (ENNReal.mul_ne_top hK hint) (by
      simpa only [sub_zero] using lintegral_enorm_sub_sq_le hr hκ hb le_rfl 0))

/-- **The fibre density of an integrable function with a bounded fibre sum is square
integrable**: `∫ |h^♯|² ≤ M ∫ |h|`. -/
theorem memLp_cfibreDensity (hr : 0 < r) {h : (CubicalCell X ι k → ℝ) → ℂ}
    (hh : Measurable h) (hint : ∫⁻ x, ‖h x‖ₑ ≠ ∞) {M : ℝ≥0∞} (hM : M ≠ ∞)
    (hfd : ∀ c, fibreDensity e r k (fun x ↦ ‖h x‖ₑ) c ≤ M) :
    MemLp (cfibreDensity e r k h) 2 :=
  memLp_two_of_enorm_le hr
    (measurable_cfibreDensity hr.ne' hh fun c ↦ ne_top_of_le_ne_top hM (hfd c)) hM
    (fun c ↦ (enorm_cfibreDensity_le hr.ne' h c).trans (hfd c))
    (ne_top_of_le_ne_top hint ((lintegral_mono fun c ↦ enorm_cfibreDensity_le hr.ne' h c).trans_eq
      (lintegral_fibreDensity hr hh.enorm)))

/-- **Unfolding the translations along the real shifts**: `∫ (1 ⊗ diag h(u)) τ_{[u]} du` is the
slice convolution with `h_i^♯(-·)`, for `h_i` integrable with `‖h_i‖^♯` finite (the unfolding
identity `integral_mul_cfibreDensity` is the density of the image of `h_i(u) du`). -/
theorem weakIntegral_fibreMatrix_diagonal_sliceTranslation_realShift [Fintype I] [DecidableEq I]
    (hr : 0 < r) {h : I → (CubicalCell X ι k → ℝ) → ℂ} (hh : ∀ i, Measurable (h i))
    (hint : ∀ i, ∫⁻ x, ‖h i x‖ₑ ≠ ∞)
    (hfin : ∀ i c, fibreDensity e r k (fun x ↦ ‖h i x‖ₑ) c ≠ ∞) :
    ContinuousLinearMap.weakIntegral volume (fun u ↦
      Lp.fibreMatrix (Matrix.diagonal fun i ↦ h i u) ∘L
        (sliceTranslation I hr (realShift e r k u) : Lp ℂ 2 (sliceMeasure e r k I) →L[ℂ]
          Lp ℂ 2 (sliceMeasure e r k I))) =
      sliceConvolution e r k I fun i z ↦ cfibreDensity e r k (h i) (-z) :=
  weakIntegral_fibreMatrix_diagonal_sliceTranslation_of_density hr measurable_realShift
    (fun i ↦ ⟨(hh i).aestronglyMeasurable, (hint i).lt_top⟩)
    (fun i ↦ integrable_cfibreDensity hr (hh i) (hint i) (hfin i))
    fun i _ _ hF hFC ↦ integral_mul_cfibreDensity hr hF hFC (hh i) (hint i) (hfin i)

/-- **The translation integral of mode densities has the fibre-density kernel**: for `h_i`
integrable with `‖h_i‖^♯ ≤ M`, `∫ (1 ⊗ diag h(u)) τ_{[u]} du` on `L²(G × I)` has the kernel
`((c, i), (c', j)) ↦ [i = j] h_i^♯(c' - c)`. The hypotheses hold for the Gaussian densities
`C e^{-ε |x|²}` (`exists_fibreDensity_ofReal_mul_exp_neg_mul_le`). -/
theorem hasL2Kernel_weakIntegral_sliceTranslation [Fintype I] [DecidableEq I] (hr : 0 < r)
    {h : I → (CubicalCell X ι k → ℝ) → ℂ} (hh : ∀ i, Measurable (h i))
    (hint : ∀ i, ∫⁻ x, ‖h i x‖ₑ ≠ ∞) {M : ℝ≥0∞} (hM : M ≠ ∞)
    (hfd : ∀ i c, fibreDensity e r k (fun x ↦ ‖h i x‖ₑ) c ≤ M) :
    HasL2Kernel (ContinuousLinearMap.weakIntegral volume fun u ↦
        Lp.fibreMatrix (Matrix.diagonal fun i ↦ h i u) ∘L
          (sliceTranslation I hr (realShift e r k u) :
            Lp ℂ 2 (sliceMeasure e r k I) →L[ℂ] Lp ℂ 2 (sliceMeasure e r k I)))
      fun q ↦ if q.1.2 = q.2.2 then cfibreDensity e r k (h q.1.2) (q.2.1 - q.1.1) else 0 := by
  have := measurableNeg_configuration (e := e) (k := k) hr
  have := isNegInvariant_volume (e := e) (k := k) hr
  have hfin (i : I) (c : Configuration e r k) : fibreDensity e r k (fun x ↦ ‖h i x‖ₑ) c ≠ ∞ :=
    ne_top_of_le_ne_top hM (hfd i c)
  have hK := hasL2Kernel_sliceConvolution (I := I) hr
    (fun i ↦ (integrable_cfibreDensity hr (hh i) (hint i) (hfin i)).comp_neg)
    fun i ↦ (memLp_cfibreDensity hr (hh i) (hint i) hM (hfd i)).comp_measurePreserving
      (Measure.measurePreserving_neg volume)
  rw [weakIntegral_fibreMatrix_diagonal_sliceTranslation_realShift hr hh hint hfin]
  simpa only [Function.comp_apply, neg_sub] using hK

/-- **The heat operator in translation form has the heat kernel**: `e^{-t|E|²/2}`, the translation
integral `∫ g_t(u) τ_{[u]} du` of the product heat kernel `g_t(u) = ∏_b g_t(u_b)`
(`ProbabilityTheory.gaussianPDFReal 0 t`), has the kernel `[i = j] g_t^♯(c' - c)` (`heatFibre`,
[LP1, §5.1]: `e^{-a|E|²}` has the convolution kernel `g_{2a}`). -/
theorem hasL2Kernel_weakIntegral_heat [DecidableEq I] (hr : 0 < r) {t : ℝ≥0} (ht : t ≠ 0) :
    HasL2Kernel (ContinuousLinearMap.weakIntegral volume fun u : CubicalCell X ι k → ℝ ↦
        ((∏ b, ProbabilityTheory.gaussianPDFReal 0 t (u b) : ℝ) : ℂ) •
          (sliceTranslation I hr (realShift e r k u) :
            Lp ℂ 2 (sliceMeasure e r k I) →L[ℂ] Lp ℂ 2 (sliceMeasure e r k I)))
      fun q ↦ if q.1.2 = q.2.2 then (heatFibre e r k t (q.2.1 - q.1.1) : ℂ) else 0 := by
  have hpos (x : CubicalCell X ι k → ℝ) : 0 ≤ ∏ b, ProbabilityTheory.gaussianPDFReal 0 t (x b) :=
    Finset.prod_nonneg fun b _ ↦ ProbabilityTheory.gaussianPDFReal_nonneg _ _ _
  have hm : Measurable fun x : CubicalCell X ι k → ℝ ↦
      ∏ b, ProbabilityTheory.gaussianPDFReal 0 t (x b) :=
    Finset.measurable_prod _ fun b _ ↦
      (ProbabilityTheory.measurable_gaussianPDFReal 0 t).comp (measurable_pi_apply b)
  have henorm : (fun x : CubicalCell X ι k → ℝ ↦
      ‖((∏ b, ProbabilityTheory.gaussianPDFReal 0 t (x b) : ℝ) : ℂ)‖ₑ) =
      fun x ↦ ENNReal.ofReal (∏ b, ProbabilityTheory.gaussianPDFReal 0 t (x b)) :=
    funext fun x ↦ by rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (hpos x)]
  have := Fintype.ofFinite I
  have hK := hasL2Kernel_weakIntegral_sliceTranslation (I := I) hr
    (h := fun _ x ↦ ((∏ b, ProbabilityTheory.gaussianPDFReal 0 t (x b) : ℝ) : ℂ))
    (fun _ ↦ Complex.measurable_ofReal.comp hm)
    (fun _ ↦ by
      rw [henorm, ← lintegral_fibreDensity (e := e) hr (measurable_ofReal_prod_gaussianPDFReal t),
        lintegral_fibreDensity_heat hr ht]
      exact ENNReal.one_ne_top)
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) fun _ c ↦
      (congrArg (fun g ↦ fibreDensity e r k g c) henorm).trans_le (fibreDensity_heat_le hr ht c)
  have hker (c : Configuration e r k) : cfibreDensity e r k
      (fun x ↦ ((∏ b, ProbabilityTheory.gaussianPDFReal 0 t (x b) : ℝ) : ℂ)) c =
        (heatFibre e r k t c : ℂ) := by
    have h1 : (fun x : CubicalCell X ι k → ℝ ↦
        ((∏ b, ProbabilityTheory.gaussianPDFReal 0 t (x b) : ℝ) : ℂ)) =
        fun x ↦ (((ENNReal.ofReal (∏ b, ProbabilityTheory.gaussianPDFReal 0 t (x b))).toReal :
          ℝ) : ℂ) :=
      funext fun x ↦ by rw [ENNReal.toReal_ofReal (hpos x)]
    rw [h1, cfibreDensity_ofReal_toReal hr.ne' (fun x ↦ ENNReal.ofReal_ne_top) c
      (ne_top_of_le_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
        (fibreDensity_heat_le hr ht c))]
    rfl
  rw [weakIntegral_smul_sliceTranslation_eq]
  intro f
  filter_upwards [hK f] with y hy
  rw [hy]
  simp only [hker]


/-! ### The gauge projection -/

variable (e r k I) in
/-- **The gauge unitary** `U_G(a) = u(a) τ_{-[d a, 0]}` of [LP1, eq:slab-electric-operators] on the
slice space `L²(G × I)` of degree `k + 1`: the translation by minus the coboundary of the real
gauge parameter `a`, followed on the mode `i` by the character `e^{2πi⟨ζ_i, a⟩/r}` of its integer
charge `ζ_i` (`gaugeCharacter`). -/
def sliceGaugeUnitary [Fintype I] [DecidableEq I] (hr : 0 < r) (ζ : I → CubicalCell X ι k → ℤ)
    (a : CubicalCell X ι k → ℝ) :
    Lp ℂ 2 (sliceMeasure e r (k + 1) I) →L[ℂ] Lp ℂ 2 (sliceMeasure e r (k + 1) I) :=
  Lp.fibreMatrix (Matrix.diagonal fun i ↦ gaugeCharacter r (ζ i) a) ∘L
    (sliceTranslation I hr (-realShift e r (k + 1) (coboundary e k a)) :
      Lp ℂ 2 (sliceMeasure e r (k + 1) I) →L[ℂ] Lp ℂ 2 (sliceMeasure e r (k + 1) I))

/-- **The gauge unitaries form a representation**: `U_G(a + b) = U_G(a) U_G(b)`. -/
theorem sliceGaugeUnitary_add [Fintype I] [DecidableEq I] (hr : 0 < r)
    (ζ : I → CubicalCell X ι k → ℤ) (a b : CubicalCell X ι k → ℝ) :
    sliceGaugeUnitary e r k I hr ζ (a + b) =
      sliceGaugeUnitary e r k I hr ζ a ∘L sliceGaugeUnitary e r k I hr ζ b := by
  have hs : -realShift e r (k + 1) (coboundary e k (a + b)) =
      -realShift e r (k + 1) (coboundary e k a) + -realShift e r (k + 1) (coboundary e k b) := by
    rw [map_add, map_add]
    abel
  refine Eq.trans ?_ (fibreMatrix_diagonal_sliceTranslation_comp hr _ _ _ _).symm
  simp only [sliceGaugeUnitary, gaugeCharacter_add, hs]

theorem sliceGaugeUnitary_zero [Fintype I] [DecidableEq I] (hr : 0 < r)
    (ζ : I → CubicalCell X ι k → ℤ) : sliceGaugeUnitary e r k I hr ζ 0 = 1 := by
  have h0 : (fun i ↦ gaugeCharacter r (ζ i) (0 : CubicalCell X ι k → ℝ)) = fun _ ↦ 1 :=
    funext fun i ↦ by simp [gaugeCharacter]
  simp only [sliceGaugeUnitary, h0, map_zero, neg_zero, sliceTranslation_zero,
    Matrix.diagonal_one, Lp.fibreMatrix_one, OneMemClass.coe_one]
  rfl

/-- **The adjoint of a gauge unitary**: `U_G(a)† = U_G(-a)`. -/
theorem adjoint_sliceGaugeUnitary [Fintype I] [DecidableEq I] (hr : 0 < r)
    (ζ : I → CubicalCell X ι k → ℤ) (a : CubicalCell X ι k → ℝ) :
    ContinuousLinearMap.adjoint (sliceGaugeUnitary e r k I hr ζ a) =
      sliceGaugeUnitary e r k I hr ζ (-a) := by
  have hw : (Matrix.diagonal fun i ↦ gaugeCharacter r (ζ i) a).conjTranspose =
      Matrix.diagonal fun i ↦ gaugeCharacter r (ζ i) (-a) := by
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    rw [gaugeCharacter_neg]
    rfl
  have hs : - -realShift e r (k + 1) (coboundary e k a) =
      -realShift e r (k + 1) (coboundary e k (-a)) := by
    rw [map_neg, map_neg]
  refine (ContinuousLinearMap.adjoint_comp _ _).trans ?_
  refine (congrArg₂ (· ∘L ·) (adjoint_sliceTranslation hr _) (Lp.adjoint_fibreMatrix _)).trans ?_
  refine (sliceTranslation_comp_fibreMatrix hr _ _).trans ?_
  simp only [sliceGaugeUnitary, hw, hs]

/-- **The gauge unitaries are unitary.** -/
theorem sliceGaugeUnitary_mem_unitary [Fintype I] [DecidableEq I] (hr : 0 < r)
    (ζ : I → CubicalCell X ι k → ℤ) (a : CubicalCell X ι k → ℝ) :
    sliceGaugeUnitary e r k I hr ζ a ∈
      unitary (Lp ℂ 2 (sliceMeasure e r (k + 1) I) →L[ℂ] Lp ℂ 2 (sliceMeasure e r (k + 1) I)) := by
  have h1 : sliceGaugeUnitary e r k I hr ζ (-a) ∘L sliceGaugeUnitary e r k I hr ζ a = 1 := by
    simp only [← sliceGaugeUnitary_add, neg_add_cancel, sliceGaugeUnitary_zero]
  have h2 : sliceGaugeUnitary e r k I hr ζ a ∘L sliceGaugeUnitary e r k I hr ζ (-a) = 1 := by
    simp only [← sliceGaugeUnitary_add, add_neg_cancel, sliceGaugeUnitary_zero]
  rw [ContinuousLinearMap.mem_unitary_iff_adjoint, adjoint_sliceGaugeUnitary]
  exact ⟨h1, h2⟩

variable (e r k I) in
/-- **The gauge representation** `a ↦ U_G(a)` of the real gauge parameters on the slice space. -/
def sliceGaugeRepresentation [Fintype I] [DecidableEq I] (hr : 0 < r)
    (ζ : I → CubicalCell X ι k → ℤ) :
    Representation ℂ (Multiplicative (CubicalCell X ι k → ℝ))
      (Lp ℂ 2 (sliceMeasure e r (k + 1) I)) where
  toFun a := (sliceGaugeUnitary e r k I hr ζ a.toAdd :
    Lp ℂ 2 (sliceMeasure e r (k + 1) I) →ₗ[ℂ] Lp ℂ 2 (sliceMeasure e r (k + 1) I))
  map_one' := by
    rw [toAdd_one, sliceGaugeUnitary_zero]
    rfl
  map_mul' a b := by
    rw [toAdd_mul, sliceGaugeUnitary_add]
    rfl

theorem sliceGaugeRepresentation_apply [Fintype I] [DecidableEq I] (hr : 0 < r)
    (ζ : I → CubicalCell X ι k → ℤ) (a : Multiplicative (CubicalCell X ι k → ℝ))
    (Φ : Lp ℂ 2 (sliceMeasure e r (k + 1) I)) :
    sliceGaugeRepresentation e r k I hr ζ a Φ = sliceGaugeUnitary e r k I hr ζ a.toAdd Φ :=
  rfl

/-- **The gauge unitaries are `r`-periodic** in each gauge parameter. -/
theorem sliceGaugeUnitary_add_single [Fintype I] [DecidableEq I]
    [DecidableEq (CubicalCell X ι k)] (hr : 0 < r) (ζ : I → CubicalCell X ι k → ℤ)
    (a : CubicalCell X ι k → ℝ) (v : CubicalCell X ι k) :
    sliceGaugeUnitary e r k I hr ζ (a + Pi.single v r) = sliceGaugeUnitary e r k I hr ζ a := by
  simp only [sliceGaugeUnitary, gaugeCharacter_add_single hr.ne', realShift_coboundary_add_single]

variable (e r k I) in
/-- **The gauge projection** `P_G = r^{-v} ∫_{[0, r)^{k-cells}} U_G(a) da` of
[LP1, eq:slab-electric-operators] on the slice space `L²(G × I)` of degree `k + 1`, `v` the
number of `k`-cells: the gauge unitary `U_G(a) = u(a) τ_{-[d a, 0]}` translates by the coboundary
of the real gauge parameter `a` and acts on the mode `i` by the character `e^{2πi⟨ζ_i, a⟩/r}` of
its integer charge `ζ_i` (`gaugeCharacter`), `U_G(a) = sliceGaugeUnitary ζ a`. It is the
orthogonal projection onto the invariant vectors of the gauge representation
(`sliceGaugeProjection_eq_starProjection`, [LP1, §5.1]). -/
def sliceGaugeProjection [Fintype I] [DecidableEq I] (hr : 0 < r)
    (ζ : I → CubicalCell X ι k → ℤ) :
    Lp ℂ 2 (sliceMeasure e r (k + 1) I) →L[ℂ] Lp ℂ 2 (sliceMeasure e r (k + 1) I) :=
  ContinuousLinearMap.weakIntegral
    (volume.restrict (univ.pi fun _ : CubicalCell X ι k ↦ Ico (0 : ℝ) r)) fun a ↦
      Lp.fibreMatrix (Matrix.diagonal fun i ↦
          (((r ^ Fintype.card (CubicalCell X ι k))⁻¹ : ℝ) : ℂ) * gaugeCharacter r (ζ i) a) ∘L
        (sliceTranslation I hr (-realShift e r (k + 1) (coboundary e k a)) :
          Lp ℂ 2 (sliceMeasure e r (k + 1) I) →L[ℂ] Lp ℂ 2 (sliceMeasure e r (k + 1) I))

omit [AddCommGroup X] [LinearOrder ι] in
/-- The box of gauge parameters has finite measure. -/
theorem isFiniteMeasure_restrict_box (hr : 0 < r) :
    IsFiniteMeasure (volume.restrict (univ.pi fun _ : CubicalCell X ι k ↦ Ico (0 : ℝ) r)) :=
  isFiniteMeasure_restrict.2 (by rw [volume_box hr]; exact ENNReal.ofReal_ne_top)

omit [AddCommGroup X] [LinearOrder ι] in
/-- The weights `r^{-v} e^{2πi⟨ζ, a⟩/r}` of the gauge projection are integrable on the box. -/
theorem integrable_inv_mul_gaugeCharacter (hr : 0 < r) (ζ : CubicalCell X ι k → ℤ) :
    Integrable (fun a ↦ (((r ^ Fintype.card (CubicalCell X ι k))⁻¹ : ℝ) : ℂ) *
      gaugeCharacter r ζ a)
      (volume.restrict (univ.pi fun _ : CubicalCell X ι k ↦ Ico (0 : ℝ) r)) := by
  have := isFiniteMeasure_restrict_box (X := X) (ι := ι) (k := k) hr
  exact (integrable_const _).mul_bdd (measurable_gaugeCharacter ζ).aestronglyMeasurable
    (ae_of_all _ fun a ↦ le_of_eq (by rw [gaugeCharacter, Complex.norm_exp_ofReal_mul_I]))

omit [Fintype X] in
theorem measurable_neg_realShift_coboundary [Finite X] (hr : 0 < r) :
    Measurable fun a : CubicalCell X ι k → ℝ ↦ -realShift e r (k + 1) (coboundary e k a) :=
  have := Fintype.ofFinite X
  have := measurableNeg_configuration (e := e) (k := k + 1) hr
  (measurable_realShift.comp
    (coboundaryₗ ℝ (R := ℝ) e k).continuous_of_finiteDimensional.measurable).neg

/-! ### The gauge projection is the orthogonal projection onto the invariant vectors -/

/-- The matrix coefficients of the gauge unitaries are measurable in the gauge parameters. -/
theorem stronglyMeasurable_inner_sliceGaugeUnitary [Fintype I] [DecidableEq I] (hr : 0 < r)
    (ζ : I → CubicalCell X ι k → ℤ) (φ ψ : Lp ℂ 2 (sliceMeasure e r (k + 1) I)) :
    StronglyMeasurable fun a ↦ ⟪φ, sliceGaugeUnitary e r k I hr ζ a ψ⟫_ℂ := by
  simp only [sliceGaugeUnitary, Lp.inner_fibreMatrix_diagonal_comp]
  exact (Finset.measurable_fun_sum _ fun i _ ↦ (measurable_gaugeCharacter (ζ i)).mul
    ((stronglyMeasurable_inner_sliceTranslation hr _ ψ).measurable.comp
      (measurable_neg_realShift_coboundary hr))).stronglyMeasurable

/-- **The matrix coefficients of the gauge projection** are the box averages of those of the gauge
unitaries: `⟪φ, P_G ψ⟫ = r^{-v} ∫_{[0, r)^{k-cells}} ⟪φ, U_G(a) ψ⟫ da`. -/
theorem inner_sliceGaugeProjection [Fintype I] [DecidableEq I] (hr : 0 < r)
    (ζ : I → CubicalCell X ι k → ℤ) (φ ψ : Lp ℂ 2 (sliceMeasure e r (k + 1) I)) :
    ⟪φ, sliceGaugeProjection e r k I hr ζ ψ⟫_ℂ =
      (((r ^ Fintype.card (CubicalCell X ι k))⁻¹ : ℝ) : ℂ) *
        ∫ a in univ.pi fun _ : CubicalCell X ι k ↦ Ico (0 : ℝ) r,
          ⟪φ, sliceGaugeUnitary e r k I hr ζ a ψ⟫_ℂ := by
  have := isFiniteMeasure_restrict_box (X := X) (ι := ι) (k := k) hr
  have hA := weakIntegrable_fibreMatrix_diagonal_sliceTranslation (I := I)
    (μ := volume.restrict (univ.pi fun _ : CubicalCell X ι k ↦ Ico (0 : ℝ) r)) hr
    (measurable_neg_realShift_coboundary (e := e) hr) fun i ↦
      integrable_inv_mul_gaugeCharacter hr (ζ i)
  refine (ContinuousLinearMap.inner_weakIntegral hA φ ψ).trans ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun a ↦ ?_)
  simp only [sliceGaugeUnitary, Lp.inner_fibreMatrix_diagonal_comp, Finset.mul_sum, mul_assoc]

/-- **The gauge projection fixes the invariant vectors**: `U_G(a) Φ = Φ` for all `a` gives
`P_G Φ = Φ`. -/
theorem sliceGaugeProjection_apply_eq_self [Fintype I] [DecidableEq I] (hr : 0 < r)
    (ζ : I → CubicalCell X ι k → ℤ) {Φ : Lp ℂ 2 (sliceMeasure e r (k + 1) I)}
    (h : ∀ a, sliceGaugeUnitary e r k I hr ζ a Φ = Φ) :
    sliceGaugeProjection e r k I hr ζ Φ = Φ := by
  refine ext_inner_left ℂ fun φ ↦ ?_
  rw [inner_sliceGaugeProjection]
  simp only [h]
  rw [setIntegral_const, volume_real_box hr, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
    inv_mul_cancel₀ (pow_pos hr _).ne', Complex.ofReal_one, one_mul]

/-- **The range of the gauge projection is invariant**: `U_G(b) P_G = P_G` (the box average is
invariant under translations of the gauge parameters, the unitaries being `r`-periodic). -/
theorem sliceGaugeUnitary_sliceGaugeProjection [Fintype I] [DecidableEq I] (hr : 0 < r)
    (ζ : I → CubicalCell X ι k → ℤ) (b : CubicalCell X ι k → ℝ)
    (Ψ : Lp ℂ 2 (sliceMeasure e r (k + 1) I)) :
    sliceGaugeUnitary e r k I hr ζ b (sliceGaugeProjection e r k I hr ζ Ψ) =
      sliceGaugeProjection e r k I hr ζ Ψ := by
  let : DecidableEq (CubicalCell X ι k) := Classical.decEq _
  refine ext_inner_left ℂ fun φ ↦ ?_
  have h1 (a : CubicalCell X ι k → ℝ) :
      ⟪ContinuousLinearMap.adjoint (sliceGaugeUnitary e r k I hr ζ b) φ,
        sliceGaugeUnitary e r k I hr ζ a Ψ⟫_ℂ =
        ⟪φ, sliceGaugeUnitary e r k I hr ζ (a + b) Ψ⟫_ℂ :=
    (ContinuousLinearMap.adjoint_inner_left _ _ _).trans (congrArg (fun T ↦ ⟪φ, T Ψ⟫_ℂ)
      ((sliceGaugeUnitary_add hr ζ b a).symm.trans
        (congrArg (sliceGaugeUnitary e r k I hr ζ) (add_comm b a))))
  have h2 : ∫ a in univ.pi fun _ : CubicalCell X ι k ↦ Ico (0 : ℝ) r,
      ⟪ContinuousLinearMap.adjoint (sliceGaugeUnitary e r k I hr ζ b) φ,
        sliceGaugeUnitary e r k I hr ζ a Ψ⟫_ℂ =
      ∫ a in univ.pi fun _ : CubicalCell X ι k ↦ Ico (0 : ℝ) r,
        ⟪φ, sliceGaugeUnitary e r k I hr ζ a Ψ⟫_ℂ := by
    simp only [h1]
    exact integral_box_comp_add_of_periodic hr (fun a v ↦ by rw [sliceGaugeUnitary_add_single])
      (stronglyMeasurable_inner_sliceGaugeUnitary hr ζ φ Ψ) b
  exact (ContinuousLinearMap.adjoint_inner_left _ _ _).symm.trans
    ((inner_sliceGaugeProjection hr ζ _ Ψ).trans
      ((congrArg (_ * ·) h2).trans (inner_sliceGaugeProjection hr ζ φ Ψ).symm))

/-- **The gauge projection is idempotent**: `P_G² = P_G`. -/
theorem isIdempotentElem_sliceGaugeProjection [Fintype I] [DecidableEq I] (hr : 0 < r)
    (ζ : I → CubicalCell X ι k → ℤ) : IsIdempotentElem (sliceGaugeProjection e r k I hr ζ) :=
  ContinuousLinearMap.ext fun Ψ ↦ sliceGaugeProjection_apply_eq_self hr ζ fun a ↦
    sliceGaugeUnitary_sliceGaugeProjection hr ζ a Ψ

/-- **The gauge projection is self-adjoint**: `P_G† = P_G` (the box average is invariant under
`a ↦ -a`, and `U_G(a)† = U_G(-a)`). -/
theorem adjoint_sliceGaugeProjection [Fintype I] [DecidableEq I] (hr : 0 < r)
    (ζ : I → CubicalCell X ι k → ℤ) :
    ContinuousLinearMap.adjoint (sliceGaugeProjection e r k I hr ζ) =
      sliceGaugeProjection e r k I hr ζ := by
  let : DecidableEq (CubicalCell X ι k) := Classical.decEq _
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y ↦ ?_).symm
  rw [← inner_conj_symm, inner_sliceGaugeProjection hr ζ y x, inner_sliceGaugeProjection hr ζ x y,
    map_mul,
    Complex.conj_ofReal, ← integral_conj]
  congr 1
  have h1 (a : CubicalCell X ι k → ℝ) :
      conj ⟪y, sliceGaugeUnitary e r k I hr ζ a x⟫_ℂ =
        ⟪x, sliceGaugeUnitary e r k I hr ζ (-a) y⟫_ℂ := by
    rw [inner_conj_symm, ← adjoint_sliceGaugeUnitary, ContinuousLinearMap.adjoint_inner_right]
  simp only [h1]
  exact integral_box_comp_neg_of_periodic hr (fun a v ↦ by rw [sliceGaugeUnitary_add_single])
    (stronglyMeasurable_inner_sliceGaugeUnitary hr ζ x y)

/-- **The gauge projection is a star projection** (self-adjoint idempotent). -/
theorem isStarProjection_sliceGaugeProjection [Fintype I] [DecidableEq I] (hr : 0 < r)
    (ζ : I → CubicalCell X ι k → ℤ) : IsStarProjection (sliceGaugeProjection e r k I hr ζ) :=
  ⟨isIdempotentElem_sliceGaugeProjection hr ζ, ContinuousLinearMap.isSelfAdjoint_iff'.2
    (adjoint_sliceGaugeProjection hr ζ)⟩

/-- **The range of the gauge projection is the space of gauge-invariant vectors** of the gauge
representation. -/
theorem range_sliceGaugeProjection [Fintype I] [DecidableEq I] (hr : 0 < r)
    (ζ : I → CubicalCell X ι k → ℤ) :
    (sliceGaugeProjection e r k I hr ζ).range =
      (sliceGaugeRepresentation e r k I hr ζ).invariants := by
  ext Φ
  rw [Representation.mem_invariants, LinearMap.mem_range]
  constructor
  · rintro ⟨Ψ, rfl⟩ a
    exact sliceGaugeUnitary_sliceGaugeProjection hr ζ a.toAdd Ψ
  · intro h
    exact ⟨Φ, sliceGaugeProjection_apply_eq_self hr ζ fun a ↦ h (Multiplicative.ofAdd a)⟩

/-- **The gauge projection is the orthogonal projection onto the gauge-invariant vectors**
([LP1, §5.1]). -/
theorem sliceGaugeProjection_eq_starProjection [Fintype I] [DecidableEq I] (hr : 0 < r)
    (ζ : I → CubicalCell X ι k → ℤ) :
    ∃ _ : (sliceGaugeRepresentation e r k I hr ζ).invariants.HasOrthogonalProjection,
      sliceGaugeProjection e r k I hr ζ =
        (sliceGaugeRepresentation e r k I hr ζ).invariants.starProjection := by
  rw [← range_sliceGaugeProjection]
  exact isStarProjection_iff_eq_starProjection_range.1 (isStarProjection_sliceGaugeProjection hr ζ)

/-! ### Translation integrals after the gauge projection -/

/-- **A translation integral after the gauge projection is a translation integral over the
cochains and the gauge parameters**: `(∫ h(u) τ_{[u]} du) P_G =
∫∫ (1 ⊗ diag (h(u) r^{-v} e^{2πi⟨ζ_i, a⟩/r})) τ_{[u] - [d a]} du da`. -/
theorem weakIntegral_smul_sliceTranslation_comp_sliceGaugeProjection_eq [Fintype I]
    [DecidableEq I] (hr : 0 < r) (ζ : I → CubicalCell X ι k → ℤ)
    {h : (CubicalCell X ι (k + 1) → ℝ) → ℂ} (hh : Integrable h) :
    ContinuousLinearMap.weakIntegral volume (fun u ↦ h u •
        (sliceTranslation I hr (realShift e r (k + 1) u) :
          Lp ℂ 2 (sliceMeasure e r (k + 1) I) →L[ℂ] Lp ℂ 2 (sliceMeasure e r (k + 1) I))) ∘L
      sliceGaugeProjection e r k I hr ζ =
      ContinuousLinearMap.weakIntegral ((volume : Measure (CubicalCell X ι (k + 1) → ℝ)).prod
        (volume.restrict (univ.pi fun _ : CubicalCell X ι k ↦ Ico (0 : ℝ) r))) fun ω ↦
        Lp.fibreMatrix (Matrix.diagonal fun i ↦ h ω.1 *
          ((((r ^ Fintype.card (CubicalCell X ι k))⁻¹ : ℝ) : ℂ) * gaugeCharacter r (ζ i) ω.2)) ∘L
          (sliceTranslation I hr (realShift e r (k + 1) ω.1 +
            -realShift e r (k + 1) (coboundary e k ω.2)) :
              Lp ℂ 2 (sliceMeasure e r (k + 1) I) →L[ℂ] Lp ℂ 2 (sliceMeasure e r (k + 1) I)) := by
  have := isFiniteMeasure_restrict_box (X := X) (ι := ι) (k := k) hr
  refine (congrArg (fun T ↦ T ∘L sliceGaugeProjection e r k I hr ζ)
    (weakIntegral_smul_sliceTranslation_eq hr _ h)).trans ?_
  exact weakIntegral_fibreMatrix_diagonal_sliceTranslation_comp hr measurable_realShift
    (measurable_neg_realShift_coboundary hr) (fun _ ↦ hh)
    fun i ↦ integrable_inv_mul_gaugeCharacter hr (ζ i)

/-- **The translation integral over the cochains and the gauge parameters is a convolution**:
its mode densities are `y ↦ ∫ h^♯(y + [d a]) r^{-v} e^{2πi⟨ζ_i, a⟩/r} da`. -/
theorem weakIntegral_fibreMatrix_diagonal_sliceTranslation_gauge [Fintype I] [DecidableEq I]
    (hr : 0 < r) (ζ : I → CubicalCell X ι k → ℤ) {h : (CubicalCell X ι (k + 1) → ℝ) → ℂ}
    (hh : Measurable h) (hint : ∫⁻ x, ‖h x‖ₑ ≠ ∞)
    (hfin : ∀ c, fibreDensity e r (k + 1) (fun x ↦ ‖h x‖ₑ) c ≠ ∞) :
    ContinuousLinearMap.weakIntegral ((volume : Measure (CubicalCell X ι (k + 1) → ℝ)).prod
        (volume.restrict (univ.pi fun _ : CubicalCell X ι k ↦ Ico (0 : ℝ) r))) (fun ω ↦
        Lp.fibreMatrix (Matrix.diagonal fun i ↦ h ω.1 *
          ((((r ^ Fintype.card (CubicalCell X ι k))⁻¹ : ℝ) : ℂ) * gaugeCharacter r (ζ i) ω.2)) ∘L
          (sliceTranslation I hr (realShift e r (k + 1) ω.1 +
            -realShift e r (k + 1) (coboundary e k ω.2)) :
              Lp ℂ 2 (sliceMeasure e r (k + 1) I) →L[ℂ] Lp ℂ 2 (sliceMeasure e r (k + 1) I))) =
      sliceConvolution e r (k + 1) I fun i z ↦
        ∫ a in univ.pi fun _ : CubicalCell X ι k ↦ Ico (0 : ℝ) r,
          cfibreDensity e r (k + 1) h (-z - -realShift e r (k + 1) (coboundary e k a)) *
            ((((r ^ Fintype.card (CubicalCell X ι k))⁻¹ : ℝ) : ℂ) * gaugeCharacter r (ζ i) a) := by
  have := measurableAdd₂_configuration (e := e) (k := k + 1) hr
  have := isFiniteMeasure_restrict_box (X := X) (ι := ι) (k := k) hr
  have hhi : Integrable h := ⟨hh.aestronglyMeasurable, hint.lt_top⟩
  have hH := integrable_cfibreDensity hr hh hint hfin
  exact weakIntegral_fibreMatrix_diagonal_sliceTranslation_of_density hr
    ((measurable_realShift.comp measurable_fst).add
      ((measurable_neg_realShift_coboundary hr).comp measurable_snd))
    (fun i ↦ hhi.mul_prod (integrable_inv_mul_gaugeCharacter hr (ζ i)))
    (fun i ↦ integrable_integral_mul_sub hr (measurable_neg_realShift_coboundary hr)
      (integrable_inv_mul_gaugeCharacter hr (ζ i)) hH)
    fun i _ _ hF hFC ↦ integral_mul_integral_mul_sub hr measurable_realShift
      (measurable_neg_realShift_coboundary hr) hhi (integrable_inv_mul_gaugeCharacter hr (ζ i)) hH
      (fun _ _ hF' hFC' ↦ integral_mul_cfibreDensity hr hF' hFC' hh hint hfin) hF hFC

/-- **A translation integral after the gauge projection is the convolution with the gauge
average** ([LP1, eq:slab-electric-operators]): for `h` integrable with `‖h‖^♯` finite,
`(∫ h(u) τ_{[u]} du) P_G` is the slice convolution with the gauge averages
`gaugeAverage ζ_i (h^♯(-·))` of the mode charges. -/
theorem weakIntegral_smul_sliceTranslation_comp_sliceGaugeProjection [Fintype I] [DecidableEq I]
    (hr : 0 < r) (ζ : I → CubicalCell X ι k → ℤ) {h : (CubicalCell X ι (k + 1) → ℝ) → ℂ}
    (hh : Measurable h) (hint : ∫⁻ x, ‖h x‖ₑ ≠ ∞)
    (hfin : ∀ c, fibreDensity e r (k + 1) (fun x ↦ ‖h x‖ₑ) c ≠ ∞) :
    ContinuousLinearMap.weakIntegral volume (fun u ↦ h u •
        (sliceTranslation I hr (realShift e r (k + 1) u) :
          Lp ℂ 2 (sliceMeasure e r (k + 1) I) →L[ℂ] Lp ℂ 2 (sliceMeasure e r (k + 1) I))) ∘L
      sliceGaugeProjection e r k I hr ζ =
      sliceConvolution e r (k + 1) I fun i ↦
        gaugeAverage e r k (ζ i) fun x ↦ cfibreDensity e r (k + 1) h (-x) := by
  refine (weakIntegral_smul_sliceTranslation_comp_sliceGaugeProjection_eq hr ζ
    ⟨hh.aestronglyMeasurable, hint.lt_top⟩).trans
      ((weakIntegral_fibreMatrix_diagonal_sliceTranslation_gauge hr ζ hh hint hfin).trans ?_)
  refine congrArg (sliceConvolution e r (k + 1) I) ?_
  funext i z
  rw [gaugeAverage, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun a ↦ ?_)
  dsimp only
  rw [show -z - -realShift e r (k + 1) (coboundary e k a) =
    -(z - realShift e r (k + 1) (coboundary e k a)) by abel]
  ring

/-- **The gauge-averaged periodised density is integrable**: for `h` measurable and integrable
with finite fibre densities, `gaugeAverage ζ (h^♯(-·)) ∈ L¹`. -/
theorem integrable_gaugeAverage_cfibreDensity (hr : 0 < r) (ζ : CubicalCell X ι k → ℤ)
    {h : (CubicalCell X ι (k + 1) → ℝ) → ℂ} (hh : Measurable h) (hint : ∫⁻ x, ‖h x‖ₑ ≠ ∞)
    (hfin : ∀ c, fibreDensity e r (k + 1) (fun x ↦ ‖h x‖ₑ) c ≠ ∞) :
    Integrable (gaugeAverage e r k ζ fun x ↦ cfibreDensity e r (k + 1) h (-x)) := by
  have := measurableNeg_configuration (e := e) (k := k + 1) hr
  have := isNegInvariant_volume (e := e) (k := k + 1) hr
  have hfm : Measurable fun x : Configuration e r (k + 1) ↦ cfibreDensity e r (k + 1) h (-x) :=
    (measurable_cfibreDensity hr.ne' hh hfin).comp measurable_neg
  have hf1 : ∫⁻ x, ‖cfibreDensity e r (k + 1) h (-x)‖ₑ ≠ ∞ := by
    rw [lintegral_neg_eq_self (fun x ↦ ‖cfibreDensity e r (k + 1) h x‖ₑ)]
    exact ne_top_of_le_ne_top hint ((lintegral_mono fun c ↦ enorm_cfibreDensity_le hr.ne' h c
      ).trans_eq (lintegral_fibreDensity hr hh.enorm))
  exact ⟨(measurable_gaugeAverage hr ζ hfm).aestronglyMeasurable,
    (ne_top_of_le_ne_top hf1 (lintegral_enorm_gaugeAverage_le hr ζ hfm)).lt_top⟩

/-- **The gauge-averaged periodised density is square integrable** when the fibre densities of
`‖h‖` are bounded. -/
theorem memLp_gaugeAverage_cfibreDensity (hr : 0 < r) (ζ : CubicalCell X ι k → ℤ)
    {h : (CubicalCell X ι (k + 1) → ℝ) → ℂ} (hh : Measurable h) (hint : ∫⁻ x, ‖h x‖ₑ ≠ ∞)
    {M : ℝ≥0∞} (hM : M ≠ ∞) (hfd : ∀ c, fibreDensity e r (k + 1) (fun x ↦ ‖h x‖ₑ) c ≤ M) :
    MemLp (gaugeAverage e r k ζ fun x ↦ cfibreDensity e r (k + 1) h (-x)) 2 := by
  have := measurableNeg_configuration (e := e) (k := k + 1) hr
  have hfin (c : Configuration e r (k + 1)) :
      fibreDensity e r (k + 1) (fun x ↦ ‖h x‖ₑ) c ≠ ∞ := ne_top_of_le_ne_top hM (hfd c)
  exact memLp_two_of_enorm_le hr (measurable_gaugeAverage hr ζ
    ((measurable_cfibreDensity hr.ne' hh hfin).comp measurable_neg)) hM
    (enorm_gaugeAverage_le hr ζ fun x ↦ (enorm_cfibreDensity_le hr.ne' h (-x)).trans (hfd (-x)))
    (integrable_gaugeAverage_cfibreDensity hr ζ hh hint hfin).hasFiniteIntegral.ne

/-- **The kernel of a translation integral after the gauge projection**: for `h` integrable with
`‖h‖^♯ ≤ M`, `(∫ h(u) τ_{[u]} du) P_G` has the kernel
`((c, i), (c', j)) ↦ [i = j] gaugeAverage ζ_i (h^♯(-·)) (c - c')`. -/
theorem hasL2Kernel_weakIntegral_smul_sliceTranslation_comp_sliceGaugeProjection [Fintype I]
    [DecidableEq I] (hr : 0 < r) (ζ : I → CubicalCell X ι k → ℤ)
    {h : (CubicalCell X ι (k + 1) → ℝ) → ℂ} (hh : Measurable h) (hint : ∫⁻ x, ‖h x‖ₑ ≠ ∞)
    {M : ℝ≥0∞} (hM : M ≠ ∞) (hfd : ∀ c, fibreDensity e r (k + 1) (fun x ↦ ‖h x‖ₑ) c ≤ M) :
    HasL2Kernel (ContinuousLinearMap.weakIntegral volume (fun u ↦ h u •
        (sliceTranslation I hr (realShift e r (k + 1) u) :
          Lp ℂ 2 (sliceMeasure e r (k + 1) I) →L[ℂ] Lp ℂ 2 (sliceMeasure e r (k + 1) I))) ∘L
      sliceGaugeProjection e r k I hr ζ)
      fun q ↦ if q.1.2 = q.2.2 then
        gaugeAverage e r k (ζ q.1.2) (fun x ↦ cfibreDensity e r (k + 1) h (-x)) (q.1.1 - q.2.1)
      else 0 := by
  have hfin (c : Configuration e r (k + 1)) :
      fibreDensity e r (k + 1) (fun x ↦ ‖h x‖ₑ) c ≠ ∞ := ne_top_of_le_ne_top hM (hfd c)
  exact HasL2Kernel.congr_op
    (weakIntegral_smul_sliceTranslation_comp_sliceGaugeProjection hr ζ hh hint hfin).symm
    (hasL2Kernel_sliceConvolution hr
      (fun i ↦ integrable_gaugeAverage_cfibreDensity hr (ζ i) hh hint hfin)
      fun i ↦ memLp_gaugeAverage_cfibreDensity hr (ζ i) hh hint hM hfd)

/-- **The half electric kernel is the kernel of an operator**:
`(∫ g_{1/2}(u) e^{-i⟨w, u⟩} τ_{[u]} du) P_G` has the kernel `[i = j] κ_{ζ_i, w}(c - c')` of `sliceX`
(`halfKernel`, `halfKernelMul`). For `w = 0`
the translation integral is the heat operator `e^{-|E|²/4}` (`hasL2Kernel_weakIntegral_heat`) and
the operator is `r^{-v/2} K^{1/2}`, `K^{1/2} = r^{v/2} e^{-|E|²/4} P_G` of
[LP1, eq:slab-electric-square-root]. -/
theorem hasL2Kernel_halfKernel [Fintype I] [DecidableEq I] (hr : 0 < r)
    (ζ : I → CubicalCell X ι k → ℤ) (w : CubicalCell X ι (k + 1) → ℝ) :
    HasL2Kernel (ContinuousLinearMap.weakIntegral volume (fun u ↦
        blochGaussian (k + 1) (1 / 2) (-w) u • (sliceTranslation I hr (realShift e r (k + 1) u) :
          Lp ℂ 2 (sliceMeasure e r (k + 1) I) →L[ℂ] Lp ℂ 2 (sliceMeasure e r (k + 1) I))) ∘L
      sliceGaugeProjection e r k I hr ζ)
      fun q ↦ if q.1.2 = q.2.2 then halfKernel e r k (ζ q.1.2) w (q.1.1 - q.2.1) else 0 := by
  have ht : (1 / 2 : ℝ≥0) ≠ 0 := by norm_num
  have hn : (fun x ↦ ‖blochGaussian (k + 1) (1 / 2) (-w) x‖ₑ) =
      fun x ↦ ENNReal.ofReal (∏ b, ProbabilityTheory.gaussianPDFReal 0 (1 / 2) (x b)) :=
    funext fun x ↦ enorm_blochGaussian _ _ x
  have hK := hasL2Kernel_weakIntegral_smul_sliceTranslation_comp_sliceGaugeProjection (I := I) hr
    ζ (measurable_blochGaussian (1 / 2) (-w)) (by
      rw [hn, ← lintegral_fibreDensity (e := e) hr (measurable_ofReal_prod_gaussianPDFReal _),
        lintegral_fibreDensity_heat hr ht]
      exact ENNReal.one_ne_top) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) fun c ↦
      (congrArg (fun g ↦ fibreDensity e r (k + 1) g c) hn).trans_le (fibreDensity_heat_le hr ht c)
  have hf : (fun x ↦ cfibreDensity e r (k + 1) (blochGaussian (k + 1) (1 / 2) (-w)) (-x)) =
      blochFibre e r (k + 1) (1 / 2) w := by
    funext x
    rw [cfibreDensity_neg hr.ne', blochFibre]
    congr 1
    funext y
    simp only [blochGaussian, Pi.neg_apply, ProbabilityTheory.gaussianPDFReal_zero_neg,
      neg_mul_neg]
  refine HasL2Kernel.congr_kernel (funext fun q ↦ ?_) hK
  simp only [halfKernel, hf]

/-- **The slice operator factors through the magnetic multiplier**:
`sliceX = (T_{1/2, w} P_G) M_b`, `T_{1/2, w} = ∫ g_{1/2}(u) e^{-i⟨w, u⟩} τ_{[u]} du`, `P_G` the
gauge projection and `M_b` the multiplication by the magnetic weight. Since
`K^{1/2} = r^{v/2} e^{-|E|²/4} P_G` ([LP1, eq:slab-electric-square-root], `v` the number of
gauge parameters), this is `r^{-v/2} X_b`, `X_b = K^{1/2} M_b` of
[LP1, eq:slab-magnetic-multiplier]. -/
theorem sliceX_eq_comp_fibreMatrixMul [Fintype I] [DecidableEq I] {J : Type*} [MeasurableSpace J]
    [MeasurableSingletonClass J] [Fintype J] (hr : 0 < r)
    (ζ : I → CubicalCell X ι k → ℤ) (w : CubicalCell X ι (k + 1) → ℝ)
    (b : CubicalCell X ι (k + 1 + 1) → ℝ) {N : Configuration e r (k + 1) → Matrix I J ℂ}
    (hN : ∀ i j, Measurable fun c ↦ N c i j) {C : ℝ} (hNC : ∀ c i j, ‖N c i j‖ ≤ C) :
    sliceX e r k ζ w b N = (ContinuousLinearMap.weakIntegral volume (fun u ↦
        blochGaussian (k + 1) (1 / 2) (-w) u • (sliceTranslation I hr (realShift e r (k + 1) u) :
          Lp ℂ 2 (sliceMeasure e r (k + 1) I) →L[ℂ] Lp ℂ 2 (sliceMeasure e r (k + 1) I))) ∘L
      sliceGaugeProjection e r k I hr ζ) ∘L
        Lp.fibreMatrixMul volume (fun c ↦ Matrix.of (magneticWeight e r k b N c))
          (memLp_top_magneticWeight b hN hNC) := by
  have := sigmaFinite_volume_configuration (e := e) (k := k + 1) hr
  obtain ⟨M, hM⟩ := exists_norm_halfKernel_le (e := e) (k := k) hr
  have hκ2 (i : I) : MemLp (halfKernel e r k (ζ i) w) 2 :=
    memLp_two_of_enorm_le hr (measurable_halfKernel hr (ζ i) w) ENNReal.ofReal_ne_top
      (fun c ↦ by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hM (ζ i) w c))
      ((lintegral_enorm_halfKernel_le hr (ζ i) w).trans_lt ENNReal.one_lt_top).ne
  have h1 : HasL2Kernel (sliceX e r k ζ w b N) (halfKernelMul e r k ζ w b N) := by
    rw [sliceX_eq (memLp_halfKernelMul hr ζ w b hN hNC)]
    exact hasL2Kernel_integralOperator _ _
  have h2 := (hasL2Kernel_halfKernel (I := I) hr ζ w).comp_fibreMatrixMul
    (ae_of_all _ fun p ↦ memLp_sliceConvolutionKernel_row hr
      (κ := fun i ↦ halfKernel e r k (ζ i) w) hκ2 p)
    (fun c ↦ Matrix.of (magneticWeight e r k b N c)) (memLp_top_magneticWeight b hN hNC)
  refine h1.unique (HasL2Kernel.congr_kernel (funext fun p ↦ ?_) h2)
  rw [Finset.sum_eq_single p.1.2 (fun l _ hl ↦ by rw [ite_eq_right (Ne.symm hl), zero_mul])
    (by simp), ite_eq_left rfl]
  rfl

end Translation

end AbelianGauge
