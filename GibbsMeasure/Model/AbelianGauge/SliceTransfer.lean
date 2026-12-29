/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.FibreDensity
public import GibbsMeasure.Model.ChamberLawGaussianDomination
public import GibbsMeasure.Mathlib.MeasureTheory.Function.L2Kernel
public import GibbsMeasure.Mathlib.MeasureTheory.Function.LpSpace.ProdCount
public import GibbsMeasure.Mathlib.Probability.Distributions.Gaussian.Convolution

/-!
# Transfer operators on the configurations of a slice

Let `G = Configuration e r (k + 1)` be the configurations of an abelian lattice gauge field on a
finite cell complex in degree `k + 1` (for a time slice of a three-dimensional torus: the
spatial potentials and the magnetic integer fluxes of a two-dimensional torus, `k = 0`). The
group `G` with its translation-invariant measure carries the transfer operators of a
transfer-matrix construction in the time direction, acting on `L²(G × I)` for a finite set `I`
of fermion modes. This file proves that the slice transfer operators are Hilbert–Schmidt, for
every flux sector at once:

* `lintegral_enorm_sub_sq_le`: a function `κ` on `G` with `‖κ‖ ≤ K` and `∫ ‖κ‖ ≤ L` defines a
  translation kernel `κ(c - c')` with `∫ ‖κ(c - c')‖² dc ≤ K L` for every `c'`.
* `memLp_translationKernel_mul`: **the kernel `κ_i(c - c') w(c')_{ij}` is square integrable on
  `(G × I) × (G × J)`** when the matrix multiplier `w` is square integrable. The operator with this
  kernel is then Hilbert–Schmidt (`MeasureTheory.tsum_enorm_apply_sq_ne_top_of_hasL2Kernel`).
* `gaugeAverage`: the average
  `r^{-#k-cells} ∫_{[0, r)^{k-cells}} e^{2πi⟨ζ, a⟩/r} f(c - [d a, 0]) da` of a function on `G`
  over the real gauge transformations with the character of an integer charge `ζ`; it has the
  same supremum bound (`enorm_gaugeAverage_le`) and the same `L¹` bound
  (`lintegral_enorm_gaugeAverage_le`) as `f`.
* `heatFibre`: the fibre density `g_t^♯` of the product heat kernel `∏_b g_t(x_b)`
  (`ProbabilityTheory.gaussianPDFReal 0 t`), with `∫ g_t^♯ = 1` and `g_t^♯ ≤ C^{#cells}`,
  `C = sup_y ∑_j g_t(y + r j)` (`heatFibre_le`, `lintegral_heatFibre`).
* `memLp_halfKernel_mul_magnetic`: **[LP] `eq:slab-shifted-hs`**: for bounded translation
  kernels `κ_i` with `∫ ‖κ_i‖ ≤ 1` — the gauge-averaged half heat kernels
  `gaugeAverage ζ g_{1/2}^♯`, the kernels of `r^{-v/2} K^{1/2}`,
  `K^{1/2} = r^{v/2} e^{-|E|²/4} P_G`, and their Bloch twists — and the magnetic multiplier
  `w(c) = e^{-‖F(c) + b‖²/4} N(c)` with a bounded measurable matrix `N`, the kernel
  `κ_i(c - c') w(c')_{ij}` of `X_b = K^{1/2} M_b` is square integrable, for every real magnetic
  perturbation `b`.

## The flux sectors

[LP] writes the slice Hilbert space as `⊕_{k ∈ ℤ} L²(ℝ^{Σ¹}/Γ_s)` after fixing the magnetic flux
representative `k 𝟙_{σ₀}`; its Hilbert–Schmidt estimate `eq:slab-shifted-hs` then needs the flux
Gaussian `eq:slab-flux-gaussian`.
On `G` all magnetic integer fluxes are kept as part of the configuration (the gauge-fixed space
is the image of `G` under a choice of flux representatives), and the magnetic Gaussian is summed
over all fluxes cell by cell, which is [Q] (2.6) with a shift
(`AbelianGauge.lintegral_exp_neg_sum_sq_fieldStrength_add_lt_top`); `eq:slab-flux-gaussian` is
not needed.

## References

* [LP] *Infinite-lattice reflection positivity for lattice QED in three dimensions* (paper host,
  `LPM1`), §5.1: `eq:slab-electric-operators`, `eq:slab-electric-square-root`,
  `eq:slab-magnetic-multiplier`, `eq:slab-shifted-hs`.
-/

@[expose] public section

open MeasureTheory CubicalCochain Set Real
open scoped ENNReal NNReal

namespace AbelianGauge

variable {X ι : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι] {e : ι → X}
  {r : ℝ} {k : ℕ}

/-! ### Translation kernels -/

instance : SFinite (volume : Measure (Configuration e r k)) := by
  rw [volume_eq]
  infer_instance

/-- **A translation kernel is uniformly square integrable**: if `‖κ‖ ≤ K` and `∫ ‖κ‖ ≤ L`, then
`∫ ‖κ(c - c')‖² dc ≤ K L` for every `c'`. -/
theorem lintegral_enorm_sub_sq_le (hr : 0 < r) {κ : Configuration e r k → ℂ}
    (hκ : Measurable κ) {K L : ℝ≥0∞} (hK : ∀ c, ‖κ c‖ₑ ≤ K) (hL : ∫⁻ c, ‖κ c‖ₑ ≤ L)
    (c' : Configuration e r k) :
    ∫⁻ c, ‖κ (c - c')‖ₑ ^ 2 ≤ K * L := by
  have hmp := measurePreserving_add_right (e := e) (k := k) hr (-c')
  calc ∫⁻ c, ‖κ (c - c')‖ₑ ^ 2 = ∫⁻ c, ‖κ c‖ₑ ^ 2 := by
        simp only [sub_eq_add_neg]
        exact hmp.lintegral_comp (f := fun c ↦ ‖κ c‖ₑ ^ 2) (hκ.enorm.pow_const 2)
    _ ≤ ∫⁻ c, K * ‖κ c‖ₑ := lintegral_mono fun c ↦ by
        rw [sq]
        exact mul_le_mul_left (hK c) _
    _ ≤ K * L := by
        rw [lintegral_const_mul _ hκ.enorm]
        exact mul_le_mul_right hL _

variable {I J : Type*} [MeasurableSpace I] [MeasurableSingletonClass I]
  [MeasurableSpace J] [MeasurableSingletonClass J]

/-- **The kernel `κ_i(c - c') w(c')_{ij}` is square integrable** on `(G × I) × (G × J)`, for
uniformly bounded integrable `κ_i` and square-integrable `w_{ij}`: the operator
`(XΦ)(c, i) = ∑_j ∫ κ_i(c - c') w(c')_{ij} Φ(c', j) dc'` is Hilbert–Schmidt. -/
theorem memLp_translationKernel_mul [Finite I] [Finite J] (hr : 0 < r)
    {κ : I → Configuration e r k → ℂ} (hκ : ∀ i, Measurable (κ i)) {K L : ℝ≥0∞}
    (hK : ∀ i c, ‖κ i c‖ₑ ≤ K)
    (hL : ∀ i, ∫⁻ c, ‖κ i c‖ₑ ≤ L) (hKL : K * L ≠ ∞) {w : Configuration e r k → I → J → ℂ}
    (hw : ∀ i j, Measurable fun c ↦ w c i j) (hw2 : ∀ i j, ∫⁻ c, ‖w c i j‖ₑ ^ 2 ≠ ∞) :
    MemLp (fun p : (Configuration e r k × I) × (Configuration e r k × J) ↦
        κ p.1.2 (p.1.1 - p.2.1) * w p.2.1 p.1.2 p.2.2) 2
      (((volume : Measure (Configuration e r k)).prod Measure.count).prod
        ((volume : Measure (Configuration e r k)).prod Measure.count)) := by
  have := Fintype.ofFinite I
  have := Fintype.ofFinite J
  have hsub := measurable_sub_configuration (e := e) (k := k) hr.ne'
  have hκ2 : Measurable fun q : Configuration e r k × I ↦ κ q.2 q.1 :=
    measurable_from_prod_countable_left fun i ↦ hκ i
  have hw2' : Measurable fun q : Configuration e r k × I × J ↦ w q.1 q.2.1 q.2.2 :=
    measurable_from_prod_countable_left fun ij ↦ hw ij.1 ij.2
  have hmeas : Measurable fun p : (Configuration e r k × I) × (Configuration e r k × J) ↦
      κ p.1.2 (p.1.1 - p.2.1) * w p.2.1 p.1.2 p.2.2 := by
    refine (hκ2.comp ((hsub.comp ((measurable_fst.comp measurable_fst).prodMk
        (measurable_fst.comp measurable_snd))).prodMk
      (measurable_snd.comp measurable_fst))).mul ?_
    exact hw2'.comp ((measurable_fst.comp measurable_snd).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)))
  refine L2Kernel.memLp_two_prod_of_lintegral_le hmeas.aestronglyMeasurable
    (f := fun q ↦ ∑ i, K * L * ‖w q.1 i q.2‖ₑ ^ 2) (fun q ↦ ?_) ?_
  · have hm : Measurable fun y : Configuration e r k × I ↦
        ‖κ (y, q).1.2 ((y, q).1.1 - (y, q).2.1) * w (y, q).2.1 (y, q).1.2 (y, q).2.2‖ₑ ^ 2 :=
      (hmeas.comp (measurable_id.prodMk measurable_const)).enorm.pow_const 2
    rw [MeasureTheory.lintegral_prod_count hm.aemeasurable]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [enorm_mul, mul_pow]
    have hm' : Measurable fun c ↦ ‖κ i (c - q.1)‖ₑ ^ 2 :=
      ((hκ i).comp (hsub.comp (measurable_id.prodMk measurable_const))).enorm.pow_const 2
    rw [lintegral_mul_const _ hm']
    exact mul_le_mul_left (lintegral_enorm_sub_sq_le hr (hκ i) (hK i) (hL i) q.1) _
  · have hm : Measurable fun x : Configuration e r k × J ↦ ∑ i, K * L * ‖w x.1 i x.2‖ₑ ^ 2 :=
      Finset.measurable_sum _ fun i _ ↦ ((hw2'.comp (measurable_fst.prodMk
        (measurable_const.prodMk measurable_snd))).enorm.pow_const 2).const_mul _
    rw [MeasureTheory.lintegral_prod_count hm.aemeasurable]
    refine ENNReal.sum_ne_top.2 fun j _ ↦ ?_
    rw [lintegral_finsetSum _ fun i _ ↦ ((hw i j).enorm.pow_const 2).const_mul _]
    refine ENNReal.sum_ne_top.2 fun i _ ↦ ?_
    rw [lintegral_const_mul _ ((hw i j).enorm.pow_const 2)]
    exact ENNReal.mul_ne_top hKL (hw2 i j)

/-! ### The gauge average -/

theorem enorm_complex_ofReal (x : ℝ) : ‖(x : ℂ)‖ₑ = ENNReal.ofReal |x| := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]

variable (r) in
/-- The character `a ↦ e^{2πi⟨ζ, a⟩/r}` of the real gauge parameters with integer charge `ζ`. -/
noncomputable def gaugeCharacter (ζ : CubicalCell X ι k → ℤ) (a : CubicalCell X ι k → ℝ) : ℂ :=
  Complex.exp ((2 * π * (∑ b, (ζ b : ℝ) * a b) / r : ℝ) * Complex.I)

omit [AddCommGroup X] [LinearOrder ι] in
theorem enorm_gaugeCharacter (ζ : CubicalCell X ι k → ℤ) (a : CubicalCell X ι k → ℝ) :
    ‖gaugeCharacter (X := X) r ζ a‖ₑ = 1 := by
  rw [gaugeCharacter, ← ofReal_norm, Complex.norm_exp_ofReal_mul_I, ENNReal.ofReal_one]

omit [AddCommGroup X] [LinearOrder ι] in
theorem measurable_gaugeCharacter (ζ : CubicalCell X ι k → ℤ) :
    Measurable (gaugeCharacter (X := X) r ζ) := by
  unfold gaugeCharacter
  fun_prop

omit [Fintype X] in
/-- The real gauge transformations act by the real translations of their coboundaries,
measurably in the pair. -/
theorem measurable_sub_realShift_coboundary [Finite X] (hr : r ≠ 0) :
    Measurable fun p : Configuration e r (k + 1) × (CubicalCell X ι k → ℝ) ↦
      p.1 - realShift e r (k + 1) (coboundary e k p.2) :=
  have := Fintype.ofFinite X
  (measurable_sub_configuration hr).comp (measurable_fst.prodMk (measurable_realShift.comp
    ((coboundaryₗ ℝ (R := ℝ) e k).continuous_of_finiteDimensional.measurable.comp
      measurable_snd)))

variable (e r k) in
/-- **The gauge average** of a function on the configurations in degree `k + 1` with the
character of an integer charge `ζ` of the gauge parameters in degree `k`:
`r^{-#k-cells} ∫_{a ∈ [0, r)^{k-cells}} e^{2πi⟨ζ, a⟩/r} f(c - [d a, 0]) da`. For a function of
the slice configurations and the charge of a fermion mode this is the kernel of the gauge
projection `P_G` composed with the convolution by `f` ([LP] `eq:slab-electric-operators`). -/
noncomputable def gaugeAverage (ζ : CubicalCell X ι k → ℤ) (f : Configuration e r (k + 1) → ℂ)
    (c : Configuration e r (k + 1)) : ℂ :=
  ((r ^ Fintype.card (CubicalCell X ι k))⁻¹ : ℝ) *
    ∫ a in univ.pi fun _ : CubicalCell X ι k ↦ Ico (0 : ℝ) r,
      gaugeCharacter r ζ a * f (c - realShift e r (k + 1) (coboundary e k a))

omit [AddCommGroup X] [LinearOrder ι] in
theorem volume_box (hr : 0 < r) :
    volume (univ.pi fun _ : CubicalCell X ι k ↦ Ico (0 : ℝ) r) =
      ENNReal.ofReal (r ^ Fintype.card (CubicalCell X ι k)) := by
  rw [Real.volume_pi_Ico, Finset.prod_const, Finset.card_univ, sub_zero,
    ENNReal.ofReal_pow hr.le]

omit [AddCommGroup X] [LinearOrder ι] in
theorem volume_real_box (hr : 0 < r) :
    (volume : Measure (CubicalCell X ι k → ℝ)).real (univ.pi fun _ ↦ Ico (0 : ℝ) r) =
      r ^ Fintype.card (CubicalCell X ι k) := by
  rw [measureReal_def, volume_box hr, ENNReal.toReal_ofReal (pow_nonneg hr.le _)]

omit [AddCommGroup X] [LinearOrder ι] in
/-- `r^{-#k-cells} vol([0, r)^{k-cells}) = 1`. -/
theorem ofReal_inv_mul_volume_box (hr : 0 < r) :
    ENNReal.ofReal (r ^ Fintype.card (CubicalCell X ι k))⁻¹ *
      volume (univ.pi fun _ : CubicalCell X ι k ↦ Ico (0 : ℝ) r) = 1 := by
  have hpos : 0 < r ^ Fintype.card (CubicalCell X ι k) := pow_pos hr _
  rw [volume_box hr, ← ENNReal.ofReal_mul (inv_nonneg.2 hpos.le), inv_mul_cancel₀ hpos.ne',
    ENNReal.ofReal_one]

/-- The norm of the gauge average is at most the average of the norm. -/
theorem enorm_gaugeAverage_le_lintegral (hr : 0 < r) (ζ : CubicalCell X ι k → ℤ)
    (f : Configuration e r (k + 1) → ℂ) (c : Configuration e r (k + 1)) :
    ‖gaugeAverage e r k ζ f c‖ₑ ≤ ENNReal.ofReal (r ^ Fintype.card (CubicalCell X ι k))⁻¹ *
      ∫⁻ a in univ.pi fun _ : CubicalCell X ι k ↦ Ico (0 : ℝ) r,
        ‖f (c - realShift e r (k + 1) (coboundary e k a))‖ₑ := by
  have hpos : 0 < r ^ Fintype.card (CubicalCell X ι k) := pow_pos hr _
  rw [gaugeAverage, enorm_mul, enorm_complex_ofReal, abs_of_nonneg (inv_nonneg.2 hpos.le)]
  refine mul_le_mul_right ((enorm_integral_le_lintegral_enorm _).trans
    (lintegral_mono fun a ↦ ?_)) _
  rw [enorm_mul, enorm_gaugeCharacter, one_mul]

/-- **The gauge average keeps the supremum bound**: `‖f‖ ≤ K` gives `‖gaugeAverage ζ f‖ ≤ K`. -/
theorem enorm_gaugeAverage_le (hr : 0 < r) (ζ : CubicalCell X ι k → ℤ)
    {f : Configuration e r (k + 1) → ℂ} {K : ℝ≥0∞} (hf : ∀ c, ‖f c‖ₑ ≤ K)
    (c : Configuration e r (k + 1)) : ‖gaugeAverage e r k ζ f c‖ₑ ≤ K := by
  refine (enorm_gaugeAverage_le_lintegral hr ζ f c).trans ?_
  calc ENNReal.ofReal (r ^ Fintype.card (CubicalCell X ι k))⁻¹ *
        ∫⁻ a in univ.pi fun _ : CubicalCell X ι k ↦ Ico (0 : ℝ) r,
          ‖f (c - realShift e r (k + 1) (coboundary e k a))‖ₑ
      ≤ ENNReal.ofReal (r ^ Fintype.card (CubicalCell X ι k))⁻¹ *
        ∫⁻ a in univ.pi fun _ : CubicalCell X ι k ↦ Ico (0 : ℝ) r, K :=
        mul_le_mul_right (lintegral_mono fun a ↦ hf _) _
    _ = K := by
        rw [setLIntegral_const, mul_comm K, ← mul_assoc, ofReal_inv_mul_volume_box hr, one_mul]

theorem measurable_gaugeAverage (hr : 0 < r) (ζ : CubicalCell X ι k → ℤ)
    {f : Configuration e r (k + 1) → ℂ} (hf : Measurable f) :
    Measurable (gaugeAverage e r k ζ f) := by
  have hF : StronglyMeasurable fun p : Configuration e r (k + 1) × (CubicalCell X ι k → ℝ) ↦
      gaugeCharacter r ζ p.2 * f (p.1 - realShift e r (k + 1) (coboundary e k p.2)) :=
    (((measurable_gaugeCharacter ζ).comp measurable_snd).mul
      (hf.comp (measurable_sub_realShift_coboundary hr.ne'))).stronglyMeasurable
  exact (hF.integral_prod_right' (ν := volume.restrict
    (univ.pi fun _ : CubicalCell X ι k ↦ Ico (0 : ℝ) r))).measurable.const_mul _

/-- **The gauge average keeps the `L¹` bound**: `∫ ‖gaugeAverage ζ f‖ ≤ ∫ ‖f‖`. -/
theorem lintegral_enorm_gaugeAverage_le (hr : 0 < r) (ζ : CubicalCell X ι k → ℤ)
    {f : Configuration e r (k + 1) → ℂ} (hf : Measurable f) :
    ∫⁻ c, ‖gaugeAverage e r k ζ f c‖ₑ ≤ ∫⁻ c, ‖f c‖ₑ := by
  have hjoint : Measurable fun p : Configuration e r (k + 1) × (CubicalCell X ι k → ℝ) ↦
      ‖f (p.1 - realShift e r (k + 1) (coboundary e k p.2))‖ₑ :=
    (hf.comp (measurable_sub_realShift_coboundary hr.ne')).enorm
  calc ∫⁻ c, ‖gaugeAverage e r k ζ f c‖ₑ
      ≤ ∫⁻ c, ENNReal.ofReal (r ^ Fintype.card (CubicalCell X ι k))⁻¹ *
          ∫⁻ a in univ.pi fun _ : CubicalCell X ι k ↦ Ico (0 : ℝ) r,
            ‖f (c - realShift e r (k + 1) (coboundary e k a))‖ₑ :=
        lintegral_mono fun c ↦ enorm_gaugeAverage_le_lintegral hr ζ f c
    _ = ENNReal.ofReal (r ^ Fintype.card (CubicalCell X ι k))⁻¹ *
          ∫⁻ a in univ.pi fun _ : CubicalCell X ι k ↦ Ico (0 : ℝ) r,
            ∫⁻ c, ‖f (c - realShift e r (k + 1) (coboundary e k a))‖ₑ := by
        rw [lintegral_const_mul _ (hjoint.lintegral_prod_right' (ν := volume.restrict
          (univ.pi fun _ : CubicalCell X ι k ↦ Ico (0 : ℝ) r))),
          lintegral_lintegral_swap hjoint.aemeasurable]
    _ = ENNReal.ofReal (r ^ Fintype.card (CubicalCell X ι k))⁻¹ *
          ∫⁻ a in univ.pi fun _ : CubicalCell X ι k ↦ Ico (0 : ℝ) r, ∫⁻ c, ‖f c‖ₑ := by
        congr 1
        refine lintegral_congr fun a ↦ ?_
        simp only [sub_eq_add_neg]
        exact (measurePreserving_add_right hr _).lintegral_comp (f := fun c ↦ ‖f c‖ₑ) hf.enorm
    _ = ∫⁻ c, ‖f c‖ₑ := by
        rw [setLIntegral_const, mul_comm (∫⁻ c, ‖f c‖ₑ), ← mul_assoc,
          ofReal_inv_mul_volume_box hr, one_mul]

/-! ### The heat kernel on the configurations -/

omit [AddCommGroup X] [LinearOrder ι] in
theorem measurable_ofReal_prod_gaussianPDFReal (t : ℝ≥0) :
    Measurable fun x : CubicalCell X ι k → ℝ ↦
      ENNReal.ofReal (∏ b, ProbabilityTheory.gaussianPDFReal 0 t (x b)) :=
  ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun b _ ↦
    (ProbabilityTheory.measurable_gaussianPDFReal 0 t).comp (measurable_pi_apply b))

variable (e r k) in
/-- **The heat kernel on the configurations**: the fibre density `g_t^♯` of the product heat
kernel `∏_b g_t(x_b)` on the real cochains, `g_t = ProbabilityTheory.gaussianPDFReal 0 t`. For the
slice configurations it is the kernel of `e^{-t|E|²/2}` ([LP] §5.1: `e^{-a|E|²}` has the
convolution kernel `g_{2a}`). -/
noncomputable def heatFibre (t : ℝ≥0) (c : Configuration e r k) : ℝ :=
  (fibreDensity e r k (fun x ↦ ENNReal.ofReal (∏ b, ProbabilityTheory.gaussianPDFReal 0 t (x b)))
    c).toReal

theorem measurable_heatFibre (t : ℝ≥0) : Measurable (heatFibre e r k t) :=
  (measurable_fibreDensity (measurable_ofReal_prod_gaussianPDFReal t)).ennreal_toReal

/-- `g_t^♯ ≤ C^{#k-cells}` with `C = (2πt)^{-1/2} (2 + √(2πt)/r)`, in `ℝ≥0∞`. -/
theorem fibreDensity_heat_le (hr : 0 < r) {t : ℝ≥0} (ht : t ≠ 0) (c : Configuration e r k) :
    fibreDensity e r k
        (fun x ↦ ENNReal.ofReal (∏ b, ProbabilityTheory.gaussianPDFReal 0 t (x b))) c ≤
      ENNReal.ofReal ((√(2 * π * t))⁻¹ * (2 + √(2 * π * t) / r)) ^
        Fintype.card (CubicalCell X ι k) := by
  have h : (fun x : CubicalCell X ι k → ℝ ↦
      ENNReal.ofReal (∏ b, ProbabilityTheory.gaussianPDFReal 0 t (x b))) =
      fun x ↦ ∏ b, ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal 0 t (x b)) := by
    funext x
    exact ENNReal.ofReal_prod_of_nonneg fun b _ ↦ ProbabilityTheory.gaussianPDFReal_nonneg _ _ _
  rw [h]
  exact fibreDensity_le_prod hr.ne'
    (fun _ y ↦ ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal 0 t y))
    (fun _ y ↦ ProbabilityTheory.tsum_ofReal_gaussianPDFReal_add_mul_le ht hr y) c

/-- **`∫ g_t^♯ = 1`**. -/
theorem lintegral_fibreDensity_heat (hr : 0 < r) {t : ℝ≥0} (ht : t ≠ 0) :
    ∫⁻ c, fibreDensity e r k (fun x ↦
      ENNReal.ofReal (∏ b, ProbabilityTheory.gaussianPDFReal 0 t (x b))) c = 1 := by
  rw [lintegral_fibreDensity hr (measurable_ofReal_prod_gaussianPDFReal t),
    ← ofReal_integral_eq_lintegral_ofReal]
  · rw [ProbabilityTheory.integral_prod_gaussianPDFReal ht, ENNReal.ofReal_one]
  · exact Integrable.fintype_prod (f := fun _ ↦ ProbabilityTheory.gaussianPDFReal 0 t)
      fun _ ↦ ProbabilityTheory.integrable_gaussianPDFReal 0 t
  · exact ae_of_all _ fun x ↦ Finset.prod_nonneg fun b _ ↦
      ProbabilityTheory.gaussianPDFReal_nonneg _ _ _

/-- **The heat semigroup on the configurations** ([LP] `eq:slab-electric-square-root`,
`K^{1/2} K^{1/2} = K` at the level of the electric kernels):
`∫ g_s^♯(c - c'') g_t^♯(c'' - c') dc'' = g_{s+t}^♯(c - c')`. -/
theorem lintegral_fibreDensity_heat_mul (hr : 0 < r) {s t : ℝ≥0} (hs : s ≠ 0) (ht : t ≠ 0)
    (c c' : Configuration e r k) :
    ∫⁻ c'', fibreDensity e r k
        (fun x ↦ ENNReal.ofReal (∏ b, ProbabilityTheory.gaussianPDFReal 0 s (x b))) (c - c'') *
      fibreDensity e r k
        (fun x ↦ ENNReal.ofReal (∏ b, ProbabilityTheory.gaussianPDFReal 0 t (x b))) (c'' - c') =
    fibreDensity e r k
      (fun x ↦ ENNReal.ofReal (∏ b, ProbabilityTheory.gaussianPDFReal 0 (s + t) (x b)))
      (c - c') := by
  set Gs := fun x : CubicalCell X ι k → ℝ ↦
    ENNReal.ofReal (∏ b, ProbabilityTheory.gaussianPDFReal 0 s (x b))
  set Gt := fun x : CubicalCell X ι k → ℝ ↦
    ENNReal.ofReal (∏ b, ProbabilityTheory.gaussianPDFReal 0 t (x b))
  have hGs : Measurable Gs := measurable_ofReal_prod_gaussianPDFReal s
  have hGt : Measurable Gt := measurable_ofReal_prod_gaussianPDFReal t
  have hsub := measurable_sub_configuration (e := e) (k := k) hr.ne'
  -- translate the variable by `c'`
  have h1 : ∫⁻ c'', fibreDensity e r k Gs (c - c'') * fibreDensity e r k Gt (c'' - c') =
      ∫⁻ c'', fibreDensity e r k Gs (c - c' - c'') * fibreDensity e r k Gt c'' := by
    have hF : Measurable fun c'' ↦ fibreDensity e r k Gs (c - c'') *
        fibreDensity e r k Gt (c'' - c') :=
      ((measurable_fibreDensity hGs).comp (hsub.comp (measurable_const.prodMk measurable_id))).mul
        ((measurable_fibreDensity hGt).comp (hsub.comp (measurable_id.prodMk measurable_const)))
    rw [← (measurePreserving_add_right hr c').lintegral_comp hF]
    refine lintegral_congr fun c'' ↦ ?_
    simp only [add_sub_cancel_right]
    congr 2
    abel
  -- unfold along the real translations
  have h2 : ∫⁻ c'', fibreDensity e r k Gs (c - c' - c'') * fibreDensity e r k Gt c'' =
      ∫⁻ x, fibreDensity e r k (fun y ↦ Gs (y - x) * Gt x) (c - c') := by
    have hφ : Measurable fun c'' ↦ fibreDensity e r k Gs (c - c' - c'') :=
      (measurable_fibreDensity hGs).comp (hsub.comp (measurable_const.prodMk measurable_id))
    rw [lintegral_mul_fibreDensity hr hφ hGt]
    refine lintegral_congr fun x ↦ ?_
    rw [fibreDensity_sub_realShift hr.ne', mul_comm, ← fibreDensity_const_mul hr.ne']
    simp only [mul_comm]
  rw [h1, h2, lintegral_fibreDensity_comm hr.ne' ?_]
  · congr 1
    funext y
    exact ProbabilityTheory.lintegral_ofReal_prod_gaussianPDFReal_mul hs ht y
  · exact (hGs.comp (measurable_snd.sub measurable_fst)).mul (hGt.comp measurable_fst)

/-! ### [LP] `eq:slab-shifted-hs`: the slice operators are Hilbert–Schmidt -/

/-- A bounded integrable electric kernel between finite slice fibres, followed by a
magnetic weight with bounded measurable amplitudes, has a square-integrable kernel on the
full product of slice spaces. The electric integral bound can be any finite constant. -/
theorem memLp_translationKernel_mul_magnetic [Finite I] [Finite J] (hr : 0 < r)
    {κ : I → Configuration e r (k + 1) → ℂ} (hκ : ∀ i, Measurable (κ i)) {K L : ℝ≥0∞}
    (hKL : K * L ≠ ∞) (hκK : ∀ i c, ‖κ i c‖ₑ ≤ K) (hκ1 : ∀ i, ∫⁻ c, ‖κ i c‖ₑ ≤ L)
    (b : CubicalCell X ι (k + 1 + 1) → ℝ)
    {N : Configuration e r (k + 1) → I → J → ℂ} (hN : ∀ i j, Measurable fun c ↦ N c i j)
    {C : ℝ≥0∞} (hC : C ≠ ∞) (hNC : ∀ c i j, ‖N c i j‖ₑ ≤ C) :
    MemLp (fun p : (Configuration e r (k + 1) × I) × (Configuration e r (k + 1) × J) ↦
        κ p.1.2 (p.1.1 - p.2.1) *
        ((Real.exp (-(∑ σ, (fieldStrength e r (k + 1) p.2.1 σ + b σ) ^ 2) / 4) : ℂ) *
          N p.2.1 p.1.2 p.2.2)) 2
      (((volume : Measure (Configuration e r (k + 1))).prod Measure.count).prod
        ((volume : Measure (Configuration e r (k + 1))).prod Measure.count)) := by
  refine memLp_translationKernel_mul (I := I) (J := J) hr (K := K) (L := L)
    (w := fun c i j ↦ ((Real.exp (-(∑ σ, (fieldStrength e r (k + 1) c σ + b σ) ^ 2) / 4) : ℂ) *
      N c i j)) hκ hκK hκ1 hKL (fun i j ↦ ?_) (fun i j ↦ ?_)
  · exact (Complex.measurable_ofReal.comp (measurable_exp.comp ((Finset.measurable_sum _
      fun σ _ ↦ (((measurable_pi_apply σ).comp measurable_fieldStrength).add_const _).pow_const
        2).neg.div_const 4))).mul (hN i j)
  · refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top (n := 2) hC)
      (lintegral_exp_neg_sum_sq_fieldStrength_add_lt_top (e := e) (k := k + 1) hr b).ne) ?_
    rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top hC)]
    refine lintegral_mono fun c ↦ ?_
    rw [enorm_mul, mul_pow, mul_comm, enorm_complex_ofReal, abs_of_nonneg (exp_pos _).le,
      ← ENNReal.ofReal_pow (exp_pos _).le, ← exp_nat_mul]
    refine mul_le_mul' (pow_le_pow_left' (hNC c i j) 2) (ENNReal.ofReal_le_ofReal ?_)
    rw [exp_le_exp]
    push_cast
    linarith

/-- **[LP] `eq:slab-shifted-hs`**: the kernel of `X_b = K^{1/2} M_b` is square integrable, for
every real magnetic perturbation `b` and all magnetic flux sectors. The kernel is
`κ_i(c - c') e^{-‖F(c') + b‖²/4} N(c')_{ij}` with a bounded translation kernel `κ_i` of integral
`∫ ‖κ_i‖ ≤ 1` for each fermion mode `i` (the gauge-averaged half heat kernels of the charges of the
modes, `AbelianGauge.halfKernel`, with or without a Bloch twist), and a bounded measurable matrix
`N` of the half-slab amplitudes ([LP] `eq:slab-half-matrix-bound`). -/
theorem memLp_halfKernel_mul_magnetic [Finite I] [Finite J] (hr : 0 < r)
    {κ : I → Configuration e r (k + 1) → ℂ} (hκ : ∀ i, Measurable (κ i)) {K : ℝ≥0∞}
    (hK : K ≠ ∞) (hκK : ∀ i c, ‖κ i c‖ₑ ≤ K) (hκ1 : ∀ i, ∫⁻ c, ‖κ i c‖ₑ ≤ 1)
    (b : CubicalCell X ι (k + 1 + 1) → ℝ)
    {N : Configuration e r (k + 1) → I → J → ℂ} (hN : ∀ i j, Measurable fun c ↦ N c i j)
    {C : ℝ≥0∞} (hC : C ≠ ∞) (hNC : ∀ c i j, ‖N c i j‖ₑ ≤ C) :
    MemLp (fun p : (Configuration e r (k + 1) × I) × (Configuration e r (k + 1) × J) ↦
        κ p.1.2 (p.1.1 - p.2.1) *
        ((Real.exp (-(∑ σ, (fieldStrength e r (k + 1) p.2.1 σ + b σ) ^ 2) / 4) : ℂ) *
          N p.2.1 p.1.2 p.2.2)) 2
      (((volume : Measure (Configuration e r (k + 1))).prod Measure.count).prod
        ((volume : Measure (Configuration e r (k + 1))).prod Measure.count)) := by
  exact memLp_translationKernel_mul_magnetic hr hκ (by simpa using hK) hκK hκ1
    b hN hC hNC

end AbelianGauge
