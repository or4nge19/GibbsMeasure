/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SliceTransfer
public import GibbsMeasure.Model.AbelianGauge.Symmetry
public import GibbsMeasure.Mathlib.MeasureTheory.Integral.PeriodicBox

/-!
# The algebra of the electric slice kernels

The electric transfer operator of a time slice is `K = e^{-|E|²/2} P_G`, the heat semigroup on
the slice configurations composed with the projection `P_G` onto the vectors of a fixed gauge
charge. Its kernel is the gauge average `gaugeAverage ζ g₁^♯` of the heat kernel
(`AbelianGauge.gaugeAverage`, `AbelianGauge.heatFibre`). This file proves the kernel identities
behind `K^{1/2} K^{1/2} = K` and `(K^{1/2})⋆ = K^{1/2}` ([LP] `eq:slab-electric-square-root`):

* `gaugeAverage_integrand_add_single`: the integrand of the gauge average is `r`-periodic in each
  gauge parameter, since the charge is integral and `realShift (d (r n)) = 0` for integer `n`
  (`realShift_coboundary_mul_intCast`).
* `conj_gaugeAverage`: **Hermiticity**, `conj (gaugeAverage ζ f c) = gaugeAverage ζ f (-c)` when
  `conj (f c) = f (-c)`, by the reflection invariance of the box integral.
* `integral_gaugeAverage_mul_gaugeAverage`: **the gauge averages compose**,
  `∫ gaugeAverage ζ f (c - c') gaugeAverage ζ g c' dc' = gaugeAverage ζ (f ⋆ g) c`, by the
  translation invariance of the box integral (`P_G² = P_G`, and `P_G` commutes with convolutions).
* `heatFibre_neg`, `integral_heatFibre_mul`: the heat kernel is even and forms a semigroup,
  `∫ g_s^♯(c - c'') g_t^♯(c'') dc'' = g_{s+t}^♯(c)`, in `ℂ`.
* `halfKernel ζ w = gaugeAverage ζ (g_{1/2} e^{i⟨w, ·⟩})^♯` and
  `electricKernel ζ w = gaugeAverage ζ (g₁ e^{i⟨w, ·⟩})^♯`, with a Bloch twist `w` (`w = 0`: the
  heat kernels): `conj_halfKernel` (`conj κ(c) = κ(-c)`) and `integral_halfKernel_mul_halfKernel`
  (`∫ κ(c - c') κ(c') dc' = electricKernel ζ w c`).
* **The Bloch-twisted heat kernel** `blochFibre t w = (g_t e^{i⟨w, ·⟩})^♯` of a real twist `w`
  (`blochGaussian`): bounded by the heat kernel (`norm_blochFibre_le`), Hermitian
  (`conj_blochFibre`, `conj κ(c) = κ(-c)`), a semigroup (`integral_blochFibre_mul`), and the heat
  kernel without twist (`blochFibre_zero`).

## References

* [LP] *Infinite-lattice reflection positivity for lattice QED in three dimensions* (paper host,
  `LPM1`), §5.1: `eq:slab-electric-operators`, `eq:slab-electric-square-root`.
* [TP] *Terminal measure and pressure* (paper host, `TPM1`), §2:
  `eq:interacting-zero-flux-Bloch`, the twisted kernels `K_j^ξ`.
-/

@[expose] public section

open MeasureTheory CubicalCochain Set Real
open scoped ENNReal NNReal ComplexConjugate

namespace AbelianGauge

variable {X ι : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι] {e : ι → X}
  {r : ℝ} {k : ℕ}

/-! ### Periodicity of the gauge average -/

omit [Fintype X] in
/-- **The real translation of an integer coboundary vanishes**: `[r d n, 0] = [0, d d n] = 0`. -/
theorem realShift_coboundary_mul_intCast (n : CubicalCell X ι k → ℤ) :
    realShift e r (k + 1) (coboundary e k fun b ↦ r * n b) = 0 := by
  rw [coboundary_mul_intCast, realShift_apply, QuotientAddGroup.eq_zero_iff]
  refine ⟨coboundary e k n, Prod.ext rfl (Subtype.ext ?_)⟩
  simp [coboundary_coboundary]

omit [AddCommGroup X] [LinearOrder ι] in
/-- The character of an integer charge is `r`-periodic in each gauge parameter. -/
theorem gaugeCharacter_add_single [DecidableEq (CubicalCell X ι k)] (hr : r ≠ 0)
    (ζ : CubicalCell X ι k → ℤ) (a : CubicalCell X ι k → ℝ) (v : CubicalCell X ι k) :
    gaugeCharacter r ζ (a + Pi.single v r) = gaugeCharacter r ζ a := by
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr
  unfold gaugeCharacter
  have hs : ∑ b, (ζ b : ℝ) * (a + Pi.single v r : CubicalCell X ι k → ℝ) b =
      ∑ b, (ζ b : ℝ) * a b + ζ v * r := by
    simp [mul_add, Finset.sum_add_distrib, Pi.single_apply]
  rw [hs, show ((2 * π * (∑ b, (ζ b : ℝ) * a b + ζ v * r) / r : ℝ) : ℂ) * Complex.I =
      ((2 * π * (∑ b, (ζ b : ℝ) * a b) / r : ℝ) : ℂ) * Complex.I +
        (ζ v : ℂ) * (2 * π * Complex.I) by push_cast; field_simp,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

omit [AddCommGroup X] [LinearOrder ι] in
theorem gaugeCharacter_neg (ζ : CubicalCell X ι k → ℤ) (a : CubicalCell X ι k → ℝ) :
    gaugeCharacter r ζ (-a) = conj (gaugeCharacter r ζ a) := by
  unfold gaugeCharacter
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
  push_cast
  ring

omit [AddCommGroup X] [LinearOrder ι] in
theorem gaugeCharacter_add (ζ : CubicalCell X ι k → ℤ) (a b : CubicalCell X ι k → ℝ) :
    gaugeCharacter r ζ (a + b) = gaugeCharacter r ζ a * gaugeCharacter r ζ b := by
  unfold gaugeCharacter
  rw [← Complex.exp_add]
  congr 1
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  push_cast
  ring

omit [Fintype X] in
/-- The real translation by the coboundary is `r`-periodic in each gauge parameter. -/
theorem realShift_coboundary_add_single [DecidableEq (CubicalCell X ι k)]
    (a : CubicalCell X ι k → ℝ) (v : CubicalCell X ι k) :
    realShift e r (k + 1) (coboundary e k (a + Pi.single v r)) =
      realShift e r (k + 1) (coboundary e k a) := by
  have h : (Pi.single v r : CubicalCell X ι k → ℝ) =
      fun b ↦ r * ((Pi.single v (1 : ℤ) : CubicalCell X ι k → ℤ) b : ℝ) := by
    funext b
    by_cases hb : b = v
    · subst hb; simp
    · simp [hb]
  rw [map_add, map_add, h, realShift_coboundary_mul_intCast, add_zero]

/-- **The integrand of the gauge average is periodic** in each gauge parameter. -/
theorem gaugeAverage_integrand_add_single [DecidableEq (CubicalCell X ι k)] (hr : r ≠ 0)
    (ζ : CubicalCell X ι k → ℤ) (f : Configuration e r (k + 1) → ℂ)
    (c : Configuration e r (k + 1)) (a : CubicalCell X ι k → ℝ) (v : CubicalCell X ι k) :
    gaugeCharacter r ζ (a + Pi.single v r) *
        f (c - realShift e r (k + 1) (coboundary e k (a + Pi.single v r))) =
      gaugeCharacter r ζ a * f (c - realShift e r (k + 1) (coboundary e k a)) := by
  rw [gaugeCharacter_add_single hr, realShift_coboundary_add_single]

theorem stronglyMeasurable_gaugeAverage_integrand (hr : r ≠ 0) (ζ : CubicalCell X ι k → ℤ)
    {f : Configuration e r (k + 1) → ℂ} (hf : Measurable f) (c : Configuration e r (k + 1)) :
    StronglyMeasurable fun a : CubicalCell X ι k → ℝ ↦
      gaugeCharacter r ζ a * f (c - realShift e r (k + 1) (coboundary e k a)) :=
  ((measurable_gaugeCharacter ζ).mul (hf.comp ((measurable_sub_realShift_coboundary hr).comp
    (measurable_const.prodMk measurable_id)))).stronglyMeasurable

/-! ### Hermiticity -/

/-- **Hermiticity of the gauge average**: `conj (gaugeAverage ζ f c) = gaugeAverage ζ f (-c)`
when `conj (f c) = f (-c)`. -/
theorem conj_gaugeAverage (hr : 0 < r) (ζ : CubicalCell X ι k → ℤ)
    {f : Configuration e r (k + 1) → ℂ} (hf : Measurable f) (hfc : ∀ c, conj (f c) = f (-c))
    (c : Configuration e r (k + 1)) :
    conj (gaugeAverage e r k ζ f c) = gaugeAverage e r k ζ f (-c) := by
  classical
  unfold gaugeAverage
  rw [map_mul, Complex.conj_ofReal, ← integral_conj]
  congr 1
  have h1 : ∀ a : CubicalCell X ι k → ℝ,
      conj (gaugeCharacter r ζ a * f (c - realShift e r (k + 1) (coboundary e k a))) =
        (fun a ↦ gaugeCharacter r ζ a * f (-c - realShift e r (k + 1) (coboundary e k a))) (-a) :=
    fun a ↦ by
      simp only [map_mul, ← gaugeCharacter_neg, hfc, map_neg, sub_neg_eq_add, neg_sub]
      congr 2
      abel
  simp only [h1]
  exact integral_box_comp_neg_of_periodic hr
    (fun a v ↦ gaugeAverage_integrand_add_single hr.ne' ζ f (-c) a v)
    (stronglyMeasurable_gaugeAverage_integrand hr.ne' ζ hf (-c))

/-! ### Composition -/

section Composition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The integral over the configurations is invariant under translations. -/
theorem integral_add_right_configuration (hr : 0 < r) {φ : Configuration e r k → E}
    (hφ : AEStronglyMeasurable φ volume) (x : Configuration e r k) :
    ∫ c, φ (c + x) = ∫ c, φ c := by
  have hmp := measurePreserving_add_right (e := e) (k := k) hr x
  rw [← integral_map hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact hφ), hmp.map_eq]

/-- `c ↦ x - c` preserves the configuration measure. -/
theorem measurePreserving_sub_left_configuration (hr : 0 < r) (x : Configuration e r k) :
    MeasurePreserving (fun c ↦ x - c) volume volume := by
  have h := (measurePreserving_add_right (e := e) (k := k) hr x).comp (measurePreserving_neg hr)
  convert h using 1
  funext c
  simp [neg_add_eq_sub]

/-- The integral over the configurations is invariant under `c ↦ x - c`. -/
theorem integral_sub_left_configuration (hr : 0 < r) {φ : Configuration e r k → E}
    (hφ : AEStronglyMeasurable φ volume) (x : Configuration e r k) :
    ∫ c, φ (x - c) = ∫ c, φ c := by
  have hmp := measurePreserving_sub_left_configuration (e := e) (k := k) hr x
  rw [← integral_map hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact hφ), hmp.map_eq]

end Composition

/-- The configuration convolution `(f ⋆ g)(x) = ∫ f(x - c') g(c') dc'` is measurable. -/
theorem stronglyMeasurable_convolution (hr : 0 < r) {f g : Configuration e r k → ℂ}
    (hf : Measurable f) (hg : Measurable g) :
    StronglyMeasurable fun x : Configuration e r k ↦ ∫ c', f (x - c') * g c' :=
  ((hf.comp (measurable_sub_configuration hr.ne')).mul
    (hg.comp measurable_snd)).stronglyMeasurable.integral_prod_right'

/-- **The gauge averages compose** (`P_G² = P_G`, and `P_G` commutes with the convolutions):
`∫ gaugeAverage ζ f (c - c') gaugeAverage ζ g c' dc' = gaugeAverage ζ (f ⋆ g) c`, for integrable
`f` and bounded `g`. -/
theorem integral_gaugeAverage_mul_gaugeAverage (hr : 0 < r) (ζ : CubicalCell X ι k → ℤ)
    {f g : Configuration e r (k + 1) → ℂ} (hf : Measurable f) (hg : Measurable g)
    (hfi : Integrable f) {C : ℝ} (hgC : ∀ c, ‖g c‖ ≤ C) (c : Configuration e r (k + 1)) :
    ∫ c', gaugeAverage e r k ζ f (c - c') * gaugeAverage e r k ζ g c' =
      gaugeAverage e r k ζ (fun x ↦ ∫ c', f (x - c') * g c') c := by
  classical
  set B : Measure (CubicalCell X ι k → ℝ) := volume.restrict (univ.pi fun _ ↦ Ico (0 : ℝ) r)
  have hBf : IsFiniteMeasure B := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, volume_box hr]
    exact ENNReal.ofReal_lt_top
  set s : ℂ := (((r ^ Fintype.card (CubicalCell X ι k))⁻¹ : ℝ) : ℂ)
  set R := fun a : CubicalCell X ι k → ℝ ↦ realShift e r (k + 1) (coboundary e k a)
  set χ := gaugeCharacter (X := X) (ι := ι) (k := k) r ζ
  set conv : Configuration e r (k + 1) → ℂ := fun x ↦ ∫ c', f (x - c') * g c'
  have hR : Measurable R := (measurable_realShift (e := e) (r := r) (k := k + 1)).comp
    (coboundaryₗ ℝ (R := ℝ) e k).continuous_of_finiteDimensional.measurable
  have hsub := measurable_sub_configuration (e := e) (k := k + 1) hr.ne'
  set F : Configuration e r (k + 1) × ((CubicalCell X ι k → ℝ) × (CubicalCell X ι k → ℝ)) → ℂ :=
    fun p ↦ χ p.2.1 * f (c - p.1 - R p.2.1) * (χ p.2.2 * g (p.1 - R p.2.2)) with hFdef
  have hFm : Measurable F := by
    refine (((measurable_gaugeCharacter ζ).comp (measurable_fst.comp measurable_snd)).mul
      (hf.comp (hsub.comp ((hsub.comp (measurable_const.prodMk measurable_fst)).prodMk
        (hR.comp (measurable_fst.comp measurable_snd)))))).mul
      (((measurable_gaugeCharacter ζ).comp (measurable_snd.comp measurable_snd)).mul
      (hg.comp (hsub.comp (measurable_fst.prodMk (hR.comp (measurable_snd.comp measurable_snd))))))
  -- the absolute integrand is integrable
  have hnf : ∀ x, ∫ c', ‖f (x - c')‖ = ∫ c', ‖f c'‖ := fun x ↦
    integral_sub_left_configuration hr hfi.aestronglyMeasurable.norm x
  have hFi : Integrable F ((volume : Measure (Configuration e r (k + 1))).prod (B.prod B)) := by
    refine Integrable.mono' (g := fun p ↦ C * ‖f (c - R p.2.1 - p.1)‖) ?_
      hFm.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    · have hm : Measurable fun p : Configuration e r (k + 1) ×
          ((CubicalCell X ι k → ℝ) × (CubicalCell X ι k → ℝ)) ↦ C * ‖f (c - R p.2.1 - p.1)‖ :=
        (hf.comp (hsub.comp ((hsub.comp (measurable_const.prodMk
          (hR.comp (measurable_fst.comp measurable_snd)))).prodMk measurable_fst))).norm.const_mul _
      refine (integrable_prod_iff' hm.aestronglyMeasurable).2 ⟨ae_of_all _ fun ab ↦ ?_, ?_⟩
      · exact ((measurePreserving_sub_left_configuration hr
          (c - R ab.1)).integrable_comp_of_integrable hfi).norm.const_mul C
      · simp only [norm_mul, Real.norm_eq_abs, abs_norm, integral_const_mul]
        simp only [hnf]
        exact integrable_const _
    · simp only [hFdef, norm_mul]
      rw [show c - p.1 - R p.2.1 = c - R p.2.1 - p.1 by abel]
      have h1 : ‖χ p.2.1‖ = 1 := by
        simp only [χ, gaugeCharacter, Complex.norm_exp_ofReal_mul_I]
      have h2 : ‖χ p.2.2‖ = 1 := by
        simp only [χ, gaugeCharacter, Complex.norm_exp_ofReal_mul_I]
      rw [h1, h2, one_mul, one_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hgC _) (norm_nonneg _)
  -- the inner integral over the configurations
  have hinner : ∀ ab : (CubicalCell X ι k → ℝ) × (CubicalCell X ι k → ℝ),
      ∫ c', F (c', ab) = χ (ab.1 + ab.2) * conv (c - R (ab.1 + ab.2)) := fun ab ↦ by
    have hφ : AEStronglyMeasurable (fun c' ↦ f (c - c' - R ab.1) * g (c' - R ab.2)) volume :=
      ((hf.comp (hsub.comp ((hsub.comp (measurable_const.prodMk measurable_id)).prodMk
        measurable_const))).mul (hg.comp (hsub.comp (measurable_id.prodMk
          measurable_const)))).aestronglyMeasurable
    simp only [hFdef]
    rw [show (fun c' ↦ χ ab.1 * f (c - c' - R ab.1) * (χ ab.2 * g (c' - R ab.2))) =
        fun c' ↦ (χ ab.1 * χ ab.2) * (f (c - c' - R ab.1) * g (c' - R ab.2)) by
      funext c'; ring, integral_const_mul, ← integral_add_right_configuration hr hφ (R ab.2),
      show χ (ab.1 + ab.2) = χ ab.1 * χ ab.2 from gaugeCharacter_add ζ ab.1 ab.2]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun c' ↦ ?_)
    simp only [add_sub_cancel_right, R, map_add]
    congr 2
    abel
  -- the gauge parameters
  set Φ : (CubicalCell X ι k → ℝ) → ℂ := fun a ↦ χ a * conv (c - R a)
  have hΦm : StronglyMeasurable Φ :=
    stronglyMeasurable_gaugeAverage_integrand hr.ne' ζ
      (stronglyMeasurable_convolution hr hf hg).measurable c
  have hΦp : ∀ a v, Φ (a + Pi.single v r) = Φ a := fun a v ↦
    gaugeAverage_integrand_add_single hr.ne' ζ conv c a v
  have hconvC : ∀ x, ‖conv x‖ ≤ C * ∫ c', ‖f c'‖ := fun x ↦ by
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← hnf x, ← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) ?_
      (ae_of_all _ fun c' ↦ ?_)
    · exact ((measurePreserving_sub_left_configuration hr x).integrable_comp_of_integrable
        hfi).norm.const_mul C
    · simp only [norm_mul, mul_comm (‖f (x - c')‖)]
      exact mul_le_mul_of_nonneg_right (hgC _) (norm_nonneg _)
  have hΦi : Integrable (fun ab : (CubicalCell X ι k → ℝ) × (CubicalCell X ι k → ℝ) ↦
      Φ (ab.1 + ab.2)) (B.prod B) := by
    refine Integrable.mono' (integrable_const (C * ∫ c', ‖f c'‖))
      (hΦm.comp_measurable measurable_add).aestronglyMeasurable (ae_of_all _ fun ab ↦ ?_)
    simp only [Φ, norm_mul, χ, gaugeCharacter, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact hconvC _
  have hBox : ∫ ab, Φ (ab.1 + ab.2) ∂(B.prod B) = B.real univ • ∫ a, Φ a ∂B := by
    rw [integral_prod _ hΦi]
    have h1 : ∀ x : CubicalCell X ι k → ℝ, ∫ y, Φ (x + y) ∂B = ∫ a, Φ a ∂B := fun x ↦ by
      simp_rw [add_comm x]
      exact integral_box_comp_add_of_periodic hr hΦp hΦm x
    simp only [h1]
    exact integral_const _
  have hBr : B.real univ = r ^ Fintype.card (CubicalCell X ι k) := by
    simp only [B, measureReal_def, Measure.restrict_apply_univ, volume_box hr]
    exact ENNReal.toReal_ofReal (pow_nonneg hr.le _)
  have hpos : 0 < r ^ Fintype.card (CubicalCell X ι k) := pow_pos hr _
  -- assemble
  have hprod : ∀ c', gaugeAverage e r k ζ f (c - c') * gaugeAverage e r k ζ g c' =
      s * s * ∫ ab, F (c', ab) ∂(B.prod B) := fun c' ↦ by
    simp only [gaugeAverage, hFdef]
    rw [integral_prod_mul (fun a ↦ χ a * f (c - c' - R a)) (fun b ↦ χ b * g (c' - R b))]
    ring
  simp only [hprod]
  rw [integral_const_mul, integral_integral_swap (f := fun c' ab ↦ F (c', ab)) hFi]
  simp only [hinner]
  change s * s * ∫ ab, Φ (ab.1 + ab.2) ∂(B.prod B) = _
  rw [hBox, hBr]
  simp only [gaugeAverage, s, Complex.real_smul]
  push_cast
  field_simp
  rfl

/-! ### The heat kernel -/

/-- **The fibre density of an even function is even.** -/
theorem fibreDensity_neg (hr : r ≠ 0) {h : (CubicalCell X ι k → ℝ) → ℝ≥0∞}
    (hh : ∀ x, h (-x) = h x) (c : Configuration e r k) :
    fibreDensity e r k h (-c) = fibreDensity e r k h c := by
  induction c using QuotientAddGroup.induction_on with
  | H p =>
    obtain ⟨A, z⟩ := p
    rw [← QuotientAddGroup.mk_neg, Prod.neg_mk, fibreDensity_mk hr, fibreDensity_mk hr,
      ← (Equiv.neg (CubicalCell X ι k → ℤ)).tsum_eq]
    refine tsum_congr fun n ↦ ?_
    have hz : ((-z : cocycles ℤ e (k + 1)) : CubicalCell X ι (k + 1) → ℤ) =
        coboundary e k (Equiv.neg _ n) ↔ (z : CubicalCell X ι (k + 1) → ℤ) = coboundary e k n := by
      rw [Equiv.neg_apply, map_neg, NegMemClass.coe_neg, neg_inj]
    rw [if_congr hz rfl rfl]
    congr 1
    rw [← hh]
    congr 1
    funext b
    simp only [Pi.neg_apply, Equiv.neg_apply, Int.cast_neg, mul_neg]
    ring

theorem heatFibre_neg (hr : r ≠ 0) (t : ℝ≥0) (c : Configuration e r k) :
    heatFibre e r k t (-c) = heatFibre e r k t c := by
  unfold heatFibre
  rw [fibreDensity_neg hr fun x ↦ by
    simp only [Pi.neg_apply, ProbabilityTheory.gaussianPDFReal_zero_neg]]

theorem heatFibre_nonneg (t : ℝ≥0) (c : Configuration e r k) : 0 ≤ heatFibre e r k t c :=
  ENNReal.toReal_nonneg

theorem fibreDensity_heat_ne_top (hr : 0 < r) {t : ℝ≥0} (ht : t ≠ 0) (c : Configuration e r k) :
    fibreDensity e r k
      (fun x ↦ ENNReal.ofReal (∏ b, ProbabilityTheory.gaussianPDFReal 0 t (x b))) c ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (fibreDensity_heat_le hr ht c)

/-- The heat kernel is bounded. -/
theorem heatFibre_le (hr : 0 < r) {t : ℝ≥0} (ht : t ≠ 0) (c : Configuration e r k) :
    heatFibre e r k t c ≤ ((√(2 * π * t))⁻¹ * (2 + √(2 * π * t) / r)) ^
      Fintype.card (CubicalCell X ι k) := by
  have h := ENNReal.toReal_mono (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    (fibreDensity_heat_le (e := e) hr ht c)
  rwa [ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)] at h

theorem integrable_heatFibre (hr : 0 < r) {t : ℝ≥0} (ht : t ≠ 0) :
    Integrable fun c : Configuration e r k ↦ (heatFibre e r k t c : ℂ) := by
  refine ⟨(Complex.measurable_ofReal.comp (measurable_heatFibre t)).aestronglyMeasurable, ?_⟩
  refine (lintegral_mono fun c ↦ ?_).trans_lt (lintegral_fibreDensity_heat (e := e) hr ht ▸
    ENNReal.one_lt_top)
  rw [enorm_complex_ofReal, abs_of_nonneg (heatFibre_nonneg t c)]
  exact ENNReal.ofReal_toReal_le

/-- **The heat semigroup on the configurations**, in `ℂ`:
`∫ g_s^♯(c - c'') g_t^♯(c'') dc'' = g_{s+t}^♯(c)`. -/
theorem integral_heatFibre_mul (hr : 0 < r) {s t : ℝ≥0} (hs : s ≠ 0) (ht : t ≠ 0)
    (c : Configuration e r k) :
    ∫ c'', (heatFibre e r k s (c - c'') : ℂ) * heatFibre e r k t c'' =
      heatFibre e r k (s + t) c := by
  have h := lintegral_fibreDensity_heat_mul (e := e) (k := k) hr hs ht c 0
  simp only [sub_zero] at h
  have hm : Measurable fun c'' ↦ fibreDensity e r k
      (fun x ↦ ENNReal.ofReal (∏ b, ProbabilityTheory.gaussianPDFReal 0 s (x b))) (c - c'') *
      fibreDensity e r k
        (fun x ↦ ENNReal.ofReal (∏ b, ProbabilityTheory.gaussianPDFReal 0 t (x b))) c'' :=
    ((measurable_fibreDensity (measurable_ofReal_prod_gaussianPDFReal s)).comp
      ((measurable_sub_configuration hr.ne').comp (measurable_const.prodMk measurable_id))).mul
      (measurable_fibreDensity (measurable_ofReal_prod_gaussianPDFReal t))
  have hreal : ∫ c'', heatFibre e r k s (c - c'') * heatFibre e r k t c'' =
      heatFibre e r k (s + t) c := by
    unfold heatFibre
    simp only [← ENNReal.toReal_mul]
    rw [integral_toReal hm.aemeasurable (ae_of_all _ fun c'' ↦ ENNReal.mul_lt_top
      (fibreDensity_heat_ne_top hr hs _).lt_top (fibreDensity_heat_ne_top hr ht _).lt_top), h]
  rw [← hreal, ← integral_complex_ofReal]
  push_cast
  rfl

/-! ### The Bloch-twisted heat kernel -/

section Bloch

variable (k) in
/-- **The twisted Gaussian** `g_t^{⊗}(x) e^{i⟨w, x⟩}` on the real cochains: the product heat kernel
times the character of a real cochain `w` (the twist). -/
noncomputable def blochGaussian (t : ℝ≥0) (w x : CubicalCell X ι k → ℝ) : ℂ :=
  ((∏ b, ProbabilityTheory.gaussianPDFReal 0 t (x b) : ℝ) : ℂ) *
    Complex.exp ((∑ b, w b * x b : ℝ) * Complex.I)

omit [AddCommGroup X] [LinearOrder ι] in
theorem enorm_blochGaussian (t : ℝ≥0) (w x : CubicalCell X ι k → ℝ) :
    ‖blochGaussian k t w x‖ₑ =
      ENNReal.ofReal (∏ b, ProbabilityTheory.gaussianPDFReal 0 t (x b)) := by
  rw [blochGaussian, enorm_mul, ← ofReal_norm (Complex.exp _), Complex.norm_exp_ofReal_mul_I,
    ENNReal.ofReal_one, mul_one, enorm_complex_ofReal, abs_of_nonneg (Finset.prod_nonneg
      fun b _ ↦ ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)]

omit [AddCommGroup X] [LinearOrder ι] in
theorem measurable_blochGaussian (t : ℝ≥0) (w : CubicalCell X ι k → ℝ) :
    Measurable (blochGaussian k t w) := by
  unfold blochGaussian
  refine (Complex.measurable_ofReal.comp (Finset.measurable_prod _ fun b _ ↦
    (ProbabilityTheory.measurable_gaussianPDFReal 0 t).comp (measurable_pi_apply b))).mul ?_
  have hs : Measurable fun x : CubicalCell X ι k → ℝ ↦ ∑ b, w b * x b := by fun_prop
  exact Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp hs).mul_const _)

omit [AddCommGroup X] [LinearOrder ι] in
/-- Without twist the twisted Gaussian is the product heat kernel. -/
theorem blochGaussian_zero (t : ℝ≥0) (x : CubicalCell X ι k → ℝ) :
    blochGaussian k t 0 x = ((∏ b, ProbabilityTheory.gaussianPDFReal 0 t (x b) : ℝ) : ℂ) := by
  simp [blochGaussian]

omit [AddCommGroup X] [LinearOrder ι] in
/-- **The twisted Gaussian is Hermitian**: `g(-x) e^{-i⟨w, x⟩} = conj (g(x) e^{i⟨w, x⟩})`. -/
theorem blochGaussian_neg (t : ℝ≥0) (w x : CubicalCell X ι k → ℝ) :
    blochGaussian k t w (-x) = conj (blochGaussian k t w x) := by
  simp only [blochGaussian, Pi.neg_apply, ProbabilityTheory.gaussianPDFReal_zero_neg, map_mul,
    Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I, mul_neg, Finset.sum_neg_distrib,
    Complex.ofReal_neg, neg_mul]

omit [AddCommGroup X] [LinearOrder ι] in
/-- **The twisted Gaussians form a convolution semigroup**:
`∫ g_s(y - x) e^{i⟨w, y - x⟩} g_t(x) e^{i⟨w, x⟩} dx = g_{s+t}(y) e^{i⟨w, y⟩}`. -/
theorem integral_blochGaussian_sub_mul {s t : ℝ≥0} (hs : s ≠ 0) (ht : t ≠ 0)
    (w y : CubicalCell X ι k → ℝ) :
    ∫ x, blochGaussian k s w (y - x) * blochGaussian k t w x = blochGaussian k (s + t) w y := by
  have h1 : ∀ x : CubicalCell X ι k → ℝ, blochGaussian k s w (y - x) * blochGaussian k t w x =
      Complex.exp ((∑ b, w b * y b : ℝ) * Complex.I) *
        (((∏ b, ProbabilityTheory.gaussianPDFReal 0 s (y b - x b)) *
          ∏ b, ProbabilityTheory.gaussianPDFReal 0 t (x b - (0 : CubicalCell X ι k → ℝ) b) : ℝ) :
            ℂ) := fun x ↦ by
    simp only [blochGaussian, Pi.sub_apply, Pi.zero_apply, sub_zero, Complex.ofReal_mul]
    have he : Complex.exp ((∑ b, w b * (y b - x b) : ℝ) * Complex.I) *
        Complex.exp ((∑ b, w b * x b : ℝ) * Complex.I) =
          Complex.exp ((∑ b, w b * y b : ℝ) * Complex.I) := by
      rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, ← Finset.sum_add_distrib]
      congr 3
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      ring
    rw [← he]
    ring
  simp only [h1]
  rw [integral_const_mul, integral_complex_ofReal,
    ProbabilityTheory.integral_prod_gaussianPDFReal_mul_prod_gaussianPDFReal hs ht y 0]
  simp only [blochGaussian, Pi.zero_apply, sub_zero]
  ring

variable (e r k) in
/-- **The Bloch-twisted heat kernel** on the configurations: the complex fibre density
`(g_t e^{i⟨w, ·⟩})^♯` of the twisted Gaussian (`blochGaussian`). Without twist it is the heat
kernel `g_t^♯` (`blochFibre_zero`); on the slice configurations, the twist `w = 2π ξ 1_S / r` of a
cycle `S` gives the twisted electric kernels of the Bloch decomposition of the flux through the
torus of `S` ([TP] `eq:interacting-zero-flux-Bloch`, the periodized kernels
`e^{i⟨b_ξ, A' - A⟩} ∏_b g₁(A'(b) - A(b))`). -/
noncomputable def blochFibre (t : ℝ≥0) (w : CubicalCell X ι k → ℝ) (c : Configuration e r k) : ℂ :=
  cfibreDensity e r k (blochGaussian k t w) c

theorem fibreDensity_enorm_blochGaussian (t : ℝ≥0) (w : CubicalCell X ι k → ℝ)
    (c : Configuration e r k) :
    fibreDensity e r k (fun x ↦ ‖blochGaussian k t w x‖ₑ) c =
      fibreDensity e r k
        (fun x ↦ ENNReal.ofReal (∏ b, ProbabilityTheory.gaussianPDFReal 0 t (x b))) c := by
  simp only [enorm_blochGaussian]

/-- **The twisted kernel is bounded by the heat kernel**: `‖(g_t e^{i⟨w, ·⟩})^♯‖ ≤ g_t^♯`. -/
theorem norm_blochFibre_le (hr : 0 < r) {t : ℝ≥0} (ht : t ≠ 0) (w : CubicalCell X ι k → ℝ)
    (c : Configuration e r k) : ‖blochFibre e r k t w c‖ ≤ heatFibre e r k t c := by
  have h := enorm_cfibreDensity_le hr.ne' (blochGaussian k t w) c
  rw [fibreDensity_enorm_blochGaussian] at h
  rw [← ENNReal.ofReal_le_ofReal_iff (heatFibre_nonneg t c), ofReal_norm, heatFibre,
    ENNReal.ofReal_toReal (fibreDensity_heat_ne_top hr ht c)]
  exact h

theorem measurable_blochFibre (hr : 0 < r) {t : ℝ≥0} (ht : t ≠ 0) (w : CubicalCell X ι k → ℝ) :
    Measurable (blochFibre e r k t w) :=
  measurable_cfibreDensity hr.ne' (measurable_blochGaussian t w) fun c ↦ by
    rw [fibreDensity_enorm_blochGaussian]
    exact fibreDensity_heat_ne_top hr ht c

/-- **Without twist the twisted kernel is the heat kernel.** -/
theorem blochFibre_zero (hr : 0 < r) {t : ℝ≥0} (ht : t ≠ 0) (c : Configuration e r k) :
    blochFibre e r k t 0 c = heatFibre e r k t c := by
  have h := cfibreDensity_ofReal_toReal (e := e) hr.ne'
    (g := fun x ↦ ENNReal.ofReal (∏ b, ProbabilityTheory.gaussianPDFReal 0 t (x b)))
    (fun x ↦ ENNReal.ofReal_ne_top) c (fibreDensity_heat_ne_top hr ht c)
  simp only [ENNReal.toReal_ofReal (Finset.prod_nonneg fun b _ ↦
    ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)] at h
  rw [blochFibre, heatFibre, ← h]
  congr 1
  funext x
  exact blochGaussian_zero t x

/-- **The twisted kernel is Hermitian**: `conj κ(c) = κ(-c)`. -/
theorem conj_blochFibre (hr : r ≠ 0) (t : ℝ≥0) (w : CubicalCell X ι k → ℝ)
    (c : Configuration e r k) : conj (blochFibre e r k t w c) = blochFibre e r k t w (-c) := by
  rw [blochFibre, blochFibre, conj_cfibreDensity hr, cfibreDensity_neg hr]
  congr 1
  funext y
  rw [blochGaussian_neg]

theorem lintegral_enorm_blochFibre_le (hr : 0 < r) {t : ℝ≥0} (ht : t ≠ 0)
    (w : CubicalCell X ι k → ℝ) : ∫⁻ c, ‖blochFibre e r k t w c‖ₑ ≤ 1 := by
  rw [← lintegral_fibreDensity_heat (e := e) (k := k) hr ht]
  refine lintegral_mono fun c ↦ ?_
  have h := enorm_cfibreDensity_le hr.ne' (blochGaussian k t w) c
  rwa [fibreDensity_enorm_blochGaussian] at h

theorem integrable_blochFibre (hr : 0 < r) {t : ℝ≥0} (ht : t ≠ 0) (w : CubicalCell X ι k → ℝ) :
    Integrable (blochFibre e r k t w) :=
  ⟨(measurable_blochFibre hr ht w).aestronglyMeasurable,
    (lintegral_enorm_blochFibre_le hr ht w).trans_lt ENNReal.one_lt_top⟩

/-- **The twisted heat semigroup on the configurations**:
`∫ (g_s e^{i⟨w, ·⟩})^♯(c - c'') (g_t e^{i⟨w, ·⟩})^♯(c'') dc'' = (g_{s+t} e^{i⟨w, ·⟩})^♯(c)`. -/
theorem integral_blochFibre_mul (hr : 0 < r) {s t : ℝ≥0} (hs : s ≠ 0) (ht : t ≠ 0)
    (w : CubicalCell X ι k → ℝ) (c : Configuration e r k) :
    ∫ c'', blochFibre e r k s w (c - c'') * blochFibre e r k t w c'' =
      blochFibre e r k (s + t) w c := by
  have hsub := measurable_sub_configuration (e := e) (k := k) hr.ne'
  have hφ : Measurable fun c'' ↦ blochFibre e r k s w (c - c'') :=
    (measurable_blochFibre hr hs w).comp (hsub.comp (measurable_const.prodMk measurable_id))
  have hint : ∫⁻ x, ‖blochGaussian k t w x‖ₑ ≠ ∞ := by
    simp only [enorm_blochGaussian]
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · exact ENNReal.ofReal_ne_top
    · exact Integrable.fintype_prod (f := fun _ ↦ ProbabilityTheory.gaussianPDFReal 0 t)
        fun _ ↦ ProbabilityTheory.integrable_gaussianPDFReal 0 t
    · exact ae_of_all _ fun x ↦ Finset.prod_nonneg fun b _ ↦
        ProbabilityTheory.gaussianPDFReal_nonneg _ _ _
  have h1 := integral_mul_cfibreDensity hr hφ (C := ((√(2 * π * s))⁻¹ *
      (2 + √(2 * π * s) / r)) ^ Fintype.card (CubicalCell X ι k))
    (fun c'' ↦ (norm_blochFibre_le hr hs w _).trans (heatFibre_le hr hs _))
    (measurable_blochGaussian t w) hint fun c ↦ by
      rw [fibreDensity_enorm_blochGaussian]
      exact fibreDensity_heat_ne_top hr ht c
  change ∫ c'', blochFibre e r k s w (c - c'') * cfibreDensity e r k (blochGaussian k t w) c'' = _
  rw [h1]
  simp only [blochFibre, cfibreDensity_sub_realShift hr.ne']
  induction c using QuotientAddGroup.induction_on with
  | H p =>
    obtain ⟨A, z⟩ := p
    simp only [cfibreDensity_mk hr.ne']
    set G : (CubicalCell X ι k → ℤ) → (CubicalCell X ι k → ℝ) → ℂ := fun n x ↦
      (if (z : CubicalCell X ι (k + 1) → ℤ) = coboundary e k n then
        blochGaussian k s w ((fun b ↦ A b + r * n b) - x) else 0) * blochGaussian k t w x
      with hGdef
    have hG : ∀ x, (∑' n : CubicalCell X ι k → ℤ,
        if (z : CubicalCell X ι (k + 1) → ℤ) = coboundary e k n then
          blochGaussian k s w ((fun b ↦ A b + r * n b) - x) else 0) * blochGaussian k t w x =
        ∑' n, G n x := fun x ↦ by
      rw [← tsum_mul_right]
    simp only [hG]
    have hGm : ∀ n, AEStronglyMeasurable (G n) volume := fun n ↦ by
      refine Measurable.aestronglyMeasurable ?_
      simp only [hGdef]
      split_ifs
      · exact ((measurable_blochGaussian s w).comp (measurable_const.sub measurable_id)).mul
          (measurable_blochGaussian t w)
      · exact measurable_const.mul (measurable_blochGaussian t w)
    have hGn : ∀ n, ∫⁻ x, ‖G n x‖ₑ = if (z : CubicalCell X ι (k + 1) → ℤ) = coboundary e k n then
        ENNReal.ofReal (∏ b, ProbabilityTheory.gaussianPDFReal 0 (s + t) (A b + r * n b))
        else 0 := fun n ↦ by
      simp only [hGdef]
      split_ifs
      · simp only [enorm_mul, enorm_blochGaussian, Pi.sub_apply]
        exact ProbabilityTheory.lintegral_ofReal_prod_gaussianPDFReal_mul hs ht _
      · simp
    rw [integral_tsum hGm ?_]
    · refine tsum_congr fun n ↦ ?_
      simp only [hGdef]
      split_ifs
      · exact integral_blochGaussian_sub_mul hs ht w _
      · simp
    · simp only [hGn]
      have h2 := fibreDensity_heat_ne_top (e := e) (t := s + t) hr
        (fun h ↦ hs (add_eq_zero.1 h).1) ((A, z) : Configuration e r k)
      rw [fibreDensity_mk hr.ne'] at h2
      exact h2

end Bloch

/-! ### The half electric kernel -/

variable (e r k) in
/-- **The half electric kernel** `κ_{ζ, w} = gaugeAverage ζ (g_{1/2} e^{i⟨w, ·⟩})^♯`, the kernel of
`r^{-v/2} K_w^{1/2}` on the vectors of charge `ζ`, with the Bloch twist `w` (`blochFibre`; `w = 0`
gives the half heat kernel, [LP] `eq:slab-electric-square-root`; the twisted kernels are those of
[TP] `eq:interacting-zero-flux-Bloch`). -/
noncomputable def halfKernel (ζ : CubicalCell X ι k → ℤ) (w : CubicalCell X ι (k + 1) → ℝ)
    (c : Configuration e r (k + 1)) : ℂ :=
  gaugeAverage e r k ζ (blochFibre e r (k + 1) (1 / 2) w) c

variable (e r k) in
/-- **The electric kernel** `gaugeAverage ζ (g₁ e^{i⟨w, ·⟩})^♯`, the kernel of `r^{-v} K_w` on the
vectors of charge `ζ`, with the Bloch twist `w`. -/
noncomputable def electricKernel (ζ : CubicalCell X ι k → ℤ) (w : CubicalCell X ι (k + 1) → ℝ)
    (c : Configuration e r (k + 1)) : ℂ :=
  gaugeAverage e r k ζ (blochFibre e r (k + 1) 1 w) c

theorem measurable_halfKernel (hr : 0 < r) (ζ : CubicalCell X ι k → ℤ)
    (w : CubicalCell X ι (k + 1) → ℝ) : Measurable (halfKernel e r k ζ w) :=
  measurable_gaugeAverage hr ζ (measurable_blochFibre hr (by norm_num) w)

theorem measurable_electricKernel (hr : 0 < r) (ζ : CubicalCell X ι k → ℤ)
    (w : CubicalCell X ι (k + 1) → ℝ) : Measurable (electricKernel e r k ζ w) :=
  measurable_gaugeAverage hr ζ (measurable_blochFibre hr one_ne_zero w)

/-- **The half kernel is Hermitian**: `conj κ(c) = κ(-c)`. -/
theorem conj_halfKernel (hr : 0 < r) (ζ : CubicalCell X ι k → ℤ)
    (w : CubicalCell X ι (k + 1) → ℝ) (c : Configuration e r (k + 1)) :
    conj (halfKernel e r k ζ w c) = halfKernel e r k ζ w (-c) :=
  conj_gaugeAverage hr ζ (measurable_blochFibre hr (by norm_num) w)
    (fun c ↦ conj_blochFibre hr.ne' _ w c) c

/-- **`K_w^{1/2} K_w^{1/2} = K_w`** at the level of kernels: `∫ κ(c - c') κ(c') dc'` is the
electric kernel `gaugeAverage ζ (g₁ e^{i⟨w, ·⟩})^♯`. -/
theorem integral_halfKernel_mul_halfKernel (hr : 0 < r) (ζ : CubicalCell X ι k → ℤ)
    (w : CubicalCell X ι (k + 1) → ℝ) (c : Configuration e r (k + 1)) :
    ∫ c', halfKernel e r k ζ w (c - c') * halfKernel e r k ζ w c' =
      electricKernel e r k ζ w c := by
  have ht : (1 / 2 : ℝ≥0) ≠ 0 := by norm_num
  unfold halfKernel electricKernel
  rw [integral_gaugeAverage_mul_gaugeAverage hr ζ (measurable_blochFibre hr ht w)
    (measurable_blochFibre hr ht w) (integrable_blochFibre hr ht w)
    (fun c ↦ (norm_blochFibre_le hr ht w c).trans (heatFibre_le hr ht c))]
  congr 1
  funext x
  rw [integral_blochFibre_mul hr ht ht, show (1 / 2 + 1 / 2 : ℝ≥0) = 1 by norm_num]

end AbelianGauge
