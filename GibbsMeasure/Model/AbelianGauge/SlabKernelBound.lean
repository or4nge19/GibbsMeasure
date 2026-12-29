/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SlabTrace
public import GibbsMeasure.Model.ChamberLawGaussianDomination
public import GibbsMeasure.Mathlib.MeasureTheory.Constructions.PiWithDensity

/-!
# The Hilbert–Schmidt bound of the slab kernels of one step

For a slab of one step (`SlabData e' r 0`: the lower slice `x`, the upper slice `x'`, the
temporal phases and the electric field of the step), the interior variables are the temporal
potentials `a` and the electric integers `k` of the step. If a slab integrand is dominated by the
Maxwell weights of its lower slice and of its electric field,

`‖G(D)_{I' I}‖ ≤ C e^{-‖F(x)‖²/2} e^{-‖F^el‖²/2}`,

then its absolute slab kernel is at most `C e^{-‖F(x)‖²/2} ∫_a g^♯(x' - x - [d a, 0]) da`, `g^♯`
the fibre density of the electric Gaussian (`slabAbsKernel_le`), and it is square integrable
(`lintegral_slabAbsKernel_sq_ne_top`): the fibre density is bounded and integrable
(`fibreDensity_gaussian_le`, `lintegral_stepHeat`), and the magnetic Gaussian is integrable over
all the flux sectors of the slice. This is [LP] `eq:slab-kernel-bound` in the coordinate case:
`𝔖[G]` is Hilbert–Schmidt (`hasL2Kernel_slabOp`).

The electric weight may be any integrable weight `h` with bounded fibre density (`stepHeat h`,
`lintegral_slabAbsKernel_sq_ne_top_of_le`), in particular a Gaussian `e^{-∑_b a_b v_b²}` with
coefficients `a_b ≥ a₀ > 0` (`gaussWeight`, `fibreDensity_gaussWeight_le`,
`lintegral_gaussWeight_lt_top`): with the magnetic Gaussian `e^{-ε ‖F‖²}` of any width, integrable
over all flux sectors (`lintegral_exp_neg_mul_sum_sq_fieldStrength_le`), these weaker Gaussians
absorb integrands of polynomial growth in the field strength.

## References

* [LP] *Infinite-lattice reflection positivity for lattice QED in three dimensions* (paper host,
  `LPM1`), §4 Proposition `thm:slab-operators`, `eq:slab-kernel-bound`.
-/

@[expose] public section

open MeasureTheory CubicalCochain CubicalCell Set
open scoped ENNReal

namespace AbelianGauge

variable {Y : Type*} [AddCommGroup Y] [Fintype Y] {n : ℕ} {e' : Fin n → Y} {r : ℝ}

/-! ### The data of a slab of one step -/

section OneStep

omit [Fintype Y] in
@[simp]
theorem slabSlices_zero {L : ℕ} (x : Configuration e' r 1) (w : SlabVar e' r L)
    (x' : Configuration e' r 1) : slabSlices x w x' 0 = x :=
  rfl

omit [Fintype Y] in
@[simp]
theorem slabSlices_last {L : ℕ} (x : Configuration e' r 1) (w : SlabVar e' r L)
    (x' : Configuration e' r 1) : slabSlices x w x' (Fin.last (L + 1)) = x' := by
  simp [slabSlices]

omit [Fintype Y] in
/-- **A slab of one step is closed if and only if its step is closed.** -/
theorem isClosedSlab_zero_iff (x : Configuration e' r 1) (w : SlabVar e' r 0)
    (x' : Configuration e' r 1) : IsClosedSlab e' r x w x' ↔ IsStep e' r x x' w.1.2 := by
  constructor
  · intro h
    exact h 0
  · intro h l
    obtain rfl : l = 0 := Fin.ext (by omega)
    exact h

omit [Fintype Y] in
theorem slabData_zero_fst (x : Configuration e' r 1) (w : SlabVar e' r 0)
    (x' : Configuration e' r 1) : (slabData x w x').1 0 = x :=
  rfl

omit [Fintype Y] in
theorem slabData_zero_electric (x : Configuration e' r 1) (w : SlabVar e' r 0)
    (x' : Configuration e' r 1) : (slabData x w x').2.2 0 = stepField e' r x x' w.1.1 w.1.2 :=
  rfl

end OneStep

/-! ### The bound of the absolute kernel -/

section Bound

variable {J : Type*} [MeasurableSpace J] [MeasurableSingletonClass J]

omit [MeasurableSpace J] [MeasurableSingletonClass J] in
/-- **The absolute slab kernel of a slab integrand of one step dominated by a weight `ω` of its
lower slice and a weight `h` of its electric field** (the Maxwell weight
`h(v) = e^{-‖v‖²/2}`, or a weaker Gaussian for integrands of polynomial growth):
`∫_{(a, k) closed} ‖G_{I' I}‖ ≤ C ω(x) ∫_a h^♯(x' - x - [d a, 0]) da`. -/
theorem slabAbsKernel_le (hr : 0 < r) {G : SlabData e' r 0 → Matrix J J ℂ} {C : ℝ≥0∞}
    {ω : Configuration e' r 1 → ℝ≥0∞} {h : (CubicalCell Y (Fin n) 1 → ℝ) → ℝ≥0∞}
    (hh : Measurable h) (hle : ∀ D I' I, ‖G D I' I‖ₑ ≤ C * ω (D.1 0) * h (D.2.2 0))
    (p : (Configuration e' r 1 × J) × (Configuration e' r 1 × J)) :
    slabAbsKernel G p ≤
      C * ω p.2.1 *
        ∫⁻ a, fibreDensity e' r 1 h (p.1.1 - p.2.1 - realShift e' r 1 (coboundary e' 0 a))
          ∂(Measure.pi fun _ ↦ boxMeasure₁ r) := by
  classical
  have := sigmaFinite_timeMeasure (e' := e') hr
  obtain ⟨⟨x', I'⟩, ⟨x, I⟩⟩ := p
  set g := ω x
  set F : (CubicalCell Y (Fin n) 0 → ℝ) × (CubicalCell Y (Fin n) 1 → ℤ) → ℝ≥0∞ := fun u ↦
    if IsStep e' r x x' u.2 then h (stepField e' r x x' u.1 u.2) else 0
  have hF : Measurable F := by
    refine Measurable.ite ?_ (hh.comp ?_) measurable_const
    · exact (measurableSet_isStep (e' := e') hr.ne').preimage
        (f := fun u : (CubicalCell Y (Fin n) 0 → ℝ) × (CubicalCell Y (Fin n) 1 → ℤ) ↦
          ((x, x'), u.2)) (by fun_prop)
    · exact (measurable_stepField (e' := e') hr.ne').comp
        (f := fun u : (CubicalCell Y (Fin n) 0 → ℝ) × (CubicalCell Y (Fin n) 1 → ℤ) ↦
          ((x, x'), u)) (by fun_prop)
  calc slabAbsKernel G ((x', I'), (x, I))
      ≤ ∫⁻ w, C * g * F w.1 ∂slabMeasure e' r 0 := lintegral_mono fun w ↦ by
        by_cases hw : IsClosedSlab e' r x w x'
        · rw [indicator_of_mem (show w ∈ {w | IsClosedSlab e' r x w x'} from hw)]
          have hs : IsStep e' r x x' w.1.2 := (isClosedSlab_zero_iff x w x').1 hw
          simp only [F, hs, ite_true]
          have := hle (slabData x w x') I' I
          rwa [slabData_zero_fst, slabData_zero_electric] at this
        · rw [indicator_of_notMem (show w ∉ {w | IsClosedSlab e' r x w x'} from hw)]
          exact zero_le
    _ = C * g * ∫⁻ u, F u ∂((Measure.pi fun _ ↦ boxMeasure₁ r).prod Measure.count) := by
        rw [lintegral_const_mul (μ := slabMeasure e' r 0) (C * g)
          (f := fun w : SlabVar e' r 0 ↦ F w.1) (hF.comp measurable_fst)]
        congr 1
        have h1 := lintegral_prod_mul (μ := (Measure.pi fun _ ↦ boxMeasure₁ r).prod
          Measure.count) (ν := Measure.pi fun _ : Fin 0 ↦ timeMeasure e' r) hF.aemeasurable
          (aemeasurable_const (b := (1 : ℝ≥0∞)))
        simp only [mul_one, lintegral_const, Measure.pi_univ, Finset.univ_eq_empty,
          Finset.prod_empty] at h1
        exact h1
    _ = C * g * ∫⁻ a, fibreDensity e' r 1 h (x' - x - realShift e' r 1 (coboundary e' 0 a))
          ∂(Measure.pi fun _ ↦ boxMeasure₁ r) := by
        rw [lintegral_prod _ hF.aemeasurable]
        congr 1
        refine lintegral_congr fun a ↦ ?_
        rw [lintegral_count, ← tsum_isStep_eq_fibreDensity hr.ne' h x x' a]

end Bound

/-! ### The electric Gaussian -/

section Gaussian

variable {X ι : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι] {e : ι → X}
  {k : ℕ}

omit [AddCommGroup X] [LinearOrder ι] in
theorem ofReal_exp_neg_sum_sq_eq_prod (v : CubicalCell X ι k → ℝ) :
    ENNReal.ofReal (Real.exp (-(∑ b, v b ^ 2) / 2)) =
      ∏ b, ENNReal.ofReal (Real.exp (-(1 / 2) * v b ^ 2)) := by
  rw [← ENNReal.ofReal_prod_of_nonneg fun b _ ↦ (Real.exp_pos _).le, ← Real.exp_sum]
  congr 2
  rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun b _ ↦ by ring

/-- **The fibre density of the Gaussian is bounded**: `g^♯ ≤ (2 + √(2π)/r)^{#cells}`. -/
theorem fibreDensity_gaussian_le (hr : 0 < r) (c : Configuration e r k) :
    fibreDensity e r k (fun v ↦ ENNReal.ofReal (Real.exp (-(∑ b, v b ^ 2) / 2))) c ≤
      ENNReal.ofReal (2 + √(Real.pi / (1 / 2)) / r) ^ Fintype.card (CubicalCell X ι k) := by
  simp only [ofReal_exp_neg_sum_sq_eq_prod]
  exact fibreDensity_le_prod hr.ne' (fun _ y ↦ ENNReal.ofReal (Real.exp (-(1 / 2) * y ^ 2)))
    (fun _ y ↦ ENNReal.tsum_ofReal_exp_neg_mul_add_mul_intCast_sq_le (by norm_num) hr y) c

omit [AddCommGroup X] [LinearOrder ι] in
/-- **The Gaussian on the real cochains has finite integral.** -/
theorem lintegral_ofReal_exp_neg_sum_sq_lt_top :
    ∫⁻ v : CubicalCell X ι k → ℝ, ENNReal.ofReal (Real.exp (-(∑ b, v b ^ 2) / 2)) < ⊤ := by
  simp only [ofReal_exp_neg_sum_sq_eq_prod]
  rw [volume_pi, lintegral_pi_prod (fun _ ↦ volume)
    (g := fun _ y ↦ ENNReal.ofReal (Real.exp (-(1 / 2) * y ^ 2))) fun _ ↦
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul (measurable_id.pow_const 2)))]
  exact ENNReal.prod_lt_top fun _ _ ↦
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).lintegral_lt_top

/-- **The Gaussian weight with coefficients `a`**: `v ↦ e^{-∑_b a_b v_b²}`. -/
noncomputable def gaussWeight (a : CubicalCell X ι k → ℝ) (v : CubicalCell X ι k → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-∑ b, a b * v b ^ 2))

omit [AddCommGroup X] [LinearOrder ι] in
theorem gaussWeight_eq_prod (a v : CubicalCell X ι k → ℝ) :
    gaussWeight a v = ∏ b, ENNReal.ofReal (Real.exp (-(a b) * v b ^ 2)) := by
  rw [gaussWeight, ← ENNReal.ofReal_prod_of_nonneg fun b _ ↦ (Real.exp_pos _).le, ← Real.exp_sum]
  congr 2
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun b _ ↦ by ring

omit [AddCommGroup X] [LinearOrder ι] in
/-- The Maxwell weight is the Gaussian weight with coefficients `1/2`. -/
theorem gaussWeight_half (v : CubicalCell X ι k → ℝ) :
    gaussWeight (fun _ ↦ 1 / 2) v = ENNReal.ofReal (Real.exp (-(∑ b, v b ^ 2) / 2)) := by
  rw [gaussWeight, neg_div, Finset.sum_div]
  congr 3
  exact Finset.sum_congr rfl fun b _ ↦ by ring

omit [AddCommGroup X] [LinearOrder ι] in
theorem measurable_gaussWeight (a : CubicalCell X ι k → ℝ) : Measurable (gaussWeight a) :=
  ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (Finset.measurable_sum _ fun b _ ↦
    measurable_const.mul ((measurable_pi_apply b).pow_const 2)).neg)

/-- **The fibre density of a Gaussian weight is bounded**: for coefficients `a_b ≥ a₀ > 0`,
`(e^{-∑ a_b v_b²})^♯ ≤ (2 + √(π/a₀)/r)^{#cells}`. -/
theorem fibreDensity_gaussWeight_le (hr : 0 < r) {a : CubicalCell X ι k → ℝ} {a₀ : ℝ}
    (ha₀ : 0 < a₀) (ha : ∀ b, a₀ ≤ a b) (c : Configuration e r k) :
    fibreDensity e r k (gaussWeight a) c ≤
      ENNReal.ofReal (2 + √(Real.pi / a₀) / r) ^ Fintype.card (CubicalCell X ι k) := by
  rw [show gaussWeight a = fun v ↦ ∏ b, ENNReal.ofReal (Real.exp (-(a b) * v b ^ 2)) from
    funext (gaussWeight_eq_prod a)]
  refine fibreDensity_le_prod hr.ne' (fun b y ↦ ENNReal.ofReal (Real.exp (-(a b) * y ^ 2)))
    (fun b y ↦ ?_) c
  refine (ENNReal.tsum_le_tsum fun j ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)).trans
    (ENNReal.tsum_ofReal_exp_neg_mul_add_mul_intCast_sq_le ha₀ hr y)
  have := ha b
  nlinarith [sq_nonneg (y + r * j)]

omit [AddCommGroup X] [LinearOrder ι] in
/-- **A Gaussian weight with positive coefficients has finite integral.** -/
theorem lintegral_gaussWeight_lt_top {a : CubicalCell X ι k → ℝ} (ha : ∀ b, 0 < a b) :
    ∫⁻ v : CubicalCell X ι k → ℝ, gaussWeight a v < ⊤ := by
  simp only [gaussWeight_eq_prod]
  rw [volume_pi, lintegral_pi_prod (fun _ ↦ volume)
    (g := fun b y ↦ ENNReal.ofReal (Real.exp (-(a b) * y ^ 2))) fun _ ↦
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul (measurable_id.pow_const 2)))]
  exact ENNReal.prod_lt_top fun b _ ↦ (integrable_exp_neg_mul_sq (ha b)).lintegral_lt_top

end Gaussian

/-! ### The Hilbert–Schmidt bound -/

section HilbertSchmidt

variable {J : Type*} [Finite J] [MeasurableSpace J] [MeasurableSingletonClass J]

variable {h : (CubicalCell Y (Fin n) 1 → ℝ) → ℝ≥0∞}

variable (h) in
/-- The electric heat integral of a step from `x` to `x'` for the electric weight `h`:
`∫_a h^♯(x' - x - [d a, 0]) da`. -/
noncomputable def stepHeat (x x' : Configuration e' r 1) : ℝ≥0∞ :=
  ∫⁻ a, fibreDensity e' r 1 h (x' - x - realShift e' r 1 (coboundary e' 0 a))
    ∂(Measure.pi fun _ ↦ boxMeasure₁ r)

theorem measurable_stepHeat_integrand (hr : 0 < r) (hh : Measurable h) :
    Measurable fun q : (Configuration e' r 1 × Configuration e' r 1) ×
        (CubicalCell Y (Fin n) 0 → ℝ) ↦
      fibreDensity e' r 1 h (q.1.2 - q.1.1 - realShift e' r 1 (coboundary e' 0 q.2)) := by
  have hsub := measurable_sub_configuration (e := e') (k := 1) hr.ne'
  have hcob : Measurable (coboundary (R := ℝ) e' 0) :=
    (coboundaryₗ ℝ (R := ℝ) e' 0).continuous_of_finiteDimensional.measurable
  have h1 : Measurable fun q : (Configuration e' r 1 × Configuration e' r 1) ×
      (CubicalCell Y (Fin n) 0 → ℝ) ↦ q.1.2 - q.1.1 :=
    hsub.comp (f := fun q : (Configuration e' r 1 × Configuration e' r 1) ×
      (CubicalCell Y (Fin n) 0 → ℝ) ↦ (q.1.2, q.1.1)) (by fun_prop)
  have h2 : Measurable fun q : (Configuration e' r 1 × Configuration e' r 1) ×
      (CubicalCell Y (Fin n) 0 → ℝ) ↦ realShift e' r 1 (coboundary e' 0 q.2) :=
    (measurable_realShift (e := e') (r := r) (k := 1)).comp (hcob.comp measurable_snd)
  exact (measurable_fibreDensity hh).comp (hsub.comp (h1.prodMk h2))

/-- The step heat integral is bounded: `∫_a h^♯ ≤ A r^{#Y⁰}` if `h^♯ ≤ A`. -/
theorem stepHeat_le {A : ℝ≥0∞} (hA : ∀ c, fibreDensity e' r 1 h c ≤ A)
    (x x' : Configuration e' r 1) :
    stepHeat h x x' ≤ A * (Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r) univ := by
  rw [stepHeat, ← lintegral_const]
  exact lintegral_mono fun a ↦ hA _

/-- **The step heat integral over the upper slice** is `r^{#Y⁰} ∫ g`, for every lower slice. -/
theorem lintegral_stepHeat (hr : 0 < r) (hh : Measurable h) (x : Configuration e' r 1) :
    ∫⁻ x', stepHeat h x x' = (Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r) univ *
      ∫⁻ v : CubicalCell Y (Fin n) 1 → ℝ, h v := by
  have := sigmaFinite_volume_configuration (e := e') (k := 1) hr
  have hm := measurable_stepHeat_integrand (e' := e') hr hh
  simp only [stepHeat]
  have hm' : AEMeasurable (Function.uncurry fun (x' : Configuration e' r 1)
      (a : CubicalCell Y (Fin n) 0 → ℝ) ↦ fibreDensity e' r 1 h
        (x' - x - realShift e' r 1 (coboundary e' 0 a)))
      ((volume : Measure (Configuration e' r 1)).prod
        (Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r)) :=
    (hm.comp (f := fun q : Configuration e' r 1 × (CubicalCell Y (Fin n) 0 → ℝ) ↦
      ((x, q.1), q.2)) (by fun_prop)).aemeasurable
  rw [lintegral_lintegral_swap hm', mul_comm, ← lintegral_const]
  refine lintegral_congr fun a ↦ ?_
  have hmp := measurePreserving_add_right (e := e') (k := 1) hr
    (-(x + realShift e' r 1 (coboundary e' 0 a)))
  have h1 : ∀ x', x' - x - realShift e' r 1 (coboundary e' 0 a) =
      x' + -(x + realShift e' r 1 (coboundary e' 0 a)) := fun x' ↦ by abel
  simp only [h1]
  rw [hmp.lintegral_comp (f := fibreDensity e' r 1 _) (measurable_fibreDensity hh),
    lintegral_fibreDensity hr hh]

theorem measurable_stepHeat (hr : 0 < r) (hh : Measurable h) :
    Measurable fun q : Configuration e' r 1 × Configuration e' r 1 ↦ stepHeat h q.1 q.2 :=
  (measurable_stepHeat_integrand (e' := e') hr hh).lintegral_prod_right'

omit [MeasurableSingletonClass J] in
/-- An integral over the slice space of a function of the configuration alone. -/
theorem lintegral_sliceMeasure_fst (hr : 0 < r) {f : Configuration e' r 1 → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ q, f q.1 ∂sliceMeasure e' r 1 J = (∫⁻ x, f x) * Measure.count (univ : Set J) := by
  have := sigmaFinite_volume_configuration (e := e') (k := 1) hr
  have h := lintegral_prod_mul (μ := (volume : Measure (Configuration e' r 1)))
    (ν := (Measure.count : Measure J)) hf.aemeasurable (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [mul_one, lintegral_const, one_mul] at h
  exact h

/-- **A kernel dominated by a weight of the lower slice times a bounded heat kernel of finite
mass is square integrable**: if `K((x', I'), (x, I)) ≤ C ω(x) φ(x, x')` with `φ ≤ A` and
`∫ φ(x, x') dx' ≤ B` for every `x`, and `ω` is square integrable, then `∫ K² < ∞`. -/
theorem lintegral_sq_ne_top_of_le_heat (hr : 0 < r)
    {K : (Configuration e' r 1 × J) × (Configuration e' r 1 × J) → ℝ≥0∞} {C : ℝ≥0∞}
    (hC : C ≠ ⊤) {ω : Configuration e' r 1 → ℝ≥0∞} (hω : Measurable ω)
    (hωi : ∫⁻ x, ω x ^ 2 ≠ ⊤) {φ : Configuration e' r 1 → Configuration e' r 1 → ℝ≥0∞}
    (hφ : Measurable (Function.uncurry φ)) {A B : ℝ≥0∞} (hA : A ≠ ⊤) (hB : B ≠ ⊤)
    (hφA : ∀ x x', φ x x' ≤ A) (hφB : ∀ x, ∫⁻ x', φ x x' ≤ B)
    (hK : ∀ p, K p ≤ C * ω p.2.1 * φ p.2.1 p.1.1) :
    ∫⁻ p, K p ^ 2 ∂((sliceMeasure e' r 1 J).prod (sliceMeasure e' r 1 J)) ≠ ⊤ := by
  have := sigmaFinite_volume_configuration (e := e') (k := 1) hr
  have := sigmaFinite_sliceMeasure (e := e') (k := 1) (I := J) hr
  set g : Configuration e' r 1 → ℝ≥0∞ := fun x ↦ ω x ^ 2 with hgdef
  have hg : Measurable g := hω.pow_const 2
  have hgi : ∫⁻ x, g x ≠ ⊤ := hωi
  set cJ := Measure.count (univ : Set J)
  have hcJ : cJ ≠ ⊤ := by
    have := Fintype.ofFinite J
    simp [cJ, Measure.count_univ]
  set ψ : Configuration e' r 1 → Configuration e' r 1 → ℝ≥0∞ := fun x x' ↦
    C ^ 2 * A * (g x * φ x x')
  have hψ : Measurable (Function.uncurry ψ) :=
    measurable_const.mul ((hg.comp measurable_fst).mul hφ)
  have hfin : (∫⁻ x', (∫⁻ x, ψ x x') * cJ) * cJ ≠ ⊤ := by
      refine ENNReal.mul_ne_top ?_ hcJ
      have hm : Measurable fun x' : Configuration e' r 1 ↦ ∫⁻ x, ψ x x' :=
        hψ.lintegral_prod_left'
      rw [lintegral_mul_const _ hm]
      refine ENNReal.mul_ne_top ?_ hcJ
      rw [← lintegral_lintegral_swap (μ := (volume : Measure (Configuration e' r 1)))
        (ν := (volume : Measure (Configuration e' r 1))) (f := ψ) hψ.aemeasurable]
      refine ne_top_of_le_ne_top (b := C ^ 2 * A * B * ∫⁻ x, g x) (ENNReal.mul_ne_top
        (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top hC) hA) hB) hgi) ?_
      rw [← lintegral_const_mul _ hg]
      refine lintegral_mono fun x ↦ ?_
      simp only [ψ]
      have hm2 : Measurable fun y : Configuration e' r 1 ↦ φ x y :=
        hφ.comp (f := fun x' : Configuration e' r 1 ↦ (x, x')) (by fun_prop)
      rw [lintegral_const_mul (C ^ 2 * A) (f := fun y ↦ g x * φ x y) (hm2.const_mul _),
        lintegral_const_mul (g x) hm2]
      calc C ^ 2 * A * (g x * ∫⁻ y, φ x y) ≤ C ^ 2 * A * (g x * B) := by gcongr; exact hφB x
        _ = _ := by ring
  refine ne_top_of_le_ne_top hfin ?_
  calc ∫⁻ p, K p ^ 2 ∂((sliceMeasure e' r 1 J).prod (sliceMeasure e' r 1 J))
      ≤ ∫⁻ p, ψ p.2.1 p.1.1 ∂((sliceMeasure e' r 1 J).prod (sliceMeasure e' r 1 J)) :=
        lintegral_mono fun p ↦ by
          have h2 : φ p.2.1 p.1.1 ^ 2 ≤ A * φ p.2.1 p.1.1 := by
            rw [sq]
            exact mul_le_mul_left (hφA _ _) _
          calc K p ^ 2 ≤ (C * ω p.2.1 * φ p.2.1 p.1.1) ^ 2 := pow_le_pow_left₀ zero_le (hK p) 2
            _ = C ^ 2 * g p.2.1 * φ p.2.1 p.1.1 ^ 2 := by simp only [g]; ring
            _ ≤ C ^ 2 * g p.2.1 * (A * φ p.2.1 p.1.1) := mul_le_mul_right h2 _
            _ = ψ p.2.1 p.1.1 := by simp only [ψ]; ring
    _ = ∫⁻ q', ∫⁻ q, ψ q.1 q'.1 ∂sliceMeasure e' r 1 J ∂sliceMeasure e' r 1 J :=
        lintegral_prod _ (hψ.comp (f := fun p : (Configuration e' r 1 × J) ×
          (Configuration e' r 1 × J) ↦ (p.2.1, p.1.1)) (by fun_prop)).aemeasurable
    _ = ∫⁻ q', (∫⁻ x, ψ x q'.1) * cJ ∂sliceMeasure e' r 1 J := lintegral_congr fun q' ↦
        lintegral_sliceMeasure_fst hr (hψ.comp (f := fun x : Configuration e' r 1 ↦ (x, q'.1))
          (by fun_prop))
    _ = (∫⁻ x', (∫⁻ x, ψ x x') * cJ) * cJ := lintegral_sliceMeasure_fst hr
        ((hψ.lintegral_prod_left').mul_const _)

/-- **The slab operator of a dominated one-step slab integrand is Hilbert–Schmidt**: if
`‖G(D)_{I' I}‖ ≤ C ω(x) h(F^el)` with `C < ∞`, `x` the lower slice, the weight `ω` of the slices
square integrable, and the electric weight `h` integrable with bounded fibre density, the
absolute slab kernel is square integrable. -/
theorem lintegral_slabAbsKernel_sq_ne_top_of_le (hr : 0 < r) {G : SlabData e' r 0 → Matrix J J ℂ}
    {C : ℝ≥0∞} (hC : C ≠ ⊤) {ω : Configuration e' r 1 → ℝ≥0∞} (hω : Measurable ω)
    (hωi : ∫⁻ x, ω x ^ 2 ≠ ⊤) (hh : Measurable h) {A : ℝ≥0∞} (hAt : A ≠ ⊤)
    (hA : ∀ c, fibreDensity e' r 1 h c ≤ A) (hhi : ∫⁻ v, h v ≠ ⊤)
    (hle : ∀ D I' I, ‖G D I' I‖ₑ ≤ C * ω (D.1 0) * h (D.2.2 0)) :
    ∫⁻ p, slabAbsKernel G p ^ 2 ∂((sliceMeasure e' r 1 J).prod (sliceMeasure e' r 1 J)) ≠ ⊤ := by
  have hvol : (Measure.pi fun _ : CubicalCell Y (Fin n) 0 ↦ boxMeasure₁ r) univ ≠ ⊤ := by
    rw [Measure.pi_univ]
    exact ENNReal.prod_ne_top fun _ _ ↦ by simp [boxMeasure₁]
  exact lintegral_sq_ne_top_of_le_heat hr hC hω hωi (measurable_stepHeat hr hh)
    (ENNReal.mul_ne_top hAt hvol) (ENNReal.mul_ne_top hvol hhi) (stepHeat_le hA)
    (fun x ↦ (lintegral_stepHeat hr hh x).le) (slabAbsKernel_le hr hh hle)

/-- **The slab operator of a Gaussian-dominated one-step slab integrand is Hilbert–Schmidt**
([LP] `eq:slab-kernel-bound`, coordinate case): if
`‖G(D)_{I' I}‖ ≤ C e^{-‖F(x)‖²/4} e^{-‖F^el‖²/2}` with `C < ∞`, `x` the lower slice, the absolute
slab kernel is square integrable. The magnetic weight `e^{-‖F(x)‖²/4}` is the square root of
the Maxwell weight: it bounds both the full weight of the lower slice and the symmetric split
`e^{-‖F(x)‖²/4} e^{-‖F(x')‖²/4}` of the weights of the two mirrors. -/
theorem lintegral_slabAbsKernel_sq_ne_top (hr : 0 < r) {G : SlabData e' r 0 → Matrix J J ℂ}
    {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hle : ∀ D I' I, ‖G D I' I‖ₑ ≤
      C * ENNReal.ofReal (Real.exp (-(∑ q, fieldStrength e' r 1 (D.1 0) q ^ 2) / 4)) *
        ENNReal.ofReal (Real.exp (-(∑ b, D.2.2 0 b ^ 2) / 2))) :
    ∫⁻ p, slabAbsKernel G p ^ 2 ∂((sliceMeasure e' r 1 J).prod (sliceMeasure e' r 1 J)) ≠ ⊤ := by
  have hsq (x : Configuration e' r 1) :
      ENNReal.ofReal (Real.exp (-(∑ q, fieldStrength e' r 1 x q ^ 2) / 4)) ^ 2 =
        ENNReal.ofReal (Real.exp (-(∑ q, fieldStrength e' r 1 x q ^ 2) / 2)) := by
    rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
    congr 2
    ring
  refine lintegral_slabAbsKernel_sq_ne_top_of_le hr hC
    (ω := fun x ↦ ENNReal.ofReal (Real.exp (-(∑ q, fieldStrength e' r 1 x q ^ 2) / 4))) ?_ ?_
    (h := fun v ↦ ENNReal.ofReal (Real.exp (-(∑ b, v b ^ 2) / 2)))
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ((Finset.measurable_sum _
      fun b _ ↦ (measurable_pi_apply b).pow_const 2).neg.div_const 2)))
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (fibreDensity_gaussian_le hr)
    (lintegral_ofReal_exp_neg_sum_sq_lt_top (X := Y) (ι := Fin n) (k := 1)).ne hle
  · exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ((Finset.measurable_sum _
      fun q _ ↦ ((measurable_pi_apply q).comp measurable_fieldStrength).pow_const 2).neg.div_const
        4))
  · simp only [hsq]
    have := lintegral_exp_neg_sum_sq_fieldStrength_add_lt_top (e := e') (k := 1) hr 0
    simp only [Pi.zero_apply, add_zero] at this
    exact this.ne

/-- `e^{-a/2} ≤ e^{-a/4}` for `a ≥ 0`: a Maxwell weight is dominated by its square root. -/
theorem ofReal_exp_neg_sum_sq_div_two_le {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    ENNReal.ofReal (Real.exp (-(∑ q, v q ^ 2) / 2)) ≤
      ENNReal.ofReal (Real.exp (-(∑ q, v q ^ 2) / 4)) := by
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have := Finset.sum_nonneg fun q (_ : q ∈ Finset.univ) ↦ sq_nonneg (v q)
  linarith

end HilbertSchmidt

end AbelianGauge
