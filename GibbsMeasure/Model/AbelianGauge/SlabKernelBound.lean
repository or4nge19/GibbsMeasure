/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SlabTrace
public import GibbsMeasure.Model.ChamberLawGaussianDomination

/-!
# The Hilbert–Schmidt bound of the slab kernels of one step

For a slab of one step (`SlabData e' r 0`: the lower slice `x`, the upper slice `x'`, the
temporal phases and the electric field of the step), the interior variables are the temporal
potentials `a` and the electric integers `k` of the step. If a slab integrand is dominated by the
Maxwell weights of its lower slice and of its electric field,

`‖G(D)_{I' I}‖ ≤ C e^{-‖F(x)‖²/2} e^{-‖F^el‖²/2}`,

then its absolute slab kernel is at most `C e^{-‖F(x)‖²/2} ∫_a g^♯(x' - x - [d a, 0]) da`, `g^♯`
the fibre density of the electric Gaussian (`slabAbsKernel_le`, the pointwise part of
[LP] `eq:slab-kernel-bound` in the coordinate case).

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
/-- **The absolute slab kernel of a Gaussian-dominated slab integrand of one step**:
`∫_{(a, k) closed} ‖G_{I' I}‖ ≤ C e^{-‖F(x)‖²/2} ∫_a g^♯(x' - x - [d a, 0]) da`. -/
theorem slabAbsKernel_le (hr : 0 < r) {G : SlabData e' r 0 → Matrix J J ℂ} {C : ℝ≥0∞}
    (hle : ∀ D I' I, ‖G D I' I‖ₑ ≤
      C * ENNReal.ofReal (Real.exp (-(∑ q, fieldStrength e' r 1 (D.1 0) q ^ 2) / 2)) *
        ENNReal.ofReal (Real.exp (-(∑ b, D.2.2 0 b ^ 2) / 2)))
    (p : (Configuration e' r 1 × J) × (Configuration e' r 1 × J)) :
    slabAbsKernel G p ≤
      C * ENNReal.ofReal (Real.exp (-(∑ q, fieldStrength e' r 1 p.2.1 q ^ 2) / 2)) *
        ∫⁻ a, fibreDensity e' r 1 (fun v ↦ ENNReal.ofReal (Real.exp (-(∑ b, v b ^ 2) / 2)))
          (p.1.1 - p.2.1 - realShift e' r 1 (coboundary e' 0 a))
          ∂(Measure.pi fun _ ↦ boxMeasure₁ r) := by
  classical
  have := sigmaFinite_timeMeasure (e' := e') hr
  obtain ⟨⟨x', I'⟩, ⟨x, I⟩⟩ := p
  set g := ENNReal.ofReal (Real.exp (-(∑ q, fieldStrength e' r 1 x q ^ 2) / 2))
  set h : (CubicalCell Y (Fin n) 1 → ℝ) → ℝ≥0∞ := fun v ↦
    ENNReal.ofReal (Real.exp (-(∑ b, v b ^ 2) / 2))
  have hh : Measurable h := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    ((Finset.measurable_sum _ fun b _ ↦ (measurable_pi_apply b).pow_const 2).neg.div_const 2))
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

end AbelianGauge
