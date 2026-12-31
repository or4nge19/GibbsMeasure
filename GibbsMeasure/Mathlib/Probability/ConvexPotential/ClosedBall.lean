/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Calculus.TiltedIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Probability.Moments.Variance

/-!
# Tilted measures on growing balls

Let `ν` be a measure on a proper metric space, finite on compact sets and positive on open sets, and
`V` a continuous function. The probability measure on a ball with the density `exp (-V)` is
`(ν.restrict (closedBall x₀ R)).tilted (-V)`.

* `tendsto_integral_tilted_closedBall`: the means on growing balls converge to the mean under
  `ν.tilted (-V)`.
* `memLp_two_tilted_of_variance_le`: a continuous function whose variances on growing balls are
  bounded is square integrable.
* `tendsto_integral_tilted_neg_add_mul`: the means with the density `exp (-(V + η * q))`, for
  `0 ≤ q`, converge for `η → 0` to the mean with the density `exp (-V)`.
-/

public section

open Filter MeasureTheory Metric
open scoped ENNReal Topology

/-- The means under the tilted restrictions of a measure to exhausting sets converge to the mean
under the tilted measure. -/
theorem MeasureTheory.AECover.tendsto_integral_tilted {Ω α : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [NeZero μ] {l : Filter α} [l.IsCountablyGenerated] {s : α → Set Ω}
    (hs : AECover μ l s) {φ h : Ω → ℝ} (hφ : Integrable (fun x ↦ Real.exp (φ x)) μ)
    (hh : Integrable h (μ.tilted φ)) :
    Tendsto (fun a ↦ ∫ x, h x ∂(μ.restrict (s a)).tilted φ) l (𝓝 (∫ x, h x ∂μ.tilted φ)) := by
  have hh' : Integrable (fun x ↦ h x * Real.exp (φ x)) μ := by
    simpa only [smul_eq_mul, mul_comm] using (integrable_tilted_iff hφ h).mp hh
  simp only [integral_tilted_eq_div]
  exact (hs.integral_tendsto_of_countably_generated hh').div
    (hs.integral_tendsto_of_countably_generated hφ) (integral_exp_pos hφ).ne'

namespace ProbabilityTheory

/-! ### A small nonnegative term in the potential -/

section Perturbation

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {V q h : Ω → ℝ}

theorem integrable_mul_exp_neg_add_mul (hq : AEStronglyMeasurable q μ) (hq₀ : ∀ x, 0 ≤ q x)
    (hh : Integrable (fun x ↦ h x * Real.exp (-V x)) μ) {η : ℝ} (hη : 0 ≤ η) :
    Integrable (fun x ↦ h x * Real.exp (-(V x + η * q x))) μ := by
  have e : (fun x ↦ h x * Real.exp (-(V x + η * q x))) =
      fun x ↦ h x * Real.exp (-V x) * Real.exp (-(η * q x)) := funext fun x ↦ by
    rw [mul_assoc, ← Real.exp_add, neg_add]
  rw [e]
  refine hh.norm.mono' (hh.aestronglyMeasurable.mul
    (Real.continuous_exp.comp_aestronglyMeasurable (hq.const_mul η).neg)) (ae_of_all _ fun x ↦ ?_)
  rw [norm_mul, Real.norm_eq_abs (Real.exp _), Real.abs_exp]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hη (hq₀ x))))

theorem integrable_tilted_neg_add_mul (hV : Integrable (fun x ↦ Real.exp (-V x)) μ)
    (hq : AEStronglyMeasurable q μ) (hq₀ : ∀ x, 0 ≤ q x)
    (hh : Integrable h (μ.tilted fun x ↦ -V x)) {η : ℝ} (hη : 0 ≤ η) :
    Integrable h (μ.tilted fun x ↦ -(V x + η * q x)) := by
  have h₁ := integrable_mul_exp_neg_add_mul (h := fun _ ↦ 1) (V := V) hq hq₀
    (by simpa only [one_mul] using hV) hη
  simp only [one_mul] at h₁
  have h₂ : Integrable (fun x ↦ h x * Real.exp (-V x)) μ := by
    simpa only [smul_eq_mul, mul_comm] using (integrable_tilted_iff hV h).mp hh
  refine (integrable_tilted_iff h₁ h).mpr ?_
  simpa only [smul_eq_mul, mul_comm] using integrable_mul_exp_neg_add_mul hq hq₀ h₂ hη

/-- The means with the density `exp (-(V + η * q))`, for `0 ≤ q`, converge for `η → 0`. -/
theorem tendsto_integral_tilted_neg_add_mul [NeZero μ]
    (hV : Integrable (fun x ↦ Real.exp (-V x)) μ) (hq : AEStronglyMeasurable q μ)
    (hq₀ : ∀ x, 0 ≤ q x) (hh : Integrable h (μ.tilted fun x ↦ -V x)) :
    Tendsto (fun η : ℝ ↦ ∫ x, h x ∂μ.tilted fun x ↦ -(V x + η * q x)) (𝓝[>] 0)
      (𝓝 (∫ x, h x ∂μ.tilted fun x ↦ -V x)) := by
  have key {u : Ω → ℝ} (hu : Integrable (fun x ↦ u x * Real.exp (-V x)) μ) :
      Tendsto (fun η : ℝ ↦ ∫ x, u x * Real.exp (-(V x + η * q x)) ∂μ) (𝓝[>] 0)
        (𝓝 (∫ x, u x * Real.exp (-V x) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖u x * Real.exp (-V x)‖)
      ?_ ?_ hu.norm (ae_of_all _ fun x ↦ ?_)
    · filter_upwards [self_mem_nhdsWithin] with η hη
      have hη : 0 < η := hη
      exact (integrable_mul_exp_neg_add_mul hq hq₀ hu hη.le).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with η hη
      have hη : 0 < η := hη
      refine ae_of_all _ fun x ↦ ?_
      rw [norm_mul, norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp, Real.abs_exp, Real.exp_le_exp]
      linarith [mul_nonneg hη.le (hq₀ x)]
    · have h : Continuous fun η : ℝ ↦ u x * Real.exp (-(V x + η * q x)) := by fun_prop
      simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  have hh' : Integrable (fun x ↦ h x * Real.exp (-V x)) μ := by
    simpa only [smul_eq_mul, mul_comm] using (integrable_tilted_iff hV h).mp hh
  have h₁ := key (u := fun _ ↦ 1) (by simpa only [one_mul] using hV)
  simp only [one_mul] at h₁
  simp only [integral_tilted_eq_div]
  exact (key hh').div h₁ (integral_exp_pos hV).ne'

end Perturbation

/-! ### Balls -/

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {ν : Measure X} {V h : X → ℝ} {R : ℝ}

theorem neZero_restrict_closedBall (ν : Measure X) [ν.IsOpenPosMeasure] (x₀ : X) (hR : 0 < R) :
    NeZero (ν.restrict (closedBall x₀ R)) :=
  ⟨by rw [Ne, Measure.restrict_eq_zero]; exact (measure_closedBall_pos ν x₀ hR).ne'⟩

variable [OpensMeasurableSpace X]

/-- The means on growing balls converge to the mean under the density `exp (-V)`. -/
theorem tendsto_integral_tilted_closedBall [ν.IsOpenPosMeasure] (x₀ : X)
    (hV : Integrable (fun x ↦ Real.exp (-V x)) ν) (hh : Integrable h (ν.tilted fun x ↦ -V x)) :
    Tendsto (fun R : ℝ ↦ ∫ x, h x ∂(ν.restrict (closedBall x₀ R)).tilted fun x ↦ -V x) atTop
      (𝓝 (∫ x, h x ∂ν.tilted fun x ↦ -V x)) :=
  have : Nonempty X := ⟨x₀⟩
  (aecover_closedBall (x := x₀) tendsto_id).tendsto_integral_tilted hV hh

variable [ProperSpace X]

variable (ν) in
theorem memLp_tilted_closedBall (hh : Continuous h) (V : X → ℝ) (x₀ : X) (R : ℝ) (p : ℝ≥0∞) :
    MemLp h p ((ν.restrict (closedBall x₀ R)).tilted fun x ↦ -V x) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall x₀ R).exists_bound_of_continuousOn hh.continuousOn
  exact .of_bound hh.aestronglyMeasurable C ((tilted_absolutelyContinuous _ _).ae_le
    (ae_restrict_of_forall_mem isClosed_closedBall.measurableSet hC))

variable [IsFiniteMeasureOnCompacts ν]

theorem integrableOn_closedBall (x₀ : X) (R : ℝ) (hh : Continuous h) :
    IntegrableOn h (closedBall x₀ R) ν :=
  hh.continuousOn.integrableOn_compact (isCompact_closedBall x₀ R)

variable [ν.IsOpenPosMeasure]

variable (ν) in
theorem integral_exp_neg_closedBall_pos (x₀ : X) (hV : Continuous V) (hR : 0 < R) :
    0 < ∫ x in closedBall x₀ R, Real.exp (-V x) ∂ν :=
  have := neZero_restrict_closedBall ν x₀ hR
  integral_exp_pos (integrableOn_closedBall x₀ R hV.neg.rexp)

variable (ν) in
theorem isProbabilityMeasure_tilted_closedBall (x₀ : X) (hV : Continuous V) (hR : 0 < R) :
    IsProbabilityMeasure ((ν.restrict (closedBall x₀ R)).tilted fun x ↦ -V x) :=
  have := neZero_restrict_closedBall ν x₀ hR
  isProbabilityMeasure_tilted (integrableOn_closedBall x₀ R hV.neg.rexp)

/-- A continuous function is square integrable if its variances on growing balls are bounded. -/
theorem memLp_two_tilted_of_variance_le (x₀ : X) (hV : Continuous V)
    (hint : Integrable (fun x ↦ Real.exp (-V x)) ν) (hh : Continuous h) {D : ℝ}
    (hD : ∀ᶠ R : ℝ in atTop,
      Var[h; (ν.restrict (closedBall x₀ R)).tilted fun x ↦ -V x] ≤ D) :
    MemLp h 2 (ν.tilted fun x ↦ -V x) := by
  let ρ (x : X) : ℝ := Real.exp (-V x)
  have hρ : Continuous ρ := hV.neg.rexp
  have hρ₀ (x : X) : 0 ≤ ρ x := (Real.exp_pos _).le
  have hi {F : X → ℝ} (hF : Continuous F) (R : ℝ) : IntegrableOn F (closedBall x₀ R) ν :=
    integrableOn_closedBall x₀ R hF
  set Z := ∫ x, ρ x ∂ν
  have hZ (R : ℝ) : ∫ x in closedBall x₀ R, ρ x ∂ν ≤ Z :=
    setIntegral_le_integral hint (ae_of_all _ hρ₀)
  set Z₁ := ∫ x in closedBall x₀ 1, ρ x ∂ν
  have hZ₁ : 0 < Z₁ := integral_exp_neg_closedBall_pos ν x₀ hV one_pos
  obtain ⟨K, hK⟩ := (isCompact_closedBall x₀ 1).exists_bound_of_continuousOn hh.continuousOn
  have hD₀ : 0 ≤ D := by
    obtain ⟨R, hR⟩ := hD.exists
    exact (variance_nonneg _ _).trans hR
  let C : ℝ := (2 * D * Z + 2 * K ^ 2 * Z) / Z₁
  have key : ∀ᶠ R : ℝ in atTop,
      ∫ x in closedBall x₀ R, h x ^ 2 * ρ x ∂ν ≤ 2 * D * Z + 2 * C * Z := by
    filter_upwards [hD, eventually_ge_atTop 1] with R hR hR₁
    have hR₀ : 0 < R := one_pos.trans_le hR₁
    set c := ∫ x, h x ∂(ν.restrict (closedBall x₀ R)).tilted fun x ↦ -V x
    have hvar : ∫ x in closedBall x₀ R, (h x - c) ^ 2 * ρ x ∂ν ≤ D * Z := by
      rw [variance_eq_integral hh.aemeasurable, integral_tilted_eq_div,
        div_le_iff₀ (integral_exp_neg_closedBall_pos ν x₀ hV hR₀)] at hR
      exact hR.trans (mul_le_mul_of_nonneg_left (hZ R) hD₀)
    -- a function bounded by the square of `h - c` and a constant, on a smaller ball
    have hsum {R' : ℝ} (hR' : R' ≤ R) {b : ℝ} (hb : 0 ≤ b) {F : X → ℝ} (hF : Continuous F)
        (hle : ∀ x ∈ closedBall x₀ R', F x ≤ 2 * (h x - c) ^ 2 + b) :
        ∫ x in closedBall x₀ R', F x * ρ x ∂ν ≤ 2 * D * Z + b * Z := by
      have hc₁ : Continuous fun x ↦ (h x - c) ^ 2 * ρ x := by fun_prop
      have hi₁ : IntegrableOn (fun x ↦ 2 * ((h x - c) ^ 2 * ρ x)) (closedBall x₀ R') ν :=
        hi (by fun_prop) R'
      have hi₂ : IntegrableOn (fun x ↦ b * ρ x) (closedBall x₀ R') ν := hi (by fun_prop) R'
      calc ∫ x in closedBall x₀ R', F x * ρ x ∂ν
          ≤ ∫ x in closedBall x₀ R', (2 * ((h x - c) ^ 2 * ρ x) + b * ρ x) ∂ν :=
            setIntegral_mono_on (hi (hF.mul hρ) R') (hi₁.add hi₂)
              isClosed_closedBall.measurableSet fun x hx ↦
                (mul_le_mul_of_nonneg_right (hle x hx) (hρ₀ x)).trans_eq (by ring)
        _ = 2 * (∫ x in closedBall x₀ R', (h x - c) ^ 2 * ρ x ∂ν) +
              b * ∫ x in closedBall x₀ R', ρ x ∂ν := by
            rw [integral_add hi₁ hi₂, integral_const_mul, integral_const_mul]
        _ ≤ 2 * D * Z + b * Z := by
            have h₁ := (setIntegral_mono_set (hi hc₁ R)
              (ae_of_all _ fun x ↦ mul_nonneg (sq_nonneg _) (hρ₀ x))
              (closedBall_subset_closedBall hR').eventuallySubset).trans hvar
            have h₂ := mul_le_mul_of_nonneg_left (hZ R') hb
            linarith
    have hc : c ^ 2 ≤ C := by
      rw [le_div_iff₀ hZ₁, ← integral_const_mul]
      refine hsum hR₁ (by positivity) continuous_const fun x hx ↦ ?_
      have h₁ : h x ^ 2 ≤ K ^ 2 := sq_le_sq' (abs_le.mp (hK x hx)).1 (abs_le.mp (hK x hx)).2
      linarith [sq_nonneg (2 * h x - c)]
    refine (hsum le_rfl (b := 2 * c ^ 2) (by positivity) (F := fun x ↦ h x ^ 2) (by fun_prop)
      fun x _ ↦ by linarith [sq_nonneg (h x - 2 * c)]).trans ?_
    have := mul_le_mul_of_nonneg_right hc (integral_nonneg hρ₀ : 0 ≤ Z)
    linarith
  have hint₂ : Integrable (fun x ↦ h x ^ 2 * ρ x) ν :=
    (aecover_closedBall (x := x₀) tendsto_id).integrable_of_integral_bounded_of_nonneg_ae
      _ (hi (by fun_prop)) (ae_of_all _ fun x ↦ mul_nonneg (sq_nonneg _) (hρ₀ x)) key
  refine (memLp_two_iff_integrable_sq hh.aestronglyMeasurable).mpr
    ((integrable_tilted_iff hint _).mpr ?_)
  simpa only [smul_eq_mul, mul_comm] using hint₂

end ProbabilityTheory
