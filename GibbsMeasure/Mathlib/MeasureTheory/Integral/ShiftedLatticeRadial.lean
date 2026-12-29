/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.MeasureTheory.Integral.ShiftedLatticeSum

/-!
# Truncated radial sums of `(m² + |p|²)^{-l/2}` over the half-shifted lattice in `ℝ³`

The cube comparison `(2a)³ ∑_k h(‖p_k‖) ≤ 8 ∫ h(‖y‖) dy` of `ShiftedLatticeSum`
(`EuclideanSpace.ofReal_pow_mul_tsum_le_lintegral`), applied to the decreasing truncated weights
`h(t) = [t ≤ T] (m² + t²)^{-l/2}`, and the radial formula
`∫_{ℝ³} f(|y|) dy = 4π ∫₀^∞ t² f(t) dt` (`MeasureTheory.integral_fun_norm_addHaar`), bound the
sums over finitely many distinct points of `p_k = 2a(k + ½)` in the ball of radius `T`
(`EuclideanSpace.pow_mul_sum_inv_sqrt_pow_le`):

  `(2a)³ ∑ (m² + |p|²)^{-l/2} ≤ 32π ∫₀^T u`  whenever `t² (m² + t²)^{-l/2} ≤ u(t)`.

For `l = 1, 2, 3` the majorants `t`, `1`, `2/(m + t)` give `16π T²`, `32π T` and
`64π log(1 + T/m)` (`EuclideanSpace.pow_mul_sum_inv_sqrt_le`, `…_sq_le`, `…_pow_three_le`): the
momentum sums `n^{-3} ∑_p (m + |p|)^{-l}` of [PR1] §3.2 ("constants for `l = 1, 2` and
`log(1 + 5/m)` for `l = 3`"), for the equivalent weight `(m² + |p|²)^{-1/2}`.

## References

* [PR1] *Positive probes and free response* (`QED3/Submanuscripts/Positive probes and free
  response (PR1)/PRM1.tex`), §3.2, after eq:response-cyclic-contact.
-/

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal

noncomputable section

namespace EuclideanSpace

/-- **The radial integral of a truncated weight in `ℝ³`**:
`∫ [|y| ≤ T] g(|y|) dy = 4π ∫_{(0, T]} t² g(t) dt`. -/
theorem integral_indicator_Iic_norm (T : ℝ) (g : ℝ → ℝ) :
    ∫ y : EuclideanSpace ℝ (Fin 3), (Iic T).indicator g ‖y‖ =
      4 * π * ∫ t in Ioc 0 T, t ^ 2 * g t := by
  have hball : (volume : Measure (EuclideanSpace ℝ (Fin 3))).real (Metric.ball 0 1) =
      4 * π / 3 := by
    rw [measureReal_def, volume_ball_fin_three]
    simp only [ENNReal.ofReal_one, one_pow, one_mul]
    rw [ENNReal.toReal_ofReal (by positivity)]
    ring
  have h := integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin 3)))
    ((Iic T).indicator g)
  rw [finrank_euclideanSpace, Fintype.card_fin, hball] at h
  have hI : ∫ t in Ioi (0 : ℝ), t ^ (3 - 1) • (Iic T).indicator g t =
      ∫ t in Ioc 0 T, t ^ 2 * g t := by
    have e : ∀ t, t ^ (3 - 1) • (Iic T).indicator g t =
        (Iic T).indicator (fun t ↦ t ^ 2 * g t) t := fun t ↦ by
      by_cases ht : t ∈ Iic T <;> simp [ht]
    simp only [e]
    rw [setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic]
  rw [h, hI, nsmul_eq_mul, smul_eq_mul]
  push_cast
  ring

/-- **The truncated radial sums over the half-shifted lattice**: for distinct points
`p = 2a(k + ½)` with `|p| ≤ T`, `(2a)³ ∑ (m² + |p|²)^{-l/2} ≤ 32π ∫₀^T u` whenever
`t² (m² + t²)^{-l/2} ≤ u(t)` on `(0, T]`. -/
theorem pow_mul_sum_inv_sqrt_pow_le {κ : Type*} [Fintype κ] {k : κ → Fin 3 → ℤ}
    (hk : Function.Injective k) {a m T : ℝ} (ha : 0 < a) (hm : 0 < m)
    (hkT : ∀ P, ‖shiftedLatticePoint a (k P)‖ ≤ T) (l : ℕ) {u : ℝ → ℝ}
    (hu : ∀ t ∈ Ioc 0 T, t ^ 2 * (√(m ^ 2 + t ^ 2))⁻¹ ^ l ≤ u t)
    (hui : IntegrableOn u (Ioc 0 T)) :
    (2 * a) ^ 3 * ∑ P, (√(m ^ 2 + ‖shiftedLatticePoint a (k P)‖ ^ 2))⁻¹ ^ l ≤
      32 * π * ∫ t in Ioc 0 T, u t := by
  set g : ℝ → ℝ := fun t ↦ (√(m ^ 2 + t ^ 2))⁻¹ ^ l
  have hg0 : ∀ t, 0 ≤ g t := fun t ↦ by positivity
  have hgc : Continuous g := by
    refine (Continuous.inv₀ (by fun_prop) fun t ↦ ?_).pow l
    exact (Real.sqrt_pos.2 (by positivity)).ne'
  set f : ℝ → ℝ := (Iic T).indicator g
  have hf0 : ∀ t, 0 ≤ f t := fun t ↦ indicator_nonneg (fun t _ ↦ hg0 t) t
  have hanti : AntitoneOn (fun t ↦ ENNReal.ofReal (f t)) (Ici 0) := by
    intro s hs t ht hst
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases htT : t ≤ T
    · have hsT : s ≤ T := hst.trans htT
      simp only [f, indicator_of_mem (show t ∈ Iic T from htT),
        indicator_of_mem (show s ∈ Iic T from hsT), g]
      have hs' : (0 : ℝ) ≤ s := hs
      refine pow_le_pow_left₀ (by positivity) (inv_anti₀ (Real.sqrt_pos.2 (by positivity))
        (Real.sqrt_le_sqrt (by nlinarith))) l
    · simp only [f, indicator_of_notMem (show t ∉ Iic T from htT)]
      exact hf0 s
  have hmeas : Measurable fun t ↦ ENNReal.ofReal (f t) :=
    ENNReal.measurable_ofReal.comp (hgc.measurable.indicator measurableSet_Iic)
  have hcmp := ofReal_pow_mul_tsum_le_lintegral (ι := Fin 3) ha hanti hmeas
  rw [Fintype.card_fin] at hcmp
  -- the finite sum is part of the lattice sum
  have hsum : ∑ P, ENNReal.ofReal (f ‖shiftedLatticePoint a (k P)‖) ≤
      ∑' z : Fin 3 → ℤ, ENNReal.ofReal (f ‖shiftedLatticePoint a z‖) := by
    rw [← Finset.sum_image
      (f := fun z : Fin 3 → ℤ ↦ ENNReal.ofReal (f ‖shiftedLatticePoint a z‖))
      (g := k) (fun P _ Q _ h ↦ hk h)]
    exact ENNReal.sum_le_tsum _
  have hfP : ∀ P, f ‖shiftedLatticePoint a (k P)‖ =
      (√(m ^ 2 + ‖shiftedLatticePoint a (k P)‖ ^ 2))⁻¹ ^ l := fun P ↦
    indicator_of_mem (show ‖shiftedLatticePoint a (k P)‖ ∈ Iic T from hkT P) g
  -- the radial integral
  have hint : Integrable fun y : EuclideanSpace ℝ (Fin 3) ↦ f ‖y‖ := by
    have hc : IntegrableOn (fun y : EuclideanSpace ℝ (Fin 3) ↦ g ‖y‖)
        (Metric.closedBall 0 T) :=
      (hgc.comp continuous_norm).continuousOn.integrableOn_compact (isCompact_closedBall 0 T)
    have e : (fun y : EuclideanSpace ℝ (Fin 3) ↦ f ‖y‖) =
        (Metric.closedBall 0 T).indicator fun y ↦ g ‖y‖ := by
      funext y
      by_cases hy : ‖y‖ ≤ T
      · rw [indicator_of_mem (show y ∈ Metric.closedBall 0 T by simpa using hy)]
        exact indicator_of_mem (show ‖y‖ ∈ Iic T from hy) g
      · rw [indicator_of_notMem (show y ∉ Metric.closedBall 0 T by simpa using hy)]
        exact indicator_of_notMem (show ‖y‖ ∉ Iic T from hy) g
    rw [e]
    exact hc.integrable_indicator Metric.isClosed_closedBall.measurableSet
  have hlint : ∫⁻ y : EuclideanSpace ℝ (Fin 3), ENNReal.ofReal (f ‖y‖) =
      ENNReal.ofReal (4 * π * ∫ t in Ioc 0 T, t ^ 2 * g t) := by
    rw [← integral_indicator_Iic_norm T g,
      ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun y ↦ hf0 _)]
  have hgi : IntegrableOn (fun t ↦ t ^ 2 * g t) (Ioc 0 T) := by
    by_cases hT : 0 ≤ T
    · exact ((continuous_pow 2).mul hgc).continuousOn.integrableOn_compact isCompact_Icc
        |>.mono_set Ioc_subset_Icc_self
    · rw [Ioc_eq_empty (by linarith)]
      exact integrableOn_empty
  have hmono : ∫ t in Ioc 0 T, t ^ 2 * g t ≤ ∫ t in Ioc 0 T, u t :=
    setIntegral_mono_on hgi hui measurableSet_Ioc hu
  -- assemble
  have h2a : (0 : ℝ) ≤ (2 * a) ^ 3 := by positivity
  have hS : (0 : ℝ) ≤ ∑ P, (√(m ^ 2 + ‖shiftedLatticePoint a (k P)‖ ^ 2))⁻¹ ^ l :=
    Finset.sum_nonneg fun P _ ↦ by positivity
  have hE : ENNReal.ofReal ((2 * a) ^ 3 *
      ∑ P, (√(m ^ 2 + ‖shiftedLatticePoint a (k P)‖ ^ 2))⁻¹ ^ l) ≤
        ENNReal.ofReal (32 * π * ∫ t in Ioc 0 T, t ^ 2 * g t) := by
    rw [ENNReal.ofReal_mul h2a, ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_sum_of_nonneg fun P _ ↦ by positivity]
    calc ENNReal.ofReal (2 * a) ^ 3 *
          ∑ P, ENNReal.ofReal ((√(m ^ 2 + ‖shiftedLatticePoint a (k P)‖ ^ 2))⁻¹ ^ l)
        = ENNReal.ofReal (2 * a) ^ 3 * ∑ P, ENNReal.ofReal (f ‖shiftedLatticePoint a (k P)‖) := by
          simp only [hfP]
      _ ≤ ENNReal.ofReal (2 * a) ^ 3 *
            ∑' z : Fin 3 → ℤ, ENNReal.ofReal (f ‖shiftedLatticePoint a z‖) := by gcongr
      _ ≤ 2 ^ 3 * ∫⁻ y : EuclideanSpace ℝ (Fin 3), ENNReal.ofReal (f ‖y‖) := hcmp
      _ = ENNReal.ofReal (32 * π * ∫ t in Ioc 0 T, t ^ 2 * g t) := by
          rw [hlint, show (2 : ℝ≥0∞) ^ 3 = ENNReal.ofReal 8 by norm_num,
            ← ENNReal.ofReal_mul (by norm_num)]
          congr 1
          ring
  have hI0 : 0 ≤ ∫ t in Ioc 0 T, t ^ 2 * g t :=
    setIntegral_nonneg measurableSet_Ioc fun t _ ↦ mul_nonneg (sq_nonneg t) (hg0 t)
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hE
  calc (2 * a) ^ 3 * ∑ P, (√(m ^ 2 + ‖shiftedLatticePoint a (k P)‖ ^ 2))⁻¹ ^ l
      ≤ 32 * π * ∫ t in Ioc 0 T, t ^ 2 * g t := hreal
    _ ≤ 32 * π * ∫ t in Ioc 0 T, u t := by gcongr

/-- `l = 1`: `(2a)³ ∑ (m² + |p|²)^{-1/2} ≤ 16π T²`. -/
theorem pow_mul_sum_inv_sqrt_le {κ : Type*} [Fintype κ] {k : κ → Fin 3 → ℤ}
    (hk : Function.Injective k) {a m T : ℝ} (ha : 0 < a) (hm : 0 < m) (hT : 0 ≤ T)
    (hkT : ∀ P, ‖shiftedLatticePoint a (k P)‖ ≤ T) :
    (2 * a) ^ 3 * ∑ P, (√(m ^ 2 + ‖shiftedLatticePoint a (k P)‖ ^ 2))⁻¹ ≤ 16 * π * T ^ 2 := by
  have h := pow_mul_sum_inv_sqrt_pow_le hk ha hm hkT 1 (u := fun t ↦ t)
    (fun t ht ↦ by
      have ht0 : 0 < t := ht.1
      have hs : t ≤ √(m ^ 2 + t ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
      have hsp : 0 < √(m ^ 2 + t ^ 2) := ht0.trans_le hs
      rw [pow_one, ← div_eq_mul_inv, div_le_iff₀ hsp]
      nlinarith)
    (continuous_id.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  simp only [pow_one] at h
  refine h.trans_eq ?_
  rw [← intervalIntegral.integral_of_le hT, integral_id]
  ring

/-- `l = 2`: `(2a)³ ∑ (m² + |p|²)⁻¹ ≤ 32π T`. -/
theorem pow_mul_sum_inv_sqrt_sq_le {κ : Type*} [Fintype κ] {k : κ → Fin 3 → ℤ}
    (hk : Function.Injective k) {a m T : ℝ} (ha : 0 < a) (hm : 0 < m) (hT : 0 ≤ T)
    (hkT : ∀ P, ‖shiftedLatticePoint a (k P)‖ ≤ T) :
    (2 * a) ^ 3 * ∑ P, (√(m ^ 2 + ‖shiftedLatticePoint a (k P)‖ ^ 2))⁻¹ ^ 2 ≤ 32 * π * T := by
  have h := pow_mul_sum_inv_sqrt_pow_le hk ha hm hkT 2 (u := fun _ ↦ 1)
    (fun t ht ↦ by
      have hpos : 0 < m ^ 2 + t ^ 2 := by positivity
      rw [inv_pow, Real.sq_sqrt hpos.le, ← div_eq_mul_inv, div_le_one hpos]
      nlinarith)
    (continuous_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  refine h.trans_eq ?_
  rw [setIntegral_const, Real.volume_real_Ioc_of_le hT, smul_eq_mul, mul_one, sub_zero]

/-- `l = 3`: `(2a)³ ∑ (m² + |p|²)^{-3/2} ≤ 64π log(1 + T/m)`. -/
theorem pow_mul_sum_inv_sqrt_pow_three_le {κ : Type*} [Fintype κ] {k : κ → Fin 3 → ℤ}
    (hk : Function.Injective k) {a m T : ℝ} (ha : 0 < a) (hm : 0 < m) (hT : 0 ≤ T)
    (hkT : ∀ P, ‖shiftedLatticePoint a (k P)‖ ≤ T) :
    (2 * a) ^ 3 * ∑ P, (√(m ^ 2 + ‖shiftedLatticePoint a (k P)‖ ^ 2))⁻¹ ^ 3 ≤
      64 * π * Real.log (1 + T / m) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ 2 * (m + t)⁻¹) (Icc 0 T) :=
    continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun t ht ↦ by
      have : 0 ≤ t := ht.1
      positivity)
  have h := pow_mul_sum_inv_sqrt_pow_le hk ha hm hkT 3 (u := fun t ↦ 2 * (m + t)⁻¹)
    (fun t ht ↦ by
      have ht0 : 0 < t := ht.1
      set S := √(m ^ 2 + t ^ 2)
      have hS2 : S ^ 2 = m ^ 2 + t ^ 2 := Real.sq_sqrt (by positivity)
      have hSm : m ≤ S := Real.le_sqrt_of_sq_le (by nlinarith)
      have hSt : t ≤ S := Real.le_sqrt_of_sq_le (by nlinarith)
      have hSp : 0 < S := hm.trans_le hSm
      rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      have hmt : 0 < m + t := by positivity
      have key : t ^ 2 * (m + t) ≤ 2 * S ^ 3 := by
        nlinarith [mul_le_mul_of_nonneg_left (add_le_add hSm hSt) (sq_nonneg S)]
      calc t ^ 2 = t ^ 2 * (m + t) * (m + t)⁻¹ := by field_simp
        _ ≤ 2 * S ^ 3 * (m + t)⁻¹ := by gcongr
        _ = 2 * (m + t)⁻¹ * S ^ 3 := by ring)
    (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  refine h.trans_eq ?_
  rw [← intervalIntegral.integral_of_le hT, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_add_left (fun t ↦ t⁻¹) m, add_zero,
    integral_inv_of_pos hm (by linarith)]
  rw [show (m + T) / m = 1 + T / m by field_simp]
  ring

end EuclideanSpace
