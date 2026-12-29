/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.AddCircleMultiSeries
public import GibbsMeasure.Mathlib.Analysis.Fourier.BoxFourierComplete

/-!
# Fourier inversion on a closed unit cube

A function `F` continuous on the closed cube `∏ [aᵢ, aᵢ + 1]` whose Fourier coefficients on the
cube, `c_n = ∫_{∏ (aᵢ, aᵢ + 1]} e^{-2πi n·u} F(u) du`, are summable is the sum of its Fourier
series at **every** point of the closed cube, faces included:
`∑' n, c_n e^{2πi n·u} = F(u)` (`UnitAddTorus.tsum_mul_mFourier_coe_eq_of_continuousOn`).
No periodicity of `F` across the faces is assumed. The series `∑' n, c_n e_n` is continuous on
the torus with coefficients `c` (`UnitAddTorus.mFourierCoeff_tsum_mul_mFourier`); it agrees with
`F` almost everywhere on the cube by the completeness of the exponentials
(`UnitAddTorus.ae_eq_zero_of_forall_setIntegral_fourierChar_mul_eq_zero`), hence everywhere on the
closed cube by continuity (`MeasureTheory.Measure.eqOn_of_ae_eq`).

## Searches

Mathlib `d13f23b7`: `hasSum_mFourier_series_of_summable` takes a continuous function on the torus,
i.e. periodicity across the faces; the carrier's `UnitAddTorus.seamPeriodize` takes periodicity on a
neighbourhood of the seam.
-/

@[expose] public section

open MeasureTheory Set Real

namespace UnitAddTorus

attribute [local instance] instMeasureSpaceUnitAddCircle

variable {ι : Type*} [Fintype ι]

/-- **Fourier inversion on a closed unit cube**: if `F` is continuous on `∏ [aᵢ, aᵢ + 1]` and its
cube coefficients `c_n = ∫_{∏ (aᵢ, aᵢ + 1]} e^{-2πi n·u} F(u) du` are summable, then
`∑' n, c_n e^{2πi n·u} = F(u)` at every `u` of the closed cube. -/
theorem tsum_mul_mFourier_coe_eq_of_continuousOn (a : ι → ℝ) {F : (ι → ℝ) → ℂ}
    (hF : ContinuousOn F (Set.univ.pi fun i ↦ Icc (a i) (a i + 1))) {c : (ι → ℤ) → ℂ}
    (hc : Summable c)
    (hcF : ∀ n : ι → ℤ, ∫ u in {u : ι → ℝ | ∀ i, u i ∈ Ioc (a i) (a i + 1)},
      ((Real.fourierChar (-∑ i, (n i : ℝ) * u i) : Circle) : ℂ) * F u = c n)
    {u : ι → ℝ} (hu : ∀ i, u i ∈ Icc (a i) (a i + 1)) :
    ∑' n, c n * mFourier n (fun i ↦ (u i : UnitAddCircle)) = F u := by
  set Q : Set (ι → ℝ) := {u | ∀ i, u i ∈ Ioc (a i) (a i + 1)} with hQ_def
  set P : Set (ι → ℝ) := Set.univ.pi fun i ↦ Icc (a i) (a i + 1) with hP_def
  set T : UnitAddTorus ι → ℂ := fun t ↦ ∑' n, c n * mFourier n t with hT_def
  have hT : Continuous T := continuous_tsum (fun n ↦ continuous_const.mul (mFourier n).continuous)
    hc.norm fun n t ↦ by rw [norm_mul, norm_mFourier_apply, mul_one]
  have hcoe : Continuous fun u : ι → ℝ ↦ (fun i ↦ (u i : UnitAddCircle)) := by fun_prop
  have hTc : Continuous fun u : ι → ℝ ↦ T (fun i ↦ (u i : UnitAddCircle)) := hT.comp hcoe
  have hPc : IsCompact P := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hQP : Q ⊆ P := fun u hu ↦ Set.mem_univ_pi.2 fun i ↦ Ioc_subset_Icc_self (hu i)
  have hQm : MeasurableSet Q := MeasurableSet.univ_pi' fun _ ↦ measurableSet_Ioc
  have hQfin : volume Q ≠ ⊤ := ((measure_mono hQP).trans_lt hPc.measure_lt_top).ne
  have : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.2 hQfin
  set k : (ι → ℝ) → ℂ := fun u ↦ T (fun i ↦ (u i : UnitAddCircle)) - F u with hk_def
  have hkP : ContinuousOn k P := hTc.continuousOn.sub hF
  have hkQ : ContinuousOn k Q := hkP.mono hQP
  obtain ⟨C, hC⟩ := hPc.exists_bound_of_continuousOn hkP
  have hk2 : MemLp k 2 (volume.restrict Q) :=
    MemLp.of_bound (hkQ.aestronglyMeasurable hQm) C
      ((ae_restrict_iff' hQm).2 (ae_of_all _ fun u hu ↦ hC u (hQP hu)))
  -- the cube coefficients of the series are `c`
  have hcT : ∀ n : ι → ℤ, ∫ u in Q, ((Real.fourierChar (-∑ i, (n i : ℝ) * u i) : Circle) : ℂ) *
      T (fun i ↦ (u i : UnitAddCircle)) = c n := fun n ↦ by
    have hMP := measurePreserving_measurableEquivPiIoc_val (ι := ι) a
    have hME := measurableEmbedding_measurableEquivPiIoc_val (ι := ι) a
    set g : (ι → ℝ) → ℂ := fun u ↦ ((Real.fourierChar (-∑ i, (n i : ℝ) * u i) : Circle) : ℂ) *
      T (fun i ↦ (u i : UnitAddCircle)) with hg
    have hback : ∀ t : UnitAddTorus ι,
        (fun i ↦ ((measurableEquivPiIoc a t : ι → ℝ) i : UnitAddCircle)) = t := fun t ↦ by
      conv_rhs => rw [← (measurableEquivPiIoc a).symm_apply_apply t]
      rfl
    have e1 : ∀ t, mFourier (-n) t • T t = g (measurableEquivPiIoc a t : ι → ℝ) := fun t ↦ by
      simp only [g]
      rw [smul_eq_mul, ← mFourier_neg_coe_apply, hback]
    calc ∫ u in Q, g u = ∫ t, g (measurableEquivPiIoc a t : ι → ℝ) :=
          (hMP.integral_comp hME g).symm
      _ = mFourierCoeff T n := (integral_congr_ae (ae_of_all _ e1)).symm
      _ = c n := mFourierCoeff_tsum_mul_mFourier hc n
  -- `k` has vanishing cube coefficients
  have hint : ∀ (n : ι → ℤ) {f : (ι → ℝ) → ℂ}, ContinuousOn f P →
      IntegrableOn (fun u ↦ ((Real.fourierChar (-∑ i, (n i : ℝ) * u i) : Circle) : ℂ) * f u) Q :=
    fun n f hf ↦ ((ContinuousOn.mul (Continuous.continuousOn (by fun_prop)) hf).integrableOn_compact
      hPc).mono_set hQP
  have hk0 := ae_eq_zero_of_forall_setIntegral_fourierChar_mul_eq_zero a hk2 fun n ↦ by
    simp only [hk_def, mul_sub]
    rw [integral_sub (hint n hTc.continuousOn) (hint n hF), hcT n, hcF n, sub_self]
  -- equality on the closed cube
  have hQP' : Q =ᵐ[volume] P := by
    have h : (Set.univ.pi fun i ↦ Ioc (a i) (a i + 1)) =ᵐ[volume] P := by
      rw [hP_def, Set.pi_univ_Icc, volume_pi]
      exact Measure.univ_pi_Ioc_ae_eq_Icc
    have hQ : Q = Set.univ.pi fun i ↦ Ioc (a i) (a i + 1) := by
      ext u
      simp [Q]
    rwa [hQ]
  have hae : k =ᵐ[volume.restrict P] 0 := by rwa [← Measure.restrict_congr_set hQP']
  have hcl : P ⊆ closure (interior P) := by
    rw [hP_def, interior_pi_set Set.finite_univ, closure_pi_set]
    exact Set.pi_mono fun i _ v hv ↦ by rwa [interior_Icc, closure_Ioo (lt_add_one (a i)).ne]
  have heq := Measure.eqOn_of_ae_eq hae hkP continuousOn_const hcl
    (Set.mem_univ_pi.2 hu)
  simpa [hk_def, sub_eq_zero] using heq

end UnitAddTorus
