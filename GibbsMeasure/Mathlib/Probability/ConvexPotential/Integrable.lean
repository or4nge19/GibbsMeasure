/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Integrability for a uniformly convex potential

* `ContDiff.add_fderiv_add_le`: a `C²` function whose second derivative in the direction `ξ` is at
  least `c` on the segment from `x` to `x + ξ` is at least `V x + V' x ξ + c / 2` at `x + ξ`.
* `MeasureTheory.integrable_exp_neg_of_le_fderiv_fderiv`: if the second derivative of `V` on
  `ι → ℝ` is bounded below by a positive diagonal form, then `exp (-V)` is integrable.
* `MeasureTheory.memLp_clm_pi_iff`: a derivative on `ι → ℝ` is in `Lᵖ` if and only if the partial
  derivatives are.
-/

public section

open MeasureTheory Set
open scoped ENNReal

/-- The lower bound of second order for a `C²` function. -/
theorem ContDiff.add_fderiv_add_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {V : X → ℝ}
    (hV : ContDiff ℝ 2 V) (x ξ : X) {c : ℝ}
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, c ≤ fderiv ℝ (fderiv ℝ V) (x + t • ξ) ξ ξ) :
    V x + fderiv ℝ V x ξ + c / 2 ≤ V (x + ξ) := by
  have hd : Differentiable ℝ V := hV.differentiable two_ne_zero
  have hd' : Differentiable ℝ (fderiv ℝ V) :=
    (hV.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hl (t : ℝ) : HasDerivAt (fun t : ℝ ↦ x + t • ξ) ξ t := by
    simpa using ((hasDerivAt_id t).smul_const ξ).const_add x
  have h₁ (t : ℝ) : HasDerivAt (fun t : ℝ ↦ V (x + t • ξ)) (fderiv ℝ V (x + t • ξ) ξ) t :=
    (hd _).hasFDerivAt.comp_hasDerivAt t (hl t)
  have h₂ (t : ℝ) : HasDerivAt (fun t : ℝ ↦ fderiv ℝ V (x + t • ξ) ξ)
      (fderiv ℝ (fderiv ℝ V) (x + t • ξ) ξ ξ) t := by
    simpa using ((hd' _).hasFDerivAt.comp_hasDerivAt t (hl t)).clm_apply (hasDerivAt_const t ξ)
  -- the derivative along the segment grows at least at the rate `c`
  have h₃ (t : ℝ) := (h₂ t).sub ((hasDerivAt_id t).const_mul c)
  have hmono : MonotoneOn (fun t ↦ fderiv ℝ V (x + t • ξ) ξ - c * t) (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t _ ↦ (h₃ t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (h₃ t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    refine le_of_le_of_eq ?_ (h₃ t).deriv.symm
    rw [mul_one]
    exact sub_nonneg.2 (hc t (interior_subset ht))
  have h₄ (t : ℝ) := ((h₁ t).sub ((hasDerivAt_id t).mul_const (fderiv ℝ V x ξ))).sub
    (((hasDerivAt_id t).pow 2).const_mul (c / 2))
  have hmono' : MonotoneOn (fun t ↦ V (x + t • ξ) - t * fderiv ℝ V x ξ - c / 2 * t ^ 2)
      (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t _ ↦ (h₄ t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (h₄ t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    refine le_of_le_of_eq ?_ (h₄ t).deriv.symm
    have h₅ := hmono (left_mem_Icc.2 zero_le_one) (interior_subset ht) (interior_subset ht).1
    simp only [zero_smul, add_zero, mul_zero, sub_zero] at h₅
    simp only [id, one_mul, mul_one, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    linarith
  have h := hmono' (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
  simp only [one_smul, zero_smul, add_zero, one_mul, zero_mul, sub_zero, mul_one, one_pow, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at h
  linarith

/-- If the second derivative of `V` is bounded below by a positive diagonal form, `exp (-V)` is
integrable. -/
theorem MeasureTheory.integrable_exp_neg_of_le_fderiv_fderiv {ι : Type*} [Fintype ι]
    {V : (ι → ℝ) → ℝ} (hV : ContDiff ℝ 2 V) {m : ι → ℝ} (hm : ∀ j, 0 < m j)
    (hess : ∀ x ξ : ι → ℝ, ∑ j, m j * ξ j ^ 2 ≤ fderiv ℝ (fderiv ℝ V) x ξ ξ) :
    Integrable fun x ↦ Real.exp (-V x) := by
  classical
  obtain ⟨l, hl⟩ : ∃ l : ι → ℝ, ∀ x, fderiv ℝ V 0 x = ∑ j, x j * l j :=
    ⟨fun i ↦ fderiv ℝ V 0 fun j ↦ if i = j then 1 else 0,
      (fderiv ℝ V 0 : (ι → ℝ) →ₗ[ℝ] ℝ).pi_apply_eq_sum_univ⟩
  -- complete the square in every coordinate
  have hsq (j : ι) (t : ℝ) :
      -(t * l j) - m j * t ^ 2 / 2 ≤ l j ^ 2 / m j + -(m j / 4) * t ^ 2 := by
    have hj := (hm j).ne'
    have h : (l j + m j / 2 * t) ^ 2 / m j = l j ^ 2 / m j + t * l j + m j / 4 * t ^ 2 := by
      field_simp
      ring
    have := div_nonneg (sq_nonneg (l j + m j / 2 * t)) (hm j).le
    linarith
  have h₁ : Integrable fun x : ι → ℝ ↦ ∏ j, Real.exp (-(m j / 4) * x j ^ 2) :=
    Integrable.fintype_prod fun j ↦ integrable_exp_neg_mul_sq (div_pos (hm j) four_pos)
  refine (h₁.const_mul (Real.exp (-V 0 + ∑ j, l j ^ 2 / m j))).mono'
    hV.continuous.neg.rexp.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_sum, ← Real.exp_add,
    Real.exp_le_exp]
  have h := hV.add_fderiv_add_le 0 x (c := ∑ j, m j * x j ^ 2) fun t _ ↦ hess _ x
  rw [zero_add, hl] at h
  have h₂ := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hsq j (x j)
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_div,
    Finset.sum_add_distrib] at h₂
  linarith

/-- A function with values in the continuous linear maps on `ι → 𝕜`, such as a derivative, is in
`Lᵖ` if and only if its values at the unit vectors are. -/
theorem MeasureTheory.memLp_clm_pi_iff {Ω ι 𝕜 F : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι]
    [DecidableEq ι] [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {μ : Measure Ω} {p : ℝ≥0∞} {φ : Ω → (ι → 𝕜) →L[𝕜] F} :
    MemLp φ p μ ↔ ∀ j, MemLp (fun x ↦ φ x (Pi.single j 1)) p μ := by
  refine ⟨fun h j ↦ (ContinuousLinearMap.apply 𝕜 F (Pi.single j 1 : ι → 𝕜)).comp_memLp' h,
    fun h ↦ ?_⟩
  let e := ContinuousLinearEquiv.piRing (𝕜 := 𝕜) (E := F) ι
  have he : MemLp (fun x ↦ e (φ x)) p μ := memLp_pi_iff.mpr h
  exact ((e.symm : (ι → F) →L[𝕜] (ι → 𝕜) →L[𝕜] F).comp_memLp' he).ae_eq
    (ae_of_all _ fun x ↦ e.symm_apply_apply (φ x))
