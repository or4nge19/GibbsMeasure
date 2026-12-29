/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.SeriesLog.LocalLog
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Differentiating functions on units through exponential coordinates

A derivative in the exponential coordinates at a finite family of units determines the
derivative along every curve with the same right-trivialised tangent. The logarithm is
used only near the identity, where its series reconstructs the original curve.
-/

@[expose] public section

open Filter Topology NormedSpace

variable {J A F : Type*} [Finite J] [NormedRing A] [NormedAlgebra ℂ A]
  [NormedAlgebra ℚ A] [CompleteSpace A] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The derivative in exponential coordinates applies to every curve of units with the
specified right-trivialised tangent. No differentiable structure on the units is required. -/
theorem HasFDerivAt.comp_hasDerivAt_units_exp_mul
    (U : J → Aˣ) {f : (J → Aˣ) → F} {f' : (J → A) →L[ℂ] F}
    (hf : HasFDerivAt (fun a : J → A ↦ f (fun j ↦ (isUnit_exp (a j)).unit * U j)) f' 0)
    {V : ℂ → J → Aˣ} (hV0 : V 0 = U) {Z : J → A}
    (hV : ∀ j, HasDerivAt (fun t : ℂ ↦ (V t j : A)) (Z j * (U j : A)) 0) :
    HasDerivAt (fun t : ℂ ↦ f (V t)) (f' Z) 0 := by
  let := Fintype.ofFinite J
  let a := fun t : ℂ ↦ fun j ↦ seriesLog ℂ ((V t j : A) * (↑(U j)⁻¹ : A))
  have hratio (j : J) : (V 0 j : A) * (↑(U j)⁻¹ : A) = 1 := by
    rw [hV0, Units.mul_inv]
  have ha : HasDerivAt a Z 0 := by
    refine hasDerivAt_pi.2 fun j ↦ ?_
    have h := (seriesLog_spec (B := A)).2.2.1.comp_hasDerivAt_of_eq 0
      ((hV j).mul_const (↑(U j)⁻¹ : A)) (hratio j).symm
    exact h.congr_deriv (by rw [ContinuousLinearMap.id_apply, mul_assoc, Units.mul_inv,
      mul_one])
  have ha0 : a 0 = 0 := funext fun j ↦ by simp only [a, hratio, seriesLog_one, Pi.zero_apply]
  have h := hf.comp_hasDerivAt_of_eq 0 ha ha0.symm
  refine h.congr_of_eventuallyEq ?_
  have hnear (j : J) : ∀ᶠ t : ℂ in 𝓝 0,
      ‖(V t j : A) * (↑(U j)⁻¹ : A) - 1‖ < 1 := by
    have hc := ((hV j).mul_const (↑(U j)⁻¹ : A)).continuousAt
    have ht : Tendsto (fun t : ℂ ↦ (V t j : A) * (↑(U j)⁻¹ : A)) (𝓝 0) (𝓝 1) := by
      simpa only [hratio] using hc.tendsto
    exact ht.eventually (Metric.ball_mem_nhds (1 : A) zero_lt_one) |>.mono fun t ht ↦ by
      simpa only [Metric.mem_ball, dist_eq_norm] using ht
  filter_upwards [eventually_all.2 hnear] with t ht
  congr 1
  funext j
  apply Units.ext
  simp only [Units.val_mul, IsUnit.unit_spec]
  rw [exp_seriesLog (ht j), mul_assoc, Units.inv_mul, mul_one]
