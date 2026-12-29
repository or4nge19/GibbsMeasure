/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Intertwining exponentials and their time integrals

An intertwining continuous linear map also intertwines the exponential semigroups and their
integrals. The truncated Laplace transform inverts its generator up to the semigroup.
-/

@[expose] public section

open NormedSpace MeasureTheory Set
open scoped Nat

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] [CompleteSpace E] [CompleteSpace F]

/-- An intertwiner of bounded operators intertwines their exponentials, including when the
operators act on different spaces. -/
theorem comp_exp_of_comp_eq {A : E →L[𝕜] E} {B : F →L[𝕜] F} {f : E →L[𝕜] F}
    (h : f.comp A = B.comp f) : f.comp (exp A) = (exp B).comp f := by
  have hpow : ∀ n : ℕ, f.comp (A ^ n) = (B ^ n).comp f := by
    intro n
    induction n with
    | zero => ext x; simp
    | succ n ih =>
      change f.comp ((A ^ n).comp A) = ((B ^ n).comp B).comp f
      rw [← comp_assoc, ih, comp_assoc, h, ← comp_assoc]
  have hleft := (exp_series_hasSum_exp' (𝕂 := 𝕜) A).map
    (compL 𝕜 E E F f) (compL 𝕜 E E F f).continuous
  have hright := (exp_series_hasSum_exp' (𝕂 := 𝕜) B).map
    ((compL 𝕜 E F F).flip f) ((compL 𝕜 E F F).flip f).continuous
  apply hleft.unique
  convert hright using 1
  · funext n
    change f.comp ((n !⁻¹ : 𝕜) • A ^ n) = ((n !⁻¹ : 𝕜) • B ^ n).comp f
    rw [comp_smul, smul_comp, hpow]
  · rfl

end ContinuousLinearMap

namespace ContinuousLinearMap

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F] [CompleteSpace E] [CompleteSpace F]

/-- An intertwiner of bounded real operators intertwines their integrated semigroups.
The time may have either sign. -/
theorem comp_intervalIntegral_exp_smul_of_comp_eq {A : E →L[ℝ] E} {B : F →L[ℝ] F}
    {f : E →L[ℝ] F} (h : f.comp A = B.comp f) (T : ℝ) :
    f.comp (∫ t in (0 : ℝ)..T, exp (t • A)) =
      (∫ t in (0 : ℝ)..T, exp (t • B)).comp f := by
  let +nondep : NormedAlgebra ℚ (E →L[ℝ] E) := .restrictScalars ℚ ℝ _
  let +nondep : NormedAlgebra ℚ (F →L[ℝ] F) := .restrictScalars ℚ ℝ _
  have hcA : Continuous fun t : ℝ ↦ exp (t • A) :=
    exp_continuous.comp (continuous_id.smul continuous_const)
  have hcB : Continuous fun t : ℝ ↦ exp (t • B) :=
    exp_continuous.comp (continuous_id.smul continuous_const)
  have hleft := (compL ℝ E E F f).intervalIntegral_comp_comm
    (hcA.intervalIntegrable (μ := volume) 0 T)
  have hright := ((compL ℝ E F F).flip f).intervalIntegral_comp_comm
    (hcB.intervalIntegrable (μ := volume) 0 T)
  calc
    f.comp (∫ t in (0 : ℝ)..T, exp (t • A)) =
        ∫ t in (0 : ℝ)..T, f.comp (exp (t • A)) := hleft.symm
    _ = ∫ t in (0 : ℝ)..T, (exp (t • B)).comp f := by
      apply intervalIntegral.integral_congr
      intro t _
      apply comp_exp_of_comp_eq
      rw [comp_smul, smul_comp, h]
    _ = (∫ t in (0 : ℝ)..T, exp (t • B)).comp f := hright

end ContinuousLinearMap

namespace NormedSpace

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- The truncated Laplace transform at zero inverts `a` up to the semigroup:
`a ∫_0^T e^{-t a} dt = 1 - e^{-T a}`. -/
theorem mul_intervalIntegral_exp_neg_smul (a : A) (T : ℝ) :
    a * ∫ t in (0 : ℝ)..T, exp ((-t) • a) = 1 - exp ((-T) • a) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ _
  have hc : Continuous fun t : ℝ ↦ exp ((-t) • a) :=
    exp_continuous.comp (continuous_neg.smul continuous_const)
  have hd : ∀ t ∈ uIcc (0 : ℝ) T,
      HasDerivAt (fun t : ℝ ↦ -exp (t • (-a))) (a * exp ((-t) • a)) t := fun t _ ↦ by
    refine (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-a) t).neg.congr_deriv ?_
    rw [neg_mul, neg_neg, smul_neg, neg_smul]
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_const.mul hc).intervalIntegrable 0 T)
  have hcomm := ((ContinuousLinearMap.mul ℝ A a).intervalIntegral_comp_comm
    (hc.intervalIntegrable (μ := volume) 0 T)).symm
  simp only [ContinuousLinearMap.mul_apply'] at hcomm
  rw [hcomm, hint, zero_smul, exp_zero, smul_neg, ← neg_smul]
  abel

/-- The truncated Laplace transform is also a right inverse up to the semigroup. -/
theorem intervalIntegral_exp_neg_smul_mul (a : A) (T : ℝ) :
    (∫ t in (0 : ℝ)..T, exp ((-t) • a)) * a = 1 - exp ((-T) • a) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ _
  have hc : Continuous fun t : ℝ ↦ exp ((-t) • a) :=
    exp_continuous.comp (continuous_neg.smul continuous_const)
  have hl := (ContinuousLinearMap.mul ℝ A a).intervalIntegral_comp_comm
    (hc.intervalIntegrable (μ := volume) 0 T)
  have hr := ((ContinuousLinearMap.mul ℝ A).flip a).intervalIntegral_comp_comm
    (hc.intervalIntegrable (μ := volume) 0 T)
  simp only [ContinuousLinearMap.mul_apply', ContinuousLinearMap.flip_apply] at hl hr
  calc
    (∫ t in (0 : ℝ)..T, exp ((-t) • a)) * a =
        ∫ t in (0 : ℝ)..T, exp ((-t) • a) * a := hr.symm
    _ = ∫ t in (0 : ℝ)..T, a * exp ((-t) • a) := by
      apply intervalIntegral.integral_congr
      intro t _
      exact ((Commute.refl a).smul_right (-t)).exp_right.eq.symm
    _ = a * ∫ t in (0 : ℝ)..T, exp ((-t) • a) := hl
    _ = 1 - exp ((-T) • a) := mul_intervalIntegral_exp_neg_smul a T

end NormedSpace
