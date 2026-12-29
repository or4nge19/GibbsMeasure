/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Module

/-!
# Taylor's formula at order two with the integral remainder, on a real segment

For `g : ℝ → F` (`F` a complete real normed space), twice continuously differentiable at every
point of the segment `[0, v]`,
`g v = g 0 + v • g′(0) + v² • ∫_0^1 (1 - σ) • g″(σ v) dσ`
(`map_eq_add_smul_deriv_add_integral_iteratedDeriv_two`): the fundamental theorem of calculus for
`σ ↦ g(σ v) + ((1 - σ) v) • g′(σ v)`, whose derivative is `((1 - σ) v²) • g″(σ v)`.

## Searches

Mathlib `d13f23b7` has the multivariate form `map_add_eq_sum_add_integral_iteratedFDeriv`
(`Mathlib.Analysis.Calculus.TaylorIntegral`, in `iteratedFDeriv` applied to `(y, …, y)`, from a
base point `x`) and the Lagrange/Cauchy remainders of `Mathlib.Analysis.Calculus.Taylor`; the
one-variable second-order integral form in `iteratedDeriv` along `σ ↦ σ v` is not stated there.
-/

@[expose] public section

open Set intervalIntegral

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A point `σ ∈ [0, 1]` sends `v` into the segment `[0, v]`. -/
theorem mul_mem_uIcc_zero_of_mem_uIcc {σ v : ℝ} (hσ : σ ∈ uIcc (0 : ℝ) 1) :
    σ * v ∈ uIcc 0 v := by
  rw [uIcc_of_le zero_le_one] at hσ
  rcases le_total 0 v with hv | hv
  · rw [uIcc_of_le hv]
    exact ⟨mul_nonneg hσ.1 hv, by nlinarith [hσ.2]⟩
  · rw [uIcc_of_ge hv]
    exact ⟨by nlinarith [hσ.2], by nlinarith [hσ.1]⟩

/-- **Taylor's formula at order two with the integral remainder** on the segment `[0, v]`: if `g`
is `C²` at every point of the segment, `g v = g 0 + v • g′(0) + v² • ∫_0^1 (1 - σ) • g″(σ v) dσ`.
-/
theorem map_eq_add_smul_deriv_add_integral_iteratedDeriv_two [CompleteSpace F] {g : ℝ → F} {v : ℝ}
    (hg : ∀ x ∈ uIcc 0 v, ContDiffAt ℝ 2 g x) :
    g v = g 0 + v • deriv g 0 +
      v ^ 2 • ∫ σ in (0 : ℝ)..1, (1 - σ) • iteratedDeriv 2 g (σ * v) := by
  have h2 : iteratedDeriv 2 g = deriv (deriv g) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hlin (σ : ℝ) : HasDerivAt (fun σ : ℝ ↦ σ * v) v σ := by
    simpa using (hasDerivAt_id σ).mul_const v
  have hderiv : ∀ σ ∈ uIcc (0 : ℝ) 1, HasDerivAt
      (fun σ : ℝ ↦ g (σ * v) + ((1 - σ) * v) • deriv g (σ * v))
      (((1 - σ) * v ^ 2) • iteratedDeriv 2 g (σ * v)) σ := by
    intro σ hσ
    have hx := hg _ (mul_mem_uIcc_zero_of_mem_uIcc hσ)
    have hg1 : HasDerivAt g (deriv g (σ * v)) (σ * v) :=
      (hx.differentiableAt (by norm_num)).hasDerivAt
    have hg2 : HasDerivAt (deriv g) (iteratedDeriv 2 g (σ * v)) (σ * v) := by
      rw [h2]
      exact ((hx.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
    have hc : HasDerivAt (fun σ : ℝ ↦ (1 - σ) * v) (-1 * v) σ :=
      HasDerivAt.mul_const (HasDerivAt.const_sub 1 (hasDerivAt_id σ)) v
    have hsum := (hg1.scomp σ (hlin σ)).add (HasDerivAt.smul hc (hg2.scomp σ (hlin σ)))
    refine hsum.congr_deriv ?_
    simp only [smul_smul, Function.comp_apply]
    module
  have hcont : ContinuousOn (fun σ : ℝ ↦ ((1 - σ) * v ^ 2) • iteratedDeriv 2 g (σ * v))
      (uIcc 0 1) := by
    intro σ hσ
    have hx := hg _ (mul_mem_uIcc_zero_of_mem_uIcc hσ)
    have h0 : ContinuousAt (iteratedDeriv 2 g) (σ * v) := by
      rw [h2]
      exact ((hx.derivWithin (m := 1) (by norm_num)).derivWithin (m := 0)
        (by norm_num)).continuousAt
    have hcomp : ContinuousAt (fun σ : ℝ ↦ iteratedDeriv 2 g (σ * v)) σ :=
      ContinuousAt.comp (f := fun σ : ℝ ↦ σ * v) h0 (hlin σ).continuousAt
    exact ((continuousAt_const.sub continuousAt_id).mul continuousAt_const).smul hcomp
      |>.continuousWithinAt
  have hftc := integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have hsmul : ∫ σ in (0 : ℝ)..1, ((1 - σ) * v ^ 2) • iteratedDeriv 2 g (σ * v) =
      v ^ 2 • ∫ σ in (0 : ℝ)..1, (1 - σ) • iteratedDeriv 2 g (σ * v) := by
    rw [← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun σ _ ↦ ?_
    simp only [smul_smul, mul_comm]
  rw [← hsmul, hftc]
  simp
