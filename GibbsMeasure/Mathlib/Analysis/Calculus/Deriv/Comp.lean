/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The derivative along a line

`DifferentiableAt.hasDerivAt_sub_smul`: if `f` is differentiable at `v`, then
`τ ↦ f (v - τ • κ)` has the derivative `fderiv f v (-κ)` at `τ = 0`.

Intended home: `Mathlib/Analysis/Calculus/Deriv/Comp.lean`.

## Searches

Mathlib `d13f23b7` has `HasFDerivAt.comp_hasDerivAt` and line derivatives
(`Mathlib/Analysis/Calculus/LineDeriv/Basic.lean`, along `v + τ • κ`); no `HasDerivAt` form along
`v - τ • κ` at `τ = 0`.
-/

@[expose] public section

theorem DifferentiableAt.hasDerivAt_sub_smul {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {v : E}
    (hf : DifferentiableAt ℝ f v) (κ : E) :
    HasDerivAt (fun τ : ℝ ↦ f (v - τ • κ)) (fderiv ℝ f v (-κ)) 0 := by
  have hc : HasDerivAt (fun τ : ℝ ↦ v - τ • κ) (-κ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const κ).const_sub v
  have hf' : HasFDerivAt f (fderiv ℝ f v) (v - (0 : ℝ) • κ) := by
    rw [zero_smul, sub_zero]; exact hf.hasFDerivAt
  exact hf'.comp_hasDerivAt (0 : ℝ) hc
