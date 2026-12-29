/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import GibbsMeasure.Mathlib.Analysis.Calculus.FDeriv.MixedUpdate

/-!
# Second derivatives along two coordinate directions

For a map `f` on `ι → 𝕜` analytic at `t`, the second derivative
`iteratedFDeriv 𝕜 2 f t ![e_i, e_j]` along two distinct coordinate directions is the derivative,
in the `j`-th coordinate at `t`, of any map that agrees with the `i`-th partial derivative of `f`
on the `j`-th coordinate line near `t`: the second derivative of an analytic map is symmetric
(`ContDiffAt.isSymmSndFDerivAt_of_omega`), and along a coordinate line the Fréchet derivative is
the partial derivative.

## Main statements

* `DifferentiableAt.hasDerivAt_update_apply`: the derivative of `f` along the `i`-th coordinate
  line through `y` is `fderiv 𝕜 f y (Pi.single i 1)`.
* `AnalyticAt.iteratedFDeriv_two_single_eq_of_hasDerivAt`: the mixed second derivative.
-/

@[expose] public section

open Filter Topology
open scoped ContDiff

variable {𝕜 ι F : Type*} [NontriviallyNormedField 𝕜] [DecidableEq ι]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **The derivative along a coordinate line**: if `f` is differentiable at `y`, then
`w ↦ f (update y i w)` has the derivative `fderiv 𝕜 f y (Pi.single i 1)` at `y i`. -/
theorem DifferentiableAt.hasDerivAt_update_apply [Finite ι] {f : (ι → 𝕜) → F} {y : ι → 𝕜}
    (hf : DifferentiableAt 𝕜 f y) (i : ι) :
    HasDerivAt (fun w ↦ f (Function.update y i w)) (fderiv 𝕜 f y (Pi.single i 1)) (y i) := by
  have := Fintype.ofFinite ι
  have hf' : HasFDerivAt f (fderiv 𝕜 f y) (Function.update y i (y i)) := by
    rw [Function.update_eq_self]
    exact hf.hasFDerivAt
  exact hf'.comp_hasDerivAt (y i) (hasDerivAt_update y i (y i))

/-- **The second derivative along two coordinate directions**: if `f` is analytic at `t`,
`i ≠ j`, `g (update t j z)` is the derivative of `f` along the `i`-th coordinate line through
`update t j z` for every `z` near `t j`, and `z ↦ g (update t j z)` has the derivative `γ` at
`t j`, then `iteratedFDeriv 𝕜 2 f t ![e_i, e_j] = γ`. -/
theorem AnalyticAt.iteratedFDeriv_two_single_eq_of_hasDerivAt [Fintype ι] [CompleteSpace F]
    {f g : (ι → 𝕜) → F} {t : ι → 𝕜} {i j : ι} {γ : F} (hf : AnalyticAt 𝕜 f t) (hij : i ≠ j)
    (hg : ∀ᶠ z in 𝓝 (t j), HasDerivAt (fun w ↦ f (Function.update (Function.update t j z) i w))
      (g (Function.update t j z)) (t i))
    (hγ : HasDerivAt (fun z ↦ g (Function.update t j z)) γ (t j)) :
    iteratedFDeriv 𝕜 2 f t ![Pi.single i 1, Pi.single j 1] = γ := by
  exact iteratedFDeriv_two_single_eq_of_hasDerivAt_update hij hf
    (g := fun z ↦ g (Function.update t j z)) hg hγ
