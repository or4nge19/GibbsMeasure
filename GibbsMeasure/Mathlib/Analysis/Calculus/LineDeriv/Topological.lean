/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Directional derivatives on topological vector spaces

Restricting the Fréchet remainder to an affine line works with the product topology even
when the domain has infinitely many factors. The normed-domain version at Mathlib
`d13f23b7` is `HasFDerivAt.hasLineDerivAt` in `Analysis.Calculus.LineDeriv.Basic`.
-/

@[expose] public section

open Asymptotics Filter Topology

/-- On a topological vector space the Fréchet derivative gives every line derivative. -/
theorem HasFDerivAt.hasLineDerivAt_of_continuousSMul
    {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {f' : E →L[𝕜] F} {x : E}
    (hf : HasFDerivAt f f' x) (v : E) : HasLineDerivAt 𝕜 f (f' v) x v := by
  have ht : Tendsto (fun t : 𝕜 ↦ x + t • v) (𝓝 0) (𝓝 x) := by
    simpa using! (continuous_const.add (continuous_id.smul continuous_const) :
      Continuous fun t : 𝕜 ↦ x + t • v).tendsto 0
  have h : (fun t : 𝕜 ↦ f (x + t • v) - f x - t • f' v) =o[𝕜; 𝓝 0] (fun t ↦ t • v) := by
    simpa [Function.comp_def] using hf.isLittleOTVS.comp_tendsto ht
  apply HasFDerivAt.of_isLittleOTVS
  simpa using! h.trans_isBigOTVS (ContinuousLinearMap.toSpanSingleton 𝕜 v).isBigOTVS_id
