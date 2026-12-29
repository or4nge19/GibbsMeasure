/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Derivatives under continuous linear composition in topological vector spaces

Precomposition and postcomposition by a continuous linear map preserve the derivative defined
by `HasFDerivAtFilter`. No norm on the spaces is needed. This applies in particular to operator
spaces carrying their native topology, before choosing any operator norm.
-/

@[expose] public section

open Filter

open scoped Topology

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
  [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G]

/-- Precomposition by a continuous linear map preserves a derivative along a filter. -/
theorem HasFDerivAtFilter.comp_continuousLinearMap_tvs {f : F → G} {f' : F →L[𝕜] G}
    {L : Filter (F × F)} {L' : Filter (E × E)} (h : HasFDerivAtFilter f f' L)
    (g : E →L[𝕜] F) (hL : Tendsto (Prod.map g g) L' L) :
    HasFDerivAtFilter (f ∘ g) (f'.comp g) L' := by
  refine .of_isLittleOTVS ?_
  have ho := h.isLittleOTVS.comp_tendsto hL
  have hb := g.isBigOTVS_comp (f := fun p : E × E ↦ p.1 - p.2) (l := L')
  simp only [Function.comp_def, map_sub] at hb
  simpa only [Function.comp_def, Prod.map_fst, Prod.map_snd,
    ContinuousLinearMap.comp_apply, map_sub] using ho.trans_isBigOTVS hb

/-- Postcomposition by a continuous linear map preserves a derivative along a filter. -/
theorem ContinuousLinearMap.comp_hasFDerivAtFilter_tvs (g : F →L[𝕜] G) {f : E → F}
    {f' : E →L[𝕜] F} {L : Filter (E × E)} (h : HasFDerivAtFilter f f' L) :
    HasFDerivAtFilter (g ∘ f) (g.comp f') L := by
  refine .of_isLittleOTVS ?_
  have hb := g.isBigOTVS_comp
    (f := fun p : E × E ↦ f p.1 - f p.2 - f' (p.1 - p.2)) (l := L)
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, map_sub] using
    hb.trans_isLittleOTVS h.isLittleOTVS

/-- The chain rule for precomposition by a continuous linear map in topological vector spaces. -/
theorem HasFDerivAt.comp_continuousLinearMap_tvs {f : F → G} {f' : F →L[𝕜] G}
    (g : E →L[𝕜] F) (x : E) (h : HasFDerivAt f f' (g x)) :
    HasFDerivAt (f ∘ g) (f'.comp g) x :=
  HasFDerivAtFilter.comp_continuousLinearMap_tvs h g
    (g.continuous.tendsto x |>.prodMap (tendsto_pure_pure ..))

/-- The chain rule for postcomposition by a continuous linear map in topological vector spaces. -/
theorem ContinuousLinearMap.comp_hasFDerivAt_tvs (g : F →L[𝕜] G) {f : E → F}
    {f' : E →L[𝕜] F} {x : E} (h : HasFDerivAt f f' x) :
    HasFDerivAt (g ∘ f) (g.comp f') x :=
  g.comp_hasFDerivAtFilter_tvs h

/-- The derivative along a line through zero is the Fréchet derivative applied to its direction,
also for maps between topological vector spaces. -/
theorem HasFDerivAt.hasDerivAt_comp_smul [ContinuousSMul 𝕜 E] [ContinuousSMul 𝕜 F] {f : E → F}
    {f' : E →L[𝕜] F} (h : HasFDerivAt f f' 0) (v : E) :
    HasDerivAt (fun t : 𝕜 ↦ f (t • v)) (f' v) 0 := by
  let g := ContinuousLinearMap.toSpanSingleton 𝕜 v
  have hg : HasFDerivAt f f' (g 0) := by simpa [g] using h
  have hd := HasFDerivAt.comp_continuousLinearMap_tvs g (0 : 𝕜) hg
  simpa [g, Function.comp_def] using hd.hasDerivAt
