/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Operator.BilinearConvergence
public import GibbsMeasure.Mathlib.Topology.Algebra.Module.Spaces.PointwiseConvergenceCLM

/-!
# Strong convergence from matrix elements and norms on total sets

A uniformly bounded family `T i : E →L[𝕜] F` into an inner product space converges strongly to
`T₀` as soon as, on a set `s ⊆ E` and a set `t ⊆ F` with dense linear spans,
the matrix elements `⟪v, T i u⟫` converge to `⟪v, T₀ u⟫` and the norms `‖T i u‖` to `‖T₀ u‖`
(`ContinuousLinearMap.tendsto_apply_of_tendsto_inner_of_tendsto_norm`). The uniform bound extends
the weak convergence from `t` to all test vectors
(`ContinuousLinearMap.tendsto_zero_of_mem_topologicalClosure_span`), in particular to the limit
`T₀ u`; Radon–Riesz (`tendsto_of_tendsto_inner_of_tendsto_norm`) then gives `T i u → T₀ u` for
`u ∈ s`, and the uniform bound extends this to every vector.

This is the "uniform operator bounds extend weak convergence from these `w` to all `w`, and weak
convergence plus convergence of norms gives strong convergence" step of [QED3], proof of
`prop:response-fourth`, L16016–16021.

## References

* [QED3] `QED3/QED3.tex` (upstream 31a47c5), proof of `prop:response-fourth`.
-/

@[expose] public section

open Filter
open scoped Topology InnerProductSpace

namespace ContinuousLinearMap

variable {ι 𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] {l : Filter ι}

/-- **Strong convergence from matrix elements and norms on total sets**: a uniformly bounded
family whose matrix elements converge on total sets `s ⊆ E`, `t ⊆ F`, and whose norms converge
on `s`, converges strongly. -/
theorem tendsto_apply_of_tendsto_inner_of_tendsto_norm {T : ι → E →L[𝕜] F} {T₀ : E →L[𝕜] F}
    {C : ℝ} (hC : ∀ i, ‖T i‖ ≤ C) {s : Set E} (hs : (Submodule.span 𝕜 s).topologicalClosure = ⊤)
    {t : Set F} (ht : (Submodule.span 𝕜 t).topologicalClosure = ⊤)
    (hinner : ∀ u ∈ s, ∀ v ∈ t, Tendsto (fun i ↦ ⟪v, T i u⟫_𝕜) l (𝓝 ⟪v, T₀ u⟫_𝕜))
    (hnorm : ∀ u ∈ s, Tendsto (fun i ↦ ‖T i u‖) l (𝓝 ‖T₀ u‖)) (x : E) :
    Tendsto (fun i ↦ T i x) l (𝓝 (T₀ x)) := by
  have hD : ∀ i, ‖T i - T₀‖ ≤ C + ‖T₀‖ := fun i ↦ (norm_sub_le _ _).trans (by gcongr; exact hC i)
  have hu : ∀ u ∈ s, Tendsto (fun i ↦ (T i - T₀) u) l (𝓝 0) := fun u hu ↦ by
    have hw : Tendsto (fun i ↦ innerSL 𝕜 ((T i - T₀) u) (T₀ u)) l (𝓝 0) := by
      refine tendsto_zero_of_mem_topologicalClosure_span (fun i ↦ innerSL 𝕜 ((T i - T₀) u))
        (C := (C + ‖T₀‖) * ‖u‖) (fun i ↦ ?_) (fun v hv ↦ ?_) (ht ▸ Submodule.mem_top)
      · rw [innerSL_apply_norm]
        exact ((T i - T₀).le_opNorm u).trans (by gcongr; exact hD i)
      · have h := (RCLike.continuous_conj.tendsto _).comp ((hinner u hu v hv).sub_const
          ⟪v, T₀ u⟫_𝕜)
        rw [sub_self, map_zero] at h
        refine h.congr fun i ↦ ?_
        simp only [Function.comp_apply, innerSL_apply_apply, sub_apply, map_sub,
          inner_conj_symm]
    have hw' : Tendsto (fun i ↦ ⟪T₀ u, T i u⟫_𝕜) l (𝓝 ⟪T₀ u, T₀ u⟫_𝕜) := by
      have h := ((RCLike.continuous_conj.tendsto _).comp hw).add_const ⟪T₀ u, T₀ u⟫_𝕜
      rw [map_zero, zero_add] at h
      refine h.congr fun i ↦ ?_
      simp only [Function.comp_apply, innerSL_apply_apply, sub_apply, map_sub, inner_conj_symm,
        sub_add_cancel]
    have h := tendsto_of_tendsto_inner_of_tendsto_norm (hnorm u hu) hw'
    simpa only [sub_apply, sub_self] using h.sub_const (T₀ u)
  have h := tendsto_zero_of_mem_topologicalClosure_span (fun i ↦ T i - T₀) hD hu
    (hs ▸ Submodule.mem_top : x ∈ (Submodule.span 𝕜 s).topologicalClosure)
  simpa only [sub_apply, zero_add, sub_add_cancel] using h.add_const (T₀ x)

end ContinuousLinearMap
