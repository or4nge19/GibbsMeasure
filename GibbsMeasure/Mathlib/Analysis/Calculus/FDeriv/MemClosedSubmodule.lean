/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # The derivative at `0` along a ray mapped into a closed subspace -/

@[expose] public section

open Filter Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- If `f 0 = 0` and `f (t • v) ∈ T` for small `t > 0`, `T` closed, then `f' v ∈ T` (the limit
of the slopes `t⁻¹ • f (t • v)`). -/
theorem HasFDerivAt.apply_mem_of_eventually_smul_mem {f : E → F} {f' : E →L[ℝ] F}
    (hf : HasFDerivAt f f' 0) (h0 : f 0 = 0) {T : Submodule ℝ F} (hT : IsClosed (T : Set F))
    {v : E} (hv : ∀ᶠ t in 𝓝[>] (0 : ℝ), f (t • v) ∈ T) : f' v ∈ T := by
  have hl : HasDerivAt (fun t : ℝ ↦ t • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have hf0 : HasFDerivAt f f' ((fun t : ℝ ↦ t • v) 0) := by simpa using hf
  have hs := (hasDerivAt_iff_tendsto_slope.1 (hf0.comp_hasDerivAt (0 : ℝ) hl)).mono_left
    (nhdsWithin_mono (0 : ℝ) fun t (ht : t ∈ Set.Ioi (0 : ℝ)) ↦
      Set.mem_compl_singleton_iff.2 (ne_of_gt ht))
  refine hT.mem_of_tendsto hs ?_
  filter_upwards [hv] with t ht
  simp only [slope_def_module, Function.comp_apply, zero_smul, h0, sub_zero]
  exact T.smul_mem _ ht
