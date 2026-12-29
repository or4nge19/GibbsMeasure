/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# Convergence of uniformly bounded bilinear maps on total sets

For a uniformly bounded family, convergence to zero on generators extends to the closure
of their linear span. Applied to each variable of a bilinear family, this extends pair
factorization from planar tensor generators to arbitrary tests in their native norms.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace ContinuousLinearMap

variable {𝕜 E F G ι : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- Uniform operator bounds extend convergence from generators to the closure of their
linear span. The target need not be complete and the filter need not be sequential. -/
theorem tendsto_zero_of_mem_topologicalClosure_span {l : Filter ι}
    (T : ι → E →L[𝕜] F) {C : ℝ} (hC : ∀ i, ‖T i‖ ≤ C) {s : Set E}
    (hs : ∀ a ∈ s, Tendsto (fun i ↦ T i a) l (𝓝 0)) {x : E}
    (hx : x ∈ (Submodule.span 𝕜 s).topologicalClosure) :
    Tendsto (fun i ↦ T i x) l (𝓝 0) := by
  let P : Submodule 𝕜 E :=
    { carrier := {a | Tendsto (fun i ↦ T i a) l (𝓝 0)}
      zero_mem' := by simpa only [mem_ofPred_eq, map_zero] using
        (tendsto_const_nhds : Tendsto (fun _ : ι ↦ (0 : F)) l (𝓝 0))
      add_mem' := fun ha hb ↦ by
        simpa only [mem_ofPred_eq, map_add, zero_add] using ha.add hb
      smul_mem' := fun c a ha ↦ by
        simpa only [mem_ofPred_eq, map_smul, smul_zero] using ha.const_smul c }
  have heq : Equicontinuous ((↑) ∘ T) :=
    (show (∃ C : ℝ, ∀ i, ‖T i‖ ≤ C) ↔ Equicontinuous ((↑) ∘ T) from
      (NormedSpace.equicontinuous_tfae T).out 6 2).1 ⟨C, hC⟩
  have hclosed : IsClosed (P : Set E) :=
    heq.isClosed_setOfPred_tendsto continuous_const
  have hspan : Submodule.span 𝕜 s ≤ P := Submodule.span_le.2 hs
  exact (Submodule.span 𝕜 s).topologicalClosure_minimal hspan hclosed hx

/-- A uniformly bounded bilinear family vanishing in the limit on pairs of generators
vanishes on both closed linear spans. Neither coefficient space needs an inner product. -/
theorem tendsto_zero_bilin_of_mem_topologicalClosure_span {l : Filter ι}
    (B : ι → E →L[𝕜] F →L[𝕜] G) {C : ℝ} (hC : ∀ i, ‖B i‖ ≤ C)
    {s : Set E} {t : Set F}
    (hst : ∀ a ∈ s, ∀ b ∈ t, Tendsto (fun i ↦ B i a b) l (𝓝 0))
    {x : E} {y : F} (hx : x ∈ (Submodule.span 𝕜 s).topologicalClosure)
    (hy : y ∈ (Submodule.span 𝕜 t).topologicalClosure) :
    Tendsto (fun i ↦ B i x y) l (𝓝 0) := by
  have hb (b : F) (ht : b ∈ t) : Tendsto (fun i ↦ B i x b) l (𝓝 0) := by
    apply tendsto_zero_of_mem_topologicalClosure_span (fun i ↦ (B i).flip b)
      (C := C * ‖b‖) (fun i ↦ ?_) (fun a ha ↦ hst a ha b ht) hx
    exact ((B i).flip.le_opNorm b).trans (by
      rw [opNorm_flip]
      exact mul_le_mul_of_nonneg_right (hC i) (norm_nonneg b))
  apply tendsto_zero_of_mem_topologicalClosure_span (fun i ↦ B i x)
    (C := C * ‖x‖) (fun i ↦ ?_) hb hy
  exact ((B i).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (hC i) (norm_nonneg x))

end ContinuousLinearMap
