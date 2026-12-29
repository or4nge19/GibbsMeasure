/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-!
# A continuous linear map on a finite product as the sum of its coordinate restrictions

A continuous linear map `T : (β → E) →L[𝕜] F` on a finite product is the sum of its restrictions
`T ∘ single b` to the coordinates, and the norm of each restriction is at most any bound of `T`
on that coordinate. This is the coordinate form in which a functional on fields is a field of
functionals (no basis, no pairing).

* `ContinuousLinearMap.exists_forall_eq_sum_apply_and_norm_le`.
-/

@[expose] public section

namespace ContinuousLinearMap

/-- **A continuous linear map on a finite product is the sum of its coordinate restrictions**: if
`‖T (u at b)‖ ≤ c b ‖u‖` for every coordinate `b` and every `u`, then `T w = ∑_b φ b (w b)` for
the family `φ b = T ∘ single b`, with `‖φ b‖ ≤ c b`. -/
theorem exists_forall_eq_sum_apply_and_norm_le {𝕜 β E F : Type*} [NontriviallyNormedField 𝕜]
    [Fintype β] [DecidableEq β] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] (T : (β → E) →L[𝕜] F) (c : β → ℝ)
    (hc : ∀ b, 0 ≤ c b) (hT : ∀ b (u : E), ‖T (Pi.single b u)‖ ≤ c b * ‖u‖) :
    ∃ φ : β → E →L[𝕜] F, (∀ w, T w = ∑ b, φ b (w b)) ∧ ∀ b, ‖φ b‖ ≤ c b := by
  refine ⟨fun b ↦ T.comp (ContinuousLinearMap.single 𝕜 (fun _ : β ↦ E) b), fun w ↦ ?_,
    fun b ↦ opNorm_le_bound _ (hc b) fun u ↦ hT b u⟩
  have hw : (∑ b, Pi.single b (w b) : β → E) = w := by
    funext x
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [← hw]
  rw [map_sum]
  exact Finset.sum_congr rfl fun b _ ↦ rfl

end ContinuousLinearMap
