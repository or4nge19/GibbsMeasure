/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# A continuous bilinear map applied to two absolutely summable families

For a continuous bilinear map `P` and absolutely summable families `a`, `b`, the family
`(i, j) ↦ P (a i) (b j)` is summable and `∑' (i, j), P (a i) (b j) = P (∑' a) (∑' b)`
(`ContinuousLinearMap.tsum_prod_apply_apply`): the bilinear form of
`tsum_mul_tsum_of_summable_norm`.

Searched (pin `d13f23b7`): Mathlib has the product of two absolutely summable series in a normed
ring (`tsum_mul_tsum_of_summable_norm`) and the commutation of a continuous linear map with a
sum (`ContinuousLinearMap.map_tsum`), not this bilinear form.
-/

@[expose] public section

namespace ContinuousLinearMap

variable {α β 𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]

omit [CompleteSpace E] [CompleteSpace F] in
/-- The family `(i, j) ↦ P (a i) (b j)` of two absolutely summable families is absolutely
summable. -/
theorem summable_norm_prod_apply_apply (P : E →L[𝕜] F →L[𝕜] G) {a : α → E} {b : β → F}
    (ha : Summable fun i ↦ ‖a i‖) (hb : Summable fun j ↦ ‖b j‖) :
    Summable fun p : α × β ↦ ‖P (a p.1) (b p.2)‖ := by
  have h := (ha.mul_of_nonneg hb (fun _ ↦ norm_nonneg _) fun _ ↦ norm_nonneg _).mul_left ‖P‖
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) h
  calc ‖P (a p.1) (b p.2)‖ ≤ ‖P (a p.1)‖ * ‖b p.2‖ := le_opNorm _ _
    _ ≤ ‖P‖ * ‖a p.1‖ * ‖b p.2‖ := by gcongr; exact le_opNorm _ _
    _ = ‖P‖ * (‖a p.1‖ * ‖b p.2‖) := by ring

variable [CompleteSpace G]

/-- **A continuous bilinear map commutes with a product of absolutely convergent sums**:
`∑' (i, j), P (a i) (b j) = P (∑' i, a i) (∑' j, b j)`. -/
theorem tsum_prod_apply_apply (P : E →L[𝕜] F →L[𝕜] G) {a : α → E} {b : β → F}
    (ha : Summable fun i ↦ ‖a i‖) (hb : Summable fun j ↦ ‖b j‖) :
    ∑' p : α × β, P (a p.1) (b p.2) = P (∑' i, a i) (∑' j, b j) := by
  have hs := (P.summable_norm_prod_apply_apply ha hb).of_norm
  rw [hs.tsum_prod' fun i ↦ ((P (a i)).summable hb.of_norm)]
  simp_rw [← (P (a _)).map_tsum hb.of_norm]
  have h := (P.flip (∑' j, b j)).map_tsum ha.of_norm
  simp only [flip_apply] at h
  exact h.symm

end ContinuousLinearMap
