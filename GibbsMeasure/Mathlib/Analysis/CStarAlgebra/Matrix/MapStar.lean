/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Entrywise conjugation of complex matrices is an `L²` isometry

`Matrix.l2_opNorm_map_star`: `‖A.map star‖ = ‖A‖` for the `L²` operator norm on rectangular
complex matrices (`(Ā v)_i = conj ((A v̄)_i)`, read through `sum_norm_mulVec_sq_le` and
`l2_opNorm_le_of_sum_norm_mulVec_sq_le`). Consumer: the quaternionic structure `M ↦ J M̄ J⋆` of
`M₂(ℂ)` does not increase norms (`LatticeGauge.IsFaithfulTolerance.isSpecialUnitaryTolerance_two`).

Searched (pin `d13f23b7`): `Mathlib/Analysis/CStarAlgebra/Matrix.lean` has
`l2_opNorm_conjTranspose` and no entrywise-conjugation or transpose form. Mathlib home: next to
`l2_opNorm_conjTranspose`. Kept out of the carrier's `…CStarAlgebra.Matrix` (imported by 900
modules) so that adding it does not rebuild them.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace Matrix

/-- **Entrywise conjugation preserves the `L²` operator norm**: `(Ā v)_i = conj ((A v̄)_i)`, so
`‖Ā‖ ≤ ‖A‖`, and `Ā̄ = A`. -/
theorem l2_opNorm_map_star {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) : ‖A.map star‖ = ‖A‖ := by
  have key (B : Matrix m n ℂ) : ‖B.map star‖ ≤ ‖B‖ := by
    refine l2_opNorm_le_of_sum_norm_mulVec_sq_le (norm_nonneg _) fun v ↦ ?_
    have h := sum_norm_mulVec_sq_le B (star v)
    have hv (i : m) : (B.map star *ᵥ v) i = star ((B *ᵥ star v) i) := by
      simp [mulVec, dotProduct, star_sum, mul_comm]
    simp only [hv, norm_star]
    simpa [norm_star] using h
  refine le_antisymm (key A) ?_
  have h := key (A.map star)
  rwa [Matrix.map_map, show (star ∘ star : ℂ → ℂ) = id from funext star_star, Matrix.map_id]
    at h

end Matrix
