/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Inverses from a summable geometric series

In a Hausdorff topological ring, if `x ^ n` is summable then `1 - x` is a unit with inverse
`∑' n, x ^ n` (`Summable.isUnit_one_sub`, `Summable.ringInverse_one_sub`). An **approximate right
inverse** `a * s = 1 - x` then gives the exact right inverse `s * ∑' n, x ^ n`
(`Summable.mul_mul_tsum_pow_eq_one`), and in a Dedekind-finite ring (`IsDedekindFiniteMonoid`,
e.g. a square matrix ring over an `IsStablyFiniteRing`) `a` is a unit with
`Ring.inverse a = s * ∑' n, x ^ n` (`Summable.ringInverse_eq_mul_tsum_pow`), the sum of the series
`∑ₙ s xⁿ` (`Summable.hasSum_mul_pow_ringInverse`). The left versions are
`Summable.tsum_pow_mul_mul_eq_one` and `Summable.ringInverse_eq_tsum_pow_mul`.

This is the algebra of a parametrix: `s` inverts `a` up to the defect `x`, and the Neumann series
of the defect corrects it. The summability is the analytic input, supplied by whatever norm
controls the defect (for kernels, a weighted Schur norm, `Mathlib/Analysis/Matrix/WeightedNorm`).

Searched (pin `d13f23b7`): `Summable.one_sub_mul_tsum_pow`, `Summable.tsum_pow_mul_one_sub`
(`Mathlib/Topology/Algebra/InfiniteSum/Ring.lean`, the two cancellations); `Units.oneSub`,
`NormedRing.inverse_one_sub`, `geom_series_eq_inverse` (`Mathlib/Analysis/SpecificLimits/Normed`)
need `‖x‖ < 1` in the ring's own norm. No approximate-inverse form.
-/

@[expose] public section

namespace Summable

variable {α : Type*} [Ring α] [TopologicalSpace α] [IsTopologicalRing α] [T2Space α] {a s x : α}

/-- If `x ^ n` is summable, `1 - x` is a unit. -/
theorem isUnit_one_sub (h : Summable (x ^ ·)) : IsUnit (1 - x) :=
  ⟨⟨1 - x, ∑' n, x ^ n, h.one_sub_mul_tsum_pow, h.tsum_pow_mul_one_sub⟩, rfl⟩

/-- If `x ^ n` is summable, the inverse of `1 - x` is the geometric series `∑' n, x ^ n`. -/
theorem ringInverse_one_sub (h : Summable (x ^ ·)) : Ring.inverse (1 - x) = ∑' n, x ^ n :=
  Ring.inverse_unit ⟨1 - x, ∑' n, x ^ n, h.one_sub_mul_tsum_pow, h.tsum_pow_mul_one_sub⟩

/-- **An approximate right inverse is corrected by the Neumann series of its defect**: if
`a * s = 1 - x` and `x ^ n` is summable, then `s * ∑' n, x ^ n` is a right inverse of `a`. -/
theorem mul_mul_tsum_pow_eq_one (h : Summable (x ^ ·)) (has : a * s = 1 - x) :
    a * (s * ∑' n, x ^ n) = 1 := by
  rw [← mul_assoc, has, h.one_sub_mul_tsum_pow]

/-- **An approximate left inverse is corrected by the Neumann series of its defect**: if
`s * a = 1 - x` and `x ^ n` is summable, then `(∑' n, x ^ n) * s` is a left inverse of `a`. -/
theorem tsum_pow_mul_mul_eq_one (h : Summable (x ^ ·)) (hsa : s * a = 1 - x) :
    (∑' n, x ^ n) * s * a = 1 := by
  rw [mul_assoc, hsa, h.tsum_pow_mul_one_sub]

variable [IsDedekindFiniteMonoid α]

/-- In a Dedekind-finite ring, `a * s = 1 - x` with `x ^ n` summable makes `a` a unit. -/
theorem isUnit_of_mul_eq_one_sub (h : Summable (x ^ ·)) (has : a * s = 1 - x) : IsUnit a :=
  ⟨⟨a, _, h.mul_mul_tsum_pow_eq_one has, mul_eq_one_comm.1 (h.mul_mul_tsum_pow_eq_one has)⟩, rfl⟩

/-- **The parametrix formula**: in a Dedekind-finite ring, `a * s = 1 - x` with `x ^ n` summable
gives `a⁻¹ = s * ∑' n, x ^ n`. -/
theorem ringInverse_eq_mul_tsum_pow (h : Summable (x ^ ·)) (has : a * s = 1 - x) :
    Ring.inverse a = s * ∑' n, x ^ n :=
  Ring.inverse_unit
    ⟨a, _, h.mul_mul_tsum_pow_eq_one has, mul_eq_one_comm.1 (h.mul_mul_tsum_pow_eq_one has)⟩

/-- **The parametrix series**: in a Dedekind-finite ring, `a * s = 1 - x` with `x ^ n` summable
gives `a⁻¹ = ∑ₙ s xⁿ`. -/
theorem hasSum_mul_pow_ringInverse (h : Summable (x ^ ·)) (has : a * s = 1 - x) :
    HasSum (fun n ↦ s * x ^ n) (Ring.inverse a) := by
  rw [h.ringInverse_eq_mul_tsum_pow has]
  exact h.hasSum.mul_left s

/-- **The left parametrix formula**: in a Dedekind-finite ring, `s * a = 1 - x` with `x ^ n`
summable gives `a⁻¹ = (∑' n, x ^ n) * s`. -/
theorem ringInverse_eq_tsum_pow_mul (h : Summable (x ^ ·)) (hsa : s * a = 1 - x) :
    Ring.inverse a = (∑' n, x ^ n) * s :=
  Ring.inverse_unit
    ⟨a, _, mul_eq_one_comm.1 (h.tsum_pow_mul_mul_eq_one hsa), h.tsum_pow_mul_mul_eq_one hsa⟩

end Summable
