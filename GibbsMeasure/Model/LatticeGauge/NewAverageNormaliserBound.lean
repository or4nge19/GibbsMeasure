/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.MeasureTheory.Measure.Haar.Unitary
public import GibbsMeasure.Model.LatticeGauge.NewAverage

/-!
# The normaliser of the new averages is within the sum of its step corrections of `1`

Said first: the ALGEBRAIC HALF of CMP 98 (163) (p. 42) only, at the carrier's objects (the new
averages and their normaliser over the block average (0.4) of CMP 109, CMP 98 (89)–(91), a
READING of the print's `v_k` of (160)). The print bounds `|v_k(x) - 1| < O(1) α₁ Σ_{j<k} L^{j+1} η`
from the per-level bounds (162) of the contour averages of the new averages; here only the step
from the per-level corrections to their product, with constant `1`: the normaliser of level `i`
is within the sum over the levels `i ≤ m < K` of the bounds of its step corrections of `1`. NOT
HERE: the per-level bound (162) along the tower (one step: `norm_relativeLogAverage_le`), the
bound (161) at every level, the geometric sum, the line to the bound on `B_n` of CMP 99b p. 406.

On the carrier the non-linear (159)–(160) is `towerNewAverage_eq_gaugeTransform`: the root average
of a field is its new average conjugated by `towerNewNormalizer` at the two end points of a link,
and the recursion of `towerNewNormalizer` (the normaliser of the finer level at the block centre
times the correction of the step) is the product (160), the finest factor first.

* `norm_towerNewNormalizer_sub_one_le`: the step corrections `exp (i θ_m)` within `β m` of `1`;
* `norm_towerNewNormalizer_sub_one_le_of_stepNewGauge`: the exponents `θ_m` at most `β m`.
-/

@[expose] public section

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]
  {L N K : ℕ} (F : (ι → ℤ) → Finset (List (ι × Bool)))
  (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)

/-- Said first: the algebraic half of CMP 98 (163) (p. 42) at the carrier's normaliser (a READING
of `v_k` of (160)); the per-level bounds `β m` are premises on numbers (always met with `β m = 2`),
not supplied here from (161)–(162).

**The normaliser is within the sum of its step corrections of `1`**: if the correction
`exp (i θ_m)` of every level `m < K` (`stepNewGauge`) is within `β m` of `1` at every site, then
the normaliser of level `i` is within `∑_{i ≤ m < K} β m` of `1` at every site. -/
theorem norm_towerNewNormalizer_sub_one_le
    (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {β : ℕ → ℝ}
    (hβ : ∀ m < K, ∀ z : ι → ZMod (towerSize L N m),
      ‖((selfAdjoint.expUnitary (stepNewGauge F L (towerSize L N m)
        (levelFieldN A L N K U (m + 1)) (towerNewAverage F U W (m + 1)) z) : unitary A) : A) - 1‖
        ≤ β m)
    (i : ℕ) : ∀ z : ι → ZMod (towerSize L N i),
      ‖((towerNewNormalizer F U W i z : unitary A) : A) - 1‖ ≤ ∑ m ∈ Finset.Ico i K, β m := by
  have hmul : ∀ u e : unitary A,
      ‖((u * e : unitary A) : A) - 1‖ ≤ ‖(e : A) - 1‖ + ‖(u : A) - 1‖ := fun u e ↦ by
    have key : ((u * e : unitary A) : A) - 1 = (u : A) * ((e : A) - 1) + ((u : A) - 1) := by
      rw [Submonoid.coe_mul]
      noncomm_ring
    rw [key]
    refine (norm_add_le _ _).trans ?_
    rw [CStarRing.norm_coe_unitary_mul]
  induction h : K - i generalizing i with
  | zero =>
    intro z
    rw [towerNewNormalizer_of_le F U W (by omega), Finset.Ico_eq_empty_of_le (by omega),
      Finset.sum_empty]
    simp
  | succ n ih =>
    intro z
    have hi : i < K := by omega
    rw [towerNewNormalizer_of_lt F U W hi, Finset.sum_eq_sum_Ico_succ_bot hi]
    exact (hmul _ _).trans
      (add_le_add (hβ i hi z) (ih (i + 1) (by omega) (torusBlockCenter L (towerSize L N i) z)))

/-- Said first: as `norm_towerNewNormalizer_sub_one_le`, with the exponents of the step
corrections (`stepNewGauge`, the self-adjoint part of the contour average of CMP 98 (105) of
the relative logarithms of the new average of the finer level) in the place of the corrections.

**The normaliser is within the sum of the exponents of its step corrections of `1`**: if
`‖θ_m‖ ≤ β m` at every site of every level `m < K`, then the normaliser of level `i` is within
`∑_{i ≤ m < K} β m` of `1` (by `‖exp (i θ) - 1‖ ≤ ‖θ‖`). -/
theorem norm_towerNewNormalizer_sub_one_le_of_stepNewGauge
    (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {β : ℕ → ℝ}
    (hβ : ∀ m < K, ∀ z : ι → ZMod (towerSize L N m),
      ‖stepNewGauge F L (towerSize L N m) (levelFieldN A L N K U (m + 1))
        (towerNewAverage F U W (m + 1)) z‖ ≤ β m)
    (i : ℕ) : ∀ z : ι → ZMod (towerSize L N i),
      ‖((towerNewNormalizer F U W i z : unitary A) : A) - 1‖ ≤ ∑ m ∈ Finset.Ico i K, β m :=
  norm_towerNewNormalizer_sub_one_le F U W
    (fun m hm z ↦ (Unitary.norm_expUnitary_sub_one_le _).trans (hβ m hm z)) i

end LatticeGauge
