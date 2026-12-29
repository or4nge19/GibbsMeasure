/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Normed.Module.DoubleDual
public import GibbsMeasure.Model.LatticeGauge.Abelian.IterTransfer
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.TowerUniform

/-!
# The linear `k`-step average at the flat background: the factor `L^k`

Said first, WHAT THIS IS: the first-order part, at the flat background (`U₀ = 1`), of the print's
route to the factor `Lⁿ` of CMP 99b p. 406 ("Denoting `Ũ′ⁿ = exp i B_n`, we have
`|B_n| < O(1) α₁ Lⁿ ξ`", by Proposition 6 of [5] = CMP 98): the linear (131) and the linear
(159)–(163) of CMP 98, at the carrier's averages (the root average (0.4) of CMP 109 and its
straight-line part), for a field bounded on ALL links (the print asks the bound on `B^j(Λ_j)` only).
WHAT THIS IS NOT: a step of the print's NON-LINEAR argument, except `abs_iterLineAverage_apply_le`
(at `U₀ = 1` it is the bound on the linear part `Q_j(U₀) A` by which (130) gives (131), p. 38);
nor the non-linear (162)–(163) along the tower, the quadratic remainders of (130), a curved
background. The non-linear (159)–(160) is on the carrier in absolute form:
`towerNewAverage_eq_gaugeTransform` (the root average of a field is its new average conjugated by
the normaliser `towerNewNormalizer`, whose recursion is the product (160)).

The print's route is the proof of CMP 98 Proposition 6 (p. 42): (159) writes the relative average
as the NEW average conjugated by `v_k` at the two end points of the link, (160) gives `v_k` as the
product of the contour averages of the new averages of the lower levels, (161) bounds the new
average by `2 α₁ L^j η` (Proposition 4, (131), p. 38), and (162)–(163) sum the contour averages
geometrically; the factors `v_k` sit at the end points, so they do not accumulate along a path of
coarse links. At the flat background and to first order the carrier has every step: the linear
part of the new average is the straight-line average (CMP 98 (125), p. 36;
`Abelian.torusLineAverage`), the linear (159)–(160) is
`Abelian.iterBlockAverage_eq_iterLineAverage_sub_gradient` (`k` root averages are `k` line averages
minus the gradient of `Abelian.iterContourPotential`, the contour potentials of the successive line
averages at the iterated centres), and the linear (162)–(163) is
`Abelian.abs_iterContourPotential_le` (`2 d (L^k - 1) M`, uniformly in `k`). This file adds:

* `Abelian.abs_iterLineAverage_apply_le`: the linear part of (131): `k` line averages of a field
  bounded by `M` are bounded by `L^k M` (constant `1`);
* `Abelian.abs_iterBlockAverage_apply_le`: `k` root averages are bounded by `(1 + 4 d) L^k M`;
* `towerAverage_eq_iterBlockAverage`: the two composites of `Abelian.torusBlockAverage` agree;
* `norm_iterLinearAverageC_apply_le`: **the linearised `k`-step average of a field with values in a
  C⋆-algebra, bounded by `M` on every link, is bounded by `(1 + 4 d) L^k M`** — the linear part, at
  the flat background, of the bound on `B_n` of CMP 99b p. 406, with a constant of `d` only (never
  `C^k`, which iterating a one-step bound would give).

NOT HERE (owed next): (163) on the carrier's tower, a bound on `towerNewNormalizer` by the sum
over the levels of the contour averages (162) (one step: `norm_relativeLogAverage_le`), and the
line from (159), (161) and (163) to the bound on `B_n`.
-/

@[expose] public section

open Finset

namespace LatticeGauge

namespace Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N]

/-- Said first: real fields, the straight-line average (the linear part at the flat background of
the NEW average, CMP 98 (125), p. 36).

**The linear part of (131)**: `k` straight-line averages of a field bounded by `M` on every link
are bounded by `L^k M`; at `U₀ = 1` this is the bound on `Q_j(U₀) A` by which (130) gives (131)
(CMP 98 p. 38). -/
theorem abs_iterLineAverage_apply_le (k : ℕ)
    (X : LatticeLink (ι → ZMod (towerSize L N k)) ι → ℝ) {M : ℝ} (hX : ∀ l, |X l| ≤ M)
    (c : LatticeLink (ι → ZMod N) ι) :
    |iterLineAverage L N k X c| ≤ (L : ℝ) ^ k * M := by
  induction k generalizing M with
  | zero =>
    change |X c| ≤ (L : ℝ) ^ 0 * M
    rw [pow_zero, one_mul]
    exact hX c
  | succ k ih =>
    have h1 : ∀ l, |torusLineAverage L (towerSize L N k) X l| ≤ L * M :=
      fun l ↦ abs_torusLineAverage_apply_le l fun l' _ ↦ hX l'
    have h2 := ih (torusLineAverage L (towerSize L N k) X) h1
    calc |iterLineAverage L N (k + 1) X c|
        = |iterLineAverage L N k (torusLineAverage L (towerSize L N k) X) c| := rfl
      _ ≤ (L : ℝ) ^ k * (L * M) := h2
      _ = (L : ℝ) ^ (k + 1) * M := by ring

/-- Said first: real fields, the root average (0.4) of CMP 109 at the flat background, linear part.

**`k` root averages are bounded by `(1 + 4 d) L^k M`**: the linear (159)–(163) of CMP 98 (p. 42)
at the flat background — the line averages give `L^k M`, the contour potentials at the two end
points `2 d (L^k - 1) M` each. -/
theorem abs_iterBlockAverage_apply_le (hL : 2 ≤ L) (k : ℕ)
    (X : LatticeLink (ι → ZMod (towerSize L N k)) ι → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hX : ∀ l, |X l| ≤ M) (c : LatticeLink (ι → ZMod N) ι) :
    |iterBlockAverage L N k X c| ≤ (1 + 4 * Fintype.card ι) * (L : ℝ) ^ k * M := by
  have hP (z : ι → ZMod N) : |iterContourPotential L N k X z| ≤
      2 * Fintype.card ι * ((L : ℝ) ^ k - 1) * M :=
    abs_iterContourPotential_le hL k X hM z fun l _ ↦ hX l
  obtain ⟨h1a, h1b⟩ := abs_le.1 (abs_iterLineAverage_apply_le k X hX c)
  obtain ⟨h2a, h2b⟩ := abs_le.1 (hP (c.target (Pi.single · 1)))
  obtain ⟨h3a, h3b⟩ := abs_le.1 (hP c.site)
  have hd : (0 : ℝ) ≤ Fintype.card ι * M := mul_nonneg (Nat.cast_nonneg _) hM
  rw [iterBlockAverage_eq_iterLineAverage_sub_gradient, Pi.sub_apply, gradient_apply]
  exact abs_le.2 ⟨by linarith, by linarith⟩

end Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N]

omit [NeZero L] [NeZero N] in
/-- **The two composites of the abelian root average agree**: `towerAverage` (TowerLinear) and
`Abelian.iterBlockAverage` (Gaussian) are the same `S`-fold composite of
`Abelian.torusBlockAverage`. -/
theorem towerAverage_eq_iterBlockAverage (S : ℕ) :
    towerAverage (ι := ι) L N S = Abelian.iterBlockAverage L N S := by
  induction S with
  | zero => rfl
  | succ S ih =>
    change towerAverage L N S ∘ₗ towerStep L N S =
      (Abelian.iterBlockAverage L N S).comp (Abelian.torusBlockAverage L (towerSize L N S))
    rw [ih]
    rfl

/-- Said first: at the flat background (`U₀ = 1`), the LINEAR part (`iterLinearAverageC`, the
linearisation at `0` of `-i log` of the `k`-step root average (0.4) of CMP 109), a field bounded on
ALL links (the print: on `B^j(Λ_j)` only); the non-linear statement is owed.

**The linear part of the bound on `B_n` of CMP 99b p. 406**: for `L ≥ 2`, a field `h` with values
in a C⋆-algebra and `‖h l‖ ≤ M` on every link of the level `k`, every coarse link `c` has
`‖Q^k h (c)‖ ≤ (1 + 4 d) L^k M`, a constant of `d` only (the print's `O(1) α₁ Lⁿ ξ` with
`M = α₁ ξ`). -/
theorem norm_iterLinearAverageC_apply_le {A : Type*} [CStarAlgebra A] (hL : 2 ≤ L) (k : ℕ)
    (h : LatticeLink (ι → ZMod (towerSize L N k)) ι → A) {M : ℝ} (hM : 0 ≤ M)
    (hh : ∀ l, ‖h l‖ ≤ M) (c : LatticeLink (ι → ZMod N) ι) :
    ‖iterLinearAverageC A L N k h c‖ ≤ (1 + 4 * Fintype.card ι) * (L : ℝ) ^ k * M := by
  refine NormedSpace.norm_le_dual_bound ℝ _ (mul_nonneg (by positivity) hM) fun φ ↦ ?_
  have hφ : ∀ l, |φ (h l)| ≤ ‖φ‖ * M := fun l ↦ by
    have h1 := φ.le_opNorm (h l)
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (hh l) (norm_nonneg φ))
  rw [Real.norm_eq_abs, map_iterLinearAverageC φ k h c, towerAverage_eq_iterBlockAverage]
  have h2 := Abelian.abs_iterBlockAverage_apply_le hL k (fun l ↦ φ (h l))
    (mul_nonneg (norm_nonneg φ) hM) hφ c
  calc _ ≤ (1 + 4 * Fintype.card ι) * (L : ℝ) ^ k * (‖φ‖ * M) := h2
    _ = (1 + 4 * Fintype.card ι) * (L : ℝ) ^ k * M * ‖φ‖ := by ring

end LatticeGauge
