/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartNewAverage

/-!
# The composite of normalised steps reads the cone of a link (T2-0)

T. Bałaban, CMP 98 (1985) 17, §D: Proposition 4 ("an analytic function of the variables `A_b`,
`b ⊂ B^k(c₋) ∪ B^k(c₊)`") for the composite (127), (150) of the normalised steps; the step T2-0 of
the tower route to CMP 98 Proposition 5 (lane BAL-P4, r6 tower.md (iii)). At the flat background:
T2 delivers CMP 102b (72) at `U₀ = 1`, the form used in §F (Proposition 8, (8)–(10)); (72) at a
regular background (§§C–E, §G) is owed as T2′.

* `IsStepChart.towerStepUnits_apply_congr`: for a step with the two-block locality (s3) on every
  torus `M ≥ M₀` and a tower with `M₀ ≤ N`, the composite `towerStepUnits S W i c` at a link `c`
  of level `i` depends only on `W` at the links of the finest torus whose two end points lie in the
  blocks of level `i` of `c₋` and `c₊` (the cone `B^{K-i}(c₋) ∪ B^{K-i}(c₊)` of `c`). Proof by
  decreasing induction on the level: by (s3) the step of level `i` reads the double block of `c`
  at level `i + 1` (`LargeField.doubleBlockLinks`), and the cone of every link of that double
  block lies in the cone of `c` (`LargeField.towerIndex_towerIndex`,
  `towerIndex_succ_self_eq_torusBlockIndex`). Global in the fields (no ball): this is why (s3) is
  stated for all fields of units.
* `towerNewAverageUnits_one_apply_congr_of_cone`: the instance at the new averages of (0.4) at the
  flat background (`isStepChart_stepNewAverageUnits`, `towerStepUnits_stepNewAverageUnits`), on
  every tower with `2 (R + 1) ≤ L N`.
-/

@[expose] public section

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

namespace IsStepChart

variable {L M₀ : ℕ} [NeZero L]
  {S : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Aˣ) → LatticeLink (ι → ZMod M) ι → Aˣ}
  {r B : ℝ}

/-- **T2-0: the composite of normalised steps reads only the cone of a link** (CMP 98 §D,
Proposition 4, for the composite (127), (150); at the flat background): if `M₀ ≤ N`, then for a
link `c` of level `i ≤ K` and two fields `W`, `W′` of the finest torus that agree at every link
whose two end points have their sites of level `i` in `{c₋, c₊}`,
`towerStepUnits S W i c = towerStepUnits S W′ i c`. -/
theorem towerStepUnits_apply_congr (hS : IsStepChart L M₀ S r B) {N K : ℕ} [NeZero N]
    (hN : M₀ ≤ N) (W W' : LatticeLink (ι → ZMod (towerSize L N K)) ι → Aˣ) {i : ℕ} (hi : i ≤ K)
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι)
    (hW : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      (towerIndex L N K i l.site = c.site ∨
        towerIndex L N K i l.site = c.site + Pi.single c.dir 1) →
      (towerIndex L N K i (l.site + Pi.single l.dir 1) = c.site ∨
        towerIndex L N K i (l.site + Pi.single l.dir 1) = c.site + Pi.single c.dir 1) →
      W l = W' l) :
    towerStepUnits S W i c = towerStepUnits S W' i c := by
  induction hi using Nat.decreasingInduction with
  | self =>
    rw [towerStepUnits_self, towerStepUnits_self]
    exact hW c (Or.inl (towerIndex_self _)) (Or.inr (towerIndex_self _))
  | of_succ i hiK ih =>
    rw [towerStepUnits_of_lt S W hiK, towerStepUnits_of_lt S W' hiK]
    have hM : M₀ ≤ towerSize L N i := hN.trans (by
      rw [towerSize_eq]
      exact Nat.le_mul_of_pos_left N (pow_pos (NeZero.pos L) i))
    refine hS.congr (towerSize L N i) hM _ _ c fun l hl ↦ ?_
    simp only [LargeField.doubleBlockLinks, Finset.mem_filter, Finset.mem_univ, true_and] at hl
    have key : ∀ y : ι → ZMod (towerSize L N K),
        (towerIndex L N K (i + 1) y = l.site ∨
          towerIndex L N K (i + 1) y = l.site + Pi.single l.dir 1) →
        (towerIndex L N K i y = c.site ∨ towerIndex L N K i y = c.site + Pi.single c.dir 1) := by
      intro y hy
      have e1 : towerIndex L N K i y =
          torusBlockIndex L (towerSize L N i) (towerIndex L N K (i + 1) y) :=
        (LargeField.towerIndex_towerIndex (Nat.le_succ i) hiK y).symm.trans
          (towerIndex_succ_self_eq_torusBlockIndex i _)
      rw [e1]
      rcases hy with h | h
      · rw [h]
        exact hl.1
      · rw [h]
        exact hl.2
    exact ih l fun l' h1 h2 ↦ hW l' (key _ h1) (key _ h2)

end IsStepChart

variable {L : ℕ} [NeZero L]

/-- **T2-0 at the new averages of (0.4)** (the witness of `IsStepChart.towerStepUnits_apply_congr`
at the flat background): on every tower with `2 (R + 1) ≤ L N` (`R = coarsePlaquetteRadius`),
the new average `towerNewAverageUnits contourFamily 1 W i c` of level `i ≤ K` depends only on `W`
at the links of the finest torus whose two end points have their sites of level `i` in
`{c₋, c₊}`. -/
theorem towerNewAverageUnits_one_apply_congr_of_cone [FiniteDimensional ℂ A] (hL : 2 ≤ L)
    {N K : ℕ} [NeZero N] (hN : 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N)
    (W W' : LatticeLink (ι → ZMod (towerSize L N K)) ι → Aˣ) {i : ℕ} (hi : i ≤ K)
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι)
    (hW : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      (towerIndex L N K i l.site = c.site ∨
        towerIndex L N K i l.site = c.site + Pi.single c.dir 1) →
      (towerIndex L N K i (l.site + Pi.single l.dir 1) = c.site ∨
        towerIndex L N K i (l.site + Pi.single l.dir 1) = c.site + Pi.single c.dir 1) →
      W l = W' l) :
    towerNewAverageUnits contourFamily
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) W i c =
      towerNewAverageUnits contourFamily
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) W' i c := by
  obtain ⟨r, -, B, -, H⟩ := isStepChart_stepNewAverageUnits (ι := ι) A L hL
  have h := (H N hN).towerStepUnits_apply_congr le_rfl W W' hi c hW
  rwa [towerStepUnits_stepNewAverageUnits contourFamily W hi,
    towerStepUnits_stepNewAverageUnits contourFamily W' hi] at h

end LatticeGauge
