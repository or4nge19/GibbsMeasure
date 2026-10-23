/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Data.Int.DiscreteIntermediateValue
public import GibbsMeasure.Mathlib.Topology.MetricSpace.Contracting.BackwardForward
public import Mathlib.Tactic.NormNum

/-!
# Terminal tuning of a finite renormalization trajectory

This file owns the scalar consequences of the contraction construction in [CV1, Theorems C and
D] (`CVM1.tex`, lines 2766--3043).  The coupled mass/activity trajectory itself is supplied by
`exists_unique_backwardForward`; here:

* `tunedBarePair_unique` sends uniqueness of the complete controlled trajectory to uniqueness of
  the bare pair selected from it;
* `tunedMass_le_one_eighth` proves the sharp paper window from the backward `1/4`--`1/16`
  recurrence and terminal zero;
* `tunedVacuum_unique` proves that a terminal-zero scalar recursion has only one solution; and
* `tunedBarePair_controlled_of_cover` iterates the one-step cover agreement up to the smaller
  stopping level.

No nonlinear RG estimate is assumed inside a definition.  The one-step comparison used by the
last theorem is an explicit hypothesis, to be discharged by
`AbelianGauge.renormalizationStep_agree_of_agree` and the nonlinear-step theorem.
-/

@[expose] public section

namespace AbelianGauge

/-- A unique complete trajectory selects a unique bare pair (or any other datum read from that
trajectory). -/
theorem tunedBarePair_unique {S P : Type*} (IsControlled : S → Prop) (bare : S → P)
    (h : ∃! z, IsControlled z) : ∃! p, ∃ z, IsControlled z ∧ p = bare z := by
  obtain ⟨z, hz, huniq⟩ := h
  refine ⟨bare z, ⟨z, hz, rfl⟩, ?_⟩
  rintro p ⟨z', hz', rfl⟩
  rw [huniq z' hz']

/-- The backward mass estimate in [CV1, Theorem C]: terminal zero and
`B_j ≤ B_{j+1}/4 + 1/16` imply `B_j ≤ 1/8` at every earlier scale. -/
theorem tunedMass_le_one_eighth {m : ℕ → ℝ} {k : ℕ} (hterminal : m k = 0)
    (hstep : ∀ j < k, |m j| ≤ (1 / 4 : ℝ) * |m (j + 1)| + 1 / 16) :
    ∀ j ≤ k, |m j| ≤ 1 / 8 := by
  intro j hj
  induction hj using Nat.decreasingInduction with
  | self => simp [hterminal]
  | of_succ j hj ih =>
    calc
      |m j| ≤ (1 / 4 : ℝ) * |m (j + 1)| + 1 / 16 := hstep j hj
      _ ≤ (1 / 4 : ℝ) * (1 / 8) + 1 / 16 := by gcongr
      _ ≤ 1 / 8 := by norm_num

/-- A terminal-zero vacuum recursion is unique.  In the QED₃ flow `q=L⁻³` and
`source j = ε_v(E_j) + δε_j⁰`. -/
theorem tunedVacuum_unique {vacuum vacuum' source : ℕ → ℝ} {q : ℝ} {k : ℕ}
    (hterminal : vacuum k = 0) (hterminal' : vacuum' k = 0)
    (hstep : ∀ j < k, vacuum j = q * vacuum (j + 1) - source j)
    (hstep' : ∀ j < k, vacuum' j = q * vacuum' (j + 1) - source j) :
    ∀ j ≤ k, vacuum j = vacuum' j := by
  intro j hj
  induction hj using Nat.decreasingInduction with
  | self => rw [hterminal, hterminal']
  | of_succ j hj ih => rw [hstep j hj, hstep' j hj, ih]

/-- Iterating one-step local agreement proves that the top-torus tuned trajectory is the same
trajectory on every smaller covered torus up to its stopping level ([CV1, Theorem D]). -/
theorem tunedBarePair_controlled_of_cover {S₁ S₂ : Type*} (Agree : S₁ → S₂ → Prop)
    (top : ℕ → S₁) (small : ℕ → S₂) {k : ℕ} (hzero : Agree (top 0) (small 0))
    (hstep : ∀ j < k, Agree (top j) (small j) → Agree (top (j + 1)) (small (j + 1))) :
    ∀ j ≤ k, Agree (top j) (small j) := by
  intro j hj
  induction j with
  | zero => exact hzero
  | succ j ih => exact hstep j (Nat.lt_of_succ_le hj) (ih (Nat.le_of_succ_le hj))

end AbelianGauge
