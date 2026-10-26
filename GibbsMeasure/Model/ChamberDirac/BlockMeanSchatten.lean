/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.BlockedDecay
public import GibbsMeasure.Mathlib.Analysis.Matrix.TraceNormChain

/-!
# Rank and trace norm of block means

The block mean factors through the coarse spin space. Its rank and, for unitary phases, its
trace norm are at most the dimension of that space, independently of the number of fine sites.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace AffineSignedPerm

variable {V B s : Type*} [Fintype V] [Fintype B] [Fintype s] [DecidableEq B] [DecidableEq s]

/-- A block mean with arbitrary invertible phases factors through the coarse spin space. -/
theorem rank_blockMeanUnits_le (β : V → B) (φ : V → ℂˣ) :
    (blockMeanUnits (s := s) β φ).rank ≤ Fintype.card B * Fintype.card s := by
  rw [← blockLiftUnits_mul_blockAverageUnits]
  exact (rank_mul_le_left _ _).trans (by
    simpa using rank_le_card_width (blockLiftUnits (s := s) β φ))

/-- A unitary block mean has trace norm at most the dimension of the coarse spin space. -/
theorem traceNorm_blockMean_le [DecidableEq V] (β : V → B) (φ : V → Circle) :
    traceNorm (blockMean (s := s) β φ) ≤ Fintype.card B * Fintype.card s := by
  classical
  have hr := rank_blockMeanUnits_le (s := s) β (fun v ↦ Circle.toUnits (φ v))
  have hn := l2_opNorm_le_one_of_isHermitian_of_mul_self
    (isHermitian_blockMean (s := s) β φ) (blockMean_mul_self β φ)
  refine (traceNorm_le_rank_mul_norm _).trans ?_
  exact (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _)).trans (by
    rw [mul_one]
    exact_mod_cast hr)

end AffineSignedPerm
