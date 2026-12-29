/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpNilpotent
public import Mathlib.Algebra.Polynomial.Module.Basic
public import Mathlib.Algebra.Module.Rat

/-!
# The exponential along a nilpotent direction is a polynomial in the parameter

In a complete normed algebra over `𝕂 = ℝ` or `ℂ`, for commuting `a`, `b` with `b ^ d = 0` the map
`r ↦ exp (a + r • b)` is the evaluation of an explicit module-valued polynomial whose coefficients
vanish from degree `d` on: the exponential of the nilpotent `r • b` is its finite series
(`NormedSpace.exp_eq_isNilpotent_exp` with Mathlib's `IsNilpotent.exp_eq_sum`).

* `NormedSpace.exp_add_smul_eq_eval`.
-/

@[expose] public section

open Finset

namespace NormedSpace

variable {𝕂 𝔸 : Type*} [RCLike 𝕂] [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸]

variable [CompleteSpace 𝔸]

/-- **The exponential along a nilpotent direction is a polynomial in the parameter**: for
commuting `a`, `b` with `b ^ d = 0` and every `r : 𝕂`,
`exp (a + r • b) = eval r (∑_{k < d} single k ((k !)⁻¹ • (exp a * b ^ k)))`. -/
theorem exp_add_smul_eq_eval {a b : 𝔸} (hab : Commute a b) {d : ℕ} (hb : b ^ d = 0) (r : 𝕂) :
    exp (a + r • b) = PolynomialModule.eval r (∑ k ∈ range d,
      PolynomialModule.single 𝕂 k (((k.factorial : 𝕂)⁻¹) • (exp a * b ^ k))) := by
  let : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ 𝕂 𝔸
  have hrb : (r • b) ^ d = 0 := by rw [smul_pow, hb, smul_zero]
  rw [exp_add_of_commute (hab.smul_right r), NormedSpace.exp_eq_isNilpotent_exp ⟨d, hrb⟩,
    IsNilpotent.exp_eq_sum hrb, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [PolynomialModule.eval_single, smul_pow, mul_smul_comm, mul_smul_comm,
    ← Rat.cast_smul_eq_qsmul 𝕂, Rat.cast_inv, Rat.cast_natCast]
  exact smul_comm _ _ _

end NormedSpace

/-- info:
'NormedSpace.exp_add_smul_eq_eval'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedSpace.exp_add_smul_eq_eval
