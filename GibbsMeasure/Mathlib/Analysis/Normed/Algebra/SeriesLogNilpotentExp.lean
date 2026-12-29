/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpNilpotent
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.SeriesLogNilpotent
public import GibbsMeasure.Mathlib.RingTheory.Nilpotent.ExpLog

/-!
# The logarithmic series and the exponential at unipotent and nilpotent elements

In a normed algebra over `ℝ` or `ℂ`, commutative or not, the logarithmic series
`NormedSpace.seriesLog` and the exponential `NormedSpace.exp` are inverse to each other on the
unipotent and the nilpotent elements, WITHOUT a condition on the norm: both series are finite
sums there (`NormedSpace.exp_eq_isNilpotent_exp`), and the two identities are those of the finite
sums (`IsNilpotent.exp_sum_logCoeff_smul_pow`, `IsNilpotent.sum_logCoeff_smul_exp_sub_one_pow`).
This file owns:

* `NormedSpace.seriesLog_eq_sum_rat_of_pow_eq_zero`: the logarithmic series at `a` with
  `(a - 1) ^ k = 0`, with rational coefficients (any normed algebra, commutative or not);
* `NormedSpace.exp_seriesLog_of_pow_eq_zero`: `exp (log a) = a` if `(a - 1) ^ k = 0`;
* `NormedSpace.seriesLog_exp_of_isNilpotent`: `log (exp x) = x` for a nilpotent `x`.

The algebra need not be complete. On the ball `‖a - 1‖ < 1` of a complex Banach algebra,
`exp (log a) = a` is `NormedSpace.exp_seriesLog`.
-/

@[expose] public section

namespace NormedSpace

/-- **The logarithmic series at a unipotent element, with rational coefficients**: in a normed
algebra over `ℝ` or `ℂ`, commutative or not, if `(a - 1) ^ k = 0` then
`log a = ∑_{r < k} (-1)^{r+1} / r • (a - 1)^r` for the scalar multiplication by the rationals
(any `ℚ`-algebra structure: there is one scalar multiplication by `ℚ`). -/
theorem seriesLog_eq_sum_rat_of_pow_eq_zero (𝕂 : Type*) {A : Type*} [RCLike 𝕂] [NormedRing A]
    [NormedAlgebra 𝕂 A] [Algebra ℚ A] {a : A} {k : ℕ} (hk : (a - 1) ^ k = 0) :
    seriesLog 𝕂 a = ∑ r ∈ Finset.range k, ((-1) ^ (r + 1) / r : ℚ) • (a - 1) ^ r := by
  rw [seriesLog_eq_sum_of_pow_eq_zero 𝕂 hk]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hc : (((-1) ^ (r + 1) / r : ℚ) : 𝕂) = (-1) ^ (r + 1) / r := by simp
  rw [← hc]
  exact Rat.cast_smul_eq_qsmul 𝕂 _ _

variable (𝕂 : Type*) {A : Type*} [RCLike 𝕂] [NormedRing A] [NormedAlgebra 𝕂 A]

/-- **The exponential of the logarithmic series at a unipotent element**: in a normed algebra
over `ℝ` or `ℂ`, commutative or not, if `(a - 1) ^ k = 0` then `exp (log a) = a`, whatever the
norm of `a - 1`. -/
theorem exp_seriesLog_of_pow_eq_zero {a : A} {k : ℕ} (hk : (a - 1) ^ k = 0) :
    exp (seriesLog 𝕂 a) = a := by
  let _ : Algebra ℚ A := Algebra.compHom A (algebraMap ℚ 𝕂)
  have hnil := IsNilpotent.isNilpotent_sum_logCoeff_smul_pow (⟨k, hk⟩ : IsNilpotent (a - 1)) k
  rw [seriesLog_eq_sum_rat_of_pow_eq_zero 𝕂 hk, exp_eq_isNilpotent_exp hnil,
    IsNilpotent.exp_sum_logCoeff_smul_pow hk, add_sub_cancel]

/-- **The logarithmic series of the exponential of a nilpotent element**: in a normed algebra
over `ℝ` or `ℂ`, commutative or not, `log (exp x) = x` for every nilpotent `x`, whatever its
norm. -/
theorem seriesLog_exp_of_isNilpotent {x : A} (hx : IsNilpotent x) :
    seriesLog 𝕂 (exp x) = x := by
  let _ : Algebra ℚ A := Algebra.compHom A (algebraMap ℚ 𝕂)
  obtain ⟨k, hk⟩ := hx
  have he : exp x = IsNilpotent.exp x := exp_eq_isNilpotent_exp ⟨k, hk⟩
  obtain ⟨K, hK⟩ := IsNilpotent.isNilpotent_exp_sub_one (⟨k, hk⟩ : IsNilpotent x)
  rw [he, seriesLog_eq_sum_rat_of_pow_eq_zero 𝕂 hK,
    IsNilpotent.sum_logCoeff_smul_exp_sub_one_pow hk hK]

end NormedSpace

/-! ### Axiom guards -/

/-- info:
'NormedSpace.exp_seriesLog_of_pow_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedSpace.exp_seriesLog_of_pow_eq_zero

/-- info:
'NormedSpace.seriesLog_exp_of_isNilpotent'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedSpace.seriesLog_exp_of_isNilpotent
