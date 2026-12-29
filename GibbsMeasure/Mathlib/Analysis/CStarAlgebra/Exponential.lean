/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.CStarAlgebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.DuhamelFormula

/-!
# The exponential unitary of a real multiple of the identity

`selfAdjoint.expUnitary (r • 1)` is the scalar `exp (i r)` (`selfAdjoint.coe_expUnitary_smul_one`),
so it is `1` at the integer multiples of `2π` (`selfAdjoint.expUnitary_intCast_mul_two_pi_smul_one`)
and, in a nontrivial algebra, `≠ 1` for `0 < |r| < π`
(`selfAdjoint.expUnitary_smul_one_ne_one`).

The same map is globally `1`-Lipschitz in the C⋆-norm, by Duhamel's formula,
without a commutativity or smallness assumption on the generators.

Searched: Mathlib at the pin (`Mathlib/Analysis/CStarAlgebra/Exponential`: `expUnitary_coe`,
`expUnitary_zero`, `Commute.expUnitary_add`; `NormedSpace.algebraMap_exp_comm`;
`Complex.exp_int_mul_two_pi_mul_I`; `Unitary.argSelfAdjoint_expUnitary`).
-/

@[expose] public section

open Complex NormedSpace

namespace selfAdjoint

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [StarRing A] [ContinuousStar A]
  [CompleteSpace A] [StarModule ℂ A]

/-- **The exponential unitary of `r • 1` is the scalar `exp (i r)`.** -/
theorem coe_expUnitary_smul_one (r : ℝ) :
    (expUnitary (r • (1 : selfAdjoint A)) : A) = algebraMap ℂ A (Complex.exp (r * I)) := by
  have h : (I • ((r • (1 : selfAdjoint A) : selfAdjoint A) : A)) =
      algebraMap ℂ A ((r : ℂ) * I) := by
    rw [selfAdjoint.val_smul, selfAdjoint.val_one, Algebra.algebraMap_eq_smul_one,
      ← Complex.coe_smul, smul_smul, mul_comm]
  rw [expUnitary_coe, h, Complex.exp_eq_exp_ℂ, NormedSpace.algebraMap_exp_comm]

/-- **`exp (i 2π k) = 1`** for the multiples `2π k • 1` of the identity. -/
theorem expUnitary_intCast_mul_two_pi_smul_one (k : ℤ) :
    expUnitary ((k * (2 * Real.pi)) • (1 : selfAdjoint A)) = 1 := by
  apply Subtype.ext
  rw [coe_expUnitary_smul_one, OneMemClass.coe_one]
  have e : (((k * (2 * Real.pi) : ℝ) : ℂ) * I) = k * (2 * Real.pi * I) := by
    push_cast
    ring
  rw [e, Complex.exp_int_mul_two_pi_mul_I, map_one]

/-- **`exp (i r) • 1 ≠ 1` for `0 < |r| < 2π`** in a nontrivial algebra. -/
theorem expUnitary_smul_one_ne_one [Nontrivial A] {r : ℝ} (h₀ : r ≠ 0)
    (h₁ : |r| < 2 * Real.pi) : expUnitary (r • (1 : selfAdjoint A)) ≠ 1 := by
  intro h
  have h' := congrArg (fun u : unitary A ↦ (u : A)) h
  simp only [coe_expUnitary_smul_one, OneMemClass.coe_one] at h'
  rw [← map_one (algebraMap ℂ A)] at h'
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 ((algebraMap ℂ A).injective h')
  have hr : r = n * (2 * Real.pi) := by
    have := congrArg Complex.im hn
    simpa using this
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp only [Int.cast_zero, zero_mul] at hr
    exact h₀ hr
  have h2 : 2 * Real.pi ≤ |r| := by
    rw [hr, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    have : (1 : ℝ) ≤ |(n : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hn0
    nlinarith [Real.pi_pos]
  linarith

variable [CStarRing A]

/-- The unitary exponential contracts the distance between self-adjoint generators. -/
theorem norm_expUnitary_sub_expUnitary_le (a b : selfAdjoint A) :
    ‖(expUnitary a : A) - expUnitary b‖ ≤ ‖a - b‖ := by
  change ‖exp (I • (a : A)) - exp (I • (b : A))‖ ≤ ‖(a : A) - (b : A)‖
  have h := norm_exp_sub_exp_le_of_forall_norm_mul_mul_le
    (I • (a : A)) (I • (b : A)) (fun s _ M ↦ ?_)
  · simpa only [← smul_sub, norm_smul, Complex.norm_I, one_mul] using h
  · have ha : exp (s • I • (a : A)) = (expUnitary (s • a) : A) := by
      rw [expUnitary_coe, val_smul, smul_comm s I]
    have hb : exp ((1 - s) • I • (b : A)) =
        (expUnitary ((1 - s) • b) : A) := by
      rw [expUnitary_coe, val_smul, smul_comm (1 - s) I]
    rw [ha, hb, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]

/-- The unitary exponential is globally `1`-Lipschitz in the C⋆-norm. -/
theorem lipschitzWith_expUnitary : LipschitzWith 1 (expUnitary : selfAdjoint A → unitary A) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  simpa only [NNReal.coe_one, one_mul, Subtype.dist_eq, dist_eq_norm] using
    norm_expUnitary_sub_expUnitary_le a b

end selfAdjoint
