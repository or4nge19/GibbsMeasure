/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# The exponential of an element whose square is a negative scalar

In a complete normed algebra over `𝕂 = ℝ` or `ℂ`, an element `x` with `x * x = -(r² • 1)`,
`r ≠ 0`, has `exp x = cos r • 1 + (sin r / r) • x` (`NormedSpace.exp_eq_of_mul_self_eq_neg`): the
even terms of the exponential series are those of `cos r`, the odd ones those of `sin r`, times
`x / r`. This is the form of `Quaternion.exp_of_re_eq_zero` for any such element (the imaginary
quaternions, `i H` for a Hermitian `H` with `H² = r²`, e.g. a real combination of Pauli matrices).

Searched (pin `d13f23b7`): `Quaternion.hasSum_expSeries_of_imaginary` is the quaternion case
only; no general statement in Mathlib.
-/

@[expose] public section

open scoped Nat

namespace NormedSpace

variable {𝕂 𝔸 : Type*} [RCLike 𝕂] [NormedRing 𝔸] [NormedAlgebra 𝕂 𝔸]

/-- **The exponential of an element whose square is `-r²`**: if `x * x = -(r² • 1)` with `r ≠ 0`,
then `exp x = cos r • 1 + (sin r / r) • x`. -/
theorem exp_eq_of_mul_self_eq_neg {x : 𝔸} {r : ℝ} (hr : r ≠ 0)
    (hx : x * x = -(((r : 𝕂) ^ 2) • (1 : 𝔸))) :
    exp x = (Real.cos r : 𝕂) • (1 : 𝔸) + ((Real.sin r / r : ℝ) : 𝕂) • x := by
  have hpow (n : ℕ) : x ^ (2 * n) = (-(r : 𝕂) ^ 2) ^ n • (1 : 𝔸) := by
    rw [pow_mul, sq, hx, ← neg_smul, smul_pow, one_pow]
  have hc := (RCLike.hasSum_ofReal (𝕜 := 𝕂)).2 (Real.hasSum_cos r) |>.smul_const (1 : 𝔸)
  have hs := (RCLike.hasSum_ofReal (𝕜 := 𝕂)).2 ((Real.hasSum_sin r).div_const r) |>.smul_const x
  rw [exp_eq_tsum 𝕂]
  refine HasSum.tsum_eq (HasSum.even_add_odd ?_ ?_)
  · convert hc using 2 with n
    rw [hpow, smul_smul]
    congr 1
    push_cast
    ring
  · convert hs using 2 with n
    rw [pow_succ, hpow, smul_mul_assoc, one_mul, smul_smul]
    congr 1
    have hr' : (r : 𝕂) ≠ 0 := RCLike.ofReal_ne_zero.2 hr
    push_cast
    field_simp
    ring

end NormedSpace
