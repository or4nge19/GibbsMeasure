/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.Matrix.StdBasis
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Algebra.Algebra.Bilinear

/-!
# The trace form of the adjoint action on square matrices

For `n × n` matrices over a commutative ring, the trace of `Y ↦ [x, [y, Y]]` on the matrices is
`2 n tr (x y) - 2 tr x tr y` (`Matrix.trace_commutator_comp_commutator`): the Killing form of
`𝔤𝔩(n)`. On traceless `x` it is `2 n tr (x²)`; with the trace normalised to `tr 1 = 1` and
`tr (t₀²) = 1`, the sum `∑_q q² dim 𝔤_q` over the charges of `ad t₀` is `2 n²`, the constant
`C_𝔤 = 2 N²` of the one-loop coefficient of `SU(N)` (`LatticeGauge.oneLoopConstant`).

Searched: Mathlib at the pin (`LieAlgebra.killingForm` is defined abstractly; no evaluation on
matrices), open Mathlib PRs ("Casimir": none relevant).
-/

@[expose] public section

open Matrix

namespace Matrix

variable {R n : Type*} [CommRing R] [Fintype n]

section Decidable

variable [DecidableEq n]

/-- The trace of a linear endomorphism of the matrices is the sum of its diagonal coefficients in
the matrix units. -/
theorem trace_eq_sum_apply_single (f : Matrix n n R →ₗ[R] Matrix n n R) :
    LinearMap.trace R (Matrix n n R) f = ∑ p : n × n, f (single p.1 p.2 1) p.1 p.2 := by
  rw [LinearMap.trace_eq_matrix_trace R (stdBasis R n n), Matrix.trace]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [diag_apply, LinearMap.toMatrix_apply, stdBasis_eq_single]
  simp [stdBasis]

end Decidable

open scoped Classical in
/-- **The Killing form of `𝔤𝔩(n)`**: the trace of `Y ↦ [x, [y, Y]]` is
`2 n tr (x y) - 2 tr x tr y`. -/
theorem trace_commutator_comp_commutator (x y : Matrix n n R) :
    LinearMap.trace R (Matrix n n R)
      ((LinearMap.mulLeft R x - LinearMap.mulRight R x) ∘ₗ
        (LinearMap.mulLeft R y - LinearMap.mulRight R y)) =
      2 * Fintype.card n * trace (x * y) - 2 * trace x * trace y := by
  classical
  rw [trace_eq_sum_apply_single, Fintype.sum_prod_type]
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply, mul_sub, sub_mul, Matrix.sub_apply]
  have h₁ (a b : n) : (x * (y * single a b (1 : R))) a b = (x * y) a a := by
    rw [← Matrix.mul_assoc, mul_single_apply_same, mul_one]
  have h₂ (a b : n) : (x * (single a b (1 : R) * y)) a b = x a a * y b b := by
    rw [Matrix.mul_apply, Finset.sum_eq_single a]
    · rw [single_mul_apply_same, one_mul]
    · intro c _ hc
      simp [Matrix.mul_apply, hc.symm]
    · simp
  have h₃ (a b : n) : (y * single a b (1 : R) * x) a b = y a a * x b b := by
    rw [Matrix.mul_apply, Finset.sum_eq_single b]
    · rw [mul_single_apply_same, mul_one]
    · intro c _ hc
      simp [Matrix.mul_apply, hc.symm]
    · simp
  have h₄ (a b : n) : (single a b (1 : R) * y * x) a b = (y * x) b b := by
    rw [Matrix.mul_assoc, single_mul_apply_same, one_mul]
  simp only [h₁, h₂, h₃, h₄, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [show (∑ b : n, (y * x) b b) = trace (x * y) by rw [trace_mul_comm]; rfl]
  simp only [trace, diag_apply]
  ring

open scoped Classical in
/-- On a traceless matrix, the trace of `(ad x)²` is `2 n tr (x²)`; with `tr (x²) = n` (the
normalisation `tr (x²) = 1` for the trace normalised to `tr 1 = 1`) it is `2 n²`. -/
theorem trace_commutator_comp_commutator_self {x : Matrix n n R} (hx : trace x = 0) :
    LinearMap.trace R (Matrix n n R)
      ((LinearMap.mulLeft R x - LinearMap.mulRight R x) ∘ₗ
        (LinearMap.mulLeft R x - LinearMap.mulRight R x)) =
      2 * Fintype.card n * trace (x * x) := by
  rw [trace_commutator_comp_commutator, hx, mul_zero, sub_zero]

end Matrix
