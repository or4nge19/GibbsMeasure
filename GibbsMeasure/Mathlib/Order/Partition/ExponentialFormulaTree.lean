/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Order.Partition.ExponentialFormula

/-!
# The exponential formula under a tree bound

The exponential formula for set partitions identifies the moments `B_n(t)` (the complete Bell
polynomials of the block weights `t`) with the coefficients of the exponential of the generating
function of `t`, as formal series in a scalar `x`. Under a tree bound on the block weights the
series converge on a disc of radius larger than `1`, and the identity holds at `x = 1`.

`Finpartition.sum_range_completeBell_div_eq_exp_of_tree_bound`: if the block weights obey the
tree bound `‖t n‖ ≤ K (n - 2)! a^{n-1}` for `n ≥ 2` with `0 ≤ a < 1`, and the complete Bell
polynomials vanish from `N` on, then `∑_{n < N} B_n(t) / n! = exp (∑_{n ≥ 1} t_n / n!)`. The
radius `R = 2 / (1 + a) > 1` has `a R < 1`, so `∑ ‖t_n‖ Rⁿ / n!` is dominated by a geometric
series, and the exponential formula `sum_range_completeBell_mul_pow_div_eq_exp` applies at
`x = 1`. For the connected tree functionals of a Gaussian integral, a bound
`‖T_n‖ ≤ (n - 2)! α^{n-1} N ρ^{n-1}` is the case `K = N`, `a = α ρ`; any `a < 1` suffices, the
condition `α ρ ≤ 1/2` is a case.
-/

@[expose] public section

open Finset

namespace Finpartition

open Nat in
/-- **The exponential formula under a tree bound**: if
`‖t n‖ ≤ K (n - 2)! a^{n-1}` for `n ≥ 2` with `0 ≤ a < 1`, and the complete Bell polynomials
`B_n(t)` vanish for `n ≥ N`, then `∑_{n < N} B_n(t) / n! = exp (∑_{n ≥ 1} t_n / n!)`. The series
on the right converges absolutely under the hypotheses; the statement does not export this. The
vanishing of the complete Bell polynomials from `N` on is a hypothesis and does not follow from
the tree bound. `t 0` is not read and `t 1` is not bounded. -/
theorem sum_range_completeBell_div_eq_exp_of_tree_bound (t : ℕ → ℂ) {K a : ℝ} (ha0 : 0 ≤ a)
    (ha : a < 1) (ht : ∀ n, 2 ≤ n → ‖t n‖ ≤ K * (n - 2)! * a ^ (n - 1)) {N : ℕ}
    (hN : ∀ n, N ≤ n → completeBell t n = 0) :
    ∑ n ∈ range N, completeBell t n / (n)! = Complex.exp (∑' n, t (n + 1) / (n + 1)!) := by
  have h1a : 0 < 1 + a := by linarith
  obtain ⟨R, hR1, haR⟩ : ∃ R : ℝ, 1 < R ∧ a * R < 1 := by
    refine ⟨2 / (1 + a), ?_, ?_⟩
    · rw [lt_div_iff₀ h1a]
      linarith
    · rw [mul_div_assoc', div_lt_one h1a]
      linarith
  have hR0 : 0 < R := by linarith
  have haR0 : 0 ≤ a * R := mul_nonneg ha0 hR0.le
  have hgeo := (summable_geometric_of_lt_one haR0 haR).mul_left (|K| * R * (a * R))
  have hshift : Summable fun n ↦ ‖t (n + 2)‖ * R ^ (n + 2) / ((n + 2)! : ℝ) := by
    refine Summable.of_nonneg_of_le
      (fun n ↦ div_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hR0.le _)) (by positivity))
      (fun n ↦ ?_) hgeo
    have h := ht (n + 2) (by omega)
    rw [show n + 2 - 2 = n by omega, show n + 2 - 1 = n + 1 by omega] at h
    have hfac : ((n)! : ℝ) ≤ ((n + 2)! : ℝ) := by exact_mod_cast Nat.factorial_le (by omega)
    have hf0 : (0 : ℝ) < ((n + 2)! : ℝ) := by positivity
    have hK : K * (n)! * a ^ (n + 1) ≤ |K| * ((n + 2)! : ℝ) * a ^ (n + 1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self K) hfac (Nat.cast_nonneg _)
        (abs_nonneg K)) (pow_nonneg ha0 _)
    calc ‖t (n + 2)‖ * R ^ (n + 2) / ((n + 2)! : ℝ)
        ≤ |K| * ((n + 2)! : ℝ) * a ^ (n + 1) * R ^ (n + 2) / ((n + 2)! : ℝ) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (h.trans hK) (pow_nonneg hR0.le _)) hf0.le
      _ = |K| * a ^ (n + 1) * R ^ (n + 2) * (((n + 2)! : ℝ) / ((n + 2)! : ℝ)) := by ring
      _ = |K| * R * (a * R) * (a * R) ^ n := by
          rw [div_self hf0.ne', mul_one]
          ring
  have hsum : Summable fun n ↦ ‖t n‖ * R ^ n / ((n)! : ℝ) := (summable_nat_add_iff 2).1 hshift
  have h := sum_range_completeBell_mul_pow_div_eq_exp t hsum hN (x := 1) (by simpa using hR1)
  simpa using h

end Finpartition
