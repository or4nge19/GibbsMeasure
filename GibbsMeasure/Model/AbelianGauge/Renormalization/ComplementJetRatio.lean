/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The radius ratio of the fourth jet of the complement

QED3.tex 31a47c5, proof of prop:interacting-complement, l.19251–19259: every exponent of the
fourth jet of `L` is at most four, and `y = 2N_* r/t_2 ≥ 1` bounds `(1 + y + ⋯ + y⁴)^{N_*}` by
`(5y⁴)^{N_*}`, the factor of `λ_L` in eq:interacting-complement-constants (l.19059–19060).

* `AbelianGauge.one_le_jetRatio_and_mul_sum_range_pow_le_pow`: `y ≥ 4N_*² ≥ 1` from
  `8N_* t_2 ≤ t_x` and `r = t_x/4`, and the second inequality of the display l.19255–19259.
-/

@[expose] public section

namespace AbelianGauge

/-- **`y = 2N_* r/t_2 ≥ 1` and the last inequality of the fourth-jet display** (QED3.tex
31a47c5, proof of prop:interacting-complement, l.19254–19259), a THEOREM. At the print's
`r = t_x/4` (eq:interacting-mark-radii, l.17924), `8N_* t_2 ≤ t_x` (eq:interacting-jet-conditions,
l.19076), `N_* ≥ 1` and `t_2 > 0` (the print's `t_2 = e min{N_*^{-1/2}, C_β^{-1},
(2√(N_* 𝐃))^{-1}}` of l.19055–19056 at `e > 0`, a reciprocal of zero being `+∞`, l.19063–19064):
`y ≥ 4N_*² ≥ 1` (the print states `y ≥ 1` without a reason), and for every `ϖ_L, M_L ≥ 0` (the
print's `ϖ_L = √ϖ_0 e^{𝐃/2}` and `M_L = 2 + e^{𝐃/2}` are nonnegative) and `lamL = λ_L` by
its equation (l.19059–19060), `ϖ_L^{1/3} M_L^{2/3} (1 + y + ⋯ + y⁴)^{N_*} ≤ λ_L^{N_*}`. -/
theorem one_le_jetRatio_and_mul_sum_range_pow_le_pow {N : ℕ} (hN : 1 ≤ N)
    {r tx t₂ ϖL ML lamL : ℝ} (hr : r = tx / 4) (ht₂ : 0 < t₂) (h8 : 8 * (N : ℝ) * t₂ ≤ tx)
    (hϖL : 0 ≤ ϖL) (hML : 0 ≤ ML)
    (hlamL : lamL = (ϖL ^ (1 / 3 : ℝ) * ML ^ (2 / 3 : ℝ)) ^ (1 / N : ℝ) * 5 *
      (2 * N * r / t₂) ^ 4) :
    1 ≤ 2 * N * r / t₂ ∧ 4 * (N : ℝ) ^ 2 ≤ 2 * N * r / t₂ ∧
      ϖL ^ (1 / 3 : ℝ) * ML ^ (2 / 3 : ℝ) *
          (∑ i ∈ Finset.range 5, (2 * N * r / t₂) ^ i) ^ N ≤ lamL ^ N := by
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hy4 : 4 * (N : ℝ) ^ 2 ≤ 2 * N * r / t₂ := by
    rw [le_div_iff₀ ht₂, hr]
    nlinarith [mul_le_mul_of_nonneg_left h8 (by positivity : (0 : ℝ) ≤ N)]
  have hy1 : 1 ≤ 2 * N * r / t₂ := le_trans (by nlinarith) hy4
  have hA : 0 ≤ ϖL ^ (1 / 3 : ℝ) * ML ^ (2 / 3 : ℝ) :=
    mul_nonneg (Real.rpow_nonneg hϖL _) (Real.rpow_nonneg hML _)
  have hsum : ∑ i ∈ Finset.range 5, (2 * N * r / t₂) ^ i ≤ 5 * (2 * N * r / t₂) ^ 4 := by
    calc ∑ i ∈ Finset.range 5, (2 * N * r / t₂) ^ i
        ≤ ∑ _i ∈ Finset.range 5, (2 * N * r / t₂) ^ 4 :=
          Finset.sum_le_sum fun i hi ↦ pow_le_pow_right₀ hy1 (by
            rw [Finset.mem_range] at hi
            omega)
      _ = 5 * (2 * N * r / t₂) ^ 4 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          norm_num
  have hsum0 : 0 ≤ ∑ i ∈ Finset.range 5, (2 * N * r / t₂) ^ i :=
    Finset.sum_nonneg fun i _ ↦ pow_nonneg (zero_le_one.trans hy1) i
  have e : lamL ^ N =
      ϖL ^ (1 / 3 : ℝ) * ML ^ (2 / 3 : ℝ) * (5 * (2 * N * r / t₂) ^ 4) ^ N := by
    have e1 : lamL = (ϖL ^ (1 / 3 : ℝ) * ML ^ (2 / 3 : ℝ)) ^ (1 / N : ℝ) *
        (5 * (2 * N * r / t₂) ^ 4) := by
      rw [hlamL]
      ring
    rw [e1, mul_pow ((ϖL ^ (1 / 3 : ℝ) * ML ^ (2 / 3 : ℝ)) ^ (1 / N : ℝ))
      (5 * (2 * N * r / t₂) ^ 4) N, one_div (N : ℝ),
      Real.rpow_inv_natCast_pow (n := N) hA (by omega)]
  refine ⟨hy1, hy4, ?_⟩
  rw [e]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsum0 hsum N) hA

end AbelianGauge
