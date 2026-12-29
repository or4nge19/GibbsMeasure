/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.SeriesLog
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.Diameter

/-!
# Quantitative bounds for the logarithmic series

Bounds on the full convergence ball in a Banach algebra, including the Lipschitz
bound for the nonlinear remainder. These are the logarithmic estimates of
YM3/YM3_main.tex @5d883a6, I-3-15 and I-3-17 (L1398–1427).
-/

@[expose] public section

open Finset

namespace NormedSpace

variable {𝕂 A : Type*} [RCLike 𝕂] [NormedRing A] [NormedAlgebra 𝕂 A]
  [CompleteSpace A]

/-- The part of the logarithm after its linear term is Lipschitz with constant
`r / (1 - r)` on the closed ball of radius `r < 1` about `1` (YM3 I-3-17). -/
theorem norm_seriesLog_sub_sub_seriesLog_sub_le {a b : A} {r : ℝ}
    (hr₀ : 0 ≤ r) (hr : r < 1) (ha : ‖a - 1‖ ≤ r) (hb : ‖b - 1‖ ≤ r) :
    ‖(seriesLog 𝕂 a - (a - 1)) - (seriesLog 𝕂 b - (b - 1))‖ ≤
      r / (1 - r) * ‖a - b‖ := by
  have hs := (hasSum_nat_add_iff' 2).2
    ((hasSum_seriesLog 𝕂 (ha.trans_lt hr)).sub (hasSum_seriesLog 𝕂 (hb.trans_lt hr)))
  have hfirst : ∑ i ∈ range 2,
      (((-1) ^ (i + 1) / i : 𝕂) • (a - 1) ^ i -
        ((-1) ^ (i + 1) / i : 𝕂) • (b - 1) ^ i) = a - b := by
    simp [sum_range_succ]
  rw [hfirst] at hs
  have he : seriesLog 𝕂 a - seriesLog 𝕂 b - (a - b) =
      (seriesLog 𝕂 a - (a - 1)) - (seriesLog 𝕂 b - (b - 1)) := by abel
  rw [he] at hs
  have hg := ((hasSum_geometric_of_lt_one hr₀ hr).mul_left r).mul_right ‖a - b‖
  rw [← div_eq_mul_inv] at hg
  refine hs.norm_le_of_bounded hg fun k ↦ ?_
  rw [← smul_sub, norm_smul, norm_div, norm_pow, norm_neg, norm_one, one_pow,
    RCLike.norm_natCast]
  have hp := norm_pow_succ_sub_pow_succ_le (b - 1) (a - 1) (k + 1)
  have hm : max ‖b - 1‖ ‖a - 1‖ ≤ r := max_le hb ha
  have hd : a - 1 - (b - 1) = a - b := by abel
  rw [hd] at hp
  have hp' : ‖(a - 1) ^ (k + 2) - (b - 1) ^ (k + 2)‖ ≤
      (↑k + 2) * r ^ (k + 1) * ‖a - b‖ := by
    apply hp.trans
    simp only [Nat.cast_add, Nat.cast_one]
    have hm' := pow_le_pow_left₀ (le_max_of_le_left (norm_nonneg (b - 1))) hm (k + 1)
    nlinarith [mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hm' (by positivity : (0 : ℝ) ≤ ↑k + 1 + 1))
        (norm_nonneg (a - b))]
  calc 1 / ↑(k + 2) * ‖(a - 1) ^ (k + 2) - (b - 1) ^ (k + 2)‖
      ≤ 1 / ↑(k + 2) * ((k + 2) * r ^ (k + 1) * ‖a - b‖) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact_mod_cast hp'
    _ = r * r ^ k * ‖a - b‖ := by
      push_cast
      rw [pow_succ]
      field_simp

/-- The logarithm is Lipschitz with constant `1 / (1 - r)` on every closed ball
of radius `r < 1` about `1` (YM3 I-3-17). -/
theorem norm_seriesLog_sub_seriesLog_le {a b : A} {r : ℝ}
    (hr₀ : 0 ≤ r) (hr : r < 1) (ha : ‖a - 1‖ ≤ r) (hb : ‖b - 1‖ ≤ r) :
    ‖seriesLog 𝕂 a - seriesLog 𝕂 b‖ ≤ 1 / (1 - r) * ‖a - b‖ := by
  have he : seriesLog 𝕂 a - seriesLog 𝕂 b = (a - b) +
      ((seriesLog 𝕂 a - (a - 1)) - (seriesLog 𝕂 b - (b - 1))) := by abel
  rw [he]
  calc ‖a - b + ((seriesLog 𝕂 a - (a - 1)) - (seriesLog 𝕂 b - (b - 1)))‖
      ≤ ‖a - b‖ + r / (1 - r) * ‖a - b‖ :=
        (norm_add_le _ _).trans (add_le_add_right
          (norm_seriesLog_sub_sub_seriesLog_sub_le hr₀ hr ha hb) _)
    _ = 1 / (1 - r) * ‖a - b‖ := by field_simp [(sub_pos.mpr hr).ne']; ring

/-- The logarithm is bounded by the geometric majorant on its convergence ball
(YM3 I-3-15). -/
theorem norm_seriesLog_le {a : A} (ha : ‖a - 1‖ < 1) :
    ‖seriesLog 𝕂 a‖ ≤ ‖a - 1‖ / (1 - ‖a - 1‖) := by
  simpa [div_eq_mul_inv, mul_comm] using
    norm_seriesLog_sub_seriesLog_le (𝕂 := 𝕂) (a := a) (b := 1)
      (norm_nonneg _) ha le_rfl (by simp)

end NormedSpace
