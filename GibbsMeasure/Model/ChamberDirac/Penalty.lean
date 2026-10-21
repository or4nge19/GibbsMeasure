/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The averaging penalties of the blocked chamber operator: the scalar coefficients

The blocked chamber operators of FBM1 §3.1 add to the chamber operator the averaging penalty
`Pen = α_y Π₁ + β_y Π_L`, with coefficients that are functions of `γ₅ y`. On the eigenspace of
`γ₅` of sign `ε` they are the numbers (`t = ε y`)

  `v₁(t) = b i t / (b + i t)`  (`penaltyLight`),
  `v₂(t) = b (c + i t) / (b + c + i t)`  (`penaltySum`, the coefficient on the coarse means),

with `b = b_k`, `c = b_L`; `β_y = v₂ - v₁ = b² c / ((b + c + it)(b + it))`. This file owns their
elementary bounds (FBM1 L838–852):

* `sq_norm_penaltyLight`, `norm_penaltyLight_le`: `|v₁|² = b Re v₁`, `|v₁| ≤ b`;
* `sq_norm_penaltySum_le`, `div_add_le_re_penaltySum`: `|v₂|² ≤ b Re v₂`,
  `Re v₂ ≥ b c / (b + c)`;
* `penaltySum_sub_penaltyLight`, `norm_penaltySum_sub_penaltyLight_le`: `|β_y| ≤ c`;
* `blockPenaltyCoeff`: `b_k = (1 - L⁻¹) / (1 - L^{-k})`, with `b_- ≤ b_k ≤ 1` and
  `b_k b_L / (b_k + b_L) ≥ b_- / L` (`div_le_mul_div_add_blockPenaltyCoeff`), `b_- = 1 - L⁻¹`.

## References

* FBM1: *Chamber fermion locality and local integration*, §3.1 (penalty-estimates).
-/

@[expose] public section

open Complex

namespace AffineSignedPerm

/-- The penalty coefficient `b i t / (b + i t)` on the fine block means. -/
noncomputable def penaltyLight (b t : ℝ) : ℂ :=
  (b : ℂ) * ((t : ℂ) * I) / ((b : ℂ) + (t : ℂ) * I)

/-- The penalty coefficient `b (c + i t) / (b + c + i t)` on the coarse block means. -/
noncomputable def penaltySum (b c t : ℝ) : ℂ :=
  (b : ℂ) * ((c : ℂ) + (t : ℂ) * I) / ((b : ℂ) + (c : ℂ) + (t : ℂ) * I)

theorem normSq_ofReal_add_mul_I (x t : ℝ) : normSq ((x : ℂ) + (t : ℂ) * I) = x ^ 2 + t ^ 2 := by
  rw [normSq_add_mul_I]

theorem ofReal_add_mul_I_ne_zero {x : ℝ} (hx : 0 < x) (t : ℝ) : (x : ℂ) + (t : ℂ) * I ≠ 0 := by
  intro h
  have := congrArg re h
  simp at this
  linarith

theorem penaltyLight_eq {b : ℝ} (hb : 0 < b) (t : ℝ) :
    penaltyLight b t =
      ((b * t ^ 2 / (b ^ 2 + t ^ 2) : ℝ) : ℂ) + ((b ^ 2 * t / (b ^ 2 + t ^ 2) : ℝ) : ℂ) * I := by
  have h0 := ofReal_add_mul_I_ne_zero hb t
  have hd : (b : ℂ) ^ 2 + (t : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (by positivity : b ^ 2 + t ^ 2 ≠ 0)
  rw [penaltyLight, div_eq_iff h0]
  push_cast
  field_simp
  ring_nf
  rw [I_sq]
  ring

theorem re_penaltyLight {b : ℝ} (hb : 0 < b) (t : ℝ) :
    (penaltyLight b t).re = b * t ^ 2 / (b ^ 2 + t ^ 2) := by
  rw [penaltyLight_eq hb, add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]

/-- `|v₁|² = b Re v₁`. -/
theorem sq_norm_penaltyLight {b : ℝ} (hb : 0 < b) (t : ℝ) :
    ‖penaltyLight b t‖ ^ 2 = b * (penaltyLight b t).re := by
  rw [re_penaltyLight hb, Complex.sq_norm, penaltyLight, map_div₀, map_mul, normSq_ofReal,
    normSq_ofReal_add_mul_I, normSq_mul, normSq_ofReal, normSq_I]
  have : (0 : ℝ) < b ^ 2 + t ^ 2 := by positivity
  field_simp

/-- `|v₁| ≤ b`. -/
theorem norm_penaltyLight_le {b : ℝ} (hb : 0 < b) (t : ℝ) : ‖penaltyLight b t‖ ≤ b := by
  have h := sq_norm_penaltyLight hb t
  have hre : (penaltyLight b t).re ≤ b := by
    rw [re_penaltyLight hb, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg b, sq_nonneg t]
  have : ‖penaltyLight b t‖ ^ 2 ≤ b ^ 2 := by
    rw [h, sq]
    exact mul_le_mul_of_nonneg_left hre hb.le
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hb.le two_ne_zero).1 this

theorem re_penaltySum {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (t : ℝ) :
    (penaltySum b c t).re = b * (c * (b + c) + t ^ 2) / ((b + c) ^ 2 + t ^ 2) := by
  have h0 := ofReal_add_mul_I_ne_zero (by linarith : 0 < b + c) t
  rw [penaltySum, show (b : ℂ) + (c : ℂ) = ((b + c : ℝ) : ℂ) by push_cast; ring, div_re,
    normSq_ofReal_add_mul_I]
  simp only [mul_re, mul_im, ofReal_re, ofReal_im, add_re, add_im, I_re, I_im]
  have : (0 : ℝ) < (b + c) ^ 2 + t ^ 2 := by positivity
  field_simp
  ring

/-- `Re v₂ ≥ b c / (b + c)`. -/
theorem div_add_le_re_penaltySum {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (t : ℝ) :
    b * c / (b + c) ≤ (penaltySum b c t).re := by
  rw [re_penaltySum hb hc, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg t, mul_pos hb hc, mul_nonneg hb.le (sq_nonneg t)]

/-- `|v₂|² ≤ b Re v₂`. -/
theorem sq_norm_penaltySum_le {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (t : ℝ) :
    ‖penaltySum b c t‖ ^ 2 ≤ b * (penaltySum b c t).re := by
  rw [re_penaltySum hb hc, Complex.sq_norm, penaltySum, map_div₀, map_mul, normSq_ofReal,
    normSq_ofReal_add_mul_I, show (b : ℂ) + (c : ℂ) = ((b + c : ℝ) : ℂ) by push_cast; ring,
    normSq_ofReal_add_mul_I]
  have : (0 : ℝ) < (b + c) ^ 2 + t ^ 2 := by positivity
  rw [← mul_div_assoc, div_le_div_iff_of_pos_right this]
  nlinarith [mul_pos hb hc, sq_nonneg b, mul_pos (mul_pos hb hb) (mul_pos hb hc)]

/-- `β_y = v₂ - v₁ = b² c / ((b + c + i t)(b + i t))`. -/
theorem penaltySum_sub_penaltyLight {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (t : ℝ) :
    penaltySum b c t - penaltyLight b t =
      (b : ℂ) ^ 2 * c / (((b : ℂ) + c + t * I) * (b + t * I)) := by
  have h1 := ofReal_add_mul_I_ne_zero hb t
  have h2 : (b : ℂ) + (c : ℂ) + (t : ℂ) * I ≠ 0 := by
    have := ofReal_add_mul_I_ne_zero (by linarith : 0 < b + c) t
    push_cast at this
    exact this
  rw [penaltySum, penaltyLight]
  field_simp
  ring

/-- `|β_y| ≤ c`. -/
theorem norm_penaltySum_sub_penaltyLight_le {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (t : ℝ) :
    ‖penaltySum b c t - penaltyLight b t‖ ≤ c := by
  rw [penaltySum_sub_penaltyLight hb hc, norm_div, norm_mul, norm_mul, norm_pow, norm_real,
    norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hb, abs_of_pos hc]
  have hn1 : b ≤ ‖(b : ℂ) + (t : ℂ) * I‖ := by
    have := abs_re_le_norm ((b : ℂ) + (t : ℂ) * I)
    simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, mul_one,
      sub_self, add_zero] at this
    rwa [abs_of_pos hb] at this
  have hn2 : b + c ≤ ‖(b : ℂ) + (c : ℂ) + (t : ℂ) * I‖ := by
    have := abs_re_le_norm ((b : ℂ) + (c : ℂ) + (t : ℂ) * I)
    simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, mul_one,
      sub_self, add_zero] at this
    rwa [abs_of_pos (by linarith)] at this
  have hpos : 0 < ‖(b : ℂ) + (c : ℂ) + (t : ℂ) * I‖ * ‖(b : ℂ) + (t : ℂ) * I‖ :=
    mul_pos (lt_of_lt_of_le (by linarith) hn2) (lt_of_lt_of_le hb hn1)
  rw [div_le_iff₀ hpos]
  calc b ^ 2 * c ≤ c * ((b + c) * b) := by nlinarith [mul_pos (mul_pos hc hc) hb]
    _ ≤ c * (‖(b : ℂ) + (c : ℂ) + (t : ℂ) * I‖ * ‖(b : ℂ) + (t : ℂ) * I‖) := by
        gcongr

/-! ### The blocking coefficient -/

/-- The **blocking coefficient** `b_k = (1 - L⁻¹) / (1 - L^{-k})` at level `k ≥ 1`. -/
noncomputable def blockPenaltyCoeff (L : ℝ) (k : ℕ) : ℝ :=
  (1 - L⁻¹) / (1 - L⁻¹ ^ k)

theorem sub_le_blockPenaltyCoeff {L : ℝ} (hL : 1 < L) {k : ℕ} (hk : 1 ≤ k) :
    1 - L⁻¹ ≤ blockPenaltyCoeff L k := by
  have h0 : 0 < L⁻¹ := inv_pos.2 (by linarith)
  have h1 : L⁻¹ < 1 := inv_lt_one_of_one_lt₀ hL
  have hp : 0 < L⁻¹ ^ k := pow_pos h0 k
  have hp1 : L⁻¹ ^ k < 1 := pow_lt_one₀ h0.le h1 (by omega)
  rw [blockPenaltyCoeff, le_div_iff₀ (by linarith)]
  nlinarith

theorem blockPenaltyCoeff_le_one {L : ℝ} (hL : 1 < L) {k : ℕ} (hk : 1 ≤ k) :
    blockPenaltyCoeff L k ≤ 1 := by
  have h0 : 0 < L⁻¹ := inv_pos.2 (by linarith)
  have h1 : L⁻¹ < 1 := inv_lt_one_of_one_lt₀ hL
  have hp1 : L⁻¹ ^ k ≤ L⁻¹ := by
    calc L⁻¹ ^ k ≤ L⁻¹ ^ 1 := pow_le_pow_of_le_one h0.le h1.le hk
      _ = L⁻¹ := pow_one _
  have hp2 : L⁻¹ ^ k < 1 := lt_of_le_of_lt hp1 h1
  rw [blockPenaltyCoeff, div_le_one (by linarith)]
  linarith

/-- `b_k b_L / (b_k + b_L) ≥ b_- / L`, `b_L = L⁻¹`, `b_- = 1 - L⁻¹`. -/
theorem div_le_mul_div_add_blockPenaltyCoeff {L : ℝ} (hL : 1 < L) {k : ℕ} (hk : 1 ≤ k) :
    (1 - L⁻¹) / L ≤ blockPenaltyCoeff L k * L⁻¹ / (blockPenaltyCoeff L k + L⁻¹) := by
  have hb := sub_le_blockPenaltyCoeff hL hk
  have hL0 : 0 < L := by linarith
  have hi : 0 < L⁻¹ := inv_pos.2 hL0
  have hbm : 0 < 1 - L⁻¹ := by linarith [inv_lt_one_of_one_lt₀ hL]
  have hbk : 0 < blockPenaltyCoeff L k := lt_of_lt_of_le hbm hb
  rw [div_le_div_iff₀ hL0 (by positivity)]
  have hLL : L * L⁻¹ = 1 := mul_inv_cancel₀ hL0.ne'
  nlinarith [mul_le_mul_of_nonneg_right hb hi.le]

end AffineSignedPerm
