/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Sums of products over a finite power, and exponential sums over `ℤ^ι`

* `summable_pi_prod_of_nonneg`, `tsum_pi_prod_le_pow`: if `g ≥ 0` is summable on `α`, then
  `l ↦ ∏_i g (l i)` is summable on `ι → α` for a finite `ι`, with
  `∑_l ∏_i g (l i) ≤ (∑ g) ^ |ι|`: every finite sum lies under a sum over a box
  `Fintype.piFinset`, which factors (`Finset.prod_univ_sum`).
* `norm_intCast_pi`: the sup norm of `l : ι → ℤ` is that of `l` in `ι → ℝ`.
* `summable_exp_neg_mul_norm_int`: `∑_{l ∈ ℤ^ι} e^{-a ‖l‖} < ∞` for `a > 0` (sup norm), with the
  bound `tsum_exp_neg_mul_norm_int_le` by `(∑_{j ∈ ℤ} e^{-a |j| / |ι|}) ^ |ι|`.
-/

@[expose] public section

open Finset Real

variable {α ι : Type*} [Fintype ι]

/-- Every finite sum of `l ↦ ∏_i g (l i)` is at most `(∑ g) ^ |ι|`. -/
theorem sum_pi_prod_le_pow_tsum {g : α → ℝ} (hg0 : ∀ a, 0 ≤ g a) (hg : Summable g)
    (s : Finset (ι → α)) : ∑ l ∈ s, ∏ i, g (l i) ≤ (∑' a, g a) ^ Fintype.card ι := by
  classical
  set t : Finset α := s.biUnion fun l ↦ univ.image l
  have hst : s ⊆ Fintype.piFinset fun _ ↦ t := fun l hl ↦
    Fintype.mem_piFinset.2 fun i ↦ mem_biUnion.2 ⟨l, hl, mem_image_of_mem l (mem_univ i)⟩
  calc ∑ l ∈ s, ∏ i, g (l i)
      ≤ ∑ l ∈ Fintype.piFinset fun _ ↦ t, ∏ i, g (l i) :=
        sum_le_sum_of_subset_of_nonneg hst fun l _ _ ↦ prod_nonneg fun i _ ↦ hg0 _
    _ = ∏ _i : ι, ∑ a ∈ t, g a := (prod_univ_sum (fun _ ↦ t) fun _ a ↦ g a).symm
    _ = (∑ a ∈ t, g a) ^ Fintype.card ι := prod_const _
    _ ≤ (∑' a, g a) ^ Fintype.card ι :=
        pow_le_pow_left₀ (sum_nonneg fun a _ ↦ hg0 a) (hg.sum_le_tsum t fun a _ ↦ hg0 a) _

theorem summable_pi_prod_of_nonneg {g : α → ℝ} (hg0 : ∀ a, 0 ≤ g a) (hg : Summable g) :
    Summable fun l : ι → α ↦ ∏ i, g (l i) :=
  summable_of_sum_le (fun _ ↦ prod_nonneg fun _ _ ↦ hg0 _) (sum_pi_prod_le_pow_tsum hg0 hg)

theorem tsum_pi_prod_le_pow {g : α → ℝ} (hg0 : ∀ a, 0 ≤ g a) (hg : Summable g) :
    ∑' l : ι → α, ∏ i, g (l i) ≤ (∑' a, g a) ^ Fintype.card ι :=
  (summable_pi_prod_of_nonneg hg0 hg).tsum_le_of_sum_le (sum_pi_prod_le_pow_tsum hg0 hg)

/-- The sup norm of `l : ι → ℤ` is that of its image in `ι → ℝ`. -/
theorem norm_intCast_pi (l : ι → ℤ) : ‖fun i ↦ (l i : ℝ)‖ = ‖l‖ :=
  le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg l)).2 fun i ↦ by
      rw [Int.norm_cast_real]; exact norm_le_pi_norm l i)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ by
      rw [← Int.norm_cast_real]; exact norm_le_pi_norm (fun i ↦ (l i : ℝ)) i)

/-- `j ↦ e^{-b |j|}` is summable on `ℤ` for `b > 0`. -/
theorem summable_exp_neg_mul_abs_int {b : ℝ} (hb : 0 < b) :
    Summable fun j : ℤ ↦ rexp (-(b * |(j : ℝ)|)) := by
  have hgeom : Summable fun n : ℕ ↦ rexp (-(b * n)) := by
    refine (summable_geometric_of_lt_one (Real.exp_pos (-b)).le
      (Real.exp_lt_one_iff.2 (by linarith))).congr fun n ↦ ?_
    rw [← Real.exp_nat_mul]
    ring_nf
  refine Summable.of_nat_of_neg ?_ ?_ <;> simpa using hgeom

/-- The sup norm of `l : ι → ℤ` bounds the average of `|l i|`: `e^{-a ‖l‖} ≤ ∏_i e^{-a|l i|/|ι|}`.
-/
theorem exp_neg_mul_norm_int_le_prod {a : ℝ} (ha : 0 ≤ a) (l : ι → ℤ) :
    rexp (-(a * ‖l‖)) ≤ ∏ i, rexp (-(a / Fintype.card ι * |(l i : ℝ)|)) := by
  rw [← Real.exp_sum, Real.exp_le_exp, sum_neg_distrib, ← mul_sum, neg_le_neg_iff]
  rcases (Fintype.card ι).eq_zero_or_pos with h | h
  · rw [h, Nat.cast_zero, div_zero, zero_mul]
    exact mul_nonneg ha (norm_nonneg l)
  · have hle : ∑ i, |(l i : ℝ)| ≤ Fintype.card ι * ‖l‖ := by
      calc ∑ i, |(l i : ℝ)| ≤ ∑ _i : ι, ‖l‖ := sum_le_sum fun i _ ↦ by
            rw [← Int.norm_eq_abs]; exact norm_le_pi_norm l i
        _ = Fintype.card ι * ‖l‖ := by rw [sum_const, card_univ, nsmul_eq_mul]
    calc a / Fintype.card ι * ∑ i, |(l i : ℝ)| ≤ a / Fintype.card ι * (Fintype.card ι * ‖l‖) :=
          mul_le_mul_of_nonneg_left hle (div_nonneg ha (Nat.cast_nonneg _))
      _ = a * ‖l‖ := by field_simp

theorem summable_exp_neg_mul_norm_int {a : ℝ} (ha : 0 < a) :
    Summable fun l : ι → ℤ ↦ rexp (-(a * ‖l‖)) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact Summable.of_finite
  have hb : 0 < a / Fintype.card ι := div_pos ha (Nat.cast_pos.2 Fintype.card_pos)
  exact (summable_pi_prod_of_nonneg (fun j ↦ (Real.exp_pos _).le)
    (summable_exp_neg_mul_abs_int hb)).of_nonneg_of_le (fun l ↦ (Real.exp_pos _).le)
    (exp_neg_mul_norm_int_le_prod ha.le)

theorem tsum_exp_neg_mul_norm_int_le {a : ℝ} (ha : 0 < a) :
    ∑' l : ι → ℤ, rexp (-(a * ‖l‖)) ≤
      (∑' j : ℤ, rexp (-(a / Fintype.card ι * |(j : ℝ)|))) ^ Fintype.card ι := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp only [tsum_fintype, univ_unique, sum_singleton, Fintype.card_eq_zero, pow_zero,
      Real.exp_le_one_iff, Left.neg_nonpos_iff]
    positivity
  have hb : 0 < a / Fintype.card ι := div_pos ha (Nat.cast_pos.2 Fintype.card_pos)
  set g : ℤ → ℝ := fun j ↦ rexp (-(a / Fintype.card ι * |(j : ℝ)|))
  have hg0 : ∀ j, 0 ≤ g j := fun j ↦ (Real.exp_pos _).le
  have hg : Summable g := summable_exp_neg_mul_abs_int hb
  have h1 : ∑' l : ι → ℤ, rexp (-(a * ‖l‖)) ≤ ∑' l : ι → ℤ, ∏ i, g (l i) :=
    (summable_exp_neg_mul_norm_int ha).tsum_le_tsum (exp_neg_mul_norm_int_le_prod ha.le)
      (summable_pi_prod_of_nonneg hg0 hg)
  exact h1.trans (tsum_pi_prod_le_pow hg0 hg)
