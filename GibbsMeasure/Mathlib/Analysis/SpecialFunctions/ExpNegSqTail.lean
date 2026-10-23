/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.ExpNegSq
public import GibbsMeasure.Mathlib.Analysis.PSeries.LatticeExp
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# A uniform tail bound for a lattice Gaussian

This file bounds the Gaussian mass away from the origin in a three-dimensional integer lattice.
The proof first compares the one-dimensional theta series with a geometric series, then
factorizes the sum over a finite product. The resulting constant seven is the one used in VTM1
Proposition 4.1 (`prop:transfer-flux-defect`, lines 810--836).
-/

@[expose] public section

noncomputable section

open Finset
open scoped BigOperators

namespace Real

/-- The positive part of a one-dimensional Gaussian sum is bounded by a geometric series. -/
theorem tsum_exp_neg_mul_nat_succ_sq_le {b : ℝ} (hb : 0 < b) :
    ∑' n : ℕ, exp (-b * ((n + 1 : ℕ) : ℝ) ^ 2) ≤
      exp (-b) / (1 - exp (-b)) := by
  have hx0 : 0 ≤ exp (-b) := (exp_pos _).le
  have hx1 : exp (-b) < 1 := exp_lt_one_iff.mpr (by linarith)
  have hleft : Summable fun n : ℕ ↦ exp (-b * ((n + 1 : ℕ) : ℝ) ^ 2) :=
    (summable_exp_neg_mul_sq_nat hb).comp_injective Nat.succ_injective
  have hright : Summable fun n : ℕ ↦ exp (-b) ^ (n + 1) :=
    (summable_geometric_of_lt_one hx0 hx1).comp_injective Nat.succ_injective
  have hs : (∑' n : ℕ, exp (-b * ((n + 1 : ℕ) : ℝ) ^ 2)) ≤
      ∑' n : ℕ, exp (-b) ^ (n + 1) :=
    hleft.tsum_le_tsum (fun n ↦ exp_neg_mul_sq_le_pow hb.le (n + 1)) hright
  have hgeo : ∑' n : ℕ, exp (-b) ^ (n + 1) = exp (-b) / (1 - exp (-b)) := by
    simp_rw [pow_succ']
    rw [tsum_mul_left, tsum_geometric_of_lt_one hx0 hx1, div_eq_mul_inv]
  rwa [hgeo] at hs

/-- The one-dimensional theta series is bounded by the geometric majorant obtained from
`n ≤ n²` for positive integers. -/
theorem tsum_exp_neg_mul_sq_le_one_add {b : ℝ} (hb : 0 < b) :
    ∑' n : ℤ, exp (-b * (n : ℝ) ^ 2) ≤
      1 + 2 * exp (-b) / (1 - exp (-b)) := by
  let f : ℤ → ℝ := fun n ↦ exp (-b * (n : ℝ) ^ 2)
  have heven : Function.Even f := fun n ↦ by
    simp only [f, Int.cast_neg, neg_sq]
  have hsum : Summable f := summable_exp_neg_mul_sq hb
  have hpnat : (∑' n : ℕ+, f n) =
      ∑' n : ℕ, exp (-b * ((n + 1 : ℕ) : ℝ) ^ 2) := by
    let g : ℕ → ℝ := fun n ↦ exp (-b * (n : ℝ) ^ 2)
    calc
      ∑' n : ℕ+, f n = ∑' n : ℕ+, g n := by
        apply tsum_congr
        intro n
        simp only [f, g, Int.cast_natCast]
      _ = ∑' n : ℕ, g (n + 1) := tsum_pnat_eq_tsum_succ
      _ = ∑' n : ℕ, exp (-b * ((n + 1 : ℕ) : ℝ) ^ 2) := rfl
  have hsplit : ∑' n : ℤ, f n =
      1 + 2 * ∑' n : ℕ, exp (-b * ((n + 1 : ℕ) : ℝ) ^ 2) := by
    calc
      ∑' n : ℤ, f n = f 0 + 2 • ∑' n : ℕ+, f n :=
        tsum_int_eq_zero_add_two_mul_tsum_pnat heven hsum
      _ = 1 + 2 • ∑' n : ℕ, exp (-b * ((n + 1 : ℕ) : ℝ) ^ 2) := by
        rw [hpnat]
        rw [show f 0 = 1 by simp [f]]
      _ = 1 + 2 * ∑' n : ℕ, exp (-b * ((n + 1 : ℕ) : ℝ) ^ 2) := by
        rw [two_smul, two_mul]
  rw [show (∑' n : ℤ, exp (-b * (n : ℝ) ^ 2)) = ∑' n : ℤ, f n from rfl,
    hsplit]
  have hmul := mul_le_mul_of_nonneg_left (tsum_exp_neg_mul_nat_succ_sq_le hb)
    (show (0 : ℝ) ≤ 2 by norm_num)
  calc
    1 + 2 * ∑' n : ℕ, exp (-b * ((n + 1 : ℕ) : ℝ) ^ 2) =
        2 * ∑' n : ℕ, exp (-b * ((n + 1 : ℕ) : ℝ) ^ 2) + 1 := by ring
    _ ≤ 2 * (exp (-b) / (1 - exp (-b))) + 1 := add_le_add_left hmul 1
    _ = 1 + 2 * exp (-b) / (1 - exp (-b)) := by ring

/-- A product of discrete Gaussian weights is summable on every finite integer lattice. -/
theorem summable_pi_exp_neg_mul_sum_sq {b : ℝ} (hb : 0 < b)
    {d : Type*} [Fintype d] :
    Summable fun w : d → ℤ ↦ exp (-b * ∑ i, (w i : ℝ) ^ 2) := by
  have hfactor : (fun w : d → ℤ ↦ exp (-b * ∑ i, (w i : ℝ) ^ 2)) =
      fun w ↦ ∏ i, exp (-b * (w i : ℝ) ^ 2) := by
    funext w
    rw [← exp_sum, Finset.mul_sum]
  rw [hfactor]
  exact summable_pi_prod (f := fun n : ℤ ↦ exp (-b * (n : ℝ) ^ 2))
    (summable_exp_neg_mul_sq hb) fun _ ↦ (exp_pos _).le

/-- The Gaussian sum on a finite product is bounded by the corresponding power of its
one-dimensional geometric majorant. -/
theorem tsum_pi_exp_neg_mul_sum_sq_le {b : ℝ} (hb : 0 < b)
    {d : Type*} [Fintype d] :
    ∑' w : d → ℤ, exp (-b * ∑ i, (w i : ℝ) ^ 2) ≤
      (1 + 2 * exp (-b) / (1 - exp (-b))) ^ Fintype.card d := by
  have hfactor : ∀ w : d → ℤ,
      exp (-b * ∑ i, (w i : ℝ) ^ 2) = ∏ i, exp (-b * (w i : ℝ) ^ 2) := by
    intro w
    rw [← exp_sum, Finset.mul_sum]
  simp_rw [hfactor]
  exact (tsum_pi_prod_le_pow (fun _ ↦ (exp_pos _).le)
    (summable_exp_neg_mul_sq hb)).trans
      (pow_le_pow_left₀ (tsum_nonneg fun _ ↦ (exp_pos _).le)
        (tsum_exp_neg_mul_sq_le_one_add hb) _)

/-- The Gaussian mass of `ℤ^d` away from the origin. -/
def latticeGaussianTail (d : Type*) [Fintype d] (b : ℝ) : ℝ :=
  ∑' w : d → ℤ, if w = 0 then 0 else exp (-b * ∑ i, (w i : ℝ) ^ 2)

/-- **Three-dimensional lattice Gaussian tail.** If `b ≥ 2π²`, then the mass away from the
origin is at most `7e⁻ᵇ`. -/
theorem latticeGaussianTail_le_seven_mul_exp_neg {b : ℝ} (hb : 2 * π ^ 2 ≤ b)
    {d : Type*} [Fintype d] (hd : Fintype.card d = 3) :
    latticeGaussianTail d b ≤ 7 * exp (-b) := by
  classical
  have hb0 : 0 < b :=
    lt_of_lt_of_le (mul_pos two_pos (sq_pos_of_pos Real.pi_pos)) hb
  let f : (d → ℤ) → ℝ := fun w ↦ exp (-b * ∑ i, (w i : ℝ) ^ 2)
  have hsum : Summable f := summable_pi_exp_neg_mul_sum_sq hb0
  have hzero : f 0 = 1 := by simp [f]
  have hsplit := hsum.tsum_eq_add_tsum_ite (0 : d → ℤ)
  have htotal : ∑' w : d → ℤ, f w ≤
      (1 + 2 * exp (-b) / (1 - exp (-b))) ^ 3 := by
    rw [← hd]
    exact tsum_pi_exp_neg_mul_sum_sq_le hb0
  have htail : latticeGaussianTail d b = (∑' w : d → ℤ, f w) - 1 := by
    rw [latticeGaussianTail]
    change (∑' w : d → ℤ, if w = 0 then 0 else f w) = _
    rw [hzero] at hsplit
    linarith
  rw [htail]
  calc
    (∑' w : d → ℤ, f w) - 1 ≤
        (1 + 2 * exp (-b) / (1 - exp (-b))) ^ 3 - 1 :=
      sub_le_sub_right htotal 1
    _ ≤ 7 * exp (-b) := by
      let x := exp (-b)
      let t := 2 * x / (1 - x)
      have hx0 : 0 < x := exp_pos _
      have hpi : (3 : ℝ) < π := Real.pi_gt_three
      have hb18 : (18 : ℝ) ≤ b := by nlinarith [sq_nonneg (π - 3)]
      have hehalf : (10 : ℝ) ≤ 1 + b / 2 := by linarith
      have hexphalf : 1 + b / 2 ≤ exp (b / 2) := by
        simpa [add_comm] using add_one_le_exp (b / 2)
      have he100 : (100 : ℝ) ≤ exp b := by
        rw [show b = b / 2 + b / 2 by ring, exp_add]
        nlinarith
      have hxe : x * exp b = 1 := by
        change exp (-b) * exp b = 1
        rw [← exp_add]
        simp
      have hxle : x ≤ 1 / 100 := by
        have hmul : 0 ≤ x * (exp b - 100) := mul_nonneg hx0.le (sub_nonneg.mpr he100)
        nlinarith
      have hx1 : x < 1 := lt_of_le_of_lt hxle (by norm_num)
      have ht0 : 0 ≤ t :=
        div_nonneg (mul_nonneg (by norm_num) hx0.le) (sub_nonneg.mpr hx1.le)
      have ht : t ≤ 21 / 10 * x := by
        dsimp [t]
        rw [div_le_iff₀ (sub_pos.mpr hx1)]
        nlinarith [sq_nonneg x]
      have ht' : t ≤ 21 / 1000 := by nlinarith
      have ht2 : t ^ 2 ≤ 21 / 1000 * t := by
        nlinarith [mul_nonneg ht0 (sub_nonneg.mpr ht')]
      have ht3 : t ^ 3 ≤ (21 / 1000) ^ 2 * t := by
        nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht')]
      change (1 + t) ^ 3 - 1 ≤ 7 * x
      nlinarith

end Real
