/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Sums of exponentially decaying terms

* `Real.sum_range_exp_neg_mul_div_pow_le`: for `L ≥ 2`, `D = L^k r` and `q = e^{-β r L} < 1`,
  `∑_{m < k} e^{-β D / L^m} ≤ q / (1 - q)`, uniformly in `k`: the terms of a multiscale sum
  at the scales `L^m` below `D` are dominated by a geometric series.
* `sum_abs_mul_sum_filter_abs_le_of_le_exp_neg`: two factors decaying exponentially in a
  distance `d` from the same centre, summed over the centres and over the points far from a fixed
  one: `∑_l |F l p| ∑_{q far} |F l q| ≤ a² e^{-β c / 2} S_l S_q`, `S_l`, `S_q` the exponential
  sums at the rate `β / 2`. Only the triangle inequality and the symmetry of `d` are used.
-/

@[expose] public section

open Finset

namespace Real

/-- **The levels sum geometrically**: for `L ≥ 2`, `D = L^k r` and `q = e^{-β r L} < 1`,
`∑_{m < k} e^{-β D / L^m} ≤ q / (1 - q)`, uniformly in `k`. -/
theorem sum_range_exp_neg_mul_div_pow_le {L : ℕ} (hL : 2 ≤ L) {β r : ℝ} (hβ : 0 < β)
    (hr : 0 < r) (k : ℕ) :
    ∑ m ∈ range k, exp (-(β * ((L : ℝ) ^ k * r) / (L : ℝ) ^ m)) ≤
      exp (-(β * r * L)) / (1 - exp (-(β * r * L))) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  set q := exp (-(β * r * L))
  have hq0 : 0 ≤ q := (exp_pos _).le
  have hq1 : q < 1 := exp_lt_one_iff.2 (by nlinarith [mul_pos hβ hr])
  rw [← sum_range_reflect]
  calc ∑ j ∈ range k, exp (-(β * ((L : ℝ) ^ k * r) / (L : ℝ) ^ (k - 1 - j)))
      ≤ ∑ j ∈ range k, q ^ (1 + j) := by
        refine sum_le_sum fun j hj ↦ ?_
        have hjk : j < k := mem_range.1 hj
        have hpow : (L : ℝ) ^ k / (L : ℝ) ^ (k - 1 - j) = (L : ℝ) ^ (1 + j) := by
          rw [div_eq_iff (pow_pos hL0 _).ne', ← pow_add, show 1 + j + (k - 1 - j) = k by omega]
        have hnat : (1 + j) * L ≤ L ^ (1 + j) := by
          have h0 : j < L ^ j := Nat.lt_pow_self (by omega : 1 < L)
          have h1 : 1 + j ≤ L ^ j := by omega
          calc (1 + j) * L ≤ L ^ j * L := Nat.mul_le_mul_right _ h1
            _ = L ^ (1 + j) := by rw [add_comm, pow_succ]
        have hreal : ((1 + j : ℕ) : ℝ) * L ≤ (L : ℝ) ^ (1 + j) := by exact_mod_cast hnat
        rw [show q ^ (1 + j) = exp (((1 + j : ℕ) : ℝ) * -(β * r * L)) by
          rw [exp_nat_mul]]
        refine exp_le_exp.2 ?_
        have e : β * ((L : ℝ) ^ k * r) / (L : ℝ) ^ (k - 1 - j) =
            β * r * ((L : ℝ) ^ k / (L : ℝ) ^ (k - 1 - j)) := by ring
        rw [e, hpow]
        nlinarith [mul_pos hβ hr]
    _ = ∑ i ∈ Ico 1 (k + 1), q ^ i := by
        rw [sum_Ico_eq_sum_range]
        simp
    _ ≤ q ^ 1 / (1 - q) := geom_sum_Ico_le_of_lt_one hq0 hq1
    _ = q / (1 - q) := by rw [pow_one]

end Real

/-- **A product of two exponentially decaying families, summed against far points**: for a
symmetric `d` with the triangle inequality, if `|F l q| ≤ a e^{-β d(b q, σ l)}` and the far points
`q` have `d(b p, b q) ≥ c`, then `∑_l |F l p| ∑_{q far} |F l q| ≤ a² e^{-β c / 2} S_l S_q`, `S_l`,
`S_q` the exponential sums at the rate `β / 2`. -/
theorem sum_abs_mul_sum_filter_abs_le_of_le_exp_neg {Λ P X : Type*} [Fintype Λ] [Fintype P]
    (d : X → X → ℝ) (hd : ∀ x y z, d x z ≤ d x y + d y z) (hcomm : ∀ x y, d x y = d y x)
    (F : Λ → P → ℝ) (b : P → X) (σ : Λ → X) {a β c Sl Sq : ℝ}
    (ha : 0 ≤ a) (hβ : 0 < β)
    (hF : ∀ l q, |F l q| ≤ a * Real.exp (-(β * d (b q) (σ l))))
    (Far : P → Prop) [DecidablePred Far] (p : P)
    (hfar : ∀ q, Far q → c ≤ d (b p) (b q))
    (hSq0 : 0 ≤ Sq) (hSq : ∀ l, ∑ q, Real.exp (-(β / 2 * d (b q) (σ l))) ≤ Sq)
    (hSl : ∑ l, Real.exp (-(β / 2 * d (b p) (σ l))) ≤ Sl) :
    ∑ l, |F l p| * ∑ q with Far q, |F l q| ≤ a ^ 2 * Real.exp (-(β / 2 * c)) * (Sl * Sq) := by
  set E : ℝ := Real.exp (-(β / 2 * c))
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hpt : ∀ l q, Far q → |F l p| * |F l q| ≤ a ^ 2 * E *
      (Real.exp (-(β / 2 * d (b p) (σ l))) *
        Real.exp (-(β / 2 * d (b q) (σ l)))) := fun l q hq ↦ by
    have htri := hd (b p) (σ l) (b q)
    rw [hcomm (σ l) (b q)] at htri
    have hc := (hfar q hq).trans htri
    calc |F l p| * |F l q| ≤ (a * Real.exp (-(β * d (b p) (σ l)))) *
          (a * Real.exp (-(β * d (b q) (σ l)))) :=
          mul_le_mul (hF l p) (hF l q) (abs_nonneg _) (by positivity)
      _ = a ^ 2 * (Real.exp (-(β * d (b p) (σ l))) *
          Real.exp (-(β * d (b q) (σ l)))) := by ring
      _ ≤ a ^ 2 * (E * (Real.exp (-(β / 2 * d (b p) (σ l))) *
          Real.exp (-(β / 2 * d (b q) (σ l))))) := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg a)
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          nlinarith [mul_le_mul_of_nonneg_left hc hβ.le]
      _ = _ := by ring
  calc ∑ l, |F l p| * ∑ q with Far q, |F l q|
      = ∑ l, ∑ q with Far q, |F l p| * |F l q| := sum_congr rfl fun l _ ↦ mul_sum _ _ _
    _ ≤ ∑ l, ∑ q with Far q, a ^ 2 * E * (Real.exp (-(β / 2 * d (b p) (σ l))) *
          Real.exp (-(β / 2 * d (b q) (σ l)))) :=
        sum_le_sum fun l _ ↦ sum_le_sum fun q hq ↦ hpt l q (mem_filter.1 hq).2
    _ ≤ ∑ l, ∑ q, a ^ 2 * E * (Real.exp (-(β / 2 * d (b p) (σ l))) *
          Real.exp (-(β / 2 * d (b q) (σ l)))) :=
        sum_le_sum fun l _ ↦ sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun _ _ _ ↦ by positivity
    _ = a ^ 2 * E * ∑ l, Real.exp (-(β / 2 * d (b p) (σ l))) *
          ∑ q, Real.exp (-(β / 2 * d (b q) (σ l))) := by
        rw [mul_sum]
        refine sum_congr rfl fun l _ ↦ ?_
        rw [mul_sum, mul_sum]
    _ ≤ a ^ 2 * E * ∑ l, Real.exp (-(β / 2 * d (b p) (σ l))) * Sq :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun l _ ↦
          mul_le_mul_of_nonneg_left (hSq l) (Real.exp_pos _).le) (by positivity)
    _ ≤ a ^ 2 * E * (Sl * Sq) := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hSl hSq0) (by positivity)
