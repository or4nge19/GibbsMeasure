/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Sums dominated through partial sums or partial products of a decreasing sequence

For a nonincreasing nonnegative sequence `a` and a nonnegative sequence `b`:

* `Finset.sum_range_mul_nonneg_of_antitone` (Abel's inequality): if the partial sums of `x` are
  nonnegative up to `n`, then `0 ≤ ∑_{i<n} aᵢ xᵢ`;
* `Finset.sum_range_rpow_le_of_sum_range_le` (weak majorization): if
  `∑_{i<k} aᵢ ≤ ∑_{i<k} bᵢ` for all `k ≤ n`, then `∑_{i<n} aᵢ ^ p ≤ ∑_{i<n} bᵢ ^ p` for `1 ≤ p`;
* `Finset.sum_range_le_of_prod_range_le` (weak log-majorization): if
  `∏_{i<k} aᵢ ≤ ∏_{i<k} bᵢ` for all `k ≤ n`, then `∑_{i<n} aᵢ ≤ ∑_{i<n} bᵢ`; applied to `aᵢ ^ r`,
  `bᵢ ^ r` it gives `∑ aᵢ ^ r ≤ ∑ bᵢ ^ r` for every `r > 0`
  (`Finset.sum_range_rpow_le_of_prod_range_le`).

These are the forms in which Horn's and Ky Fan's inequalities for singular values become the
Hölder and Minkowski inequalities for Schatten norms. Only `a` needs to be sorted: the second two
statements are the case `x = b - a` (resp. `x = b / a - 1`) of Abel's inequality, with the
tangent-line bound `bᵖ - aᵖ ≥ p aᵖ⁻¹ (b - a)` (resp. `log y ≤ y - 1`).
-/

@[expose] public section

open Finset Real

namespace Finset

variable {a b x : ℕ → ℝ} {n : ℕ}

/-- The induction behind Abel's inequality: `a n * ∑_{i<n} xᵢ ≤ ∑_{i<n} aᵢ xᵢ`. -/
theorem mul_sum_range_le_sum_range_mul_of_antitone (ha : Antitone a)
    (hx : ∀ k ≤ n, 0 ≤ ∑ i ∈ range k, x i) :
    a n * ∑ i ∈ range n, x i ≤ ∑ i ∈ range n, a i * x i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ih := ih fun k hk ↦ hx k (by omega)
    rw [sum_range_succ, sum_range_succ]
    calc a (n + 1) * (∑ i ∈ range n, x i + x n)
        ≤ a n * (∑ i ∈ range n, x i + x n) := by
          refine mul_le_mul_of_nonneg_right (ha n.le_succ) ?_
          simpa [sum_range_succ] using hx (n + 1) le_rfl
      _ ≤ ∑ i ∈ range n, a i * x i + a n * x n := by rw [mul_add]; linarith

/-- **Abel's inequality**: for a nonincreasing sequence `a` with `0 ≤ a n`, and `x` whose partial
sums `∑_{i<k} xᵢ` are nonnegative for `k ≤ n`, `0 ≤ ∑_{i<n} aᵢ xᵢ`. -/
theorem sum_range_mul_nonneg_of_antitone (ha : Antitone a) (ha₀ : 0 ≤ a n)
    (hx : ∀ k ≤ n, 0 ≤ ∑ i ∈ range k, x i) : 0 ≤ ∑ i ∈ range n, a i * x i :=
  (mul_nonneg ha₀ (hx n le_rfl)).trans (mul_sum_range_le_sum_range_mul_of_antitone ha hx)

/-- **Weak majorization and convex powers** (Tomić–Weyl for `t ↦ tᵖ`): if `a` is nonincreasing and
nonnegative, `b` is nonnegative and `∑_{i<k} aᵢ ≤ ∑_{i<k} bᵢ` for all `k ≤ n`, then
`∑_{i<n} aᵢ ^ p ≤ ∑_{i<n} bᵢ ^ p` for every `p ≥ 1`. -/
theorem sum_range_rpow_le_of_sum_range_le (ha : Antitone a) (ha₀ : ∀ i, 0 ≤ a i)
    (hb₀ : ∀ i, 0 ≤ b i) {p : ℝ} (hp : 1 ≤ p)
    (h : ∀ k ≤ n, ∑ i ∈ range k, a i ≤ ∑ i ∈ range k, b i) :
    ∑ i ∈ range n, a i ^ p ≤ ∑ i ∈ range n, b i ^ p := by
  -- the tangent line of `t ↦ tᵖ` at `a`
  have tangent : ∀ i, p * a i ^ (p - 1) * (b i - a i) ≤ b i ^ p - a i ^ p := by
    intro i
    rcases (ha₀ i).eq_or_lt with h0 | hpos
    · rw [← h0]
      rcases hp.eq_or_lt with rfl | hp'
      · simp
      · rw [zero_rpow (by linarith : p - 1 ≠ 0), zero_rpow (by linarith : p ≠ 0)]
        simpa using rpow_nonneg (hb₀ i) p
    · have hs : -1 ≤ b i / a i - 1 := by
        have := div_nonneg (hb₀ i) hpos.le; linarith
      have key := one_add_mul_self_le_rpow_one_add hs hp
      rw [add_sub_cancel, div_rpow (hb₀ i) hpos.le] at key
      have hap : 0 < a i ^ p := rpow_pos_of_pos hpos p
      rw [le_div_iff₀ hap] at key
      have e : a i ^ p = a i ^ (p - 1) * a i := by
        rw [rpow_sub_one hpos.ne', div_mul_cancel₀ _ hpos.ne']
      calc p * a i ^ (p - 1) * (b i - a i)
          = (1 + p * (b i / a i - 1)) * a i ^ p - a i ^ p := by
            rw [e]; field_simp; ring
        _ ≤ b i ^ p - a i ^ p := by linarith
  have hw : Antitone fun i ↦ p * a i ^ (p - 1) := fun i j hij ↦
    mul_le_mul_of_nonneg_left (rpow_le_rpow (ha₀ j) (ha hij) (by linarith)) (by linarith)
  have abel := sum_range_mul_nonneg_of_antitone (x := fun i ↦ b i - a i) hw
    (mul_nonneg (by linarith) (rpow_nonneg (ha₀ n) _)) fun k hk ↦ by
      rw [sum_sub_distrib]; linarith [h k hk]
  have := sum_le_sum fun i (_ : i ∈ range n) ↦ tangent i
  rw [sum_sub_distrib] at this
  linarith

/-- If `∏_{i<k} dᵢ ≥ 1` with all `dᵢ ≥ 0`, then `∑_{i<k} (dᵢ - 1) ≥ 0`: the arithmetic-geometric
mean inequality in the form `log y ≤ y - 1`. -/
theorem sum_sub_one_nonneg_of_one_le_prod {ι : Type*} {s : Finset ι} {d : ι → ℝ}
    (hd : ∀ i ∈ s, 0 ≤ d i) (h : 1 ≤ ∏ i ∈ s, d i) : 0 ≤ ∑ i ∈ s, (d i - 1) := by
  have hpos : ∀ i ∈ s, 0 < d i := by
    intro i hi
    refine (hd i hi).lt_of_ne fun h0 ↦ ?_
    rw [prod_eq_zero hi h0.symm] at h
    linarith
  calc 0 ≤ log (∏ i ∈ s, d i) := log_nonneg h
    _ = ∑ i ∈ s, log (d i) := log_prod fun i hi ↦ (hpos i hi).ne'
    _ ≤ ∑ i ∈ s, (d i - 1) := sum_le_sum fun i hi ↦ log_le_sub_one_of_pos (hpos i hi)

/-- **Weak log-majorization implies weak majorization**: if `a` is nonincreasing and nonnegative,
`b` is nonnegative and `∏_{i<k} aᵢ ≤ ∏_{i<k} bᵢ` for all `k ≤ n`, then
`∑_{i<n} aᵢ ≤ ∑_{i<n} bᵢ`. -/
theorem sum_range_le_of_prod_range_le (ha : Antitone a) (ha₀ : ∀ i, 0 ≤ a i)
    (hb₀ : ∀ i, 0 ≤ b i) (h : ∀ k ≤ n, ∏ i ∈ range k, a i ≤ ∏ i ∈ range k, b i) :
    ∑ i ∈ range n, a i ≤ ∑ i ∈ range n, b i := by
  set x : ℕ → ℝ := fun i ↦ if a i = 0 then 0 else b i / a i - 1 with hx
  -- the partial sums of `x` are nonnegative
  have hX : ∀ k ≤ n, 0 ≤ ∑ i ∈ range k, x i := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rcases (ha₀ k).eq_or_lt with h0 | hpos
      · rw [sum_range_succ, hx]
        simpa [← h0] using ih (by omega)
      · -- all of `a 0, …, a k` are positive
        have hpos' : ∀ i ∈ range (k + 1), 0 < a i := fun i hi ↦
          hpos.trans_le (ha (Nat.lt_succ_iff.1 (mem_range.1 hi)))
        have hprod : 0 < ∏ i ∈ range (k + 1), a i := prod_pos hpos'
        have hsum : ∑ i ∈ range (k + 1), x i = ∑ i ∈ range (k + 1), (b i / a i - 1) :=
          sum_congr rfl fun i hi ↦ by simp [hx, (hpos' i hi).ne']
        rw [hsum]
        refine sum_sub_one_nonneg_of_one_le_prod
          (fun i _ ↦ div_nonneg (hb₀ i) (ha₀ i)) ?_
        rw [prod_div_distrib, one_le_div hprod]
        exact h (k + 1) hk
  have abel := sum_range_mul_nonneg_of_antitone ha (ha₀ n) hX
  have : ∀ i, a i * x i ≤ b i - a i := by
    intro i
    by_cases h0 : a i = 0
    · simp [hx, h0, hb₀ i]
    · simp only [hx, h0, ite_false, mul_sub, mul_one]
      rw [mul_div_cancel₀ _ h0]
  have := sum_le_sum fun i (_ : i ∈ range n) ↦ this i
  rw [sum_sub_distrib] at this
  linarith

/-- **Weak log-majorization and powers**: if `a` is nonincreasing and nonnegative, `b` is
nonnegative and `∏_{i<k} aᵢ ≤ ∏_{i<k} bᵢ` for all `k ≤ n`, then `∑_{i<n} aᵢ ^ r ≤ ∑_{i<n} bᵢ ^ r`
for every `r > 0`. -/
theorem sum_range_rpow_le_of_prod_range_le (ha : Antitone a) (ha₀ : ∀ i, 0 ≤ a i)
    (hb₀ : ∀ i, 0 ≤ b i) {r : ℝ} (hr : 0 < r)
    (h : ∀ k ≤ n, ∏ i ∈ range k, a i ≤ ∏ i ∈ range k, b i) :
    ∑ i ∈ range n, a i ^ r ≤ ∑ i ∈ range n, b i ^ r := by
  refine sum_range_le_of_prod_range_le (fun i j hij ↦ rpow_le_rpow (ha₀ j) (ha hij) hr.le)
    (fun i ↦ rpow_nonneg (ha₀ i) r) (fun i ↦ rpow_nonneg (hb₀ i) r) fun k hk ↦ ?_
  rw [Real.finsetProd_rpow _ _ (fun i _ ↦ ha₀ i), Real.finsetProd_rpow _ _ (fun i _ ↦ hb₀ i)]
  exact rpow_le_rpow (prod_nonneg fun i _ ↦ ha₀ i) (h k hk) hr.le

end Finset
