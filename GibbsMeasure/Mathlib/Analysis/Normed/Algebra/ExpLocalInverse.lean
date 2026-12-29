/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.DuhamelFormula
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpSubOne
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A Lipschitz local inverse of the exponential on the ball of radius `1/2`

In a complete normed algebra over `ℝ` with `‖1‖ = 1`, the derivative `expDeriv X` of `exp` at `X`
is within `e^{‖X‖} - 1` of the identity, so it has a right inverse of norm at most
`(2 - e^{‖X‖})⁻¹`, and `exp` is approximated by it near `X` on a ball of radius independent of `X`.
By the quantitative inverse function theorem, every `y` with `‖y - exp b‖ ≤ 1/500`, `‖b‖ ≤ 1/2`,
is `exp b'` for some `b'` with `‖b' - b‖ ≤ 5 ‖y - exp b‖`.

## Main results

* `NormedSpace.norm_expDeriv_sub_one_le`: `‖expDeriv X - 1‖ ≤ e^{‖X‖} - 1`;
* `NormedSpace.exists_nonlinearRightInverse_expDeriv`;
* `NormedSpace.approximatesLinearOn_exp_expDeriv`;
* `NormedSpace.exists_exp_eq_of_norm_sub_exp_le`: the local inverse.

Host: `NormedSpace.expDeriv` (`DuhamelFormula.lean`) and Mathlib's `ApproximatesLinearOn`. Mathlib
`d13f23b7` inverts `exp` only near `0` (`localLog`, the carrier's local inverse at `0`).
-/

@[expose] public section

open Metric Set intervalIntegral
open scoped Interval

namespace NormedSpace

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [NormOneClass A]

/-- The Dyson integrand at `X` is within `(e^{‖X‖} - 1) ‖V‖` of `V` on `[0, 1]`. -/
theorem norm_exp_smul_mul_mul_exp_one_sub_smul_sub_le (X V : A) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖exp (s • X) * V * exp ((1 - s) • X) - V‖ ≤ (Real.exp ‖X‖ - 1) * ‖V‖ := by
  let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  have hs1 : 0 ≤ 1 - s := by linarith [hs.2]
  have h1 : ‖exp (s • X) - 1‖ ≤ Real.exp (s * ‖X‖) - 1 := by
    have h := norm_exp_sub_one_le (s • X)
    rwa [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1] at h
  have h2 : ‖exp ((1 - s) • X) - 1‖ ≤ Real.exp ((1 - s) * ‖X‖) - 1 := by
    have h := norm_exp_sub_one_le ((1 - s) • X)
    rwa [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs1] at h
  have h3 : ‖exp ((1 - s) • X)‖ ≤ Real.exp ((1 - s) * ‖X‖) := by
    refine (norm_exp_le_exp_norm' _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs1]
  have he1 : 0 ≤ Real.exp (s * ‖X‖) - 1 :=
    sub_nonneg.2 (Real.one_le_exp (mul_nonneg hs.1 (norm_nonneg X)))
  have hsum : Real.exp (s * ‖X‖) * Real.exp ((1 - s) * ‖X‖) = Real.exp ‖X‖ := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc ‖exp (s • X) * V * exp ((1 - s) • X) - V‖
      = ‖(exp (s • X) - 1) * V * exp ((1 - s) • X) + V * (exp ((1 - s) • X) - 1)‖ := by
        congr 1
        noncomm_ring
    _ ≤ ‖exp (s • X) - 1‖ * ‖V‖ * ‖exp ((1 - s) • X)‖ + ‖V‖ * ‖exp ((1 - s) • X) - 1‖ :=
        (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))) (norm_mul_le _ _))
    _ ≤ (Real.exp (s * ‖X‖) - 1) * ‖V‖ * Real.exp ((1 - s) * ‖X‖) +
          ‖V‖ * (Real.exp ((1 - s) * ‖X‖) - 1) :=
        add_le_add (mul_le_mul (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) h3
          (norm_nonneg _) (mul_nonneg he1 (norm_nonneg _)))
          (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
    _ = (Real.exp ‖X‖ - 1) * ‖V‖ := by
        rw [← hsum]
        ring

/-- **The derivative of `exp` is close to the identity**: `‖expDeriv X - 1‖ ≤ e^{‖X‖} - 1`. -/
theorem norm_expDeriv_sub_one_le (X : A) : ‖expDeriv X - 1‖ ≤ Real.exp ‖X‖ - 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (sub_nonneg.2 (Real.one_le_exp (norm_nonneg X))) fun V ↦ ?_
  have e : (expDeriv X - 1) V = expDeriv X V - V := rfl
  have hint : expDeriv X V - V =
      ∫ s in (0 : ℝ)..1, (exp (s • X) * V * exp ((1 - s) • X) - V) := by
    rw [expDeriv_apply, intervalIntegral.integral_sub
      ((continuous_exp_smul_mul_mul_exp_one_sub_smul X X V).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const, sub_zero,
      one_smul]
  rw [e, hint]
  have h := norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun s ↦ exp (s • X) * V * exp ((1 - s) • X) - V) (C := (Real.exp ‖X‖ - 1) * ‖V‖)
    fun s hs ↦ norm_exp_smul_mul_mul_exp_one_sub_smul_sub_le X V
      (Ioc_subset_Icc_self (by simpa using hs))
  simpa using h

/-- **The derivative of `exp` at `X` has a right inverse of norm at most `(2 - e^{‖X‖})⁻¹`**
for `e^{‖X‖} < 2` (the Neumann series of `1 - expDeriv X`). -/
theorem exists_nonlinearRightInverse_expDeriv {X : A} (hX : Real.exp ‖X‖ < 2) :
    ∃ g : (expDeriv X).NonlinearRightInverse, (g.nnnorm : ℝ) ≤ (2 - Real.exp ‖X‖)⁻¹ := by
  obtain ⟨T, hT⟩ : ∃ T : A →L[ℝ] A, T = 1 - expDeriv X := ⟨_, rfl⟩
  have hTn : ‖T‖ ≤ Real.exp ‖X‖ - 1 := by
    rw [hT, norm_sub_rev]
    exact norm_expDeriv_sub_one_le X
  have hT1 : ‖T‖ < 1 := by linarith
  have hpos : 0 < 1 - ‖T‖ := by linarith
  have hone : ‖(1 : A →L[ℝ] A)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hsum : ‖∑' n : ℕ, T ^ n‖ ≤ (1 - ‖T‖)⁻¹ := by
    have h := tsum_geometric_le_of_norm_lt_one T hT1
    linarith
  have hinv : expDeriv X * ∑' n : ℕ, T ^ n = 1 := by
    have h := mul_neg_geom_series T hT1
    have e : 1 - T = expDeriv X := by rw [hT, sub_sub_cancel]
    rwa [e] at h
  refine ⟨⟨fun y ↦ (∑' n : ℕ, T ^ n) y, ⟨(1 - ‖T‖)⁻¹, (inv_pos.2 hpos).le⟩, fun y ↦ ?_,
    fun y ↦ ?_⟩, ?_⟩
  · calc ‖(∑' n : ℕ, T ^ n) y‖ ≤ ‖∑' n : ℕ, T ^ n‖ * ‖y‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (1 - ‖T‖)⁻¹ * ‖y‖ := mul_le_mul_of_nonneg_right hsum (norm_nonneg _)
  · exact congrArg (fun F : A →L[ℝ] A ↦ F y) hinv
  · change (1 - ‖T‖)⁻¹ ≤ (2 - Real.exp ‖X‖)⁻¹
    exact inv_anti₀ (by linarith) (by linarith)

/-- The Dyson integrands at `(x, y)` and at `(b, b)` differ by at most
`2 e^{2 (‖b‖ + δ)} δ ‖W‖` on `[0, 1]` when `x` and `y` lie within `δ` of `b`. -/
theorem norm_exp_smul_mul_mul_exp_one_sub_smul_sub_le_of_norm_sub_le {b x y : A} {δ : ℝ}
    (hx : ‖x - b‖ ≤ δ) (hy : ‖y - b‖ ≤ δ) (W : A) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖exp (s • x) * W * exp ((1 - s) • y) - exp (s • b) * W * exp ((1 - s) • b)‖ ≤
      2 * Real.exp (2 * (‖b‖ + δ)) * δ * ‖W‖ := by
  let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  have hs1 : 0 ≤ 1 - s := by linarith [hs.2]
  have hs1' : 1 - s ≤ 1 := by linarith [hs.1]
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hx
  set R := ‖b‖ + δ with hR
  have hxR : ‖x‖ ≤ R := by
    calc ‖x‖ = ‖(x - b) + b‖ := by rw [sub_add_cancel]
      _ ≤ ‖x - b‖ + ‖b‖ := norm_add_le _ _
      _ ≤ R := by linarith
  have hyR : ‖y‖ ≤ R := by
    calc ‖y‖ = ‖(y - b) + b‖ := by rw [sub_add_cancel]
      _ ≤ ‖y - b‖ + ‖b‖ := norm_add_le _ _
      _ ≤ R := by linarith
  have hbR : ‖b‖ ≤ R := by linarith
  have hsc : ∀ (t : ℝ) (z : A), 0 ≤ t → t ≤ 1 → ‖z‖ ≤ R → ‖t • z‖ ≤ R := fun t z ht0 ht1 hz ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
    calc t * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right ht1 (norm_nonneg z)
      _ ≤ R := by rw [one_mul]; exact hz
  have hexpR : ∀ z : A, ‖z‖ ≤ R → ‖exp z‖ ≤ Real.exp R := fun z hz ↦
    (norm_exp_le_exp_norm' z).trans (Real.exp_le_exp.2 hz)
  have hlip : ∀ (t : ℝ) (z : A), 0 ≤ t → t ≤ 1 → ‖z - b‖ ≤ δ → ‖z‖ ≤ R →
      ‖exp (t • z) - exp (t • b)‖ ≤ Real.exp R * δ := fun t z ht0 ht1 hzb hz ↦ by
    refine (norm_exp_sub_exp_le (t • b) (t • z)).trans ?_
    have hm : max ‖t • b‖ ‖t • z‖ ≤ R := max_le (hsc t b ht0 ht1 hbR) (hsc t z ht0 ht1 hz)
    have hd : ‖t • z - t • b‖ ≤ δ := by
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
      calc t * ‖z - b‖ ≤ 1 * δ := mul_le_mul ht1 hzb (norm_nonneg _) zero_le_one
        _ = δ := one_mul δ
    exact mul_le_mul (Real.exp_le_exp.2 hm) hd (norm_nonneg _) (Real.exp_pos _).le
  have h1 := hlip s x hs.1 hs.2 hx hxR
  have h2 := hlip (1 - s) y hs1 hs1' hy hyR
  have h3 := hexpR _ (hsc (1 - s) y hs1 hs1' hyR)
  have h4 := hexpR _ (hsc s b hs.1 hs.2 hbR)
  have hER : Real.exp R * Real.exp R = Real.exp (2 * R) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc ‖exp (s • x) * W * exp ((1 - s) • y) - exp (s • b) * W * exp ((1 - s) • b)‖
      = ‖(exp (s • x) - exp (s • b)) * W * exp ((1 - s) • y) +
          exp (s • b) * W * (exp ((1 - s) • y) - exp ((1 - s) • b))‖ := by
        congr 1
        noncomm_ring
    _ ≤ ‖exp (s • x) - exp (s • b)‖ * ‖W‖ * ‖exp ((1 - s) • y)‖ +
          ‖exp (s • b)‖ * ‖W‖ * ‖exp ((1 - s) • y) - exp ((1 - s) • b)‖ :=
        (norm_add_le _ _).trans (add_le_add
          ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)))
          ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))))
    _ ≤ (Real.exp R * δ) * ‖W‖ * Real.exp R + Real.exp R * ‖W‖ * (Real.exp R * δ) :=
        add_le_add
          (mul_le_mul (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) h3 (norm_nonneg _)
            (mul_nonneg (mul_nonneg (Real.exp_pos _).le hδ) (norm_nonneg _)))
          (mul_le_mul (mul_le_mul_of_nonneg_right h4 (norm_nonneg _)) h2 (norm_nonneg _)
            (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)))
    _ = 2 * Real.exp (2 * R) * δ * ‖W‖ := by
        rw [← hER]
        ring

/-- **`exp` is approximated by its derivative at `b`** on the closed ball of radius `δ` about `b`,
with constant `2 e^{2 (‖b‖ + δ)} δ`. -/
theorem approximatesLinearOn_exp_expDeriv (b : A) {δ : ℝ} (hδ : 0 ≤ δ) :
    ApproximatesLinearOn exp (expDeriv b) (closedBall b δ)
      (Real.toNNReal (2 * Real.exp (2 * (‖b‖ + δ)) * δ)) := by
  intro x hx y hy
  rw [Real.coe_toNNReal _ (mul_nonneg (mul_nonneg zero_le_two (Real.exp_pos _).le) hδ)]
  have hx' : ‖x - b‖ ≤ δ := by rwa [mem_closedBall, dist_eq_norm] at hx
  have hy' : ‖y - b‖ ≤ δ := by rwa [mem_closedBall, dist_eq_norm] at hy
  have hint : exp x - exp y - expDeriv b (x - y) = ∫ s in (0 : ℝ)..1,
      (exp (s • x) * (x - y) * exp ((1 - s) • y) -
        exp (s • b) * (x - y) * exp ((1 - s) • b)) := by
    rw [exp_sub_exp_eq_integral, expDeriv_apply, intervalIntegral.integral_sub
      ((continuous_exp_smul_mul_mul_exp_one_sub_smul x y (x - y)).intervalIntegrable _ _)
      ((continuous_exp_smul_mul_mul_exp_one_sub_smul b b (x - y)).intervalIntegrable _ _)]
  rw [hint]
  have h := norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun s ↦ exp (s • x) * (x - y) * exp ((1 - s) • y) -
      exp (s • b) * (x - y) * exp ((1 - s) • b))
    (C := 2 * Real.exp (2 * (‖b‖ + δ)) * δ * ‖x - y‖)
    fun s hs ↦ norm_exp_smul_mul_mul_exp_one_sub_smul_sub_le_of_norm_sub_le hx' hy' (x - y)
      (Ioc_subset_Icc_self (by simpa using hs))
  simpa using h

/-- **A Lipschitz local inverse of `exp`, uniform on the ball of radius `1/2`**: if `‖b‖ ≤ 1/2`
and `‖y - exp b‖ ≤ 1/500`, then `y = exp b'` for some `b'` with `‖b' - b‖ ≤ 5 ‖y - exp b‖`. -/
theorem exists_exp_eq_of_norm_sub_exp_le {b y : A} (hb : ‖b‖ ≤ 1 / 2)
    (hy : ‖y - exp b‖ ≤ 1 / 500) : ∃ b', exp b' = y ∧ ‖b' - b‖ ≤ 5 * ‖y - exp b‖ := by
  have hx0 := Real.exp_pos (1 / 2)
  have hh : Real.exp (1 / 2) < 1.65 := by
    have he1 := Real.exp_one_lt_d9
    have hhalf : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    nlinarith
  have hb2 : Real.exp ‖b‖ ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 hb
  obtain ⟨g, hg⟩ := exists_nonlinearRightInverse_expDeriv (X := b) (by linarith)
  have hgpos : 0 < (g.nnnorm : ℝ) := by
    rcases (NNReal.coe_nonneg g.nnnorm).lt_or_eq with h | h
    · exact h
    · have h1 := g.bound 1
      rw [← h, zero_mul] at h1
      have h3 := g.right_inv 1
      rw [norm_le_zero_iff.1 h1, map_zero] at h3
      have h4 : ‖(1 : A)‖ = 1 := norm_one
      rw [← h3, norm_zero] at h4
      exact absurd h4 zero_ne_one
  have hginv : 2 - Real.exp ‖b‖ ≤ (g.nnnorm : ℝ)⁻¹ :=
    (le_inv_comm₀ hgpos (by linarith)).1 hg
  have hE : Real.exp (2 * (‖b‖ + 1 / 100)) ≤ 4.5 := by
    have h1 : Real.exp (2 * (‖b‖ + 1 / 100)) ≤
        Real.exp (1 / 2) * Real.exp (1 / 2) * Real.exp (1 / 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp (1 / 2) * Real.exp (1 / 2) ≤ 1.65 * 1.65 :=
      mul_le_mul hh.le hh.le hx0.le (by norm_num)
    have h3 : Real.exp (1 / 2) * Real.exp (1 / 2) * Real.exp (1 / 2) ≤ 1.65 * 1.65 * 1.65 :=
      mul_le_mul h2 hh.le hx0.le (by norm_num)
    linarith
  have hc0 : 0 ≤ 2 * Real.exp (2 * (‖b‖ + 1 / 100)) * (1 / 100) :=
    mul_nonneg (mul_nonneg zero_le_two (Real.exp_pos _).le) (by norm_num)
  have hge : 1 / 5 ≤ (g.nnnorm : ℝ)⁻¹ -
      (Real.toNNReal (2 * Real.exp (2 * (‖b‖ + 1 / 100)) * (1 / 100)) : ℝ) := by
    rw [Real.coe_toNNReal _ hc0]
    linarith
  have hS := (approximatesLinearOn_exp_expDeriv b (δ := 1 / 100) (by norm_num))
    |>.surjOn_closedBall_of_nonlinearRightInverse g (ε := 5 * ‖y - exp b‖) (b := b)
      (by positivity) (closedBall_subset_closedBall (by linarith))
  have hmem : y ∈ closedBall (exp b) (((g.nnnorm : ℝ)⁻¹ -
      (Real.toNNReal (2 * Real.exp (2 * (‖b‖ + 1 / 100)) * (1 / 100)) : ℝ)) *
        (5 * ‖y - exp b‖)) := by
    rw [mem_closedBall, dist_eq_norm]
    calc ‖y - exp b‖ = 1 / 5 * (5 * ‖y - exp b‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hge (by positivity)
  obtain ⟨b', hb', hexp⟩ := hS hmem
  refine ⟨b', hexp, ?_⟩
  rwa [mem_closedBall, dist_eq_norm] at hb'

end NormedSpace

/-! ### Axiom guards -/

/-- info:
'NormedSpace.norm_exp_smul_mul_mul_exp_one_sub_smul_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedSpace.norm_exp_smul_mul_mul_exp_one_sub_smul_sub_le

/-- info:
'NormedSpace.norm_expDeriv_sub_one_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedSpace.norm_expDeriv_sub_one_le

/-- info:
'NormedSpace.exists_nonlinearRightInverse_expDeriv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedSpace.exists_nonlinearRightInverse_expDeriv

/-- info:
'NormedSpace.norm_exp_smul_mul_mul_exp_one_sub_smul_sub_le_of_norm_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedSpace.norm_exp_smul_mul_mul_exp_one_sub_smul_sub_le_of_norm_sub_le

/-- info:
'NormedSpace.approximatesLinearOn_exp_expDeriv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedSpace.approximatesLinearOn_exp_expDeriv

/-- info:
'NormedSpace.exists_exp_eq_of_norm_sub_exp_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedSpace.exists_exp_eq_of_norm_sub_exp_le
