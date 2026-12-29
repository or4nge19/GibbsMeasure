/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Topology.MetricSpace.Contracting.LipschitzOnClosedBall
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.UniformSpace.Real
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum.Abs

/-!
# The zero of a real function with nearly constant difference quotients

On a closed interval `[c - r, c + r]`, let `G : ℝ → ℝ` have difference quotients within the
factor `1 ± q` of a slope `a > 0`, `0 ≤ q < 1`, and let its value at the centre be small,
`|G c| / a ≤ (1 - q) r`. Then the map `T t = t - G t / a` (the iteration with the fixed slope
`a`) is a `q`-contraction of the interval whose fixed points are the zeros of `G`, so `G` has
exactly one zero `t₀` in the interval, and the iterates of `T` from `c` satisfy
`|T^[n] c - t₀| ≤ q ^ n / (1 - q) * (|G c| / a)`.

The interval is the closed ball `closedBall c r` (`Real.closedBall_eq_Icc`), and the fixed point
statement is the contraction of a closed ball of a complete metric space,
`LipschitzOnWith.exists_unique_isFixedPt_mem_closedBall` (Banach's fixed point theorem, S. Banach,
Fund. Math. 3 (1922), 133–181), read on the real line, where `|T c - c| = |G c| / a`.

* `exists_unique_isFixedPt_mem_Icc_of_abs_sub_le`: a map that is `q`-Lipschitz on
  `[c - r, c + r]`, `0 ≤ q < 1`, with `|T c - c| ≤ (1 - q) r`, has exactly one fixed point `t₀`
  there; its iterates from `c` stay in the interval and
  `|T^[n] c - t₀| ≤ q ^ n / (1 - q) * |T c - c|`.
* `exists_unique_zero_mem_Icc_of_abs_sub_sub_mul_le`: the zero of `G` under
  `|G t - G t' - a (t - t')| ≤ q a |t - t'|` on the interval.
* `exists_unique_zero_mem_Icc_of_sub_eq_mul_one_add`: the same under
  `G t - G t' = a (t - t') (1 + θ)` with `|θ| ≤ q` for distinct `t, t'` of the interval, which
  implies the previous hypothesis.

The hypothesis `0 ≤ q` is kept as stated (a contraction constant is nonnegative in Mathlib). No
continuity of `G` is assumed: it follows from the hypothesis on the difference quotients.
-/

@[expose] public section

open Set

/-- **A contraction of a closed real interval, with the a priori estimate**: if `T` is
`q`-Lipschitz on `[c - r, c + r]`, `0 ≤ q < 1`, and `|T c - c| ≤ (1 - q) r`, then `T` has exactly
one fixed point `t₀` in the interval, the iterates of `T` from `c` stay in the interval, and
`|T^[n] c - t₀| ≤ q ^ n / (1 - q) * |T c - c|`. -/
theorem exists_unique_isFixedPt_mem_Icc_of_abs_sub_le {T : ℝ → ℝ} {q c r : ℝ} (hq0 : 0 ≤ q)
    (hq : q < 1)
    (hT : ∀ t ∈ Icc (c - r) (c + r), ∀ t' ∈ Icc (c - r) (c + r), |T t - T t'| ≤ q * |t - t'|)
    (hc : |T c - c| ≤ (1 - q) * r) :
    ∃ t₀ ∈ Icc (c - r) (c + r), T t₀ = t₀ ∧ (∀ t ∈ Icc (c - r) (c + r), T t = t → t = t₀) ∧
      ∀ n : ℕ, T^[n] c ∈ Icc (c - r) (c + r) ∧
        |T^[n] c - t₀| ≤ q ^ n / (1 - q) * |T c - c| := by
  have hball : Metric.closedBall c r = Icc (c - r) (c + r) := Real.closedBall_eq_Icc
  have hlip : LipschitzOnWith ⟨q, hq0⟩ T (Metric.closedBall c r) := by
    rw [hball]
    refine LipschitzOnWith.of_dist_le_mul fun t ht t' ht' ↦ ?_
    rw [Real.dist_eq, Real.dist_eq]
    exact hT t ht t' ht'
  have hK : (⟨q, hq0⟩ : NNReal) < 1 := hq
  have hcb : dist (T c) c ≤ (1 - ((⟨q, hq0⟩ : NNReal) : ℝ)) * r := by
    rw [Real.dist_eq]
    exact hc
  obtain ⟨t₀, ht₀, hfix, huniq, hiter⟩ := hlip.exists_unique_isFixedPt_mem_closedBall hK hcb
  rw [hball] at ht₀ huniq hiter
  refine ⟨t₀, ht₀, hfix, huniq, fun n ↦ ⟨(hiter n).1, ?_⟩⟩
  have h := (hiter n).2.2
  rw [Real.dist_eq, Real.dist_eq] at h
  exact h

/-- **The zero of a function with nearly constant difference quotients**: if `a > 0`,
`0 ≤ q < 1`, `|G t - G t' - a (t - t')| ≤ q a |t - t'|` for `t, t'` in `[c - r, c + r]`, and
`|G c| / a ≤ (1 - q) r`, then `G` has exactly one zero `t₀` in the interval, the iterates of
`T t = t - G t / a` from `c` stay in the interval, and
`|T^[n] c - t₀| ≤ q ^ n / (1 - q) * (|G c| / a)`. -/
theorem exists_unique_zero_mem_Icc_of_abs_sub_sub_mul_le {G : ℝ → ℝ} {a q c r : ℝ}
    (ha : 0 < a) (hq0 : 0 ≤ q) (hq : q < 1)
    (hG : ∀ t ∈ Icc (c - r) (c + r), ∀ t' ∈ Icc (c - r) (c + r),
      |G t - G t' - a * (t - t')| ≤ q * a * |t - t'|)
    (hc : |G c| / a ≤ (1 - q) * r) :
    ∃ t₀ ∈ Icc (c - r) (c + r), G t₀ = 0 ∧ (∀ t ∈ Icc (c - r) (c + r), G t = 0 → t = t₀) ∧
      ∀ n : ℕ, (fun t ↦ t - G t / a)^[n] c ∈ Icc (c - r) (c + r) ∧
        |(fun t ↦ t - G t / a)^[n] c - t₀| ≤ q ^ n / (1 - q) * (|G c| / a) := by
  have hfix : ∀ t, t - G t / a = t ↔ G t = 0 := fun t ↦ by
    rw [sub_eq_self, div_eq_zero_iff, or_iff_left ha.ne']
  have hTc : |(c - G c / a) - c| = |G c| / a := by
    rw [sub_sub_cancel_left, abs_neg, abs_div, abs_of_pos ha]
  have hlip : ∀ t ∈ Icc (c - r) (c + r), ∀ t' ∈ Icc (c - r) (c + r),
      |(t - G t / a) - (t' - G t' / a)| ≤ q * |t - t'| := by
    intro t ht t' ht'
    have e : ((t - G t / a) - (t' - G t' / a)) * a = -(G t - G t' - a * (t - t')) := by
      linear_combination (G t' - G t) * mul_inv_cancel₀ ha.ne'
    have h1 : |(t - G t / a) - (t' - G t' / a)| * a = |G t - G t' - a * (t - t')| := by
      rw [← abs_neg (G t - G t' - a * (t - t')), ← e, abs_mul, abs_of_pos ha]
    refine le_of_mul_le_mul_right ?_ ha
    rw [h1]
    exact (hG t ht t' ht').trans_eq (by ring)
  obtain ⟨t₀, ht₀, hT₀, huniq, hiter⟩ := exists_unique_isFixedPt_mem_Icc_of_abs_sub_le
    (T := fun t ↦ t - G t / a) hq0 hq hlip (hTc.trans_le hc)
  refine ⟨t₀, ht₀, (hfix t₀).1 hT₀, fun t ht hGt ↦ huniq t ht ((hfix t).2 hGt), fun n ↦ ?_⟩
  exact ⟨(hiter n).1, (hiter n).2.trans_eq (congrArg (q ^ n / (1 - q) * ·) hTc)⟩

/-- **The zero of a function with nearly constant difference quotients, multiplicative form**:
if `a > 0`, `0 ≤ q < 1`, for distinct `t, t'` in `[c - r, c + r]`
`G t - G t' = a (t - t') (1 + θ)` with some `|θ| ≤ q`, and `|G c| / a ≤ (1 - q) r`, then `G` has
exactly one zero `t₀` in the interval, the iterates of `T t = t - G t / a` from `c` stay in the
interval, and `|T^[n] c - t₀| ≤ q ^ n / (1 - q) * (|G c| / a)`. -/
theorem exists_unique_zero_mem_Icc_of_sub_eq_mul_one_add {G : ℝ → ℝ} {a q c r : ℝ}
    (ha : 0 < a) (hq0 : 0 ≤ q) (hq : q < 1)
    (hG : ∀ t ∈ Icc (c - r) (c + r), ∀ t' ∈ Icc (c - r) (c + r), t ≠ t' →
      ∃ θ, |θ| ≤ q ∧ G t - G t' = a * (t - t') * (1 + θ))
    (hc : |G c| / a ≤ (1 - q) * r) :
    ∃ t₀ ∈ Icc (c - r) (c + r), G t₀ = 0 ∧ (∀ t ∈ Icc (c - r) (c + r), G t = 0 → t = t₀) ∧
      ∀ n : ℕ, (fun t ↦ t - G t / a)^[n] c ∈ Icc (c - r) (c + r) ∧
        |(fun t ↦ t - G t / a)^[n] c - t₀| ≤ q ^ n / (1 - q) * (|G c| / a) := by
  refine exists_unique_zero_mem_Icc_of_abs_sub_sub_mul_le ha hq0 hq (fun t ht t' ht' ↦ ?_) hc
  by_cases htt : t = t'
  · subst htt
    simp
  · obtain ⟨θ, hθ, h⟩ := hG t ht t' ht' htt
    rw [h, show a * (t - t') * (1 + θ) - a * (t - t') = a * (t - t') * θ by ring, abs_mul,
      abs_mul, abs_of_pos ha]
    calc a * |t - t'| * |θ| ≤ a * |t - t'| * q :=
          mul_le_mul_of_nonneg_left hθ (mul_nonneg ha.le (abs_nonneg _))
      _ = q * a * |t - t'| := by ring

/-- A non-linear instance: `G t = t + t ^ 2 / 10 + 1 / 2` on `[-1, 1]`, slope `1`, `q = 1 / 5`
(`θ = (t + t') / 10`), centre `0`. Its zero in `[-1, 1]` is unique and the iterates of
`t ↦ t - G t` from `0` approach it within `(1 / 5) ^ n / (1 - 1 / 5) * (1 / 2)`. -/
example : ∃ t₀ ∈ Icc (-1 : ℝ) 1, t₀ + t₀ ^ 2 / 10 + 1 / 2 = 0 ∧
    (∀ t ∈ Icc (-1 : ℝ) 1, t + t ^ 2 / 10 + 1 / 2 = 0 → t = t₀) ∧
    ∀ n : ℕ, |(fun t : ℝ ↦ t - (t + t ^ 2 / 10 + 1 / 2) / 1)^[n] 0 - t₀| ≤
      (1 / 5 : ℝ) ^ n / (1 - 1 / 5) * (1 / 2) := by
  have hG : ∀ t ∈ Icc ((0 : ℝ) - 1) (0 + 1), ∀ t' ∈ Icc ((0 : ℝ) - 1) (0 + 1), t ≠ t' →
      ∃ θ, |θ| ≤ 1 / 5 ∧
        t + t ^ 2 / 10 + 1 / 2 - (t' + t' ^ 2 / 10 + 1 / 2) = 1 * (t - t') * (1 + θ) := by
    intro t ht t' ht' _
    refine ⟨(t + t') / 10, abs_le.2 ⟨?_, ?_⟩, by ring⟩
    · linarith [ht.1, ht'.1]
    · linarith [ht.2, ht'.2]
  have hc : |(0 : ℝ) + 0 ^ 2 / 10 + 1 / 2| / 1 ≤ (1 - 1 / 5) * 1 := by norm_num
  obtain ⟨t₀, ht₀, hz, hu, hn⟩ := exists_unique_zero_mem_Icc_of_sub_eq_mul_one_add
    (G := fun t : ℝ ↦ t + t ^ 2 / 10 + 1 / 2) (a := 1) (q := 1 / 5) (c := 0) (r := 1)
    one_pos (by norm_num) (by norm_num) hG hc
  have hI : Icc ((0 : ℝ) - 1) (0 + 1) = Icc (-1) 1 := by norm_num
  rw [hI] at ht₀ hu
  refine ⟨t₀, ht₀, hz, hu, fun n ↦ (hn n).2.trans_eq ?_⟩
  congr 1
  norm_num

/-- info:
'exists_unique_isFixedPt_mem_Icc_of_abs_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_unique_isFixedPt_mem_Icc_of_abs_sub_le

/-- info:
'exists_unique_zero_mem_Icc_of_abs_sub_sub_mul_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_unique_zero_mem_Icc_of_abs_sub_sub_mul_le

/-- info:
'exists_unique_zero_mem_Icc_of_sub_eq_mul_one_add'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_unique_zero_mem_Icc_of_sub_eq_mul_one_add
