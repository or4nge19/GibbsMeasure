/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# The quadratic cutoff

The even `C¹` cutoff `f`: `f = 1` on
`[-1, 1]`, `f = 0` off `(-2, 2)`, `f(t) = 1 - 2(|t| - 1)²` on `1 ≤ |t| ≤ 3/2` and
`f(t) = 2(2 - |t|)²` on `3/2 ≤ |t| ≤ 2`. It is defined through its derivative, the odd tent
function `quadraticCutoffSlope` (`f(u) = 1 + ∫₀ᵘ f'`), which has `|f'| ≤ 2` and is
`4`-Lipschitz.

* `Real.hasDerivAt_quadraticCutoff`: `f' = quadraticCutoffSlope`;
* `Real.abs_quadraticCutoffSlope_le`, `Real.abs_quadraticCutoffSlope_sub_le`: `|f'| ≤ 2`, `f'`
  is `4`-Lipschitz;
* `Real.quadraticCutoff_eq_one`, `Real.quadraticCutoff_eq_zero`, `Real.quadraticCutoff_nonneg`,
  `Real.quadraticCutoff_le_one`: the values;
* `Real.abs_quadraticCutoff_sub_le`: `|f(a) - f(b)| ≤ 2 |a - b|`;
* `Real.abs_quadraticCutoff_sub_sub_le`: the second difference,
  `|f(a + h) - f(a) - (f(b + h) - f(b))| ≤ 4 |h| |a - b|`.

**The samples on a block of `m` sites**, `p_m(r) = f((4 r + 2 - 2 m) / m)`, `r ∈ ℤ`: they vanish off
`0 ≤ r < m`, lie in `[0, 1]`, have first differences `≤ 8 / m` and second differences `≤ 64 / m²`
(`Real.abs_quadraticCutoffSample_sub_le`, `Real.abs_quadraticCutoffSample_sub_sub_le`), and their
sum over the block is at least `m / 4` (`Real.le_sum_quadraticCutoffSample`: at least `m / 4`
sites lie on the plateau `f = 1`).
-/

@[expose] public section

open intervalIntegral Set

namespace Real

/-- **The slope of the quadratic cutoff**: the odd tent function, `2 - 4 |t + 3/2|` on
`[-2, -1]`, `-(2 - 4 |t - 3/2|)` on `[1, 2]`, and `0` elsewhere. -/
noncomputable def quadraticCutoffSlope (t : ℝ) : ℝ :=
  max 0 (2 - 4 * |t + 3 / 2|) - max 0 (2 - 4 * |t - 3 / 2|)

/-- **The quadratic cutoff** `f(u) = 1 + ∫₀ᵘ f'`: `1` on `[-1, 1]`, `0` off `(-2, 2)`,
with `|f'| ≤ 2` and `f'` `4`-Lipschitz. -/
noncomputable def quadraticCutoff (u : ℝ) : ℝ :=
  1 + ∫ t in (0 : ℝ)..u, quadraticCutoffSlope t

theorem continuous_quadraticCutoffSlope : Continuous quadraticCutoffSlope := by
  unfold quadraticCutoffSlope
  fun_prop

theorem intervalIntegrable_quadraticCutoffSlope (a b : ℝ) :
    IntervalIntegrable quadraticCutoffSlope MeasureTheory.volume a b :=
  continuous_quadraticCutoffSlope.intervalIntegrable a b

theorem quadraticCutoffSlope_neg (t : ℝ) :
    quadraticCutoffSlope (-t) = -quadraticCutoffSlope t := by
  have h1 : |-t + 3 / 2| = |t - 3 / 2| := by rw [← abs_neg]; ring_nf
  have h2 : |-t - 3 / 2| = |t + 3 / 2| := by rw [← abs_neg]; ring_nf
  simp only [quadraticCutoffSlope, h1, h2]
  ring

theorem quadraticCutoffSlope_eq_neg_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    quadraticCutoffSlope t = -max 0 (2 - 4 * |t - 3 / 2|) := by
  have : max 0 (2 - 4 * |t + 3 / 2|) = 0 := by
    rw [abs_of_nonneg (by linarith)]
    exact max_eq_left (by linarith)
  rw [quadraticCutoffSlope, this, zero_sub]

theorem quadraticCutoffSlope_nonpos {t : ℝ} (ht : 0 ≤ t) : quadraticCutoffSlope t ≤ 0 := by
  rw [quadraticCutoffSlope_eq_neg_of_nonneg ht, neg_nonpos]
  exact le_max_left _ _

theorem quadraticCutoffSlope_eq_zero_of_abs_le {t : ℝ} (ht : |t| ≤ 1) :
    quadraticCutoffSlope t = 0 := by
  have h := abs_le.1 ht
  have h1 : max 0 (2 - 4 * |t + 3 / 2|) = 0 := by
    rw [abs_of_nonneg (by linarith)]; exact max_eq_left (by linarith)
  have h2 : max 0 (2 - 4 * |t - 3 / 2|) = 0 := by
    rw [abs_of_nonpos (by linarith)]; exact max_eq_left (by linarith)
  rw [quadraticCutoffSlope, h1, h2, sub_zero]

theorem quadraticCutoffSlope_eq_zero_of_two_le {t : ℝ} (ht : 2 ≤ t) :
    quadraticCutoffSlope t = 0 := by
  rw [quadraticCutoffSlope_eq_neg_of_nonneg (by linarith), abs_of_nonneg (by linarith),
    max_eq_left (by linarith), neg_zero]

/-- **`|f'| ≤ 2`.** -/
theorem abs_quadraticCutoffSlope_le (t : ℝ) : |quadraticCutoffSlope t| ≤ 2 := by
  rcases le_total 0 t with ht | ht
  · rw [quadraticCutoffSlope_eq_neg_of_nonneg ht, abs_neg,
      abs_of_nonneg (le_max_left _ _)]
    exact max_le (by norm_num) (by linarith [abs_nonneg (t - 3 / 2)])
  · have := quadraticCutoffSlope_neg (-t)
    rw [neg_neg] at this
    rw [this, abs_neg, quadraticCutoffSlope_eq_neg_of_nonneg (by linarith), abs_neg,
      abs_of_nonneg (le_max_left _ _)]
    exact max_le (by norm_num) (by linarith [abs_nonneg (-t - 3 / 2)])

theorem abs_max_tent_sub_le (c a b : ℝ) :
    |max 0 (2 - 4 * |a - c|) - max 0 (2 - 4 * |b - c|)| ≤ 4 * |a - b| := by
  have h := abs_max_sub_max_le_abs (2 - 4 * |a - c|) (2 - 4 * |b - c|) 0
  rw [max_comm 0 (2 - 4 * |a - c|), max_comm 0 (2 - 4 * |b - c|)]
  have h' : |2 - 4 * |a - c| - (2 - 4 * |b - c|)| ≤ 4 * |a - b| := by
    have e : 2 - 4 * |a - c| - (2 - 4 * |b - c|) = 4 * (|b - c| - |a - c|) := by ring
    rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have := abs_abs_sub_abs_le_abs_sub (b - c) (a - c)
    rw [show b - c - (a - c) = b - a by ring, abs_sub_comm b a] at this
    exact this
  exact h.trans h'

theorem max_tent_nonneg_le (c a : ℝ) {b : ℝ} (hb : max 0 (2 - 4 * |b - c|) = 0) :
    max 0 (2 - 4 * |a - c|) ≤ 4 * |a - b| := by
  have := abs_max_tent_sub_le c a b
  rw [hb, sub_zero, abs_of_nonneg (le_max_left _ _)] at this
  exact this

/-- **`f'` is `4`-Lipschitz.** -/
theorem abs_quadraticCutoffSlope_sub_le (a b : ℝ) :
    |quadraticCutoffSlope a - quadraticCutoffSlope b| ≤ 4 * |a - b| := by
  -- the positive tent vanishes on `[0, ∞)`, the negative one on `(-∞, 0]`
  have hP (t : ℝ) (ht : 0 ≤ t) : max 0 (2 - 4 * |t - -(3 / 2)|) = 0 := by
    rw [sub_neg_eq_add, abs_of_nonneg (by linarith)]; exact max_eq_left (by linarith)
  have hN (t : ℝ) (ht : t ≤ 0) : max 0 (2 - 4 * |t - 3 / 2|) = 0 := by
    rw [abs_of_nonpos (by linarith)]; exact max_eq_left (by linarith)
  have e (t : ℝ) : quadraticCutoffSlope t =
      max 0 (2 - 4 * |t - -(3 / 2)|) - max 0 (2 - 4 * |t - 3 / 2|) := by
    rw [quadraticCutoffSlope, sub_neg_eq_add]
  rw [e, e]
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [hP a ha, hP b hb, show ∀ x y : ℝ, 0 - x - (0 - y) = -(x - y) by intros; ring, abs_neg]
    exact abs_max_tent_sub_le _ _ _
  · -- `b ≤ 0 ≤ a`
    rw [hP a ha, hN b hb, zero_sub, sub_zero]
    have h1 := max_tent_nonneg_le (3 / 2) a (hN 0 le_rfl)
    have h2 := max_tent_nonneg_le (-(3 / 2)) b (hP 0 le_rfl)
    rw [sub_zero] at h1 h2
    rw [abs_le]
    constructor <;>
      nlinarith [le_max_left 0 (2 - 4 * |a - 3 / 2|), le_max_left 0 (2 - 4 * |b - -(3 / 2)|),
        abs_of_nonneg ha, abs_of_nonpos hb, abs_of_nonneg (by linarith : 0 ≤ a - b)]
  · -- `a ≤ 0 ≤ b`
    rw [hN a ha, hP b hb, sub_zero, zero_sub]
    have h1 := max_tent_nonneg_le (-(3 / 2)) a (hP 0 le_rfl)
    have h2 := max_tent_nonneg_le (3 / 2) b (hN 0 le_rfl)
    rw [sub_zero] at h1 h2
    rw [abs_le]
    constructor <;>
      nlinarith [le_max_left 0 (2 - 4 * |a - -(3 / 2)|), le_max_left 0 (2 - 4 * |b - 3 / 2|),
        abs_of_nonpos ha, abs_of_nonneg hb, abs_of_nonpos (by linarith : a - b ≤ 0)]
  · rw [hN a ha, hN b hb, sub_zero, sub_zero]
    exact abs_max_tent_sub_le _ _ _

/-- **The derivative of the cutoff is its slope.** -/
theorem hasDerivAt_quadraticCutoff (u : ℝ) :
    HasDerivAt quadraticCutoff (quadraticCutoffSlope u) u := by
  have h := integral_hasDerivAt_right (intervalIntegrable_quadraticCutoffSlope 0 u)
    (continuous_quadraticCutoffSlope.stronglyMeasurableAtFilter _ _)
    continuous_quadraticCutoffSlope.continuousAt
  exact h.const_add 1

theorem quadraticCutoff_sub (a b : ℝ) :
    quadraticCutoff a - quadraticCutoff b = ∫ t in b..a, quadraticCutoffSlope t := by
  rw [quadraticCutoff, quadraticCutoff, add_sub_add_left_eq_sub,
    integral_interval_sub_left (intervalIntegrable_quadraticCutoffSlope 0 a)
      (intervalIntegrable_quadraticCutoffSlope 0 b)]

/-- **The cutoff is `2`-Lipschitz.** -/
theorem abs_quadraticCutoff_sub_le (a b : ℝ) :
    |quadraticCutoff a - quadraticCutoff b| ≤ 2 * |a - b| := by
  rw [quadraticCutoff_sub, ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le_const fun t _ ↦ by
    rw [Real.norm_eq_abs]; exact abs_quadraticCutoffSlope_le t

/-- **The second difference of the cutoff**: `f'` being `4`-Lipschitz,
`|f(a + h) - f(a) - (f(b + h) - f(b))| ≤ 4 |h| |a - b|`. -/
theorem abs_quadraticCutoff_sub_sub_le (a b h : ℝ) :
    |quadraticCutoff (a + h) - quadraticCutoff a - (quadraticCutoff (b + h) - quadraticCutoff b)|
      ≤ 4 * |h| * |a - b| := by
  have e (c : ℝ) : quadraticCutoff (c + h) - quadraticCutoff c =
      ∫ x in (0 : ℝ)..h, quadraticCutoffSlope (x + c) := by
    rw [quadraticCutoff_sub, integral_comp_add_right, zero_add, add_comm h c]
  have hi (c : ℝ) : IntervalIntegrable (fun x ↦ quadraticCutoffSlope (x + c))
      MeasureTheory.volume 0 h :=
    (continuous_quadraticCutoffSlope.comp (continuous_id.add continuous_const)).intervalIntegrable
      _ _
  rw [e, e, ← integral_sub (hi a) (hi b), ← Real.norm_eq_abs]
  have := norm_integral_le_of_norm_le_const (a := 0) (b := h) (C := 4 * |a - b|)
    (f := fun x ↦ quadraticCutoffSlope (x + a) - quadraticCutoffSlope (x + b)) fun x _ ↦ by
      rw [Real.norm_eq_abs]
      have := abs_quadraticCutoffSlope_sub_le (x + a) (x + b)
      rwa [show x + a - (x + b) = a - b by ring] at this
  rw [sub_zero] at this
  refine this.trans (le_of_eq ?_)
  ring

/-- **The cutoff is even.** -/
theorem quadraticCutoff_neg (u : ℝ) : quadraticCutoff (-u) = quadraticCutoff u := by
  have h : ∫ t in (0 : ℝ)..-u, quadraticCutoffSlope t =
      ∫ t in (0 : ℝ)..u, quadraticCutoffSlope t := by
    have h1 := integral_comp_neg (a := 0) (b := u) quadraticCutoffSlope
    simp only [neg_zero, quadraticCutoffSlope_neg, intervalIntegral.integral_neg] at h1
    rw [integral_symm, ← h1, neg_neg]
  rw [quadraticCutoff, quadraticCutoff, h]

theorem quadraticCutoff_abs (u : ℝ) : quadraticCutoff |u| = quadraticCutoff u := by
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu]
  · rw [abs_of_nonpos hu, quadraticCutoff_neg]

theorem integral_quadraticCutoffSlope_of_abs_le {u : ℝ} (hu : |u| ≤ 1) :
    ∫ t in (0 : ℝ)..u, quadraticCutoffSlope t = 0 := by
  have h : ∀ t ∈ uIcc (0 : ℝ) u, quadraticCutoffSlope t = 0 := fun t ht ↦ by
    refine quadraticCutoffSlope_eq_zero_of_abs_le ?_
    rcases le_total 0 u with h0 | h0
    · rw [uIcc_of_le h0] at ht
      rw [abs_of_nonneg ht.1]
      exact ht.2.trans (le_abs_self u |>.trans hu)
    · rw [uIcc_of_ge h0] at ht
      rw [abs_of_nonpos ht.2]
      have := neg_abs_le u
      linarith [ht.1]
  rw [integral_congr h, integral_zero]

/-- **`f = 1` on `[-1, 1]`.** -/
theorem quadraticCutoff_eq_one {u : ℝ} (hu : |u| ≤ 1) : quadraticCutoff u = 1 := by
  rw [quadraticCutoff, integral_quadraticCutoffSlope_of_abs_le hu, add_zero]

theorem integral_quadraticCutoffSlope_zero_two :
    ∫ t in (0 : ℝ)..2, quadraticCutoffSlope t = -1 := by
  have i (a b : ℝ) := intervalIntegrable_quadraticCutoffSlope a b
  rw [← integral_add_adjacent_intervals (i 0 1) (i 1 2),
    ← integral_add_adjacent_intervals (i 1 (3 / 2)) (i (3 / 2) 2),
    integral_quadraticCutoffSlope_of_abs_le (by norm_num)]
  have h1 : ∀ t ∈ uIcc (1 : ℝ) (3 / 2), quadraticCutoffSlope t = -(4 * t - 4) := fun t ht ↦ by
    rw [uIcc_of_le (by norm_num)] at ht
    rw [quadraticCutoffSlope_eq_neg_of_nonneg (by linarith [ht.1]),
      abs_of_nonpos (by linarith [ht.2]), max_eq_right (by linarith [ht.1])]
    ring
  have h2 : ∀ t ∈ uIcc (3 / 2 : ℝ) 2, quadraticCutoffSlope t = -(8 - 4 * t) := fun t ht ↦ by
    rw [uIcc_of_le (by norm_num)] at ht
    rw [quadraticCutoffSlope_eq_neg_of_nonneg (by linarith [ht.1]),
      abs_of_nonneg (by linarith [ht.1]), max_eq_right (by linarith [ht.2])]
    ring
  have hc : Continuous fun x : ℝ ↦ 4 * x := by fun_prop
  have k1 : ∫ x in (1 : ℝ)..3 / 2, (4 * x - 4) = 1 / 2 := by
    rw [integral_sub (hc.intervalIntegrable _ _) intervalIntegrable_const, integral_const_mul,
      integral_id, integral_const, smul_eq_mul]
    norm_num
  have k2 : ∫ x in (3 / 2 : ℝ)..2, (8 - 4 * x) = 1 / 2 := by
    rw [integral_sub intervalIntegrable_const (hc.intervalIntegrable _ _), integral_const_mul,
      integral_id, integral_const, smul_eq_mul]
    norm_num
  rw [integral_congr h1, integral_congr h2, intervalIntegral.integral_neg,
    intervalIntegral.integral_neg, k1, k2]
  norm_num

theorem quadraticCutoff_two : quadraticCutoff 2 = 0 := by
  rw [quadraticCutoff, integral_quadraticCutoffSlope_zero_two]
  norm_num

/-- **`f = 0` off `(-2, 2)`.** -/
theorem quadraticCutoff_eq_zero {u : ℝ} (hu : 2 ≤ |u|) : quadraticCutoff u = 0 := by
  rw [← quadraticCutoff_abs]
  have h : ∫ t in (2 : ℝ)..|u|, quadraticCutoffSlope t = 0 := by
    rw [integral_congr (g := fun _ ↦ 0) fun t ht ↦ ?_, integral_zero]
    rw [uIcc_of_le hu] at ht
    exact quadraticCutoffSlope_eq_zero_of_two_le ht.1
  have := quadraticCutoff_sub |u| 2
  rw [h, quadraticCutoff_two, sub_zero] at this
  exact this

theorem quadraticCutoff_nonneg (u : ℝ) : 0 ≤ quadraticCutoff u := by
  rw [← quadraticCutoff_abs]
  set v := |u| with hv
  have hv0 : 0 ≤ v := abs_nonneg u
  rcases le_total 2 v with h2 | h2
  · rw [quadraticCutoff_eq_zero (by rwa [abs_of_nonneg hv0])]
  · have h := quadraticCutoff_sub 2 v
    rw [quadraticCutoff_two, zero_sub] at h
    have hneg := integral_nonneg (μ := MeasureTheory.volume) h2
      (f := fun t ↦ -quadraticCutoffSlope t) fun t ht ↦
        neg_nonneg.2 (quadraticCutoffSlope_nonpos (hv0.trans ht.1))
    rw [intervalIntegral.integral_neg] at hneg
    linarith

theorem quadraticCutoff_le_one (u : ℝ) : quadraticCutoff u ≤ 1 := by
  rw [← quadraticCutoff_abs, quadraticCutoff]
  have := integral_nonneg (μ := MeasureTheory.volume) (abs_nonneg u)
    (f := fun t ↦ -quadraticCutoffSlope t) fun t ht ↦
      neg_nonneg.2 (quadraticCutoffSlope_nonpos ht.1)
  rw [intervalIntegral.integral_neg] at this
  linarith

/-! ### The samples on a block of sites -/

/-- **The samples of the cutoff on a block of `m` sites**: `p_m(r) = f((4 r + 2 - 2 m) / m)`. -/
noncomputable def quadraticCutoffSample (m : ℕ) (r : ℤ) : ℝ :=
  quadraticCutoff ((4 * r + 2 - 2 * m) / m)

theorem quadraticCutoffSample_nonneg (m : ℕ) (r : ℤ) : 0 ≤ quadraticCutoffSample m r :=
  quadraticCutoff_nonneg _

theorem quadraticCutoffSample_le_one (m : ℕ) (r : ℤ) : quadraticCutoffSample m r ≤ 1 :=
  quadraticCutoff_le_one _

/-- **The samples vanish off the block** `0 ≤ r < m`. -/
theorem quadraticCutoffSample_eq_zero {m : ℕ} (hm : 0 < m) {r : ℤ} (hr : r < 0 ∨ m ≤ r) :
    quadraticCutoffSample m r = 0 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine quadraticCutoff_eq_zero ?_
  rw [abs_div, abs_of_pos hm', le_div_iff₀ hm']
  rcases hr with hr | hr
  · have : (r : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hr
    rw [abs_of_neg (by linarith)]
    linarith
  · have : (m : ℝ) ≤ r := by exact_mod_cast hr
    rw [abs_of_pos (by linarith)]
    linarith

/-- **The first differences of the samples** are at most `8 / m`. -/
theorem abs_quadraticCutoffSample_sub_le {m : ℕ} (hm : 0 < m) (r : ℤ) :
    |quadraticCutoffSample m (r + 1) - quadraticCutoffSample m r| ≤ 8 / m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine (abs_quadraticCutoff_sub_le _ _).trans (le_of_eq ?_)
  push_cast
  rw [show (4 * ((r : ℝ) + 1) + 2 - 2 * m) / m - (4 * r + 2 - 2 * m) / m = 4 / m by
    field_simp; ring, abs_of_pos (by positivity)]
  ring

/-- **The second differences of the samples** are at most `64 / m²`. -/
theorem abs_quadraticCutoffSample_sub_sub_le {m : ℕ} (hm : 0 < m) (r : ℤ) :
    |quadraticCutoffSample m (r + 1) - 2 * quadraticCutoffSample m r +
      quadraticCutoffSample m (r - 1)| ≤ 64 / (m : ℝ) ^ 2 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h := abs_quadraticCutoff_sub_sub_le ((4 * r + 2 - 2 * m) / m)
    ((4 * (r - 1 : ℤ) + 2 - 2 * m) / m) (4 / m)
  have e1 : (4 * r + 2 - 2 * m) / m + 4 / m = (4 * ((r + 1 : ℤ) : ℝ) + 2 - 2 * m) / m := by
    push_cast; field_simp; ring
  have e2 : (4 * ((r - 1 : ℤ) : ℝ) + 2 - 2 * m) / m + 4 / m = (4 * (r : ℝ) + 2 - 2 * m) / m := by
    push_cast; field_simp; ring
  have e3 : (4 * (r : ℝ) + 2 - 2 * m) / m - (4 * ((r - 1 : ℤ) : ℝ) + 2 - 2 * m) / m = 4 / m := by
    push_cast; field_simp; ring
  rw [e1, e2, e3, abs_of_pos (by positivity : (0 : ℝ) < 4 / m)] at h
  unfold quadraticCutoffSample
  refine (le_of_eq (congrArg abs (by ring))).trans (h.trans (le_of_eq ?_))
  field_simp
  ring

/-- **The sum of the samples over the block is at least `m / 4`**: the sites
`(m + 1) / 4 ≤ r ≤ (3 m - 2) / 4` lie on the plateau `|u| ≤ 1`, where `f = 1`. -/
theorem le_sum_quadraticCutoffSample {m : ℕ} (hm : 0 < m) :
    (m : ℝ) / 4 ≤ ∑ r ∈ Finset.range m, quadraticCutoffSample m r := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set lo := (m + 1) / 4
  set hi := (3 * m - 2) / 4
  have hsub : Finset.Icc lo hi ⊆ Finset.range m := fun r hr ↦ by
    rw [Finset.mem_Icc] at hr
    rw [Finset.mem_range]
    omega
  have hone : ∀ r ∈ Finset.Icc lo hi, quadraticCutoffSample m r = 1 := fun r hr ↦ by
    rw [Finset.mem_Icc] at hr
    refine quadraticCutoff_eq_one ?_
    have h1 : (m : ℝ) ≤ 4 * r + 2 := by exact_mod_cast (by omega : m ≤ 4 * r + 2)
    have h2 : (4 * r + 2 : ℝ) ≤ 3 * m := by exact_mod_cast (by omega : 4 * r + 2 ≤ 3 * m)
    rw [abs_div, abs_of_pos hm', div_le_one hm', abs_le]
    push_cast
    constructor <;> linarith
  have hcard : (m : ℝ) ≤ 4 * ((Finset.Icc lo hi).card : ℝ) := by
    rw [Nat.card_Icc]
    exact_mod_cast (by omega : m ≤ 4 * (hi + 1 - lo))
  calc (m : ℝ) / 4 ≤ ((Finset.Icc lo hi).card : ℝ) := by linarith
    _ = ∑ r ∈ Finset.Icc lo hi, quadraticCutoffSample m r := by
        rw [Finset.sum_congr rfl hone, Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ ↦
        quadraticCutoffSample_nonneg m r

end Real
