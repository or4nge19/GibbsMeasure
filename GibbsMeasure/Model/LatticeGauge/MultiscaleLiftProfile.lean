/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# The one-dimensional profiles of the line-sum lift

The profiles of the lift of the coarse data of the line sums `Q_j` to `1`-forms (research note
rs17 §14.1, (14.1)–(14.2)), on the positions `0, …, m - 1` of a block of side `m`:

* **the normal profile** `f_m` (`liftNormalProfile`, a Lipschitz variant of rs17 (14.1)): for
  `m ≥ 3` the cubic `k (m - k) (60 m k - 24 (m² + 1)) / ((m² - 1)(m² - 4))`, `k = s + 1`, on
  `s ≤ m - 1`; for `m ≤ 2` the single value `m` at `s = m - 1`. Its moments against the
  multiplicities of the line sums of the two rows reading a block are exact:
  `∑ (s + 1) f(s) = m²` (`sum_succ_mul_liftNormalProfile`) and
  `∑ (m - 1 - s) f(s) = 0` (`sum_sub_mul_liftNormalProfile`), with `∑ f = m`
  (`sum_liftNormalProfile`), `|f| ≤ 6` (`abs_liftNormalProfile_le`) and `∑ f² ≤ 36 m`
  (`sum_liftNormalProfile_sq_le`). For `m ≥ 3` it vanishes at `s = m - 1`
  (`liftNormalProfile_eq_zero_of_three_le`), so its bonds lie inside the block. Its differences
  along the bond, the ends included, are at most `73 / m` (`abs_liftNormalProfile_succ_sub_le`,
  `abs_liftNormalProfile_zero_le`); the affine profile of rs17 (14.1) jumps by `≈ 2` and `≈ 4` at
  the ends, which makes the divergence of the lift `O(m^{(d-1)/2})` instead of `O(m^{(d-2)/2})`.
* **the transverse profile** `g_m` (`liftTentProfile`): the tent `min (t + 1, m - t)`
  (`liftTentWeight`) normalised to `∑ g = m` (`sum_liftTentProfile`); `0 ≤ g ≤ 4`
  (`liftTentProfile_le_four`, from `m² ≤ 4 ∑ min (t + 1, m - t)`,
  `sq_le_four_mul_sum_liftTentWeight`), `∑ g² ≤ 16 m` (`sum_liftTentProfile_sq_le`), the
  differences of the zero extension at most `4 / m` (`abs_liftTentProfile_succ_sub_le`,
  `liftTentProfile_zero_le`), hence `g(0)² + ∑ (g(t+1) - g(t))² ≤ 32 / m`
  (`sum_liftTentProfile_sub_sq_le`).
* **the multiplicities of the line sums on one axis**: a row of side `m` reads position `s` of its
  start block `s + 1` times and position `s` of the block before `m - 1 - s` times
  (`sum_range_sum_range_add_eq`, `sum_range_sum_range_ite_le_add_eq`). On the cycle `ℤ/n`, `m ∣ n`,
  at an offset `δ` that is a multiple of `m`, the normal sums of the start profile and of the end
  profile `f_m(2m - 2 - s)` (`liftEndProfile`, `2m ≤ n`) are `m²` at `δ = 0` and `0` otherwise
  (`sum_sum_liftNormalProfile_mod`, `sum_sum_liftEndProfile_mod`), and the transverse sums are `m`
  at `δ = 0` and `0` otherwise (`sum_liftTentProfile_mod`): the moments (14.4) on one axis.
-/

@[expose] public section

open Finset

namespace LatticeGauge.Multiscale

/-! ### The normal profile -/

/-- **The normal profile of the line-sum lift** (a Lipschitz variant of rs17 (14.1), with the same
two moments): on a block of side `m ≥ 3`, with `k = s + 1`,
`f_m(s) = k (m - k) (60 m k - 24 (m² + 1)) / ((m² - 1) (m² - 4))` for `s ≤ m - 2` and `0`
beyond; for `m ≤ 2` the single value `m` at `s = m - 1`. Its differences along the bond, the
ends included, are `O(1/m)` (`abs_liftNormalProfile_succ_sub_le`), which the affine profile of
rs17 (14.1) (jumps of size `≈ 2` and `≈ 4` at the ends) does not have. -/
noncomputable def liftNormalProfile (m s : ℕ) : ℝ :=
  if 3 ≤ m then
    if s + 2 ≤ m then
      ((s : ℝ) + 1) * ((m : ℝ) - 1 - s) * (60 * m * ((s : ℝ) + 1) - 24 * ((m : ℝ) ^ 2 + 1)) /
        (((m : ℝ) ^ 2 - 1) * ((m : ℝ) ^ 2 - 4))
    else 0
  else if s + 1 = m then (m : ℝ) else 0

/-- The profile vanishes beyond the block. -/
theorem liftNormalProfile_eq_zero {m s : ℕ} (hs : m ≤ s) : liftNormalProfile m s = 0 := by
  unfold liftNormalProfile
  split_ifs <;> first | rfl | omega

/-- **For `m ≥ 3` the profile vanishes at the last position**: its bonds lie inside the block. -/
theorem liftNormalProfile_eq_zero_of_three_le {m s : ℕ} (hm : 3 ≤ m) (hs : m ≤ s + 1) :
    liftNormalProfile m s = 0 := by
  unfold liftNormalProfile
  split_ifs <;> first | rfl | omega

/-- **The profile for `m ≥ 3` as a cubic** on all of `0, …, m - 1`:
`f_m(s) = k (m - k) (60 m k - 24 (m² + 1)) / ((m² - 1) (m² - 4))`, `k = s + 1` (the value `0`
at `s = m - 1` is the factor `m - k`). -/
theorem liftNormalProfile_of_three_le {m s : ℕ} (hm : 3 ≤ m) (hs : s < m) :
    liftNormalProfile m s =
      ((s : ℝ) + 1) * ((m : ℝ) - ((s : ℝ) + 1)) *
        (60 * m * ((s : ℝ) + 1) - 24 * ((m : ℝ) ^ 2 + 1)) /
          (((m : ℝ) ^ 2 - 1) * ((m : ℝ) ^ 2 - 4)) := by
  by_cases h : s + 2 ≤ m
  · simp only [liftNormalProfile, hm, h, ↓reduceIte]
    ring
  · have hs' : (m : ℝ) = s + 1 := by exact_mod_cast (by omega : m = s + 1)
    rw [liftNormalProfile_eq_zero_of_three_le hm (by omega), hs']
    ring

/-- The two closed sums of the cubic of the profile on `0, …, N - 1`, at a free side `M`. -/
theorem sum_range_liftNormalCubic (N : ℕ) (M : ℝ) :
    ∑ s ∈ range N, ((s : ℝ) + 1) * (M - ((s : ℝ) + 1)) *
        (60 * M * ((s : ℝ) + 1) - 24 * (M ^ 2 + 1)) =
      -(N * (N + 1) * (12 * M ^ 3 - 28 * M ^ 2 * N - 14 * M ^ 2 + 15 * M * N ^ 2 +
        15 * M * N + 12 * M - 8 * N - 4)) ∧
    ∑ s ∈ range N, ((s : ℝ) + 1) * (((s : ℝ) + 1) * (M - ((s : ℝ) + 1)) *
        (60 * M * ((s : ℝ) + 1) - 24 * (M ^ 2 + 1))) =
      -(N * (N + 1) * (8 * M ^ 3 * N + 4 * M ^ 3 - 21 * M ^ 2 * N ^ 2 - 21 * M ^ 2 * N +
        12 * M * N ^ 3 + 18 * M * N ^ 2 + 10 * M * N + 2 * M - 6 * N ^ 2 - 6 * N)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, sum_range_succ, ih.1, ih.2]
    push_cast
    constructor <;> ring

/-- **The two exact moments of the normal profile** (rs17 (14.1)): `∑ f = m` and
`∑ (s + 1) f(s) = m²`. -/
theorem sum_liftNormalProfile_and_sum_succ_mul (m : ℕ) :
    ∑ s ∈ range m, liftNormalProfile m s = m ∧
      ∑ s ∈ range m, ((s : ℝ) + 1) * liftNormalProfile m s = (m : ℝ) ^ 2 := by
  rcases lt_or_ge m 3 with hm | hm
  · interval_cases m <;> norm_num [liftNormalProfile, sum_range_succ]
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hD : ((m : ℝ) ^ 2 - 1) * ((m : ℝ) ^ 2 - 4) ≠ 0 := by
    have : (0 : ℝ) < ((m : ℝ) ^ 2 - 1) * ((m : ℝ) ^ 2 - 4) := by
      apply mul_pos <;> nlinarith
    exact this.ne'
  have hf : ∀ s ∈ range m, liftNormalProfile m s =
      ((s : ℝ) + 1) * ((m : ℝ) - ((s : ℝ) + 1)) *
        (60 * m * ((s : ℝ) + 1) - 24 * ((m : ℝ) ^ 2 + 1)) /
          (((m : ℝ) ^ 2 - 1) * ((m : ℝ) ^ 2 - 4)) :=
    fun s hs ↦ liftNormalProfile_of_three_le hm (mem_range.1 hs)
  have hf₁ : ∀ s ∈ range m, ((s : ℝ) + 1) * liftNormalProfile m s =
      ((s : ℝ) + 1) * (((s : ℝ) + 1) * ((m : ℝ) - ((s : ℝ) + 1)) *
        (60 * m * ((s : ℝ) + 1) - 24 * ((m : ℝ) ^ 2 + 1))) /
          (((m : ℝ) ^ 2 - 1) * ((m : ℝ) ^ 2 - 4)) := fun s hs ↦ by
    rw [hf s hs, mul_div_assoc']
  rw [sum_congr rfl hf, sum_congr rfl hf₁, ← sum_div, ← sum_div]
  obtain ⟨h₀, h₁⟩ := sum_range_liftNormalCubic m (m : ℝ)
  rw [h₀, h₁, div_eq_iff hD, div_eq_iff hD]
  constructor <;> ring

theorem sum_liftNormalProfile (m : ℕ) : ∑ s ∈ range m, liftNormalProfile m s = m :=
  (sum_liftNormalProfile_and_sum_succ_mul m).1

/-- **The moment of the row starting at the block**: `∑ (s + 1) f(s) = m²`. -/
theorem sum_succ_mul_liftNormalProfile (m : ℕ) :
    ∑ s ∈ range m, ((s : ℝ) + 1) * liftNormalProfile m s = (m : ℝ) ^ 2 :=
  (sum_liftNormalProfile_and_sum_succ_mul m).2

/-- **The moment of the row ending at the block vanishes**: `∑ (m - 1 - s) f(s) = 0`. -/
theorem sum_sub_mul_liftNormalProfile (m : ℕ) :
    ∑ s ∈ range m, ((m : ℝ) - 1 - s) * liftNormalProfile m s = 0 := by
  have h : ∀ s ∈ range m, ((m : ℝ) - 1 - s) * liftNormalProfile m s =
      m * liftNormalProfile m s - ((s : ℝ) + 1) * liftNormalProfile m s := fun s _ ↦ by ring
  rw [sum_congr rfl h, sum_sub_distrib, ← mul_sum, sum_liftNormalProfile,
    sum_succ_mul_liftNormalProfile]
  ring

/-- The denominator of the profile for `m ≥ 3`: `0 < (m² - 1)(m² - 4)` and
`40 m⁴ ≤ 81 (m² - 1)(m² - 4)`. -/
theorem pos_and_le_liftNormalDenom {m : ℝ} (hm : 3 ≤ m) :
    0 < (m ^ 2 - 1) * (m ^ 2 - 4) ∧ 40 * m ^ 4 ≤ 81 * ((m ^ 2 - 1) * (m ^ 2 - 4)) := by
  refine ⟨mul_pos (by nlinarith) (by nlinarith), ?_⟩
  have h : 81 * ((m ^ 2 - 1) * (m ^ 2 - 4)) - 40 * m ^ 4 =
      (m - 3) * (m + 3) * (41 * m ^ 2 - 36) := by ring
  have : 0 ≤ (m - 3) * (m + 3) * (41 * m ^ 2 - 36) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by nlinarith)
  linarith

/-- The cubic of the profile at `k = u + 1`, `m = u + v + 2` is bounded by `6 (m² - 1)(m² - 4)`
when `v ≥ 1` (`6 u² (u - w)²` plus positive terms, `v = w + 1`). -/
theorem liftNormalCubic_le_of_one_le (u w : ℝ) (hu : 0 ≤ u) (hw : 0 ≤ w) :
    (u + 1) * ((u + w + 3) - (u + 1)) *
        (60 * (u + w + 3) * (u + 1) - 24 * ((u + w + 3) ^ 2 + 1)) ≤
      6 * (((u + w + 3) ^ 2 - 1) * ((u + w + 3) ^ 2 - 4)) := by
  have h : 0 ≤ 6 * u ^ 2 * (u - w) ^ 2 + 18 * u ^ 2 * w ^ 2 + 60 * u ^ 2 * w + 30 * u ^ 2 +
      48 * u * w ^ 3 + 336 * u * w ^ 2 + 696 * u * w + 396 * u + 6 * w ^ 4 + 96 * w ^ 3 +
      426 * w ^ 2 + 696 * w + 360 := by positivity
  nlinarith [h]

/-- **The normal profile is bounded by `6`** (attained at `m = 3`, `s = 1`). -/
theorem abs_liftNormalProfile_le (m s : ℕ) : |liftNormalProfile m s| ≤ 6 := by
  rcases lt_or_ge m 3 with hm | hm
  · unfold liftNormalProfile
    rw [ite_eq_right (by omega : ¬3 ≤ m)]
    split_ifs
    · rw [abs_of_nonneg (by positivity)]
      exact_mod_cast (by omega : m ≤ 6)
    · simp
  rcases lt_or_ge (s + 1) m with hs | hs
  swap
  · rw [liftNormalProfile_eq_zero_of_three_le hm hs, abs_zero]
    norm_num
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨hD, -⟩ := pos_and_le_liftNormalDenom hm'
  rw [liftNormalProfile_of_three_le hm (by omega), abs_div, abs_of_pos hD, div_le_iff₀ hD,
    abs_le]
  have hu : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  obtain ⟨v, rfl⟩ : ∃ v, m = s + v + 2 := ⟨m - s - 2, by omega⟩
  push_cast
  constructor
  · have hv : (0 : ℝ) ≤ v := Nat.cast_nonneg v
    have h : 0 ≤ 6 * (s : ℝ) ^ 4 + 60 * (s : ℝ) ^ 3 * v + 84 * (s : ℝ) ^ 3 +
        48 * (s : ℝ) ^ 2 * v ^ 2 + 276 * (s : ℝ) ^ 2 * v + 234 * (s : ℝ) ^ 2 +
        96 * (s : ℝ) * v ^ 2 + 288 * (s : ℝ) * v + 156 * (s : ℝ) + 6 * (v : ℝ) ^ 4 +
        24 * (v : ℝ) ^ 3 + 54 * (v : ℝ) ^ 2 + 36 * (v : ℝ) := by positivity
    nlinarith [h]
  · rcases Nat.eq_zero_or_pos v with hv0 | hv0
    · subst hv0
      have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast (by omega : 1 ≤ s)
      have h : 0 ≤ 6 * (s : ℝ) * ((s : ℝ) + 2) * ((s : ℝ) - 1) * ((s : ℝ) + 1) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity)) (by linarith))
          (by positivity)
      push_cast
      nlinarith [h]
    · obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
      have h := liftNormalCubic_le_of_one_le (s : ℝ) (w : ℝ) hu (Nat.cast_nonneg w)
      push_cast
      nlinarith [h]

/-- The normal profile has `∑ f² ≤ 36 m`. -/
theorem sum_liftNormalProfile_sq_le (m : ℕ) :
    ∑ s ∈ range m, liftNormalProfile m s ^ 2 ≤ 36 * m := by
  have h : ∀ s ∈ range m, liftNormalProfile m s ^ 2 ≤ 36 := fun s _ ↦ by
    have := abs_liftNormalProfile_le m s
    nlinarith [abs_nonneg (liftNormalProfile m s), sq_abs (liftNormalProfile m s)]
  calc ∑ s ∈ range m, liftNormalProfile m s ^ 2 ≤ ∑ _s ∈ range m, (36 : ℝ) := sum_le_sum h
    _ = 36 * m := by rw [sum_const, card_range, nsmul_eq_mul, mul_comm]

/-- The differences of the cubic of the profile: with `m = k + v + 1`,
`|q(k + 1) - q(k)| ≤ 36 m³`, `q(k) = k (m - k) (60 m k - 24 (m² + 1))`. -/
theorem abs_liftNormalCubic_succ_sub_le (k v : ℝ) (hk : 0 ≤ k) (hv : 0 ≤ v) :
    |(k + 1) * ((k + v + 1) - (k + 1)) *
          (60 * (k + v + 1) * (k + 1) - 24 * ((k + v + 1) ^ 2 + 1)) -
        k * ((k + v + 1) - k) * (60 * (k + v + 1) * k - 24 * ((k + v + 1) ^ 2 + 1))| ≤
      36 * (k + v + 1) ^ 3 := by
  rw [abs_le]
  constructor
  · have h : 0 ≤ 192 * k ^ 2 * v + 96 * k ^ 2 + 204 * k * v ^ 2 + 396 * k * v + 156 * k +
        12 * v ^ 3 + 120 * v ^ 2 + 120 * v + 36 := by positivity
    nlinarith [h]
  · have h : 0 ≤ 72 * k ^ 3 + 24 * k ^ 2 * v + 120 * k ^ 2 + 12 * k * v ^ 2 + 36 * k * v +
        60 * k + 60 * v ^ 3 + 96 * v ^ 2 + 96 * v + 36 := by positivity
    nlinarith [h]

/-- For `m ≤ 2` the profile is at most `m`. -/
theorem abs_liftNormalProfile_le_of_lt_three {m : ℕ} (hm : m < 3) (s : ℕ) :
    |liftNormalProfile m s| ≤ m := by
  unfold liftNormalProfile
  rw [ite_eq_right (by omega : ¬3 ≤ m)]
  split_ifs
  · rw [abs_of_nonneg (by positivity)]
  · simp

/-- A difference of the cubic over its denominator is at most `73 / m` (`m ≥ 3`). -/
theorem abs_div_liftNormalDenom_le {m q : ℝ} (hm : 3 ≤ m) (hq : |q| ≤ 36 * m ^ 3) :
    |q / ((m ^ 2 - 1) * (m ^ 2 - 4))| ≤ 73 / m := by
  obtain ⟨hD, hD'⟩ := pos_and_le_liftNormalDenom hm
  have hm0 : 0 < m := by linarith
  rw [abs_div, abs_of_pos hD, div_le_div_iff₀ hD hm0]
  nlinarith [abs_nonneg q, pow_pos hm0 3]

/-- **The profile is Lipschitz along the bond** (the ends included, `f(m) = 0`):
`|f(s + 1) - f(s)| ≤ 73 / m`. -/
theorem abs_liftNormalProfile_succ_sub_le (m s : ℕ) :
    |liftNormalProfile m (s + 1) - liftNormalProfile m s| ≤ 73 / m := by
  rcases lt_or_ge m 3 with hm | hm
  · rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0
      simp [liftNormalProfile]
    have h1 := abs_liftNormalProfile_le_of_lt_three hm (s + 1)
    have h2 := abs_liftNormalProfile_le_of_lt_three hm s
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast h0
    have hm2 : (m : ℝ) ≤ 2 := by exact_mod_cast (by omega : m ≤ 2)
    calc |liftNormalProfile m (s + 1) - liftNormalProfile m s|
        ≤ |liftNormalProfile m (s + 1)| + |liftNormalProfile m s| := abs_sub _ _
      _ ≤ 73 / m := by
          rw [le_div_iff₀ (by linarith)]
          nlinarith
  rcases lt_or_ge (s + 1) m with hs | hs
  swap
  · rw [liftNormalProfile_eq_zero hs, liftNormalProfile_eq_zero_of_three_le hm hs, sub_zero,
      abs_zero]
    positivity
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  rw [liftNormalProfile_of_three_le hm hs, liftNormalProfile_of_three_le hm (by omega),
    ← sub_div]
  refine abs_div_liftNormalDenom_le hm' ?_
  obtain ⟨v, rfl⟩ : ∃ v, m = (s + 1) + v + 1 := ⟨m - s - 2, by omega⟩
  have h := abs_liftNormalCubic_succ_sub_le ((s : ℝ) + 1) (v : ℝ) (by positivity)
    (Nat.cast_nonneg v)
  push_cast at h ⊢
  convert h using 2

/-- **The first value of the profile is `O(1/m)`**: `|f(0)| ≤ 73 / m`. -/
theorem abs_liftNormalProfile_zero_le (m : ℕ) : |liftNormalProfile m 0| ≤ 73 / m := by
  rcases lt_or_ge m 3 with hm | hm
  · interval_cases m <;> norm_num [liftNormalProfile]
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  rw [liftNormalProfile_of_three_le hm (by omega)]
  refine abs_div_liftNormalDenom_le hm' ?_
  obtain ⟨v, rfl⟩ : ∃ v, m = 0 + v + 1 := ⟨m - 1, by omega⟩
  have h := abs_liftNormalCubic_succ_sub_le 0 (v : ℝ) le_rfl (Nat.cast_nonneg v)
  push_cast at h ⊢
  convert h using 2
  ring

/-! ### The transverse profile -/

/-- **The tent of a block of side `m`**: `min (t + 1, m - t)` on `t < m`, `0` beyond. -/
def liftTentWeight (m t : ℕ) : ℕ :=
  if t < m then min (t + 1) (m - t) else 0

/-- One more step on each side of the tent:
`∑_{t < m+2} w_{m+2}(t) = ∑_{t < m} w_m(t) + m + 2`. -/
theorem sum_liftTentWeight_add_two (m : ℕ) :
    ∑ t ∈ range (m + 2), liftTentWeight (m + 2) t = ∑ t ∈ range m, liftTentWeight m t + m + 2 := by
  rw [sum_range_succ', sum_range_succ]
  have h : ∀ t ∈ range m, liftTentWeight (m + 2) (t + 1) = liftTentWeight m t + 1 := by
    intro t ht
    simp only [mem_range] at ht
    simp only [liftTentWeight, ht, show t + 1 < m + 2 by omega, ↓reduceIte]
    omega
  rw [sum_congr rfl h, sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_one]
  simp only [liftTentWeight, show m + 1 < m + 2 by omega, show 0 < m + 2 by omega, ↓reduceIte]
  omega

/-- **The tent has mass at least `m² / 4`.** -/
theorem sq_le_four_mul_sum_liftTentWeight (m : ℕ) :
    m ^ 2 ≤ 4 * ∑ t ∈ range m, liftTentWeight m t := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m, ih with
    | 0, _ => simp
    | 1, _ => simp [liftTentWeight]
    | m + 2, ih =>
      rw [sum_liftTentWeight_add_two]
      have := ih m (by omega)
      nlinarith

/-- **The transverse profile of the line-sum lift** (rs17 (14.2)): the tent normalised to mass
`m`, `g_m(t) = m min (t + 1, m - t) / ∑ min (s + 1, m - s)`. -/
noncomputable def liftTentProfile (m t : ℕ) : ℝ :=
  m * liftTentWeight m t / ∑ s ∈ range m, liftTentWeight m s

theorem liftTentProfile_nonneg (m t : ℕ) : 0 ≤ liftTentProfile m t := by
  unfold liftTentProfile
  positivity

theorem liftTentProfile_eq_zero {m t : ℕ} (ht : m ≤ t) : liftTentProfile m t = 0 := by
  simp [liftTentProfile, liftTentWeight, not_lt.2 ht]

/-- The mass of the tent, as a real number, is at least `m² / 4`. -/
theorem sq_le_four_mul_sum_liftTentWeight_real (m : ℕ) :
    (m : ℝ) ^ 2 ≤ 4 * ∑ t ∈ range m, (liftTentWeight m t : ℝ) := by
  exact_mod_cast sq_le_four_mul_sum_liftTentWeight m

/-- **The transverse profile has mass `m`.** -/
theorem sum_liftTentProfile (m : ℕ) : ∑ t ∈ range m, liftTentProfile m t = m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hS : (0 : ℝ) < ∑ s ∈ range m, (liftTentWeight m s : ℝ) := by
    have h := sq_le_four_mul_sum_liftTentWeight_real m
    have : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
    linarith
  simp only [liftTentProfile, ← sum_div, ← mul_sum]
  push_cast
  field_simp

/-- A bound of the tent profile by its weight: `g_m(t) ≤ 4 w_m(t) / m`. -/
theorem liftTentProfile_le_mul (m t : ℕ) (hm : 0 < m) :
    liftTentProfile m t ≤ 4 * liftTentWeight m t / m := by
  have hS := sq_le_four_mul_sum_liftTentWeight_real m
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hS0 : (0 : ℝ) < ∑ s ∈ range m, (liftTentWeight m s : ℝ) := by nlinarith
  unfold liftTentProfile
  push_cast
  rw [div_le_div_iff₀ hS0 hm']
  have hw : (0 : ℝ) ≤ liftTentWeight m t := by positivity
  nlinarith

/-- The tent weight is at most `m`, and its steps are at most `1`. -/
theorem liftTentWeight_le (m t : ℕ) : liftTentWeight m t ≤ m := by
  unfold liftTentWeight
  split_ifs <;> omega

theorem abs_liftTentWeight_succ_sub_le (m t : ℕ) :
    |((liftTentWeight m (t + 1) : ℝ) - liftTentWeight m t)| ≤ 1 := by
  have h : (liftTentWeight m (t + 1) : ℤ) - liftTentWeight m t ≤ 1 ∧
      -1 ≤ (liftTentWeight m (t + 1) : ℤ) - liftTentWeight m t := by
    unfold liftTentWeight
    split_ifs <;> omega
  rw [abs_le]
  constructor <;> [exact_mod_cast h.2; exact_mod_cast h.1]

/-- **The transverse profile is bounded by `4`.** -/
theorem liftTentProfile_le_four (m t : ℕ) : liftTentProfile m t ≤ 4 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [liftTentProfile]
  refine (liftTentProfile_le_mul m t hm).trans ?_
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [div_le_iff₀ hm']
  have := liftTentWeight_le m t
  have : (liftTentWeight m t : ℝ) ≤ m := by exact_mod_cast this
  linarith

/-- The transverse profile has `∑ g² ≤ 16 m`. -/
theorem sum_liftTentProfile_sq_le (m : ℕ) :
    ∑ t ∈ range m, liftTentProfile m t ^ 2 ≤ 16 * m := by
  calc ∑ t ∈ range m, liftTentProfile m t ^ 2 ≤ ∑ t ∈ range m, 4 * liftTentProfile m t := by
        refine sum_le_sum fun t _ ↦ ?_
        nlinarith [liftTentProfile_nonneg m t, liftTentProfile_le_four m t]
    _ = 4 * m := by rw [← mul_sum, sum_liftTentProfile]
    _ ≤ 16 * m := by nlinarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]

/-- **The steps of the transverse profile are at most `4 / m`**, including the step out of the
block. -/
theorem abs_liftTentProfile_succ_sub_le (m t : ℕ) :
    |liftTentProfile m (t + 1) - liftTentProfile m t| ≤ 4 / m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [liftTentProfile]
  have hS := sq_le_four_mul_sum_liftTentWeight_real m
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hS0 : (0 : ℝ) < ∑ s ∈ range m, (liftTentWeight m s : ℝ) := by nlinarith
  have he : liftTentProfile m (t + 1) - liftTentProfile m t =
      m * ((liftTentWeight m (t + 1) : ℝ) - liftTentWeight m t) /
        ∑ s ∈ range m, (liftTentWeight m s : ℝ) := by
    simp only [liftTentProfile]
    push_cast
    ring
  rw [he, abs_div, abs_mul, abs_of_pos hm', abs_of_pos hS0, div_le_div_iff₀ hS0 hm']
  have h1 := abs_liftTentWeight_succ_sub_le m t
  have h2 : 0 ≤ |((liftTentWeight m (t + 1) : ℝ) - liftTentWeight m t)| := abs_nonneg _
  nlinarith

/-- The step into the block is at most `4 / m`. -/
theorem liftTentProfile_zero_le (m : ℕ) : liftTentProfile m 0 ≤ 4 / m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [liftTentProfile]
  refine (liftTentProfile_le_mul m 0 hm).trans ?_
  have hw : liftTentWeight m 0 ≤ 1 := by
    unfold liftTentWeight
    split_ifs <;> omega
  have hw' : (liftTentWeight m 0 : ℝ) ≤ 1 := by exact_mod_cast hw
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  gcongr
  linarith

/-- **The differences of the zero extension** (rs17 (14.2)):
`g(0)² + ∑_{t < m} (g(t + 1) - g(t))² ≤ 32 / m`. -/
theorem sum_liftTentProfile_sub_sq_le (m : ℕ) (hm : 0 < m) :
    liftTentProfile m 0 ^ 2 +
        ∑ t ∈ range m, (liftTentProfile m (t + 1) - liftTentProfile m t) ^ 2 ≤ 32 / m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hb : ∀ t, (liftTentProfile m (t + 1) - liftTentProfile m t) ^ 2 ≤ (4 / m) ^ 2 := by
    intro t
    have h := abs_liftTentProfile_succ_sub_le m t
    nlinarith [abs_nonneg (liftTentProfile m (t + 1) - liftTentProfile m t),
      sq_abs (liftTentProfile m (t + 1) - liftTentProfile m t)]
  have h0 : liftTentProfile m 0 ^ 2 ≤ (4 / m) ^ 2 := by
    have := liftTentProfile_zero_le m
    nlinarith [liftTentProfile_nonneg m 0]
  calc _ ≤ (4 / (m : ℝ)) ^ 2 + ∑ _t ∈ range m, (4 / (m : ℝ)) ^ 2 :=
        add_le_add h0 (sum_le_sum fun t _ ↦ hb t)
    _ = ((m : ℝ) + 1) * 16 / (m : ℝ) ^ 2 := by
        rw [sum_const, card_range, nsmul_eq_mul]
        field_simp
        ring
    _ ≤ 32 / (m : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hm']
        have : (1 : ℝ) ≤ m := by exact_mod_cast hm
        nlinarith

/-! ### The multiplicities of the line sums on one axis -/

/-- **The row starting at the block reads position `s` with multiplicity `s + 1`**: for a
function supported on `0, …, m - 1`, `∑_{a, t < m} F(a + t) = ∑_{s < m} (s + 1) F(s)`. -/
theorem sum_range_sum_range_add_eq {m : ℕ} {F : ℕ → ℝ} (hF : ∀ s, m ≤ s → F s = 0) :
    ∑ a ∈ range m, ∑ t ∈ range m, F (a + t) = ∑ s ∈ range m, ((s : ℝ) + 1) * F s := by
  have h1 : ∀ a ∈ range m, ∑ t ∈ range m, F (a + t) = ∑ s ∈ Ico a m, F s := by
    intro a ha
    have ha' : a ≤ m := (mem_range.1 ha).le
    have e : ∑ t ∈ range m, F (a + t) = ∑ s ∈ Ico a (a + m), F s := by
      rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    rw [e, ← sum_Ico_consecutive _ ha' (by omega : m ≤ a + m)]
    rw [sum_eq_zero fun s hs ↦ hF s (mem_Ico.1 hs).1, add_zero]
  rw [sum_congr rfl h1, range_eq_Ico, sum_Ico_Ico_comm]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
  push_cast
  ring

/-- **The row ending at the block reads position `s` with multiplicity `m - 1 - s`**:
`∑_{a, t < m, m ≤ a + t} F(a + t - m) = ∑_{s < m} (m - 1 - s) F(s)`. -/
theorem sum_range_sum_range_ite_le_add_eq (m : ℕ) (F : ℕ → ℝ) :
    ∑ a ∈ range m, ∑ t ∈ range m, (if m ≤ a + t then F (a + t - m) else 0) =
      ∑ s ∈ range m, ((m : ℝ) - 1 - s) * F s := by
  have h1 : ∀ a ∈ range m, ∑ t ∈ range m, (if m ≤ a + t then F (a + t - m) else 0) =
      ∑ s ∈ range a, F s := by
    intro a ha
    have ha' : a ≤ m := (mem_range.1 ha).le
    rw [← sum_filter]
    have hfil : (range m).filter (fun t ↦ m ≤ a + t) = Ico (m - a) m := by
      ext t
      simp only [mem_filter, mem_range, mem_Ico]
      omega
    rw [hfil, sum_Ico_eq_sum_range]
    rw [show m - (m - a) = a by omega]
    exact sum_congr rfl fun s _ ↦ by congr 1; omega
  rw [sum_congr rfl h1]
  clear h1
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, sum_range_succ
      (fun s ↦ ((↑(m + 1) : ℝ) - 1 - s) * F s), ← sum_add_distrib]
    push_cast
    rw [show (m : ℝ) + 1 - 1 - m = 0 by ring, zero_mul, add_zero]
    exact sum_congr rfl fun s _ ↦ by ring

/-- **The reflection of both line positions.** -/
theorem sum_range_sum_range_reflect (m : ℕ) (G : ℕ → ℕ → ℝ) :
    ∑ a ∈ range m, ∑ t ∈ range m, G (m - 1 - a) (m - 1 - t) =
      ∑ a ∈ range m, ∑ t ∈ range m, G a t := by
  rw [sum_range_reflect (fun a ↦ ∑ t ∈ range m, G a (m - 1 - t))]
  exact sum_congr rfl fun a _ ↦ sum_range_reflect (G a) m

/-- **A rotation of a cycle**: `∑_{t < m} F((a + t) % m) = ∑_{s < m} F(s)`. -/
theorem sum_range_add_mod_eq (m a : ℕ) (F : ℕ → ℝ) :
    ∑ t ∈ range m, F ((a + t) % m) = ∑ s ∈ range m, F s := by
  induction a with
  | zero => exact sum_congr rfl fun t ht ↦ by rw [zero_add, Nat.mod_eq_of_lt (mem_range.1 ht)]
  | succ a ih =>
    have h := sum_range_succ' (fun t ↦ F ((a + t) % m)) m
    rw [sum_range_succ] at h
    have hm : F ((a + m) % m) = F ((a + 0) % m) := by rw [Nat.add_mod_right, add_zero]
    have e : ∑ t ∈ range m, F ((a + 1 + t) % m) = ∑ t ∈ range m, F ((a + (t + 1)) % m) :=
      sum_congr rfl fun t _ ↦ by rw [add_assoc, add_comm 1 t]
    rw [e, ← ih]
    linarith

/-- A multiple of `m` in `(0, 2m)` is `m`. -/
theorem eq_of_dvd_of_pos_of_lt_two_mul {m x : ℕ} (hx : m ∣ x) (h0 : 0 < x) (h2 : x < 2 * m) :
    x = m :=
  Nat.eq_of_dvd_of_lt_two_mul h0.ne' hx h2

/-- **The normal sums of the start profile** on the cycle `ℤ/n`, `m ∣ n`, at an offset `δ`, a
multiple of `m` below `n`: `∑_{a, t < m} f_m((δ + a + t) % n)` is `m²` at `δ = 0` and `0`
otherwise. -/
theorem sum_sum_liftNormalProfile_mod {m n δ : ℕ} (hmn : m ∣ n) (hδ : m ∣ δ)
    (hδn : δ < n) :
    ∑ a ∈ range m, ∑ t ∈ range m, liftNormalProfile m ((δ + a + t) % n) =
      if δ = 0 then (m : ℝ) ^ 2 else 0 := by
  have hmn' : m ≤ n := Nat.le_of_dvd (by omega) hmn
  rcases eq_or_lt_of_le hmn' with rfl | hlt
  · -- one block on the axis
    have hδ0 : δ = 0 := Nat.eq_zero_of_dvd_of_lt hδ hδn
    subst hδ0
    simp only [zero_add, ↓reduceIte]
    rw [sum_congr rfl fun a _ ↦ sum_range_add_mod_eq m a (liftNormalProfile m), sum_const,
      card_range, nsmul_eq_mul, sum_liftNormalProfile]
    ring
  have h2m : 2 * m ≤ n := by
    obtain ⟨q, rfl⟩ := hmn
    have : 2 ≤ q := by
      by_contra h
      interval_cases q <;> omega
    nlinarith
  split_ifs with hδ0
  · subst hδ0
    have e : ∀ a ∈ range m, ∀ t ∈ range m, (0 + a + t) % n = a + t := fun a ha t ht ↦ by
      simp only [mem_range] at ha ht
      rw [zero_add, Nat.mod_eq_of_lt (by omega)]
    rw [sum_congr rfl fun a ha ↦ sum_congr rfl fun t ht ↦ by rw [e a ha t ht]]
    rw [sum_range_sum_range_add_eq fun s hs ↦ liftNormalProfile_eq_zero hs,
      sum_succ_mul_liftNormalProfile]
  · have hδm : m ≤ δ := Nat.le_of_dvd (Nat.pos_of_ne_zero hδ0) hδ
    have hδn' : δ + m ≤ n := by
      have h := Nat.le_of_dvd (by omega) (Nat.dvd_sub hmn hδ)
      omega
    have key : ∀ a ∈ range m, ∀ t ∈ range m, liftNormalProfile m ((δ + a + t) % n) =
        if δ + m = n ∧ m ≤ a + t then liftNormalProfile m (a + t - m) else 0 := by
      intro a ha t ht
      simp only [mem_range] at ha ht
      by_cases hw : δ + a + t < n
      · rw [Nat.mod_eq_of_lt hw, liftNormalProfile_eq_zero (by omega)]
        split_ifs with h
        · omega
        · rfl
      · have hlt2 : n - δ < 2 * m := by omega
        have hnd : n - δ = m :=
          eq_of_dvd_of_pos_of_lt_two_mul (Nat.dvd_sub hmn hδ) (by omega) hlt2
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          ite_eq_left ⟨by omega, by omega⟩]
        congr 1
        omega
    rw [sum_congr rfl fun a ha ↦ sum_congr rfl fun t ht ↦ key a ha t ht]
    by_cases hn : δ + m = n
    · simp only [hn, true_and]
      rw [sum_range_sum_range_ite_le_add_eq, sum_sub_mul_liftNormalProfile]
    · simp [hn]

/-- **The normal profile read from the end block** (rs17 §14.1, the reflected profile):
`f_m(2m - 2 - s)` on the line positions `m - 1 ≤ s ≤ 2m - 2` of a row, `0` elsewhere. -/
noncomputable def liftEndProfile (m s : ℕ) : ℝ :=
  if m ≤ s + 1 ∧ s + 2 ≤ 2 * m then liftNormalProfile m (2 * m - 2 - s) else 0

/-- The end profile is the reflection of the start profile. -/
theorem liftEndProfile_two_mul_sub {m u : ℕ} (hu : u + 2 ≤ 2 * m) :
    liftEndProfile m (2 * m - 2 - u) = liftNormalProfile m u := by
  unfold liftEndProfile
  by_cases h : u + 1 ≤ m
  · rw [ite_eq_left ⟨by omega, by omega⟩]
    congr 1
    omega
  · rw [ite_eq_right (by omega), liftNormalProfile_eq_zero (by omega)]

/-- The end profile on the positions of the end block. -/
theorem liftEndProfile_add (m u : ℕ) :
    liftEndProfile m (m + u) = if u + 2 ≤ m then liftNormalProfile m (m - 2 - u) else 0 := by
  unfold liftEndProfile
  by_cases h : u + 2 ≤ m
  · rw [ite_eq_left ⟨by omega, by omega⟩, ite_eq_left h]
    congr 1
    omega
  · rw [ite_eq_right (by omega), ite_eq_right h]

theorem liftEndProfile_eq_zero_of_lt {m s : ℕ} (hs : s + 1 < m) : liftEndProfile m s = 0 := by
  unfold liftEndProfile
  rw [ite_eq_right (by omega)]

theorem liftEndProfile_eq_zero_of_le {m s : ℕ} (hs : 2 * m ≤ s + 1) : liftEndProfile m s = 0 := by
  unfold liftEndProfile
  rw [ite_eq_right (by omega)]

/-- **The normal sums of the end profile** on the cycle `ℤ/n`, `m ∣ n`, `2m ≤ n`, at an offset
`δ`, a multiple of `m` below `n`: `∑_{a, t < m} f^E_m((δ + a + t) % n)` is `m²` at `δ = 0` and `0`
otherwise. -/
theorem sum_sum_liftEndProfile_mod {m n δ : ℕ} (hmn : m ∣ n) (h2m : 2 * m ≤ n)
    (hδ : m ∣ δ) (hδn : δ < n) :
    ∑ a ∈ range m, ∑ t ∈ range m, liftEndProfile m ((δ + a + t) % n) =
      if δ = 0 then (m : ℝ) ^ 2 else 0 := by
  split_ifs with hδ0
  · subst hδ0
    have e : ∀ a ∈ range m, ∀ t ∈ range m, liftEndProfile m ((0 + a + t) % n) =
        liftEndProfile m (a + t) := fun a ha t ht ↦ by
      simp only [mem_range] at ha ht
      rw [zero_add, Nat.mod_eq_of_lt (by omega)]
    rw [sum_congr rfl fun a ha ↦ sum_congr rfl fun t ht ↦ e a ha t ht,
      ← sum_range_sum_range_reflect m (fun a t ↦ liftEndProfile m (a + t))]
    have e' : ∀ a ∈ range m, ∀ t ∈ range m,
        liftEndProfile m (m - 1 - a + (m - 1 - t)) = liftNormalProfile m (a + t) := by
      intro a ha t ht
      simp only [mem_range] at ha ht
      rw [show m - 1 - a + (m - 1 - t) = 2 * m - 2 - (a + t) by omega,
        liftEndProfile_two_mul_sub (by omega)]
    rw [sum_congr rfl fun a ha ↦ sum_congr rfl fun t ht ↦ e' a ha t ht,
      sum_range_sum_range_add_eq fun s hs ↦ liftNormalProfile_eq_zero hs,
      sum_succ_mul_liftNormalProfile]
  · have hδm : m ≤ δ := Nat.le_of_dvd (Nat.pos_of_ne_zero hδ0) hδ
    have hδn' : δ + m ≤ n := by
      have h := Nat.le_of_dvd (by omega) (Nat.dvd_sub hmn hδ)
      omega
    have key : ∀ a ∈ range m, ∀ t ∈ range m, liftEndProfile m ((δ + a + t) % n) =
        if δ = m then liftEndProfile m (m + (a + t)) else 0 := by
      intro a ha t ht
      simp only [mem_range] at ha ht
      by_cases hw : δ + a + t < n
      · rw [Nat.mod_eq_of_lt hw]
        split_ifs with h
        · rw [h, add_assoc]
        · have h2 : 2 * m ≤ δ := by
            by_contra h'
            exact h (eq_of_dvd_of_pos_of_lt_two_mul hδ (by omega) (by omega))
          exact liftEndProfile_eq_zero_of_le (by omega)
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          liftEndProfile_eq_zero_of_lt (by omega)]
        split_ifs with h
        · rw [liftEndProfile_eq_zero_of_le (by omega)]
        · rfl
    rw [sum_congr rfl fun a ha ↦ sum_congr rfl fun t ht ↦ key a ha t ht]
    by_cases hm' : δ = m
    · simp only [hm', ↓reduceIte, liftEndProfile_add]
      rw [← sum_range_sum_range_reflect m
        (fun a t ↦ if a + t + 2 ≤ m then liftNormalProfile m (m - 2 - (a + t)) else 0)]
      have e : ∀ a ∈ range m, ∀ t ∈ range m,
          (if m - 1 - a + (m - 1 - t) + 2 ≤ m then
            liftNormalProfile m (m - 2 - (m - 1 - a + (m - 1 - t))) else 0) =
          if m ≤ a + t then liftNormalProfile m (a + t - m) else 0 := by
        intro a ha t ht
        simp only [mem_range] at ha ht
        by_cases h : m ≤ a + t
        · rw [ite_eq_left (by omega), ite_eq_left h]
          congr 1
          omega
        · rw [ite_eq_right (by omega), ite_eq_right h]
      rw [sum_congr rfl fun a ha ↦ sum_congr rfl fun t ht ↦ e a ha t ht,
        sum_range_sum_range_ite_le_add_eq, sum_sub_mul_liftNormalProfile]
    · simp [hm']

/-- **The transverse sums** on the cycle `ℤ/n`, `m ∣ n`, at an offset `δ`, a multiple of `m`
below `n`: `∑_{a < m} g_m((δ + a) % n)` is `m` at `δ = 0` and `0` otherwise. -/
theorem sum_liftTentProfile_mod {m n δ : ℕ} (hmn : m ∣ n) (hδ : m ∣ δ)
    (hδn : δ < n) :
    ∑ a ∈ range m, liftTentProfile m ((δ + a) % n) = if δ = 0 then (m : ℝ) else 0 := by
  have hmn' : m ≤ n := Nat.le_of_dvd (by omega) hmn
  split_ifs with hδ0
  · subst hδ0
    rw [← sum_liftTentProfile m]
    refine sum_congr rfl fun a ha ↦ ?_
    rw [zero_add, Nat.mod_eq_of_lt (by simp at ha; omega)]
  · have hδm : m ≤ δ := Nat.le_of_dvd (Nat.pos_of_ne_zero hδ0) hδ
    have hδn' : δ + m ≤ n := by
      have h := Nat.le_of_dvd (by omega) (Nat.dvd_sub hmn hδ)
      omega
    refine sum_eq_zero fun a ha ↦ ?_
    simp only [mem_range] at ha
    rw [Nat.mod_eq_of_lt (by omega), liftTentProfile_eq_zero (by omega)]

end LatticeGauge.Multiscale
