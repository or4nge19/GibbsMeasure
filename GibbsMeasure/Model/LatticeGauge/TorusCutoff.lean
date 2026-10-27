/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LocalGreen

/-!
# Smooth cutoffs of the discrete torus

A cutoff `χ` of width `W` on the torus `(ℤ/n)^ι` with first differences of order `W⁻¹` **and
second differences of order `W⁻²`**, the cutoff of a local comparison of elliptic operators: the
commutator `[∇ᵀ∇, χ]` is then a sum of a first-order term `∇χ ∇` and a zeroth-order term
`∇ᵀ∇ χ` of the right sizes.

On the circle `ℤ/n` the **smoothed window** `smoothWindow W r` is the double box average of
width `W` of the indicator of the periodic window `|t| ≤ r` (`windowIndicator`):

  `φ(s) = W⁻² ∑_{t₁, t₂ < W} 1_{|s + t₁ + t₂ - (W - 1)| ≤ r}`.

It takes values in `[0, 1]`, is `1` for `|s| + W - 1 ≤ r` (`smoothWindow_eq_one`) and `0` for
`r + W - 1 < |s|` (`smoothWindow_eq_zero`); its first difference is at most `W⁻¹`
(`abs_smoothWindow_add_one_sub_le`) and its second difference at most `2 W⁻²`
(`abs_smoothWindow_second_le`), each box average turning one difference into a difference of
the window at distance `W`, by telescoping. On `(ℤ/n)^ι` the product
`torusCutoff W r x z = ∏_ν φ(z ν - x ν)` around `x` is `1` on the `ℓ¹` ball
`|z - x| + W - 1 ≤ r` (`torusCutoff_eq_one`), vanishes off the ball of radius `#ι (r + W - 1)`
(`torusDist_le_of_torusCutoff_ne_zero`), and has first differences at most `W⁻¹`
(`abs_torusCutoff_add_single_sub_le`) and second differences, summed over the directions, at most
`2 #ι W⁻²` (`abs_sum_torusCutoff_second_le`).
-/

@[expose] public section

open Finset

namespace LatticeGauge

/-! ### The smoothed window of the circle -/

section Window

variable {n : ℕ} [NeZero n]

/-- The indicator of the periodic window `|t| ≤ r` of `ℤ/n`. -/
noncomputable def windowIndicator (r : ℕ) (t : ZMod n) : ℝ :=
  if t.valMinAbs.natAbs ≤ r then 1 else 0

omit [NeZero n] in
theorem windowIndicator_nonneg (r : ℕ) (t : ZMod n) : 0 ≤ windowIndicator r t := by
  unfold windowIndicator
  split_ifs <;> norm_num

omit [NeZero n] in
theorem windowIndicator_le_one (r : ℕ) (t : ZMod n) : windowIndicator r t ≤ 1 := by
  unfold windowIndicator
  split_ifs <;> norm_num

/-- **The smoothed window** of radius `r` and width `W`: the average of the window indicator over
the offsets `t₁ + t₂ - (W - 1)`, `t₁, t₂ < W`. -/
noncomputable def smoothWindow (W r : ℕ) (s : ZMod n) : ℝ :=
  ((W : ℝ) ^ 2)⁻¹ * ∑ t₁ ∈ range W, ∑ t₂ ∈ range W,
    windowIndicator r (s + ((t₁ + t₂ : ℕ) : ZMod n) - ((W - 1 : ℕ) : ZMod n))

omit [NeZero n] in
theorem smoothWindow_nonneg (W r : ℕ) (s : ZMod n) : 0 ≤ smoothWindow W r s :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦
    windowIndicator_nonneg _ _)

omit [NeZero n] in
theorem smoothWindow_le_one {W : ℕ} (hW : 0 < W) (r : ℕ) (s : ZMod n) :
    smoothWindow W r s ≤ 1 := by
  have hW2 : (0 : ℝ) < (W : ℝ) ^ 2 := by positivity
  rw [smoothWindow, inv_mul_le_iff₀ hW2, mul_one]
  calc ∑ t₁ ∈ range W, ∑ t₂ ∈ range W,
        windowIndicator r (s + ((t₁ + t₂ : ℕ) : ZMod n) - ((W - 1 : ℕ) : ZMod n))
      ≤ ∑ _t₁ ∈ range W, ∑ _t₂ ∈ range W, (1 : ℝ) :=
        sum_le_sum fun _ _ ↦ sum_le_sum fun _ _ ↦ windowIndicator_le_one _ _
    _ = (W : ℝ) ^ 2 := by simp [sq]

omit [NeZero n] in
/-- The periodic absolute value is subadditive. -/
theorem natAbs_valMinAbs_add_le_add (a b : ZMod n) :
    (a + b).valMinAbs.natAbs ≤ a.valMinAbs.natAbs + b.valMinAbs.natAbs :=
  (ZMod.natAbs_valMinAbs_add_le a b).trans (Int.natAbs_add_le _ _)

/-- The offsets of the double box are at most `W - 1` in absolute value. -/
theorem natAbs_valMinAbs_offset_le {W t₁ t₂ : ℕ} (h₁ : t₁ < W) (h₂ : t₂ < W) :
    ((((t₁ + t₂ : ℕ) : ZMod n) - ((W - 1 : ℕ) : ZMod n))).valMinAbs.natAbs ≤ W - 1 := by
  have h : (((t₁ + t₂ : ℤ) - (W - 1 : ℕ) : ℤ) : ZMod n) =
      ((t₁ + t₂ : ℕ) : ZMod n) - ((W - 1 : ℕ) : ZMod n) := by push_cast; ring
  refine (natAbs_valMinAbs_le_of_intCast_eq h).trans ?_
  omega

/-- **The smoothed window is `1` well inside the window**: `|s| + W - 1 ≤ r`. -/
theorem smoothWindow_eq_one {W r : ℕ} (hW : 0 < W) {s : ZMod n}
    (h : s.valMinAbs.natAbs + (W - 1) ≤ r) : smoothWindow W r s = 1 := by
  have hW2 : ((W : ℝ) ^ 2) ≠ 0 := by positivity
  have hterm : ∀ t₁ ∈ range W, ∀ t₂ ∈ range W,
      windowIndicator r (s + ((t₁ + t₂ : ℕ) : ZMod n) - ((W - 1 : ℕ) : ZMod n)) = 1 := by
    intro t₁ h₁ t₂ h₂
    rw [windowIndicator, ite_eq_left_iff.2 fun hn ↦ absurd ?_ hn]
    have e : s + ((t₁ + t₂ : ℕ) : ZMod n) - ((W - 1 : ℕ) : ZMod n) =
        s + (((t₁ + t₂ : ℕ) : ZMod n) - ((W - 1 : ℕ) : ZMod n)) := by ring
    rw [e]
    refine (natAbs_valMinAbs_add_le_add _ _).trans ?_
    have := natAbs_valMinAbs_offset_le (n := n) (mem_range.1 h₁) (mem_range.1 h₂)
    omega
  rw [smoothWindow, sum_congr rfl fun t₁ h₁ ↦ sum_congr rfl fun t₂ h₂ ↦ hterm t₁ h₁ t₂ h₂]
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
  field_simp

/-- **The smoothed window vanishes well outside the window**: `r + W - 1 < |s|`. -/
theorem smoothWindow_eq_zero {W r : ℕ} {s : ZMod n}
    (h : r + (W - 1) < s.valMinAbs.natAbs) : smoothWindow W r s = 0 := by
  have hterm : ∀ t₁ ∈ range W, ∀ t₂ ∈ range W,
      windowIndicator r (s + ((t₁ + t₂ : ℕ) : ZMod n) - ((W - 1 : ℕ) : ZMod n)) = 0 := by
    intro t₁ h₁ t₂ h₂
    rw [windowIndicator, ite_eq_right_iff]
    intro hle
    have e : s = (s + ((t₁ + t₂ : ℕ) : ZMod n) - ((W - 1 : ℕ) : ZMod n)) +
        -(((t₁ + t₂ : ℕ) : ZMod n) - ((W - 1 : ℕ) : ZMod n)) := by ring
    have h1 := natAbs_valMinAbs_add_le_add
      (s + ((t₁ + t₂ : ℕ) : ZMod n) - ((W - 1 : ℕ) : ZMod n))
      (-(((t₁ + t₂ : ℕ) : ZMod n) - ((W - 1 : ℕ) : ZMod n)))
    rw [← e, ZMod.natAbs_valMinAbs_neg] at h1
    have := natAbs_valMinAbs_offset_le (n := n) (mem_range.1 h₁) (mem_range.1 h₂)
    omega
  rw [smoothWindow, sum_eq_zero fun t₁ h₁ ↦ sum_eq_zero fun t₂ h₂ ↦ hterm t₁ h₁ t₂ h₂, mul_zero]

/-- The window read along the offsets from `s`. -/
noncomputable def windowAlong (r W : ℕ) (s : ZMod n) (v : ℕ) : ℝ :=
  windowIndicator r (s + (v : ZMod n) - ((W - 1 : ℕ) : ZMod n))

omit [NeZero n] in
theorem smoothWindow_eq_windowAlong (W r : ℕ) (s : ZMod n) :
    smoothWindow W r s =
      ((W : ℝ) ^ 2)⁻¹ * ∑ t₁ ∈ range W, ∑ t₂ ∈ range W, windowAlong r W s (t₁ + t₂) :=
  rfl

omit [NeZero n] in
theorem windowAlong_add_one (r W : ℕ) (s : ZMod n) (v : ℕ) :
    windowAlong r W (s + 1) v = windowAlong r W s (v + 1) := by
  simp only [windowAlong]
  congr 1
  push_cast
  ring

omit [NeZero n] in
/-- **One box average turns a difference into a difference at distance `W`.** -/
theorem sum_sum_windowAlong_succ_sub (r W : ℕ) (s : ZMod n) :
    ∑ t₁ ∈ range W, ∑ t₂ ∈ range W,
        (windowAlong r W s (t₁ + t₂ + 1) - windowAlong r W s (t₁ + t₂)) =
      ∑ t₂ ∈ range W, (windowAlong r W s (W + t₂) - windowAlong r W s t₂) := by
  rw [sum_comm]
  refine sum_congr rfl fun t₂ _ ↦ ?_
  have := sum_range_sub (fun t₁ ↦ windowAlong r W s (t₁ + t₂)) W
  simp only [zero_add] at this
  rw [← this]
  refine sum_congr rfl fun t₁ _ ↦ ?_
  rw [show t₁ + 1 + t₂ = t₁ + t₂ + 1 by ring]

omit [NeZero n] in
theorem smoothWindow_add_one_sub (W r : ℕ) (s : ZMod n) :
    smoothWindow W r (s + 1) - smoothWindow W r s =
      ((W : ℝ) ^ 2)⁻¹ * ∑ t₂ ∈ range W,
        (windowAlong r W s (W + t₂) - windowAlong r W s t₂) := by
  rw [smoothWindow_eq_windowAlong, smoothWindow_eq_windowAlong, ← mul_sub,
    ← sum_sum_windowAlong_succ_sub]
  simp only [windowAlong_add_one, ← sum_sub_distrib]

omit [NeZero n] in
/-- **The first difference of the smoothed window is at most `W⁻¹`.** -/
theorem abs_smoothWindow_add_one_sub_le {W : ℕ} (hW : 0 < W) (r : ℕ) (s : ZMod n) :
    |smoothWindow W r (s + 1) - smoothWindow W r s| ≤ (W : ℝ)⁻¹ := by
  rw [smoothWindow_add_one_sub, abs_mul, abs_of_pos (by positivity)]
  have hsum : |∑ t₂ ∈ range W, (windowAlong r W s (W + t₂) - windowAlong r W s t₂)| ≤ W := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ t₂ ∈ range W, |windowAlong r W s (W + t₂) - windowAlong r W s t₂|
        ≤ ∑ _t₂ ∈ range W, (1 : ℝ) := sum_le_sum fun t₂ _ ↦ by
          rw [abs_le]
          have h1 := windowIndicator_nonneg (n := n) r (s + ((W + t₂ : ℕ) : ZMod n) -
            ((W - 1 : ℕ) : ZMod n))
          have h2 := windowIndicator_le_one (n := n) r (s + ((W + t₂ : ℕ) : ZMod n) -
            ((W - 1 : ℕ) : ZMod n))
          have h3 := windowIndicator_nonneg (n := n) r (s + ((t₂ : ℕ) : ZMod n) -
            ((W - 1 : ℕ) : ZMod n))
          have h4 := windowIndicator_le_one (n := n) r (s + ((t₂ : ℕ) : ZMod n) -
            ((W - 1 : ℕ) : ZMod n))
          simp only [windowAlong]
          constructor <;> linarith
      _ = W := by simp
  have hW0 : (0 : ℝ) < W := by exact_mod_cast hW
  calc ((W : ℝ) ^ 2)⁻¹ * |∑ t₂ ∈ range W, (windowAlong r W s (W + t₂) - windowAlong r W s t₂)|
      ≤ ((W : ℝ) ^ 2)⁻¹ * W := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (W : ℝ)⁻¹ := by field_simp

omit [NeZero n] in
/-- **The second difference of the smoothed window is at most `2 W⁻²`.** -/
theorem abs_smoothWindow_second_le {W : ℕ} (hW : 0 < W) (r : ℕ) (s : ZMod n) :
    |smoothWindow W r (s + 1) + smoothWindow W r (s - 1) - 2 * smoothWindow W r s| ≤
      2 * ((W : ℝ) ^ 2)⁻¹ := by
  set s' := s - 1
  have hs : s = s' + 1 := by simp [s']
  have e : smoothWindow W r (s + 1) + smoothWindow W r (s - 1) - 2 * smoothWindow W r s =
      (smoothWindow W r (s + 1) - smoothWindow W r s) -
        (smoothWindow W r (s' + 1) - smoothWindow W r s') := by
    rw [← hs]; ring
  rw [e, hs, smoothWindow_add_one_sub, smoothWindow_add_one_sub, ← mul_sub, ← sum_sub_distrib]
  simp only [windowAlong_add_one]
  have htel : ∑ t₂ ∈ range W, (windowAlong r W s' (W + t₂ + 1) - windowAlong r W s' (t₂ + 1) -
      (windowAlong r W s' (W + t₂) - windowAlong r W s' t₂)) =
      (windowAlong r W s' (W + W) - windowAlong r W s' W) -
        (windowAlong r W s' W - windowAlong r W s' 0) := by
    have h1 := sum_range_sub (fun t ↦ windowAlong r W s' (W + t)) W
    have h2 := sum_range_sub (fun t ↦ windowAlong r W s' t) W
    simp only [add_zero] at h1
    rw [← h1, ← h2, ← sum_sub_distrib]
    refine sum_congr rfl fun t _ ↦ ?_
    rw [show W + (t + 1) = W + t + 1 by ring]
    ring
  rw [htel, abs_mul, abs_of_pos (by positivity)]
  have hb : ∀ v, 0 ≤ windowAlong r W s' v ∧ windowAlong r W s' v ≤ 1 := fun v ↦
    ⟨windowIndicator_nonneg _ _, windowIndicator_le_one _ _⟩
  have hsum : |(windowAlong r W s' (W + W) - windowAlong r W s' W) -
      (windowAlong r W s' W - windowAlong r W s' 0)| ≤ 2 := by
    obtain ⟨a1, a2⟩ := hb (W + W)
    obtain ⟨b1, b2⟩ := hb W
    obtain ⟨c1, c2⟩ := hb 0
    rw [abs_le]
    constructor <;> linarith
  calc ((W : ℝ) ^ 2)⁻¹ * |(windowAlong r W s' (W + W) - windowAlong r W s' W) -
        (windowAlong r W s' W - windowAlong r W s' 0)|
      ≤ ((W : ℝ) ^ 2)⁻¹ * 2 := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 2 * ((W : ℝ) ^ 2)⁻¹ := mul_comm _ _

end Window

/-! ### The product cutoff of the torus -/

section Cutoff

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

/-- **The smooth cutoff of the torus** around `x`: the product of the smoothed windows of the
coordinates of `z - x`. -/
noncomputable def torusCutoff (W r : ℕ) (x z : ι → ZMod n) : ℝ :=
  ∏ ν, smoothWindow W r (z ν - x ν)

omit [DecidableEq ι] in
theorem torusCutoff_nonneg (W r : ℕ) (x z : ι → ZMod n) : 0 ≤ torusCutoff W r x z :=
  prod_nonneg fun _ _ ↦ smoothWindow_nonneg _ _ _

omit [DecidableEq ι] in
theorem torusCutoff_le_one {W : ℕ} (hW : 0 < W) (r : ℕ) (x z : ι → ZMod n) :
    torusCutoff W r x z ≤ 1 :=
  prod_le_one₀ (fun _ _ ↦ smoothWindow_nonneg _ _ _) fun _ _ ↦ smoothWindow_le_one hW _ _

omit [DecidableEq ι] in
/-- A coordinate distance is at most the `ℓ¹` torus distance. -/
theorem natAbs_valMinAbs_le_torusDist (x z : ι → ZMod n) (ν : ι) :
    ((z ν - x ν).valMinAbs.natAbs : ℝ) ≤ torusDist x z := by
  rw [torusDist_comm, torusDist]
  exact single_le_sum (f := fun ν ↦ ((z ν - x ν).valMinAbs.natAbs : ℝ))
    (fun _ _ ↦ Nat.cast_nonneg _) (mem_univ ν)

omit [DecidableEq ι] in
/-- **The cutoff is `1` on the ball** `|z - x| + W - 1 ≤ r`. -/
theorem torusCutoff_eq_one [NeZero n] {W r : ℕ} (hW : 0 < W) {x z : ι → ZMod n}
    (h : torusDist x z + (W - 1 : ℕ) ≤ r) : torusCutoff W r x z = 1 := by
  refine prod_eq_one fun ν _ ↦ smoothWindow_eq_one hW ?_
  have := natAbs_valMinAbs_le_torusDist x z ν
  have h' : ((z ν - x ν).valMinAbs.natAbs + (W - 1) : ℕ) ≤ (r : ℝ) := by
    push_cast
    linarith
  exact_mod_cast h'

omit [DecidableEq ι] in
/-- **The cutoff vanishes off the ball of radius `#ι (r + W - 1)`.** -/
theorem torusDist_le_of_torusCutoff_ne_zero [NeZero n] {W r : ℕ} {x z : ι → ZMod n}
    (h : torusCutoff W r x z ≠ 0) :
    torusDist x z ≤ Fintype.card ι * ((r + (W - 1) : ℕ) : ℝ) := by
  have hcoord : ∀ ν, (z ν - x ν).valMinAbs.natAbs ≤ r + (W - 1) := fun ν ↦ by
    by_contra hlt
    push Not at hlt
    exact h (prod_eq_zero (mem_univ ν) (smoothWindow_eq_zero hlt))
  rw [torusDist_comm, torusDist]
  calc ∑ ν, ((z ν - x ν).valMinAbs.natAbs : ℝ) ≤ ∑ _ν : ι, ((r + (W - 1) : ℕ) : ℝ) :=
        sum_le_sum fun ν _ ↦ by exact_mod_cast hcoord ν
    _ = Fintype.card ι * ((r + (W - 1) : ℕ) : ℝ) := by
        rw [sum_const, card_univ, nsmul_eq_mul]

/-- The cutoff at `z + t e_μ` splits off the coordinate `μ`. -/
theorem torusCutoff_add_single (W r : ℕ) (x z : ι → ZMod n) (μ : ι) (t : ZMod n) :
    torusCutoff W r x (z + Pi.single μ t) =
      smoothWindow W r (z μ - x μ + t) * ∏ ν ∈ univ.erase μ, smoothWindow W r (z ν - x ν) := by
  rw [torusCutoff, ← mul_prod_erase _ _ (mem_univ μ)]
  congr 1
  · simp only [Pi.add_apply, Pi.single_eq_same]
    ring_nf
  · refine prod_congr rfl fun ν hν ↦ ?_
    rw [Pi.add_apply, Pi.single_eq_of_ne (ne_of_mem_erase hν), add_zero]

theorem torusCutoff_eq_mul_prod_erase (W r : ℕ) (x z : ι → ZMod n) (μ : ι) :
    torusCutoff W r x z =
      smoothWindow W r (z μ - x μ) * ∏ ν ∈ univ.erase μ, smoothWindow W r (z ν - x ν) := by
  rw [torusCutoff, ← mul_prod_erase _ _ (mem_univ μ)]

omit [Fintype ι] [DecidableEq ι] in
theorem prod_erase_smoothWindow_mem {W : ℕ} (hW : 0 < W) (r : ℕ) (x z : ι → ZMod n)
    (s : Finset ι) :
    0 ≤ ∏ ν ∈ s, smoothWindow W r (z ν - x ν) ∧ ∏ ν ∈ s, smoothWindow W r (z ν - x ν) ≤ 1 :=
  ⟨prod_nonneg fun _ _ ↦ smoothWindow_nonneg _ _ _,
    prod_le_one₀ (fun _ _ ↦ smoothWindow_nonneg _ _ _) fun _ _ ↦ smoothWindow_le_one hW _ _⟩

/-- **The first differences of the cutoff are at most `W⁻¹`.** -/
theorem abs_torusCutoff_add_single_sub_le {W : ℕ} (hW : 0 < W) (r : ℕ) (x z : ι → ZMod n)
    (μ : ι) :
    |torusCutoff W r x (z + Pi.single μ 1) - torusCutoff W r x z| ≤ (W : ℝ)⁻¹ := by
  rw [torusCutoff_add_single, torusCutoff_eq_mul_prod_erase W r x z μ, ← sub_mul, abs_mul]
  obtain ⟨h0, h1⟩ := prod_erase_smoothWindow_mem hW r x z (univ.erase μ)
  rw [abs_of_nonneg h0]
  calc |smoothWindow W r (z μ - x μ + 1) - smoothWindow W r (z μ - x μ)| *
        ∏ ν ∈ univ.erase μ, smoothWindow W r (z ν - x ν)
      ≤ (W : ℝ)⁻¹ * 1 :=
        mul_le_mul (abs_smoothWindow_add_one_sub_le hW r _) h1 h0 (by positivity)
    _ = (W : ℝ)⁻¹ := mul_one _

/-- **The second differences of the cutoff, summed over the directions, are at most
`2 #ι W⁻²`.** -/
theorem abs_sum_torusCutoff_second_le {W : ℕ} (hW : 0 < W) (r : ℕ) (x z : ι → ZMod n) :
    |∑ μ, (torusCutoff W r x (z + Pi.single μ 1) + torusCutoff W r x (z + Pi.single μ (-1)) -
        2 * torusCutoff W r x z)| ≤ Fintype.card ι * (2 * ((W : ℝ) ^ 2)⁻¹) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ μ, |torusCutoff W r x (z + Pi.single μ 1) + torusCutoff W r x (z + Pi.single μ (-1)) -
        2 * torusCutoff W r x z|
      ≤ ∑ _μ : ι, 2 * ((W : ℝ) ^ 2)⁻¹ := sum_le_sum fun μ _ ↦ by
        rw [torusCutoff_add_single, torusCutoff_add_single,
          torusCutoff_eq_mul_prod_erase W r x z μ, ← add_mul, ← mul_assoc, ← sub_mul, abs_mul]
        obtain ⟨h0, h1⟩ := prod_erase_smoothWindow_mem hW r x z (univ.erase μ)
        rw [abs_of_nonneg h0, ← sub_eq_add_neg]
        calc |smoothWindow W r (z μ - x μ + 1) + smoothWindow W r (z μ - x μ - 1) -
              2 * smoothWindow W r (z μ - x μ)| * ∏ ν ∈ univ.erase μ, smoothWindow W r (z ν - x ν)
            ≤ 2 * ((W : ℝ) ^ 2)⁻¹ * 1 :=
              mul_le_mul (abs_smoothWindow_second_le hW r _) h1 h0 (by positivity)
          _ = 2 * ((W : ℝ) ^ 2)⁻¹ := mul_one _
    _ = Fintype.card ι * (2 * ((W : ℝ) ^ 2)⁻¹) := by simp

end Cutoff

end LatticeGauge
