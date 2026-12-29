/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatMinimizer

/-!
# The curl part of the flat Green operator is not bounded in the supremum norm

T. Bałaban, CMP 102 (1985) 277 (CMP 102b), (165) (F.md:145–149, local `reference_docs/
balaban1985-3`) bounds `|∂^{η*}∂^η A|` for `A₁ = -G̃ V′(A₁ + HB)` ((158)) through an operator
bound `|∂*∂ G̃ f|_(-3) ≤ B₀ |f|_(-3)` that no source states (CMP 99b (3.42), Theorems 3.3, 3.12,
3.13 and CMP 96 (2.136)–(2.140) list `G, ∇G, G∇*, ΔG` only) and that is false: on the one-cell
torus `n = L^k` there is a `1`-form `A₀` with vanishing line sums, `|𝒯 A₀| ≤ 5` and
`|∂*∂ A₀| ≥ s` whenever `8^{s+1} ≤ L^k` (GAP-165 analysis, lgt `.axiomatic/work/lanes/gap165/
note.md` (b)). On `ker 𝒬` with `ℛ 𝒟ᴴ A₀ = 𝒟ᴴ A₀`, `𝒯 A₀ = (Δ₁ + 𝒟 𝒟ᴴ) A₀` is the componentwise
Laplacian, so the bound would say "`Δ u` bounded ⇒ mixed second differences of `u` bounded", which
fails logarithmically: the witness is `u_s(p, q) = ∑_{j < s} a_{8^j}(p) a_{8^j}(q)`, `a_m` an odd
`C¹` ramp whose second difference lives on `m ≤ |x| ≤ 4 m` (one active scale per site), and the
mixed difference at the origin is `s`. The growth is in the gauge direction `𝒟 𝒟ᴴ A₀`.

The printed (165) is nevertheless true for the actual `A₁`, by the equation (the route of CMP 102b
§E (133) and YM3_main L25590–25621): `𝒯 G̃ = 1 - 𝒬ᴴ Hᴴ` and `𝒬 G̃ = 0`, so with the Landau rows
`ℛ 𝒟ᴴ A₁ = 0`, `∂*∂ A₁ = -(1 - 𝒬ᴴ Hᴴ) f` (165a).

## Main statements

* `oddRamp`, `abs_oddRamp_le`, `oddRamp_secondDiff`, `oddRamp_eq_zero_of_le_abs`: the odd ramp of
  scale `m` on `ℤ`; `rampSum`, `abs_rampSum_secondDiff_le` (one active scale: every second
  difference is at most `5/2`), `rampSum_mixed` (the mixed difference at the origin is `s`).
* `apply_valMinAbs_add_one_and_sub_one`, `apply_valMinAbs_neg`: a function on `ℤ` supported in
  `|p| < R` read on `ZMod n` through `valMinAbs` (`2 R + 2 ≤ n`) sees no wrap-around.
* `levelLineSumMatrix_const_univ_mulVec_eq_zero`,
  `multiscaleLandauProjection_const_univ_mulVec_eq_self`: on the one-cell torus the line sums of a
  `1`-form with vanishing component sums vanish, and the Landau projection fixes every field of
  total sum zero.
* `exists_mulVec_le_and_le_norm_half_curl_mulVec`: **the counterexample** at the carrier's flat
  objects (one colour, `d ≥ 2`): `𝒬 A₀ = 0`, `𝒯 A₀ = (Δ₁ + 𝒟 𝒟ᴴ) A₀`, `|𝒯 A₀| ≤ 5`,
  `|Δ₁ A₀| ≥ s` at one bond.
* `not_exists_forall_norm_half_curl_inv_mulVec_le`,
  `not_exists_forall_norm_half_curl_constrainedGreen_mulVec_le`: **no uniform supremum bound** for
  `Δ₁ 𝒯⁻¹` and for `Δ₁ G̃`, `G̃ = (1 - H 𝒬) 𝒯⁻¹` (the operator of CMP 102b (143), (158)).
* `mul_one_sub_constrainedMinimizer_inv_mul_inv`,
  `mulVec_eq_zero_and_eq_neg_of_eq_neg_constrainedGreen`: (165a) as matrix algebra.
* `half_curl_mulVec_eq_neg_of_eq_neg_constrainedGreen`: (165a) at the carrier's flat objects, for
  every multiscale geometry: what (158) must deliver (the fixed-point equation with `G̃` and the
  Landau rows of the fixed point).

Not here: the supremum bound `|𝒬ᴴ Hᴴ f|_(-3) ≤ B♯ |f|_(-3)` ((N1)) and CMP 99b (3.49)
`|𝒟 (1 - ℛ) 𝒟ᴴ A|_(-3) ≤ B_P |A|_(-1)` ((N2)), which turn (165a) into the printed (165)/(167)
with `B₀′ = max {B₀, 1 + B♯ + B_P B₀}`; and the 𝔊 version of the counterexample.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

/-! ### The scalar witness on `ℤ` -/

section Scalar

/-- **The profile of the odd ramp of scale `m`** at `y ≥ 0`: `y` on `[0, m]`,
`y - (y - m)² / m` on `[m, 2 m]`, `(4 m - y)² / (4 m)` on `[2 m, 4 m]` and `0` beyond (a `C¹`
function with second derivative `0, -2/m, 1/(2m), 0` on the four pieces). -/
noncomputable def oddRampProfile (m y : ℤ) : ℝ :=
  if y ≤ m then y else if y ≤ 2 * m then y - ((y : ℝ) - m) ^ 2 / m
  else if y ≤ 4 * m then ((4 : ℝ) * m - y) ^ 2 / (4 * m) else 0

/-- **The odd ramp of scale `m`** on `ℤ`: the odd extension of `oddRampProfile m`. -/
noncomputable def oddRamp (m x : ℤ) : ℝ :=
  if 0 ≤ x then oddRampProfile m x else -oddRampProfile m (-x)

variable {m : ℤ}

theorem oddRampProfile_of_le (y : ℤ) (h : y ≤ m) : oddRampProfile m y = y := by
  simp only [oddRampProfile, h, ite_true]

theorem oddRampProfile_of_mem_Icc (hm : 1 ≤ m) (y : ℤ) (h1 : m ≤ y) (h2 : y ≤ 2 * m) :
    oddRampProfile m y = y - ((y : ℝ) - m) ^ 2 / m := by
  unfold oddRampProfile
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  split_ifs with h3
  · have : y = m := le_antisymm h3 h1
    subst this
    simp
  · rfl

theorem oddRampProfile_of_mem_Icc' (hm : 1 ≤ m) (y : ℤ) (h1 : 2 * m ≤ y) (h2 : y ≤ 4 * m) :
    oddRampProfile m y = ((4 : ℝ) * m - y) ^ 2 / (4 * m) := by
  unfold oddRampProfile
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  split_ifs with h3 h4
  · omega
  · have : y = 2 * m := le_antisymm h4 h1
    subst this
    push_cast
    field_simp
    ring
  · rfl

theorem oddRampProfile_of_le' (hm : 1 ≤ m) (y : ℤ) (h : 4 * m ≤ y) : oddRampProfile m y = 0 := by
  unfold oddRampProfile
  split_ifs with h1 h2 h3
  · omega
  · omega
  · have : y = 4 * m := le_antisymm h3 h
    subst this
    push_cast
    ring
  · rfl

theorem oddRamp_of_nonneg (x : ℤ) (h : 0 ≤ x) : oddRamp m x = oddRampProfile m x := by
  simp only [oddRamp, h, ite_true]

theorem oddRamp_neg (hm : 1 ≤ m) (x : ℤ) : oddRamp m (-x) = -oddRamp m x := by
  unfold oddRamp
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [ite_eq_left (by omega : 0 ≤ -x), ite_eq_right (by omega : ¬ 0 ≤ x), neg_neg]
  · simp [oddRampProfile_of_le 0 (by omega : (0 : ℤ) ≤ m)]
  · rw [ite_eq_right (by omega : ¬ 0 ≤ -x), ite_eq_left (by omega : 0 ≤ x), neg_neg]

theorem oddRamp_zero (hm : 1 ≤ m) : oddRamp m 0 = 0 := by
  rw [oddRamp_of_nonneg 0 le_rfl, oddRampProfile_of_le 0 (by omega), Int.cast_zero]

theorem oddRamp_one (hm : 1 ≤ m) : oddRamp m 1 = 1 := by
  rw [oddRamp_of_nonneg 1 (by norm_num), oddRampProfile_of_le 1 hm, Int.cast_one]

theorem oddRamp_neg_one (hm : 1 ≤ m) : oddRamp m (-1) = -1 := by
  rw [oddRamp_neg hm, oddRamp_one hm]

theorem oddRampProfile_nonneg_le (hm : 1 ≤ m) (y : ℤ) (hy : 0 ≤ y) :
    0 ≤ oddRampProfile m y ∧ oddRampProfile m y ≤ 5 / 4 * m := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hy' : (0 : ℝ) ≤ y := by exact_mod_cast hy
  rcases le_or_gt y m with h1 | h1
  · rw [oddRampProfile_of_le y h1]
    have : (y : ℝ) ≤ m := by exact_mod_cast h1
    constructor <;> linarith
  rcases le_or_gt y (2 * m) with h2 | h2
  · rw [oddRampProfile_of_mem_Icc hm y h1.le h2]
    have a1 : (m : ℝ) ≤ y := by exact_mod_cast h1.le
    have a2 : (y : ℝ) ≤ 2 * m := by exact_mod_cast h2
    constructor
    · have : ((y : ℝ) - m) ^ 2 / m ≤ (y : ℝ) - m := by
        rw [div_le_iff₀ hm0]
        nlinarith
      linarith
    · have : (y : ℝ) - m - m / 4 ≤ ((y : ℝ) - m) ^ 2 / m := by
        rw [le_div_iff₀ hm0]
        nlinarith [sq_nonneg ((y : ℝ) - m - m / 2)]
      linarith
  rcases le_or_gt y (4 * m) with h3 | h3
  · rw [oddRampProfile_of_mem_Icc' hm y h2.le h3]
    have a1 : 2 * (m : ℝ) ≤ y := by exact_mod_cast h2.le
    have a2 : (y : ℝ) ≤ 4 * m := by exact_mod_cast h3
    constructor
    · positivity
    · rw [div_le_iff₀ (by positivity)]
      nlinarith
  · rw [oddRampProfile_of_le' hm y h3.le]
    constructor <;> nlinarith

/-- **The odd ramp is at most `5 m / 4`.** -/
theorem abs_oddRamp_le (hm : 1 ≤ m) (x : ℤ) : |oddRamp m x| ≤ 5 / 4 * m := by
  rcases le_or_gt 0 x with h | h
  · rw [oddRamp_of_nonneg x h]
    obtain ⟨h1, h2⟩ := oddRampProfile_nonneg_le hm x h
    rw [abs_of_nonneg h1]
    exact h2
  · have h' : oddRamp m x = -oddRamp m (-x) := by rw [oddRamp_neg hm, neg_neg]
    rw [h', abs_neg, oddRamp_of_nonneg (-x) (by omega)]
    obtain ⟨h1, h2⟩ := oddRampProfile_nonneg_le hm (-x) (by omega)
    rw [abs_of_nonneg h1]
    exact h2

/-- **The odd ramp vanishes beyond `4 m`.** -/
theorem oddRamp_eq_zero_of_le_abs (hm : 1 ≤ m) (x : ℤ) (hx : 4 * m ≤ |x|) : oddRamp m x = 0 := by
  rcases le_or_gt 0 x with h | h
  · rw [oddRamp_of_nonneg x h, oddRampProfile_of_le' hm x (by rwa [abs_of_nonneg h] at hx)]
  · have h' : oddRamp m x = -oddRamp m (-x) := by rw [oddRamp_neg hm, neg_neg]
    rw [abs_of_neg h] at hx
    rw [h', oddRamp_of_nonneg (-x) (by omega), oddRampProfile_of_le' hm (-x) hx, neg_zero]

theorem oddRampProfile_secondDiff (hm : 1 ≤ m) (y : ℤ) (hy : 1 ≤ y) :
    oddRampProfile m (y + 1) - 2 * oddRampProfile m y + oddRampProfile m (y - 1) = 0 ∨
      (m ≤ y ∧ y ≤ 4 * m ∧
        |oddRampProfile m (y + 1) - 2 * oddRampProfile m y + oddRampProfile m (y - 1)| ≤
          2 / m) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hmp : (0 : ℝ) < m := by linarith
  have key : ∀ c : ℝ, -2 ≤ c → c ≤ 2 → |c / m| ≤ 2 / m := fun c h1 h2 ↦ by
    rw [abs_div, abs_of_pos hmp]
    exact div_le_div_of_nonneg_right (abs_le.2 ⟨h1, h2⟩) hmp.le
  rcases le_or_gt (y + 1) m with h1 | h1
  · left
    rw [oddRampProfile_of_le _ h1, oddRampProfile_of_le y (by omega),
      oddRampProfile_of_le _ (by omega)]
    push_cast
    ring
  rcases lt_or_ge (4 * m) y with h7 | h7
  · left
    rw [oddRampProfile_of_le' hm _ (by omega), oddRampProfile_of_le' hm y h7.le,
      oddRampProfile_of_le' hm _ (by omega)]
    ring
  right
  rcases eq_or_lt_of_le (show m ≤ y by omega) with h2 | h2
  · subst h2
    refine ⟨le_rfl, by omega, ?_⟩
    rw [oddRampProfile_of_mem_Icc hm _ (by omega) (by omega), oddRampProfile_of_le _ le_rfl,
      oddRampProfile_of_le _ (by omega)]
    have e : (((m + 1 : ℤ) : ℝ) - (((m + 1 : ℤ) : ℝ) - m) ^ 2 / m) - 2 * (m : ℝ) +
        ((m - 1 : ℤ) : ℝ) = -1 / m := by
      push_cast
      field_simp
      ring
    rw [e]
    exact key _ (by norm_num) (by norm_num)
  refine ⟨h2.le, ?_⟩
  rcases le_or_gt (y + 1) (2 * m) with h3 | h3
  · refine ⟨by omega, ?_⟩
    rw [oddRampProfile_of_mem_Icc hm _ (by omega) h3,
      oddRampProfile_of_mem_Icc hm y h2.le (by omega),
      oddRampProfile_of_mem_Icc hm _ (by omega) (by omega)]
    have e : (((y + 1 : ℤ) : ℝ) - (((y + 1 : ℤ) : ℝ) - m) ^ 2 / m) -
        2 * ((y : ℝ) - ((y : ℝ) - m) ^ 2 / m) +
        (((y - 1 : ℤ) : ℝ) - (((y - 1 : ℤ) : ℝ) - m) ^ 2 / m) = -2 / m := by
      push_cast
      field_simp
      ring
    rw [e]
    exact key _ (by norm_num) (by norm_num)
  rcases eq_or_lt_of_le (show 2 * m ≤ y by omega) with h4 | h4
  · subst h4
    refine ⟨by omega, ?_⟩
    rw [oddRampProfile_of_mem_Icc' hm _ (by omega) (by omega),
      oddRampProfile_of_mem_Icc' hm _ le_rfl (by omega),
      oddRampProfile_of_mem_Icc hm _ (by omega) (by omega)]
    have e : ((4 : ℝ) * m - ((2 * m + 1 : ℤ) : ℝ)) ^ 2 / (4 * m) -
        2 * (((4 : ℝ) * m - ((2 * m : ℤ) : ℝ)) ^ 2 / (4 * m)) +
        (((2 * m - 1 : ℤ) : ℝ) - (((2 * m - 1 : ℤ) : ℝ) - m) ^ 2 / m) = -3 / 4 / m := by
      push_cast
      field_simp
      ring
    rw [e]
    exact key _ (by norm_num) (by norm_num)
  rcases le_or_gt (y + 1) (4 * m) with h5 | h5
  · refine ⟨by omega, ?_⟩
    rw [oddRampProfile_of_mem_Icc' hm _ (by omega) h5,
      oddRampProfile_of_mem_Icc' hm y h4.le (by omega),
      oddRampProfile_of_mem_Icc' hm _ (by omega) (by omega)]
    have e : ((4 : ℝ) * m - ((y + 1 : ℤ) : ℝ)) ^ 2 / (4 * m) -
        2 * (((4 : ℝ) * m - (y : ℝ)) ^ 2 / (4 * m)) +
        ((4 : ℝ) * m - ((y - 1 : ℤ) : ℝ)) ^ 2 / (4 * m) = 1 / 2 / m := by
      push_cast
      field_simp
      ring
    rw [e]
    exact key _ (by norm_num) (by norm_num)
  rcases eq_or_lt_of_le (show 4 * m ≤ y by omega) with h6 | h6
  · subst h6
    refine ⟨le_rfl, ?_⟩
    rw [oddRampProfile_of_le' hm _ (by omega), oddRampProfile_of_le' hm _ le_rfl,
      oddRampProfile_of_mem_Icc' hm _ (by omega) (by omega)]
    have e : (0 : ℝ) - 2 * 0 + ((4 : ℝ) * m - ((4 * m - 1 : ℤ) : ℝ)) ^ 2 / (4 * m) =
        1 / 4 / m := by
      push_cast
      field_simp
      ring
    rw [e]
    exact key _ (by norm_num) (by norm_num)
  · omega

/-- **The second difference of the odd ramp** is supported in `m ≤ |x| ≤ 4 m` and is at most
`2 / m`. -/
theorem oddRamp_secondDiff (hm : 1 ≤ m) (x : ℤ) :
    oddRamp m (x + 1) - 2 * oddRamp m x + oddRamp m (x - 1) = 0 ∨
      (m ≤ |x| ∧ |x| ≤ 4 * m ∧
        |oddRamp m (x + 1) - 2 * oddRamp m x + oddRamp m (x - 1)| ≤ 2 / m) := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · obtain ⟨y, rfl⟩ : ∃ y, x = -y := ⟨-x, by ring⟩
    have hy : 1 ≤ y := by omega
    rw [show -y + 1 = -(y - 1) by ring, show -y - 1 = -(y + 1) by ring, oddRamp_neg hm,
      oddRamp_neg hm, oddRamp_neg hm, oddRamp_of_nonneg _ (by omega),
      oddRamp_of_nonneg y (by omega), oddRamp_of_nonneg _ (by omega), abs_neg,
      abs_of_pos (by omega : 0 < y)]
    rcases oddRampProfile_secondDiff hm y hy with h0 | ⟨h1, h2, h3⟩
    · left
      linarith
    · right
      refine ⟨h1, h2, ?_⟩
      rw [show -oddRampProfile m (y - 1) - 2 * -oddRampProfile m y + -oddRampProfile m (y + 1) =
        -(oddRampProfile m (y + 1) - 2 * oddRampProfile m y + oddRampProfile m (y - 1)) by ring,
        abs_neg]
      exact h3
  · left
    rw [zero_add, zero_sub, oddRamp_one hm, oddRamp_zero hm, oddRamp_neg_one hm]
    ring
  · rw [oddRamp_of_nonneg _ (by omega), oddRamp_of_nonneg x h.le, oddRamp_of_nonneg _ (by omega),
      abs_of_pos h]
    exact oddRampProfile_secondDiff hm x h

/-- **The scale sum** `u_s(p, q) = ∑_{j < s} a_{8^j}(p) a_{8^j}(q)` of odd ramps. -/
noncomputable def rampSum (s : ℕ) (p q : ℤ) : ℝ :=
  ∑ j ∈ range s, oddRamp (8 ^ j) p * oddRamp (8 ^ j) q

theorem rampSum_comm (s : ℕ) (p q : ℤ) : rampSum s p q = rampSum s q p := by
  simp only [rampSum, mul_comm]

theorem rampSum_neg_right (s : ℕ) (p q : ℤ) : rampSum s p (-q) = -rampSum s p q := by
  rw [rampSum, rampSum, ← sum_neg_distrib]
  exact sum_congr rfl fun j _ ↦ by rw [oddRamp_neg (one_le_pow₀ (by norm_num)), mul_neg]

/-- **The scale sum vanishes beyond `8^s`.** -/
theorem rampSum_eq_zero_of_le_abs (s : ℕ) {p : ℤ} (hp : 8 ^ s ≤ |p|) (q : ℤ) :
    rampSum s p q = 0 := by
  refine sum_eq_zero fun j hj ↦ ?_
  have hjs : j + 1 ≤ s := mem_range.1 hj
  have h1 : (8 : ℤ) ^ (j + 1) ≤ 8 ^ s := pow_le_pow_right₀ (by norm_num) hjs
  rw [pow_succ] at h1
  have h2 := pow_pos (by norm_num : (0 : ℤ) < 8) j
  rw [oddRamp_eq_zero_of_le_abs (one_le_pow₀ (by norm_num)) p (by linarith), zero_mul]

/-- **One active scale**: every second difference of the scale sum in its first variable is at
most `5 / 2`, since at most one ramp has a nonzero second difference at `p`. -/
theorem abs_rampSum_secondDiff_le (s : ℕ) (p q : ℤ) :
    |rampSum s (p + 1) q - 2 * rampSum s p q + rampSum s (p - 1) q| ≤ 5 / 2 := by
  have hsplit : rampSum s (p + 1) q - 2 * rampSum s p q + rampSum s (p - 1) q =
      ∑ j ∈ range s, (oddRamp (8 ^ j) (p + 1) - 2 * oddRamp (8 ^ j) p +
        oddRamp (8 ^ j) (p - 1)) * oddRamp (8 ^ j) q := by
    simp only [rampSum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun j _ ↦ by ring
  rw [hsplit]
  have h8 : ∀ j : ℕ, (1 : ℤ) ≤ 8 ^ j := fun j ↦ one_le_pow₀ (by norm_num)
  by_cases hex : ∃ j ∈ range s, oddRamp (8 ^ j) (p + 1) - 2 * oddRamp (8 ^ j) p +
      oddRamp (8 ^ j) (p - 1) ≠ 0
  · obtain ⟨j₀, hj₀, hne⟩ := hex
    obtain ⟨hlo, hhi, hb⟩ := (oddRamp_secondDiff (h8 j₀) p).resolve_left hne
    rw [sum_eq_single_of_mem j₀ hj₀ fun j _ hj ↦ ?_]
    · rw [abs_mul]
      calc _ ≤ 2 / ((8 ^ j₀ : ℤ) : ℝ) * (5 / 4 * ((8 ^ j₀ : ℤ) : ℝ)) :=
            mul_le_mul hb (abs_oddRamp_le (h8 j₀) q) (abs_nonneg _) (by positivity)
        _ = 5 / 2 := by
            push_cast
            field_simp
            ring
    · rcases oddRamp_secondDiff (h8 j) p with h0 | ⟨hlo', hhi', -⟩
      · rw [h0, zero_mul]
      · exfalso
        rcases lt_or_gt_of_ne hj with hlt | hlt
        · have h1 : (8 : ℤ) ^ (j + 1) ≤ 8 ^ j₀ := pow_le_pow_right₀ (by norm_num) hlt
          rw [pow_succ] at h1
          have := pow_pos (by norm_num : (0 : ℤ) < 8) j
          linarith
        · have h1 : (8 : ℤ) ^ (j₀ + 1) ≤ 8 ^ j := pow_le_pow_right₀ (by norm_num) hlt
          rw [pow_succ] at h1
          have := pow_pos (by norm_num : (0 : ℤ) < 8) j₀
          linarith
  · simp only [not_exists, not_and, not_not] at hex
    rw [sum_eq_zero fun j hj ↦ by rw [hex j hj, zero_mul], abs_zero]
    norm_num

/-- **The mixed difference of the scale sum at the origin is `s`**: each ramp contributes
`(a(1) - a(0)) (a(0) - a(-1)) = 1`. -/
theorem rampSum_mixed (s : ℕ) :
    (rampSum s 1 0 - rampSum s 0 0) - (rampSum s 1 (-1) - rampSum s 0 (-1)) = s := by
  simp only [rampSum, ← sum_sub_distrib]
  rw [show (s : ℝ) = ∑ _j ∈ range s, (1 : ℝ) by simp]
  refine sum_congr rfl fun j _ ↦ ?_
  have h8 : (1 : ℤ) ≤ 8 ^ j := one_le_pow₀ (by norm_num)
  rw [oddRamp_one h8, oddRamp_zero h8, oddRamp_neg_one h8]
  ring

end Scalar

/-! ### Reading a function of `ℤ` on `ZMod n` -/

section Transfer

variable {n : ℕ} [NeZero n] {g : ℤ → ℝ} {R : ℤ}

/-- **A function on `ℤ` supported in `|p| < R` reads the same on `ZMod n` through `valMinAbs`
after a unit step**, if `2 R + 2 ≤ n`: no wrap-around is seen. -/
theorem apply_valMinAbs_add_one_and_sub_one (hg : ∀ p, R ≤ |p| → g p = 0)
    (hn : 2 * R + 2 ≤ n) (x : ZMod n) :
    g (x + 1).valMinAbs = g (x.valMinAbs + 1) ∧ g (x - 1).valMinAbs = g (x.valMinAbs - 1) := by
  have hI := ZMod.valMinAbs_mem_Ioc x
  rw [Set.mem_Ioc] at hI
  have hn1 : (1 : ℤ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne n)
  have hR : ∀ p : ℤ, R ≤ p ∨ R ≤ -p → g p = 0 := fun p h ↦
    hg p (h.elim (fun h ↦ h.trans (le_abs_self p)) fun h ↦ h.trans (neg_le_abs p))
  constructor
  · by_cases h : (x.valMinAbs + 1) * 2 ≤ n
    · rw [(ZMod.valMinAbs_spec _ _).2 ⟨by push_cast; rfl,
        Set.mem_Ioc.2 ⟨by linarith, h⟩⟩]
    · rw [not_le] at h
      rw [(ZMod.valMinAbs_spec (x + 1) (x.valMinAbs + 1 - n)).2 ⟨by
          push_cast
          rw [ZMod.natCast_self, sub_zero],
        Set.mem_Ioc.2 ⟨by linarith, by linarith⟩⟩,
        hR _ (Or.inr (by linarith)), hR _ (Or.inl (by linarith))]
  · by_cases h : -(n : ℤ) < (x.valMinAbs - 1) * 2
    · rw [(ZMod.valMinAbs_spec _ _).2 ⟨by push_cast; rfl,
        Set.mem_Ioc.2 ⟨h, by linarith⟩⟩]
    · rw [not_lt] at h
      rw [(ZMod.valMinAbs_spec (x - 1) (x.valMinAbs - 1 + n)).2 ⟨by
          push_cast
          rw [ZMod.natCast_self, add_zero],
        Set.mem_Ioc.2 ⟨by linarith, by linarith⟩⟩,
        hR _ (Or.inl (by linarith)), hR _ (Or.inr (by linarith))]

/-- **An odd function on `ℤ` supported in `|p| < R` stays odd on `ZMod n`** through
`valMinAbs`, if `2 R ≤ n` (the point `n / 2` is outside the support). -/
theorem apply_valMinAbs_neg (hg : ∀ p, R ≤ |p| → g p = 0) (hodd : ∀ p, g (-p) = -g p)
    (hn : 2 * R ≤ n) (q : ZMod n) : g (-q).valMinAbs = -g q.valMinAbs := by
  by_cases h : 2 * q.val = n
  · have hq : q.valMinAbs * 2 = n := (ZMod.valMinAbs_mul_two_eq_iff q).2 h
    have hqq : q + q = 0 := by
      calc q + q = ((2 * q.val : ℕ) : ZMod n) := by push_cast; rw [ZMod.natCast_zmod_val]; ring
        _ = 0 := by rw [h, ZMod.natCast_self]
    rw [neg_eq_of_add_eq_zero_left hqq, hg _ (by rw [abs_of_nonneg (by omega)]; omega), neg_zero]
  · rw [ZMod.valMinAbs_neg_of_ne_half h, hodd]

end Transfer

/-! ### The witness field on the torus -/

section Field

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n]

/-- **The witness field** `x ↦ u_s(x_{μ₁}, x_{μ₂})` on the torus `(ℤ/n)^ι`, read through
`valMinAbs`. -/
noncomputable def rampField (s : ℕ) (μ₁ μ₂ : ι) (x : ι → ZMod n) : ℝ :=
  rampSum s (x μ₁).valMinAbs (x μ₂).valMinAbs

theorem rampSum_eq_zero_of_le_abs_right (s : ℕ) (p : ℤ) {q : ℤ} (hq : 8 ^ s ≤ |q|) :
    rampSum s p q = 0 := by
  rw [rampSum_comm]
  exact rampSum_eq_zero_of_le_abs s hq p

variable {s : ℕ} {μ₁ μ₂ : ι}

omit [Fintype ι] [DecidableEq ι] [NeZero n] in
/-- Moving in a direction other than `μ₁, μ₂` does not change the witness field. -/
theorem rampField_add_of_eq_zero (x v : ι → ZMod n) (h₁ : v μ₁ = 0) (h₂ : v μ₂ = 0) :
    rampField s μ₁ μ₂ (x + v) = rampField s μ₁ μ₂ x := by
  simp only [rampField, Pi.add_apply, h₁, h₂, add_zero]

omit [Fintype ι] in
/-- **Unit steps along `μ₁` are unit steps of the first variable** (no wrap-around is seen). -/
theorem rampField_add_single_left (hμ : μ₁ ≠ μ₂) (hn : 2 * 8 ^ s + 2 ≤ (n : ℤ))
    (x : ι → ZMod n) :
    rampField s μ₁ μ₂ (x + Pi.single μ₁ 1) =
        rampSum s ((x μ₁).valMinAbs + 1) (x μ₂).valMinAbs ∧
      rampField s μ₁ μ₂ (x + -Pi.single μ₁ 1) =
        rampSum s ((x μ₁).valMinAbs - 1) (x μ₂).valMinAbs := by
  have h := apply_valMinAbs_add_one_and_sub_one (g := fun p ↦ rampSum s p (x μ₂).valMinAbs)
    (R := 8 ^ s) (fun p hp ↦ rampSum_eq_zero_of_le_abs s hp _) hn (x μ₁)
  simp only [rampField, Pi.add_apply, Pi.neg_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne' hμ, neg_zero, add_zero, ← sub_eq_add_neg]
  exact h

omit [Fintype ι] in
/-- **Unit steps along `μ₂` are unit steps of the second variable.** -/
theorem rampField_add_single_right (hμ : μ₁ ≠ μ₂) (hn : 2 * 8 ^ s + 2 ≤ (n : ℤ))
    (x : ι → ZMod n) :
    rampField s μ₁ μ₂ (x + Pi.single μ₂ 1) =
        rampSum s (x μ₁).valMinAbs ((x μ₂).valMinAbs + 1) ∧
      rampField s μ₁ μ₂ (x + -Pi.single μ₂ 1) =
        rampSum s (x μ₁).valMinAbs ((x μ₂).valMinAbs - 1) := by
  have h := apply_valMinAbs_add_one_and_sub_one (g := fun q ↦ rampSum s (x μ₁).valMinAbs q)
    (R := 8 ^ s) (fun q hq ↦ rampSum_eq_zero_of_le_abs_right s _ hq) hn (x μ₂)
  simp only [rampField, Pi.add_apply, Pi.neg_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne hμ, neg_zero, add_zero, ← sub_eq_add_neg]
  exact h

/-- **The Laplacian of the witness field is at most `5`**: only the directions `μ₁, μ₂`
contribute, each a second difference of one active ramp (`abs_rampSum_secondDiff_le`). -/
theorem abs_sum_rampField_secondDiff_le (hμ : μ₁ ≠ μ₂) (hn : 2 * 8 ^ s + 2 ≤ (n : ℤ))
    (x : ι → ZMod n) :
    |∑ μ, (2 * rampField s μ₁ μ₂ x - rampField s μ₁ μ₂ (x + Pi.single μ 1) -
      rampField s μ₁ μ₂ (x + -Pi.single μ 1))| ≤ 5 := by
  rw [Fintype.sum_eq_add μ₁ μ₂ hμ fun μ hμ' ↦ by
    rw [rampField_add_of_eq_zero x (Pi.single μ 1 : ι → ZMod n)
        (Pi.single_eq_of_ne' hμ'.1 _) (Pi.single_eq_of_ne' hμ'.2 _),
      rampField_add_of_eq_zero x (-Pi.single μ 1 : ι → ZMod n)
        (by rw [Pi.neg_apply, Pi.single_eq_of_ne' hμ'.1, neg_zero])
        (by rw [Pi.neg_apply, Pi.single_eq_of_ne' hμ'.2, neg_zero])]
    ring]
  obtain ⟨h1, h2⟩ := rampField_add_single_left (s := s) hμ hn x
  obtain ⟨h3, h4⟩ := rampField_add_single_right (s := s) hμ hn x
  rw [h1, h2, h3, h4]
  have e1 := abs_rampSum_secondDiff_le s (x μ₁).valMinAbs (x μ₂).valMinAbs
  have e2 := abs_rampSum_secondDiff_le s (x μ₂).valMinAbs (x μ₁).valMinAbs
  rw [rampSum_comm s ((x μ₂).valMinAbs + 1), rampSum_comm s (x μ₂).valMinAbs,
    rampSum_comm s ((x μ₂).valMinAbs - 1)] at e2
  have e : 2 * rampField s μ₁ μ₂ x - rampSum s ((x μ₁).valMinAbs + 1) (x μ₂).valMinAbs -
      rampSum s ((x μ₁).valMinAbs - 1) (x μ₂).valMinAbs +
      (2 * rampField s μ₁ μ₂ x - rampSum s (x μ₁).valMinAbs ((x μ₂).valMinAbs + 1) -
        rampSum s (x μ₁).valMinAbs ((x μ₂).valMinAbs - 1)) =
      -(rampSum s ((x μ₁).valMinAbs + 1) (x μ₂).valMinAbs -
          2 * rampSum s (x μ₁).valMinAbs (x μ₂).valMinAbs +
          rampSum s ((x μ₁).valMinAbs - 1) (x μ₂).valMinAbs) -
        (rampSum s (x μ₁).valMinAbs ((x μ₂).valMinAbs + 1) -
          2 * rampSum s (x μ₁).valMinAbs (x μ₂).valMinAbs +
          rampSum s (x μ₁).valMinAbs ((x μ₂).valMinAbs - 1)) := by
    simp only [rampField]
    ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_neg]
  linarith

/-- **The witness field has total sum zero** (odd in the coordinate `μ₂`). -/
theorem sum_rampField_eq_zero (hμ : μ₁ ≠ μ₂) (hn : 2 * 8 ^ s ≤ (n : ℤ)) :
    ∑ x : ι → ZMod n, rampField s μ₁ μ₂ x = 0 := by
  let σ : (ι → ZMod n) ≃ (ι → ZMod n) :=
    Equiv.piCongrRight fun μ ↦ if μ = μ₂ then Equiv.neg (ZMod n) else Equiv.refl (ZMod n)
  have hσ : ∀ x, rampField s μ₁ μ₂ (σ x) = -rampField s μ₁ μ₂ x := by
    intro x
    have e1 : σ x μ₁ = x μ₁ := by simp [σ, hμ]
    have e2 : σ x μ₂ = -x μ₂ := by simp [σ]
    simp only [rampField, e1, e2]
    exact apply_valMinAbs_neg (g := fun q ↦ rampSum s (x μ₁).valMinAbs q) (R := 8 ^ s)
      (fun q hq ↦ rampSum_eq_zero_of_le_abs_right s _ hq) (fun q ↦ rampSum_neg_right s _ q) hn
      (x μ₂)
  have h := Equiv.sum_comp σ (rampField s μ₁ μ₂)
  simp only [hσ, sum_neg_distrib] at h
  linarith

end Field

/-! ### Reading matrices on the coordinates of the torus -/

section Reindex

/-- A matrix read on a subtype of all columns acts as the matrix on the extended vector. -/
theorem submatrix_val_mulVec_of_forall {α β γ : Type*} [Fintype β] {p : β → Prop}
    [Fintype {x // p x}] (hp : ∀ x, p x) (M : Matrix α β ℂ) (f : γ → α) (w : {x // p x} → ℂ)
    (i : γ) : (M.submatrix f Subtype.val *ᵥ w) i = (M *ᵥ fun x ↦ w ⟨x, hp x⟩) (f i) := by
  simp only [mulVec, dotProduct, submatrix_apply]
  exact Fintype.sum_equiv (Equiv.subtypeUnivEquiv hp) _ _ fun _ ↦ rfl

/-- The column sums of a matrix read on a subtype of all rows are those of the matrix. -/
theorem vecMul_submatrix_val_of_forall {α β γ : Type*} [Fintype α] {p : α → Prop}
    [Fintype {x // p x}] (hp : ∀ x, p x) (M : Matrix α β ℂ) (f : γ → β) :
    (fun _ ↦ (1 : ℂ)) ᵥ* M.submatrix (Subtype.val : {x // p x} → α) f =
      fun z ↦ ((fun _ ↦ (1 : ℂ)) ᵥ* M) (f z) := by
  funext z
  simp only [vecMul, dotProduct, submatrix_apply]
  exact Fintype.sum_equiv (Equiv.subtypeUnivEquiv hp) _ _ fun _ ↦ rfl

/-- A vector `M w` has total sum zero if the column sums of `M` vanish. -/
theorem sum_mulVec_eq_zero_of_vecMul {α β : Type*} [Fintype α] [Fintype β] (M : Matrix α β ℂ)
    (h : (fun _ ↦ (1 : ℂ)) ᵥ* M = 0) (w : β → ℂ) : ∑ i, (M *ᵥ w) i = 0 := by
  have e : ∑ i, (M *ᵥ w) i = (fun _ ↦ (1 : ℂ)) ⬝ᵥ (M *ᵥ w) := by simp [dotProduct]
  rw [e, dotProduct_mulVec, h, zero_dotProduct]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ]

/-- The flat differences of a constant vanish. -/
theorem torusDiffMatrix_one_mulVec_const :
    torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) *ᵥ (fun _ ↦ (1 : ℂ)) = 0 := by
  funext b
  have h := euclideanField_torusDiffMatrix_one_mulVec (fun _ : (ι → ZMod n) × κ ↦ (1 : ℂ))
    b.1.1 b.1.2
  have h2 : euclideanField (fun _ : (ι → ZMod n) × κ ↦ (1 : ℂ)) (b.1.1 + Pi.single b.1.2 1) -
      euclideanField (fun _ : (ι → ZMod n) × κ ↦ (1 : ℂ)) b.1.1 = 0 := by
    ext i
    simp [euclideanField]
  exact congrArg (fun w : EuclideanSpace ℂ κ ↦ w b.2) (h.trans h2)

/-- **The flat divergence has vanishing column sums**: `∑_x (Dᴴ w)(x) = 0`. -/
theorem vecMul_one_conjTranspose_torusDiffMatrix_one :
    (fun _ ↦ (1 : ℂ)) ᵥ* (torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))ᴴ = 0 := by
  funext b
  have h := congrFun (torusDiffMatrix_one_mulVec_const (ι := ι) (n := n) (κ := κ)) b
  simp only [mulVec, dotProduct, mul_one, Pi.zero_apply] at h
  simp only [vecMul, dotProduct, one_mul, conjTranspose_apply, Pi.zero_apply]
  rw [← star_sum, h, star_zero]

/-- **The flat divergence read on the `1`-form coordinates of the torus has vanishing column
sums.** -/
theorem vecMul_one_conjTranspose_torusDiffMatrix_one_bondOn_univ :
    (fun _ ↦ (1 : ℂ)) ᵥ* ((torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → _))ᴴ =
      0 := by
  rw [conjTranspose_submatrix]
  refine (vecMul_submatrix_val_of_forall
    (p := fun x : (ι → ZMod n) × κ ↦ x.1 ∈ (univ : Finset (ι → ZMod n)))
    (fun x ↦ mem_univ x.1) _ _).trans ?_
  rw [vecMul_one_conjTranspose_torusDiffMatrix_one]
  rfl

/-- `D Dᴴ` read on the `1`-form coordinates of the torus is `D Dᴴ` on all links. -/
theorem torusDiffMatrix_one_bondOn_univ_mul_conjTranspose_mulVec
    (A : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ) (b : BondOn (univ : Finset (ι → ZMod n)) κ) :
    (((torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → _) *
      ((torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → _))ᴴ) *ᵥ
        A) b =
      ((torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) *
        (torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))ᴴ) *ᵥ
        fun r ↦ A ⟨r, Or.inl (mem_univ _)⟩) b.1 := by
  rw [← mulVec_mulVec, submatrix_val_mulVec_of_forall
    (p := fun x : (ι → ZMod n) × κ ↦ x.1 ∈ (univ : Finset (ι → ZMod n))) (fun x ↦ mem_univ x.1),
    ← mulVec_mulVec]
  have e : (fun x : (ι → ZMod n) × κ ↦ (((torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → _))ᴴ *ᵥ
        A) ⟨x, mem_univ x.1⟩) =
      (torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))ᴴ *ᵥ
        fun r ↦ A ⟨r, Or.inl (mem_univ _)⟩ := by
    funext x
    rw [conjTranspose_submatrix]
    exact submatrix_val_mulVec_of_forall
      (p := fun r : ((ι → ZMod n) × ι) × κ ↦ r.1.1 ∈ (univ : Finset (ι → ZMod n)) ∨
        r.1.1 + Pi.single r.1.2 1 ∈ (univ : Finset (ι → ZMod n))) (fun _ ↦ Or.inl (mem_univ _))
      _ (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → _) A
      ⟨x, mem_univ x.1⟩
  rw [e]

omit [DecidableEq κ] in
/-- A matrix read on the `1`-form coordinates of the torus (columns) acts on the extension. -/
theorem submatrix_id_bondOn_univ_mulVec {m : Type*} (M : Matrix m (((ι → ZMod n) × ι) × κ) ℂ)
    (A : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ) :
    M.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) *ᵥ A =
      M *ᵥ fun r ↦ A ⟨r, Or.inl (mem_univ _)⟩ :=
  funext fun i ↦ submatrix_val_mulVec_of_forall
    (p := fun r : ((ι → ZMod n) × ι) × κ ↦ r.1.1 ∈ (univ : Finset (ι → ZMod n)) ∨
      r.1.1 + Pi.single r.1.2 1 ∈ (univ : Finset (ι → ZMod n))) (fun _ ↦ Or.inl (mem_univ _))
    M id A i

omit [DecidableEq κ] in
/-- A matrix read on the `1`-form coordinates of the torus acts on the extension. -/
theorem submatrix_bondOn_univ_mulVec
    (M : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    (A : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ) (b : BondOn (univ : Finset (ι → ZMod n)) κ) :
    (M.submatrix (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) Subtype.val *ᵥ A) b =
      (M *ᵥ fun r ↦ A ⟨r, Or.inl (mem_univ _)⟩) b.1 :=
  submatrix_val_mulVec_of_forall
    (p := fun r : ((ι → ZMod n) × ι) × κ ↦ r.1.1 ∈ (univ : Finset (ι → ZMod n)) ∨
      r.1.1 + Pi.single r.1.2 1 ∈ (univ : Finset (ι → ZMod n))) (fun _ ↦ Or.inl (mem_univ _))
    M Subtype.val A b

end Reindex

/-! ### The one-cell torus -/

section OneCell

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L k : ℕ} [NeZero (L ^ k)]

omit [Fintype ι] [LinearOrder ι] in
/-- On the torus of side `L^k` every block of level `k` is the torus. -/
theorem blockCorner_pow_eq_zero (x : ι → ZMod (L ^ k)) : blockCorner L k x = 0 := by
  funext μ
  simp [blockCorner, Nat.div_eq_of_lt (ZMod.val_lt (x μ))]

/-- On the one-cell torus every site has the corner `0`. -/
theorem layerCorner_const_univ_eq_zero (x : ι → ZMod (L ^ k)) :
    layerCorner L k (fun _ ↦ (univ : Finset (ι → ZMod (L ^ k)))) x = 0 := by
  rw [layerCorner_const_univ, blockCorner_pow_eq_zero]

/-- **The line sums of a `1`-form with vanishing component sums vanish on the one-cell torus**:
the only bonds of the levels are of level `k`, their blocks are the torus and their lines wrap
around it. -/
theorem levelLineSumMatrix_const_univ_mulVec_eq_zero (o : List ι)
    (v : ((ι → ZMod (L ^ k)) × ι) × Unit → ℂ) (hv : ∀ μ, ∑ x, v ((x, μ), ()) = 0) :
    levelLineSumMatrix univ o L k (fun _ ↦ (univ : Finset (ι → ZMod (L ^ k))))
      (1 : LatticeLink (ι → ZMod (L ^ k)) ι →
        unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)) *ᵥ v = 0 := by
  funext b
  obtain ⟨⟨⟨⟨j, y⟩, μ⟩, hb⟩, ⟨⟩⟩ := b
  rw [levelLineSumMatrix_mulVec, levelLineSum_one_apply]
  have hj : (j : ℕ) = k := by
    rcases hb.2.2.2.1 with h | h <;> rw [layer_const_univ] at h <;> exact h.symm
  have hy : y = 0 := by
    have h := hb.1
    simp only at h
    rw [hj, blockCorner_pow_eq_zero] at h
    exact h.symm
  have hfilter : univ.filter (fun x : ι → ZMod (L ^ k) ↦ blockCorner L (j : ℕ) x = y) = univ := by
    ext x
    simp only [mem_filter, mem_univ, true_and, iff_true]
    rw [hj, blockCorner_pow_eq_zero, hy]
  simp only
  rw [hfilter, hj, sum_comm, Pi.zero_apply]
  refine sum_eq_zero fun t _ ↦ ?_
  rw [← hv μ]
  exact Equiv.sum_comp (Equiv.addRight (t • (Pi.single μ 1 : ι → ZMod (L ^ k))))
    (fun x ↦ v ((x, μ), ()))

/-- **The Landau projection fixes the fields of total sum zero on the one-cell torus**: by
`multiscaleLandauProjection_mulVec_eq_self_iff` it suffices that `g = Δ λ` with `Q′ λ = 0`; the
field `λ = G′ g` has `Q′ λ = 0` because the total sum of `g = G′⁻¹ λ = Δ λ + Q′* W Q′ λ` is
`#sites · W · (Q′ λ)` (one cell, one corner). -/
theorem multiscaleLandauProjection_const_univ_mulVec_eq_self [Nonempty ι] (hL : 1 ≤ L)
    {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (g : {x : (ι → ZMod (L ^ k)) × Unit // x.1 ∈ (univ : Finset (ι → ZMod (L ^ k)))} → ℂ)
    (hg : ∑ y, g y = 0) :
    multiscaleLandauProjection univ L k (fun _ ↦ (univ : Finset (ι → ZMod (L ^ k))))
      (1 : LatticeLink (ι → ZMod (L ^ k)) ι →
        unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))
      (layerCellSumMatrix o L k (fun _ ↦ univ) 1) 1 *ᵥ g = g := by
  classical
  set Ω : ℕ → Finset (ι → ZMod (L ^ k)) := fun _ ↦ univ with hΩ
  have hgeom : IsMultiscaleGeometry L k Ω := isMultiscaleGeometry_const_univ hL dvd_rfl
  have hQ : IsCellAverage L k Ω (1 : LatticeLink (ι → ZMod (L ^ k)) ι →
      unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))
      (layerCellSumMatrix o L k Ω 1) 1 (cellBound (Fintype.card ι) (1 / 2) 1 0) :=
    isCellAverage_layerCellSumMatrix hgeom ho ho' le_rfl
      (fun c _ p _ ↦ by rw [zero_div]; simp [plaquetteHolonomy, squareHolonomy])
      (by norm_num) (by norm_num) zero_le_one
  have hB := isUnit_multiscaleOperatorOn hgeom zero_le_one (cellBound_one_pos one_pos) hQ univ
  have hK := isUnit_cornerGreenSq_layerCellSumMatrix univ hB
  have hsupp : ∀ b y, layerCellSumMatrix (κ := Unit) o L k Ω 1 b y ≠ 0 →
      layerCorner L k Ω y.1 = b.1 := fun b y h ↦ layerCellSumMatrix_apply_ne_zero h
  rw [multiscaleLandauProjection_mulVec_eq_self_iff hgeom hsupp univ (fun _ _ ↦ mem_univ _) hB hK]
  have hBeq := multiscaleOperatorOn_eq_add (U := 1) (a := 1) hgeom hsupp univ
    (fun _ _ ↦ mem_univ _)
  set B := multiscaleOperatorOn (κ := Unit) univ L k Ω 1
    (layerCellSumMatrix (κ := Unit) o L k Ω 1) 1 with hBdef
  set QS := averageOn univ L k Ω (layerCellSumMatrix (κ := Unit) o L k Ω 1) with hQS
  set W := cornerWeight (κ := Unit) univ L k Ω 1 with hW
  set l := B⁻¹ *ᵥ g with hl
  have hBl : B *ᵥ l = g := by
    rw [hl, mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hB), one_mulVec]
  have hΔ : (fun _ ↦ (1 : ℂ)) ᵥ* laplacianOn univ (1 : LatticeLink (ι → ZMod (L ^ k)) ι →
      unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)) = 0 := by
    rw [laplacianOn, vecMul_submatrix_val_of_forall (fun x ↦ mem_univ _), ← vecMul_vecMul,
      vecMul_one_conjTranspose_torusDiffMatrix_one, zero_vecMul]
    rfl
  have hc0 : ∀ c : CornerIndex L k Ω univ Unit, c.1.1 = 0 := fun c ↦
    c.2.1.symm.trans (layerCorner_const_univ_eq_zero c.1.1)
  have : Subsingleton (CornerIndex L k Ω univ Unit) :=
    ⟨fun c c' ↦ Subtype.ext (Prod.ext ((hc0 c).trans (hc0 c').symm) rfl)⟩
  let c₀ : CornerIndex L k Ω univ Unit :=
    ⟨(0, ()), (layerCorner_const_univ_eq_zero 0), mem_univ _⟩
  have hentry : ∀ c y, QS c y = 1 := by
    intro c y
    rw [hQS, averageOn, submatrix_apply, layerCellSumMatrix_one_apply,
      layerCorner_const_univ_eq_zero, hc0 c, ite_eq_left rfl]
  set N : ℂ := ((Fintype.card {x : (ι → ZMod (L ^ k)) × Unit //
    x.1 ∈ (univ : Finset (ι → ZMod (L ^ k)))} : ℕ) : ℂ) with hN
  have hN0 : N ≠ 0 := by
    have : Nonempty {x : (ι → ZMod (L ^ k)) × Unit // x.1 ∈ (univ : Finset (ι → ZMod (L ^ k)))} :=
      ⟨⟨(0, ()), mem_univ _⟩⟩
    rw [hN, Nat.cast_ne_zero]
    exact Fintype.card_ne_zero
  have hcol : (fun _ ↦ (1 : ℂ)) ᵥ* QSᴴ = fun _ ↦ N := by
    funext c
    simp only [vecMul, dotProduct, conjTranspose_apply, hentry, star_one, sum_const,
      card_univ, nsmul_eq_mul, mul_one, hN]
  have hsum : (0 : ℂ) = N * ((((cellWeight L k Ω 1 c₀.1.1 : ℝ) : ℂ)) * (QS *ᵥ l) c₀) := by
    have h1 := congrArg (fun w ↦ ∑ y, w y) hBl
    rw [hg, hBeq, add_mulVec] at h1
    simp only [Pi.add_apply, sum_add_distrib] at h1
    rw [sum_mulVec_eq_zero_of_vecMul _ hΔ, zero_add, ← mulVec_mulVec] at h1
    rw [← h1]
    have e : ∑ y, (QSᴴ *ᵥ (W *ᵥ (QS *ᵥ l))) y = (fun _ ↦ (1 : ℂ)) ⬝ᵥ (QSᴴ *ᵥ
        (W *ᵥ (QS *ᵥ l))) := by simp [dotProduct]
    rw [← mulVec_mulVec, e, dotProduct_mulVec, hcol, hW, cornerWeight]
    simp only [dotProduct, mulVec_diagonal, Fintype.sum_subsingleton _ c₀]
  have hQl : QS *ᵥ l = 0 := by
    have hw : (((cellWeight L k Ω 1 c₀.1.1 : ℝ) : ℂ)) ≠ 0 := by
      rw [Complex.ofReal_ne_zero, cellWeight]
      exact (div_pos one_pos (pow_pos (layerScale_pos hL _) _)).ne'
    funext c
    rw [Subsingleton.elim c c₀, Pi.zero_apply]
    rcases mul_eq_zero.1 hsum.symm with h | h
    · exact absurd h hN0
    · exact (mul_eq_zero.1 h).resolve_left hw
  refine ⟨l, hQl, ?_⟩
  rw [← hBl, hBeq, add_mulVec, ← mulVec_mulVec, hQl, mulVec_zero, add_zero]

end OneCell

/-! ### The flat operators at one colour -/

section Colour

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n]

/-- **`½ C* C + D D*` at one colour is the lattice Laplacian of each component.** -/
theorem half_curl_add_diff_one_mulVec_unit (v : ((ι → ZMod n) × ι) × Unit → ℂ)
    (x : ι → ZMod n) (ν : ι) :
    ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n))
        (1 : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
        covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1) +
      torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)) *
        (torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ) *ᵥ v) ((x, ν), ()) =
      ∑ μ, (2 * v ((x, ν), ()) - v ((x + Pi.single μ 1, ν), ()) -
        v ((x + -Pi.single μ 1, ν), ())) := by
  have h := congrArg (fun w : EuclideanSpace ℂ Unit ↦ w ())
    (euclideanField_half_curl_add_diff_one_mulVec v x ν)
  simp only [LatticeResolvent.latticeLaplacianCLM_apply] at h
  refine h.trans ?_
  simp [euclideanField, two_mul]

/-- The flat difference at one colour: `(D w)(x, μ) = w(x + e_μ) - w(x)`. -/
theorem torusDiffMatrix_one_mulVec_unit (w : (ι → ZMod n) × Unit → ℂ) (x : ι → ZMod n) (μ : ι) :
    (torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)) *ᵥ w) ((x, μ), ()) =
      w (x + Pi.single μ 1, ()) - w (x, ()) := by
  have h := congrArg (fun v : EuclideanSpace ℂ Unit ↦ v ())
    (euclideanField_torusDiffMatrix_one_mulVec w x μ)
  simpa [euclideanField] using h

/-- The flat divergence at one colour: `(Dᴴ w)(y) = ∑_μ (w(y - e_μ, μ) - w(y, μ))`. -/
theorem conjTranspose_torusDiffMatrix_one_mulVec_unit (w : ((ι → ZMod n) × ι) × Unit → ℂ)
    (y : ι → ZMod n) :
    ((torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *ᵥ w) (y, ()) =
      ∑ μ, (w ((y - Pi.single μ 1, μ), ()) - w ((y, μ), ())) := by
  have h := congrArg (fun v : EuclideanSpace ℂ Unit ↦ v ())
    (euclideanField_conjTranspose_covariantDiffMatrix_mulVec (fun μ ↦ (Pi.single μ 1 :
      ι → ZMod n)) 1 w y)
  simpa [euclideanField] using h

end Colour

/-! ### The counterexample -/

section Main

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

attribute [local instance] instDecidableEqLevelBondRows

theorem valMinAbs_one_and_neg_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    (1 : ZMod n).valMinAbs = 1 ∧ (-1 : ZMod n).valMinAbs = -1 := by
  constructor
  · rw [ZMod.valMinAbs_spec]
    exact ⟨by simp, Set.mem_Ioc.2 ⟨by omega, by omega⟩⟩
  · rw [ZMod.valMinAbs_spec]
    exact ⟨by simp, Set.mem_Ioc.2 ⟨by omega, by omega⟩⟩

/-- **The curl part `Δ₁ = ½ C* C` of the flat Green operator is not bounded in the supremum norm**
(GAP-165, CMP 102b (165)): on the one-cell torus `n = L^k` (every domain the torus, one colour),
for every `s` with `8^{s+1} ≤ L^k` there is a `1`-form `A₀` with vanishing line sums (`𝒬₁ A₀ = 0`,
so `G̃ (𝒯 A₀) = 𝒯⁻¹ (𝒯 A₀) = A₀`), on which `𝒯 = Δ₁ + 𝒟 ℛ 𝒟ᴴ + 𝒬₁ᴴ W 𝒬₁` is the componentwise
Laplacian `Δ₁ + 𝒟 𝒟ᴴ`, with `|𝒯 A₀| ≤ 5` and `|Δ₁ A₀| ≥ s` at one bond. Witness
`A₀(x, ν) = [ν = μ₂] u_s(x_{μ₁}, x_{μ₂})`; the large value is the mixed difference at `(0, μ₁)`. -/
theorem exists_mulVec_le_and_le_norm_half_curl_mulVec {L : ℕ} (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a)
    {μ₁ μ₂ : ι} (hμ : μ₁ ≠ μ₂) (s k : ℕ) (hk : 8 ^ (s + 1) ≤ L ^ k) [NeZero (L ^ k)]
    {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) :
    let Ω : ℕ → Finset (ι → ZMod (L ^ k)) := fun _ ↦ univ
    let U : LatticeLink (ι → ZMod (L ^ k)) ι →
      unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit) := 1
    let T := multiscaleOneFormOperator univ L k Ω U (layerCellSumMatrix o L k Ω U)
      (levelLineSumMatrix univ o L k Ω U) a
    let Q₁ := (levelLineSumMatrix univ o L k Ω U).submatrix id
      (Subtype.val : BondOn (univ : Finset (ι → ZMod (L ^ k))) Unit → _)
    let Δ₁ := ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (fun μ ↦
        (Pi.single μ 1 : ι → ZMod (L ^ k))) U)ᴴ *
      covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod (L ^ k))) U))).submatrix
        (Subtype.val : BondOn (univ : Finset (ι → ZMod (L ^ k))) Unit → _) Subtype.val
    let 𝒟 := (torusDiffMatrix U).submatrix
      (Subtype.val : BondOn (univ : Finset (ι → ZMod (L ^ k))) Unit → _)
      (Subtype.val : {x : (ι → ZMod (L ^ k)) × Unit //
        x.1 ∈ (univ : Finset (ι → ZMod (L ^ k)))} → _)
    ∃ A₀ : BondOn (univ : Finset (ι → ZMod (L ^ k))) Unit → ℂ,
      Q₁ *ᵥ A₀ = 0 ∧ T *ᵥ A₀ = (Δ₁ + 𝒟 * 𝒟ᴴ) *ᵥ A₀ ∧ (∀ b, ‖(T *ᵥ A₀) b‖ ≤ 5) ∧
        ∃ b, (s : ℝ) ≤ ‖(Δ₁ *ᵥ A₀) b‖ := by
  intro Ω U T Q₁ Δ₁ 𝒟
  classical
  have : Nonempty ι := ⟨μ₁⟩
  have hL1 : 1 ≤ L := by omega
  have hgeom : IsMultiscaleGeometry L k Ω := isMultiscaleGeometry_const_univ hL1 dvd_rfl
  have hn : 2 * 8 ^ s + 2 ≤ ((L ^ k : ℕ) : ℤ) := by
    have h1 : (8 : ℤ) ^ (s + 1) ≤ ((L ^ k : ℕ) : ℤ) := by exact_mod_cast hk
    have h8 : (1 : ℤ) ≤ 8 ^ s := one_le_pow₀ (by norm_num)
    rw [pow_succ] at h1
    linarith
  have hn3 : 3 ≤ L ^ k := by
    have h8 : (1 : ℤ) ≤ 8 ^ s := one_le_pow₀ (by norm_num)
    have : (3 : ℤ) ≤ ((L ^ k : ℕ) : ℤ) := by linarith
    exact_mod_cast this
  let F : (ι → ZMod (L ^ k)) → ℝ := rampField s μ₁ μ₂
  let v : ((ι → ZMod (L ^ k)) × ι) × Unit → ℂ :=
    fun b ↦ if b.1.2 = μ₂ then ((F b.1.1 : ℝ) : ℂ) else 0
  let A₀ : BondOn (univ : Finset (ι → ZMod (L ^ k))) Unit → ℂ := fun b ↦ v b.1
  have hv : ∀ μ, ∑ x, v ((x, μ), ()) = 0 := by
    intro μ
    by_cases h : μ = μ₂
    · simp only [v, F, h, ite_true]
      rw [← Complex.ofReal_sum, sum_rampField_eq_zero hμ (by linarith), Complex.ofReal_zero]
    · simp only [v, h, ite_false, sum_const_zero]
  have hQ : Q₁ *ᵥ A₀ = 0 :=
    (submatrix_id_bondOn_univ_mulVec _ A₀).trans
      (levelLineSumMatrix_const_univ_mulVec_eq_zero o v hv)
  have hgsum := sum_mulVec_eq_zero_of_vecMul _
    (vecMul_one_conjTranspose_torusDiffMatrix_one_bondOn_univ (n := L ^ k) (κ := Unit)) A₀
  have hR : multiscaleLandauProjection univ L k Ω U (layerCellSumMatrix o L k Ω U) 1 *ᵥ
      (𝒟ᴴ *ᵥ A₀) = 𝒟ᴴ *ᵥ A₀ :=
    multiscaleLandauProjection_const_univ_mulVec_eq_self hL1 ho ho' _ hgsum
  have hQc : IsCellAverage L k Ω (1 : LatticeLink (ι → ZMod (L ^ k)) ι →
      unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))
      (layerCellSumMatrix o L k Ω 1) a (cellBound (Fintype.card ι) (1 / 2) a 0) :=
    isCellAverage_layerCellSumMatrix hgeom ho ho' le_rfl
      (fun c _ p _ ↦ by rw [zero_div]; simp [plaquetteHolonomy, squareHolonomy])
      (by norm_num) (by norm_num) ha.le
  have hB₀ := isUnit_multiscaleOperatorOn hgeom ha.le (cellBound_one_pos ha) hQc univ
  have hgauge : T = Δ₁ + 𝒟 * multiscaleLandauProjection univ L k Ω U
      (layerCellSumMatrix o L k Ω U) 1 * 𝒟ᴴ +
      Q₁ᴴ * diagonal (fun b : LevelBond (univ : Finset (ι → ZMod (L ^ k))) L k Ω × Unit ↦
        ((levelBondWeight (Fintype.card ι) L b.1.1.1.1 a : ℝ) : ℂ)) * Q₁ :=
    multiscaleOneFormOperator_one_eq_gaugeForm hgeom ho ho' ha.le (cellBound_one_pos ha) hQc
      (isUnit_cornerGreenSq_layerCellSumMatrix univ hB₀) fun _ ↦ Iff.rfl
  have hT : T *ᵥ A₀ = (Δ₁ + 𝒟 * 𝒟ᴴ) *ᵥ A₀ := by
    rw [hgauge]
    simp only [add_mulVec, ← mulVec_mulVec]
    rw [hQ, hR, mulVec_zero, mulVec_zero, add_zero]
  have hfull : ∀ (x : ι → ZMod (L ^ k)) (ν : ι) (hb : x ∈ univ ∨ x + Pi.single ν 1 ∈ univ),
      ((Δ₁ + 𝒟 * 𝒟ᴴ) *ᵥ A₀) ⟨((x, ν), ()), hb⟩ = ∑ μ, (2 * v ((x, ν), ()) -
        v ((x + Pi.single μ 1, ν), ()) - v ((x + -Pi.single μ 1, ν), ())) := by
    intro x ν hb
    rw [add_mulVec, Pi.add_apply]
    have h1 := submatrix_bondOn_univ_mulVec ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix
      (fun μ ↦ (Pi.single μ 1 : ι → ZMod (L ^ k))) U)ᴴ *
        covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod (L ^ k))) U))) A₀
          ⟨((x, ν), ()), hb⟩
    have h2 := torusDiffMatrix_one_bondOn_univ_mul_conjTranspose_mulVec A₀ ⟨((x, ν), ()), hb⟩
    rw [show (Δ₁ *ᵥ A₀) ⟨((x, ν), ()), hb⟩ = _ from h1,
      show ((𝒟 * 𝒟ᴴ) *ᵥ A₀) ⟨((x, ν), ()), hb⟩ = _ from h2, ← Pi.add_apply, ← add_mulVec]
    exact half_curl_add_diff_one_mulVec_unit _ x ν
  have hbound : ∀ b, ‖(T *ᵥ A₀) b‖ ≤ 5 := by
    rintro ⟨⟨⟨x, ν⟩, ⟨⟩⟩, hb⟩
    rw [hT, hfull]
    by_cases hν : ν = μ₂
    · have e : ∑ μ, (2 * v ((x, ν), ()) - v ((x + Pi.single μ 1, ν), ()) -
          v ((x + -Pi.single μ 1, ν), ())) = ((∑ μ, (2 * F x - F (x + Pi.single μ 1) -
            F (x + -Pi.single μ 1)) : ℝ) : ℂ) := by
        simp only [v, hν, ite_true, Complex.ofReal_sum, Complex.ofReal_sub, Complex.ofReal_mul,
          Complex.ofReal_ofNat]
      rw [e, Complex.norm_real, Real.norm_eq_abs]
      exact abs_sum_rampField_secondDiff_le hμ hn x
    · have e : ∑ μ, (2 * v ((x, ν), ()) - v ((x + Pi.single μ 1, ν), ()) -
          v ((x + -Pi.single μ 1, ν), ())) = 0 := by
        simp [v, hν]
      rw [e, norm_zero]
      norm_num
  -- the large value: the mixed difference at `(0, μ₁)`
  let b₀ : BondOn (univ : Finset (ι → ZMod (L ^ k))) Unit := ⟨((0, μ₁), ()), Or.inl (mem_univ _)⟩
  have hdiv : ∀ y : ι → ZMod (L ^ k), ((torusDiffMatrix (1 : LatticeLink (ι → ZMod (L ^ k)) ι →
      unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *ᵥ v) (y, ()) =
      ((F (y - Pi.single μ₂ 1) - F y : ℝ) : ℂ) := by
    intro y
    rw [conjTranspose_torusDiffMatrix_one_mulVec_unit,
      Fintype.sum_eq_single μ₂ fun μ hμ' ↦ by simp [v, hμ']]
    simp [v]
  have h0 : ((Δ₁ + 𝒟 * 𝒟ᴴ) *ᵥ A₀) b₀ = 0 := by
    rw [hfull]
    simp [v, hμ]
  have h2 : ((𝒟 * 𝒟ᴴ) *ᵥ A₀) b₀ = ((F (Pi.single μ₁ 1 - Pi.single μ₂ 1) - F (Pi.single μ₁ 1) -
      (F (-Pi.single μ₂ 1) - F 0) : ℝ) : ℂ) := by
    refine (torusDiffMatrix_one_bondOn_univ_mul_conjTranspose_mulVec A₀ b₀).trans ?_
    rw [← mulVec_mulVec]
    change (torusDiffMatrix (1 : LatticeLink (ι → ZMod (L ^ k)) ι →
      unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)) *ᵥ
        ((torusDiffMatrix 1)ᴴ *ᵥ v)) ((0, μ₁), ()) = _
    rw [torusDiffMatrix_one_mulVec_unit, hdiv, hdiv, zero_add, zero_sub]
    push_cast
    ring
  have hv1 := valMinAbs_one_and_neg_one hn3
  have hF1 : F (Pi.single μ₁ 1 - Pi.single μ₂ 1) = rampSum s 1 (-1) := by
    simp only [F, rampField, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hμ,
      Pi.single_eq_of_ne' hμ, sub_zero, zero_sub, hv1.1, hv1.2]
  have hF2 : F (Pi.single μ₁ 1) = rampSum s 1 0 := by
    simp only [F, rampField, Pi.single_eq_same, Pi.single_eq_of_ne' hμ, hv1.1,
      ZMod.valMinAbs_zero]
  have hF3 : F (-Pi.single μ₂ 1) = rampSum s 0 (-1) := by
    simp only [F, rampField, Pi.neg_apply, Pi.single_eq_same, Pi.single_eq_of_ne hμ, neg_zero,
      hv1.2, ZMod.valMinAbs_zero]
  have hF4 : F 0 = rampSum s 0 0 := by
    simp only [F, rampField, Pi.zero_apply, ZMod.valMinAbs_zero]
  have hval : (Δ₁ *ᵥ A₀) b₀ = ((s : ℝ) : ℂ) := by
    have hsplit : (Δ₁ *ᵥ A₀) b₀ = ((Δ₁ + 𝒟 * 𝒟ᴴ) *ᵥ A₀) b₀ - ((𝒟 * 𝒟ᴴ) *ᵥ A₀) b₀ := by
      rw [add_mulVec, Pi.add_apply, add_sub_cancel_right]
    rw [hsplit, h0, h2, hF1, hF2, hF3, hF4, ← rampSum_mixed s]
    push_cast
    ring
  refine ⟨A₀, hQ, hT, hbound, b₀, ?_⟩
  rw [hval, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg s)]

/-- **No uniform supremum bound for `∂*∂ 𝒯⁻¹`** (CMP 102b (165), GAP-165): there is no `C` with
`|Δ₁ 𝒯⁻¹ J| ≤ C` for every source `|J| ≤ 1` on every one-cell torus `(ℤ/L^k)^ι` (`d ≥ 2`): the
witness `J = 𝒯 A₀ / 5` of `exists_mulVec_le_and_le_norm_half_curl_mulVec` gives `|Δ₁ 𝒯⁻¹ J| ≥ s/5`
with `8^{s+1} ≤ L^k`. -/
theorem not_exists_forall_norm_half_curl_inv_mulVec_le {L : ℕ} (hL : 2 ≤ L) {a : ℝ}
    (ha : 0 < a) {μ₁ μ₂ : ι} (hμ : μ₁ ≠ μ₂) {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) :
    ¬ ∃ C : ℝ, ∀ (k : ℕ) [NeZero (L ^ k)],
      let Ω : ℕ → Finset (ι → ZMod (L ^ k)) := fun _ ↦ univ
      let U : LatticeLink (ι → ZMod (L ^ k)) ι →
        unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit) := 1
      let T := multiscaleOneFormOperator univ L k Ω U (layerCellSumMatrix o L k Ω U)
        (levelLineSumMatrix univ o L k Ω U) a
      let Δ₁ := ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (fun μ ↦
          (Pi.single μ 1 : ι → ZMod (L ^ k))) U)ᴴ *
        covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod (L ^ k))) U))).submatrix
          (Subtype.val : BondOn (univ : Finset (ι → ZMod (L ^ k))) Unit → _) Subtype.val
      ∀ J : BondOn (univ : Finset (ι → ZMod (L ^ k))) Unit → ℂ, (∀ b, ‖J b‖ ≤ 1) →
        ∀ b, ‖(Δ₁ *ᵥ (T⁻¹ *ᵥ J)) b‖ ≤ C := by
  rintro ⟨C, hC⟩
  obtain ⟨s, hs⟩ : ∃ s : ℕ, 5 * C < s := exists_nat_gt (5 * C)
  have hk : 8 ^ (s + 1) ≤ L ^ (3 * (s + 1)) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left ((show 8 = 2 ^ 3 by norm_num).trans_le
      (Nat.pow_le_pow_left hL 3)) _
  have : NeZero (L ^ (3 * (s + 1))) := ⟨pow_ne_zero _ (by omega)⟩
  obtain ⟨A₀, hQ, -, hbd, b₀, hb₀⟩ :=
    exists_mulVec_le_and_le_norm_half_curl_mulVec hL ha hμ s _ hk ho ho'
  have : Nonempty ι := ⟨μ₁⟩
  obtain ⟨ϱ₀, Hpos⟩ :=
    exists_posDef_multiscaleOneFormOperator_one (ι := ι) (by omega : 1 ≤ L) ha
  have hpos := Hpos ϱ₀ le_rfl (L ^ (3 * (s + 1))) (3 * (s + 1)) (fun _ ↦ univ) o
    (isMultiscaleGeometry_const_univ (by omega) dvd_rfl) ho ho'
    (fun _ _ _ x hx ↦ absurd (mem_univ x) hx) Unit
  have hdet := (isUnit_iff_isUnit_det _).1 hpos.isUnit
  have hJ := hC (3 * (s + 1)) ((5 : ℂ)⁻¹ • (multiscaleOneFormOperator (κ := Unit) univ L
    (3 * (s + 1))
    (fun _ ↦ univ) 1 (layerCellSumMatrix o L (3 * (s + 1)) (fun _ ↦ univ) 1)
    (levelLineSumMatrix univ o L (3 * (s + 1)) (fun _ ↦ univ) 1) a *ᵥ A₀)) (fun b ↦ by
      rw [Pi.smul_apply, norm_smul, norm_inv, Complex.norm_ofNat]
      linarith [hbd b]) b₀
  have hinv : (multiscaleOneFormOperator (κ := Unit) univ L (3 * (s + 1))
      (fun _ ↦ univ) 1 (layerCellSumMatrix o L (3 * (s + 1)) (fun _ ↦ univ) 1)
      (levelLineSumMatrix univ o L (3 * (s + 1)) (fun _ ↦ univ) 1) a)⁻¹ *ᵥ ((5 : ℂ)⁻¹ •
      (multiscaleOneFormOperator (κ := Unit) univ L (3 * (s + 1))
      (fun _ ↦ univ) 1 (layerCellSumMatrix o L (3 * (s + 1)) (fun _ ↦ univ) 1)
      (levelLineSumMatrix univ o L (3 * (s + 1)) (fun _ ↦ univ) 1) a *ᵥ A₀)) = (5 : ℂ)⁻¹ • A₀ := by
    rw [mulVec_smul, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
  rw [hinv] at hJ
  rw [mulVec_smul, Pi.smul_apply, norm_smul, norm_inv, Complex.norm_ofNat] at hJ
  have h5 := mul_le_mul_of_nonneg_left hb₀ (by norm_num : (0 : ℝ) ≤ 5⁻¹)
  linarith

/-- **No uniform supremum bound for `∂*∂ G̃`** (the operator CMP 102b (165) bounds silently,
`G̃ = (1 - H 𝒬) 𝒯⁻¹` of (143), E.md:223, at `U = 1`): on the witness of
`not_exists_forall_norm_half_curl_inv_mulVec_le` the line sums of `𝒯⁻¹ J` vanish, so
`G̃ J = 𝒯⁻¹ J`. -/
theorem not_exists_forall_norm_half_curl_constrainedGreen_mulVec_le {L : ℕ} (hL : 2 ≤ L)
    {a : ℝ} (ha : 0 < a) {μ₁ μ₂ : ι} (hμ : μ₁ ≠ μ₂) {o : List ι} (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) :
    ¬ ∃ C : ℝ, ∀ (k : ℕ) [NeZero (L ^ k)],
      let Ω : ℕ → Finset (ι → ZMod (L ^ k)) := fun _ ↦ univ
      let U : LatticeLink (ι → ZMod (L ^ k)) ι →
        unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit) := 1
      let T := multiscaleOneFormOperator univ L k Ω U (layerCellSumMatrix o L k Ω U)
        (levelLineSumMatrix univ o L k Ω U) a
      let Q₁ := (levelLineSumMatrix univ o L k Ω U).submatrix id
        (Subtype.val : BondOn (univ : Finset (ι → ZMod (L ^ k))) Unit → _)
      let Δ₁ := ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (fun μ ↦
          (Pi.single μ 1 : ι → ZMod (L ^ k))) U)ᴴ *
        covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod (L ^ k))) U))).submatrix
          (Subtype.val : BondOn (univ : Finset (ι → ZMod (L ^ k))) Unit → _) Subtype.val
      ∀ J : BondOn (univ : Finset (ι → ZMod (L ^ k))) Unit → ℂ, (∀ b, ‖J b‖ ≤ 1) →
        ∀ b, ‖(Δ₁ *ᵥ (((1 - constrainedMinimizer T⁻¹ Q₁ * Q₁) * T⁻¹) *ᵥ J)) b‖ ≤ C := by
  rintro ⟨C, hC⟩
  obtain ⟨s, hs⟩ : ∃ s : ℕ, 5 * C < s := exists_nat_gt (5 * C)
  have hk : 8 ^ (s + 1) ≤ L ^ (3 * (s + 1)) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left ((show 8 = 2 ^ 3 by norm_num).trans_le
      (Nat.pow_le_pow_left hL 3)) _
  have : NeZero (L ^ (3 * (s + 1))) := ⟨pow_ne_zero _ (by omega)⟩
  obtain ⟨A₀, hQ, -, hbd, b₀, hb₀⟩ :=
    exists_mulVec_le_and_le_norm_half_curl_mulVec hL ha hμ s _ hk ho ho'
  have : Nonempty ι := ⟨μ₁⟩
  obtain ⟨ϱ₀, Hpos⟩ :=
    exists_posDef_multiscaleOneFormOperator_one (ι := ι) (by omega : 1 ≤ L) ha
  have hpos := Hpos ϱ₀ le_rfl (L ^ (3 * (s + 1))) (3 * (s + 1)) (fun _ ↦ univ) o
    (isMultiscaleGeometry_const_univ (by omega) dvd_rfl) ho ho'
    (fun _ _ _ x hx ↦ absurd (mem_univ x) hx) Unit
  have hdet := (isUnit_iff_isUnit_det _).1 hpos.isUnit
  have hJ := hC (3 * (s + 1)) ((5 : ℂ)⁻¹ • (multiscaleOneFormOperator (κ := Unit) univ L
    (3 * (s + 1))
    (fun _ ↦ univ) 1 (layerCellSumMatrix o L (3 * (s + 1)) (fun _ ↦ univ) 1)
    (levelLineSumMatrix univ o L (3 * (s + 1)) (fun _ ↦ univ) 1) a *ᵥ A₀)) (fun b ↦ by
      rw [Pi.smul_apply, norm_smul, norm_inv, Complex.norm_ofNat]
      linarith [hbd b]) b₀
  have hinv : (multiscaleOneFormOperator (κ := Unit) univ L (3 * (s + 1))
      (fun _ ↦ univ) 1 (layerCellSumMatrix o L (3 * (s + 1)) (fun _ ↦ univ) 1)
      (levelLineSumMatrix univ o L (3 * (s + 1)) (fun _ ↦ univ) 1) a)⁻¹ *ᵥ ((5 : ℂ)⁻¹ •
      (multiscaleOneFormOperator (κ := Unit) univ L (3 * (s + 1))
      (fun _ ↦ univ) 1 (layerCellSumMatrix o L (3 * (s + 1)) (fun _ ↦ univ) 1)
      (levelLineSumMatrix univ o L (3 * (s + 1)) (fun _ ↦ univ) 1) a *ᵥ A₀)) = (5 : ℂ)⁻¹ • A₀ := by
    rw [mulVec_smul, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
  rw [← mulVec_mulVec, hinv, sub_mulVec, one_mulVec, ← mulVec_mulVec, mulVec_smul, hQ,
    smul_zero, mulVec_zero, sub_zero] at hJ
  rw [mulVec_smul, Pi.smul_apply, norm_smul, norm_inv, Complex.norm_ofNat] at hJ
  have h5 := mul_le_mul_of_nonneg_left hb₀ (by norm_num : (0 : ℝ) ≤ 5⁻¹)
  linarith

end Main

/-! ### The repair: the second-order entry of (165) from the equation (GAP-165 R1) -/

section Repair

variable {m p q : Type*} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p] [Fintype q]

/-- **`𝒯 G̃ = 1 - 𝒬ᴴ Hᴴ`** for the constrained Green operator `G̃ = (1 - H 𝒬) 𝒯⁻¹`,
`H = 𝒯⁻¹ 𝒬ᴴ (𝒬 𝒯⁻¹ 𝒬ᴴ)⁻¹` (CMP 102b (143), E.md:223), `𝒯` Hermitian and invertible. -/
theorem mul_one_sub_constrainedMinimizer_inv_mul_inv {T : Matrix m m ℂ} {Q : Matrix p m ℂ}
    (hT : T.IsHermitian) (hTu : IsUnit T.det) :
    T * ((1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹) =
      1 - Qᴴ * (constrainedMinimizer T⁻¹ Q)ᴴ := by
  rw [conjTranspose_constrainedMinimizer hT.inv, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub,
    mul_nonsing_inv _ hTu, constrainedMinimizer]
  congr 1
  simp only [← Matrix.mul_assoc, mul_nonsing_inv _ hTu, Matrix.one_mul]

/-- **CMP 102b (165a), the second-order entry from the equation** (GAP-165 R1; the route of §E
(133) and of YM3_main L25590–25621): if `𝒯 = Δ₁ + X ℛ Xᴴ + 𝒬ᴴ W 𝒬` is Hermitian and invertible,
`𝒬 𝒯⁻¹ 𝒬ᴴ` is invertible, `A₁ = -G̃ f` with `G̃ = (1 - H 𝒬) 𝒯⁻¹` and `ℛ Xᴴ A₁ = 0`, then
`𝒬 A₁ = 0` and `Δ₁ A₁ = -(1 - 𝒬ᴴ Hᴴ) f`. -/
theorem mulVec_eq_zero_and_eq_neg_of_eq_neg_constrainedGreen {T Δ : Matrix m m ℂ}
    {X : Matrix m q ℂ} {Rm : Matrix q q ℂ} {Q : Matrix p m ℂ} {W : Matrix p p ℂ}
    (hTeq : T = Δ + X * Rm * Xᴴ + Qᴴ * W * Q) (hT : T.IsHermitian) (hTu : IsUnit T.det)
    (hS : IsUnit (Q * T⁻¹ * Qᴴ).det) {A f : m → ℂ}
    (hA : A = -(((1 - constrainedMinimizer T⁻¹ Q * Q) * T⁻¹) *ᵥ f))
    (hR : Rm *ᵥ (Xᴴ *ᵥ A) = 0) :
    Q *ᵥ A = 0 ∧ Δ *ᵥ A = -((1 - Qᴴ * (constrainedMinimizer T⁻¹ Q)ᴴ) *ᵥ f) := by
  have hQ : Q *ᵥ A = 0 := by
    rw [hA, mulVec_neg, mulVec_mulVec, ← Matrix.mul_assoc, mul_one_sub_constrainedMinimizer_mul hS,
      Matrix.zero_mul, zero_mulVec, neg_zero]
  refine ⟨hQ, ?_⟩
  have hTA : T *ᵥ A = -((1 - Qᴴ * (constrainedMinimizer T⁻¹ Q)ᴴ) *ᵥ f) := by
    rw [hA, mulVec_neg, mulVec_mulVec, mul_one_sub_constrainedMinimizer_inv_mul_inv hT hTu]
  rw [← hTA, hTeq]
  simp only [add_mulVec, ← mulVec_mulVec, hR, hQ, mulVec_zero, add_zero]

end Repair

/-! ### What CMP 102b (158) must deliver (GAP-165 (C)) -/

section Flat

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} {o : List ι} {a : ℝ}

attribute [local instance] instDecidableEqLevelBondRows

/-- **CMP 102b (165a) at the carrier's flat objects: what (158) must deliver** (GAP-165 R1, (C)):
at `U = 1`, for every multiscale geometry with the operator `𝒯` of the `1`-forms positive
definite, a `1`-form `A₁` with `A₁ = -G̃ f` (CMP 102b (158), `f = (δV/δA′)(A₁ + HB)`,
`G̃ = (1 - H 𝒬) 𝒯⁻¹`, `H = constrainedMinimizer 𝒯⁻¹ 𝒬`) and the Landau rows `ℛ 𝒟ᴴ A₁ = 0`
((153), (157)) has `𝒬 A₁ = 0` and `∂*∂ A₁ = Δ₁ A₁ = -(1 - 𝒬ᴴ Hᴴ) f`. No supremum bound of
`∂*∂ G̃` enters (there is none: `not_exists_forall_norm_half_curl_constrainedGreen_mulVec_le`). A
solution of the `𝔊`-equation (111) satisfies the first two hypotheses only up to the gauge term
`𝒟 ℛ μ`; the Landau rows of the fixed point, i.e. criticality on the whole `𝒬`-fibre (CMP 102b
(123)–(127)), are what the nonlinear step (158) owes. -/
theorem half_curl_mulVec_eq_neg_of_eq_neg_constrainedGreen [Nonempty ι]
    (hgeom : IsMultiscaleGeometry L k Ω) (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) (ha : 0 < a)
    (hT : (multiscaleOneFormOperator univ L k Ω (1 : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
      (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix univ o L k Ω 1) a).PosDef)
    {f A₁ : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ}
    (hA : A₁ = -(((1 - constrainedMinimizer (multiscaleOneFormOperator univ L k Ω 1
      (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix univ o L k Ω 1) a)⁻¹
        ((levelLineSumMatrix univ o L k Ω 1).submatrix id
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)) *
        (levelLineSumMatrix univ o L k Ω 1).submatrix id
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)) *
      (multiscaleOneFormOperator univ L k Ω 1 (layerCellSumMatrix o L k Ω 1)
        (levelLineSumMatrix univ o L k Ω 1) a)⁻¹) *ᵥ f))
    (hR : multiscaleLandauProjection univ L k Ω 1 (layerCellSumMatrix o L k Ω 1) 1 *ᵥ
      (((torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → _))ᴴ *ᵥ
        A₁) = 0) :
    (levelLineSumMatrix univ o L k Ω 1).submatrix id
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) *ᵥ A₁ = 0 ∧
      ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n))
        (1 : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))ᴴ *
        covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1))).submatrix
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) Subtype.val *ᵥ A₁ =
      -((1 - ((levelLineSumMatrix univ o L k Ω 1).submatrix id
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _))ᴴ *
        (constrainedMinimizer (multiscaleOneFormOperator univ L k Ω 1
          (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix univ o L k Ω 1) a)⁻¹
          ((levelLineSumMatrix univ o L k Ω 1).submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)))ᴴ) *ᵥ f) := by
  have hQc : IsCellAverage L k Ω (1 : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
      (layerCellSumMatrix o L k Ω 1) a (cellBound (Fintype.card ι) (1 / 2) a 0) :=
    isCellAverage_layerCellSumMatrix hgeom ho ho' le_rfl
      (fun c _ p _ ↦ by rw [zero_div]; simp [plaquetteHolonomy, squareHolonomy])
      (by norm_num) (by norm_num) ha.le
  have hB₀ := isUnit_multiscaleOperatorOn hgeom ha.le (cellBound_one_pos ha) hQc univ
  have hgauge := multiscaleOneFormOperator_one_eq_gaugeForm hgeom ho ho' ha.le
    (cellBound_one_pos ha) hQc (isUnit_cornerGreenSq_layerCellSumMatrix univ hB₀) fun _ ↦ Iff.rfl
  exact mulVec_eq_zero_and_eq_neg_of_eq_neg_constrainedGreen hgauge hT.isHermitian
    ((isUnit_iff_isUnit_det _).1 hT.isUnit)
    (hT.isUnit_det_mul_inv_mul_conjTranspose (injective_vecMul_levelLineSumMatrix_submatrix hgeom))
    hA hR

end Flat

end LatticeGauge.Multiscale
