/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The dyadic filters and shells of the uniform singular-value estimate

Source: the QED3 supplement (`QED3/QED3_supplement.tex`, upstream 4c4750b; the current edition of
QCM1), proof of Theorem 5.14, paragraphs "Shells" (L3762–3769) and "Filters" (L3771–3782).

The proof fixes a function `ϖ` with `ϖ = 0` on `(-∞, 1/4]` and `ϖ = 1` on `[9/16, ∞)` and reads
it at `𝗊/κ²`, `𝗊 = 𝗌²` the lattice symbol, at the dyadic scales `κ_k = 2^k 𝐦'`. With
`ϖ_k = ϖ(𝗊/κ_k²)` it forms `φ_k = ϖ_k - ϖ_{k+1}`, `Φ_k = 1 - ϖ_{k+1}` and
`φ̃_k = ϖ_{k-2} - ϖ_{k+3}`. Since `κ_{k+1} = 2κ_k`, `κ_{k-2} = κ_k/4` and `κ_{k+3} = 8κ_k`, all
statements here are made at one scale `κ > 0`, for every symbol value `𝗌 ≥ 0`, and for every `ϖ`
with the two printed properties (smoothness and the range `[0, 1]` are not used); a witness `ϖ`
is `exists_dyadicStep` (Mathlib's `Real.smoothTransition`, smooth with values in `[0, 1]`).

## Main results

* `dyadicBand_eq_zero_of_ne`: `φ_k` is carried by `κ_k/2 < 𝗌 < (3/2)κ_k` (printed:
  `½κ_k ≤ 𝗌 ≤ 3/2 κ_k`);
* `dyadicLowPass_eq_one`, `dyadicLowPass_eq_zero`: `Φ_k = 1` where `𝗌 ≤ κ_k`, and `Φ_k` is
  carried by `𝗌 < (3/2)κ_k`;
* `dyadicWide_eq_one`, `dyadicWide_eq_zero_of_ne`: `φ̃_k = 1` on `[3κ_k/16, 4κ_k]`, carried by
  `κ_k/8 < 𝗌 < 6κ_k`;
* `dyadicStep_eq_zero_of_two_mul_le`: `ϖ_k = 0` where `2𝗌 ≤ κ_k` (hence `ϖ_k = 0` for `k ≥ 𝖩 + 2`);
* `sum_range_dyadicShell_eq`: the shells `Π_0 = 1[Λ ≤ κ_1]`, `Π_j = 1[κ_j < Λ ≤ κ_{j+1}]` sum to
  `1[Λ ≤ κ_{𝖩+1}]` over `j ≤ 𝖩`, hence to `1` when `Λ ≤ κ_{𝖩+1}`;
* `dyadicShell_bounds`: on `ran Π_j`, `Λ ≥ κ_j`, `𝗌 ≤ κ_{j+1}`, and `𝗌 > (√3/2)κ_j` for `j ≥ 1`,
  where
  `Λ = (𝗊 + 𝐦'²)^{1/2}`.
-/

@[expose] public section

namespace AbelianGauge

variable {ϖ : ℝ → ℝ}

/-- `ϖ(𝗌²/κ²) = 0` where `2𝗌 ≤ κ` (`𝗌²/κ² ≤ 1/4`). -/
theorem dyadicStep_eq_zero_of_two_mul_le (h0 : ∀ t ≤ 1 / 4, ϖ t = 0) {κ s : ℝ} (hκ : 0 < κ)
    (hs : 0 ≤ s) (h : 2 * s ≤ κ) : ϖ (s ^ 2 / κ ^ 2) = 0 := by
  refine h0 _ ?_
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.2 h) (by linarith : (0 : ℝ) ≤ κ + 2 * s)]

/-- `ϖ(𝗌²/κ²) = 1` where `4𝗌 ≥ 3κ` (`𝗌²/κ² ≥ 9/16`). -/
theorem dyadicStep_eq_one_of_le_four_mul (h1 : ∀ t, 9 / 16 ≤ t → ϖ t = 1) {κ s : ℝ} (hκ : 0 < κ)
    (h : 3 * κ ≤ 4 * s) : ϖ (s ^ 2 / κ ^ 2) = 1 := by
  refine h1 _ ?_
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul h h (by positivity) (by linarith)]

/-- **The band filter `φ_k = ϖ_k - ϖ_{k+1}` is carried by `κ/2 < 𝗌 < (3/2)κ`** (QED3 supplement,
proof of Theorem 5.14, "Filters", L3778: "`φ_k` is carried by `½κ_k ≤ 𝗌 ≤ 3/2 κ_k`"). -/
theorem dyadicBand_eq_zero_of_ne (h0 : ∀ t ≤ 1 / 4, ϖ t = 0) (h1 : ∀ t, 9 / 16 ≤ t → ϖ t = 1)
    {κ s : ℝ} (hκ : 0 < κ) (hs : 0 ≤ s)
    (hne : ϖ (s ^ 2 / κ ^ 2) - ϖ (s ^ 2 / (2 * κ) ^ 2) ≠ 0) : κ / 2 < s ∧ s < 3 / 2 * κ := by
  refine ⟨lt_of_not_ge fun hle ↦ hne ?_, lt_of_not_ge fun hge ↦ hne ?_⟩
  · rw [dyadicStep_eq_zero_of_two_mul_le h0 hκ hs (by linarith),
      dyadicStep_eq_zero_of_two_mul_le (κ := 2 * κ) h0 (by positivity) hs (by linarith), sub_zero]
  · rw [dyadicStep_eq_one_of_le_four_mul h1 hκ (by linarith),
      dyadicStep_eq_one_of_le_four_mul (κ := 2 * κ) h1 (by positivity) (by linarith), sub_self]

/-- **The low pass `Φ_k = 1 - ϖ_{k+1}` equals `1` where `𝗌 ≤ κ`** (QED3 supplement, proof of
Theorem 5.14, "Filters", L3779: "`Φ_k` equals `1` where `𝗌 ≤ κ_k`"). -/
theorem dyadicLowPass_eq_one (h0 : ∀ t ≤ 1 / 4, ϖ t = 0) {κ s : ℝ} (hκ : 0 < κ) (hs : 0 ≤ s)
    (h : s ≤ κ) : 1 - ϖ (s ^ 2 / (2 * κ) ^ 2) = 1 := by
  rw [dyadicStep_eq_zero_of_two_mul_le (κ := 2 * κ) h0 (by positivity) hs (by linarith), sub_zero]

/-- **The low pass `Φ_k = 1 - ϖ_{k+1}` is carried by `𝗌 < (3/2)κ`** (QED3 supplement, proof of
Theorem 5.14, "Filters", L3779: "is carried by `𝗌 ≤ 3/2 κ_k`"). -/
theorem dyadicLowPass_eq_zero (h1 : ∀ t, 9 / 16 ≤ t → ϖ t = 1) {κ s : ℝ} (hκ : 0 < κ)
    (h : 3 / 2 * κ ≤ s) : 1 - ϖ (s ^ 2 / (2 * κ) ^ 2) = 0 := by
  rw [dyadicStep_eq_one_of_le_four_mul (κ := 2 * κ) h1 (by positivity) (by linarith), sub_self]

/-- **The wide filter `φ̃_k = ϖ_{k-2} - ϖ_{k+3}` equals `1` on `[3κ/16, 4κ]`** (QED3 supplement,
proof of Theorem 5.14, "Filters", L3780: "`φ̃_k` equals `1` where `3/16 κ_k ≤ 𝗌 ≤ 4κ_k`"), with
`κ_{k-2} = κ/4` and `κ_{k+3} = 8κ`. -/
theorem dyadicWide_eq_one (h0 : ∀ t ≤ 1 / 4, ϖ t = 0) (h1 : ∀ t, 9 / 16 ≤ t → ϖ t = 1)
    {κ s : ℝ} (hκ : 0 < κ) (hs : 0 ≤ s) (hl : 3 / 16 * κ ≤ s) (hu : s ≤ 4 * κ) :
    ϖ (s ^ 2 / (κ / 4) ^ 2) - ϖ (s ^ 2 / (8 * κ) ^ 2) = 1 := by
  rw [dyadicStep_eq_one_of_le_four_mul (κ := κ / 4) h1 (by positivity) (by linarith),
    dyadicStep_eq_zero_of_two_mul_le (κ := 8 * κ) h0 (by positivity) hs (by linarith), sub_zero]

/-- **The wide filter `φ̃_k = ϖ_{k-2} - ϖ_{k+3}` is carried by `κ/8 < 𝗌 < 6κ`** (QED3 supplement,
proof of Theorem 5.14, "Filters", L3780: "is carried by `1/8 κ_k ≤ 𝗌 ≤ 6κ_k`"). -/
theorem dyadicWide_eq_zero_of_ne (h0 : ∀ t ≤ 1 / 4, ϖ t = 0) (h1 : ∀ t, 9 / 16 ≤ t → ϖ t = 1)
    {κ s : ℝ} (hκ : 0 < κ) (hs : 0 ≤ s)
    (hne : ϖ (s ^ 2 / (κ / 4) ^ 2) - ϖ (s ^ 2 / (8 * κ) ^ 2) ≠ 0) : κ / 8 < s ∧ s < 6 * κ := by
  refine ⟨lt_of_not_ge fun hle ↦ hne ?_, lt_of_not_ge fun hge ↦ hne ?_⟩
  · rw [dyadicStep_eq_zero_of_two_mul_le (κ := κ / 4) h0 (by positivity) hs (by linarith),
      dyadicStep_eq_zero_of_two_mul_le (κ := 8 * κ) h0 (by positivity) hs (by linarith), sub_zero]
  · rw [dyadicStep_eq_one_of_le_four_mul (κ := κ / 4) h1 (by positivity) (by linarith),
      dyadicStep_eq_one_of_le_four_mul (κ := 8 * κ) h1 (by positivity) (by linarith), sub_self]

/-- **A step function with the printed properties exists** (the `ϖ` of QED3 supplement, proof of
Theorem 5.14, "Filters", L3772): `ϖ(t) = smoothTransition((t - 1/4)/(5/16))` is smooth, has
values in `[0, 1]`, vanishes on `(-∞, 1/4]` and equals `1` on `[9/16, ∞)`. -/
theorem exists_dyadicStep : ∃ ϖ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ϖ ∧ (∀ t, ϖ t ∈ Set.Icc 0 1) ∧
    (∀ t ≤ 1 / 4, ϖ t = 0) ∧ ∀ t, 9 / 16 ≤ t → ϖ t = 1 := by
  refine ⟨fun t ↦ Real.smoothTransition ((t - 1 / 4) / (5 / 16)), ?_, fun t ↦
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, fun t ht ↦ ?_,
    fun t ht ↦ ?_⟩
  · exact Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  · exact Real.smoothTransition.zero_of_nonpos ((div_le_iff₀ (by norm_num)).2 (by linarith))
  · exact Real.smoothTransition.one_of_one_le ((le_div_iff₀ (by norm_num)).2 (by linarith))

/-- **The shells sum to an indicator** (QED3 supplement, proof of Theorem 5.14, "Shells",
L3763–3768): with `κ_j = 2^j 𝐦'`, `Π_0 = 1[Λ ≤ κ_1]` and `Π_j = 1[κ_j < Λ ≤ κ_{j+1}]` (`j ≥ 1`),
`∑_{j ≤ J} Π_j = 1[Λ ≤ κ_{J+1}]`. -/
theorem sum_range_dyadicShell_eq {m' : ℝ} (hm : 0 ≤ m') (Λ : ℝ) (J : ℕ) :
    ∑ j ∈ Finset.range (J + 1),
        (if (j = 0 ∧ Λ ≤ 2 ^ 1 * m') ∨ (j ≠ 0 ∧ 2 ^ j * m' < Λ ∧ Λ ≤ 2 ^ (j + 1) * m') then
          (1 : ℝ) else 0) =
      if Λ ≤ 2 ^ (J + 1) * m' then 1 else 0 := by
  induction J with
  | zero =>
    rw [Finset.sum_range_one]
    by_cases h : Λ ≤ 2 ^ (0 + 1) * m'
    · rw [ite_eq_left (Or.inl ⟨rfl, h⟩), ite_eq_left h]
    · rw [ite_eq_right (by rintro (⟨-, h'⟩ | ⟨h0, -⟩); exacts [h h', h0 rfl]), ite_eq_right h]
  | succ J ih =>
    rw [Finset.sum_range_succ, ih]
    have hmono : (2 : ℝ) ^ (J + 1) * m' ≤ 2 ^ (J + 1 + 1) * m' :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hm
    have hJ : J + 1 ≠ 0 := Nat.succ_ne_zero J
    by_cases h1 : Λ ≤ 2 ^ (J + 1) * m'
    · rw [ite_eq_left h1, ite_eq_right (by
        rintro (⟨h, -⟩ | ⟨-, h, -⟩)
        exacts [hJ h, absurd h (not_lt.2 h1)]), ite_eq_left (h1.trans hmono), add_zero]
    · by_cases h2 : Λ ≤ 2 ^ (J + 1 + 1) * m'
      · rw [ite_eq_right h1, ite_eq_left (Or.inr ⟨hJ, lt_of_not_ge h1, h2⟩), ite_eq_left h2,
          zero_add]
      · rw [ite_eq_right h1, ite_eq_right (by
          rintro (⟨h, -⟩ | ⟨-, -, h⟩)
          exacts [hJ h, h2 h]), ite_eq_right h2, add_zero]

/-- **The shells sum to `1`** (QED3 supplement, proof of Theorem 5.14, "Shells", L3767:
"Since `Λ ≤ √13 < κ_{𝖩+1}`, one has `∑_{j=0}^{𝖩} Π_j = 1`"): for `Λ ≤ κ_{J+1}`. -/
theorem sum_range_dyadicShell_eq_one {m' Λ : ℝ} (hm : 0 ≤ m') {J : ℕ} (hΛ : Λ ≤ 2 ^ (J + 1) * m') :
    ∑ j ∈ Finset.range (J + 1),
        (if (j = 0 ∧ Λ ≤ 2 ^ 1 * m') ∨ (j ≠ 0 ∧ 2 ^ j * m' < Λ ∧ Λ ≤ 2 ^ (j + 1) * m') then
          (1 : ℝ) else 0) = 1 := by
  rw [sum_range_dyadicShell_eq hm Λ J, ite_eq_left hΛ]

/-- **The symbol on a shell** (QED3 supplement, proof of Theorem 5.14, "Shells", L3768–3769:
"On `ran Π_j` the inequalities `Λ ≥ κ_j` and `𝗌 ≤ κ_{j+1}` hold, and so does `𝗌 > (√3/2)κ_j` when
`j ≥ 1`"), for `Λ = (𝗌² + 𝐦'²)^{1/2}`, `𝗌 ≥ 0`, `𝐦' ≥ 0`. -/
theorem dyadicShell_bounds {m' s : ℝ} (hm : 0 ≤ m') (hs : 0 ≤ s) {j : ℕ}
    (hj : (j = 0 ∧ √(s ^ 2 + m' ^ 2) ≤ 2 ^ 1 * m') ∨
      (j ≠ 0 ∧ 2 ^ j * m' < √(s ^ 2 + m' ^ 2) ∧ √(s ^ 2 + m' ^ 2) ≤ 2 ^ (j + 1) * m')) :
    2 ^ j * m' ≤ √(s ^ 2 + m' ^ 2) ∧ s ≤ 2 ^ (j + 1) * m' ∧
      (j ≠ 0 → √3 / 2 * (2 ^ j * m') < s) := by
  have hsΛ : s ≤ √(s ^ 2 + m' ^ 2) :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg m'))
  have hmΛ : m' ≤ √(s ^ 2 + m' ^ 2) :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg s))
  rcases hj with ⟨rfl, h⟩ | ⟨hj0, hl, hu⟩
  · exact ⟨by simpa using hmΛ, hsΛ.trans h, fun h0 ↦ absurd rfl h0⟩
  · refine ⟨hl.le, hsΛ.trans hu, fun _ ↦ ?_⟩
    have hΛ2 : (2 ^ j * m') ^ 2 < s ^ 2 + m' ^ 2 := by
      have h0 : 0 ≤ 2 ^ j * m' := by positivity
      calc (2 ^ j * m') ^ 2 < √(s ^ 2 + m' ^ 2) ^ 2 := pow_lt_pow_left₀ hl h0 two_ne_zero
        _ = s ^ 2 + m' ^ 2 := Real.sq_sqrt (by positivity)
    have h2j : (2 : ℝ) ≤ 2 ^ j := by
      calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) (Nat.one_le_iff_ne_zero.2 hj0)
    have hm2 : m' ^ 2 ≤ (2 ^ j * m') ^ 2 / 4 := by
      rw [le_div_iff₀ (by norm_num), mul_pow]
      nlinarith [sq_nonneg m', mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 2) h2j]
    have h3 : (√3 / 2 * (2 ^ j * m')) ^ 2 < s ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 hs h3

end AbelianGauge
