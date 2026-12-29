/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.MassLink

/-!
# Data for one link and the estimate (M)

Displayed data at which every hypothesis of the statements of `MassLink.lean` holds:

* `AbelianGauge.link_of_commonReading_datum`: `K = 1`, `m₁ = 1`, `m₂ = 9/8`, `a = b = w = 1`,
  `δ = 1/32`, the reading `z = 9/17`, `u = (3/16, 2/17)`, `v = (1/16, 0)`;
* `AbelianGauge.abs_sub_le_of_link_datum`: one link with `Δ = 2268/18025`, `s = 1/8`;
* `AbelianGauge.abs_sub_sub_le_of_subdivision_datum`: `φ(m) = m + m²/100` on `[0, 1]`, `n = 2`;
* `AbelianGauge.abs_sub_sub_le_of_commonReading_datum`: the reading and slope one at
  `u x τ k = (τ - x)((1 + x)/(1 + τ))^k`, `z τ 1 = τ/(1 + τ)`;
* `AbelianGauge.abs_sub_sub_le_of_slope_one_of_link_datum`: `φ(m) = m + m²/240000` on `[0, 1]`
  and the stop mass `M(m, t) = t - φ(m)`.
-/

@[expose] public section

namespace AbelianGauge

/-- **The hypotheses of one link hold together at a displayed datum** (QED3_supplement.tex
4c4750b, proof of Proposition 6.3, Step 5): `K = 1`, `m₁ = 1`, `m₂ = 9/8`, `a_k = b_k = w_k = 1`,
`δ_k = 1/32`, `z_k = 9/17`, `u = (3/16, 2/17, …)`, `v = (1/16, 0, …)` satisfy every hypothesis
of `link_of_commonReading` (the conjuncts, in order; both readings with `x = 0` at `k = 1`), and
the stop mass of the first flow is `u_1 = 2/17 ≠ 0` (`= s a_1 θ'` with `θ' = 16/17`). -/
theorem link_of_commonReading_datum :
    1 ≤ 1 ∧ (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 9 / 8 ∧ (9 / 8 : ℝ) - 1 ≤ 1 / (2 * 1) ∧
      (∀ k ≤ 1, (0 : ℝ) < 1) ∧ (∀ k ≤ 1, (0 : ℝ) < 1) ∧ (1 / 2 : ℝ) ≤ 1 ∧
      (∀ k ≤ 1, (1 : ℝ) * 1 ≤ 1 * 1) ∧ (∀ k ≤ 1, 2 * (1 / 32 : ℝ) ≤ 1 / 8) ∧
      (∀ k, 1 ≤ k → k ≤ 1 → (∀ j < k, |(if j = 0 then (3 / 16 : ℝ) else 2 / 17)| ≤ 1) →
        ∃ x : ℝ, |x| ≤ 1 / 32 ∧ (9 / 17 : ℝ) = 1 * (1 * 1) / (1 + 1 * 1) +
          1 ^ 2 / (1 + 1 * 1) ^ 2 * ((if k = 0 then (3 / 16 : ℝ) else 2 / 17) - x)) ∧
      (∀ k, 1 ≤ k → k ≤ 1 → (∀ j < k, |(if j = 0 then (1 / 16 : ℝ) else 0)| ≤ 1) →
        ∃ x : ℝ, |x| ≤ 1 / 32 ∧ (9 / 17 : ℝ) = 1 * (9 / 8 * 1) / (1 + 9 / 8 * 1) +
          1 ^ 2 / (1 + 9 / 8 * 1) ^ 2 * ((if k = 0 then (1 / 16 : ℝ) else 0) - x)) ∧
      (∀ k ≤ 1, |(if k = 0 then (1 / 16 : ℝ) else 0)| ≤ 1 / 8) ∧
      (if (1 : ℕ) = 0 then (1 / 16 : ℝ) else 0) = 0 ∧
      (if (0 : ℕ) = 0 then (3 / 16 : ℝ) else 2 / 17) =
        (if (0 : ℕ) = 0 then (1 / 16 : ℝ) else 0) + (9 / 8 - 1) * 1 ∧
      (if (1 : ℕ) = 0 then (3 / 16 : ℝ) else 2 / 17) = 2 / 17 := by
  refine ⟨le_rfl, by norm_num, by norm_num, by norm_num, fun _ _ ↦ by norm_num,
    fun _ _ ↦ by norm_num, by norm_num, fun _ _ ↦ le_rfl, fun _ _ ↦ by norm_num, ?_, ?_, ?_,
    by norm_num, by norm_num, by norm_num⟩
  · intro k hk1 hk _
    obtain rfl : k = 1 := by omega
    exact ⟨0, by norm_num, by norm_num⟩
  · intro k hk1 hk _
    obtain rfl : k = 1 := by omega
    exact ⟨0, by norm_num, by norm_num⟩
  · intro k hk
    rcases k with _ | _ | k
    · rw [abs_le]
      constructor <;> norm_num
    · norm_num
    · omega

/-- **The hypotheses of the one-link increment hold together at a displayed datum**
(QED3_supplement.tex 4c4750b, proof of Proposition 6.3, Step 6): `Δ = 2268/18025`, `s = 1/8`,
`a = 1`, `κ = 1/48`, `w = 1/24576`, `δ = 1/1000`, `θ = 1/720`, `θ' = 1`, `r = 1/1000` satisfy
every hypothesis of `abs_sub_le_of_link` (the conjuncts, in order), and `Δ - s ≠ 0`. -/
theorem abs_sub_le_of_link_datum :
    (0 : ℝ) < 1 ∧ (0 : ℝ) ≤ 1 / 8 ∧ (1 / 48 : ℝ) ≤ 1 / 48 ∧ (1 / 24576 : ℝ) ≤ 1 / 48 / 512 ∧
      |(1 / 720 : ℝ)| ≤ 1 / 48 / 15 ∧ 1 - 1 / 24576 ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ 1 ∧
      |(1 / 1000 : ℝ)| ≤ 2 * (1 / 1000) ∧
      (1 : ℝ) * (2268 / 18025) * (1 + 1 / 720) = 1 / 8 * 1 * 1 + 1 / 1000 ∧
      (2268 / 18025 : ℝ) - 1 / 8 ≠ 0 := by
  refine ⟨by norm_num, by norm_num, le_rfl, by norm_num, ?_, by norm_num, le_rfl, ?_, by norm_num,
    by norm_num⟩
  · rw [abs_le]
    constructor <;> norm_num
  · rw [abs_le]
    constructor <;> norm_num

/-- **The hypotheses of the subdivision hold together at a displayed datum**
(QED3_supplement.tex 4c4750b, proof of Proposition 6.3, Step 6): `φ(m) = m + m²/100`, which is
not affine, on `[0, 1]`, `n = 2`, `ℓ = 1/2`, `α = 1/50`, `β = 1/1000` satisfy every hypothesis of
`abs_sub_sub_le_of_subdivision` (the conjuncts, in order), and the left side of its conclusion
is `|φ(1) - φ(0) - 1| = 1/100 ≠ 0`. -/
theorem abs_sub_sub_le_of_subdivision_datum :
    (0 : ℝ) < 1 ∧ 0 < 2 ∧ (1 : ℝ) - 0 ≤ ((2 : ℕ) : ℝ) * (1 / 2) ∧
      (∀ m₁ m₂ : ℝ, 0 ≤ m₁ → m₁ < m₂ → m₂ ≤ 1 → m₂ - m₁ ≤ 1 / 2 →
        |m₂ + m₂ ^ 2 / 100 - (m₁ + m₁ ^ 2 / 100) - (m₂ - m₁)| ≤ 1 / 50 * (m₂ - m₁) + 1 / 1000) ∧
      (1 : ℝ) + 1 ^ 2 / 100 - (0 + 0 ^ 2 / 100) - (1 - 0) = 1 / 100 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, by norm_num⟩
  intro m₁ m₂ h1 h2 h3 _
  have hp1 : 0 ≤ (m₂ - m₁) * (m₂ + m₁) := mul_nonneg (by linarith) (by linarith)
  have hp2 := mul_le_mul_of_nonneg_left (show m₂ + m₁ ≤ 2 by linarith)
    (show 0 ≤ m₂ - m₁ by linarith)
  rw [abs_le]
  constructor <;> linarith

/-- **The hypotheses of the estimate (M) hold together at a displayed datum**
(QED3_supplement.tex 4c4750b, Proposition 6.3 (c)): `φ(m) = m + m²/240000`, which is not affine,
on `[0, 1]`, the stop mass `M(m, t) = t - φ(m)`, `a = 1`, `κ = 1/48`, `w = 1/24576` and
`δ = κ w/10⁴` satisfy every hypothesis of `abs_sub_sub_le_of_slope_one_of_link` (the conjuncts,
in order; slope one with `θ = 0`, the link with `θ' = 1`, `r = (m₂² - m₁²)/240000`), and the left
side of its conclusion is `|φ(1) - φ(0) - 1| = 1/240000 ≠ 0`. -/
theorem abs_sub_sub_le_of_slope_one_of_link_datum :
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (1 / 48 : ℝ) ≤ 1 / 48 ∧ (0 : ℝ) < 1 / 24576 ∧
      (1 / 24576 : ℝ) ≤ 1 / 48 / 512 ∧
      (1 / 48 * (1 / 24576) / 10000 : ℝ) ≤ 1 / 48 * (1 / 24576) / 10000 ∧
      (∀ m : ℝ, 0 ≤ m → m ≤ 1 → m + m ^ 2 / 240000 - (m + m ^ 2 / 240000) = 0) ∧
      (∀ m₁ m₂ : ℝ, 0 ≤ m₁ → m₁ < m₂ → m₂ ≤ 1 → m₂ - m₁ ≤ 1 / 24576 / (2 * 1) →
        ∃ θ : ℝ, |θ| ≤ 1 / 48 / 15 ∧
          m₂ + m₂ ^ 2 / 240000 - (m₁ + m₁ ^ 2 / 240000) -
            (m₁ + m₁ ^ 2 / 240000 - (m₁ + m₁ ^ 2 / 240000)) =
          1 * (m₂ + m₂ ^ 2 / 240000 - (m₁ + m₁ ^ 2 / 240000)) * (1 + θ)) ∧
      (∀ m₁ m₂ : ℝ, 0 ≤ m₁ → m₁ < m₂ → m₂ ≤ 1 → m₂ - m₁ ≤ 1 / 24576 / (2 * 1) →
        ∃ θ' r : ℝ, 1 - 1 / 24576 ≤ θ' ∧ θ' ≤ 1 ∧ |r| ≤ 2 * (1 / 48 * (1 / 24576) / 10000) ∧
          m₂ + m₂ ^ 2 / 240000 - (m₁ + m₁ ^ 2 / 240000) = (m₂ - m₁) * 1 * θ' + r) ∧
      (1 : ℝ) + 1 ^ 2 / 240000 - (0 + 0 ^ 2 / 240000) - (1 - 0) = 1 / 240000 := by
  refine ⟨by norm_num, by norm_num, le_rfl, by norm_num, by norm_num, le_rfl,
    fun _ _ _ ↦ sub_self _, ?_, ?_, by norm_num⟩
  · intro m₁ m₂ _ _ _ _
    refine ⟨0, by norm_num, by ring⟩
  · intro m₁ m₂ h1 h2 h3 h4
    refine ⟨1, (m₂ ^ 2 - m₁ ^ 2) / 240000, by norm_num, le_rfl, ?_, by ring⟩
    have hp1 : 0 ≤ (m₂ - m₁) * (m₂ + m₁) := mul_nonneg (by linarith) (by linarith)
    have hp2 := mul_le_mul (show m₂ - m₁ ≤ 1 / 49152 by linarith)
      (show m₂ + m₁ ≤ 2 by linarith) (by linarith) (by norm_num)
    rw [abs_le]
    constructor <;> nlinarith

/-- **Witness of the reading and slope-one hypotheses of `abs_sub_sub_le_of_commonReading` at a
non-constant datum**: at `K = 1`, `a = b = 1`, `κ = 1/48`, `w = 1/24576`, `δ = 0`, the masses
`u x τ k = (τ - x)((1 + x)/(1 + τ))^k` (so `u x τ 0 = τ - x`), the reading `z τ 1 = τ/(1 + τ)`
and `φ(x) = x`: for `x ∈ [0, 1]` and every `τ` with `|τ - x| ≤ w` (the window below `K`), the
reading holds with `ξ = 0`, `z τ 1 = d_1(x) + Z_1(x) u x τ 1`, one number for every `x`, and
slope one holds with `θ = (x - τ)/(1 + τ)`, `|θ| ≤ κ/15`; the tuned flow `u x x = 0`. -/
theorem abs_sub_sub_le_of_commonReading_datum :
    ∀ x : ℝ, 0 ≤ x → x ≤ 1 → ∀ τ : ℝ, |(τ - x) * ((1 + x) / (1 + τ)) ^ 0| ≤ 1 / 24576 →
      (x - x) * ((1 + x) / (1 + x)) ^ 1 = 0 ∧
      τ / (1 + τ) = 1 * (x * 1) / (1 + x * 1) +
        1 ^ 2 / (1 + x * 1) ^ 2 * ((τ - x) * ((1 + x) / (1 + τ)) ^ 1 - 0) ∧
      ∃ θ : ℝ, |θ| ≤ 1 / 48 / 15 ∧
        (τ - x) * ((1 + x) / (1 + τ)) ^ 1 - (x - x) * ((1 + x) / (1 + x)) ^ 1 =
          1 * (τ - x) * (1 + θ) := by
  intro x hx0 hx1 τ hτ
  rw [pow_zero, mul_one] at hτ
  have hτ' := abs_le.1 hτ
  have hτ0 : 0 < 1 + τ := by linarith
  have hx' : 0 < 1 + x := by linarith
  refine ⟨by ring, ?_, (x - τ) / (1 + τ), ?_, ?_⟩
  · field_simp
    ring
  · rw [abs_div, abs_of_pos hτ0, div_le_iff₀ hτ0]
    have h1 : |x - τ| ≤ 1 / 24576 := by rw [abs_sub_comm]; exact hτ
    linarith
  · field_simp
    ring

end AbelianGauge

/-- info: 'AbelianGauge.abs_sub_sub_le_of_commonReading_datum'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.abs_sub_sub_le_of_commonReading_datum
