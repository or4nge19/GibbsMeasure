/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.GaugeFunctionTower

/-!
# Products of gauge transformations under the averages: the class `Λ_k(U₀, α)`

T. Bałaban, CMP 98 (1985), Section F, (166)–(175) and Proposition 8.

**One step** (CMP 98 (168)–(170), `norm_gaugeTransformAverage_mul_sub_one_le`): at a unitary
background `V`, for gauge transformations `v₁, v₂, w` with `‖w - 1‖, ‖w⁻¹ - 1‖ ≤ c₁`, the relative
transports of `v₁, v₂` from the centre of the block of `z` along the chosen contours within `c₂` of
`1`, and `‖v₂(y) - 1‖, ‖v₂(y)⁻¹ - 1‖ ≤ 1`, the averages of `v = v₁ v₂ w` satisfy

  `ṽ(z) = ṽ₁(z) ṽ₂(z) D`, `‖D - 1‖, ‖D⁻¹ - 1‖ ≤ c₁ + K (c₁ + c₂)²`, `K = 1200 + 120 C₂`,

provided `K (c₁ + c₂) ≤ 1` and `10 (c₁ + c₂) ≤ ρ`, where `‖log a - (a - 1)‖ ≤ C₂ ‖a - 1‖²` on the
ball of radius `ρ` (`exists_norm_localLog_sub_sub_le`). The first-order part of `D - 1` is the
average of the transported `w - 1` (`norm_exp_mul_conj_mul_exp_sub_le`): the logarithms of the
relative transports of `v₁` enter conjugated by `v₂(y)⁻¹` and cancel against `ṽ₂(z)⁻¹ ṽ₁(z)⁻¹`
exactly to first order (`relTransport_mul_mul`).

**The levels** (`levelGaugeAverage`): the averaged gauge transformation of every level `j ≤ k` of
the tower of tori, at the averaged backgrounds `levelField`; level `k` is `v`, each level is the
average of the next (`levelGaugeAverage_castSucc`), level `0` is `iterGaugeTransformAverage`.

**The class** `Λ_k(U₀, α)` (`IsGaugeAverageClass`, CMP 98 (166)–(167)): every level within `α` of
`1`, and the relative transports of every level from the block centres of the next coarser level
within `α L^{k - j} η` of `1`, `L^{k - j} η` the spacing of the coarser level `j`.

**Proposition 8** (`exists_isGaugeAverageClass_mul`): there are `c₆ > 0` and `C₃`, depending on the
algebra only, such that for `L ≥ 2`, `α ≤ c₆`, `L^k η ≤ 1` and `u₁, u₂ ∈ Λ_k(U₀, α)`,
`u₁ u₂ ∈ Λ_k(U₀, 2 α + C₃ α²)`, and at every level `j` the averages of `u₁ u₂` are those of `u₁`
times those of `u₂` up to a factor within `2 C₃ (α L^{k - j} η)²` of `1` (CMP 98 (173)). The
backgrounds are unitary; no regularity of `U₀` is used.
-/

@[expose] public section

open Complex Finset NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A]

/-! ### Products of elements near `1` -/

section Algebra

/-- **Two factors near `1`.** -/
theorem norm_mul_sub_one_le_of_le {x y : A} {a b : ℝ} (ha : ‖x - 1‖ ≤ a) (hb : ‖y - 1‖ ≤ b) :
    ‖x * y - 1‖ ≤ a + b + a * b := by
  have ha0 : 0 ≤ a := (norm_nonneg _).trans ha
  have e : x * y - 1 = (x - 1) * (y - 1) + (x - 1) + (y - 1) := by noncomm_ring
  rw [e]
  have h₁ : ‖(x - 1) * (y - 1)‖ ≤ a * b :=
    (norm_mul_le _ _).trans (mul_le_mul ha hb (norm_nonneg _) ha0)
  have h₂ := norm_add_le ((x - 1) * (y - 1) + (x - 1)) (y - 1)
  have h₃ := norm_add_le ((x - 1) * (y - 1)) (x - 1)
  linarith

/-- **Four factors near `1`**: `x₁ x₂ x₃ x₄ - 1` is `∑ (xᵢ - 1)` up to `2 (∑ aᵢ)²`. -/
theorem norm_mul_mul_mul_sub_one_sub_le (x₁ x₂ x₃ x₄ : A) {a₁ a₂ a₃ a₄ : ℝ}
    (h₁ : ‖x₁ - 1‖ ≤ a₁) (h₂ : ‖x₂ - 1‖ ≤ a₂) (h₃ : ‖x₃ - 1‖ ≤ a₃) (h₄ : ‖x₄ - 1‖ ≤ a₄)
    (hS : a₁ + a₂ + a₃ + a₄ ≤ 1) :
    ‖x₁ * x₂ * x₃ * x₄ - 1 - ((x₁ - 1) + (x₂ - 1) + (x₃ - 1) + (x₄ - 1))‖ ≤
      2 * (a₁ + a₂ + a₃ + a₄) ^ 2 := by
  have ha₁ : 0 ≤ a₁ := (norm_nonneg _).trans h₁
  have ha₂ : 0 ≤ a₂ := (norm_nonneg _).trans h₂
  have ha₃ : 0 ≤ a₃ := (norm_nonneg _).trans h₃
  have ha₄ : 0 ≤ a₄ := (norm_nonneg _).trans h₄
  have e : x₁ * x₂ * x₃ * x₄ - 1 - ((x₁ - 1) + (x₂ - 1) + (x₃ - 1) + (x₄ - 1)) =
      (x₁ * x₂ - 1) * (x₃ * x₄ - 1) + (x₁ - 1) * (x₂ - 1) + (x₃ - 1) * (x₄ - 1) := by
    noncomm_ring
  rw [e]
  have h₁₂ := norm_mul_sub_one_le_of_le h₁ h₂
  have h₃₄ := norm_mul_sub_one_le_of_le h₃ h₄
  have hp : ‖(x₁ * x₂ - 1) * (x₃ * x₄ - 1)‖ ≤ (a₁ + a₂ + a₁ * a₂) * (a₃ + a₄ + a₃ * a₄) :=
    (norm_mul_le _ _).trans (mul_le_mul h₁₂ h₃₄ (norm_nonneg _) (by positivity))
  have hq : ‖(x₁ - 1) * (x₂ - 1)‖ ≤ a₁ * a₂ :=
    (norm_mul_le _ _).trans (mul_le_mul h₁ h₂ (norm_nonneg _) ha₁)
  have hr : ‖(x₃ - 1) * (x₄ - 1)‖ ≤ a₃ * a₄ :=
    (norm_mul_le _ _).trans (mul_le_mul h₃ h₄ (norm_nonneg _) ha₃)
  have hs₁ := norm_add_le ((x₁ * x₂ - 1) * (x₃ * x₄ - 1) + (x₁ - 1) * (x₂ - 1))
    ((x₃ - 1) * (x₄ - 1))
  have hs₂ := norm_add_le ((x₁ * x₂ - 1) * (x₃ * x₄ - 1)) ((x₁ - 1) * (x₂ - 1))
  -- arithmetic: `a₁ a₂ ≤ a₂`, `a₃ a₄ ≤ a₄`
  have h12 : a₁ * a₂ ≤ a₂ := mul_le_of_le_one_left ha₂ (by linarith)
  have h34 : a₃ * a₄ ≤ a₄ := mul_le_of_le_one_left ha₄ (by linarith)
  have hP : (a₁ + a₂ + a₁ * a₂) * (a₃ + a₄ + a₃ * a₄) ≤ (2 * (a₁ + a₂)) * (2 * (a₃ + a₄)) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have hQ : 4 * ((a₁ + a₂) * (a₃ + a₄)) ≤ (a₁ + a₂ + a₃ + a₄) ^ 2 := by
    nlinarith [sq_nonneg (a₁ + a₂ - a₃ - a₄)]
  have hR : a₁ * a₂ + a₃ * a₄ ≤ (a₁ + a₂ + a₃ + a₄) ^ 2 := by
    nlinarith [mul_nonneg ha₁ ha₃, mul_nonneg ha₁ ha₄, mul_nonneg ha₂ ha₃, mul_nonneg ha₂ ha₄]
  nlinarith

/-- **Conjugation by a unit within `s` of `1`** multiplies norms by at most `(1 + s)²`. -/
theorem norm_units_inv_mul_mul_le {g : Aˣ} {s : ℝ}
    (hg : ‖(g : A) - 1‖ ≤ s ∧ ‖((g⁻¹ : Aˣ) : A) - 1‖ ≤ s) (x : A) :
    ‖((g⁻¹ : Aˣ) : A) * x * g‖ ≤ (1 + s) ^ 2 * ‖x‖ := by
  have hnorm {a : A} (ha : ‖a - 1‖ ≤ s) : ‖a‖ ≤ 1 + s := by
    have := norm_sub_norm_le a 1
    have h1 : ‖(1 : A)‖ ≤ 1 := norm_one_le_one
    linarith
  have hs : 0 ≤ s := (norm_nonneg _).trans hg.1
  calc _ ≤ ‖((g⁻¹ : Aˣ) : A)‖ * ‖x‖ * ‖(g : A)‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ (1 + s) * ‖x‖ * (1 + s) := by
        gcongr
        · exact hnorm hg.2
        · exact hnorm hg.1
    _ = (1 + s) ^ 2 * ‖x‖ := by ring

/-- **The logarithm of four factors near `1`** is the sum of their deviations from `1` up to
`(50 + 100 C₂) (c₁ + c₂)²`, the deviations at most `c₁, 4 c₂, c₂, c₁`. -/
theorem norm_localLog_mul_mul_mul_sub_le {ρ C₂ : ℝ}
    (hlog : ∀ a : A, ‖a - 1‖ ≤ ρ → ‖localLog ℂ A a - (a - 1)‖ ≤ C₂ * ‖a - 1‖ ^ 2)
    (hC₂ : 0 ≤ C₂) {a b c d : A} {c₁ c₂ : ℝ} (ha : ‖a - 1‖ ≤ c₁) (hb : ‖b - 1‖ ≤ 4 * c₂)
    (hc : ‖c - 1‖ ≤ c₂) (hd : ‖d - 1‖ ≤ c₁) (hσ : 10 * (c₁ + c₂) ≤ 1)
    (hρ : 10 * (c₁ + c₂) ≤ ρ) :
    ‖localLog ℂ A (a * b * c * d) - ((a - 1) + (b - 1) + (c - 1) + (d - 1))‖ ≤
      (50 + 100 * C₂) * (c₁ + c₂) ^ 2 := by
  have hc₁ : 0 ≤ c₁ := (norm_nonneg _).trans ha
  have hc₂ : 0 ≤ c₂ := (norm_nonneg _).trans hc
  have h4 := norm_mul_mul_mul_sub_one_sub_le a b c d ha hb hc hd (by linarith)
  have h4' : 2 * (c₁ + 4 * c₂ + c₂ + c₁) ^ 2 ≤ 50 * (c₁ + c₂) ^ 2 := by nlinarith
  have hsum : ‖(a - 1) + (b - 1) + (c - 1) + (d - 1)‖ ≤ c₁ + 4 * c₂ + c₂ + c₁ := by
    have e₁ := norm_add_le ((a - 1) + (b - 1) + (c - 1)) (d - 1)
    have e₂ := norm_add_le ((a - 1) + (b - 1)) (c - 1)
    have e₃ := norm_add_le (a - 1) (b - 1)
    linarith
  have hT : ‖a * b * c * d - 1‖ ≤ 10 * (c₁ + c₂) := by
    have e : a * b * c * d - 1 = (a * b * c * d - 1 - ((a - 1) + (b - 1) + (c - 1) + (d - 1))) +
        ((a - 1) + (b - 1) + (c - 1) + (d - 1)) := by abel
    rw [e]
    have := norm_add_le (a * b * c * d - 1 - ((a - 1) + (b - 1) + (c - 1) + (d - 1)))
      ((a - 1) + (b - 1) + (c - 1) + (d - 1))
    nlinarith
  have hl := hlog _ (hT.trans hρ)
  have hl' : C₂ * ‖a * b * c * d - 1‖ ^ 2 ≤ 100 * C₂ * (c₁ + c₂) ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hT 2
    nlinarith
  have e : localLog ℂ A (a * b * c * d) - ((a - 1) + (b - 1) + (c - 1) + (d - 1)) =
      (localLog ℂ A (a * b * c * d) - (a * b * c * d - 1)) +
        (a * b * c * d - 1 - ((a - 1) + (b - 1) + (c - 1) + (d - 1))) := by abel
  rw [e]
  have := norm_add_le (localLog ℂ A (a * b * c * d) - (a * b * c * d - 1))
    (a * b * c * d - 1 - ((a - 1) + (b - 1) + (c - 1) + (d - 1)))
  nlinarith

/-- **The exponential to second order**: for `‖x‖ ≤ μ ≤ 1`, `‖e^x - 1 - x‖ ≤ μ²` and
`‖e^x - 1‖ ≤ μ + μ²`. -/
theorem norm_exp_sub_one_sub_le_of_le {x : A} {μ : ℝ} (hx : ‖x‖ ≤ μ) (hμ : μ ≤ 1) :
    ‖exp x - 1 - x‖ ≤ μ ^ 2 ∧ ‖exp x - 1‖ ≤ μ + μ ^ 2 := by
  have h := norm_exp_sub_one_sub_le_sq x (hx.trans hμ)
  have h2 : ‖x‖ ^ 2 ≤ μ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
  have h3 := norm_sub_norm_le (exp x - 1) x
  exact ⟨h.trans h2, by linarith only [h, h2, h3, hx]⟩

/-- **The product of the averages, the bookkeeping** (CMP 98 (169)): `D - 1 - A_w` as the
remainder of four factors, three second-order expansions, the pair `W, W⁻¹` and the remainders of
the logarithms. -/
theorem gaugeProduct_assembly (D P Q W Wi X m m₁ m₂ A₁ A₂ Aw gi g : A) :
    D - 1 - Aw =
      (D - 1 - ((P - 1) + (Q - 1) + (W - 1) + (X - 1))) + (P - 1 - -m₂) +
        (Q - 1 - -(gi * m₁ * g)) + (X - 1 - m) + ((W - 1) + (Wi - 1)) +
        (-(gi * (m₁ - A₁) * g) - (m₂ - A₂) + (m - ((Wi - 1) + gi * A₁ * g + A₂ + Aw))) := by
  noncomm_ring

/-- **The product of the averages, the algebra** (CMP 98 (169)): with `m₁, m₂` within
`C₂ σ²` of `A₁, A₂` and `m` within `(50 + 100 C₂) σ²` of `(W⁻¹ - 1) + g⁻¹ A₁ g + A₂ + A_w`,
`σ = c₁ + c₂`, the element `e^{-m₂} (g⁻¹ e^{-m₁} g) W e^{m}` is `1 + A_w` up to
`(1165 + 105 C₂) σ²`. -/
theorem norm_exp_mul_conj_mul_exp_sub_le {m m₁ m₂ A₁ A₂ Aw : A} {g W : Aˣ} {c₁ c₂ C₂ : ℝ}
    (hg : ‖(g : A)‖ ≤ 2 ∧ ‖((g⁻¹ : Aˣ) : A)‖ ≤ 2)
    (hW : ‖(W : A) - 1‖ ≤ c₁ ∧ ‖((W⁻¹ : Aˣ) : A) - 1‖ ≤ c₁)
    (hA₁ : ‖A₁‖ ≤ c₂) (hA₂ : ‖A₂‖ ≤ c₂) (hAw : ‖Aw‖ ≤ c₁)
    (hm₁ : ‖m₁ - A₁‖ ≤ C₂ * (c₁ + c₂) ^ 2) (hm₂ : ‖m₂ - A₂‖ ≤ C₂ * (c₁ + c₂) ^ 2)
    (hm : ‖m - ((((W⁻¹ : Aˣ) : A) - 1) + ((g⁻¹ : Aˣ) : A) * A₁ * g + A₂ + Aw)‖ ≤
      (50 + 100 * C₂) * (c₁ + c₂) ^ 2)
    (hC₂ : 0 ≤ C₂) (hσ : (1200 + 120 * C₂) * (c₁ + c₂) ≤ 1) :
    ‖exp (-m₂) * (((g⁻¹ : Aˣ) : A) * exp (-m₁) * g) * W * exp m - 1 - Aw‖ ≤
      (1165 + 105 * C₂) * (c₁ + c₂) ^ 2 := by
  have hc₁ : 0 ≤ c₁ := (norm_nonneg _).trans hW.1
  have hc₂ : 0 ≤ c₂ := (norm_nonneg _).trans hA₁
  set σ := c₁ + c₂ with hσdef
  have hσ0 : 0 ≤ σ := add_nonneg hc₁ hc₂
  have hCσ0 : 0 ≤ C₂ * σ := mul_nonneg hC₂ hσ0
  have hσ1 : σ ≤ 1 / 1200 := by linarith only [hσ, hCσ0]
  have hσσ : σ ^ 2 ≤ σ / 1200 := by
    have := mul_le_mul_of_nonneg_left hσ1 hσ0
    linarith only [this]
  have hsq : C₂ * σ ^ 2 ≤ σ / 120 := by
    have h : C₂ * σ ≤ 1 / 120 := by linarith only [hσ, hσ0]
    have := mul_le_mul_of_nonneg_right h hσ0
    linarith only [this]
  have h50 : (50 + 100 * C₂) * σ ^ 2 ≤ σ := by linarith only [hσσ, hsq, hσ0]
  set gi : A := ((g⁻¹ : Aˣ) : A) with hgi
  have hconj (x : A) : ‖gi * x * g‖ ≤ 4 * ‖x‖ := by
    calc _ ≤ ‖gi‖ * ‖x‖ * ‖(g : A)‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 2 * ‖x‖ * 2 := by
          gcongr
          · exact hg.2
          · exact hg.1
      _ = 4 * ‖x‖ := by ring
  -- the logarithms
  have hm₁n : ‖m₁‖ ≤ 2 * σ := by
    linarith only [norm_sub_norm_le m₁ A₁, hm₁, hA₁, hsq, hc₁, hσdef, hσ0]
  have hm₂n : ‖m₂‖ ≤ 2 * σ := by
    linarith only [norm_sub_norm_le m₂ A₂, hm₂, hA₂, hsq, hc₁, hσdef, hσ0]
  have hlin : ‖(((W⁻¹ : Aˣ) : A) - 1) + gi * A₁ * g + A₂ + Aw‖ ≤ 5 * σ := by
    have e₁ := norm_add_le ((((W⁻¹ : Aˣ) : A) - 1) + gi * A₁ * g + A₂) Aw
    have e₂ := norm_add_le ((((W⁻¹ : Aˣ) : A) - 1) + gi * A₁ * g) A₂
    have e₃ := norm_add_le (((W⁻¹ : Aˣ) : A) - 1) (gi * A₁ * g)
    linarith only [e₁, e₂, e₃, hconj A₁, hW.2, hA₁, hA₂, hAw, hσdef, hc₁, hc₂]
  have hmn : ‖m‖ ≤ 6 * σ := by
    linarith only [norm_sub_norm_le m ((((W⁻¹ : Aˣ) : A) - 1) + gi * A₁ * g + A₂ + Aw), hm,
      hlin, h50]
  -- the exponentials
  obtain ⟨hP, hP1⟩ := norm_exp_sub_one_sub_le_of_le (x := -m₂) (μ := 2 * σ)
    (by rwa [norm_neg]) (by linarith only [hσ1])
  have hP1' : ‖exp (-m₂) - 1‖ ≤ 3 * σ := by linarith only [hP1, hσσ, hσ0]
  obtain ⟨hQe, hQe1⟩ := norm_exp_sub_one_sub_le_of_le (x := -m₁) (μ := 2 * σ)
    (by rwa [norm_neg]) (by linarith only [hσ1])
  have eQ : gi * exp (-m₁) * g - 1 = gi * (exp (-m₁) - 1) * g := by
    rw [mul_sub, sub_mul, mul_one, hgi, Units.inv_mul]
  have hQ : ‖gi * exp (-m₁) * g - 1 - -(gi * m₁ * g)‖ ≤ 16 * σ ^ 2 := by
    have e : gi * exp (-m₁) * g - 1 - -(gi * m₁ * g) = gi * (exp (-m₁) - 1 - -m₁) * g := by
      rw [eQ]
      noncomm_ring
    rw [e]
    linarith only [hconj (exp (-m₁) - 1 - -m₁), hQe]
  have hQ1 : ‖gi * exp (-m₁) * g - 1‖ ≤ 12 * σ := by
    rw [eQ]
    linarith only [hconj (exp (-m₁) - 1), hQe1, hσσ, hσ0]
  obtain ⟨hX, hX1⟩ := norm_exp_sub_one_sub_le_of_le (x := m) (μ := 6 * σ) hmn
    (by linarith only [hσ1])
  have hX1' : ‖exp m - 1‖ ≤ 7 * σ := by linarith only [hX1, hσσ, hσ0]
  have hW1 : ‖(W : A) - 1‖ ≤ σ := by linarith only [hW.1, hσdef, hc₂]
  have hWi1 : ‖((W⁻¹ : Aˣ) : A) - 1‖ ≤ σ := by linarith only [hW.2, hσdef, hc₂]
  -- four factors
  have h4 := norm_mul_mul_mul_sub_one_sub_le (exp (-m₂)) (gi * exp (-m₁) * g) (W : A) (exp m)
    hP1' hQ1 hW1 hX1' (by linarith only [hσ1, hσ0])
  -- `W` and `W⁻¹`
  have hWW : ‖((W : A) - 1) + (((W⁻¹ : Aˣ) : A) - 1)‖ ≤ σ ^ 2 := by
    have e : ((W : A) - 1) + (((W⁻¹ : Aˣ) : A) - 1) =
        -(((W : A) - 1) * (((W⁻¹ : Aˣ) : A) - 1)) := by
      have e' : ((W : A) - 1) * (((W⁻¹ : Aˣ) : A) - 1) =
          (W : A) * ((W⁻¹ : Aˣ) : A) - W - ((W⁻¹ : Aˣ) : A) + 1 := by noncomm_ring
      rw [e', Units.mul_inv]
      abel
    rw [e, norm_neg, sq]
    exact (norm_mul_le _ _).trans (mul_le_mul hW1 hWi1 (norm_nonneg _) hσ0)
  -- the remainders of the logarithms
  have hE : ‖-(gi * (m₁ - A₁) * g) - (m₂ - A₂) +
      (m - ((((W⁻¹ : Aˣ) : A) - 1) + gi * A₁ * g + A₂ + Aw))‖ ≤
      (50 + 105 * C₂) * σ ^ 2 := by
    have e₁ := norm_add_le (-(gi * (m₁ - A₁) * g) - (m₂ - A₂))
      (m - ((((W⁻¹ : Aˣ) : A) - 1) + gi * A₁ * g + A₂ + Aw))
    have e₂ := norm_sub_le (-(gi * (m₁ - A₁) * g)) (m₂ - A₂)
    rw [norm_neg] at e₂
    linarith only [e₁, e₂, hconj (m₁ - A₁), hm₁, hm₂, hm]
  -- assembly
  rw [gaugeProduct_assembly (exp (-m₂) * (gi * exp (-m₁) * g) * W * exp m) (exp (-m₂))
    (gi * exp (-m₁) * g) (W : A) ((W⁻¹ : Aˣ) : A) (exp m) m m₁ m₂ A₁ A₂ Aw gi g]
  have h6 (a b c d e f : A) :
      ‖a + b + c + d + e + f‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f‖ := by
    have := norm_add₄_le (a := a) (b := b) (c := c) (d := d)
    have := norm_add₃_le (a := a + b + c + d) (b := e) (c := f)
    linarith
  refine (h6 _ _ _ _ _ _).trans ?_
  linarith only [h4, hP, hQ, hX, hWW, hE]

end Algebra

/-! ### One step -/

section RelativeProduct

variable {X : Type*} [AddCommGroup X]

/-- **The relative transport of a product** `v₁ v₂ w` (CMP 98 (168)): with `T_v` the relative
transport of `v` from `x` along `Γ` and `H` the transport of the background,
`T_{v₁ v₂ w} = w(x)⁻¹ (v₂(x)⁻¹ T_{v₁} v₂(x)) T_{v₂} (H w(end) H⁻¹)`. -/
theorem relTransport_mul_mul {e : ι → X} (V : LatticeLink X ι → Aˣ) (v₁ v₂ w : X → Aˣ) (x : X)
    (Γ : List (ι × Bool)) :
    relTransport e V (fun y ↦ v₁ y * v₂ y * w y) x Γ =
      (w x)⁻¹ * ((v₂ x)⁻¹ * relTransport e V v₁ x Γ * v₂ x) * relTransport e V v₂ x Γ *
        (pathHolonomy e V x Γ * w (pathEnd e x Γ) * (pathHolonomy e V x Γ)⁻¹) := by
  simp only [relTransport]
  group

/-- **The relative transport of a product** at a unitary background: if `v = v₁ v₂ D` with `D`
within `ε` of `1`, the relative transports of `v₁, v₂` within `c`, `v₂(x)` within `α ≤ 1` of `1`
and `S = 2 ε + (2 + 3 α) c ≤ 1`, the relative transport of `v` is within `S + 2 S²` of `1`. -/
theorem norm_relTransport_sub_one_le_of_mul_inv_mul {e : ι → X} {V : LatticeLink X ι → Aˣ}
    (hV : ∀ l, ‖((V l : Aˣ) : A)‖ ≤ 1 ∧ ‖(((V l)⁻¹ : Aˣ) : A)‖ ≤ 1) {v₁ v₂ v : X → Aˣ}
    {x : X} {Γ : List (ι × Bool)} {α ε c : ℝ}
    (hD : GaugeValueLE (fun y ↦ (v₁ y * v₂ y)⁻¹ * v y) ε)
    (hv₂ : ‖((v₂ x : Aˣ) : A) - 1‖ ≤ α ∧ ‖(((v₂ x)⁻¹ : Aˣ) : A) - 1‖ ≤ α) (hα : α ≤ 1)
    (h₁ : ‖((relTransport e V v₁ x Γ : Aˣ) : A) - 1‖ ≤ c)
    (h₂ : ‖((relTransport e V v₂ x Γ : Aˣ) : A) - 1‖ ≤ c)
    (hS : 2 * ε + (2 + 3 * α) * c ≤ 1) :
    ‖((relTransport e V v x Γ : Aˣ) : A) - 1‖ ≤
      (2 * ε + (2 + 3 * α) * c) + 2 * (2 * ε + (2 + 3 * α) * c) ^ 2 := by
  obtain ⟨D, hD', rfl⟩ : ∃ D : X → Aˣ, GaugeValueLE D ε ∧ v = fun y ↦ v₁ y * v₂ y * D y :=
    ⟨_, hD, funext fun y ↦ (mul_inv_cancel_left _ _).symm⟩
  have hα0 : 0 ≤ α := (norm_nonneg _).trans hv₂.1
  have hc0 : 0 ≤ c := (norm_nonneg _).trans h₁
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hD' x).1
  rw [relTransport_mul_mul]
  simp only [Units.val_mul]
  have hH : ‖((pathHolonomy e V x Γ : Aˣ) : A)‖ ≤ 1 ∧
      ‖(((pathHolonomy e V x Γ)⁻¹ : Aˣ) : A)‖ ≤ 1 := by
    have h := norm_pathHolonomy_units_le (e := e) le_rfl hV x Γ
    simpa only [one_pow] using h
  have hb : ‖(((v₂ x)⁻¹ : Aˣ) : A) * (relTransport e V v₁ x Γ : A) * (v₂ x : A) - 1‖ ≤
      (1 + α) ^ 2 * c := by
    have e' : (((v₂ x)⁻¹ : Aˣ) : A) * (relTransport e V v₁ x Γ : A) * (v₂ x : A) - 1 =
        (((v₂ x)⁻¹ : Aˣ) : A) * ((relTransport e V v₁ x Γ : A) - 1) * (v₂ x : A) := by
      rw [mul_sub, sub_mul, mul_one, Units.inv_mul]
    rw [e']
    exact (norm_units_inv_mul_mul_le hv₂ _).trans
      (mul_le_mul_of_nonneg_left h₁ (sq_nonneg _))
  have hd : ‖((pathHolonomy e V x Γ : Aˣ) : A) * (D (pathEnd e x Γ) : A) *
      (((pathHolonomy e V x Γ)⁻¹ : Aˣ) : A) - 1‖ ≤ ε := by
    have e' : ((pathHolonomy e V x Γ : Aˣ) : A) * (D (pathEnd e x Γ) : A) *
        (((pathHolonomy e V x Γ)⁻¹ : Aˣ) : A) - 1 =
        ((pathHolonomy e V x Γ : Aˣ) : A) * ((D (pathEnd e x Γ) : A) - 1) *
          (((pathHolonomy e V x Γ)⁻¹ : Aˣ) : A) := by
      rw [mul_sub, sub_mul, mul_one, Units.mul_inv]
    rw [e']
    exact (norm_units_conj_le hH _).trans (hD' _).1
  have hsq : (1 + α) ^ 2 * c ≤ (1 + 3 * α) * c := by
    have : (1 + α) ^ 2 ≤ 1 + 3 * α := by nlinarith only [hα, hα0]
    exact mul_le_mul_of_nonneg_right this hc0
  have hsum : ε + (1 + α) ^ 2 * c + c + ε ≤ 2 * ε + (2 + 3 * α) * c := by
    linarith only [hsq]
  have h4 := norm_mul_mul_mul_sub_one_sub_le _ _ _ _ (hD' x).2 hb h₂ hd
    (by linarith only [hsum, hS])
  have hsq' : (ε + (1 + α) ^ 2 * c + c + ε) ^ 2 ≤ (2 * ε + (2 + 3 * α) * c) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsum 2
  set P := (((D x)⁻¹ : Aˣ) : A) * ((((v₂ x)⁻¹ : Aˣ) : A) * (relTransport e V v₁ x Γ : A) *
    (v₂ x : A)) * (relTransport e V v₂ x Γ : A) * (((pathHolonomy e V x Γ : Aˣ) : A) *
    (D (pathEnd e x Γ) : A) * (((pathHolonomy e V x Γ)⁻¹ : Aˣ) : A)) with hP
  set sm := ((((D x)⁻¹ : Aˣ) : A) - 1) +
    ((((v₂ x)⁻¹ : Aˣ) : A) * (relTransport e V v₁ x Γ : A) * (v₂ x : A) - 1) +
    ((relTransport e V v₂ x Γ : A) - 1) + (((pathHolonomy e V x Γ : Aˣ) : A) *
      (D (pathEnd e x Γ) : A) * (((pathHolonomy e V x Γ)⁻¹ : Aˣ) : A) - 1) with hsm
  have hsmn : ‖sm‖ ≤ ε + (1 + α) ^ 2 * c + c + ε := by
    have := norm_add₄_le (a := (((D x)⁻¹ : Aˣ) : A) - 1)
      (b := (((v₂ x)⁻¹ : Aˣ) : A) * (relTransport e V v₁ x Γ : A) * (v₂ x : A) - 1)
      (c := (relTransport e V v₂ x Γ : A) - 1) (d := ((pathHolonomy e V x Γ : Aˣ) : A) *
        (D (pathEnd e x Γ) : A) * (((pathHolonomy e V x Γ)⁻¹ : Aˣ) : A) - 1)
    linarith only [this, (hD' x).2, hb, h₂, hd]
  have e' : P - 1 = (P - 1 - sm) + sm := by abel
  rw [e']
  have := norm_add_le (P - 1 - sm) sm
  linarith only [this, h4, hsmn, hsum, hsq']

end RelativeProduct

section Step

variable [Fintype ι] [LinearOrder ι] {F : (ι → ℤ) → Finset (List (ι × Bool))} {L N : ℕ}
  [NeZero L] [NeZero N]

omit [NeZero N] in
/-- **One step of the averages of a product** (CMP 98 (168)–(170)): see the module
documentation; `v = v₁ v₂ w` with `w` within `c₁` of `1`. -/
theorem norm_gaugeTransformAverage_mul_inv_mul_sub_one_le (hF : IsContourChoice F) {ρ C₂ : ℝ}
    (hlog : ∀ a : A, ‖a - 1‖ ≤ ρ → ‖localLog ℂ A a - (a - 1)‖ ≤ C₂ * ‖a - 1‖ ^ 2)
    (hC₂ : 0 ≤ C₂) (V : LatticeLink (ι → ZMod (L * N)) ι → Aˣ)
    (hV : ∀ l, ‖((V l : Aˣ) : A)‖ ≤ 1 ∧ ‖(((V l)⁻¹ : Aˣ) : A)‖ ≤ 1)
    (v₁ v₂ v : (ι → ZMod (L * N)) → Aˣ) (z : ι → ZMod N) {c₁ c₂ : ℝ}
    (hw : GaugeValueLE (fun x ↦ (v₁ x * v₂ x)⁻¹ * v x) c₁)
    (hT : ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n,
      ‖((relTransport (Pi.single · 1) V v₁ (torusBlockCenter L N z) Γ : Aˣ) : A) - 1‖ ≤ c₂ ∧
      ‖((relTransport (Pi.single · 1) V v₂ (torusBlockCenter L N z) Γ : Aˣ) : A) - 1‖ ≤ c₂)
    (hv₂ : ‖((v₂ (torusBlockCenter L N z) : Aˣ) : A) - 1‖ ≤ 1 ∧
      ‖(((v₂ (torusBlockCenter L N z))⁻¹ : Aˣ) : A) - 1‖ ≤ 1)
    (hσ : (1200 + 120 * C₂) * (c₁ + c₂) ≤ 1) (hρ : 10 * (c₁ + c₂) ≤ ρ) :
    ‖(((gaugeTransformAverage F L N V v₁ z * gaugeTransformAverage F L N V v₂ z)⁻¹ *
        gaugeTransformAverage F L N V v z : Aˣ) : A) - 1‖ ≤
        c₁ + (1200 + 120 * C₂) * (c₁ + c₂) ^ 2 ∧
      ‖((((gaugeTransformAverage F L N V v₁ z * gaugeTransformAverage F L N V v₂ z)⁻¹ *
        gaugeTransformAverage F L N V v z)⁻¹ : Aˣ) : A) - 1‖ ≤
        c₁ + (1200 + 120 * C₂) * (c₁ + c₂) ^ 2 := by
  obtain ⟨w, hwv, rfl⟩ : ∃ w : (ι → ZMod (L * N)) → Aˣ, GaugeValueLE w c₁ ∧
      v = fun x ↦ v₁ x * v₂ x * w x :=
    ⟨_, hw, funext fun x ↦ (mul_inv_cancel_left _ _).symm⟩
  set y := torusBlockCenter L N z with hy
  have hc₁ : 0 ≤ c₁ := (norm_nonneg _).trans (hwv y).1
  have hc₂ : 0 ≤ c₂ := by
    obtain ⟨n, hn⟩ := (hF 0).1
    have h0 : (0 : ι → ℤ) ∈ blockOffsets L := mem_blockOffsets.2 fun μ ↦ by
      have := NeZero.pos L
      simp only [Pi.zero_apply]
      omega
    exact (norm_nonneg _).trans (hT 0 h0 n hn).1
  have hσ0 : 0 ≤ c₁ + c₂ := add_nonneg hc₁ hc₂
  have hCσ0 : 0 ≤ C₂ * (c₁ + c₂) := mul_nonneg hC₂ hσ0
  have hσ1 : c₁ + c₂ ≤ 1 / 1200 := by linarith only [hσ, hCσ0]
  set m₁ := gaugeTransformAverageLog F L N V v₁ z with hm₁def
  set m₂ := gaugeTransformAverageLog F L N V v₂ z with hm₂def
  set m := gaugeTransformAverageLog F L N V (fun x ↦ v₁ x * v₂ x * w x) z with hmdef
  set A₁ := contourAverage F L fun _ Γ ↦
    ((relTransport (Pi.single · 1) V v₁ y Γ : Aˣ) : A) - 1 with hA₁def
  set A₂ := contourAverage F L fun _ Γ ↦
    ((relTransport (Pi.single · 1) V v₂ y Γ : Aˣ) : A) - 1 with hA₂def
  set Aw := contourAverage F L fun _ Γ ↦
    ((pathHolonomy (Pi.single · 1) V y Γ : Aˣ) : A) *
      (((w (pathEnd (Pi.single · 1) y Γ) : Aˣ) : A) - 1) *
      (((pathHolonomy (Pi.single · 1) V y Γ)⁻¹ : Aˣ) : A) with hAwdef
  have hnorm {a : A} (ha : ‖a - 1‖ ≤ 1) : ‖a‖ ≤ 2 := by
    have := norm_sub_norm_le a 1
    have h1 : ‖(1 : A)‖ ≤ 1 := norm_one_le_one
    linarith
  have hgn : ‖(v₂ y : A)‖ ≤ 2 ∧ ‖(((v₂ y)⁻¹ : Aˣ) : A)‖ ≤ 2 := ⟨hnorm hv₂.1, hnorm hv₂.2⟩
  have hH (Γ : List (ι × Bool)) :
      ‖((pathHolonomy (Pi.single · 1) V y Γ : Aˣ) : A)‖ ≤ 1 ∧
        ‖(((pathHolonomy (Pi.single · 1) V y Γ)⁻¹ : Aˣ) : A)‖ ≤ 1 := by
    have h := norm_pathHolonomy_units_le (e := (Pi.single · 1)) le_rfl hV y Γ
    simpa only [one_pow] using h
  have hA₁ : ‖A₁‖ ≤ c₂ := norm_contourAverage_le hF fun n hn Γ hΓ ↦ (hT n hn Γ hΓ).1
  have hA₂ : ‖A₂‖ ≤ c₂ := norm_contourAverage_le hF fun n hn Γ hΓ ↦ (hT n hn Γ hΓ).2
  have hAw : ‖Aw‖ ≤ c₁ := norm_contourAverage_le hF fun n hn Γ hΓ ↦
    (norm_units_conj_le (hH Γ) _).trans (hwv _).1
  have hlogc {T : Aˣ} (hT' : ‖(T : A) - 1‖ ≤ c₂) :
      ‖localLog ℂ A (T : A) - ((T : A) - 1)‖ ≤ C₂ * (c₁ + c₂) ^ 2 := by
    refine (hlog _ (hT'.trans (by linarith only [hρ, hc₁, hc₂]))).trans ?_
    have := pow_le_pow_left₀ (norm_nonneg _)
      (hT'.trans (by linarith only [hc₁] : c₂ ≤ c₁ + c₂)) 2
    exact mul_le_mul_of_nonneg_left this hC₂
  have hm₁ : ‖m₁ - A₁‖ ≤ C₂ * (c₁ + c₂) ^ 2 := by
    rw [hm₁def, hA₁def, gaugeTransformAverageLog, ← contourAverage_sub]
    exact norm_contourAverage_le hF fun n hn Γ hΓ ↦ hlogc (hT n hn Γ hΓ).1
  have hm₂ : ‖m₂ - A₂‖ ≤ C₂ * (c₁ + c₂) ^ 2 := by
    rw [hm₂def, hA₂def, gaugeTransformAverageLog, ← contourAverage_sub]
    exact norm_contourAverage_le hF fun n hn Γ hΓ ↦ hlogc (hT n hn Γ hΓ).2
  have hm : ‖m - (((((w y)⁻¹ : Aˣ) : A) - 1) + (((v₂ y)⁻¹ : Aˣ) : A) * A₁ * (v₂ y : A) + A₂ +
      Aw)‖ ≤ (50 + 100 * C₂) * (c₁ + c₂) ^ 2 := by
    have key : m - (((((w y)⁻¹ : Aˣ) : A) - 1) + (((v₂ y)⁻¹ : Aˣ) : A) * A₁ * (v₂ y : A) + A₂ +
        Aw) =
        contourAverage F L fun _ Γ ↦
          localLog ℂ A ((relTransport (Pi.single · 1) V (fun x ↦ v₁ x * v₂ x * w x) y Γ :
            Aˣ) : A) -
          (((((w y)⁻¹ : Aˣ) : A) - 1) +
            (((v₂ y)⁻¹ : Aˣ) : A) * (((relTransport (Pi.single · 1) V v₁ y Γ : Aˣ) : A) - 1) *
              (v₂ y : A) +
            (((relTransport (Pi.single · 1) V v₂ y Γ : Aˣ) : A) - 1) +
            ((pathHolonomy (Pi.single · 1) V y Γ : Aˣ) : A) *
              (((w (pathEnd (Pi.single · 1) y Γ) : Aˣ) : A) - 1) *
              (((pathHolonomy (Pi.single · 1) V y Γ)⁻¹ : Aˣ) : A)) := by
      rw [contourAverage_sub, contourAverage_add, contourAverage_add, contourAverage_add,
        contourAverage_const hF, ← mul_contourAverage_mul]
      rfl
    rw [key]
    refine norm_contourAverage_le hF fun n hn Γ hΓ ↦ ?_
    rw [relTransport_mul_mul]
    simp only [Units.val_mul]
    have e₁ : (((v₂ y)⁻¹ : Aˣ) : A) * (relTransport (Pi.single · 1) V v₁ y Γ : A) *
        (v₂ y : A) - 1 = (((v₂ y)⁻¹ : Aˣ) : A) *
          ((relTransport (Pi.single · 1) V v₁ y Γ : A) - 1) * (v₂ y : A) := by
      rw [mul_sub, sub_mul, mul_one, Units.inv_mul]
    have e₂ : ((pathHolonomy (Pi.single · 1) V y Γ : Aˣ) : A) *
        (w (pathEnd (Pi.single · 1) y Γ) : A) *
        (((pathHolonomy (Pi.single · 1) V y Γ)⁻¹ : Aˣ) : A) - 1 =
        ((pathHolonomy (Pi.single · 1) V y Γ : Aˣ) : A) *
          ((w (pathEnd (Pi.single · 1) y Γ) : A) - 1) *
          (((pathHolonomy (Pi.single · 1) V y Γ)⁻¹ : Aˣ) : A) := by
      rw [mul_sub, sub_mul, mul_one, Units.mul_inv]
    have hb : ‖(((v₂ y)⁻¹ : Aˣ) : A) * (relTransport (Pi.single · 1) V v₁ y Γ : A) *
        (v₂ y : A) - 1‖ ≤ 4 * c₂ := by
      rw [e₁]
      refine (norm_units_inv_mul_mul_le hv₂ _).trans ?_
      linarith only [(hT n hn Γ hΓ).1]
    have hd : ‖((pathHolonomy (Pi.single · 1) V y Γ : Aˣ) : A) *
        (w (pathEnd (Pi.single · 1) y Γ) : A) *
        (((pathHolonomy (Pi.single · 1) V y Γ)⁻¹ : Aˣ) : A) - 1‖ ≤ c₁ := by
      rw [e₂]
      exact (norm_units_conj_le (hH Γ) _).trans (hwv _).1
    have h := norm_localLog_mul_mul_mul_sub_le hlog hC₂ (hwv y).2 hb (hT n hn Γ hΓ).2 hd
      (by linarith only [hσ1]) hρ
    rw [e₁, e₂] at h
    exact h
  -- the product of the averages
  have hid : (((gaugeTransformAverage F L N V v₁ z * gaugeTransformAverage F L N V v₂ z)⁻¹ *
      gaugeTransformAverage F L N V (fun x ↦ v₁ x * v₂ x * w x) z : Aˣ) : A) =
      exp (-m₂) * ((((v₂ y)⁻¹ : Aˣ) : A) * exp (-m₁) * (v₂ y : A)) * (w y : A) * exp m := by
    have e : (gaugeTransformAverage F L N V v₁ z * gaugeTransformAverage F L N V v₂ z)⁻¹ *
        gaugeTransformAverage F L N V (fun x ↦ v₁ x * v₂ x * w x) z =
        (expUnit m₂)⁻¹ * ((v₂ y)⁻¹ * (expUnit m₁)⁻¹ * v₂ y) * w y * expUnit m := by
      simp only [gaugeTransformAverage, ← hy, ← hm₁def, ← hm₂def, ← hmdef]
      group
    rw [e]
    simp only [Units.val_mul, coe_expUnit, coe_expUnit_inv]
  have hD := norm_exp_mul_conj_mul_exp_sub_le hgn (hwv y) hA₁ hA₂ hAw hm₁ hm₂ hm hC₂ hσ
  rw [← hid] at hD
  set D := (gaugeTransformAverage F L N V v₁ z * gaugeTransformAverage F L N V v₂ z)⁻¹ *
      gaugeTransformAverage F L N V (fun x ↦ v₁ x * v₂ x * w x) z with hDdef
  have hD1 : ‖(D : A) - 1‖ ≤ c₁ + (1165 + 105 * C₂) * (c₁ + c₂) ^ 2 := by
    have := norm_add_le ((D : A) - 1 - Aw) Aw
    rw [sub_add_cancel] at this
    linarith only [this, hD, hAw]
  have hK1 : (1165 + 105 * C₂) * (c₁ + c₂) ≤ 1 := by linarith only [hσ, hCσ0, hσ0]
  have hsq : (1165 + 105 * C₂) * (c₁ + c₂) ^ 2 ≤ c₁ + c₂ := by
    have := mul_le_mul_of_nonneg_right hK1 hσ0
    linarith only [this]
  have hpos : 0 ≤ (27 + 15 * C₂) * (c₁ + c₂) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  constructor
  · linarith only [hD1, hpos, sq_nonneg (c₁ + c₂)]
  · have h2 : c₁ + (1165 + 105 * C₂) * (c₁ + c₂) ^ 2 ≤ 2 * (c₁ + c₂) := by
      linarith only [hsq, hc₂]
    have h0 : 0 ≤ c₁ + (1165 + 105 * C₂) * (c₁ + c₂) ^ 2 :=
      add_nonneg hc₁ (mul_nonneg (by linarith) (sq_nonneg _))
    have hinv := norm_units_inv_sub_one_le_of_le hD1 (by linarith only [h2, hσ1])
    refine hinv.trans ?_
    have := pow_le_pow_left₀ h0 h2 2
    linarith only [this, hpos, sq_nonneg (c₁ + c₂)]

end Step

/-! ### Values of a product -/

section ProductBounds

/-- **The values of a product**: if `v = v₁ v₂ D` with `v₁, v₂` within `α ≤ 1` and `D` within
`ε` of `1`, then `v` is within `2 α + α² + 4 ε` of `1`. -/
theorem gaugeValueLE_of_mul_inv_mul {X : Type*} {v₁ v₂ v : X → Aˣ} {α ε : ℝ}
    (h₁ : GaugeValueLE v₁ α) (h₂ : GaugeValueLE v₂ α)
    (hD : GaugeValueLE (fun x ↦ (v₁ x * v₂ x)⁻¹ * v x) ε) (hα : α ≤ 1) :
    GaugeValueLE v (2 * α + α ^ 2 + 4 * ε) := by
  obtain ⟨D, hD', rfl⟩ : ∃ D : X → Aˣ, GaugeValueLE D ε ∧ v = fun x ↦ v₁ x * v₂ x * D x :=
    ⟨_, hD, funext fun x ↦ (mul_inv_cancel_left _ _).symm⟩
  intro x
  have hα0 : 0 ≤ α := (norm_nonneg _).trans (h₁ x).1
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hD' x).1
  have k₁ : α * ε ≤ ε := mul_le_of_le_one_left hε0 hα
  have k₂ : α * (α * ε) ≤ α * ε := mul_le_of_le_one_left (mul_nonneg hα0 hε0) hα
  constructor
  · have a := norm_mul_sub_one_le_of_le (h₁ x).1 (h₂ x).1
    have b := norm_mul_sub_one_le_of_le a (hD' x).1
    simp only [Units.val_mul]
    linarith only [b, k₁, k₂]
  · have a := norm_mul_sub_one_le_of_le (hD' x).2 (h₂ x).2
    have b := norm_mul_sub_one_le_of_le a (h₁ x).2
    simp only [mul_inv_rev, Units.val_mul]
    rw [← mul_assoc]
    linarith only [b, k₁, k₂]

/-- Weakening a bound on the values. -/
theorem GaugeValueLE.mono {X : Type*} {v : X → Aˣ} {s t : ℝ} (h : GaugeValueLE v s)
    (hst : s ≤ t) : GaugeValueLE v t :=
  fun x ↦ ⟨(h x).1.trans hst, (h x).2.trans hst⟩

end ProductBounds

/-! ### The levels of the tower -/

section Levels

variable [Fintype ι] [LinearOrder ι] {F : (ι → ℤ) → Finset (List (ι × Bool))} {L N : ℕ}

variable (A F L N) in
/-- **The averaged gauge transformation of every level** of the tower (CMP 98 (166)–(167),
`\overline{R_0 u}^{k - j}`): for `v` on `(ℤ/n_k)^ι` and the background `U`, level `j ≤ k` is the
`(k - j)`-step average on `(ℤ/n_j)^ι`, each step at the averaged background of its level
(`levelGaugeAverage_last`, `levelGaugeAverage_castSucc`); level `0` is
`iterGaugeTransformAverage` (`levelGaugeAverage_zero`). -/
noncomputable def levelGaugeAverage [NeZero L] [NeZero N] :
    (k : ℕ) → (LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary A) →
      ((ι → ZMod (towerSize L N k)) → Aˣ) → (j : Fin (k + 1)) →
        (ι → ZMod (towerSize L N j)) → Aˣ
  | 0, _, v, j => Fin.lastCases (motive := fun j : Fin 1 ↦ (ι → ZMod (towerSize L N j)) → Aˣ)
      v (fun i ↦ i.elim0) j
  | k + 1, U, v, j => Fin.lastCases
      (motive := fun j : Fin (k + 2) ↦ (ι → ZMod (towerSize L N j)) → Aˣ) v
      (fun i ↦ levelGaugeAverage k (torusBlockAverageMap L (towerSize L N k) U)
        (gaugeTransformAverage F L (towerSize L N k) (Unitary.toUnits ∘ U) v) i) j

variable [NeZero L] [NeZero N]

@[simp]
theorem levelGaugeAverage_last (k : ℕ) (U : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary A)
    (v : (ι → ZMod (towerSize L N k)) → Aˣ) :
    levelGaugeAverage A F L N k U v (Fin.last k) = v := by
  cases k <;> simp only [levelGaugeAverage, Fin.lastCases_last]

theorem levelGaugeAverage_succ_castSucc (k : ℕ)
    (U : LatticeLink (ι → ZMod (towerSize L N (k + 1))) ι → unitary A)
    (v : (ι → ZMod (towerSize L N (k + 1))) → Aˣ) (i : Fin (k + 1)) :
    levelGaugeAverage A F L N (k + 1) U v i.castSucc =
      levelGaugeAverage A F L N k (torusBlockAverageMap L (towerSize L N k) U)
        (gaugeTransformAverage F L (towerSize L N k) (Unitary.toUnits ∘ U) v) i := by
  simp only [levelGaugeAverage, Fin.lastCases_castSucc]

/-- **The coarsest level is the `k`-step average.** -/
theorem levelGaugeAverage_zero (k : ℕ)
    (U : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary A)
    (v : (ι → ZMod (towerSize L N k)) → Aˣ) :
    levelGaugeAverage A F L N k U v 0 = iterGaugeTransformAverage A F L N k U v := by
  induction k with
  | zero => exact levelGaugeAverage_last 0 U v
  | succ k ih =>
    exact (levelGaugeAverage_succ_castSucc k U v 0).trans (ih _ _)

/-- **Each level is the average of the next finer one**, at the averaged background of the finer
level. -/
theorem levelGaugeAverage_castSucc (k : ℕ)
    (U : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary A)
    (v : (ι → ZMod (towerSize L N k)) → Aˣ) (j : Fin k) :
    levelGaugeAverage A F L N k U v j.castSucc =
      gaugeTransformAverage F L (towerSize L N j)
        (Unitary.toUnits ∘ levelField A L N k U j.succ)
        (levelGaugeAverage A F L N k U v j.succ) := by
  induction k with
  | zero => exact j.elim0
  | succ k ih =>
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · have e₁ : levelGaugeAverage A F L N (k + 1) U v (Fin.last k).castSucc =
          gaugeTransformAverage F L (towerSize L N k) (Unitary.toUnits ∘ U) v :=
        (levelGaugeAverage_succ_castSucc k U v (Fin.last k)).trans (levelGaugeAverage_last k _ _)
      have e₂ : levelGaugeAverage A F L N (k + 1) U v (Fin.last k).succ = v :=
        levelGaugeAverage_last (k + 1) U v
      have e₃ : levelField A L N (k + 1) U (Fin.last k).succ = U := levelField_last (k + 1) U
      rw [e₁, e₂, e₃]
      rfl
    · have e₁ := levelGaugeAverage_succ_castSucc (F := F) k U v i.castSucc
      have e₂ := levelGaugeAverage_succ_castSucc (F := F) k U v i.succ
      have e₃ := levelField_succ_castSucc k U i.succ
      rw [e₁, ih, ← e₂, ← e₃]
      rfl

end Levels

/-! ### The class `Λ_k(U₀, α)` -/

section Class

variable [Fintype ι] [LinearOrder ι] {F : (ι → ℤ) → Finset (List (ι × Bool))} {L N : ℕ}
  [NeZero L] [NeZero N]

variable (A F L N) in
/-- **Bałaban's class `Λ_k(U₀, α)`** (CMP 98 (166)–(167)) at the unitary background `U` and the
fine spacing `η`: every level `j` of the averages of `v` (`levelGaugeAverage`) is within `α` of
`1`, with its inverse; and the relative transports of level `j + 1` at its averaged background,
from every block centre of level `j` along the chosen contours, are within `α L^{k - j} η` of
`1`, `L^{k - j} η` the spacing of level `j`. -/
structure IsGaugeAverageClass (k : ℕ)
    (U : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary A)
    (v : (ι → ZMod (towerSize L N k)) → Aˣ) (α η : ℝ) : Prop where
  /-- CMP 98 (166): every level is within `α` of `1`, with its inverse. -/
  values : ∀ j : Fin (k + 1), GaugeValueLE (levelGaugeAverage A F L N k U v j) α
  /-- CMP 98 (167): the relative transports of level `j + 1` from the block centres of level
  `j` are within `α L^{k - j} η` of `1`. -/
  transports : ∀ (j : Fin k) (z : ι → ZMod (towerSize L N j)), ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n,
      ‖((relTransport (Pi.single · 1) (Unitary.toUnits ∘ levelField A L N k U j.succ)
        (levelGaugeAverage A F L N k U v j.succ) (torusBlockCenter L (towerSize L N j) z) Γ :
          Aˣ) : A) - 1‖ ≤ α * ((L : ℝ) ^ (k - (j : ℕ)) * η)

/-- **The class at depth `k + 1`**: the finest level and its transports, and the class at depth `k`
of the average at the averaged background, at the spacing `L η`. -/
theorem isGaugeAverageClass_succ_iff (k : ℕ)
    (U : LatticeLink (ι → ZMod (towerSize L N (k + 1))) ι → unitary A)
    (v : (ι → ZMod (towerSize L N (k + 1))) → Aˣ) (α η : ℝ) :
    IsGaugeAverageClass A F L N (k + 1) U v α η ↔
      GaugeValueLE v α ∧
      (∀ z : ι → ZMod (towerSize L N k), ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n,
        ‖((relTransport (Pi.single · 1) (Unitary.toUnits ∘ U) v
          (torusBlockCenter L (towerSize L N k) z) Γ : Aˣ) : A) - 1‖ ≤ α * (L * η)) ∧
      IsGaugeAverageClass A F L N k (torusBlockAverageMap L (towerSize L N k) U)
        (gaugeTransformAverage F L (towerSize L N k) (Unitary.toUnits ∘ U) v) α (L * η) := by
  have hpow (i : Fin k) : (L : ℝ) ^ (k + 1 - (i : ℕ)) * η = (L : ℝ) ^ (k - (i : ℕ)) * (L * η) := by
    rw [Nat.sub_add_comm (Nat.le_of_lt i.2), pow_succ]
    ring
  have hlast : (L : ℝ) ^ (k + 1 - ((Fin.last k : Fin (k + 1)) : ℕ)) * η = L * η := by
    rw [Fin.val_last, Nat.add_sub_cancel_left, pow_one]
  have hpow' (i : Fin k) : (L : ℝ) ^ (k + 1 - ((i.castSucc : Fin (k + 1)) : ℕ)) * η =
      (L : ℝ) ^ (k - (i : ℕ)) * (L * η) := by
    rw [Fin.val_castSucc]
    exact hpow i
  constructor
  · rintro ⟨hval, htr⟩
    refine ⟨?_, fun z n hn Γ hΓ ↦ ?_, fun i ↦ ?_, fun i z n hn Γ hΓ ↦ ?_⟩
    · simpa only [levelGaugeAverage_last] using hval (Fin.last (k + 1))
    · have h := htr (Fin.last k) z n hn Γ hΓ
      have e₂ : levelGaugeAverage A F L N (k + 1) U v (Fin.last k).succ = v :=
        levelGaugeAverage_last (k + 1) U v
      have e₃ : levelField A L N (k + 1) U (Fin.last k).succ = U := levelField_last (k + 1) U
      rw [e₂, e₃, hlast] at h
      exact h
    · have h := hval i.castSucc
      rwa [levelGaugeAverage_succ_castSucc] at h
    · have h := htr i.castSucc z n hn Γ hΓ
      have e₂ : levelGaugeAverage A F L N (k + 1) U v i.castSucc.succ =
          levelGaugeAverage A F L N k (torusBlockAverageMap L (towerSize L N k) U)
            (gaugeTransformAverage F L (towerSize L N k) (Unitary.toUnits ∘ U) v) i.succ :=
        levelGaugeAverage_succ_castSucc k U v i.succ
      have e₃ : levelField A L N (k + 1) U i.castSucc.succ =
          levelField A L N k (torusBlockAverageMap L (towerSize L N k) U) i.succ :=
        levelField_succ_castSucc k U i.succ
      rw [e₂, e₃, hpow'] at h
      exact h
  · rintro ⟨hval, htr, hval', htr'⟩
    refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
    · refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simpa only [levelGaugeAverage_last] using hval
      · rw [levelGaugeAverage_succ_castSucc]
        exact hval' i
    · refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · intro z n hn Γ hΓ
        have e₂ : levelGaugeAverage A F L N (k + 1) U v (Fin.last k).succ = v :=
          levelGaugeAverage_last (k + 1) U v
        have e₃ : levelField A L N (k + 1) U (Fin.last k).succ = U := levelField_last (k + 1) U
        rw [e₂, e₃, hlast]
        exact htr z n hn Γ hΓ
      · intro z n hn Γ hΓ
        have e₂ : levelGaugeAverage A F L N (k + 1) U v i.castSucc.succ =
            levelGaugeAverage A F L N k (torusBlockAverageMap L (towerSize L N k) U)
              (gaugeTransformAverage F L (towerSize L N k) (Unitary.toUnits ∘ U) v) i.succ :=
          levelGaugeAverage_succ_castSucc k U v i.succ
        have e₃ : levelField A L N (k + 1) U i.castSucc.succ =
            levelField A L N k (torusBlockAverageMap L (towerSize L N k) U) i.succ :=
          levelField_succ_castSucc k U i.succ
        rw [e₂, e₃, hpow']
        exact htr' i z n hn Γ hΓ

end Class

/-! ### Proposition 8 -/

section Product

/-- The constants of Proposition 8: `C' = 3 + 4 K + 2 (5 + 4 K)²` dominates `K`, `5 + 4 K` and
`1 + 8 K`. -/
theorem gaugeProduct_const_le {K C' : ℝ} (hK : 0 ≤ K) (hC' : C' = 3 + 4 * K + 2 * (5 + 4 * K) ^ 2) :
    K ≤ C' ∧ 5 + 4 * K ≤ C' ∧ 1 + 8 * K ≤ C' ∧ 0 < C' := by
  have h₁ := sq_nonneg (5 + 4 * K)
  have h₂ := sq_nonneg K
  subst hC'
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [h₁, h₂, hK]

/-- The arithmetic of the values of the product (CMP 98 (175)). -/
theorem gaugeProduct_value_arith {K C' α η : ℝ} (hK : 0 ≤ K) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hC' : 1 + 8 * K ≤ C') :
    2 * α + α ^ 2 + 4 * (2 * K * (α * η) ^ 2) ≤ 2 * α + C' * α ^ 2 := by
  have h1 : (α * η) ^ 2 ≤ α ^ 2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg α) (pow_le_one₀ hη hη1)
  have h2 := mul_le_mul_of_nonneg_left h1 hK
  have h3 := mul_le_mul_of_nonneg_right hC' (sq_nonneg α)
  linarith only [h2, h3]

/-- The arithmetic of one step of the product factors (CMP 98 (172)–(173)). -/
theorem gaugeProduct_disc_arith {K α s L : ℝ} (hK : 0 ≤ K) (hα : 0 ≤ α) (hs : 0 ≤ s)
    (hL : 2 ≤ L) (hLs : L * s ≤ 1) (hKα : K * α ≤ 1 / 4) :
    2 * K * (α * s) ^ 2 ≤ α * (L * s) / 8 ∧
      2 * K * (α * s) ^ 2 + K * (2 * K * (α * s) ^ 2 + α * (L * s)) ^ 2 ≤
        2 * K * (α * (L * s)) ^ 2 := by
  set X := α * (L * s) with hX
  have has0 : 0 ≤ α * s := mul_nonneg hα hs
  have hX0 : 0 ≤ X := by
    rw [hX]
    exact mul_nonneg hα (mul_nonneg (by linarith only [hL]) hs)
  have hXα : X ≤ α := by
    rw [hX]
    exact mul_le_of_le_one_right hα hLs
  have has : α * s ≤ X / 2 := by
    have := mul_le_mul_of_nonneg_left hL has0
    rw [hX]
    linarith only [this]
  have hc : 2 * K * (α * s) ^ 2 ≤ K * X ^ 2 / 2 := by
    have h1 := pow_le_pow_left₀ has0 has 2
    have h2 := mul_le_mul_of_nonneg_left h1 hK
    linarith only [h2]
  have hc' : K * X ^ 2 / 2 ≤ X / 8 := by
    have h1 : K * X ≤ 1 / 4 := (mul_le_mul_of_nonneg_left hXα hK).trans hKα
    have h2 := mul_le_mul_of_nonneg_right h1 hX0
    linarith only [h2]
  refine ⟨hc.trans hc', ?_⟩
  have hc0 : 0 ≤ 2 * K * (α * s) ^ 2 := mul_nonneg (mul_nonneg (by norm_num) hK) (sq_nonneg _)
  have hsq : (2 * K * (α * s) ^ 2 + X) ^ 2 ≤ (X / 8 + X) ^ 2 :=
    pow_le_pow_left₀ (add_nonneg hc0 hX0) (by linarith only [hc, hc']) 2
  have h3 := mul_le_mul_of_nonneg_left hsq hK
  have h4 : 0 ≤ K * X ^ 2 := mul_nonneg hK (sq_nonneg X)
  linarith only [hc, h3, h4]

/-- The arithmetic of the transports of the product (CMP 98 (175)). -/
theorem gaugeProduct_class_arith {K α η L : ℝ} (hK : 0 ≤ K) (hα : 0 ≤ α) (hη : 0 ≤ η)
    (hL : 1 ≤ L) (hLη : L * η ≤ 1) (hKα : (5 + 4 * K) * α ≤ 1) :
    2 * (2 * K * (α * η) ^ 2) + (2 + 3 * α) * (α * (L * η)) ≤ 1 ∧
      (2 * (2 * K * (α * η) ^ 2) + (2 + 3 * α) * (α * (L * η))) +
        2 * (2 * (2 * K * (α * η) ^ 2) + (2 + 3 * α) * (α * (L * η))) ^ 2 ≤
        (2 * α + (3 + 4 * K + 2 * (5 + 4 * K) ^ 2) * α ^ 2) * (L * η) := by
  set ℓ := L * η with hℓ
  have hℓ0 : 0 ≤ ℓ := by
    rw [hℓ]
    exact mul_nonneg (by linarith only [hL]) hη
  have hηℓ : η ≤ ℓ := by
    have := mul_le_mul_of_nonneg_right hL hη
    rw [hℓ]
    linarith only [this]
  have hη1 : η ≤ 1 := hηℓ.trans hLη
  have h5 : 0 ≤ 5 + 4 * K := by linarith only [hK]
  have hα1 : α ≤ 1 / 5 := by
    have := mul_le_mul_of_nonneg_right (by linarith only [hK] : (5 : ℝ) ≤ 5 + 4 * K) hα
    linarith only [this, hKα]
  have hαα : α ^ 2 ≤ α := by nlinarith only [hα, hα1]
  have hηη : η ^ 2 ≤ ℓ := by
    have := mul_le_mul_of_nonneg_left hη1 hη
    linarith only [this, hηℓ]
  have hε : 2 * (2 * K * (α * η) ^ 2) ≤ 4 * K * α ^ 2 * ℓ := by
    have h1 := mul_le_mul_of_nonneg_left hηη (mul_nonneg hK (sq_nonneg α))
    linarith only [h1]
  set S := 2 * (2 * K * (α * η) ^ 2) + (2 + 3 * α) * (α * ℓ) with hS
  have hS1 : S ≤ (2 * α + (3 + 4 * K) * α ^ 2) * ℓ := by
    rw [hS]
    linarith only [hε]
  have hS2 : S ≤ (5 + 4 * K) * α * ℓ := by
    have h1 := mul_le_mul_of_nonneg_right hαα
      (mul_nonneg (by linarith only [hK] : (0 : ℝ) ≤ 3 + 4 * K) hℓ0)
    linarith only [hS1, h1]
  have hS0 : 0 ≤ S := by
    rw [hS]
    have p₁ := mul_nonneg hK (sq_nonneg (α * η))
    have p₂ := mul_nonneg (by linarith only [hα] : (0 : ℝ) ≤ 2 + 3 * α) (mul_nonneg hα hℓ0)
    linarith only [p₁, p₂]
  have h5α : (5 + 4 * K) * α * ℓ ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hLη (mul_nonneg h5 hα)
    linarith only [this, hKα]
  refine ⟨hS2.trans h5α, ?_⟩
  have hsq : S ^ 2 ≤ ((5 + 4 * K) * α * ℓ) ^ 2 := pow_le_pow_left₀ hS0 hS2 2
  have hℓℓ : ℓ ^ 2 ≤ ℓ := by
    have := mul_le_mul_of_nonneg_left hLη hℓ0
    linarith only [this]
  have h2 := mul_le_mul_of_nonneg_left hℓℓ (mul_nonneg (sq_nonneg (5 + 4 * K)) (sq_nonneg α))
  linarith only [hS1, hsq, h2]

variable [Fintype ι] [LinearOrder ι] {F : (ι → ℤ) → Finset (List (ι × Bool))} {L N : ℕ}
  [NeZero L] [NeZero N]

/-- **Proposition 8, the induction** (CMP 98 (171)–(175)): from a product factor within
`2 K (α η)²` of `1` at the finest level, `K = 1200 + 120 C₂`, the factors of every level and the
class of `v`. -/
theorem isGaugeAverageClass_mul_aux (hF : IsContourChoice F) {ρ C₂ : ℝ}
    (hlog : ∀ a : A, ‖a - 1‖ ≤ ρ → ‖localLog ℂ A a - (a - 1)‖ ≤ C₂ * ‖a - 1‖ ^ 2)
    (hC₂ : 0 ≤ C₂) (hL : 2 ≤ L) {α : ℝ} (hα0 : 0 ≤ α)
    (hαK : (3 + 4 * (1200 + 120 * C₂) + 2 * (5 + 4 * (1200 + 120 * C₂)) ^ 2) * α ≤ 1 / 4)
    (hαρ : 20 * α ≤ ρ) (k : ℕ) :
    ∀ (U : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary A)
      (v₁ v₂ v : (ι → ZMod (towerSize L N k)) → Aˣ) (η : ℝ), 0 ≤ η → (L : ℝ) ^ k * η ≤ 1 →
      IsGaugeAverageClass A F L N k U v₁ α η → IsGaugeAverageClass A F L N k U v₂ α η →
      GaugeValueLE (fun x ↦ (v₁ x * v₂ x)⁻¹ * v x) (2 * (1200 + 120 * C₂) * (α * η) ^ 2) →
      (∀ j : Fin (k + 1), GaugeValueLE (fun x ↦ (levelGaugeAverage A F L N k U v₁ j x *
          levelGaugeAverage A F L N k U v₂ j x)⁻¹ * levelGaugeAverage A F L N k U v j x)
        (2 * (1200 + 120 * C₂) * (α * ((L : ℝ) ^ (k - (j : ℕ)) * η)) ^ 2)) ∧
      IsGaugeAverageClass A F L N k U v
        (2 * α + (3 + 4 * (1200 + 120 * C₂) + 2 * (5 + 4 * (1200 + 120 * C₂)) ^ 2) * α ^ 2) η := by
  set K := 1200 + 120 * C₂ with hKdef
  set C' := 3 + 4 * K + 2 * (5 + 4 * K) ^ 2 with hC'def
  have hK0 : 0 ≤ K := by
    rw [hKdef]
    linarith only [hC₂]
  obtain ⟨hKC', h5C', h8C', -⟩ := gaugeProduct_const_le hK0 hC'def
  have hKα : K * α ≤ 1 / 4 := (mul_le_mul_of_nonneg_right hKC' hα0).trans hαK
  have h5α : (5 + 4 * K) * α ≤ 1 := by
    linarith only [mul_le_mul_of_nonneg_right h5C' hα0, hαK]
  have hα1 : α ≤ 1 := by linarith only [h5α, mul_nonneg hK0 hα0, hα0]
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  induction k with
  | zero =>
    intro U v₁ v₂ v η hη hη1 h₁ h₂ hD
    rw [pow_zero, one_mul] at hη1
    have h₁' : GaugeValueLE v₁ α := by
      simpa only [levelGaugeAverage_last] using h₁.values (Fin.last 0)
    have h₂' : GaugeValueLE v₂ α := by
      simpa only [levelGaugeAverage_last] using h₂.values (Fin.last 0)
    have hv := (gaugeValueLE_of_mul_inv_mul h₁' h₂' hD hα1).mono
      (gaugeProduct_value_arith hK0 hη hη1 h8C')
    refine ⟨fun j ↦ ?_, ⟨fun j ↦ ?_, fun j ↦ j.elim0⟩⟩
    · refine Fin.lastCases ?_ (fun i ↦ i.elim0) j
      simp only [levelGaugeAverage_last, Fin.val_last, Nat.sub_self, pow_zero, one_mul]
      exact hD
    · refine Fin.lastCases ?_ (fun i ↦ i.elim0) j
      rw [levelGaugeAverage_last]
      exact hv
  | succ k ih =>
    intro U v₁ v₂ v η hη hη1 h₁ h₂ hD
    obtain ⟨hv₁, hT₁, hc₁⟩ := (isGaugeAverageClass_succ_iff k U v₁ α η).1 h₁
    obtain ⟨hv₂, hT₂, hc₂⟩ := (isGaugeAverageClass_succ_iff k U v₂ α η).1 h₂
    have hη1' : (L : ℝ) ^ k * (L * η) ≤ 1 := by
      rw [← mul_assoc, ← pow_succ]
      exact hη1
    have hLη : (L : ℝ) * η ≤ 1 := by
      have h1 : (1 : ℝ) ≤ (L : ℝ) ^ k := one_le_pow₀ hL1
      have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg (by linarith only [hL1]) hη)
      linarith only [h2, hη1']
    have hη1'' : η ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hL1 hη
      linarith only [this, hLη]
    obtain ⟨hdarith, hdarith'⟩ := gaugeProduct_disc_arith hK0 hα0 hη hL2 hLη hKα
    have hXα : α * (L * η) ≤ α := mul_le_of_le_one_right hα0 hLη
    have hsum : 2 * K * (α * η) ^ 2 + α * (L * η) ≤ 2 * α := by
      linarith only [hdarith, hXα, hα0]
    have hσ' : K * (2 * K * (α * η) ^ 2 + α * (L * η)) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hsum hK0
      linarith only [this, hKα]
    -- the product factor of the averages
    have hD' : GaugeValueLE (fun z ↦ (gaugeTransformAverage F L (towerSize L N k)
        (Unitary.toUnits ∘ U) v₁ z * gaugeTransformAverage F L (towerSize L N k)
        (Unitary.toUnits ∘ U) v₂ z)⁻¹ * gaugeTransformAverage F L (towerSize L N k)
        (Unitary.toUnits ∘ U) v z) (2 * K * (α * (L * η)) ^ 2) := by
      intro z
      have hstep := norm_gaugeTransformAverage_mul_inv_mul_sub_one_le hF hlog hC₂
        (Unitary.toUnits ∘ U) (norm_toUnits_le_one U) v₁ v₂ v z
        (c₁ := 2 * K * (α * η) ^ 2) (c₂ := α * (L * η)) hD
        (fun n hn Γ hΓ ↦ ⟨hT₁ z n hn Γ hΓ, hT₂ z n hn Γ hΓ⟩)
        ⟨(hv₂ _).1.trans hα1, (hv₂ _).2.trans hα1⟩ hσ' (by linarith only [hsum, hαρ])
      exact ⟨hstep.1.trans hdarith', hstep.2.trans hdarith'⟩
    obtain ⟨hdisc, hcls⟩ := ih _ _ _ _ (L * η) (mul_nonneg (by linarith only [hL1]) hη) hη1'
      hc₁ hc₂ hD'
    refine ⟨fun j ↦ ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simp only [levelGaugeAverage_last, Fin.val_last, Nat.sub_self, pow_zero, one_mul]
        exact hD
      · simp only [levelGaugeAverage_succ_castSucc, Fin.val_castSucc]
        have hpow : (L : ℝ) ^ (k + 1 - (i : ℕ)) * η = (L : ℝ) ^ (k - (i : ℕ)) * (L * η) := by
          rw [Nat.sub_add_comm (Nat.lt_succ_iff.1 i.2), pow_succ]
          ring
        rw [hpow]
        exact hdisc i
    · refine (isGaugeAverageClass_succ_iff k U v _ η).2
        ⟨(gaugeValueLE_of_mul_inv_mul hv₁ hv₂ hD hα1).mono
          (gaugeProduct_value_arith hK0 hη hη1'' h8C'), fun z n hn Γ hΓ ↦ ?_, hcls⟩
      obtain ⟨hS, hS'⟩ := gaugeProduct_class_arith hK0 hα0 hη hL1 hLη h5α
      exact (norm_relTransport_sub_one_le_of_mul_inv_mul (norm_toUnits_le_one U) hD
        ⟨(hv₂ _).1, (hv₂ _).2⟩ hα1 (hT₁ z n hn Γ hΓ) (hT₂ z n hn Γ hΓ) hS).trans hS'

variable (A) in
/-- **Proposition 8** (CMP 98, (166)–(175)): there are `c₆ > 0` and `C₃ ≥ 0`, depending on the
algebra only, such that for every `L ≥ 2`, every choice of contours, every volume, depth `k`,
unitary background `U`, `0 ≤ α ≤ c₆` and fine spacing `η ≥ 0` with `L^k η ≤ 1`: if `u₁` and
`u₂` lie in `Λ_k(U, α)`, then `u₁ u₂ ∈ Λ_k(U, 2 α + C₃ α²)`, and at every level `j` the average of
`u₁ u₂` is the product of those of `u₁` and `u₂` up to a factor within `2 C₃ (α L^{k - j} η)²` of
`1`, with its inverse (CMP 98 (173)). -/
theorem exists_isGaugeAverageClass_mul :
    ∃ c₆ > 0, ∃ C₃ ≥ 0, ∀ (L : ℕ) [NeZero L], 2 ≤ L →
      ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))), IsContourChoice F →
      ∀ (N : ℕ) [NeZero N] (k : ℕ) (U : LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary A)
        (u₁ u₂ : (ι → ZMod (towerSize L N k)) → Aˣ) (α η : ℝ), 0 ≤ α → α ≤ c₆ → 0 ≤ η →
        (L : ℝ) ^ k * η ≤ 1 →
        IsGaugeAverageClass A F L N k U u₁ α η → IsGaugeAverageClass A F L N k U u₂ α η →
        IsGaugeAverageClass A F L N k U (u₁ * u₂) (2 * α + C₃ * α ^ 2) η ∧
        ∀ j : Fin (k + 1), GaugeValueLE (fun x ↦ (levelGaugeAverage A F L N k U u₁ j x *
            levelGaugeAverage A F L N k U u₂ j x)⁻¹ * levelGaugeAverage A F L N k U (u₁ * u₂) j x)
          (2 * C₃ * (α * ((L : ℝ) ^ (k - (j : ℕ)) * η)) ^ 2) := by
  obtain ⟨ρ, hρ, C₂, hC₂, hlog⟩ := exists_norm_localLog_sub_sub_le A
  set K := 1200 + 120 * C₂ with hKdef
  set C' := 3 + 4 * K + 2 * (5 + 4 * K) ^ 2 with hC'def
  have hK0 : 0 ≤ K := by
    rw [hKdef]
    linarith only [hC₂]
  obtain ⟨hKC', -, -, hC'pos⟩ := gaugeProduct_const_le hK0 hC'def
  refine ⟨min (1 / (4 * C')) (ρ / 20), lt_min (div_pos one_pos (by linarith only [hC'pos]))
    (div_pos hρ (by norm_num)), C', hC'pos.le, ?_⟩
  intro L _ hL F hF N _ k U u₁ u₂ α η hα0 hα hη hη1 h₁ h₂
  have hαK : C' * α ≤ 1 / 4 := by
    have h := hα.trans (min_le_left _ _)
    rw [le_div_iff₀ (by linarith only [hC'pos])] at h
    linarith only [h]
  have hαρ : 20 * α ≤ ρ := by
    have h := hα.trans (min_le_right _ _)
    linarith only [h]
  have hD : GaugeValueLE (fun x ↦ (u₁ x * u₂ x)⁻¹ * (u₁ * u₂) x) (2 * K * (α * η) ^ 2) := by
    intro x
    simp only [Pi.mul_apply, inv_mul_cancel, inv_one, Units.val_one, sub_self, norm_zero]
    have : 0 ≤ 2 * K * (α * η) ^ 2 := mul_nonneg (by linarith only [hK0]) (sq_nonneg _)
    exact ⟨this, this⟩
  obtain ⟨hdisc, hcls⟩ := isGaugeAverageClass_mul_aux hF (fun a ha ↦ (hlog a ha).2) hC₂ hL hα0
    hαK hαρ k U u₁ u₂ (u₁ * u₂) η hη hη1 h₁ h₂ hD
  refine ⟨hcls, fun j ↦ (hdisc j).mono ?_⟩
  gcongr

end Product

end LatticeGauge
