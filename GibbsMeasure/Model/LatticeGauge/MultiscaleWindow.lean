/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleCoarse

/-!
# The parameter window of the multiscale decay estimates

The decay estimates of `GibbsMeasure.Model.LatticeGauge.MultiscaleGreen` (Theorem 3.1 of
T. Bałaban, CMP 99 (1985), 389) and `GibbsMeasure.Model.LatticeGauge.MultiscaleCoarse`
(Theorem 3.2) carry numerical conditions on the decay rates, the separation `ϱ` of the domains and
the second-order errors of the Combes–Thomas estimates. This file proves that these conditions
can be met, for every number of directions `d`, colours `m`, block size `L`, mass `a > 0` and lower
bound `γ > 0`, and restates the theorems with the conditions discharged.

* **Summation constants** (`layerSumConst_le_layerSumBound`): on `[r₀, 1]` the constant
  `layerSumConst d L r` is at most `layerSumBound d L r₀`.
* **The rate of Theorem 3.1** (`exists_multiscaleError_lt_one`): some `0 < ε ≤ 1` has
  `multiscaleError d m a γ ε < 1` (continuity at `ε = 0`).
* **The lower bound** (`cellBound_half_pos`): `cellBound d (1/2) a ε₀ > 0` if
  `2 d³ ε₀² < min (2/d) a`, a smallness condition on the field regularity `ε₀`.
* **The window of Theorem 3.2** (`IsCornerWindow`, `exists_isCornerWindow`): with `ε` as above,
  `η = ε/4`, `ε' = ε t / 8`, `t = (K₁ + 1)⁻¹`, the separation
  `ϱ = 2 + log L / min (ε' / (4d + 2)) (ε / (64 (d + 5)))`, `η'' = ε / 16` and
  `ε'' = ε t'' / 16`, `t'' = (K₂ + 1)⁻¹`, every condition holds; `K₁`, `K₂` are the constants of
  the two Combes–Thomas errors evaluated with `layerSumBound`.
* **Theorems 3.1 and 3.2 with the window discharged**
  (`exists_norm_star_dotProduct_inv_multiscaleOperatorOn_layerCellSum_mulVec_le`,
  `exists_norm_star_dotProduct_inv_cornerGreenSq_mulVec_le`): constants depending only on
  `d`, `m`, `L`, `a`, `ε₀` such that the bounds hold for every volume, domains, Dirichlet set and
  field with plaquettes within `ε₀ ℓ(c)^{-2}` of `1`, on domains separated by the constant `ϱ`.
-/

@[expose] public section

open Finset Matrix SimpleGraph Filter Topology

namespace LatticeGauge.Multiscale

/-! ### Constants -/

section Constants

/-- The bound of the summation constant `layerSumConst d L r` for `r ∈ [r₀, 1]`. -/
noncomputable def layerSumBound (d L : ℕ) (r₀ : ℝ) : ℝ :=
  Real.exp d * (3 ^ d * (L : ℝ) ^ (2 * d) * Real.exp 1 *
    ∑' j : ℕ, (j : ℝ) ^ d * Real.exp (-(r₀ / 2) * j))

theorem layerSumBound_nonneg (d L : ℕ) (r₀ : ℝ) : 0 ≤ layerSumBound d L r₀ := by
  unfold layerSumBound
  have : 0 ≤ ∑' j : ℕ, (j : ℝ) ^ d * Real.exp (-(r₀ / 2) * j) :=
    tsum_nonneg fun j ↦ by positivity
  positivity

/-- **The summation constant on `[r₀, 1]`**: `layerSumConst d L r ≤ layerSumBound d L r₀`. -/
theorem layerSumConst_le_layerSumBound {d L : ℕ} {r₀ r : ℝ} (hr₀ : 0 < r₀) (h₀ : r₀ ≤ r)
    (h₁ : r ≤ 1) : layerSumConst d L r ≤ layerSumBound d L r₀ := by
  unfold layerSumConst layerSumBound
  have hs₀ : Summable fun j : ℕ ↦ (j : ℝ) ^ d * Real.exp (-(r₀ / 2) * j) :=
    Real.summable_pow_mul_exp_neg_nat_mul d (by linarith)
  have hs : Summable fun j : ℕ ↦ (j : ℝ) ^ d * Real.exp (-(r / 2) * j) :=
    Real.summable_pow_mul_exp_neg_nat_mul d (by linarith)
  have ht : ∑' j : ℕ, (j : ℝ) ^ d * Real.exp (-(r / 2) * j) ≤
      ∑' j : ℕ, (j : ℝ) ^ d * Real.exp (-(r₀ / 2) * j) :=
    hs.tsum_le_tsum (fun j ↦ by gcongr) hs₀
  have hd : r * d ≤ d := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    nlinarith
  have ht0 : 0 ≤ ∑' j : ℕ, (j : ℝ) ^ d * Real.exp (-(r / 2) * j) :=
    tsum_nonneg fun j ↦ by positivity
  gcongr

/-- **The rate of the multiscale estimate**: some `0 < ε ≤ 1` has `multiscaleError < 1`. -/
theorem exists_multiscaleError_lt_one (d m : ℕ) (a γ : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ multiscaleError d m a γ ε < 1 := by
  have hc : Continuous fun ε : ℝ ↦ multiscaleError d m a γ ε := by
    unfold multiscaleError
    fun_prop
  have h0 : multiscaleError d m a γ 0 = 0 := by simp [multiscaleError]
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), multiscaleError d m a γ ε < 1 ∧ ε ≤ 1 := by
    refine Filter.Eventually.and ?_ ?_
    · have := (hc.tendsto 0).eventually (gt_mem_nhds (show multiscaleError d m a γ 0 < 1 by
        rw [h0]; norm_num))
      exact nhdsWithin_le_nhds this
    · exact nhdsWithin_le_nhds (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨ε, ⟨h1, h2⟩, hpos⟩ := (hev.and self_mem_nhdsWithin).exists
  exact ⟨ε, hpos, h2, h1⟩

/-- **The lower bound constant at `θ = 1/2`** is positive if `2 d³ ε₀² < min (2/d) a`. -/
theorem cellBound_half_pos {d : ℕ} {a ε₀ : ℝ}
    (h : 2 * (d : ℝ) ^ 3 * ε₀ ^ 2 < min (2 / (d : ℝ)) a) :
    0 < cellBound d (1 / 2) a ε₀ := by
  unfold cellBound
  norm_num
  linarith

end Constants

/-! ### The window of Theorem 3.2 -/

section Window

/-- **The parameter window of Theorem 3.2**: the conditions of
`norm_star_dotProduct_inv_cornerGreenSq_mulVec_le` on the rates `ε, ε', η, ε'', η''`, the
separation `ϱ` and the two second-order errors, with `θ = log L / (ϱ - 1)`. -/
structure IsCornerWindow (d m L : ℕ) (ε₀ a γ ε ϱ ε' η ε'' η'' : ℝ) : Prop where
  rate_nonneg : 0 ≤ ε
  error_lt : multiscaleError d m a γ ε < 1
  one_lt : 1 < ϱ
  rate'_nonneg : 0 ≤ ε'
  η_pos : 0 < η
  rate₁ : 0 < ε - (d + 2) * (Real.log L / (ϱ - 1)) - ε' - η
  cond₁ : 2 * d * Real.log L ≤ (ε - (d + 2) * (Real.log L / (ϱ - 1)) - ε' - η) / 2 * (ϱ - 1)
  invError_lt : cornerInvError d m L ε₀ a γ ε ϱ ε' η < 1
  rate₂ : 0 < ε' - Real.log L / (ϱ - 1)
  cond₂ : 2 * d * Real.log L ≤ (ε' - Real.log L / (ϱ - 1)) / 2 * (ϱ - 1)
  rate₃ : 0 < ε - Real.log L / (ϱ - 1)
  cond₃ : 2 * d * Real.log L ≤ (ε - Real.log L / (ϱ - 1)) / 2 / 2 * (ϱ - 1)
  rate''_nonneg : 0 ≤ ε''
  η''_pos : 0 < η''
  rate₄ : 0 < (ε - Real.log L / (ϱ - 1)) / 2 - (d + 4) * (Real.log L / (ϱ - 1)) - ε'' - η''
  cond₄ : 2 * d * Real.log L ≤ ((ε - Real.log L / (ϱ - 1)) / 2 -
    (d + 4) * (Real.log L / (ϱ - 1)) - ε'' - η'') / 2 * (ϱ - 1)
  sqInvError_lt : cornerSqInvError d m L ε₀ a γ ε ϱ ε' η ε'' η'' < 1

/-- The separation condition from a rate: with `ϱ = 2 + log L / θ₀`, a rate `r ≥ 4 d θ₀` has
`2 d log L ≤ r / 2 (ϱ - 1)`. -/
theorem two_mul_log_le_separation {d L : ℕ} {θ₀ r : ℝ} (hθ₀ : 0 < θ₀)
    (hr : 4 * d * θ₀ ≤ r) :
    2 * d * Real.log L ≤ r / 2 * (2 + Real.log L / θ₀ - 1) := by
  have hlog : 0 ≤ Real.log L := Real.log_natCast_nonneg L
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have e : 2 + Real.log L / θ₀ - 1 = (θ₀ + Real.log L) / θ₀ := by field_simp; ring
  rw [e, ← mul_div_assoc, le_div_iff₀ hθ₀]
  nlinarith [mul_le_mul_of_nonneg_right hr (by linarith : 0 ≤ θ₀ + Real.log L),
    mul_nonneg hd (sq_nonneg θ₀)]

/-- `θ = log L / (ϱ - 1) ≤ θ₀` for `ϱ = 2 + log L / θ₀`. -/
theorem log_div_separation_le {L : ℕ} {θ₀ : ℝ} (hθ₀ : 0 < θ₀) :
    0 ≤ Real.log L / (2 + Real.log L / θ₀ - 1) ∧
      Real.log L / (2 + Real.log L / θ₀ - 1) ≤ θ₀ := by
  have hlog : 0 ≤ Real.log L := Real.log_natCast_nonneg L
  have hpos : 0 < 2 + Real.log L / θ₀ - 1 := by
    have : 0 ≤ Real.log L / θ₀ := div_nonneg hlog hθ₀.le
    linarith
  refine ⟨div_nonneg hlog hpos.le, ?_⟩
  rw [div_le_iff₀ hpos]
  have e : θ₀ * (2 + Real.log L / θ₀ - 1) = θ₀ + Real.log L := by field_simp; ring
  rw [e]
  linarith

theorem layerSumConst_nonneg (d L : ℕ) (r : ℝ) : 0 ≤ layerSumConst d L r := by
  unfold layerSumConst
  have : 0 ≤ ∑' j : ℕ, (j : ℝ) ^ d * Real.exp (-(r / 2) * j) :=
    tsum_nonneg fun j ↦ by positivity
  positivity

/-- The ranges of the rates in the window: with `0 < ε ≤ 1`, `0 < ε' ≤ ε/8`, `0 ≤ θ ≤ θ₀`,
`(4d + 2) θ₀ ≤ ε'`, `64 (d + 5) θ₀ ≤ ε` and `0 ≤ ε'' ≤ ε/16`, every rate lies in the interval
used for its summation constant, and is at least `4 d θ₀`. -/
theorem window_rates {d ε ε' θ₀ θ ε'' : ℝ} (hd : 0 ≤ d) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hε' : 0 < ε') (hε'ε : ε' ≤ ε / 8) (hθ₀ : 0 < θ₀) (hθ₀' : (4 * d + 2) * θ₀ ≤ ε')
    (hθ₀ε : 64 * (d + 5) * θ₀ ≤ ε) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ θ₀) (hε''0 : 0 ≤ ε'')
    (hε'' : ε'' ≤ ε / 16) :
    (ε / 2 ≤ ε - (d + 2) * θ - ε' - ε / 4 ∧ ε - (d + 2) * θ - ε' - ε / 4 ≤ 1) ∧
    (ε' / 2 ≤ ε' - θ ∧ ε' - θ ≤ 1) ∧
    (ε / 4 ≤ (ε - θ) / 2 ∧ (ε - θ) / 2 ≤ 1) ∧
    (ε / 8 ≤ (ε - θ) / 2 - (d + 4) * θ - ε'' - ε / 16 ∧
      (ε - θ) / 2 - (d + 4) * θ - ε'' - ε / 16 ≤ 1) ∧
    4 * d * θ₀ ≤ ε / 16 ∧ 4 * d * θ₀ ≤ ε' - θ := by
  have h5 : (d + 5) * θ ≤ (d + 5) * θ₀ := mul_le_mul_of_nonneg_left hθ1 (by linarith)
  have h4 : (4 * d + 2) * θ ≤ (4 * d + 2) * θ₀ := mul_le_mul_of_nonneg_left hθ1 (by linarith)
  have hdθ : 0 ≤ d * θ := mul_nonneg hd hθ0
  have hdθ₀ : 0 ≤ d * θ₀ := mul_nonneg hd hθ₀.le
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- The first error through a bound `B₁` of its summation constant. -/
theorem cornerInvError_le {d m L : ℕ} {ε₀ a γ ε ϱ ε' η B₁ : ℝ}
    (hA : 0 ≤ (1 - multiscaleError d m a γ ε)⁻¹ * Real.exp (4 * d * ε) * (m / γ))
    (hclc : 0 ≤ cornerLowerConst d ε₀ a)
    (hl : layerSumConst d L (ε - (d + 2) * (Real.log L / (ϱ - 1)) - ε' - η) ≤ B₁) :
    cornerInvError d m L ε₀ a γ ε ϱ ε' η ≤ (ε' / η) ^ 2 *
      ((1 - multiscaleError d m a γ ε)⁻¹ * Real.exp (4 * d * ε) * (m / γ)) *
        (L : ℝ) ^ (d + 2) * (m * B₁) / cornerLowerConst d ε₀ a := by
  rw [cornerInvError_eq]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg m)) ?_) hclc
  have := sq_nonneg (ε' / η)
  have : (0 : ℝ) ≤ (L : ℝ) ^ (d + 2) := by positivity
  positivity

/-- The inverse lower-bound constant through bounds of its two factors. -/
theorem cornerSqLowerInv_le {d m L : ℕ} {ε₀ a γ ε ϱ ε' η B₂ : ℝ}
    (hc0 : 0 ≤ (1 - cornerInvError d m L ε₀ a γ ε ϱ ε' η)⁻¹)
    (hc1 : (1 - cornerInvError d m L ε₀ a γ ε ϱ ε' η)⁻¹ ≤ 4 / 3)
    (hclc : 0 ≤ cornerLowerConst d ε₀ a)
    (hl0 : 0 ≤ layerSumConst d L (ε' - Real.log L / (ϱ - 1)))
    (hl : layerSumConst d L (ε' - Real.log L / (ϱ - 1)) ≤ B₂) :
    cornerSqLowerInv d m L ε₀ a γ ε ϱ ε' η ≤
      ((4 / 3) * L / cornerLowerConst d ε₀ a * (m * B₂)) ^ 2 * (m : ℝ) ^ 2 := by
  rw [cornerSqLowerInv_eq]
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ?_ ?_ 2) (by positivity)
  · have : 0 ≤ (1 - cornerInvError d m L ε₀ a γ ε ϱ ε' η)⁻¹ * L / cornerLowerConst d ε₀ a :=
      div_nonneg (mul_nonneg hc0 hL) hclc
    exact mul_nonneg this (mul_nonneg hm hl0)
  · refine mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc1 hL) hclc)
      (mul_le_mul_of_nonneg_left hl hm) (mul_nonneg hm hl0) (by positivity)

/-- The entry constant through a bound `B₃` of its summation constant. -/
theorem cornerSqEntryConst_le {d m L : ℕ} {a γ ε ϱ B₃ : ℝ}
    (hl : layerSumConst d L ((ε - Real.log L / (ϱ - 1)) / 2) ≤ B₃) :
    cornerSqEntryConst d m L a γ ε ϱ ≤
      ((1 - multiscaleError d m a γ ε)⁻¹ * Real.exp (4 * d * ε) * Real.sqrt m / γ) ^ 2 *
        (L : ℝ) ^ 2 * B₃ := by
  unfold cornerSqEntryConst
  exact mul_le_mul_of_nonneg_left hl (by positivity)

/-- The second error through bounds of its three factors. -/
theorem cornerSqInvError_le {d m L : ℕ} {ε₀ a γ ε ϱ ε' η ε'' η'' E Y B₄ : ℝ}
    (hE0 : 0 ≤ cornerSqEntryConst d m L a γ ε ϱ) (hE : cornerSqEntryConst d m L a γ ε ϱ ≤ E)
    (hY0 : 0 ≤ cornerSqLowerInv d m L ε₀ a γ ε ϱ ε' η)
    (hY : cornerSqLowerInv d m L ε₀ a γ ε ϱ ε' η ≤ Y)
    (hl0 : 0 ≤ layerSumConst d L ((ε - Real.log L / (ϱ - 1)) / 2 -
      (d + 4) * (Real.log L / (ϱ - 1)) - ε'' - η''))
    (hl : layerSumConst d L ((ε - Real.log L / (ϱ - 1)) / 2 -
      (d + 4) * (Real.log L / (ϱ - 1)) - ε'' - η'') ≤ B₄) :
    cornerSqInvError d m L ε₀ a γ ε ϱ ε' η ε'' η'' ≤
      (ε'' / η'') ^ 2 * E * (L : ℝ) ^ (d + 4) * (m * B₄) * Y := by
  rw [cornerSqInvError_eq]
  rw [div_inv_eq_mul]
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hq := sq_nonneg (ε'' / η'')
  have hLp : (0 : ℝ) ≤ (L : ℝ) ^ (d + 4) := by positivity
  refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hE hq) hLp) (mul_le_mul_of_nonneg_left hl hm)
    (mul_nonneg hm hl0) (mul_nonneg (mul_nonneg hq (hE0.trans hE)) hLp)) hY hY0
    (mul_nonneg (mul_nonneg (mul_nonneg hq (hE0.trans hE)) hLp)
      (mul_nonneg hm (hl0.trans hl)))

/-- **The window of Theorem 3.2 is not empty.** For every `d`, `m`, `L`, `ε₀`, `a ≥ 0` and
`γ > 0` there are rates `ε > 0`, `ε'' > 0`, `ε'`, `η`, `η''` and a separation `ϱ` satisfying all
the conditions of `norm_star_dotProduct_inv_cornerGreenSq_mulVec_le`: `ε` from
`exists_multiscaleError_lt_one`, `η = ε/4`, `ε' = ε t / 8`, `t = (K₁ + 1)⁻¹`,
`ϱ = 2 + log L / θ₀`, `θ₀ = min (ε' / (4d + 2)) (ε / (64 (d + 5)))`, `η'' = ε/16`,
`ε'' = ε t'' / 16`, `t'' = (K₂ + 1)⁻¹`, where `K₁` and `K₂` bound the two second-order errors
divided by `(ε'/η)²` and `(ε''/η'')²` (with `layerSumBound`). -/
theorem exists_isCornerWindow (d m L : ℕ) (ε₀ : ℝ) {a γ : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ) :
    ∃ ε ϱ ε' η ε'' η'' : ℝ, 0 < ε ∧ 0 < ε'' ∧
      IsCornerWindow d m L ε₀ a γ ε ϱ ε' η ε'' η'' := by
  obtain ⟨ε, hε, hε1, hs⟩ := exists_multiscaleError_lt_one d m a γ
  have hdR : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hmR : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hLR : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hclc : 0 ≤ cornerLowerConst d ε₀ a := by unfold cornerLowerConst; positivity
  have hs0 : 0 ≤ (1 - multiscaleError d m a γ ε)⁻¹ := inv_nonneg.2 (sub_nonneg.2 hs.le)
  have hA : 0 ≤ (1 - multiscaleError d m a γ ε)⁻¹ * Real.exp (4 * d * ε) * (m / γ) := by
    positivity
  -- the constants
  obtain ⟨K₁, hK₁, hK₁def⟩ : ∃ K₁ : ℝ, 0 ≤ K₁ ∧ K₁ =
      (1 - multiscaleError d m a γ ε)⁻¹ * Real.exp (4 * d * ε) * (m / γ) *
        (L : ℝ) ^ (d + 2) * (m * layerSumBound d L (ε / 2)) / cornerLowerConst d ε₀ a :=
    ⟨_, by have := layerSumBound_nonneg d L (ε / 2); positivity, rfl⟩
  obtain ⟨t, ht0, ht1, htK, htdef⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ t * K₁ < 1 ∧ t = (K₁ + 1)⁻¹ :=
    ⟨_, inv_pos.2 (by positivity), inv_le_one_of_one_le₀ (by linarith only [hK₁]),
      by rw [inv_mul_lt_iff₀ (by positivity)]; linarith only, rfl⟩
  obtain ⟨ε', hε', hε'ε, hε'def⟩ : ∃ ε' : ℝ, 0 < ε' ∧ ε' ≤ ε / 8 ∧ ε' = ε * t / 8 :=
    ⟨_, by positivity, by
      have := mul_le_mul_of_nonneg_left ht1 hε.le
      linarith only [this], rfl⟩
  obtain ⟨θ₀, hθ₀, hθ₀', hθ₀ε⟩ : ∃ θ₀ : ℝ, 0 < θ₀ ∧ (4 * d + 2) * θ₀ ≤ ε' ∧
      64 * (d + 5) * θ₀ ≤ ε := by
    refine ⟨min (ε' / (4 * d + 2)) (ε / (64 * (d + 5))), lt_min (by positivity) (by positivity),
      ?_, ?_⟩
    · have := min_le_left (ε' / (4 * d + 2)) (ε / (64 * (d + 5)))
      rw [le_div_iff₀ (by positivity)] at this
      linarith only [this]
    · have := min_le_right (ε' / (4 * d + 2)) (ε / (64 * (d + 5)))
      rw [le_div_iff₀ (by positivity)] at this
      linarith only [this]
  obtain ⟨hθ0, hθ1⟩ := log_div_separation_le (L := L) hθ₀
  obtain ⟨E, hE0, hEdef⟩ : ∃ E : ℝ, 0 ≤ E ∧ E =
      ((1 - multiscaleError d m a γ ε)⁻¹ * Real.exp (4 * d * ε) * Real.sqrt m / γ) ^ 2 *
        (L : ℝ) ^ 2 * layerSumBound d L (ε / 4) :=
    ⟨_, by have := layerSumBound_nonneg d L (ε / 4); positivity, rfl⟩
  obtain ⟨Y, hY0, hYdef⟩ : ∃ Y : ℝ, 0 ≤ Y ∧ Y =
      ((4 / 3) * L / cornerLowerConst d ε₀ a * (m * layerSumBound d L (ε' / 2))) ^ 2 *
        (m : ℝ) ^ 2 :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨K₂, hK₂, hK₂def⟩ : ∃ K₂ : ℝ, 0 ≤ K₂ ∧
      K₂ = E * (L : ℝ) ^ (d + 4) * (m * layerSumBound d L (ε / 8)) * Y :=
    ⟨_, by have := layerSumBound_nonneg d L (ε / 8); positivity, rfl⟩
  obtain ⟨t'', ht''0, ht''1, htK₂⟩ : ∃ t'' : ℝ, 0 < t'' ∧ t'' ≤ 1 ∧ t'' * K₂ < 1 :=
    ⟨(K₂ + 1)⁻¹, inv_pos.2 (by positivity), inv_le_one_of_one_le₀ (by linarith only [hK₂]),
      by rw [inv_mul_lt_iff₀ (by positivity)]; linarith only⟩
  have hε''ε : ε * t'' / 16 ≤ ε / 16 := by
    have := mul_le_mul_of_nonneg_left ht''1 hε.le
    linarith only [this]
  obtain ⟨⟨hr₁, hr₁'⟩, ⟨hr₂, hr₂'⟩, ⟨hr₃, hr₃'⟩, ⟨hr₄, hr₄'⟩, h4d, h4d'⟩ :=
    window_rates hdR hε hε1 hε' hε'ε hθ₀ hθ₀' hθ₀ε hθ0 hθ1 (by positivity) hε''ε
  refine ⟨ε, 2 + Real.log L / θ₀, ε', ε / 4, ε * t'' / 16, ε / 16, hε, by positivity, ?_⟩
  -- the first error is below `1/4`
  have hinv : cornerInvError d m L ε₀ a γ ε (2 + Real.log L / θ₀) ε' (ε / 4) ≤ 1 / 4 := by
    refine (cornerInvError_le hA hclc (layerSumConst_le_layerSumBound
      (by positivity : 0 < ε / 2) hr₁ hr₁')).trans ?_
    have e : (ε' / (ε / 4)) ^ 2 *
        ((1 - multiscaleError d m a γ ε)⁻¹ * Real.exp (4 * d * ε) * (m / γ)) *
        (L : ℝ) ^ (d + 2) * (m * layerSumBound d L (ε / 2)) / cornerLowerConst d ε₀ a =
        t ^ 2 / 4 * K₁ := by
      rw [hK₁def, hε'def]
      field_simp
      ring
    rw [e]
    have h1 : t * (t * K₁) ≤ 1 * (t * K₁) := mul_le_mul_of_nonneg_right ht1 (by positivity)
    have h2 : t ^ 2 / 4 * K₁ = t * (t * K₁) / 4 := by ring
    rw [h2]
    linarith only [h1, htK]
  have hc0 : 0 ≤ (1 - cornerInvError d m L ε₀ a γ ε (2 + Real.log L / θ₀) ε' (ε / 4))⁻¹ :=
    inv_nonneg.2 (by linarith only [hinv])
  have hc1 : (1 - cornerInvError d m L ε₀ a γ ε (2 + Real.log L / θ₀) ε' (ε / 4))⁻¹ ≤ 4 / 3 := by
    rw [inv_le_comm₀ (by linarith only [hinv]) (by norm_num)]
    linarith only [hinv]
  have hY : cornerSqLowerInv d m L ε₀ a γ ε (2 + Real.log L / θ₀) ε' (ε / 4) ≤ Y := by
    rw [hYdef]
    exact cornerSqLowerInv_le hc0 hc1 hclc (layerSumConst_nonneg _ _ _)
      (layerSumConst_le_layerSumBound (by positivity : 0 < ε' / 2) hr₂ hr₂')
  have hY0' : 0 ≤ cornerSqLowerInv d m L ε₀ a γ ε (2 + Real.log L / θ₀) ε' (ε / 4) := by
    rw [cornerSqLowerInv_eq]; positivity
  have hE : cornerSqEntryConst d m L a γ ε (2 + Real.log L / θ₀) ≤ E := by
    rw [hEdef]
    exact cornerSqEntryConst_le (layerSumConst_le_layerSumBound (by positivity) hr₃ hr₃')
  have hE0' : 0 ≤ cornerSqEntryConst d m L a γ ε (2 + Real.log L / θ₀) := by
    unfold cornerSqEntryConst
    have := layerSumConst_nonneg d L ((ε - Real.log L / (2 + Real.log L / θ₀ - 1)) / 2)
    positivity
  have hsq : cornerSqInvError d m L ε₀ a γ ε (2 + Real.log L / θ₀) ε' (ε / 4) (ε * t'' / 16)
      (ε / 16) < 1 := by
    have hl := layerSumConst_le_layerSumBound (d := d) (L := L) (by positivity : 0 < ε / 8) hr₄
      hr₄'
    have hb := cornerSqInvError_le (ε₀ := ε₀) (ε'' := ε * t'' / 16) (η'' := ε / 16)
      (ϱ := 2 + Real.log L / θ₀) hE0' hE hY0' hY (layerSumConst_nonneg _ _ _) hl
    refine hb.trans_lt ?_
    have e : (ε * t'' / 16 / (ε / 16)) ^ 2 * E * (L : ℝ) ^ (d + 4) *
        (m * layerSumBound d L (ε / 8)) * Y = t'' ^ 2 * K₂ := by
      rw [hK₂def]
      field_simp
    rw [e]
    have h1 : t'' * (t'' * K₂) ≤ 1 * (t'' * K₂) :=
      mul_le_mul_of_nonneg_right ht''1 (by positivity)
    have h2 : t'' ^ 2 * K₂ = t'' * (t'' * K₂) := by ring
    rw [h2]
    linarith only [h1, htK₂]
  exact
    { rate_nonneg := hε.le
      error_lt := hs
      one_lt := by
        have : 0 ≤ Real.log L / θ₀ := div_nonneg (Real.log_natCast_nonneg L) hθ₀.le
        linarith only [this]
      rate'_nonneg := hε'.le
      η_pos := by positivity
      rate₁ := by linarith only [hr₁, hε]
      cond₁ := two_mul_log_le_separation hθ₀ (by linarith only [hr₁, h4d, hε])
      invError_lt := by linarith only [hinv]
      rate₂ := by linarith only [hr₂, hε']
      cond₂ := two_mul_log_le_separation hθ₀ h4d'
      rate₃ := by linarith only [hr₃, hε]
      cond₃ := two_mul_log_le_separation hθ₀ (by linarith only [hr₃, h4d, hε])
      rate''_nonneg := by positivity
      η''_pos := by positivity
      rate₄ := by linarith only [hr₄, hε]
      cond₄ := two_mul_log_le_separation hθ₀ (by linarith only [hr₄, h4d, hε])
      sqInvError_lt := hsq }

end Window

/-! ### Theorems 3.1 and 3.2 with the window discharged -/

section Discharged

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
  [LinearOrder ι]

/-- The inverse lower-bound constant of `Q' G'² Q'*` is positive in the window (`L ≥ 1`,
`a > 0`, at least one colour). -/
theorem cornerSqLowerInv_pos {d m L : ℕ} (hm : 1 ≤ m) (hL : 1 ≤ L) {ε₀ a γ ε ϱ ε' η : ℝ}
    (ha : 0 < a) (h1 : cornerInvError d m L ε₀ a γ ε ϱ ε' η < 1)
    (h2 : 0 < ε' - Real.log L / (ϱ - 1)) :
    0 < cornerSqLowerInv d m L ε₀ a γ ε ϱ ε' η := by
  rw [cornerSqLowerInv_eq]
  have hc : 0 < (1 - cornerInvError d m L ε₀ a γ ε ϱ ε' η)⁻¹ := inv_pos.2 (by linarith)
  have hclc : 0 < cornerLowerConst d ε₀ a := by unfold cornerLowerConst; positivity
  have hS := layerSumConst_pos d L hL h2
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  positivity

/-- **Theorem 3.2 inside the window**: `norm_star_dotProduct_inv_cornerGreenSq_mulVec_le` with the
numerical conditions given by `IsCornerWindow`. -/
theorem norm_star_dotProduct_inv_cornerGreenSq_mulVec_le_of_isCornerWindow
    [Nonempty ι] [Nonempty κ] {n : ℕ} [NeZero n] {k L : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
    {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {o : List ι} (hgeom : IsMultiscaleGeometry L k Ω) (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    (hU : ∀ c, layerCorner L k Ω c = c → ∀ p : LatticePlaquette (ι → ZMod n) ι,
      p.InCornerBox c (L ^ layer k Ω c) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ ε₀ / layerScale L k Ω c ^ 2)
    {a : ℝ} (ha : 0 < a) {γ : ℝ} (hγ : 0 < γ)
    (hQ : IsCellAverage L k Ω U (layerCellSumMatrix o L k Ω U) a γ)
    (S : Finset (ι → ZMod n)) (hS : ∀ x, layerCorner L k Ω x ∈ S → x ∈ S)
    {ε ϱ ε' η ε'' η'' : ℝ}
    (hw : IsCornerWindow (Fintype.card ι) (Fintype.card κ) L ε₀ a γ ε ϱ ε' η ε'' η'')
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y)
    {F : Finset (ι → ZMod n)} (hF : F.Nonempty) {f g : CornerIndex L k Ω S κ → ℂ}
    (hf : ∀ i, f i ≠ 0 → i.1.1 ∈ F) {D₀ : ℝ}
    (hg : ∀ i, g i ≠ 0 → D₀ ≤ ε'' * infLayerDist L k Ω F hF i.1.1) :
    ‖star g ⬝ᵥ ((cornerGreenSq S L k Ω U (layerCellSumMatrix o L k Ω U) a)⁻¹ *ᵥ f)‖ ≤
      (1 - cornerSqInvError (Fintype.card ι) (Fintype.card κ) L ε₀ a γ ε ϱ ε' η ε'' η'')⁻¹ *
        Real.exp (-D₀) *
        (Real.sqrt (∑ i, ‖g i‖ ^ 2 /
            ((cornerSqLowerInv (Fintype.card ι) (Fintype.card κ) L ε₀ a γ ε ϱ ε' η)⁻¹ *
              Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) ^ 2)) *
          Real.sqrt (∑ i, ‖f i‖ ^ 2 /
            ((cornerSqLowerInv (Fintype.card ι) (Fintype.card κ) L ε₀ a γ ε ϱ ε' η)⁻¹ *
              Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) ^ 2))) :=
  norm_star_dotProduct_inv_cornerGreenSq_mulVec_le hgeom ho ho' hε₀ hU ha hγ hQ S hS
    hw.rate_nonneg hw.error_lt hw.one_lt hsep hw.rate'_nonneg hw.η_pos hw.rate₁ hw.cond₁
    hw.invError_lt hw.rate₂ hw.cond₂ hw.rate₃ hw.cond₃ hw.rate''_nonneg hw.η''_pos hw.rate₄
    hw.cond₄ hw.sqInvError_lt hF hf hg

/-- **Theorem 3.1 with the rate discharged** (T. Bałaban, CMP 99 (1985), 389, Theorem 3.1, the
`L²` bound (3.46) for `G'(U)`, Dirichlet conditions, covariant axial cell sum). Let `a > 0` and
`2 d³ ε₀² < min (2/d) a`, `γ = cellBound d (1/2) a ε₀`. There is a rate `ε > 0` with
`s = multiscaleError d m a γ ε < 1` such that for every volume, domains of blocks, Dirichlet set
`S` and field whose plaquettes on every cell of corner `c` are within `ε₀ ℓ(c)^{-2}` of `1`,
`‖⟨g, G' f⟩‖ ≤ (1 - s)⁻¹ e^{-D₀} (∑ ℓ² ‖g‖² / γ)^{1/2} (∑ ℓ² ‖f‖² / γ)^{1/2}` whenever `f` is
supported on `F` and `ε ρ_F ≥ D₀` on the support of `g`. -/
theorem exists_norm_star_dotProduct_inv_multiscaleOperatorOn_layerCellSum_mulVec_le {a ε₀ : ℝ}
    (ha : 0 < a) (hε₀ : 0 ≤ ε₀)
    (hsmall : 2 * (Fintype.card ι : ℝ) ^ 3 * ε₀ ^ 2 < min (2 / (Fintype.card ι : ℝ)) a) :
    ∃ ε : ℝ, 0 < ε ∧ multiscaleError (Fintype.card ι) (Fintype.card κ) a
      (cellBound (Fintype.card ι) (1 / 2) a ε₀) ε < 1 ∧
    ∀ (n : ℕ) [NeZero n] (k L : ℕ) (Ω : ℕ → Finset (ι → ZMod n))
      (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
      (o : List ι), IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
      (∀ c, layerCorner L k Ω c = c → ∀ p : LatticePlaquette (ι → ZMod n) ι,
        p.InCornerBox c (L ^ layer k Ω c) →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ ε₀ / layerScale L k Ω c ^ 2) →
      ∀ (S F : Finset (ι → ZMod n)) (hF : F.Nonempty)
        (f g : {x : (ι → ZMod n) × κ // x.1 ∈ S} → ℂ) (D₀ : ℝ),
        (∀ x, f x ≠ 0 → x.1.1 ∈ F) → (∀ x, g x ≠ 0 → D₀ ≤ ε * infLayerDist L k Ω F hF x.1.1) →
        ‖star g ⬝ᵥ ((multiscaleOperatorOn S L k Ω U (layerCellSumMatrix o L k Ω U) a)⁻¹ *ᵥ f)‖ ≤
          (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a
            (cellBound (Fintype.card ι) (1 / 2) a ε₀) ε)⁻¹ * Real.exp (-D₀) *
            (Real.sqrt (∑ x, ‖g x‖ ^ 2 /
                (cellBound (Fintype.card ι) (1 / 2) a ε₀ / layerScale L k Ω x.1.1 ^ 2)) *
              Real.sqrt (∑ x, ‖f x‖ ^ 2 /
                (cellBound (Fintype.card ι) (1 / 2) a ε₀ / layerScale L k Ω x.1.1 ^ 2))) := by
  obtain ⟨ε, hε, -, hs⟩ := exists_multiscaleError_lt_one (Fintype.card ι) (Fintype.card κ) a
    (cellBound (Fintype.card ι) (1 / 2) a ε₀)
  refine ⟨ε, hε, hs, fun n _ k L Ω U o hgeom ho ho' hU S F hF f g D₀ hf hg ↦ ?_⟩
  exact norm_star_dotProduct_inv_multiscaleOperatorOn_layerCellSum_mulVec_le hgeom ho ho' hε₀ hU
    (by norm_num) (by norm_num) ha.le (cellBound_half_pos hsmall) S hF hε.le hs hf hg

/-- **Theorem 3.2 with the window discharged** (T. Bałaban, CMP 99 (1985), 389, Theorem 3.2, in
`L²`, covariant axial cell sum). Let `L ≥ 1`, `a > 0` and `2 d³ ε₀² < min (2/d) a`,
`γ = cellBound d (1/2) a ε₀`. There are a separation `ϱ > 1`, a decay rate `ε'' > 0` and
constants `C = (1 - cornerSqInvError)⁻¹`, `c₂ = (cornerSqLowerInv)⁻¹ > 0`, depending only on `d`,
the number of colours, `L`, `a` and `ε₀`, such that for every volume, domains of blocks separated
by `ϱ`, union of cells `S` and field whose plaquettes on every cell of corner `c` are within
`ε₀ ℓ(c)^{-2}` of `1`,
`‖⟨g, (Q' G'² Q'*)⁻¹ f⟩‖ ≤ C e^{-D₀} (∑ ‖g‖² / (c₂ ℓ^{d+4}))^{1/2} (∑ ‖f‖² / (c₂ ℓ^{d+4}))^{1/2}`
whenever `f` is supported on `F` and `ε'' ρ_F ≥ D₀` on the support of `g`. -/
theorem exists_norm_star_dotProduct_inv_cornerGreenSq_mulVec_le [Nonempty ι] [Nonempty κ]
    {L : ℕ} (hL : 1 ≤ L) {a ε₀ : ℝ} (ha : 0 < a) (hε₀ : 0 ≤ ε₀)
    (hsmall : 2 * (Fintype.card ι : ℝ) ^ 3 * ε₀ ^ 2 < min (2 / (Fintype.card ι : ℝ)) a) :
    ∃ ε ϱ ε' η ε'' η'' : ℝ, 0 < ε'' ∧ IsCornerWindow (Fintype.card ι) (Fintype.card κ) L ε₀ a
      (cellBound (Fintype.card ι) (1 / 2) a ε₀) ε ϱ ε' η ε'' η'' ∧
    0 < cornerSqLowerInv (Fintype.card ι) (Fintype.card κ) L ε₀ a
      (cellBound (Fintype.card ι) (1 / 2) a ε₀) ε ϱ ε' η ∧
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))
      (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
      (o : List ι), IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
      (∀ c, layerCorner L k Ω c = c → ∀ p : LatticePlaquette (ι → ZMod n) ι,
        p.InCornerBox c (L ^ layer k Ω c) →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ ε₀ / layerScale L k Ω c ^ 2) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ∀ (S : Finset (ι → ZMod n)), (∀ x, layerCorner L k Ω x ∈ S → x ∈ S) →
      ∀ (F : Finset (ι → ZMod n)) (hF : F.Nonempty) (f g : CornerIndex L k Ω S κ → ℂ) (D₀ : ℝ),
        (∀ i, f i ≠ 0 → i.1.1 ∈ F) → (∀ i, g i ≠ 0 → D₀ ≤ ε'' * infLayerDist L k Ω F hF i.1.1) →
        ‖star g ⬝ᵥ ((cornerGreenSq S L k Ω U (layerCellSumMatrix o L k Ω U) a)⁻¹ *ᵥ f)‖ ≤
          (1 - cornerSqInvError (Fintype.card ι) (Fintype.card κ) L ε₀ a
            (cellBound (Fintype.card ι) (1 / 2) a ε₀) ε ϱ ε' η ε'' η'')⁻¹ * Real.exp (-D₀) *
            (Real.sqrt (∑ i, ‖g i‖ ^ 2 /
                ((cornerSqLowerInv (Fintype.card ι) (Fintype.card κ) L ε₀ a
                  (cellBound (Fintype.card ι) (1 / 2) a ε₀) ε ϱ ε' η)⁻¹ *
                  Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) ^ 2)) *
              Real.sqrt (∑ i, ‖f i‖ ^ 2 /
                ((cornerSqLowerInv (Fintype.card ι) (Fintype.card κ) L ε₀ a
                  (cellBound (Fintype.card ι) (1 / 2) a ε₀) ε ϱ ε' η)⁻¹ *
                  Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) ^ 2))) := by
  have hγ := cellBound_half_pos hsmall
  obtain ⟨ε, ϱ, ε', η, ε'', η'', -, hε'', hw⟩ :=
    exists_isCornerWindow (Fintype.card ι) (Fintype.card κ) L ε₀ ha.le hγ
  refine ⟨ε, ϱ, ε', η, ε'', η'', hε'', hw,
    cornerSqLowerInv_pos Fintype.card_pos hL ha hw.invError_lt hw.rate₂,
    fun n _ k Ω U o hgeom ho ho' hU hsep S hS F hF f g D₀ hf hg ↦ ?_⟩
  exact norm_star_dotProduct_inv_cornerGreenSq_mulVec_le_of_isCornerWindow hgeom ho ho' hε₀ hU
    ha hγ (isCellAverage_layerCellSumMatrix hgeom ho ho' hε₀ hU (by norm_num) (by norm_num) ha.le)
    S hS hw hsep hF hf hg

omit [LinearOrder ι] in
/-- The coarse entry estimate with its numerical window discharged, for any cell average
with the stated lower bound. This is a reduction to the lower bound, not a source instance. -/
theorem exists_norm_inv_cornerGreenSq_apply_le_of_lower [Nonempty ι] [Nonempty κ]
    {L : ℕ} (hL : 1 ≤ L) {a γ : ℝ} (ha : 0 < a) (hγ : 0 < γ) (ε₀ : ℝ) :
    ∃ C β ϱ : ℝ, 0 ≤ C ∧ 0 < β ∧
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))
      (U : LatticeLink (ι → ZMod n) ι →
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
      (Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ),
      IsMultiscaleGeometry L k Ω → IsCellAverage L k Ω U Q a γ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ∀ S : Finset (ι → ZMod n),
      (∀ v : CornerIndex L k Ω S κ → ℂ,
        ∑ i, cornerLowerConst (Fintype.card ι) ε₀ a *
            layerScale L k Ω i.1.1 ^ (Fintype.card ι + 2) * ‖v i‖ ^ 2 ≤
          RCLike.re (star v ⬝ᵥ (cornerGreen S L k Ω U Q a *ᵥ v))) →
      ∀ i j : CornerIndex L k Ω S κ,
      ‖(cornerGreenSq S L k Ω U Q a)⁻¹ i j‖ *
          (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) *
            Real.sqrt (layerScale L k Ω j.1.1 ^ (Fintype.card ι + 4))) ≤
        C * Real.exp (-(β * layerDist (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω i.1.1 j.1.1)) := by
  obtain ⟨ε, ϱ, ε', η, ε'', η'', -, hε'', hw⟩ :=
    exists_isCornerWindow (Fintype.card ι) (Fintype.card κ) L ε₀ ha.le hγ
  let c := cornerSqLowerInv (Fintype.card ι) (Fintype.card κ) L ε₀ a γ ε ϱ ε' η
  let E := cornerSqInvError (Fintype.card ι) (Fintype.card κ) L ε₀ a γ ε ϱ ε' η ε'' η''
  have hc : 0 < c := cornerSqLowerInv_pos Fintype.card_pos hL ha hw.invError_lt hw.rate₂
  have hE : 0 ≤ (1 - E)⁻¹ := inv_nonneg.2 (by linarith only [hw.sqInvError_lt])
  refine ⟨(1 - E)⁻¹ * c, ε'', ϱ, mul_nonneg hE hc.le, hε'',
    fun n _ k Ω U Q hgeom hQ hsep S hlow i j ↦ ?_⟩
  have hc₀ : 0 < cornerLowerConst (Fintype.card ι) ε₀ a := by
    unfold cornerLowerConst
    positivity
  exact norm_inv_cornerGreenSq_apply_le_of_lower hgeom ha hγ hQ hc₀ S hlow
    hw.rate_nonneg hw.error_lt hw.one_lt hsep hw.rate'_nonneg hw.η_pos hw.rate₁ hw.cond₁
    hw.invError_lt hw.rate₂ hw.cond₂ hw.rate₃ hw.cond₃ hw.rate''_nonneg hw.η''_pos
    hw.rate₄ hw.cond₄ hw.sqInvError_lt i j

end Discharged

end LatticeGauge.Multiscale
