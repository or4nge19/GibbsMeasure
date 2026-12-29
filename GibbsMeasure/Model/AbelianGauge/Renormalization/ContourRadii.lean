/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The contour radii of the fluctuation localization

For a charge `0 < e ≤ 1` and `0 ≤ ε ≤ 1/200`, the radii of the contours of the localization are

`r₁ = ½ e^{-3/4 + 9ε/2}`, `r₂ = e^{-3/4 + 7ε}`, `r₄ = e^{-1/4 + 3ε}`.

Under the small-charge condition `88 M³ e^{1/4 - 6ε} ≤ 1`, `M ≥ 1`:

* `AbelianGauge.contourRadii_le`: `88 ≤ r₄ ≤ r₂`, `r₄ ≤ r₁`, and `(rᵢ - 1)⁻¹ ≤ 2 / rᵢ` for
  `i = 2, 4`;
* `AbelianGauge.contourRadius₂_le_contourRadius₁_iff`: `r₂ ≤ r₁ ↔ e^{5ε/2} ≤ 1/2`;
* `AbelianGauge.contourRadius₂_le_two_mul_contourRadius₁`: `r₂ ≤ 2 r₁` always;
* `AbelianGauge.firstDirac_const_le`: the constant of `G₁`,
  `4 c M³ (C_T e^{-1/4})² (r₁ - 1)⁻¹ ≤ e^{1/4 - 5ε}` under `16 c C_T² M³ e^{ε/2} ≤ 1`;
* `AbelianGauge.secondFamily_inputs_le`: the inputs of the second localization,
  `8 c e^{1/4-5ε} + 2 (12 e^{1/4-7ε} + 32 M³ e^{1/4-8ε}) / r₄ ≤ 9 c e^{1/4-5ε}` for `c ≥ 1`.
* `AbelianGauge.transport_smallness_le`, `AbelianGauge.transport_hypotheses_le`: the pair
  transport conditions of `J^#` (short pairs `3 e (θ_loc + θ_cx) ≤ 1`, long pairs
  `3 M e θ_cx ≤ 1`, hence `|U_B| ≤ e < 3`) from `e^ε ≤ 1/4`, `3 M e^ε ≤ 1`,
  `88 M³ e^{1/4-6ε} ≤ 1`, at the domain bounds of `R̃_k`, `𝔛_k` and the contour `|t| ≤ r₁`.
* `AbelianGauge.fluctuationWeight_le`: the weights of the second localization, NLM1's
  `r₄ C_W ≤ ¾ h_{k,2}` and `C_W ≤ ¼ h_{k,2}` from `112 X e^{2ε} ≤ 3`, `C_W ≤ 28 X`.

## The inequality `r₂ ≤ r₁`

NLM1 Proposition 5.1 states `2 ≤ r₂ ≤ r₁` and proves `r₂ / r₁ = 2 e^{5ε/2} ≤ 1` "since
`ε ≤ 1/200`". By `contourRadius₂_le_contourRadius₁_iff` this is the charge condition
`e ≤ 2^{-2/(5ε)}`, which neither `ε ≤ 1/200` nor the small-charge condition implies as `ε → 0`.

It is used once: the contour `|t| = r₂` of `G₂` (NLM1 (rgnl-G2)) evaluates the incoming activity
at the connection `A + t Z(s')`, which lies in its domain `R̃_k` for `|t| ≤ r₁` (Proposition 5.1),
and "Proposition 5.1 places every connection on the closed contours inside the open domain"
(NLM1 §5.1). The contour of `G₃` is polynomial in `t`, and those of `G₄, G₅` (radius `r₄`) carry
no `t Z`; they need only `r > 1`. CVM1 imports `1 < r₂ ≤ r₁` from NLM1 Proposition 5.1 for the
same contours.

**The repair needs no charge condition.** Take the contour of `G₂` and `G₃` at
`r₂' = r₂ / 2 = ½ e^{-3/4 + 7ε}` (`contourRadius₂'`). Then (`contourRadius₂'_le`):
`44 ≤ r₂' ≤ r₁`, `r₂' ≤ r₂` and `(r₂' - 1)⁻¹ ≤ 2 / r₂'`, unconditionally on the charge. The
substitution condition `r₂' |J_k^#| w₃ ≤ ½ h_{k,2}` is weaker than NLM1's at `r₂`. The bound of
`G₂` doubles, `‖G₂‖ ≤ (r₂' - 1)⁻¹ 12 e^{1/4 - 7ε} ≤ 48 e^{1 - 14ε}` (`contour_bound_G₂_le`), and the
small-charge condition still gives `48 e^{3/4 - 9ε} + 64 M³ e^{3/4 - 10ε} ≤ 1`
(`smallCharge_G₂_G₃_le`), hence `e^{1/4 - 5ε} + 48 e^{1 - 14ε} + 64 M³ e^{1 - 15ε} ≤
2 e^{1/4 - 5ε}` (`sum_G₁_G₂_G₃_le`): the bound `2 e^{1/4 - 5ε} e^{-κ d_M(X)}` of `∑_{i ≤ 3} Gᵢ` in
NLM1 Proposition 5.4, and with it (rgnl-E3-bound) and (rgnl-F-bound), are unchanged.

## References

* NLM1 (*The nonlinear renormalization step*) Proposition 5.1 `prop:rgnl-contour-domains`, radii
  (rgnl-contour-radii), (rgnl-G2), (rgnl-G3), Proposition 5.4 `prop:rgnl-finite-bounds`; CVM1
  (*Cover agreement and common tuning*), the imported contour radii.
-/

@[expose] public section

noncomputable section

namespace AbelianGauge

/-- The contour radius `r₁ = ½ e^{-3/4 + 9ε/2}`. -/
def contourRadius₁ (e ε : ℝ) : ℝ := 1 / 2 * e ^ (-3 / 4 + 9 * ε / 2)

/-- The contour radius `r₂ = e^{-3/4 + 7ε}`. -/
def contourRadius₂ (e ε : ℝ) : ℝ := e ^ (-3 / 4 + 7 * ε)

/-- The contour radius `r₄ = e^{-1/4 + 3ε}`. -/
def contourRadius₄ (e ε : ℝ) : ℝ := e ^ (-1 / 4 + 3 * ε)

variable {e ε M : ℝ}

/-- `r₂ ≤ r₁` exactly when `e^{5ε/2} ≤ 1/2`. -/
theorem contourRadius₂_le_contourRadius₁_iff (he : 0 < e) :
    contourRadius₂ e ε ≤ contourRadius₁ e ε ↔ e ^ (5 * ε / 2) ≤ 1 / 2 := by
  unfold contourRadius₁ contourRadius₂
  have hsplit : e ^ (-3 / 4 + 7 * ε) = e ^ (-3 / 4 + 9 * ε / 2) * e ^ (5 * ε / 2) := by
    rw [← Real.rpow_add he]; ring_nf
  have hpos : 0 < e ^ (-3 / 4 + 9 * ε / 2) := Real.rpow_pos_of_pos he _
  rw [hsplit, mul_comm (1 / 2 : ℝ)]
  exact mul_le_mul_iff_of_pos_left hpos

/-- **The contour radii** (NLM1 Proposition 5.1): under the small-charge condition
`88 M³ e^{1/4 - 6ε} ≤ 1` with `M ≥ 1`, `0 < e ≤ 1`, `0 ≤ ε ≤ 1/200`:
`88 ≤ r₄ ≤ r₂`, `r₄ ≤ r₁`, `(r₂ - 1)⁻¹ ≤ 2 / r₂` and `(r₄ - 1)⁻¹ ≤ 2 / r₄`. -/
theorem contourRadii_le (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 200)
    (hM : 1 ≤ M) (hsmall : 88 * M ^ 3 * e ^ (1 / 4 - 6 * ε) ≤ 1) :
    88 ≤ contourRadius₄ e ε ∧ contourRadius₄ e ε ≤ contourRadius₂ e ε ∧
      contourRadius₄ e ε ≤ contourRadius₁ e ε ∧
      (contourRadius₂ e ε - 1)⁻¹ ≤ 2 / contourRadius₂ e ε ∧
      (contourRadius₄ e ε - 1)⁻¹ ≤ 2 / contourRadius₄ e ε := by
  unfold contourRadius₁ contourRadius₂ contourRadius₄
  have hM3 : 1 ≤ M ^ 3 := one_le_pow₀ hM
  have hs : e ^ (1 / 4 - 6 * ε) ≤ 1 / 88 := by
    have h0 : 0 ≤ e ^ (1 / 4 - 6 * ε) := (Real.rpow_pos_of_pos he _).le
    rw [le_div_iff₀ (by norm_num)]
    nlinarith
  have hmono : ∀ {x y : ℝ}, x ≤ y → e ^ y ≤ e ^ x := fun hxy =>
    Real.rpow_le_rpow_of_exponent_ge he he1 hxy
  -- `r₄ ≥ 88`
  have h4 : 88 ≤ e ^ (-1 / 4 + 3 * ε) := by
    have hinv : e ^ (-1 / 4 + 3 * ε) = (e ^ (1 / 4 - 3 * ε))⁻¹ := by
      rw [← Real.rpow_neg he.le]; ring_nf
    have hle : e ^ (1 / 4 - 3 * ε) ≤ 1 / 88 := (hmono (by linarith)).trans hs
    have hpos : 0 < e ^ (1 / 4 - 3 * ε) := Real.rpow_pos_of_pos he _
    rw [hinv, le_inv_comm₀ (by norm_num) hpos]
    simpa using hle
  have h42 : e ^ (-1 / 4 + 3 * ε) ≤ e ^ (-3 / 4 + 7 * ε) := hmono (by linarith)
  have h41 : e ^ (-1 / 4 + 3 * ε) ≤ 1 / 2 * e ^ (-3 / 4 + 9 * ε / 2) := by
    have hsplit : e ^ (-1 / 4 + 3 * ε) = e ^ (-3 / 4 + 9 * ε / 2) * e ^ (1 / 2 - 3 * ε / 2) := by
      rw [← Real.rpow_add he]; ring_nf
    have hle : e ^ (1 / 2 - 3 * ε / 2) ≤ 1 / 2 :=
      (hmono (by linarith)).trans (hs.trans (by norm_num))
    rw [hsplit, mul_comm (1 / 2 : ℝ)]
    exact mul_le_mul_of_nonneg_left hle (Real.rpow_pos_of_pos he _).le
  have hinv2 : ∀ {r : ℝ}, 2 ≤ r → (r - 1)⁻¹ ≤ 2 / r := fun {r} hr => by
    rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  exact ⟨h4, h42, h41, hinv2 (by linarith), hinv2 (by linarith)⟩

/-- **`r₂ ≤ 2 r₁` for every charge `0 < e ≤ 1`**, `ε ≥ 0`. -/
theorem contourRadius₂_le_two_mul_contourRadius₁ (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε) :
    contourRadius₂ e ε ≤ 2 * contourRadius₁ e ε := by
  unfold contourRadius₁ contourRadius₂
  rw [← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul]
  exact Real.rpow_le_rpow_of_exponent_ge he he1 (by linarith)

/-- The repaired contour radius of `G₂, G₃`: `r₂' = r₂ / 2 = ½ e^{-3/4 + 7ε}`. -/
def contourRadius₂' (e ε : ℝ) : ℝ := 1 / 2 * e ^ (-3 / 4 + 7 * ε)

/-- **The repaired radius**: under the small-charge condition, `44 ≤ r₂' ≤ r₁`, `r₂' ≤ r₂` and
`(r₂' - 1)⁻¹ ≤ 2 / r₂'`, with no further condition on the charge. -/
theorem contourRadius₂'_le (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 200)
    (hM : 1 ≤ M) (hsmall : 88 * M ^ 3 * e ^ (1 / 4 - 6 * ε) ≤ 1) :
    44 ≤ contourRadius₂' e ε ∧ contourRadius₂' e ε ≤ contourRadius₁ e ε ∧
      contourRadius₂' e ε ≤ contourRadius₂ e ε ∧
      (contourRadius₂' e ε - 1)⁻¹ ≤ 2 / contourRadius₂' e ε := by
  obtain ⟨h4, h42, -, -, -⟩ := contourRadii_le he he1 hε hε' hM hsmall
  unfold contourRadius₂ contourRadius₄ at h42
  unfold contourRadius₄ at h4
  unfold contourRadius₂' contourRadius₁ contourRadius₂
  refine ⟨by linarith, ?_, by linarith, ?_⟩
  · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge he he1 (by linarith))
      (by norm_num)
  · rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
    linarith

/-- **The small-charge condition controls the doubled `G₂` bound**:
`88 M³ e^{1/4 - 6ε} ≤ 1` gives `48 e^{3/4 - 9ε} + 64 M³ e^{3/4 - 10ε} ≤ 1` (NLM1 has `24` in
place of `48`). -/
theorem smallCharge_G₂_G₃_le (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε) (hM : 1 ≤ M)
    (hsmall : 88 * M ^ 3 * e ^ (1 / 4 - 6 * ε) ≤ 1) :
    48 * e ^ (3 / 4 - 9 * ε) + 64 * M ^ 3 * e ^ (3 / 4 - 10 * ε) ≤ 1 := by
  have hM3 : 1 ≤ M ^ 3 := one_le_pow₀ hM
  have hs0 : 0 ≤ e ^ (1 / 4 - 6 * ε) := (Real.rpow_pos_of_pos he _).le
  have hs : M ^ 3 * e ^ (1 / 4 - 6 * ε) ≤ 1 / 88 := by
    rw [le_div_iff₀ (by norm_num)]; linarith
  have hs' : e ^ (1 / 4 - 6 * ε) ≤ 1 / 88 := by nlinarith
  have hmono : ∀ {x y : ℝ}, x ≤ y → e ^ y ≤ e ^ x := fun hxy =>
    Real.rpow_le_rpow_of_exponent_ge he he1 hxy
  have h1 : e ^ (3 / 4 - 9 * ε) = e ^ (1 / 4 - 6 * ε) * e ^ (1 / 2 - 3 * ε) := by
    rw [← Real.rpow_add he]; ring_nf
  have h2 : e ^ (3 / 4 - 10 * ε) = e ^ (1 / 4 - 6 * ε) * e ^ (1 / 2 - 4 * ε) := by
    rw [← Real.rpow_add he]; ring_nf
  have h3 : e ^ (1 / 2 - 3 * ε) ≤ 1 / 88 := (hmono (by linarith)).trans hs'
  have h4 : e ^ (1 / 2 - 4 * ε) ≤ 1 / 88 := (hmono (by linarith)).trans hs'
  have h3' : 0 ≤ e ^ (1 / 2 - 3 * ε) := (Real.rpow_pos_of_pos he _).le
  have h4' : 0 ≤ e ^ (1 / 2 - 4 * ε) := (Real.rpow_pos_of_pos he _).le
  rw [h1, h2]
  nlinarith [mul_le_mul hs' h3 h3' (by norm_num : (0 : ℝ) ≤ 1 / 88),
    mul_le_mul hs h4 h4' (by norm_num : (0 : ℝ) ≤ 1 / 88)]

/-- **The contour bound of `G₂` at the repaired radius**: an integrand bounded by
`12 e^{1/4 - 7ε}` on `|t| = r₂'` gives `(r₂' - 1)⁻¹ 12 e^{1/4 - 7ε} ≤ 48 e^{1 - 14ε}`. -/
theorem contour_bound_G₂_le (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 200)
    (hM : 1 ≤ M) (hsmall : 88 * M ^ 3 * e ^ (1 / 4 - 6 * ε) ≤ 1) :
    (contourRadius₂' e ε - 1)⁻¹ * (12 * e ^ (1 / 4 - 7 * ε)) ≤ 48 * e ^ (1 - 14 * ε) := by
  obtain ⟨-, -, -, hinv⟩ := contourRadius₂'_le he he1 hε hε' hM hsmall
  have hpos : 0 < e ^ (1 / 4 - 7 * ε) := Real.rpow_pos_of_pos he _
  refine (mul_le_mul_of_nonneg_right hinv (by positivity)).trans (le_of_eq ?_)
  unfold contourRadius₂'
  have e1 : e ^ (1 - 14 * ε) = (e ^ (-3 / 4 + 7 * ε))⁻¹ * e ^ (1 / 4 - 7 * ε) := by
    rw [← Real.rpow_neg he.le, ← Real.rpow_add he]; ring_nf
  rw [e1]
  have hq : 0 < e ^ (-3 / 4 + 7 * ε) := Real.rpow_pos_of_pos he _
  field_simp
  ring

/-- **The first localization's input bound survives the repair**: with `G₁ ≤ e^{1/4 - 5ε}`,
`G₂ ≤ 48 e^{1 - 14ε}` and `G₃ ≤ 64 M³ e^{1 - 15ε}`, the sum is at most `2 e^{1/4 - 5ε}`
(NLM1 Proposition 5.4). -/
theorem sum_G₁_G₂_G₃_le (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε) (hM : 1 ≤ M)
    (hsmall : 88 * M ^ 3 * e ^ (1 / 4 - 6 * ε) ≤ 1) :
    e ^ (1 / 4 - 5 * ε) + 48 * e ^ (1 - 14 * ε) + 64 * M ^ 3 * e ^ (1 - 15 * ε) ≤
      2 * e ^ (1 / 4 - 5 * ε) := by
  have h := smallCharge_G₂_G₃_le he he1 hε hM hsmall
  have hpos : 0 < e ^ (1 / 4 - 5 * ε) := Real.rpow_pos_of_pos he _
  have e2 : e ^ (1 - 14 * ε) = e ^ (1 / 4 - 5 * ε) * e ^ (3 / 4 - 9 * ε) := by
    rw [← Real.rpow_add he]; ring_nf
  have e3 : e ^ (1 - 15 * ε) = e ^ (1 / 4 - 5 * ε) * e ^ (3 / 4 - 10 * ε) := by
    rw [← Real.rpow_add he]; ring_nf
  rw [e2, e3]
  nlinarith [mul_le_mul_of_nonneg_left h hpos.le]

/-- **The inputs of the second localization** (NLM1 Proposition 5.4, "their sum is at most
`9 c_X K_pol e^{1/4-5ε} e^{-a₁ d_M(X)}`"): with `A₃ = 8 c e^{1/4-5ε}` (eq:rgnl-E3-bound,
`c = c_X K_pol ≥ 1`) and `A_I = 12 e^{1/4-7ε} + 32 M³ e^{1/4-8ε}` (the remainder,
`‖𝓔^r(X)‖_h ≤ 12 e^{1/4-7ε} e^{-κ d_M(X)}`, and the mass form,
`|m'| ‖⟨ψ̄, ψ⟩_□‖_h ≤ 8 e^{3/4-8ε} · 4 M³ h_{k,1}²` with `h_{k,1} = e^{-1/4}`), the small-charge
condition gives `A₃ + 2 A_I / r₄ ≤ 9 c e^{1/4-5ε}`. The second term is NLM1's
`‖G₄‖ + ‖G₅‖ ≤ 24 e^{1/2-10ε} + 64 M³ e^{1/2-11ε}`. -/
theorem secondFamily_inputs_le (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε) (hM : 1 ≤ M)
    (hsmall : 88 * M ^ 3 * e ^ (1 / 4 - 6 * ε) ≤ 1) {c : ℝ} (hc : 1 ≤ c) :
    8 * c * e ^ (1 / 4 - 5 * ε) +
        2 * (12 * e ^ (1 / 4 - 7 * ε) + 32 * M ^ 3 * e ^ (1 / 4 - 8 * ε)) / contourRadius₄ e ε ≤
      9 * c * e ^ (1 / 4 - 5 * ε) := by
  set x := e ^ (1 / 4 - 5 * ε) with hx
  set y := e ^ (1 / 4 - 6 * ε) with hy
  have hxpos : 0 < x := Real.rpow_pos_of_pos he _
  have hypos : 0 < y := Real.rpow_pos_of_pos he _
  have hr : (contourRadius₄ e ε)⁻¹ = e ^ (1 / 4 - 3 * ε) := by
    unfold contourRadius₄
    rw [← Real.rpow_neg he.le]
    ring_nf
  have e1 : e ^ (1 / 4 - 7 * ε) * e ^ (1 / 4 - 3 * ε) = x * x := by
    rw [hx, ← Real.rpow_add he, ← Real.rpow_add he]
    ring_nf
  have e2 : e ^ (1 / 4 - 8 * ε) * e ^ (1 / 4 - 3 * ε) = x * y := by
    rw [hx, hy, ← Real.rpow_add he, ← Real.rpow_add he]
    ring_nf
  have hxy : x ≤ y := Real.rpow_le_rpow_of_exponent_ge he he1 (by linarith)
  have hM3 : 1 ≤ M ^ 3 := one_le_pow₀ hM
  have hsum : 2 * (12 * e ^ (1 / 4 - 7 * ε) + 32 * M ^ 3 * e ^ (1 / 4 - 8 * ε)) *
      e ^ (1 / 4 - 3 * ε) = 24 * (x * x) + 64 * M ^ 3 * (x * y) := by
    rw [← e1, ← e2]
    ring
  rw [div_eq_mul_inv, hr, hsum]
  have h1 : x * x ≤ M ^ 3 * (x * y) := by
    calc x * x ≤ x * y := mul_le_mul_of_nonneg_left hxy hxpos.le
      _ ≤ M ^ 3 * (x * y) := le_mul_of_one_le_left (by positivity) hM3
  have h2 : x * (88 * M ^ 3 * y) ≤ x * 1 := mul_le_mul_of_nonneg_left hsmall hxpos.le
  nlinarith [mul_le_mul_of_nonneg_right hc hxpos.le]


/-- **The constant of `G₁`** (NLM1 Proposition 5.4): with `w₃ = C_T h_{k,1} = C_T e^{-1/4}` and the
contour radius `r₁`, `4 c M³ w₃² (r₁ - 1)⁻¹ ≤ 16 c C_T² M³ e^{1/4 - 9ε/2} ≤ e^{1/4 - 5ε}` for
`c = c_X c_γ C_w` under `16 c C_T² M³ e^{ε/2} ≤ 1` and the small-charge condition. -/
theorem firstDirac_const_le (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 200)
    (hM : 1 ≤ M) (hsmall : 88 * M ^ 3 * e ^ (1 / 4 - 6 * ε) ≤ 1) {c CT : ℝ} (hc : 0 ≤ c)
    (hG₁ : 16 * c * CT ^ 2 * M ^ 3 * e ^ (ε / 2) ≤ 1) :
    4 * c * M ^ 3 * (CT * e ^ (-1 / 4 : ℝ)) ^ 2 * (contourRadius₁ e ε - 1)⁻¹ ≤
      e ^ (1 / 4 - 5 * ε) := by
  obtain ⟨h88, -, h41, -, -⟩ := contourRadii_le he he1 hε hε' hM hsmall
  have hr : 2 ≤ contourRadius₁ e ε := by linarith
  have hinv : (contourRadius₁ e ε - 1)⁻¹ ≤ 4 * e ^ (3 / 4 - 9 * ε / 2) := by
    have h2 : (contourRadius₁ e ε - 1)⁻¹ ≤ 2 / contourRadius₁ e ε := by
      rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
      linarith
    refine h2.trans (le_of_eq ?_)
    unfold contourRadius₁
    have hinv' : (e ^ (-3 / 4 + 9 * ε / 2))⁻¹ = e ^ (3 / 4 - 9 * ε / 2) := by
      rw [← Real.rpow_neg he.le]; ring_nf
    rw [div_eq_mul_inv, mul_inv, hinv']
    norm_num
    ring
  have hsq : (CT * e ^ (-1 / 4 : ℝ)) ^ 2 = CT ^ 2 * e ^ (-1 / 2 : ℝ) := by
    rw [mul_pow]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul he.le]
    norm_num
  have hprod : e ^ (-1 / 2 : ℝ) * e ^ (3 / 4 - 9 * ε / 2) = e ^ (ε / 2) * e ^ (1 / 4 - 5 * ε) := by
    rw [← Real.rpow_add he, ← Real.rpow_add he]
    ring_nf
  have hM3 : 0 ≤ M ^ 3 := by positivity
  have hx : 0 < e ^ (1 / 4 - 5 * ε) := Real.rpow_pos_of_pos he _
  calc 4 * c * M ^ 3 * (CT * e ^ (-1 / 4 : ℝ)) ^ 2 * (contourRadius₁ e ε - 1)⁻¹
      ≤ 4 * c * M ^ 3 * (CT * e ^ (-1 / 4 : ℝ)) ^ 2 * (4 * e ^ (3 / 4 - 9 * ε / 2)) :=
        mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = (16 * c * CT ^ 2 * M ^ 3 * e ^ (ε / 2)) * e ^ (1 / 4 - 5 * ε) := by
        rw [hsq, show 4 * c * M ^ 3 * (CT ^ 2 * e ^ (-1 / 2 : ℝ)) * (4 * e ^ (3 / 4 - 9 * ε / 2)) =
          16 * c * CT ^ 2 * M ^ 3 * (e ^ (-1 / 2 : ℝ) * e ^ (3 / 4 - 9 * ε / 2)) by ring, hprod]
        ring
    _ ≤ 1 * e ^ (1 / 4 - 5 * ε) := mul_le_mul_of_nonneg_right hG₁ hx.le
    _ = e ^ (1 / 4 - 5 * ε) := one_mul _

/-! ### The transport smallness of `J^#`

The pair transport `U_B(x, x') = exp(i e_k η_k τB(c, c'))` of NLM1 §1.2 enters the rows of
`H_k^#` twice. For a short pair, `|U_B e^{i e ν(c)} e^{-i e ν(c')} - 1|` is small once
`3 e_k (θ_loc + θ_cx) ≤ 1` (a short pair, `d_X < 1`, has `ℓ¹` length at most `3 ℓ₁`); for a
long pair (`1 ≤ d_X ≤ M`), `|U_B| ≤ exp(3 M e_k ‖Im B‖_∞) ≤ e` once `3 M e_k ‖Im B‖_∞ ≤ 1`,
which is NLM1's "Hölder quotient bounded by four times the ordinary sup norm" (NLM1 §5.3,
before Proposition 5.4; stated there without the transport bound). Here
`θ_loc < e^{-3/4+ε}` is the local real field of `R̃_k` and
`θ_cx ≤ e^{-3/4+ε} + e^{-1+2ε} + r₁ ½ e^{-ε/2}` the complex part of `A + 𝒞 + tZ` on the
contour `|t| ≤ r₁` (eq:connection-domains, Proposition 5.1). -/

/-- **NLM1's charge conditions give the transport smallness of `J^#`**: for `e^ε ≤ 1/4`,
`88 M³ e^{1/4 - 6ε} ≤ 1` (eq:rgnl-fixed-smallness) and `M ≥ 1`, a local real bound
`u ≤ e^{-3/4+ε}` and a complex bound `t ≤ e^{-3/4+ε} + e^{-1+2ε} + e^{-3/4+4ε}/4` satisfy
`3 e (u + t) ≤ 1` (short pairs) and `e t ≤ e^ε` (long pairs and phases). -/
theorem transport_smallness_le (he : 0 < e) (he4 : e ^ ε ≤ 1 / 4) (hM : 1 ≤ M)
    (h88 : 88 * M ^ 3 * e ^ (1 / 4 - 6 * ε) ≤ 1) {u t : ℝ}
    (hu : u ≤ e ^ (-3 / 4 + ε))
    (ht : t ≤ e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4) :
    3 * (e * (u + t)) ≤ 1 ∧ e * t ≤ e ^ ε := by
  set a := e ^ ε with ha
  set c := e ^ (1 / 4 - 6 * ε) with hc
  have ha0 : 0 < a := Real.rpow_pos_of_pos he _
  have hc0 : 0 < c := Real.rpow_pos_of_pos he _
  have hmul (x : ℝ) : e * e ^ x = e ^ (x + 1) := by rw [Real.rpow_add_one he.ne', mul_comm]
  have h1 : e * e ^ (-3 / 4 + ε) = c * a ^ 7 := by
    rw [hmul, show (-3 / 4 + ε + 1 : ℝ) = (1 / 4 - 6 * ε) + ε * ((7 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_add he, Real.rpow_mul_natCast he.le]
  have h2 : e * e ^ (-1 + 2 * ε) = a ^ 2 := by
    rw [hmul, show (-1 + 2 * ε + 1 : ℝ) = ε * ((2 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_mul_natCast he.le]
  have h3 : e * e ^ (-3 / 4 + 4 * ε) = c * a ^ 10 := by
    rw [hmul, show (-3 / 4 + 4 * ε + 1 : ℝ) = (1 / 4 - 6 * ε) + ε * ((10 : ℕ) : ℝ) by
      push_cast; ring, Real.rpow_add he, Real.rpow_mul_natCast he.le]
  have hc88 : c ≤ 1 / 88 := by
    have : 1 ≤ M ^ 3 := one_le_pow₀ hM
    rw [le_div_iff₀ (by norm_num)]
    nlinarith
  have ha1 : a ≤ 1 / 4 := he4
  have ha6 : a ^ 6 ≤ 1 := pow_le_one₀ ha0.le (by linarith)
  have ha7 : a ^ 7 ≤ 1 := pow_le_one₀ ha0.le (by linarith)
  have ha9 : a ^ 9 ≤ 1 := pow_le_one₀ ha0.le (by linarith)
  have ha10 : a ^ 10 ≤ 1 := pow_le_one₀ ha0.le (by linarith)
  have het : e * t ≤ c * a ^ 7 + a ^ 2 + c * a ^ 10 / 4 := by
    calc e * t ≤ e * (e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4) :=
          mul_le_mul_of_nonneg_left ht he.le
      _ = c * a ^ 7 + a ^ 2 + c * a ^ 10 / 4 := by
          rw [mul_add, mul_add, mul_div_assoc', h1, h2, h3]
  have heu : e * u ≤ c * a ^ 7 := h1 ▸ mul_le_mul_of_nonneg_left hu he.le
  constructor
  · have : c * a ^ 7 ≤ 1 / 88 := by nlinarith
    have : c * a ^ 10 ≤ 1 / 88 := by nlinarith
    have : a ^ 2 ≤ 1 / 16 := by nlinarith
    nlinarith
  · have hb : c * a ^ 6 + a + c * a ^ 9 / 4 ≤ 1 := by nlinarith
    calc e * t ≤ a * (c * a ^ 6 + a + c * a ^ 9 / 4) := by linarith
      _ ≤ a * 1 := mul_le_mul_of_nonneg_left hb ha0.le
      _ = a := mul_one a

/-- **The transport hypotheses of `J^#` in NLM1's regime**: in lattice units (`ℓ₁` sites per unit,
link values `θ ℓ₁` in NLM1's units, pair range `s_c ≤ M ℓ₁`, transport charge `|q| = e`, phase map
bound `Λ ≤ 3 L ℓ₁`, the `ℓ¹` length of a path in an `L`-block) the three smallness hypotheses of
`sum_norm_evalMatrix_weakenedMeanField_sub_le`, `3 |q| ℓ₁ (θ₀ + θ₁) ≤ 1` (short pairs),
`|q| 3 s_c θ₁ ≤ 1` (long pairs) and `2 |q| Λ θ₁ ≤ 1` (the phases `ψ`), follow from NLM1's charge
conditions `3 M e^ε ≤ 1` and `160 L^{1 + 3ε/2} M e^ε ≤ 1` (eq:nlm-normalization-hypotheses). -/
theorem transport_hypotheses_le (he : 0 < e) (hε : 0 ≤ ε) (he4 : e ^ ε ≤ 1 / 4) (hM : 1 ≤ M)
    (h3M : 3 * M * e ^ ε ≤ 1) (h88 : 88 * M ^ 3 * e ^ (1 / 4 - 6 * ε) ≤ 1) {L : ℕ} (hL : 1 ≤ L)
    (h160 : 160 * (L : ℝ) ^ (1 + 3 * ε / 2) * M * e ^ ε ≤ 1) {q θ₀ θ₁ Λ : ℝ}
    {ℓ₁ sc : ℕ} (hq : |q| = e) (hθ₀ : θ₀ * ℓ₁ ≤ e ^ (-3 / 4 + ε)) (hθ₁0 : 0 ≤ θ₁)
    (hθ₁ : θ₁ * ℓ₁ ≤ e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4)
    (hsc : (sc : ℝ) ≤ M * ℓ₁) (hΛ : Λ ≤ 3 * (L * ℓ₁)) :
    3 * (|q| * (ℓ₁ * (θ₀ + θ₁))) ≤ 1 ∧ |q| * (3 * sc * θ₁) ≤ 1 ∧ 2 * |q| * (Λ * θ₁) ≤ 1 := by
  obtain ⟨h1, h2⟩ := transport_smallness_le he he4 hM h88 hθ₀ hθ₁
  have he0 : 0 ≤ e := he.le
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hLL : (L : ℝ) ≤ (L : ℝ) ^ (1 + 3 * ε / 2) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hL1 (show (1 : ℝ) ≤ 1 + 3 * ε / 2 by linarith)
  have ha0 : 0 ≤ e ^ ε := (Real.rpow_pos_of_pos he _).le
  have hLa : 160 * L * e ^ ε ≤ 1 := by
    calc 160 * L * e ^ ε ≤ 160 * (L : ℝ) ^ (1 + 3 * ε / 2) * M * e ^ ε := by
          have : (L : ℝ) ≤ (L : ℝ) ^ (1 + 3 * ε / 2) * M := hLL.trans (le_mul_of_one_le_right
            (zero_le_one.trans (hL1.trans hLL)) hM)
          nlinarith
      _ ≤ 1 := h160
  refine ⟨by rw [hq]; linarith [show e * (ℓ₁ * (θ₀ + θ₁)) = e * (θ₀ * ℓ₁ + θ₁ * ℓ₁) by ring],
    ?_, ?_⟩
  · rw [hq]
    calc e * (3 * sc * θ₁) ≤ e * (3 * (M * ℓ₁) * θ₁) := by gcongr
      _ = 3 * M * (e * (θ₁ * ℓ₁)) := by ring
      _ ≤ 3 * M * e ^ ε := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ 1 := h3M
  · rw [hq]
    calc 2 * e * (Λ * θ₁) ≤ 2 * e * (3 * (L * ℓ₁) * θ₁) := by gcongr
      _ = 6 * L * (e * (θ₁ * ℓ₁)) := by ring
      _ ≤ 6 * L * e ^ ε := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ 1 := by nlinarith

/-- **The weights of the second localization** (NLM1 Proposition 5.4): under the small-charge
condition, if `C_W ≤ 28 X` and `112 X e^{2ε} ≤ 3` (NLM1's `112 C_w² c_γ e^{2ε} ≤ 3` at
`C_W = 28 C_w² c_γ`), then `C_W ≤ ¼ h_{k,2}` and `r₄ C_W ≤ ¾ h_{k,2}`, `h_{k,2} = e^{-1/4+ε}`;
both also hold with `h_{k,1} = e^{-1/4} ≥ h_{k,2}`. -/
theorem fluctuationWeight_le (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 200)
    (hM : 1 ≤ M) (hsmall : 88 * M ^ 3 * e ^ (1 / 4 - 6 * ε) ≤ 1) {X CW : ℝ} (hCW : CW ≤ 28 * X)
    (hX : 112 * X * e ^ (2 * ε) ≤ 3) :
    CW ≤ e ^ (-1 / 4 + ε) / 4 ∧ contourRadius₄ e ε * CW ≤ 3 / 4 * e ^ (-1 / 4 + ε) ∧
      e ^ (-1 / 4 + ε) ≤ e ^ (-1 / 4 : ℝ) := by
  obtain ⟨h88, -⟩ := contourRadii_le he he1 hε hε' hM hsmall
  have ha : 0 < e ^ (2 * ε) := Real.rpow_pos_of_pos he _
  have hh : e ^ (2 * ε) * e ^ (-1 / 4 + ε) = contourRadius₄ e ε := by
    rw [contourRadius₄, ← Real.rpow_add he]
    ring_nf
  have hCa : CW * e ^ (2 * ε) ≤ 3 / 4 := by nlinarith
  have hr : 0 < contourRadius₄ e ε := by linarith
  have hhpos : 0 < e ^ (-1 / 4 + ε) := Real.rpow_pos_of_pos he _
  refine ⟨?_, ?_, Real.rpow_le_rpow_of_exponent_ge he he1 (by linarith)⟩
  · refine le_of_mul_le_mul_right ?_ ha
    nlinarith
  · have : contourRadius₄ e ε * CW * e ^ (2 * ε) ≤ 3 / 4 * e ^ (-1 / 4 + ε) * e ^ (2 * ε) := by
      nlinarith
    exact le_of_mul_le_mul_right this ha

end AbelianGauge
