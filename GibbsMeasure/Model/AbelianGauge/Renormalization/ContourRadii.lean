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
* `AbelianGauge.contourRadius₂_le_two_mul_contourRadius₁`: `r₂ ≤ 2 r₁` always.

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

end AbelianGauge
