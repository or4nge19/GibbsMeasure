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
* `AbelianGauge.contourRadius₂_le_contourRadius₁_iff`: `r₂ ≤ r₁ ↔ e^{5ε/2} ≤ 1/2`.

## References

* NLM1 (*The nonlinear renormalization step*) Proposition 5.1 `prop:rgnl-contour-domains`, radii
  (rgnl-contour-radii). The proof there states `r₂ / r₁ = 2 e^{5ε/2} ≤ 1` "since `ε ≤ 1/200`"; by
  `contourRadius₂_le_contourRadius₁_iff` this needs `e ≤ 2^{-2/(5ε)}`, which neither `ε ≤ 1/200`
  nor the small-charge condition implies as `ε → 0`. The remaining inequalities hold as stated.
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

end AbelianGauge
