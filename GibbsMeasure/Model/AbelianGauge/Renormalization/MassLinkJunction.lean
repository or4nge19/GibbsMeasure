/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.MassLink

/-!
# The junction estimate (J) from one link and slope one

QED3_supplement.tex 4c4750b, proof of Proposition 6.3, Step 7 (l.5122–5127). Real sequences
and real numbers only: the two flows, the reading of Proposition 6.3 (b) and slope one enter as
hypotheses in the form in which the print uses them. Here:

* `AbelianGauge.neg_div_le_of_slope_one_of_abs_le` (l.5123–5127): from slope one at the stop,
  a mass `u ≥ -2 δ` and a mass `|u'| ≤ w/8`, the increment `Δ` satisfies `Δ ≥ -(w/a)/6`;
* `AbelianGauge.neg_div_le_of_commonReading` (Step 7 with the argument of Step 5): the junction
  estimate from the common reading of two flows, the second tuned, slope one for the first
  against a third flow with the stop mass in `w/8`.

The third flow need NOT vanish at the stop (the estimate (M) of `abs_sub_sub_le_of_commonReading`
asks that of both tuned flows): at a junction the tuned flow of the lower class is read on a
torus below its own top, where it is only controlled. Nothing here is a claim about a mass gap.

## References

* QED3_supplement.tex 4c4750b: Proposition 6.3 (d) l.4957–4964, proof Steps 5 and 7
  l.5075–5096, l.5114–5127.
-/

@[expose] public section

namespace AbelianGauge

/-- **The display of Step 7** (QED3_supplement.tex 4c4750b l.5123–5127: "Clause (a) on `R`
therefore gives `a_⋆(φ_N(m_c) - φ_N(m_b))(1 + θ) ≥ -2 δ^♭_⋆ - w_⋆/8`, and (d) follows"). Real
numbers only. Let `a > 0`, `w ≥ 0`, `0 ≤ κ ≤ 1/48`, `δ ≤ κ w/10⁴` and `|θ| ≤ κ/15`. If
`u - u' = a Δ (1 + θ)` (slope one at the stop), `u ≥ -2 δ` and `|u'| ≤ w/8`, then
`Δ ≥ -(w/a)/6`. -/
theorem neg_div_le_of_slope_one_of_abs_le {Δ a w δ κ θ u u' : ℝ} (ha : 0 < a) (hw : 0 ≤ w)
    (hκ : κ ≤ 1 / 48) (hδ : δ ≤ κ * w / 10000) (hθ : |θ| ≤ κ / 15)
    (hslope : u - u' = a * Δ * (1 + θ)) (hu : -(2 * δ) ≤ u) (hu' : |u'| ≤ w / 8) :
    -(w / a / 6) ≤ Δ := by
  by_contra hcon
  have hlt : Δ < -(w / a / 6) := not_le.1 hcon
  have ha' : a ≠ 0 := ha.ne'
  have e1 : a * (w / a) = w := by field_simp
  have e2 : a * -(w / a / 6) = -(a * (w / a)) / 6 := by ring
  have hX : a * Δ < -(w / 6) := by
    have h := mul_lt_mul_of_pos_left hlt ha
    rw [e2, e1] at h
    linarith
  have h1θ : 719 / 720 ≤ 1 + θ := by
    have := (abs_le.1 hθ).1
    linarith
  have hlow : -(2 * δ) - w / 8 ≤ a * Δ * (1 + θ) := by
    rw [← hslope]
    linarith [(abs_le.1 hu').2]
  have hup : a * Δ * (1 + θ) ≤ a * Δ * (719 / 720) :=
    mul_le_mul_of_nonpos_left h1θ (by linarith)
  have hκw : κ * w ≤ 1 / 48 * w := mul_le_mul_of_nonneg_right hκ hw
  linarith

/-- **The junction estimate from the common reading** (QED3_supplement.tex 4c4750b, proof of
Proposition 6.3, Step 7, l.5122–5127, "the argument of Step 5, with `m_b` and `m_c` in the
places of `m_1` and `m_2`"). Real sequences only. Under the hypotheses of
`link_of_commonReading` for the running masses `u` (the flow of `(m₁; t)`) and `v` (the tuned
flow of `m₂`: `|v_k| ≤ w_k/8`, `v_K = 0`), with `w_K ≤ 1`, `0 ≤ κ ≤ 1/48` and
`δ_K ≤ κ w_K/10⁴`: if, whenever `|u_j| ≤ w_j` for `j < K`, slope one holds at the stop between
`u` and a third sequence `u'`, `u_K - u'_K = a_K Δ (1 + θ)` with `|θ| ≤ κ/15`, and
`|u'_K| ≤ w_K/8` (the tuned flow of `m₁`, controlled and not necessarily zero at this stop),
then `Δ ≥ -(w_K/a_K)/6`. Proof: `link_of_commonReading` gives the windows `(3/4) w_j` and
`u_K = s a_K θ' + r ≥ -2 δ_K`; then `neg_div_le_of_slope_one_of_abs_le`. -/
theorem neg_div_le_of_commonReading {K : ℕ} {m₁ m₂ Δ κ : ℝ} {a b w δ z u v u' : ℕ → ℝ}
    (hK : 1 ≤ K) (hm₁ : 0 ≤ m₁) (hs : m₁ ≤ m₂) (hsK : m₂ - m₁ ≤ w K / (2 * a K))
    (ha : ∀ k ≤ K, 0 < a k) (hb : ∀ k ≤ K, 0 < b k) (hbK : 1 / 2 ≤ b K)
    (haw : ∀ k ≤ K, w K * a k ≤ a K * w k) (hδ : ∀ k ≤ K, 2 * δ k ≤ w k / 8)
    (hu : ∀ k, 1 ≤ k → k ≤ K → (∀ j < k, |u j| ≤ w j) → ∃ x, |x| ≤ δ k ∧
      z k = b k * (m₁ * a k) / (b k + m₁ * a k) + b k ^ 2 / (b k + m₁ * a k) ^ 2 * (u k - x))
    (hv : ∀ k, 1 ≤ k → k ≤ K → (∀ j < k, |v j| ≤ w j) → ∃ x, |x| ≤ δ k ∧
      z k = b k * (m₂ * a k) / (b k + m₂ * a k) + b k ^ 2 / (b k + m₂ * a k) ^ 2 * (v k - x))
    (hv8 : ∀ k ≤ K, |v k| ≤ w k / 8) (hvK : v K = 0) (hu0 : u 0 = v 0 + (m₂ - m₁) * a 0)
    (hw1 : w K ≤ 1) (hκ : κ ≤ 1 / 48) (hδK : δ K ≤ κ * w K / 10000)
    (hslope : (∀ j < K, |u j| ≤ w j) → ∃ θ, |θ| ≤ κ / 15 ∧ u K - u' K = a K * Δ * (1 + θ))
    (hu' : |u' K| ≤ w K / 8) :
    -(w K / a K / 6) ≤ Δ := by
  obtain ⟨hwin, θ', r, huK, hθ', -, hr⟩ :=
    link_of_commonReading hK hm₁ hs hsK ha hb hbK haw hδ hu hv hv8 hvK hu0
  obtain ⟨θ, hθ, hsl⟩ := hslope fun j hj ↦ by
    have h34 := hwin j hj.le
    have h0 := abs_nonneg (u j)
    linarith
  have hwK : 0 ≤ w K := by
    have h8 := hv8 K le_rfl
    have h0 := abs_nonneg (v K)
    linarith
  have hprod : 0 ≤ (m₂ - m₁) * a K * θ' :=
    mul_nonneg (mul_nonneg (sub_nonneg.2 hs) (ha K le_rfl).le) (by linarith)
  have huge : -(2 * δ K) ≤ u K := by
    rw [huK]
    linarith [(abs_le.1 hr).1]
  exact neg_div_le_of_slope_one_of_abs_le (ha K le_rfl) hwK hκ hδK hθ hsl huge hu'

end AbelianGauge
