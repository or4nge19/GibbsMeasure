/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.RGOperatorResolvent

/-!
# The lattice mass bound from the good-set coefficient: `β_N > 0` gives `φ_N(m) ≥ -C_W e²`

QED3_supplement.tex 4c4750b, proof of Proposition 6.2, Step 10 (l.5360–5376), its last sentences:
"If `𝛍 < 0`, then for large `N` one has `6 ρ c_b⁻¹ |𝛍| ≤ ½` and `4 L^{-2k_⋆} ≤ 60 κ₁² q²`,
whence `½ 𝛍 + 600 ρ C₅ κ₁² q² > 0`", with `β_N` of Step 5 (l.5246–5249) and
`C_W = 1200 ρ C₅ κ₁²` (l.4843); `𝛍 = φ_N(m) η` (l.5135) and `q² = e² η`. This file owns:

* `AbelianGauge.neg_le_of_goodSetCoeff_pos`: `β_N > 0` and the two large-`N` clauses give
  `𝛍 ≥ -1200 ρ C₅ κ₁² q²` at every sign of `𝛍`;
* `AbelianGauge.neg_mul_sq_le_of_goodSetCoeff_pos`: the same for `φ = 𝛍/η`, `φ ≥ -C_W e²`;
* `AbelianGauge.neg_mul_sq_le_of_goodSetCoeff_display`: Step 10 whole, from the display of
  Steps 2, 5, 8 and 9 at the pair of Step 7 and the clauses of l.5366–5370, through
  `pos_of_stepTen_display`: the conclusion `φ_N(m) ≥ -C_W e²` of Proposition 6.2 (a)
  (l.4911–4912) as a REDUCTION to that display and those clauses;
* `AbelianGauge.neg_mul_sq_le_of_goodSet_bounds`: the display itself from the step facts of
  Steps 2, 5, 7, 8 and 9 (l.5361–5365), hence the anchor as a REDUCTION to those facts.

The weight `β_N` is written as in
`mass_add_wilsonEnergy_le_towerCoarseOperator_of_terminalSmallness`,
`β = 𝛍 + 6 ρ / c_b 𝛍² + 4 ρ C₅ d² + 540 ρ C₅ R² q²` with `d = L^{-k_⋆}` and `R = κ₁`.

## References

* QED3_supplement.tex 4c4750b: l.4843, Proposition 6.2 l.4895–4925, proof l.5130–5377.
-/

@[expose] public section

noncomputable section

namespace AbelianGauge

/-- **The last sentences of Step 10 of Proposition 6.2** (QED3_supplement.tex 4c4750b
l.5366–5368): for `ρ, C₅ ≥ 0`, if `β = 𝛍 + 6 ρ / c_b 𝛍² + 4 ρ C₅ d² + 540 ρ C₅ R² q² > 0`, if
`6 ρ c_b⁻¹ |𝛍| ≤ ½` whenever `𝛍 < 0` and if `4 d² ≤ 60 R² q²`, then
`𝛍 ≥ -1200 ρ C₅ R² q²`. For `𝛍 < 0`: `6 ρ/c_b 𝛍² ≤ ½ |𝛍| = -𝛍/2`, so
`0 < β ≤ ½ 𝛍 + 600 ρ C₅ R² q²`. -/
theorem neg_le_of_goodSetCoeff_pos {μ ρ cb C₅ R q d : ℝ} (hρ : 0 ≤ ρ) (hC₅ : 0 ≤ C₅)
    (hμ : μ < 0 → 6 * ρ / cb * |μ| ≤ 1 / 2) (hd : 4 * d ^ 2 ≤ 60 * R ^ 2 * q ^ 2)
    (hβ : 0 < μ + 6 * ρ / cb * μ ^ 2 + 4 * ρ * C₅ * d ^ 2 + 540 * ρ * C₅ * R ^ 2 * q ^ 2) :
    -(1200 * ρ * C₅ * R ^ 2 * q ^ 2) ≤ μ := by
  have hW : 0 ≤ ρ * C₅ * (R ^ 2 * q ^ 2) := mul_nonneg (mul_nonneg hρ hC₅) (by positivity)
  rcases le_or_gt 0 μ with h0 | h0
  · nlinarith
  · have h2 : 6 * ρ / cb * μ ^ 2 ≤ -(μ / 2) := by
      calc 6 * ρ / cb * μ ^ 2 = 6 * ρ / cb * |μ| * |μ| := by
            rw [mul_assoc, abs_mul_abs_self, sq]
        _ ≤ 1 / 2 * |μ| := mul_le_mul_of_nonneg_right (hμ h0) (abs_nonneg _)
        _ = -(μ / 2) := by rw [abs_of_neg h0]; ring
    have h3 : 4 * ρ * C₅ * d ^ 2 ≤ 60 * ρ * C₅ * R ^ 2 * q ^ 2 := by
      calc 4 * ρ * C₅ * d ^ 2 = ρ * C₅ * (4 * d ^ 2) := by ring
        _ ≤ ρ * C₅ * (60 * R ^ 2 * q ^ 2) :=
          mul_le_mul_of_nonneg_left hd (mul_nonneg hρ hC₅)
        _ = 60 * ρ * C₅ * R ^ 2 * q ^ 2 := by ring
    linarith

/-- **The anchor bound from `β_N > 0`** (QED3_supplement.tex 4c4750b l.5366–5368 with
`C_W = 1200 ρ C₅ κ₁²`, l.4843): with `𝛍 = φ η`, `q² = e² η` and `η > 0`, the hypotheses of
`neg_le_of_goodSetCoeff_pos` give `φ ≥ -C_W e²`. -/
theorem neg_mul_sq_le_of_goodSetCoeff_pos {φ η e ρ cb C₅ R q d : ℝ} (hη : 0 < η) (hρ : 0 ≤ ρ)
    (hC₅ : 0 ≤ C₅) (hq : q ^ 2 = e ^ 2 * η) (hμ : φ * η < 0 → 6 * ρ / cb * |φ * η| ≤ 1 / 2)
    (hd : 4 * d ^ 2 ≤ 60 * R ^ 2 * q ^ 2)
    (hβ : 0 < φ * η + 6 * ρ / cb * (φ * η) ^ 2 + 4 * ρ * C₅ * d ^ 2 +
      540 * ρ * C₅ * R ^ 2 * q ^ 2) :
    -(1200 * ρ * C₅ * R ^ 2 * e ^ 2) ≤ φ := by
  have h := neg_le_of_goodSetCoeff_pos hρ hC₅ hμ hd hβ
  rw [hq] at h
  refine le_of_mul_le_mul_right ?_ hη
  calc -(1200 * ρ * C₅ * R ^ 2 * e ^ 2) * η = -(1200 * ρ * C₅ * R ^ 2 * (e ^ 2 * η)) := by ring
    _ ≤ φ * η := h

/-- **Step 10 of Proposition 6.2, the anchor from the display** (QED3_supplement.tex 4c4750b
l.5360–5376; Proposition 6.2 (a), l.4911–4912, as a REDUCTION, NOT the source statement: the
display of Steps 2, 5, 8 and 9 at the pair of Step 7 and the large-`N` clauses are premises).
PREMISES, named first: the display
`c_⋆/2 ≤ 12 ρ c_b⁻¹ L^{-k_⋆} + L^{k_⋆} β_N 𝖤^{A'}[‖ψ‖²; 𝒢] + ¼ (e_⋆^{5/4-12ε} + 3 ϖ μ̄(𝒢ᶜ))`
(`hdisp`, with `Lk = L^{k_⋆}`, `ρcb = ρ c_b⁻¹` and `β_N` of Step 5 at `𝛍 = φ η`); the two
large-`N` clauses `12 ρ c_b⁻¹ L^{-k_⋆} ≤ c_⋆/8`, `(3/4) ϖ μ̄(𝒢ᶜ) ≤ c_⋆/16` (l.5367); the
terminal smallness `c_⋆ ≥ (8/3) e_⋆^{ε/2}`, `e_⋆^{5/4-12.5ε} ≤ 1/8` (l.5366); the clauses
`6 ρ c_b⁻¹ |𝛍| ≤ ½` for `𝛍 < 0` and `4 L^{-2k_⋆} ≤ 60 κ₁² q²` (l.5370); `𝖤^{A'}[‖ψ‖²; 𝒢] ≥ 0`,
`q² = e² η`. CONCLUSION: `φ ≥ -C_W e²`, `C_W = 1200 ρ C₅ κ₁²`. Proof: `pos_of_stepTen_display`
gives `β_N > 0`; then `neg_mul_sq_le_of_goodSetCoeff_pos`. -/
theorem neg_mul_sq_le_of_goodSetCoeff_display {φ η e ρ cb C₅ R q d cs Lk Eψ es ε ϖμ : ℝ}
    (hη : 0 < η) (hρ : 0 ≤ ρ) (hC₅ : 0 ≤ C₅) (hq : q ^ 2 = e ^ 2 * η) (hLk : 0 < Lk)
    (hE : 0 ≤ Eψ) (hes : 0 < es) (hcs : 8 / 3 * es ^ (ε / 2) ≤ cs)
    (he8 : es ^ (5 / 4 - 25 / 2 * ε) ≤ 1 / 8) (h1 : 12 * (ρ / cb) / Lk ≤ cs / 8)
    (h3 : 3 / 4 * ϖμ ≤ cs / 16) (hμ : φ * η < 0 → 6 * ρ / cb * |φ * η| ≤ 1 / 2)
    (hd : 4 * d ^ 2 ≤ 60 * R ^ 2 * q ^ 2)
    (hdisp : cs / 2 ≤ 12 * (ρ / cb) / Lk +
      Lk * (φ * η + 6 * ρ / cb * (φ * η) ^ 2 + 4 * ρ * C₅ * d ^ 2 +
        540 * ρ * C₅ * R ^ 2 * q ^ 2) * Eψ + 1 / 4 * (es ^ (5 / 4 - 12 * ε) + 3 * ϖμ)) :
    -(1200 * ρ * C₅ * R ^ 2 * e ^ 2) ≤ φ :=
  neg_mul_sq_le_of_goodSetCoeff_pos hη hρ hC₅ hq hμ hd
    (pos_of_stepTen_display hLk hE hes hcs he8 h1 h3 hdisp).2

/-- **Steps 2, 5, 7, 8 and 9 of Proposition 6.2 give the display of Step 10, hence the anchor**
(QED3_supplement.tex 4c4750b l.5361–5365: "Steps 2 (with `𝓑 = 𝒢`), 5, 8 and 9 give" the display;
then l.5366–5376; Proposition 6.2 (a), l.4911–4912, as a REDUCTION, NOT the source statement).
PREMISES, named first, the step facts at the pair `(θ, A)` of Step 7 in normalised form: Step 8,
`c_⋆/2 ≤ c(A')` and `𝖤^{A'}‖Φ‖² ≤ 2` (`h8`, `hΦ`); Step 2 at `𝓑 = 𝒢`,
`c(A') ≤ L^{k_⋆} X + ¼ 𝖯^{A'}(𝒢ᶜ)` with `X = 𝖤^{A'}[𝛍 ‖ψ‖² + W; 𝒢]` (`h2`); Step 5 integrated
over `𝒢`, `X ≤ 6 ρ c_b⁻¹ L^{-2k_⋆} 𝖤^{A'}‖Φ‖² + β_N 𝖤^{A'}[‖ψ‖²; 𝒢]` (`h5`); Step 9,
`𝖯^{A'}(𝒢ᶜ) ≤ e_⋆^{5/4-12ε} + 3 𝖯^{0,A'}(𝒢ᶜ)` (`h9`); Step 7, `𝖯^{0,A'}(𝒢ᶜ) ≤ ϖ μ̄(𝒢ᶜ)`
(`h7`); and the clauses of `neg_mul_sq_le_of_goodSetCoeff_display` at `d = L^{-k_⋆}`, with
`ρ c_b⁻¹ ≥ 0`. CONCLUSION: `φ ≥ -C_W e²`, `C_W = 1200 ρ C₅ κ₁²`. Proof: the display follows as
`L^{k_⋆} · 6 ρ c_b⁻¹ L^{-2k_⋆} 𝖤‖Φ‖² ≤ 12 ρ c_b⁻¹ L^{-k_⋆}`; then
`neg_mul_sq_le_of_goodSetCoeff_display`. -/
theorem neg_mul_sq_le_of_goodSet_bounds
    {φ η e ρ cb C₅ R q cs Lk Eψ es ε ϖμ c X Φ2 Pc P0c : ℝ}
    (hη : 0 < η) (hρ : 0 ≤ ρ) (hC₅ : 0 ≤ C₅) (hq : q ^ 2 = e ^ 2 * η) (hLk : 0 < Lk)
    (hE : 0 ≤ Eψ) (hes : 0 < es) (hcs : 8 / 3 * es ^ (ε / 2) ≤ cs)
    (he8 : es ^ (5 / 4 - 25 / 2 * ε) ≤ 1 / 8) (h1 : 12 * (ρ / cb) / Lk ≤ cs / 8)
    (h3 : 3 / 4 * ϖμ ≤ cs / 16) (hμ : φ * η < 0 → 6 * ρ / cb * |φ * η| ≤ 1 / 2)
    (hd : 4 * Lk⁻¹ ^ 2 ≤ 60 * R ^ 2 * q ^ 2) (hcb : 0 ≤ ρ / cb)
    (h8 : cs / 2 ≤ c) (hΦ : Φ2 ≤ 2) (h2 : c ≤ Lk * X + 1 / 4 * Pc)
    (h5 : X ≤ 6 * ρ / cb * (Lk⁻¹ ^ 2 * Φ2) +
      (φ * η + 6 * ρ / cb * (φ * η) ^ 2 + 4 * ρ * C₅ * Lk⁻¹ ^ 2 +
        540 * ρ * C₅ * R ^ 2 * q ^ 2) * Eψ)
    (h9 : Pc ≤ es ^ (5 / 4 - 12 * ε) + 3 * P0c) (h7 : P0c ≤ ϖμ) :
    -(1200 * ρ * C₅ * R ^ 2 * e ^ 2) ≤ φ := by
  have hA : Lk * (6 * ρ / cb * (Lk⁻¹ ^ 2 * Φ2)) ≤ 12 * (ρ / cb) / Lk := by
    have hinv : Lk * Lk⁻¹ = 1 := mul_inv_cancel₀ hLk.ne'
    have h6 : 6 * (ρ / cb) * Φ2 ≤ 12 * (ρ / cb) := by
      nlinarith [mul_le_mul_of_nonneg_left hΦ hcb]
    calc Lk * (6 * ρ / cb * (Lk⁻¹ ^ 2 * Φ2)) = Lk * Lk⁻¹ * (6 * (ρ / cb) * Φ2 * Lk⁻¹) := by ring
      _ = 6 * (ρ / cb) * Φ2 * Lk⁻¹ := by rw [hinv, one_mul]
      _ ≤ 12 * (ρ / cb) * Lk⁻¹ := mul_le_mul_of_nonneg_right h6 (inv_nonneg.2 hLk.le)
      _ = 12 * (ρ / cb) / Lk := (div_eq_mul_inv _ _).symm
  have hX := mul_le_mul_of_nonneg_left h5 hLk.le
  refine neg_mul_sq_le_of_goodSetCoeff_display hη hρ hC₅ hq hLk hE hes hcs he8 h1 h3 hμ hd ?_
  linarith

end AbelianGauge

/-! ### Witnesses -/

/-- `neg_le_of_goodSetCoeff_pos` at a negative mass: `𝛍 = -1/10`, `ρ = 1/2`, `c_b = 1`,
`C₅ = 1`, `R = 1`, `q = 1/2`, `d = 1/4`, with `β = -1/10 + 3/100 + 1/8 + 135/2 > 0`. -/
example : -(1200 * (1 / 2) * 1 * 1 ^ 2 * (1 / 2) ^ 2 : ℝ) ≤ -1 / 10 :=
  AbelianGauge.neg_le_of_goodSetCoeff_pos (cb := 1) (d := 1 / 4) (by norm_num) (by norm_num)
    (fun _ ↦ by rw [abs_of_neg (by norm_num : (-1 / 10 : ℝ) < 0)]; norm_num) (by norm_num)
    (by norm_num)

/-- `neg_mul_sq_le_of_goodSetCoeff_pos` at `φ = -1`, `η = 1/10`, `e = 2`, `q² = e² η = 2/5`. -/
example : -(1200 * (1 / 2) * 1 * 1 ^ 2 * 2 ^ 2 : ℝ) ≤ -1 :=
  AbelianGauge.neg_mul_sq_le_of_goodSetCoeff_pos (η := 1 / 10) (cb := 1)
    (q := Real.sqrt (2 / 5)) (d := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
    (by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 5)]; norm_num)
    (fun _ ↦ by rw [abs_of_neg (by norm_num : (-1 * (1 / 10) : ℝ) < 0)]; norm_num)
    (by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 5)]; norm_num)
    (by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 5)]; norm_num)

/-- `neg_mul_sq_le_of_goodSet_bounds` (hence the hypotheses of
`neg_mul_sq_le_of_goodSetCoeff_display`, discharged inside it) at a negative mass: `φ = -1`,
`η = 1/10`, `e = 2`, `ρ = 1/2`, `c_b = 1`, `L^{k_⋆} = 100`, `e_⋆ = 1/8`, `ε = 0`, `c_⋆ = 3`,
`c(A') = 3/2`, `X = 3/200`, `𝖤^{A'}[‖ψ‖²; 𝒢] = 1`. -/
example : -(1200 * (1 / 2) * 1 * 1 ^ 2 * 2 ^ 2 : ℝ) ≤ -1 :=
  AbelianGauge.neg_mul_sq_le_of_goodSet_bounds (η := 1 / 10) (cb := 1) (q := Real.sqrt (2 / 5))
    (cs := 3) (Lk := 100) (Eψ := 1) (es := 1 / 8) (ε := 0) (ϖμ := 0) (c := 3 / 2)
    (X := 3 / 200) (Φ2 := 0) (Pc := 0) (P0c := 0) (by norm_num) (by norm_num) (by norm_num)
    (by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 5)]; norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [zero_div, Real.rpow_zero]; norm_num)
    (by
      rw [mul_zero, sub_zero]
      exact (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
        (by norm_num : (1 : ℝ) ≤ 5 / 4)).trans_eq (Real.rpow_one _))
    (by norm_num) (by norm_num)
    (fun _ ↦ by rw [abs_of_neg (by norm_num : (-1 * (1 / 10) : ℝ) < 0)]; norm_num)
    (by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 5)]; norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 5)]; norm_num)
    (by positivity) le_rfl

/-! ### Axiom guards -/

/-- info: 'AbelianGauge.neg_le_of_goodSetCoeff_pos' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.neg_le_of_goodSetCoeff_pos

/-- info: 'AbelianGauge.neg_mul_sq_le_of_goodSetCoeff_pos' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.neg_mul_sq_le_of_goodSetCoeff_pos

/-- info: 'AbelianGauge.neg_mul_sq_le_of_goodSetCoeff_display' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.neg_mul_sq_le_of_goodSetCoeff_display

/-- info: 'AbelianGauge.neg_mul_sq_le_of_goodSet_bounds' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.neg_mul_sq_le_of_goodSet_bounds
