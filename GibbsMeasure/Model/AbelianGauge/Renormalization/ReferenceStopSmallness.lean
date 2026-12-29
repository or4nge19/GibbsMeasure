/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The smallness conditions of the response at the stop, below one charge ceiling

QED3.tex 31a47c5 prop:interacting-positive-threshold (l.19458–19470), proof l.19499–19527: at the
stop scales of eq:interacting-threshold-scales (l.19483–19494) "all three summands of `B_0` tend
to zero: their rates are `4ε`, `2ε`, and the quadratic decay `e^{-r_*} ≤ e^{-v_*²}`", the complex
mass condition has rate `2ε`, and `p₀ v_*^{p₀-1} ≥ 28` holds on a half-line. This file states
these four response conditions at the data level: one ceiling `ē` on the stop charge
`e_* = e^{-v_*}`, chosen from the construction constants and the probe constants only, below
which the conditions hold for every stop datum with the scale facts the stop delivers.

* `exists_chargeCeiling_stopSmallness_reference`: the four conditions below one ceiling.
* `exists_chargeCeiling_stopSmallness_reference_witness`: the same at a displayed stop datum.

## References

* QED3.tex 31a47c5: l.18085, l.18190–18191, l.19069, l.19458–19527.
-/

@[expose] public section

noncomputable section

namespace AbelianGauge

/-- WEAKER THAN THE PRINT, said first: a statement at the data level; the facts of the stop
scales are hypotheses on the datum - the mass `μ_m > L⁻³` (the print's `μ_- = L⁻³`), the mesh
`a_* ∈ {h/L, h/L²}` (eq:rgfl-reference-stop) and `r_* ≥ v_*` (from `r_* ≥ v_*^{r_loc}`,
eq:interacting-threshold-scales); four response conditions only; the ceiling is on the stop
charge `e_* = e^{-v_*}` (the print's `e ≤ e_♯` gives it through `e_* ≤ e √h`); `ε ≤ 1/4`;
`C_d`, the count constant `c₀`, `D_β` and `M` nonnegative binders.
**The smallness conditions of the response at the stop, below one charge ceiling** (QED3.tex
31a47c5 prop:interacting-positive-threshold l.19458–19470, proof l.19499–19527; the conditions
`B_0 ≤ 1/4` and `2 g_1 C_K' e_*^{2ε} ≤ 1/2` of eq:interacting-one-cell-conditions l.18190–18191,
eq:interacting-small-complex-mass l.18085, `p₀ v_*^{p₀-1} ≥ 28` l.19069): for `L > 1`,
`0 < ε ≤ 1/4`, every `𝒮`, `C_d ≥ 0`, `c₀ ≥ 0`, `C_β`, `D_β ≥ 0`, `h > 0`, `M ≥ 0` and `p₀ ≥ 2`,
there is ONE ceiling `ē > 0` such that for every `v` with `e^{-v} ≤ ē`, every mass `μ_m > L⁻³`,
every mesh `a ∈ {h/L, h/L²}` and every `r ≥ v`, with `e_* = e^{-v}`,
`p_β = (D_β/a + 2M + 4)³`, `g_1 = (1 - L⁻¹)⁻¹ + 4/μ_m` and
`C_fr = 2592 C_d c₀ C_β² (M² D_β³ L⁴/h² + 8 M⁵ h)`:
`C_fr e_*^{4ε} + 16 e⁶ C_d M³ c₀ p_β e^{-r} + 16 g_1 (1328 𝒮²) p_β e_*^{2ε} ≤ 1/4`,
`2 g_1 (1328 𝒮²) e_*^{2ε} ≤ 1/2`, `48 e_*^{2ε} ≤ μ_m` and `28 ≤ p₀ v^{p₀-1}`.
BINDER ORDER: the constants; `ē`; `v`; `μ_m`; `a`; `r`. The ceiling reads no stop datum. Proof:
`p_β ≤ p_β^+ = (D_β L²/h + 2M + 4)³`, `g_1 ≤ (1 - L⁻¹)⁻¹ + 4 L³`, and `e_*^{4ε}`, `e^{-r} ≤ e_*` are
at most `e_*^{2ε}` for `e_* ≤ 1`; the ceiling is `min (e^{-28}) (δ^{1/(2ε)})`. -/
theorem exists_chargeCeiling_stopSmallness_reference {L : ℕ} (hL : 1 < L) {ε : ℝ}
    (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) (𝒮 Cd c₀ Cβ Dβ h M : ℝ) (hCd : 0 ≤ Cd) (hc₀ : 0 ≤ c₀)
    (hDβ : 0 ≤ Dβ) (hh : 0 < h) (hM : 0 ≤ M) {p₀ : ℕ} (hp₀ : 2 ≤ p₀) :
    ∃ ē : ℝ, 0 < ē ∧ ∀ v : ℝ, Real.exp (-v) ≤ ē → ∀ μm : ℝ, (L : ℝ)⁻¹ ^ 3 < μm →
      ∀ a : ℝ, (a = h / L ∨ a = h / L ^ 2) → ∀ r : ℝ, v ≤ r →
      2592 * Cd * c₀ * Cβ ^ 2 * (M ^ 2 * Dβ ^ 3 * ((L : ℝ) ^ 4 / h ^ 2) + 8 * M ^ 5 * h) *
          Real.exp (-v) ^ (4 * ε) +
        16 * Real.exp 6 * Cd * M ^ 3 * c₀ * (Dβ / a + 2 * M + 4) ^ 3 * Real.exp (-r) +
        16 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * (Dβ / a + 2 * M + 4) ^ 3 *
          Real.exp (-v) ^ (2 * ε) ≤ 1 / 4 ∧
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * Real.exp (-v) ^ (2 * ε) ≤ 1 / 2 ∧
      48 * Real.exp (-v) ^ (2 * ε) ≤ μm ∧ (28 : ℝ) ≤ p₀ * v ^ (p₀ - 1) := by
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := one_pos.trans hL1
  have hG1 : 0 < (1 - (L : ℝ)⁻¹)⁻¹ := inv_pos.2 (sub_pos.2 (inv_lt_one_of_one_lt₀ hL1))
  have hS : 0 ≤ 1328 * 𝒮 ^ 2 := mul_nonneg (by norm_num) (sq_nonneg 𝒮)
  have hbase : 0 ≤ Dβ * (L : ℝ) ^ 2 / h + 2 * M + 4 :=
    add_nonneg (add_nonneg (div_nonneg (mul_nonneg hDβ (sq_nonneg _)) hh.le)
      (mul_nonneg zero_le_two hM)) zero_le_four
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = (Dβ * (L : ℝ) ^ 2 / h + 2 * M + 4) ^ 3 := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by
    rw [hP]
    exact pow_nonneg hbase 3
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = (1 - (L : ℝ)⁻¹)⁻¹ + 4 * (L : ℝ) ^ 3 := ⟨_, rfl⟩
  have hG0 : 0 ≤ G := by
    rw [hG]
    exact add_nonneg hG1.le (mul_nonneg zero_le_four (pow_nonneg hL0.le 3))
  obtain ⟨A, hA⟩ : ∃ A : ℝ,
      A = 2592 * Cd * c₀ * Cβ ^ 2 * (M ^ 2 * Dβ ^ 3 * ((L : ℝ) ^ 4 / h ^ 2) + 8 * M ^ 5 * h) :=
    ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by
    rw [hA]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCd) hc₀)
      (sq_nonneg Cβ)) (add_nonneg (mul_nonneg (mul_nonneg (sq_nonneg M) (pow_nonneg hDβ 3))
        (div_nonneg (pow_nonneg hL0.le 4) (sq_nonneg h)))
          (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hM 5)) hh.le))
  have hB₀ : 0 ≤ 16 * Real.exp 6 * Cd * M ^ 3 * c₀ :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos 6).le) hCd)
      (pow_nonneg hM 3)) hc₀
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 16 * Real.exp 6 * Cd * M ^ 3 * c₀ * P := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by
    rw [hB]
    exact mul_nonneg hB₀ hP0
  have hC0 : 0 ≤ 16 * G * (1328 * 𝒮 ^ 2) * P :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hG0) hS) hP0
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = A + B + 16 * G * (1328 * 𝒮 ^ 2) * P := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    rw [hK]
    exact add_nonneg (add_nonneg hA0 hB0) hC0
  have hK20 : 0 ≤ 2 * G * (1328 * 𝒮 ^ 2) := mul_nonneg (mul_nonneg zero_le_two hG0) hS
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = min (1 / (4 * K + 1))
      (min (1 / (4 * (2 * G * (1328 * 𝒮 ^ 2)) + 1)) ((L : ℝ)⁻¹ ^ 3 / 48)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by
    rw [hδ]
    exact lt_min (one_div_pos.2 (by linarith)) (lt_min (one_div_pos.2 (by linarith))
      (div_pos (pow_pos (inv_pos.2 hL0) 3) (by norm_num)))
  have hδ1 : δ ≤ 1 / (4 * K + 1) := by
    rw [hδ]
    exact min_le_left _ _
  have hδ2 : δ ≤ 1 / (4 * (2 * G * (1328 * 𝒮 ^ 2)) + 1) := by
    rw [hδ]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hδ3 : δ ≤ (L : ℝ)⁻¹ ^ 3 / 48 := by
    rw [hδ]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have h2ε : (0 : ℝ) < 2 * ε := mul_pos two_pos hε
  refine ⟨min (Real.exp (-28)) (δ ^ (1 / (2 * ε))),
    lt_min (Real.exp_pos _) (Real.rpow_pos_of_pos hδ0 _), ?_⟩
  intro v hv μm hμ a ha r hr
  have hq0 : 0 < Real.exp (-v) := Real.exp_pos _
  have hq28 : Real.exp (-v) ≤ Real.exp (-28) := hv.trans (min_le_left _ _)
  have hv28 : (28 : ℝ) ≤ v := by
    have h28 := Real.exp_le_exp.1 hq28
    linarith
  have hq1 : Real.exp (-v) ≤ 1 :=
    hq28.trans ((Real.exp_le_exp.2 (by norm_num : (-28 : ℝ) ≤ 0)).trans_eq Real.exp_zero)
  have hx : Real.exp (-v) ^ (2 * ε) ≤ δ := by
    have h1 := Real.rpow_le_rpow hq0.le (hv.trans (min_le_right _ _)) h2ε.le
    rwa [← Real.rpow_mul hδ0.le, one_div_mul_cancel h2ε.ne', Real.rpow_one] at h1
  have hx0 : 0 ≤ Real.exp (-v) ^ (2 * ε) := Real.rpow_nonneg hq0.le _
  have h4 : Real.exp (-v) ^ (4 * ε) ≤ Real.exp (-v) ^ (2 * ε) :=
    Real.rpow_le_rpow_of_exponent_ge hq0 hq1 (by linarith)
  have hr' : Real.exp (-r) ≤ Real.exp (-v) ^ (2 * ε) := by
    have h1 : Real.exp (-v) ^ (1 : ℝ) ≤ Real.exp (-v) ^ (2 * ε) :=
      Real.rpow_le_rpow_of_exponent_ge hq0 hq1 (by linarith)
    rw [Real.rpow_one] at h1
    exact (Real.exp_le_exp.2 (neg_le_neg hr)).trans h1
  have haL : h / (L : ℝ) ^ 2 ≤ a := by
    rcases ha with ha | ha
    · rw [ha]
      exact div_le_div_of_nonneg_left hh.le hL0 (le_self_pow₀ hL1.le two_ne_zero)
    · rw [ha]
  have ha0 : 0 < a := (div_pos hh (pow_pos hL0 2)).trans_le haL
  have hDa : Dβ / a ≤ Dβ * (L : ℝ) ^ 2 / h :=
    calc Dβ / a ≤ Dβ / (h / (L : ℝ) ^ 2) :=
          div_le_div_of_nonneg_left hDβ (div_pos hh (pow_pos hL0 2)) haL
      _ = Dβ * (L : ℝ) ^ 2 / h := by rw [div_div_eq_mul_div]
  have hpβ0 : 0 ≤ Dβ / a + 2 * M + 4 :=
    add_nonneg (add_nonneg (div_nonneg hDβ ha0.le) (mul_nonneg zero_le_two hM)) zero_le_four
  have hpβ : (Dβ / a + 2 * M + 4) ^ 3 ≤ P := by
    rw [hP]
    exact pow_le_pow_left₀ hpβ0 (by linarith) 3
  have hpβ0' : 0 ≤ (Dβ / a + 2 * M + 4) ^ 3 := pow_nonneg hpβ0 3
  have hμ0 : 0 < μm := (pow_pos (inv_pos.2 hL0) 3).trans hμ
  have hg : (1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm ≤ G := by
    rw [hG]
    have h1 : 4 / μm ≤ 4 / (L : ℝ)⁻¹ ^ 3 :=
      div_le_div_of_nonneg_left zero_le_four (pow_pos (inv_pos.2 hL0) 3) hμ.le
    rw [inv_pow, div_inv_eq_mul] at h1
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have t1 : 2592 * Cd * c₀ * Cβ ^ 2 * (M ^ 2 * Dβ ^ 3 * ((L : ℝ) ^ 4 / h ^ 2) + 8 * M ^ 5 * h) *
        Real.exp (-v) ^ (4 * ε) ≤ A * δ := by
      rw [← hA]
      exact mul_le_mul_of_nonneg_left (h4.trans hx) hA0
    have t2 : 16 * Real.exp 6 * Cd * M ^ 3 * c₀ * (Dβ / a + 2 * M + 4) ^ 3 * Real.exp (-r) ≤
        B * δ := by
      rw [hB]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hpβ hB₀) (hr'.trans hx) (Real.exp_pos _).le
        (mul_nonneg hB₀ hP0)
    have t3 : 16 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * (Dβ / a + 2 * M + 4) ^ 3 *
        Real.exp (-v) ^ (2 * ε) ≤ 16 * G * (1328 * 𝒮 ^ 2) * P * δ :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hg (by norm_num)) hS) hpβ hpβ0'
        (mul_nonneg (mul_nonneg (by norm_num) hG0) hS)) hx hx0 hC0
    have hKδ : K * δ ≤ 1 / 4 := by
      have h1 : K * δ ≤ K * (1 / (4 * K + 1)) := mul_le_mul_of_nonneg_left hδ1 hK0
      have h2 : K * (1 / (4 * K + 1)) ≤ 1 / 4 := by
        rw [mul_one_div, div_le_iff₀ (by linarith)]
        linarith
      exact h1.trans h2
    calc _ ≤ A * δ + B * δ + 16 * G * (1328 * 𝒮 ^ 2) * P * δ :=
          add_le_add (add_le_add t1 t2) t3
      _ = K * δ := by
          rw [hK]
          ring
      _ ≤ 1 / 4 := hKδ
  · calc 2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * Real.exp (-v) ^ (2 * ε)
        ≤ 2 * G * (1328 * 𝒮 ^ 2) * δ :=
          mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg zero_le_two) hS)
            hx hx0 hK20
      _ ≤ 2 * G * (1328 * 𝒮 ^ 2) * (1 / (4 * (2 * G * (1328 * 𝒮 ^ 2)) + 1)) :=
          mul_le_mul_of_nonneg_left hδ2 hK20
      _ ≤ 1 / 2 := by
          rw [mul_one_div, div_le_iff₀ (by linarith)]
          linarith
  · calc 48 * Real.exp (-v) ^ (2 * ε) ≤ 48 * δ := mul_le_mul_of_nonneg_left hx (by norm_num)
      _ ≤ 48 * ((L : ℝ)⁻¹ ^ 3 / 48) := mul_le_mul_of_nonneg_left hδ3 (by norm_num)
      _ = (L : ℝ)⁻¹ ^ 3 := by ring
      _ ≤ μm := hμ.le
  · have hv0 : (0 : ℝ) < v := by linarith
    have hp1 : (1 : ℝ) ≤ p₀ := by exact_mod_cast (show 1 ≤ p₀ by omega)
    calc (28 : ℝ) ≤ v := hv28
      _ ≤ v ^ (p₀ - 1) := le_self_pow₀ (by linarith) (by omega)
      _ ≤ p₀ * v ^ (p₀ - 1) := le_mul_of_one_le_left (pow_pos hv0 _).le hp1

/-- **Witness of `exists_chargeCeiling_stopSmallness_reference` at a displayed stop datum**
(QED3.tex 31a47c5 l.19458–19527): for every admissible choice of the constants, the ceiling `ē`
of the statement and the datum `v = -log ē` (so `e^{-v} = ē`), `μ_m = 1 > L⁻³`, `a = h/L` and
`r = v` meet its hypotheses together, and the four conditions hold there. SAID FIRST, what it
does not show: any value of the constants of the frame; it exhibits that the hypotheses on the
stop datum hold jointly. -/
theorem exists_chargeCeiling_stopSmallness_reference_witness {L : ℕ} (hL : 1 < L) {ε : ℝ}
    (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) (𝒮 Cd c₀ Cβ Dβ h M : ℝ) (hCd : 0 ≤ Cd) (hc₀ : 0 ≤ c₀)
    (hDβ : 0 ≤ Dβ) (hh : 0 < h) (hM : 0 ≤ M) {p₀ : ℕ} (hp₀ : 2 ≤ p₀) :
    ∃ ē : ℝ, 0 < ē ∧ Real.exp (-(-Real.log ē)) = ē ∧ (L : ℝ)⁻¹ ^ 3 < 1 ∧
      2592 * Cd * c₀ * Cβ ^ 2 * (M ^ 2 * Dβ ^ 3 * ((L : ℝ) ^ 4 / h ^ 2) + 8 * M ^ 5 * h) *
          Real.exp (-(-Real.log ē)) ^ (4 * ε) +
        16 * Real.exp 6 * Cd * M ^ 3 * c₀ * (Dβ / (h / L) + 2 * M + 4) ^ 3 *
          Real.exp (-(-Real.log ē)) +
        16 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / 1) * (1328 * 𝒮 ^ 2) * (Dβ / (h / L) + 2 * M + 4) ^ 3 *
          Real.exp (-(-Real.log ē)) ^ (2 * ε) ≤ 1 / 4 ∧
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / 1) * (1328 * 𝒮 ^ 2) * Real.exp (-(-Real.log ē)) ^ (2 * ε) ≤
        1 / 2 ∧
      48 * Real.exp (-(-Real.log ē)) ^ (2 * ε) ≤ 1 ∧
      (28 : ℝ) ≤ p₀ * (-Real.log ē) ^ (p₀ - 1) := by
  obtain ⟨ē, hē, H⟩ := exists_chargeCeiling_stopSmallness_reference hL hε hε4 𝒮 Cd c₀ Cβ Dβ h M
    hCd hc₀ hDβ hh hM hp₀
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  have he : Real.exp (-(-Real.log ē)) = ē := by
    rw [neg_neg, Real.exp_log hē]
  have hL3 : (L : ℝ)⁻¹ ^ 3 < 1 :=
    pow_lt_one₀ (inv_nonneg.2 (by positivity)) (inv_lt_one_of_one_lt₀ hL1) (by norm_num)
  exact ⟨ē, hē, he, hL3, H (-Real.log ē) he.le 1 hL3 (h / L) (Or.inl rfl) (-Real.log ē) le_rfl⟩

end AbelianGauge
