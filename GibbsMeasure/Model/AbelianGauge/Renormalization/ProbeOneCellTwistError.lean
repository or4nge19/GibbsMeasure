/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellTwistSuppression
public import GibbsMeasure.Model.AbelianGauge.TerminalLogarithm

/-!
# The one-cell interacting error at the compiled width

WEAKER THAN THE PRINT, first. Of the four conditions of prop:interacting-one-cell (QED3.tex
31a47c5 l.18190–18193) the bound below replaces two: the third, `τ_s := c_τ ℓ_* ≥ 1`, by
`c ℓ_* ≥ 1` at the compiled width `c ℓ_*` of the carrier's strip `|Im θ_μ| ≤ c ℓ_*` (with
`146 (c + ε) 𝒮 ≤ 1/2`); the fourth, `52 B_1 e^{-τ_s} ≤ e_*^{1/4-9ε}`, by
`50 B_1 e^{-(c + ε) ℓ_*} ≤ e_*^{1/4-9ε}`, which is the print's form (with `50` for `52`) when
`c + ε = c_τ` and a stronger condition when `c + ε < c_τ`. The constant of the bound is
`e + 3/2`, where the print has `3` (l.18214). `C^F ≥ 1` and `0 < γ^F ≤ 1` are existential (the
block torus operator) and `𝒮 = C^F (24/γ^F)³` (l.17440) is taken at those, not at the
calibrated `C^F` of l.17382–17384. The normalized logarithm identity (l.18396–18401) is a
HYPOTHESIS on functions `G`, `𝔓`, `g^θ`, `f` of the mark `t` (the print's `𝒢`, `∑_X 𝔓_*`,
`g_D^θ`, `f_int`), and so is the factor bound `|f - 1| ≤ e_*^{1/4-9ε}/2`
(eq:interacting-factor-bound l.18089–18091); the values of `g^θ` and `g^0` at the mark are the
compiled coarse series at an insertion `c` on the curve `e^{T c}`, `T ∈ [0, 1]`.

* `AbelianGauge.termStop_insertion_mul_le_one`: the second stop inequality (l.14835–14836)
  `4(2C_0 + c_κ + 5c_fl + 6) ℓ^3 ≤ e^{-ε}` and an insertion size `0 ≤ a ≤ e^{2ε}` give
  `a ℓ ≤ 1`.
* `AffineSignedPerm.exists_norm_oneCellError_le_of_strip`: the bound of
  eq:interacting-one-cell-error (l.18213–18215) at the compiled width, with `e + 3/2` for `3`,
  from the twist suppression `exists_norm_tsum_trace_log_twistCoarseOperatorC_sub_le_of_strip`
  and the logarithm split `AbelianGauge.TerminalLog.norm_log_terminalRatio_sub_le`.

## References

* QED3.tex 31a47c5: l.14835–14837, l.17382–17384, l.17440, l.18083, l.18089–18091,
  l.18180–18193, l.18210–18215, l.18375–18408.
-/

@[expose] public section

noncomputable section

open Matrix Finset ChamberDirac
open scoped NNReal

namespace AbelianGauge

/-- **The insertion size times the side is at most one, from the second stop inequality**
(QED3.tex 31a47c5 l.14835–14836, `4(2C_0 + c_κ + 5c_fl + 6) ℓ_*^3 ≤ e_*^{-ε}`): for `0 < e ≤ 1`,
`ε ≥ 0`, `C_0, c_κ, c_fl ≥ 0`, `ℓ ≥ 0` and `0 ≤ a ≤ e^{2ε}` (an insertion of size at most
`e_*^{2ε}`, the size in `B_1` and in the first condition of prop:interacting-one-cell,
l.18180, l.18190), `a ℓ ≤ 1`: indeed `24 ℓ³ ≤ e^{-ε}` and `(a ℓ)³ ≤ e^{5ε}/24 ≤ 1`. -/
theorem termStop_insertion_mul_le_one {e ε C₀ cκ cfl ℓ a : ℝ} (he0 : 0 < e) (he1 : e ≤ 1)
    (hε0 : 0 ≤ ε) (hC₀ : 0 ≤ C₀) (hcκ0 : 0 ≤ cκ) (hcfl : 0 ≤ cfl) (hℓ : 0 ≤ ℓ)
    (hs₂ : 4 * (2 * C₀ + cκ + 5 * cfl + 6) * ℓ ^ 3 ≤ e ^ (-ε)) (ha0 : 0 ≤ a)
    (ha : a ≤ e ^ (2 * ε)) : a * ℓ ≤ 1 := by
  have h24 : 24 * ℓ ^ 3 ≤ e ^ (-ε) :=
    (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hℓ 3)).trans hs₂
  have h1 : a ^ 3 ≤ (e ^ (2 * ε)) ^ 3 := pow_le_pow_left₀ ha0 ha 3
  have h2 : (e ^ (2 * ε)) ^ 3 * e ^ (-ε) = e ^ (5 * ε) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul he0.le, ← Real.rpow_add he0]
    congr 1
    push_cast
    ring
  have h3 : e ^ (5 * ε) ≤ 1 := Real.rpow_le_one he0.le he1 (by linarith)
  have h4 : 0 ≤ (e ^ (2 * ε)) ^ 3 := pow_nonneg (Real.rpow_nonneg he0.le _) 3
  have hcube : (a * ℓ) ^ 3 ≤ 1 :=
    calc (a * ℓ) ^ 3 = a ^ 3 * ℓ ^ 3 := mul_pow a ℓ 3
      _ ≤ (e ^ (2 * ε)) ^ 3 * (e ^ (-ε) / 24) :=
          mul_le_mul h1 (by linarith) (pow_nonneg hℓ 3) h4
      _ = e ^ (5 * ε) / 24 := by rw [← h2]; ring
      _ ≤ 1 := by linarith
  exact (pow_le_one_iff_of_nonneg (mul_nonneg ha0 hℓ) (by norm_num)).1 hcube

end AbelianGauge

namespace AffineSignedPerm

open CubicalCell LatticeGauge AbelianGauge

open scoped Matrix.Norms.L2Operator in
/-- WEAKER THAN THE PRINT, first. Of the four conditions of l.18190–18193 it replaces two: the
third, `τ_s := c_τ ℓ_* ≥ 1`, by `c ℓ_* ≥ 1` (the compiled width: the strip `|Im θ_μ| ≤ c ℓ_*`,
`ℓ_* = J`, with `146 (c + ε) 𝒮 ≤ 1/2`); the fourth, `52 B_1 e^{-τ_s} ≤ e_*^{1/4-9ε}`, by
`50 B_1 e^{-(c + ε) ℓ_*} ≤ e_*^{1/4-9ε}` with `B_1 = 16 g_1 C_K' p x`, `C_K' = 1328 𝒮²` (the
print's form with `50` for `52` when `c + ε = c_τ`, stronger when `c + ε < c_τ`). The constant
is `e + 3/2`, not the print's `3`. `C^F`, `γ^F` are existential and `𝒮 = C^F (24/γ^F)³` is
taken at those. The normalized logarithm identity (l.18396–18407) is a HYPOTHESIS
(`exp G = exp 𝔓 · f(t)/f(0) · exp g^θ` on the disc `|t| < r`, with `G`, `𝔓`, `g^θ` vanishing
at `0`), the factor bound `|f - 1| ≤ e_*^{1/4-9ε}/2` (l.18089–18091) is a HYPOTHESIS, and
`g^θ(t)`, `g^0(t)` are the compiled coarse series at real twists `θ`, `θ'` (the print's
`θ' = 0`) at the insertion `c` on the curve `e^{T c}`. The letter `ε'` is the print's `ε`;
`ε` is the charge of the insertion. **The one-cell interacting error at the compiled width**
(prop:interacting-one-cell, eq:interacting-one-cell-error l.18213–18215; its proof
l.18375–18408): with `ε J ≤ 1` from the second stop inequality (l.14835–14836,
`AbelianGauge.termStop_insertion_mul_le_one`, at the insertion size `x ≤ e_*^{2ε}`) and the
third (`e_*^{1/4-9ε} ≤ 1/8`, l.14837, l.18083),
`|G(t) - (𝔓(t) + g^0(t))| ≤ (e + 3/2) e_*^{1/4-9ε}`. -/
theorem exists_norm_oneCellError_le_of_strip {s : Type*} [DecidableEq s] [Fintype s]
    {γ : Fin 3 → Matrix s s ℂ} {w : Fin 4 → ℝ} {ρ : ℝ}
    (hγ : ∀ ν, (γ ν).IsHermitian)
    (hγγ : ∀ ν ξ, γ ν * γ ξ + γ ξ * γ ν = if ν = ξ then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (hs : Fintype.card s ≤ 4) {bl : ℝ} (hbl : 0 < bl) :
    ∃ CF ≥ 1, ∃ γF > 0, γF ≤ 1 ∧ 1 ≤ responseScaleConst CF γF ∧
      ∀ {L k J : ℕ} [NeZero L] [NeZero J] (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * J))),
      (∀ ν, p (Pi.single ν 1) = Pi.single ν 1) → Odd L →
      ∀ {b μ h h' cs ε : ℝ}, bl ≤ b → b ≤ 1 → 0 < μ → μ ≤ 1 → 0 ≤ h → 0 ≤ h' →
      (∀ (r : SignedPerm (Fin 3)) (α : s),
        ∑ α', ‖bondHopping γ w ρ r (Fin.last 3) α α'‖ ≤ h) →
      (∀ (r : SignedPerm (Fin 3)) (α : s),
        ∑ α', ‖bondHopping (fun ν ↦ -(γ ν)ᵀ) w ρ r (Fin.last 3) α α'‖ ≤ h') →
      0 < cs → cs ≤ 1 / 8 → cs * (2 * √(h * h') + 6) ≤ μ / 2 → 0 ≤ ε → cs + ε ≤ 1 / 4 →
      Real.exp (cs + ε) * h ≤ 8 → 146 * (cs + ε) * responseScaleConst CF γF ≤ 1 / 2 →
      ∀ {g₁ : ℝ}, b⁻¹ + 4 / μ ≤ g₁ →
      ∀ {c : CubicalCell (Fin 3 → ZMod (L ^ k * J)) (Fin 3) 1 → ℂ}
        {P : Finset (Fin 3 → ZMod J)},
      (∀ x, bondChargeC p c x (Fin.last 3) ≠ 0 →
        torusBlockIndex (L ^ k) J x.1 ∈ P ∧
          torusBlockIndex (L ^ k) J (chamberNeighbor p x (Fin.last 3)).1 ∈ P) →
      (∀ x, ‖bondChargeC p c x (Fin.last 3)‖ ≤ ((L ^ k : ℕ) : ℝ)⁻¹ * ε) →
      ∀ {U : ℂ → (Fin 3 → ZMod (L ^ k * J)) → ℂˣ} (d : (Fin 3 → ZMod (L ^ k * J)) → ℂ),
      (∀ r x, (U r x : ℂ) = Complex.exp (r * d x)) →
      (∀ x, ‖d x‖ ≤ 3 / 2 * ε * (if torusBlockIndex (L ^ k) J x ∈ P then 1 else 0)) →
      ∀ {T : ℝ}, T ∈ Set.Icc (0 : ℝ) 1 → ∀ {p₀ x : ℝ}, (#P : ℝ) ≤ p₀ → ε ≤ x →
      2 * g₁ * (1328 * responseScaleConst CF γF ^ 2) * x ≤ 1 / 2 → 1 ≤ cs * J →
      ∀ {e ε' C₀ cκ cfl : ℝ}, 0 < e → e ≤ 1 → 0 ≤ ε' → 0 ≤ C₀ → 0 ≤ cκ → 0 ≤ cfl →
      4 * (2 * C₀ + cκ + 5 * cfl + 6) * (J : ℝ) ^ 3 ≤ e ^ (-ε') → x ≤ e ^ (2 * ε') →
      e ^ (1 / 4 - 9 * ε') ≤ 1 / 8 →
      50 * (16 * g₁ * (1328 * responseScaleConst CF γF ^ 2) * p₀ * x) *
          Real.exp (-((cs + ε) * J)) ≤ e ^ (1 / 4 - 9 * ε') →
      ∀ θ θ' : Fin 3 → ℝ, ∀ {r : ℝ} {G 𝔓 gθ g₀ f : ℂ → ℂ}, 0 < r →
      ContinuousOn G (Metric.ball 0 r) → ContinuousOn 𝔓 (Metric.ball 0 r) →
      ContinuousOn gθ (Metric.ball 0 r) → ContinuousOn f (Metric.ball 0 r) →
      (∀ t ∈ Metric.ball (0 : ℂ) r, ‖f t - 1‖ ≤ e ^ (1 / 4 - 9 * ε') / 2) →
      G 0 = 0 → 𝔓 0 = 0 → gθ 0 = 0 →
      (∀ t ∈ Metric.ball (0 : ℂ) r,
        Complex.exp (G t) = Complex.exp (𝔓 t) * (f t / f 0) * Complex.exp (gθ t)) →
      ∀ {t : ℂ}, t ∈ Metric.ball (0 : ℂ) r →
      gθ t = ∑' i : ℕ, (-1) ^ (i + 1) *
          (((twistCoarseOperatorC p γ w ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ fun i ↦ (θ i : ℂ))⁻¹ *
            (coarseOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) ((L ^ k : ℕ) : ℝ)⁻¹ b μ
              (fun l ↦ constantLinkC (fun ν ↦ (θ ν : ℂ) / ((L ^ k * J : ℕ) : ℂ)) l *
                Complex.exp (T * c l)) (twistBlockPhase L k J (fun i ↦ (θ i : ℂ)) * U T) -
              twistCoarseOperatorC p γ w ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ fun i ↦ (θ i : ℂ))) ^
                i).trace / i →
      g₀ t = ∑' i : ℕ, (-1) ^ (i + 1) *
          (((twistCoarseOperatorC p γ w ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ fun i ↦ (θ' i : ℂ))⁻¹ *
            (coarseOperatorC p γ w ρ (torusBlockIndex (L ^ k) J) ((L ^ k : ℕ) : ℝ)⁻¹ b μ
              (fun l ↦ constantLinkC (fun ν ↦ (θ' ν : ℂ) / ((L ^ k * J : ℕ) : ℂ)) l *
                Complex.exp (T * c l)) (twistBlockPhase L k J (fun i ↦ (θ' i : ℂ)) * U T) -
              twistCoarseOperatorC p γ w ρ ((L ^ k : ℕ) : ℝ)⁻¹ b μ fun i ↦ (θ' i : ℂ))) ^
                i).trace / i →
      ‖G t - (𝔓 t + g₀ t)‖ ≤ (Real.exp 1 + 3 / 2) * e ^ (1 / 4 - 9 * ε') := by
  obtain ⟨CF, hCF, γF, hγF, hγF1, h𝒮, H⟩ :=
    exists_norm_tsum_trace_log_twistCoarseOperatorC_sub_le_of_strip hγ hγγ hw hρ hw0 hs hbl
  refine ⟨CF, hCF, γF, hγF, hγF1, h𝒮, ?_⟩
  intro L k J _ _ p hp hL b μ h h' cs ε hb hb1 hμ hμ1 hh hh' hhop hhop' hcs hcs8 hcsμ hε h4
    hθh hsmall g₁ hg₁ c P hcP hcε U d hU hd T hT p₀ x hP hεx hcond hτ e ε' C₀ cκ cfl he0 he1
    hε' hC₀ hcκ hcfl hs₂ hxe hs₃ h4th θ θ' r G 𝔓 gθ g₀ f hr hG h𝔓 hgθc hfc hf hG0 h𝔓0 hgθ0
    hexp t ht hgθt hg₀t
  have hεJ : ε * J ≤ 1 :=
    AbelianGauge.termStop_insertion_mul_le_one he0 he1 hε' hC₀ hcκ hcfl (Nat.cast_nonneg J)
      hs₂ hε (hεx.trans hxe)
  obtain ⟨-, hsupp⟩ := H p hp hL hb hb1 hμ hμ1 hh hh' hhop hhop' hcs hcs8 hcsμ hε h4 hθh
    hsmall hg₁ hcP hcε d hU hd hT hP hεx hcond hτ θ θ'
  have hη2 : e ^ (1 / 4 - 9 * ε') / 2 ≤ 1 / 2 := by linarith
  have hone : ‖G t - (𝔓 t + g₀ t)‖ ≤ ‖gθ t - g₀ t‖ + 3 * (e ^ (1 / 4 - 9 * ε') / 2) :=
    AbelianGauge.TerminalLog.norm_log_terminalRatio_sub_le hr hG h𝔓 hgθc hfc hη2 hf hG0 h𝔓0
      hgθ0 hexp ht
  have hgt : ‖gθ t - g₀ t‖ ≤ Real.exp 1 * e ^ (1 / 4 - 9 * ε') := by
    rw [hgθt, hg₀t]
    refine (hsupp hεJ).trans ?_
    calc 50 * Real.exp 1 * (16 * g₁ * (1328 * responseScaleConst CF γF ^ 2) * p₀ * x) *
          Real.exp (-((cs + ε) * J))
        = Real.exp 1 * (50 * (16 * g₁ * (1328 * responseScaleConst CF γF ^ 2) * p₀ * x) *
          Real.exp (-((cs + ε) * J))) := by ring
      _ ≤ Real.exp 1 * e ^ (1 / 4 - 9 * ε') :=
          mul_le_mul_of_nonneg_left h4th (Real.exp_pos 1).le
  calc ‖G t - (𝔓 t + g₀ t)‖ ≤ ‖gθ t - g₀ t‖ + 3 * (e ^ (1 / 4 - 9 * ε') / 2) := hone
    _ ≤ Real.exp 1 * e ^ (1 / 4 - 9 * ε') + 3 * (e ^ (1 / 4 - 9 * ε') / 2) :=
        add_le_add hgt le_rfl
    _ = (Real.exp 1 + 3 / 2) * e ^ (1 / 4 - 9 * ε') := by ring

end AffineSignedPerm
