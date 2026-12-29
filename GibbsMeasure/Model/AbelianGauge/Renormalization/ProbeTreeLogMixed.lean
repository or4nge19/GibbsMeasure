/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Complex.VariableSetComponentDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.LinearCombination

/-!
# The tree logarithm: mixed derivatives and components with two or more cells

QED3.tex 31a47c5, the steps l.19009–19019 of the proof of prop:interacting-mixed-logarithm
(l.18991–19028), with the components `f_S` of l.18949–18955 (`Function.variableSetComponent`) and
eq:interacting-Mobius-bound (l.18960–18967,
`AnalyticOnNhd.norm_variableSetComponent_le_pow_card_sub_two_mul_sq_mul`).

REDUCTIONS: eq:interacting-tree-mixed (l.18803–18809, a conclusion of prop:interacting-tree-log)
and the second and third lines of eq:interacting-differentiated-norms (l.18537–18543) enter as
PREMISES at one `(θ, A)`, on the closed polydisc `|t|_∞ ≤ t_x/2`. The
Grassmann norms `N_G(∂_c V_+(t); w_{P_c})`, `ρ_G(∂_c V_+(t); w_{P_c})` and
`N_G(∂_c ∂_{c'} V_+(t); 1)` are the real numbers `NG₁ c t`, `ρG₁ c t` and `NG₂ c c' t` here;
`W` and `V₀` are functions of the marks `t : σ → ℂ`. Letters: `CV = C_V^ins`, `h_G = h_G`,
`pβ = p_β`, `qx = q_x`, `tx = t_x`, `d c c' = d(P_c, P_{c'})`, `dsep = d_sep`.

* `AbelianGauge.norm_iteratedFDeriv_two_le_of_treeMixed`: the bound of `∂_c ∂_{c'} W` at one mark
  (l.19009–19017).
* `AbelianGauge.norm_variableSetComponent_le_of_treeMixed`: `|W_S(t)| ≤ 2^{|S|-2} p_β [⋯]` for
  `|S| ≥ 2` on `|t|_∞ ≤ t_x/2`, by eq:interacting-Mobius-bound with `R = t_x/2` and `q_x R = 1`
  (l.19018–19019).
-/

@[expose] public section

open Finset

namespace AbelianGauge

/-- **The mixed derivatives of the tree logarithm at one mark** (QED3.tex 31a47c5 l.19009–19017),
a REDUCTION. WEAKER THAN THE PRINT, said first: the Grassmann norms are real numbers bounded by the
premises; `W` and `V₀` are analytic at `t` by hypothesis. PREMISES, named first:
eq:interacting-tree-mixed (l.18803–18809, the conclusion of
prop:interacting-tree-log) at `P = P_c`, `P' = P_{c'}` and the mark `t`,
`|∂_c ∂_{c'} (W - V₀)| ≤ 2 N_G(∂_c ∂_{c'} V_+; 1) + 2 α_G N_G(∂_c V_+; w_{P_c})
ρ_G(∂_{c'} V_+; w_{P_{c'}}) e^{-ϑ₀ d(P_c, P_{c'})}`; the second and third lines of
eq:interacting-differentiated-norms (l.18537–18543) at `t`. The Grassmann norms are the real numbers
`NG₁`, `ρG₁`, `NG₂`, nonnegative; `d(P_c, P_{c'}) ≥ d_sep` (the definition of `d_sep`, l.17280);
`W` and `V₀` analytic at `t`. Conclusion (the display l.19012–19017):
`|∂_c ∂_{c'} W(t)| ≤ q_x² p_β [2 C_V^ins h_G² e^{-ϑ₀(d_sep - 4M - 6)} + 2 α_G (C_V^ins)² h_G⁴
e^{-ϑ₀ d_sep}]`, the mixed derivative `∂_c ∂_{c'} f (t)` written
`iteratedFDeriv ℂ 2 f t ![e_c, e_{c'}]`. -/
theorem norm_iteratedFDeriv_two_le_of_treeMixed {σ : Type*} [Fintype σ] [DecidableEq σ]
    {W V₀ : (σ → ℂ) → ℂ} {c c' : σ} {t : σ → ℂ}
    {NG₁ ρG₁ NG₂ αG ϑ₀ dcc' dsep qx CV h_G pβ M : ℝ}
    (hmixed : ‖iteratedFDeriv ℂ 2 (W - V₀) t ![Pi.single c 1, Pi.single c' 1]‖ ≤
      2 * NG₂ + 2 * αG * NG₁ * ρG₁ * Real.exp (-ϑ₀ * dcc'))
    (hN₁ : NG₁ ≤ qx * CV * h_G ^ 2 * pβ) (hρ₁ : ρG₁ ≤ qx * CV * h_G ^ 2)
    (hN₂ : NG₂ + ‖iteratedFDeriv ℂ 2 V₀ t ![Pi.single c 1, Pi.single c' 1]‖ ≤
      qx ^ 2 * CV * h_G ^ 2 * pβ * Real.exp (-ϑ₀ * (dsep - 4 * M - 6)))
    (hW : AnalyticAt ℂ W t) (hV₀ : AnalyticAt ℂ V₀ t) (hNG₁ : 0 ≤ NG₁) (hρG₁ : 0 ≤ ρG₁)
    (hαG : 0 ≤ αG) (hϑ₀ : 0 ≤ ϑ₀) (hsep : dsep ≤ dcc') :
    ‖iteratedFDeriv ℂ 2 W t ![Pi.single c 1, Pi.single c' 1]‖ ≤
      qx ^ 2 * (pβ * (2 * CV * h_G ^ 2 * Real.exp (-ϑ₀ * (dsep - 4 * M - 6)) +
        2 * αG * CV ^ 2 * h_G ^ 4 * Real.exp (-ϑ₀ * dsep))) := by
  have hsplit : iteratedFDeriv ℂ 2 W t ![Pi.single c 1, Pi.single c' 1] =
      iteratedFDeriv ℂ 2 (W - V₀) t ![Pi.single c 1, Pi.single c' 1] +
        iteratedFDeriv ℂ 2 V₀ t ![Pi.single c 1, Pi.single c' 1] := by
    rw [iteratedFDeriv_sub_apply (i := 2) hW.contDiffAt hV₀.contDiffAt,
      sub_apply, sub_add_cancel]
  have hE : Real.exp (-ϑ₀ * dcc') ≤ Real.exp (-ϑ₀ * dsep) := by
    rw [Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left hsep hϑ₀]
  have hP₁ : 0 ≤ qx * CV * h_G ^ 2 * pβ := hNG₁.trans hN₁
  have hP₂ : 0 ≤ qx * CV * h_G ^ 2 := hρG₁.trans hρ₁
  have hprod : NG₁ * ρG₁ ≤ (qx * CV * h_G ^ 2 * pβ) * (qx * CV * h_G ^ 2) :=
    mul_le_mul hN₁ hρ₁ hρG₁ hP₁
  have hprodE : αG * (NG₁ * ρG₁) * Real.exp (-ϑ₀ * dcc') ≤
      αG * ((qx * CV * h_G ^ 2 * pβ) * (qx * CV * h_G ^ 2)) * Real.exp (-ϑ₀ * dsep) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hprod hαG) hE (Real.exp_pos _).le
      (mul_nonneg hαG (mul_nonneg hP₁ hP₂))
  have hV : 0 ≤ ‖iteratedFDeriv ℂ 2 V₀ t ![Pi.single c 1, Pi.single c' 1]‖ := norm_nonneg _
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  linarith [hmixed, hN₂, hprodE, hV]

/-- **The components with two or more cells of the tree logarithm** (QED3.tex 31a47c5
l.19009–19019), a REDUCTION. WEAKER THAN THE PRINT, said first: the Grassmann norms are real
numbers bounded by the premises, and the analyticity of `W` and `V₀` on `𝔻(t_x)` is a hypothesis.
PREMISES, named first: those of `norm_iteratedFDeriv_two_le_of_treeMixed` at every mark of the
closed polydisc `|t|_∞ ≤ t_x/2` and every pair of distinct cells (eq:interacting-tree-mixed,
l.18803–18809; the second and third lines of eq:interacting-differentiated-norms, l.18537–18543).
Then: `W` and `V₀` analytic on the open polydisc `𝔻(t_x)` (l.17928, l.18800, l.18508),
`q_x (t_x/2) = 1` (`q_x = 2/t_x`, l.18492), the Grassmann norms nonnegative,
`d(P_c, P_{c'}) ≥ d_sep` for `c ≠ c'` (l.17280). By eq:interacting-Mobius-bound
with `R = t_x/2`: for `|S| ≥ 2` and `|t|_∞ ≤ t_x/2`,
`|W_S(t)| ≤ 2^{|S|-2} p_β [2 C_V^ins h_G² e^{-ϑ₀(d_sep - 4M - 6)} + 2 α_G (C_V^ins)² h_G⁴
e^{-ϑ₀ d_sep}]`. -/
theorem norm_variableSetComponent_le_of_treeMixed {σ : Type*} [Fintype σ] [DecidableEq σ]
    {W V₀ : (σ → ℂ) → ℂ} {NG₁ ρG₁ : σ → (σ → ℂ) → ℝ} {NG₂ : σ → σ → (σ → ℂ) → ℝ}
    {d : σ → σ → ℝ} {αG ϑ₀ dsep qx CV h_G pβ M tx : ℝ}
    (hmixed : ∀ c c', c ≠ c' → ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) →
      ‖iteratedFDeriv ℂ 2 (W - V₀) t ![Pi.single c 1, Pi.single c' 1]‖ ≤
        2 * NG₂ c c' t + 2 * αG * NG₁ c t * ρG₁ c' t * Real.exp (-ϑ₀ * d c c'))
    (hN₁ : ∀ c, ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) →
      NG₁ c t ≤ qx * CV * h_G ^ 2 * pβ ∧ ρG₁ c t ≤ qx * CV * h_G ^ 2)
    (hN₂ : ∀ c c', c ≠ c' → ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) →
      NG₂ c c' t + ‖iteratedFDeriv ℂ 2 V₀ t ![Pi.single c 1, Pi.single c' 1]‖ ≤
        qx ^ 2 * CV * h_G ^ 2 * pβ * Real.exp (-ϑ₀ * (dsep - 4 * M - 6)))
    (hW : AnalyticOnNhd ℂ W (Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) tx))
    (hV₀ : AnalyticOnNhd ℂ V₀ (Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) tx))
    (htx : 0 < tx) (hq : qx * (tx / 2) = 1) (hNG₁ : ∀ c t, 0 ≤ NG₁ c t)
    (hρG₁ : ∀ c t, 0 ≤ ρG₁ c t) (hαG : 0 ≤ αG) (hϑ₀ : 0 ≤ ϑ₀)
    (hsep : ∀ c c', c ≠ c' → dsep ≤ d c c') {S : Finset σ} (hS : 2 ≤ S.card) {t : σ → ℂ}
    (ht : ∀ b, ‖t b‖ ≤ tx / 2) :
    ‖Function.variableSetComponent W S t‖ ≤
      2 ^ (S.card - 2) * (pβ * (2 * CV * h_G ^ 2 * Real.exp (-ϑ₀ * (dsep - 4 * M - 6)) +
        2 * αG * CV ^ 2 * h_G ^ 4 * Real.exp (-ϑ₀ * dsep))) := by
  obtain ⟨c, hc, c', hc', hcc'⟩ := Finset.one_lt_card.1 (by omega : 1 < S.card)
  have hU : ∀ s : σ → ℂ, (∀ b, ‖s b‖ ≤ tx / 2) →
      s ∈ Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) tx := by
    intro s hs b _
    rw [mem_ball_zero_iff]
    linarith [hs b]
  have h := hW.norm_variableSetComponent_le_pow_card_sub_two_mul_sq_mul hU hc hc' hcc'
    (fun s hs ↦ norm_iteratedFDeriv_two_le_of_treeMixed (hmixed c c' hcc' s hs)
      (hN₁ c s hs).1 (hN₁ c' s hs).2 (hN₂ c c' hcc' s hs) (hW s (hU s hs)) (hV₀ s (hU s hs))
      (hNG₁ c s) (hρG₁ c' s) hαG hϑ₀ (hsep c c' hcc')) ht
  have hR : (tx / 2) ^ 2 * qx ^ 2 = 1 := by
    linear_combination (qx * (tx / 2) + 1) * hq
  refine h.trans_eq ?_
  linear_combination (2 ^ (S.card - 2) * (pβ * (2 * CV * h_G ^ 2 *
    Real.exp (-ϑ₀ * (dsep - 4 * M - 6)) + 2 * αG * CV ^ 2 * h_G ^ 4 * Real.exp (-ϑ₀ * dsep)))) * hR

end AbelianGauge
