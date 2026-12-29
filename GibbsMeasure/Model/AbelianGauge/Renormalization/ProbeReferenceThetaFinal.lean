/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeReferenceTheta

/-!
# The final terminal error of the interacting response

QED3.tex 31a47c5, thm:interacting-reference-error, eq:interacting-final-terminal-error
(l.19346–19354), proof l.19409–19420, for `Θ_4^{(0)}` and `Θ_2^{(0)}` of
eq:interacting-reference-error (l.17907–17913), from eq:interacting-Theta-bound
(`AbelianGauge.rpow_abs_centeredMixedDeriv_le_of_smallFieldRepresentation`) with the print's
`r = e_*^{3ε}/(4C_b)` (l.17920–17924) and `κ̄_1 = 6 e_*^{1/4-9ε}` (l.19071).

* `AbelianGauge.rpow_abs_centeredMixedDeriv_le_mul_rpow_of_smallFieldRepresentation`: a REDUCTION on
  the premises of `AbelianGauge.norm_tensorFunctional_taylor_le_of_smallFieldRepresentation`.
-/

@[expose] public section

open Finset MvPolynomial

namespace AbelianGauge

/-- WEAKER THAN THE PRINT, said first: as
`rpow_abs_centeredMixedDeriv_le_of_smallFieldRepresentation` (the premises of
`norm_tensorFunctional_taylor_le_of_smallFieldRepresentation` and its hypotheses, `Φ̊` at real
marks a function `ψ` equal to `Φ̊` on the real box, `c_2, c_4` real), with the print's
`r = e_*^{3ε}/(4 C_b)` (l.17924) and `κ̄_1 = 6 e_*^{1/4-9ε}` (l.19071) as hypotheses on the
parameters `r` and `κ`, `κ̄_1 ≤ 1` and `2 M_1 ≤ κ̄_1` (the one-cell error `M_1 ≤ 3 e_*^{1/4-9ε}`,
l.18213–18215) as hypotheses; `𝔢 ≥ 0` in place of `𝔢 > 0`. `h ≥ 1` is the print's
(l.13336, l.21230) and `e_* ≤ e √h` (l.17933). **thm:interacting-reference-error,
eq:interacting-final-terminal-error** (QED3.tex 31a47c5 l.19346–19354, proof l.19409–19420), a
REDUCTION. PREMISES, named first: those of
`norm_tensorFunctional_taylor_le_of_smallFieldRepresentation` (`hμ1`, `hsf`, `hΦ`, `hLa`, `hL4`,
`hmix`, `hϖ`, `hw1`, `hw1M`). With `𝔢 = s(1/4 - 9ε) - 12ε` and
`Θ_m = |∏_{c ∈ cs} (∂_{t_c}^m - c_m) ψ (0)|^{1/N_*}`:
`Θ_4 ≤ 3·10^5 C_b^4 e_*^𝔢 ≤ 3·10^5 C_b^4 h^{1/8} e^𝔢` and
`(1 + |c_2|) Θ_2 ≤ 3·10^4 C_b^4 e_*^𝔢 ≤ 3·10^4 C_b^4 h^{1/8} e^𝔢`. -/
theorem rpow_abs_centeredMixedDeriv_le_mul_rpow_of_smallFieldRepresentation
    {σ Ω : Type*} [Fintype σ] [DecidableEq σ] [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsFiniteMeasure μ]
    {G : (σ → ℂ) → Ω → ℂ} {Φ Rsf L : (σ → ℂ) → ℂ} {ℓ₀ : ℂ → ℂ} {w : σ → ℂ → Ω → ℂ}
    {tx ρ B r R M₁ κ s ϖ ϖp ν : ℝ}
    (hμ1 : μ.real Set.univ ≤ 1)
    (hsf : ∀ t ∈ Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (tx / 2),
      Rsf t = ∫ x, Complex.exp (G t x) ∂μ)
    (hΦ : ∀ t ∈ Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (tx / 2), Φ t = Rsf t + L t)
    (hLa : DifferentiableOn ℂ L (Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (tx / 2)))
    (hL4 : weightedCoeffNorm r
      (∑ β ∈ Icc 0 (Finsupp.equivFunOnFinite.symm fun _ : σ ↦ 4),
        monomial β ((∑ n ∈ range (4 * Fintype.card σ + 1), ∑ v : Fin n → σ,
          C (((n.factorial : ℂ))⁻¹ *
          iteratedFDeriv ℂ n L 0 (fun l ↦ Pi.single (v l) 1)) * ∏ l, X (v l)).coeff β)) ≤
        ν ^ Fintype.card σ)
    (hmix : ∀ x (S : Finset σ), 2 ≤ S.card → ∀ t : σ → ℂ, (∀ c, ‖t c‖ ≤ tx / 2) →
      ‖Function.variableSetComponent (fun t ↦ G t x) S t‖ ≤ ϖ) (hϖ : ϖ ≤ ϖp)
    (hw1 : ∀ x c, DiffContOnCl ℂ (fun s ↦ w c s x) (Metric.ball 0 R))
    (hw1M : ∀ x c, ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖w c z x‖ ≤ M₁)
    {ψ : (σ → ℝ) → ℝ}
    (hψ : ∀ x : σ → ℝ, (∀ i, |x i| < tx / 2) → (ψ x : ℂ) = Φ fun i ↦ (x i : ℂ))
    {c₂ c₄ : ℝ} (hc₂ : (c₂ : ℂ) = iteratedDeriv 2 (fun s ↦ Complex.exp (ℓ₀ s)) 0)
    (hc₄ : (c₄ : ℂ) = iteratedDeriv 4 (fun s ↦ Complex.exp (ℓ₀ s)) 0)
    {cs : List σ} (hcs : cs.Nodup) (hcsu : ∀ i, i ∈ cs)
    (htx : 0 < tx)
    (hΦa : DifferentiableOn ℂ Φ (Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (tx / 2)))
    (hGa : ∀ x, DifferentiableOn ℂ (fun t ↦ G t x)
      (Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (tx / 2)))
    (hGc : ∀ x, ContinuousOn (fun t ↦ G t x)
      (Set.univ.pi fun _ : σ ↦ Metric.closedBall (0 : ℂ) (tx / 2)))
    (hGm : ∀ t, Measurable fun x ↦ G t x) (hρ : 0 < ρ) (hρx : ρ < tx / 2)
    (hGb : ∀ x (t : σ → ℂ), (∀ c, ‖t c‖ = ρ) → ‖Complex.exp (G t x)‖ ≤ B)
    (hG0 : ∀ x, G 0 x = 0) (hℓ₀0 : ℓ₀ 0 = 0)
    (hw : ∀ c s x, w c s x = G (Pi.single c s) x - ℓ₀ s)
    (hℓ₀ : DifferentiableOn ℂ ℓ₀ (Metric.ball (0 : ℂ) (tx / 2)))
    (hN : DiffContOnCl ℂ (fun s ↦ Complex.exp (ℓ₀ s)) (Metric.ball 0 (4 * r)))
    (hN1 : ∀ z ∈ Metric.sphere (0 : ℂ) (4 * r), ‖Complex.exp (ℓ₀ z) - 1‖ ≤ 1 / 2)
    (hr : 0 < r) (hrR : 2 * r ≤ R) (hrx : 2 * r ≤ tx / 2) (hκ0 : 0 ≤ κ) (hM₁ : 2 * M₁ ≤ κ)
    (hκ1 : κ ≤ 1) (hs0 : 0 ≤ s) (hjet : 2 * ϖp ≤ κ ^ Fintype.card σ)
    (hNκ : (Fintype.card σ : ℝ) * κ ^ (1 - s) ≤ 1 / 2) (hN2 : 2 ≤ Fintype.card σ) (hν : 0 ≤ ν)
    (hνκ : ν ≤ κ ^ s)
    {es Cb ε h e : ℝ} (hes0 : 0 < es) (hes1 : es ≤ 1) (hCb : 1 ≤ Cb)
    (hrdef : r = es ^ (3 * ε) / (4 * Cb)) (hκdef : κ = 6 * es ^ (1 / 4 - 9 * ε))
    (hs1 : s ≤ 1) (hε : 0 ≤ ε) (hE : 0 ≤ s * (1 / 4 - 9 * ε) - 12 * ε) (hh : 1 ≤ h)
    (he : 0 < e) (hesh : es ≤ e * √h) :
    |ProbabilityTheory.centeredMixedDeriv 4 c₄ cs ψ| ^ (1 / (Fintype.card σ : ℝ)) ≤
        3 * 10 ^ 5 * Cb ^ 4 * es ^ (s * (1 / 4 - 9 * ε) - 12 * ε) ∧
      3 * 10 ^ 5 * Cb ^ 4 * es ^ (s * (1 / 4 - 9 * ε) - 12 * ε) ≤
        3 * 10 ^ 5 * Cb ^ 4 * h ^ ((1 : ℝ) / 8) * e ^ (s * (1 / 4 - 9 * ε) - 12 * ε) ∧
      (1 + |c₂|) * |ProbabilityTheory.centeredMixedDeriv 2 c₂ cs ψ| ^ (1 / (Fintype.card σ : ℝ)) ≤
        3 * 10 ^ 4 * Cb ^ 4 * es ^ (s * (1 / 4 - 9 * ε) - 12 * ε) ∧
      3 * 10 ^ 4 * Cb ^ 4 * es ^ (s * (1 / 4 - 9 * ε) - 12 * ε) ≤
        3 * 10 ^ 4 * Cb ^ 4 * h ^ ((1 : ℝ) / 8) * e ^ (s * (1 / 4 - 9 * ε) - 12 * ε) := by
  set E := s * (1 / 4 - 9 * ε) - 12 * ε with hEdef
  have h4 := rpow_abs_centeredMixedDeriv_le_of_smallFieldRepresentation (d := 4) hμ1 hsf hΦ hLa
    hL4 hmix hϖ hw1 hw1M hψ hc₄ hcs hcsu htx hΦa hGa hGc hGm hρ hρx hGb hG0 hℓ₀0 hw hℓ₀ hN hN1 hr
    hrR hrx hκ0 hM₁ hκ1 hs0 hjet hNκ hN2 hν hνκ (by norm_num) (by norm_num)
  have h2 := rpow_abs_centeredMixedDeriv_le_of_smallFieldRepresentation (d := 2) hμ1 hsf hΦ hLa
    hL4 hmix hϖ hw1 hw1M hψ hc₂ hcs hcsu htx hΦa hGa hGc hGm hρ hρx hGb hG0 hℓ₀0 hw hℓ₀ hN hN1 hr
    hrR hrx hκ0 hM₁ hκ1 hs0 hjet hNκ hN2 hν hνκ (by norm_num) (by norm_num)
  have hes : 0 ≤ es := hes0.le
  -- `κ̄_1^s ≤ 6 e_*^{s(1/4-9ε)}`
  have hκs : κ ^ s ≤ 6 * es ^ (s * (1 / 4 - 9 * ε)) := by
    rw [hκdef, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 6) (Real.rpow_nonneg hes _),
      ← Real.rpow_mul hes,
      mul_comm (1 / 4 - 9 * ε) s]
    have h6 : (6 : ℝ) ^ s ≤ 6 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 6) hs1
    exact mul_le_mul_of_nonneg_right h6 (Real.rpow_nonneg hes _)
  -- `r^{-4} = 256 C_b^4 e_*^{-12ε}`
  have hr4 : (1 : ℝ) / r ^ 4 = 256 * Cb ^ 4 * es ^ (-(12 * ε)) := by
    have h1 : (es ^ (3 * ε)) ^ 4 = es ^ (12 * ε) := by
      rw [← Real.rpow_mul_natCast hes]
      congr 1
      push_cast
      ring
    rw [hrdef, div_pow, one_div_div, h1, Real.rpow_neg hes, mul_pow]
    ring
  have hEe : es ^ (-(12 * ε)) * es ^ (s * (1 / 4 - 9 * ε)) = es ^ E := by
    rw [← Real.rpow_add hes0, hEdef]
    congr 1
    ring
  -- `e_*^𝔢 ≤ h^{1/8} e^𝔢`
  have hEle : E ≤ 1 / 4 := by
    rw [hEdef]
    nlinarith [mul_nonneg hs0 hε]
  have hesE : es ^ E ≤ h ^ ((1 : ℝ) / 8) * e ^ E := by
    have hsq : 0 ≤ √h := Real.sqrt_nonneg h
    calc es ^ E ≤ (e * √h) ^ E := Real.rpow_le_rpow hes hesh hE
      _ = e ^ E * h ^ (E / 2) := by
        rw [Real.mul_rpow he.le hsq, Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ h)]
        congr 2
        ring
      _ ≤ e ^ E * h ^ ((1 : ℝ) / 8) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hh (by linarith))
          (Real.rpow_nonneg he.le _)
      _ = h ^ ((1 : ℝ) / 8) * e ^ E := mul_comm _ _
  -- the case `m = 4`
  have hb4 : 8 * (Nat.factorial 4 : ℝ) / r ^ 4 * κ ^ s ≤ 3 * 10 ^ 5 * Cb ^ 4 * es ^ E := by
    rw [show (Nat.factorial 4 : ℝ) = 24 by norm_num [Nat.factorial]]
    calc 8 * (24 : ℝ) / r ^ 4 * κ ^ s = 192 * (1 / r ^ 4) * κ ^ s := by ring
      _ ≤ 192 * (1 / r ^ 4) * (6 * es ^ (s * (1 / 4 - 9 * ε))) :=
        mul_le_mul_of_nonneg_left hκs (by positivity)
      _ = 294912 * Cb ^ 4 * es ^ E := by
        rw [hr4, ← hEe]
        ring
      _ ≤ 3 * 10 ^ 5 * Cb ^ 4 * es ^ E :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
          (Real.rpow_nonneg hes _)
  -- the case `m = 2`: `1 + |c_2| ≤ (17/16) r^{-2}`
  have hc2 : |c₂| ≤ 1 / 16 * (1 / r ^ 2) := by
    have hC := Complex.norm_iteratedDeriv_le_of_norm_sub_one_le (by linarith : (0 : ℝ) < 4 * r)
      hN hN1 (by norm_num : (2 : ℕ) ≠ 0)
    rw [← hc₂, Complex.norm_real, Real.norm_eq_abs] at hC
    calc |c₂| ≤ (Nat.factorial 2 : ℝ) * (1 / 2) / (4 * r) ^ 2 := hC
      _ = 1 / 16 * (1 / r ^ 2) := by
        rw [show (Nat.factorial 2 : ℝ) = 2 by norm_num [Nat.factorial]]
        ring
  have hr1 : r ≤ 1 := by
    have h1 : es ^ (3 * ε) ≤ 1 := Real.rpow_le_one hes hes1 (by linarith)
    rw [hrdef, div_le_one (by linarith : (0 : ℝ) < 4 * Cb)]
    linarith
  have hone : 1 ≤ 1 / r ^ 2 := (one_le_div (by positivity)).2 (by nlinarith)
  have hΘ2 := h2.1.trans h2.2
  rw [show (Nat.factorial 2 : ℝ) = 2 by norm_num [Nat.factorial]] at hΘ2
  have hb2 : (1 + |c₂|) *
      |ProbabilityTheory.centeredMixedDeriv 2 c₂ cs ψ| ^ (1 / (Fintype.card σ : ℝ)) ≤
        3 * 10 ^ 4 * Cb ^ 4 * es ^ E := by
    calc (1 + |c₂|) *
          |ProbabilityTheory.centeredMixedDeriv 2 c₂ cs ψ| ^ (1 / (Fintype.card σ : ℝ))
        ≤ (17 / 16 * (1 / r ^ 2)) * (8 * 2 / r ^ 2 * κ ^ s) :=
          mul_le_mul (by linarith) hΘ2 (Real.rpow_nonneg (abs_nonneg _) _) (by positivity)
      _ = 17 * (1 / r ^ 4) * κ ^ s := by ring
      _ ≤ 17 * (1 / r ^ 4) * (6 * es ^ (s * (1 / 4 - 9 * ε))) :=
          mul_le_mul_of_nonneg_left hκs (by positivity)
      _ = 26112 * Cb ^ 4 * es ^ E := by
          rw [hr4, ← hEe]
          ring
      _ ≤ 3 * 10 ^ 4 * Cb ^ 4 * es ^ E :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
            (Real.rpow_nonneg hes _)
  refine ⟨h4.1.trans (h4.2.trans hb4), ?_, hb2, ?_⟩
  · rw [mul_assoc (3 * 10 ^ 5 * Cb ^ 4)]
    exact mul_le_mul_of_nonneg_left hesE (by positivity)
  · rw [mul_assoc (3 * 10 ^ 4 * Cb ^ 4)]
    exact mul_le_mul_of_nonneg_left hesE (by positivity)

end AbelianGauge
