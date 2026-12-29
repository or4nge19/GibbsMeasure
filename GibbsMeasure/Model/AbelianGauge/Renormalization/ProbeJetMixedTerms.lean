/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Complex.PolydiscTaylorComponent

/-!
# The terms with two or more cells of the jet expansion

REDUCTION, premise first: the bound of the mixed components of the normalized logarithm,
eq:interacting-mixed-logarithm (QED3.tex 31a47c5 l.18974–18978, the conclusion of
prop:interacting-mixed-logarithm, l.18969–18989), enters as a PREMISE at one `(θ, A)`.
WEAKER THAN THE PRINT, then: the polynomial `k_S` is the exponential polynomial
`∑_{k<m'} (T_m 𝒢_S)^{k+1}/(k+1)!` of the Taylor polynomial `T_m 𝒢_S` of order `m` at `0`, a
polynomial in `ℂ[t]`; the print's `k_S = e^{𝒢_S} - 1` is an element of the jet ring `𝒥`
(l.19274, l.19280–19282), and the identification of the image of this polynomial in `𝒥` with it
is not stated here; the holomorphy of `𝒢` on the open polydisc `|t|_∞ < t_x/2` and its continuity
on the closure are HYPOTHESES.

* `AbelianGauge.weightedCoeffNorm_mixedJet_le_of_mixedLogarithm`: for `|S| ≥ 2`,
  `‖k_S‖_r ≤ 2ϖ_sep^+ ≤ κ̄_1^{N_*}` and `k_S` involves only the variables of `S`
  (eq:interacting-error-jets, l.19299–19303, second clause) — the hypotheses `hk2` and, for
  `|S| ≥ 2`, `hkv` of `MvPolynomial.norm_tensorFunctional_prod_mul_prod_one_add_le`.

## References

* QED3.tex 31a47c5: l.18969–18989, l.19072–19076, l.19272–19305.
-/

@[expose] public section

namespace AbelianGauge

/-- REDUCTION on eq:interacting-mixed-logarithm (l.18974–18978), the conclusion of
prop:interacting-mixed-logarithm (l.18969–18989), which enters as the PREMISE `hmix` at one
`(θ, A)`: `sup_{|t|_∞ ≤ t_x/2} |𝒢_S(t;θ,A)| ≤ ϖ_sep` for `|S| ≥ 2`, with `ϖ_sep ≤ ϖ_sep^+` as
`hϖ` (the hypotheses of that proposition are not composed). WEAKER THAN THE PRINT, then: the
polynomial is the exponential polynomial `∑_{k<m'} (T_m 𝒢_S)^{k+1}/(k+1)!` of the Taylor
polynomial `T_m 𝒢_S` of order `m` at `0`, whose image in the jet ring `𝒥` (l.19274) is not
identified here with the print's `k_S = e^{𝒢_S} - 1` (l.19280–19282); `𝒢` holomorphic on the open
polydisc `|t|_∞ < t_x/2` and continuous on its closure, and `0 ≤ κ ≤ 1`, are HYPOTHESES; of the
clause "every monomial of `k_S` uses every variable of `S` and no other variable" (l.19283–19284)
only "no other variable" is stated. **The terms with two or more cells of the jet expansion**
(eq:interacting-error-jets l.19299–19303, second clause, by Cauchy's estimate l.19286–19298 with
`R = t_x/2`, `R' = r`, and `‖e^P - 1‖_r ≤ 2‖P‖_r`, l.19305): for `0 ≤ r`, `2r ≤ t_x/2` and the
first jet condition `2ϖ_sep^+ ≤ κ̄_1^{N_*}` (l.19074; `κ` for `κ̄_1`, `N_* = |σ|`), every `S`
with `|S| ≥ 2` has `‖k_S‖_r ≤ 2ϖ_sep^+ ≤ κ̄_1^{N_*}`, and `k_S` involves only the variables of
`S`. -/
theorem weightedCoeffNorm_mixedJet_le_of_mixedLogarithm {σ : Type*} [Fintype σ]
    [DecidableEq σ] {G : (σ → ℂ) → ℂ} {tx ϖ ϖp κ r : ℝ}
    (hmix : ∀ S : Finset σ, 2 ≤ S.card → ∀ t : σ → ℂ, (∀ c, ‖t c‖ ≤ tx / 2) →
      ‖Function.variableSetComponent G S t‖ ≤ ϖ)
    (hϖ : ϖ ≤ ϖp) (htx : 0 < tx)
    (hG : DifferentiableOn ℂ G (Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (tx / 2)))
    (hGc : ContinuousOn G (Set.univ.pi fun _ : σ ↦ Metric.closedBall (0 : ℂ) (tx / 2)))
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hjet : 2 * ϖp ≤ κ ^ Fintype.card σ)
    (hr : 0 ≤ r) (hrx : 2 * r ≤ tx / 2) (m m' : ℕ) (S : Finset σ) (hS : 2 ≤ S.card) :
    MvPolynomial.weightedCoeffNorm r
        (∑ k ∈ Finset.range m', MvPolynomial.C (((k + 1).factorial : ℂ)⁻¹) *
          (∑ n ∈ Finset.range (m + 1), ∑ v : Fin n → σ,
            MvPolynomial.C (((n.factorial : ℂ))⁻¹ * iteratedFDeriv ℂ n
              (Function.variableSetComponent G S) 0 (fun l ↦ Pi.single (v l) 1)) *
                ∏ l, MvPolynomial.X (v l)) ^ (k + 1)) ≤ 2 * ϖp ∧
      MvPolynomial.weightedCoeffNorm r
        (∑ k ∈ Finset.range m', MvPolynomial.C (((k + 1).factorial : ℂ)⁻¹) *
          (∑ n ∈ Finset.range (m + 1), ∑ v : Fin n → σ,
            MvPolynomial.C (((n.factorial : ℂ))⁻¹ * iteratedFDeriv ℂ n
              (Function.variableSetComponent G S) 0 (fun l ↦ Pi.single (v l) 1)) *
                ∏ l, MvPolynomial.X (v l)) ^ (k + 1)) ≤ κ ^ Fintype.card σ ∧
      (∑ k ∈ Finset.range m', MvPolynomial.C (((k + 1).factorial : ℂ)⁻¹) *
          (∑ n ∈ Finset.range (m + 1), ∑ v : Fin n → σ,
            MvPolynomial.C (((n.factorial : ℂ))⁻¹ * iteratedFDeriv ℂ n
              (Function.variableSetComponent G S) 0 (fun l ↦ Pi.single (v l) 1)) *
                ∏ l, MvPolynomial.X (v l)) ^ (k + 1)).vars ⊆ S := by
  have hR : 0 < tx / 2 := half_pos htx
  have hF := hG.variableSetComponent (fun _ ↦ Metric.mem_ball_self hR) S
  have hFc := hGc.variableSetComponent (fun _ ↦ Metric.mem_closedBall_self hR.le) S
  have hK : ∀ z : σ → ℂ, (∀ i, ‖z i‖ = tx / 2) →
      ‖Function.variableSetComponent G S z‖ ≤ ϖp :=
    fun z hz ↦ (hmix S hS z fun c ↦ (hz c).le).trans hϖ
  have hϖ1 : ϖp ≤ 1 := by
    have := pow_le_one₀ (n := Fintype.card σ) hκ0 hκ1
    linarith
  obtain ⟨hn, hv⟩ := weightedCoeffNorm_sum_expPoly_sum_taylor_le_of_update (fun _ ↦ hR) hF hFc
    hK hϖ1
    (fun z _ c hc ↦ Function.variableSetComponent_eq_zero_of_apply_eq_zero G hc
      (Function.update_self c 0 z))
    (fun z _ c hc ↦ Function.variableSetComponent_update_of_notMem G hc z 0) m m' hr
    (fun _ ↦ hrx)
  exact ⟨hn, hn.trans hjet, hv⟩

end AbelianGauge
