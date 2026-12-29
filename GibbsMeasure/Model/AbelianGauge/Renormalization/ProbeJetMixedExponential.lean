/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Complex.PolydiscTaylorComponent
public import GibbsMeasure.Mathlib.Analysis.Complex.PolydiscTaylorExp

/-!
# The mixed jets `k_S` in the jet ring

The print keeps Taylor coefficients in the jet ring `𝒥 = ℂ[t_c : c ∈ 𝒞_*]/(t_c^5 : c ∈ 𝒞_*)`
(QED3.tex 31a47c5 l.19274) and, for `|S| ≥ 2`, sets `k_S = e^{𝒢_S} - 1` in that ring
(l.19280–19282). Here `𝒥` is the quotient of `MvPolynomial σ ℂ` by the ideal spanned by the
`t_c^5`, and the jet of a function holomorphic near `0` is the class of its Taylor polynomial of
an order `m ≥ 4 |σ|`.

* `AbelianGauge.mk_mixedJet_eq_mk_taylor_exp_sub_one`: the polynomial
  `∑_{k<m'} (T_m 𝒢_S)^{k+1}/(k+1)!` bounded by
  `AbelianGauge.weightedCoeffNorm_mixedJet_le_of_mixedLogarithm` has in `𝒥` the class of the
  Taylor polynomial of `e^{𝒢_S} - 1`: it represents the print's `k_S`.

## References

* QED3.tex 31a47c5: l.19272–19284.
-/

@[expose] public section

namespace AbelianGauge

/-- WEAKER THAN THE PRINT: `𝒢` is a function holomorphic on the open polydisc `|t|_∞ < t_x/2`
(the print's `𝒢(t;θ,A)` at fixed `(θ,A)`, l.19280–19282, is not composed here), the jet ring is
the quotient of `ℂ[t_c : c ∈ σ]` by the ideal spanned by the `t_c^5`, and the jet is the class of
the Taylor polynomial of order `m ≥ 4 |σ|`; the clause "every monomial of `k_S` uses every
variable of `S`" (l.19283–19284) is not stated here. **The mixed jets in the jet ring**
(l.19274, l.19280–19282): for `S` nonempty and `m, m' ≥ 4 |σ|`, the class in `𝒥` of
`∑_{k<m'} (T_m 𝒢_S)^{k+1}/(k+1)!` is the class of the Taylor polynomial of order `m` of
`e^{𝒢_S} - 1`, that is, the jet of `e^{𝒢_S} - 1`. -/
theorem mk_mixedJet_eq_mk_taylor_exp_sub_one {σ : Type*} [Fintype σ] [DecidableEq σ]
    {G : (σ → ℂ) → ℂ} {tx : ℝ} (htx : 0 < tx)
    (hG : DifferentiableOn ℂ G (Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (tx / 2)))
    {S : Finset σ} (hS : S.Nonempty) {m m' : ℕ} (hm : 4 * Fintype.card σ ≤ m)
    (hm' : 4 * Fintype.card σ ≤ m') :
    Ideal.Quotient.mk (Ideal.span (Set.range fun c ↦ (MvPolynomial.X c : MvPolynomial σ ℂ) ^ 5))
        (∑ k ∈ Finset.range m', MvPolynomial.C (((k + 1).factorial : ℂ)⁻¹) *
          (∑ n ∈ Finset.range (m + 1), ∑ v : Fin n → σ,
            MvPolynomial.C (((n.factorial : ℂ))⁻¹ * iteratedFDeriv ℂ n
              (Function.variableSetComponent G S) 0 (fun l ↦ Pi.single (v l) 1)) *
                ∏ l, MvPolynomial.X (v l)) ^ (k + 1)) =
      Ideal.Quotient.mk (Ideal.span (Set.range fun c ↦ (MvPolynomial.X c : MvPolynomial σ ℂ) ^ 5))
        (∑ n ∈ Finset.range (m + 1), ∑ v : Fin n → σ,
          MvPolynomial.C (((n.factorial : ℂ))⁻¹ * iteratedFDeriv ℂ n
            (fun t ↦ Complex.exp (Function.variableSetComponent G S t) - 1) 0
              (fun l ↦ Pi.single (v l) 1)) * ∏ l, MvPolynomial.X (v l)) := by
  have hU : IsOpen (Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (tx / 2)) :=
    isOpen_set_pi Set.finite_univ fun _ _ ↦ Metric.isOpen_ball
  have h0 : (0 : σ → ℂ) ∈ Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (tx / 2) :=
    fun _ _ ↦ Metric.mem_ball_self (half_pos htx)
  have hGS := (hG.variableSetComponent (fun _ ↦ Metric.mem_ball_self (half_pos htx)) S
    ).analyticOnNhd_of_finiteDimensional hU
  obtain ⟨c, hc⟩ := hS
  have hGS0 : Function.variableSetComponent G S 0 = 0 :=
    Function.variableSetComponent_eq_zero_of_apply_eq_zero G (z := 0) hc rfl
  exact (mk_sum_taylor_exp_sub_one (k := 4) hU h0 hGS hGS0 hm hm').symm

end AbelianGauge
