/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Complex.PolydiscTaylorCoordinate
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeJetRepresentationJet

/-!
# The free jet and the single-cell factors of the jet representation

QED3.tex 31a47c5, eq:interacting-jet-representation (l.19313–19333) with the free jet
`φ_0(t) = ∑_{i ≤ 4} N_0^{(i)}(0) t^i / i!` of `N_0 = e^{ℓ_0}` (l.18197, l.18413–18414) and the
single-cell factor `k_{c} = e^{w_c} - 1` (l.19280) written as the exponential polynomial of the
one-variable jet of `w_c` (the polynomial of `weightedCoeffNorm_singletonJet_le_of_oneCellError`),
in `𝒥 = ℂ[t_c : c ∈ σ] ⧸ (t_c^5)` (l.19274).

* `AbelianGauge.mk_taylor_exp_eq_prod_freeJet_of_variableSetComponents`: at one `(θ, A)`, the
  jet of `e^{𝒢}` is `∏_c φ_0(t_c) ∏_c (1 + k_{c}) ∏_{|S| ≥ 2} (1 + k_S)` in `𝒥`.
* `AbelianGauge.coeff_taylor_eq_integral_coeff_freeJet_add_of_smallFieldRepresentation`: a
  REDUCTION on eq:interacting-small-field-representation and the split of `Φ̊`: the coefficients of
  the jet of `Φ̊` are the integrals of those of `∏_c φ_0(t_c) ∏_{S ≠ ∅} (1 + k_S)` plus those of
  `L^{[4]}`.
-/

@[expose] public section

open Finset MvPolynomial

namespace AbelianGauge

/-- WEAKER THAN THE PRINT, said first: `𝒢` is a function holomorphic on the open polydisc
`|t|_∞ < t_x/2` at fixed `(θ, A)` (its dependence on `(θ, A)` is not composed here), `ℓ_0` is
holomorphic on `|t| < t_x/2` (the print: `|t| < t_x^+`, l.18197–18198), and the jets are the
classes of the Taylor polynomials of order `m ≥ 4 |σ|`. **The jet of `e^{𝒢}` with the free jet
and the single-cell factors** (QED3.tex 31a47c5 l.19329–19333, l.19274–19282, l.18413–18414): if
`𝒢(0) = 0` (l.18142–18147), `ℓ_0(0) = 0` and `w_c(t) = 𝒢(t e_c) - ℓ_0(t)` (so `w_c` vanishes at
zero, l.18211–18212), then in `𝒥 = ℂ[t_c : c ∈ σ] ⧸ (t_c^5)` the jet of `e^{𝒢}` is
`∏_c φ_0(t_c) · ∏_c (1 + k_{c}) · ∏_{|S| ≥ 2} (1 + k_S)`, with `φ_0(t) = ∑_{i ≤ 4} N_0^{(i)}(0)
t^i / i!` the fourth jet of `N_0 = e^{ℓ_0}` (l.18197, l.18413–18414), `k_{c}` the exponential
polynomial `∑_{q<m'} P_c^{q+1}/(q+1)!` of the one-variable jet
`P_c = ∑_{j<m} w_c^{(j+1)}(0)/(j+1)! t_c^{j+1}` (its class is `e^{w_c} - 1`, l.19280), and `k_S`
the exponential polynomial of the jet of `𝒢_S` (its class is `e^{𝒢_S} - 1`, l.19281). -/
theorem mk_taylor_exp_eq_prod_freeJet_of_variableSetComponents {σ : Type*} [Fintype σ]
    [DecidableEq σ] {G : (σ → ℂ) → ℂ} {ℓ₀ : ℂ → ℂ} {w : σ → ℂ → ℂ} {tx : ℝ} (htx : 0 < tx)
    (hG : DifferentiableOn ℂ G (Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (tx / 2)))
    (hℓ₀ : DifferentiableOn ℂ ℓ₀ (Metric.ball (0 : ℂ) (tx / 2))) (hG0 : G 0 = 0)
    (hℓ₀0 : ℓ₀ 0 = 0) (hw : ∀ c s, w c s = G (Pi.single c s) - ℓ₀ s) {m m' : ℕ}
    (hm : 4 * Fintype.card σ ≤ m) (hm' : 4 * Fintype.card σ ≤ m') :
    Ideal.Quotient.mk (Ideal.span (Set.range fun i ↦ (X i : MvPolynomial σ ℂ) ^ 5))
        (∑ n ∈ range (m + 1), ∑ v : Fin n → σ, C (((n.factorial : ℂ))⁻¹ *
          iteratedFDeriv ℂ n (fun t ↦ Complex.exp (G t)) 0 (fun l ↦ Pi.single (v l) 1)) *
            ∏ l, X (v l)) =
      (∏ c, Ideal.Quotient.mk (Ideal.span (Set.range fun i ↦ (X i : MvPolynomial σ ℂ) ^ 5))
        (∑ i ∈ range 5, monomial (Finsupp.single c i)
          (iteratedDeriv i (fun s ↦ Complex.exp (ℓ₀ s)) 0 / (i.factorial : ℂ)))) *
        ((∏ c, (1 + Ideal.Quotient.mk
            (Ideal.span (Set.range fun i ↦ (X i : MvPolynomial σ ℂ) ^ 5))
          (∑ q ∈ range m', C (((q + 1).factorial : ℂ)⁻¹) *
            (∑ j ∈ range m, monomial (Finsupp.single c (j + 1))
              (iteratedDeriv (j + 1) (w c) 0 / ((j + 1).factorial : ℂ))) ^ (q + 1)))) *
          ∏ S ∈ (univ : Finset σ).powerset with 2 ≤ S.card,
            (1 + Ideal.Quotient.mk (Ideal.span (Set.range fun i ↦ (X i : MvPolynomial σ ℂ) ^ 5))
              (∑ k ∈ range m', C (((k + 1).factorial : ℂ)⁻¹) *
                (∑ n ∈ range (m + 1), ∑ v : Fin n → σ,
                  C (((n.factorial : ℂ))⁻¹ * iteratedFDeriv ℂ n
                    (Function.variableSetComponent G S) 0 (fun l ↦ Pi.single (v l) 1)) *
                      ∏ l, X (v l)) ^ (k + 1)))) := by
  have hwd : ∀ c, DifferentiableOn ℂ (w c) (Metric.ball (0 : ℂ) (tx / 2)) := by
    intro c
    have hsd : Differentiable ℂ (fun s : ℂ ↦ (Pi.single c s : σ → ℂ)) :=
      (ContinuousLinearMap.single ℂ (fun _ : σ ↦ ℂ) c).differentiable
    have h1 : DifferentiableOn ℂ (fun s : ℂ ↦ G (Pi.single c s))
        (Metric.ball (0 : ℂ) (tx / 2)) :=
      hG.comp hsd.differentiableOn fun s hs i _ ↦ by
        change (Pi.single c s : σ → ℂ) i ∈ Metric.ball (0 : ℂ) (tx / 2)
        by_cases h : i = c
        · rw [h, Pi.single_eq_same]
          exact hs
        · rw [Pi.single_eq_of_ne h]
          exact Metric.mem_ball_self (half_pos htx)
    exact (h1.sub hℓ₀).congr fun s _ ↦ hw c s
  have hw0 : ∀ c, w c 0 = 0 := fun c ↦ by rw [hw, Pi.single_zero, hG0, hℓ₀0, sub_zero]
  have hφ : ∀ c : σ,
      Ideal.Quotient.mk (Ideal.span (Set.range fun i ↦ (X i : MvPolynomial σ ℂ) ^ 5))
        (∑ n ∈ range (m + 1), ∑ v : Fin n → σ, C (((n.factorial : ℂ))⁻¹ *
          iteratedFDeriv ℂ n (fun t : σ → ℂ ↦ Complex.exp (ℓ₀ (t c))) 0
            (fun l ↦ Pi.single (v l) 1)) * ∏ l, X (v l)) =
      Ideal.Quotient.mk (Ideal.span (Set.range fun i ↦ (X i : MvPolynomial σ ℂ) ^ 5))
        (∑ i ∈ range 5, monomial (Finsupp.single c i)
          (iteratedDeriv i (fun s ↦ Complex.exp (ℓ₀ s)) 0 / (i.factorial : ℂ))) := fun c ↦
    mk_sum_taylor_comp_apply (k := 4) c (half_pos htx) hℓ₀.cexp
      (by have := Fintype.card_pos_iff.2 ⟨c⟩; omega)
  have hk : ∀ c : σ,
      Ideal.Quotient.mk (Ideal.span (Set.range fun i ↦ (X i : MvPolynomial σ ℂ) ^ 5))
        (∑ n ∈ range (m + 1), ∑ v : Fin n → σ, C (((n.factorial : ℂ))⁻¹ *
          iteratedFDeriv ℂ n (fun t : σ → ℂ ↦ Complex.exp (w c (t c)) - 1) 0
            (fun l ↦ Pi.single (v l) 1)) * ∏ l, X (v l)) =
      Ideal.Quotient.mk (Ideal.span (Set.range fun i ↦ (X i : MvPolynomial σ ℂ) ^ 5))
        (∑ q ∈ range m', C (((q + 1).factorial : ℂ)⁻¹) *
          (∑ j ∈ range m, monomial (Finsupp.single c (j + 1))
            (iteratedDeriv (j + 1) (w c) 0 / ((j + 1).factorial : ℂ))) ^ (q + 1)) := fun c ↦
    mk_sum_taylor_exp_comp_apply_sub_one (k := 4) c (half_pos htx) (hwd c) (hw0 c) hm hm'
  rw [mk_taylor_exp_eq_prod_of_variableSetComponents htx hG hℓ₀ hG0 hw hm hm']
  simp only [hφ, hk]

/-- WEAKER THAN THE PRINT, said first: the display, an identity in `𝒥` (l.19274), is read
coefficientwise at every monomial `t^α` of `𝒥` (`α_c ≤ 4`), with the constant factor
`∏_c φ_0(t_c)` inside the integral; `v` is any finite measure on any measurable space (the
print's `v_sf` lives on `[-π,π]^3 × {χ_*(A) = 1}`, l.19078–19080); the measurability of `𝒢(t; ·)`
and the bound `|e^{𝒢}| ≤ B` on one torus `|t_c| = ρ < t_x/2` are hypotheses (the print: joint
continuity and `|e^{𝒢}| ≤ 2` on a polydisc of radius at most `t_2`, l.19322–19325); the jets are
Taylor polynomials of order `m ≥ 4 |σ|`. **eq:interacting-jet-representation with the free jet
and the single-cell factors** (QED3.tex 31a47c5 l.19313–19333), a REDUCTION. PREMISES, named
first, at every mark of the polydisc `|t|_∞ < t_x/2`: eq:interacting-small-field-representation
of prop:interacting-complement (l.19081–19084), `ν̄^{a(t)}(𝔊)/ν̄(F_N) = ∫ e^{𝒢(t;θ,A)} v_sf(dθ dA)`
(`hsf`), and the split `Φ̊ = ν̄^{a(t)}(𝔊)/ν̄(F_N) + L` (l.19085–19086, `hΦ`). Hypotheses: `Φ̊` and
`L` holomorphic on the polydisc (l.17027, l.19085), `𝒢(·; θ, A)` holomorphic there with
`𝒢(0; θ, A) = 0` (l.18142–18147), `ℓ_0(0) = 0`, `w_c(t) = 𝒢(t e_c) - ℓ_0(t)` (l.18211–18212),
`ℓ_0` holomorphic on `|t| < t_x/2`. Conclusion: for every `α` with `α_c ≤ 4`, the coefficient of
`t^α` of the jet of `Φ̊` is
`∫ [∏_c φ_0(t_c) ∏_c (1 + k_{c}) ∏_{|S| ≥ 2} (1 + k_S)]_α dv + L^{[4]}_α`, with `φ_0` the
fourth jet of `N_0 = e^{ℓ_0}` (l.18413–18414), `k_{c}` the exponential polynomial of the
one-variable jet of `w_c` (the polynomial of
`weightedCoeffNorm_singletonJet_le_of_oneCellError`) and `k_S` that of the jet of `𝒢_S` (the
polynomial of `weightedCoeffNorm_mixedJet_le_of_mixedLogarithm`). -/
theorem coeff_taylor_eq_integral_coeff_freeJet_add_of_smallFieldRepresentation
    {σ Ω : Type*} [Fintype σ] [DecidableEq σ] [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsFiniteMeasure μ]
    {G : (σ → ℂ) → Ω → ℂ} {Φ Rsf L : (σ → ℂ) → ℂ} {ℓ₀ : ℂ → ℂ} {w : σ → ℂ → Ω → ℂ}
    {tx ρ B : ℝ}
    (hsf : ∀ t ∈ Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (tx / 2),
      Rsf t = ∫ x, Complex.exp (G t x) ∂μ)
    (hΦ : ∀ t ∈ Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (tx / 2), Φ t = Rsf t + L t)
    (htx : 0 < tx)
    (hΦa : DifferentiableOn ℂ Φ (Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (tx / 2)))
    (hLa : DifferentiableOn ℂ L (Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (tx / 2)))
    (hGa : ∀ x, DifferentiableOn ℂ (fun t ↦ G t x)
      (Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (tx / 2)))
    (hGm : ∀ t, Measurable fun x ↦ G t x) (hρ : 0 < ρ) (hρx : ρ < tx / 2)
    (hGb : ∀ x (t : σ → ℂ), (∀ c, ‖t c‖ = ρ) → ‖Complex.exp (G t x)‖ ≤ B)
    (hG0 : ∀ x, G 0 x = 0) (hℓ₀0 : ℓ₀ 0 = 0)
    (hw : ∀ c s x, w c s x = G (Pi.single c s) x - ℓ₀ s)
    (hℓ₀ : DifferentiableOn ℂ ℓ₀ (Metric.ball (0 : ℂ) (tx / 2))) {m m' : ℕ}
    (hm : 4 * Fintype.card σ ≤ m) (hm' : 4 * Fintype.card σ ≤ m') {α : σ →₀ ℕ}
    (hα : ∀ c, α c ≤ 4) :
    (∑ n ∈ range (m + 1), ∑ v : Fin n → σ, C (((n.factorial : ℂ))⁻¹ *
        iteratedFDeriv ℂ n Φ 0 (fun l ↦ Pi.single (v l) 1)) * ∏ l, X (v l)).coeff α =
      ∫ x, ((∏ c : σ, ∑ i ∈ range 5, monomial (Finsupp.single c i)
          (iteratedDeriv i (fun s ↦ Complex.exp (ℓ₀ s)) 0 / (i.factorial : ℂ))) *
        ((∏ c : σ, (1 + ∑ q ∈ range m', C (((q + 1).factorial : ℂ)⁻¹) *
            (∑ j ∈ range m, monomial (Finsupp.single c (j + 1))
              (iteratedDeriv (j + 1) (fun s ↦ w c s x) 0 / ((j + 1).factorial : ℂ))) ^
                (q + 1))) *
          ∏ S ∈ (univ : Finset σ).powerset with 2 ≤ Finset.card S,
            (1 + ∑ k ∈ range m', C (((k + 1).factorial : ℂ)⁻¹) *
              (∑ n ∈ range (m + 1), ∑ v : Fin n → σ,
                C (((n.factorial : ℂ))⁻¹ * iteratedFDeriv ℂ n
                  (Function.variableSetComponent (fun s ↦ G s x) S) 0
                    (fun l ↦ Pi.single (v l) 1)) * ∏ l, X (v l)) ^ (k + 1)))).coeff α ∂μ +
        (∑ n ∈ range (m + 1), ∑ v : Fin n → σ, C (((n.factorial : ℂ))⁻¹ *
          iteratedFDeriv ℂ n L 0 (fun l ↦ Pi.single (v l) 1)) * ∏ l, X (v l)).coeff α := by
  have hα5 : ∀ c, α c < 5 := fun c ↦ Nat.lt_succ_of_le (hα c)
  rw [coeff_taylor_eq_integral_coeff_add_of_smallFieldRepresentation hsf hΦ htx hΦa hLa hGa hGm
    hρ hρx hGb hG0 (fun c s x ↦ hw c s x) hℓ₀ hm hm' hα]
  congr 1
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  refine MvPolynomial.coeff_eq_coeff_of_mk_eq ?_ hα5
  have h1 := mk_taylor_exp_eq_prod_of_variableSetComponents htx (hGa x) hℓ₀ (hG0 x)
    (fun c s ↦ hw c s x) hm hm'
  have h2 := mk_taylor_exp_eq_prod_freeJet_of_variableSetComponents htx (hGa x) hℓ₀ (hG0 x) hℓ₀0
    (fun c s ↦ hw c s x) hm hm'
  have hT := h1.symm.trans h2
  simp only [map_mul, map_prod, map_add, map_one] at hT ⊢
  exact hT

end AbelianGauge
