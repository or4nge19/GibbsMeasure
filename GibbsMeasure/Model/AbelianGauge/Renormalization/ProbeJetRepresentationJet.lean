/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Algebra.BigOperators.PowersetComponents
public import GibbsMeasure.Mathlib.Analysis.Complex.PolydiscTaylorIntegral
public import GibbsMeasure.Mathlib.Analysis.Complex.PolydiscTaylorProd
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeJetMixedExponential

/-!
# The jet representation of the generating function in the jet ring

QED3.tex 31a47c5, eq:interacting-jet-representation (l.19313–19333), in
`𝒥 = ℂ[t_c : c ∈ σ] ⧸ (t_c^5)` (l.19274) with the jet the class of the Taylor polynomial of order
`m ≥ 4 |σ|`.

* `AbelianGauge.mk_taylor_exp_eq_prod_of_variableSetComponents`: at one `(θ, A)`, the jet of
  `e^{𝒢}` is `∏_c [e^{ℓ_0(t_c)}] ∏_c (1 + [e^{w_c(t_c)} - 1]) ∏_{|S| ≥ 2} (1 + k_S)`
  (l.19329–19333: the variable-set components, exponentiation and the jet homomorphism).
* `AbelianGauge.coeff_taylor_eq_integral_coeff_add_of_smallFieldRepresentation`: a REDUCTION on
  eq:interacting-small-field-representation of prop:interacting-complement and the split of `Φ̊`
  into the small-field part and `L`: the coefficients of the jet of `Φ̊` are the integrals against
  `v_sf` of the coefficients of `∏_c φ_0(t_c) ∏_{S ≠ ∅} (1 + k_S)` plus those of `L^{[4]}`
  (l.19315–19328: the coefficient formulas and Fubini take the jet inside the integral).
-/

@[expose] public section

open Finset MvPolynomial

namespace AbelianGauge

/-- WEAKER THAN THE PRINT, said first: `𝒢` is a function holomorphic on the open polydisc
`|t|_∞ < t_x/2` at fixed `(θ, A)` (its dependence on `(θ, A)` is not composed here); the singleton
factors are the jets of the functions `e^{w_c(t_c)} - 1` of `t` (the print's `k_{c}`, l.19280; their
identification with the one-variable exponential polynomial of the jet of `w_c` is not composed
here); the jet is the class of the Taylor polynomial of order `m ≥ 4 |σ|`. **The jet of `e^{𝒢}`
as a product over the variable sets** (QED3.tex 31a47c5 l.19329–19333 with l.19274–19282): if
`𝒢(0) = 0` (l.18142–18147), `ℓ_0` is holomorphic on `|t| < t_x/2` and
`w_c(t) = 𝒢(t e_c) - ℓ_0(t)` (l.18211), then in `𝒥 = ℂ[t_c : c ∈ σ] ⧸ (t_c^5)` the jet of `e^{𝒢}`
is `∏_c [e^{ℓ_0(t_c)}] · ∏_c (1 + [e^{w_c(t_c)} - 1]) · ∏_{|S| ≥ 2} (1 + k_S)`, with `k_S` the
exponential polynomial of the jet of the component `𝒢_S`, whose class is the jet of
`e^{𝒢_S} - 1` (`mk_mixedJet_eq_mk_taylor_exp_sub_one`). -/
theorem mk_taylor_exp_eq_prod_of_variableSetComponents {σ : Type*} [Fintype σ] [DecidableEq σ]
    {G : (σ → ℂ) → ℂ} {ℓ₀ : ℂ → ℂ} {w : σ → ℂ → ℂ} {tx : ℝ} (htx : 0 < tx)
    (hG : DifferentiableOn ℂ G (Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (tx / 2)))
    (hℓ₀ : DifferentiableOn ℂ ℓ₀ (Metric.ball (0 : ℂ) (tx / 2))) (hG0 : G 0 = 0)
    (hw : ∀ c s, w c s = G (Pi.single c s) - ℓ₀ s) {m m' : ℕ}
    (hm : 4 * Fintype.card σ ≤ m) (hm' : 4 * Fintype.card σ ≤ m') :
    Ideal.Quotient.mk (Ideal.span (Set.range fun i ↦ (X i : MvPolynomial σ ℂ) ^ 5))
        (∑ n ∈ range (m + 1), ∑ v : Fin n → σ, C (((n.factorial : ℂ))⁻¹ *
          iteratedFDeriv ℂ n (fun t ↦ Complex.exp (G t)) 0 (fun l ↦ Pi.single (v l) 1)) *
            ∏ l, X (v l)) =
      (∏ c, Ideal.Quotient.mk (Ideal.span (Set.range fun i ↦ (X i : MvPolynomial σ ℂ) ^ 5))
        (∑ n ∈ range (m + 1), ∑ v : Fin n → σ, C (((n.factorial : ℂ))⁻¹ *
          iteratedFDeriv ℂ n (fun t : σ → ℂ ↦ Complex.exp (ℓ₀ (t c))) 0
            (fun l ↦ Pi.single (v l) 1)) *
            ∏ l, X (v l))) *
        ((∏ c, (1 + Ideal.Quotient.mk
            (Ideal.span (Set.range fun i ↦ (X i : MvPolynomial σ ℂ) ^ 5))
          (∑ n ∈ range (m + 1), ∑ v : Fin n → σ, C (((n.factorial : ℂ))⁻¹ *
            iteratedFDeriv ℂ n (fun t : σ → ℂ ↦ Complex.exp (w c (t c)) - 1) 0
              (fun l ↦ Pi.single (v l) 1)) * ∏ l, X (v l)))) *
          ∏ S ∈ (univ : Finset σ).powerset with 2 ≤ S.card,
            (1 + Ideal.Quotient.mk (Ideal.span (Set.range fun i ↦ (X i : MvPolynomial σ ℂ) ^ 5))
              (∑ k ∈ range m', C (((k + 1).factorial : ℂ)⁻¹) *
                (∑ n ∈ range (m + 1), ∑ v : Fin n → σ,
                  C (((n.factorial : ℂ))⁻¹ * iteratedFDeriv ℂ n
                    (Function.variableSetComponent G S) 0 (fun l ↦ Pi.single (v l) 1)) *
                      ∏ l, X (v l)) ^ (k + 1)))) := by
  have hU : IsOpen (Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (tx / 2)) :=
    isOpen_set_pi Set.finite_univ fun _ _ ↦ Metric.isOpen_ball
  have h0 : (0 : σ → ℂ) ∈ Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (tx / 2) :=
    fun _ _ ↦ Metric.mem_ball_self (half_pos htx)
  have h0' : ∀ _ : σ, (0 : ℂ) ∈ Metric.ball (0 : ℂ) (tx / 2) :=
    fun _ ↦ Metric.mem_ball_self (half_pos htx)
  have hsingle : ∀ (c : σ) (t : σ → ℂ), Function.restrictCoordinates {c} t = Pi.single c (t c) := by
    intro c t
    funext i
    rw [Function.restrictCoordinates_apply, Pi.single_apply]
    by_cases h : i = c
    · subst h
      simp
    · simp [h]
  have hℓc : ∀ c, DifferentiableOn ℂ (fun t : σ → ℂ ↦ ℓ₀ (t c))
      (Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (tx / 2)) := fun c ↦
    hℓ₀.comp (differentiable_apply c).differentiableOn fun t ht ↦ ht c (Set.mem_univ c)
  have hA : ∀ c, AnalyticOnNhd ℂ (fun t : σ → ℂ ↦ Complex.exp (ℓ₀ (t c)))
      (Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (tx / 2)) := fun c ↦
    (hℓc c).cexp.analyticOnNhd_of_finiteDimensional hU
  have hB : ∀ c, AnalyticOnNhd ℂ (fun t : σ → ℂ ↦ Complex.exp (w c (t c)))
      (Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (tx / 2)) := by
    intro c
    have h1 : DifferentiableOn ℂ (fun t ↦ G (Function.restrictCoordinates {c} t))
        (Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (tx / 2)) :=
      hG.comp (Function.differentiable_restrictCoordinates {c}).differentiableOn
        (Function.mapsTo_restrictCoordinates_pi h0' {c})
    have h2 : DifferentiableOn ℂ (fun t : σ → ℂ ↦ w c (t c))
        (Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (tx / 2)) :=
      (h1.sub (hℓc c)).congr fun t _ ↦ by simp only [hw, hsingle, Pi.sub_apply]
    exact h2.cexp.analyticOnNhd_of_finiteDimensional hU
  have hC : ∀ S : Finset σ, AnalyticOnNhd ℂ
      (fun t ↦ Complex.exp (Function.variableSetComponent G S t))
      (Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (tx / 2)) := fun S ↦
    (hG.variableSetComponent h0' S).cexp.analyticOnNhd_of_finiteDimensional hU
  have hpt : ∀ t : σ → ℂ, Complex.exp (G t) = (∏ c, Complex.exp (ℓ₀ (t c))) *
      ((∏ c, Complex.exp (w c (t c))) *
        ∏ S ∈ (univ : Finset σ).powerset with 2 ≤ S.card,
          Complex.exp (Function.variableSetComponent G S t)) := by
    intro t
    have h := Finset.eq_add_sum_sub_add_sum_powerset_neg_one_pow_card_sdiff_zsmul
      (fun C ↦ G (Function.restrictCoordinates C t)) univ
    simp only [Function.restrictCoordinates_univ, Function.restrictCoordinates_empty, hG0,
      sub_zero, zero_add, hsingle] at h
    calc Complex.exp (G t)
        = Complex.exp (∑ c, G (Pi.single c (t c)) +
            ∑ S ∈ (univ : Finset σ).powerset with 2 ≤ S.card,
              Function.variableSetComponent G S t) := by
          rw [h]
          rfl
      _ = (∏ c, (Complex.exp (ℓ₀ (t c)) * Complex.exp (w c (t c)))) *
            ∏ S ∈ (univ : Finset σ).powerset with 2 ≤ S.card,
              Complex.exp (Function.variableSetComponent G S t) := by
          rw [Complex.exp_add, Complex.exp_sum, Complex.exp_sum]
          congr 1
          refine prod_congr rfl fun c _ ↦ ?_
          rw [← Complex.exp_add, hw c]
          congr 1
          ring
      _ = _ := by rw [prod_mul_distrib, mul_assoc]
  have hfun : (fun t : σ → ℂ ↦ Complex.exp (G t)) =
      (∏ c, fun t : σ → ℂ ↦ Complex.exp (ℓ₀ (t c))) *
        ((∏ c, fun t : σ → ℂ ↦ Complex.exp (w c (t c))) *
          ∏ S ∈ (univ : Finset σ).powerset with 2 ≤ S.card,
            fun t : σ → ℂ ↦ Complex.exp (Function.variableSetComponent G S t)) := by
    funext t
    simp only [Pi.mul_apply, Finset.prod_apply]
    exact hpt t
  have hsub1 : ∀ f : (σ → ℂ) → ℂ, AnalyticAt ℂ f 0 →
      Ideal.Quotient.mk (Ideal.span (Set.range fun i ↦ (X i : MvPolynomial σ ℂ) ^ 5))
          (∑ n ∈ range (m + 1), ∑ v : Fin n → σ, C (((n.factorial : ℂ))⁻¹ *
            iteratedFDeriv ℂ n f 0 (fun l ↦ Pi.single (v l) 1)) * ∏ l, X (v l)) =
        1 + Ideal.Quotient.mk (Ideal.span (Set.range fun i ↦ (X i : MvPolynomial σ ℂ) ^ 5))
          (∑ n ∈ range (m + 1), ∑ v : Fin n → σ, C (((n.factorial : ℂ))⁻¹ *
            iteratedFDeriv ℂ n (fun t ↦ f t - 1) 0 (fun l ↦ Pi.single (v l) 1)) *
              ∏ l, X (v l)) := by
    intro f hf
    have h := sum_taylor_sub hf (analyticAt_const (v := (1 : ℂ))) m
    rw [sum_taylor_const] at h
    rw [show (fun t ↦ f t - 1) = f - fun _ ↦ (1 : ℂ) from rfl, h, map_sub, map_one, map_one]
    ring
  rw [hfun, mk_sum_taylor_mul (F := ∏ c, fun t : σ → ℂ ↦ Complex.exp (ℓ₀ (t c)))
      (G := (∏ c, fun t : σ → ℂ ↦ Complex.exp (w c (t c))) *
        ∏ S ∈ (univ : Finset σ).powerset with 2 ≤ S.card,
          fun t : σ → ℂ ↦ Complex.exp (Function.variableSetComponent G S t))
      hU h0 (Finset.analyticOnNhd_prod _ fun c _ ↦ hA c)
      ((Finset.analyticOnNhd_prod _ fun c _ ↦ hB c).mul
        (Finset.analyticOnNhd_prod _ fun S _ ↦ hC S)) hm,
    mk_sum_taylor_mul hU h0 (Finset.analyticOnNhd_prod _ fun c _ ↦ hB c)
      (Finset.analyticOnNhd_prod _ fun S _ ↦ hC S) hm,
    mk_sum_taylor_prod _ hU h0 (fun c _ ↦ hA c) hm, mk_sum_taylor_prod _ hU h0 (fun c _ ↦ hB c) hm,
    mk_sum_taylor_prod _ hU h0 (fun S _ ↦ hC S) hm]
  refine congrArg₂ (· * ·) rfl (congrArg₂ (· * ·) (prod_congr rfl fun c _ ↦ hsub1 _ (hB c 0 h0))
    (prod_congr rfl fun S hS ↦ (hsub1 _ (hC S 0 h0)).trans ?_))
  have hSne : S.Nonempty := card_pos.1 (by have := (mem_filter.1 hS).2; omega)
  rw [mk_mixedJet_eq_mk_taylor_exp_sub_one htx hG hSne hm hm']

/-- WEAKER THAN THE PRINT, said first: the display, an identity in `𝒥` (l.19274), is read
coefficientwise at every monomial `t^α` of `𝒥` (`α_c ≤ 4`), with the constant factor
`∏_c φ_0(t_c)` inside the integral (taking it outside needs the integrability of the coefficients
in `(θ, A)`, not stated); the singleton factors are the jets of the functions `e^{w_c(t_c)} - 1`
(the print's `k_{c}`, l.19280; their identification with the one-variable exponential polynomial
of the jet of `w_c` is not composed); `v` is any finite measure on any measurable space (the
print's `v_sf` lives on `[-π,π]^3 × {χ_*(A) = 1}`, l.19078–19080); the measurability of `𝒢(t; ·)`
and the bound `|e^{𝒢}| ≤ B` on one torus `|t_c| = ρ < t_x/2` are hypotheses (the print: joint
continuity and `|e^{𝒢}| ≤ 2` on a polydisc of radius at most `t_2`, l.19322–19325); `φ_0(t_c)` is
the Taylor polynomial of `e^{ℓ_0(t_c)}` (`= N_0`, l.18198, l.18413–18414) of order `m`.
**eq:interacting-jet-representation at the jet level** (QED3.tex 31a47c5 l.19313–19333), a
REDUCTION. PREMISES, named first, at every mark of the polydisc `|t|_∞ < t_x/2`:
eq:interacting-small-field-representation of prop:interacting-complement (l.19081–19084),
`ν̄^{a(t)}(𝔊)/ν̄(F_N) = ∫ e^{𝒢(t;θ,A)} v_sf(dθ dA)` (`hsf`), and the split
`Φ̊ = ν̄^{a(t)}(𝔊)/ν̄(F_N) + L` with `L = ν̄^{a(t)}(F_N \ 𝔊)/ν̄(F_N)` (l.19085–19086, `hΦ`).
Hypotheses: `Φ̊` and `L` holomorphic on the polydisc (`Φ̊` entire, l.17027; `L` entire, l.19085),
`𝒢(·; θ, A)` holomorphic there with `𝒢(0; θ, A) = 0` (l.18142–18147),
`w_c(t) = 𝒢(t e_c) - ℓ_0(t)` (l.18211), `ℓ_0` holomorphic on `|t| < t_x/2` (l.18195–18199),
`m, m' ≥ 4 |σ|`. Conclusion: for every `α` with `α_c ≤ 4`, the coefficient of `t^α` of the jet of
`Φ̊` is `∫ [∏_c φ_0(t_c) ∏_c (1 + k_{c}) ∏_{|S| ≥ 2} (1 + k_S)]_α dv + L^{[4]}_α`, with `k_S` the
exponential polynomial of the jet of `𝒢_S` (the polynomial of
`weightedCoeffNorm_mixedJet_le_of_mixedLogarithm`). -/
theorem coeff_taylor_eq_integral_coeff_add_of_smallFieldRepresentation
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
    (hG0 : ∀ x, G 0 x = 0) (hw : ∀ c s x, w c s x = G (Pi.single c s) x - ℓ₀ s)
    (hℓ₀ : DifferentiableOn ℂ ℓ₀ (Metric.ball (0 : ℂ) (tx / 2))) {m m' : ℕ}
    (hm : 4 * Fintype.card σ ≤ m) (hm' : 4 * Fintype.card σ ≤ m') {α : σ →₀ ℕ}
    (hα : ∀ c, α c ≤ 4) :
    (∑ n ∈ range (m + 1), ∑ v : Fin n → σ, C (((n.factorial : ℂ))⁻¹ *
        iteratedFDeriv ℂ n Φ 0 (fun l ↦ Pi.single (v l) 1)) * ∏ l, X (v l)).coeff α =
      ∫ x, ((∏ c, ∑ n ∈ range (m + 1), ∑ v : Fin n → σ, C (((n.factorial : ℂ))⁻¹ *
          iteratedFDeriv ℂ n (fun t : σ → ℂ ↦ Complex.exp (ℓ₀ (t c))) 0
            (fun l ↦ Pi.single (v l) 1)) *
            ∏ l, X (v l)) *
        ((∏ c, (1 + ∑ n ∈ range (m + 1), ∑ v : Fin n → σ, C (((n.factorial : ℂ))⁻¹ *
            iteratedFDeriv ℂ n (fun t : σ → ℂ ↦ Complex.exp (w c (t c) x) - 1) 0
              (fun l ↦ Pi.single (v l) 1)) * ∏ l, X (v l))) *
          ∏ S ∈ (univ : Finset σ).powerset with 2 ≤ S.card,
            (1 + ∑ k ∈ range m', C (((k + 1).factorial : ℂ)⁻¹) *
              (∑ n ∈ range (m + 1), ∑ v : Fin n → σ,
                C (((n.factorial : ℂ))⁻¹ * iteratedFDeriv ℂ n
                  (Function.variableSetComponent (fun s ↦ G s x) S) 0
                    (fun l ↦ Pi.single (v l) 1)) * ∏ l, X (v l)) ^ (k + 1)))).coeff α ∂μ +
        (∑ n ∈ range (m + 1), ∑ v : Fin n → σ, C (((n.factorial : ℂ))⁻¹ *
          iteratedFDeriv ℂ n L 0 (fun l ↦ Pi.single (v l) 1)) * ∏ l, X (v l)).coeff α := by
  have hU : IsOpen (Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (tx / 2)) :=
    isOpen_set_pi Set.finite_univ fun _ _ ↦ Metric.isOpen_ball
  have h0 : (0 : σ → ℂ) ∈ Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (tx / 2) :=
    fun _ _ ↦ Metric.mem_ball_self (half_pos htx)
  have hI : DifferentiableOn ℂ (fun t ↦ ∫ x, Complex.exp (G t x) ∂μ)
      (Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (tx / 2)) :=
    (hΦa.sub hLa).congr fun t ht ↦ by
      rw [← hsf t ht, Pi.sub_apply, hΦ t ht]
      ring
  have hΦeq : Φ =ᶠ[nhds 0] (fun t ↦ ∫ x, Complex.exp (G t x) ∂μ) + L :=
    Filter.eventually_of_mem (hU.mem_nhds h0) fun t ht ↦ by
      rw [Pi.add_apply, hΦ t ht, hsf t ht]
  have hD : ∀ n, iteratedFDeriv ℂ n Φ 0 =
      iteratedFDeriv ℂ n ((fun t ↦ ∫ x, Complex.exp (G t x) ∂μ) + L) 0 :=
    fun n ↦ (hΦeq.iteratedFDeriv ℂ n).eq_of_nhds
  have hdeg : α.degree ≤ m := by
    rw [Finsupp.degree_eq_sum]
    calc ∑ c, α c ≤ ∑ _c : σ, 4 := sum_le_sum fun c _ ↦ hα c
      _ = 4 * Fintype.card σ := by rw [sum_const, card_univ, smul_eq_mul, mul_comm]
      _ ≤ m := hm
  have hα5 : ∀ c, α c < 5 := fun c ↦ Nat.lt_succ_of_le (hα c)
  simp only [hD]
  rw [sum_taylor_add (hI.analyticOnNhd_of_finiteDimensional hU 0 h0)
      (hLa.analyticOnNhd_of_finiteDimensional hU 0 h0) m, AddMonoidAlgebra.coeff_add,
    Finsupp.add_apply,
    coeff_sum_taylor_integral_eq_integral_coeff (r := fun _ ↦ ρ) (R := fun _ ↦ tx / 2)
      (H := fun x t ↦ Complex.exp (G t x)) (fun _ ↦ hρ) (fun _ ↦ hρx) (fun x ↦ (hGa x).cexp)
      (fun z _ ↦ (Complex.continuous_exp.measurable.comp (hGm z)).stronglyMeasurable)
      (fun x z hz ↦ hGb x z hz) hI hdeg]
  congr 1
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  refine MvPolynomial.coeff_eq_coeff_of_mk_eq ?_ hα5
  rw [mk_taylor_exp_eq_prod_of_variableSetComponents htx (hGa x) hℓ₀ (hG0 x)
    (fun c s ↦ hw c s x) hm hm']
  simp only [map_mul, map_prod, map_add, map_one]

end AbelianGauge
