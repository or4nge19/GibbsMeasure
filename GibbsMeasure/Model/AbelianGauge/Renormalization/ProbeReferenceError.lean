/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Complex.PolydiscTaylorIntegrable
public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.Complex.ExpCompJet
public import GibbsMeasure.Mathlib.RingTheory.MvPolynomial.TruncatedJetExpComp
public import GibbsMeasure.Mathlib.RingTheory.MvPolynomial.TruncatedJetIntegral
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeJetMixedTerms
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeJetRepresentationFree
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The reference error of the interacting response, in the tensor-functional form

QED3.tex 31a47c5, thm:interacting-reference-error, eq:interacting-Theta-bound (l.19335–19345),
in the form `(Θ_m^{(0)})^{N_*} = |ℓ(Φ̊)|` of its proof (l.19360–19363), `ℓ = ⊗_c ℓ_c`,
`ℓ_c(t_c^j) = m! 1_{j=m} - c_m 1_{j=0}`, `c_m = N_0^{(m)}(0)`, applied to the jet of `Φ̊`.

* `AbelianGauge.norm_tensorFunctional_taylor_le_of_smallFieldRepresentation`: a REDUCTION on
  prop:interacting-complement (the small-field measure of mass at most one, the representation,
  the split of `Φ̊`, the fourth jet of `L`), on eq:interacting-mixed-logarithm at every field and
  on the one-cell error on a circle at every field:
  `|ℓ(Φ̊)| ≤ (m! r^{-m} (2 e κ^s + λ))^{N_*} ≤ (8 m! r^{-m} κ^s)^{N_*}` (l.19364–19406).
-/

@[expose] public section

open Finset MvPolynomial

namespace AbelianGauge

/-- WEAKER THAN THE PRINT, said first: the left side is `|ℓ(Φ̊)|` for the tensor functional `ℓ`
of the proof (l.19360–19362) applied to the Taylor polynomial of `Φ̊` of order `m ≥ 4 |σ|`; the
identity `(Θ_m^{(0)})^{N_*} = |ℓ(Φ̊)|` with the centred mixed derivative of
eq:interacting-reference-error (l.17908–17911, l.19363) is not composed, and the conclusion is the
`N_*`-th power of eq:interacting-Theta-bound. In place of the print's `κ̄_1 = 6 e_*^{1/4-9ε}`
(l.19071) and of the constant `3` of eq:interacting-one-cell-error (l.18213–18215) the statement
has a parameter `κ ≤ 1` with `2 M_1 ≤ κ`, `M_1` the bound of the one-cell error on the circle
`|t| = R`, `2r ≤ R` (the print: `R = t_x`, `M_1 = 3 e_*^{1/4-9ε}`). The derivative order `d` is any
of `1, …, 4` (the print: `m = 2, 4`). The measurability of `𝒢(t; ·)`, a bound `|e^{𝒢}| ≤ B` on one
torus `|t_c| = ρ < t_x/2` and the continuity of `𝒢(·; θ, A)` on the closed polydisc are hypotheses
(the print: joint continuity and `|e^{𝒢}| ≤ 2`, l.19322–19325); `v` is any finite measure.
**thm:interacting-reference-error, eq:interacting-Theta-bound in the tensor-functional form**
(QED3.tex 31a47c5 l.19335–19345, proof l.19359–19406), a REDUCTION. PREMISES, named first: of
prop:interacting-complement (l.19067–19090) the mass at most one of `v_sf`, the representation
eq:interacting-small-field-representation (`hsf`), the split `Φ̊ = ν̄^{a(t)}(𝔊)/ν̄(F_N) + L` (`hΦ`),
`L` holomorphic on the polydisc (`L` entire, l.19085) and the bound `λ_L^{N_*}` of the fourth jet of
`L` (l.19086–19088, `hL4`); eq:interacting-mixed-logarithm (l.18974–18978), the conclusion of
prop:interacting-mixed-logarithm, at every `(θ, A)` (`hmix`, `hϖ`); the one-cell error
eq:interacting-one-cell-error on the circle `|t| = R` at every `(θ, A)` (`hw1`, `hw1M`).
Hypotheses: `Φ̊` holomorphic on the polydisc `|t|_∞ < t_x/2` (l.17027), `𝒢(·; θ, A)` holomorphic
there with `𝒢(0; θ, A) = 0` (l.18142–18147), `ℓ_0(0) = 0` and `w_c(t) = 𝒢(t e_c) - ℓ_0(t)`
(l.18211–18212), `N_0 = e^{ℓ_0}` holomorphic on `|t| < 4r` and continuous on its closure with
`|N_0 - 1| ≤ 1/2` on `|t| = 4r` (l.18415–18416 with `B_0 ≤ 1/4`), `2r ≤ t_x/2`, the jet conditions
`2ϖ_sep^+ ≤ κ^{N_*}` and `N_* κ^{1-s} ≤ 1/2` (l.19074–19075), `N_* ≥ 2`, `λ_L ≤ κ^s` (l.19337).
Conclusion: `|ℓ(Φ̊)| ≤ (d! r^{-d} (2 e κ^s + λ_L))^{N_*} ≤ (8 d! r^{-d} κ^s)^{N_*}`. -/
theorem norm_tensorFunctional_taylor_le_of_smallFieldRepresentation
    {σ Ω : Type*} [Fintype σ] [DecidableEq σ] [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsFiniteMeasure μ]
    {G : (σ → ℂ) → Ω → ℂ} {Φ Rsf L : (σ → ℂ) → ℂ} {ℓ₀ : ℂ → ℂ} {w : σ → ℂ → Ω → ℂ}
    {tx ρ B r R M₁ κ s ϖ ϖp ν : ℝ} {d m m' : ℕ}
    (hμ1 : μ.real Set.univ ≤ 1)
    (hsf : ∀ t ∈ Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (tx / 2),
      Rsf t = ∫ x, Complex.exp (G t x) ∂μ)
    (hΦ : ∀ t ∈ Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (tx / 2), Φ t = Rsf t + L t)
    (hLa : DifferentiableOn ℂ L (Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (tx / 2)))
    (hL4 : weightedCoeffNorm r
      (∑ β ∈ Icc 0 (Finsupp.equivFunOnFinite.symm fun _ : σ ↦ 4),
        monomial β ((∑ n ∈ range (m + 1), ∑ v : Fin n → σ, C (((n.factorial : ℂ))⁻¹ *
          iteratedFDeriv ℂ n L 0 (fun l ↦ Pi.single (v l) 1)) * ∏ l, X (v l)).coeff β)) ≤
        ν ^ Fintype.card σ)
    (hmix : ∀ x (S : Finset σ), 2 ≤ S.card → ∀ t : σ → ℂ, (∀ c, ‖t c‖ ≤ tx / 2) →
      ‖Function.variableSetComponent (fun t ↦ G t x) S t‖ ≤ ϖ) (hϖ : ϖ ≤ ϖp)
    (hw1 : ∀ x c, DiffContOnCl ℂ (fun s ↦ w c s x) (Metric.ball 0 R))
    (hw1M : ∀ x c, ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖w c z x‖ ≤ M₁)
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
    (hνκ : ν ≤ κ ^ s) (hd0 : d ≠ 0) (hd4 : d ≤ 4)
    (hm : 4 * Fintype.card σ ≤ m) (hm' : 4 * Fintype.card σ ≤ m') :
    ‖tensorFunctional
        (fun _ j ↦ (if j = d then (d.factorial : ℂ) else 0) -
          if j = 0 then iteratedDeriv d (fun s ↦ Complex.exp (ℓ₀ s)) 0 else 0)
        (∑ n ∈ range (m + 1), ∑ v : Fin n → σ, C (((n.factorial : ℂ))⁻¹ *
          iteratedFDeriv ℂ n Φ 0 (fun l ↦ Pi.single (v l) 1)) * ∏ l, X (v l))‖ ≤
        ((d.factorial : ℝ) / r ^ d * (2 * Real.exp 1 * κ ^ s + ν)) ^ Fintype.card σ ∧
      ((d.factorial : ℝ) / r ^ d * (2 * Real.exp 1 * κ ^ s + ν)) ^ Fintype.card σ ≤
        (8 * (d.factorial : ℝ) / r ^ d * κ ^ s) ^ Fintype.card σ := by
  have hne : Nonempty σ := Fintype.card_pos_iff.1 (by omega)
  have hN0 : Fintype.card σ ≠ 0 := by omega
  have hR0 : 0 < R := by linarith
  set ℓf : σ → ℕ → ℂ :=
    (fun _ j ↦ (if j = d then (d.factorial : ℂ) else 0) -
      if j = 0 then iteratedDeriv d (fun s ↦ Complex.exp (ℓ₀ s)) 0 else 0) with hℓf
  have hlp : ∀ c j, 4 < j → ℓf c j = 0 := by
    intro c j hj
    simp only [hℓf]
    rw [ite_eq_right (by omega : ¬j = d), ite_eq_right (by omega : ¬j = 0), sub_zero]
  have hfac : (0 : ℝ) ≤ d.factorial := Nat.cast_nonneg _
  have hl : ∀ c j, ‖ℓf c j‖ ≤ (d.factorial : ℝ) / r ^ d * r ^ j := by
    intro c j
    simp only [hℓf]
    by_cases h1 : j = d
    · rw [h1, ite_eq_left rfl, ite_eq_right hd0, sub_zero]
      exact le_of_eq (by rw [Complex.norm_natCast, div_mul_cancel₀ _ (pow_ne_zero d hr.ne')])
    · by_cases h0 : j = 0
      · rw [h0, ite_eq_right (Ne.symm hd0), ite_eq_left rfl, zero_sub, norm_neg, pow_zero,
          mul_one]
        have hc := Complex.norm_iteratedDeriv_le_of_norm_sub_one_le
          (by linarith : (0 : ℝ) < 4 * r) hN hN1 hd0
        calc ‖iteratedDeriv d (fun s ↦ Complex.exp (ℓ₀ s)) 0‖
            ≤ (d.factorial : ℝ) * (1 / 2) / (4 * r) ^ d := hc
          _ ≤ (d.factorial : ℝ) / (4 * r) ^ d :=
              div_le_div_of_nonneg_right (by linarith) (pow_nonneg (by linarith) d)
          _ ≤ (d.factorial : ℝ) / r ^ d :=
              div_le_div_of_nonneg_left hfac (pow_pos hr d)
                (pow_le_pow_left₀ hr.le (by linarith) d)
      · rw [ite_eq_right h1, ite_eq_right h0, sub_zero, norm_zero]
        exact mul_nonneg (div_nonneg hfac (pow_nonneg hr.le _)) (pow_nonneg hr.le _)
  have hφv : ∀ c : σ,
      (∑ i ∈ range 5, monomial (Finsupp.single c i)
        (iteratedDeriv i (fun s ↦ Complex.exp (ℓ₀ s)) 0 / (i.factorial : ℂ))).vars ⊆ {c} := by
    intro c
    refine (vars_sum_subset _ _).trans (biUnion_subset.2 fun i _ ↦ ?_)
    by_cases h0 : iteratedDeriv i (fun s ↦ Complex.exp (ℓ₀ s)) 0 / (i.factorial : ℂ) = 0
    · rw [h0, monomial_zero, vars_0]
      exact empty_subset _
    · rw [vars_monomial h0]
      exact Finsupp.support_single_subset
  have hsub : ∀ i, iteratedDeriv (i + 1) (fun s ↦ Complex.exp (ℓ₀ s) - 1) =
      iteratedDeriv (i + 1) (fun s ↦ Complex.exp (ℓ₀ s)) := fun i ↦ by
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    congr 1
    funext z
    exact deriv_sub_const 1
  have hφA : ∀ c : σ, weightedCoeffNorm r
      (∑ i ∈ range 5, monomial (Finsupp.single c i)
        (iteratedDeriv i (fun s ↦ Complex.exp (ℓ₀ s)) 0 / (i.factorial : ℂ))) ≤ 2 := by
    intro c
    have hj := weightedCoeffNorm_sum_cauchyJet_le c (w := fun s ↦ Complex.exp (ℓ₀ s) - 1)
      (by linarith : (0 : ℝ) < 4 * r) (hN.sub_const 1) hN1 hr.le (by linarith) 4
    simp only [hsub] at hj
    have h0 : weightedCoeffNorm r (monomial (Finsupp.single c 0)
        (iteratedDeriv 0 (fun s ↦ Complex.exp (ℓ₀ s)) 0 / ((0 : ℕ).factorial : ℂ))) = 1 := by
      rw [weightedCoeffNorm_monomial, Finsupp.degree_single, pow_zero, mul_one,
        iteratedDeriv_zero]
      simp [hℓ₀0]
    rw [sum_range_succ']
    calc _ ≤ _ := weightedCoeffNorm_add_le hr.le _ _
      _ ≤ 1 / 2 + 1 := add_le_add hj h0.le
      _ ≤ 2 := by norm_num
  have hrep : ∀ (c : σ) (P : MvPolynomial σ ℂ), ∑ α ∈ P.support, P.coeff α * ℓf c (α c) =
      tensorFunctional (fun c' j ↦ if c' = c then ℓf c j else 1) P := by
    intro c P
    rw [tensorFunctional_apply]
    refine sum_congr rfl fun α _ ↦ ?_
    rw [prod_ite_eq' univ c (fun c' ↦ ℓf c (α c')), ite_eq_left (mem_univ c)]
  have hφl : ∀ c : σ, ∑ α ∈
      (∑ i ∈ range 5, monomial (Finsupp.single c i)
        (iteratedDeriv i (fun s ↦ Complex.exp (ℓ₀ s)) 0 / (i.factorial : ℂ))).support,
          (∑ i ∈ range 5, monomial (Finsupp.single c i)
            (iteratedDeriv i (fun s ↦ Complex.exp (ℓ₀ s)) 0 / (i.factorial : ℂ))).coeff α *
            ℓf c (α c) = 0 := by
    intro c
    rw [hrep, map_sum]
    simp only [tensorFunctional_monomial, prod_ite_eq', mem_univ, ↓reduceIte,
      Finsupp.single_eq_same, hℓf, mul_sub, mul_ite, mul_zero, sum_sub_distrib, sum_ite_eq',
      mem_range, show d < 5 by omega, show (0 : ℕ) < 5 by norm_num]
    rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero d))]
    simp [hℓ₀0]
  have hM1 : M₁ ≤ 1 := by linarith
  have hsmall : (Fintype.card σ : ℝ) * κ ^ (1 - s) +
      2 ^ Fintype.card σ * κ ^ ((1 - s) * Fintype.card σ) ≤ 1 := by
    have hy0 : 0 ≤ κ ^ (1 - s) := Real.rpow_nonneg hκ0 _
    have hN2' : (2 : ℝ) ≤ Fintype.card σ := by exact_mod_cast hN2
    have h2y : 2 * κ ^ (1 - s) ≤ 1 / 2 := (mul_le_mul_of_nonneg_right hN2' hy0).trans hNκ
    rw [Real.rpow_mul_natCast hκ0, ← mul_pow]
    have := pow_le_of_le_one (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hy0) (by linarith) hN0
    linarith
  have hcoef : ∀ (x : Ω) (α : σ →₀ ℕ), (∀ c, α c ≤ 4) →
      (∑ n ∈ range (m + 1), ∑ v : Fin n → σ, C (((n.factorial : ℂ))⁻¹ *
        iteratedFDeriv ℂ n (fun t ↦ Complex.exp (G t x)) 0 (fun l ↦ Pi.single (v l) 1)) *
          ∏ l, X (v l)).coeff α =
        ((∏ c : σ, ∑ i ∈ range 5, monomial (Finsupp.single c i)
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
                      (fun l ↦ Pi.single (v l) 1)) * ∏ l, X (v l)) ^ (k + 1)))).coeff α := by
    intro x α hα
    refine MvPolynomial.coeff_eq_coeff_of_mk_eq ?_
      (fun c ↦ Nat.lt_succ_of_le (hα c) : ∀ c, α c < 5)
    have h2 := mk_taylor_exp_eq_prod_freeJet_of_variableSetComponents htx (hGa x) hℓ₀ (hG0 x)
      hℓ₀0 (fun c s ↦ hw c s x) hm hm'
    simp only [map_mul, map_prod, map_add, map_one] at h2 ⊢
    exact h2
  have hQ : ∀ α : σ →₀ ℕ, (∀ c, α c ≤ 4) →
      MeasureTheory.Integrable (fun x ↦
        ((∏ c : σ, ∑ i ∈ range 5, monomial (Finsupp.single c i)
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
                      (fun l ↦ Pi.single (v l) 1)) * ∏ l, X (v l)) ^ (k + 1)))).coeff α) μ := by
    intro α hα
    have hdeg : α.degree ≤ m := by
      rw [Finsupp.degree_eq_sum]
      calc ∑ c, α c ≤ ∑ _c : σ, 4 := sum_le_sum fun c _ ↦ hα c
        _ = 4 * Fintype.card σ := by rw [sum_const, card_univ, smul_eq_mul, mul_comm]
        _ ≤ m := hm
    exact (integrable_coeff_sum_taylor (r := fun _ ↦ ρ) (R := fun _ ↦ tx / 2)
      (H := fun x t ↦ Complex.exp (G t x)) (fun _ ↦ hρ) (fun _ ↦ hρx) (fun x ↦ (hGa x).cexp)
      (fun z _ ↦ (Complex.continuous_exp.measurable.comp (hGm z)).stronglyMeasurable)
      (fun x z hz ↦ hGb x z hz) hdeg).congr
        (Filter.Eventually.of_forall fun x ↦ hcoef x α hα)
  have hL4c : ∀ α : σ →₀ ℕ, (∀ c, α c ≤ 4) →
      (∑ β ∈ Icc 0 (Finsupp.equivFunOnFinite.symm fun _ : σ ↦ 4),
        monomial β ((∑ n ∈ range (m + 1), ∑ v : Fin n → σ, C (((n.factorial : ℂ))⁻¹ *
          iteratedFDeriv ℂ n L 0 (fun l ↦ Pi.single (v l) 1)) * ∏ l, X (v l)).coeff β)).coeff α =
      (∑ n ∈ range (m + 1), ∑ v : Fin n → σ, C (((n.factorial : ℂ))⁻¹ *
        iteratedFDeriv ℂ n L 0 (fun l ↦ Pi.single (v l) 1)) * ∏ l, X (v l)).coeff α := by
    intro α hα
    have hmem : α ∈ Icc 0 (Finsupp.equivFunOnFinite.symm fun _ : σ ↦ 4) :=
      mem_Icc.2 ⟨Finsupp.le_def.2 fun _ ↦ Nat.zero_le _, Finsupp.le_def.2 hα⟩
    rw [coeff_sum (Icc 0 (Finsupp.equivFunOnFinite.symm fun _ : σ ↦ 4))]
    simp only [coeff_monomial]
    rw [sum_ite_eq', ite_eq_left hmem]
  have hP : ∀ α : σ →₀ ℕ, (∀ c, α c ≤ 4) →
      (∑ n ∈ range (m + 1), ∑ v : Fin n → σ, C (((n.factorial : ℂ))⁻¹ *
        iteratedFDeriv ℂ n Φ 0 (fun l ↦ Pi.single (v l) 1)) * ∏ l, X (v l)).coeff α =
          ∫ x,
        ((∏ c : σ, ∑ i ∈ range 5, monomial (Finsupp.single c i)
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
      (∑ β ∈ Icc 0 (Finsupp.equivFunOnFinite.symm fun _ : σ ↦ 4),
        monomial β ((∑ n ∈ range (m + 1), ∑ v : Fin n → σ, C (((n.factorial : ℂ))⁻¹ *
          iteratedFDeriv ℂ n L 0 (fun l ↦ Pi.single (v l) 1)) * ∏ l, X (v l)).coeff β)).coeff α
        := by
    intro α hα
    rw [hL4c α hα]
    exact coeff_taylor_eq_integral_coeff_freeJet_add_of_smallFieldRepresentation hsf hΦ htx hΦa
      hLa hGa hGm hρ hρx hGb hG0 hℓ₀0 hw hℓ₀ hm hm' hα
  have hmain := norm_tensorFunctional_le_of_integral hμ1 hlp hr.le hl _ hφv hφl hφA _
    (fun x c ↦ vars_sum_expPoly_cauchyJet_subset c (fun s ↦ w c s x) m m') _
    (fun x S hS ↦ (weightedCoeffNorm_mixedJet_le_of_mixedLogarithm (hmix x) hϖ htx (hGa x)
      (hGc x) hκ0 hκ1 hjet hr.le hrx m m' S hS).2.2) hκ0 hκ1 hs0
    (fun x c ↦ (weightedCoeffNorm_sum_expPoly_cauchyJet_le c hR0 (hw1 x c) (hw1M x c) hM1 hr.le
      hrR m m').trans hM₁)
    (fun x S hS ↦ (weightedCoeffNorm_mixedJet_le_of_mixedLogarithm (hmix x) hϖ htx (hGa x)
      (hGc x) hκ0 hκ1 hjet hr.le hrx m m' S hS).2.1) hsmall hν _ hL4 hQ hP
  have hD : 0 ≤ (d.factorial : ℝ) / r ^ d := div_nonneg hfac (pow_nonneg hr.le _)
  have he : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have hκs : 0 ≤ κ ^ s := Real.rpow_nonneg hκ0 s
  refine ⟨hmain.trans_eq (by rw [mul_comm (Real.exp 1) 2]), pow_le_pow_left₀ ?_ ?_ _⟩
  · exact mul_nonneg hD (add_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (Real.exp_pos 1).le) hκs) hν)
  · have h3 := mul_le_mul_of_nonneg_right he.le hκs
    calc (d.factorial : ℝ) / r ^ d * (2 * Real.exp 1 * κ ^ s + ν)
        ≤ (d.factorial : ℝ) / r ^ d * (8 * κ ^ s) :=
          mul_le_mul_of_nonneg_left (by linarith) hD
      _ = 8 * (d.factorial : ℝ) / r ^ d * κ ^ s := by ring

end AbelianGauge
