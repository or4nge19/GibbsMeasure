/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeDivergence
public import GibbsMeasure.Mathlib.Analysis.Analytic.RemainderLipschitz

/-!
# The remainder of a gauge-transformed field is Lipschitz in the gauge transformation

T. Bałaban, CMP 99 (1985), 75, (1.81)–(1.89): for small `λ` and `A₁` there is `A′` with
`e^{iA′} U = e^{-iλ} · (e^{iA₁} U)` on every link and `‖A′‖ ≤ 2 (‖A₁‖ + ‖D(U)λ‖)`, and the remainder
`𝔉₃ = δ_U A′ - Ad(e^{-iλ}) δ_U A₁ + g(λ) δ_U (D(U)λ)` is a sum of link remainders. Each link
remainder is analytic and vanishes to second order in `(A₁, D(U)λ)`, so by
`norm_sub_le_of_norm_le_add_mul_norm` it is Lipschitz in `(λ, D(U)λ)` with constants `τ²` and `τ`,
`τ` the size of `A₁` and `D(U)λ` at the link: the Lipschitz estimate of the contraction in
Proposition 5. No new carrier: the statements are on `linkChart`, `backgroundDivergence` and
`gaugeDirection`.

## Main results

* `exists_twistField_eq_gaugeTransform_and_norm_le`: the gauge-transformed field and its bound;
* `exists_backgroundDivergence_gaugeTransform_eq_sum`: `𝔉₃` as a sum of link remainders;
* `exists_norm_linkChart_remainder_sub_le`, `exists_norm_linkChart_remainder_in_sub_le`: the link
  remainders are Lipschitz;
* `exists_norm_backgroundDivergence_gaugeTransform_sub_sub_le` and its weighted form: `𝔉₃` is
  Lipschitz in `λ`.
-/

@[expose] public section

open Complex NormedSpace

namespace LatticeGauge

variable {A : Type*} [CStarAlgebra A]

variable (A) in
/-- **The link chart is analytic near the flat field**: for some `δ > 0`,
`(x, y) ↦ linkChart (-x) a (-y)` is analytic at every `‖a‖, ‖x‖, ‖y‖ < δ`. -/
theorem exists_analyticAt_linkChart : ∃ δ > 0, ∀ a x y : A, ‖a‖ < δ → ‖x‖ < δ → ‖y‖ < δ →
    AnalyticAt ℂ (fun p : A × A ↦ linkChart (-p.1) a (-p.2)) (x, y) := by
  obtain ⟨ρL, hρL, hanL, -⟩ := exists_ball_localLog A
  obtain ⟨δ, hδ, hc⟩ := Metric.tendsto_nhds_nhds.1 (tendsto_conjExp (A := A)) ρL hρL
  refine ⟨δ, hδ, fun a x y ha hx hy ↦ ?_⟩
  have hm : AnalyticAt ℂ (fun p : A × A ↦ ((-p.1, a, -p.2) : A × A × A)) (x, y) :=
    analyticAt_fst.neg.prod (analyticAt_const.prod analyticAt_snd.neg)
  have he : AnalyticAt ℂ (fun p : A × A ↦ conjExp (-p.1) a (-p.2)) (x, y) :=
    (analyticAt_conjExp (-x, a, -y)).comp_of_eq hm rfl
  have hq : dist ((-x, a, -y) : A × A × A) 0 < δ := by
    rw [dist_zero_right, Prod.norm_mk, Prod.norm_mk, norm_neg, norm_neg]
    exact max_lt hx (max_lt ha hy)
  have hl : AnalyticAt ℂ (localLog ℂ A) (conjExp (-x) a (-y)) :=
    hanL _ (Metric.mem_ball.2 (hc hq))
  exact ((hl.comp_of_eq he rfl).const_smul (c := I)).neg

/-- The adjoint coefficient `e^{-is} a e^{is}` and the pure-gauge coefficient `g(s) v` of the
link chart are analytic in `(s, v)` everywhere. -/
theorem analyticAt_exp_I_conj_and_fderiv_linkChart (a : A) (q : A × A) :
    AnalyticAt ℂ (fun p : A × A ↦ exp (-(I • p.1)) * a * exp (I • p.1)) q ∧
      AnalyticAt ℂ (fun p : A × A ↦
        fderiv ℂ (fun h ↦ linkChart (-p.1) 0 (-(p.1 + h))) 0 p.2) q := by
  have h₁ : AnalyticAt ℂ (fun p : A × A ↦ -(I • p.1)) q :=
    (-(I • ContinuousLinearMap.fst ℂ A A)).analyticAt q
  have h₂ : AnalyticAt ℂ (fun p : A × A ↦ I • p.1) q :=
    (I • ContinuousLinearMap.fst ℂ A A).analyticAt q
  refine ⟨(((exp_analytic (𝕂 := ℂ) _).comp h₁).mul analyticAt_const).mul
    ((exp_analytic (𝕂 := ℂ) _).comp h₂), ?_⟩
  exact AnalyticAt.comp₂ (h := fun r : (A →L[ℂ] A) × A ↦ r.1 r.2)
    ((ContinuousLinearMap.id ℂ (A →L[ℂ] A)).analyticAt_bilinear _)
    ((analyticAt_fderiv_linkChart_zero q.1).comp analyticAt_fst) analyticAt_snd

variable (A) in
/-- **The outgoing remainder of the link chart is Lipschitz**: there are `ρ > 0` and `C ≥ 0`,
depending on `A` only, such that
`R(s, v) = linkChart (-s) a (-(s + v)) - e^{-is} a e^{is} - g(s) v` obeys
`‖R(s, v) - R(s', v')‖ ≤ C (τ² ‖s - s'‖ + τ ‖v - v'‖)`, `τ = ‖a‖ + ‖v‖ + ‖v'‖`, for
`‖s‖, ‖s'‖, τ ≤ ρ`. -/
theorem exists_norm_linkChart_remainder_sub_le : ∃ ρ > 0, ∃ C ≥ 0, ∀ a s s' v v' : A,
    ‖s‖ ≤ ρ → ‖s'‖ ≤ ρ → ‖a‖ + ‖v‖ + ‖v'‖ ≤ ρ →
    ‖(linkChart (-s) a (-(s + v)) - exp (-(I • s)) * a * exp (I • s) -
        fderiv ℂ (fun h ↦ linkChart (-s) 0 (-(s + h))) 0 v) -
      (linkChart (-s') a (-(s' + v')) - exp (-(I • s')) * a * exp (I • s') -
        fderiv ℂ (fun h ↦ linkChart (-s') 0 (-(s' + h))) 0 v')‖ ≤
      C * ((‖a‖ + ‖v‖ + ‖v'‖) ^ 2 * ‖s - s'‖ + (‖a‖ + ‖v‖ + ‖v'‖) * ‖v - v'‖) := by
  obtain ⟨ρ₁, hρ₁, C₁, hC₁, hrem⟩ := exists_norm_linkChart_sub_conj_sub_fderiv_le (A := A)
  obtain ⟨δ, hδ, han⟩ := exists_analyticAt_linkChart A
  obtain ⟨ρ₀, hρ₀e⟩ : ∃ ρ₀, ρ₀ = min ρ₁ δ / 2 := ⟨_, rfl⟩
  have hρ₀ : 0 < ρ₀ := by rw [hρ₀e]; exact half_pos (lt_min hρ₁ hδ)
  have h1 : ρ₀ ≤ ρ₁ / 2 := by rw [hρ₀e]; linarith [min_le_left ρ₁ δ]
  have h2 : ρ₀ ≤ δ / 2 := by rw [hρ₀e]; linarith [min_le_right ρ₁ δ]
  refine ⟨ρ₀ / 4, by positivity, 6 * C₁ * (4 / ρ₀ + 1),
    mul_nonneg (mul_nonneg (by norm_num) hC₁) (by positivity), ?_⟩
  intro a s s' v v' hs hs' hτ
  have hna := norm_nonneg a
  have hnv := norm_nonneg v
  have hnv' := norm_nonneg v'
  have hΦ : ∀ (σ w : A), ‖σ‖ < ρ₀ → ‖w‖ < ρ₀ → AnalyticAt ℂ (fun p : A × A ↦
      linkChart (-p.1) a (-(p.1 + p.2)) - exp (-(I • p.1)) * a * exp (I • p.1) -
        fderiv ℂ (fun h ↦ linkChart (-p.1) 0 (-(p.1 + h))) 0 p.2) (σ, w) := by
    intro σ w hσ hw
    have hσw := norm_add_le σ w
    have hK := han a σ (σ + w) (by linarith) (by linarith) (by linarith)
    have hlin : AnalyticAt ℂ (fun p : A × A ↦ (p.1, p.1 + p.2)) (σ, w) :=
      analyticAt_fst.prod (analyticAt_fst.add analyticAt_snd)
    have h0 := analyticAt_exp_I_conj_and_fderiv_linkChart a (σ, w)
    exact ((hK.comp_of_eq hlin rfl).sub h0.1).sub h0.2
  have key := norm_sub_le_of_norm_le_add_mul_norm (v := v) (v' := v') hρ₀ hC₁ hna hΦ
    (fun σ w hσ hw ↦ (hrem σ w a (by linarith) (by linarith) (by linarith)).trans
      (le_of_eq (by ring))) hs hs' (by linarith)
  have e1 : 0 ≤ (‖a‖ + ‖v‖ + ‖v'‖) ^ 2 * ‖s - s'‖ := by positivity
  have e2 : 0 ≤ 4 / ρ₀ * ((‖a‖ + ‖v‖ + ‖v'‖) * ‖v - v'‖) := by positivity
  have hq : 4 * (‖a‖ + ‖v‖ + ‖v'‖) ^ 2 / ρ₀ * ‖s - s'‖ + (‖a‖ + ‖v‖ + ‖v'‖) * ‖v - v'‖ ≤
      (4 / ρ₀ + 1) * ((‖a‖ + ‖v‖ + ‖v'‖) ^ 2 * ‖s - s'‖ +
        (‖a‖ + ‖v‖ + ‖v'‖) * ‖v - v'‖) := by
    have e3 : 4 * (‖a‖ + ‖v‖ + ‖v'‖) ^ 2 / ρ₀ * ‖s - s'‖ =
        4 / ρ₀ * ((‖a‖ + ‖v‖ + ‖v'‖) ^ 2 * ‖s - s'‖) := by ring
    rw [e3]
    nlinarith
  exact key.trans ((mul_le_mul_of_nonneg_left hq (mul_nonneg (by norm_num) hC₁)).trans
    (le_of_eq (by ring)))

variable (A) in
/-- **The incoming remainder of the link chart is Lipschitz**: there are `ρ > 0` and `C ≥ 0`,
depending on `A` only, such that
`R(t, v) = linkChart (-(t - v)) a (-t) - e^{-it} a e^{it} - g(t) v` obeys
`‖R(t, v) - R(t', v')‖ ≤ C (τ² ‖t - t'‖ + τ ‖v - v'‖)`, `τ = ‖a‖ + ‖v‖ + ‖v'‖`, for
`‖t‖, ‖t'‖, τ ≤ ρ`. -/
theorem exists_norm_linkChart_remainder_in_sub_le : ∃ ρ > 0, ∃ C ≥ 0, ∀ a t t' v v' : A,
    ‖t‖ ≤ ρ → ‖t'‖ ≤ ρ → ‖a‖ + ‖v‖ + ‖v'‖ ≤ ρ →
    ‖(linkChart (-(t - v)) a (-t) - exp (-(I • t)) * a * exp (I • t) -
        fderiv ℂ (fun h ↦ linkChart (-t) 0 (-(t + h))) 0 v) -
      (linkChart (-(t' - v')) a (-t') - exp (-(I • t')) * a * exp (I • t') -
        fderiv ℂ (fun h ↦ linkChart (-t') 0 (-(t' + h))) 0 v')‖ ≤
      C * ((‖a‖ + ‖v‖ + ‖v'‖) ^ 2 * ‖t - t'‖ + (‖a‖ + ‖v‖ + ‖v'‖) * ‖v - v'‖) := by
  obtain ⟨ρ₁, hρ₁, C₁, hC₁, hrem⟩ := exists_norm_linkChart_sub_conj_sub_fderiv_le (A := A)
  obtain ⟨ρ₂, hρ₂, C₂, hC₂, hg⟩ := exists_norm_fderiv_linkChart_zero_sub_le (A := A)
  obtain ⟨δ, hδ, han⟩ := exists_analyticAt_linkChart A
  obtain ⟨ρ₀, hρ₀e⟩ : ∃ ρ₀, ρ₀ = min (min ρ₁ ρ₂) δ / 2 := ⟨_, rfl⟩
  have hm := min_le_left (min ρ₁ ρ₂) δ
  have hm1 := min_le_left ρ₁ ρ₂
  have hm2 := min_le_right ρ₁ ρ₂
  have hm3 := min_le_right (min ρ₁ ρ₂) δ
  have hρ₀ : 0 < ρ₀ := by rw [hρ₀e]; exact half_pos (lt_min (lt_min hρ₁ hρ₂) hδ)
  have h1 : ρ₀ ≤ ρ₁ / 2 := by rw [hρ₀e]; linarith
  have h2 : ρ₀ ≤ ρ₂ / 2 := by rw [hρ₀e]; linarith
  have h3 : ρ₀ ≤ δ / 2 := by rw [hρ₀e]; linarith
  obtain ⟨K, hKe⟩ : ∃ K, K = C₁ + 2 * Real.exp (2 * ρ₁) + C₂ := ⟨_, rfl⟩
  have hK : 0 ≤ K := by rw [hKe]; have := Real.exp_pos (2 * ρ₁); linarith
  refine ⟨ρ₀ / 4, by positivity, 6 * K * (4 / ρ₀ + 1),
    mul_nonneg (mul_nonneg (by norm_num) hK) (by positivity), ?_⟩
  intro a t t' v v' ht ht' hτ
  have hna := norm_nonneg a
  have hnv := norm_nonneg v
  have hnv' := norm_nonneg v'
  have hΦ : ∀ (σ w : A), ‖σ‖ < ρ₀ → ‖w‖ < ρ₀ → AnalyticAt ℂ (fun p : A × A ↦
      linkChart (-(p.1 - p.2)) a (-p.1) - exp (-(I • p.1)) * a * exp (I • p.1) -
        fderiv ℂ (fun h ↦ linkChart (-p.1) 0 (-(p.1 + h))) 0 p.2) (σ, w) := by
    intro σ w hσ hw
    have hσw := norm_sub_le σ w
    have hK' := han a (σ - w) σ (by linarith) (by linarith) (by linarith)
    have hlin : AnalyticAt ℂ (fun p : A × A ↦ (p.1 - p.2, p.1)) (σ, w) :=
      (analyticAt_fst.sub analyticAt_snd).prod analyticAt_fst
    have h0 := analyticAt_exp_I_conj_and_fderiv_linkChart a (σ, w)
    exact ((hK'.comp_of_eq hlin rfl).sub h0.1).sub h0.2
  have hM : ∀ (σ w : A), ‖σ‖ < ρ₀ → ‖w‖ < ρ₀ →
      ‖linkChart (-(σ - w)) a (-σ) - exp (-(I • σ)) * a * exp (I • σ) -
        fderiv ℂ (fun h ↦ linkChart (-σ) 0 (-(σ + h))) 0 w‖ ≤ K * ((‖a‖ + ‖w‖) * ‖w‖) := by
    intro σ w hσ hw
    have hσw := norm_sub_le σ w
    have hnw := norm_nonneg w
    have hR := hrem (σ - w) w a (by linarith) (by linarith) (by linarith)
    rw [sub_add_cancel] at hR
    have hAd := norm_exp_I_conj_sub_le (σ - w) σ a
    rw [sub_sub_cancel_left, norm_neg] at hAd
    have hG := (hg (σ - w) (by linarith)).2 σ (by linarith)
    rw [sub_sub_cancel_left, norm_neg] at hG
    have hGw := ContinuousLinearMap.le_opNorm
      (fderiv ℂ (fun h ↦ linkChart (-(σ - w)) 0 (-((σ - w) + h))) 0 -
        fderiv ℂ (fun h ↦ linkChart (-σ) 0 (-(σ + h))) 0) w
    have hmax : 2 * Real.exp (2 * max ‖σ - w‖ ‖σ‖) ≤ 2 * Real.exp (2 * ρ₁) := by
      have : max ‖σ - w‖ ‖σ‖ ≤ ρ₁ := max_le (by linarith) (by linarith)
      gcongr
    have hsplit : linkChart (-(σ - w)) a (-σ) - exp (-(I • σ)) * a * exp (I • σ) -
        fderiv ℂ (fun h ↦ linkChart (-σ) 0 (-(σ + h))) 0 w =
      (linkChart (-(σ - w)) a (-σ) - exp (-(I • (σ - w))) * a * exp (I • (σ - w)) -
        fderiv ℂ (fun h ↦ linkChart (-(σ - w)) 0 (-((σ - w) + h))) 0 w) +
      (exp (-(I • (σ - w))) * a * exp (I • (σ - w)) - exp (-(I • σ)) * a * exp (I • σ)) +
      (fderiv ℂ (fun h ↦ linkChart (-(σ - w)) 0 (-((σ - w) + h))) 0 -
        fderiv ℂ (fun h ↦ linkChart (-σ) 0 (-(σ + h))) 0) w := by
      rw [_root_.sub_apply]
      abel
    rw [hsplit]
    refine norm_add₃_le.trans ?_
    have hb2 : 2 * Real.exp (2 * max ‖σ - w‖ ‖σ‖) * ‖w‖ * ‖a‖ ≤
        2 * Real.exp (2 * ρ₁) * ((‖a‖ + ‖w‖) * ‖w‖) := by
      have : ‖w‖ * ‖a‖ ≤ (‖a‖ + ‖w‖) * ‖w‖ := by nlinarith
      rw [mul_assoc (2 * Real.exp (2 * max ‖σ - w‖ ‖σ‖))]
      exact mul_le_mul hmax this (by positivity) (by positivity)
    have hb3 : ‖(fderiv ℂ (fun h ↦ linkChart (-(σ - w)) 0 (-((σ - w) + h))) 0 -
        fderiv ℂ (fun h ↦ linkChart (-σ) 0 (-(σ + h))) 0) w‖ ≤ C₂ * ((‖a‖ + ‖w‖) * ‖w‖) := by
      refine hGw.trans ?_
      have : ‖w‖ * ‖w‖ ≤ (‖a‖ + ‖w‖) * ‖w‖ := by nlinarith
      calc _ ≤ C₂ * ‖w‖ * ‖w‖ := mul_le_mul_of_nonneg_right hG hnw
        _ = C₂ * (‖w‖ * ‖w‖) := by ring
        _ ≤ C₂ * ((‖a‖ + ‖w‖) * ‖w‖) := mul_le_mul_of_nonneg_left this hC₂
    have hb1 : C₁ * (‖a‖ * ‖w‖ + ‖w‖ ^ 2) = C₁ * ((‖a‖ + ‖w‖) * ‖w‖) := by ring
    rw [hKe]
    linarith [hAd.trans hb2]
  have key := norm_sub_le_of_norm_le_add_mul_norm (v := v) (v' := v') hρ₀ hK hna hΦ hM ht ht'
    (by linarith)
  have e1 : 0 ≤ (‖a‖ + ‖v‖ + ‖v'‖) ^ 2 * ‖t - t'‖ := by positivity
  have e2 : 0 ≤ 4 / ρ₀ * ((‖a‖ + ‖v‖ + ‖v'‖) * ‖v - v'‖) := by positivity
  have hq : 4 * (‖a‖ + ‖v‖ + ‖v'‖) ^ 2 / ρ₀ * ‖t - t'‖ + (‖a‖ + ‖v‖ + ‖v'‖) * ‖v - v'‖ ≤
      (4 / ρ₀ + 1) * ((‖a‖ + ‖v‖ + ‖v'‖) ^ 2 * ‖t - t'‖ +
        (‖a‖ + ‖v‖ + ‖v'‖) * ‖v - v'‖) := by
    have e3 : 4 * (‖a‖ + ‖v‖ + ‖v'‖) ^ 2 / ρ₀ * ‖t - t'‖ =
        4 / ρ₀ * ((‖a‖ + ‖v‖ + ‖v'‖) ^ 2 * ‖t - t'‖) := by ring
    rw [e3]
    nlinarith
  exact key.trans ((mul_le_mul_of_nonneg_left hq (mul_nonneg (by norm_num) hK)).trans
    (le_of_eq (by ring)))

/-- The product `e^{-is} (e^{ia₁} w) e^{it} w⋆` is `conjExp (-s) a₁ (-(w t w⋆))`. -/
theorem mul_exp_I_smul_mul_star_eq_conjExp (w : unitary A) (a₁ s t : A) :
    exp (-(I • s)) * (exp (I • a₁) * (w : A)) * exp (I • t) * star (w : A) =
      conjExp (-s) a₁ (-(unitaryConj w t)) := by
  rw [conjExp, smul_neg, smul_neg, neg_neg, ← unitaryConj_smul_complex, exp_unitaryConj]
  simp only [mul_assoc]

variable (A) in
/-- **The gauge-transformed field exists, with its bound** (CMP 99a (1.81) and (1.86)): there is
`ρ > 0`, depending on `A` only, such that for `‖λ‖, ‖A₁‖ ≤ ρ` there is a Hermitian `A′` with
`e^{iA′} U = e^{-iλ} · (e^{iA₁} U)` on every link and `‖A′(l)‖ ≤ 2 (‖A₁(l)‖ + ‖(D(U)λ)(l)‖)`. -/
theorem exists_twistField_eq_gaugeTransform_and_norm_le : ∃ ρ > 0,
    ∀ {ι X : Type*} [AddCommGroup X] (e : ι → X) (W : LatticeLink X ι → unitary A)
      (A₁ : LatticeLink X ι → selfAdjoint A) (lam : X → selfAdjoint A),
      (∀ x, ‖(lam x : A)‖ ≤ ρ) → (∀ l, ‖(A₁ l : A)‖ ≤ ρ) →
      ∃ A' : LatticeLink X ι → selfAdjoint A,
        twistField W A' = gaugeTransform LatticeLink.site (LatticeLink.target e)
          (fun x ↦ selfAdjoint.expUnitary (-lam x)) (twistField W A₁) ∧
        ∀ l, ‖(A' l : A)‖ ≤ 2 * (‖(A₁ l : A)‖ + ‖(gaugeDirection e W lam l : A)‖) := by
  obtain ⟨ρE, hρE, CE, hCE, hexp⟩ := exists_norm_linkChart_expansion_of_link A
  obtain ⟨ρ₂, hρ₂, C₂, hC₂, hg⟩ := exists_norm_fderiv_linkChart_zero_sub_le (A := A)
  obtain ⟨δ, hδ, hc⟩ := Metric.tendsto_nhds_nhds.1 (tendsto_conjExp (A := A))
    (min 1 (ρE / 2)) (by positivity)
  obtain ⟨K, hKe⟩ : ∃ K, K = 2 * Real.exp 2 + 2 * CE + C₂ + 1 := ⟨_, rfl⟩
  have hK : 0 < K := by rw [hKe]; have := Real.exp_pos 2; linarith
  obtain ⟨ρ, hρe⟩ : ∃ ρ, ρ = min (min (δ / 2) (ρE / 2)) (min (min ρ₂ 1) (1 / K)) :=
    ⟨_, rfl⟩
  have hm1 := min_le_left (min (δ / 2) (ρE / 2)) (min (min ρ₂ 1) (1 / K))
  have hm2 := min_le_right (min (δ / 2) (ρE / 2)) (min (min ρ₂ 1) (1 / K))
  have hm3 := min_le_left (δ / 2) (ρE / 2)
  have hm4 := min_le_right (δ / 2) (ρE / 2)
  have hm5 := min_le_left (min ρ₂ 1) (1 / K)
  have hm6 := min_le_right (min ρ₂ 1) (1 / K)
  have hm7 := min_le_left ρ₂ 1
  have hm8 := min_le_right ρ₂ 1
  have hρ : 0 < ρ := by rw [hρe]; positivity
  refine ⟨ρ, hρ, ?_⟩
  intro ι X _ e W A₁ lam hlam hA₁
  obtain ⟨G, hG⟩ : ∃ G : LatticeLink X ι → unitary A, G = gaugeTransform LatticeLink.site
      (LatticeLink.target e) (fun x ↦ selfAdjoint.expUnitary (-lam x)) (twistField W A₁) :=
    ⟨_, rfl⟩
  have hrel (l : LatticeLink X ι) : ((G l * (W l)⁻¹ : unitary A) : A) =
      conjExp (-(lam l.site : A)) (A₁ l : A) (-(unitaryConj (W l) (lam (l.target e) : A))) := by
    have h1 : ((G l * (W l)⁻¹ : unitary A) : A) = exp (I • -(lam l.site : A)) *
        (exp (I • (A₁ l : A)) * (W l : A)) * star (exp (I • -(lam (l.target e) : A))) *
          star (W l : A) := by
      rw [hG]; rfl
    have ht : star (exp (I • -(lam (l.target e) : A))) = exp (I • (lam (l.target e) : A)) := by
      rw [star_exp, star_smul, star_neg, selfAdjoint.star_val_eq, Complex.star_def,
        Complex.conj_I, neg_smul, smul_neg, neg_neg]
    rw [h1, ht, smul_neg]
    exact mul_exp_I_smul_mul_star_eq_conjExp (W l) _ _ _
  have hsmall (l : LatticeLink X ι) :
      ‖((G l * (W l)⁻¹ : unitary A) : A) - 1‖ < min 1 (ρE / 2) := by
    have hq : dist ((-(lam l.site : A), (A₁ l : A),
        -(unitaryConj (W l) (lam (l.target e) : A))) : A × A × A) 0 < δ := by
      rw [dist_zero_right, Prod.norm_mk, Prod.norm_mk, norm_neg, norm_neg,
        norm_unitaryConj_apply]
      exact max_lt (by linarith [hlam l.site])
        (max_lt (by linarith [hA₁ l]) (by linarith [hlam (l.target e)]))
    rw [hrel, ← dist_eq_norm]
    exact hc hq
  have hlt2 (l : LatticeLink X ι) : ‖((G l * (W l)⁻¹ : unitary A) : A) - 1‖ < 2 :=
    (hsmall l).trans_le ((min_le_left _ _).trans (by norm_num))
  obtain ⟨A', hA'⟩ : ∃ A' : LatticeLink X ι → selfAdjoint A,
      A' = fun l ↦ Unitary.argSelfAdjoint (G l * (W l)⁻¹) := ⟨_, rfl⟩
  have hexpA (l : LatticeLink X ι) : selfAdjoint.expUnitary (A' l) = G l * (W l)⁻¹ := by
    rw [hA']
    exact expUnitary_argSelfAdjoint (hlt2 l)
  have htw : twistField W A' = gaugeTransform LatticeLink.site (LatticeLink.target e)
      (fun x ↦ selfAdjoint.expUnitary (-lam x)) (twistField W A₁) := by
    rw [← hG]
    funext l
    change selfAdjoint.expUnitary (A' l) * W l = G l
    rw [hexpA, inv_mul_cancel_right]
  refine ⟨A', htw, fun l ↦ ?_⟩
  have hL := exp_I_smul_mul_eq_of_twistField_eq_gaugeTransform e W htw l
  have hsρ := hlam l.site
  have htρ := hlam (l.target e)
  have haρ := hA₁ l
  have hv : ‖unitaryConj (W l) (lam (l.target e) : A) - (lam l.site : A)‖ =
      ‖(gaugeDirection e W lam l : A)‖ := by
    rw [coe_gaugeDirection_apply, ← norm_neg, neg_sub, unitaryConj_apply]
  have hvρ : ‖unitaryConj (W l) (lam (l.target e) : A) - (lam l.site : A)‖ ≤ 2 * ρ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_unitaryConj_apply]
    linarith
  have hA'b : ‖(A' l : A)‖ ≤ ρE := by
    have h := Unitary.norm_argSelfAdjoint_le_mul_norm_sub_one (G l * (W l)⁻¹)
    have h2 := hsmall l
    have h3 := min_le_right (1 : ℝ) (ρE / 2)
    have h4 := mul_le_mul_of_nonneg_right Real.pi_le_four
      (norm_nonneg (((G l * (W l)⁻¹ : unitary A) : A) - 1))
    rw [hA']
    exact h.trans (by linarith)
  have hE := (hexp (W l) (A' l) (A₁ l) (lam l.site) (lam (l.target e)) hL hA'b
    (by linarith) (by linarith) (by linarith) (by linarith)).1
  have hgs := (hg (lam l.site : A) (by linarith)).1
  have hAd := norm_exp_I_conj_sub_le (lam l.site : A) 0 (A₁ l : A)
  simp only [smul_zero, neg_zero, NormedSpace.exp_zero, one_mul, mul_one, sub_zero,
    norm_zero] at hAd
  obtain ⟨N, hN⟩ : ∃ N, N = ‖(A₁ l : A)‖ +
      ‖unitaryConj (W l) (lam (l.target e) : A) - (lam l.site : A)‖ := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by rw [hN]; positivity
  have hρ1 : ρ ≤ 1 := by linarith
  have hmax : Real.exp (2 * max ‖(lam l.site : A)‖ 0) ≤ Real.exp 2 :=
    Real.exp_le_exp.2 (by have := max_le (hsρ.trans hρ1) zero_le_one; linarith)
  have ka : ‖(A₁ l : A)‖ ≤ N := by rw [hN]; exact le_add_of_nonneg_right (norm_nonneg _)
  have kv : ‖unitaryConj (W l) (lam (l.target e) : A) - (lam l.site : A)‖ ≤ N := by
    rw [hN]; exact le_add_of_nonneg_left (norm_nonneg _)
  have F3 : ‖exp (-(I • (lam l.site : A))) * (A₁ l : A) * exp (I • (lam l.site : A))‖ ≤
      ‖(A₁ l : A)‖ + 2 * Real.exp 2 * ρ * N := by
    have k1 : 2 * Real.exp (2 * max ‖(lam l.site : A)‖ 0) * ‖(lam l.site : A)‖ *
        ‖(A₁ l : A)‖ ≤ 2 * Real.exp 2 * ρ * N :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hmax zero_le_two) hsρ
        (norm_nonneg _) (by positivity)) ka (norm_nonneg _) (by positivity)
    have k2 := norm_sub_norm_le (exp (-(I • (lam l.site : A))) * (A₁ l : A) *
      exp (I • (lam l.site : A))) (A₁ l : A)
    linarith
  have F4 : ‖fderiv ℂ (fun h ↦ linkChart (-(lam l.site : A)) 0 (-((lam l.site : A) + h))) 0
      (unitaryConj (W l) (lam (l.target e) : A) - (lam l.site : A))‖ ≤
      ‖unitaryConj (W l) (lam (l.target e) : A) - (lam l.site : A)‖ + C₂ * ρ * N := by
    have k1 := (fderiv ℂ (fun h ↦ linkChart (-(lam l.site : A)) 0
      (-((lam l.site : A) + h))) 0 - ContinuousLinearMap.id ℂ A).le_opNorm
      (unitaryConj (W l) (lam (l.target e) : A) - (lam l.site : A))
    rw [_root_.sub_apply, ContinuousLinearMap.id_apply] at k1
    have k2 := norm_sub_norm_le (fderiv ℂ (fun h ↦ linkChart (-(lam l.site : A)) 0
      (-((lam l.site : A) + h))) 0 (unitaryConj (W l) (lam (l.target e) : A) -
        (lam l.site : A))) (unitaryConj (W l) (lam (l.target e) : A) - (lam l.site : A))
    have k3 : C₂ * ‖(lam l.site : A)‖ *
        ‖unitaryConj (W l) (lam (l.target e) : A) - (lam l.site : A)‖ ≤ C₂ * ρ * N :=
      mul_le_mul (mul_le_mul_of_nonneg_left hsρ hC₂) kv (norm_nonneg _)
        (mul_nonneg hC₂ hρ.le)
    have k4 := mul_le_mul_of_nonneg_right hgs (norm_nonneg
      (unitaryConj (W l) (lam (l.target e) : A) - (lam l.site : A)))
    linarith
  have F1 : CE * ((‖(A₁ l : A)‖ +
      ‖unitaryConj (W l) (lam (l.target e) : A) - (lam l.site : A)‖) *
        ‖unitaryConj (W l) (lam (l.target e) : A) - (lam l.site : A)‖) ≤
      2 * CE * ρ * N := by
    rw [← hN]
    have := mul_le_mul_of_nonneg_left hvρ (mul_nonneg hCE hN0)
    linarith
  have tri (x y z : A) : ‖x‖ ≤ ‖x - y - z‖ + ‖y‖ + ‖z‖ := by
    calc ‖x‖ = ‖x - y - z + y + z‖ := by congr 1; abel
      _ ≤ _ := norm_add₃_le
  have F0 := tri (A' l : A)
    (exp (-(I • (lam l.site : A))) * (A₁ l : A) * exp (I • (lam l.site : A)))
    (fderiv ℂ (fun h ↦ linkChart (-(lam l.site : A)) 0 (-((lam l.site : A) + h))) 0
      (unitaryConj (W l) (lam (l.target e) : A) - (lam l.site : A)))
  have hρK : ρ * K ≤ 1 := by
    have h := (show ρ ≤ 1 / K by linarith)
    rwa [le_div_iff₀ hK] at h
  have f1 := mul_le_mul_of_nonneg_right hρK hN0
  rw [hKe] at f1
  have f2 := mul_nonneg hρ.le hN0
  rw [← hv]
  linarith

variable (A) in
/-- **Both charts of a small link solution are link charts**: there is `r > 0`, depending on `A`
only, such that from `e^{ia′} w = e^{-is} (e^{ia₁} w) e^{it}` with `‖a′‖ < r`,
`a′ = linkChart (-s) a₁ (-(s + v))`, `v = w t w⋆ - s`, and
`w⋆ a′ w = linkChart (-(t - v′)) (w⋆ a₁ w) (-t)`, `v′ = t - w⋆ s w`. -/
theorem exists_eq_linkChart_of_link : ∃ r > 0, ∀ (w : unitary A) (a' a₁ s t : A),
    exp (I • a') * (w : A) = exp (-(I • s)) * (exp (I • a₁) * (w : A)) * exp (I • t) →
    ‖a'‖ < r → a' = linkChart (-s) a₁ (-(s + (unitaryConj w t - s))) ∧
      unitaryConj w⁻¹ a' =
        linkChart (-(t - (t - unitaryConj w⁻¹ s))) (unitaryConj w⁻¹ a₁) (-t) := by
  obtain ⟨r, hr, hlog⟩ := exists_eq_linkChart_of_exp_eq_conjExp A
  refine ⟨r, hr, fun w a' a₁ s t hl ha' ↦ ⟨?_, ?_⟩⟩
  · refine hlog a' _ _ _ ha' ?_
    rw [exp_I_smul_eq_conjExp_of_link hl, add_sub_cancel]
  · refine hlog _ _ _ _ ((norm_unitaryConj_apply w⁻¹ a').trans_lt ha') ?_
    rw [exp_I_smul_unitaryConj_inv_eq_conjExp_of_link hl, sub_sub_cancel]

/-- The gauge direction on the link `⟨y, μ⟩` and its pull-back by the link:
`D(U)λ = -(Ad U λ(y + e_μ) - λ(y))` and `Ad U⁻¹ (D(U)λ) = -(λ(y + e_μ) - Ad U⁻¹ λ(y))`. -/
theorem coe_gaugeDirection_eq_neg_and_unitaryConj_inv {ι X : Type*} [AddCommGroup X]
    (e : ι → X) (W : LatticeLink X ι → unitary A) (lam : X → selfAdjoint A) (y : X) (μ : ι) :
    (gaugeDirection e W lam ⟨y, μ⟩ : A) =
        -(unitaryConj (W ⟨y, μ⟩) (lam (y + e μ) : A) - (lam y : A)) ∧
      unitaryConj (W ⟨y, μ⟩)⁻¹ (gaugeDirection e W lam ⟨y, μ⟩ : A) =
        -((lam (y + e μ) : A) - unitaryConj (W ⟨y, μ⟩)⁻¹ (lam y : A)) := by
  have hg : (gaugeDirection e W lam ⟨y, μ⟩ : A) =
      -(unitaryConj (W ⟨y, μ⟩) (lam (y + e μ) : A) - (lam y : A)) := by
    simp only [coe_gaugeDirection_apply, unitaryConj_apply, neg_sub, LatticeLink.target]
  refine ⟨hg, ?_⟩
  rw [hg, map_neg, map_sub, unitaryConj_inv_unitaryConj]

/-- **Regrouping a divergence of differences**: for `E, E′ ∈ A` and `G : A →L[ℂ] A`,
`∑ (P₁ - P₂) - E (∑ (Q₁ - Q₂)) E′ + G (∑ (-u₁ - -u₂))` is the sum of
`(P₁ - E Q₁ E′ - G u₁) - (P₂ - E Q₂ E′ - G u₂)`. -/
theorem sum_sub_mul_sum_mul_add_sum_eq {κ : Type*} [Fintype κ] (E E' : A) (G : A →L[ℂ] A)
    (P₁ P₂ Q₁ Q₂ u₁ u₂ : κ → A) :
    (∑ μ, (P₁ μ - P₂ μ)) - E * (∑ μ, (Q₁ μ - Q₂ μ)) * E' + G (∑ μ, (-u₁ μ - -u₂ μ)) =
      ∑ μ, ((P₁ μ - E * Q₁ μ * E' - G (u₁ μ)) - (P₂ μ - E * Q₂ μ * E' - G (u₂ μ))) := by
  rw [Finset.mul_sum, Finset.sum_mul, map_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [map_sub, map_neg, map_neg, mul_sub, sub_mul]
  abel

variable (A) in
/-- **The remainder `𝔉₃` as a sum of link remainders** (CMP 99a (1.86)–(1.88)): there is `r > 0`,
depending on `A` only, such that if `e^{iA′} U = e^{-iλ} · (e^{iA₁} U)` on every link and
`‖A′‖ < r`, then at every site `x`, with `t = λ(x)`, `g(t)` the derivative of the link chart,
`v_in = t - Ad U⁻¹ λ(x - e_μ)` and `v_out = Ad U λ(x + e_μ) - t`,
`δ_U A′ - Ad(e^{-it}) δ_U A₁ + g(t) δ_U (D(U)λ)` is the sum over `μ` of the incoming remainder
`linkChart (-(t - v_in)) (Ad U⁻¹ A₁) (-t) - Ad(e^{-it}) (Ad U⁻¹ A₁) - g(t) v_in` minus the
outgoing remainder `linkChart (-t) A₁ (-(t + v_out)) - Ad(e^{-it}) A₁ - g(t) v_out`. -/
theorem exists_backgroundDivergence_gaugeTransform_eq_sum : ∃ r > 0,
    ∀ {ι X : Type*} [Fintype ι] [AddCommGroup X] (e : ι → X) (W : LatticeLink X ι → unitary A)
      (A₁ A' : LatticeLink X ι → selfAdjoint A) (lam : X → selfAdjoint A),
      twistField W A' = gaugeTransform LatticeLink.site (LatticeLink.target e)
        (fun x ↦ selfAdjoint.expUnitary (-lam x)) (twistField W A₁) →
      (∀ l, ‖(A' l : A)‖ < r) → ∀ x,
      backgroundDivergence e W A' x -
          exp (-(I • (lam x : A))) * backgroundDivergence e W A₁ x * exp (I • (lam x : A)) +
          fderiv ℂ (fun h ↦ linkChart (-(lam x : A)) 0 (-((lam x : A) + h))) 0
            (backgroundDivergence e W (gaugeDirection e W lam) x) =
        ∑ μ, ((linkChart (-((lam x : A) - ((lam x : A) -
              unitaryConj (W ⟨x - e μ, μ⟩)⁻¹ (lam (x - e μ) : A))))
            (unitaryConj (W ⟨x - e μ, μ⟩)⁻¹ (A₁ ⟨x - e μ, μ⟩ : A)) (-(lam x : A)) -
          exp (-(I • (lam x : A))) * unitaryConj (W ⟨x - e μ, μ⟩)⁻¹ (A₁ ⟨x - e μ, μ⟩ : A) *
            exp (I • (lam x : A)) -
          fderiv ℂ (fun h ↦ linkChart (-(lam x : A)) 0 (-((lam x : A) + h))) 0
            ((lam x : A) - unitaryConj (W ⟨x - e μ, μ⟩)⁻¹ (lam (x - e μ) : A))) -
        (linkChart (-(lam x : A)) (A₁ ⟨x, μ⟩ : A)
            (-((lam x : A) + (unitaryConj (W ⟨x, μ⟩) (lam (x + e μ) : A) - (lam x : A)))) -
          exp (-(I • (lam x : A))) * (A₁ ⟨x, μ⟩ : A) * exp (I • (lam x : A)) -
          fderiv ℂ (fun h ↦ linkChart (-(lam x : A)) 0 (-((lam x : A) + h))) 0
            (unitaryConj (W ⟨x, μ⟩) (lam (x + e μ) : A) - (lam x : A)))) := by
  obtain ⟨r, hr, hL1⟩ := exists_eq_linkChart_of_link A
  refine ⟨r, hr, ?_⟩
  intro ι X _ _ e W A₁ A' lam h hA' x
  have hin (μ : ι) : unitaryConj (W ⟨x - e μ, μ⟩)⁻¹ (A' ⟨x - e μ, μ⟩ : A) =
      linkChart (-((lam x : A) - ((lam x : A) -
          unitaryConj (W ⟨x - e μ, μ⟩)⁻¹ (lam (x - e μ) : A))))
        (unitaryConj (W ⟨x - e μ, μ⟩)⁻¹ (A₁ ⟨x - e μ, μ⟩ : A)) (-(lam x : A)) := by
    have hl := exp_I_smul_mul_eq_of_twistField_eq_gaugeTransform e W h ⟨x - e μ, μ⟩
    rw [show LatticeLink.target e ⟨x - e μ, μ⟩ = x from sub_add_cancel x (e μ)] at hl
    exact (hL1 _ _ _ _ _ hl (hA' _)).2
  have hout (μ : ι) : (A' ⟨x, μ⟩ : A) = linkChart (-(lam x : A)) (A₁ ⟨x, μ⟩ : A)
      (-((lam x : A) + (unitaryConj (W ⟨x, μ⟩) (lam (x + e μ) : A) - (lam x : A)))) :=
    (hL1 _ _ _ _ _ (exp_I_smul_mul_eq_of_twistField_eq_gaugeTransform e W h ⟨x, μ⟩) (hA' _)).1
  have hgin (μ : ι) :
      unitaryConj (W ⟨x - e μ, μ⟩)⁻¹ (gaugeDirection e W lam ⟨x - e μ, μ⟩ : A) =
        -((lam x : A) - unitaryConj (W ⟨x - e μ, μ⟩)⁻¹ (lam (x - e μ) : A)) := by
    have hg := (coe_gaugeDirection_eq_neg_and_unitaryConj_inv e W lam (x - e μ) μ).2
    rwa [sub_add_cancel] at hg
  have hgout (μ : ι) : (gaugeDirection e W lam ⟨x, μ⟩ : A) =
      -(unitaryConj (W ⟨x, μ⟩) (lam (x + e μ) : A) - (lam x : A)) :=
    (coe_gaugeDirection_eq_neg_and_unitaryConj_inv e W lam x μ).1
  simp only [backgroundDivergence_apply, hin, hout, hgin, hgout]
  exact sum_sub_mul_sum_mul_add_sum_eq _ _ _ _ _ _ _ _ _

variable (A) in
/-- **The remainder `𝔉₃` is Lipschitz in `λ`** (CMP 99a (1.86)–(1.89), the estimate behind
Proposition 5): there are `ρ > 0` and `C ≥ 0`, depending on `A` only, such that if
`e^{iA′ᵢ} U = e^{-iλᵢ} · (e^{iA₁} U)` on every link (`i = 1, 2`), with `‖λᵢ‖, ‖A′ᵢ‖ ≤ ρ` and
`τ(b) = ‖A₁(b)‖ + ‖(D(U)λ₁)(b)‖ + ‖(D(U)λ₂)(b)‖ ≤ ρ`, then at every site `x` the difference of
`δ_U A′ᵢ - Ad(e^{-iλᵢ}) δ_U A₁ + g(λᵢ) δ_U (D(U)λᵢ)` is at most `C` times the sum over the links
`b` at `x` of `τ(b)² ‖λ₁(x) - λ₂(x)‖ + τ(b) ‖(D(U)λ₁)(b) - (D(U)λ₂)(b)‖`. -/
theorem exists_norm_backgroundDivergence_gaugeTransform_sub_sub_le : ∃ ρ > 0, ∃ C ≥ 0,
    ∀ {ι X : Type*} [Fintype ι] [AddCommGroup X] (e : ι → X) (W : LatticeLink X ι → unitary A)
      (A₁ A'₁ A'₂ : LatticeLink X ι → selfAdjoint A) (lam₁ lam₂ : X → selfAdjoint A),
      twistField W A'₁ = gaugeTransform LatticeLink.site (LatticeLink.target e)
        (fun x ↦ selfAdjoint.expUnitary (-lam₁ x)) (twistField W A₁) →
      twistField W A'₂ = gaugeTransform LatticeLink.site (LatticeLink.target e)
        (fun x ↦ selfAdjoint.expUnitary (-lam₂ x)) (twistField W A₁) →
      (∀ x, ‖(lam₁ x : A)‖ ≤ ρ) → (∀ x, ‖(lam₂ x : A)‖ ≤ ρ) → (∀ l, ‖(A'₁ l : A)‖ ≤ ρ) →
      (∀ l, ‖(A'₂ l : A)‖ ≤ ρ) → (∀ l, ‖(A₁ l : A)‖ + ‖(gaugeDirection e W lam₁ l : A)‖ +
        ‖(gaugeDirection e W lam₂ l : A)‖ ≤ ρ) → ∀ x,
      ‖(backgroundDivergence e W A'₁ x -
          exp (-(I • (lam₁ x : A))) * backgroundDivergence e W A₁ x * exp (I • (lam₁ x : A)) +
          fderiv ℂ (fun h ↦ linkChart (-(lam₁ x : A)) 0 (-((lam₁ x : A) + h))) 0
            (backgroundDivergence e W (gaugeDirection e W lam₁) x)) -
        (backgroundDivergence e W A'₂ x -
          exp (-(I • (lam₂ x : A))) * backgroundDivergence e W A₁ x * exp (I • (lam₂ x : A)) +
          fderiv ℂ (fun h ↦ linkChart (-(lam₂ x : A)) 0 (-((lam₂ x : A) + h))) 0
            (backgroundDivergence e W (gaugeDirection e W lam₂) x))‖ ≤
        C * ∑ μ, (((‖(A₁ ⟨x - e μ, μ⟩ : A)‖ + ‖(gaugeDirection e W lam₁ ⟨x - e μ, μ⟩ : A)‖ +
              ‖(gaugeDirection e W lam₂ ⟨x - e μ, μ⟩ : A)‖) ^ 2 +
            (‖(A₁ ⟨x, μ⟩ : A)‖ + ‖(gaugeDirection e W lam₁ ⟨x, μ⟩ : A)‖ +
              ‖(gaugeDirection e W lam₂ ⟨x, μ⟩ : A)‖) ^ 2) * ‖(lam₁ x : A) - (lam₂ x : A)‖ +
          (‖(A₁ ⟨x - e μ, μ⟩ : A)‖ + ‖(gaugeDirection e W lam₁ ⟨x - e μ, μ⟩ : A)‖ +
              ‖(gaugeDirection e W lam₂ ⟨x - e μ, μ⟩ : A)‖) *
            ‖(gaugeDirection e W lam₁ ⟨x - e μ, μ⟩ : A) -
              (gaugeDirection e W lam₂ ⟨x - e μ, μ⟩ : A)‖ +
          (‖(A₁ ⟨x, μ⟩ : A)‖ + ‖(gaugeDirection e W lam₁ ⟨x, μ⟩ : A)‖ +
              ‖(gaugeDirection e W lam₂ ⟨x, μ⟩ : A)‖) *
            ‖(gaugeDirection e W lam₁ ⟨x, μ⟩ : A) - (gaugeDirection e W lam₂ ⟨x, μ⟩ : A)‖) := by
  obtain ⟨r, hr, hF⟩ := exists_backgroundDivergence_gaugeTransform_eq_sum A
  obtain ⟨ρo, hρo, Co, hCo, ho⟩ := exists_norm_linkChart_remainder_sub_le A
  obtain ⟨ρi, hρi, Ci, hCi, hi⟩ := exists_norm_linkChart_remainder_in_sub_le A
  have hm1 := min_le_left (r / 2) (min ρo ρi)
  have hm2 := min_le_right (r / 2) (min ρo ρi)
  have hm3 := min_le_left ρo ρi
  have hm4 := min_le_right ρo ρi
  refine ⟨min (r / 2) (min ρo ρi), by positivity, Co + Ci, by linarith, ?_⟩
  intro ι X _ _ e W A₁ A'₁ A'₂ lam₁ lam₂ h₁ h₂ hl₁ hl₂ hA₁' hA₂' hτ x
  rw [hF e W A₁ A'₁ lam₁ h₁ (fun l ↦ (hA₁' l).trans_lt (by linarith)) x,
    hF e W A₁ A'₂ lam₂ h₂ (fun l ↦ (hA₂' l).trans_lt (by linarith)) x,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun μ _ ↦ ?_)
  rw [sub_sub_sub_comm]
  have hgin (lam : X → selfAdjoint A) :
      unitaryConj (W ⟨x - e μ, μ⟩)⁻¹ (gaugeDirection e W lam ⟨x - e μ, μ⟩ : A) =
        -((lam x : A) - unitaryConj (W ⟨x - e μ, μ⟩)⁻¹ (lam (x - e μ) : A)) := by
    have hg := (coe_gaugeDirection_eq_neg_and_unitaryConj_inv e W lam (x - e μ) μ).2
    rwa [sub_add_cancel] at hg
  have hgout (lam : X → selfAdjoint A) : (gaugeDirection e W lam ⟨x, μ⟩ : A) =
      -(unitaryConj (W ⟨x, μ⟩) (lam (x + e μ) : A) - (lam x : A)) :=
    (coe_gaugeDirection_eq_neg_and_unitaryConj_inv e W lam x μ).1
  have nin (lam : X → selfAdjoint A) :
      ‖(lam x : A) - unitaryConj (W ⟨x - e μ, μ⟩)⁻¹ (lam (x - e μ) : A)‖ =
        ‖(gaugeDirection e W lam ⟨x - e μ, μ⟩ : A)‖ := by
    rw [← norm_neg, ← hgin lam, norm_unitaryConj_apply]
  have nout (lam : X → selfAdjoint A) :
      ‖unitaryConj (W ⟨x, μ⟩) (lam (x + e μ) : A) - (lam x : A)‖ =
        ‖(gaugeDirection e W lam ⟨x, μ⟩ : A)‖ := by
    rw [hgout lam, norm_neg]
  have din : ‖((lam₁ x : A) - unitaryConj (W ⟨x - e μ, μ⟩)⁻¹ (lam₁ (x - e μ) : A)) -
      ((lam₂ x : A) - unitaryConj (W ⟨x - e μ, μ⟩)⁻¹ (lam₂ (x - e μ) : A))‖ =
      ‖(gaugeDirection e W lam₁ ⟨x - e μ, μ⟩ : A) -
        (gaugeDirection e W lam₂ ⟨x - e μ, μ⟩ : A)‖ := by
    have hd : ((lam₁ x : A) - unitaryConj (W ⟨x - e μ, μ⟩)⁻¹ (lam₁ (x - e μ) : A)) -
        ((lam₂ x : A) - unitaryConj (W ⟨x - e μ, μ⟩)⁻¹ (lam₂ (x - e μ) : A)) =
        unitaryConj (W ⟨x - e μ, μ⟩)⁻¹ ((gaugeDirection e W lam₂ ⟨x - e μ, μ⟩ : A) -
          (gaugeDirection e W lam₁ ⟨x - e μ, μ⟩ : A)) := by
      rw [map_sub, hgin lam₁, hgin lam₂]
      abel
    rw [hd, norm_unitaryConj_apply, norm_sub_rev]
  have dout : ‖(unitaryConj (W ⟨x, μ⟩) (lam₁ (x + e μ) : A) - (lam₁ x : A)) -
      (unitaryConj (W ⟨x, μ⟩) (lam₂ (x + e μ) : A) - (lam₂ x : A))‖ =
      ‖(gaugeDirection e W lam₁ ⟨x, μ⟩ : A) - (gaugeDirection e W lam₂ ⟨x, μ⟩ : A)‖ := by
    rw [hgout lam₁, hgout lam₂, neg_sub_neg, norm_sub_rev]
  have na : ‖unitaryConj (W ⟨x - e μ, μ⟩)⁻¹ (A₁ ⟨x - e μ, μ⟩ : A)‖ =
      ‖(A₁ ⟨x - e μ, μ⟩ : A)‖ := norm_unitaryConj_apply _ _
  have hτin := hτ ⟨x - e μ, μ⟩
  have hτout := hτ ⟨x, μ⟩
  have bi := hi (unitaryConj (W ⟨x - e μ, μ⟩)⁻¹ (A₁ ⟨x - e μ, μ⟩ : A)) (lam₁ x) (lam₂ x)
    ((lam₁ x : A) - unitaryConj (W ⟨x - e μ, μ⟩)⁻¹ (lam₁ (x - e μ) : A))
    ((lam₂ x : A) - unitaryConj (W ⟨x - e μ, μ⟩)⁻¹ (lam₂ (x - e μ) : A))
    (by linarith [hl₁ x]) (by linarith [hl₂ x]) (by rw [na, nin, nin]; linarith)
  have bo := ho (A₁ ⟨x, μ⟩ : A) (lam₁ x) (lam₂ x)
    (unitaryConj (W ⟨x, μ⟩) (lam₁ (x + e μ) : A) - (lam₁ x : A))
    (unitaryConj (W ⟨x, μ⟩) (lam₂ (x + e μ) : A) - (lam₂ x : A))
    (by linarith [hl₁ x]) (by linarith [hl₂ x]) (by rw [nout, nout]; linarith)
  rw [na, nin, nin, din] at bi
  rw [nout, nout, dout] at bo
  refine (norm_sub_le _ _).trans ?_
  have p1 : 0 ≤ (‖(A₁ ⟨x - e μ, μ⟩ : A)‖ + ‖(gaugeDirection e W lam₁ ⟨x - e μ, μ⟩ : A)‖ +
      ‖(gaugeDirection e W lam₂ ⟨x - e μ, μ⟩ : A)‖) ^ 2 * ‖(lam₁ x : A) - (lam₂ x : A)‖ +
      (‖(A₁ ⟨x - e μ, μ⟩ : A)‖ + ‖(gaugeDirection e W lam₁ ⟨x - e μ, μ⟩ : A)‖ +
        ‖(gaugeDirection e W lam₂ ⟨x - e μ, μ⟩ : A)‖) *
      ‖(gaugeDirection e W lam₁ ⟨x - e μ, μ⟩ : A) -
        (gaugeDirection e W lam₂ ⟨x - e μ, μ⟩ : A)‖ := by positivity
  have p2 : 0 ≤ (‖(A₁ ⟨x, μ⟩ : A)‖ + ‖(gaugeDirection e W lam₁ ⟨x, μ⟩ : A)‖ +
      ‖(gaugeDirection e W lam₂ ⟨x, μ⟩ : A)‖) ^ 2 * ‖(lam₁ x : A) - (lam₂ x : A)‖ +
      (‖(A₁ ⟨x, μ⟩ : A)‖ + ‖(gaugeDirection e W lam₁ ⟨x, μ⟩ : A)‖ +
        ‖(gaugeDirection e W lam₂ ⟨x, μ⟩ : A)‖) *
      ‖(gaugeDirection e W lam₁ ⟨x, μ⟩ : A) - (gaugeDirection e W lam₂ ⟨x, μ⟩ : A)‖ := by
    positivity
  linarith [mul_nonneg hCo p1, mul_nonneg hCi p2]

/-- **A joint witness of the premises of the Lipschitz bound of `𝔉₃`**: on `ℤ²` with the standard
basis, at every background `W` and every `ρ > 0`, the field `A₁ = s • 1`, the gauge
transformations `λ₁ = 0` and `λ₂ = s • 1` at the origin (`0` elsewhere), and the fields `A′ᵢ` of
`exists_twistField_eq_gaugeTransform_and_norm_le` satisfy all the premises of
`exists_norm_backgroundDivergence_gaugeTransform_sub_sub_le` with constant `ρ`.
Exercises: (iii) non-degeneracy: `A₁ ≠ 0`, `λ₁ ≠ λ₂` and `D(U)λ₂ ≠ 0`, in the same example, at
every background (curved or flat); the twist is central. -/
theorem exists_twistField_eq_gaugeTransform_premises_witness [Nontrivial A] (ρ : ℝ) (hρ : 0 < ρ)
    (W : LatticeLink (Fin 2 → ℤ) (Fin 2) → unitary A) :
    ∃ (A₁ A'₁ A'₂ : LatticeLink (Fin 2 → ℤ) (Fin 2) → selfAdjoint A)
      (lam₁ lam₂ : (Fin 2 → ℤ) → selfAdjoint A),
      twistField W A'₁ = gaugeTransform LatticeLink.site
        (LatticeLink.target fun μ ↦ Pi.single μ 1)
        (fun x ↦ selfAdjoint.expUnitary (-lam₁ x)) (twistField W A₁) ∧
      twistField W A'₂ = gaugeTransform LatticeLink.site
        (LatticeLink.target fun μ ↦ Pi.single μ 1)
        (fun x ↦ selfAdjoint.expUnitary (-lam₂ x)) (twistField W A₁) ∧
      (∀ x, ‖(lam₁ x : A)‖ ≤ ρ) ∧ (∀ x, ‖(lam₂ x : A)‖ ≤ ρ) ∧ (∀ l, ‖(A'₁ l : A)‖ ≤ ρ) ∧
      (∀ l, ‖(A'₂ l : A)‖ ≤ ρ) ∧
      (∀ l, ‖(A₁ l : A)‖ + ‖(gaugeDirection (fun μ ↦ Pi.single μ 1) W lam₁ l : A)‖ +
        ‖(gaugeDirection (fun μ ↦ Pi.single μ 1) W lam₂ l : A)‖ ≤ ρ) ∧
      A₁ ≠ 0 ∧ lam₁ 0 ≠ lam₂ 0 ∧
      (gaugeDirection (fun μ ↦ Pi.single μ 1) W lam₂ ⟨0, 0⟩ : A) ≠ 0 := by
  obtain ⟨ρ', hρ', hex⟩ := exists_twistField_eq_gaugeTransform_and_norm_le A
  obtain ⟨s, hse⟩ : ∃ s, s = min (ρ / 6) ρ' := ⟨_, rfl⟩
  have hs : 0 < s := by rw [hse]; positivity
  have hs1 : s ≤ ρ / 6 := by rw [hse]; exact min_le_left _ _
  have hs2 : s ≤ ρ' := by rw [hse]; exact min_le_right _ _
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : selfAdjoint A, a₀ = s • (1 : selfAdjoint A) := ⟨_, rfl⟩
  have hna₀ : ‖(a₀ : A)‖ = s := by
    rw [ha₀, selfAdjoint.val_smul, selfAdjoint.val_one, norm_smul, norm_one,
      Real.norm_eq_abs, abs_of_pos hs, mul_one]
  have ha₀0 : (a₀ : A) ≠ 0 := fun h ↦ by rw [h, norm_zero] at hna₀; linarith
  obtain ⟨lam₂, hl₂⟩ : ∃ lam₂ : (Fin 2 → ℤ) → selfAdjoint A,
      lam₂ = fun x ↦ if x = 0 then a₀ else 0 := ⟨_, rfl⟩
  have hb₂ (x : Fin 2 → ℤ) : ‖(lam₂ x : A)‖ ≤ s := by
    rw [hl₂]
    change ‖((if x = 0 then a₀ else 0 : selfAdjoint A) : A)‖ ≤ s
    split_ifs
    · exact hna₀.le
    · simpa using hs.le
  have hb₁ (x : Fin 2 → ℤ) : ‖((0 : (Fin 2 → ℤ) → selfAdjoint A) x : A)‖ ≤ 0 := by
    simp
  have hgD (lam : (Fin 2 → ℤ) → selfAdjoint A) (c : ℝ) (h : ∀ x, ‖(lam x : A)‖ ≤ c)
      (l : LatticeLink (Fin 2 → ℤ) (Fin 2)) :
      ‖(gaugeDirection (fun μ ↦ Pi.single μ 1) W lam l : A)‖ ≤ 2 * c := by
    rw [coe_gaugeDirection_apply, ← unitaryConj_apply]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_unitaryConj_apply]
    linarith [h l.site, h (l.target fun μ ↦ Pi.single μ 1)]
  have hA₁ : ∀ l : LatticeLink (Fin 2 → ℤ) (Fin 2), ‖((fun _ ↦ a₀ :
      LatticeLink (Fin 2 → ℤ) (Fin 2) → selfAdjoint A) l : A)‖ ≤ s := fun _ ↦ hna₀.le
  obtain ⟨A'₁, ht₁, hn₁⟩ := hex (fun μ ↦ Pi.single μ 1) W (fun _ ↦ a₀) 0
    (fun x ↦ (hb₁ x).trans hρ'.le) (fun l ↦ (hA₁ l).trans hs2)
  obtain ⟨A'₂, ht₂, hn₂⟩ := hex (fun μ ↦ Pi.single μ 1) W (fun _ ↦ a₀) lam₂
    (fun x ↦ (hb₂ x).trans hs2) (fun l ↦ (hA₁ l).trans hs2)
  refine ⟨fun _ ↦ a₀, A'₁, A'₂, 0, lam₂, ht₁, ht₂, fun x ↦ (hb₁ x).trans hρ.le,
    fun x ↦ by linarith [hb₂ x], fun l ↦ ?_, fun l ↦ ?_, fun l ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, ?_⟩
  · have := hgD 0 0 hb₁ l
    linarith [hn₁ l, hA₁ l]
  · have := hgD lam₂ s hb₂ l
    linarith [hn₂ l, hA₁ l]
  · have h₁ := hgD 0 0 hb₁ l
    have h₂ := hgD lam₂ s hb₂ l
    linarith [hA₁ l]
  · have h3 : a₀ = 0 := congrFun h ⟨0, 0⟩
    exact ha₀0 (by simp [h3])
  · have h0 : lam₂ 0 = a₀ := by rw [hl₂]; exact ite_eq_left rfl
    have h3 : a₀ = 0 := h0.symm.trans h.symm
    exact ha₀0 (by simp [h3])
  · have htg : LatticeLink.target (fun μ ↦ Pi.single μ 1) (⟨0, 0⟩ : LatticeLink (Fin 2 → ℤ) (Fin 2))
        ≠ 0 := fun h ↦ by
      have h' := congrFun h 0
      simp [LatticeLink.target] at h'
    have h0 : lam₂ 0 = a₀ := by rw [hl₂]; exact ite_eq_left rfl
    have h1 : lam₂ (LatticeLink.target (fun μ ↦ Pi.single μ 1)
        (⟨0, 0⟩ : LatticeLink (Fin 2 → ℤ) (Fin 2))) = 0 := by rw [hl₂]; exact ite_eq_right htg
    rw [coe_gaugeDirection_apply]
    change ((lam₂ 0 : selfAdjoint A) : A) - (W ⟨0, 0⟩ : A) * ((lam₂ (LatticeLink.target
      (fun μ ↦ Pi.single μ 1) (⟨0, 0⟩ : LatticeLink (Fin 2 → ℤ) (Fin 2)))) : A) *
        star (W ⟨0, 0⟩ : A) ≠ 0
    rw [h0, h1, ZeroMemClass.coe_zero, mul_zero, zero_mul, sub_zero]
    exact ha₀0

/-- A weighted bound for the two links of a direction: if `w ≤ L u₁`, `w ≤ L u₂`,
`u₁ t₁, u₂ t₂ ≤ T` and `u₁ d₁, u₂ d₂ ≤ D`, then
`w² ((t₁² + t₂²) Λ + t₁ d₁ + t₂ d₂) ≤ 2 L² T² Λ + 2 L² T D`. -/
theorem sq_mul_add_mul_add_mul_le {w u₁ u₂ L T D t₁ t₂ d₁ d₂ Λ : ℝ} (hw : 0 ≤ w) (hL : 0 ≤ L)
    (hw₁ : w ≤ L * u₁) (hw₂ : w ≤ L * u₂) (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (hd₁ : 0 ≤ d₁)
    (hd₂ : 0 ≤ d₂) (hΛ : 0 ≤ Λ) (hT₁ : u₁ * t₁ ≤ T) (hT₂ : u₂ * t₂ ≤ T) (hD₁ : u₁ * d₁ ≤ D)
    (hD₂ : u₂ * d₂ ≤ D) :
    w ^ 2 * ((t₁ ^ 2 + t₂ ^ 2) * Λ + t₁ * d₁ + t₂ * d₂) ≤
      2 * L ^ 2 * T ^ 2 * Λ + 2 * L ^ 2 * T * D := by
  have a₁ : w * t₁ ≤ L * T := (mul_le_mul_of_nonneg_right hw₁ ht₁).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hT₁ hL)
  have a₂ : w * t₂ ≤ L * T := (mul_le_mul_of_nonneg_right hw₂ ht₂).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hT₂ hL)
  have b₁ : w * d₁ ≤ L * D := (mul_le_mul_of_nonneg_right hw₁ hd₁).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hD₁ hL)
  have b₂ : w * d₂ ≤ L * D := (mul_le_mul_of_nonneg_right hw₂ hd₂).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hD₂ hL)
  have n₁ : 0 ≤ w * t₁ := mul_nonneg hw ht₁
  have n₂ : 0 ≤ w * t₂ := mul_nonneg hw ht₂
  have s₁ : (w * t₁) ^ 2 ≤ (L * T) ^ 2 := pow_le_pow_left₀ n₁ a₁ 2
  have s₂ : (w * t₂) ^ 2 ≤ (L * T) ^ 2 := pow_le_pow_left₀ n₂ a₂ 2
  have p₁ : (w * t₁) * (w * d₁) ≤ (L * T) * (L * D) :=
    mul_le_mul a₁ b₁ (mul_nonneg hw hd₁) (n₁.trans a₁)
  have p₂ : (w * t₂) * (w * d₂) ≤ (L * T) * (L * D) :=
    mul_le_mul a₂ b₂ (mul_nonneg hw hd₂) (n₂.trans a₂)
  calc w ^ 2 * ((t₁ ^ 2 + t₂ ^ 2) * Λ + t₁ * d₁ + t₂ * d₂) =
        ((w * t₁) ^ 2 + (w * t₂) ^ 2) * Λ + (w * t₁) * (w * d₁) + (w * t₂) * (w * d₂) := by ring
    _ ≤ ((L * T) ^ 2 + (L * T) ^ 2) * Λ + (L * T) * (L * D) + (L * T) * (L * D) :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_right (add_le_add s₁ s₂) hΛ) p₁) p₂
    _ = 2 * L ^ 2 * T ^ 2 * Λ + 2 * L ^ 2 * T * D := by ring

variable (A) in
/-- **The weighted Lipschitz bound of `𝔉₃`** (the form used by Proposition 5): under the premises of
`exists_norm_backgroundDivergence_gaugeTransform_sub_sub_le`, for weights with
`w(x) ≤ L wₗ(b)` on the links `b` at `x`, `wₗ τ ≤ T` and `wₗ ‖D(U)λ₁ - D(U)λ₂‖ ≤ D`,
`w(x)² ‖Δ𝔉₃(x)‖ ≤ C |ι| (2 L² T² ‖λ₁(x) - λ₂(x)‖ + 2 L² T D)`. -/
theorem exists_weighted_norm_backgroundDivergence_gaugeTransform_sub_sub_le : ∃ ρ > 0, ∃ C ≥ 0,
    ∀ {ι X : Type*} [Fintype ι] [AddCommGroup X] (e : ι → X) (W : LatticeLink X ι → unitary A)
      (A₁ A'₁ A'₂ : LatticeLink X ι → selfAdjoint A) (lam₁ lam₂ : X → selfAdjoint A),
      twistField W A'₁ = gaugeTransform LatticeLink.site (LatticeLink.target e)
        (fun x ↦ selfAdjoint.expUnitary (-lam₁ x)) (twistField W A₁) →
      twistField W A'₂ = gaugeTransform LatticeLink.site (LatticeLink.target e)
        (fun x ↦ selfAdjoint.expUnitary (-lam₂ x)) (twistField W A₁) →
      (∀ x, ‖(lam₁ x : A)‖ ≤ ρ) → (∀ x, ‖(lam₂ x : A)‖ ≤ ρ) → (∀ l, ‖(A'₁ l : A)‖ ≤ ρ) →
      (∀ l, ‖(A'₂ l : A)‖ ≤ ρ) → (∀ l, ‖(A₁ l : A)‖ + ‖(gaugeDirection e W lam₁ l : A)‖ +
        ‖(gaugeDirection e W lam₂ l : A)‖ ≤ ρ) →
      ∀ (w : X → ℝ) (wl : LatticeLink X ι → ℝ) (L T D : ℝ) (x : X), 0 ≤ w x → 0 ≤ L →
      (∀ μ, w x ≤ L * wl ⟨x - e μ, μ⟩) → (∀ μ, w x ≤ L * wl ⟨x, μ⟩) →
      (∀ l, wl l * (‖(A₁ l : A)‖ + ‖(gaugeDirection e W lam₁ l : A)‖ +
        ‖(gaugeDirection e W lam₂ l : A)‖) ≤ T) →
      (∀ l, wl l * ‖(gaugeDirection e W lam₁ l : A) - (gaugeDirection e W lam₂ l : A)‖ ≤ D) →
      w x ^ 2 * ‖(backgroundDivergence e W A'₁ x -
          exp (-(I • (lam₁ x : A))) * backgroundDivergence e W A₁ x * exp (I • (lam₁ x : A)) +
          fderiv ℂ (fun h ↦ linkChart (-(lam₁ x : A)) 0 (-((lam₁ x : A) + h))) 0
            (backgroundDivergence e W (gaugeDirection e W lam₁) x)) -
        (backgroundDivergence e W A'₂ x -
          exp (-(I • (lam₂ x : A))) * backgroundDivergence e W A₁ x * exp (I • (lam₂ x : A)) +
          fderiv ℂ (fun h ↦ linkChart (-(lam₂ x : A)) 0 (-((lam₂ x : A) + h))) 0
            (backgroundDivergence e W (gaugeDirection e W lam₂) x))‖ ≤
        C * Fintype.card ι * (2 * L ^ 2 * T ^ 2 * ‖(lam₁ x : A) - (lam₂ x : A)‖ +
          2 * L ^ 2 * T * D) := by
  obtain ⟨ρ, hρ, C, hC, h⟩ := exists_norm_backgroundDivergence_gaugeTransform_sub_sub_le A
  refine ⟨ρ, hρ, C, hC, ?_⟩
  intro ι X _ _ e W A₁ A'₁ A'₂ lam₁ lam₂ h₁ h₂ hl₁ hl₂ hA₁' hA₂' hτ w wl L T D x hw hL hwi hwo
    hT hD
  have key := h e W A₁ A'₁ A'₂ lam₁ lam₂ h₁ h₂ hl₁ hl₂ hA₁' hA₂' hτ x
  refine (mul_le_mul_of_nonneg_left key (sq_nonneg (w x))).trans ?_
  rw [mul_left_comm, Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun μ _ ↦
    sq_mul_add_mul_add_mul_le hw hL (hwi μ) (hwo μ) (by positivity) (by positivity)
      (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (hT _) (hT _) (hD _) (hD _)) hC).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact le_of_eq (by ring)

/-- **The joint witness along a direction**: as
`exists_twistField_eq_gaugeTransform_premises_witness`, with the field `A₁ = c • X` and the twist
`λ₂ = c • X` at the origin along a nonzero self-adjoint `X`, `c > 0`.
Exercises: (iii) non-degeneracy: `A₁ ≠ 0`, `λ₁ ≠ λ₂` and `D(U)λ₂ ≠ 0` in the same example, at
every background; the twist is non-central whenever `X` is. -/
theorem exists_twistField_eq_gaugeTransform_premises_witness_of_ne_zero (ρ : ℝ) (hρ : 0 < ρ)
    (W : LatticeLink (Fin 2 → ℤ) (Fin 2) → unitary A) {X : selfAdjoint A} (hX : X ≠ 0) :
    ∃ (c : ℝ) (A₁ A'₁ A'₂ : LatticeLink (Fin 2 → ℤ) (Fin 2) → selfAdjoint A)
      (lam₁ lam₂ : (Fin 2 → ℤ) → selfAdjoint A), 0 < c ∧ (∀ l, A₁ l = c • X) ∧
      lam₂ 0 = c • X ∧
      twistField W A'₁ = gaugeTransform LatticeLink.site
        (LatticeLink.target fun μ ↦ Pi.single μ 1)
        (fun x ↦ selfAdjoint.expUnitary (-lam₁ x)) (twistField W A₁) ∧
      twistField W A'₂ = gaugeTransform LatticeLink.site
        (LatticeLink.target fun μ ↦ Pi.single μ 1)
        (fun x ↦ selfAdjoint.expUnitary (-lam₂ x)) (twistField W A₁) ∧
      (∀ x, ‖(lam₁ x : A)‖ ≤ ρ) ∧ (∀ x, ‖(lam₂ x : A)‖ ≤ ρ) ∧ (∀ l, ‖(A'₁ l : A)‖ ≤ ρ) ∧
      (∀ l, ‖(A'₂ l : A)‖ ≤ ρ) ∧
      (∀ l, ‖(A₁ l : A)‖ + ‖(gaugeDirection (fun μ ↦ Pi.single μ 1) W lam₁ l : A)‖ +
        ‖(gaugeDirection (fun μ ↦ Pi.single μ 1) W lam₂ l : A)‖ ≤ ρ) ∧
      A₁ ≠ 0 ∧ lam₁ 0 ≠ lam₂ 0 ∧
      (gaugeDirection (fun μ ↦ Pi.single μ 1) W lam₂ ⟨0, 0⟩ : A) ≠ 0 := by
  obtain ⟨ρ', hρ', hex⟩ := exists_twistField_eq_gaugeTransform_and_norm_le A
  obtain ⟨s, hse⟩ : ∃ s, s = min (ρ / 6) ρ' := ⟨_, rfl⟩
  have hs : 0 < s := by rw [hse]; positivity
  have hs1 : s ≤ ρ / 6 := by rw [hse]; exact min_le_left _ _
  have hs2 : s ≤ ρ' := by rw [hse]; exact min_le_right _ _
  have hX0 : (X : A) ≠ 0 := fun h ↦ hX (Subtype.ext h)
  have hXn : 0 < ‖(X : A)‖ := norm_pos_iff.2 hX0
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = s / ‖(X : A)‖ := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; exact div_pos hs hXn
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : selfAdjoint A, a₀ = c • X := ⟨_, rfl⟩
  have hna₀ : ‖(a₀ : A)‖ = s := by
    rw [ha₀, selfAdjoint.val_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hc0, hc,
      div_mul_cancel₀ s hXn.ne']
  have ha₀0 : (a₀ : A) ≠ 0 := fun h ↦ by rw [h, norm_zero] at hna₀; linarith
  obtain ⟨lam₂, hl₂⟩ : ∃ lam₂ : (Fin 2 → ℤ) → selfAdjoint A,
      lam₂ = fun x ↦ if x = 0 then a₀ else 0 := ⟨_, rfl⟩
  have hb₂ (x : Fin 2 → ℤ) : ‖(lam₂ x : A)‖ ≤ s := by
    rw [hl₂]
    change ‖((if x = 0 then a₀ else 0 : selfAdjoint A) : A)‖ ≤ s
    split_ifs
    · exact hna₀.le
    · simpa using hs.le
  have hb₁ (x : Fin 2 → ℤ) : ‖((0 : (Fin 2 → ℤ) → selfAdjoint A) x : A)‖ ≤ 0 := by
    simp
  have hgD (lam : (Fin 2 → ℤ) → selfAdjoint A) (c : ℝ) (h : ∀ x, ‖(lam x : A)‖ ≤ c)
      (l : LatticeLink (Fin 2 → ℤ) (Fin 2)) :
      ‖(gaugeDirection (fun μ ↦ Pi.single μ 1) W lam l : A)‖ ≤ 2 * c := by
    rw [coe_gaugeDirection_apply, ← unitaryConj_apply]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_unitaryConj_apply]
    linarith [h l.site, h (l.target fun μ ↦ Pi.single μ 1)]
  have hA₁ : ∀ l : LatticeLink (Fin 2 → ℤ) (Fin 2), ‖((fun _ ↦ a₀ :
      LatticeLink (Fin 2 → ℤ) (Fin 2) → selfAdjoint A) l : A)‖ ≤ s := fun _ ↦ hna₀.le
  obtain ⟨A'₁, ht₁, hn₁⟩ := hex (fun μ ↦ Pi.single μ 1) W (fun _ ↦ a₀) 0
    (fun x ↦ (hb₁ x).trans hρ'.le) (fun l ↦ (hA₁ l).trans hs2)
  obtain ⟨A'₂, ht₂, hn₂⟩ := hex (fun μ ↦ Pi.single μ 1) W (fun _ ↦ a₀) lam₂
    (fun x ↦ (hb₂ x).trans hs2) (fun l ↦ (hA₁ l).trans hs2)
  have hl₂0 : lam₂ 0 = a₀ := by rw [hl₂]; exact ite_eq_left rfl
  refine ⟨c, fun _ ↦ a₀, A'₁, A'₂, 0, lam₂, hc0, fun _ ↦ ha₀, hl₂0.trans ha₀, ht₁, ht₂,
    fun x ↦ (hb₁ x).trans hρ.le,
    fun x ↦ by linarith [hb₂ x], fun l ↦ ?_, fun l ↦ ?_, fun l ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, ?_⟩
  · have := hgD 0 0 hb₁ l
    linarith [hn₁ l, hA₁ l]
  · have := hgD lam₂ s hb₂ l
    linarith [hn₂ l, hA₁ l]
  · have h₁ := hgD 0 0 hb₁ l
    have h₂ := hgD lam₂ s hb₂ l
    linarith [hA₁ l]
  · have h3 : a₀ = 0 := congrFun h ⟨0, 0⟩
    exact ha₀0 (by simp [h3])
  · have h0 : lam₂ 0 = a₀ := by rw [hl₂]; exact ite_eq_left rfl
    have h3 : a₀ = 0 := h0.symm.trans h.symm
    exact ha₀0 (by simp [h3])
  · have htg : LatticeLink.target (fun μ ↦ Pi.single μ 1) (⟨0, 0⟩ : LatticeLink (Fin 2 → ℤ) (Fin 2))
        ≠ 0 := fun h ↦ by
      have h' := congrFun h 0
      simp [LatticeLink.target] at h'
    have h0 : lam₂ 0 = a₀ := by rw [hl₂]; exact ite_eq_left rfl
    have h1 : lam₂ (LatticeLink.target (fun μ ↦ Pi.single μ 1)
        (⟨0, 0⟩ : LatticeLink (Fin 2 → ℤ) (Fin 2))) = 0 := by rw [hl₂]; exact ite_eq_right htg
    rw [coe_gaugeDirection_apply]
    change ((lam₂ 0 : selfAdjoint A) : A) - (W ⟨0, 0⟩ : A) * ((lam₂ (LatticeLink.target
      (fun μ ↦ Pi.single μ 1) (⟨0, 0⟩ : LatticeLink (Fin 2 → ℤ) (Fin 2)))) : A) *
        star (W ⟨0, 0⟩ : A) ≠ 0
    rw [h0, h1, ZeroMemClass.coe_zero, mul_zero, zero_mul, sub_zero]
    exact ha₀0

open scoped Matrix.Norms.L2Operator in
/-- **A non-central joint witness** of the premises of
`exists_norm_backgroundDivergence_gaugeTransform_sub_sub_le` at `A = Matrix (Fin 2) (Fin 2) ℂ`:
`exists_twistField_eq_gaugeTransform_premises_witness_of_ne_zero` along `σ₃`, so that the twist
`λ₂(0)` does not commute with `σ₁`.
Exercises: (iii) non-degeneracy: `A₁ ≠ 0`, `λ₁ ≠ λ₂`, `D(U)λ₂ ≠ 0` and a non-central twist in the
same example, at every background. -/
theorem exists_twistField_eq_gaugeTransform_premises_witness_pauli (ρ : ℝ) (hρ : 0 < ρ)
    (W : LatticeLink (Fin 2 → ℤ) (Fin 2) → unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
    ∃ (A₁ A'₁ A'₂ : LatticeLink (Fin 2 → ℤ) (Fin 2) → selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ))
      (lam₁ lam₂ : (Fin 2 → ℤ) → selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)),
      twistField W A'₁ = gaugeTransform LatticeLink.site
        (LatticeLink.target fun μ ↦ Pi.single μ 1)
        (fun x ↦ selfAdjoint.expUnitary (-lam₁ x)) (twistField W A₁) ∧
      twistField W A'₂ = gaugeTransform LatticeLink.site
        (LatticeLink.target fun μ ↦ Pi.single μ 1)
        (fun x ↦ selfAdjoint.expUnitary (-lam₂ x)) (twistField W A₁) ∧
      (∀ x, ‖(lam₁ x : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ ρ) ∧
      (∀ x, ‖(lam₂ x : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ ρ) ∧
      (∀ l, ‖(A'₁ l : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ ρ) ∧
      (∀ l, ‖(A'₂ l : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ ρ) ∧
      (∀ l, ‖(A₁ l : Matrix (Fin 2) (Fin 2) ℂ)‖ +
        ‖(gaugeDirection (fun μ ↦ Pi.single μ 1) W lam₁ l : Matrix (Fin 2) (Fin 2) ℂ)‖ +
        ‖(gaugeDirection (fun μ ↦ Pi.single μ 1) W lam₂ l : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ ρ) ∧
      A₁ ≠ 0 ∧ lam₁ 0 ≠ lam₂ 0 ∧
      (gaugeDirection (fun μ ↦ Pi.single μ 1) W lam₂ ⟨0, 0⟩ : Matrix (Fin 2) (Fin 2) ℂ) ≠ 0 ∧
      (lam₂ 0 : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.pauli 0 ≠
        Matrix.pauli 0 * (lam₂ 0 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hmem : Matrix.pauli 2 ∈ selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose]
    exact Matrix.isHermitian_pauli 2
  have hX : (⟨Matrix.pauli 2, hmem⟩ : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) ≠ 0 := fun h ↦ by
    have h' := congrArg (fun Y : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) ↦
      (Y : Matrix (Fin 2) (Fin 2) ℂ) 0 0) h
    simp [Matrix.pauli] at h'
  obtain ⟨c, A₁, A'₁, A'₂, lam₁, lam₂, hc, -, hl, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
    exists_twistField_eq_gaugeTransform_premises_witness_of_ne_zero ρ hρ W hX
  refine ⟨A₁, A'₁, A'₂, lam₁, lam₂, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, ?_⟩
  rw [hl, selfAdjoint.val_smul, smul_mul_assoc, mul_smul_comm]
  intro h
  have h' := smul_right_injective (Matrix (Fin 2) (Fin 2) ℂ) hc.ne' h
  have h01 := congrFun (congrFun h' 0) 1
  simp [Matrix.pauli, Matrix.mul_apply, Fin.sum_univ_two] at h01
  norm_num at h01

end LatticeGauge

/-- info:
'LatticeGauge.exists_analyticAt_linkChart' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_analyticAt_linkChart

/-- info:
'LatticeGauge.analyticAt_exp_I_conj_and_fderiv_linkChart' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.analyticAt_exp_I_conj_and_fderiv_linkChart

/-- info:
'LatticeGauge.exists_norm_linkChart_remainder_sub_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_norm_linkChart_remainder_sub_le

/-- info:
'LatticeGauge.exists_norm_linkChart_remainder_in_sub_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_norm_linkChart_remainder_in_sub_le

/-- info:
'LatticeGauge.mul_exp_I_smul_mul_star_eq_conjExp' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.mul_exp_I_smul_mul_star_eq_conjExp

/-- info:
'LatticeGauge.exists_twistField_eq_gaugeTransform_and_norm_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_twistField_eq_gaugeTransform_and_norm_le

/-- info:
'LatticeGauge.exists_eq_linkChart_of_link' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_eq_linkChart_of_link

/-- info:
'LatticeGauge.coe_gaugeDirection_eq_neg_and_unitaryConj_inv' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.coe_gaugeDirection_eq_neg_and_unitaryConj_inv

/-- info:
'LatticeGauge.sum_sub_mul_sum_mul_add_sum_eq' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.sum_sub_mul_sum_mul_add_sum_eq

/-- info:
'LatticeGauge.exists_backgroundDivergence_gaugeTransform_eq_sum' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_backgroundDivergence_gaugeTransform_eq_sum

/-- info:
'LatticeGauge.exists_norm_backgroundDivergence_gaugeTransform_sub_sub_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_norm_backgroundDivergence_gaugeTransform_sub_sub_le

/-- info:
'LatticeGauge.exists_twistField_eq_gaugeTransform_premises_witness' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_twistField_eq_gaugeTransform_premises_witness

/-- info:
'LatticeGauge.sq_mul_add_mul_add_mul_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.sq_mul_add_mul_add_mul_le

/-- info:
'LatticeGauge.exists_weighted_norm_backgroundDivergence_gaugeTransform_sub_sub_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_weighted_norm_backgroundDivergence_gaugeTransform_sub_sub_le

/-- info:
'LatticeGauge.exists_twistField_eq_gaugeTransform_premises_witness_of_ne_zero' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_twistField_eq_gaugeTransform_premises_witness_of_ne_zero

/-- info:
'LatticeGauge.exists_twistField_eq_gaugeTransform_premises_witness_pauli' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_twistField_eq_gaugeTransform_premises_witness_pauli
