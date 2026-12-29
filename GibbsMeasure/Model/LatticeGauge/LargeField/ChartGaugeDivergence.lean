/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeEquations
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.LinkChartCoefficient

/-!
# The background divergence of a gauge-transformed field

T. Bałaban, CMP 99 (1985), 75, (1.81)–(1.89): if `e^{iA′} U = e^{-iλ} · (e^{iA₁} U)` on every link,
with `U` unitary and `A′`, `A₁`, `λ` Hermitian and small, then the background divergence is

  `δ_U A′ = e^{-iλ} (δ_U A₁) e^{iλ} - g(λ) δ_U (D(U) λ) + 𝔉₃`,

`g(λ)` the derivative of the link chart, and `‖𝔉₃(x)‖` is bounded by `(‖A₁‖ + ‖D(U)λ‖) ‖D(U)λ‖`
summed over the links at `x`. With weights `ℓ(x) ≤ L ℓ(x - e_μ)`, `ℓ ‖A₁‖ ≤ x₁`, `ℓ ‖D(U)λ‖ ≤ α`
this gives `ℓ(x)² ‖𝔉₃(x)‖ ≤ C |ι| L² (x₁ + α) α`. The term in `‖D(U)λ‖²` is absent from the printed
(1.89). No new carrier: the statements are on `backgroundDivergence`, `gaugeDirection` and
`linkChart`.

## Main results

* `exp_I_smul_mul_eq_of_twistField_eq_gaugeTransform`: the link equation;
* `exists_norm_linkChart_expansion_of_link`: the outgoing and incoming expansion of one link;
* `exists_norm_backgroundDivergence_gaugeTransform_sub_le`: the divergence, pointwise;
* `exists_weighted_norm_backgroundDivergence_gaugeTransform_sub_le`: the weighted form.
-/

@[expose] public section

open Complex NormedSpace

namespace LatticeGauge

variable {A : Type*} [CStarAlgebra A]

/-- **The link equation of a gauge-transformed twist** (CMP 99a (1.81)): if
`e^{iA′} U = e^{-iλ} · (e^{iA₁} U)` on the link `l`, then
`e^{iA′(l)} U(l) = e^{-iλ(l₋)} (e^{iA₁(l)} U(l)) e^{iλ(l₊)}` in `A`. -/
theorem exp_I_smul_mul_eq_of_twistField_eq_gaugeTransform {ι X : Type*} [AddCommGroup X]
    (e : ι → X) (W : LatticeLink X ι → unitary A) {A₁ A' : LatticeLink X ι → selfAdjoint A}
    {lam : X → selfAdjoint A}
    (h : twistField W A' = gaugeTransform LatticeLink.site (LatticeLink.target e)
      (fun x ↦ selfAdjoint.expUnitary (-lam x)) (twistField W A₁)) (l : LatticeLink X ι) :
    exp (I • (A' l : A)) * (W l : A) = exp (-(I • (lam l.site : A))) *
      (exp (I • (A₁ l : A)) * (W l : A)) * exp (I • (lam (l.target e) : A)) := by
  have h1 : exp (I • (A' l : A)) * (W l : A) = exp (I • -(lam l.site : A)) *
      (exp (I • (A₁ l : A)) * (W l : A)) * star (exp (I • -(lam (l.target e) : A))) :=
    congrArg (fun u : unitary A ↦ (u : A)) (congrFun h l)
  have ht : star (exp (I • -(lam (l.target e) : A))) = exp (I • (lam (l.target e) : A)) := by
    rw [star_exp, star_smul, star_neg, selfAdjoint.star_val_eq, Complex.star_def,
      Complex.conj_I, neg_smul, smul_neg, neg_neg]
  rw [h1, ht, smul_neg]

/-- Unitary conjugation commutes with `conjExp`. -/
theorem unitaryConj_conjExp (u : unitary A) (a z a' : A) :
    unitaryConj u (conjExp a z a') =
      conjExp (unitaryConj u a) (unitaryConj u z) (unitaryConj u a') := by
  have he (x : A) : unitaryConj u (exp x) = exp (unitaryConj u x) := by
    rw [exp_unitaryConj, unitaryConj_apply]
  simp only [conjExp, unitaryConj_mul, he, unitaryConj_smul_complex, map_neg]

/-- **The outgoing chart of a link** (CMP 99a (1.81)): from the link equation
`e^{ia′} w = e^{-is} (e^{ia₁} w) e^{it}`, `e^{ia′} = conjExp (-s) a₁ (-(w t w⋆))`. -/
theorem exp_I_smul_eq_conjExp_of_link {w : unitary A} {a' a₁ s t : A}
    (h : exp (I • a') * (w : A) = exp (-(I • s)) * (exp (I • a₁) * (w : A)) * exp (I • t)) :
    exp (I • a') = conjExp (-s) a₁ (-(unitaryConj w t)) := by
  have h1 : exp (I • a') =
      exp (-(I • s)) * (exp (I • a₁) * (w : A)) * exp (I • t) * star (w : A) := by
    rw [← h, mul_assoc, Unitary.mul_star_self_of_mem w.2, mul_one]
  rw [h1, conjExp, smul_neg, smul_neg, neg_neg, ← unitaryConj_smul_complex, exp_unitaryConj]
  simp only [mul_assoc]

/-- **The incoming chart of a link**: from the link equation
`e^{ia′} w = e^{-is} (e^{ia₁} w) e^{it}`, the conjugate `w⋆ a′ w` has
`e^{i w⋆ a′ w} = conjExp (-(w⋆ s w)) (w⋆ a₁ w) (-t)`. -/
theorem exp_I_smul_unitaryConj_inv_eq_conjExp_of_link {w : unitary A} {a' a₁ s t : A}
    (h : exp (I • a') * (w : A) = exp (-(I • s)) * (exp (I • a₁) * (w : A)) * exp (I • t)) :
    exp (I • unitaryConj w⁻¹ a') =
      conjExp (-(unitaryConj w⁻¹ s)) (unitaryConj w⁻¹ a₁) (-t) := by
  rw [← unitaryConj_smul_complex, exp_unitaryConj, ← unitaryConj_apply,
    exp_I_smul_eq_conjExp_of_link h, unitaryConj_conjExp, map_neg, map_neg,
    unitaryConj_inv_unitaryConj]

variable (A) in
/-- **A small solution of `e^{iX} = conjExp a z a′` is the link chart**: there is `r > 0`, depending
on `A` only, with `X = linkChart a z a′` whenever `‖X‖ < r`. -/
theorem exists_eq_linkChart_of_exp_eq_conjExp : ∃ r > 0, ∀ X a z a' : A, ‖X‖ < r →
    exp (I • X) = conjExp a z a' → X = linkChart a z a' := by
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.1 (localLog_spec ℂ A).2.2.2.1
  refine ⟨r, hr, fun X a z a' hX he ↦ ?_⟩
  have hl : localLog ℂ A (exp (I • X)) = I • X :=
    h (by rwa [dist_zero_right, norm_I_smul])
  rw [linkChart, ← he, hl, smul_smul, I_mul_I, neg_one_smul, neg_neg]

variable (A) in
/-- **The outgoing and incoming chart of one link, to second order** (CMP 99a (1.84)–(1.85),
corrected): there are `ρ > 0` and `C ≥ 0`, depending on `A` only, such that from the link equation
`e^{ia′} w = e^{-is} (e^{ia₁} w) e^{it}` with `‖a′‖, ‖a₁‖, ‖s‖, ‖t‖, ‖v‖ ≤ ρ`, `v = w t w⋆ - s`,
`‖a′ - Ad(e^{-is}) a₁ - g(s) v‖ ≤ C (‖a₁‖ + ‖v‖) ‖v‖` and
`‖w⋆ a′ w - Ad(e^{-it}) (w⋆ a₁ w) - g(t) (t - w⋆ s w)‖ ≤ C (‖a₁‖ + ‖v‖) ‖v‖`. -/
theorem exists_norm_linkChart_expansion_of_link : ∃ ρ > 0, ∃ C ≥ 0,
    ∀ (w : unitary A) (a' a₁ s t : A),
      exp (I • a') * (w : A) = exp (-(I • s)) * (exp (I • a₁) * (w : A)) * exp (I • t) →
      ‖a'‖ ≤ ρ → ‖a₁‖ ≤ ρ → ‖s‖ ≤ ρ → ‖t‖ ≤ ρ → ‖unitaryConj w t - s‖ ≤ ρ →
      ‖a' - exp (-(I • s)) * a₁ * exp (I • s) -
          fderiv ℂ (fun h ↦ linkChart (-s) 0 (-(s + h))) 0 (unitaryConj w t - s)‖ ≤
        C * ((‖a₁‖ + ‖unitaryConj w t - s‖) * ‖unitaryConj w t - s‖) ∧
      ‖unitaryConj w⁻¹ a' - exp (-(I • t)) * unitaryConj w⁻¹ a₁ * exp (I • t) -
          fderiv ℂ (fun h ↦ linkChart (-t) 0 (-(t + h))) 0 (t - unitaryConj w⁻¹ s)‖ ≤
        C * ((‖a₁‖ + ‖unitaryConj w t - s‖) * ‖unitaryConj w t - s‖) := by
  obtain ⟨r, hr, hlog⟩ := exists_eq_linkChart_of_exp_eq_conjExp A
  obtain ⟨ρ₁, hρ₁, C₁, hC₁, hrem⟩ := exists_norm_linkChart_remainder_le (A := A)
  obtain ⟨ρ₂, hρ₂, C₂, hC₂, hg⟩ := exists_norm_fderiv_linkChart_zero_sub_le (A := A)
  have hE : 0 ≤ 2 * Real.exp (2 * ρ₁) := by positivity
  refine ⟨min (min ρ₁ ρ₂) (r / 2), by positivity, C₁ + 2 * Real.exp (2 * ρ₁) + C₂,
    by positivity, ?_⟩
  intro w a' a₁ s t hl ha' ha₁ hs ht hv
  have h1 : min (min ρ₁ ρ₂) (r / 2) ≤ ρ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have h2 : min (min ρ₁ ρ₂) (r / 2) ≤ ρ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hr' : min (min ρ₁ ρ₂) (r / 2) < r := (min_le_right _ _).trans_lt (by linarith)
  have hrem1 : ∀ lam v a : A, ‖lam‖ ≤ ρ₁ → ‖v‖ ≤ ρ₁ → ‖a‖ ≤ ρ₁ →
      ‖linkChart (-lam) a (-(lam + v)) - exp (-(I • lam)) * a * exp (I • lam) -
        fderiv ℂ (fun h ↦ linkChart (-lam) 0 (-(lam + h))) 0 v‖ ≤
        C₁ * (‖a‖ * ‖v‖ + ‖v‖ ^ 2) := by
    intro lam v a hla hva haa
    have hk := hrem 1 one_pos lam v a hla (by rw [one_mul]; exact hva) (by rw [one_mul]; exact haa)
    simpa only [Complex.ofReal_one, inv_one, one_smul, one_mul] using hk
  have hn : 0 ≤ ‖a₁‖ * ‖unitaryConj w t - s‖ + ‖unitaryConj w t - s‖ ^ 2 := by positivity
  have hC : C₁ * (‖a₁‖ * ‖unitaryConj w t - s‖ + ‖unitaryConj w t - s‖ ^ 2) ≤
      (C₁ + 2 * Real.exp (2 * ρ₁) + C₂) *
        ((‖a₁‖ + ‖unitaryConj w t - s‖) * ‖unitaryConj w t - s‖) := by
    have hX : (‖a₁‖ + ‖unitaryConj w t - s‖) * ‖unitaryConj w t - s‖ =
        ‖a₁‖ * ‖unitaryConj w t - s‖ + ‖unitaryConj w t - s‖ ^ 2 := by ring
    rw [hX]
    exact mul_le_mul_of_nonneg_right (by linarith) hn
  refine ⟨?_, ?_⟩
  · have hout : a' = linkChart (-s) a₁ (-(s + (unitaryConj w t - s))) := by
      refine hlog a' _ _ _ (ha'.trans_lt hr') ?_
      rw [exp_I_smul_eq_conjExp_of_link hl, add_sub_cancel]
    rw [hout]
    exact (hrem1 s _ a₁ (hs.trans h1) (hv.trans h1) (ha₁.trans h1)).trans hC
  · have hv' : t - unitaryConj w⁻¹ s = unitaryConj w⁻¹ (unitaryConj w t - s) := by
      rw [map_sub, unitaryConj_inv_unitaryConj]
    have hnv : ‖t - unitaryConj w⁻¹ s‖ = ‖unitaryConj w t - s‖ := by
      rw [hv', norm_unitaryConj_apply]
    have hns : ‖unitaryConj w⁻¹ s‖ = ‖s‖ := norm_unitaryConj_apply _ _
    have hna : ‖unitaryConj w⁻¹ a₁‖ = ‖a₁‖ := norm_unitaryConj_apply _ _
    have hin : unitaryConj w⁻¹ a' = linkChart (-(unitaryConj w⁻¹ s)) (unitaryConj w⁻¹ a₁)
        (-(unitaryConj w⁻¹ s + (t - unitaryConj w⁻¹ s))) := by
      refine hlog _ _ _ _ (((norm_unitaryConj_apply w⁻¹ a').trans_le ha').trans_lt hr') ?_
      rw [exp_I_smul_unitaryConj_inv_eq_conjExp_of_link hl, add_sub_cancel]
    have hR := hrem1 (unitaryConj w⁻¹ s) (t - unitaryConj w⁻¹ s) (unitaryConj w⁻¹ a₁)
      (hns.trans_le (hs.trans h1)) (hnv.trans_le (hv.trans h1)) (hna.trans_le (ha₁.trans h1))
    have hAd := norm_exp_I_conj_sub_le (unitaryConj w⁻¹ s) t (unitaryConj w⁻¹ a₁)
    have hG := ((hg (unitaryConj w⁻¹ s) (hns.trans_le (hs.trans h2))).2 t (ht.trans h2))
    have hmax : max ‖unitaryConj w⁻¹ s‖ ‖t‖ ≤ ρ₁ :=
      max_le (hns.trans_le (hs.trans h1)) (ht.trans h1)
    have hexp : 2 * Real.exp (2 * max ‖unitaryConj w⁻¹ s‖ ‖t‖) ≤ 2 * Real.exp (2 * ρ₁) := by
      gcongr
    have hst : ‖unitaryConj w⁻¹ s - t‖ = ‖unitaryConj w t - s‖ := by rw [norm_sub_rev, hnv]
    have hsplit : unitaryConj w⁻¹ a' - exp (-(I • t)) * unitaryConj w⁻¹ a₁ * exp (I • t) -
        fderiv ℂ (fun h ↦ linkChart (-t) 0 (-(t + h))) 0 (t - unitaryConj w⁻¹ s) =
      (linkChart (-(unitaryConj w⁻¹ s)) (unitaryConj w⁻¹ a₁)
          (-(unitaryConj w⁻¹ s + (t - unitaryConj w⁻¹ s))) -
        exp (-(I • unitaryConj w⁻¹ s)) * unitaryConj w⁻¹ a₁ * exp (I • unitaryConj w⁻¹ s) -
        fderiv ℂ (fun h ↦ linkChart (-(unitaryConj w⁻¹ s)) 0 (-(unitaryConj w⁻¹ s + h))) 0
          (t - unitaryConj w⁻¹ s)) +
      (exp (-(I • unitaryConj w⁻¹ s)) * unitaryConj w⁻¹ a₁ * exp (I • unitaryConj w⁻¹ s) -
        exp (-(I • t)) * unitaryConj w⁻¹ a₁ * exp (I • t)) +
      (fderiv ℂ (fun h ↦ linkChart (-(unitaryConj w⁻¹ s)) 0 (-(unitaryConj w⁻¹ s + h))) 0 -
        fderiv ℂ (fun h ↦ linkChart (-t) 0 (-(t + h))) 0) (t - unitaryConj w⁻¹ s) := by
      rw [hin, _root_.sub_apply]
      abel
    have hGv := (ContinuousLinearMap.le_opNorm
      (fderiv ℂ (fun h ↦ linkChart (-(unitaryConj w⁻¹ s)) 0 (-(unitaryConj w⁻¹ s + h))) 0 -
        fderiv ℂ (fun h ↦ linkChart (-t) 0 (-(t + h))) 0) (t - unitaryConj w⁻¹ s))
    rw [hsplit]
    refine norm_add₃_le.trans ?_
    rw [hna, hnv] at hR
    rw [hst, hna] at hAd
    rw [hst] at hG
    rw [hnv] at hGv
    have hb2 : 2 * Real.exp (2 * max ‖unitaryConj w⁻¹ s‖ ‖t‖) * ‖unitaryConj w t - s‖ * ‖a₁‖ ≤
        2 * Real.exp (2 * ρ₁) * (‖a₁‖ * ‖unitaryConj w t - s‖ + ‖unitaryConj w t - s‖ ^ 2) := by
      have : ‖unitaryConj w t - s‖ * ‖a₁‖ ≤
          ‖a₁‖ * ‖unitaryConj w t - s‖ + ‖unitaryConj w t - s‖ ^ 2 := by
        rw [mul_comm]; exact le_add_of_nonneg_right (sq_nonneg _)
      rw [mul_assoc (2 * Real.exp (2 * max ‖unitaryConj w⁻¹ s‖ ‖t‖))]
      exact mul_le_mul hexp this (by positivity) hE
    have hb3 : ‖(fderiv ℂ (fun h ↦ linkChart (-(unitaryConj w⁻¹ s)) 0
          (-(unitaryConj w⁻¹ s + h))) 0 - fderiv ℂ (fun h ↦ linkChart (-t) 0 (-(t + h))) 0)
          (t - unitaryConj w⁻¹ s)‖ ≤
        C₂ * (‖a₁‖ * ‖unitaryConj w t - s‖ + ‖unitaryConj w t - s‖ ^ 2) := by
      refine hGv.trans ?_
      have : C₂ * ‖unitaryConj w t - s‖ * ‖unitaryConj w t - s‖ ≤
          C₂ * (‖a₁‖ * ‖unitaryConj w t - s‖ + ‖unitaryConj w t - s‖ ^ 2) := by
        rw [mul_assoc, ← sq]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hC₂
      exact (mul_le_mul_of_nonneg_right hG (norm_nonneg _)).trans this
    calc _ ≤ C₁ * (‖a₁‖ * ‖unitaryConj w t - s‖ + ‖unitaryConj w t - s‖ ^ 2) +
          2 * Real.exp (2 * ρ₁) * (‖a₁‖ * ‖unitaryConj w t - s‖ + ‖unitaryConj w t - s‖ ^ 2) +
          C₂ * (‖a₁‖ * ‖unitaryConj w t - s‖ + ‖unitaryConj w t - s‖ ^ 2) := by
          gcongr
          exact hAd.trans hb2
      _ = _ := by ring

variable (A) in
/-- **The two charts of one link of a gauge-transformed twist** (CMP 99a (1.81)–(1.85),
corrected): there are `ρ > 0` and `C ≥ 0`, depending on `A` only, such that if
`e^{iA′} U = e^{-iλ} · (e^{iA₁} U)` on every link, then on the link `⟨y, μ⟩` from `y` to
`z = y + e_μ`, with `‖A′‖, ‖A₁‖, ‖λ(y)‖, ‖λ(z)‖, ‖D(U)λ‖ ≤ ρ` there, `D(U)λ = -(Ad U λ(z) - λ(y))`,
`Ad U⁻¹ (D(U)λ) = -(λ(z) - Ad U⁻¹ λ(y))`, and the outgoing and incoming charts expand to second
order with remainder `C (‖A₁‖ + ‖D(U)λ‖) ‖D(U)λ‖`. -/
theorem exists_norm_twistField_linkChart_expansion : ∃ ρ > 0, ∃ C ≥ 0,
    ∀ {ι X : Type*} [AddCommGroup X] (e : ι → X) (W : LatticeLink X ι → unitary A)
      (A₁ A' : LatticeLink X ι → selfAdjoint A) (lam : X → selfAdjoint A),
      twistField W A' = gaugeTransform LatticeLink.site (LatticeLink.target e)
        (fun x ↦ selfAdjoint.expUnitary (-lam x)) (twistField W A₁) →
      ∀ (y z : X) (μ : ι), y + e μ = z →
      ‖(A' ⟨y, μ⟩ : A)‖ ≤ ρ → ‖(A₁ ⟨y, μ⟩ : A)‖ ≤ ρ → ‖(lam y : A)‖ ≤ ρ → ‖(lam z : A)‖ ≤ ρ →
      ‖(gaugeDirection e W lam ⟨y, μ⟩ : A)‖ ≤ ρ →
      (gaugeDirection e W lam ⟨y, μ⟩ : A) =
          -(unitaryConj (W ⟨y, μ⟩) (lam z : A) - (lam y : A)) ∧
        unitaryConj (W ⟨y, μ⟩)⁻¹ (gaugeDirection e W lam ⟨y, μ⟩ : A) =
          -((lam z : A) - unitaryConj (W ⟨y, μ⟩)⁻¹ (lam y : A)) ∧
        ‖(A' ⟨y, μ⟩ : A) - exp (-(I • (lam y : A))) * (A₁ ⟨y, μ⟩ : A) * exp (I • (lam y : A)) -
            fderiv ℂ (fun h ↦ linkChart (-(lam y : A)) 0 (-((lam y : A) + h))) 0
              (unitaryConj (W ⟨y, μ⟩) (lam z : A) - (lam y : A))‖ ≤
          C * ((‖(A₁ ⟨y, μ⟩ : A)‖ + ‖(gaugeDirection e W lam ⟨y, μ⟩ : A)‖) *
            ‖(gaugeDirection e W lam ⟨y, μ⟩ : A)‖) ∧
        ‖unitaryConj (W ⟨y, μ⟩)⁻¹ (A' ⟨y, μ⟩ : A) -
            exp (-(I • (lam z : A))) * unitaryConj (W ⟨y, μ⟩)⁻¹ (A₁ ⟨y, μ⟩ : A) *
              exp (I • (lam z : A)) -
            fderiv ℂ (fun h ↦ linkChart (-(lam z : A)) 0 (-((lam z : A) + h))) 0
              ((lam z : A) - unitaryConj (W ⟨y, μ⟩)⁻¹ (lam y : A))‖ ≤
          C * ((‖(A₁ ⟨y, μ⟩ : A)‖ + ‖(gaugeDirection e W lam ⟨y, μ⟩ : A)‖) *
            ‖(gaugeDirection e W lam ⟨y, μ⟩ : A)‖) := by
  obtain ⟨ρ, hρ, C, hC, hexp⟩ := exists_norm_linkChart_expansion_of_link A
  refine ⟨ρ, hρ, C, hC, ?_⟩
  intro ι X _ e W A₁ A' lam h y z μ hz ha' ha₁ hy hzn hgd
  subst hz
  have hL := exp_I_smul_mul_eq_of_twistField_eq_gaugeTransform e W h ⟨y, μ⟩
  have hg : (gaugeDirection e W lam ⟨y, μ⟩ : A) =
      -(unitaryConj (W ⟨y, μ⟩) (lam (y + e μ) : A) - (lam y : A)) := by
    simp only [coe_gaugeDirection_apply, unitaryConj_apply, neg_sub, LatticeLink.target]
  have hv : ‖unitaryConj (W ⟨y, μ⟩) (lam (y + e μ) : A) - (lam y : A)‖ =
      ‖(gaugeDirection e W lam ⟨y, μ⟩ : A)‖ := by
    rw [hg, norm_neg]
  have hE := hexp (W ⟨y, μ⟩) (A' ⟨y, μ⟩) (A₁ ⟨y, μ⟩) (lam y) (lam (y + e μ)) hL ha' ha₁ hy hzn
    (hv.trans_le hgd)
  refine ⟨hg, ?_, ?_, ?_⟩
  · rw [hg, map_neg, map_sub, unitaryConj_inv_unitaryConj]
  · rw [← hv]
    exact hE.1
  · rw [← hv]
    exact hE.2

/-- **Summing per-link expansions over the star of a site**: if `P₁ μ - E Q₁ μ E′ - G (u₁ μ)` and
`P₂ μ - E Q₂ μ E′ - G (u₂ μ)` are bounded by `c₁ μ` and `c₂ μ`, then
`‖∑ (P₁ - P₂) - E (∑ (Q₁ - Q₂)) E′ + G (∑ (-u₁ - -u₂))‖ ≤ ∑ (c₁ + c₂)`. -/
theorem norm_sum_sub_mul_sum_mul_add_sum_le {κ : Type*} [Fintype κ] (E E' : A) (G : A →L[ℂ] A)
    (P₁ P₂ Q₁ Q₂ u₁ u₂ : κ → A) (c₁ c₂ : κ → ℝ)
    (h₁ : ∀ μ, ‖P₁ μ - E * Q₁ μ * E' - G (u₁ μ)‖ ≤ c₁ μ)
    (h₂ : ∀ μ, ‖P₂ μ - E * Q₂ μ * E' - G (u₂ μ)‖ ≤ c₂ μ) :
    ‖(∑ μ, (P₁ μ - P₂ μ)) - E * (∑ μ, (Q₁ μ - Q₂ μ)) * E' + G (∑ μ, (-u₁ μ - -u₂ μ))‖ ≤
      ∑ μ, (c₁ μ + c₂ μ) := by
  have hid : (∑ μ, (P₁ μ - P₂ μ)) - E * (∑ μ, (Q₁ μ - Q₂ μ)) * E' +
      G (∑ μ, (-u₁ μ - -u₂ μ)) =
      ∑ μ, ((P₁ μ - E * Q₁ μ * E' - G (u₁ μ)) - (P₂ μ - E * Q₂ μ * E' - G (u₂ μ))) := by
    rw [Finset.mul_sum, Finset.sum_mul, map_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [map_sub, map_neg, map_neg, mul_sub, sub_mul]
    abel
  rw [hid]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun μ _ ↦
    (norm_sub_le _ _).trans (add_le_add (h₁ μ) (h₂ μ)))

variable (A) in
/-- **The background divergence of a gauge-transformed field** (T. Bałaban, CMP 99 (1985), 75,
(1.86)–(1.89), corrected): there are `ρ > 0` and `C ≥ 0`, depending on `A` only, such that if
`e^{iA′} U = e^{-iλ} · (e^{iA₁} U)` on every link and `‖λ‖, ‖A₁‖, ‖D(U)λ‖, ‖A′‖ ≤ ρ`, then at every
site `x`, with `g(λ)` the derivative of the link chart,
`‖δ_U A′(x) - Ad(e^{-iλ(x)}) δ_U A₁(x) + g(λ(x)) δ_U(D(U)λ)(x)‖` is at most `C` times the sum
over the links `b` at `x` of `(‖A₁(b)‖ + ‖(D(U)λ)(b)‖) ‖(D(U)λ)(b)‖`. -/
theorem exists_norm_backgroundDivergence_gaugeTransform_sub_le : ∃ ρ > 0, ∃ C ≥ 0,
    ∀ {ι X : Type*} [Fintype ι] [AddCommGroup X] (e : ι → X) (W : LatticeLink X ι → unitary A)
      (A₁ A' : LatticeLink X ι → selfAdjoint A) (lam : X → selfAdjoint A),
      twistField W A' = gaugeTransform LatticeLink.site (LatticeLink.target e)
        (fun x ↦ selfAdjoint.expUnitary (-lam x)) (twistField W A₁) →
      (∀ x, ‖(lam x : A)‖ ≤ ρ) → (∀ l, ‖(A₁ l : A)‖ ≤ ρ) →
      (∀ l, ‖(gaugeDirection e W lam l : A)‖ ≤ ρ) → (∀ l, ‖(A' l : A)‖ ≤ ρ) → ∀ x,
      ‖backgroundDivergence e W A' x -
          exp (-(I • (lam x : A))) * backgroundDivergence e W A₁ x * exp (I • (lam x : A)) +
          fderiv ℂ (fun h ↦ linkChart (-(lam x : A)) 0 (-((lam x : A) + h))) 0
            (backgroundDivergence e W (gaugeDirection e W lam) x)‖ ≤
        C * ∑ μ, ((‖(A₁ ⟨x - e μ, μ⟩ : A)‖ + ‖(gaugeDirection e W lam ⟨x - e μ, μ⟩ : A)‖) *
            ‖(gaugeDirection e W lam ⟨x - e μ, μ⟩ : A)‖ +
          (‖(A₁ ⟨x, μ⟩ : A)‖ + ‖(gaugeDirection e W lam ⟨x, μ⟩ : A)‖) *
            ‖(gaugeDirection e W lam ⟨x, μ⟩ : A)‖) := by
  obtain ⟨ρ, hρ, C, hC, hlink⟩ := exists_norm_twistField_linkChart_expansion A
  refine ⟨ρ, hρ, C, hC, ?_⟩
  intro ι X _ _ e W A₁ A' lam h hlam hA₁ hgD hA' x
  have hin := fun μ ↦ hlink e W A₁ A' lam h (x - e μ) x μ (sub_add_cancel x (e μ))
    (hA' _) (hA₁ _) (hlam _) (hlam _) (hgD _)
  have hout := fun μ ↦ hlink e W A₁ A' lam h x (x + e μ) μ rfl
    (hA' _) (hA₁ _) (hlam _) (hlam _) (hgD _)
  have hg : ∑ μ, (unitaryConj (W ⟨x - e μ, μ⟩)⁻¹
        (gaugeDirection e W lam ⟨x - e μ, μ⟩ : A) - (gaugeDirection e W lam ⟨x, μ⟩ : A)) =
      ∑ μ, (-((lam x : A) - unitaryConj (W ⟨x - e μ, μ⟩)⁻¹ (lam (x - e μ) : A)) -
        -(unitaryConj (W ⟨x, μ⟩) (lam (x + e μ) : A) - (lam x : A))) :=
    Finset.sum_congr rfl fun μ _ ↦ by rw [(hin μ).2.1, (hout μ).1]
  simp only [backgroundDivergence_apply]
  rw [hg]
  refine (norm_sum_sub_mul_sum_mul_add_sum_le _ _ _ _ _ _ _ _ _ _ _
    (fun μ ↦ (hin μ).2.2.2) (fun μ ↦ (hout μ).2.2.1)).trans_eq ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun μ _ ↦ (mul_add _ _ _).symm

/-- A weighted product bound: if `w ≤ L w′`, `w′ a ≤ x₁` and `w′ g ≤ α`, then
`w² (a + g) g ≤ L² (x₁ + α) α`. -/
theorem sq_mul_add_mul_le_of_le_mul {w w' L a g x₁ α : ℝ} (hw : 0 ≤ w) (hww : w ≤ L * w')
    (hw' : 0 ≤ w') (ha : 0 ≤ a) (hg : 0 ≤ g) (h₁ : w' * a ≤ x₁) (h₂ : w' * g ≤ α) :
    w ^ 2 * ((a + g) * g) ≤ L ^ 2 * ((x₁ + α) * α) := by
  have hwg : 0 ≤ w' * g := mul_nonneg hw' hg
  have hwa : 0 ≤ w' * a := mul_nonneg hw' ha
  calc w ^ 2 * ((a + g) * g) ≤ (L * w') ^ 2 * ((a + g) * g) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw hww 2) (by positivity)
    _ = L ^ 2 * ((w' * a + w' * g) * (w' * g)) := by ring
    _ ≤ L ^ 2 * ((x₁ + α) * α) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (add_le_add h₁ h₂) h₂ hwg (by linarith))
          (sq_nonneg L)

variable (A) in
/-- **The background divergence of a gauge-transformed field in the weighted norm** (CMP 99a
(1.89), corrected, in `‖·‖_{Y₀} = sup ℓ² ‖·‖`): there are `ρ > 0` and `C ≥ 0`, depending on `A`
only, such that for weights `1 ≤ ℓ` with `ℓ(y) ≤ L ℓ(y - e_μ)`, `1 ≤ L`, `ℓ ‖A₁‖ ≤ x₁ ≤ ρ`,
`ℓ ‖D(U)λ‖ ≤ α ≤ ρ` on every link and `‖λ‖, ‖A′‖ ≤ ρ`, at every site
`ℓ(x)² ‖δ_U A′(x) - Ad(e^{-iλ(x)}) δ_U A₁(x) + g(λ(x)) δ_U(D(U)λ)(x)‖ ≤ C |ι| L² (x₁ + α) α`. -/
theorem exists_weighted_norm_backgroundDivergence_gaugeTransform_sub_le : ∃ ρ > 0, ∃ C ≥ 0,
    ∀ {ι X : Type*} [Fintype ι] [AddCommGroup X] (e : ι → X) (W : LatticeLink X ι → unitary A)
      (A₁ A' : LatticeLink X ι → selfAdjoint A) (lam : X → selfAdjoint A) (w : X → ℝ)
      (L x₁ α : ℝ),
      twistField W A' = gaugeTransform LatticeLink.site (LatticeLink.target e)
        (fun x ↦ selfAdjoint.expUnitary (-lam x)) (twistField W A₁) →
      1 ≤ L → (∀ y, 1 ≤ w y) → (∀ y μ, w y ≤ L * w (y - e μ)) →
      (∀ y, ‖(lam y : A)‖ ≤ ρ) → (∀ l, w l.site * ‖(A₁ l : A)‖ ≤ x₁) →
      (∀ l, w l.site * ‖(gaugeDirection e W lam l : A)‖ ≤ α) → x₁ ≤ ρ → α ≤ ρ →
      (∀ l, ‖(A' l : A)‖ ≤ ρ) → ∀ x,
      w x ^ 2 * ‖backgroundDivergence e W A' x -
          exp (-(I • (lam x : A))) * backgroundDivergence e W A₁ x * exp (I • (lam x : A)) +
          fderiv ℂ (fun h ↦ linkChart (-(lam x : A)) 0 (-((lam x : A) + h))) 0
            (backgroundDivergence e W (gaugeDirection e W lam) x)‖ ≤
        C * Fintype.card ι * L ^ 2 * ((x₁ + α) * α) := by
  obtain ⟨ρ, hρ, C, hC, hdiv⟩ := exists_norm_backgroundDivergence_gaugeTransform_sub_le A
  refine ⟨ρ, hρ, 2 * C, by positivity, ?_⟩
  intro ι X _ _ e W A₁ A' lam w L x₁ α h hL hw1 hwL hlam hA₁ hgD hx₁ hα hA' x
  have hw0 : ∀ y, 0 ≤ w y := fun y ↦ zero_le_one.trans (hw1 y)
  have hA₁' : ∀ l, ‖(A₁ l : A)‖ ≤ ρ := fun l ↦
    ((le_mul_of_one_le_left (norm_nonneg _) (hw1 _)).trans (hA₁ l)).trans hx₁
  have hgD' : ∀ l, ‖(gaugeDirection e W lam l : A)‖ ≤ ρ := fun l ↦
    ((le_mul_of_one_le_left (norm_nonneg _) (hw1 _)).trans (hgD l)).trans hα
  have hd := hdiv e W A₁ A' lam h hlam hA₁' hgD' hA' x
  have hterm : ∀ μ, w x ^ 2 * ((‖(A₁ ⟨x - e μ, μ⟩ : A)‖ +
        ‖(gaugeDirection e W lam ⟨x - e μ, μ⟩ : A)‖) *
          ‖(gaugeDirection e W lam ⟨x - e μ, μ⟩ : A)‖ +
        (‖(A₁ ⟨x, μ⟩ : A)‖ + ‖(gaugeDirection e W lam ⟨x, μ⟩ : A)‖) *
          ‖(gaugeDirection e W lam ⟨x, μ⟩ : A)‖) ≤ 2 * (L ^ 2 * ((x₁ + α) * α)) := by
    intro μ
    have h1 := sq_mul_add_mul_le_of_le_mul (hw0 x) (hwL x μ) (hw0 _) (norm_nonneg _)
      (norm_nonneg _) (hA₁ ⟨x - e μ, μ⟩) (hgD ⟨x - e μ, μ⟩)
    have h2 := sq_mul_add_mul_le_of_le_mul (hw0 x) (le_mul_of_one_le_left (hw0 x) hL) (hw0 x)
      (norm_nonneg _) (norm_nonneg _) (hA₁ ⟨x, μ⟩) (hgD ⟨x, μ⟩)
    rw [mul_add, two_mul]
    exact add_le_add h1 h2
  refine (mul_le_mul_of_nonneg_left hd (sq_nonneg (w x))).trans ?_
  rw [mul_left_comm (w x ^ 2) C, Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun μ _ ↦ hterm μ) hC).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

end LatticeGauge

/-- info:
'LatticeGauge.exp_I_smul_mul_eq_of_twistField_eq_gaugeTransform' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exp_I_smul_mul_eq_of_twistField_eq_gaugeTransform

/-- info:
'LatticeGauge.unitaryConj_conjExp' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.unitaryConj_conjExp

/-- info:
'LatticeGauge.exp_I_smul_eq_conjExp_of_link' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exp_I_smul_eq_conjExp_of_link

/-- info:
'LatticeGauge.exp_I_smul_unitaryConj_inv_eq_conjExp_of_link' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exp_I_smul_unitaryConj_inv_eq_conjExp_of_link

/-- info:
'LatticeGauge.exists_eq_linkChart_of_exp_eq_conjExp' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_eq_linkChart_of_exp_eq_conjExp

/-- info:
'LatticeGauge.exists_norm_linkChart_expansion_of_link' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_norm_linkChart_expansion_of_link

/-- info:
'LatticeGauge.exists_norm_twistField_linkChart_expansion' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_norm_twistField_linkChart_expansion

/-- info:
'LatticeGauge.norm_sum_sub_mul_sum_mul_add_sum_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_sum_sub_mul_sum_mul_add_sum_le

/-- info:
'LatticeGauge.exists_norm_backgroundDivergence_gaugeTransform_sub_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_norm_backgroundDivergence_gaugeTransform_sub_le

/-- info:
'LatticeGauge.sq_mul_add_mul_le_of_le_mul' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.sq_mul_add_mul_le_of_le_mul

/-- info:
'LatticeGauge.exists_weighted_norm_backgroundDivergence_gaugeTransform_sub_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_weighted_norm_backgroundDivergence_gaugeTransform_sub_le
