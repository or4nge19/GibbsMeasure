/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BackgroundField.Covariance
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpCosSin
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.Pauli
public import GibbsMeasure.Mathlib.Analysis.Analytic.LineRemainder
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.LocalLogMul
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.LocalLogLie
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The remainder of the link chart at a gauge transformation

T. Bałaban, CMP 99 (1985) 75, (1.84) writes the link variable of a gauge transform `e^{iλ}` of
`e^{iηA}` in the chart: with `v = (Dλ)(b)` the lattice derivative along the link,
`(iη)⁻¹ log (e^{iη Ad(e^{-iλ}) A} e^{-iλ} e^{iλ + iηv})
= Ad(e^{-iλ}) A + g(i ad λ) v + η 𝔉₂(λ, v, A)`.
The product is the carrier's `conjExp (-λ) (η A) (-(λ + η v))`, so the left side is
`η⁻¹ linkChart (-λ) (η A) (-(λ + η v))`.

* `not_exists_norm_linkChart_sub_le`: **(1.85) as printed is false** (Divergences CMP99a-1.85;
  research note rs28 `l2.md` §3). (1.85) asserts `‖𝔉₂(λ, v, A)‖ ≤ O(1) ‖A‖ ‖v‖` for small `λ`,
  `ηv`, `ηA`. On `𝔰𝔲(2)` no radius, constant and linear map `g(λ)` make this hold, at any spacing
  `η > 0`: at `A = 0` it forces `linkChart (-λ) 0 (-(λ ± ηv)) = ±η g(λ) v`, hence
  `e^{-iλ} e^{i(λ+ηv)} e^{-iλ} e^{i(λ-ηv)} = 1`; at `λ = t σ₃`, `ηv = √3 t σ₁` the `(0, 0)` entry
  of this product has imaginary part `2 sin³ t cos³ t ≠ 0` (`im_pauliProduct_zero_zero`). The
  printed bound omits the pure-gauge term quadratic in `v`.
* `exists_norm_linkChart_remainder_le`: **the corrected (1.85)**, `‖𝔉₂‖ ≤ C (‖A‖ ‖v‖ + ‖v‖²)`
  uniformly in `λ` and `η`, in every C⋆-algebra, with `g(λ)` the derivative at `h = 0` of
  `linkChart (-λ) 0 (-(λ + h))` ((1.82)); scale-free form
  `exists_norm_linkChart_sub_conj_sub_fderiv_le`. Proof (rs28 `l2.md` §3.1): the pure-gauge
  chart `h ↦ linkChart (-λ) 0 (-(λ + h))` is analytic and bounded by `2` on a ball of radius `R`
  independent of `‖λ‖ ≤ ρ`, so its second-order Taylor remainder is `≤ 16 ‖h‖² / R²` (Cauchy
  estimates along a complex line, `norm_sub_sub_fderiv_line_le`); then
  `e^{-iλ} e^{iA} e^{i(λ+v)} = e^{i Ad(e^{-iλ}) A} e^{iW}`, `W` the pure-gauge chart at `v`, and the
  product formula to second order (`exists_norm_localLog_exp_mul_exp_sub_sub_le`) costs
  `C ‖A‖ ‖W‖ ≤ C' ‖A‖ ‖v‖`.
-/

@[expose] public section

open Complex NormedSpace Matrix
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

/-! ### The corrected remainder -/

section Remainder

variable {A : Type*} [CStarAlgebra A]

/-- **The link chart at a gauge transformation, to second order** (the corrected CMP 99a (1.85),
scale-free; rs28 `l2.md` (L2.7)): there are `ρ > 0` and `C`, depending on `A` only, such that for
`‖λ‖, ‖v‖, ‖a‖ ≤ ρ`, with `g(λ) = D_h linkChart (-λ) 0 (-(λ + h))` at `h = 0` (the convention of
(1.82)),
`‖linkChart (-λ) a (-(λ + v)) - e^{-iλ} a e^{iλ} - g(λ) v‖ ≤ C (‖a‖ ‖v‖ + ‖v‖²)`, uniformly in
`λ`. -/
theorem exists_norm_linkChart_sub_conj_sub_fderiv_le : ∃ ρ > 0, ∃ C ≥ 0, ∀ lam v a : A,
    ‖lam‖ ≤ ρ → ‖v‖ ≤ ρ → ‖a‖ ≤ ρ →
      ‖linkChart (-lam) a (-(lam + v)) - exp (-(I • lam)) * a * exp (I • lam) -
          fderiv ℂ (fun h ↦ linkChart (-lam) 0 (-(lam + h))) 0 v‖ ≤
        C * (‖a‖ * ‖v‖ + ‖v‖ ^ 2) := by
  obtain ⟨ρL, hρL, hanL, hL⟩ := exists_ball_localLog A
  obtain ⟨ρB, hρB, CB, hCB, ρ₁, -, -, hB⟩ := exists_norm_localLog_exp_mul_exp_sub_sub_le A
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  have h1 : ‖(1 : A)‖ ≤ 1 := by
    nontriviality A
    rw [CStarRing.norm_one]
  set s : ℝ := Real.log (1 + ρL / 2) with hs_def
  have hs : 0 < s := Real.log_pos (by linarith)
  set R : ℝ := s / 2 with hR_def
  have hR : 0 < R := by positivity
  have hI (x : A) : ‖I • x‖ = ‖x‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  -- the chart of a pure gauge link `e^{-iλ} e^{i(λ+h)}`: near `1` for `‖λ‖ ≤ s/4`, `‖h‖ < R`
  have hconj (lam h : A) :
      conjExp (-lam) 0 (-(lam + h)) = exp (-(I • lam)) * exp (I • (lam + h)) := by
    rw [conjExp, smul_zero, NormedSpace.exp_zero, mul_one, smul_neg, smul_neg, neg_neg]
  have hnear (lam h : A) (hl : ‖lam‖ ≤ s / 4) (hh : ‖h‖ < R) :
      ‖conjExp (-lam) 0 (-(lam + h)) - 1‖ < ρL := by
    rw [hconj]
    refine (norm_exp_mul_exp_sub_one_le _ _).trans_lt ?_
    have h1 : ‖-(I • lam)‖ + ‖I • (lam + h)‖ < s := by
      rw [norm_neg, hI, hI]
      have := norm_add_le lam h
      linarith
    have h2 : Real.exp s = 1 + ρL / 2 := Real.exp_log (by linarith)
    have := Real.exp_lt_exp.2 h1
    linarith
  have hF (lam h : A) (hl : ‖lam‖ ≤ s / 4) (hh : ‖h‖ < R) :
      AnalyticAt ℂ (fun h ↦ linkChart (-lam) 0 (-(lam + h))) h := by
    have hin : AnalyticAt ℂ (fun h : A ↦ ((-lam, (0 : A), -(lam + h)) : A × A × A)) h := by
      fun_prop
    have hc : AnalyticAt ℂ (fun h ↦ conjExp (-lam) 0 (-(lam + h))) h :=
      (analyticAt_conjExp _).comp hin
    have hl' : AnalyticAt ℂ (localLog ℂ A) (conjExp (-lam) 0 (-(lam + h))) :=
      hanL _ (Metric.mem_ball.2 (by rw [dist_eq_norm]; exact hnear lam h hl hh))
    have h' : AnalyticAt ℂ (fun h ↦ -(I • localLog ℂ A (conjExp (-lam) 0 (-(lam + h))))) h :=
      ((AnalyticAt.comp (g := localLog ℂ A) (f := fun h ↦ conjExp (-lam) 0 (-(lam + h))) hl'
        hc).fun_const_smul (c := I)).fun_neg
    exact h'
  have hFb (lam h : A) (hl : ‖lam‖ ≤ s / 4) (hh : ‖h‖ < R) :
      ‖linkChart (-lam) 0 (-(lam + h))‖ ≤ 2 := by
    have hn := hnear lam h hl hh
    rw [linkChart, norm_neg, hI]
    calc _ ≤ 2 / ρL * ‖conjExp (-lam) 0 (-(lam + h)) - 1‖ := (hL _ hn).2
      _ ≤ 2 / ρL * ρL := by gcongr
      _ = 2 := by field_simp
  -- uniform Taylor along the complex line through `0` and `v` (Cauchy estimates, `M = 2`)
  have hline (lam v : A) (hl : ‖lam‖ ≤ s / 4) (hv : ‖v‖ ≤ R / 4) :
      ‖linkChart (-lam) 0 (-(lam + v)) -
          fderiv ℂ (fun h ↦ linkChart (-lam) 0 (-(lam + h))) 0 v‖ ≤ 16 / R ^ 2 * ‖v‖ ^ 2 ∧
        ‖fderiv ℂ (fun h ↦ linkChart (-lam) 0 (-(lam + h))) 0 v‖ ≤ 4 / R * ‖v‖ := by
    rcases eq_or_ne v 0 with rfl | hv0
    · simp [linkChart_self_zero]
    have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv0
    have hu : ‖((‖v‖⁻¹ : ℝ) : ℂ) • v‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hn]
    have htu : ((‖v‖ : ℝ) : ℂ) • ((‖v‖⁻¹ : ℝ) : ℂ) • v = v := by
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hn, Complex.ofReal_one, one_smul]
    have hpt (t : ℂ) (ht : ‖t‖ < R) : ‖(0 : A) + t • ((‖v‖⁻¹ : ℝ) : ℂ) • v‖ < R := by
      rw [zero_add, norm_smul, hu, mul_one]
      exact ht
    have han (t : ℂ) (ht : ‖t‖ < R) := hF lam _ hl (hpt t ht)
    have hM (t : ℂ) (ht : ‖t‖ < R) := hFb lam _ hl (hpt t ht)
    have h1 := norm_sub_sub_fderiv_line_le hR han hM (t := ((‖v‖ : ℝ) : ℂ))
      (by rw [Complex.norm_real, Real.norm_eq_abs, abs_norm]; exact hv)
    have h2 := norm_fderiv_line_le hR han hM
    simp only [zero_add, htu, add_zero, linkChart_self_zero, sub_zero, Complex.norm_real,
      Real.norm_eq_abs, abs_norm] at h1
    refine ⟨by linarith, ?_⟩
    calc _ = ‖fderiv ℂ (fun h ↦ linkChart (-lam) 0 (-(lam + h))) 0
          (((‖v‖ : ℝ) : ℂ) • ((‖v‖⁻¹ : ℝ) : ℂ) • v)‖ := by rw [htu]
      _ = ‖v‖ * ‖fderiv ℂ (fun h ↦ linkChart (-lam) 0 (-(lam + h))) 0
          (((‖v‖⁻¹ : ℝ) : ℂ) • v)‖ := by
        rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_norm]
      _ ≤ ‖v‖ * (2 * 2 / R) := by gcongr
      _ = 4 / R * ‖v‖ := by ring
  -- the radius and the constant
  have hρ : 0 < min (min (s / 4) (1 / 2)) (min (R / 4) (min (ρB / 4) (ρB * R / 8))) :=
    lt_min (lt_min (by positivity) (by norm_num)) (lt_min (by positivity)
      (lt_min (by positivity) (by positivity)))
  refine ⟨_, hρ, 16 / R ^ 2 + CB * 4 * (8 / R), by positivity, fun lam v a hl hv ha ↦ ?_⟩
  simp only [le_min_iff] at hl hv ha
  obtain ⟨⟨hl4, hl2⟩, -⟩ := hl
  obtain ⟨-, hvR, -, hvB⟩ := hv
  obtain ⟨-, -, haB, -⟩ := ha
  obtain ⟨hT, hD⟩ := hline lam v hl4 hvR
  set W := linkChart (-lam) 0 (-(lam + v)) with hW_def
  set D := fderiv ℂ (fun h ↦ linkChart (-lam) 0 (-(lam + h))) 0 v with hD_def
  have hWn : ‖W‖ ≤ 8 / R * ‖v‖ := by
    have h16 : 16 / R ^ 2 * ‖v‖ ^ 2 ≤ 4 / R * ‖v‖ := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hR]
      nlinarith [mul_le_mul_of_nonneg_left hvR (by positivity : 0 ≤ 16 * ‖v‖ * R)]
    have h8 : 8 / R * ‖v‖ = 4 / R * ‖v‖ + 4 / R * ‖v‖ := by ring
    calc ‖W‖ = ‖(W - D) + D‖ := by rw [sub_add_cancel]
      _ ≤ ‖W - D‖ + ‖D‖ := norm_add_le _ _
      _ ≤ 8 / R * ‖v‖ := by linarith
  -- the conjugated field `X₀ = e^{-iλ} a e^{iλ}`
  set X₀ := exp (-(I • lam)) * a * exp (I • lam) with hX₀_def
  have he : Real.exp ‖lam‖ * Real.exp ‖lam‖ ≤ 4 := by
    rw [← Real.exp_add]
    calc Real.exp (‖lam‖ + ‖lam‖) ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith)
      _ ≤ 4 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have hXn : ‖X₀‖ ≤ 4 * ‖a‖ := by
    calc ‖X₀‖ ≤ ‖exp (-(I • lam))‖ * ‖a‖ * ‖exp (I • lam)‖ :=
          (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
      _ ≤ Real.exp ‖lam‖ * ‖a‖ * Real.exp ‖lam‖ := by
          gcongr
          · simpa [hI] using norm_exp_le_exp_norm h1 (-(I • lam))
          · simpa [hI] using norm_exp_le_exp_norm h1 (I • lam)
      _ = (Real.exp ‖lam‖ * Real.exp ‖lam‖) * ‖a‖ := by ring
      _ ≤ 4 * ‖a‖ := by gcongr
  -- `e^{iX₀} = e^{-iλ} e^{ia} e^{iλ}`, `e^{iW} = e^{-iλ} e^{i(λ+v)}`
  have hinv : exp (I • lam) * exp (-(I • lam)) = 1 := exp_mul_exp_neg_cstar _
  have hinv' : exp (-(I • lam)) * exp (I • lam) = 1 := by
    simpa using exp_mul_exp_neg_cstar (-(I • lam))
  have hexpX : exp (I • X₀) = exp (-(I • lam)) * exp (I • a) * exp (I • lam) := by
    let u : Aˣ := ⟨exp (-(I • lam)), exp (I • lam), hinv', hinv⟩
    have hu : I • X₀ = (u : A) * (I • a) * ↑u⁻¹ := by
      simp only [hX₀_def, u, Units.inv_mk, mul_smul_comm, smul_mul_assoc]
    rw [hu, exp_units_conj]
    rfl
  have hexpW : exp (I • W) = exp (-(I • lam)) * exp (I • (lam + v)) := by
    have hn := hnear lam v hl4 (by linarith)
    rw [hW_def, linkChart, smul_neg, smul_smul, I_mul_I, neg_one_smul, neg_neg, (hL _ hn).1,
      hconj]
  have hprod : conjExp (-lam) a (-(lam + v)) = exp (I • X₀) * exp (I • W) := by
    rw [hexpX, hexpW, conjExp, smul_neg, smul_neg, neg_neg]
    calc exp (-(I • lam)) * exp (I • a) * exp (I • (lam + v)) =
          exp (-(I • lam)) * exp (I • a) * (exp (I • lam) * exp (-(I • lam))) *
            exp (I • (lam + v)) := by rw [hinv, mul_one]
      _ = _ := by simp only [mul_assoc]
  -- the product formula to second order
  have hx : ‖I • X₀‖ ≤ ρB := by rw [hI]; linarith
  have hy : ‖I • W‖ ≤ ρB := by
    rw [hI]
    calc ‖W‖ ≤ 8 / R * ‖v‖ := hWn
      _ ≤ 8 / R * (ρB * R / 8) := by gcongr
      _ = ρB := by field_simp
  obtain ⟨-, -, hE, -⟩ := hB (I • X₀) (I • W) hx hy
  set E := localLog ℂ A (exp (I • X₀) * exp (I • W)) - I • X₀ - I • W with hE_def
  have hlink : linkChart (-lam) a (-(lam + v)) = X₀ + W - I • E := by
    rw [linkChart, hprod, hE_def]
    simp only [smul_sub, smul_smul, I_mul_I, neg_one_smul]
    abel
  rw [hlink]
  rw [hI, hI] at hE
  calc ‖X₀ + W - I • E - X₀ - D‖ = ‖(W - D) - I • E‖ := by congr 1; abel
    _ ≤ ‖W - D‖ + ‖E‖ := by rw [← hI E]; exact norm_sub_le _ _
    _ ≤ 16 / R ^ 2 * ‖v‖ ^ 2 + CB * (4 * ‖a‖) * (8 / R * ‖v‖) := by
        refine add_le_add hT (hE.trans ?_)
        gcongr
    _ = (16 / R ^ 2 + CB * 4 * (8 / R)) * (‖a‖ * ‖v‖ + ‖v‖ ^ 2) -
          CB * 4 * (8 / R) * ‖v‖ ^ 2 - 16 / R ^ 2 * (‖a‖ * ‖v‖) := by ring
    _ ≤ _ := by
        have : 0 ≤ CB * 4 * (8 / R) * ‖v‖ ^ 2 := by positivity
        have : 0 ≤ 16 / R ^ 2 * (‖a‖ * ‖v‖) := by positivity
        linarith

/-- **The corrected CMP 99a (1.85)** (T. Bałaban, CMP 99 (1985) 75, (1.84)–(1.85) with the
pure-gauge quadratic term; Divergences CMP99a-1.85; rs28 `l2.md` (L2.7)): there are `ρ > 0` and
`C`, depending on `A` only, such that at every spacing `η > 0`, for `‖λ‖, η ‖v‖, η ‖A‖ ≤ ρ`, the
remainder `𝔉₂` of `η⁻¹ linkChart (-λ) (η A) (-(λ + η v)) = Ad(e^{-iλ}) A + g(λ) v + η 𝔉₂`, with
`g(λ) = D_h linkChart (-λ) 0 (-(λ + h))` at `h = 0` ((1.82)), obeys
`‖𝔉₂‖ ≤ C (‖A‖ ‖v‖ + ‖v‖²)`, uniformly in `λ` and `η`. The printed bound without `‖v‖²` is false
(`not_exists_norm_linkChart_sub_le`). -/
theorem exists_norm_linkChart_remainder_le : ∃ ρ > 0, ∃ C ≥ 0, ∀ η : ℝ, 0 < η →
    ∀ lam v a : A, ‖lam‖ ≤ ρ → η * ‖v‖ ≤ ρ → η * ‖a‖ ≤ ρ →
      ‖(η : ℂ)⁻¹ • linkChart (-lam) ((η : ℂ) • a) (-(lam + (η : ℂ) • v)) -
          exp (-(I • lam)) * a * exp (I • lam) -
          fderiv ℂ (fun h ↦ linkChart (-lam) 0 (-(lam + h))) 0 v‖ ≤
        η * (C * (‖a‖ * ‖v‖ + ‖v‖ ^ 2)) := by
  obtain ⟨ρ, hρ, C, hC, h⟩ := exists_norm_linkChart_sub_conj_sub_fderiv_le (A := A)
  refine ⟨ρ, hρ, C, hC, fun η hη lam v a hl hv ha ↦ ?_⟩
  have hn (x : A) : ‖(η : ℂ) • x‖ = η * ‖x‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη]
  have hη0 : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hη.ne'
  have key := h lam ((η : ℂ) • v) ((η : ℂ) • a) hl (by rwa [hn]) (by rwa [hn])
  rw [map_smul, mul_smul_comm, smul_mul_assoc, hn, hn] at key
  have e : (η : ℂ)⁻¹ • linkChart (-lam) ((η : ℂ) • a) (-(lam + (η : ℂ) • v)) -
      exp (-(I • lam)) * a * exp (I • lam) -
      fderiv ℂ (fun h ↦ linkChart (-lam) 0 (-(lam + h))) 0 v =
      (η : ℂ)⁻¹ • (linkChart (-lam) ((η : ℂ) • a) (-(lam + (η : ℂ) • v)) -
        (η : ℂ) • (exp (-(I • lam)) * a * exp (I • lam)) -
        (η : ℂ) • fderiv ℂ (fun h ↦ linkChart (-lam) 0 (-(lam + h))) 0 v) := by
    rw [smul_sub, smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ hη0, one_smul, one_smul]
  rw [e, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη]
  calc η⁻¹ * ‖_‖ ≤ η⁻¹ * (C * (η * ‖a‖ * (η * ‖v‖) + (η * ‖v‖) ^ 2)) := by gcongr
    _ = η * (C * (‖a‖ * ‖v‖ + ‖v‖ ^ 2)) := by field_simp

end Remainder

/-! ### The exponentials of real combinations of `σ₃` and `σ₁` -/

section Pauli

/-- **`exp (i (a σ₃ + b σ₁))`** for `a² + b² = r²`, `r ≠ 0`: `cos r + i (sin r / r) (a σ₃ + b σ₁)`,
entrywise. -/
theorem exp_I_smul_pauli_two_add_pauli_zero {a b r : ℝ} (hr : r ≠ 0)
    (hab : a ^ 2 + b ^ 2 = r ^ 2) :
    exp (I • ((a : ℂ) • pauli 2 + (b : ℂ) • pauli 0)) =
      !![(Real.cos r : ℂ) + I * ((Real.sin r / r * a : ℝ) : ℂ), I * ((Real.sin r / r * b : ℝ) : ℂ);
        I * ((Real.sin r / r * b : ℝ) : ℂ),
        (Real.cos r : ℂ) - I * ((Real.sin r / r * a : ℝ) : ℂ)] := by
  rw [exp_eq_of_mul_self_eq_neg (𝕂 := ℂ) hr]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [pauli] <;> ring
  · have hab' : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 = (r : ℂ) ^ 2 := by exact_mod_cast hab
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [pauli, Fin.isValue, cons_val, smul_of, smul_cons, smul_eq_mul, mul_one, mul_zero,
        smul_empty, mul_neg, cons_val_zero, of_add_of, add_cons, head_cons, add_zero, tail_cons,
        zero_add, empty_add_empty, Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, of_apply, cons_val',
        cons_val_fin_one, cons_val_one, Fin.sum_univ_two, neg_mul, neg_neg, coe_algebraMap,
        Matrix.neg_apply, Matrix.smul_apply, Nat.reduceAdd, ne_eq, zero_ne_one, one_ne_zero,
        not_false_eq_true, one_apply_ne, one_apply_eq, neg_zero] <;>
      first
      | ring1
      | linear_combination (-1 : ℂ) * hab' + ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) * I_sq

/-- **The `(0, 0)` entry of `e^{-iλ} e^{i(λ+w)} e^{-iλ} e^{i(λ-w)}`** at `λ = t σ₃`, `w = √3 t σ₁`
(`|λ ± w| = 2t`): its imaginary part is `2 sin³ t cos³ t`. -/
theorem im_pauliProduct_zero_zero {t : ℝ} (ht : t ≠ 0) :
    ((exp (I • (((-t : ℝ) : ℂ) • pauli 2 + ((0 : ℝ) : ℂ) • pauli 0)) *
        exp (I • ((t : ℂ) • pauli 2 + ((√3 * t : ℝ) : ℂ) • pauli 0)) *
      (exp (I • (((-t : ℝ) : ℂ) • pauli 2 + ((0 : ℝ) : ℂ) • pauli 0)) *
        exp (I • ((t : ℂ) • pauli 2 + ((-(√3 * t) : ℝ) : ℂ) • pauli 0)))) 0 0).im =
      2 * Real.sin t ^ 3 * Real.cos t ^ 3 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h2t : (2 * t) ≠ 0 := mul_ne_zero two_ne_zero ht
  have hc : Real.cos (2 * t) = Real.cos t ^ 2 - Real.sin t ^ 2 := Real.cos_two_mul' t
  have e1 : Real.sin t / t * -t = -Real.sin t := by field_simp
  have e2 : Real.sin (2 * t) / (2 * t) * t = Real.sin t * Real.cos t := by
    rw [Real.sin_two_mul]; field_simp
  have e3 : Real.sin (2 * t) / (2 * t) * (√3 * t) = √3 * (Real.sin t * Real.cos t) := by
    rw [Real.sin_two_mul]; field_simp
  have e4 : Real.sin (2 * t) / (2 * t) * -(√3 * t) = -(√3 * (Real.sin t * Real.cos t)) := by
    rw [Real.sin_two_mul]; field_simp
  rw [exp_I_smul_pauli_two_add_pauli_zero (r := t) ht (by ring),
    exp_I_smul_pauli_two_add_pauli_zero (r := 2 * t) h2t (by linear_combination t ^ 2 * h3),
    exp_I_smul_pauli_two_add_pauli_zero (r := 2 * t) h2t (by linear_combination t ^ 2 * h3),
    e1, e2, e3, e4, hc, mul_zero]
  generalize Real.sin t = s at *
  generalize Real.cos t = c at *
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    Complex.add_im, Complex.add_re, Complex.sub_im, Complex.sub_re, Complex.mul_im,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

end Pauli

/-! ### CMP 99a (1.85) as printed -/

/-- **CMP 99a (1.85) as printed is false** (T. Bałaban, CMP 99 (1985) 75, (1.84)–(1.85);
Divergences CMP99a-1.85): at every lattice spacing `η > 0` there are no radius `ρ > 0`, constant
`C` and `ℝ`-linear maps `g(λ)` such that for all `λ`, `v`, `A` in `𝔰𝔲(2)` (Hermitian, traceless)
with `‖λ‖, η ‖v‖, η ‖A‖ ≤ ρ` the remainder `𝔉₂` of
`η⁻¹ linkChart (-λ) (η A) (-(λ + η v)) = Ad(e^{-iλ}) A + g(λ) v + η 𝔉₂` obeys
`‖𝔉₂‖ ≤ C ‖A‖ ‖v‖`. At `A = 0` the bound forces `linkChart (-λ) 0 (-(λ ± η v)) = ±η g(λ) v`, so
`e^{-iλ} e^{i(λ+ηv)} e^{-iλ} e^{i(λ-ηv)} = 1`, false at `λ = t σ₃`, `ηv = √3 t σ₁` for small
`t > 0` (`im_pauliProduct_zero_zero`). -/
theorem not_exists_norm_linkChart_sub_le {η : ℝ} (hη : 0 < η) :
    ¬ ∃ ρ > 0, ∃ C : ℝ, ∃ g : Matrix (Fin 2) (Fin 2) ℂ →
        Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ,
      ∀ lam v a : Matrix (Fin 2) (Fin 2) ℂ, lam.IsHermitian → v.IsHermitian → a.IsHermitian →
        lam.trace = 0 → v.trace = 0 → a.trace = 0 → ‖lam‖ ≤ ρ → η * ‖v‖ ≤ ρ → η * ‖a‖ ≤ ρ →
        ‖(η : ℂ)⁻¹ • linkChart (-lam) ((η : ℂ) • a) (-(lam + (η : ℂ) • v)) -
            exp (-(I • lam)) * a * exp (I • lam) - g lam v‖ ≤ η * (C * (‖a‖ * ‖v‖)) := by
  rintro ⟨ρ, hρ, C, g, h⟩
  obtain ⟨δ, hδ, hexp⟩ := Metric.eventually_nhds_iff.1
    (eventually_exp_linkChart (A := Matrix (Fin 2) (Fin 2) ℂ))
  have hsa (r : ℝ) : IsSelfAdjoint (r : ℂ) := Complex.conj_ofReal r
  set K : ℝ := ‖pauli 2‖ + 2 * ‖pauli 0‖ + 1 with hK
  have hK1 : 1 ≤ K := by have := norm_nonneg (pauli 2); have := norm_nonneg (pauli 0); linarith
  have hm : 0 < min (min ρ (δ / 2)) 1 := lt_min (lt_min hρ (by linarith)) one_pos
  set t : ℝ := min (min ρ (δ / 2)) 1 / (2 * K) with ht_def
  have ht : 0 < t := div_pos hm (by linarith)
  have htK : t * K ≤ min (min ρ (δ / 2)) 1 / 2 := by
    rw [ht_def, div_mul_eq_mul_div, mul_comm (2 : ℝ) K, ← div_div, mul_div_assoc,
      div_self (by linarith : K ≠ 0), mul_one]
  have hρt : t * K ≤ ρ / 2 :=
    htK.trans (div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) two_pos.le)
  have hδt : t * K ≤ δ / 4 := by
    have := htK.trans (div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _))
      two_pos.le)
    linarith
  have h1t : t * K ≤ 1 / 2 :=
    htK.trans (div_le_div_of_nonneg_right (min_le_right _ _) two_pos.le)
  have hZ := norm_nonneg (pauli 2)
  have hX := norm_nonneg (pauli 0)
  have h3 : √3 ≤ 2 := by
    rw [show (2 : ℝ) = √(2 ^ 2) by rw [Real.sqrt_sq two_pos.le]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have h30 : 0 ≤ √3 := Real.sqrt_nonneg 3
  have hnorm (r : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) : ‖(r : ℂ) • M‖ = |r| * ‖M‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  -- the counterexample `λ = t σ₃`, `η v = w = √3 t σ₁`, `A = 0`
  have hlamN : ‖(t : ℂ) • pauli 2‖ ≤ t * ‖pauli 2‖ := by rw [hnorm, abs_of_pos ht]
  have hwN : ‖((√3 * t : ℝ) : ℂ) • pauli 0‖ ≤ 2 * t * ‖pauli 0‖ := by
    rw [hnorm, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (by nlinarith) hX
  have hw : (η : ℂ) • (((√3 * t / η : ℝ) : ℂ) • pauli 0) = ((√3 * t : ℝ) : ℂ) • pauli 0 := by
    rw [smul_smul, ← Complex.ofReal_mul, mul_div_cancel₀ _ hη.ne']
  have hvN : η * ‖((√3 * t / η : ℝ) : ℂ) • pauli 0‖ ≤ ρ := by
    have : η * ‖((√3 * t / η : ℝ) : ℂ) • pauli 0‖ = ‖((√3 * t : ℝ) : ℂ) • pauli 0‖ := by
      rw [← hw, norm_smul (η : ℂ), Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη]
    rw [this]
    nlinarith
  have hrem (u : Matrix (Fin 2) (Fin 2) ℂ) (hu : u.IsHermitian) (hut : u.trace = 0)
      (huN : η * ‖u‖ ≤ ρ) :
      (η : ℂ)⁻¹ • linkChart (-((t : ℂ) • pauli 2)) 0 (-((t : ℂ) • pauli 2 + (η : ℂ) • u)) =
        g ((t : ℂ) • pauli 2) u := by
    have := h ((t : ℂ) • pauli 2) u 0 ((isHermitian_pauli 2).smul (hsa t)) hu
      isHermitian_zero (by rw [trace_smul, trace_pauli, smul_zero]) hut (trace_zero _ _)
      (by nlinarith) huN (by simp [hρ.le])
    simp only [smul_zero, mul_zero, zero_mul, norm_zero, sub_zero] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  -- `linkChart (-λ) 0 (-(λ - w)) = -linkChart (-λ) 0 (-(λ + w))`
  have hv := (isHermitian_pauli 0).smul (hsa (√3 * t / η))
  have hvt : trace (((√3 * t / η : ℝ) : ℂ) • pauli 0) = 0 := by
    rw [trace_smul, trace_pauli, smul_zero]
  have Ep := hrem _ hv hvt hvN
  have Em := hrem _ hv.neg (by rw [trace_neg, hvt, neg_zero]) (by rwa [norm_neg])
  rw [hw] at Ep
  rw [smul_neg (η : ℂ), hw, map_neg, ← Ep, ← smul_neg ((η : ℂ)⁻¹)] at Em
  have hL := smul_right_injective _ (inv_ne_zero (Complex.ofReal_ne_zero.2 hη.ne')) Em
  -- both charts are logarithms: `e^{-iλ} e^{i(λ+w)} e^{-iλ} e^{i(λ-w)} = 1`
  have hy (u : Matrix (Fin 2) (Fin 2) ℂ) (hu : ‖u‖ ≤ 2 * t * ‖pauli 0‖) :
      dist (-((t : ℂ) • pauli 2), (0 : Matrix (Fin 2) (Fin 2) ℂ), -((t : ℂ) • pauli 2 + u)) 0 <
        δ := by
    rw [dist_zero_right]
    refine lt_of_le_of_lt (norm_prod_le_iff.2 ⟨?_, norm_prod_le_iff.2 ⟨?_, ?_⟩⟩)
      (by linarith : δ / 2 < δ)
    · rw [norm_neg]; nlinarith
    · rw [norm_zero]; linarith
    · rw [norm_neg]; nlinarith [norm_add_le ((t : ℂ) • pauli 2) u]
  have Pp := hexp (hy _ hwN)
  have Pm := hexp (hy (-(((√3 * t : ℝ) : ℂ) • pauli 0)) (by rwa [norm_neg]))
  have hprod := congrArg₂ (· * ·) Pp Pm
  simp only at hprod
  rw [hL, smul_neg, exp_mul_exp_neg_cstar] at hprod
  simp only [conjExp, smul_zero, NormedSpace.exp_zero, mul_one] at hprod
  have hA : I • -((t : ℂ) • pauli 2) =
      I • (((-t : ℝ) : ℂ) • pauli 2 + ((0 : ℝ) : ℂ) • pauli 0) := by
    simp
  have hB : -(I • -((t : ℂ) • pauli 2 + ((√3 * t : ℝ) : ℂ) • pauli 0)) =
      I • ((t : ℂ) • pauli 2 + ((√3 * t : ℝ) : ℂ) • pauli 0) := by rw [smul_neg, neg_neg]
  have hC : -(I • -((t : ℂ) • pauli 2 + -(((√3 * t : ℝ) : ℂ) • pauli 0))) =
      I • ((t : ℂ) • pauli 2 + ((-(√3 * t) : ℝ) : ℂ) • pauli 0) := by
    rw [smul_neg, neg_neg, Complex.ofReal_neg, neg_smul]
  rw [hA, hB, hC] at hprod
  have him := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 0).im) hprod
  simp only [im_pauliProduct_zero_zero ht.ne', one_apply_eq, Complex.one_im] at him
  have htle : t ≤ 1 / 2 := by nlinarith
  have ht2 : t < Real.pi / 2 := by linarith [Real.one_le_pi_div_two]
  have hs := Real.sin_pos_of_pos_of_lt_pi ht (by linarith)
  have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith, ht2⟩
  have : 0 < 2 * Real.sin t ^ 3 * Real.cos t ^ 3 := by positivity
  linarith

end LatticeGauge
