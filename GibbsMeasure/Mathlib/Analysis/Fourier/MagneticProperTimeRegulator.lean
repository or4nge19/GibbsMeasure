/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.MagneticRegulator
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# The proper-time infrared regulator

The function `ψ(λ) = (1 - e^{-λ})/λ = ∫₀¹ e^{-sλ} ds` (`Real.oneSubExpNegDiv`, the slope of
`1 - e^{-λ}` at `0`) is analytic and positive, and `w(λ) = 1/ψ(λ) - λ = λ/(e^λ - 1)`
(`Real.expRegulator`) is smooth with `λ + w(λ) ≥ ½ (1 + λ)` for `λ ≥ 0`
(`Real.half_one_add_le_add_expRegulator`). On `(0, ∞)` its first three derivatives are explicit
(`Real.deriv_expRegulator_of_pos`, ...), and they decay exponentially:
`(1 + λ)³ |w^{(m)}(λ)| ≤ M` for `λ ≥ 0`, `m ≤ 3` (`Real.exists_bound_expRegulator`).

For a jet `H = ε + H₁ + H₂` with scalar part `ε` of degree zero, the **proper-time regulator** is
`W̄ = w(H)_⋆ = funCalc θ ε H₁ H₂ w` (`properTimeRegulator`), the second-order functional calculus
of `w` ([CA] §10.6, Lemma proper-time, (proper-time-2)).

* `IsPeriodic.exists_bound`, `exists_derivBound_of_periodic`: smooth periodic symbols have
  bounded partial derivatives of every order; `DerivBound.mono_zpow`: raising the weight exponent.
* `Jet3.ofFun`, `smooth_funCalc_ofFun`, `periodic_funCalc`: the functional calculus of a smooth
  function is smooth, and periodic for periodic `ε`, `H₁`, `H₂`.
* `traceNorm_integral_le_of_norm_le`: `(2π)^{-d} ∫ ‖X‖₁ / w ≤ n c` from `‖X‖ ≤ c w`.
* `Real.heatMoment`, `Real.deriv_oneSubExpNegDiv`: `ψ^{(m)}(λ) = ∫₀¹ (-s)^m e^{-sλ} ds`;
  `properTimePropagator_eq_integral`: **`G̃ = ∫₀¹ e^{-sH}_⋆ ds`** coefficient by coefficient
  ([CA] (proper-time-2)).
* `Jet3.HasDerivs.mul`, `Jet3.HasDerivs.eq_zero_of_const`: the Leibniz rule to third order, and
  a constant has vanishing derivatives.
* `ofScalar_add_properTimeRegulator`, `star_properTimePropagator`,
  `starInv_ofScalar_add_properTimeRegulator`: **`H + W̄ = (λ + w)(H)_⋆` and its `⋆`-inverse is the
  proper-time propagator `G̃ = ψ(H)_⋆`** (`properTimePropagator`; [CA] Lemma proper-time (i));
  `regulatedTrace_properTimeRegulator`: `τ[W̄] = ½ Tr_□ (G̃ ⋆ O)₂` ([CA] (proper-time-a), first
  equality).
* `exists_isAdmissible_properTimeRegulator`: **`W̄` is an admissible infrared family** for `H`
  with weight `1 + ε` and `γ = ½` ([CA] Lemma proper-time (ii)): `H₀ + W̄₀ = ε + w(ε) ≥ ½(1 + ε)`
  (a1); the constants `C_v`, `C₁` of (a2)–(a3) depend only on the bound `C_H` of `H` and of the
  relative derivatives `|∂ε|, |∂²ε| ≤ C_H (1 + ε)`, on `d` and on the fibre dimension: not on
  `ε` itself (for the lattice Laplacian at spacing `η`, not on `η`), nor on `F` or `θ`.

## References

* [CA] *Theorem 0: complete account*, §10.6, Lemma (the proper-time regulator and the heat
  integral) and Lemma (second-order magnetic functional calculus on the lattice).
-/

@[expose] public section

open Complex Finset MeasureTheory Filter Topology
open scoped ContDiff Matrix

/-! ### The scalar functions -/

namespace Real

/-- `ψ(λ) = (1 - e^{-λ})/λ`, `ψ(0) = 1`: the slope at `0` of `λ ↦ 1 - e^{-λ}`. -/
noncomputable def oneSubExpNegDiv : ℝ → ℝ :=
  dslope (fun x ↦ 1 - exp (-x)) 0

theorem oneSubExpNegDiv_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    oneSubExpNegDiv x = (1 - exp (-x)) / x := by
  rw [oneSubExpNegDiv, dslope_of_ne _ hx, slope_def_field]
  simp

theorem oneSubExpNegDiv_zero : oneSubExpNegDiv 0 = 1 := by
  rw [oneSubExpNegDiv, dslope_same]
  have h : HasDerivAt (fun x : ℝ ↦ 1 - exp (-x)) 1 0 := by
    have := ((hasDerivAt_neg (0 : ℝ)).exp).const_sub 1
    simpa using this
  exact h.deriv

/-- **`ψ` is analytic.** -/
theorem analyticAt_oneSubExpNegDiv (x : ℝ) : AnalyticAt ℝ oneSubExpNegDiv x := by
  have he (y : ℝ) : AnalyticAt ℝ (fun x : ℝ ↦ exp (-x)) y :=
    analyticAt_rexp.comp analyticAt_id.neg
  have hf : AnalyticAt ℝ (fun x : ℝ ↦ 1 - exp (-x)) 0 := analyticAt_const.sub (he 0)
  by_cases hx : x = 0
  · subst hx
    obtain ⟨p, hp⟩ := hf
    exact ⟨_, hp.has_fpower_series_dslope_fslope⟩
  · have h1 : AnalyticAt ℝ (fun y : ℝ ↦ (1 - exp (-y)) / y) x :=
      (analyticAt_const.sub (he x)).div analyticAt_id hx
    refine h1.congr ?_
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact (oneSubExpNegDiv_of_ne_zero hy).symm

theorem contDiff_oneSubExpNegDiv {n : WithTop ℕ∞} : ContDiff ℝ n oneSubExpNegDiv :=
  AnalyticOnNhd.contDiff fun x _ ↦ analyticAt_oneSubExpNegDiv x

/-- **`ψ > 0`.** -/
theorem oneSubExpNegDiv_pos (x : ℝ) : 0 < oneSubExpNegDiv x := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · rw [oneSubExpNegDiv_of_ne_zero hx.ne]
    have : 1 < exp (-x) := Real.one_lt_exp_iff.2 (by linarith)
    exact div_pos_of_neg_of_neg (by linarith) hx
  · rw [hx, oneSubExpNegDiv_zero]
    exact one_pos
  · rw [oneSubExpNegDiv_of_ne_zero hx.ne']
    have : exp (-x) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    exact div_pos (by linarith) hx

theorem oneSubExpNegDiv_le_one {x : ℝ} (hx : 0 ≤ x) : oneSubExpNegDiv x ≤ 1 := by
  rcases hx.lt_or_eq with hx | hx
  · rw [oneSubExpNegDiv_of_ne_zero hx.ne', div_le_one hx]
    linarith [Real.add_one_le_exp (-x)]
  · rw [← hx, oneSubExpNegDiv_zero]

theorem mul_oneSubExpNegDiv_le_one {x : ℝ} (hx : 0 ≤ x) : x * oneSubExpNegDiv x ≤ 1 := by
  rcases hx.lt_or_eq with hx | hx
  · rw [oneSubExpNegDiv_of_ne_zero hx.ne', mul_div_cancel₀ _ hx.ne']
    linarith [Real.exp_pos (-x)]
  · rw [← hx, zero_mul]
    exact zero_le_one

/-- `w(λ) = 1/ψ(λ) - λ = λ/(e^λ - 1)`. -/
noncomputable def expRegulator (x : ℝ) : ℝ :=
  (oneSubExpNegDiv x)⁻¹ - x

theorem contDiff_expRegulator {n : WithTop ℕ∞} : ContDiff ℝ n expRegulator :=
  (contDiff_oneSubExpNegDiv.inv fun x ↦ (oneSubExpNegDiv_pos x).ne').sub contDiff_id

/-- **`λ + w(λ) = λ/(1 - e^{-λ}) ≥ max(1, λ) ≥ ½(1 + λ)`** for `λ ≥ 0` ([CA] (proper-time-3)). -/
theorem half_one_add_le_add_expRegulator {x : ℝ} (hx : 0 ≤ x) :
    (1 + x) / 2 ≤ x + expRegulator x := by
  have hψ := oneSubExpNegDiv_pos x
  have h1 : 1 ≤ (oneSubExpNegDiv x)⁻¹ := one_le_inv_iff₀.2 ⟨hψ, oneSubExpNegDiv_le_one hx⟩
  have h2 : x ≤ (oneSubExpNegDiv x)⁻¹ := by
    have := mul_le_mul_of_nonneg_right (mul_oneSubExpNegDiv_le_one hx) (inv_nonneg.2 hψ.le)
    rwa [mul_assoc, mul_inv_cancel₀ hψ.ne', mul_one, one_mul] at this
  rw [expRegulator]
  linarith

theorem expRegulator_of_pos {x : ℝ} (hx : 0 < x) : expRegulator x = x / (exp x - 1) := by
  have hE : 1 < exp x := one_lt_exp_iff.2 hx
  have hE' : exp (-x) < 1 := exp_lt_one_iff.2 (by linarith)
  have h1 : 1 - exp (-x) ≠ 0 := by linarith
  have h2 : exp x - 1 ≠ 0 := by linarith
  rw [expRegulator, oneSubExpNegDiv_of_ne_zero hx.ne', inv_div, exp_neg]
  have hE0 : exp x ≠ 0 := (exp_pos x).ne'
  field_simp
  ring

/-- `w'` on `(0, ∞)`. -/
noncomputable def expRegulator₁ (x : ℝ) : ℝ :=
  1 / (exp x - 1) - x * exp x / (exp x - 1) ^ 2

/-- `w''` on `(0, ∞)`. -/
noncomputable def expRegulator₂ (x : ℝ) : ℝ :=
  -((2 + x) * exp x / (exp x - 1) ^ 2) + 2 * x * exp x ^ 2 / (exp x - 1) ^ 3

/-- `w'''` on `(0, ∞)`. -/
noncomputable def expRegulator₃ (x : ℝ) : ℝ :=
  -((3 + x) * exp x / (exp x - 1) ^ 2) + (6 + 6 * x) * exp x ^ 2 / (exp x - 1) ^ 3 -
    6 * x * exp x ^ 3 / (exp x - 1) ^ 4

theorem hasDerivAt_expRegulator₀ {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x ↦ x / (exp x - 1)) (expRegulator₁ x) x := by
  have hD : exp x - 1 ≠ 0 := by linarith [one_lt_exp_iff.2 hx]
  have h := (hasDerivAt_id x).div ((hasDerivAt_exp x).sub_const 1) hD
  refine h.congr_deriv ?_
  simp only [expRegulator₁, id]
  field_simp

theorem hasDerivAt_expRegulator₁ {x : ℝ} (hx : 0 < x) :
    HasDerivAt expRegulator₁ (expRegulator₂ x) x := by
  have hD : exp x - 1 ≠ 0 := by linarith [one_lt_exp_iff.2 hx]
  have hd : HasDerivAt (fun x ↦ exp x - 1) (exp x) x := (hasDerivAt_exp x).sub_const 1
  have h := ((hasDerivAt_const x (1 : ℝ)).div hd hD).sub
    (((hasDerivAt_id x).mul (hasDerivAt_exp x)).div (hd.pow 2) (pow_ne_zero 2 hD))
  refine h.congr_deriv ?_
  simp only [expRegulator₂, id, Pi.pow_apply, Pi.mul_apply]
  field_simp
  ring

theorem hasDerivAt_expRegulator₂ {x : ℝ} (hx : 0 < x) :
    HasDerivAt expRegulator₂ (expRegulator₃ x) x := by
  have hD : exp x - 1 ≠ 0 := by linarith [one_lt_exp_iff.2 hx]
  have hd : HasDerivAt (fun x ↦ exp x - 1) (exp x) x := (hasDerivAt_exp x).sub_const 1
  have h := ((((hasDerivAt_id x).const_add 2).mul (hasDerivAt_exp x)).div (hd.pow 2)
    (pow_ne_zero 2 hD)).neg.add
    ((((hasDerivAt_id x).const_mul 2).mul ((hasDerivAt_exp x).pow 2)).div (hd.pow 3)
      (pow_ne_zero 3 hD))
  refine h.congr_deriv ?_
  simp only [expRegulator₃, id, Pi.pow_apply, Pi.mul_apply]
  field_simp
  ring

theorem deriv_expRegulator_of_pos {x : ℝ} (hx : 0 < x) :
    deriv expRegulator x = expRegulator₁ x := by
  have h : expRegulator =ᶠ[𝓝 x] fun x ↦ x / (exp x - 1) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    exact expRegulator_of_pos hy
  rw [h.deriv_eq]
  exact (hasDerivAt_expRegulator₀ hx).deriv

theorem deriv_deriv_expRegulator_of_pos {x : ℝ} (hx : 0 < x) :
    deriv (deriv expRegulator) x = expRegulator₂ x := by
  have h : deriv expRegulator =ᶠ[𝓝 x] expRegulator₁ := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    exact deriv_expRegulator_of_pos hy
  rw [h.deriv_eq]
  exact (hasDerivAt_expRegulator₁ hx).deriv

theorem deriv_deriv_deriv_expRegulator_of_pos {x : ℝ} (hx : 0 < x) :
    deriv (deriv (deriv expRegulator)) x = expRegulator₃ x := by
  have h : deriv (deriv expRegulator) =ᶠ[𝓝 x] expRegulator₂ := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    exact deriv_deriv_expRegulator_of_pos hy
  rw [h.deriv_eq]
  exact (hasDerivAt_expRegulator₂ hx).deriv

/-- On `[1, ∞)`, `w`, `w'`, `w''`, `w'''` are at most `148 (1 + x) e^{-x}`: with
`t = e^x / (e^x - 1) ≤ 2` and `u = 1 / (e^x - 1) ≤ 2 e^{-x}`,
`w''' = -(3 + x) t u + (6 + 6x) t² u - 6x t³ u`, and similarly for the others. -/
theorem abs_expRegulator_le_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    |x / (exp x - 1)| ≤ 148 * (1 + x) / exp x ∧ |expRegulator₁ x| ≤ 148 * (1 + x) / exp x ∧
      |expRegulator₂ x| ≤ 148 * (1 + x) / exp x ∧ |expRegulator₃ x| ≤ 148 * (1 + x) / exp x := by
  have hE2 : 2 ≤ exp x := by
    have := add_one_le_exp x
    linarith
  have hE : 0 < exp x := exp_pos x
  have hD : 0 < exp x - 1 := by linarith
  set t := exp x / (exp x - 1) with ht
  set u := 1 / (exp x - 1) with hu
  have ht0 : 0 ≤ t := by positivity
  have hu0 : 0 ≤ u := by positivity
  have ht2 : t ≤ 2 := by
    rw [ht, div_le_iff₀ hD]
    linarith
  have hu2 : u ≤ 2 / exp x := by
    rw [hu, div_le_div_iff₀ hD hE]
    linarith
  have hx0 : 0 ≤ x := by linarith
  have e₀ : x / (exp x - 1) = x * u := by rw [hu]; field_simp
  have e₁ : expRegulator₁ x = u - x * t * u := by
    rw [expRegulator₁, ht, hu]; field_simp
  have e₂ : expRegulator₂ x = -((2 + x) * t * u) + 2 * x * t ^ 2 * u := by
    rw [expRegulator₂, ht, hu]; field_simp
  have e₃ : expRegulator₃ x =
      -((3 + x) * t * u) + (6 + 6 * x) * t ^ 2 * u - 6 * x * t ^ 3 * u := by
    rw [expRegulator₃, ht, hu]; field_simp
  have key : 74 * (1 + x) * u ≤ 148 * (1 + x) / exp x := by
    have := mul_le_mul_of_nonneg_left hu2 (by positivity : (0 : ℝ) ≤ 74 * (1 + x))
    calc 74 * (1 + x) * u ≤ 74 * (1 + x) * (2 / exp x) := this
      _ = 148 * (1 + x) / exp x := by ring
  have ht' : t ^ 2 ≤ 4 := by nlinarith
  have ht'' : t ^ 3 ≤ 8 := by nlinarith
  have htu : t * u ≤ 2 * u := mul_le_mul_of_nonneg_right ht2 hu0
  have ht2u : t ^ 2 * u ≤ 4 * u := mul_le_mul_of_nonneg_right ht' hu0
  have ht3u : t ^ 3 * u ≤ 8 * u := mul_le_mul_of_nonneg_right ht'' hu0
  have htu0 : 0 ≤ t * u := mul_nonneg ht0 hu0
  have ht2u0 : 0 ≤ t ^ 2 * u := by positivity
  have ht3u0 : 0 ≤ t ^ 3 * u := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e₀, abs_of_nonneg (by positivity)]
    nlinarith
  · rw [e₁]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg hu0, abs_of_nonneg (by positivity)]
    nlinarith
  · rw [e₂]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    nlinarith
  · rw [e₃]
    refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    rw [abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity)]
    nlinarith

/-- **The decay of `w` and of its first three derivatives**: `(1 + λ)³ |w^{(m)}(λ)| ≤ M` on
`λ ≥ 0`, `m ≤ 3`. -/
theorem exists_bound_expRegulator :
    ∃ M, ∀ x, 0 ≤ x → (1 + x) ^ 3 * |expRegulator x| ≤ M ∧
      (1 + x) ^ 3 * |deriv expRegulator x| ≤ M ∧
      (1 + x) ^ 3 * |deriv (deriv expRegulator) x| ≤ M ∧
      (1 + x) ^ 3 * |deriv (deriv (deriv expRegulator)) x| ≤ M := by
  have h₀ : ContDiff ℝ ∞ expRegulator := contDiff_expRegulator
  have h₁ : ContDiff ℝ ∞ (deriv expRegulator) := (contDiff_infty_iff_deriv.1 h₀).2
  have h₂ : ContDiff ℝ ∞ (deriv (deriv expRegulator)) := (contDiff_infty_iff_deriv.1 h₁).2
  have h₃ : ContDiff ℝ ∞ (deriv (deriv (deriv expRegulator))) :=
    (contDiff_infty_iff_deriv.1 h₂).2
  have hc (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) :
      ∃ C, ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖(1 + x) ^ 3 * |g x|‖ ≤ C :=
    isCompact_Icc.exists_bound_of_continuousOn
      (((by fun_prop : Continuous fun x : ℝ ↦ (1 + x) ^ 3).mul
        hg.continuous.abs).continuousOn)
  obtain ⟨C₀, hC₀⟩ := hc _ h₀
  obtain ⟨C₁, hC₁⟩ := hc _ h₁
  obtain ⟨C₂, hC₂⟩ := hc _ h₂
  obtain ⟨C₃, hC₃⟩ := hc _ h₃
  set B := 148 * (24 * exp 1)
  have hfar (x : ℝ) (hx : 1 ≤ x) {y : ℝ} (hy : |y| ≤ 148 * (1 + x) / exp x) :
      (1 + x) ^ 3 * |y| ≤ B := by
    have hE : 0 < exp x := exp_pos x
    have h4 : (1 + x) ^ 4 ≤ 24 * exp 1 * exp x := by
      have := pow_div_factorial_le_exp (x := 1 + x) (by linarith) 4
      rw [exp_add] at this
      norm_num [Nat.factorial] at this
      linarith
    calc (1 + x) ^ 3 * |y| ≤ (1 + x) ^ 3 * (148 * (1 + x) / exp x) :=
          mul_le_mul_of_nonneg_left hy (by positivity)
      _ = 148 * (1 + x) ^ 4 / exp x := by ring
      _ ≤ 148 * (24 * exp 1 * exp x) / exp x := by gcongr
      _ = B := by field_simp; ring
  refine ⟨max (max (max C₀ C₁) (max C₂ C₃)) B, fun x hx ↦ ?_⟩
  rcases le_or_gt x 1 with h1 | h1
  · have hm : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx, h1⟩
    have n (C : ℝ) {z : ℝ} (hz : ‖z‖ ≤ C) : z ≤ C := (le_abs_self z).trans hz
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (n _ (hC₀ x hm)).trans (by simp only [le_max_iff, le_refl, true_or])
    · exact (n _ (hC₁ x hm)).trans (by simp only [le_max_iff, le_refl, true_or, or_true])
    · exact (n _ (hC₂ x hm)).trans (by simp only [le_max_iff, le_refl, true_or, or_true])
    · exact (n _ (hC₃ x hm)).trans (by simp only [le_max_iff, le_refl, true_or, or_true])
  · have hp : 0 < x := by linarith
    obtain ⟨a₀, a₁, a₂, a₃⟩ := abs_expRegulator_le_of_one_le h1.le
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [expRegulator_of_pos hp]
      exact (hfar x h1.le a₀).trans (le_max_right _ _)
    · rw [deriv_expRegulator_of_pos hp]
      exact (hfar x h1.le a₁).trans (le_max_right _ _)
    · rw [deriv_deriv_expRegulator_of_pos hp]
      exact (hfar x h1.le a₂).trans (le_max_right _ _)
    · rw [deriv_deriv_deriv_expRegulator_of_pos hp]
      exact (hfar x h1.le a₃).trans (le_max_right _ _)

/-- The moments `g_m(λ) = ∫₀¹ (-s)^m e^{-sλ} ds` of the heat semigroup over the unit proper
time. -/
noncomputable def heatMoment (m : ℕ) (x : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, (-s) ^ m * exp (-(s * x))

/-- **`g_m' = g_{m+1}`**: differentiation under the integral sign. -/
theorem hasDerivAt_heatMoment (m : ℕ) (x₀ : ℝ) :
    HasDerivAt (heatMoment m) (heatMoment (m + 1) x₀) x₀ := by
  have hs : Metric.ball x₀ 1 ∈ 𝓝 x₀ := Metric.ball_mem_nhds x₀ one_pos
  have hcont (k : ℕ) (x : ℝ) : Continuous fun s : ℝ ↦ (-s) ^ k * exp (-(s * x)) := by
    fun_prop
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (a := 0) (b := 1)
    (F := fun x s ↦ (-s) ^ m * exp (-(s * x)))
    (F' := fun x s ↦ (-s) ^ (m + 1) * exp (-(s * x)))
    (bound := fun _ ↦ exp (|x₀| + 1)) hs
    (Eventually.of_forall fun x ↦ (hcont m x).aestronglyMeasurable)
    ((hcont m x₀).intervalIntegrable 0 1)
    ((hcont (m + 1) x₀).aestronglyMeasurable)
    (Eventually.of_forall fun t ht x hx ↦ ?_)
    intervalIntegrable_const
    (Eventually.of_forall fun t _ x _ ↦ ?_)
  · exact h.2
  · -- the bound on `[0, 1]` and the ball
    rw [Set.uIoc_of_le zero_le_one] at ht
    have ht0 : 0 ≤ t := ht.1.le
    have ht1 : t ≤ 1 := ht.2
    rw [Metric.mem_ball, Real.dist_eq] at hx
    rw [norm_mul, norm_pow, norm_neg, Real.norm_of_nonneg ht0, Real.norm_of_nonneg (exp_pos _).le]
    calc t ^ (m + 1) * exp (-(t * x)) ≤ 1 * exp (|x₀| + 1) := by
          refine mul_le_mul (pow_le_one₀ ht0 ht1) (exp_le_exp.2 ?_) (exp_pos _).le zero_le_one
          have h1 : |t * x| ≤ |x| := by
            rw [abs_mul, abs_of_nonneg ht0]
            exact mul_le_of_le_one_left (abs_nonneg _) ht1
          have h2 : |x| ≤ |x₀| + 1 := by
            have := abs_sub_abs_le_abs_sub x x₀
            linarith
          linarith [neg_abs_le (t * x), le_abs_self (-(t * x)), abs_neg (t * x)]
      _ = exp (|x₀| + 1) := one_mul _
  · have h₁ : HasDerivAt (fun x ↦ exp (-(t * x))) (-t * exp (-(t * x))) x := by
      have h0 : HasDerivAt (fun x : ℝ ↦ -t * x) (-t * 1) x := (hasDerivAt_id x).const_mul (-t)
      have := h0.exp
      convert this using 1
      · funext y
        ring_nf
      · ring_nf
    refine (h₁.const_mul ((-t) ^ m)).congr_deriv ?_
    ring

theorem heatMoment_zero (x : ℝ) : heatMoment 0 x = oneSubExpNegDiv x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [heatMoment, oneSubExpNegDiv_zero]
  · rw [oneSubExpNegDiv_of_ne_zero hx, heatMoment]
    have hd (s : ℝ) : HasDerivAt (fun s ↦ -exp (-(s * x)) / x) (exp (-(s * x))) s := by
      have h1 : HasDerivAt (fun s : ℝ ↦ -x * s) (-x * 1) s := (hasDerivAt_id s).const_mul (-x)
      have h2 := (h1.exp.const_mul (-1)).div_const x
      convert h2 using 1
      · funext y
        ring_nf
      · field_simp
    simp only [pow_zero, one_mul]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
      ((continuous_exp.comp (by fun_prop : Continuous fun s : ℝ ↦ -(s * x))).intervalIntegrable
        0 1)]
    rw [one_mul, zero_mul, neg_zero, exp_zero]
    field_simp
    ring

/-- **`ψ^{(m)}(λ) = ∫₀¹ (-s)^m e^{-sλ} ds`** for `m ≤ 3`. -/
theorem deriv_oneSubExpNegDiv :
    deriv oneSubExpNegDiv = heatMoment 1 ∧ deriv (deriv oneSubExpNegDiv) = heatMoment 2 ∧
      deriv (deriv (deriv oneSubExpNegDiv)) = heatMoment 3 := by
  have h0 : oneSubExpNegDiv = heatMoment 0 := funext fun x ↦ (heatMoment_zero x).symm
  have d (m : ℕ) : deriv (heatMoment m) = heatMoment (m + 1) :=
    funext fun x ↦ (hasDerivAt_heatMoment m x).deriv
  refine ⟨?_, ?_, ?_⟩
  · rw [h0, d]
  · rw [h0, d, d]
  · rw [h0, d, d, d]

end Real

namespace MagneticSymbol

/-! ### Bounds of smooth periodic symbols -/

section Periodic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- **A continuous periodic function is bounded.** -/
theorem IsPeriodic.exists_bound [Finite ι] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : (ι → ℝ) → E} (hf : IsPeriodic f) (hc : Continuous f) :
    ∃ C, ∀ κ, ‖f κ‖ ≤ C := by
  classical
  have := Fintype.ofFinite ι
  set box : Set (ι → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc 0 (2 * Real.pi)
  have hbox : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨C, hC⟩ := hbox.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨C, fun κ ↦ ?_⟩
  have hp : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  -- shift each coordinate into `[0, 2π)`
  have hshift (κ : ι → ℝ) (a : ι) (m : ℤ) :
      f (κ + Pi.single a ((m : ℝ) * (2 * Real.pi))) = f κ := by
    induction m using Int.induction_on generalizing κ with
    | zero => simp
    | succ m ih =>
      have e : κ + Pi.single a (((m + 1 : ℤ) : ℝ) * (2 * Real.pi)) =
          (κ + Pi.single a ((m : ℝ) * (2 * Real.pi))) + Pi.single a (2 * Real.pi) := by
        rw [add_assoc, ← Pi.single_add]
        push_cast
        ring_nf
      rw [e, hf a]
      exact_mod_cast ih κ
    | pred m ih =>
      have e : κ + Pi.single a (((-(m : ℤ) : ℤ) : ℝ) * (2 * Real.pi)) =
          (κ + Pi.single a (((-(m : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi))) +
            Pi.single a (2 * Real.pi) := by
        rw [add_assoc, ← Pi.single_add]
        push_cast
        ring_nf
      have := hf a (κ + Pi.single a (((-(m : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)))
      rw [← e] at this
      rw [← this]
      exact ih _
  set κ' : ι → ℝ := fun a ↦ toIcoMod hp 0 (κ a)
  have hmem : κ' ∈ box := fun a _ ↦ by
    have := toIcoMod_mem_Ico hp 0 (κ a)
    simp only [zero_add] at this
    exact ⟨this.1, this.2.le⟩
  have hκ : f κ = f κ' := by
    have hall : ∀ s : Finset ι, f κ = f (fun a ↦ if a ∈ s then κ' a else κ a) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [ih]
        have e : (fun b ↦ if b ∈ insert a s then κ' b else κ b) =
            (fun b ↦ if b ∈ s then κ' b else κ b) +
              Pi.single a ((-(toIcoDiv hp 0 (κ a)) : ℤ) * (2 * Real.pi)) := by
          funext b
          by_cases hb : b = a
          · subst hb
            simp only [Finset.mem_insert, true_or, ↓reduceIte, ha, Pi.add_apply,
              Pi.single_eq_same, κ']
            rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]
            push_cast
            ring
          · simp [hb]
        rw [e, hshift]
    simpa using hall Finset.univ
  rw [hκ]
  exact hC κ' hmem

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-- **Smooth periodic symbols have bounded partial derivatives of every order.** -/
theorem exists_derivBound_of_periodic {w : (ι → ℝ) → ℝ} (hw : ∀ κ, 0 < w κ) (N : ℕ)
    {Y : (ι → ℝ) → A} (hY : ContDiff ℝ ∞ Y) (hp : IsPeriodic Y) :
    ∃ C, 0 ≤ C ∧ DerivBound w 0 N C Y := by
  induction N generalizing Y with
  | zero =>
    obtain ⟨C, hC⟩ := hp.exists_bound hY.continuous
    refine ⟨max C 0, le_max_right _ _, fun κ ↦ ?_⟩
    rw [zpow_zero, mul_one]
    exact (hC κ).trans (le_max_left _ _)
  | succ N ih =>
    obtain ⟨C, hC⟩ := hp.exists_bound hY.continuous
    choose D hD0 hD using fun a ↦ ih (contDiff_pderiv hY a) (hp.pderiv a)
    refine ⟨max C 0 + ∑ a, D a, add_nonneg (le_max_right _ _)
      (Finset.sum_nonneg fun a _ ↦ hD0 a), fun κ ↦ ?_, fun a ↦ ?_⟩
    · have : C ≤ max C 0 + ∑ a, D a :=
        (le_max_left C 0).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun a _ ↦ hD0 a))
      rw [zpow_zero, mul_one]
      exact (hC κ).trans this
    · refine (hD a).mono hw ?_
      exact (Finset.single_le_sum (fun b _ ↦ hD0 b) (Finset.mem_univ a)).trans
        (le_add_of_nonneg_left (le_max_right C 0))

omit [Fintype ι] in
/-- **Raising the weight exponent** of a bound, for a weight `w ≥ 1`. -/
theorem DerivBound.mono_zpow {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    {w : (ι → ℝ) → ℝ} {k k' : ℤ} {N : ℕ} {C : ℝ} {Y : (ι → ℝ) → A} (hw : ∀ κ, 1 ≤ w κ)
    (hC : 0 ≤ C) (hk : k ≤ k') (h : DerivBound w k N C Y) : DerivBound w k' N C Y := by
  have key (κ : ι → ℝ) : C * w κ ^ k ≤ C * w κ ^ k' :=
    mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (hw κ) hk) hC
  induction N generalizing Y with
  | zero => exact fun κ ↦ (h κ).trans (key κ)
  | succ N ih => exact ⟨fun κ ↦ (h.1 κ).trans (key κ), fun a ↦ ih (h.2 a)⟩

end Periodic

/-! ### The functional calculus of a smooth function -/

namespace Jet3

/-- The jet `(f, f', f'', f''')` of a real function. -/
noncomputable def ofFun (f : ℝ → ℝ) : Jet3 :=
  ⟨f, deriv f, deriv (deriv f), deriv (deriv (deriv f))⟩

theorem hasDerivs_ofFun {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (s : Set ℝ) :
    (ofFun f).HasDerivs s := by
  have h₁ : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.1 hf).2
  have h₂ : ContDiff ℝ ∞ (deriv (deriv f)) := (contDiff_infty_iff_deriv.1 h₁).2
  intro x _
  exact ⟨(hf.differentiable (by simp) x).hasDerivAt, (h₁.differentiable (by simp) x).hasDerivAt,
    (h₂.differentiable (by simp) x).hasDerivAt⟩

/-- **Products of jets with derivatives have derivatives**: the Leibniz rule to third order. -/
theorem HasDerivs.mul {φ ψ : Jet3} {s : Set ℝ} (hφ : φ.HasDerivs s) (hψ : ψ.HasDerivs s) :
    (φ.mul ψ).HasDerivs s := by
  intro x hx
  obtain ⟨a₀, a₁, a₂⟩ := hφ x hx
  obtain ⟨b₀, b₁, b₂⟩ := hψ x hx
  refine ⟨(a₀.mul b₀).congr_deriv ?_, ((a₁.mul b₀).add (a₀.mul b₁)).congr_deriv ?_,
    ((((a₂.mul b₀).add ((a₁.mul b₁).const_mul 2)).add (a₀.mul b₂))).congr_deriv ?_⟩
  · rfl
  · change _ = φ.f₂ x * ψ.f₀ x + 2 * (φ.f₁ x * ψ.f₁ x) + φ.f₀ x * ψ.f₂ x
    ring
  · change _ = φ.f₃ x * ψ.f₀ x + 3 * (φ.f₂ x * ψ.f₁ x) + 3 * (φ.f₁ x * ψ.f₂ x) +
      φ.f₀ x * ψ.f₃ x
    ring

/-- **A jet with derivatives on `ℝ` whose value is constant has vanishing derivatives.** -/
theorem HasDerivs.eq_zero_of_const {φ : Jet3} (hφ : φ.HasDerivs Set.univ) {c : ℝ}
    (hc : ∀ x, φ.f₀ x = c) (x : ℝ) : φ.f₁ x = 0 ∧ φ.f₂ x = 0 ∧ φ.f₃ x = 0 := by
  have h₀ : φ.f₀ = fun _ ↦ c := funext hc
  have z₁ (y : ℝ) : φ.f₁ y = 0 := by
    have := (hφ y (Set.mem_univ y)).1
    rw [h₀] at this
    exact this.unique (hasDerivAt_const y c)
  have h₁ : φ.f₁ = fun _ ↦ 0 := funext z₁
  have z₂ (y : ℝ) : φ.f₂ y = 0 := by
    have := (hφ y (Set.mem_univ y)).2.1
    rw [h₁] at this
    exact this.unique (hasDerivAt_const y 0)
  have h₂ : φ.f₂ = fun _ ↦ 0 := funext z₂
  have z₃ : φ.f₃ x = 0 := by
    have := (hφ x (Set.mem_univ x)).2.2
    rw [h₂] at this
    exact this.unique (hasDerivAt_const x 0)
  exact ⟨z₁ x, z₂ x, z₃⟩

end Jet3

section FunCalc

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
  {θ : ι → ι → ℝ} {ε : (ι → ℝ) → ℝ} {H₁ H₂ : (ι → ℝ) → A}

theorem contDiff_curvS (hε : ContDiff ℝ ∞ ε) : ContDiff ℝ ∞ (curvS θ ε) := by
  unfold curvS
  refine ContDiff.sum fun a _ ↦ ContDiff.sum fun b _ ↦ ContDiff.sum fun c _ ↦
    ContDiff.sum fun d _ ↦ ?_
  exact (contDiff_const.mul (contDiff_pderiv (contDiff_pderiv hε a) c)).mul
    ((contDiff_pderiv hε b).mul (contDiff_pderiv hε d))

theorem contDiff_curvR (hε : ContDiff ℝ ∞ ε) : ContDiff ℝ ∞ (curvR θ ε) := by
  unfold curvR
  refine ContDiff.sum fun a _ ↦ ContDiff.sum fun b _ ↦ ContDiff.sum fun c _ ↦
    ContDiff.sum fun d _ ↦ ?_
  exact (contDiff_const.mul (contDiff_pderiv (contDiff_pderiv hε a) c)).mul
    (contDiff_pderiv (contDiff_pderiv hε b) d)

/-- **`f(H)_⋆` is smooth** for smooth `f`, `ε`, `H₁`, `H₂`. -/
theorem smooth_funCalc_ofFun {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hε : ContDiff ℝ ∞ ε)
    (hH₁ : ContDiff ℝ ∞ H₁) (hH₂ : ContDiff ℝ ∞ H₂) :
    (funCalc θ ε H₁ H₂ (Jet3.ofFun f)).Smooth := by
  have h₁ : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.1 hf).2
  have h₂ : ContDiff ℝ ∞ (deriv (deriv f)) := (contDiff_infty_iff_deriv.1 h₁).2
  have h₃ : ContDiff ℝ ∞ (deriv (deriv (deriv f))) := (contDiff_infty_iff_deriv.1 h₂).2
  have hof {g : (ι → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ fun κ ↦ (g κ : ℂ) :=
    ofRealCLM.contDiff.comp hg
  have hS := contDiff_curvS (θ := θ) hε
  have hR := contDiff_curvR (θ := θ) hε
  have hT : ContDiff ℝ ∞ (curvatureTerm θ ε (Jet3.ofFun f)) := by
    unfold curvatureTerm
    simp only [Jet3.ofFun]
    have := h₃.comp hε
    have := h₂.comp hε
    fun_prop
  refine ⟨?_, ?_, ?_⟩
  · exact (hof (hf.comp hε)).smul contDiff_const
  · exact (hof (h₁.comp hε)).smul hH₁
  · exact (((hof (h₁.comp hε)).smul hH₂).add
      ((hof ((h₂.comp hε).div_const 2)).smul (hH₁.mul hH₁))).sub ((hof hT).smul contDiff_const)

theorem IsPeriodic.curvS (hε : IsPeriodic ε) : IsPeriodic (curvS θ ε) := by
  intro a κ
  have h₁ (b : ι) := (hε.pderiv b) a κ
  have h₂ (b c : ι) := ((hε.pderiv b).pderiv c) a κ
  simp only [MagneticSymbol.curvS, h₁, h₂]

theorem IsPeriodic.curvR (hε : IsPeriodic ε) : IsPeriodic (curvR θ ε) := by
  intro a κ
  have h₂ (b c : ι) := ((hε.pderiv b).pderiv c) a κ
  simp only [MagneticSymbol.curvR, h₂]

/-- **`φ(H)_⋆` is periodic** for periodic `ε`, `H₁`, `H₂`. -/
theorem periodic_funCalc (φ : Jet3) (hε : IsPeriodic ε) (hH₁ : IsPeriodic H₁)
    (hH₂ : IsPeriodic H₂) : (funCalc θ ε H₁ H₂ φ).Periodic := by
  refine ⟨fun a κ ↦ ?_, fun a κ ↦ ?_, fun a κ ↦ ?_⟩ <;>
    simp only [funCalc, curvatureTerm, hε a κ, hH₁ a κ, hH₂ a κ, hε.curvS a κ, hε.curvR a κ]

end FunCalc

/-! ### The proper-time regulator -/

section ProperTime

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-- **The proper-time regulator** `W̄ = w(H)_⋆`, `w(λ) = λ/(e^λ - 1)`, of `H = ε + H₁ + H₂`
([CA] (proper-time-2)). -/
noncomputable def properTimeRegulator (θ : ι → ι → ℝ) (ε : (ι → ℝ) → ℝ) (H₁ H₂ : (ι → ℝ) → A) :
    Jet ι A :=
  funCalc θ ε H₁ H₂ (Jet3.ofFun Real.expRegulator)

variable {θ : ι → ι → ℝ} {ε : (ι → ℝ) → ℝ} {H₁ H₂ : (ι → ℝ) → A}

theorem smooth_properTimeRegulator (hε : ContDiff ℝ ∞ ε) (hH₁ : ContDiff ℝ ∞ H₁)
    (hH₂ : ContDiff ℝ ∞ H₂) : (properTimeRegulator θ ε H₁ H₂).Smooth :=
  smooth_funCalc_ofFun Real.contDiff_expRegulator hε hH₁ hH₂

theorem periodic_properTimeRegulator (hε : IsPeriodic ε) (hH₁ : IsPeriodic H₁)
    (hH₂ : IsPeriodic H₂) : (properTimeRegulator θ ε H₁ H₂).Periodic :=
  periodic_funCalc _ hε hH₁ hH₂

omit [DecidableEq ι] in
theorem abs_sum_le_card_mul {f : ι → ℝ} {M : ℝ} (h : ∀ a, |f a| ≤ M) :
    |∑ a, f a| ≤ Fintype.card ι * M :=
  (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun a _ ↦ h a).trans (by simp))

omit [DecidableEq ι] in
theorem abs_sum_sum_sum_sum_le {f : ι → ι → ι → ι → ℝ} {M : ℝ}
    (h : ∀ a b c d, |f a b c d| ≤ M) :
    |∑ a, ∑ b, ∑ c, ∑ d, f a b c d| ≤ (Fintype.card ι : ℝ) ^ 4 * M := by
  have := abs_sum_le_card_mul fun a ↦ abs_sum_le_card_mul fun b ↦ abs_sum_le_card_mul fun c ↦
    abs_sum_le_card_mul fun d ↦ h a b c d
  exact this.trans_eq (by ring)

theorem abs_curvS_le {F B : ℝ} (hθ : ∀ a b, |θ a b| ≤ F) {κ : ι → ℝ}
    (hB₁ : ∀ a, |pderiv a ε κ| ≤ B) (hB₂ : ∀ a c, |pderiv c (pderiv a ε) κ| ≤ B) :
    |curvS θ ε κ| ≤ (Fintype.card ι : ℝ) ^ 4 * (F ^ 2 * B ^ 3) := by
  refine abs_sum_sum_sum_sum_le fun a b c d ↦ ?_
  have hB : 0 ≤ B := (abs_nonneg _).trans (hB₁ a)
  have hF : 0 ≤ F := (abs_nonneg _).trans (hθ a b)
  calc |θ a b * θ c d * pderiv c (pderiv a ε) κ * (pderiv b ε κ * pderiv d ε κ)|
      = |θ a b| * |θ c d| * |pderiv c (pderiv a ε) κ| * (|pderiv b ε κ| * |pderiv d ε κ|) := by
        simp only [abs_mul]
    _ ≤ F * F * B * (B * B) :=
        mul_le_mul (mul_le_mul (mul_le_mul (hθ a b) (hθ c d) (abs_nonneg _) hF) (hB₂ a c)
          (abs_nonneg _) (mul_nonneg hF hF)) (mul_le_mul (hB₁ b) (hB₁ d) (abs_nonneg _) hB)
          (by positivity) (mul_nonneg (mul_nonneg hF hF) hB)
    _ = F ^ 2 * B ^ 3 := by ring

theorem abs_curvR_le {F B : ℝ} (hθ : ∀ a b, |θ a b| ≤ F) {κ : ι → ℝ}
    (hB₂ : ∀ a c, |pderiv c (pderiv a ε) κ| ≤ B) :
    |curvR θ ε κ| ≤ (Fintype.card ι : ℝ) ^ 4 * (F ^ 2 * B ^ 2) := by
  refine abs_sum_sum_sum_sum_le fun a b c d ↦ ?_
  have hB : 0 ≤ B := (abs_nonneg _).trans (hB₂ a c)
  have hF : 0 ≤ F := (abs_nonneg _).trans (hθ a b)
  calc |θ a b * θ c d * pderiv c (pderiv a ε) κ * pderiv d (pderiv b ε) κ|
      = |θ a b| * |θ c d| * |pderiv c (pderiv a ε) κ| * |pderiv d (pderiv b ε) κ| := by
        simp only [abs_mul]
    _ ≤ F * F * B * B :=
        mul_le_mul (mul_le_mul (mul_le_mul (hθ a b) (hθ c d) (abs_nonneg _) hF) (hB₂ a c)
          (abs_nonneg _) (mul_nonneg hF hF)) (hB₂ b d) (abs_nonneg _)
          (mul_nonneg (mul_nonneg hF hF) hB)
    _ = F ^ 2 * B ^ 2 := by ring

/-- **The proper-time propagator** `G̃ = ψ(H)_⋆`, `ψ(λ) = (1 - e^{-λ})/λ` ([CA] (proper-time-2)). -/
noncomputable def properTimePropagator (θ : ι → ι → ℝ) (ε : (ι → ℝ) → ℝ)
    (H₁ H₂ : (ι → ℝ) → A) : Jet ι A :=
  funCalc θ ε H₁ H₂ (Jet3.ofFun Real.oneSubExpNegDiv)

theorem smooth_properTimePropagator (hε : ContDiff ℝ ∞ ε) (hH₁ : ContDiff ℝ ∞ H₁)
    (hH₂ : ContDiff ℝ ∞ H₂) : (properTimePropagator θ ε H₁ H₂).Smooth :=
  smooth_funCalc_ofFun Real.contDiff_oneSubExpNegDiv hε hH₁ hH₂

/-- `λ + w(λ) = ψ(λ)⁻¹`. -/
theorem add_expRegulator_eq : (fun x ↦ x + Real.expRegulator x) =
    fun x ↦ (Real.oneSubExpNegDiv x)⁻¹ := by
  funext x
  rw [Real.expRegulator]
  ring

/-- **`H + W̄ = (λ + w)(H)_⋆`**: the functional calculus is additive in the function, and
`λ(H)_⋆ = H`. -/
theorem ofScalar_add_properTimeRegulator :
    ofScalar ε H₁ H₂ + properTimeRegulator θ ε H₁ H₂ =
      funCalc θ ε H₁ H₂ (Jet3.ofFun fun x ↦ x + Real.expRegulator x) := by
  have hw : ContDiff ℝ ∞ Real.expRegulator := Real.contDiff_expRegulator
  have hw₁ : ContDiff ℝ ∞ (deriv Real.expRegulator) := (contDiff_infty_iff_deriv.1 hw).2
  have d₁ : deriv (fun x ↦ x + Real.expRegulator x) = fun x ↦ 1 + deriv Real.expRegulator x := by
    funext x
    exact ((hasDerivAt_id x).add (hw.differentiable (by simp) x).hasDerivAt).deriv
  have d₂ : deriv (fun x ↦ 1 + deriv Real.expRegulator x) = deriv (deriv Real.expRegulator) := by
    funext x
    exact ((hasDerivAt_const x (1 : ℝ)).add
      (hw₁.differentiable (by simp) x).hasDerivAt).deriv.trans (zero_add _)
  ext κ
  · simp only [Jet.add_c₀, ofScalar, properTimeRegulator, funCalc, Jet3.ofFun]
    push_cast
    rw [add_smul]
  · simp only [Jet.add_c₁, ofScalar, properTimeRegulator, funCalc, Jet3.ofFun, d₁]
    push_cast
    rw [add_smul, one_smul]
  · simp only [Jet.add_c₂, ofScalar, properTimeRegulator, funCalc, Jet3.ofFun, d₁, d₂,
      curvatureTerm]
    push_cast
    rw [add_smul, one_smul]
    abel

/-- **`(H + W̄) ⋆ G̃ = 1 = G̃ ⋆ (H + W̄)`** ([CA] Lemma proper-time (i)): `(λ + w) ψ = 1`, by the
multiplicativity of the functional calculus (`star_funCalc`) and the vanishing of the derivatives
of the constant `1`; hence `G̃ = (H + W̄)⁻¹_⋆` when `H₀ + W̄₀ = ε + w(ε)` is invertible. -/
theorem star_properTimePropagator (hθ : ∀ a b, θ b a = -θ a b) (hε : ContDiff ℝ ∞ ε)
    (hH₁ : ContDiff ℝ ∞ H₁) :
    star θ (ofScalar ε H₁ H₂ + properTimeRegulator θ ε H₁ H₂)
        (properTimePropagator θ ε H₁ H₂) = Jet.one ∧
      star θ (properTimePropagator θ ε H₁ H₂)
        (ofScalar ε H₁ H₂ + properTimeRegulator θ ε H₁ H₂) = Jet.one := by
  have hεd (κ : ι → ℝ) (a : ι) : LineDifferentiableAt ℝ ε κ (Pi.single a 1) :=
    (differentiableAt_of_contDiff hε κ).lineDifferentiableAt
  have hεd' (κ : ι → ℝ) (a c : ι) :
      LineDifferentiableAt ℝ (pderiv a ε) κ (Pi.single c 1) :=
    (differentiableAt_of_contDiff (contDiff_pderiv hε a) κ).lineDifferentiableAt
  have hHd (κ : ι → ℝ) (a : ι) : LineDifferentiableAt ℝ H₁ κ (Pi.single a 1) :=
    (differentiableAt_of_contDiff hH₁ κ).lineDifferentiableAt
  have hg : ContDiff ℝ ∞ fun x ↦ x + Real.expRegulator x :=
    contDiff_id.add Real.contDiff_expRegulator
  have hφ := Jet3.hasDerivs_ofFun hg Set.univ
  have hψ := Jet3.hasDerivs_ofFun (Real.contDiff_oneSubExpNegDiv (n := ∞)) Set.univ
  have hφr := Jet3.hasDerivs_ofFun hg (Set.range ε)
  have hψr := Jet3.hasDerivs_ofFun (Real.contDiff_oneSubExpNegDiv (n := ∞)) (Set.range ε)
  have one (x : ℝ) : (x + Real.expRegulator x) * Real.oneSubExpNegDiv x = 1 := by
    have h : x + Real.expRegulator x = (Real.oneSubExpNegDiv x)⁻¹ :=
      congrFun add_expRegulator_eq x
    rw [h, inv_mul_cancel₀ (Real.oneSubExpNegDiv_pos x).ne']
  have key (P : Jet3) (hP : P.HasDerivs Set.univ) (h0 : ∀ x, P.f₀ x = 1) :
      funCalc θ ε H₁ H₂ P = Jet.one := by
    have hc := hP.eq_zero_of_const h0
    rw [funCalc_congr θ ε H₁ H₂ (ψ := Jet3.const 1)
      fun κ ↦ ⟨h0 _, (hc _).1, (hc _).2.1, (hc _).2.2⟩, funCalc_const]
    ext κ <;> first | rfl | simp [Jet.one]
  rw [ofScalar_add_properTimeRegulator, properTimePropagator]
  refine ⟨?_, ?_⟩
  · rw [star_funCalc hθ hεd hεd' hHd hφr hψr]
    exact key _ (hφ.mul hψ) fun x ↦ one x
  · rw [star_funCalc hθ hεd hεd' hHd hψr hφr]
    exact key _ (hψ.mul hφ) fun x ↦ by
      simp only [Jet3.mul, Jet3.ofFun]
      rw [mul_comm]
      exact one x

/-- **`H₀ + W̄₀ = ε + w(ε)` is invertible**: it is a positive multiple of the identity. -/
theorem isUnit_ofScalar_add_properTimeRegulator (hε0 : ∀ κ, 0 ≤ ε κ) (κ : ι → ℝ) :
    IsUnit ((ofScalar ε H₁ H₂ + properTimeRegulator θ ε H₁ H₂ : Jet ι A).c₀ κ) := by
  have hpos : 0 < ε κ + Real.expRegulator (ε κ) := by
    linarith [Real.half_one_add_le_add_expRegulator (hε0 κ), hε0 κ]
  have hc : ((ε κ + Real.expRegulator (ε κ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 hpos.ne'
  have e : (ofScalar ε H₁ H₂ + properTimeRegulator θ ε H₁ H₂ : Jet ι A).c₀ κ =
      ((ε κ + Real.expRegulator (ε κ) : ℝ) : ℂ) • (1 : A) := by
    simp only [Jet.add_c₀, ofScalar, properTimeRegulator, funCalc, Jet3.ofFun]
    push_cast
    rw [add_smul]
  rw [e]
  refine ⟨⟨_, ((ε κ + Real.expRegulator (ε κ) : ℝ) : ℂ)⁻¹ • (1 : A), ?_, ?_⟩, rfl⟩ <;>
    rw [smul_mul_smul_comm, one_mul]
  · rw [mul_inv_cancel₀ hc, one_smul]
  · rw [inv_mul_cancel₀ hc, one_smul]

/-- **The proper-time propagator is the `⋆`-inverse of `H + W̄`** ([CA] Lemma proper-time (i)):
`G̃ = (H + W̄)⁻¹_⋆`, since `H₀ + W̄₀ = ε + w(ε) ≥ ½` is invertible. -/
theorem starInv_ofScalar_add_properTimeRegulator [CompleteSpace A]
    (hθ : ∀ a b, θ b a = -θ a b) (hε : ContDiff ℝ ∞ ε) (hε0 : ∀ κ, 0 ≤ ε κ)
    (hH₁ : ContDiff ℝ ∞ H₁) (hH₂ : ContDiff ℝ ∞ H₂) :
    starInv θ (ofScalar ε H₁ H₂ + properTimeRegulator θ ε H₁ H₂) =
      properTimePropagator θ ε H₁ H₂ := by
  set a := ofScalar ε H₁ H₂ + properTimeRegulator θ ε H₁ H₂
  set g := properTimePropagator θ ε H₁ H₂
  have hof {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ fun κ ↦ (f κ : ℂ) :=
    ofRealCLM.contDiff.comp hf
  have hs : (ofScalar ε H₁ H₂ : Jet ι A).Smooth :=
    ⟨(hof hε).smul contDiff_const, hH₁, hH₂⟩
  have has : a.Smooth := hs.add (smooth_properTimeRegulator hε hH₁ hH₂)
  have hgs : g.Smooth := smooth_properTimePropagator hε hH₁ hH₂
  have hu := isUnit_ofScalar_add_properTimeRegulator (θ := θ) (H₁ := H₁) (H₂ := H₂) hε0
  have h1 := (star_properTimePropagator (H₂ := H₂) hθ hε hH₁).1
  calc starInv θ a = star θ (starInv θ a) Jet.one := (star_one _).symm
    _ = star θ (starInv θ a) (star θ a g) := by rw [h1]
    _ = star θ (star θ (starInv θ a) a) g := (star_assoc (has.starInv hu) has hgs).symm
    _ = g := by rw [starInv_star has hu, one_star]

theorem Jet3.expNeg_eq_heatMoment_integrand (s x : ℝ) :
    (Jet3.expNeg s).f₀ x = (-s) ^ 0 * Real.exp (-(s * x)) ∧
      (Jet3.expNeg s).f₁ x = (-s) ^ 1 * Real.exp (-(s * x)) ∧
      (Jet3.expNeg s).f₂ x = (-s) ^ 2 * Real.exp (-(s * x)) ∧
      (Jet3.expNeg s).f₃ x = (-s) ^ 3 * Real.exp (-(s * x)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Jet3.expNeg] <;> ring

/-- **The proper-time propagator is the heat semigroup integrated over the unit proper time**,
`G̃ = ψ(H)_⋆ = ∫₀¹ e^{-sH}_⋆ ds`, coefficient by coefficient ([CA] (proper-time-2)): the
functional calculus is linear in the jet of the function, and `ψ^{(m)} = ∫₀¹ (-s)^m e^{-s·} ds`
(`Real.deriv_oneSubExpNegDiv`). -/
theorem properTimePropagator_eq_integral [CompleteSpace A] (κ : ι → ℝ) :
    (properTimePropagator θ ε H₁ H₂).c₀ κ =
        ∫ s in (0 : ℝ)..1, (funCalc θ ε H₁ H₂ (Jet3.expNeg s)).c₀ κ ∧
      (properTimePropagator θ ε H₁ H₂).c₁ κ =
        ∫ s in (0 : ℝ)..1, (funCalc θ ε H₁ H₂ (Jet3.expNeg s)).c₁ κ ∧
      (properTimePropagator θ ε H₁ H₂).c₂ κ =
        ∫ s in (0 : ℝ)..1, (funCalc θ ε H₁ H₂ (Jet3.expNeg s)).c₂ κ := by
  obtain ⟨d₁, d₂, d₃⟩ := Real.deriv_oneSubExpNegDiv
  have g (m : ℕ) : Continuous fun s : ℝ ↦ (-s) ^ m * Real.exp (-(s * ε κ)) := by fun_prop
  have gc (m : ℕ) : Continuous fun s : ℝ ↦ (((-s) ^ m * Real.exp (-(s * ε κ)) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (g m)
  have I (m : ℕ) : (Real.heatMoment m (ε κ) : ℂ) =
      ∫ s in (0 : ℝ)..1, (((-s) ^ m * Real.exp (-(s * ε κ)) : ℝ) : ℂ) := by
    rw [Real.heatMoment, intervalIntegral.integral_ofReal]
  have h0 : Real.oneSubExpNegDiv (ε κ) = Real.heatMoment 0 (ε κ) :=
    (Real.heatMoment_zero _).symm
  refine ⟨?_, ?_, ?_⟩
  · change ((Real.oneSubExpNegDiv (ε κ) : ℝ) : ℂ) • (1 : A) = _
    simp only [funCalc, (Jet3.expNeg_eq_heatMoment_integrand _ _).1]
    rw [intervalIntegral.integral_smul_const, ← I 0, h0]
  · change ((deriv Real.oneSubExpNegDiv (ε κ) : ℝ) : ℂ) • H₁ κ = _
    simp only [funCalc, (Jet3.expNeg_eq_heatMoment_integrand _ _).2.1]
    rw [intervalIntegral.integral_smul_const, ← I 1, d₁]
  · -- the degree-two coefficient is linear in the derivatives of the function at `ε κ`
    set X : A := H₂ κ
    set Y : A := (1 / 2 : ℂ) • (H₁ κ * H₁ κ) - ((curvR θ ε κ / 4 : ℝ) : ℂ) • (1 : A)
    set Z : A := -(((curvS θ ε κ / 6 : ℝ) : ℂ) • (1 : A))
    have lin (φ : Jet3) : (funCalc θ ε H₁ H₂ φ).c₂ κ =
        ((φ.f₁ (ε κ) : ℝ) : ℂ) • X + ((φ.f₂ (ε κ) : ℝ) : ℂ) • Y + ((φ.f₃ (ε κ) : ℝ) : ℂ) • Z := by
      simp only [funCalc, curvatureTerm, X, Y, Z]
      push_cast
      module
    have hint : ∫ s in (0 : ℝ)..1, (funCalc θ ε H₁ H₂ (Jet3.expNeg s)).c₂ κ =
        ((Real.heatMoment 1 (ε κ) : ℝ) : ℂ) • X + ((Real.heatMoment 2 (ε κ) : ℝ) : ℂ) • Y +
          ((Real.heatMoment 3 (ε κ) : ℝ) : ℂ) • Z := by
      simp only [lin, (Jet3.expNeg_eq_heatMoment_integrand _ _).2.1,
        (Jet3.expNeg_eq_heatMoment_integrand _ _).2.2.1,
        (Jet3.expNeg_eq_heatMoment_integrand _ _).2.2.2]
      have i₁ : IntervalIntegrable
          (fun s : ℝ ↦ ((((-s) ^ 1 * Real.exp (-(s * ε κ)) : ℝ) : ℂ) • X)) volume 0 1 :=
        ((gc 1).smul (continuous_const (y := X))).intervalIntegrable 0 1
      have i₂ : IntervalIntegrable
          (fun s : ℝ ↦ ((((-s) ^ 2 * Real.exp (-(s * ε κ)) : ℝ) : ℂ) • Y)) volume 0 1 :=
        ((gc 2).smul (continuous_const (y := Y))).intervalIntegrable 0 1
      have i₃ : IntervalIntegrable
          (fun s : ℝ ↦ ((((-s) ^ 3 * Real.exp (-(s * ε κ)) : ℝ) : ℂ) • Z)) volume 0 1 :=
        ((gc 3).smul (continuous_const (y := Z))).intervalIntegrable 0 1
      rw [intervalIntegral.integral_add (i₁.add i₂) i₃, intervalIntegral.integral_add i₁ i₂,
        intervalIntegral.integral_smul_const, intervalIntegral.integral_smul_const,
        intervalIntegral.integral_smul_const, ← I 1, ← I 2, ← I 3]
    rw [hint, show (properTimePropagator θ ε H₁ H₂).c₂ κ =
      (funCalc θ ε H₁ H₂ (Jet3.ofFun Real.oneSubExpNegDiv)).c₂ κ from rfl, lin]
    simp only [Jet3.ofFun]
    rw [d₃, d₂, d₁]

end ProperTime

section Admissible

open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq ι] in
/-- **(a3) from a pointwise bound**: `(2π)^{-d} ∫_{[-π, π]^d} ‖X‖₁ / w ≤ n c` when
`‖X‖ ≤ c w`. -/
theorem traceNorm_integral_le_of_norm_le {X : (ι → ℝ) → Matrix n n ℂ} (hX : Continuous X)
    {w : (ι → ℝ) → ℝ} (hw : ∀ κ, 0 < w κ) (hwc : Continuous w) {c : ℝ}
    (h : ∀ κ, ‖X κ‖ ≤ c * w κ) :
    ((2 * Real.pi) ^ Fintype.card ι)⁻¹ *
      ∫ κ in brillouinZone ι, Matrix.traceNorm (X κ) / w κ ≤ Fintype.card n * c := by
  refine average_brillouinZone_le (g := fun κ ↦ Matrix.traceNorm (X κ) / w κ)
    ((Matrix.continuous_traceNorm hX).div hwc fun κ ↦ (hw κ).ne') fun κ ↦ ?_
  rw [div_le_iff₀ (hw κ)]
  calc Matrix.traceNorm (X κ) ≤ Fintype.card n * ‖X κ‖ := Matrix.traceNorm_le_card_mul_norm _
    _ ≤ Fintype.card n * (c * w κ) := by gcongr; exact h κ
    _ = Fintype.card n * c * w κ := by ring

/-- **The proper-time regulator is admissible** ([CA] Lemma proper-time (ii)), **with constants
independent of `ε`**. For every `C_H` there are `C_v`, `C₁` such that: for every smooth `ε ≥ 0`
with `|∂ε|, |∂²ε| ≤ C_H (1 + ε)`, every phase `θ` and field strength `F ≥ |θ|`, and every smooth
`H = ε + H₁ + H₂` bounded with weight `1 + ε` and constant `C_H`, the family `W̄ = w(H)_⋆` is
admissible for `H` with weight `1 + ε`, `γ = ½` and constants `(C_v, C₁)`. (a1) is
`ε + w(ε) ≥ ½(1 + ε)`; (a2) follows from the decay `(1 + λ)³ |w^{(m)}(λ)| ≤ M`
(`Real.exists_bound_expRegulator`), which absorbs every power of `1 + ε` produced by the
derivatives of `ε` and by `H₁²`; (a3) from (a2) and `‖·‖₁ ≤ n ‖·‖`. The constants depend only on
`C_H`, `d` and the fibre dimension `n`: for the lattice Laplacian at spacing `η`, whose symbol
obeys `|∂ε_η| ≤ 2 (1 + ε_η)`, `|∂² ε_η| ≤ 2`, they do not depend on `η`. -/
theorem exists_isAdmissible_properTimeRegulator (CH : ℝ) :
    ∃ Cv C₁ : ℝ, ∀ (ε : (ι → ℝ) → ℝ) (θ : ι → ι → ℝ) (F : ℝ) (H₁ H₂ : (ι → ℝ) → Matrix n n ℂ),
      ContDiff ℝ ∞ ε → (∀ κ, 0 ≤ ε κ) → (∀ κ a, |pderiv a ε κ| ≤ CH * (1 + ε κ)) →
      (∀ κ a c, |pderiv c (pderiv a ε) κ| ≤ CH * (1 + ε κ)) → 0 ≤ F →
      (∀ a b, |θ a b| ≤ F) → ContDiff ℝ ∞ H₁ → ContDiff ℝ ∞ H₂ →
      (ofScalar ε H₁ H₂).Bounded (fun κ ↦ 1 + ε κ) F 1 CH →
      IsAdmissible (fun κ ↦ 1 + ε κ) F (1 / 2) Cv C₁ (ofScalar ε H₁ H₂)
        (properTimeRegulator θ ε H₁ H₂) := by
  classical
  obtain ⟨M, hM⟩ := Real.exists_bound_expRegulator
  have hM0 : 0 ≤ M := (mul_nonneg (by norm_num) (abs_nonneg _)).trans (hM 0 le_rfl).1
  set d : ℝ := (Fintype.card ι : ℝ)
  set Cv : ℝ := M * (1 + CH) ^ 3 * (1 + d ^ 4)
  refine ⟨Cv, Fintype.card n * Cv, fun ε θ F H₁ H₂ hε hε0 hε₁ hε₂ hF hθ hH₁ hH₂ hHb ↦ ?_⟩
  set w : (ι → ℝ) → ℝ := fun κ ↦ 1 + ε κ with hw_def
  have hw1 (κ : ι → ℝ) : 1 ≤ w κ := le_add_of_nonneg_right (hε0 κ)
  have hw (κ : ι → ℝ) : 0 < w κ := zero_lt_one.trans_le (hw1 κ)
  have hwc : Continuous w := continuous_const.add hε.continuous
  obtain ⟨hHb₀, hHb₁, hHb₂⟩ := hHb
  have hCH : 0 ≤ CH := hHb₀.nonneg hw
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hd4 : 0 ≤ d ^ 4 := pow_nonneg hd 4
  -- the derivatives of `w` at `ε κ`, with the powers of `1 + ε κ` they absorb
  have pw (κ : ι → ℝ) {y : ℝ} (k : ℕ) (hk : k ≤ 3) (h : (1 + ε κ) ^ 3 * |y| ≤ M) :
      (1 + ε κ) ^ k * |y| ≤ M :=
    le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (hw1 κ) hk) (abs_nonneg _)) h
  have m₀ (κ : ι → ℝ) : |Real.expRegulator (ε κ)| ≤ M := by
    simpa using pw κ 0 (by norm_num) (hM (ε κ) (hε0 κ)).1
  have m₁ (κ : ι → ℝ) : |deriv Real.expRegulator (ε κ)| ≤ M := by
    simpa using pw κ 0 (by norm_num) (hM (ε κ) (hε0 κ)).2.1
  have m₁' (κ : ι → ℝ) : (1 + ε κ) * |deriv Real.expRegulator (ε κ)| ≤ M := by
    simpa using pw κ 1 (by norm_num) (hM (ε κ) (hε0 κ)).2.1
  have m₂' (κ : ι → ℝ) : (1 + ε κ) * |deriv (deriv Real.expRegulator) (ε κ)| ≤ M := by
    simpa using pw κ 1 (by norm_num) (hM (ε κ) (hε0 κ)).2.2.1
  have m₂'' (κ : ι → ℝ) : (1 + ε κ) ^ 2 * |deriv (deriv Real.expRegulator) (ε κ)| ≤ M :=
    pw κ 2 (by norm_num) (hM (ε κ) (hε0 κ)).2.2.1
  have m₃ (κ : ι → ℝ) :
      (1 + ε κ) ^ 3 * |deriv (deriv (deriv Real.expRegulator)) (ε κ)| ≤ M :=
    (hM (ε κ) (hε0 κ)).2.2.2
  have hεd (κ : ι → ℝ) (a : ι) : LineDifferentiableAt ℝ ε κ (Pi.single a 1) :=
    (differentiableAt_of_contDiff hε κ).lineDifferentiableAt
  have hεd' (κ : ι → ℝ) (a c : ι) :
      LineDifferentiableAt ℝ (pderiv a ε) κ (Pi.single c 1) :=
    (differentiableAt_of_contDiff (contDiff_pderiv hε a) κ).lineDifferentiableAt
  have hφ := Jet3.hasDerivs_ofFun Real.contDiff_expRegulator (Set.range ε)
  have hone : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := Matrix.l2_opNorm_one_le
  have nsmul1 (x : ℝ) : ‖((x : ℝ) : ℂ) • (1 : Matrix n n ℂ)‖ ≤ |x| := by
    refine (norm_smul_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) hone
  have hpoly₀ : 1 + CH + CH ^ 2 ≤ (1 + CH) ^ 3 * (1 + d ^ 4) := by
    have h1 : 1 + CH + CH ^ 2 ≤ (1 + CH) ^ 3 := by
      nlinarith [sq_nonneg CH, mul_nonneg hCH (sq_nonneg CH)]
    have h2 : (1 + CH) ^ 3 ≤ (1 + CH) ^ 3 * (1 + d ^ 4) :=
      le_mul_of_one_le_right (by positivity) (by linarith)
    linarith
  have hCv₀ : M * (1 + CH + CH ^ 2) ≤ Cv := by
    calc M * (1 + CH + CH ^ 2) ≤ M * ((1 + CH) ^ 3 * (1 + d ^ 4)) :=
          mul_le_mul_of_nonneg_left hpoly₀ hM0
      _ = Cv := by ring
  have hMCH : M * CH ≤ Cv := le_trans (by nlinarith [sq_nonneg CH]) hCv₀
  have hMCH2 : M * CH + M * CH ^ 2 ≤ Cv := le_trans (by nlinarith [sq_nonneg CH]) hCv₀
  have hM1 : M ≤ Cv := le_trans (by nlinarith [sq_nonneg CH]) hCv₀
  set W := properTimeRegulator θ ε H₁ H₂
  have hWs : W.Smooth := smooth_properTimeRegulator hε hH₁ hH₂
  -- (a2), degree zero
  have hb₀ : DerivBound w 1 2 Cv W.c₀ := by
    refine ⟨fun κ ↦ ?_, fun a ↦ ⟨fun κ ↦ ?_, fun c κ ↦ ?_⟩⟩
    · rw [zpow_one]
      change ‖((Real.expRegulator (ε κ) : ℝ) : ℂ) • (1 : Matrix n n ℂ)‖ ≤ Cv * w κ
      refine (nsmul1 _).trans ((m₀ κ).trans ?_)
      exact hM1.trans (le_mul_of_one_le_right ((hM0.trans hM1)) (hw1 κ))
    · rw [zpow_one]
      have e : pderiv a W.c₀ κ = (((deriv Real.expRegulator (ε κ) * pderiv a ε κ : ℝ) : ℂ) •
          (1 : Matrix n n ℂ)) :=
        pderiv_eq (hasLineDerivAt_funCalc_c₀ (hφ _ ⟨κ, rfl⟩).1 (hεd κ a))
      rw [e]
      refine (nsmul1 _).trans ?_
      rw [abs_mul]
      calc |deriv Real.expRegulator (ε κ)| * |pderiv a ε κ|
          ≤ |deriv Real.expRegulator (ε κ)| * (CH * (1 + ε κ)) :=
            mul_le_mul_of_nonneg_left (hε₁ κ a) (abs_nonneg _)
        _ = (1 + ε κ) * |deriv Real.expRegulator (ε κ)| * CH := by ring
        _ ≤ M * CH := mul_le_mul_of_nonneg_right (m₁' κ) hCH
        _ ≤ Cv := hMCH
        _ ≤ Cv * w κ := le_mul_of_one_le_right (hM0.trans hM1) (hw1 κ)
    · rw [zpow_one]
      have e : pderiv c (pderiv a W.c₀) κ =
          (((deriv (deriv Real.expRegulator) (ε κ) * pderiv c ε κ * pderiv a ε κ +
            deriv Real.expRegulator (ε κ) * pderiv c (pderiv a ε) κ : ℝ) : ℂ) •
              (1 : Matrix n n ℂ)) :=
        partial_partial_funCalc_c₀ (θ := θ) (H₁ := H₁) (H₂ := H₂) hφ hεd hεd' κ a c
      rw [e]
      refine (nsmul1 _).trans ((abs_add_le _ _).trans ?_)
      rw [abs_mul, abs_mul, abs_mul]
      have t₂ : |deriv (deriv Real.expRegulator) (ε κ)| * |pderiv c ε κ| * |pderiv a ε κ| ≤
          M * CH ^ 2 := by
        calc |deriv (deriv Real.expRegulator) (ε κ)| * |pderiv c ε κ| * |pderiv a ε κ|
            ≤ |deriv (deriv Real.expRegulator) (ε κ)| * (CH * (1 + ε κ)) *
                (CH * (1 + ε κ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hε₁ κ c) (abs_nonneg _)) (hε₁ κ a)
                (abs_nonneg _)
                (mul_nonneg (abs_nonneg _) (mul_nonneg hCH (hw κ).le))
          _ = (1 + ε κ) ^ 2 * |deriv (deriv Real.expRegulator) (ε κ)| * CH ^ 2 := by ring
          _ ≤ M * CH ^ 2 := mul_le_mul_of_nonneg_right (m₂'' κ) (sq_nonneg CH)
      have t₁ : |deriv Real.expRegulator (ε κ)| * |pderiv c (pderiv a ε) κ| ≤ M * CH := by
        calc |deriv Real.expRegulator (ε κ)| * |pderiv c (pderiv a ε) κ|
            ≤ |deriv Real.expRegulator (ε κ)| * (CH * (1 + ε κ)) :=
              mul_le_mul_of_nonneg_left (hε₂ κ a c) (abs_nonneg _)
          _ = (1 + ε κ) * |deriv Real.expRegulator (ε κ)| * CH := by ring
          _ ≤ M * CH := mul_le_mul_of_nonneg_right (m₁' κ) hCH
      calc _ ≤ M * CH ^ 2 + M * CH := add_le_add t₂ t₁
        _ ≤ Cv := by linarith
        _ ≤ Cv * w κ := le_mul_of_one_le_right (hM0.trans hM1) (hw1 κ)
  have hH₁κ (κ : ι → ℝ) : ‖H₁ κ‖ ≤ CH * F * w κ := by
    have := hHb₁.le κ
    rwa [zpow_one] at this
  have hH₂κ (κ : ι → ℝ) : ‖H₂ κ‖ ≤ CH * F ^ 2 * w κ := by
    have := hHb₂.le κ
    rwa [zpow_one] at this
  -- (a2), degree one
  have hb₁ : DerivBound w 1 1 (Cv * F) W.c₁ := by
    refine ⟨fun κ ↦ ?_, fun a κ ↦ ?_⟩
    · rw [zpow_one]
      change ‖((deriv Real.expRegulator (ε κ) : ℝ) : ℂ) • H₁ κ‖ ≤ _
      refine (norm_smul_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs]
      calc |deriv Real.expRegulator (ε κ)| * ‖H₁ κ‖ ≤ M * (CH * F * w κ) :=
            mul_le_mul (m₁ κ) (hH₁κ κ) (norm_nonneg _) hM0
        _ = M * CH * (F * w κ) := by ring
        _ ≤ Cv * (F * w κ) := mul_le_mul_of_nonneg_right hMCH (mul_nonneg hF (hw κ).le)
        _ = Cv * F * w κ := by ring
    · rw [zpow_one]
      have e : pderiv a W.c₁ κ = ((deriv Real.expRegulator (ε κ) : ℝ) : ℂ) • pderiv a H₁ κ +
          ((deriv (deriv Real.expRegulator) (ε κ) * pderiv a ε κ : ℝ) : ℂ) • H₁ κ :=
        pderiv_eq (hasLineDerivAt_funCalc_c₁ (θ := θ) (H₂ := H₂)
          (hφ _ ⟨κ, rfl⟩).2.1 (hεd κ a)
          ((differentiableAt_of_contDiff hH₁ κ).lineDifferentiableAt))
      rw [e]
      have hdH : ‖pderiv a H₁ κ‖ ≤ CH * F * w κ := by
        have := (hHb₁.2 a).le κ
        rwa [zpow_one] at this
      refine (norm_add_le _ _).trans ((add_le_add (norm_smul_le _ _) (norm_smul_le _ _)).trans ?_)
      rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      have t₁ : |deriv Real.expRegulator (ε κ)| * ‖pderiv a H₁ κ‖ ≤ M * CH * (F * w κ) := by
        calc |deriv Real.expRegulator (ε κ)| * ‖pderiv a H₁ κ‖ ≤ M * (CH * F * w κ) :=
              mul_le_mul (m₁ κ) hdH (norm_nonneg _) hM0
          _ = M * CH * (F * w κ) := by ring
      have t₂ : |deriv (deriv Real.expRegulator) (ε κ)| * |pderiv a ε κ| * ‖H₁ κ‖ ≤
          M * CH ^ 2 * (F * w κ) := by
        calc |deriv (deriv Real.expRegulator) (ε κ)| * |pderiv a ε κ| * ‖H₁ κ‖
            ≤ |deriv (deriv Real.expRegulator) (ε κ)| * (CH * (1 + ε κ)) * (CH * F * w κ) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hε₁ κ a) (abs_nonneg _)) (hH₁κ κ)
                (norm_nonneg _)
                (mul_nonneg (abs_nonneg _) (mul_nonneg hCH (hw κ).le))
          _ = (1 + ε κ) * |deriv (deriv Real.expRegulator) (ε κ)| * (CH ^ 2 * (F * w κ)) := by
              ring
          _ ≤ M * (CH ^ 2 * (F * w κ)) :=
              mul_le_mul_of_nonneg_right (m₂' κ) (by positivity [hw κ])
          _ = M * CH ^ 2 * (F * w κ) := by ring
      have hX : 0 ≤ F * w κ := mul_nonneg hF (hw κ).le
      calc _ ≤ M * CH * (F * w κ) + M * CH ^ 2 * (F * w κ) := add_le_add t₁ t₂
        _ = (M * CH + M * CH ^ 2) * (F * w κ) := by ring
        _ ≤ Cv * (F * w κ) := mul_le_mul_of_nonneg_right hMCH2 hX
        _ = Cv * F * w κ := by ring
  -- (a2), degree two
  have hb₂ : DerivBound w 1 0 (Cv * F ^ 2) W.c₂ := by
    intro κ
    set X := F ^ 2 * w κ with hX_def
    have hX : 0 ≤ X := mul_nonneg (sq_nonneg F) (hw κ).le
    have pa : ‖((deriv Real.expRegulator (ε κ) : ℝ) : ℂ) • H₂ κ‖ ≤ M * CH * X := by
      refine (norm_smul_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs]
      calc |deriv Real.expRegulator (ε κ)| * ‖H₂ κ‖ ≤ M * (CH * F ^ 2 * w κ) :=
            mul_le_mul (m₁ κ) (hH₂κ κ) (norm_nonneg _) hM0
        _ = M * CH * X := by rw [hX_def]; ring
    have pb : ‖((deriv (deriv Real.expRegulator) (ε κ) / 2 : ℝ) : ℂ) • (H₁ κ * H₁ κ)‖ ≤
        M / 2 * CH ^ 2 * X := by
      refine (norm_smul_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_two]
      have hHH : ‖H₁ κ * H₁ κ‖ ≤ (CH * F * w κ) * (CH * F * w κ) :=
        (norm_mul_le _ _).trans
          (mul_le_mul (hH₁κ κ) (hH₁κ κ) (norm_nonneg _) ((norm_nonneg _).trans (hH₁κ κ)))
      calc |deriv (deriv Real.expRegulator) (ε κ)| / 2 * ‖H₁ κ * H₁ κ‖
          ≤ |deriv (deriv Real.expRegulator) (ε κ)| / 2 * ((CH * F * w κ) * (CH * F * w κ)) :=
            mul_le_mul_of_nonneg_left hHH (by positivity)
        _ = (1 + ε κ) * |deriv (deriv Real.expRegulator) (ε κ)| * (CH ^ 2 * X / 2) := by
            rw [hX_def]; simp only [w]; ring
        _ ≤ M * (CH ^ 2 * X / 2) := mul_le_mul_of_nonneg_right (m₂' κ) (by positivity)
        _ = M / 2 * CH ^ 2 * X := by ring
    have hS := abs_curvS_le hθ (fun a ↦ hε₁ κ a) (fun a c ↦ hε₂ κ a c)
    have hR := abs_curvR_le hθ (fun a c ↦ hε₂ κ a c)
    have hT : |curvatureTerm θ ε (Jet3.ofFun Real.expRegulator) κ| ≤
        M * d ^ 4 * (CH ^ 3 + CH ^ 2) * X := by
      have hF2 : 0 ≤ F ^ 2 := sq_nonneg F
      calc |curvatureTerm θ ε (Jet3.ofFun Real.expRegulator) κ|
          = 1 / 2 * |deriv (deriv (deriv Real.expRegulator)) (ε κ) / 3 * curvS θ ε κ +
              deriv (deriv Real.expRegulator) (ε κ) / 2 * curvR θ ε κ| := by
            rw [curvatureTerm, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
            rfl
        _ ≤ 1 / 2 * (|deriv (deriv (deriv Real.expRegulator)) (ε κ)| / 3 * |curvS θ ε κ| +
              |deriv (deriv Real.expRegulator) (ε κ)| / 2 * |curvR θ ε κ|) := by
            gcongr
            refine (abs_add_le _ _).trans (le_of_eq ?_)
            rw [abs_mul, abs_mul, abs_div, abs_div]
            norm_num
        _ ≤ 1 / 2 * (|deriv (deriv (deriv Real.expRegulator)) (ε κ)| / 3 *
                (d ^ 4 * (F ^ 2 * (CH * (1 + ε κ)) ^ 3)) +
              |deriv (deriv Real.expRegulator) (ε κ)| / 2 *
                (d ^ 4 * (F ^ 2 * (CH * (1 + ε κ)) ^ 2))) := by
            gcongr
        _ = 1 / 6 * ((1 + ε κ) ^ 3 * |deriv (deriv (deriv Real.expRegulator)) (ε κ)|) *
                (d ^ 4 * F ^ 2 * CH ^ 3) +
              1 / 4 * ((1 + ε κ) ^ 2 * |deriv (deriv Real.expRegulator) (ε κ)|) *
                (d ^ 4 * F ^ 2 * CH ^ 2) := by
            ring
        _ ≤ 1 / 6 * M * (d ^ 4 * F ^ 2 * CH ^ 3) + 1 / 4 * M * (d ^ 4 * F ^ 2 * CH ^ 2) := by
            gcongr
            · exact m₃ κ
            · exact m₂'' κ
        _ ≤ M * d ^ 4 * (CH ^ 3 + CH ^ 2) * F ^ 2 := by
            have h3 : 0 ≤ M * (d ^ 4 * F ^ 2 * CH ^ 3) := by positivity
            have h2 : 0 ≤ M * (d ^ 4 * F ^ 2 * CH ^ 2) := by positivity
            nlinarith
        _ ≤ M * d ^ 4 * (CH ^ 3 + CH ^ 2) * X := by
            rw [hX_def, ← mul_assoc]
            exact le_mul_of_one_le_right (by positivity) (hw1 κ)
    have pc : ‖(curvatureTerm θ ε (Jet3.ofFun Real.expRegulator) κ : ℂ) •
        (1 : Matrix n n ℂ)‖ ≤ M * d ^ 4 * (CH ^ 3 + CH ^ 2) * X :=
      (nsmul1 _).trans hT
    have e : W.c₂ κ = ((deriv Real.expRegulator (ε κ) : ℝ) : ℂ) • H₂ κ +
        ((deriv (deriv Real.expRegulator) (ε κ) / 2 : ℝ) : ℂ) • (H₁ κ * H₁ κ) -
        (curvatureTerm θ ε (Jet3.ofFun Real.expRegulator) κ : ℂ) • 1 := rfl
    rw [e, zpow_one]
    have hpoly : CH + CH ^ 2 / 2 + d ^ 4 * (CH ^ 3 + CH ^ 2) ≤
        (1 + CH) ^ 3 * (1 + d ^ 4) := by
      nlinarith [sq_nonneg CH, mul_nonneg hCH (sq_nonneg CH), mul_nonneg hd4 hCH,
        mul_nonneg hd4 (sq_nonneg CH), mul_nonneg hd4 (mul_nonneg hCH (sq_nonneg CH))]
    have hfin : (M * CH + M / 2 * CH ^ 2 + M * d ^ 4 * (CH ^ 3 + CH ^ 2)) * X ≤ Cv * X := by
      refine mul_le_mul_of_nonneg_right ?_ hX
      calc M * CH + M / 2 * CH ^ 2 + M * d ^ 4 * (CH ^ 3 + CH ^ 2)
          = M * (CH + CH ^ 2 / 2 + d ^ 4 * (CH ^ 3 + CH ^ 2)) := by ring
        _ ≤ M * ((1 + CH) ^ 3 * (1 + d ^ 4)) := mul_le_mul_of_nonneg_left hpoly hM0
        _ = Cv := by ring
    calc _ ≤ ‖((deriv Real.expRegulator (ε κ) : ℝ) : ℂ) • H₂ κ‖ +
          ‖((deriv (deriv Real.expRegulator) (ε κ) / 2 : ℝ) : ℂ) • (H₁ κ * H₁ κ)‖ +
          ‖(curvatureTerm θ ε (Jet3.ofFun Real.expRegulator) κ : ℂ) • (1 : Matrix n n ℂ)‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ M * CH * X + M / 2 * CH ^ 2 * X + M * d ^ 4 * (CH ^ 3 + CH ^ 2) * X :=
          add_le_add (add_le_add pa pb) pc
      _ = (M * CH + M / 2 * CH ^ 2 + M * d ^ 4 * (CH ^ 3 + CH ^ 2)) * X := by ring
      _ ≤ Cv * X := hfin
      _ = Cv * F ^ 2 * w κ := by rw [hX_def]; ring
  -- assembling
  refine
    { coercive := fun κ v ↦ ?_
      bounded := ⟨hb₀, hb₁, hb₂⟩
      traceNorm_c₀ := ?_
      traceNorm_c₁ := ?_
      traceNorm_c₂ := ?_ }
  · have e : ((ofScalar ε H₁ H₂).c₀ κ + W.c₀ κ) *ᵥ v =
        ((ε κ + Real.expRegulator (ε κ) : ℝ) : ℂ) • v := by
      funext i
      simp only [W, properTimeRegulator, ofScalar, funCalc, Jet3.ofFun, Matrix.mulVec,
        dotProduct, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Pi.smul_apply]
      simp [add_mul, Finset.sum_add_distrib]
    rw [e, dotProduct_smul, smul_eq_mul, RCLike.re_to_complex, RCLike.re_to_complex,
      re_ofReal_mul]
    have h0 : 0 ≤ (Star.star v ⬝ᵥ v).re := by
      have := Matrix.re_star_dotProduct_self v
      rw [RCLike.re_to_complex] at this
      rw [this]
      exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have := Real.half_one_add_le_add_expRegulator (hε0 κ)
    refine mul_le_mul_of_nonneg_right ?_ h0
    simp only [w]
    linarith
  · exact traceNorm_integral_le_of_norm_le hWs.1.continuous hw hwc fun κ ↦ by
      simpa using hb₀.le κ
  · have := traceNorm_integral_le_of_norm_le hWs.2.1.continuous hw hwc fun κ ↦ by
      simpa using hb₁.le κ
    exact this.trans_eq (by ring)
  · have := traceNorm_integral_le_of_norm_le hWs.2.2.continuous hw hwc fun κ ↦ by
      simpa using hb₂.le κ
    exact this.trans_eq (by ring)

/-- **The regulated half-trace of the proper-time regulator** is that of the proper-time
propagator: `τ[W̄] = ½ Tr_□ (G̃ ⋆ O)₂` ([CA] (proper-time-a), first equality). -/
theorem regulatedTrace_properTimeRegulator {θ : ι → ι → ℝ} (hθ : ∀ a b, θ b a = -θ a b)
    {ε : (ι → ℝ) → ℝ} (hε : ContDiff ℝ ∞ ε) (hε0 : ∀ κ, 0 ≤ ε κ)
    {H₁ H₂ : (ι → ℝ) → Matrix n n ℂ} (hH₁ : ContDiff ℝ ∞ H₁) (hH₂ : ContDiff ℝ ∞ H₂)
    (O : Jet ι (Matrix n n ℂ)) :
    regulatedTrace θ (ofScalar ε H₁ H₂) O (properTimeRegulator θ ε H₁ H₂) =
      (1 / 2 : ℂ) * traceCell (star θ (properTimePropagator θ ε H₁ H₂) O).c₂ := by
  rw [regulatedTrace, starInv_ofScalar_add_properTimeRegulator hθ hε hε0 hH₁ hH₂]

end Admissible

end MagneticSymbol
