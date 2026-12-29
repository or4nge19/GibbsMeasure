/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LineSymbolBounds

/-!
# Hölder bounds for the derivative kernel symbol of the straight-line minimiser

The Hölder kernel symbol (`lineLandauHolderKernelSymbol`)

  `K^{α,s}_{μν}(p; r) = ∑_m e^{i q_m · r} (e^{i q_m · s} - 1) d(q_{m,α}) h_{μν}(p, m)`

is the difference of the derivative kernel symbol at `r + s` and at `r`
(`lineLandauHolderKernelSymbol_eq_sub`). For `0 ≤ θ < 1` it is `O(|s|_1^θ)` on a strip of fixed
width, uniformly in `n ≠ 0` and in every dimension `d = #ι`
(`exists_lineLandauHolderKernelSymbol_strip`).

* On the strip, `|e^{i q_m · s} - 1| ≤ 2e (4π ⟨m⟩ |s|_1)^θ` for `|s|_1 ≤ 1`, with `⟨m⟩` any bound
  of the `⟨m_σ⟩` (`norm_cexp_sum_aliasPoint_sub_one_le`, from
  `Complex.norm_exp_sub_one_le_rpow`); for `m ≠ 0`, `⟨m_σ⟩ ≤ |m|`.
* For `m ≠ 0`, `|d(q_{m,α}) h(p, m)| ≤ C (∏_σ ⟨m_σ⟩⁻¹) / |m|`
  (`norm_fineDiffSymbol_mul_lineLandauSymbol_le_div_sqrt`), so the summand is at most
  `C |s|_1^θ (∏_σ ⟨m_σ⟩⁻¹) / |m|^{1-θ} ≤ C |s|_1^θ ∏_σ ⟨m_σ⟩^{-(1 + (1-θ)/(d+1))}`
  (`prod_inv_div_rpow_le`, `norm_cexp_sub_one_mul_le`), summable over the alias box uniformly
  in `n` because `θ < 1`.
* Seam periodicity follows from that of the derivative kernel symbol at `r + s` and at `r`
  (`lineLandauDiffKernelSymbol_update_add_two_pi`) when `n r, n s ∈ ℤ^ι`.

## References

* MBM1 (QED3, Maxwell block analysis), the alias Hölder sum and the kernel Hölder bound of
  §"The minimizer symbol and uniform regularity".
-/

@[expose] public section

open Finset Complex Function
open scoped Real

namespace LatticeGauge.Abelian

section Holder

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

variable (n) in
/-- **The Hölder kernel symbol**
`K^{α,s}_{μν}(p; r) = ∑_m e^{i q_m · r} (e^{i q_m · s} - 1) d(q_{m,α}) h_{μν}(p, m)`. -/
noncomputable def lineLandauHolderKernelSymbol (p : ι → ℂ) (r s : ι → ℝ) (α μ ν : ι) : ℂ :=
  ∑ m ∈ blockOffsets (ι := ι) n, cexp (I * ∑ σ, aliasPoint p m σ * r σ) *
    ((cexp (I * ∑ σ, aliasPoint p m σ * s σ) - 1) *
      (fineDiffSymbol n (aliasPoint p m α) * lineLandauSymbol n p m μ ν))

/-- The Hölder kernel symbol is the difference of the derivative kernel symbol at `r + s` and at
`r`. -/
theorem lineLandauHolderKernelSymbol_eq_sub (p : ι → ℂ) (r s : ι → ℝ) (α μ ν : ι) :
    lineLandauHolderKernelSymbol n p r s α μ ν =
      lineLandauDiffKernelSymbol n p (r + s) α μ ν - lineLandauDiffKernelSymbol n p r α μ ν := by
  rw [lineLandauHolderKernelSymbol, lineLandauDiffKernelSymbol, lineLandauDiffKernelSymbol,
    ← sum_sub_distrib]
  refine sum_congr rfl fun m _ ↦ ?_
  have : I * ∑ σ, aliasPoint p m σ * (((r + s) σ : ℝ) : ℂ) =
      I * ∑ σ, aliasPoint p m σ * r σ + I * ∑ σ, aliasPoint p m σ * s σ := by
    rw [← mul_add, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun σ _ ↦ ?_
    rw [Pi.add_apply, Complex.ofReal_add]
    ring
  rw [this, Complex.exp_add]
  ring

omit [DecidableEq ι] in
/-- `(∏_σ ⟨m_σ⟩⁻¹) / |m|^{2t} ≤ ∏_σ ⟨m_σ⟩^{-(1 + 2t/(d+1))}` for `m ≠ 0`, `t ≥ 0`. -/
theorem prod_inv_div_rpow_le {m : ι → ℤ} (hm : m ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    (∏ σ, (max 1 |(m σ : ℝ)|)⁻¹) / (∑ σ, (m σ : ℝ) ^ 2) ^ t ≤
      ∏ σ, max 1 |(m σ : ℝ)| ^ (-(1 + 2 / (Fintype.card ι + 1 : ℝ) * t)) := by
  set e : ℝ := 2 / (Fintype.card ι + 1 : ℝ) with he_def
  have hwpos : ∀ σ, 0 < max 1 |(m σ : ℝ)| := fun σ ↦ zero_lt_one.trans_le (le_max_left _ _)
  have hprod0 : 0 ≤ ∏ σ, max 1 |(m σ : ℝ)| ^ e :=
    prod_nonneg fun σ _ ↦ Real.rpow_nonneg (hwpos σ).le _
  have hle : ∏ σ, max 1 |(m σ : ℝ)| ^ (e * t) ≤ (∑ σ, (m σ : ℝ) ^ 2) ^ t := by
    calc ∏ σ, max 1 |(m σ : ℝ)| ^ (e * t) = (∏ σ, max 1 |(m σ : ℝ)| ^ e) ^ t := by
          rw [← Real.finsetProd_rpow _ _ (fun σ _ ↦ Real.rpow_nonneg (hwpos σ).le _)]
          exact prod_congr rfl fun σ _ ↦ Real.rpow_mul (hwpos σ).le _ _
      _ ≤ _ := Real.rpow_le_rpow hprod0 (prod_max_one_abs_rpow_le hm) ht
  have hpos : 0 < ∏ σ, max 1 |(m σ : ℝ)| ^ (e * t) :=
    prod_pos fun σ _ ↦ Real.rpow_pos_of_pos (hwpos σ) _
  calc _ ≤ (∏ σ, (max 1 |(m σ : ℝ)|)⁻¹) / ∏ σ, max 1 |(m σ : ℝ)| ^ (e * t) :=
        div_le_div_of_nonneg_left (prod_nonneg fun σ _ ↦ (inv_pos.2 (hwpos σ)).le) hpos hle
    _ = _ := by
        rw [← prod_div_distrib]
        exact prod_congr rfl fun σ _ ↦ inv_div_rpow_eq (hwpos σ)

/-- **The alias bound for the derivative summand with one power of `|m|` to spare** (`m ≠ 0`):
`|d(q_{m,α}) h(p, m)| ≤ (C_d C_u^d C_v L / c_D + C_d² C_u^d L / c_D²) (∏_σ ⟨m_σ⟩⁻¹) / |m|`. -/
theorem norm_fineDiffSymbol_mul_lineLandauSymbol_le_div_sqrt {p : ι → ℂ} {m : ι → ℤ}
    (hm : m ≠ 0) {Cu Cv Cd cD L : ℝ} (hCu : 0 ≤ Cu) (hCv : 0 ≤ Cv) (hCd : 0 ≤ Cd) (hcD : 0 < cD)
    (hL : 0 ≤ L)
    (hu : ∀ σ, ‖lineMeanSymbol n (-aliasPoint p m σ)‖ ≤ Cu / max 1 |(m σ : ℝ)|)
    (hV : ∀ σ, ‖pathMeanSymbol n (-aliasPoint p m σ)‖ ≤ Cv / max 1 |(m σ : ℝ)|)
    (hdm : ∀ σ, ‖fineDiffSymbol n (aliasPoint p m σ)‖ ≤ Cd * max 1 |(m σ : ℝ)|)
    (hDm : cD * ∑ σ, (m σ : ℝ) ^ 2 ≤ (fineLapSymbol n (aliasPoint p m)).re) {α μ ν : ι}
    (hΛ : ‖lineFormSymbol n p μ ν‖ ≤ L) (hω : ‖lineGaugeSymbol n p ν‖ ≤ L) :
    ‖fineDiffSymbol n (aliasPoint p m α) * lineLandauSymbol n p m μ ν‖ ≤
      (Cd * Cu ^ Fintype.card ι * Cv * L / cD + Cd ^ 2 * Cu ^ Fintype.card ι * L / cD ^ 2) *
        ((∏ σ, (max 1 |(m σ : ℝ)|)⁻¹) / Real.sqrt (∑ σ, (m σ : ℝ) ^ 2)) := by
  set S : ℝ := ∑ σ, (m σ : ℝ) ^ 2 with hS_def
  set P : ℝ := ∏ σ, (max 1 |(m σ : ℝ)|)⁻¹ with hP_def
  set wμ : ℝ := max 1 |(m μ : ℝ)| with hwμ_def
  set wα : ℝ := max 1 |(m α : ℝ)| with hwα_def
  have hS1 : 1 ≤ S := one_le_sum_sq hm
  have hR1 : 1 ≤ Real.sqrt S := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hS1
  have hRR : Real.sqrt S * Real.sqrt S = S := Real.mul_self_sqrt (by linarith)
  have hwμ1 : 1 ≤ wμ := le_max_left _ _
  have hwα1 : 1 ≤ wα := le_max_left _ _
  have hP0 : 0 ≤ P := prod_nonneg fun σ _ ↦ inv_nonneg.2 (zero_le_one.trans (le_max_left _ _))
  have hsq : ∀ σ, max 1 |(m σ : ℝ)| ^ 2 ≤ S := fun σ ↦ by
    have h1 := max_one_abs_le_sqrt hm σ
    have h2 := pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) h1 2
    rwa [Real.sq_sqrt (by linarith)] at h2
  have hαμ : wα * wμ ≤ S := by
    have h := mul_le_mul (hsq α) (hsq μ) (by positivity) (by linarith)
    rw [← mul_pow, ← sq] at h
    exact (pow_le_pow_iff_left₀ (by positivity) (by linarith) two_ne_zero).1 h
  have hU := norm_boxMeanSymbol_le (q := -aliasPoint p m) hu
  have hDn : cD * S ≤ ‖fineLapSymbol n (aliasPoint p m)‖ := hDm.trans (Complex.re_le_norm _)
  have hVμ : ‖pathMeanSymbol n (-aliasPoint p m μ)‖ ≤ Cv := (hV μ).trans (div_le_self hCv hwμ1)
  have hdμ := hdm μ
  have hdα := hdm α
  have hcS : 0 < cD * S := by positivity
  have k3 : wα * P / S ≤ P / Real.sqrt S := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc wα * P * Real.sqrt S ≤ Real.sqrt S * P * Real.sqrt S := by
          gcongr; exact max_one_abs_le_sqrt hm α
      _ = P * (Real.sqrt S * Real.sqrt S) := by ring
      _ = P * S := by rw [hRR]
  have k1 : P / S ≤ P / Real.sqrt S :=
    div_le_div_of_nonneg_left hP0 (by positivity) (by nlinarith)
  have hβ : (0 : ℝ) ≤ Cd * Cu ^ Fintype.card ι * Cv * L / cD := by positivity
  have hβ' : (0 : ℝ) ≤ Cd ^ 2 * Cu ^ Fintype.card ι * L / cD ^ 2 := by positivity
  simp only [lineLandauSymbol, hm, ↓reduceIte]
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)).trans ?_
  rw [norm_div, norm_mul, norm_mul, norm_div, norm_mul, norm_mul, norm_pow, mul_add]
  have t1 : ‖fineDiffSymbol n (aliasPoint p m α)‖ * (‖boxMeanSymbol n (-aliasPoint p m)‖ *
      ‖pathMeanSymbol n (-aliasPoint p m μ)‖ * ‖lineFormSymbol n p μ ν‖ /
        ‖fineLapSymbol n (aliasPoint p m)‖) ≤
      Cd * Cu ^ Fintype.card ι * Cv * L / cD * (wα * P / S) := by
    calc _ ≤ Cd * wα * (Cu ^ Fintype.card ι * P * Cv * L / (cD * S)) := by gcongr
      _ = _ := by field_simp
  have t2 : ‖fineDiffSymbol n (aliasPoint p m α)‖ * (‖fineDiffSymbol n (aliasPoint p m μ)‖ *
      ‖boxMeanSymbol n (-aliasPoint p m)‖ * ‖lineGaugeSymbol n p ν‖ /
        ‖fineLapSymbol n (aliasPoint p m)‖ ^ 2) ≤
      Cd ^ 2 * Cu ^ Fintype.card ι * L / cD ^ 2 * (P / S) := by
    calc _ ≤ Cd * wα * (Cd * wμ * (Cu ^ Fintype.card ι * P) * L / (cD * S) ^ 2) := by gcongr
      _ = Cd ^ 2 * Cu ^ Fintype.card ι * L / cD ^ 2 * (wα * wμ * P / S ^ 2) := by field_simp
      _ ≤ Cd ^ 2 * Cu ^ Fintype.card ι * L / cD ^ 2 * (S * P / S ^ 2) := by gcongr
      _ = Cd ^ 2 * Cu ^ Fintype.card ι * L / cD ^ 2 * (P / S) := by
          congr 1; field_simp
  calc _ ≤ Cd * Cu ^ Fintype.card ι * Cv * L / cD * (wα * P / S) +
        Cd ^ 2 * Cu ^ Fintype.card ι * L / cD ^ 2 * (P / S) := add_le_add t1 t2
    _ ≤ Cd * Cu ^ Fintype.card ι * Cv * L / cD * (P / Real.sqrt S) +
          Cd ^ 2 * Cu ^ Fintype.card ι * L / cD ^ 2 * (P / Real.sqrt S) := by
        gcongr
    _ = _ := by ring

omit [DecidableEq ι] in
/-- **The phase increment on the strip**: for `|Re p_σ| ≤ 5π/4`, `|Im p_σ| ≤ 1/2`,
`|s|_1 ≤ 1`, `0 ≤ θ ≤ 1` and `⟨m_σ⟩ ≤ W` for all `σ`,
`|e^{i q_m · s} - 1| ≤ 2e (4π W |s|_1)^θ`. -/
theorem norm_cexp_sum_aliasPoint_sub_one_le {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {p : ι → ℂ}
    (hpr : ∀ τ, |(p τ).re| ≤ 5 * π / 4) (hpi : ∀ τ, |(p τ).im| ≤ 1 / 2) {s : ι → ℝ}
    (hs : ∑ σ, |s σ| ≤ 1) (m : ι → ℤ) {W : ℝ} (hW : ∀ σ, max 1 |(m σ : ℝ)| ≤ W) :
    ‖cexp (I * ∑ σ, aliasPoint p m σ * s σ) - 1‖ ≤
      2 * Real.exp 1 * (4 * π * W * ∑ σ, |s σ|) ^ θ := by
  set z : ℂ := I * ∑ σ, aliasPoint p m σ * (s σ : ℂ) with hz_def
  have hq : ∀ σ, ‖aliasPoint p m σ‖ ≤ 4 * π * W := by
    intro σ
    have h1 := Complex.norm_le_abs_re_add_abs_im (aliasPoint p m σ)
    have h2 := abs_re_aliasPoint_le_add p m σ
    rw [aliasPoint_im] at h1
    have h3 : |(m σ : ℝ)| ≤ W := (le_max_right _ _).trans (hW σ)
    have h4 : 1 ≤ W := (le_max_left _ _).trans (hW σ)
    have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 * π)
    have h6 := mul_le_mul_of_nonneg_left h4 Real.pi_pos.le
    linarith [hpr σ, hpi σ, Real.pi_gt_three]
  have hz : ‖z‖ ≤ 4 * π * W * ∑ σ, |s σ| := by
    rw [hz_def, norm_mul, Complex.norm_I, one_mul]
    refine (norm_sum_le _ _).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun σ _ ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hq σ) (abs_nonneg _)
  have hre : |z.re| ≤ 1 := by
    rw [hz_def, Complex.I_mul_re, abs_neg, Complex.im_sum]
    calc |∑ σ, (aliasPoint p m σ * (s σ : ℂ)).im|
        ≤ ∑ σ, |(aliasPoint p m σ * (s σ : ℂ)).im| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ σ, 1 / 2 * |s σ| := sum_le_sum fun σ _ ↦ by
          rw [mul_comm, Complex.im_ofReal_mul, aliasPoint_im, abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (hpi σ) (abs_nonneg _)
      _ ≤ 1 := by rw [← mul_sum]; linarith
  calc ‖cexp z - 1‖ ≤ 2 * Real.exp |z.re| * ‖z‖ ^ θ := Complex.norm_exp_sub_one_le_rpow z hθ0 hθ1
    _ ≤ 2 * Real.exp 1 * (4 * π * W * ∑ σ, |s σ|) ^ θ := by
        gcongr

omit [DecidableEq ι] in
/-- **The Hölder summand** (`m ≠ 0`): if `|X| ≤ C (∏_σ ⟨m_σ⟩⁻¹) / |m|`, then
`|(e^{i q_m · s} - 1) X| ≤ 2e (4π)^θ C |s|_1^θ ∏_σ ⟨m_σ⟩^{-(1 + (1-θ)/(d+1))}`. -/
theorem norm_cexp_sub_one_mul_le {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {p : ι → ℂ}
    (hpr : ∀ τ, |(p τ).re| ≤ 5 * π / 4) (hpi : ∀ τ, |(p τ).im| ≤ 1 / 2) {s : ι → ℝ}
    (hs : ∑ σ, |s σ| ≤ 1) {m : ι → ℤ} (hm : m ≠ 0) {X : ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hX : ‖X‖ ≤ C * ((∏ σ, (max 1 |(m σ : ℝ)|)⁻¹) / Real.sqrt (∑ σ, (m σ : ℝ) ^ 2))) :
    ‖(cexp (I * ∑ σ, aliasPoint p m σ * s σ) - 1) * X‖ ≤
      2 * Real.exp 1 * (4 * π) ^ θ * C * (∑ σ, |s σ|) ^ θ *
        ∏ σ, max 1 |(m σ : ℝ)| ^ (-(1 + 2 / (Fintype.card ι + 1 : ℝ) * ((1 - θ) / 2))) := by
  set S : ℝ := ∑ σ, (m σ : ℝ) ^ 2 with hS_def
  set P : ℝ := ∏ σ, (max 1 |(m σ : ℝ)|)⁻¹ with hP_def
  set σs : ℝ := ∑ σ, |s σ| with hσs_def
  have hS1 : 1 ≤ S := one_le_sum_sq hm
  have hS0 : 0 < S := by linarith
  have hP0 : 0 ≤ P := prod_nonneg fun σ _ ↦ inv_nonneg.2 (zero_le_one.trans (le_max_left _ _))
  have hσs0 : 0 ≤ σs := sum_nonneg fun σ _ ↦ abs_nonneg _
  have hR0 : 0 < Real.sqrt S := Real.sqrt_pos.2 hS0
  have hE := norm_cexp_sum_aliasPoint_sub_one_le hθ0 hθ1 hpr hpi hs m
    (W := Real.sqrt S) (fun σ ↦ max_one_abs_le_sqrt hm σ)
  rw [Real.mul_rpow (by positivity) hσs0, Real.mul_rpow (by positivity) hR0.le] at hE
  have hw := prod_inv_div_rpow_le hm (t := (1 - θ) / 2) (by linarith)
  have hid : Real.sqrt S ^ θ * (P / Real.sqrt S) = P / S ^ ((1 - θ) / 2) := by
    have h1 : Real.sqrt S = S ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow S
    have h2 : S ^ ((1 - θ) / 2) * Real.sqrt S ^ θ = Real.sqrt S := by
      rw [h1, ← Real.rpow_mul hS0.le, ← Real.rpow_add hS0]
      congr 1
      ring
    have h3 : 0 < S ^ ((1 - θ) / 2) := Real.rpow_pos_of_pos hS0 _
    rw [eq_div_iff h3.ne']
    calc Real.sqrt S ^ θ * (P / Real.sqrt S) * S ^ ((1 - θ) / 2) =
        P * (S ^ ((1 - θ) / 2) * Real.sqrt S ^ θ) / Real.sqrt S := by ring
      _ = P := by rw [h2, mul_div_assoc, div_self hR0.ne', mul_one]
  rw [norm_mul]
  calc ‖cexp (I * ∑ σ, aliasPoint p m σ * s σ) - 1‖ * ‖X‖
      ≤ 2 * Real.exp 1 * ((4 * π) ^ θ * Real.sqrt S ^ θ * σs ^ θ) * (C * (P / Real.sqrt S)) :=
        mul_le_mul hE hX (norm_nonneg _) (by positivity)
    _ = 2 * Real.exp 1 * (4 * π) ^ θ * C * σs ^ θ * (Real.sqrt S ^ θ * (P / Real.sqrt S)) := by
        ring
    _ = 2 * Real.exp 1 * (4 * π) ^ θ * C * σs ^ θ * (P / S ^ ((1 - θ) / 2)) := by rw [hid]
    _ ≤ _ := by gcongr

end Holder

section HolderStrip

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- **The Hölder kernel symbol on a strip of fixed width**, uniformly in `n ≠ 0` and in every
dimension: there are `κ, δ > 0` such that for `0 ≤ θ < 1` there is `M` such that for every
`n ≠ 0`, every `r` with `|r_σ| ≤ 1/2`, every `s` with `|s|_1 ≤ 1`, all `α μ ν`, on
`|Re p_τ| ≤ π + δ`, `|Im p_τ| ≤ κ` the symbol `K^{α,s}_{μν}(·; r)` is holomorphic,
`|K^{α,s}_{μν}(p; r)| ≤ M |s|_1^θ`, and it is `2π`-periodic across the seam `|Re p_σ + π| ≤ δ`
when `n r, n s ∈ ℤ^ι`. The width `κ, δ` does not depend on `θ`. -/
theorem exists_lineLandauHolderKernelSymbol_strip :
    ∃ κ > 0, ∃ δ > 0, ∀ θ : ℝ, 0 ≤ θ → θ < 1 → ∃ M : ℝ, ∀ n : ℕ, n ≠ 0 → ∀ r s : ι → ℝ,
      (∀ σ, |r σ| ≤ 1 / 2) →
      ∑ σ, |s σ| ≤ 1 → ∀ α μ ν : ι, ∀ p : ι → ℂ, (∀ τ, |(p τ).re| ≤ π + δ) →
        (∀ τ, |(p τ).im| ≤ κ) →
        DifferentiableAt ℂ (fun q ↦ lineLandauHolderKernelSymbol n q r s α μ ν) p ∧
        ‖lineLandauHolderKernelSymbol n p r s α μ ν‖ ≤ M * (∑ σ, |s σ|) ^ θ ∧
        ((∀ τ, ∃ k : ℤ, (n : ℝ) * r τ = k) → (∀ τ, ∃ k : ℤ, (n : ℝ) * s τ = k) →
          ∀ σ, |(p σ).re + π| ≤ δ →
          lineLandauHolderKernelSymbol n (update p σ (p σ + 2 * π)) r s α μ ν =
            lineLandauHolderKernelSymbol n p r s α μ ν) := by
  obtain ⟨κ, hκ, δ, hδ, c, hc, Cu, Cd, cD, B, hCu, hCd, hcD, hB, hδπ, hκ1, hstrip⟩ :=
    exists_strip_bounds ι
  refine ⟨κ, hκ, δ, hδ, fun θ hθ0 hθ1 ↦ ?_⟩
  set d : ℕ := Fintype.card ι with hd
  set b : ℝ := 1 + 2 / (d + 1 : ℝ) * ((1 - θ) / 2) with hb_def
  have hb : 1 < b := by
    have : 0 < 2 / ((d : ℝ) + 1) * ((1 - θ) / 2) := mul_pos (by positivity) (by linarith)
    linarith
  set T : ℝ := ∑' k : ℤ, max 1 |(k : ℝ)| ^ (-b) with hT_def
  have he : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  set BU : ℝ := Cu ^ d with hBU_def
  set Bρ : ℝ := Real.exp 1 + 1 with hBρ_def
  set Cv : ℝ := Real.exp 1 * Cu with hCv_def
  have hBU : 0 ≤ BU := pow_nonneg hCu _
  have hBρ : 0 ≤ Bρ := add_nonneg he zero_le_one
  have hCv : 0 ≤ Cv := mul_nonneg he hCu
  set LΛ : ℝ := B / c + Bρ ^ 2 * BU ^ 2 * B ^ d / c ^ 3 with hLΛ_def
  set Lω : ℝ := Bρ * B * BU ^ 2 * B ^ d / c ^ 3 with hLω_def
  have hLΛ : 0 ≤ LΛ := add_nonneg (div_nonneg hB hc.le) (div_nonneg (mul_nonneg (mul_nonneg
    (pow_nonneg hBρ 2) (pow_nonneg hBU 2)) (pow_nonneg hB _)) (pow_nonneg hc.le 3))
  have hLω : 0 ≤ Lω := div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hBρ hB)
    (pow_nonneg hBU 2)) (pow_nonneg hB _)) (pow_nonneg hc.le 3)
  set L : ℝ := LΛ + Lω with hL_def
  have hL : 0 ≤ L := add_nonneg hLΛ hLω
  set H0 : ℝ := BU * Cv / c + Cd * Bρ * BU ^ 3 * (B + Cu ^ 2 * B * B) * B ^ d / c ^ 4
  set Ch : ℝ := Cd * Cu ^ d * Cv * L / cD + Cd ^ 2 * Cu ^ d * L / cD ^ 2 with hCh_def
  have hCh : 0 ≤ Ch := add_nonneg
    (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCd (pow_nonneg hCu _)) hCv) hL) hcD.le)
    (div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hCd 2) (pow_nonneg hCu _)) hL)
      (pow_nonneg hcD.le 2))
  set A : ℝ := 2 * Real.exp 1 * (4 * π) ^ θ with hA_def
  have hA : 0 ≤ A := by positivity
  refine ⟨Real.exp d * (A * (Cd * H0) + A * Ch * T ^ d), ?_⟩
  intro n hn r s hr hs α μ ν p hpr hpi
  have hn0 : n ≠ 0 := hn
  have reg : ∀ q : ι → ℂ, (∀ τ, |(q τ).re| ≤ π + δ) → (∀ τ, |(q τ).im| ≤ κ) →
      (∀ m ∈ nonzeroAliases (ι := ι) n, fineLapSymbol n (aliasPoint q m) ≠ 0) ∧
      (∀ τ, aliasN n q τ ≠ 0) ∧ aliasNG n q ≠ 0 ∧ aliasPi n q ≠ 0 := by
    intro q hqr hqi
    obtain ⟨-, -, -, hDq, -, -, -, -, hNq, hGq, hPq⟩ := hstrip n hn q hqr hqi
    refine ⟨fun m hm h0 ↦ ?_, fun τ ↦ norm_pos_iff.1 (hc.trans_le (hNq τ).1),
      norm_pos_iff.1 (hc.trans_le hGq.1), norm_pos_iff.1 (hc.trans_le hPq.1)⟩
    have h1 := hDq m hm
    have h2 := one_le_sum_sq (mem_erase.1 hm).1
    rw [h0, Complex.zero_re] at h1
    nlinarith
  have hfun : ∀ r' s' : ι → ℝ, (fun q ↦ lineLandauHolderKernelSymbol n q r' s' α μ ν) =
      fun q ↦ lineLandauDiffKernelSymbol n q (r' + s') α μ ν -
        lineLandauDiffKernelSymbol n q r' α μ ν :=
    fun r' s' ↦ funext fun q ↦ lineLandauHolderKernelSymbol_eq_sub q r' s' α μ ν
  obtain ⟨hDreg, hNreg, hGreg, hPreg⟩ := reg p hpr hpi
  obtain ⟨hu, hu', hdd, hDm, hD0, hX, hY, hDn, hN, hG, hP⟩ := hstrip n hn p hpr hpi
  refine ⟨?_, ?_, ?_⟩
  · rw [hfun]
    exact (differentiableAt_lineLandauDiffKernelSymbol hDreg hNreg hGreg hPreg (r + s) α μ ν).sub
      (differentiableAt_lineLandauDiffKernelSymbol hDreg hNreg hGreg hPreg r α μ ν)
  · have h0 := zero_mem_blockOffsets (ι := ι) hn0
    have hpi' : ∀ τ, |(p τ).im| ≤ 1 / 2 := fun τ ↦ (hpi τ).trans hκ1
    have hp5 : ∀ τ, |(p τ).re| ≤ 5 * π / 4 := fun τ ↦ by linarith [hpr τ]
    have hσs0 : 0 ≤ ∑ σ, |s σ| := sum_nonneg fun σ _ ↦ abs_nonneg _
    have hexp : ∀ s : ℂ, |s.im| ≤ 1 / 2 → Real.exp (|s.im| / 2) ≤ Real.exp 1 :=
      fun s hs ↦ Real.exp_le_exp.2 (by linarith)
    have hu0 : ∀ τ, ‖lineMeanSymbol n (p τ)‖ ≤ Cu := fun τ ↦ by
      simpa [aliasPoint_zero] using hu 0 h0 τ
    have hu0' : ∀ τ, ‖lineMeanSymbol n (-p τ)‖ ≤ Cu := fun τ ↦ by
      simpa [aliasPoint_zero] using hu' 0 h0 τ
    have hd0 : ∀ τ, ‖fineDiffSymbol n (p τ)‖ ≤ Cd := fun τ ↦ by
      simpa [aliasPoint_zero] using hdd 0 h0 τ
    have hU0 : ‖boxMeanSymbol n p‖ ≤ BU := by
      simpa using norm_boxMeanSymbol_le (n := n) (q := p) (m := 0) (Cu := Cu)
        (fun σ ↦ by simpa using hu0 σ)
    have hU0' : ‖boxMeanSymbol n (-p)‖ ≤ BU := by
      simpa using norm_boxMeanSymbol_le (n := n) (q := -p) (m := 0) (Cu := Cu)
        (fun σ ↦ by simpa using hu0' σ)
    have hV0 : ∀ τ, ‖pathMeanSymbol n (-p τ)‖ ≤ Cv := fun τ ↦
      (norm_pathMeanSymbol_neg_le hn (p τ)).trans
        (mul_le_mul (hexp _ (hpi' τ)) (hu0' τ) (norm_nonneg _) he)
    have hρ : ∀ τ, ‖coarseDiffSymbol (p τ)‖ ≤ Bρ ∧ ‖coarseDiffSymbol (-p τ)‖ ≤ Bρ := by
      intro τ
      have h1 : Real.exp |(p τ).im| ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith [hpi' τ])
      refine ⟨(norm_coarseDiffSymbol_le _).trans (by linarith),
        (norm_coarseDiffSymbol_le _).trans ?_⟩
      rw [Complex.neg_im, abs_neg]
      linarith
    have hΛ : ‖lineFormSymbol n p μ ν‖ ≤ L :=
      (norm_lineFormSymbol_le hc hBρ hN hP.1 hDn hU0 hU0' hρ μ ν).trans (le_add_of_nonneg_right hLω)
    have hω : ‖lineGaugeSymbol n p ν‖ ≤ L :=
      (norm_lineGaugeSymbol_le hc hBρ hN hG.1 hP.1 hDn hU0 hU0' (fun τ ↦ (hρ τ).2) ν).trans
        (le_add_of_nonneg_left hLΛ)
    have hz : ‖(cexp (I * ∑ σ, aliasPoint p 0 σ * s σ) - 1) *
        (fineDiffSymbol n (aliasPoint p 0 α) * lineLandauSymbol n p 0 μ ν)‖ ≤
          A * (Cd * H0) * (∑ σ, |s σ|) ^ θ := by
      have hE := norm_cexp_sum_aliasPoint_sub_one_le hθ0 hθ1.le hp5 hpi' hs (0 : ι → ℤ)
        (W := 1) (fun σ ↦ by simp)
      rw [mul_one, Real.mul_rpow (by positivity) hσs0] at hE
      have hdh : ‖fineDiffSymbol n (aliasPoint p 0 α) * lineLandauSymbol n p 0 μ ν‖ ≤
          Cd * H0 := by
        rw [norm_mul, aliasPoint_zero]
        exact mul_le_mul (hd0 α) (norm_lineLandauSymbol_zero_le hc hBU hCv hCd hBρ hN hG.1 hP.1
          hDn hX hY hU0 hU0' hV0 hd0 (fun τ ↦ (hρ τ).2) hu0 hu0' μ ν) (norm_nonneg _) hCd
      rw [norm_mul]
      calc _ ≤ 2 * Real.exp 1 * ((4 * π) ^ θ * (∑ σ, |s σ|) ^ θ) * (Cd * H0) :=
            mul_le_mul hE hdh (norm_nonneg _) (by positivity)
        _ = A * (Cd * H0) * (∑ σ, |s σ|) ^ θ := by rw [hA_def]; ring
    have hmb : ∀ m ∈ nonzeroAliases (ι := ι) n,
        ‖(cexp (I * ∑ σ, aliasPoint p m σ * s σ) - 1) *
          (fineDiffSymbol n (aliasPoint p m α) * lineLandauSymbol n p m μ ν)‖ ≤
          A * Ch * (∑ σ, |s σ|) ^ θ * ∏ σ, max 1 |(m σ : ℝ)| ^ (-b) := by
      intro m hm
      obtain ⟨hm0, hmb⟩ := mem_erase.1 hm
      refine norm_cexp_sub_one_mul_le hθ0 hθ1.le hp5 hpi' hs hm0 hCh
        (norm_fineDiffSymbol_mul_lineLandauSymbol_le_div_sqrt hm0 hCu hCv hCd hcD hL (hu' m hmb)
          (fun σ ↦ ?_) (hdd m hmb) (hDm m hm) hΛ hω)
      rw [hCv_def, mul_div_assoc]
      exact (norm_pathMeanSymbol_neg_le hn _).trans (mul_le_mul
        (hexp _ (by rw [aliasPoint_im]; exact hpi' σ)) (hu' m hmb σ) (norm_nonneg _) he)
    have key := norm_sum_blockOffsets_cexp_mul_le hn0 hr hpi' hb
      (by positivity : 0 ≤ A * Ch * (∑ σ, |s σ|) ^ θ) hz hmb
    refine key.trans_eq ?_
    rw [hT_def]
    ring
  · intro hrZ hsZ σ hσ
    obtain ⟨hp'r, hp'i, hσ1, hσ2⟩ := update_add_two_pi_mem_strip hδπ hpr hpi hσ
    obtain ⟨-, -, -, -, hD0', -, -, -, -, -, -⟩ := hstrip n hn _ hp'r hp'i
    obtain ⟨-, hN', hG', hP'⟩ := reg _ hp'r hp'i
    have hrsZ : ∀ τ, ∃ k : ℤ, (n : ℝ) * (r + s) τ = k := fun τ ↦ by
      obtain ⟨k₁, h₁⟩ := hrZ τ
      obtain ⟨k₂, h₂⟩ := hsZ τ
      exact ⟨k₁ + k₂, by rw [Pi.add_apply, mul_add, h₁, h₂]; push_cast; ring⟩
    rw [lineLandauHolderKernelSymbol_eq_sub, lineLandauHolderKernelSymbol_eq_sub,
      lineLandauDiffKernelSymbol_update_add_two_pi hNreg hGreg hPreg hn hrsZ (hD0 σ hσ1)
        (hD0' σ hσ2) hN' hG' hP' α μ ν,
      lineLandauDiffKernelSymbol_update_add_two_pi hNreg hGreg hPreg hn hrZ (hD0 σ hσ1)
        (hD0' σ hσ2) hN' hG' hP' α μ ν]

/-- **The Hölder kernel symbol along one coordinate through a real base point**: the form of
`exists_lineLandauHolderKernelSymbol_strip` used for the contour shift. -/
theorem exists_lineLandauHolderKernelSymbol_update_strip {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    ∃ κ > 0, ∃ δ > 0, ∃ M : ℝ, ∀ n : ℕ, n ≠ 0 → ∀ r s : ι → ℝ, (∀ σ, |r σ| ≤ 1 / 2) →
      ∑ σ, |s σ| ≤ 1 → (∀ σ, ∃ k : ℤ, (n : ℝ) * r σ = k) → (∀ σ, ∃ k : ℤ, (n : ℝ) * s σ = k) →
      ∀ α μ ν σ : ι, ∀ p : ι → ℝ, (∀ τ, |p τ| ≤ π) →
        (∀ z : ℂ, |z.re| ≤ π + δ → |z.im| ≤ κ →
          DifferentiableAt ℂ (fun w ↦
            lineLandauHolderKernelSymbol n (update (fun τ ↦ (p τ : ℂ)) σ w) r s α μ ν) z ∧
          ‖lineLandauHolderKernelSymbol n (update (fun τ ↦ (p τ : ℂ)) σ z) r s α μ ν‖ ≤
            M * (∑ σ, |s σ|) ^ θ) ∧
        ∀ z : ℂ, |z.re + π| ≤ δ → |z.im| ≤ κ →
          lineLandauHolderKernelSymbol n (update (fun τ ↦ (p τ : ℂ)) σ (z + 2 * π)) r s α μ ν =
            lineLandauHolderKernelSymbol n (update (fun τ ↦ (p τ : ℂ)) σ z) r s α μ ν := by
  obtain ⟨κ, hκ, δ, hδ, hK⟩ := exists_lineLandauHolderKernelSymbol_strip ι
  obtain ⟨M, hK⟩ := hK θ hθ0 hθ1
  refine ⟨κ, hκ, δ, hδ, M, fun n hn r s hr hs hrZ hsZ α μ ν σ p hp ↦ ?_⟩
  have hq : ∀ z : ℂ, |z.re| ≤ π + δ → |z.im| ≤ κ → ∀ τ,
      |(update (fun τ ↦ (p τ : ℂ)) σ z τ).re| ≤ π + δ ∧
        |(update (fun τ ↦ (p τ : ℂ)) σ z τ).im| ≤ κ := by
    intro z hzr hzi τ
    by_cases hτ : τ = σ
    · rw [hτ, update_self]; exact ⟨hzr, hzi⟩
    · rw [update_of_ne hτ, Complex.ofReal_re, Complex.ofReal_im, abs_zero]
      exact ⟨by linarith [hp τ], hκ.le⟩
  refine ⟨fun z hzr hzi ↦ ?_, fun z hzr hzi ↦ ?_⟩
  · obtain ⟨hdiff, hbd, -⟩ :=
      hK n hn r s hr hs α μ ν _ (fun τ ↦ (hq z hzr hzi τ).1) (fun τ ↦ (hq z hzr hzi τ).2)
    exact ⟨hdiff.comp z (hasFDerivAt_update (fun τ ↦ (p τ : ℂ)) (i := σ) z).differentiableAt,
      hbd⟩
  · have hzr' : |z.re| ≤ π + δ := by
      have := abs_le.1 hzr
      rw [abs_le]; constructor <;> linarith [Real.pi_pos]
    obtain ⟨-, -, hseam⟩ :=
      hK n hn r s hr hs α μ ν _ (fun τ ↦ (hq z hzr' hzi τ).1) (fun τ ↦ (hq z hzr' hzi τ).2)
    have := hseam hrZ hsZ σ (by rw [update_self]; exact hzr)
    rwa [update_self, update_idem] at this

end HolderStrip

end LatticeGauge.Abelian
