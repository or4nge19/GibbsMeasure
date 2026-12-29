/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-!
# First-order perturbations: the sign argument and the logarithm

* `Real.abs_log_one_add_sub_le`: `|log (1 + x) - x| ≤ 2 x²` for `|x| ≤ 1/2`.
* `TendstoUniformly.log_one_add_div`: if `g_t → 0` and `g_t / t → h` uniformly as `t → 0`
  (`t ≠ 0`), then `log (1 + g_t) / t → h` uniformly.
* `MeasureTheory.integral_eq_zero_of_integral_le_zero_of_tendstoUniformly` (**the sign
  argument**): for a probability `μ`, if `μ(φ_t) ≤ 0` for all small `t ≠ 0` and `φ_t / t → Y`
  uniformly, then `μ(Y) = 0`.

This is the last step of YM4/LP (eq:lp-adjacent-antisymmetry), `YM4/LP/YM4_LP.tex` L834–837
(upstream `58f1e2e`): "`φ_{Ξ_ε} = εY + O_K(ε²)` uniformly. The pressure comparison at each fixed
`ε` gives `εν(Y) ≤ C_K ε²`. Let `ε` tend to zero through both signs", with the uniform first-order
limit in place of the second-order remainder.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory
open scoped Topology

/-- `|log (1 + x) - x| ≤ 2 x²` for `|x| ≤ 1/2`. -/
theorem Real.abs_log_one_add_sub_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.log (1 + x) - x| ≤ 2 * x ^ 2 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -x) (by rw [abs_neg]; linarith) 1
  simp only [Finset.range_one, Finset.sum_singleton, zero_add, pow_one, Nat.cast_zero,
    div_one, sub_neg_eq_add, abs_neg] at h
  have hden : 1 / 2 ≤ 1 - |x| := by linarith
  calc |Real.log (1 + x) - x| = |-x + Real.log (1 + x)| := by ring_nf
    _ ≤ |x| ^ 2 / (1 - |x|) := h
    _ ≤ |x| ^ 2 / (1 / 2) := by gcongr
    _ = 2 * x ^ 2 := by rw [sq_abs]; ring

/-- **The logarithm of a first-order perturbation**: if `g_t → 0` and `g_t / t → h` uniformly
as `t → 0`, `t ≠ 0`, with `h` bounded, then `log (1 + g_t) / t → h` uniformly. -/
theorem TendstoUniformly.log_one_add_div {Ω : Type*} {g : ℝ → Ω → ℝ} {h : Ω → ℝ} {B : ℝ}
    (hg : TendstoUniformly g (fun _ ↦ 0) (𝓝[≠] 0))
    (hgh : TendstoUniformly (fun t ω ↦ g t ω / t) h (𝓝[≠] 0)) (hh : ∀ ω, |h ω| ≤ B) :
    TendstoUniformly (fun t ω ↦ Real.log (1 + g t ω) / t) h (𝓝[≠] 0) := by
  rw [Metric.tendstoUniformly_iff] at hg hgh ⊢
  intro ε hε
  set c := |B| + 1 with hc
  have hcpos : 0 < c := by positivity
  set δ := min (1 / 2) (ε / (8 * c)) with hδ
  have hδpos : 0 < δ := lt_min (by norm_num) (by positivity)
  filter_upwards [hg δ hδpos, hgh (min 1 (ε / 2)) (lt_min one_pos (by positivity)),
    self_mem_nhdsWithin] with t h1 h2 ht ω
  have e1 := h1 ω
  have e2 := h2 ω
  rw [Real.dist_eq, zero_sub, abs_neg] at e1
  rw [Real.dist_eq] at e2 ⊢
  have htne : t ≠ 0 := ht
  have hgt : |g t ω / t| ≤ c := by
    have : |g t ω / t| ≤ |h ω| + |h ω - g t ω / t| := by
      calc |g t ω / t| = |h ω - (h ω - g t ω / t)| := by ring_nf
        _ ≤ |h ω| + |h ω - g t ω / t| := abs_sub _ _
    rw [hc]
    linarith [hh ω, le_abs_self B, (min_le_left _ _ : min 1 (ε / 2) ≤ 1)]
  have hlog := Real.abs_log_one_add_sub_le (e1.le.trans (min_le_left _ _))
  -- `|log (1 + g)/t - g/t| ≤ 2 |g| |g/t| < ε/2`
  have hdiff : |Real.log (1 + g t ω) / t - g t ω / t| < ε / 2 := by
    rw [← sub_div, abs_div]
    have hpos : 0 < |t| := abs_pos.2 htne
    rw [div_lt_iff₀ hpos]
    calc |Real.log (1 + g t ω) - g t ω| ≤ 2 * g t ω ^ 2 := hlog
      _ = 2 * |g t ω| * (|g t ω / t| * |t|) := by
          rw [abs_div, div_mul_cancel₀ _ hpos.ne', ← sq_abs]; ring
      _ ≤ 2 * (ε / (8 * c)) * (c * |t|) := by
          gcongr
          exact e1.le.trans (min_le_right _ _)
      _ = ε / 4 * |t| := by field_simp; ring
      _ < ε / 2 * |t| := by nlinarith [mul_pos hε hpos]
  calc |h ω - Real.log (1 + g t ω) / t|
      ≤ |h ω - g t ω / t| + |g t ω / t - Real.log (1 + g t ω) / t| := abs_sub_le _ _ _
    _ < ε / 2 + ε / 2 := by
        rw [abs_sub_comm (g t ω / t)]
        exact add_lt_add (e2.trans_le (min_le_right _ _)) hdiff
    _ = ε := by ring

/-- **The sign argument** (YM4/LP L835–837): for a probability `μ`, bounded integrable `Y` and
`φ_t` with `μ(φ_t) ≤ 0` for all small `t ≠ 0` and `φ_t / t → Y` uniformly, `μ(Y) = 0`. -/
theorem MeasureTheory.integral_eq_zero_of_integral_le_zero_of_tendstoUniformly {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ}
    (hY : Integrable Y μ) {φ : ℝ → Ω → ℝ} (hφ : ∀ᶠ t in 𝓝[≠] 0, Integrable (φ t) μ)
    (hconv : TendstoUniformly (fun t ω ↦ φ t ω / t) Y (𝓝[≠] 0))
    (hle : ∀ᶠ t in 𝓝[≠] 0, ∫ ω, φ t ω ∂μ ≤ 0) : ∫ ω, Y ω ∂μ = 0 := by
  -- the difference quotients of the integrals converge
  have hlim : Tendsto (fun t ↦ (∫ ω, φ t ω ∂μ) / t) (𝓝[≠] 0) (𝓝 (∫ ω, Y ω ∂μ)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.1 hconv (ε / 2) (by positivity), hφ] with t h1 h2
    rw [Real.dist_eq, ← integral_div, ← integral_sub (h2.div_const t) hY]
    refine (abs_integral_le_integral_abs).trans_lt ?_
    calc ∫ ω, |φ t ω / t - Y ω| ∂μ ≤ ∫ _ω, ε / 2 ∂μ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const _)
            (ae_of_all _ fun ω ↦ ?_)
          have := h1 ω
          rw [Real.dist_eq, abs_sub_comm] at this
          exact this.le
      _ = ε / 2 := by simp
      _ < ε := half_lt_self hε
  have hpos : (𝓝[>] (0 : ℝ)) ≤ 𝓝[≠] 0 := nhdsWithin_mono _ fun t ht ↦ ne_of_gt ht
  have hneg : (𝓝[<] (0 : ℝ)) ≤ 𝓝[≠] 0 := nhdsWithin_mono _ fun t ht ↦ ne_of_lt ht
  have h₁ : ∫ ω, Y ω ∂μ ≤ 0 := by
    refine le_of_tendsto (hlim.mono_left hpos) ?_
    filter_upwards [hle.filter_mono hpos, self_mem_nhdsWithin] with t ht htpos
    exact div_nonpos_of_nonpos_of_nonneg ht (le_of_lt htpos)
  have h₂ : 0 ≤ ∫ ω, Y ω ∂μ := by
    refine ge_of_tendsto (hlim.mono_left hneg) ?_
    filter_upwards [hle.filter_mono hneg, self_mem_nhdsWithin] with t ht htneg
    exact div_nonneg_of_nonpos ht (le_of_lt htneg)
  exact le_antisymm h₁ h₂
