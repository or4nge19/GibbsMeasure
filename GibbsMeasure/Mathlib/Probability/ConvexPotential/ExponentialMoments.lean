/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Calculus.TiltedIntegral
public import GibbsMeasure.Mathlib.MeasureTheory.Integral.Lebesgue.PrekopaLeindler
public import Mathlib.Probability.Moments.Variance

/-!
# Exponential moments and the variance

* `integral_exp_tilted_mul_le_sq`: the Prékopa–Leindler inequality at the midpoint, for the
  exponential moments under a tilted Haar measure on a convex set.
* `variance_le_integral_of_integral_exp_le`: if the product of the exponential moments of a bounded
  function `g` at `ε` and `-ε` is, for small `ε`, at most the square of the mean of
  `exp (ε ^ 2 / 2 * H)`, the variance of `g` is at most the mean of `H`.
-/

public section

open Filter MeasureTheory
open scoped Topology

namespace ProbabilityTheory

section Midpoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (ν : Measure E) [ν.IsAddHaarMeasure] {K : Set E}

/-- The Prékopa–Leindler inequality for exponentials on a convex set, at the midpoint. -/
theorem setIntegral_exp_mul_le_sq (hK : Convex ℝ K) (hKm : MeasurableSet K) {φ ψ χ : E → ℝ}
    (hφ : Measurable φ) (hψ : Measurable ψ) (hχ : Measurable χ)
    (hφi : IntegrableOn (fun x ↦ Real.exp (φ x)) K ν)
    (hψi : IntegrableOn (fun x ↦ Real.exp (ψ x)) K ν)
    (hχi : IntegrableOn (fun x ↦ Real.exp (χ x)) K ν)
    (h : ∀ z k, z + k ∈ K → z - k ∈ K → φ (z + k) + ψ (z - k) ≤ 2 * χ z) :
    (∫ x in K, Real.exp (φ x) ∂ν) * ∫ x in K, Real.exp (ψ x) ∂ν ≤
      (∫ x in K, Real.exp (χ x) ∂ν) ^ 2 := by
  have hI {u : E → ℝ} (hu : IntegrableOn (fun x ↦ Real.exp (u x)) K ν) :
      ∫⁻ x, K.indicator (fun x ↦ ENNReal.ofReal (Real.exp (u x))) x ∂ν =
        ENNReal.ofReal (∫ x in K, Real.exp (u x) ∂ν) := by
    rw [lintegral_indicator hKm,
      ofReal_integral_eq_lintegral_ofReal hu (ae_of_all _ fun x ↦ (Real.exp_pos _).le)]
  have hm {u : E → ℝ} (hu : Measurable u) :
      Measurable (K.indicator fun x ↦ ENNReal.ofReal (Real.exp (u x))) :=
    hu.exp.ennreal_ofReal.indicator hKm
  have h₀ (u : E → ℝ) : 0 ≤ ∫ x in K, Real.exp (u x) ∂ν :=
    integral_nonneg fun x ↦ (Real.exp_pos _).le
  have hhalf : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  have key := lintegral_rpow_mul_lintegral_rpow_le ν (a := 1 / 2) (by norm_num) (by norm_num)
    (hm hφ) (hm hψ) (hm hχ) fun x y ↦ ?_
  · rw [hI hφi, hI hψi, hI hχi, hhalf, ENNReal.ofReal_rpow_of_nonneg (h₀ φ) (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (h₀ ψ) (by norm_num), ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
      ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ENNReal.ofReal_le_ofReal_iff (h₀ χ)] at key
    have hsq := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) key 2
    rwa [mul_pow, Real.sq_sqrt (h₀ φ), Real.sq_sqrt (h₀ ψ)] at hsq
  · rw [hhalf]
    by_cases hx : x ∈ K
    swap
    · rw [Set.indicator_of_notMem hx, ENNReal.zero_rpow_of_pos (by norm_num), zero_mul]
      exact zero_le
    by_cases hy : y ∈ K
    swap
    · rw [Set.indicator_of_notMem hy, ENNReal.zero_rpow_of_pos (by norm_num), mul_zero]
      exact zero_le
    have hz : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ K :=
      hK hx hy (by norm_num) (by norm_num) (by norm_num)
    have hxy := h ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) ((1 / 2 : ℝ) • x - (1 / 2 : ℝ) • y)
    rw [show (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y + ((1 / 2 : ℝ) • x - (1 / 2 : ℝ) • y) = x by module,
      show (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y - ((1 / 2 : ℝ) • x - (1 / 2 : ℝ) • y) = y by module]
      at hxy
    rw [Set.indicator_of_mem hx, Set.indicator_of_mem hy, Set.indicator_of_mem hz,
      ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
      ← Real.exp_mul, ← Real.exp_mul, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith [hxy hx hy]))

/-- The exponential moments of `φ` and `-φ` under the measure on a convex set `K` with the density
`exp (-W)`: their product is at most the square of the exponential moment of `χ` if this holds for
the exponents at the ends and at the midpoint of every segment in `K`. -/
theorem integral_exp_tilted_mul_le_sq (hK : Convex ℝ K) (hKm : MeasurableSet K) {W φ χ : E → ℝ}
    (hW : Measurable W) (hφ : Measurable φ) (hχ : Measurable χ)
    (h₁ : IntegrableOn (fun x ↦ Real.exp (φ x - W x)) K ν)
    (h₂ : IntegrableOn (fun x ↦ Real.exp (-φ x - W x)) K ν)
    (h₃ : IntegrableOn (fun x ↦ Real.exp (χ x - W x)) K ν)
    (h : ∀ z k, z + k ∈ K → z - k ∈ K →
      φ (z + k) - W (z + k) + (-φ (z - k) - W (z - k)) ≤ 2 * (χ z - W z)) :
    (∫ x, Real.exp (φ x) ∂(ν.restrict K).tilted fun x ↦ -W x) *
        ∫ x, Real.exp (-φ x) ∂(ν.restrict K).tilted (fun x ↦ -W x) ≤
      (∫ x, Real.exp (χ x) ∂(ν.restrict K).tilted fun x ↦ -W x) ^ 2 := by
  have hmean (u : E → ℝ) : ∫ x, Real.exp (u x) ∂(ν.restrict K).tilted (fun x ↦ -W x) =
      (∫ x in K, Real.exp (u x - W x) ∂ν) / ∫ x in K, Real.exp (-W x) ∂ν := by
    rw [integral_tilted_eq_div]
    simp only [← Real.exp_add, ← sub_eq_add_neg]
  rw [hmean, hmean, hmean, div_mul_div_comm, div_pow, ← sq]
  exact div_le_div_of_nonneg_right (setIntegral_exp_mul_le_sq ν hK hKm (hφ.sub hW)
    (hφ.neg.sub hW) (hχ.sub hW) h₁ h₂ h₃ h) (sq_nonneg _)

end Midpoint

/-- If the product of the exponential moments of `g` at `ε` and `-ε` is, for small `ε`, at most the
square of the mean of `exp (ε ^ 2 / 2 * H)`, the variance of `g` is at most the mean of `H`. -/
theorem variance_le_integral_of_integral_exp_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {g H : Ω → ℝ} (hg : AEStronglyMeasurable g μ)
    (hH : AEStronglyMeasurable H μ) {C : ℝ} (hgC : ∀ᵐ x ∂μ, |g x| ≤ C) (hHC : ∀ᵐ x ∂μ, |H x| ≤ C)
    (h : ∀ᶠ ε : ℝ in 𝓝[>] 0, (∫ x, Real.exp (ε * g x) ∂μ) * ∫ x, Real.exp (-(ε * g x)) ∂μ ≤
      (∫ x, Real.exp (ε ^ 2 / 2 * H x) ∂μ) ^ 2) :
    Var[g; μ] ≤ ∫ x, H x ∂μ := by
  have hC : 0 ≤ C := (hgC.exists).elim fun x hx ↦ (abs_nonneg _).trans hx
  have hg₂ : MemLp g 2 μ := .of_bound hg C hgC
  have hgi : Integrable g μ := hg₂.integrable one_le_two
  have hHi : Integrable H μ := .of_bound hH C hHC
  have habs {u : Ω → ℝ} (s : ℝ) {x : Ω} (hx : |u x| ≤ C) : |s * u x| ≤ |s| * C := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hx (abs_nonneg s)
  have hexp {u : Ω → ℝ} (hu : AEStronglyMeasurable u μ) (huC : ∀ᵐ x ∂μ, |u x| ≤ C) (s : ℝ) :
      Integrable (fun x ↦ Real.exp (s * u x)) μ :=
    .of_bound (Real.continuous_exp.comp_aestronglyMeasurable (hu.const_mul s))
      (Real.exp (|s| * C)) (huC.mono fun x hx ↦ by
        rw [Real.norm_eq_abs, Real.abs_exp]
        exact Real.exp_le_exp.mpr ((le_abs_self _).trans (habs s hx)))
  have hexp₃ (t : ℝ) (ht : |t| ≤ 1) : 1 + t + t ^ 2 / 2 - |t| ^ 3 ≤ Real.exp t := by
    have h₁ := (abs_le.mp (Real.exp_bound ht (n := 3) (by norm_num))).1
    have h₂ := pow_nonneg (abs_nonneg t) 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at h₁
    linarith
  -- the exponential moments of `g` from below, up to the third order
  have hlow (s : ℝ) (hs : |s| * C ≤ 1) : 1 - (|s| * C) ^ 3 + s * (∫ x, g x ∂μ) +
      s ^ 2 / 2 * (∫ x, g x ^ 2 ∂μ) ≤ ∫ x, Real.exp (s * g x) ∂μ := by
    have hi : Integrable (fun x ↦ 1 - (|s| * C) ^ 3 + s * g x) μ :=
      (integrable_const _).add (hgi.const_mul s)
    have hi' : Integrable (fun x ↦ s ^ 2 / 2 * g x ^ 2) μ := hg₂.integrable_sq.const_mul _
    have e : ∫ x, (1 - (|s| * C) ^ 3 + s * g x + s ^ 2 / 2 * g x ^ 2) ∂μ =
        1 - (|s| * C) ^ 3 + s * (∫ x, g x ∂μ) + s ^ 2 / 2 * (∫ x, g x ^ 2 ∂μ) := by
      rw [integral_add hi hi', integral_add (integrable_const _) (hgi.const_mul s),
        integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]
    rw [← e]
    refine integral_mono_ae (hi.add hi') (hexp hg hgC s) (hgC.mono fun x hx ↦ ?_)
    have h₁ := habs s hx
    have h₂ := hexp₃ _ (h₁.trans hs)
    have h₃ := pow_le_pow_left₀ (abs_nonneg _) h₁ 3
    change 1 - (|s| * C) ^ 3 + s * g x + s ^ 2 / 2 * g x ^ 2 ≤ Real.exp (s * g x)
    linarith
  -- the exponential moment of `H` from above
  have hup (s : ℝ) (hs₀ : 0 ≤ s) (hs : s * C ≤ 1) :
      ∫ x, Real.exp (s * H x) ∂μ ≤ 1 + (s * C) ^ 2 + s * (∫ x, H x ∂μ) := by
    have hi : Integrable (fun x ↦ 1 + (s * C) ^ 2 + s * H x) μ :=
      (integrable_const _).add (hHi.const_mul s)
    have e : ∫ x, (1 + (s * C) ^ 2 + s * H x) ∂μ = 1 + (s * C) ^ 2 + s * (∫ x, H x ∂μ) := by
      rw [integral_add (integrable_const _) (hHi.const_mul s), integral_const_mul, integral_const,
        probReal_univ, one_smul]
    rw [← e]
    refine integral_mono_ae (hexp hH hHC s) hi (hHC.mono fun x hx ↦ ?_)
    have h₁ := habs s hx
    rw [abs_of_nonneg hs₀] at h₁
    have h₂ := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (h₁.trans hs))).2
    have h₃ : (s * H x) ^ 2 ≤ (s * C) ^ 2 := sq_le_sq' (abs_le.mp h₁).1 (abs_le.mp h₁).2
    change Real.exp (s * H x) ≤ 1 + (s * C) ^ 2 + s * H x
    linarith
  have ha : |∫ x, g x ∂μ| ≤ C := by
    simpa using norm_integral_le_of_norm_le_const (μ := μ) (f := g) (C := C) hgC
  have hb : 0 ≤ ∫ x, g x ^ 2 ∂μ := integral_nonneg fun x ↦ sq_nonneg _
  rw [variance_eq_sub hg₂]
  change ∫ x, g x ^ 2 ∂μ - (∫ x, g x ∂μ) ^ 2 ≤ ∫ x, H x ∂μ
  generalize ∫ x, g x ∂μ = a at hlow ha ⊢
  generalize ∫ x, g x ^ 2 ∂μ = b at hlow hb ⊢
  generalize ∫ x, H x ∂μ = c at hup ⊢
  -- the terms of second order
  have hcont : Continuous fun ε : ℝ ↦ c + (2 * C ^ 3 * ε + ε ^ 2 * C ^ 2 / 2 +
      ε ^ 2 * (c / 2 + ε ^ 2 * C ^ 2 / 4) ^ 2) := by fun_prop
  suffices key : b - a ^ 2 ≤ c + (2 * C ^ 3 * 0 + 0 ^ 2 * C ^ 2 / 2 +
      0 ^ 2 * (c / 2 + 0 ^ 2 * C ^ 2 / 4) ^ 2) by linarith
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1 / (2 * (C + 1)) :=
    nhdsWithin_le_nhds (gt_mem_nhds (by positivity))
  refine ge_of_tendsto ((hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))) ?_
  filter_upwards [h, self_mem_nhdsWithin, hsmall] with ε hε hε₀ hε₁
  have hε₀ : 0 < ε := hε₀
  have hεC : ε * C ≤ 1 / 2 := by
    rw [lt_div_iff₀ (by positivity)] at hε₁
    linarith
  have hε₂ : ε ≤ 1 / 2 := by
    rw [lt_div_iff₀ (by positivity)] at hε₁
    linarith [mul_nonneg hε₀.le hC]
  have hεC₀ : 0 ≤ ε * C := mul_nonneg hε₀.le hC
  have h₁ := hlow ε (by rw [abs_of_pos hε₀]; linarith)
  have h₂ := hlow (-ε) (by rw [abs_neg, abs_of_pos hε₀]; linarith)
  have h₃ := hup (ε ^ 2 / 2) (by positivity)
    (by linarith [mul_le_mul hεC hε₂ hε₀.le (by norm_num : (0 : ℝ) ≤ 1 / 2)])
  simp only [abs_neg, abs_of_pos hε₀, neg_mul, neg_sq] at h₁ h₂
  have hεa := abs_le.mp ((abs_mul ε a).trans_le (mul_le_mul_of_nonneg_left ha (abs_nonneg ε)))
  rw [abs_of_pos hε₀] at hεa
  have h₄ : (ε * C) ^ 3 ≤ 1 / 2 := (pow_le_pow_left₀ hεC₀ hεC 3).trans (by norm_num)
  have h₅ : 0 ≤ ε ^ 2 / 2 * b := by positivity
  have h₆ : 0 ≤ ∫ x, Real.exp (ε ^ 2 / 2 * H x) ∂μ :=
    integral_nonneg fun x ↦ (Real.exp_pos _).le
  have h₇ := (mul_le_mul h₁ h₂ (by linarith [hεa.2]) ((by linarith [hεa.1] : (0 : ℝ) ≤
    1 - (ε * C) ^ 3 + ε * a + ε ^ 2 / 2 * b).trans h₁)).trans (hε.trans (pow_le_pow_left₀ h₆ h₃ 2))
  refine le_of_mul_le_mul_left ?_ (pow_pos hε₀ 2)
  linarith [sq_nonneg (ε ^ 2 / 2 * b - (ε * C) ^ 3)]

end ProbabilityTheory
