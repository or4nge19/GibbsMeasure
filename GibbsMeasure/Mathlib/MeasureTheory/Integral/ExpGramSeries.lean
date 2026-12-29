/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The exponential of a Gram kernel, term by term

For real features `s j : X → ℝ`, `j` in a finite type, with `|s j| ≤ 1`, the kernel
`e^{β ∑ⱼ sⱼ(x) sⱼ(y)}` expands into the power series of its Gram form,

  `∫∫ conj (p x) e^{β ∑ⱼ sⱼ(x) sⱼ(y)} p(y) = ∑_m β^m/m! ∑_{α : Fin m → J} |∫ s^α p|²`,

`s^α = ∏ᵢ s_{α i}` (`MeasureTheory.hasSum_integral_conj_mul_exp_gram`), for every bounded
measurable `p` on a finite measure space. For `β ≥ 0` every term is nonnegative, and for `β > 0`
the form vanishes only if `∫ s^α p = 0` for every monomial `s^α`
(`MeasureTheory.integral_monomial_mul_eq_zero_of_integral_conj_mul_exp_gram_eq_zero`).
-/

@[expose] public section

noncomputable section

open Filter Real
open scoped ComplexConjugate Nat

namespace MeasureTheory

/-- A monomial in features bounded by `1` is bounded by `1`. -/
theorem abs_prod_le_one_of_abs_le_one {X J : Type*} {s : J → X → ℝ} (hs1 : ∀ j x, |s j x| ≤ 1)
    {m : ℕ} (α : Fin m → J) (x : X) : |∏ i, s (α i) x| ≤ 1 := by
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ hs1 _ _

/-- The Gram form of features bounded by `1` is bounded by the number of features. -/
theorem abs_sum_mul_le_card {X J : Type*} [Fintype J] {s : J → X → ℝ}
    (hs1 : ∀ j x, |s j x| ≤ 1) (x y : X) : |∑ j, s j x * s j y| ≤ Fintype.card J := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j, |s j x * s j y| ≤ ∑ _j : J, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul]
        exact (mul_le_mul (hs1 j x) (hs1 j y) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    _ = Fintype.card J := by simp

variable {X J : Type*} [MeasurableSpace X] [Fintype J] {ν : Measure X} [IsFiniteMeasure ν]
  {s : J → X → ℝ}

/-- **The power series of an exponential Gram kernel**: for real features `|s j| ≤ 1` and a
bounded measurable `p`, `∫∫ conj (p x) e^{β ∑ⱼ sⱼ(x) sⱼ(y)} p(y)` is the sum over `m` of
`β^m/m! ∑_{α : Fin m → J} |∫ s^α p|²`. -/
theorem hasSum_integral_conj_mul_exp_gram (hs : ∀ j, Measurable (s j))
    (hs1 : ∀ j x, |s j x| ≤ 1) (β : ℝ) {p : X → ℂ} (hp : Measurable p) {C : ℝ}
    (hC : ∀ x, ‖p x‖ ≤ C) :
    HasSum (fun m : ℕ ↦ (((β ^ m / m ! : ℝ) * ∑ α : Fin m → J,
        ‖∫ x, ((∏ i, s (α i) x : ℝ) : ℂ) * p x ∂ν‖ ^ 2 : ℝ) : ℂ))
      (∫ z, conj (p z.1) * (Real.exp (β * ∑ j, s j z.1 * s j z.2) : ℂ) * p z.2 ∂ν.prod ν) := by
  set g : X × X → ℝ := fun z ↦ ∑ j, s j z.1 * s j z.2 with hg
  have hgm : Measurable g := Finset.measurable_sum _ fun j _ ↦
    ((hs j).comp measurable_fst).mul ((hs j).comp measurable_snd)
  have hgC : ∀ z, |g z| ≤ Fintype.card J := fun z ↦ abs_sum_mul_le_card hs1 z.1 z.2
  have hpc : Measurable fun x ↦ conj (p x) := Complex.continuous_conj.measurable.comp hp
  -- the terms of the series
  set T : ℕ → X × X → ℂ := fun m z ↦
    conj (p z.1) * p z.2 * (((β * g z) ^ m / m ! : ℝ) : ℂ) with hT
  have hTm : ∀ m, Measurable (T m) := fun m ↦
    ((hpc.comp measurable_fst).mul (hp.comp measurable_snd)).mul
      (Complex.measurable_ofReal.comp (((measurable_const.mul hgm).pow_const m).div_const _))
  set b : ℕ → ℝ := fun m ↦ C * C * ((|β| * Fintype.card J) ^ m / m !) with hb
  have hTC : ∀ m z, ‖T m z‖ ≤ b m := by
    intro m z
    have hC1 : 0 ≤ C := (norm_nonneg _).trans (hC z.1)
    have h1 : ‖conj (p z.1) * p z.2‖ ≤ C * C := by
      rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul (hC _) (hC _) (norm_nonneg _) hC1
    have h2 : ‖(((β * g z) ^ m / m ! : ℝ) : ℂ)‖ ≤ (|β| * Fintype.card J) ^ m / m ! := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast, abs_mul]
      gcongr
      exact hgC z
    rw [norm_mul]
    exact mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg hC1 hC1)
  have hTint : ∀ m, Integrable (T m) (ν.prod ν) := fun m ↦
    (integrable_const (b m)).mono' (hTm m).aestronglyMeasurable
      (Eventually.of_forall (hTC m))
  have hTsum : Summable fun m ↦ ∫ z, ‖T m z‖ ∂ν.prod ν := by
    refine Summable.of_nonneg_of_le (fun m ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun m ↦ ?_) ((Real.summable_pow_div_factorial (|β| * Fintype.card J)).mul_left
        (C * C * (ν.prod ν).real Set.univ))
    calc ∫ z, ‖T m z‖ ∂ν.prod ν ≤ ∫ _z, b m ∂ν.prod ν :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (integrable_const _) (Eventually.of_forall (hTC m))
      _ = C * C * (ν.prod ν).real Set.univ * ((|β| * Fintype.card J) ^ m / m !) := by
          rw [integral_const, smul_eq_mul, hb]
          ring
  have hHas := hasSum_integral_of_summable_integral_norm hTint hTsum
  -- the pointwise sum is the integrand
  have hpt : (fun z ↦ ∑' m, T m z) =
      fun z ↦ conj (p z.1) * (Real.exp (β * ∑ j, s j z.1 * s j z.2) : ℂ) * p z.2 := by
    funext z
    have he : Real.exp (β * g z) = ∑' m, (β * g z) ^ m / m ! := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    simp only [hT]
    rw [tsum_mul_left, ← Complex.ofReal_tsum, ← he]
    ring
  rw [hpt] at hHas
  convert hHas using 1
  funext m
  -- each term
  have hexp : ∀ z, T m z = ((β ^ m / m ! : ℝ) : ℂ) * ∑ α : Fin m → J,
      (((∏ i, s (α i) z.1 : ℝ) : ℂ) * conj (p z.1)) * (((∏ i, s (α i) z.2 : ℝ) : ℂ) * p z.2) := by
    intro z
    have h1 : ((β * g z) ^ m / m ! : ℝ) = β ^ m / m ! * ∑ α : Fin m → J,
        (∏ i, s (α i) z.1) * ∏ i, s (α i) z.2 := by
      rw [mul_pow, hg, Fintype.sum_pow]
      simp only [Finset.prod_mul_distrib]
      ring
    simp only [hT]
    rw [h1, Complex.ofReal_mul, Complex.ofReal_sum]
    simp only [Finset.mul_sum, Complex.ofReal_mul]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    ring
  have hint : ∀ α : Fin m → J, Integrable (fun z : X × X ↦
      (((∏ i, s (α i) z.1 : ℝ) : ℂ) * conj (p z.1)) * (((∏ i, s (α i) z.2 : ℝ) : ℂ) * p z.2))
      (ν.prod ν) := fun α ↦ by
    have hsm : Measurable fun x ↦ ((∏ i, s (α i) x : ℝ) : ℂ) :=
      Complex.measurable_ofReal.comp (Finset.measurable_prod _ fun i _ ↦ hs (α i))
    refine Integrable.of_bound ((((hsm.comp measurable_fst).mul (hpc.comp measurable_fst)).mul
      ((hsm.comp measurable_snd).mul (hp.comp measurable_snd))).aestronglyMeasurable) (C * C)
      (Eventually.of_forall fun z ↦ ?_)
    have hC1 : 0 ≤ C := (norm_nonneg _).trans (hC z.1)
    have ha : ∀ x, ‖((∏ i, s (α i) x : ℝ) : ℂ)‖ ≤ 1 := fun x ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_prod_le_one_of_abs_le_one hs1 α x
    rw [norm_mul, norm_mul, norm_mul, RCLike.norm_conj]
    calc ‖((∏ i, s (α i) z.1 : ℝ) : ℂ)‖ * ‖p z.1‖ * (‖((∏ i, s (α i) z.2 : ℝ) : ℂ)‖ * ‖p z.2‖)
        ≤ (1 * C) * (1 * C) := by
          gcongr
          · exact ha _
          · exact hC _
          · exact ha _
          · exact hC _
      _ = C * C := by ring
  rw [integral_congr_ae (Eventually.of_forall hexp), integral_const_mul,
    integral_finsetSum _ fun α _ ↦ hint α]
  have hα : ∀ α : Fin m → J, ∫ z, (((∏ i, s (α i) z.1 : ℝ) : ℂ) * conj (p z.1)) *
      (((∏ i, s (α i) z.2 : ℝ) : ℂ) * p z.2) ∂ν.prod ν =
      ((‖∫ x, ((∏ i, s (α i) x : ℝ) : ℂ) * p x ∂ν‖ ^ 2 : ℝ) : ℂ) := fun α ↦ by
    have hpm := integral_prod_mul (μ := ν) (ν := ν)
      (fun x ↦ ((∏ i, s (α i) x : ℝ) : ℂ) * conj (p x)) (fun x ↦ ((∏ i, s (α i) x : ℝ) : ℂ) * p x)
    have hc : ∫ x, ((∏ i, s (α i) x : ℝ) : ℂ) * conj (p x) ∂ν =
        conj (∫ x, ((∏ i, s (α i) x : ℝ) : ℂ) * p x ∂ν) := by
      rw [← integral_conj]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp only [map_mul, Complex.conj_ofReal]
    rw [hpm, hc, Complex.conj_mul']
    push_cast
    ring
  simp only [hα]
  push_cast
  ring

/-- **A vanishing exponential Gram form annihilates every monomial** (`β > 0`): if
`∫∫ conj (p x) e^{β ∑ⱼ sⱼ(x) sⱼ(y)} p(y) = 0`, then `∫ s^α p = 0` for every `α : Fin m → J`. -/
theorem integral_monomial_mul_eq_zero_of_integral_conj_mul_exp_gram_eq_zero
    (hs : ∀ j, Measurable (s j)) (hs1 : ∀ j x, |s j x| ≤ 1) {β : ℝ} (hβ : 0 < β) {p : X → ℂ}
    (hp : Measurable p) {C : ℝ} (hC : ∀ x, ‖p x‖ ≤ C)
    (h0 : ∫ z, conj (p z.1) * (Real.exp (β * ∑ j, s j z.1 * s j z.2) : ℂ) * p z.2 ∂ν.prod ν = 0)
    {m : ℕ} (α : Fin m → J) : ∫ x, ((∏ i, s (α i) x : ℝ) : ℂ) * p x ∂ν = 0 := by
  have h := Complex.reCLM.hasSum (hasSum_integral_conj_mul_exp_gram (ν := ν) hs hs1 β hp hC)
  rw [h0, map_zero] at h
  simp only [Complex.reCLM_apply, Complex.ofReal_re] at h
  have hk := congrFun ((hasSum_zero_iff_of_nonneg fun k ↦ by positivity).1 h) m
  have hpos : 0 < β ^ m / m ! := by positivity
  have hsum := (mul_eq_zero.1 hk).resolve_left hpos.ne'
  have hα := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ by positivity)).1 hsum α
    (Finset.mem_univ _)
  exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hα)

end MeasureTheory
