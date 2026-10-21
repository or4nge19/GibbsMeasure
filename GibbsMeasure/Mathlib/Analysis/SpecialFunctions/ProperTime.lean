/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.SpecialFunctions.FrullaniIntegral
public import Mathlib.MeasureTheory.Integral.ExpDecay
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Proper-time representation of logarithms and determinants

* `Real.integral_Ioi_inv_mul_exp_neg_sub`: **Frullani's integral for exponentials**,
  `∫₀^∞ s⁻¹ (e^{-a s} - e^{-b s}) ds = log b - log a` for `a, b > 0`, from Mathlib's
  `Frullani.integral_Ioi_eq` with the integrability `Real.integrableOn_inv_mul_exp_neg_sub`.
* `Matrix.PosDef.log_det_sub_log_det`: **the proper-time representation of a ratio of
  determinants**: for positive definite real `A`, `B` of the same size,
  `log det B - log det A = ∫₀^∞ s⁻¹ (Tr e^{-s A} - Tr e^{-s B}) ds`, with the heat trace
  `Matrix.IsHermitian.heatTrace` `∑ᵢ e^{-s λᵢ}` (`Matrix.PosDef.log_det_eq_sum`).
* `Real.abs_intervalIntegral_add_mul_log_le`: **a heat integral with tail `-a/σ` grows like
  `a log T`**: if `h` is bounded by `C₀` on `[0, 1]` and `|h σ + a / σ| ≤ C₁ σ^{-3/2}` on
  `[1, T]`, then `|∫₀^T h + a log T| ≤ C₀ + 2 C₁`.

These turn the logarithm of a determinant with infrared regulator into a heat integral, and the
large-time coefficient of the heat trace into the coefficient of the logarithm; this is how the
lattice one-loop constant `c₀` arises ([CA] Theorem 10.6, (one-loop-drift-3)–(4)).

Searched: Mathlib at the pin (`Frullani.integral_Ioi_eq` is the general Frullani theorem, used
here; no proper-time formula for determinants), open Mathlib PRs ("Frullani": none).
-/

@[expose] public section

open MeasureTheory Real Set Filter

open scoped Topology Interval

namespace Real

/-- For `x > 0`, `|x⁻¹ (e^{-a x} - e^{-b x})| ≤ |b - a| e^{-min(a, b) x}`. -/
theorem abs_inv_mul_exp_neg_sub_le {a b x : ℝ} (hx : 0 < x) :
    |x⁻¹ * (exp (-(a * x)) - exp (-(b * x)))| ≤ |b - a| * exp (-(min a b * x)) := by
  have key (p q : ℝ) (hpq : p ≤ q) :
      |exp (-(p * x)) - exp (-(q * x))| ≤ (q - p) * x * exp (-(p * x)) := by
    have h₁ : exp (-(q * x)) ≤ exp (-(p * x)) := exp_le_exp.2 (by nlinarith)
    rw [abs_of_nonneg (by linarith)]
    have h₂ : exp (-(q * x)) = exp (-(p * x)) * exp (-((q - p) * x)) := by
      rw [← exp_add]; ring_nf
    have h₃ : 1 - (q - p) * x ≤ exp (-((q - p) * x)) := by
      linarith [add_one_le_exp (-((q - p) * x))]
    rw [h₂]
    nlinarith [exp_pos (-(p * x))]
  rw [abs_mul, abs_inv, abs_of_pos hx]
  rcases le_total a b with hab | hab
  · have hk := key a b hab
    rw [min_eq_left hab, abs_of_nonneg (sub_nonneg.2 hab)]
    calc x⁻¹ * |exp (-(a * x)) - exp (-(b * x))| ≤ x⁻¹ * ((b - a) * x * exp (-(a * x))) := by
          gcongr
      _ = (b - a) * exp (-(a * x)) := by field_simp
  · have hk := key b a hab
    rw [min_eq_right hab, abs_sub_comm (exp (-(a * x))), abs_sub_comm b a,
      abs_of_nonneg (sub_nonneg.2 hab)]
    calc x⁻¹ * |exp (-(b * x)) - exp (-(a * x))| ≤ x⁻¹ * ((a - b) * x * exp (-(b * x))) := by
          gcongr
      _ = (a - b) * exp (-(b * x)) := by field_simp

theorem integrableOn_inv_mul_exp_neg_sub {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun x : ℝ ↦ x⁻¹ * (exp (-(a * x)) - exp (-(b * x)))) (Ioi 0) := by
  have hc : 0 < min a b := lt_min ha hb
  refine ((exp_neg_integrableOn_Ioi 0 hc).const_mul |b - a|).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (fun x hx ↦ ?_) measurableSet_Ioi
    exact ((continuousAt_inv₀ (ne_of_gt hx)).mul (by fun_prop)).continuousWithinAt
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_
    rw [Real.norm_eq_abs, neg_mul]
    exact abs_inv_mul_exp_neg_sub_le hx

/-- **Frullani's integral for exponentials**, the proper-time representation of a logarithm:
`∫₀^∞ s⁻¹ (e^{-a s} - e^{-b s}) ds = log b - log a` for `a, b > 0`. -/
theorem integral_Ioi_inv_mul_exp_neg_sub {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ s in Ioi (0 : ℝ), s⁻¹ * (exp (-(a * s)) - exp (-(b * s))) = log b - log a := by
  have hcont : Continuous fun x : ℝ ↦ exp (-x) := by fun_prop
  have h := Frullani.integral_Ioi_eq (f := fun x : ℝ ↦ exp (-x)) (L := 1) (R := 0)
    (hcont.locallyIntegrable.locallyIntegrableOn _) ha hb
    (by simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds)
    tendsto_exp_neg_atTop_nhds_zero
    (by simpa only [smul_eq_mul] using integrableOn_inv_mul_exp_neg_sub ha hb)
  simp only [smul_eq_mul, sub_zero, mul_one] at h
  rw [h, log_div hb.ne' ha.ne']

/-- **A heat integral with tail `-a/σ` grows like `a log T`.** If `h` is interval integrable on
`[0, T]`, `T ≥ 1`, bounded by `C₀` on `[0, 1]`, and `|h σ + a / σ| ≤ C₁ σ^{-3/2}` on `[1, T]`, then
`|∫₀^T h + a log T| ≤ C₀ + 2 C₁`. -/
theorem abs_intervalIntegral_add_mul_log_le {h : ℝ → ℝ} {a C₀ C₁ T : ℝ} (hT : 1 ≤ T)
    (hint : IntervalIntegrable h volume 0 T) (h₀ : ∀ σ ∈ Icc (0 : ℝ) 1, |h σ| ≤ C₀)
    (h₁ : ∀ σ ∈ Icc (1 : ℝ) T, |h σ + a / σ| ≤ C₁ * σ ^ (-(3 / 2 : ℝ))) :
    |(∫ σ in (0 : ℝ)..T, h σ) + a * log T| ≤ C₀ + 2 * C₁ := by
  have hC₁ : 0 ≤ C₁ := by
    have := h₁ 1 ⟨le_rfl, hT⟩
    rw [one_rpow, mul_one] at this
    exact (abs_nonneg _).trans this
  have hT₀ : (0 : ℝ) ≤ T := by linarith
  have hsub₀ : [[(0 : ℝ), 1]] ⊆ [[(0 : ℝ), T]] := by
    rw [uIcc_of_le zero_le_one, uIcc_of_le hT₀]
    exact Icc_subset_Icc le_rfl hT
  have hsub₁ : [[(1 : ℝ), T]] ⊆ [[(0 : ℝ), T]] := by
    rw [uIcc_of_le hT, uIcc_of_le hT₀]
    exact Icc_subset_Icc zero_le_one le_rfl
  have hint₀ : IntervalIntegrable h volume 0 1 := hint.mono_set hsub₀
  have hint₁ : IntervalIntegrable h volume 1 T := hint.mono_set hsub₁
  have h0 : (0 : ℝ) ∉ [[1, T]] := by
    rw [uIcc_of_le hT]; exact fun h ↦ by linarith [h.1]
  have hinv : IntervalIntegrable (fun σ : ℝ ↦ a / σ) volume 1 T := by
    refine (ContinuousOn.intervalIntegrable ?_)
    exact continuousOn_const.div continuousOn_id fun σ hσ ↦ fun h ↦ h0 (h ▸ hσ)
  have hsplit : ∫ σ in (0 : ℝ)..T, h σ = (∫ σ in (0 : ℝ)..1, h σ) + ∫ σ in (1 : ℝ)..T, h σ :=
    (intervalIntegral.integral_add_adjacent_intervals hint₀ hint₁).symm
  have hlog : ∫ σ in (1 : ℝ)..T, a / σ = a * log T := by
    simp_rw [div_eq_mul_inv]
    rw [intervalIntegral.integral_const_mul, integral_inv h0, div_one]
  have htail : ∫ σ in (1 : ℝ)..T, h σ =
      (∫ σ in (1 : ℝ)..T, (h σ + a / σ)) - a * log T := by
    rw [intervalIntegral.integral_add hint₁ hinv, hlog]; ring
  have hb₀ : |∫ σ in (0 : ℝ)..1, h σ| ≤ C₀ := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := C₀)
      (f := h) fun σ hσ ↦ by
        rw [uIoc_of_le zero_le_one] at hσ
        rw [Real.norm_eq_abs]; exact h₀ σ ⟨hσ.1.le, hσ.2⟩
    simpa using this
  have hb₁ : |∫ σ in (1 : ℝ)..T, (h σ + a / σ)| ≤ 2 * C₁ := by
    have hrpow : IntervalIntegrable (fun σ : ℝ ↦ C₁ * σ ^ (-(3 / 2 : ℝ))) volume 1 T := by
      refine (ContinuousOn.intervalIntegrable ?_)
      exact continuousOn_const.mul (continuousOn_id.rpow_const fun σ hσ ↦
        Or.inl fun h ↦ h0 (h ▸ hσ))
    have hle := intervalIntegral.norm_integral_le_of_norm_le hT
      (ae_of_all _ fun σ hσ ↦ by rw [Real.norm_eq_abs]; exact h₁ σ ⟨hσ.1.le, hσ.2⟩) hrpow
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inr ⟨by norm_num, h0⟩)] at hle
    have hT' : 0 < T ^ (-(3 / 2 : ℝ) + 1) := rpow_pos_of_pos (by linarith) _
    rw [one_rpow] at hle
    calc |∫ σ in (1 : ℝ)..T, (h σ + a / σ)| ≤ C₁ * ((T ^ (-(3 / 2 : ℝ) + 1) - 1) /
          (-(3 / 2 : ℝ) + 1)) := hle
      _ = 2 * C₁ * (1 - T ^ (-(3 / 2 : ℝ) + 1)) := by ring
      _ ≤ 2 * C₁ := by nlinarith
  rw [hsplit, htail]
  calc |(∫ σ in (0 : ℝ)..1, h σ) + ((∫ σ in (1 : ℝ)..T, (h σ + a / σ)) - a * log T) +
        a * log T| = |(∫ σ in (0 : ℝ)..1, h σ) + ∫ σ in (1 : ℝ)..T, (h σ + a / σ)| := by
        congr 1; ring
    _ ≤ |∫ σ in (0 : ℝ)..1, h σ| + |∫ σ in (1 : ℝ)..T, (h σ + a / σ)| := abs_add_le _ _
    _ ≤ C₀ + 2 * C₁ := add_le_add hb₀ hb₁

end Real

/-! ### Determinants -/

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℝ}

/-- **The heat trace** `∑ᵢ e^{-s λᵢ}` of a symmetric matrix, `λᵢ` its eigenvalues. -/
noncomputable def IsHermitian.heatTrace (hA : A.IsHermitian) (s : ℝ) : ℝ :=
  ∑ i, exp (-(hA.eigenvalues i * s))

/-- The determinant of a positive definite matrix is the product of its eigenvalues, so its
logarithm is the sum of their logarithms. -/
theorem PosDef.log_det_eq_sum (hA : A.PosDef) :
    log A.det = ∑ i, log (hA.isHermitian.eigenvalues i) := by
  rw [hA.isHermitian.det_eq_prod_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [log_prod fun i _ ↦ (hA.eigenvalues_pos i).ne']

/-- **The proper-time representation of a ratio of determinants**: for positive definite `A`,
`B` of the same size, `log det B - log det A = ∫₀^∞ s⁻¹ (Tr e^{-s A} - Tr e^{-s B}) ds`. -/
theorem PosDef.log_det_sub_log_det (hA : A.PosDef) (hB : B.PosDef) :
    log B.det - log A.det =
      ∫ s in Ioi (0 : ℝ), s⁻¹ * (hA.isHermitian.heatTrace s - hB.isHermitian.heatTrace s) := by
  have hint (i : n) : Integrable (fun s : ℝ ↦ s⁻¹ * (exp (-(hA.isHermitian.eigenvalues i * s)) -
      exp (-(hB.isHermitian.eigenvalues i * s)))) (volume.restrict (Ioi 0)) :=
    Real.integrableOn_inv_mul_exp_neg_sub (hA.eigenvalues_pos i) (hB.eigenvalues_pos i)
  have heq : (fun s : ℝ ↦ s⁻¹ * (hA.isHermitian.heatTrace s - hB.isHermitian.heatTrace s)) =
      fun s ↦ ∑ i, s⁻¹ * (exp (-(hA.isHermitian.eigenvalues i * s)) -
        exp (-(hB.isHermitian.eigenvalues i * s))) := by
    funext s
    simp only [IsHermitian.heatTrace, ← Finset.sum_sub_distrib, Finset.mul_sum]
  rw [heq, integral_finsetSum _ fun i _ ↦ hint i, hA.log_det_eq_sum, hB.log_det_eq_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.integral_Ioi_inv_mul_exp_neg_sub (hA.eigenvalues_pos i) (hB.eigenvalues_pos i)]

end Matrix
