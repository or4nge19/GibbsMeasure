/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Hölder's inequality for a pointwise product bound

If `f ^ n ≤ g₀ ⋯ g_{n-1}` pointwise, then `(∫⁻ f)^n ≤ ∫⁻ g₀ ⋯ ∫⁻ g_{n-1}`
(`ENNReal.lintegral_pow_le_prod_lintegral`): Hölder's inequality with `n` equal exponents
(`ENNReal.lintegral_prod_norm_pow_le`) applied to `f ≤ ∏ⱼ gⱼ^{1/n}`.

The real `L²` triangle inequalities for functions with integrable squares and product:
Cauchy–Schwarz `(∫ a b)² ≤ ∫ a² ∫ b²` (`MeasureTheory.sq_integral_mul_le`, from the discriminant),
`√∫(a+b)² ≤ √∫a² + √∫b²` (`MeasureTheory.sqrt_integral_add_sq_le`) and the reverse triangle
inequality `|√∫a² - √∫b²| ≤ √∫(a-b)²` (`MeasureTheory.abs_sqrt_integral_sq_sub_le`), with its
counting-measure case `|√∑A² - √∑B²| ≤ √∑D²` for `|A - B| ≤ D` (`Real.abs_sqrt_sum_sq_sub_le`).
They are the `Lp ℝ 2` inequalities without passing to `Lp` (Mathlib's
`integral_mul_le_Lp_mul_Lq_of_nonneg` is for nonnegative `MemLp` functions).

This is the form in which a family of trace inequalities, one for each value of a parameter, is
integrated over the parameter: in a transfer-operator representation with a Bloch parameter `ξ`,
`|Tr(∏ⱼ Uⱼ(ξ) Xⱼ(ξ) Xⱼ(ξ)⋆)|^n ≤ ∏ⱼ Tr((Xⱼ(ξ) Xⱼ(ξ)⋆)^n)` for each `ξ` integrates to the same
inequality for the `ξ`-integrated traces.

## References

* [TP] *Terminal measure and pressure for lattice QED in three dimensions* (paper host, `TPM1`),
  Section "Gaussian domination in the zero-flux sector", proof of
  Proposition (interacting-zero-flux-domination): "Hölder in `ξ`".
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace ENNReal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- **Hölder's inequality for a pointwise product bound**: if `f ^ n ≤ ∏ⱼ gⱼ` almost everywhere,
`n ≠ 0`, then `(∫⁻ f)^n ≤ ∏ⱼ ∫⁻ gⱼ`. -/
theorem lintegral_pow_le_prod_lintegral {n : ℕ} (hn : n ≠ 0) {f : α → ℝ≥0∞}
    {g : Fin n → α → ℝ≥0∞} (hg : ∀ j, AEMeasurable (g j) μ)
    (hfg : ∀ᵐ a ∂μ, f a ^ n ≤ ∏ j, g j a) :
    (∫⁻ a, f a ∂μ) ^ n ≤ ∏ j, ∫⁻ a, g j a ∂μ := by
  have h1 : ∀ᵐ a ∂μ, f a ≤ ∏ j, g j a ^ (n⁻¹ : ℝ) := by
    filter_upwards [hfg] with a ha
    rw [prod_rpow_of_nonneg (by positivity), ← pow_rpow_inv_natCast hn (f a)]
    exact rpow_le_rpow ha (by positivity)
  have h2 := lintegral_prod_norm_pow_le (μ := μ) Finset.univ (fun j _ ↦ hg j)
    (p := fun _ ↦ (n⁻¹ : ℝ)) (by simp [hn]) fun _ _ ↦ by positivity
  calc (∫⁻ a, f a ∂μ) ^ n ≤ (∫⁻ a, ∏ j, g j a ^ (n⁻¹ : ℝ) ∂μ) ^ n :=
        pow_le_pow_left' (lintegral_mono_ae h1) n
    _ ≤ (∏ j, (∫⁻ a, g j a ∂μ) ^ (n⁻¹ : ℝ)) ^ n := pow_le_pow_left' h2 n
    _ = ∏ j, ∫⁻ a, g j a ∂μ := by
        rw [← Finset.prod_pow]
        simp only [rpow_inv_natCast_pow hn]

end ENNReal

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- **Cauchy–Schwarz for real integrals**, from the discriminant: `(∫ a b)² ≤ ∫ a² ∫ b²`, for
every `a`, `b` with `a²`, `b²`, `a b` integrable (no measurability of `a`, `b` themselves). -/
theorem sq_integral_mul_le {a b : α → ℝ} (ha : Integrable (fun x ↦ a x ^ 2) μ)
    (hb : Integrable (fun x ↦ b x ^ 2) μ) (hab : Integrable (fun x ↦ a x * b x) μ) :
    (∫ x, a x * b x ∂μ) ^ 2 ≤ (∫ x, a x ^ 2 ∂μ) * ∫ x, b x ^ 2 ∂μ := by
  have h : ∀ t : ℝ, 0 ≤ (∫ x, b x ^ 2 ∂μ) * (t * t) + 2 * (∫ x, a x * b x ∂μ) * t +
      ∫ x, a x ^ 2 ∂μ := fun t ↦ by
    have hq : ∫ x, (a x + t * b x) ^ 2 ∂μ = (∫ x, b x ^ 2 ∂μ) * (t * t) +
        2 * (∫ x, a x * b x ∂μ) * t + ∫ x, a x ^ 2 ∂μ := by
      have e : (fun x ↦ (a x + t * b x) ^ 2) = fun x ↦ a x ^ 2 + (2 * t * (a x * b x) +
          t ^ 2 * b x ^ 2) := by
        funext x; ring
      have h2 : Integrable (fun x ↦ 2 * t * (a x * b x) + t ^ 2 * b x ^ 2) μ :=
        (hab.const_mul _).add (hb.const_mul _)
      rw [e, integral_add ha h2, integral_add (hab.const_mul _) (hb.const_mul _),
        integral_const_mul, integral_const_mul]
      ring
    rw [← hq]
    exact integral_nonneg fun x ↦ sq_nonneg _
  have hd := discrim_le_zero h
  rw [discrim] at hd
  nlinarith

/-- **The triangle inequality in `L²`**: `√∫(a+b)² ≤ √∫a² + √∫b²`. -/
theorem sqrt_integral_add_sq_le {a b : α → ℝ} (ha : Integrable (fun x ↦ a x ^ 2) μ)
    (hb : Integrable (fun x ↦ b x ^ 2) μ) (hab : Integrable (fun x ↦ a x * b x) μ) :
    √(∫ x, (a x + b x) ^ 2 ∂μ) ≤ √(∫ x, a x ^ 2 ∂μ) + √(∫ x, b x ^ 2 ∂μ) := by
  have hA : 0 ≤ ∫ x, a x ^ 2 ∂μ := integral_nonneg fun x ↦ sq_nonneg _
  have hB : 0 ≤ ∫ x, b x ^ 2 ∂μ := integral_nonneg fun x ↦ sq_nonneg _
  have hcs := sq_integral_mul_le ha hb hab
  have hmul : ∫ x, a x * b x ∂μ ≤ √(∫ x, a x ^ 2 ∂μ) * √(∫ x, b x ^ 2 ∂μ) := by
    rw [← Real.sqrt_mul hA]
    exact Real.le_sqrt_of_sq_le hcs
  have e : ∫ x, (a x + b x) ^ 2 ∂μ =
      (∫ x, a x ^ 2 ∂μ) + 2 * (∫ x, a x * b x ∂μ) + ∫ x, b x ^ 2 ∂μ := by
    have e' : (fun x ↦ (a x + b x) ^ 2) = fun x ↦ a x ^ 2 + (2 * (a x * b x) + b x ^ 2) := by
      funext x; ring
    have h2 : Integrable (fun x ↦ 2 * (a x * b x) + b x ^ 2) μ := (hab.const_mul _).add hb
    rw [e', integral_add ha h2, integral_add (hab.const_mul _) hb, integral_const_mul]
    ring
  rw [e, Real.sqrt_le_left (by positivity)]
  nlinarith [Real.sq_sqrt hA, Real.sq_sqrt hB]

/-- **The reverse triangle inequality in `L²`**: `|√∫a² - √∫b²| ≤ √∫(a-b)²`. -/
theorem abs_sqrt_integral_sq_sub_le {a b : α → ℝ} (ha : Integrable (fun x ↦ a x ^ 2) μ)
    (hb : Integrable (fun x ↦ b x ^ 2) μ) (hab : Integrable (fun x ↦ a x * b x) μ) :
    |√(∫ x, a x ^ 2 ∂μ) - √(∫ x, b x ^ 2 ∂μ)| ≤ √(∫ x, (a x - b x) ^ 2 ∂μ) := by
  have hd : Integrable (fun x ↦ (a x - b x) ^ 2) μ := by
    have e : (fun x ↦ (a x - b x) ^ 2) = fun x ↦ a x ^ 2 - 2 * (a x * b x) + b x ^ 2 := by
      funext x; ring
    rw [e]
    exact (ha.sub (hab.const_mul _)).add hb
  have hdb : Integrable (fun x ↦ (a x - b x) * b x) μ := by
    have e : (fun x ↦ (a x - b x) * b x) = fun x ↦ a x * b x - b x ^ 2 := by funext x; ring
    rw [e]; exact hab.sub hb
  have hda : Integrable (fun x ↦ (b x - a x) * a x) μ := by
    have e : (fun x ↦ (b x - a x) * a x) = fun x ↦ a x * b x - a x ^ 2 := by funext x; ring
    rw [e]; exact hab.sub ha
  have hd' : Integrable (fun x ↦ (b x - a x) ^ 2) μ := by
    have e : (fun x ↦ (b x - a x) ^ 2) = fun x ↦ (a x - b x) ^ 2 := by funext x; ring
    rw [e]; exact hd
  have h₁ := sqrt_integral_add_sq_le hd hb hdb
  have h₂ := sqrt_integral_add_sq_le hd' ha hda
  simp only [sub_add_cancel] at h₁ h₂
  have e : ∫ x, (b x - a x) ^ 2 ∂μ = ∫ x, (a x - b x) ^ 2 ∂μ := by
    congr 1; funext x; ring
  rw [e] at h₂
  rw [abs_le]
  constructor <;> linarith

end MeasureTheory

/-- **The reverse triangle inequality for finite sums of squares**: if `|A i - B i| ≤ D i`, then
`|√∑ A² - √∑ B²| ≤ √∑ D²`. -/
theorem Real.abs_sqrt_sum_sq_sub_le {ι : Type*} [Fintype ι] (A B D : ι → ℝ)
    (h : ∀ i, |A i - B i| ≤ D i) :
    |√(∑ i, A i ^ 2) - √(∑ i, B i ^ 2)| ≤ √(∑ i, D i ^ 2) := by
  let _ : MeasurableSpace ι := ⊤
  have hc : ∀ f : ι → ℝ, ∫ i, f i ∂Measure.count = ∑ i, f i := fun f ↦ by
    rw [integral_fintype .of_finite]
    simp
  have h' := MeasureTheory.abs_sqrt_integral_sq_sub_le (μ := Measure.count) (a := A) (b := B)
    .of_finite .of_finite .of_finite
  rw [hc, hc, hc] at h'
  refine h'.trans (Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_))
  rw [← sq_abs (A i - B i)]
  exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
