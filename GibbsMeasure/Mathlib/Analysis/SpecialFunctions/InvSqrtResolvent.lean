/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The inverse square root as a resolvent integral

For `λ > 0`, `F x = 2 λ^{-1/2} arctan √(x / λ)` is a primitive of `x^{-1/2} (x + λ)⁻¹` on
`(0, ∞)` (`Real.hasDerivAt_two_mul_inv_sqrt_mul_arctan_sqrt_div`). Hence

* `∫₀^γ x^{-1/2} (x + λ)⁻¹ dx = 2 λ^{-1/2} arctan √(γ / λ)`
  (`Real.integral_inv_sqrt_mul_inv_add`);
* `∫₀^∞ x^{-1/2} (x + λ)⁻¹ dx = π λ^{-1/2}` (`Real.integral_Ioi_inv_sqrt_mul_inv_add`), the
  resolvent representation `λ^{-1/2} = π⁻¹ ∫₀^∞ x^{-1/2} (x + λ)⁻¹ dx`;
* for `λ < γ` the tail `∫_γ^∞` is the series `∑ₙ (-1)ⁿ (n + 1/2)⁻¹ γ^{-n-1/2} λⁿ`
  (`Real.hasSum_inv_sqrt_tail`, the Gregory series of `arctan √(λ/γ)`), so that

  `λ^{-1/2} = π⁻¹ (∫₀^γ x^{-1/2} (x + λ)⁻¹ dx + ∑ₙ (-1)ⁿ (n + 1/2)⁻¹ γ^{-n-1/2} λⁿ)`

  (`Real.inv_sqrt_eq_integral_add_tsum`). This is Bałaban's split resolvent formula
  (CMP116 (2.7)) in one variable. As printed in (2.7) the factor `π⁻¹` stands before the integral
  only; it multiplies the series as well.

Searched (pin `d13f23b7`): `Real.hasSum_arctan`, `Real.arctan_inv_of_pos`,
`integral_Ioi_of_hasDerivAt_of_nonneg`; GibbsMeasure `Mathlib/Analysis/SpecialFunctions/
ImproperIntegrals.lean` (homogeneity of `∫₀^∞ w^s/(κ + w)`, value not computed). No value of
`∫₀^∞ x^{-1/2}/(x + λ)`.
-/

@[expose] public section

open Set Filter Topology

namespace Real

variable {l γ : ℝ}

/-- `F x = 2 λ^{-1/2} arctan √(x / λ)` has derivative `x^{-1/2} (x + λ)⁻¹` at `x > 0`. -/
theorem hasDerivAt_two_mul_inv_sqrt_mul_arctan_sqrt_div (hl : 0 < l) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x ↦ 2 * (√l)⁻¹ * arctan (√(x / l))) ((√x)⁻¹ * (x + l)⁻¹) x := by
  have hxl : 0 < x / l := div_pos hx hl
  have h := (((hasDerivAt_sqrt hxl.ne').comp x ((hasDerivAt_id x).div_const l)).arctan).const_mul
    (2 * (√l)⁻¹)
  simp only [Function.comp_def, id] at h
  convert h using 1
  have hsl : 0 < √l := sqrt_pos.2 hl
  have hsx : 0 < √x := sqrt_pos.2 hx
  rw [sq_sqrt hxl.le, sqrt_div hx.le]
  field_simp
  ring

theorem continuous_two_mul_inv_sqrt_mul_arctan_sqrt_div (l : ℝ) :
    Continuous fun x ↦ 2 * (√l)⁻¹ * arctan (√(x / l)) :=
  continuous_const.mul (continuous_arctan.comp (continuous_sqrt.comp (continuous_id.div_const l)))

theorem intervalIntegrable_inv_sqrt_mul_inv_add (hl : 0 < l) (hγ : 0 ≤ γ) :
    IntervalIntegrable (fun x ↦ (√x)⁻¹ * (x + l)⁻¹) MeasureTheory.volume 0 γ := by
  have hc : ContinuousOn (fun x : ℝ ↦ (x + l)⁻¹) (uIcc 0 γ) := fun x hx ↦ by
    rw [uIcc_of_le hγ] at hx
    exact ((continuous_id.add continuous_const).continuousAt.inv₀
      (ne_of_gt (by change 0 < x + l; linarith [hx.1]))).continuousWithinAt
  refine ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := γ) (r := -(1 / 2))
    (by norm_num)).mul_continuousOn hc).congr ?_
  intro x hx
  rw [uIoc_of_le hγ] at hx
  simp only
  rw [rpow_neg hx.1.le, ← sqrt_eq_rpow]

theorem intervalIntegrable_inv_sqrt (hγ : 0 ≤ γ) :
    IntervalIntegrable (fun x ↦ (√x)⁻¹) MeasureTheory.volume 0 γ := by
  refine (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := γ) (r := -(1 / 2))
    (by norm_num)).congr fun x hx ↦ ?_
  rw [uIoc_of_le hγ] at hx
  rw [rpow_neg hx.1.le, ← sqrt_eq_rpow]

/-- `∫₀^γ x^{-1/2} dx = 2 √γ`. -/
theorem integral_inv_sqrt (hγ : 0 ≤ γ) : ∫ x in (0)..γ, (√x)⁻¹ = 2 * √γ := by
  have hd : ∀ x ∈ Ioo 0 γ, HasDerivWithinAt (fun x ↦ 2 * √x) (√x)⁻¹ (Ioi x) x := fun x hx ↦ by
    have h := ((hasDerivAt_sqrt hx.1.ne').const_mul 2).hasDerivWithinAt (s := Ioi x)
    convert h using 1
    have : 0 < √x := sqrt_pos.2 hx.1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hγ
    (continuous_sqrt.const_mul 2).continuousOn hd (intervalIntegrable_inv_sqrt hγ)]
  simp

/-- `x^{-1/2} (x + λ)⁻¹` is integrable on `(0, ∞)`. -/
theorem integrableOn_Ioi_inv_sqrt_mul_inv_add (hl : 0 < l) :
    MeasureTheory.IntegrableOn (fun x ↦ (√x)⁻¹ * (x + l)⁻¹) (Ioi 0) :=
  MeasureTheory.integrableOn_Ioi_deriv_of_nonneg
    (continuous_two_mul_inv_sqrt_mul_arctan_sqrt_div l).continuousWithinAt
    (fun x hx ↦ hasDerivAt_two_mul_inv_sqrt_mul_arctan_sqrt_div hl hx)
    (fun x hx ↦ mul_nonneg (inv_nonneg.2 (sqrt_nonneg x)) (inv_nonneg.2 (by linarith [hx.out])))
    (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds |>.comp
      (tendsto_sqrt_atTop.comp (tendsto_id.atTop_div_const hl)) |>.const_mul _)

/-- `∫₀^γ x^{-1/2} (x + λ)⁻¹ dx = 2 λ^{-1/2} arctan √(γ / λ)`. -/
theorem integral_inv_sqrt_mul_inv_add (hl : 0 < l) (hγ : 0 ≤ γ) :
    ∫ x in (0)..γ, (√x)⁻¹ * (x + l)⁻¹ = 2 * (√l)⁻¹ * arctan (√(γ / l)) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hγ
    (continuous_two_mul_inv_sqrt_mul_arctan_sqrt_div l).continuousOn
    (fun x hx ↦ (hasDerivAt_two_mul_inv_sqrt_mul_arctan_sqrt_div hl hx.1).hasDerivWithinAt)
    (intervalIntegrable_inv_sqrt_mul_inv_add hl hγ)]
  simp

/-- **The resolvent integral of the inverse square root**:
`∫₀^∞ x^{-1/2} (x + λ)⁻¹ dx = π λ^{-1/2}`, i.e. `λ^{-1/2} = π⁻¹ ∫₀^∞ x^{-1/2} (x + λ)⁻¹ dx`. -/
theorem integral_Ioi_inv_sqrt_mul_inv_add (hl : 0 < l) :
    ∫ x in Ioi 0, (√x)⁻¹ * (x + l)⁻¹ = π * (√l)⁻¹ := by
  have hlim : Tendsto (fun x ↦ 2 * (√l)⁻¹ * arctan (√(x / l))) atTop (𝓝 (2 * (√l)⁻¹ * (π / 2))) :=
    tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds |>.comp
      (tendsto_sqrt_atTop.comp (tendsto_id.atTop_div_const hl)) |>.const_mul _
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg
    (continuous_two_mul_inv_sqrt_mul_arctan_sqrt_div l).continuousWithinAt
    (fun x hx ↦ hasDerivAt_two_mul_inv_sqrt_mul_arctan_sqrt_div hl hx)
    (fun x hx ↦ mul_nonneg (inv_nonneg.2 (sqrt_nonneg x)) (inv_nonneg.2 (by linarith [hx.out])))
    hlim]
  simp only [zero_div, sqrt_zero, arctan_zero, mul_zero, sub_zero]
  ring

/-- **The tail of the resolvent integral as a power series** (CMP116 (2.7)): for `0 < λ < γ`,
`∑ₙ (-1)ⁿ (n + 1/2)⁻¹ γ^{-n-1/2} λⁿ = 2 λ^{-1/2} arctan √(λ / γ)`. -/
theorem hasSum_inv_sqrt_tail (hl : 0 < l) (hlγ : l < γ) :
    HasSum (fun n : ℕ ↦ (-1) ^ n / (n + 1 / 2) * ((√γ)⁻¹ * (γ ^ n)⁻¹) * l ^ n)
      (2 * (√l)⁻¹ * arctan (√(l / γ))) := by
  have hγ : 0 < γ := hl.trans hlγ
  have hlγ' : 0 < l / γ := div_pos hl hγ
  have hx : ‖√(l / γ)‖ < 1 := by
    rw [norm_of_nonneg (sqrt_nonneg _), sqrt_lt' one_pos, one_pow]
    exact (div_lt_one hγ).2 hlγ
  convert (hasSum_arctan hx).mul_left (2 * (√l)⁻¹) using 1
  funext n
  have hsl : 0 < √l := sqrt_pos.2 hl
  have hsγ : 0 < √γ := sqrt_pos.2 hγ
  rw [pow_succ, pow_mul, sq_sqrt hlγ'.le, sqrt_div hl.le, div_pow]
  field_simp
  push_cast
  ring

/-- **Bałaban's split resolvent formula** (CMP116 (2.7), one variable): for `0 < λ < γ`,
`λ^{-1/2} = π⁻¹ (∫₀^γ x^{-1/2} (x + λ)⁻¹ dx + ∑ₙ (-1)ⁿ (n + 1/2)⁻¹ γ^{-n-1/2} λⁿ)`. -/
theorem inv_sqrt_eq_integral_add_tsum (hl : 0 < l) (hlγ : l < γ) :
    (√l)⁻¹ = π⁻¹ * ((∫ x in (0)..γ, (√x)⁻¹ * (x + l)⁻¹) +
      ∑' n : ℕ, (-1) ^ n / (n + 1 / 2) * ((√γ)⁻¹ * (γ ^ n)⁻¹) * l ^ n) := by
  have hγ : 0 < γ := hl.trans hlγ
  rw [integral_inv_sqrt_mul_inv_add hl hγ.le, (hasSum_inv_sqrt_tail hl hlγ).tsum_eq, ← mul_add,
    show √(l / γ) = (√(γ / l))⁻¹ by rw [← sqrt_inv, inv_div],
    arctan_inv_of_pos (sqrt_pos.2 (div_pos hγ hl))]
  field_simp [pi_ne_zero]
  ring

end Real
