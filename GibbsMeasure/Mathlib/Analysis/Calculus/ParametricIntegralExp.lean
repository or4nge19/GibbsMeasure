/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Exponential integrals with exponentially integrable weights

For a real random variable `X` and a real weight `G` on a measure space `(Ω, μ)`, this file
differentiates the one-parameter exponential integral `t ↦ ∫ e^{t X} G dμ` when `X` is
dominated by an envelope `S` (`|X| ≤ S`) and every exponential weight `e^{r S} G` is integrable.
Neither `X` nor `G` need be bounded, and `μ` need not be finite.

## Main statements

* `integrable_exp_mul_mul_pow_mul`: polynomial insertions `X^k` preserve the integrability of
  every `e^{r S} G`, since `|X|^k ≤ k! e^{|X|} ≤ k! e^{S}`.
* `hasDerivAt_integral_exp_mul_mul`: `d/dt ∫ e^{t X} G = ∫ e^{t X} X G`, by dominated
  differentiation on the unit ball around `t` with majorant `e^{(|t| + 2) S} |G|`.
* `iteratedDeriv_integral_exp_mul_mul`: `(d/dt)^k ∫ e^{t X} G = ∫ e^{t X} X^k G`.
* `contDiff_integral_exp_mul_mul`: the exponential integral is `C^n` for every `n : ℕ∞`.

## References

* [RRM1] *Reference response*, Proposition 3.2, `eq:external-Wick-product`, the
  parameter-integral argument of lines 1472--1517 (QED3/Submanuscripts/Reference response
  (RR1)/RRM1.tex).

## Searches

At the pin `d13f23b7`: `ProbabilityTheory.iteratedDeriv_mgf` and
`ProbabilityTheory.analyticOn_mgf` treat `G = 1` on the interior of `integrableExpSet`;
`hasDerivAt_integral_of_dominated_loc_of_deriv_le` gives one derivative from a local majorant;
`ProbabilityTheory.integrable_pow_abs_mul_exp_of_integrable_exp_mul` handles polynomial insertions
for `G = 1`. No weighted form with an envelope was found
(`grep -rn "exp (t \* X" Mathlib/Analysis Mathlib/Probability`). The carrier's
`contDiff_integral_exp_mul` (`GibbsMeasure.Mathlib.Analysis.Calculus.ParametricIntegral`)
requires bounded `X` and `G` and a finite measure.
-/

@[expose] public section

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X S G : Ω → ℝ}

/-- **Polynomial insertions** preserve integrability against every exponential weight of an
envelope `S ≥ |X|`: `|X|^k ≤ k! e^{|X|} ≤ k! e^{S}`. -/
theorem integrable_exp_mul_mul_pow_mul (hX : AEStronglyMeasurable X μ)
    (hXS : ∀ ω, |X ω| ≤ S ω)
    (hSG : ∀ r : ℝ, Integrable (fun ω ↦ Real.exp (r * S ω) * G ω) μ) (k : ℕ) (r : ℝ) :
    Integrable (fun ω ↦ Real.exp (r * S ω) * (X ω ^ k * G ω)) μ := by
  refine ((hSG (r + 1)).norm.const_mul (k.factorial : ℝ)).mono'
    (((hX.pow k).mul (hSG r).aestronglyMeasurable).congr
      (Filter.Eventually.of_forall fun ω ↦ by simp only [Pi.mul_apply, Pi.pow_apply]; ring))
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hk := Real.pow_div_factorial_le_exp _ (abs_nonneg (X ω)) k
  rw [div_le_iff₀ (by positivity)] at hk
  simp only [norm_mul, norm_pow, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (r * S ω) * (|X ω| ^ k * |G ω|)
      ≤ Real.exp (r * S ω) * ((Real.exp (S ω) * k.factorial) * |G ω|) := by
        gcongr
        exact hk.trans (by gcongr; exact hXS ω)
    _ = (k.factorial : ℝ) * (Real.exp ((r + 1) * S ω) * |G ω|) := by
      rw [add_mul, one_mul, Real.exp_add]; ring

/-- `e^{s x} ≤ e^{|s| y}` whenever `|x| ≤ y`. -/
theorem Real.exp_mul_le_exp_abs_mul {x y : ℝ} (s : ℝ) (h : |x| ≤ y) :
    Real.exp (s * x) ≤ Real.exp (|s| * y) :=
  Real.exp_le_exp.2 <| (le_abs_self _).trans <| (abs_mul s x).trans_le <|
    mul_le_mul_of_nonneg_left h (abs_nonneg s)

/-- **Differentiation of a weighted exponential integral**: if `|X| ≤ S` and every `e^{r S} G`
is integrable, then `d/dt ∫ e^{t X} G = ∫ e^{t X} X G`. -/
theorem hasDerivAt_integral_exp_mul_mul (hX : AEStronglyMeasurable X μ)
    (hXS : ∀ ω, |X ω| ≤ S ω)
    (hSG : ∀ r : ℝ, Integrable (fun ω ↦ Real.exp (r * S ω) * G ω) μ) (t : ℝ) :
    HasDerivAt (fun t ↦ ∫ ω, Real.exp (t * X ω) * G ω ∂μ)
      (∫ ω, Real.exp (t * X ω) * (X ω * G ω) ∂μ) t := by
  have hG : AEStronglyMeasurable G μ := by simpa using (hSG 0).aestronglyMeasurable
  have hexp (s : ℝ) : AEStronglyMeasurable (fun ω ↦ Real.exp (s * X ω)) μ :=
    Real.continuous_exp.comp_aestronglyMeasurable (hX.const_mul s)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s ω ↦ Real.exp (s * X ω) * G ω)
    (F' := fun s ω ↦ Real.exp (s * X ω) * (X ω * G ω))
    (bound := fun ω ↦ ‖Real.exp ((|t| + 2) * S ω) * G ω‖)
    (Metric.ball_mem_nhds t one_pos)
    (Filter.Eventually.of_forall fun s ↦ (hexp s).mul hG) ?_ ((hexp t).mul (hX.mul hG))
    (Filter.Eventually.of_forall fun ω s hs ↦ ?_) (hSG _).norm
    (Filter.Eventually.of_forall fun ω s _ ↦ ?_)).2
  · refine (hSG |t|).norm.mono' ((hexp t).mul hG) (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp only [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (Real.exp_mul_le_exp_abs_mul t (hXS ω)) (abs_nonneg _)
  · have hs' : |s| ≤ |t| + 1 := by
      have := Metric.mem_ball.1 hs
      rw [Real.dist_eq] at this
      linarith [abs_sub_abs_le_abs_sub s t]
    have hS : 0 ≤ S ω := (abs_nonneg _).trans (hXS ω)
    simp only [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (s * X ω) * (|X ω| * |G ω|)
        ≤ Real.exp ((|t| + 1) * S ω) * (Real.exp (S ω) * |G ω|) := by
          refine mul_le_mul ((Real.exp_mul_le_exp_abs_mul s (hXS ω)).trans
              (Real.exp_le_exp.2 (by gcongr)))
            (mul_le_mul_of_nonneg_right ((hXS ω).trans ?_) (abs_nonneg _))
            (by positivity) (Real.exp_pos _).le
          linarith [Real.add_one_le_exp (S ω)]
      _ = Real.exp ((|t| + 2) * S ω) * |G ω| := by
          rw [← mul_assoc, ← Real.exp_add]; ring_nf
  · simpa [mul_assoc, mul_comm, mul_left_comm] using
      ((hasDerivAt_id s).mul_const (X ω)).exp.mul_const (G ω)

/-- **Iterated derivatives of a weighted exponential integral** insert powers of `X`:
`(d/dt)^k ∫ e^{t X} G = ∫ e^{t X} X^k G`. -/
theorem iteratedDeriv_integral_exp_mul_mul (hX : AEStronglyMeasurable X μ)
    (hXS : ∀ ω, |X ω| ≤ S ω)
    (hSG : ∀ r : ℝ, Integrable (fun ω ↦ Real.exp (r * S ω) * G ω) μ) (k : ℕ) :
    iteratedDeriv k (fun t ↦ ∫ ω, Real.exp (t * X ω) * G ω ∂μ) =
      fun t ↦ ∫ ω, Real.exp (t * X ω) * (X ω ^ k * G ω) ∂μ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    rw [(hasDerivAt_integral_exp_mul_mul hX hXS
      (integrable_exp_mul_mul_pow_mul hX hXS hSG k) t).deriv]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp only [pow_succ]
    ring

/-- **A weighted exponential integral is smooth** when `|X| ≤ S` and every `e^{r S} G` is
integrable. -/
theorem contDiff_integral_exp_mul_mul (hX : AEStronglyMeasurable X μ)
    (hXS : ∀ ω, |X ω| ≤ S ω)
    (hSG : ∀ r : ℝ, Integrable (fun ω ↦ Real.exp (r * S ω) * G ω) μ) {n : ℕ∞} :
    ContDiff ℝ n (fun t ↦ ∫ ω, Real.exp (t * X ω) * G ω ∂μ) :=
  contDiff_of_differentiable_iteratedDeriv fun k _ ↦ by
    rw [iteratedDeriv_integral_exp_mul_mul hX hXS hSG k]
    exact fun t ↦ (hasDerivAt_integral_exp_mul_mul hX hXS
      (integrable_exp_mul_mul_pow_mul hX hXS hSG k) t).differentiableAt
