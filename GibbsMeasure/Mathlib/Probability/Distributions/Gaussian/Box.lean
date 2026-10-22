/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The standard Gaussian of a box

For the standard Gaussian `g` and `q > 0`:

* `ProbabilityTheory.integral_Ioi_mul_exp_neg_sq_div_two`: `∫_q^∞ x e^{-x²/2} dx = e^{-q²/2}`;
* `ProbabilityTheory.gaussianReal_Ioi_toReal_le`: Mills' bound
  `P(g > q) ≤ e^{-q²/2} / (q √(2π))`;
* `ProbabilityTheory.gaussianReal_Icc_toReal`: `P(|g| ≤ q) = 1 - 2 P(g > q)`;
* `ProbabilityTheory.pi_gaussianReal_pi_Icc`: the product Gaussian on `V` gives the box
  `{∀ i, |zᵢ| ≤ q}` the mass `P(|g| ≤ q) ^ #V`;
* `ProbabilityTheory.pi_gaussianReal_box_toReal`: for `q ≥ 1` this mass is `exp (-#V δ)` with
  `δ = -log P(|g| ≤ q)`, `0 ≤ δ ≤ 2 e^{-q²/2}`.

The last is the mass of the small-field box of one block integration: `#V = d_V ℓ³`,
`d_V ≤ 2`, gives `exp (-ℓ³ δε)` with `0 ≤ δε ≤ 4 e^{-q²/2}`.
-/

@[expose] public section

open MeasureTheory Real Set Filter Topology

namespace ProbabilityTheory

theorem hasDerivAt_neg_exp_neg_sq_div_two (x : ℝ) :
    HasDerivAt (fun x ↦ -rexp (-x ^ 2 / 2)) (x * rexp (-x ^ 2 / 2)) x := by
  have h1 : HasDerivAt (fun x : ℝ ↦ -x ^ 2 / 2) (-x) x := by
    have h := ((hasDerivAt_pow 2 x).div_const 2).neg
    convert h using 1
    · funext y
      simp [neg_div]
    · simp
  convert h1.exp.neg using 1
  ring

theorem tendsto_neg_exp_neg_sq_div_two :
    Tendsto (fun x : ℝ ↦ -rexp (-x ^ 2 / 2)) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ ↦ -x ^ 2 / 2) atTop atBot := by
    have := tendsto_neg_atTop_atBot.comp
      ((tendsto_pow_atTop (α := ℝ) two_ne_zero).atTop_div_const (r := 2) two_pos)
    refine this.congr fun x ↦ ?_
    simp [neg_div]
  simpa using (Real.tendsto_exp_atBot.comp h).neg

/-- `∫_q^∞ x e^{-x²/2} dx = e^{-q²/2}` for `q ≥ 0`. -/
theorem integral_Ioi_mul_exp_neg_sq_div_two {q : ℝ} (hq : 0 ≤ q) :
    ∫ x in Ioi q, x * rexp (-x ^ 2 / 2) = rexp (-q ^ 2 / 2) := by
  have h := integral_Ioi_of_hasDerivAt_of_nonneg
    (hasDerivAt_neg_exp_neg_sq_div_two q).continuousAt.continuousWithinAt
    (fun x _ ↦ hasDerivAt_neg_exp_neg_sq_div_two x)
    (fun _ hx ↦ mul_nonneg (hq.trans (le_of_lt hx)) (exp_pos _).le)
    tendsto_neg_exp_neg_sq_div_two
  rw [h]
  ring

theorem integrableOn_Ioi_mul_exp_neg_sq_div_two {q : ℝ} (hq : 0 ≤ q) :
    IntegrableOn (fun x ↦ x * rexp (-x ^ 2 / 2)) (Ioi q) :=
  integrableOn_Ioi_deriv_of_nonneg
    (hasDerivAt_neg_exp_neg_sq_div_two q).continuousAt.continuousWithinAt
    (fun x _ ↦ hasDerivAt_neg_exp_neg_sq_div_two x)
    (fun _ hx ↦ mul_nonneg (hq.trans (le_of_lt hx)) (exp_pos _).le)
    tendsto_neg_exp_neg_sq_div_two

/-- **The Gaussian tail** (Mills' bound): `P(g > q) ≤ e^{-q²/2} / (q √(2π))` for `q > 0`. -/
theorem gaussianReal_Ioi_toReal_le {q : ℝ} (hq : 0 < q) :
    (gaussianReal 0 1 (Ioi q)).toReal ≤ (√(2 * π))⁻¹ * rexp (-q ^ 2 / 2) / q := by
  rw [gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi fun x _ ↦
      gaussianPDFReal_nonneg _ _ _)]
  have hpdf : ∀ x, gaussianPDFReal 0 1 x = (√(2 * π))⁻¹ * rexp (-x ^ 2 / 2) := fun x ↦ by
    simp [gaussianPDFReal]
  have hc : (0 : ℝ) ≤ (√(2 * π))⁻¹ := by positivity
  have hle : ∀ x ∈ Ioi q, gaussianPDFReal 0 1 x ≤
      (√(2 * π))⁻¹ / q * (x * rexp (-x ^ 2 / 2)) := fun x hx ↦ by
    have hx' : q ≤ x := le_of_lt hx
    rw [hpdf, div_mul_eq_mul_div, le_div_iff₀ hq]
    have he := exp_pos (-x ^ 2 / 2)
    nlinarith [mul_le_mul_of_nonneg_left hx' (mul_nonneg hc he.le)]
  calc ∫ x in Ioi q, gaussianPDFReal 0 1 x
      ≤ ∫ x in Ioi q, (√(2 * π))⁻¹ / q * (x * rexp (-x ^ 2 / 2)) :=
        setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn
          ((integrableOn_Ioi_mul_exp_neg_sq_div_two hq.le).const_mul _) measurableSet_Ioi hle
    _ = (√(2 * π))⁻¹ * rexp (-q ^ 2 / 2) / q := by
        rw [integral_const_mul, integral_Ioi_mul_exp_neg_sq_div_two hq.le]
        ring

/-- `P(g < -q) = P(g > q)`. -/
theorem gaussianReal_Iio_neg (q : ℝ) : gaussianReal 0 1 (Iio (-q)) = gaussianReal 0 1 (Ioi q) := by
  have h := gaussianReal_map_neg (μ := 0) (v := 1)
  rw [neg_zero] at h
  rw [← h, Measure.map_apply measurable_neg measurableSet_Ioi]
  congr 1
  ext x
  simp

/-- `P(|g| ≤ q) = 1 - 2 P(g > q)`. -/
theorem gaussianReal_Icc_toReal {q : ℝ} (hq : 0 ≤ q) :
    (gaussianReal 0 1 (Icc (-q) q)).toReal = 1 - 2 * (gaussianReal 0 1 (Ioi q)).toReal := by
  have hc : (Icc (-q) q)ᶜ = Iio (-q) ∪ Ioi q := by
    ext x
    simp only [mem_compl_iff, mem_Icc, mem_union, mem_Iio, mem_Ioi, not_and_or, not_le]
  have hd : Disjoint (Iio (-q)) (Ioi q) := Set.disjoint_left.2 fun x h1 h2 ↦ by
    simp only [mem_Iio, mem_Ioi] at h1 h2
    linarith
  have h1 := prob_compl_eq_one_sub (μ := gaussianReal 0 1) (measurableSet_Icc (a := -q) (b := q))
  rw [hc, measure_union hd measurableSet_Ioi, gaussianReal_Iio_neg] at h1
  have hfin : gaussianReal 0 1 (Ioi q) ≠ ⊤ := measure_ne_top _ _
  have h2 : (gaussianReal 0 1 (Icc (-q) q)) = 1 - 2 * gaussianReal 0 1 (Ioi q) := by
    rw [two_mul, h1, ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]
  rw [h2, ENNReal.toReal_sub_of_le, ENNReal.toReal_mul]
  · simp
  · rw [two_mul, h1]
    exact tsub_le_self
  · exact ENNReal.one_ne_top

/-- **The standard Gaussian of a box**: `P(∀ i, |gᵢ| ≤ q) = P(|g| ≤ q) ^ #V`. -/
theorem pi_gaussianReal_pi_Icc {V : Type*} [Fintype V] (q : ℝ) :
    Measure.pi (fun _ : V ↦ gaussianReal 0 1) (Set.univ.pi fun _ ↦ Icc (-q) q) =
      gaussianReal 0 1 (Icc (-q) q) ^ Fintype.card V := by
  rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ]

/-- **The mass of the Gaussian box** (the small-field box of a block integration): for `q ≥ 1`
the standard Gaussian on `V` gives `{∀ i, |zᵢ| ≤ q}` the mass `exp (-#V δ)`, with
`δ = -log P(|g| ≤ q)` and `0 ≤ δ ≤ 2 e^{-q²/2}`. -/
theorem pi_gaussianReal_box_toReal {V : Type*} [Fintype V] {q : ℝ} (hq : 1 ≤ q) :
    (Measure.pi (fun _ : V ↦ gaussianReal 0 1) (Set.univ.pi fun _ ↦ Icc (-q) q)).toReal =
      rexp (-(Fintype.card V * -log (gaussianReal 0 1 (Icc (-q) q)).toReal)) ∧
    0 ≤ -log (gaussianReal 0 1 (Icc (-q) q)).toReal ∧
    -log (gaussianReal 0 1 (Icc (-q) q)).toReal ≤ 2 * rexp (-q ^ 2 / 2) := by
  set τ := (gaussianReal 0 1 (Ioi q)).toReal
  set p := (gaussianReal 0 1 (Icc (-q) q)).toReal
  have hq0 : 0 < q := by linarith
  have hp : p = 1 - 2 * τ := gaussianReal_Icc_toReal hq0.le
  have hτ0 : 0 ≤ τ := ENNReal.toReal_nonneg
  have hτ := gaussianReal_Ioi_toReal_le hq0
  have hpi : (5 / 2 : ℝ) ≤ √(2 * π) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    nlinarith [Real.pi_gt_d2]
  have hc : (√(2 * π))⁻¹ ≤ 2 / 5 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    linarith
  have he : rexp (-q ^ 2 / 2) ≤ rexp (-1 / 2) := exp_le_exp.2 (by nlinarith)
  have he' : rexp (-1 / 2) ≤ 5 / 8 := by
    have h := quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    have h2 : rexp (-1 / 2) * rexp (1 / 2) = 1 := by rw [← exp_add]; norm_num
    nlinarith [exp_pos (-1 / 2)]
  have hE : 0 < rexp (-q ^ 2 / 2) := exp_pos _
  have hτ' : τ ≤ 2 / 5 * rexp (-q ^ 2 / 2) := by
    refine hτ.trans ?_
    rw [div_le_iff₀ hq0]
    nlinarith [mul_le_mul_of_nonneg_right hc hE.le]
  have ht : 2 * τ ≤ 1 / 2 := by nlinarith
  have hp0 : 0 < p := by linarith
  have hp1 : p ≤ 1 := by linarith
  have hlog : -log p ≤ 2 * (2 * τ) := by
    have h := one_sub_inv_le_log_of_pos hp0
    have : p⁻¹ - 1 ≤ 2 * (2 * τ) := by
      rw [inv_eq_one_div, div_sub_one hp0.ne', div_le_iff₀ hp0]
      nlinarith
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [pi_gaussianReal_pi_Icc, ENNReal.toReal_pow]
    change p ^ Fintype.card V = _
    rw [mul_neg, neg_neg, Real.exp_nat_mul, Real.exp_log hp0]
  · linarith [log_nonpos hp0.le hp1]
  · linarith

end ProbabilityTheory
