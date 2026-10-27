/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.PSeries.LatticeExp
public import GibbsMeasure.Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Scaled `p`-series on a shifted lattice

Write `I_q = ∫ (1 + |t|)^{-q} dt`, finite for `q > 1`.

* `tsum_one_add_abs_add_mul_rpow_le`: for `q > 1`, `r > 0` and `y : ℝ`,
  `∑_{j ∈ ℤ} (1 + |y + r j|)^{-q} ≤ 2 + I_q / r`, by the integral comparison
  `MeasureTheory.tsum_add_mul_intCast_le_lintegral` for a radially decreasing function.
* `one_add_norm_rpow_le_prod`: `(1 + ‖x‖)^{-p} ≤ ∏_μ (1 + |x_μ|)^{-p/|ι|}` for `x : ι → ℝ`,
  `‖x‖` the sup norm: split the exponent evenly over the coordinates.
* `tsum_one_add_norm_rpow_le`: for `p > |ι|`, the sum of `(1 + ‖x‖)^{-p}` over the shifted lattice
  `x ∈ y 𝟙 + r ℤ^ι` is at most `(2 + I_{p/|ι|} / r)^{|ι|}`, by factoring
  (`tsum_pi_prod_le_pow`).
* `pow_mul_tsum_one_add_norm_rpow_le`: the Riemann sum `r^{|ι|} ∑ (1 + ‖x‖)^{-p}` of mesh `r`
  is at most `(2 r + I_{p/|ι|})^{|ι|}`, so it is bounded uniformly in `0 < r ≤ r₀`;
  `pow_mul_tsum_one_add_norm_toLp_rpow_le`: the same for every `ℓ^s` norm, `s ≥ 1`.
-/

@[expose] public section

open Finset MeasureTheory
open scoped ENNReal

/-! ### One dimension -/

/-- The sum of `(1 + |t|)^{-q}` over a shifted lattice `y + rℤ` is finite and at most
`2 + I_q / r`. -/
theorem summable_and_tsum_one_add_abs_add_mul_rpow_le {q : ℝ} (hq : 1 < q) (y : ℝ) {r : ℝ}
    (hr : 0 < r) :
    (Summable fun j : ℤ ↦ (1 + |y + r * j|) ^ (-q)) ∧
      ∑' j : ℤ, (1 + |y + r * j|) ^ (-q) ≤ 2 + (∫ t, (1 + |t|) ^ (-q)) / r := by
  set g : ℝ → ℝ := fun t ↦ (1 + |t|) ^ (-q)
  have hg0 : ∀ t, 0 ≤ g t := fun t ↦ Real.rpow_nonneg (by positivity) _
  have hgi : Integrable g := by
    have := integrable_one_add_norm (E := ℝ) (μ := volume) (r := q) (by simpa using hq)
    simpa only [Real.norm_eq_abs] using this
  set f : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (g t)
  have hf : ∀ s t, |s| ≤ |t| → f t ≤ f s := fun s t hst ↦
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith)
      (by linarith))
  have h := tsum_add_mul_intCast_le_lintegral hf hr y
  have hf0 : f 0 = 1 := by simp [f, g]
  rw [hf0, ← ofReal_integral_eq_lintegral_ofReal hgi (Filter.Eventually.of_forall hg0),
    ← ENNReal.ofReal_div_of_pos hr, mul_one, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
    ← ENNReal.ofReal_add zero_le_two (div_nonneg (integral_nonneg hg0) hr.le)] at h
  have hne : ∑' j : ℤ, ENNReal.ofReal (g (y + r * j)) ≠ ∞ := (h.trans_lt ENNReal.ofReal_lt_top).ne
  have hs : Summable fun j : ℤ ↦ g (y + r * j) := by
    have := ENNReal.summable_toReal hne
    simpa only [ENNReal.toReal_ofReal (hg0 _)] using this
  refine ⟨hs, ?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ hg0 _) hs] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h

theorem summable_one_add_abs_add_mul_rpow {q : ℝ} (hq : 1 < q) (y : ℝ) {r : ℝ} (hr : 0 < r) :
    Summable fun j : ℤ ↦ (1 + |y + r * j|) ^ (-q) :=
  (summable_and_tsum_one_add_abs_add_mul_rpow_le hq y hr).1

/-- **The scaled one-dimensional `p`-series**: `∑_{j ∈ ℤ} (1 + |y + r j|)^{-q} ≤ 2 + I_q / r`
for `q > 1`, `r > 0`. -/
theorem tsum_one_add_abs_add_mul_rpow_le {q : ℝ} (hq : 1 < q) (y : ℝ) {r : ℝ} (hr : 0 < r) :
    ∑' j : ℤ, (1 + |y + r * j|) ^ (-q) ≤ 2 + (∫ t, (1 + |t|) ^ (-q)) / r :=
  (summable_and_tsum_one_add_abs_add_mul_rpow_le hq y hr).2

/-! ### Splitting the exponent over the coordinates -/

variable {ι : Type*} [Fintype ι]

/-- **Splitting the exponent**: `(1 + ‖x‖)^{-p} ≤ ∏_μ (1 + |x_μ|)^{-p/|ι|}` for `p ≥ 0`, `‖x‖` the
sup norm. -/
theorem one_add_norm_rpow_le_prod {p : ℝ} (hp : 0 ≤ p) (x : ι → ℝ) :
    (1 + ‖x‖) ^ (-p) ≤ ∏ μ, (1 + |x μ|) ^ (-(p / Fintype.card ι)) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [Subsingleton.elim x 0, norm_zero, add_zero, Real.one_rpow, univ_eq_empty, prod_empty]
  have hd : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  calc (1 + ‖x‖) ^ (-p) = ∏ _μ : ι, (1 + ‖x‖) ^ (-(p / Fintype.card ι)) := by
        rw [prod_const, card_univ, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 1
        field_simp
    _ ≤ ∏ μ, (1 + |x μ|) ^ (-(p / Fintype.card ι)) :=
        prod_le_prod₀ (fun μ _ ↦ Real.rpow_nonneg (by positivity) _) fun μ _ ↦
          Real.rpow_le_rpow_of_nonpos (by positivity)
            (by rw [← Real.norm_eq_abs]; linarith [norm_le_pi_norm x μ])
            (neg_nonpos.2 (by positivity))

/-! ### The scaled lattice sum -/

/-- The sum of `(1 + ‖x‖)^{-p}` over the shifted lattice `y 𝟙 + r ℤ^ι` is finite and at most
`(2 + I_{p/|ι|} / r)^{|ι|}`. -/
theorem summable_and_tsum_one_add_norm_rpow_le {p : ℝ} (hp : (Fintype.card ι : ℝ) < p) (y : ℝ)
    {r : ℝ} (hr : 0 < r) :
    (Summable fun z : ι → ℤ ↦ (1 + ‖fun μ ↦ y + r * z μ‖) ^ (-p)) ∧
      ∑' z : ι → ℤ, (1 + ‖fun μ ↦ y + r * z μ‖) ^ (-p) ≤
        (2 + (∫ t, (1 + |t|) ^ (-(p / Fintype.card ι))) / r) ^ Fintype.card ι := by
  have hp0 : 0 ≤ p := (Nat.cast_nonneg _).trans hp.le
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hz : ∀ z : ι → ℤ, z ≠ 0 → (1 + ‖fun μ ↦ y + r * z μ‖) ^ (-p) = 0 :=
      fun z hz ↦ (hz (Subsingleton.elim _ _)).elim
    refine ⟨summable_of_ne_finset_zero (s := {0}) fun z hz' ↦ hz z (by simpa using hz'), ?_⟩
    rw [tsum_eq_single 0 hz, Fintype.card_eq_zero, pow_zero]
    simpa [prod_empty] using one_add_norm_rpow_le_prod hp0 (fun μ : ι ↦ y + r * (0 : ι → ℤ) μ)
  have hd : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hq : 1 < p / Fintype.card ι := by rw [lt_div_iff₀ hd, one_mul]; exact hp
  set g : ℤ → ℝ := fun j ↦ (1 + |y + r * j|) ^ (-(p / Fintype.card ι))
  have hg0 : ∀ j, 0 ≤ g j := fun j ↦ Real.rpow_nonneg (by positivity) _
  have hg := summable_one_add_abs_add_mul_rpow hq y hr
  have hle : ∀ z : ι → ℤ, (1 + ‖fun μ ↦ y + r * z μ‖) ^ (-p) ≤ ∏ μ, g (z μ) := fun z ↦
    one_add_norm_rpow_le_prod hp0 _
  have h0 : ∀ z : ι → ℤ, 0 ≤ (1 + ‖fun μ ↦ y + r * z μ‖) ^ (-p) := fun z ↦
    Real.rpow_nonneg (by positivity) _
  have hs := Summable.of_nonneg_of_le h0 hle (summable_pi_prod hg hg0)
  refine ⟨hs, ?_⟩
  calc ∑' z : ι → ℤ, (1 + ‖fun μ ↦ y + r * z μ‖) ^ (-p)
      ≤ ∑' z : ι → ℤ, ∏ μ, g (z μ) := hs.tsum_le_tsum hle (summable_pi_prod hg hg0)
    _ ≤ (∑' j, g j) ^ Fintype.card ι := tsum_pi_prod_le_pow hg0 hg
    _ ≤ _ := pow_le_pow_left₀ (tsum_nonneg hg0) (tsum_one_add_abs_add_mul_rpow_le hq y hr) _

theorem summable_one_add_norm_rpow {p : ℝ} (hp : (Fintype.card ι : ℝ) < p) (y : ℝ) {r : ℝ}
    (hr : 0 < r) : Summable fun z : ι → ℤ ↦ (1 + ‖fun μ ↦ y + r * z μ‖) ^ (-p) :=
  (summable_and_tsum_one_add_norm_rpow_le hp y hr).1

/-- **The scaled lattice `p`-series**: for `p > |ι|`, `r > 0` and `y : ℝ`,
`∑_{z ∈ ℤ^ι} (1 + ‖y 𝟙 + r z‖)^{-p} ≤ (2 + I_{p/|ι|} / r)^{|ι|}`, `‖·‖` the sup norm. -/
theorem tsum_one_add_norm_rpow_le {p : ℝ} (hp : (Fintype.card ι : ℝ) < p) (y : ℝ) {r : ℝ}
    (hr : 0 < r) :
    ∑' z : ι → ℤ, (1 + ‖fun μ ↦ y + r * z μ‖) ^ (-p) ≤
      (2 + (∫ t, (1 + |t|) ^ (-(p / Fintype.card ι))) / r) ^ Fintype.card ι :=
  (summable_and_tsum_one_add_norm_rpow_le hp y hr).2

/-- **Riemann sums of `(1 + ‖x‖)^{-p}` are bounded uniformly in the mesh**: for `p > |ι|`,
`r^{|ι|} ∑_{z ∈ ℤ^ι} (1 + ‖y 𝟙 + r z‖)^{-p} ≤ (2 r + I_{p/|ι|})^{|ι|}`. -/
theorem pow_mul_tsum_one_add_norm_rpow_le {p : ℝ} (hp : (Fintype.card ι : ℝ) < p) (y : ℝ)
    {r : ℝ} (hr : 0 < r) :
    r ^ Fintype.card ι * ∑' z : ι → ℤ, (1 + ‖fun μ ↦ y + r * z μ‖) ^ (-p) ≤
      (2 * r + ∫ t, (1 + |t|) ^ (-(p / Fintype.card ι))) ^ Fintype.card ι := by
  calc r ^ Fintype.card ι * ∑' z : ι → ℤ, (1 + ‖fun μ ↦ y + r * z μ‖) ^ (-p)
      ≤ r ^ Fintype.card ι *
          (2 + (∫ t, (1 + |t|) ^ (-(p / Fintype.card ι))) / r) ^ Fintype.card ι :=
        mul_le_mul_of_nonneg_left (tsum_one_add_norm_rpow_le hp y hr) (by positivity)
    _ = _ := by
        rw [← mul_pow]
        congr 1
        field_simp

/-- **The same Riemann sum for an `ℓ^s` norm**, `s ≥ 1` (e.g. the Euclidean norm, `s = 2`): it
dominates the sup norm, so `r^{|ι|} ∑_{z ∈ ℤ^ι} (1 + ‖y 𝟙 + r z‖_s)^{-p} ≤
(2 r + I_{p/|ι|})^{|ι|}` for `p > |ι|`. -/
theorem pow_mul_tsum_one_add_norm_toLp_rpow_le {s : ℝ≥0∞} [Fact (1 ≤ s)] {p : ℝ}
    (hp : (Fintype.card ι : ℝ) < p) (y : ℝ) {r : ℝ} (hr : 0 < r) :
    r ^ Fintype.card ι *
        ∑' z : ι → ℤ, (1 + ‖WithLp.toLp s fun μ ↦ y + r * z μ‖) ^ (-p) ≤
      (2 * r + ∫ t, (1 + |t|) ^ (-(p / Fintype.card ι))) ^ Fintype.card ι := by
  have hle : ∀ z : ι → ℤ, (1 + ‖WithLp.toLp s fun μ ↦ y + r * z μ‖) ^ (-p) ≤
      (1 + ‖fun μ ↦ y + r * z μ‖) ^ (-p) := fun z ↦
    Real.rpow_le_rpow_of_nonpos (by positivity)
      (add_le_add_right ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun μ ↦
        PiLp.norm_apply_le (WithLp.toLp s fun μ ↦ y + r * z μ) μ) 1)
      (neg_nonpos.2 ((Nat.cast_nonneg _).trans hp.le))
  have hs := summable_one_add_norm_rpow hp y hr
  have h0 : ∀ z : ι → ℤ, 0 ≤ (1 + ‖WithLp.toLp s fun μ ↦ y + r * z μ‖) ^ (-p) := fun z ↦
    Real.rpow_nonneg (by positivity) _
  refine (mul_le_mul_of_nonneg_left ((Summable.of_nonneg_of_le h0 hle hs).tsum_le_tsum hle hs)
    (by positivity)).trans (pow_mul_tsum_one_add_norm_rpow_le hp y hr)
