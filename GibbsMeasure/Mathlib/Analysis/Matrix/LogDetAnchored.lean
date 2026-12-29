/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.AnchoredTraceLog
public import GibbsMeasure.Mathlib.Analysis.Matrix.LogDetTraceResolvent

/-!
# The series of (63) as a sum of block-anchored closed walks

T. Bałaban, CMP 102 (1985), 255, p. 272: the last sum of (63),
`∑_{n ≥ 1} (-1)ⁿ/(2n) (2γ)^{-n} Tr Xⁿ = -½ Tr log (1 + X/2γ)`, is to be expanded into localized
expressions. With the indices grouped into blocks `p : m → Y` and the weighted block row bound
`∑_{y'} w(y, y') |K|(y, y') ≤ q < 1`, `w ≥ 1`, of `K = (2γ)⁻¹ X`
(`Matrix.exp_sum_anchoredTraceLog`), the series is `-½ Re ∑_y 𝓛_y(K)`, a sum over the blocks of
the anchored logarithms (the closed walks rooted in `y`, `Matrix.anchoredTraceLog`), each at most
`#{p a = y} (-log (1 - q))` independently of the number of blocks
(`Matrix.norm_anchoredTraceLog_le`):

* `Matrix.tsum_trace_pow_eq_neg_half_re_sum_anchoredTraceLog`: the series;
* `Matrix.PosDef.neg_half_log_det_eq_sub_half_re_sum_anchoredTraceLog`: (63) with the anchored
  series, for `X` positive definite with `X ≤ γ`;
* `Matrix.PosDef.half_log_det_sub_half_log_det_eq_sub_half_re_sum_anchoredTraceLog`: (61) with
  (63) for two such matrices with one `γ`: the constants cancel and the series is the sum over the
  blocks of `𝓛_y(K) - 𝓛_y(K₀)`;
* `Matrix.anchoredTraceLog_hypotheses_fin_two`: the hypotheses at `X = diag (1, 2)`, `γ = 2`, one
  block.

This is the localisation of the series in space (by blocks). Its localisation in a background
field needs the entries of `X` to depend locally on the field; that is not stated here.
-/

@[expose] public section

open Finset Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder

namespace Matrix

variable {m Y : Type*} [Fintype m] [DecidableEq m] [Fintype Y] [DecidableEq Y]

/-- **The series of T. Bałaban, CMP 102 (1985), 255, (63), as a sum over blocks**: for a complex
matrix `X`, `γ` real, blocks `p`, weights `w ≥ 1` and the weighted block row bound of
`K = (2γ)⁻¹ X` at `q < 1`,
`∑_{n ≥ 0} (-1)^{n+1} / (2 (n + 1)) (2γ)^{-(n+1)} Re Tr X^{n+1} = -½ Re ∑_y 𝓛_y(K)`. -/
theorem tsum_trace_pow_eq_neg_half_re_sum_anchoredTraceLog {X : Matrix m m ℂ} {γ : ℝ}
    {p : m → Y} {w : Y → Y → ℝ} {q : ℝ} (hw : ∀ y y', 1 ≤ w y y')
    (hq : ∀ y, ∑ y', w y y' * blockMajorant p p ((((2 * γ)⁻¹ : ℝ) : ℂ) • X) y y' ≤ q)
    (hq1 : q < 1) :
    ∑' n : ℕ, (-1) ^ (n + 1) / (2 * ((n : ℝ) + 1)) * (2 * γ)⁻¹ ^ (n + 1) *
        RCLike.re (trace (X ^ (n + 1))) =
      -(1 / 2) * RCLike.re (∑ y, anchoredTraceLog p ((((2 * γ)⁻¹ : ℝ) : ℂ) • X) y) := by
  set K := ((((2 * γ)⁻¹ : ℝ) : ℂ) • X) with hK
  have hS := (summable_norm_trace_log
    (spectralRadius_lt_one_of_sum_mul_blockMajorant_le hw hq hq1)).of_norm
  have hsum : ∑ y, anchoredTraceLog p K y = ∑' k : ℕ, (-1) ^ (k + 1) * (K ^ k).trace / k := by
    simp only [anchoredTraceLog]
    rw [← Summable.tsum_finsetSum fun y _ ↦ summable_anchoredTraceLogTerm hw hq hq1 y]
    refine tsum_congr fun k ↦ ?_
    simp only [anchoredTraceLogTerm]
    rw [← sum_div, ← mul_sum, sum_fiberwise]
    rfl
  have h1 : HasSum (fun k : ℕ ↦ (-1) ^ (k + 1) * (K ^ k).trace / k)
      (∑ y, anchoredTraceLog p K y) := by
    rw [hsum]
    exact hS.hasSum
  have h2 := (hasSum_nat_add_iff' 1).2 h1
  have hv : (∑ y, anchoredTraceLog p K y) -
      ∑ i ∈ Finset.range 1, (-1 : ℂ) ^ (i + 1) * (K ^ i).trace / i =
      ∑ y, anchoredTraceLog p K y := by
    simp
  rw [hv] at h2
  have h3 := (h2.mapL Complex.reCLM).mul_left (-(1 / 2))
  refine HasSum.tsum_eq ?_
  convert h3 using 1
  · funext n
    have e : (-1 : ℂ) ^ (n + 1 + 1) * trace (K ^ (n + 1)) / ((n + 1 : ℕ) : ℂ) =
        (((-1 : ℝ) ^ (n + 1 + 1) * ((2 * γ)⁻¹) ^ (n + 1) / ((n : ℝ) + 1) : ℝ) : ℂ) *
          trace (X ^ (n + 1)) := by
      rw [hK, smul_pow, trace_smul, smul_eq_mul]
      push_cast
      ring
    rw [Complex.reCLM_apply, e, Complex.re_ofReal_mul, RCLike.re_to_complex,
      mul_comm (2 : ℝ) ((n : ℝ) + 1), ← div_div]
    ring
  · rw [Complex.reCLM_apply, RCLike.re_to_complex]

namespace PosDef

/-- **T. Bałaban, CMP 102 (1985), 255, (63), with the series as a sum over blocks**: for `X`
positive definite of size `N` with `X ≤ γ` and the weighted block row bound of `K = (2γ)⁻¹ X` at
`q < 1`, `-½ log det X = ½ ∫₀^{2γ} Re Tr (X + x)⁻¹ dx - (N/2) log 2γ - ½ Re ∑_y 𝓛_y(K)`. -/
theorem neg_half_log_det_eq_sub_half_re_sum_anchoredTraceLog {X : Matrix m m ℂ} (hX : X.PosDef)
    {γ : ℝ} (hγ : X ≤ γ • (1 : Matrix m m ℂ)) {p : m → Y} {w : Y → Y → ℝ} {q : ℝ}
    (hw : ∀ y y', 1 ≤ w y y')
    (hq : ∀ y, ∑ y', w y y' * blockMajorant p p ((((2 * γ)⁻¹ : ℝ) : ℂ) • X) y y' ≤ q)
    (hq1 : q < 1) :
    -(1 / 2) * Real.log (RCLike.re X.det) =
      (1 / 2) * (∫ x in (0 : ℝ)..2 * γ, RCLike.re (trace ((X + (x : ℂ) • 1)⁻¹))) -
        Fintype.card m / 2 * Real.log (2 * γ) -
        (1 / 2) * RCLike.re (∑ y, anchoredTraceLog p ((((2 * γ)⁻¹ : ℝ) : ℂ) • X) y) := by
  have h : -(1 / 2) * Real.log (RCLike.re X.det) =
      (1 / 2) * (∫ x in (0 : ℝ)..2 * γ, RCLike.re (trace ((X + (x : ℂ) • 1)⁻¹))) -
        Fintype.card m / 2 * Real.log (2 * γ) +
        ∑' n : ℕ, (-1) ^ (n + 1) / (2 * ((n : ℝ) + 1)) * (2 * γ)⁻¹ ^ (n + 1) *
          RCLike.re (trace (X ^ (n + 1))) :=
    hX.neg_half_log_det_eq hγ
  rw [tsum_trace_pow_eq_neg_half_re_sum_anchoredTraceLog hw hq hq1] at h
  linear_combination h

/-- **T. Bałaban, CMP 102 (1985), 255, (61) with (63), the series as a sum over blocks**: for
`X`, `X₀` positive definite of one size with `X, X₀ ≤ γ` and the weighted block row bounds of
`K = (2γ)⁻¹ X`, `K₀ = (2γ)⁻¹ X₀` at `q < 1`, the constants cancel:
`½ log det X₀ - ½ log det X = ½ ∫₀^{2γ} Re Tr ((X + x)⁻¹ - (X₀ + x)⁻¹) dx
  - ½ Re ∑_y (𝓛_y(K) - 𝓛_y(K₀))`. -/
theorem half_log_det_sub_half_log_det_eq_sub_half_re_sum_anchoredTraceLog
    {X X₀ : Matrix m m ℂ} (hX : X.PosDef) (hX₀ : X₀.PosDef) {γ : ℝ}
    (hγ : X ≤ γ • (1 : Matrix m m ℂ)) (hγ₀ : X₀ ≤ γ • (1 : Matrix m m ℂ)) {p : m → Y}
    {w : Y → Y → ℝ} {q : ℝ} (hw : ∀ y y', 1 ≤ w y y')
    (hq : ∀ y, ∑ y', w y y' * blockMajorant p p ((((2 * γ)⁻¹ : ℝ) : ℂ) • X) y y' ≤ q)
    (hq₀ : ∀ y, ∑ y', w y y' * blockMajorant p p ((((2 * γ)⁻¹ : ℝ) : ℂ) • X₀) y y' ≤ q)
    (hq1 : q < 1) :
    (1 / 2) * Real.log (RCLike.re X₀.det) - (1 / 2) * Real.log (RCLike.re X.det) =
      (1 / 2) * (∫ x in (0 : ℝ)..2 * γ,
          RCLike.re (trace ((X + (x : ℂ) • 1)⁻¹ - (X₀ + (x : ℂ) • 1)⁻¹))) -
        (1 / 2) * RCLike.re (∑ y, (anchoredTraceLog p ((((2 * γ)⁻¹ : ℝ) : ℂ) • X) y -
          anchoredTraceLog p ((((2 * γ)⁻¹ : ℝ) : ℂ) • X₀) y)) := by
  have h1 := hX.neg_half_log_det_eq_sub_half_re_sum_anchoredTraceLog hγ hw hq hq1
  have h2 := hX₀.neg_half_log_det_eq_sub_half_re_sum_anchoredTraceLog hγ₀ hw hq₀ hq1
  have hI : IntervalIntegrable (fun x : ℝ ↦ RCLike.re (trace ((X + (x : ℂ) • 1)⁻¹))) volume 0
      (2 * γ) := hX.intervalIntegrable_re_trace_inv_add_smul_one hγ
  have hI₀ : IntervalIntegrable (fun x : ℝ ↦ RCLike.re (trace ((X₀ + (x : ℂ) • 1)⁻¹))) volume 0
      (2 * γ) := hX₀.intervalIntegrable_re_trace_inv_add_smul_one hγ₀
  simp only [trace_sub, map_sub, Finset.sum_sub_distrib]
  rw [intervalIntegral.integral_sub hI hI₀]
  linear_combination h1 - h2

end PosDef

/-- **Witness of the hypotheses at non-constant data**: `X = diag (1, 2)` over `ℂ` is positive
definite and at most `2`, and with one block, the weight `1` and `γ = 2` the block row sum of
`K = X / 4` is at most `1/2 < 1`. -/
theorem anchoredTraceLog_hypotheses_fin_two :
    (diagonal fun i : Fin 2 ↦ ((![1, 2] i : ℝ) : ℂ)).PosDef ∧
      (diagonal fun i : Fin 2 ↦ ((![1, 2] i : ℝ) : ℂ)) ≤
        (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      ∀ y : Unit, ∑ y' : Unit, (1 : ℝ) * blockMajorant (fun _ : Fin 2 ↦ ()) (fun _ : Fin 2 ↦ ())
        ((((2 * 2)⁻¹ : ℝ) : ℂ) • diagonal fun i : Fin 2 ↦ ((![1, 2] i : ℝ) : ℂ)) y y' ≤ 1 / 2 := by
  refine ⟨posDef_diagonal_iff.2 fun i ↦ Complex.zero_lt_real.2 (by fin_cases i <;> norm_num),
    ?_, fun y ↦ ?_⟩
  · rw [Matrix.le_iff, ← diagonal_one, ← diagonal_smul, diagonal_sub]
    refine posSemidef_diagonal_iff.2 fun i ↦ ?_
    simp only [Pi.smul_apply, Complex.real_smul, mul_one]
    rw [← Complex.ofReal_sub]
    exact Complex.zero_le_real.2 (by fin_cases i <;> norm_num)
  · have hB : blockMajorant (fun _ : Fin 2 ↦ ()) (fun _ : Fin 2 ↦ ())
        (diagonal fun i : Fin 2 ↦ ((![1, 2] i : ℝ) : ℂ)) y () ≤ 2 := by
      refine blockMajorant_le (by norm_num) fun a _ ↦ ?_
      fin_cases a <;> simp [diagonal_apply, Fin.sum_univ_two]
    have hc : ‖((((2 * 2)⁻¹ : ℝ) : ℂ))‖ = 1 / 4 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      norm_num
    rw [Fintype.sum_unique, one_mul, blockMajorant_smul, hc]
    exact (mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℝ) ≤ 1 / 4)).trans (by norm_num)

end Matrix

/-- info:
'Matrix.tsum_trace_pow_eq_neg_half_re_sum_anchoredTraceLog' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.tsum_trace_pow_eq_neg_half_re_sum_anchoredTraceLog

/-- info:
'Matrix.PosDef.neg_half_log_det_eq_sub_half_re_sum_anchoredTraceLog' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.PosDef.neg_half_log_det_eq_sub_half_re_sum_anchoredTraceLog

/-- info:
'Matrix.PosDef.half_log_det_sub_half_log_det_eq_sub_half_re_sum_anchoredTraceLog' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.PosDef.half_log_det_sub_half_log_det_eq_sub_half_re_sum_anchoredTraceLog

/-- info:
'Matrix.anchoredTraceLog_hypotheses_fin_two' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.anchoredTraceLog_hypotheses_fin_two
