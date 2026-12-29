/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StraighteningConstants
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The constants of the curvature iteration and the normalized curvature induction

YM3/YM3_main.tex @5d883a6. Pure arithmetic, next to the straightening constants:

* `averagingCurvatureRadius d L`, `oneStepCurvatureRadius d L`, `oneStepCurvatureConstant d L`:
  the constants `ϖ_L = min {ω_M/2, (κ₂^SO)⁻¹/2, r_*/(4πL)}`,
  `ϖ′_L = min {ϖ_L, r_*/(8πL)}` and `C₀^SO = (2πL)² (35 L² + 40 r_*⁻²)` fixed before the
  one-step curvature estimate (Lemma I-10-97, L6068–6080), from `ω_M` (I-3-34), `κ₂^SO` (I-10-61)
  and `r_*` (I-10-93, `averageLogRadius`); positive for `L ≥ 2`, and `C₀^SO ≥ 1` (L6079–6080).
* `iteratedCurvatureRadius d L`: `c₂^SO = min {ϖ′_L/2, L²/(4 C₀^SO)}` (subsec:averaging-iteration,
  L6261–6267), the constant of Proposition I-10-101 and of the hypothesis `ε_j ≤ c₂^SO` of
  (II-5-73) (L33859); `two_mul_iteratedCurvatureRadius_le`,
  `oneStepCurvatureRadius_lt_meanThreshold`,
  `oneStepCurvatureConstant_mul_iteratedCurvatureRadius_le`: the printed facts
  `2 c₂^SO ≤ ϖ′_L < ω_M` and `C₀^SO c₂^SO ≤ L²/4` (L34058–34061).
* `le_and_lt_of_curvature_recursion`: **the normalized curvature induction** of the proof of
  (II-5-41) (L34050–34061; proof of I-10-101, L6276–6310): a sequence with
  `γ_{n+1} ≤ L² γ_n + C₀ γ_n²` whenever `γ_n ≤ ϖ` and `γ_0 ≤ α L^{-2j}`, `2α ≤ ϖ`,
  `C₀ α ≤ L²/4`, satisfies `γ_n ≤ α L^{2(n-j)} ∏_{l<n} (1 + ½ L^{2(l-j)}) < 2 α L^{2(n-j)}` for
  `n ≤ j`.

Not here (owed, lgt Divergences YM3-HIST-GEOMETRY): Lemma I-10-97 itself (the one-step curvature
estimate, L6082–6255, through I-10-51, I-10-61, I-10-93 with (I-10-100) and I-10-95), and its use
in (II-5-41).
-/

@[expose] public section

noncomputable section

open Finset

namespace LatticeGauge.LargeField

/-- **`ϖ_L`** (YM3 L6068–6072): `min {ω_M/2, (κ₂^SO)⁻¹/2, r_*/(4πL)}`. -/
def averagingCurvatureRadius (d L : ℕ) : ℝ :=
  min (min (meanThreshold L / 2) ((transportKappaTwo L)⁻¹ / 2))
    (averageLogRadius d L / (4 * Real.pi * L))

/-- **`ϖ′_L`** (YM3 L6073–6074): `min {ϖ_L, r_*/(8πL)}`, the curvature radius of the hypothesis of
the one-step curvature estimate (I-10-97). -/
def oneStepCurvatureRadius (d L : ℕ) : ℝ :=
  min (averagingCurvatureRadius d L) (averageLogRadius d L / (8 * Real.pi * L))

/-- **`C₀^SO = (2πL)² (35 L² + 40 r_*⁻²)`** (YM3 L6075–6076), the constant of the quadratic error
of the one-step curvature estimate (I-10-97). -/
def oneStepCurvatureConstant (d L : ℕ) : ℝ :=
  (2 * Real.pi * L) ^ 2 * (35 * (L : ℝ) ^ 2 + 40 * (averageLogRadius d L)⁻¹ ^ 2)

/-- **`c₂^SO = min {ϖ′_L/2, L²/(4 C₀^SO)}`** (YM3 subsec:averaging-iteration, L6261–6267; also
written `ε_♭`), the radius of Proposition I-10-101 and of the hypothesis `ε_j ≤ c₂^SO` of
(II-5-73) (L33859). -/
def iteratedCurvatureRadius (d L : ℕ) : ℝ :=
  min (oneStepCurvatureRadius d L / 2) ((L : ℝ) ^ 2 / (4 * oneStepCurvatureConstant d L))

theorem transportKappaTwo_pos {L : ℕ} (hL : 2 ≤ L) : 0 < transportKappaTwo L := by
  unfold transportKappaTwo transportKappaOne
  have h1 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have h2 : 0 ≤ Real.pi / (2 * √3) * ((L : ℝ) - 1) ^ 2 := by positivity
  nlinarith

theorem meanThreshold_pos {L : ℕ} (hL : 1 ≤ L) : 0 < meanThreshold L := by
  unfold meanThreshold
  have : (0 : ℝ) < L := by exact_mod_cast hL
  positivity

/-- `ϖ_L > 0` for `L ≥ 2` (L6077–6078). -/
theorem averagingCurvatureRadius_pos {d L : ℕ} (hL : 2 ≤ L) : 0 < averagingCurvatureRadius d L := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have h1 := meanThreshold_pos (L := L) (by omega)
  have h2 := transportKappaTwo_pos hL
  have h3 := averageLogRadius_pos d L
  unfold averagingCurvatureRadius
  exact lt_min (lt_min (by positivity) (by positivity)) (by positivity)

/-- `ϖ′_L > 0` for `L ≥ 2` (L6077–6078). -/
theorem oneStepCurvatureRadius_pos {d L : ℕ} (hL : 2 ≤ L) : 0 < oneStepCurvatureRadius d L := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have h3 := averageLogRadius_pos d L
  exact lt_min (averagingCurvatureRadius_pos hL) (by positivity)

/-- **`C₀^SO ≥ 1`** (L6079–6080), for `L ≥ 1`. -/
theorem one_le_oneStepCurvatureConstant {d L : ℕ} (hL : 1 ≤ L) :
    1 ≤ oneStepCurvatureConstant d L := by
  unfold oneStepCurvatureConstant
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hπ : 2 ≤ Real.pi := Real.two_le_pi
  have h0 : 1 ≤ 2 * Real.pi * L := by nlinarith
  have h1 : 1 ≤ (2 * Real.pi * L) ^ 2 := one_le_pow₀ h0
  have h2 : 1 ≤ 35 * (L : ℝ) ^ 2 + 40 * (averageLogRadius d L)⁻¹ ^ 2 := by
    have : 0 ≤ 40 * (averageLogRadius d L)⁻¹ ^ 2 := by positivity
    nlinarith
  nlinarith

/-- `c₂^SO > 0` for `L ≥ 2`. -/
theorem iteratedCurvatureRadius_pos {d L : ℕ} (hL : 2 ≤ L) : 0 < iteratedCurvatureRadius d L := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hC := one_le_oneStepCurvatureConstant (d := d) (by omega : 1 ≤ L)
  exact lt_min (by have := oneStepCurvatureRadius_pos (d := d) hL; positivity) (by positivity)

/-- **`2 c₂^SO ≤ ϖ′_L`** (L34058–34059). -/
theorem two_mul_iteratedCurvatureRadius_le (d L : ℕ) :
    2 * iteratedCurvatureRadius d L ≤ oneStepCurvatureRadius d L := by
  have := min_le_left (oneStepCurvatureRadius d L / 2)
    ((L : ℝ) ^ 2 / (4 * oneStepCurvatureConstant d L))
  unfold iteratedCurvatureRadius
  linarith

/-- **`ϖ′_L < ω_M`** (L34059), for `L ≥ 1`. -/
theorem oneStepCurvatureRadius_lt_meanThreshold {d L : ℕ} (hL : 1 ≤ L) :
    oneStepCurvatureRadius d L < meanThreshold L := by
  have h := meanThreshold_pos hL
  have h1 : oneStepCurvatureRadius d L ≤ meanThreshold L / 2 :=
    (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  linarith

/-- **`C₀^SO c₂^SO ≤ L²/4`** (L34059–34060), for `L ≥ 1`. -/
theorem oneStepCurvatureConstant_mul_iteratedCurvatureRadius_le {d L : ℕ} (hL : 1 ≤ L) :
    oneStepCurvatureConstant d L * iteratedCurvatureRadius d L ≤ (L : ℝ) ^ 2 / 4 := by
  have hC := one_le_oneStepCurvatureConstant (d := d) hL
  have h1 : iteratedCurvatureRadius d L ≤ (L : ℝ) ^ 2 / (4 * oneStepCurvatureConstant d L) :=
    min_le_right _ _
  calc oneStepCurvatureConstant d L * iteratedCurvatureRadius d L
      ≤ oneStepCurvatureConstant d L * ((L : ℝ) ^ 2 / (4 * oneStepCurvatureConstant d L)) :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
    _ = (L : ℝ) ^ 2 / 4 := by field_simp

/-- **The normalized curvature induction** (YM3_main.tex proof of (II-5-41), L34050–34061; proof of
I-10-101, L6276–6310): if `γ_{n+1} ≤ L² γ_n + C₀ γ_n²` whenever `γ_n ≤ ϖ` (the hypothesis of the
one-step curvature estimate I-10-97), `γ_0 ≤ α L^{-2j}`, `2α ≤ ϖ` and `C₀ α ≤ L²/4`, then for
`n ≤ j`, `γ_n ≤ α L^{2(n-j)} ∏_{l<n} (1 + ½ L^{2(l-j)}) < 2 α L^{2(n-j)}` — the product is at most
`exp(1/(2(L²-1))) < 2`, so the hypothesis `γ_n ≤ ϖ` is preserved. -/
theorem le_and_lt_of_curvature_recursion {L C α ϖ : ℝ} (hL : 2 ≤ L) (hα : 0 < α)
    (hαϖ : 2 * α ≤ ϖ) (hCα : C * α ≤ L ^ 2 / 4) (hC : 0 ≤ C) {j : ℕ} {γ : ℕ → ℝ}
    (hγ : ∀ n, 0 ≤ γ n) (h0 : γ 0 ≤ α * (L ^ 2)⁻¹ ^ j)
    (hrec : ∀ n < j, γ n ≤ ϖ → γ (n + 1) ≤ L ^ 2 * γ n + C * γ n ^ 2) :
    ∀ n ≤ j, γ n ≤ α * (L ^ 2) ^ n * (L ^ 2)⁻¹ ^ j *
        ∏ l ∈ range n, (1 + (L ^ 2) ^ l * (L ^ 2)⁻¹ ^ j / 2) ∧
      γ n < 2 * α * (L ^ 2) ^ n * (L ^ 2)⁻¹ ^ j := by
  set q := L ^ 2 with hq
  have hq4 : 4 ≤ q := by nlinarith
  have hq0 : 0 < q := by linarith
  have hqr : ∀ n ≤ j, q ^ n * q⁻¹ ^ j ≤ 1 := fun n hn ↦ by
    rw [inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)]
    exact pow_le_pow_right₀ (by linarith) hn
  have hqr0 : ∀ n, 0 < q ^ n * q⁻¹ ^ j := fun n ↦ by positivity
  have hP : ∀ n ≤ j, ∏ l ∈ range n, (1 + q ^ l * q⁻¹ ^ j / 2) < 2 := by
    intro n hn
    have h1 : ∏ l ∈ range n, (1 + q ^ l * q⁻¹ ^ j / 2) ≤
        Real.exp (∑ l ∈ range n, q ^ l * q⁻¹ ^ j / 2) := by
      rw [Real.exp_sum]
      exact Finset.prod_le_prod₀ (fun l _ ↦ by positivity) fun l _ ↦ by
        have := Real.add_one_le_exp (q ^ l * q⁻¹ ^ j / 2)
        linarith
    have h2 : ∑ l ∈ range n, q ^ l * q⁻¹ ^ j / 2 ≤ 1 / 6 := by
      rw [Finset.sum_congr rfl fun l _ ↦ (by ring : q ^ l * q⁻¹ ^ j / 2 = q ^ l * (q⁻¹ ^ j / 2)),
        ← Finset.sum_mul, geom_sum_eq (by linarith : q ≠ 1)]
      have hq1 : 0 < q - 1 := by linarith
      have h3 : (q ^ n - 1) / (q - 1) * q⁻¹ ^ j ≤ 1 / 3 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hq1]
        have h4 := hqr n hn
        have h5 : 0 ≤ q⁻¹ ^ j := by positivity
        nlinarith
      have h6 : (q ^ n - 1) / (q - 1) * (q⁻¹ ^ j / 2) =
          (q ^ n - 1) / (q - 1) * q⁻¹ ^ j / 2 := by ring
      rw [h6]
      linarith
    calc _ ≤ _ := h1
      _ ≤ Real.exp (1 / 6) := Real.exp_le_exp.2 h2
      _ ≤ 1 / (1 - 1 / 6) := Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
      _ < 2 := by norm_num
  have key : ∀ n ≤ j,
      γ n ≤ α * q ^ n * q⁻¹ ^ j * ∏ l ∈ range n, (1 + q ^ l * q⁻¹ ^ j / 2) := by
    intro n
    induction n with
    | zero => intro _; simpa using h0
    | succ n ih =>
      intro hn
      have hIH := ih (by omega)
      have hPn := hP n (by omega)
      set P := ∏ l ∈ range n, (1 + q ^ l * q⁻¹ ^ j / 2) with hPdef
      have hP0 : 0 ≤ P := Finset.prod_nonneg fun l _ ↦ by positivity
      have hB := hqr0 n
      have hlt : γ n < 2 * α * (q ^ n * q⁻¹ ^ j) := by
        calc γ n ≤ α * q ^ n * q⁻¹ ^ j * P := hIH
          _ < α * q ^ n * q⁻¹ ^ j * 2 := mul_lt_mul_of_pos_left hPn (by positivity)
          _ = _ := by ring
      have hϖ : γ n ≤ ϖ := by
        have h1 := hqr n (by omega)
        calc γ n ≤ 2 * α * (q ^ n * q⁻¹ ^ j) := hlt.le
          _ ≤ 2 * α * 1 := by gcongr
          _ ≤ ϖ := by linarith
      have hr := hrec n (by omega) hϖ
      have hCγ : C * γ n ≤ q / 2 * (q ^ n * q⁻¹ ^ j) := by
        calc C * γ n ≤ C * (2 * α * (q ^ n * q⁻¹ ^ j)) := mul_le_mul_of_nonneg_left hlt.le hC
          _ = 2 * (C * α) * (q ^ n * q⁻¹ ^ j) := by ring
          _ ≤ 2 * (q / 4) * (q ^ n * q⁻¹ ^ j) := by gcongr
          _ = q / 2 * (q ^ n * q⁻¹ ^ j) := by ring
      rw [Finset.prod_range_succ, ← hPdef]
      calc γ (n + 1) ≤ q * γ n + C * γ n ^ 2 := hr
        _ = γ n * (q + C * γ n) := by ring
        _ ≤ (α * q ^ n * q⁻¹ ^ j * P) * (q + q / 2 * (q ^ n * q⁻¹ ^ j)) :=
            mul_le_mul hIH (by linarith) (add_nonneg hq0.le (mul_nonneg hC (hγ n)))
              (mul_nonneg (by positivity) hP0)
        _ = α * q ^ (n + 1) * q⁻¹ ^ j * (P * (1 + q ^ n * q⁻¹ ^ j / 2)) := by ring
  intro n hn
  refine ⟨key n hn, ?_⟩
  calc γ n ≤ _ := key n hn
    _ < α * q ^ n * q⁻¹ ^ j * 2 := mul_lt_mul_of_pos_left (hP n hn) (by positivity)
    _ = 2 * α * q ^ n * q⁻¹ ^ j := by ring

end LatticeGauge.LargeField
