/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StraighteningConstants

/-!
# The constants of the plain-average proposition

YM3/YM3_main.tex @5d883a6, Proposition I-27-78 (L38786–38820): "There are positive
`a_plain, c_plain` and `C_Q ≥ 8`, depending only on `L`". Pure arithmetic (it imports only the
constants of lem:one-step-straightening, `StraighteningConstants`), below the construction data
(`StepInterface`), so that the construction reads the constant `C_Q` the proposition constructs
(`C_z = 24 C_piv C_Q/L`, L59094):

* `plainAverageVertexConstant d L`: `C_v = 16 κ_st / L`, the constant of the accumulated factors,
  `|v_j(c_±)^{±1} - 1| ≤ C_v τ` (L38814–38815; `κ_st = r_st⁻¹` of lem:one-step-straightening);
  `L ≤ 4 κ_st` (`le_four_mul_straighteningKappa`);
* `plainAverageConstant d L`: `C_Q = 8 (1 + C_v)`, the source's choice `C_Q ≥ 8 (1 + C_v)`
  (L38815) at equality; `C_Q ≥ 8` (`eight_le_plainAverageConstant`, L38786);
* `plainAverageCurvatureRadius d L`: `a_plain`, and `plainAveragePerturbationRadius d L`:
  `c_plain ≤ C_Q⁻¹` (L38815), the source's "Decreasing `a_plain, c_plain`" (L38802–38805) made
  explicit: the minima of the budgets of the centered iteration (`PlainAverage`); both positive.

Here `d` is the number of directions (the source's `d = 3`); at `d = 3` the constants depend only
on `L`, as printed. The proposition is `PlainAverage`.
-/

@[expose] public section

noncomputable section

namespace LatticeGauge.LargeField

/-- **`C_v = 16 κ_st / L`** (YM3 L38814–38815: "The centered estimates give `|a_j(c)| ≤ 2τ` and
`|v_j(c_±)^{±1} - 1| ≤ C_v(L) τ`"), `κ_st = r_st⁻¹` the constant of lem:one-step-straightening:
the accumulated factors are products of conjugated vertices of eq:straightening-maps, whose
logarithms are at most `2 κ_st` times the perturbation, summed along the tower
(`∑_{i<j} 2 L^{i-j} ≤ 4/L`, and `e^x - 1 ≤ 2x`). -/
def plainAverageVertexConstant (d L : ℕ) : ℝ :=
  16 * straighteningKappa d L / L

/-- **`C_Q = 8 (1 + C_v)`** (YM3 Proposition I-27-78, L38786–38787, L38815: "Choose
`C_Q ≥ 8 (1 + C_v)`"), the source's choice at equality. -/
def plainAverageConstant (d L : ℕ) : ℝ :=
  8 * (1 + plainAverageVertexConstant d L)

/-- `0 ≤ r_st` for every `L` (`r_st = 0` only at the junk value `L = 0`). -/
theorem straighteningRadius_nonneg (d L : ℕ) : 0 ≤ straighteningRadius d L := by
  have h1 := (averageLogRadius_pos d L).le
  have h2 : 0 ≤ meanThreshold L / 16 := by unfold meanThreshold; positivity
  have h3 : 0 ≤ 1 / (16 * (transportKappaTwo L + 1)) := by
    have := transportKappaTwo_nonneg L
    positivity
  exact le_min (le_min h1 h2) h3

theorem plainAverageVertexConstant_nonneg (d L : ℕ) : 0 ≤ plainAverageVertexConstant d L := by
  have : 0 ≤ straighteningKappa d L := inv_nonneg.2 (straighteningRadius_nonneg d L)
  unfold plainAverageVertexConstant
  positivity

/-- **`C_Q ≥ 8`** (YM3 L38786). -/
theorem eight_le_plainAverageConstant (d L : ℕ) : 8 ≤ plainAverageConstant d L := by
  have := plainAverageVertexConstant_nonneg d L
  unfold plainAverageConstant
  linarith

theorem plainAverageConstant_pos (d L : ℕ) : 0 < plainAverageConstant d L :=
  lt_of_lt_of_le (by norm_num) (eight_le_plainAverageConstant d L)

/-- `L ≤ 4 κ_st`: `κ_st = r_st⁻¹ ≥ r_*⁻¹ = 40000 (2 (d L + L) + 1)`. -/
theorem le_four_mul_straighteningKappa (d L : ℕ) [NeZero L] :
    (L : ℝ) ≤ 4 * straighteningKappa d L := by
  have h0 := straighteningRadius_pos d L
  have h1 : straighteningRadius d L ≤ averageLogRadius d L := (straighteningRadius_le_min d L).1
  have h2 : (averageLogRadius d L)⁻¹ ≤ straighteningKappa d L := by
    unfold straighteningKappa
    exact inv_anti₀ h0 h1
  have h3 : (averageLogRadius d L)⁻¹ = 40000 * (((2 * (d * L + L) : ℕ) : ℝ) + 1) := by
    unfold averageLogRadius
    rw [one_div, inv_inv]
  rw [h3] at h2
  have h4 : (L : ℝ) ≤ ((2 * (d * L + L) : ℕ) : ℝ) := by
    exact_mod_cast (show L ≤ 2 * (d * L + L) by omega)
  nlinarith

/-- **`a_plain`** (YM3 L38786, L38802–38805: "Decreasing `a_plain`, … the reference curvatures …
at every intermediate stage remain in the one-step mean chart"):
`a_plain = min {r_st/64, L² log 2/(64 H_st), r_st L/(512 κ_st), L² log 2/(256 (K_st + 1))}` — the
comb logarithm `16 a_plain L^{-j}` of the base on the tower and the flat bases stay within
`r_st/2`, and the budgets of the accumulated vertex gauges (`2 κ_st · 32 a_plain · 2/L ≤ r_st/4`)
and of the perturbations (`(64 κ_st + 32 K_st/L) a_plain · 2/L ≤ (log 2)/2`) hold. -/
def plainAverageCurvatureRadius (d L : ℕ) : ℝ :=
  min (straighteningRadius d L / 64)
    (min ((L : ℝ) ^ 2 * Real.log 2 / (64 * straighteningRemainderConstant d L))
      (min (straighteningRadius d L * L / (512 * straighteningKappa d L))
        ((L : ℝ) ^ 2 * Real.log 2 / (256 * (straighteningKernelConstant d L + 1)))))

/-- **`c_plain`** (YM3 L38786, L38815 "`c_plain ≤ C_Q⁻¹`", L38802–38805 "decreasing `c_plain`"):
`c_plain = min {C_Q⁻¹, r_st/4, L² log 2/(8 H_st), r_st L/(32 κ_st)}` — the centered perturbations
stay within `r_st/2`, and the budgets of the perturbations (`4 H_st c_plain/L² ≤ (log 2)/2`) and
of the accumulated factors (`4 κ_st · 4 c_plain · 2/L ≤ r_st`) hold. -/
def plainAveragePerturbationRadius (d L : ℕ) : ℝ :=
  min (plainAverageConstant d L)⁻¹
    (min (straighteningRadius d L / 4)
      (min ((L : ℝ) ^ 2 * Real.log 2 / (8 * straighteningRemainderConstant d L))
        (straighteningRadius d L * L / (32 * straighteningKappa d L))))

/-- **`c_plain ≤ C_Q⁻¹`** (YM3 L38815). -/
theorem plainAveragePerturbationRadius_le_inv (d L : ℕ) :
    plainAveragePerturbationRadius d L ≤ (plainAverageConstant d L)⁻¹ :=
  min_le_left _ _

/-- **Witness: `a_plain > 0`** (YM3 L38786, "positive `a_plain`"). -/
theorem plainAverageCurvatureRadius_pos (d L : ℕ) [NeZero L] :
    0 < plainAverageCurvatureRadius d L := by
  have h1 := straighteningRadius_pos d L
  have h2 : 0 < straighteningRemainderConstant d L := by
    unfold straighteningRemainderConstant; positivity
  have h3 : 0 < straighteningKappa d L := inv_pos.2 h1
  have h4 : 0 ≤ straighteningKernelConstant d L := by
    unfold straighteningKernelConstant; positivity
  have h5 := Real.log_pos one_lt_two
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  unfold plainAverageCurvatureRadius
  exact lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))

/-- **Witness: `c_plain > 0`** (YM3 L38786, "positive `c_plain`"). -/
theorem plainAveragePerturbationRadius_pos (d L : ℕ) [NeZero L] :
    0 < plainAveragePerturbationRadius d L := by
  have h1 := straighteningRadius_pos d L
  have h2 : 0 < straighteningRemainderConstant d L := by
    unfold straighteningRemainderConstant; positivity
  have h3 : 0 < straighteningKappa d L := inv_pos.2 h1
  have h4 := plainAverageConstant_pos d L
  have h5 := Real.log_pos one_lt_two
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  unfold plainAveragePerturbationRadius
  exact lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))

end LatticeGauge.LargeField
