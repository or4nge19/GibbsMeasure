/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.PotentialHolomorphy
public import GibbsMeasure.Model.LatticeGauge.LargeField.PivotBounds

/-!
# Holomorphy of the step potentials at the radii of the pivot bounds

`YM3/YM3_main.tex` @5d883a6, Proposition II-41-79 (L39103–39136) at the radii of
eq:potential-pivot-bounds (L38947–38956), at `n = 2`:

* `analyticOnNhd_interactionPotentialAt_succ_of_lt_pivotRadius`: for `C_Q ≥ 1` and `r₁ ≤ 8L`,
  `|g| a < r_P° = r₃/(2 C_P)` discharges the pivot `σ₁` discs (YM3-C's
  `pivotValue_pivotJacobian_bounds`, `|β_c| ≤ 1`), the nonpivot discs and the pivot half-ball
  read of `analyticOnNhd_interactionPotentialAt_succ_of_norm_le_radius` (PotentialHolomorphy);
* `analyticOnNhd_interactionPotentialAt_succ_of_lt_pivotRadius_averageLogRadius`: the same at
  the source's radius `r₁ = r_*/40` (L38824).

This file sits above both `PotentialHolomorphy` and YM3-C's `PivotBounds`.

Owed at the actual objects (YM3-STEP-PROGRAMME): the hypotheses of II-41-50 at the step block
field (`hf`, `hM`, `hm`, `hH`), the window premises (`hV`, `hδρ`, `hgρ`) and the shift (A)
(`hshift`).
-/

@[expose] public section

noncomputable section

open Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Fintype κ]

/-- **Reduction of the holomorphy clause of II-41-79 at the radii of eq:potential-pivot-bounds**
(L38947–38956, at `n = 2`): for `C_Q ≥ 1` and `r₁ ≤ 8L`, if `|g| a < r_P° = r₃/(2 C_P)`,
`r₃ = s₃/2`, `C_P = max {C_Q, 2L²/r₁}`, then the pivot `σ₁` discs (`|β_c| ≤ 2 C_P |𝒜| ≤ 1`,
`pivotValue_pivotJacobian_bounds`), the nonpivot discs (`2 (|g| a)² ≤ 2`) and the pivot half-ball
read (`2L²r₁⁻¹ |g| a ≤ r₃/2`) of `analyticOnNhd_interactionPotentialAt_succ_of_norm_le_radius`
hold, so `𝕍^int` is holomorphic on `sup |B| ≤ a`. Owed at the actual objects
(YM3-STEP-PROGRAMME): the hypotheses of II-41-50 at the step block field (`hf`, `hM`, `hm`,
`hH`), the window premises (`hV`, `hδρ`, `hgρ`) and the shift (A) (`hshift`). -/
theorem analyticOnNhd_interactionPotentialAt_succ_of_lt_pivotRadius [Nonempty n]
    (hn : Fintype.card n = 2)
    (D : ConstructionData ι n) [NeZero D.L] (N K k : ℕ) [NeZero N] (t : ℝ) (τ : ℂ)
    (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (Y : Region ι D.L N K D.M (k + 1))
    (P : Triple ι n (BareSite ι D.L N K)) (hL : Odd D.L)
    (hN : 3 ≤ towerSize D.L N (K - (k + 1 + 1))) {r₁ s₃ CQ : ℝ} (hr₁ : 0 < r₁)
    (hs₃ : s₃ = r₁ ^ 2 / (32 * (D.L : ℝ) ^ 2))
    (hf : AnalyticOnNhd ℂ (oneStepConstraint D.L _ (stepBlockField n D.L N K (k + 1) P))
      (Metric.ball 0 r₁))
    (hM : ∀ B ∈ Metric.ball 0 r₁,
      ‖oneStepConstraint D.L _ (stepBlockField n D.L N K (k + 1) P) B‖ ≤ 1)
    (hm : ∀ c,
      IsUnit ((D.L : ℂ) • pivotCoefficient D.L _ (stepBlockField n D.L N K (k + 1) P) c))
    (hH : ∀ c,
      ‖pivotInverse D.L _ (stepBlockField n D.L N K (k + 1) P) c‖ ≤ 2 * (D.L : ℝ) ^ 2)
    (hCQ : 1 ≤ CQ) (hr₁L : r₁ ≤ 8 * D.L)
    {a δ ρ : ℝ} (ha : 0 ≤ a) (hδ : 0 ≤ δ) (hρ : 0 ≤ ρ)
    (hV : ∀ l, ‖(stepBlockField n D.L N K (k + 1) P l : Matrix n n ℂ) - 1‖ ≤ δ ∧
      ‖(↑(stepBlockField n D.L N K (k + 1) P l)⁻¹ : Matrix n n ℂ) - 1‖ ≤ δ)
    (hδρ : (Real.exp ρ * (1 + δ)) ^ (2 * (Fintype.card ι * D.L)) < 41 / 40)
    (hgr : ‖potentialCoupling t‖ * a < s₃ / 2 / (2 * max CQ (2 * (D.L : ℝ) ^ 2 / r₁)))
    (hgρ : (2 * (D.L : ℝ) ^ 2 / r₁) * (‖potentialCoupling t‖ * a) ≤ ρ)
    (hshift : ∀ W ⊆ Y, AnalyticOnNhd ℂ (fun B ↦
      (actualShift D N K (k + 1) Y P
        (potentialCoupling t • coordinateField D N K (k + 1) b Y B)
        (Set.indicator (↑W) 1)).1) {B | ‖coordinateField D N K (k + 1) b Y B‖ ≤ a}) :
    AnalyticOnNhd ℂ (interactionPotentialAt D N K (k + 1) t τ b
      (actualShift D N K (k + 1)) Y P) {B | ‖coordinateField D N K (k + 1) b Y B‖ ≤ a} := by
  have hL0 : (0 : ℝ) < D.L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne D.L))
  have hCP1 : 1 ≤ max CQ (2 * (D.L : ℝ) ^ 2 / r₁) := le_max_of_le_left hCQ
  have hCP2 : 2 * (D.L : ℝ) ^ 2 / r₁ ≤ max CQ (2 * (D.L : ℝ) ^ 2 / r₁) := le_max_right _ _
  have hs₃2 : s₃ ≤ 2 := by
    rw [hs₃, div_le_iff₀ (by positivity)]
    nlinarith
  have hs₃0 : 0 < s₃ := by rw [hs₃]; positivity
  have hga : 0 ≤ ‖potentialCoupling t‖ * a := mul_nonneg (norm_nonneg _) ha
  have hrP : s₃ / 2 / (2 * max CQ (2 * (D.L : ℝ) ^ 2 / r₁)) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  refine analyticOnNhd_interactionPotentialAt_succ_of_norm_le_radius D N K k t τ b Y P hL hN hr₁
    hs₃ hf hM hm hH ha hδ hρ hV hδρ (le_min ?_ hgρ) ?_ ?_ hshift
  · -- 2L²/r₁ · |g| a ≤ C_P |g| a < C_P r_P° = s₃/4
    have h1 := mul_le_mul_of_nonneg_right hCP2 hga
    have h2 : max CQ (2 * (D.L : ℝ) ^ 2 / r₁) * (‖potentialCoupling t‖ * a) <
        max CQ (2 * (D.L : ℝ) ^ 2 / r₁) * (s₃ / 2 / (2 * max CQ (2 * (D.L : ℝ) ^ 2 / r₁))) :=
      mul_lt_mul_of_pos_left hgr (by linarith)
    have h3 : max CQ (2 * (D.L : ℝ) ^ 2 / r₁) *
        (s₃ / 2 / (2 * max CQ (2 * (D.L : ℝ) ^ 2 / r₁))) = s₃ / 2 / 2 := by
      field_simp
    linarith
  · intro B hB c _
    have h𝒜 : ‖potentialCoupling t • coordinateField D N K (k + 1) b Y B‖ <
        s₃ / 2 / (2 * max CQ (2 * (D.L : ℝ) ^ 2 / r₁)) := by
      rw [norm_smul]
      exact (mul_le_mul_of_nonneg_left hB (norm_nonneg _)).trans_lt hgr
    obtain ⟨h1, h2, -, -⟩ := pivotValue_pivotJacobian_bounds hL hN _ hr₁ hs₃ rfl rfl rfl hf hM
      hm hH hCQ hr₁L h𝒜 c
    have hβ : ‖(pivotValue D.L _ (stepBlockField n D.L N K (k + 1) P)
        (potentialCoupling t • coordinateField D N K (k + 1) b Y B) c : Matrix n n ℂ)‖ ≤ 1 :=
      h1.trans h2
    rw [hn]
    push_cast
    nlinarith [norm_nonneg (pivotValue D.L _ (stepBlockField n D.L N K (k + 1) P)
      (potentialCoupling t • coordinateField D N K (k + 1) b Y B) c : Matrix n n ℂ)]
  · rw [hn]
    push_cast
    nlinarith

/-- **Reduction of the holomorphy clause of II-41-79 at the source's radius** `r₁ = r_*/40`
(L38824, `r_*` the radius of I-10-93, `averageLogRadius`; L38947–38956, at `n = 2`):
`analyticOnNhd_interactionPotentialAt_succ_of_lt_pivotRadius` with `r₁ ≤ 1/640 ≤ 8L`. The same
inputs are owed at the actual objects (YM3-STEP-PROGRAMME). -/
theorem analyticOnNhd_interactionPotentialAt_succ_of_lt_pivotRadius_averageLogRadius
    [Nonempty n]
    (hn : Fintype.card n = 2)
    (D : ConstructionData ι n) [NeZero D.L] (N K k : ℕ) [NeZero N] (t : ℝ) (τ : ℂ)
    (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (Y : Region ι D.L N K D.M (k + 1))
    (P : Triple ι n (BareSite ι D.L N K)) (hL : Odd D.L)
    (hN : 3 ≤ towerSize D.L N (K - (k + 1 + 1))) {r₁ s₃ CQ : ℝ}
    (hr₁ : r₁ = averageLogRadius (Fintype.card ι) D.L / 40)
    (hs₃ : s₃ = r₁ ^ 2 / (32 * (D.L : ℝ) ^ 2))
    (hf : AnalyticOnNhd ℂ (oneStepConstraint D.L _ (stepBlockField n D.L N K (k + 1) P))
      (Metric.ball 0 r₁))
    (hM : ∀ B ∈ Metric.ball 0 r₁,
      ‖oneStepConstraint D.L _ (stepBlockField n D.L N K (k + 1) P) B‖ ≤ 1)
    (hm : ∀ c,
      IsUnit ((D.L : ℂ) • pivotCoefficient D.L _ (stepBlockField n D.L N K (k + 1) P) c))
    (hH : ∀ c,
      ‖pivotInverse D.L _ (stepBlockField n D.L N K (k + 1) P) c‖ ≤ 2 * (D.L : ℝ) ^ 2)
    (hCQ : 1 ≤ CQ)
    {a δ ρ : ℝ} (ha : 0 ≤ a) (hδ : 0 ≤ δ) (hρ : 0 ≤ ρ)
    (hV : ∀ l, ‖(stepBlockField n D.L N K (k + 1) P l : Matrix n n ℂ) - 1‖ ≤ δ ∧
      ‖(↑(stepBlockField n D.L N K (k + 1) P l)⁻¹ : Matrix n n ℂ) - 1‖ ≤ δ)
    (hδρ : (Real.exp ρ * (1 + δ)) ^ (2 * (Fintype.card ι * D.L)) < 41 / 40)
    (hgr : ‖potentialCoupling t‖ * a < s₃ / 2 / (2 * max CQ (2 * (D.L : ℝ) ^ 2 / r₁)))
    (hgρ : (2 * (D.L : ℝ) ^ 2 / r₁) * (‖potentialCoupling t‖ * a) ≤ ρ)
    (hshift : ∀ W ⊆ Y, AnalyticOnNhd ℂ (fun B ↦
      (actualShift D N K (k + 1) Y P
        (potentialCoupling t • coordinateField D N K (k + 1) b Y B)
        (Set.indicator (↑W) 1)).1) {B | ‖coordinateField D N K (k + 1) b Y B‖ ≤ a}) :
    AnalyticOnNhd ℂ (interactionPotentialAt D N K (k + 1) t τ b
      (actualShift D N K (k + 1)) Y P) {B | ‖coordinateField D N K (k + 1) b Y B‖ ≤ a} := by
  have h0 := averageLogRadius_pos (Fintype.card ι) D.L
  have h1 := averageLogRadius_le (Fintype.card ι) D.L
  have hL1 : (1 : ℝ) ≤ D.L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne D.L)
  exact analyticOnNhd_interactionPotentialAt_succ_of_lt_pivotRadius hn D N K k t τ b Y P hL hN
    (by rw [hr₁]; positivity) hs₃ hf hM hm hH hCQ (by rw [hr₁]; linarith) ha hδ hρ hV hδρ hgr hgρ
    hshift

end LatticeGauge.LargeField
