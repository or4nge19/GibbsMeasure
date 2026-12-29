/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Data.Int.DiscreteIntermediateValue
public import GibbsMeasure.Mathlib.Topology.MetricSpace.Contracting.BackwardForward
public import GibbsMeasure.Model.AbelianGauge.Renormalization.Constants
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Tactic.NormNum

/-!
# Terminal tuning of a finite renormalization trajectory

This file owns scalar lemmas and induction schemes used for [CV1, Theorems C and D]
(`CVM1.tex`, lines 2766--3043); it does not state those theorems. The contraction theorem
`exists_unique_backwardForward` is not yet applied to the carrier RG map, so [CV1, Theorem A]
(exactly one controlled pair), Theorem C and Theorem D are owed at the concrete objects (ledger
row T01). Here:

* `tunedBarePair_unique` sends uniqueness of the complete controlled trajectory to uniqueness of
  the bare pair selected from it;
* `tunedMass_le_one_eighth` proves the sharp paper window from the backward `1/4`--`1/16`
  recurrence and terminal zero;
* `tunedVacuum_unique` proves that a terminal-zero scalar recursion has only one solution, and
  `tunedVacuum_eq_neg_sum` that it is the backward sum of [CV1, eq:rgfl-backward-vacuum]; and
* `tunedBarePair_controlled_of_cover` iterates the one-step cover agreement up to the smaller
  stopping level;
* the tuned trajectory as data (QED3.tex 31a47c5 L13668–13746): `tunedMassMap`,
  `tunedActivityMap` (eq:rgfl-fixed-point-map in weighted coordinates), `tunedFlowMass`,
  `tunedFlowActivity` (its fixed point, the limit of the Picard iterates from zero,
  `backwardForwardSolution`), `tunedFlowVacuum` (eq:rgfl-backward-vacuum) and `tunedBarePair`
  (`P_N(e)`); `tunedFlow_spec`, `tunedFlow_spec_rpow` and `tunedBarePair_spec` prove that under
  eq:rgfl-window-estimates they satisfy the printed eq:rgfl-tuned-bounds (reductions: the maps
  are abstract; the instance at the carrier RG step is owed, Divergences QED3-RG-FLOW).

No nonlinear RG estimate is assumed inside a definition. The one-step comparison used by the
last theorem is an explicit hypothesis; it is [CV1, Theorem B] at the concrete step map, owed
(ledger row S18), with `AbelianGauge.renormalizationStep_agree_of_agree` as its scalar plumbing.
-/

@[expose] public section

namespace AbelianGauge

/-- A unique complete trajectory selects a unique bare pair (or any other datum read from that
trajectory). -/
theorem tunedBarePair_unique {S P : Type*} (IsControlled : S → Prop) (bare : S → P)
    (h : ∃! z, IsControlled z) : ∃! p, ∃ z, IsControlled z ∧ p = bare z := by
  obtain ⟨z, hz, huniq⟩ := h
  refine ⟨bare z, ⟨z, hz, rfl⟩, ?_⟩
  rintro p ⟨z', hz', rfl⟩
  rw [huniq z' hz']

/-- **The backward mass recursion** (the scalar step behind the window `|m₀| < 1/8` of
[CV1, Theorem C]; a reduction, the recursion at the carrier RG map is owed, ledger row T01):
terminal zero and `B_j ≤ B_{j+1}/4 + 1/16` imply `B_j ≤ 1/8` at every earlier scale. -/
theorem tunedMass_le_one_eighth {m : ℕ → ℝ} {k : ℕ} (hterminal : m k = 0)
    (hstep : ∀ j < k, |m j| ≤ (1 / 4 : ℝ) * |m (j + 1)| + 1 / 16) :
    ∀ j ≤ k, |m j| ≤ 1 / 8 := by
  intro j hj
  induction hj using Nat.decreasingInduction with
  | self => simp [hterminal]
  | of_succ j hj ih =>
    calc
      |m j| ≤ (1 / 4 : ℝ) * |m (j + 1)| + 1 / 16 := hstep j hj
      _ ≤ (1 / 4 : ℝ) * (1 / 8) + 1 / 16 := by gcongr
      _ ≤ 1 / 8 := by norm_num

/-- A terminal-zero vacuum recursion is unique.  In the QED₃ flow `q=L⁻³` and
`source j = ε_v(E_j) + δε_j⁰`. -/
theorem tunedVacuum_unique {vacuum vacuum' source : ℕ → ℝ} {q : ℝ} {k : ℕ}
    (hterminal : vacuum k = 0) (hterminal' : vacuum' k = 0)
    (hstep : ∀ j < k, vacuum j = q * vacuum (j + 1) - source j)
    (hstep' : ∀ j < k, vacuum' j = q * vacuum' (j + 1) - source j) :
    ∀ j ≤ k, vacuum j = vacuum' j := by
  intro j hj
  induction hj using Nat.decreasingInduction with
  | self => rw [hterminal, hterminal']
  | of_succ j hj ih => rw [hstep j hj, hstep' j hj, ih]

/-- **The backward vacuum sum** (reduction of [CV1, eq:rgfl-backward-vacuum] of Theorem C to the
vacuum recursion; the recursion at the carrier RG map is owed, ledger row T01): if
`ε_{j+1} = L³ (ε_j + s_j)` for `j < k` (`s_j = ε_v(E_j) + δε_j⁰`, [NL1] `ε^{v,+}`) and `ε_k = 0`,
then `ε_j = -∑_{i=j}^{k-1} L^{-3(i-j)} s_i`. With `tunedVacuum_unique` it is the only solution. -/
theorem tunedVacuum_eq_neg_sum {vacuum source : ℕ → ℝ} {L : ℝ} (hL : L ≠ 0) {k : ℕ}
    (hterminal : vacuum k = 0)
    (hstep : ∀ j < k, vacuum (j + 1) = L ^ 3 * (vacuum j + source j)) :
    ∀ j ≤ k, vacuum j = -∑ i ∈ Finset.Ico j k, ((L ^ 3)⁻¹) ^ (i - j) * source i := by
  intro j hj
  induction hj using Nat.decreasingInduction with
  | self => simp [hterminal]
  | of_succ j hj ih =>
    have hL3 : L ^ 3 ≠ 0 := pow_ne_zero 3 hL
    have hv : vacuum j = (L ^ 3)⁻¹ * vacuum (j + 1) - source j := by
      rw [hstep j hj, ← mul_assoc, inv_mul_cancel₀ hL3, one_mul, add_sub_cancel_right]
    have hterm : ∀ i ∈ Finset.Ico (j + 1) k, (L ^ 3)⁻¹ * ((L ^ 3)⁻¹ ^ (i - (j + 1)) * source i) =
        (L ^ 3)⁻¹ ^ (i - j) * source i := fun i hi ↦ by
      have : i - j = i - (j + 1) + 1 := by have := (Finset.mem_Ico.1 hi).1; omega
      rw [this, pow_succ]
      ring
    rw [hv, ih, Finset.sum_eq_sum_Ico_succ_bot hj, Nat.sub_self, pow_zero, one_mul, mul_neg,
      Finset.mul_sum, Finset.sum_congr rfl hterm]
    ring

/-- **Induction scheme for [CV1, Theorem D]**: iterating one-step local agreement, the top-torus
trajectory agrees with the trajectory of every smaller covered torus up to its stopping level.
The one-step agreement `hstep` is [CV1, Theorem B] at the concrete step map, owed (ledger rows
S18, T01). -/
theorem tunedBarePair_controlled_of_cover {S₁ S₂ : Type*} (Agree : S₁ → S₂ → Prop)
    (top : ℕ → S₁) (small : ℕ → S₂) {k : ℕ} (hzero : Agree (top 0) (small 0))
    (hstep : ∀ j < k, Agree (top j) (small j) → Agree (top (j + 1)) (small (j + 1))) :
    ∀ j ≤ k, Agree (top j) (small j) := by
  intro j hj
  induction j with
  | zero => exact hzero
  | succ j ih => exact hstep j (Nat.lt_of_succ_le hj) (ih (Nat.le_of_succ_le hj))

/-! ### The printed tuned-flow bounds (current QED3.tex 31a47c5, §`sec:rg-flow`) -/

/-- **The forward activity bound** (the induction of QED3.tex 31a47c5, `prop:rgfl-continuation`
L13602–13634, eq:rgfl-activity-bound): if `A₀ = 0`, `A_{i+1} ≤ A_i/16 + 2κ_{i+1}` for `i < t`,
and `κ` is nonnegative and nondecreasing on `[0, t]`, then `A_j ≤ (32/15) κ_j` for `j ≤ t`. In the
source `A_i = ‖𝓔_i‖_i^x / e_i^{1/4-7ε}` and `κ_i = e_i^ε`; the step inequality is the normalized
size bound of `thm:rgnl-current-step`, owed at the carrier RG map (Divergences QED3-RG-FLOW). -/
theorem tunedActivity_le {A κ : ℕ → ℝ} {t : ℕ} (h0 : A 0 = 0) (hκ0 : 0 ≤ κ 0)
    (hκ : ∀ i < t, κ i ≤ κ (i + 1)) (hstep : ∀ i < t, A (i + 1) ≤ A i / 16 + 2 * κ (i + 1)) :
    ∀ j ≤ t, A j ≤ 32 / 15 * κ j := by
  intro j hj
  induction j with
  | zero => rw [h0]; linarith
  | succ j ih =>
    have hjt : j < t := Nat.lt_of_succ_le hj
    have h₁ := ih hjt.le
    have h₂ := hstep j hjt
    have h₃ := hκ j hjt
    linarith

/-- **The backward vacuum bound** (QED3.tex 31a47c5, proof of `thm:rgfl-terminal-zero-pair`,
L13710–13730, the clause `|ε_j^v| ≤ 5c_fl e_j^{1/4-6ε}` of eq:rgfl-tuned-bounds): if the vacuum
recursion `ε_{j+1} = L³(ε_j + s_j)` has terminal zero `ε_t = 0`, the sources satisfy
`|s_j| ≤ (4c + 1/48) b_j` (`|ε_v(E_j)| ≤ 4c_fl e_j^b`, `|δε_j⁰| ≤ e_j^7 ≤ e_j^b/48`) and the weights
`L^{-3} b_{j+1} ≤ b_j/16` (`L^{-23/8-3ε} ≤ 1/16`), with `c ≥ 1`, then `|ε_j| ≤ 5c b_j`. A
reduction: the source bounds at the carrier RG map are owed (Divergences QED3-RG-FLOW). -/
theorem abs_tunedVacuum_le {vacuum source b : ℕ → ℝ} {L c : ℝ} {t : ℕ} (hL : 0 < L)
    (hc : 1 ≤ c) (hb : ∀ j ≤ t, 0 ≤ b j) (hterminal : vacuum t = 0)
    (hstep : ∀ j < t, vacuum (j + 1) = L ^ 3 * (vacuum j + source j))
    (hsource : ∀ j < t, |source j| ≤ (4 * c + 1 / 48) * b j)
    (hratio : ∀ j < t, (L ^ 3)⁻¹ * b (j + 1) ≤ b j / 16) :
    ∀ j ≤ t, |vacuum j| ≤ 5 * c * b j := by
  intro j hj
  induction hj using Nat.decreasingInduction with
  | self =>
    rw [hterminal, abs_zero]
    exact mul_nonneg (by linarith) (hb t le_rfl)
  | of_succ j hj ih =>
    have hL3 : L ^ 3 ≠ 0 := pow_ne_zero 3 hL.ne'
    have hL3pos : 0 < (L ^ 3)⁻¹ := inv_pos.2 (pow_pos hL 3)
    have hv : vacuum j = (L ^ 3)⁻¹ * vacuum (j + 1) - source j := by
      rw [hstep j hj, ← mul_assoc, inv_mul_cancel₀ hL3, one_mul, add_sub_cancel_right]
    have hbj := hb j hj.le
    have h₁ : |vacuum j| ≤ (L ^ 3)⁻¹ * |vacuum (j + 1)| + |source j| := by
      rw [hv]
      calc |(L ^ 3)⁻¹ * vacuum (j + 1) - source j|
          ≤ |(L ^ 3)⁻¹ * vacuum (j + 1)| + |source j| := abs_sub _ _
        _ = (L ^ 3)⁻¹ * |vacuum (j + 1)| + |source j| := by rw [abs_mul, abs_of_pos hL3pos]
    have h₂ : (L ^ 3)⁻¹ * |vacuum (j + 1)| ≤ 5 * c * (b j / 16) := by
      calc (L ^ 3)⁻¹ * |vacuum (j + 1)| ≤ (L ^ 3)⁻¹ * (5 * c * b (j + 1)) :=
            mul_le_mul_of_nonneg_left ih hL3pos.le
        _ = 5 * c * ((L ^ 3)⁻¹ * b (j + 1)) := by ring
        _ ≤ 5 * c * (b j / 16) := mul_le_mul_of_nonneg_left (hratio j hj) (by linarith)
    have h₃ := hsource j hj
    have h₄ : 0 ≤ (c - 1) * b j := mul_nonneg (by linarith) hbj
    linarith

/-- **The summable charge** (QED3.tex 31a47c5, `eq:rgfl-summable-charge`, L13591–13596, its first
inequality): if `0 ≤ θ < 1`, `0 ≤ κ_0` and `κ_j ≤ θ κ_{j+1}` for `j < t` (`κ_j = e_j^ε`,
`θ = L^{-ε/2}`, since `e_{j+1} = √L e_j`), then `∑_{j ≤ t} κ_j ≤ κ_t / (1 - θ)`. -/
theorem sum_range_le_div_one_sub {κ : ℕ → ℝ} {θ : ℝ} {t : ℕ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hκ0 : 0 ≤ κ 0) (hκ : ∀ j < t, κ j ≤ θ * κ (j + 1)) :
    ∑ j ∈ Finset.range (t + 1), κ j ≤ κ t / (1 - θ) := by
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ1
  suffices h : ∀ k ≤ t, ∑ j ∈ Finset.range (k + 1), κ j ≤ κ k / (1 - θ) from h t le_rfl
  intro k hk
  induction k with
  | zero =>
    rw [Finset.sum_range_one, le_div_iff₀ h1θ]
    nlinarith [mul_nonneg hκ0 hθ0]
  | succ k ih =>
    have h₁ := ih (Nat.le_of_succ_le hk)
    have h₂ := hκ k (Nat.lt_of_succ_le hk)
    rw [Finset.sum_range_succ]
    calc ∑ j ∈ Finset.range (k + 1), κ j + κ (k + 1) ≤ κ k / (1 - θ) + κ (k + 1) := by linarith
      _ ≤ θ * κ (k + 1) / (1 - θ) + κ (k + 1) := by gcongr
      _ = κ (k + 1) / (1 - θ) := by field_simp; ring

section TerminalZeroPair

variable {A : ℕ → Type*} [∀ j, NormedAddCommGroup (A j)] [∀ j, NormedSpace ℝ (A j)]
  [∀ j, CompleteSpace (A j)]

/-- **The normalized backward mass map** of eq:rgfl-fixed-point-map (QED3.tex 31a47c5
L13680–13687) in the weighted coordinates `μ = m / w_j^m`, `ε = E / w_j^E`:
`(μ, ε) ↦ (L⁻¹ w_{j+1}^m μ - m(w_j^E ε)) / w_j^m`, for the extracted mass `m(E) = mE j E`. -/
noncomputable def tunedMassMap (L : ℝ) (wm wE : ℕ → ℝ) (mE : ∀ j, A j → ℝ) (j : ℕ) (μ : ℝ)
    (ε : A j) : ℝ :=
  (L⁻¹ * (wm (j + 1) * μ) - mE j (wE j • ε)) / wm j

/-- **The normalized forward activity map** of eq:rgfl-fixed-point-map:
`(μ, ε) ↦ (w_{j+1}^E)⁻¹ Φ_j(w_j^m μ, w_j^E ε)`, for the outgoing activity `Φ_j`. -/
noncomputable def tunedActivityMap (wm wE : ℕ → ℝ) (Φ : ∀ j, ℝ → A j → A (j + 1)) (j : ℕ)
    (μ : ℝ) (ε : A j) : A (j + 1) :=
  (wE (j + 1))⁻¹ • Φ j (wm j * μ) (wE j • ε)

/-- **The tuned masses** `m_j` (`j ≤ t`) of `thm:rgfl-terminal-zero-pair` (QED3.tex 31a47c5
L13668–13696): the mass coordinates of the fixed point of eq:rgfl-fixed-point-map, defined as the
limit of its Picard iterates from zero (`backwardForwardSolution`), read back with the weights;
`0` beyond the stop `t`. Under eq:rgfl-window-estimates it is the unique fixed point
(`tunedFlow_spec`). -/
noncomputable def tunedFlowMass (t : ℕ) (L : ℝ) (wm wE : ℕ → ℝ) (mE : ∀ j, A j → ℝ)
    (Φ : ∀ j, ℝ → A j → A (j + 1)) (j : ℕ) : ℝ :=
  wm j * (if h : j < t + 1 then (backwardForwardSolution (M := fun _ ↦ ℝ) (A := A) (k := t)
    (tunedMassMap L wm wE mE) (tunedActivityMap wm wE Φ)).1 ⟨j, h⟩ else 0)

/-- **The tuned activities** `E_j` (`j ≤ t`) of `thm:rgfl-terminal-zero-pair`: the activity
coordinates of the same fixed point (`tunedFlowMass`), read back with the weights. -/
noncomputable def tunedFlowActivity (t : ℕ) (L : ℝ) (wm wE : ℕ → ℝ) (mE : ∀ j, A j → ℝ)
    (Φ : ∀ j, ℝ → A j → A (j + 1)) (j : ℕ) : A j :=
  wE j • (if h : j < t + 1 then (backwardForwardSolution (M := fun _ ↦ ℝ) (A := A) (k := t)
    (tunedMassMap L wm wE mE) (tunedActivityMap wm wE Φ)).2 ⟨j, h⟩ else 0)

/-- **The tuned trajectory solves the terminal-zero problem** (reduction of
`thm:rgfl-terminal-zero-pair` to eq:rgfl-window-estimates, QED3.tex 31a47c5 L13647–13730, the mass
and activity clauses; NOT the source statement, the maps are abstract): under the hypotheses of
`exists_tunedPair_of_windowEstimates`, the defined `tunedFlowMass`, `tunedFlowActivity` satisfy
`m_t = 0`, `E_0 = 0`, the backward mass and forward activity equations, `|m_j| ≤ w_j^m/8` and
`‖E_j‖ ≤ (32/15) κ_j w_j^E`. -/
theorem tunedFlow_spec {t : ℕ} {L c : ℝ} {wm wE κ : ℕ → ℝ}
    (mE : ∀ j, A j → ℝ) (Φ : ∀ j, ℝ → A j → A (j + 1)) (hL : 0 < L)
    (hwm : ∀ j ≤ t, 0 < wm j) (hwE : ∀ j ≤ t, 0 < wE j)
    (hκ0 : ∀ j ≤ t, 0 ≤ κ j) (hκ : ∀ j < t, κ j ≤ κ (j + 1))
    (hcκ : ∀ j ≤ t, c * κ j ≤ 1 / 16) (h2κ : ∀ j ≤ t, 2 * κ j ≤ 1 / 16)
    (hratio : ∀ j < t, L⁻¹ * wm (j + 1) ≤ wm j / 4) (hmE0 : ∀ j < t, mE j 0 = 0)
    (hmE : ∀ j < t, ∀ E E' : A j, ‖E‖ ≤ wE j → ‖E'‖ ≤ wE j →
      |mE j E - mE j E'| ≤ c * κ j * wm j * (‖E - E'‖ / wE j))
    (hΦ : ∀ j < t, ∀ (m : ℝ) (E : A j), |m| ≤ wm j → ‖E‖ ≤ wE j →
      ‖Φ j m E‖ ≤ wE (j + 1) * (‖E‖ / wE j / 16 + 2 * κ (j + 1)))
    (hΦ' : ∀ j < t, ∀ (m m' : ℝ) (E E' : A j), |m| ≤ wm j → |m'| ≤ wm j → ‖E‖ ≤ wE j →
      ‖E'‖ ≤ wE j → ‖Φ j m E - Φ j m' E'‖ ≤
        wE (j + 1) * (‖E - E'‖ / wE j / 16 + κ (j + 1) * (|m - m'| / wm j + ‖E - E'‖ / wE j))) :
    tunedFlowMass t L wm wE mE Φ t = 0 ∧ tunedFlowActivity t L wm wE mE Φ 0 = 0 ∧
      (∀ j < t, tunedFlowMass t L wm wE mE Φ j =
          L⁻¹ * tunedFlowMass t L wm wE mE Φ (j + 1) - mE j (tunedFlowActivity t L wm wE mE Φ j) ∧
        tunedFlowActivity t L wm wE mE Φ (j + 1) =
          Φ j (tunedFlowMass t L wm wE mE Φ j) (tunedFlowActivity t L wm wE mE Φ j)) ∧
      ∀ j ≤ t, |tunedFlowMass t L wm wE mE Φ j| ≤ wm j / 8 ∧
        ‖tunedFlowActivity t L wm wE mE Φ j‖ ≤ 32 / 15 * κ j * wE j := by
  -- the scaled vectors stay in the unit windows
  have hsE : ∀ j ≤ t, ∀ ε : A j, ‖wE j • ε‖ = wE j * ‖ε‖ := fun j hj ε ↦ by
    rw [norm_smul, Real.norm_of_nonneg (hwE j hj).le]
  have hsE' : ∀ j ≤ t, ∀ ε ε' : A j, ‖wE j • ε - wE j • ε'‖ / wE j = ‖ε - ε'‖ := fun j hj ε ε' ↦ by
    rw [← smul_sub, hsE j hj, mul_div_cancel_left₀ _ (hwE j hj).ne']
  have hwinE : ∀ j ≤ t, ∀ ε : A j, ‖ε‖ ≤ 1 → ‖wE j • ε‖ ≤ wE j := fun j hj ε hε ↦ by
    rw [hsE j hj]; nlinarith [hwE j hj]
  have hwinm : ∀ j ≤ t, ∀ μ : ℝ, |μ| ≤ 1 → |wm j * μ| ≤ wm j := fun j hj μ hμ ↦ by
    rw [abs_mul, abs_of_pos (hwm j hj)]; nlinarith [hwm j hj]
  obtain ⟨f, hf, hfdef⟩ : ∃ f : ∀ j, ℝ → A j → ℝ,
      (∀ j μ ε, f j μ ε = (L⁻¹ * (wm (j + 1) * μ) - mE j (wE j • ε)) / wm j) ∧
        f = tunedMassMap L wm wE mE :=
    ⟨_, fun _ _ _ ↦ rfl, rfl⟩
  obtain ⟨g, hg, hgdef⟩ : ∃ g : ∀ j, ℝ → A j → A (j + 1),
      (∀ j μ ε, g j μ ε = (wE (j + 1))⁻¹ • Φ j (wm j * μ) (wE j • ε)) ∧
        g = tunedActivityMap wm wE Φ :=
    ⟨_, fun _ _ _ ↦ rfl, rfl⟩
  -- the mass coordinate: `|f| ≤ |μ|/4 + 1/16` and Lipschitz constant `(1/4, 1/16)`
  have hLw : ∀ j < t, ∀ x : ℝ, |L⁻¹ * (wm (j + 1) * x)| ≤ wm j / 4 * |x| := fun j hj x ↦ by
    rw [← mul_assoc, abs_mul, abs_of_nonneg (mul_nonneg (inv_pos.2 hL).le (hwm _ hj).le)]
    exact mul_le_mul_of_nonneg_right (hratio j hj) (abs_nonneg _)
  have hmEw : ∀ j < t, ∀ ε ε' : A j, ‖ε‖ ≤ 1 → ‖ε'‖ ≤ 1 →
      |mE j (wE j • ε) - mE j (wE j • ε')| ≤ wm j / 16 * ‖ε - ε'‖ := fun j hj ε ε' hε hε' ↦ by
    refine (hmE j hj _ _ (hwinE j hj.le ε hε) (hwinE j hj.le ε' hε')).trans ?_
    rw [hsE' j hj.le]
    have := hcκ j hj.le
    have h0 := hwm j hj.le
    have h1 : c * κ j * wm j ≤ 1 / 16 * wm j := mul_le_mul_of_nonneg_right this h0.le
    nlinarith [norm_nonneg (ε - ε')]
  have hfbound : ∀ j < t, ∀ (μ : ℝ) (ε : A j), ‖ε‖ ≤ 1 → |f j μ ε| ≤ |μ| / 4 + 1 / 16 := by
    intro j hj μ ε hε
    have h0 := hwm j hj.le
    have h2 := hmEw j hj ε 0 hε (by simp)
    rw [smul_zero, hmE0 j hj, sub_zero, sub_zero] at h2
    rw [hf, abs_div, abs_of_pos h0, div_le_iff₀ h0]
    have h3 := abs_sub (L⁻¹ * (wm (j + 1) * μ)) (mE j (wE j • ε))
    have h4 := hLw j hj μ
    nlinarith
  have hflip : ∀ j < t, ∀ (μ μ' : ℝ) (ε ε' : A j), ‖ε‖ ≤ 1 → ‖ε'‖ ≤ 1 →
      |f j μ ε - f j μ' ε'| ≤ |μ - μ'| / 4 + ‖ε - ε'‖ / 16 := by
    intro j hj μ μ' ε ε' hε hε'
    have h0 := hwm j hj.le
    have h2 := hmEw j hj ε ε' hε hε'
    have h4 := hLw j hj (μ - μ')
    have hnum : f j μ ε - f j μ' ε' = (L⁻¹ * (wm (j + 1) * (μ - μ')) -
        (mE j (wE j • ε) - mE j (wE j • ε'))) / wm j := by
      rw [hf, hf, ← sub_div]; congr 1; ring
    rw [hnum, abs_div, abs_of_pos h0, div_le_iff₀ h0]
    have h3 := abs_sub (L⁻¹ * (wm (j + 1) * (μ - μ'))) (mE j (wE j • ε) - mE j (wE j • ε'))
    nlinarith
  -- the activity coordinate
  have hgbound : ∀ j < t, ∀ (μ : ℝ) (ε : A j), |μ| ≤ 1 → ‖ε‖ ≤ 1 →
      ‖g j μ ε‖ ≤ ‖ε‖ / 16 + 2 * κ (j + 1) := by
    intro j hj μ ε hμ hε
    have h1 := hwE (j + 1) hj
    rw [hg, norm_smul, norm_inv, Real.norm_of_nonneg h1.le, inv_mul_le_iff₀ h1]
    have h2 := hΦ j hj _ _ (hwinm j hj.le μ hμ) (hwinE j hj.le ε hε)
    rwa [hsE j hj.le, mul_div_cancel_left₀ _ (hwE j hj.le).ne'] at h2
  have hglip : ∀ j < t, ∀ (μ μ' : ℝ) (ε ε' : A j), |μ| ≤ 1 → |μ'| ≤ 1 → ‖ε‖ ≤ 1 → ‖ε'‖ ≤ 1 →
      ‖g j μ ε - g j μ' ε'‖ ≤ ‖ε - ε'‖ / 16 + κ (j + 1) * (|μ - μ'| + ‖ε - ε'‖) := by
    intro j hj μ μ' ε ε' hμ hμ' hε hε'
    have h1 := hwE (j + 1) hj
    rw [hg, hg, ← smul_sub, norm_smul, norm_inv, Real.norm_of_nonneg h1.le,
      inv_mul_le_iff₀ h1]
    have h2 := hΦ' j hj _ _ _ _ (hwinm j hj.le μ hμ) (hwinm j hj.le μ' hμ')
      (hwinE j hj.le ε hε) (hwinE j hj.le ε' hε')
    have hm : |wm j * μ - wm j * μ'| / wm j = |μ - μ'| := by
      rw [← mul_sub, abs_mul, abs_of_pos (hwm j hj.le), mul_div_cancel_left₀ _ (hwm j hj.le).ne']
    rwa [hsE' j hj.le, hm] at h2
  obtain ⟨z, hz⟩ : ∃ z, z = backwardForwardSolution (M := fun _ ↦ ℝ) (A := A) (k := t) f g :=
    ⟨_, rfl⟩
  obtain ⟨hzb, hzt, hz0, hzrec⟩ := hz ▸ backwardForwardSolution_spec (M := fun _ ↦ ℝ) (A := A)
    (k := t) f g (θ := 5 / 16) (by norm_num) (by norm_num)
    (fun i μ ε hμ hε ↦ by
      change |μ| ≤ 1 at hμ
      change |f i μ ε| ≤ 1
      have := hfbound i i.2 μ ε hε
      linarith)
    (fun i μ ε hμ hε ↦ by
      change |μ| ≤ 1 at hμ
      have := hgbound i i.2 μ ε hμ hε
      have := h2κ ((i : ℕ) + 1) i.2
      linarith)
    (fun i μ μ' ε ε' _ _ hε hε' ↦ by
      change |f i μ ε - f i μ' ε'| ≤ 5 / 16 * max |μ - μ'| ‖ε - ε'‖
      have := hflip i i.2 μ μ' ε ε' hε hε'
      have := le_max_left |μ - μ'| ‖ε - ε'‖
      have := le_max_right |μ - μ'| ‖ε - ε'‖
      linarith)
    (fun i μ μ' ε ε' hμ hμ' hε hε' ↦ by
      change |μ| ≤ 1 at hμ
      change |μ'| ≤ 1 at hμ'
      change ‖g i μ ε - g i μ' ε'‖ ≤ 5 / 16 * max |μ - μ'| ‖ε - ε'‖
      have h₁ := hglip i i.2 μ μ' ε ε' hμ hμ' hε hε'
      have h₂ := le_max_left |μ - μ'| ‖ε - ε'‖
      have h₃ := le_max_right |μ - μ'| ‖ε - ε'‖
      have h₄ : κ (i + 1) * (|μ - μ'| + ‖ε - ε'‖) ≤ κ (i + 1) * (2 * max |μ - μ'| ‖ε - ε'‖) :=
        mul_le_mul_of_nonneg_left (by linarith) (hκ0 _ i.2)
      have h₅ : 2 * κ (i + 1) * max |μ - μ'| ‖ε - ε'‖ ≤ 1 / 16 * max |μ - μ'| ‖ε - ε'‖ :=
        mul_le_mul_of_nonneg_right (h2κ _ i.2) ((abs_nonneg _).trans h₂)
      have h₆ := (abs_nonneg (μ - μ')).trans h₂
      linarith)
  -- read the solution on `ℕ`
  obtain ⟨ν, hν, hνdef⟩ : ∃ ν : ℕ → ℝ, (∀ j (h : j < t + 1), ν j = z.1 ⟨j, h⟩) ∧
      ν = fun j ↦ if h : j < t + 1 then z.1 ⟨j, h⟩ else 0 :=
    ⟨_, fun j h ↦ dite_eq_left h, rfl⟩
  obtain ⟨ε, hε, hεdef⟩ : ∃ ε : ∀ j, A j, (∀ j (h : j < t + 1), ε j = z.2 ⟨j, h⟩) ∧
      ε = fun j ↦ if h : j < t + 1 then z.2 ⟨j, h⟩ else 0 :=
    ⟨_, fun j h ↦ dite_eq_left h, rfl⟩
  have hνb : ∀ j ≤ t, |ν j| ≤ 1 := fun j hj ↦ by
    rw [hν j (Nat.lt_succ_of_le hj)]; exact (hzb ⟨j, _⟩).1
  have hεb : ∀ j ≤ t, ‖ε j‖ ≤ 1 := fun j hj ↦ by
    rw [hε j (Nat.lt_succ_of_le hj)]; exact (hzb ⟨j, _⟩).2
  have hνt : ν t = 0 := by rw [hν t (Nat.lt_succ_self t)]; exact hzt
  have hε0 : ε 0 = 0 := by rw [hε 0 (Nat.succ_pos t)]; exact hz0
  have hνrec : ∀ j < t, ν j = f j (ν (j + 1)) (ε j) := fun j hj ↦ by
    rw [hν j (by omega), hν (j + 1) (by omega), hε j (by omega)]
    exact (hzrec ⟨j, hj⟩).1
  have hεrec : ∀ j < t, ε (j + 1) = g j (ν j) (ε j) := fun j hj ↦ by
    rw [hν j (by omega), hε (j + 1) (by omega), hε j (by omega)]
    exact (hzrec ⟨j, hj⟩).2
  have hmass : ∀ j ≤ t, |ν j| ≤ 1 / 8 := tunedMass_le_one_eighth hνt fun j hj ↦ by
    rw [hνrec j hj]
    have := hfbound j hj (ν (j + 1)) (ε j) (hεb j hj.le)
    linarith
  have hact : ∀ j ≤ t, ‖ε j‖ ≤ 32 / 15 * κ j :=
    tunedActivity_le (A := fun j ↦ ‖ε j‖) (by simp [hε0]) (hκ0 0 (Nat.zero_le _)) hκ
      fun j hj ↦ by
        show ‖ε (j + 1)‖ ≤ ‖ε j‖ / 16 + 2 * κ (j + 1)
        rw [hεrec j hj]
        exact hgbound j hj _ _ (hνb j hj.le) (hεb j hj.le)
  have hmdef : tunedFlowMass t L wm wE mE Φ = fun j ↦ wm j * ν j := by
    rw [hνdef, hz, hfdef, hgdef]
    rfl
  have hEdef : tunedFlowActivity t L wm wE mE Φ = fun j ↦ wE j • ε j := by
    rw [hεdef, hz, hfdef, hgdef]
    rfl
  rw [hmdef, hEdef]
  refine ⟨by simp [hνt], by simp [hε0], fun j hj ↦ ⟨?_, ?_⟩, fun j hj ↦ ⟨?_, ?_⟩⟩
  · dsimp only
    rw [hνrec j hj, hf, mul_div_cancel₀ _ (hwm j hj.le).ne']
  · dsimp only
    rw [hεrec j hj, hg, smul_inv_smul₀ (hwE (j + 1) hj).ne']
  · dsimp only
    rw [abs_mul, abs_of_pos (hwm j hj)]
    nlinarith [hmass j hj, hwm j hj]
  · dsimp only
    rw [hsE j hj]
    nlinarith [hact j hj, hwE j hj]

/-- **Reduction of `thm:rgfl-terminal-zero-pair` to `eq:rgfl-window-estimates`** (QED3.tex
31a47c5, L13647–13730: the mass and activity clauses; NOT the source statement, the maps are
abstract). Let `m(E) = mE j E` be the extracted mass and `Φ_j(m, E)` the outgoing activity of
level `j < t` on a real normed activity space `A j`, with weights `w_j^m = wm j`, `w_j^E = wE j`
and `κ_j` (`e_j^{3/4-8ε}`, `e_j^{1/4-7ε}`, `e_j^ε` in the source). Assume the window estimates of
the source on the unit windows `|m| ≤ w_j^m`, `‖E‖ ≤ w_j^E`: `L⁻¹ w_{j+1}^m ≤ w_j^m/4`,
`m(0) = 0`, `|m(E) - m(Ẽ)| ≤ c κ_j w_j^m d_E`,
`‖Φ_j(m, E)‖ ≤ w_{j+1}^E (‖E‖/(16 w_j^E) + 2κ_{j+1})` and
`‖Φ_j(m, E) - Φ_j(m̃, Ẽ)‖ ≤ w_{j+1}^E (d_E/16 + κ_{j+1}(d_m + d_E))`, together with
`c κ_j ≤ 1/16`, `2κ_j ≤ 1/16` (eq:rgfl-summable-charge) and `κ` nondecreasing. Then the backward
mass equation `m_j = L⁻¹ m_{j+1} - m(E_j)`, `m_t = 0`, and the forward activity equation
`E_{j+1} = Φ_j(m_j, E_j)`, `E_0 = 0`, have a solution (Banach's theorem for the contraction
`5/16`, `exists_unique_backwardForward`) with the printed bounds `|m_j| ≤ w_j^m/8` and
`‖E_j‖ ≤ (32/15) κ_j w_j^E` (`≤ 4e_j^{1/4-6ε}`). At level zero the source has `E₀ = 0` and no
step estimate for a nonzero incoming activity: instantiate with `A 0` the zero space. The instance
at the carrier RG step map is owed (Divergences QED3-RG-FLOW); the vacuum clause is
`abs_tunedVacuum_le`. -/
theorem exists_tunedPair_of_windowEstimates {t : ℕ} {L c : ℝ} {wm wE κ : ℕ → ℝ}
    (mE : ∀ j, A j → ℝ) (Φ : ∀ j, ℝ → A j → A (j + 1)) (hL : 0 < L)
    (hwm : ∀ j ≤ t, 0 < wm j) (hwE : ∀ j ≤ t, 0 < wE j)
    (hκ0 : ∀ j ≤ t, 0 ≤ κ j) (hκ : ∀ j < t, κ j ≤ κ (j + 1))
    (hcκ : ∀ j ≤ t, c * κ j ≤ 1 / 16) (h2κ : ∀ j ≤ t, 2 * κ j ≤ 1 / 16)
    (hratio : ∀ j < t, L⁻¹ * wm (j + 1) ≤ wm j / 4) (hmE0 : ∀ j < t, mE j 0 = 0)
    (hmE : ∀ j < t, ∀ E E' : A j, ‖E‖ ≤ wE j → ‖E'‖ ≤ wE j →
      |mE j E - mE j E'| ≤ c * κ j * wm j * (‖E - E'‖ / wE j))
    (hΦ : ∀ j < t, ∀ (m : ℝ) (E : A j), |m| ≤ wm j → ‖E‖ ≤ wE j →
      ‖Φ j m E‖ ≤ wE (j + 1) * (‖E‖ / wE j / 16 + 2 * κ (j + 1)))
    (hΦ' : ∀ j < t, ∀ (m m' : ℝ) (E E' : A j), |m| ≤ wm j → |m'| ≤ wm j → ‖E‖ ≤ wE j →
      ‖E'‖ ≤ wE j → ‖Φ j m E - Φ j m' E'‖ ≤
        wE (j + 1) * (‖E - E'‖ / wE j / 16 + κ (j + 1) * (|m - m'| / wm j + ‖E - E'‖ / wE j))) :
    ∃ (m : ℕ → ℝ) (E : ∀ j, A j), m t = 0 ∧ E 0 = 0 ∧
      (∀ j < t, m j = L⁻¹ * m (j + 1) - mE j (E j) ∧ E (j + 1) = Φ j (m j) (E j)) ∧
      ∀ j ≤ t, |m j| ≤ wm j / 8 ∧ ‖E j‖ ≤ 32 / 15 * κ j * wE j :=
  ⟨_, _, tunedFlow_spec mE Φ hL hwm hwE hκ0 hκ hcκ h2κ hratio hmE0 hmE hΦ hΦ'⟩

/-- **The tuned trajectory at the printed weights** (reduction of `thm:rgfl-terminal-zero-pair`
to eq:rgfl-window-estimates, QED3.tex 31a47c5 L13647–13730; NOT the source statement, the maps are
abstract): under the hypotheses of `exists_tunedPair_of_windowEstimates_rpow`, the defined
`tunedFlowMass`, `tunedFlowActivity` at `w_j^m = e_j^{3/4-8ε}`, `w_j^E = e_j^{1/4-7ε}` solve the
terminal-zero problem with the printed `|m_j| ≤ ⅛ e_j^{3/4-8ε}`, `‖E_j‖ ≤ 4 e_j^{1/4-6ε}`, and the
consequence `(c_fl + 2) e_j^ε ≤ 1/16` of eq:rgfl-summable-charge (L13591–13600). -/
theorem tunedFlow_spec_rpow {t : ℕ} {L c ε : ℝ} {e : ℕ → ℝ}
    (mE : ∀ j, A j → ℝ) (Φ : ∀ j, ℝ → A j → A (j + 1)) (hL : 1 < L)
    (hL58 : L ^ (-5 / 8 : ℝ) ≤ 1 / 4) (hc : 1 ≤ c) (hε : 0 < ε)
    (he : ∀ j ≤ t, 0 < e j) (hrun : ∀ j < t, e (j + 1) = Real.sqrt L * e j)
    (hcharge : (c + 2) * e t ^ ε ≤ (1 - L ^ (-ε / 2)) / 16) (hmE0 : ∀ j < t, mE j 0 = 0)
    (hmE : ∀ j < t, ∀ E E' : A j, ‖E‖ ≤ e j ^ (1 / 4 - 7 * ε) → ‖E'‖ ≤ e j ^ (1 / 4 - 7 * ε) →
      |mE j E - mE j E'| ≤
        c * e j ^ ε * e j ^ (3 / 4 - 8 * ε) * (‖E - E'‖ / e j ^ (1 / 4 - 7 * ε)))
    (hΦ : ∀ j < t, ∀ (m : ℝ) (E : A j), |m| ≤ e j ^ (3 / 4 - 8 * ε) →
      ‖E‖ ≤ e j ^ (1 / 4 - 7 * ε) → ‖Φ j m E‖ ≤
        e (j + 1) ^ (1 / 4 - 7 * ε) * (‖E‖ / e j ^ (1 / 4 - 7 * ε) / 16 + 2 * e (j + 1) ^ ε))
    (hΦ' : ∀ j < t, ∀ (m m' : ℝ) (E E' : A j), |m| ≤ e j ^ (3 / 4 - 8 * ε) →
      |m'| ≤ e j ^ (3 / 4 - 8 * ε) → ‖E‖ ≤ e j ^ (1 / 4 - 7 * ε) →
      ‖E'‖ ≤ e j ^ (1 / 4 - 7 * ε) → ‖Φ j m E - Φ j m' E'‖ ≤ e (j + 1) ^ (1 / 4 - 7 * ε) *
        (‖E - E'‖ / e j ^ (1 / 4 - 7 * ε) / 16 + e (j + 1) ^ ε *
          (|m - m'| / e j ^ (3 / 4 - 8 * ε) + ‖E - E'‖ / e j ^ (1 / 4 - 7 * ε)))) :
    let m := tunedFlowMass t L (fun j ↦ e j ^ (3 / 4 - 8 * ε)) (fun j ↦ e j ^ (1 / 4 - 7 * ε))
      mE Φ
    let E := tunedFlowActivity t L (fun j ↦ e j ^ (3 / 4 - 8 * ε))
      (fun j ↦ e j ^ (1 / 4 - 7 * ε)) mE Φ
    m t = 0 ∧ E 0 = 0 ∧
      (∀ j < t, m j = L⁻¹ * m (j + 1) - mE j (E j) ∧ E (j + 1) = Φ j (m j) (E j)) ∧
      ∀ j ≤ t, |m j| ≤ 1 / 8 * e j ^ (3 / 4 - 8 * ε) ∧ ‖E j‖ ≤ 4 * e j ^ (1 / 4 - 6 * ε) ∧
        (c + 2) * e j ^ ε ≤ 1 / 16 := by
  intro m E
  dsimp only [m, E]
  have hL0 : 0 < L := by linarith
  have hθ0 : 0 ≤ L ^ (-ε / 2) := Real.rpow_nonneg hL0.le _
  have hθ1 : L ^ (-ε / 2) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hL (by linarith)
  have hκ0 : ∀ j ≤ t, 0 ≤ e j ^ ε := fun j hj ↦ Real.rpow_nonneg (he j hj).le _
  have hκθ : ∀ j < t, e j ^ ε ≤ L ^ (-ε / 2) * e (j + 1) ^ ε := fun j hj ↦ by
    rw [hrun j hj]
    exact (rpow_eq_rpow_neg_mul_rpow_sqrt_mul hL0 (he j hj.le).le ε).le
  have hsum := sum_range_le_div_one_sub (κ := fun j ↦ e j ^ ε) hθ0 hθ1 (hκ0 0 (Nat.zero_le _))
    hκθ
  have hκ16 : ∀ j ≤ t, (c + 2) * e j ^ ε ≤ 1 / 16 := fun j hj ↦ by
    have h1 : e j ^ ε ≤ ∑ i ∈ Finset.range (t + 1), e i ^ ε :=
      Finset.single_le_sum (f := fun i ↦ e i ^ ε)
        (fun i hi ↦ hκ0 i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))
        (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
    have h2 : e t ^ ε / (1 - L ^ (-ε / 2)) ≤ 1 / (16 * (c + 2)) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have h3 : e j ^ ε ≤ 1 / (16 * (c + 2)) := (h1.trans hsum).trans h2
    rw [le_div_iff₀ (by linarith)] at h3
    linarith
  obtain ⟨hmt, hE0, hrec, hbd⟩ := tunedFlow_spec
    (wm := fun j ↦ e j ^ (3 / 4 - 8 * ε)) (wE := fun j ↦ e j ^ (1 / 4 - 7 * ε))
    (κ := fun j ↦ e j ^ ε) mE Φ hL0
    (fun j hj ↦ Real.rpow_pos_of_pos (he j hj) _) (fun j hj ↦ Real.rpow_pos_of_pos (he j hj) _)
    hκ0 (fun j hj ↦ (hκθ j hj).trans (mul_le_of_le_one_left (hκ0 _ hj) hθ1.le))
    (fun j hj ↦ by
      show c * e j ^ ε ≤ 1 / 16
      have := hκ16 j hj; have := hκ0 j hj; nlinarith)
    (fun j hj ↦ by
      show 2 * e j ^ ε ≤ 1 / 16
      have := hκ16 j hj; have := hκ0 j hj; nlinarith)
    (fun j hj ↦ by
      show L⁻¹ * e (j + 1) ^ (3 / 4 - 8 * ε) ≤ e j ^ (3 / 4 - 8 * ε) / 4
      rw [hrun j hj]
      exact inv_mul_massWindow_le hL.le (he j hj.le).le hε.le hL58)
    hmE0 hmE hΦ hΦ'
  refine ⟨hmt, hE0, hrec, fun j hj ↦ ⟨?_, ?_, hκ16 j hj⟩⟩
  · have h := (hbd j hj).1
    linarith
  · have h1 := (hbd j hj).2
    have h2 : e j ^ ε * e j ^ (1 / 4 - 7 * ε) = e j ^ (1 / 4 - 6 * ε) := by
      rw [← Real.rpow_add (he j hj)]
      congr 1
      ring
    have h3 := Real.rpow_nonneg (he j hj).le (1 / 4 - 6 * ε)
    nlinarith

/-- **`thm:rgfl-terminal-zero-pair` at the printed weights, reduced to `eq:rgfl-window-estimates`**
(QED3.tex 31a47c5 L13647–13730, the mass and activity clauses of eq:rgfl-tuned-bounds; NOT the
source statement, the maps are abstract). The running charges `e_{j+1} = √L e_j`
(`eq:rgfl-physical-scales`), the weights `w_j^m = e_j^{3/4-8ε}`, `w_j^E = e_j^{1/4-7ε}`, the
scale condition `L^{-5/8} ≤ 1/4` (L13378) and the charge condition
`(c_fl + 2) e_t^ε ≤ (1 - L^{-ε/2})/16` at the stop (the last line of eq:rgfl-scale-smallness at
`v = -log e_t`, L13369–13370) discharge the weight hypotheses of
`exists_tunedPair_of_windowEstimates`; the conclusion is the printed
`|m_j| ≤ ⅛ e_j^{3/4-8ε}`, `‖E_j‖ ≤ 4 e_j^{1/4-6ε}`. The window estimates of the actual step are
owed (Divergences QED3-RG-FLOW). -/
theorem exists_tunedPair_of_windowEstimates_rpow {t : ℕ} {L c ε : ℝ} {e : ℕ → ℝ}
    (mE : ∀ j, A j → ℝ) (Φ : ∀ j, ℝ → A j → A (j + 1)) (hL : 1 < L)
    (hL58 : L ^ (-5 / 8 : ℝ) ≤ 1 / 4) (hc : 1 ≤ c) (hε : 0 < ε)
    (he : ∀ j ≤ t, 0 < e j) (hrun : ∀ j < t, e (j + 1) = Real.sqrt L * e j)
    (hcharge : (c + 2) * e t ^ ε ≤ (1 - L ^ (-ε / 2)) / 16) (hmE0 : ∀ j < t, mE j 0 = 0)
    (hmE : ∀ j < t, ∀ E E' : A j, ‖E‖ ≤ e j ^ (1 / 4 - 7 * ε) → ‖E'‖ ≤ e j ^ (1 / 4 - 7 * ε) →
      |mE j E - mE j E'| ≤
        c * e j ^ ε * e j ^ (3 / 4 - 8 * ε) * (‖E - E'‖ / e j ^ (1 / 4 - 7 * ε)))
    (hΦ : ∀ j < t, ∀ (m : ℝ) (E : A j), |m| ≤ e j ^ (3 / 4 - 8 * ε) →
      ‖E‖ ≤ e j ^ (1 / 4 - 7 * ε) → ‖Φ j m E‖ ≤
        e (j + 1) ^ (1 / 4 - 7 * ε) * (‖E‖ / e j ^ (1 / 4 - 7 * ε) / 16 + 2 * e (j + 1) ^ ε))
    (hΦ' : ∀ j < t, ∀ (m m' : ℝ) (E E' : A j), |m| ≤ e j ^ (3 / 4 - 8 * ε) →
      |m'| ≤ e j ^ (3 / 4 - 8 * ε) → ‖E‖ ≤ e j ^ (1 / 4 - 7 * ε) →
      ‖E'‖ ≤ e j ^ (1 / 4 - 7 * ε) → ‖Φ j m E - Φ j m' E'‖ ≤ e (j + 1) ^ (1 / 4 - 7 * ε) *
        (‖E - E'‖ / e j ^ (1 / 4 - 7 * ε) / 16 + e (j + 1) ^ ε *
          (|m - m'| / e j ^ (3 / 4 - 8 * ε) + ‖E - E'‖ / e j ^ (1 / 4 - 7 * ε)))) :
    ∃ (m : ℕ → ℝ) (E : ∀ j, A j), m t = 0 ∧ E 0 = 0 ∧
      (∀ j < t, m j = L⁻¹ * m (j + 1) - mE j (E j) ∧ E (j + 1) = Φ j (m j) (E j)) ∧
      ∀ j ≤ t, |m j| ≤ 1 / 8 * e j ^ (3 / 4 - 8 * ε) ∧ ‖E j‖ ≤ 4 * e j ^ (1 / 4 - 6 * ε) := by
  obtain ⟨hmt, hE0, hrec, hbd⟩ := tunedFlow_spec_rpow mE Φ hL hL58 hc hε he hrun hcharge hmE0 hmE
    hΦ hΦ'
  exact ⟨_, _, hmt, hE0, hrec, fun j hj ↦ ⟨(hbd j hj).1, (hbd j hj).2.1⟩⟩

/-- **The tuned vacuum** (eq:rgfl-backward-vacuum, QED3.tex 31a47c5 L13660–13666):
`ε_j^v = -∑_{i=j}^{t-1} L^{-3(i-j)} s_i` for the sources `s_i = ε_v(E_i) + δε_i⁰`; `0` at the
stop. -/
noncomputable def tunedFlowVacuum (t : ℕ) (L : ℝ) (source : ℕ → ℝ) (j : ℕ) : ℝ :=
  -∑ i ∈ Finset.Ico j t, ((L ^ 3)⁻¹) ^ (i - j) * source i

theorem tunedFlowVacuum_self (t : ℕ) (L : ℝ) (source : ℕ → ℝ) :
    tunedFlowVacuum t L source t = 0 := by
  simp [tunedFlowVacuum]

/-- **The tuned vacuum solves the scalar recursion** `ε_{j+1}^v = L³ (ε_j^v + s_j)` of
`thm:rgnl-current-step` (`ε^{v,+} = L³(ε^v + ε_v(𝓔) + δε_k⁰)`) below the stop; with
`tunedFlowVacuum_self` and `tunedVacuum_unique` it is the only terminal-zero solution. -/
theorem tunedFlowVacuum_succ {t j : ℕ} {L : ℝ} (hL : L ≠ 0) (source : ℕ → ℝ) (hj : j < t) :
    tunedFlowVacuum t L source (j + 1) = L ^ 3 * (tunedFlowVacuum t L source j + source j) := by
  have hL3 : L ^ 3 ≠ 0 := pow_ne_zero 3 hL
  have hterm : ∀ i ∈ Finset.Ico (j + 1) t, (L ^ 3)⁻¹ * ((L ^ 3)⁻¹ ^ (i - (j + 1)) * source i) =
      (L ^ 3)⁻¹ ^ (i - j) * source i := fun i hi ↦ by
    have : i - j = i - (j + 1) + 1 := by have := (Finset.mem_Ico.1 hi).1; omega
    rw [this, pow_succ]
    ring
  have hsplit : tunedFlowVacuum t L source j =
      (L ^ 3)⁻¹ * tunedFlowVacuum t L source (j + 1) - source j := by
    unfold tunedFlowVacuum
    rw [Finset.sum_eq_sum_Ico_succ_bot hj, Nat.sub_self, pow_zero, one_mul, mul_neg,
      Finset.mul_sum, Finset.sum_congr rfl hterm]
    ring
  rw [hsplit, sub_add_cancel, ← mul_assoc, mul_inv_cancel₀ hL3, one_mul]

/-- **The tuned bare pair** `P_N(e) = (m_{0,N}(e), ε_{0,N}^v(e))` (QED3.tex 31a47c5 L13738–13746,
"the pair constructed in the proof of `thm:rgfl-terminal-zero-pair`"): the initial mass of the
tuned trajectory (`tunedFlowMass`, the fixed point of eq:rgfl-fixed-point-map) and the initial
vacuum given by eq:rgfl-backward-vacuum at `j = 0` (`tunedFlowVacuum`), with the vacuum sources
`ε_v(E_i) + δε_i⁰` along the tuned activities. At the concrete step map (owed, Divergences
QED3-RG-FLOW) and the top torus this is the source's `P_N(e)`. -/
noncomputable def tunedBarePair (t : ℕ) (L : ℝ) (wm wE : ℕ → ℝ) (mE εv : ∀ j, A j → ℝ) (δε : ℕ → ℝ)
    (Φ : ∀ j, ℝ → A j → A (j + 1)) : ℝ × ℝ :=
  (tunedFlowMass t L wm wE mE Φ 0, tunedFlowVacuum t L
    (fun i ↦ εv i (tunedFlowActivity t L wm wE mE Φ i) + δε i) 0)

/-- **eq:rgfl-tuned-bounds and eq:rgfl-backward-vacuum for the defined trajectory** (reduction of
`thm:rgfl-terminal-zero-pair`, QED3.tex 31a47c5 L13647–13730, to eq:rgfl-window-estimates and the
scalar estimates of the step; NOT the source statement, the maps are abstract). Under the
hypotheses of `tunedFlow_spec_rpow`, with `0 < ε ≤ 1/200`, `L ≥ 13`, the vacuum extraction bound
`|ε_v(E)| ≤ c_fl ‖E‖` on the activity window (eq:rg-counterterm-bounds, L8851–8855, with
`K_pol M^{-3} ≤ c_fl`) and `|δε_j⁰| ≤ e_j^7` (`thm:rgnl-current-step`), the tuned trajectory with
`m_t = 0`, `E_0 = 0`, its vacuum `ε_j^v` (`tunedFlowVacuum`, `ε_t^v = 0`, solving
`ε_{j+1}^v = L³(ε_j^v + ε_v(E_j) + δε_j⁰)`) and the tuned bare pair `P = (m_0, ε_0^v)` satisfy
the printed `|m_j| ≤ ⅛ e_j^{3/4-8ε}`, `‖E_j‖ ≤ 4 e_j^{1/4-6ε}`, `|ε_j^v| ≤ 5 c_fl e_j^{1/4-6ε}`.
The concrete instance at the carrier step map is owed (Divergences QED3-RG-FLOW). -/
theorem tunedBarePair_spec {t : ℕ} {L c ε : ℝ} {e : ℕ → ℝ}
    (mE εv : ∀ j, A j → ℝ) (δε : ℕ → ℝ) (Φ : ∀ j, ℝ → A j → A (j + 1)) (hL : 13 ≤ L)
    (hL58 : L ^ (-5 / 8 : ℝ) ≤ 1 / 4) (hc : 1 ≤ c) (hε : 0 < ε) (hε200 : ε ≤ 1 / 200)
    (he : ∀ j ≤ t, 0 < e j) (hrun : ∀ j < t, e (j + 1) = Real.sqrt L * e j)
    (hcharge : (c + 2) * e t ^ ε ≤ (1 - L ^ (-ε / 2)) / 16) (hmE0 : ∀ j < t, mE j 0 = 0)
    (hmE : ∀ j < t, ∀ E E' : A j, ‖E‖ ≤ e j ^ (1 / 4 - 7 * ε) → ‖E'‖ ≤ e j ^ (1 / 4 - 7 * ε) →
      |mE j E - mE j E'| ≤
        c * e j ^ ε * e j ^ (3 / 4 - 8 * ε) * (‖E - E'‖ / e j ^ (1 / 4 - 7 * ε)))
    (hΦ : ∀ j < t, ∀ (m : ℝ) (E : A j), |m| ≤ e j ^ (3 / 4 - 8 * ε) →
      ‖E‖ ≤ e j ^ (1 / 4 - 7 * ε) → ‖Φ j m E‖ ≤
        e (j + 1) ^ (1 / 4 - 7 * ε) * (‖E‖ / e j ^ (1 / 4 - 7 * ε) / 16 + 2 * e (j + 1) ^ ε))
    (hΦ' : ∀ j < t, ∀ (m m' : ℝ) (E E' : A j), |m| ≤ e j ^ (3 / 4 - 8 * ε) →
      |m'| ≤ e j ^ (3 / 4 - 8 * ε) → ‖E‖ ≤ e j ^ (1 / 4 - 7 * ε) →
      ‖E'‖ ≤ e j ^ (1 / 4 - 7 * ε) → ‖Φ j m E - Φ j m' E'‖ ≤ e (j + 1) ^ (1 / 4 - 7 * ε) *
        (‖E - E'‖ / e j ^ (1 / 4 - 7 * ε) / 16 + e (j + 1) ^ ε *
          (|m - m'| / e j ^ (3 / 4 - 8 * ε) + ‖E - E'‖ / e j ^ (1 / 4 - 7 * ε))))
    (hεv : ∀ j < t, ∀ E : A j, ‖E‖ ≤ e j ^ (1 / 4 - 7 * ε) → |εv j E| ≤ c * ‖E‖)
    (hδε : ∀ j < t, |δε j| ≤ e j ^ (7 : ℝ)) :
    let m := tunedFlowMass t L (fun j ↦ e j ^ (3 / 4 - 8 * ε)) (fun j ↦ e j ^ (1 / 4 - 7 * ε))
      mE Φ
    let E := tunedFlowActivity t L (fun j ↦ e j ^ (3 / 4 - 8 * ε))
      (fun j ↦ e j ^ (1 / 4 - 7 * ε)) mE Φ
    let v := tunedFlowVacuum t L (fun i ↦ εv i (E i) + δε i)
    tunedBarePair t L (fun j ↦ e j ^ (3 / 4 - 8 * ε)) (fun j ↦ e j ^ (1 / 4 - 7 * ε)) mE εv δε Φ =
        (m 0, v 0) ∧
      m t = 0 ∧ E 0 = 0 ∧ v t = 0 ∧
      (∀ j < t, m j = L⁻¹ * m (j + 1) - mE j (E j) ∧ E (j + 1) = Φ j (m j) (E j) ∧
        v (j + 1) = L ^ 3 * (v j + (εv j (E j) + δε j))) ∧
      ∀ j ≤ t, |m j| ≤ 1 / 8 * e j ^ (3 / 4 - 8 * ε) ∧ ‖E j‖ ≤ 4 * e j ^ (1 / 4 - 6 * ε) ∧
        |v j| ≤ 5 * c * e j ^ (1 / 4 - 6 * ε) := by
  intro m E v
  have hL0 : 0 < L := by linarith
  obtain ⟨hmt, hE0, hrec, hbd⟩ := tunedFlow_spec_rpow mE Φ (by linarith) hL58 hc hε he hrun
    hcharge hmE0 hmE hΦ hΦ'
  -- `e_j^ε ≤ 1/48`, hence `e_j ≤ 1/48`
  have hκ : ∀ j ≤ t, e j ^ ε ≤ 1 / 48 := fun j hj ↦ by
    have h := (hbd j hj).2.2
    have := Real.rpow_nonneg (he j hj).le ε
    nlinarith
  have he1 : ∀ j ≤ t, e j ≤ 1 / 48 := fun j hj ↦ by
    have hle1 : e j ≤ 1 := by
      by_contra hgt
      have h1 : 1 ≤ e j ^ ε := Real.one_le_rpow (le_of_lt (not_le.1 hgt)) hε.le
      linarith [hκ j hj]
    have h2 : e j ^ (1 : ℝ) ≤ e j ^ ε :=
      Real.rpow_le_rpow_of_exponent_ge (he j hj) hle1 (by linarith)
    rw [Real.rpow_one] at h2
    linarith [hκ j hj]
  have hsource : ∀ j < t, |εv j (E j) + δε j| ≤ (4 * c + 1 / 48) * e j ^ (1 / 4 - 6 * ε) := by
    intro j hj
    have hb := Real.rpow_nonneg (he j hj.le).le (1 / 4 - 6 * ε)
    have hEj : ‖E j‖ ≤ 4 * e j ^ (1 / 4 - 6 * ε) := (hbd j hj.le).2.1
    have hsplit : e j ^ (1 / 4 - 6 * ε) = e j ^ ε * e j ^ (1 / 4 - 7 * ε) := by
      rw [← Real.rpow_add (he j hj.le)]
      congr 1
      ring
    have hwin : ‖E j‖ ≤ e j ^ (1 / 4 - 7 * ε) := by
      have := Real.rpow_nonneg (he j hj.le).le (1 / 4 - 7 * ε)
      have := hκ j hj.le
      rw [hsplit] at hEj
      nlinarith
    have h7 : e j ^ (7 : ℝ) ≤ e j ^ (1 / 4 - 6 * ε) / 48 := by
      have hle1 : e j ≤ 1 := (he1 j hj.le).trans (by norm_num)
      have hsplit7 : e j ^ (7 : ℝ) = e j ^ (7 - (1 / 4 - 6 * ε)) * e j ^ (1 / 4 - 6 * ε) := by
        rw [← Real.rpow_add (he j hj.le)]
        congr 1
        ring
      have hle : e j ^ (7 - (1 / 4 - 6 * ε)) ≤ e j ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge (he j hj.le) hle1 (by linarith)
      rw [Real.rpow_one] at hle
      rw [hsplit7]
      have := he1 j hj.le
      have := Real.rpow_nonneg (he j hj.le).le (7 - (1 / 4 - 6 * ε))
      nlinarith
    calc |εv j (E j) + δε j| ≤ |εv j (E j)| + |δε j| := abs_add_le _ _
      _ ≤ c * ‖E j‖ + e j ^ (7 : ℝ) := add_le_add (hεv j hj _ hwin) (hδε j hj)
      _ ≤ c * (4 * e j ^ (1 / 4 - 6 * ε)) + e j ^ (1 / 4 - 6 * ε) / 48 :=
          add_le_add (mul_le_mul_of_nonneg_left hEj (by linarith)) h7
      _ = (4 * c + 1 / 48) * e j ^ (1 / 4 - 6 * ε) := by ring
  have hvstep : ∀ j < t, v (j + 1) = L ^ 3 * (v j + (εv j (E j) + δε j)) := fun j hj ↦
    tunedFlowVacuum_succ hL0.ne' _ hj
  have hvt : v t = 0 := tunedFlowVacuum_self t L _
  have hvbd := abs_tunedVacuum_le (vacuum := v) (b := fun j ↦ e j ^ (1 / 4 - 6 * ε)) hL0 hc
    (fun j hj ↦ Real.rpow_nonneg (he j hj).le _) hvt hvstep hsource fun j hj ↦ by
      show (L ^ 3)⁻¹ * e (j + 1) ^ (1 / 4 - 6 * ε) ≤ e j ^ (1 / 4 - 6 * ε) / 16
      rw [hrun j hj]
      exact inv_pow_three_mul_vacuumWindow_le (by linarith) (he j hj.le).le (by linarith)
  exact ⟨rfl, hmt, hE0, hvt, fun j hj ↦ ⟨(hrec j hj).1, (hrec j hj).2, hvstep j hj⟩,
    fun j hj ↦ ⟨(hbd j hj).1, (hbd j hj).2.1, hvbd j hj⟩⟩

end TerminalZeroPair

end AbelianGauge
