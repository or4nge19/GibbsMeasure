/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.Tuning

/-!
# Uniqueness of the tuned trajectory

QED3.tex 31a47c5, proof of thm:rgfl-terminal-zero-pair (l.13689–13697): the window estimates
"bound both the size on `𝓑` and the Lipschitz constant of the mass coordinates by
`1/4 + c_fl e_j^ε ≤ 5/16`, and those of the activity coordinates by `1/16 + 2e_{j+1}^ε ≤ 1/8`. The
map therefore preserves `𝓑` and contracts by `5/16`. Banach's theorem gives its unique fixed
point". `tunedFlow_spec` (Tuning) uses the fixed point; this file names its uniqueness:

* `tunedFlow_backwardForward_hyps`: under the hypotheses of `tunedFlow_spec`, the weighted mass and
  activity maps (`tunedMassMap`, `tunedActivityMap`) satisfy the four hypotheses of
  `exists_unique_backwardForward` at `θ = 5/16` (the proof is the block of `tunedFlow_spec`);
* `tunedFlow_unique`: every trajectory in the windows `|m_j| ≤ w_j^m`, `‖E_j‖ ≤ w_j^E` with
  `m_t = 0`, `E_0 = 0` and the backward mass and forward activity equations is the tuned one.

Both are statements over abstract maps: REDUCTIONS of the uniqueness clause of the proof of
thm:rgfl-terminal-zero-pair to eq:rgfl-window-estimates, not the source statement.
-/

@[expose] public section

noncomputable section

namespace AbelianGauge

section TerminalZeroPair

variable {A : ℕ → Type*} [∀ j, NormedAddCommGroup (A j)] [∀ j, NormedSpace ℝ (A j)]
  [∀ j, CompleteSpace (A j)]

omit [∀ j, CompleteSpace (A j)] in
/-- **The weighted maps of eq:rgfl-fixed-point-map preserve the unit balls and contract by
`5/16`** (REDUCTION of l.13689–13696 to eq:rgfl-window-estimates; QED3.tex 31a47c5): under the
hypotheses of `tunedFlow_spec`, `tunedMassMap` and `tunedActivityMap` satisfy the four hypotheses
of `exists_unique_backwardForward` at `θ = 5/16`. -/
theorem tunedFlow_backwardForward_hyps {t : ℕ} {L c : ℝ} {wm wE κ : ℕ → ℝ}
    (mE : ∀ j, A j → ℝ) (Φ : ∀ j, ℝ → A j → A (j + 1)) (hL : 0 < L)
    (hwm : ∀ j ≤ t, 0 < wm j) (hwE : ∀ j ≤ t, 0 < wE j)
    (hκ0 : ∀ j ≤ t, 0 ≤ κ j)
    (hcκ : ∀ j ≤ t, c * κ j ≤ 1 / 16) (h2κ : ∀ j ≤ t, 2 * κ j ≤ 1 / 16)
    (hratio : ∀ j < t, L⁻¹ * wm (j + 1) ≤ wm j / 4) (hmE0 : ∀ j < t, mE j 0 = 0)
    (hmE : ∀ j < t, ∀ E E' : A j, ‖E‖ ≤ wE j → ‖E'‖ ≤ wE j →
      |mE j E - mE j E'| ≤ c * κ j * wm j * (‖E - E'‖ / wE j))
    (hΦ : ∀ j < t, ∀ (m : ℝ) (E : A j), |m| ≤ wm j → ‖E‖ ≤ wE j →
      ‖Φ j m E‖ ≤ wE (j + 1) * (‖E‖ / wE j / 16 + 2 * κ (j + 1)))
    (hΦ' : ∀ j < t, ∀ (m m' : ℝ) (E E' : A j), |m| ≤ wm j → |m'| ≤ wm j → ‖E‖ ≤ wE j →
      ‖E'‖ ≤ wE j → ‖Φ j m E - Φ j m' E'‖ ≤
        wE (j + 1) * (‖E - E'‖ / wE j / 16 + κ (j + 1) * (|m - m'| / wm j + ‖E - E'‖ / wE j))) :
    (∀ i : Fin t, ∀ (μ : ℝ) (ε : A i), ‖μ‖ ≤ 1 → ‖ε‖ ≤ 1 →
        ‖tunedMassMap L wm wE mE i μ ε‖ ≤ 1) ∧
      (∀ i : Fin t, ∀ (μ : ℝ) (ε : A i), ‖μ‖ ≤ 1 → ‖ε‖ ≤ 1 →
        ‖tunedActivityMap wm wE Φ i μ ε‖ ≤ 1) ∧
      (∀ i : Fin t, ∀ (μ μ' : ℝ) (ε ε' : A i), ‖μ‖ ≤ 1 → ‖μ'‖ ≤ 1 → ‖ε‖ ≤ 1 → ‖ε'‖ ≤ 1 →
        ‖tunedMassMap L wm wE mE i μ ε - tunedMassMap L wm wE mE i μ' ε'‖ ≤
          5 / 16 * max ‖μ - μ'‖ ‖ε - ε'‖) ∧
      ∀ i : Fin t, ∀ (μ μ' : ℝ) (ε ε' : A i), ‖μ‖ ≤ 1 → ‖μ'‖ ≤ 1 → ‖ε‖ ≤ 1 → ‖ε'‖ ≤ 1 →
        ‖tunedActivityMap wm wE Φ i μ ε - tunedActivityMap wm wE Φ i μ' ε'‖ ≤
          5 / 16 * max ‖μ - μ'‖ ‖ε - ε'‖ := by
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
  rw [← hfdef, ← hgdef]
  exact ⟨fun i μ ε hμ hε ↦ by
      change |μ| ≤ 1 at hμ
      change |f i μ ε| ≤ 1
      have := hfbound i i.2 μ ε hε
      linarith,
    fun i μ ε hμ hε ↦ by
      change |μ| ≤ 1 at hμ
      have := hgbound i i.2 μ ε hμ hε
      have := h2κ ((i : ℕ) + 1) i.2
      linarith,
    fun i μ μ' ε ε' _ _ hε hε' ↦ by
      change |f i μ ε - f i μ' ε'| ≤ 5 / 16 * max |μ - μ'| ‖ε - ε'‖
      have := hflip i i.2 μ μ' ε ε' hε hε'
      have := le_max_left |μ - μ'| ‖ε - ε'‖
      have := le_max_right |μ - μ'| ‖ε - ε'‖
      linarith,
    fun i μ μ' ε ε' hμ hμ' hε hε' ↦ by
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
      linarith⟩

/-- **Uniqueness of the tuned trajectory** (REDUCTION of the uniqueness clause of the proof of
thm:rgfl-terminal-zero-pair, QED3.tex 31a47c5 l.13695–13697, to eq:rgfl-window-estimates; NOT the
source statement, the maps are abstract): under the hypotheses of `tunedFlow_spec`, a trajectory
`(m', E')` on the levels `j ≤ t` in the windows `|m'_j| ≤ w_j^m`, `‖E'_j‖ ≤ w_j^E`, with `m'_t = 0`,
`E'_0 = 0`, the backward mass equation `m'_j = L⁻¹ m'_{j+1} - m(E'_j)` and the forward activity
equation `E'_{j+1} = Φ_j(m'_j, E'_j)`, is the tuned trajectory `tunedFlowMass`,
`tunedFlowActivity`: its weighted coordinates solve the boundary problem of
`exists_unique_backwardForward`, whose solution is unique in the unit balls. -/
theorem tunedFlow_unique {t : ℕ} {L c : ℝ} {wm wE κ : ℕ → ℝ}
    (mE : ∀ j, A j → ℝ) (Φ : ∀ j, ℝ → A j → A (j + 1)) (hL : 0 < L)
    (hwm : ∀ j ≤ t, 0 < wm j) (hwE : ∀ j ≤ t, 0 < wE j)
    (hκ0 : ∀ j ≤ t, 0 ≤ κ j)
    (hcκ : ∀ j ≤ t, c * κ j ≤ 1 / 16) (h2κ : ∀ j ≤ t, 2 * κ j ≤ 1 / 16)
    (hratio : ∀ j < t, L⁻¹ * wm (j + 1) ≤ wm j / 4) (hmE0 : ∀ j < t, mE j 0 = 0)
    (hmE : ∀ j < t, ∀ E E' : A j, ‖E‖ ≤ wE j → ‖E'‖ ≤ wE j →
      |mE j E - mE j E'| ≤ c * κ j * wm j * (‖E - E'‖ / wE j))
    (hΦ : ∀ j < t, ∀ (m : ℝ) (E : A j), |m| ≤ wm j → ‖E‖ ≤ wE j →
      ‖Φ j m E‖ ≤ wE (j + 1) * (‖E‖ / wE j / 16 + 2 * κ (j + 1)))
    (hΦ' : ∀ j < t, ∀ (m m' : ℝ) (E E' : A j), |m| ≤ wm j → |m'| ≤ wm j → ‖E‖ ≤ wE j →
      ‖E'‖ ≤ wE j → ‖Φ j m E - Φ j m' E'‖ ≤
        wE (j + 1) * (‖E - E'‖ / wE j / 16 + κ (j + 1) * (|m - m'| / wm j + ‖E - E'‖ / wE j)))
    {m' : ℕ → ℝ} {E' : ∀ j, A j} (hm'b : ∀ j ≤ t, |m' j| ≤ wm j)
    (hE'b : ∀ j ≤ t, ‖E' j‖ ≤ wE j) (hm't : m' t = 0) (hE'0 : E' 0 = 0)
    (hrec : ∀ j < t, m' j = L⁻¹ * m' (j + 1) - mE j (E' j) ∧ E' (j + 1) = Φ j (m' j) (E' j)) :
    ∀ j ≤ t, m' j = tunedFlowMass t L wm wE mE Φ j ∧ E' j = tunedFlowActivity t L wm wE mE Φ j := by
  obtain ⟨hf, hg, hf', hg'⟩ := tunedFlow_backwardForward_hyps mE Φ hL hwm hwE hκ0 hcκ h2κ
    hratio hmE0 hmE hΦ hΦ'
  let z' : (∀ j : Fin (t + 1), (fun _ ↦ ℝ) (j : ℕ)) × (∀ j : Fin (t + 1), A j) :=
    (fun j ↦ m' j / wm j, fun j ↦ (wE j)⁻¹ • E' j)
  have hz' : (∀ j, ‖z'.1 j‖ ≤ 1 ∧ ‖z'.2 j‖ ≤ 1) ∧ z'.1 (Fin.last t) = 0 ∧ z'.2 0 = 0 ∧
      ∀ i : Fin t, z'.1 i.castSucc =
          tunedMassMap L wm wE mE i (z'.1 i.succ) (z'.2 i.castSucc) ∧
        z'.2 i.succ = tunedActivityMap wm wE Φ i (z'.1 i.castSucc) (z'.2 i.castSucc) := by
    refine ⟨fun j ↦ ⟨?_, ?_⟩, ?_, ?_, fun i ↦ ⟨?_, ?_⟩⟩
    · have hw := hwm j (Nat.lt_succ_iff.1 j.2)
      change |m' j / wm j| ≤ 1
      rw [abs_div, abs_of_pos hw, div_le_one hw]
      exact hm'b j (Nat.lt_succ_iff.1 j.2)
    · have hw := hwE j (Nat.lt_succ_iff.1 j.2)
      change ‖(wE j)⁻¹ • E' j‖ ≤ 1
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hw.le, inv_mul_le_iff₀ hw, mul_one]
      exact hE'b j (Nat.lt_succ_iff.1 j.2)
    · change m' t / wm t = 0
      rw [hm't, zero_div]
    · change (wE 0)⁻¹ • E' 0 = 0
      rw [hE'0, smul_zero]
    · have hi : (i : ℕ) < t := i.2
      have hw := hwm i hi.le
      have hw1 := hwm ((i : ℕ) + 1) hi
      have hwE0 := hwE i hi.le
      change m' i / wm i = (L⁻¹ * (wm ((i : ℕ) + 1) * (m' ((i : ℕ) + 1) / wm ((i : ℕ) + 1))) -
        mE i (wE i • ((wE i)⁻¹ • E' i))) / wm i
      rw [mul_div_cancel₀ _ hw1.ne', smul_inv_smul₀ hwE0.ne', ← (hrec i hi).1]
    · have hi : (i : ℕ) < t := i.2
      have hw := hwm i hi.le
      have hwE0 := hwE i hi.le
      change (wE ((i : ℕ) + 1))⁻¹ • E' ((i : ℕ) + 1) =
        (wE ((i : ℕ) + 1))⁻¹ • Φ i (wm i * (m' i / wm i)) (wE i • ((wE i)⁻¹ • E' i))
      rw [mul_div_cancel₀ _ hw.ne', smul_inv_smul₀ hwE0.ne', ← (hrec i hi).2]
  have hz := backwardForwardSolution_spec (M := fun _ ↦ ℝ) (A := A) (k := t)
    (tunedMassMap L wm wE mE) (tunedActivityMap wm wE Φ) (θ := 5 / 16) (by norm_num)
    (by norm_num) hf hg hf' hg'
  obtain ⟨_, _, huniq⟩ := exists_unique_backwardForward (M := fun _ ↦ ℝ) (A := A) (k := t)
    (tunedMassMap L wm wE mE) (tunedActivityMap wm wE Φ) (θ := 5 / 16) (by norm_num)
    (by norm_num) hf hg hf' hg'
  have heq : z' = backwardForwardSolution (M := fun _ ↦ ℝ) (A := A) (k := t)
      (tunedMassMap L wm wE mE) (tunedActivityMap wm wE Φ) :=
    (huniq z' hz').trans (huniq _ hz).symm
  intro j hj
  have hjt : j < t + 1 := Nat.lt_succ_of_le hj
  have h1 : m' j / wm j = (backwardForwardSolution (M := fun _ ↦ ℝ) (A := A) (k := t)
      (tunedMassMap L wm wE mE) (tunedActivityMap wm wE Φ)).1 ⟨j, hjt⟩ :=
    congrArg (fun z ↦ z.1 ⟨j, hjt⟩) heq
  have h2 : (wE j)⁻¹ • E' j = (backwardForwardSolution (M := fun _ ↦ ℝ) (A := A) (k := t)
      (tunedMassMap L wm wE mE) (tunedActivityMap wm wE Φ)).2 ⟨j, hjt⟩ :=
    congrArg (fun z ↦ z.2 ⟨j, hjt⟩) heq
  refine ⟨?_, ?_⟩
  · rw [tunedFlowMass, dite_eq_left hjt, ← h1, mul_div_cancel₀ _ (hwm j hj).ne']
  · rw [tunedFlowActivity, dite_eq_left hjt, ← h2, smul_inv_smul₀ (hwE j hj).ne']

/-- **Uniqueness of the tuned trajectory at the printed weights** (REDUCTION of the uniqueness
clause of the proof of thm:rgfl-terminal-zero-pair, QED3.tex 31a47c5 l.13695–13697, to
eq:rgfl-window-estimates; NOT the source statement, the maps are abstract): under the hypotheses
of `tunedFlow_spec_rpow` (running charges `e_{j+1} = √L e_j`, weights `e_j^{3/4-8ε}`,
`e_j^{1/4-7ε}`, the charge condition at the stop), every trajectory in the windows with
`m'_t = 0`, `E'_0 = 0` and the two recursions is the tuned trajectory. -/
theorem tunedFlow_unique_rpow {t : ℕ} {L c ε : ℝ} {e : ℕ → ℝ}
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
          (|m - m'| / e j ^ (3 / 4 - 8 * ε) + ‖E - E'‖ / e j ^ (1 / 4 - 7 * ε))))
    {m' : ℕ → ℝ} {E' : ∀ j, A j} (hm'b : ∀ j ≤ t, |m' j| ≤ e j ^ (3 / 4 - 8 * ε))
    (hE'b : ∀ j ≤ t, ‖E' j‖ ≤ e j ^ (1 / 4 - 7 * ε)) (hm't : m' t = 0) (hE'0 : E' 0 = 0)
    (htraj : ∀ j < t, m' j = L⁻¹ * m' (j + 1) - mE j (E' j) ∧ E' (j + 1) = Φ j (m' j) (E' j)) :
    ∀ j ≤ t, m' j = tunedFlowMass t L (fun j ↦ e j ^ (3 / 4 - 8 * ε))
        (fun j ↦ e j ^ (1 / 4 - 7 * ε)) mE Φ j ∧
      E' j = tunedFlowActivity t L (fun j ↦ e j ^ (3 / 4 - 8 * ε))
        (fun j ↦ e j ^ (1 / 4 - 7 * ε)) mE Φ j := by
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
  exact tunedFlow_unique (wm := fun j ↦ e j ^ (3 / 4 - 8 * ε))
    (wE := fun j ↦ e j ^ (1 / 4 - 7 * ε)) (κ := fun j ↦ e j ^ ε) mE Φ hL0
    (fun j hj ↦ Real.rpow_pos_of_pos (he j hj) _) (fun j hj ↦ Real.rpow_pos_of_pos (he j hj) _)
    hκ0
    (fun j hj ↦ by
      have := hκ16 j hj; have := hκ0 j hj; nlinarith)
    (fun j hj ↦ by
      have := hκ16 j hj; have := hκ0 j hj; nlinarith)
    (fun j hj ↦ by
      rw [hrun j hj]
      exact inv_mul_massWindow_le hL.le (he j hj.le).le hε.le hL58)
    hmE0 hmE hΦ hΦ' hm'b hE'b hm't hE'0 htraj

end TerminalZeroPair

end AbelianGauge
