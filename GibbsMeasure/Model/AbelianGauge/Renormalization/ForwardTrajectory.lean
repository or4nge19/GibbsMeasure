/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.Tuning

/-!
# The forward trajectory of the coupling recursion; slope one

QED3.tex 31a47c5 l.13520–13536 (eq:rgfl-coupling-recursion, eq:rgfl-activity-recursion): from a
real initial mass `a` and the activity `E_0 = 0`, the pairs `m_{j+1} = L(m_j + m(E_j))`,
`E_{j+1} = Φ_j(m_j, E_j)`, for abstract extracted masses `m = mE j` and step maps `Φ_j` on the
level spaces `A j` (the setting of `Renormalization/Tuning.lean`). Here:

* `AbelianGauge.forwardTrajectory` (definition): the pairs `(m_j, E_j)` from `(a, 0)`;
* `AbelianGauge.forwardTrajectory_eq_of_recursion`: a pair of sequences with `E_0 = 0` that solves
  the recursion below `t` is the forward trajectory from its initial mass, up to `t`;
* `AbelianGauge.forwardTrajectory_eq_tunedFlow`: the tuned trajectory of `tunedFlow_spec` is the
  forward trajectory from its initial mass;
* `AbelianGauge.slope_one_of_recursion`, `AbelianGauge.forwardTrajectory_slope_one`: SLOPE ONE
  under the window estimates (eq:rgfl-window-estimates, l.13560–13573, in the form of
  `tunedFlow_spec`): if two solutions keep their masses in the windows below `k`, then
  `m_k - m'_k = L^k (m_0 - m'_0)(1 + θ)` with `|θ| ≤ exp(∑_{j<k} c κ_j²) - 1`;
* `AbelianGauge.slope_one_of_recursion_rpow`, `AbelianGauge.forwardTrajectory_slope_one_rpow`: at
  the printed weights `κ_j = e_j^ε` under the charge condition at `k`, `|θ| ≤ e_k^ε/15`, the bound
  of QED3_supplement.tex 4c4750b, Proposition 6.3 (a) (l.4931–4937).

The proof is the induction of the supplement's Step 4 (l.5045–5073) in the normalised variables
of the window estimates: `w_j^m ‖E_j - E'_j‖ ≤ κ_j w_j^E |m_j - m'_j|` propagates, the extracted
masses then differ by at most `c κ_j² |m_j - m'_j|`, and
`m_{j+1} - m'_{j+1} = L (m_j - m'_j)(1 + θ_j)` with `|θ_j| ≤ c κ_j²`.

## References

* QED3.tex 31a47c5: l.13520–13540, l.13560–13573, l.13591–13600.
* QED3_supplement.tex 4c4750b: Proposition 6.3 (a) l.4931–4937, proof Step 4 l.5045–5073.
-/

@[expose] public section

namespace AbelianGauge

section Trajectory

variable {A : ℕ → Type*} [∀ j, Zero (A j)]

/-- **The forward trajectory of the coupling recursion** (QED3.tex 31a47c5
eq:rgfl-coupling-recursion, eq:rgfl-activity-recursion, l.13521–13536: "the initial member of
the mass sequence is `m_in`", `E_0 = 0`, `m_{j+1} = L(m_j + m(E_j))`, `E_{j+1} = Φ_j(m_j, E_j)`):
the pairs `(m_j, E_j)` from `(a, 0)`, for the extracted mass `m(E) = mE j E` and the step map
`Φ_j` of level `j`. Data only: the estimates are hypotheses of the statements that use it. -/
noncomputable def forwardTrajectory (L : ℝ) (mE : ∀ j, A j → ℝ)
    (Φ : ∀ j, ℝ → A j → A (j + 1)) (a : ℝ) : ∀ j, ℝ × A j
  | 0 => (a, 0)
  | j + 1 => (L * ((forwardTrajectory L mE Φ a j).1 + mE j (forwardTrajectory L mE Φ a j).2),
      Φ j (forwardTrajectory L mE Φ a j).1 (forwardTrajectory L mE Φ a j).2)

/-- The forward trajectory starts at `(a, 0)`. -/
@[simp] theorem forwardTrajectory_zero (L : ℝ) (mE : ∀ j, A j → ℝ)
    (Φ : ∀ j, ℝ → A j → A (j + 1)) (a : ℝ) : forwardTrajectory L mE Φ a 0 = (a, 0) :=
  rfl

/-- One step of the forward trajectory: `m_{j+1} = L(m_j + m(E_j))`, `E_{j+1} = Φ_j(m_j, E_j)`
(QED3.tex 31a47c5 eq:rgfl-coupling-recursion, eq:rgfl-activity-recursion). -/
theorem forwardTrajectory_succ (L : ℝ) (mE : ∀ j, A j → ℝ) (Φ : ∀ j, ℝ → A j → A (j + 1))
    (a : ℝ) (j : ℕ) : forwardTrajectory L mE Φ a (j + 1) =
      (L * ((forwardTrajectory L mE Φ a j).1 + mE j (forwardTrajectory L mE Φ a j).2),
        Φ j (forwardTrajectory L mE Φ a j).1 (forwardTrajectory L mE Φ a j).2) :=
  rfl

/-- **A solution of the coupling recursion is the forward trajectory from its initial mass**
(QED3.tex 31a47c5 l.13521–13536): if `E_0 = 0` and `m_{j+1} = L(m_j + m(E_j))`,
`E_{j+1} = Φ_j(m_j, E_j)` for `j < t`, then `(m_j, E_j)` is the forward trajectory from `m_0`
for every `j ≤ t`. -/
theorem forwardTrajectory_eq_of_recursion {L : ℝ} {mE : ∀ j, A j → ℝ}
    {Φ : ∀ j, ℝ → A j → A (j + 1)} {m : ℕ → ℝ} {E : ∀ j, A j} {t : ℕ} (hE0 : E 0 = 0)
    (hrec : ∀ j < t, m (j + 1) = L * (m j + mE j (E j)) ∧ E (j + 1) = Φ j (m j) (E j)) :
    ∀ j ≤ t, forwardTrajectory L mE Φ (m 0) j = (m j, E j) := by
  intro j hj
  induction j with
  | zero => rw [forwardTrajectory_zero, hE0]
  | succ j ih =>
    have hjt : j < t := Nat.lt_of_succ_le hj
    rw [forwardTrajectory_succ, ih hjt.le, (hrec j hjt).1, (hrec j hjt).2]

end Trajectory

section Tuned

variable {A : ℕ → Type*} [∀ j, NormedAddCommGroup (A j)] [∀ j, NormedSpace ℝ (A j)]
  [∀ j, CompleteSpace (A j)]

/-- **The tuned trajectory is a forward trajectory** (QED3.tex 31a47c5 l.13647–13705: the tuned
masses and activities solve the coupling recursion from the tuned initial mass): under the
hypotheses of `tunedFlow_spec`, `tunedFlowMass` and `tunedFlowActivity` are the forward trajectory
from `tunedFlowMass … 0`, up to the stop `t`. -/
theorem forwardTrajectory_eq_tunedFlow {t : ℕ} {L c : ℝ} {wm wE κ : ℕ → ℝ}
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
    ∀ j ≤ t, forwardTrajectory L mE Φ (tunedFlowMass t L wm wE mE Φ 0) j =
      (tunedFlowMass t L wm wE mE Φ j, tunedFlowActivity t L wm wE mE Φ j) := by
  obtain ⟨-, hE0, hrec, -⟩ :=
    tunedFlow_spec mE Φ hL hwm hwE hκ0 hκ hcκ h2κ hratio hmE0 hmE hΦ hΦ'
  refine forwardTrajectory_eq_of_recursion (m := tunedFlowMass t L wm wE mE Φ)
    (E := tunedFlowActivity t L wm wE mE Φ) hE0 fun j hj ↦ ⟨?_, (hrec j hj).2⟩
  rw [(hrec j hj).1, sub_add_cancel, ← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul]

end Tuned

section SlopeOne

variable {A : ℕ → Type*} [∀ j, SeminormedAddCommGroup (A j)]

/-- **Slope one** (QED3_supplement.tex 4c4750b, Proposition 6.3 (a), l.4931–4937, proof Step 4
l.5045–5073; the window estimates of QED3.tex 31a47c5 eq:rgfl-window-estimates l.13560–13573 in
the form of `tunedFlow_spec`, without `m(0) = 0`, and `c ≥ 0`). Let `(m, E)` and `(m', E')` solve
the coupling recursion `m_{j+1} = L(m_j + m(E_j))`, `E_{j+1} = Φ_j(m_j, E_j)` for `j < k` from
`E_0 = E'_0 = 0`. If both keep `|m_j| ≤ w_j^m` for `j < k`, then
`m_k - m'_k = L^k (m_0 - m'_0)(1 + θ)` with `|θ| ≤ exp(∑_{j<k} c κ_j²) - 1`; moreover
`‖E_k‖, ‖E'_k‖ ≤ (32/15) κ_k w_k^E` and `w_k^m ‖E_k - E'_k‖ ≤ κ_k w_k^E |m_k - m'_k|`. -/
theorem slope_one_of_recursion {k : ℕ} {L c : ℝ} {wm wE κ : ℕ → ℝ}
    (mE : ∀ j, A j → ℝ) (Φ : ∀ j, ℝ → A j → A (j + 1)) {m m' : ℕ → ℝ} {E E' : ∀ j, A j}
    (hL : 0 < L) (hc : 0 ≤ c) (hwm : ∀ j ≤ k, 0 < wm j) (hwE : ∀ j ≤ k, 0 < wE j)
    (hκ0 : ∀ j ≤ k, 0 ≤ κ j) (hκ : ∀ j < k, κ j ≤ κ (j + 1))
    (hcκ : ∀ j < k, c * κ j ≤ 1 / 16) (h2κ : ∀ j < k, 2 * κ j ≤ 1 / 16)
    (hratio : ∀ j < k, L⁻¹ * wm (j + 1) ≤ wm j / 4)
    (hmE : ∀ j < k, ∀ F F' : A j, ‖F‖ ≤ wE j → ‖F'‖ ≤ wE j →
      |mE j F - mE j F'| ≤ c * κ j * wm j * (‖F - F'‖ / wE j))
    (hΦ : ∀ j < k, ∀ (μ : ℝ) (F : A j), |μ| ≤ wm j → ‖F‖ ≤ wE j →
      ‖Φ j μ F‖ ≤ wE (j + 1) * (‖F‖ / wE j / 16 + 2 * κ (j + 1)))
    (hΦ' : ∀ j < k, ∀ (μ μ' : ℝ) (F F' : A j), |μ| ≤ wm j → |μ'| ≤ wm j → ‖F‖ ≤ wE j →
      ‖F'‖ ≤ wE j → ‖Φ j μ F - Φ j μ' F'‖ ≤
        wE (j + 1) * (‖F - F'‖ / wE j / 16 + κ (j + 1) * (|μ - μ'| / wm j + ‖F - F'‖ / wE j)))
    (hE0 : E 0 = 0) (hE0' : E' 0 = 0)
    (hrec : ∀ j < k, m (j + 1) = L * (m j + mE j (E j)) ∧ E (j + 1) = Φ j (m j) (E j))
    (hrec' : ∀ j < k, m' (j + 1) = L * (m' j + mE j (E' j)) ∧ E' (j + 1) = Φ j (m' j) (E' j))
    (hwin : ∀ j < k, |m j| ≤ wm j) (hwin' : ∀ j < k, |m' j| ≤ wm j) :
    (∃ θ, m k - m' k = L ^ k * (m 0 - m' 0) * (1 + θ) ∧
        |θ| ≤ Real.exp (∑ j ∈ Finset.range k, c * κ j ^ 2) - 1) ∧
      ‖E k‖ ≤ 32 / 15 * κ k * wE k ∧ ‖E' k‖ ≤ 32 / 15 * κ k * wE k ∧
      wm k * ‖E k - E' k‖ ≤ κ k * wE k * |m k - m' k| := by
  have key : ∀ n ≤ k, (∃ p, m n - m' n = L ^ n * (m 0 - m' 0) * p ∧
      |p - 1| ≤ Real.exp (∑ j ∈ Finset.range n, c * κ j ^ 2) - 1) ∧
      ‖E n‖ ≤ 32 / 15 * κ n * wE n ∧ ‖E' n‖ ≤ 32 / 15 * κ n * wE n ∧
      wm n * ‖E n - E' n‖ ≤ κ n * wE n * |m n - m' n| := by
    intro n hn
    induction n with
    | zero =>
      have h0 : 0 ≤ 32 / 15 * κ 0 * wE 0 :=
        mul_nonneg (mul_nonneg (by norm_num) (hκ0 0 hn)) (hwE 0 hn).le
      refine ⟨⟨1, by ring, by simp⟩, ?_, ?_, ?_⟩
      · rw [hE0, norm_zero]
        exact h0
      · rw [hE0', norm_zero]
        exact h0
      · rw [hE0, hE0', sub_zero, norm_zero, mul_zero]
        exact mul_nonneg (mul_nonneg (hκ0 0 hn) (hwE 0 hn).le) (abs_nonneg _)
    | succ n ih =>
      have hnk : n < k := Nat.lt_of_succ_le hn
      obtain ⟨⟨p, hp, hp1⟩, hEn, hE'n, hinv⟩ := ih hnk.le
      have hκn := hκ0 n hnk.le
      have hκn1 := hκ0 (n + 1) hn
      have hwmn := hwm n hnk.le
      have hwmn1 := hwm (n + 1) hn
      have hwEn := hwE n hnk.le
      have hwEn1 := hwE (n + 1) hn
      have hκle := hκ n hnk
      have hκ32 : κ n ≤ 1 / 32 := by linarith [h2κ n hnk]
      -- the activities of level `n` lie in their windows
      have hκw : 32 / 15 * κ n * wE n ≤ wE n := by
        have := mul_le_mul_of_nonneg_right hκ32 hwEn.le
        linarith
      have hwinE : ‖E n‖ ≤ wE n := hEn.trans hκw
      have hwinE' : ‖E' n‖ ≤ wE n := hE'n.trans hκw
      -- the activity bound at level `n + 1`
      have hact : ∀ (F : A n) (μ : ℝ), |μ| ≤ wm n → ‖F‖ ≤ 32 / 15 * κ n * wE n →
          ‖Φ n μ F‖ ≤ 32 / 15 * κ (n + 1) * wE (n + 1) := by
        intro F μ hμ hF
        have h := hΦ n hnk μ F hμ (hF.trans hκw)
        have h1 : ‖F‖ / wE n ≤ 32 / 15 * κ n := (div_le_iff₀ hwEn).2 hF
        have h2 : ‖F‖ / wE n / 16 + 2 * κ (n + 1) ≤ 32 / 15 * κ (n + 1) := by linarith
        calc ‖Φ n μ F‖ ≤ wE (n + 1) * (‖F‖ / wE n / 16 + 2 * κ (n + 1)) := h
          _ ≤ wE (n + 1) * (32 / 15 * κ (n + 1)) := mul_le_mul_of_nonneg_left h2 hwEn1.le
          _ = 32 / 15 * κ (n + 1) * wE (n + 1) := by ring
      have hEn1 : ‖E (n + 1)‖ ≤ 32 / 15 * κ (n + 1) * wE (n + 1) := by
        rw [(hrec n hnk).2]
        exact hact _ _ (hwin n hnk) hEn
      have hE'n1 : ‖E' (n + 1)‖ ≤ 32 / 15 * κ (n + 1) * wE (n + 1) := by
        rw [(hrec' n hnk).2]
        exact hact _ _ (hwin' n hnk) hE'n
      -- the extracted masses differ by at most `c κ_n² |m_n - m'_n|`
      have hY : wm n * (‖E n - E' n‖ / wE n) ≤ κ n * |m n - m' n| := by
        rw [mul_div_assoc', div_le_iff₀ hwEn]
        linarith
      have hδ : |mE n (E n) - mE n (E' n)| ≤ c * κ n ^ 2 * |m n - m' n| :=
        calc |mE n (E n) - mE n (E' n)| ≤ c * κ n * wm n * (‖E n - E' n‖ / wE n) :=
              hmE n hnk _ _ hwinE hwinE'
          _ = c * κ n * (wm n * (‖E n - E' n‖ / wE n)) := by ring
          _ ≤ c * κ n * (κ n * |m n - m' n|) :=
              mul_le_mul_of_nonneg_left hY (mul_nonneg hc hκn)
          _ = c * κ n ^ 2 * |m n - m' n| := by ring
      have ht0 : 0 ≤ c * κ n ^ 2 := mul_nonneg hc (sq_nonneg _)
      have ht : c * κ n ^ 2 ≤ 1 / 512 := by
        have := mul_le_mul (hcκ n hnk) hκ32 hκn (by norm_num : (0 : ℝ) ≤ 1 / 16)
        linarith
      -- the mass differences
      have hx1 : m (n + 1) - m' (n + 1) =
          L * ((m n - m' n) + (mE n (E n) - mE n (E' n))) := by
        rw [(hrec n hnk).1, (hrec' n hnk).1]
        ring
      have hlow : 511 / 512 * |m n - m' n| ≤
          |(m n - m' n) + (mE n (E n) - mE n (E' n))| := by
        have h1 := abs_sub ((m n - m' n) + (mE n (E n) - mE n (E' n)))
          (mE n (E n) - mE n (E' n))
        rw [add_sub_cancel_right] at h1
        have h2 := mul_le_mul_of_nonneg_right ht (abs_nonneg (m n - m' n))
        linarith
      have hxlow : 511 / 512 * (L * |m n - m' n|) ≤ |m (n + 1) - m' (n + 1)| := by
        rw [hx1, abs_mul, abs_of_pos hL]
        calc 511 / 512 * (L * |m n - m' n|) = L * (511 / 512 * |m n - m' n|) := by ring
          _ ≤ L * |(m n - m' n) + (mE n (E n) - mE n (E' n))| :=
              mul_le_mul_of_nonneg_left hlow hL.le
      -- the activity differences, in the normalised variables
      have hY1 : ‖E (n + 1) - E' (n + 1)‖ ≤ wE (n + 1) * (‖E n - E' n‖ / wE n / 16 +
          κ (n + 1) * (|m n - m' n| / wm n + ‖E n - E' n‖ / wE n)) := by
        rw [(hrec n hnk).2, (hrec' n hnk).2]
        exact hΦ' n hnk _ _ _ _ (hwin n hnk) (hwin' n hnk) hwinE hwinE'
      obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = |m n - m' n| / wm n := ⟨_, rfl⟩
      obtain ⟨u, hu⟩ : ∃ u, u = ‖E n - E' n‖ / wE n := ⟨_, rfl⟩
      rw [← hξ, ← hu] at hY1
      have hξ0 : 0 ≤ ξ := by
        rw [hξ]
        exact div_nonneg (abs_nonneg _) hwmn.le
      have huξ : u ≤ κ n * ξ := by
        rw [hu, hξ, ← mul_div_assoc, div_le_div_iff₀ hwEn hwmn]
        linarith
      have hbr : u / 16 + κ (n + 1) * (ξ + u) ≤ 35 / 32 * κ (n + 1) * ξ := by
        have h1 : u ≤ κ (n + 1) * ξ := huξ.trans (mul_le_mul_of_nonneg_right hκle hξ0)
        have h2 : κ (n + 1) * u ≤ κ (n + 1) * (1 / 32 * ξ) :=
          mul_le_mul_of_nonneg_left (huξ.trans (mul_le_mul_of_nonneg_right hκ32 hξ0)) hκn1
        linarith
      have hwm1 : wm (n + 1) ≤ L * wm n / 4 := by
        have h := hratio n hnk
        rw [inv_mul_le_iff₀ hL] at h
        linarith
      have hwmξ : wm (n + 1) * ξ ≤ L * |m n - m' n| / 4 := by
        rw [hξ, mul_div_assoc', div_le_iff₀ hwmn]
        have := mul_le_mul_of_nonneg_right hwm1 (abs_nonneg (m n - m' n))
        linarith
      have hinv1 : wm (n + 1) * ‖E (n + 1) - E' (n + 1)‖ ≤
          κ (n + 1) * wE (n + 1) * |m (n + 1) - m' (n + 1)| := by
        have h0 : 0 ≤ κ (n + 1) * wE (n + 1) * (L * |m n - m' n|) :=
          mul_nonneg (mul_nonneg hκn1 hwEn1.le) (mul_nonneg hL.le (abs_nonneg _))
        calc wm (n + 1) * ‖E (n + 1) - E' (n + 1)‖
            ≤ wm (n + 1) * (wE (n + 1) * (u / 16 + κ (n + 1) * (ξ + u))) :=
              mul_le_mul_of_nonneg_left hY1 hwmn1.le
          _ ≤ wm (n + 1) * (wE (n + 1) * (35 / 32 * κ (n + 1) * ξ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbr hwEn1.le) hwmn1.le
          _ = 35 / 32 * κ (n + 1) * wE (n + 1) * (wm (n + 1) * ξ) := by ring
          _ ≤ 35 / 32 * κ (n + 1) * wE (n + 1) * (L * |m n - m' n| / 4) :=
              mul_le_mul_of_nonneg_left hwmξ
                (mul_nonneg (mul_nonneg (by norm_num) hκn1) hwEn1.le)
          _ ≤ κ (n + 1) * wE (n + 1) * (511 / 512 * (L * |m n - m' n|)) := by linarith
          _ ≤ κ (n + 1) * wE (n + 1) * |m (n + 1) - m' (n + 1)| :=
              mul_le_mul_of_nonneg_left hxlow (mul_nonneg hκn1 hwEn1.le)
      -- the factor `1 + θ_n` of the step
      obtain ⟨θn, hθn, hθnb⟩ : ∃ θn, mE n (E n) - mE n (E' n) = θn * (m n - m' n) ∧
          |θn| ≤ c * κ n ^ 2 := by
        by_cases hx0 : m n - m' n = 0
        · refine ⟨0, ?_, by rw [abs_zero]; exact ht0⟩
          rw [hx0, abs_zero, mul_zero] at hδ
          rw [zero_mul]
          exact abs_nonpos_iff.1 hδ
        · refine ⟨(mE n (E n) - mE n (E' n)) / (m n - m' n), (div_mul_cancel₀ _ hx0).symm, ?_⟩
          rw [abs_div, div_le_iff₀ (abs_pos.2 hx0)]
          exact hδ
      have hp' : |p * (1 + θn) - 1| ≤ |p - 1| * (1 + c * κ n ^ 2) + c * κ n ^ 2 := by
        have h1 : |1 + θn| ≤ 1 + c * κ n ^ 2 := by
          calc |1 + θn| ≤ |1| + |θn| := abs_add_le _ _
            _ ≤ 1 + c * κ n ^ 2 := by rw [abs_one]; linarith
        calc |p * (1 + θn) - 1| = |(p - 1) * (1 + θn) + θn| := by congr 1; ring
          _ ≤ |(p - 1) * (1 + θn)| + |θn| := abs_add_le _ _
          _ = |p - 1| * |1 + θn| + |θn| := by rw [abs_mul]
          _ ≤ |p - 1| * (1 + c * κ n ^ 2) + c * κ n ^ 2 :=
              add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) hθnb
      refine ⟨⟨p * (1 + θn), ?_, ?_⟩, hEn1, hE'n1, hinv1⟩
      · rw [hx1, hθn, hp]
        ring
      · rw [Finset.sum_range_succ, Real.exp_add]
        have he1 := Real.add_one_le_exp (c * κ n ^ 2)
        have hS := Real.exp_pos (∑ j ∈ Finset.range n, c * κ j ^ 2)
        have h1 : |p - 1| * (1 + c * κ n ^ 2) ≤
            (Real.exp (∑ j ∈ Finset.range n, c * κ j ^ 2) - 1) * (1 + c * κ n ^ 2) :=
          mul_le_mul_of_nonneg_right hp1 (by linarith)
        have h2 : Real.exp (∑ j ∈ Finset.range n, c * κ j ^ 2) * (1 + c * κ n ^ 2) ≤
            Real.exp (∑ j ∈ Finset.range n, c * κ j ^ 2) * Real.exp (c * κ n ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) hS.le
        linarith
  obtain ⟨⟨p, hp, hp1⟩, hEk, hE'k, hinvk⟩ := key k le_rfl
  exact ⟨⟨p - 1, by rw [hp]; ring, hp1⟩, hEk, hE'k, hinvk⟩

/-- **Slope one at the printed weights** (QED3_supplement.tex 4c4750b, Proposition 6.3 (a),
l.4931–4937: `|θ| ≤ e_k^ε/15`; proof Step 4 l.5045–5073). The weights `w_j^m = e_j^{3/4-8ε}`,
`w_j^E = e_j^{1/4-7ε}`, `κ_j = e_j^ε` and the running charges `e_{j+1} = √L e_j` are those of
`tunedFlow_spec_rpow` (QED3.tex 31a47c5 l.13560–13600). Under the window estimates at these
weights below `k`, `c ≥ 0`, `L^{-5/8} ≤ 1/4` and the charge condition
`(c + 2) e_k^ε ≤ (1 - L^{-ε/2})/16` at the level `k`, two solutions of the coupling recursion from
`E_0 = E'_0 = 0` whose masses stay in the windows below `k` satisfy
`m_k - m'_k = L^k (m_0 - m'_0)(1 + θ)` with `|θ| ≤ e_k^ε/15`. -/
theorem slope_one_of_recursion_rpow {k : ℕ} {L c ε : ℝ} {e : ℕ → ℝ}
    (mE : ∀ j, A j → ℝ) (Φ : ∀ j, ℝ → A j → A (j + 1)) {m m' : ℕ → ℝ} {E E' : ∀ j, A j}
    (hL : 1 < L) (hL58 : L ^ (-5 / 8 : ℝ) ≤ 1 / 4) (hc : 0 ≤ c) (hε : 0 < ε)
    (he : ∀ j ≤ k, 0 < e j) (hrun : ∀ j < k, e (j + 1) = Real.sqrt L * e j)
    (hcharge : (c + 2) * e k ^ ε ≤ (1 - L ^ (-ε / 2)) / 16)
    (hmE : ∀ j < k, ∀ F F' : A j, ‖F‖ ≤ e j ^ (1 / 4 - 7 * ε) → ‖F'‖ ≤ e j ^ (1 / 4 - 7 * ε) →
      |mE j F - mE j F'| ≤
        c * e j ^ ε * e j ^ (3 / 4 - 8 * ε) * (‖F - F'‖ / e j ^ (1 / 4 - 7 * ε)))
    (hΦ : ∀ j < k, ∀ (μ : ℝ) (F : A j), |μ| ≤ e j ^ (3 / 4 - 8 * ε) →
      ‖F‖ ≤ e j ^ (1 / 4 - 7 * ε) → ‖Φ j μ F‖ ≤
        e (j + 1) ^ (1 / 4 - 7 * ε) * (‖F‖ / e j ^ (1 / 4 - 7 * ε) / 16 + 2 * e (j + 1) ^ ε))
    (hΦ' : ∀ j < k, ∀ (μ μ' : ℝ) (F F' : A j), |μ| ≤ e j ^ (3 / 4 - 8 * ε) →
      |μ'| ≤ e j ^ (3 / 4 - 8 * ε) → ‖F‖ ≤ e j ^ (1 / 4 - 7 * ε) →
      ‖F'‖ ≤ e j ^ (1 / 4 - 7 * ε) → ‖Φ j μ F - Φ j μ' F'‖ ≤ e (j + 1) ^ (1 / 4 - 7 * ε) *
        (‖F - F'‖ / e j ^ (1 / 4 - 7 * ε) / 16 + e (j + 1) ^ ε *
          (|μ - μ'| / e j ^ (3 / 4 - 8 * ε) + ‖F - F'‖ / e j ^ (1 / 4 - 7 * ε))))
    (hE0 : E 0 = 0) (hE0' : E' 0 = 0)
    (hrec : ∀ j < k, m (j + 1) = L * (m j + mE j (E j)) ∧ E (j + 1) = Φ j (m j) (E j))
    (hrec' : ∀ j < k, m' (j + 1) = L * (m' j + mE j (E' j)) ∧ E' (j + 1) = Φ j (m' j) (E' j))
    (hwin : ∀ j < k, |m j| ≤ e j ^ (3 / 4 - 8 * ε))
    (hwin' : ∀ j < k, |m' j| ≤ e j ^ (3 / 4 - 8 * ε)) :
    ∃ θ, m k - m' k = L ^ k * (m 0 - m' 0) * (1 + θ) ∧ |θ| ≤ e k ^ ε / 15 := by
  have hL0 : 0 < L := by linarith
  obtain ⟨q, hq⟩ : ∃ q, q = L ^ (-ε / 2) := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by
    rw [hq]
    exact Real.rpow_nonneg hL0.le _
  have hq1 : q < 1 := by
    rw [hq]
    exact Real.rpow_lt_one_of_one_lt_of_neg hL (by linarith)
  rw [← hq] at hcharge
  have hκ0 : ∀ j ≤ k, 0 ≤ e j ^ ε := fun j hj ↦ Real.rpow_nonneg (he j hj).le _
  have hκθ : ∀ j < k, e j ^ ε = q * e (j + 1) ^ ε := fun j hj ↦ by
    rw [hq, hrun j hj]
    exact rpow_eq_rpow_neg_mul_rpow_sqrt_mul hL0 (he j hj.le).le ε
  have hκ : ∀ j < k, e j ^ ε ≤ e (j + 1) ^ ε := fun j hj ↦ by
    rw [hκθ j hj]
    exact mul_le_of_le_one_left (hκ0 _ hj) hq1.le
  have hmono : ∀ j ≤ k, e j ^ ε ≤ e k ^ ε := by
    intro j hj
    induction hj using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ j hj ih => exact (hκ j hj).trans ih
  have hk16 : (c + 2) * e k ^ ε ≤ 1 / 16 := by linarith
  have hκ16 : ∀ j ≤ k, (c + 2) * e j ^ ε ≤ 1 / 16 := fun j hj ↦
    (mul_le_mul_of_nonneg_left (hmono j hj) (by linarith)).trans hk16
  obtain ⟨⟨θ, hθ, hθb⟩, -, -, -⟩ := slope_one_of_recursion
    (wm := fun j ↦ e j ^ (3 / 4 - 8 * ε)) (wE := fun j ↦ e j ^ (1 / 4 - 7 * ε))
    (κ := fun j ↦ e j ^ ε) mE Φ hL0 hc
    (fun j hj ↦ Real.rpow_pos_of_pos (he j hj) _) (fun j hj ↦ Real.rpow_pos_of_pos (he j hj) _)
    hκ0 hκ
    (fun j hj ↦ by
      have h1 := hκ16 j hj.le
      have h2 := hκ0 j hj.le
      change c * e j ^ ε ≤ 1 / 16
      linarith)
    (fun j hj ↦ by
      have h1 := hκ16 j hj.le
      have h2 := mul_nonneg hc (hκ0 j hj.le)
      change 2 * e j ^ ε ≤ 1 / 16
      linarith)
    (fun j hj ↦ by
      rw [hrun j hj]
      exact inv_mul_massWindow_le hL.le (he j hj.le).le hε.le hL58)
    hmE hΦ hΦ' hE0 hE0' hrec hrec' hwin hwin'
  have hθb' : |θ| ≤ Real.exp (∑ j ∈ Finset.range k, c * (e j ^ ε) ^ 2) - 1 := hθb
  refine ⟨θ, hθ, hθb'.trans ?_⟩
  -- the sum `∑_{j<k} c κ_j²` is at most `κ_k/16`
  have hS : ∀ n ≤ k, (1 - q) * ∑ j ∈ Finset.range n, c * (e j ^ ε) ^ 2 ≤
      c * q * (e n ^ ε) ^ 2 := by
    intro n hn
    induction n with
    | zero =>
      rw [Finset.sum_range_zero, mul_zero]
      exact mul_nonneg (mul_nonneg hc hq0) (sq_nonneg _)
    | succ n ih =>
      have hnk : n < k := Nat.lt_of_succ_le hn
      have h1 := ih hnk.le
      have h2 : q ^ 2 ≤ q := by nlinarith
      have h3 : c * (e n ^ ε) ^ 2 ≤ c * q * (e (n + 1) ^ ε) ^ 2 := by
        rw [hκθ n hnk]
        have := mul_le_mul_of_nonneg_right h2 (mul_nonneg hc (sq_nonneg (e (n + 1) ^ ε)))
        linarith
      rw [Finset.sum_range_succ, mul_add]
      linarith
  have hck : c * e k ^ ε ≤ (1 - q) / 16 := by
    have := hκ0 k le_rfl
    linarith
  have hSk : ∑ j ∈ Finset.range k, c * (e j ^ ε) ^ 2 ≤ e k ^ ε / 16 := by
    have hek := hκ0 k le_rfl
    have h1 : c * q * (e k ^ ε) ^ 2 ≤ (1 - q) * (e k ^ ε / 16) := by
      have h2 := mul_le_mul_of_nonneg_left hck (mul_nonneg hq0 hek)
      have h3 := mul_le_mul_of_nonneg_right hq1.le (mul_nonneg hek (by linarith : (0 : ℝ) ≤ 1 - q))
      linarith
    exact le_of_mul_le_mul_left ((hS k le_rfl).trans h1) (by linarith)
  have hS0 : 0 ≤ ∑ j ∈ Finset.range k, c * (e j ^ ε) ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg hc (sq_nonneg _)
  obtain ⟨S, hSdef⟩ : ∃ S, S = ∑ j ∈ Finset.range k, c * (e j ^ ε) ^ 2 := ⟨_, rfl⟩
  rw [← hSdef] at hS0 hSk ⊢
  have hek : e k ^ ε ≤ 1 / 32 := by
    have := mul_nonneg hc (hκ0 k le_rfl)
    linarith
  have hS1 : S ≤ 1 / 16 := by linarith
  have h1 := Real.add_one_le_exp (-S)
  have h2 : Real.exp S * Real.exp (-S) = 1 := by
    rw [← Real.exp_add]
    simp
  have h3 : Real.exp S * (1 - S) ≤ 1 := by
    calc Real.exp S * (1 - S) ≤ Real.exp S * Real.exp (-S) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos S).le
      _ = 1 := h2
  have h4 : Real.exp S ≤ 16 / 15 := by nlinarith [Real.exp_pos S]
  have h5 := mul_le_mul_of_nonneg_left h4 hS0
  linarith

/-- **Slope one for two forward trajectories** (QED3_supplement.tex 4c4750b, Proposition 6.3 (a),
l.4931–4937): `slope_one_of_recursion` for the forward trajectories from two initial masses `a`,
`a'`. If both keep `|m_j| ≤ w_j^m` for `j < k`, then `m_k - m'_k = L^k (a - a')(1 + θ)` with
`|θ| ≤ exp(∑_{j<k} c κ_j²) - 1`. -/
theorem forwardTrajectory_slope_one {k : ℕ} {L c : ℝ} {wm wE κ : ℕ → ℝ}
    (mE : ∀ j, A j → ℝ) (Φ : ∀ j, ℝ → A j → A (j + 1)) (a a' : ℝ)
    (hL : 0 < L) (hc : 0 ≤ c) (hwm : ∀ j ≤ k, 0 < wm j) (hwE : ∀ j ≤ k, 0 < wE j)
    (hκ0 : ∀ j ≤ k, 0 ≤ κ j) (hκ : ∀ j < k, κ j ≤ κ (j + 1))
    (hcκ : ∀ j < k, c * κ j ≤ 1 / 16) (h2κ : ∀ j < k, 2 * κ j ≤ 1 / 16)
    (hratio : ∀ j < k, L⁻¹ * wm (j + 1) ≤ wm j / 4)
    (hmE : ∀ j < k, ∀ F F' : A j, ‖F‖ ≤ wE j → ‖F'‖ ≤ wE j →
      |mE j F - mE j F'| ≤ c * κ j * wm j * (‖F - F'‖ / wE j))
    (hΦ : ∀ j < k, ∀ (μ : ℝ) (F : A j), |μ| ≤ wm j → ‖F‖ ≤ wE j →
      ‖Φ j μ F‖ ≤ wE (j + 1) * (‖F‖ / wE j / 16 + 2 * κ (j + 1)))
    (hΦ' : ∀ j < k, ∀ (μ μ' : ℝ) (F F' : A j), |μ| ≤ wm j → |μ'| ≤ wm j → ‖F‖ ≤ wE j →
      ‖F'‖ ≤ wE j → ‖Φ j μ F - Φ j μ' F'‖ ≤
        wE (j + 1) * (‖F - F'‖ / wE j / 16 + κ (j + 1) * (|μ - μ'| / wm j + ‖F - F'‖ / wE j)))
    (hwin : ∀ j < k, |(forwardTrajectory L mE Φ a j).1| ≤ wm j)
    (hwin' : ∀ j < k, |(forwardTrajectory L mE Φ a' j).1| ≤ wm j) :
    ∃ θ, (forwardTrajectory L mE Φ a k).1 - (forwardTrajectory L mE Φ a' k).1 =
      L ^ k * (a - a') * (1 + θ) ∧ |θ| ≤ Real.exp (∑ j ∈ Finset.range k, c * κ j ^ 2) - 1 :=
  (slope_one_of_recursion (m := fun j ↦ (forwardTrajectory L mE Φ a j).1)
    (m' := fun j ↦ (forwardTrajectory L mE Φ a' j).1)
    (E := fun j ↦ (forwardTrajectory L mE Φ a j).2)
    (E' := fun j ↦ (forwardTrajectory L mE Φ a' j).2) mE Φ hL hc hwm hwE hκ0 hκ hcκ h2κ hratio
    hmE hΦ hΦ' rfl rfl (fun _ _ ↦ ⟨rfl, rfl⟩) (fun _ _ ↦ ⟨rfl, rfl⟩) hwin hwin').1

/-- **Slope one for two forward trajectories at the printed weights** (QED3_supplement.tex
4c4750b, Proposition 6.3 (a), l.4931–4937): `slope_one_of_recursion_rpow` for the forward
trajectories from two initial masses `a`, `a'`: `m_k - m'_k = L^k (a - a')(1 + θ)` with
`|θ| ≤ e_k^ε/15`. -/
theorem forwardTrajectory_slope_one_rpow {k : ℕ} {L c ε : ℝ} {e : ℕ → ℝ}
    (mE : ∀ j, A j → ℝ) (Φ : ∀ j, ℝ → A j → A (j + 1)) (a a' : ℝ)
    (hL : 1 < L) (hL58 : L ^ (-5 / 8 : ℝ) ≤ 1 / 4) (hc : 0 ≤ c) (hε : 0 < ε)
    (he : ∀ j ≤ k, 0 < e j) (hrun : ∀ j < k, e (j + 1) = Real.sqrt L * e j)
    (hcharge : (c + 2) * e k ^ ε ≤ (1 - L ^ (-ε / 2)) / 16)
    (hmE : ∀ j < k, ∀ F F' : A j, ‖F‖ ≤ e j ^ (1 / 4 - 7 * ε) → ‖F'‖ ≤ e j ^ (1 / 4 - 7 * ε) →
      |mE j F - mE j F'| ≤
        c * e j ^ ε * e j ^ (3 / 4 - 8 * ε) * (‖F - F'‖ / e j ^ (1 / 4 - 7 * ε)))
    (hΦ : ∀ j < k, ∀ (μ : ℝ) (F : A j), |μ| ≤ e j ^ (3 / 4 - 8 * ε) →
      ‖F‖ ≤ e j ^ (1 / 4 - 7 * ε) → ‖Φ j μ F‖ ≤
        e (j + 1) ^ (1 / 4 - 7 * ε) * (‖F‖ / e j ^ (1 / 4 - 7 * ε) / 16 + 2 * e (j + 1) ^ ε))
    (hΦ' : ∀ j < k, ∀ (μ μ' : ℝ) (F F' : A j), |μ| ≤ e j ^ (3 / 4 - 8 * ε) →
      |μ'| ≤ e j ^ (3 / 4 - 8 * ε) → ‖F‖ ≤ e j ^ (1 / 4 - 7 * ε) →
      ‖F'‖ ≤ e j ^ (1 / 4 - 7 * ε) → ‖Φ j μ F - Φ j μ' F'‖ ≤ e (j + 1) ^ (1 / 4 - 7 * ε) *
        (‖F - F'‖ / e j ^ (1 / 4 - 7 * ε) / 16 + e (j + 1) ^ ε *
          (|μ - μ'| / e j ^ (3 / 4 - 8 * ε) + ‖F - F'‖ / e j ^ (1 / 4 - 7 * ε))))
    (hwin : ∀ j < k, |(forwardTrajectory L mE Φ a j).1| ≤ e j ^ (3 / 4 - 8 * ε))
    (hwin' : ∀ j < k, |(forwardTrajectory L mE Φ a' j).1| ≤ e j ^ (3 / 4 - 8 * ε)) :
    ∃ θ, (forwardTrajectory L mE Φ a k).1 - (forwardTrajectory L mE Φ a' k).1 =
      L ^ k * (a - a') * (1 + θ) ∧ |θ| ≤ e k ^ ε / 15 :=
  slope_one_of_recursion_rpow (m := fun j ↦ (forwardTrajectory L mE Φ a j).1)
    (m' := fun j ↦ (forwardTrajectory L mE Φ a' j).1)
    (E := fun j ↦ (forwardTrajectory L mE Φ a j).2)
    (E' := fun j ↦ (forwardTrajectory L mE Φ a' j).2) mE Φ hL hL58 hc hε he hrun hcharge hmE hΦ
    hΦ' rfl rfl (fun _ _ ↦ ⟨rfl, rfl⟩) (fun _ _ ↦ ⟨rfl, rfl⟩) hwin hwin'

end SlopeOne

end AbelianGauge
