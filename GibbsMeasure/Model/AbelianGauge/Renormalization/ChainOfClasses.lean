/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.Constants
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.Int.Log

/-!
# The chain of classes: two-sided bounds from one anchor

QED3_supplement.tex 4c4750b, proof of Theorem 6.1 (l.5379–5420), with the classes
`I_h = (1/(L h), 1/h]` of l.4812–4815. Real analysis only: a function `φ` (the print's
`φ_N(m) = m + m_{0,N}(e; m)/η`), the classes `I_{L^j h}`, the estimate (M) of Proposition 6.3 (c)
on each class and the junction estimate (J) of Proposition 6.3 (d) at each junction are
hypotheses. Here:

* `AbelianGauge.le_sub_of_chainOfClasses`: along points `top_0 > top_1 > ⋯ > top_J` with (M) on
  each `(top_{j+1}, top_j]` and (J) at each `top_{j+1}`, the lower bound of Step 2
  (l.5391–5399);
* `AbelianGauge.le_of_chainOfClasses`: in the classes of `h`, from the anchor
  `φ(1/(L^J h)) ≥ -A` and `1/(L^J h) ≤ B`, `mbar (1 - min(1/12, 4 g x)) - (A + 3 B) ≤ φ(mbar)`
  (Steps 1–3, with `κ_j ≤ g^j x`, `2 g ≤ L` and `L ≥ 4`);
* `AbelianGauge.half_le_and_le_two_of_chainOfClasses`: under `A + 3 B ≤ mbar/4` and an upper
  bound `φ(mbar) ≤ mbar (1 + u)`, `u ≤ 1`: `mbar/2 ≤ φ(mbar) ≤ 2 mbar` (Step 4);
* `AbelianGauge.le_of_chainOfClasses_rpow` and
  `AbelianGauge.half_le_and_le_two_of_chainOfClasses_rpow`: the same in the print's letters,
  `κ_j = e_j^ε`, `w_j/a_j ≤ e_j^{3/4-9ε}/(8 L h_j)`, `e_j ≤ L^{j/2} e h^{1/2}`, `A = C_W e²`,
  `B = L e²/e_1²`, `ε_e = min(1/12, 4 (L^{1/2} e h^{1/2})^ε)` and `e² ≤ mbar/(4 C_♮)` with
  `C_♮ = C_W + 3 L e_1^{-2}` (l.4840–4844).
* `AbelianGauge.mul_sqrt_pow_toNat_log_inv_le_of_le_sqrt`: on the range `e ≤ (m̄/(4C))^{1/2}`
  with `1 ≤ 4 C ē²`, the charge of the class of `m̄` is below the ceiling, `e h(m̄)^{1/2} ≤ ē`;
* `AbelianGauge.half_le_of_chainOfClasses_ceiling`: the same over all classes below a charge
  ceiling `ē`, with the class of `mbar`, the index `h_J` and `m_♭ ≤ L e²/ē²` derived, the class
  constants `e_⋆`, `w_⋆/a_⋆` and (M), (J), the anchor as hypotheses per class.

## References

* QED3_supplement.tex 4c4750b: l.4812–4844, Theorem 6.1 l.4871–4894, Proposition 6.3 (c), (d)
  l.4950–4964, proof of Theorem 6.1 l.5379–5420.
-/

@[expose] public section

namespace AbelianGauge

/-- **The chain of classes** (QED3_supplement.tex 4c4750b, proof of Theorem 6.1, Step 2,
l.5391–5399). Let `top_0 > top_1 > ⋯ > top_J`, `0 ≤ κ_j ≤ 1` and `ω_j > 0` (the print's `e_j^ε`
and `w_j/a_j`). If on each segment `(top_{j+1}, top_j]` the function `φ` satisfies (M) of
Proposition 6.3 (c), `|φ(m'') - φ(m') - (m'' - m')| ≤ κ_j ((m'' - m') + ω_j)` for `m' < m''`, and
at each junction `top_{j+1}` the estimate (J) of Proposition 6.3 (d),
`φ(m) - φ(top_{j+1}) ≥ -ω_j/6` for `m` in the segment with `m - top_{j+1} ≤ ω_j/2`, then
`φ(top_0) - φ(top_J) ≥ (top_0 - top_J) - ∑_j κ_j (top_j - top_{j+1}) - ∑_j ω_j (2/3 + κ_j)`. -/
theorem le_sub_of_chainOfClasses {φ : ℝ → ℝ} {top κ ω : ℕ → ℝ} {J : ℕ}
    (htop : ∀ j < J, top (j + 1) < top j) (hκ0 : ∀ j < J, 0 ≤ κ j) (hκ1 : ∀ j < J, κ j ≤ 1)
    (hω : ∀ j < J, 0 < ω j)
    (hM : ∀ j < J, ∀ m' m'', top (j + 1) < m' → m' < m'' → m'' ≤ top j →
      |φ m'' - φ m' - (m'' - m')| ≤ κ j * ((m'' - m') + ω j))
    (hJ : ∀ j < J, ∀ m, top (j + 1) < m → m ≤ top j → m - top (j + 1) ≤ ω j / 2 →
      -(ω j / 6) ≤ φ m - φ (top (j + 1))) :
    top 0 - top J - ∑ j ∈ Finset.range J, κ j * (top j - top (j + 1)) -
      ∑ j ∈ Finset.range J, ω j * (2 / 3 + κ j) ≤ φ (top 0) - φ (top J) := by
  have step : ∀ j < J, top j - top (j + 1) - κ j * (top j - top (j + 1)) -
      ω j * (2 / 3 + κ j) ≤ φ (top j) - φ (top (j + 1)) := by
    intro j hj
    have hκj := hκ0 j hj
    have hωj := hω j hj
    obtain ⟨mc, hmc⟩ : ∃ mc, mc = min (top (j + 1) + ω j / 2) (top j) := ⟨_, rfl⟩
    have hmc1 : top (j + 1) < mc := by
      rw [hmc]
      exact lt_min (by linarith) (htop j hj)
    have hmc2 : mc ≤ top j := by
      rw [hmc]
      exact min_le_right _ _
    have hmc3 : mc ≤ top (j + 1) + ω j / 2 := by
      rw [hmc]
      exact min_le_left _ _
    have hJj := hJ j hj mc hmc1 hmc2 (by linarith)
    have hκω := mul_nonneg hκj hωj.le
    have hMj : (top j - mc) * (1 - κ j) - κ j * ω j ≤ φ (top j) - φ mc := by
      rcases hmc2.lt_or_eq with hlt | heq
      · have h1 := hM j hj mc (top j) hmc1 hlt le_rfl
        have h2 := neg_abs_le (φ (top j) - φ mc - (top j - mc))
        linarith
      · rw [heq]
        linarith
    have h1 : (top j - top (j + 1) - ω j / 2) * (1 - κ j) ≤ (top j - mc) * (1 - κ j) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith [hκ1 j hj])
    linarith
  have key : ∀ n ≤ J, top 0 - top n - ∑ j ∈ Finset.range n, κ j * (top j - top (j + 1)) -
      ∑ j ∈ Finset.range n, ω j * (2 / 3 + κ j) ≤ φ (top 0) - φ (top n) := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := ih (Nat.le_of_succ_le hn)
      have h2 := step n (Nat.lt_of_succ_le hn)
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      linarith
  exact key J le_rfl

/-- **The lower bound from one anchor through the chain of classes** (QED3_supplement.tex
4c4750b, proof of Theorem 6.1, Steps 1–3, l.5384–5410). Let `L ≥ 4`, `h > 0`,
`mbar ∈ (1/(L h), 1/h]` and `J ≥ 0`; the classes are `(1/(L^{j+1} h), 1/(L^j h)]` for `j ≤ J`,
and `1/(L^J h)` is the print's `m_♭`. Assume, for `j ≤ J`, `0 ≤ κ_j ≤ 1/48` and
`0 < ω_j ≤ κ_j/(8 L^{j+1} h)`; for `j < J`, `κ_j ≤ g^j x` with `1 ≤ g`, `2 g ≤ L` and `0 ≤ x`;
(M) on each class `j ≤ J` with the constants `κ_j`, `ω_j`; (J) at each junction `1/(L^{j+1} h)`,
`j < J`; the anchor `φ(m_♭) ≥ -A` and `m_♭ ≤ B`. Then
`mbar (1 - min(1/12, 4 g x)) - (A + 3 B) ≤ φ(mbar)`. In the print `κ_j = e_j^ε`,
`ω_j = w_j/a_j`, `g = L^{ε/2}`, `x = (e h^{1/2})^ε`, `A = C_W e²` and `B = L e²/e_1²`
(`le_of_chainOfClasses_rpow`). -/
theorem le_of_chainOfClasses {φ : ℝ → ℝ} {κ ω : ℕ → ℝ} {L h mbar g x A B : ℝ} {J : ℕ}
    (hL : 4 ≤ L) (hh : 0 < h) (hmbar : (L * h)⁻¹ < mbar) (hmbar1 : mbar ≤ h⁻¹)
    (hg : 1 ≤ g) (hgL : 2 * g ≤ L) (hx : 0 ≤ x)
    (hκ0 : ∀ j ≤ J, 0 ≤ κ j) (hκ48 : ∀ j ≤ J, κ j ≤ 1 / 48) (hκx : ∀ j < J, κ j ≤ g ^ j * x)
    (hω0 : ∀ j ≤ J, 0 < ω j) (hω : ∀ j ≤ J, ω j ≤ κ j / (8 * (L ^ (j + 1) * h)))
    (hM : ∀ j ≤ J, ∀ m' m'', (L ^ (j + 1) * h)⁻¹ < m' → m' < m'' → m'' ≤ (L ^ j * h)⁻¹ →
      |φ m'' - φ m' - (m'' - m')| ≤ κ j * ((m'' - m') + ω j))
    (hJ : ∀ j < J, ∀ m, (L ^ (j + 1) * h)⁻¹ < m → m ≤ (L ^ j * h)⁻¹ →
      m - (L ^ (j + 1) * h)⁻¹ ≤ ω j / 2 → -(ω j / 6) ≤ φ m - φ ((L ^ (j + 1) * h)⁻¹))
    (hanchor : -A ≤ φ ((L ^ J * h)⁻¹)) (hB : (L ^ J * h)⁻¹ ≤ B) :
    mbar * (1 - min (1 / 12) (4 * g * x)) - (A + 3 * B) ≤ φ mbar := by
  have hL0 : 0 < L := by linarith
  have hL1 : 1 < L := by linarith
  have hmbar0 : 0 < mbar := (inv_pos.2 (mul_pos hL0 hh)).trans hmbar
  have hε0 : 0 ≤ min (1 / 12) (4 * g * x) :=
    le_min (by norm_num) (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hx)
  have hεm := mul_nonneg hmbar0.le hε0
  have hcpos : ∀ j : ℕ, 0 < (L ^ j * h)⁻¹ := fun j ↦ inv_pos.2 (mul_pos (pow_pos hL0 j) hh)
  cases J with
  | zero =>
    rw [pow_zero, one_mul] at hanchor hB
    have hκ0' := hκ0 0 le_rfl
    have hκ48' := hκ48 0 le_rfl
    have hω0' := hω0 0 le_rfl
    have hc1 : (L ^ (0 + 1) * h)⁻¹ = (L * h)⁻¹ := by rw [zero_add, pow_one]
    have hωb : ω 0 ≤ κ 0 * mbar / 8 := by
      have h1 : ω 0 ≤ κ 0 * (L ^ (0 + 1) * h)⁻¹ / 8 := (hω 0 le_rfl).trans_eq (by ring)
      rw [hc1] at h1
      have h2 := mul_le_mul_of_nonneg_left hmbar.le hκ0'
      linarith
    have hlow : -A - (h⁻¹ - mbar) - κ 0 * (h⁻¹ - mbar) - κ 0 * ω 0 ≤ φ mbar := by
      rcases hmbar1.lt_or_eq with hlt | heq
      · have h1 := hM 0 le_rfl mbar h⁻¹ (by rwa [hc1]) hlt
          (le_of_eq (by rw [pow_zero, one_mul]))
        have h2 := le_abs_self (φ h⁻¹ - φ mbar - (h⁻¹ - mbar))
        linarith
      · rw [heq]
        have := mul_nonneg hκ0' hω0'.le
        linarith
    have h3 := mul_le_mul hκ48' (show h⁻¹ - mbar ≤ h⁻¹ by linarith) (by linarith)
      (by norm_num : (0 : ℝ) ≤ 1 / 48)
    have h4 := mul_le_mul hκ48' hωb hω0'.le (by norm_num : (0 : ℝ) ≤ 1 / 48)
    have h5 := mul_le_mul_of_nonneg_left hκ48' hmbar0.le
    linarith
  | succ J' =>
    obtain ⟨top, htop0, htopS⟩ : ∃ top : ℕ → ℝ, top 0 = mbar ∧
        ∀ i, top (i + 1) = (L ^ (i + 1) * h)⁻¹ :=
      ⟨fun j ↦ if j = 0 then mbar else (L ^ j * h)⁻¹, by simp, fun i ↦ by simp⟩
    have hcsucc : ∀ j : ℕ, (L ^ (j + 1) * h)⁻¹ = L⁻¹ * (L ^ j * h)⁻¹ := fun j ↦ by
      rw [show L ^ (j + 1) * h = L * (L ^ j * h) by ring, mul_inv]
    have hrlt : L⁻¹ < 1 := inv_lt_one_of_one_lt₀ hL1
    have htople : ∀ j, top j ≤ (L ^ j * h)⁻¹ := by
      intro j
      rcases j with _ | i
      · rw [htop0, pow_zero, one_mul]
        exact hmbar1
      · exact (htopS i).le
    have hchain := le_sub_of_chainOfClasses (φ := φ) (top := top) (κ := κ) (ω := ω)
      (J := J' + 1)
      (fun j _ ↦ by
        rcases j with _ | i
        · rw [htopS, htop0, zero_add, pow_one]
          exact hmbar
        · rw [htopS, htopS, hcsucc (i + 1)]
          exact mul_lt_of_lt_one_left (hcpos _) hrlt)
      (fun j hj ↦ hκ0 j hj.le) (fun j hj ↦ (hκ48 j hj.le).trans (by norm_num))
      (fun j hj ↦ hω0 j hj.le)
      (fun j hj m' m'' h1 h2 h3 ↦
        hM j hj.le m' m'' (by rwa [htopS] at h1) h2 (h3.trans (htople j)))
      (fun j hj m h1 h2 h3 ↦ by
        rw [htopS] at h1 h3 ⊢
        exact hJ j hj m h1 (h2.trans (htople j)) h3)
    rw [htop0, htopS] at hchain
    -- the two error sums of Step 3, split at the class of `mbar`
    have hsplit : ∑ j ∈ Finset.range (J' + 1), κ j * (top j - top (j + 1)) +
        ∑ j ∈ Finset.range (J' + 1), ω j * (2 / 3 + κ j) =
        ∑ i ∈ Finset.range J', (κ (i + 1) * (top (i + 1) - top (i + 1 + 1)) +
          ω (i + 1) * (2 / 3 + κ (i + 1))) +
        (κ 0 * (top 0 - top (0 + 1)) + ω 0 * (2 / 3 + κ 0)) := by
      rw [← Finset.sum_add_distrib, Finset.sum_range_succ']
    have hr0 : 0 ≤ L⁻¹ := inv_nonneg.2 hL0.le
    have hLL : L⁻¹ * L = 1 := inv_mul_cancel₀ hL0.ne'
    have hr4 : L⁻¹ ≤ 1 / 4 := by
      have h1 := mul_nonneg hr0 (show (0 : ℝ) ≤ L - 4 by linarith)
      linarith
    have hgr0 : 0 ≤ g * L⁻¹ := mul_nonneg (by linarith) hr0
    have hgr : g * L⁻¹ ≤ 1 / 2 := by
      have h1 := mul_le_mul_of_nonneg_right (show g ≤ L / 2 by linarith) hr0
      linarith
    have hci : ∀ i : ℕ, (L ^ (i + 1) * h)⁻¹ ≤ L⁻¹ ^ i * mbar := fun i ↦ by
      rw [show L ^ (i + 1) * h = L ^ i * (L * h) by ring, mul_inv, inv_pow]
      exact mul_le_mul_of_nonneg_left hmbar.le (inv_nonneg.2 (pow_nonneg hL0.le i))
    have hκ0z := hκ0 0 (Nat.zero_le _)
    have hT0 : κ 0 * (top 0 - top (0 + 1)) + ω 0 * (2 / 3 + κ 0) ≤
        139 / 128 * (κ 0 * mbar) := by
      rw [htop0, htopS]
      have h1 : κ 0 * (mbar - (L ^ (0 + 1) * h)⁻¹) ≤ κ 0 * mbar :=
        mul_le_mul_of_nonneg_left (by linarith [hcpos (0 + 1)]) hκ0z
      have h2 : ω 0 ≤ κ 0 * mbar / 8 := by
        have h3 : ω 0 ≤ κ 0 * (L ^ (0 + 1) * h)⁻¹ / 8 :=
          (hω 0 (Nat.zero_le _)).trans_eq (by ring)
        have h4 := mul_le_mul_of_nonneg_left (hci 0) hκ0z
        rw [pow_zero, one_mul] at h4
        linarith
      have h5 : ω 0 * (2 / 3 + κ 0) ≤ κ 0 * mbar / 8 * (11 / 16) :=
        mul_le_mul h2 (by linarith [hκ48 0 (Nat.zero_le _)]) (by linarith)
          (by have := mul_nonneg hκ0z hmbar0.le; linarith)
      linarith
    have hTi : ∀ i < J', κ (i + 1) * (top (i + 1) - top (i + 1 + 1)) +
        ω (i + 1) * (2 / 3 + κ (i + 1)) ≤ 523 / 512 * (κ (i + 1) * L⁻¹ ^ i * mbar) := by
      intro i hi
      have hk0 := hκ0 (i + 1) (by omega)
      have hk48 := hκ48 (i + 1) (by omega)
      rw [htopS, htopS]
      have hP : 0 ≤ κ (i + 1) * L⁻¹ ^ i * mbar :=
        mul_nonneg (mul_nonneg hk0 (pow_nonneg hr0 i)) hmbar0.le
      have h1 : κ (i + 1) * ((L ^ (i + 1) * h)⁻¹ - (L ^ (i + 1 + 1) * h)⁻¹) ≤
          κ (i + 1) * L⁻¹ ^ i * mbar := by
        have h6 := mul_le_mul_of_nonneg_left (hci i) hk0
        have h7 := mul_nonneg hk0 (hcpos (i + 1 + 1)).le
        linarith
      have h2 : ω (i + 1) ≤ κ (i + 1) * L⁻¹ ^ i * mbar / 32 := by
        have h3 : ω (i + 1) ≤ κ (i + 1) * (L ^ (i + 1 + 1) * h)⁻¹ / 8 :=
          (hω (i + 1) (by omega)).trans_eq (by ring)
        have h4 := mul_le_mul_of_nonneg_left (hci (i + 1)) hk0
        have h5 : κ (i + 1) * (L⁻¹ ^ (i + 1) * mbar) ≤ κ (i + 1) * L⁻¹ ^ i * mbar / 4 := by
          rw [pow_succ]
          have := mul_le_mul_of_nonneg_left hr4 hP
          linarith
        linarith
      have h6 : ω (i + 1) * (2 / 3 + κ (i + 1)) ≤ κ (i + 1) * L⁻¹ ^ i * mbar / 32 * (11 / 16) :=
        mul_le_mul h2 (by linarith) (by linarith) (by linarith)
      linarith
    have hsumT : ∑ i ∈ Finset.range J', (κ (i + 1) * (top (i + 1) - top (i + 1 + 1)) +
        ω (i + 1) * (2 / 3 + κ (i + 1))) ≤
        ∑ i ∈ Finset.range J', 523 / 512 * (κ (i + 1) * L⁻¹ ^ i * mbar) :=
      Finset.sum_le_sum fun i hi ↦ hTi i (Finset.mem_range.1 hi)
    have hG : ∀ q : ℝ, 0 ≤ q → ∀ n : ℕ, (1 - q) * ∑ i ∈ Finset.range n, q ^ i ≤ 1 :=
      fun q hq n ↦ by
        rw [mul_neg_geom_sum]
        have := pow_nonneg hq n
        linarith
    have hG1 : ∑ i ∈ Finset.range J', L⁻¹ ^ i ≤ 4 / 3 := by
      have h1 := hG L⁻¹ hr0 J'
      have h2 : 0 ≤ ∑ i ∈ Finset.range J', L⁻¹ ^ i :=
        Finset.sum_nonneg fun i _ ↦ pow_nonneg hr0 i
      have h3 := mul_le_mul_of_nonneg_right hr4 h2
      linarith
    have hG2 : ∑ i ∈ Finset.range J', (g * L⁻¹) ^ i ≤ 2 := by
      have h1 := hG (g * L⁻¹) hgr0 J'
      have h2 : 0 ≤ ∑ i ∈ Finset.range J', (g * L⁻¹) ^ i :=
        Finset.sum_nonneg fun i _ ↦ pow_nonneg hgr0 i
      have h3 := mul_le_mul_of_nonneg_right hgr h2
      linarith
    have hA : ∑ i ∈ Finset.range J', 523 / 512 * (κ (i + 1) * L⁻¹ ^ i * mbar) ≤
        523 / 512 * (1 / 48) * mbar * (4 / 3) := by
      calc ∑ i ∈ Finset.range J', 523 / 512 * (κ (i + 1) * L⁻¹ ^ i * mbar)
          ≤ ∑ i ∈ Finset.range J', 523 / 512 * (1 / 48) * mbar * L⁻¹ ^ i := by
            apply Finset.sum_le_sum
            intro i hi
            have hk48 := hκ48 (i + 1) (by have := Finset.mem_range.1 hi; omega)
            have := mul_le_mul_of_nonneg_right hk48 (mul_nonneg (pow_nonneg hr0 i) hmbar0.le)
            linarith
        _ = 523 / 512 * (1 / 48) * mbar * ∑ i ∈ Finset.range J', L⁻¹ ^ i := by
            rw [Finset.mul_sum]
        _ ≤ 523 / 512 * (1 / 48) * mbar * (4 / 3) :=
            mul_le_mul_of_nonneg_left hG1 (mul_nonneg (by norm_num) hmbar0.le)
    have hBs : ∑ i ∈ Finset.range J', 523 / 512 * (κ (i + 1) * L⁻¹ ^ i * mbar) ≤
        523 / 512 * (g * x) * mbar * 2 := by
      calc ∑ i ∈ Finset.range J', 523 / 512 * (κ (i + 1) * L⁻¹ ^ i * mbar)
          ≤ ∑ i ∈ Finset.range J', 523 / 512 * (g * x) * mbar * (g * L⁻¹) ^ i := by
            apply Finset.sum_le_sum
            intro i hi
            have hk := hκx (i + 1) (by have := Finset.mem_range.1 hi; omega)
            have h1 := mul_le_mul_of_nonneg_right hk (mul_nonneg (pow_nonneg hr0 i) hmbar0.le)
            rw [mul_pow]
            rw [pow_succ] at h1
            linarith
        _ = 523 / 512 * (g * x) * mbar * ∑ i ∈ Finset.range J', (g * L⁻¹) ^ i := by
            rw [Finset.mul_sum]
        _ ≤ 523 / 512 * (g * x) * mbar * 2 :=
            mul_le_mul_of_nonneg_left hG2
              (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (by linarith) hx)) hmbar0.le)
    have hk0x : κ 0 ≤ x := by
      have := hκx 0 (Nat.succ_pos _)
      rwa [pow_zero, one_mul] at this
    have hS : ∑ j ∈ Finset.range (J' + 1), κ j * (top j - top (j + 1)) +
        ∑ j ∈ Finset.range (J' + 1), ω j * (2 / 3 + κ j) ≤ mbar * min (1 / 12) (4 * g * x) := by
      rw [hsplit]
      rcases min_cases (1 / 12 : ℝ) (4 * g * x) with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm]
        have := mul_le_mul_of_nonneg_left (hκ48 0 (Nat.zero_le _)) hmbar0.le
        linarith
      · rw [hm]
        have h1 := mul_le_mul_of_nonneg_right (hk0x.trans (le_mul_of_one_le_left hx hg))
          hmbar0.le
        have h2 := mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ g) hx) hmbar0.le
        linarith
    have hcJ := hcpos (J' + 1)
    linarith

/-- **The two-sided bound** (QED3_supplement.tex 4c4750b, Theorem 6.1 (a), l.4879–4883, proof
Step 4 l.5412–5413). Under the hypotheses of `le_of_chainOfClasses`, if `A + 3 B ≤ mbar/4` (the
print's `C_♮ e² ≤ mbar/4`) and `φ(mbar) ≤ mbar (1 + u)` with `u ≤ 1` (the upper bound of
Theorem 5.16 (b)), then `mbar/2 ≤ φ(mbar) ≤ 2 mbar`. -/
theorem half_le_and_le_two_of_chainOfClasses {φ : ℝ → ℝ} {κ ω : ℕ → ℝ}
    {L h mbar g x A B u : ℝ} {J : ℕ}
    (hL : 4 ≤ L) (hh : 0 < h) (hmbar : (L * h)⁻¹ < mbar) (hmbar1 : mbar ≤ h⁻¹)
    (hg : 1 ≤ g) (hgL : 2 * g ≤ L) (hx : 0 ≤ x)
    (hκ0 : ∀ j ≤ J, 0 ≤ κ j) (hκ48 : ∀ j ≤ J, κ j ≤ 1 / 48) (hκx : ∀ j < J, κ j ≤ g ^ j * x)
    (hω0 : ∀ j ≤ J, 0 < ω j) (hω : ∀ j ≤ J, ω j ≤ κ j / (8 * (L ^ (j + 1) * h)))
    (hM : ∀ j ≤ J, ∀ m' m'', (L ^ (j + 1) * h)⁻¹ < m' → m' < m'' → m'' ≤ (L ^ j * h)⁻¹ →
      |φ m'' - φ m' - (m'' - m')| ≤ κ j * ((m'' - m') + ω j))
    (hJ : ∀ j < J, ∀ m, (L ^ (j + 1) * h)⁻¹ < m → m ≤ (L ^ j * h)⁻¹ →
      m - (L ^ (j + 1) * h)⁻¹ ≤ ω j / 2 → -(ω j / 6) ≤ φ m - φ ((L ^ (j + 1) * h)⁻¹))
    (hanchor : -A ≤ φ ((L ^ J * h)⁻¹)) (hB : (L ^ J * h)⁻¹ ≤ B)
    (hAB : A + 3 * B ≤ mbar / 4) (hup : φ mbar ≤ mbar * (1 + u)) (hu : u ≤ 1) :
    mbar / 2 ≤ φ mbar ∧ φ mbar ≤ 2 * mbar := by
  have hmbar0 : 0 < mbar := (inv_pos.2 (mul_pos (by linarith) hh)).trans hmbar
  have h1 := le_of_chainOfClasses hL hh hmbar hmbar1 hg hgL hx hκ0 hκ48 hκx hω0 hω hM hJ
    hanchor hB
  have h2 := mul_le_mul_of_nonneg_left (min_le_left (1 / 12 : ℝ) (4 * g * x)) hmbar0.le
  have h3 := mul_le_mul_of_nonneg_left hu hmbar0.le
  constructor <;> linarith

/-- **The lower bound through the chain of classes in the print's letters** (QED3_supplement.tex
4c4750b, Theorem 6.1, l.4871–4877: `(mbar (1 - ε_e) - C_♮ e²) η ≤ μ_N`; proof l.5379–5410).
`le_of_chainOfClasses` at `κ_j = e_j^ε`, `g = (√L)^ε`, `x = (e √h)^ε`, `A = C_W e²` and
`B = L e²/e_1²`, under `L ≥ 4`, `0 < ε`, `10 ε ≤ 3/4`, `e ≥ 0`, `e_j > 0` with `e_j^ε ≤ 1/48`
(eq:rgfl-summable-charge), `e_j ≤ (√L)^j e √h` (Step 3), `0 < ω_j ≤ e_j^{3/4-9ε}/(8 L^{j+1} h)`
(the bound on `w_j/a_j` of Step 3), (M) on each class and (J) at each junction, the anchor
`φ(m_♭) ≥ -C_W e²` (Proposition 6.2 (a)) and `m_♭ ≤ L e²/e_1²`: then
`mbar (1 - min(1/12, 4 (√L e √h)^ε)) - (C_W + 3 L/e_1²) e² ≤ φ(mbar)`. The hypothesis
`e_j^{1/4-9ε} ≤ 1/8` of the print's Step 3 is not used; `10 ε ≤ 3/4` is used instead. -/
theorem le_of_chainOfClasses_rpow {φ : ℝ → ℝ} {ej ω : ℕ → ℝ} {L h mbar e ε CW e1 : ℝ} {J : ℕ}
    (hL : 4 ≤ L) (hh : 0 < h) (hmbar : (L * h)⁻¹ < mbar) (hmbar1 : mbar ≤ h⁻¹)
    (hε : 0 < ε) (hε' : 10 * ε ≤ 3 / 4) (he : 0 ≤ e) (hej : ∀ j ≤ J, 0 < ej j)
    (hej48 : ∀ j ≤ J, ej j ^ ε ≤ 1 / 48)
    (hejb : ∀ j < J, ej j ≤ Real.sqrt L ^ j * (e * Real.sqrt h))
    (hω0 : ∀ j ≤ J, 0 < ω j)
    (hω : ∀ j ≤ J, ω j ≤ ej j ^ (3 / 4 - 9 * ε) / (8 * (L ^ (j + 1) * h)))
    (hM : ∀ j ≤ J, ∀ m' m'', (L ^ (j + 1) * h)⁻¹ < m' → m' < m'' → m'' ≤ (L ^ j * h)⁻¹ →
      |φ m'' - φ m' - (m'' - m')| ≤ ej j ^ ε * ((m'' - m') + ω j))
    (hJ : ∀ j < J, ∀ m, (L ^ (j + 1) * h)⁻¹ < m → m ≤ (L ^ j * h)⁻¹ →
      m - (L ^ (j + 1) * h)⁻¹ ≤ ω j / 2 → -(ω j / 6) ≤ φ m - φ ((L ^ (j + 1) * h)⁻¹))
    (hanchor : -(CW * e ^ 2) ≤ φ ((L ^ J * h)⁻¹))
    (hflat : (L ^ J * h)⁻¹ ≤ L * e ^ 2 / e1 ^ 2) :
    mbar * (1 - min (1 / 12) (4 * (Real.sqrt L * e * Real.sqrt h) ^ ε)) -
      (CW + 3 * L / e1 ^ 2) * e ^ 2 ≤ φ mbar := by
  have hL0 : 0 < L := by linarith
  have hs0 : 0 ≤ Real.sqrt L := Real.sqrt_nonneg L
  have hs1 : 1 ≤ Real.sqrt L := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (by linarith)
  have hs2 : 2 ≤ Real.sqrt L := by
    have := Real.sqrt_le_sqrt hL
    rwa [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
  have hsL : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL0.le
  have hex : 0 ≤ e * Real.sqrt h := mul_nonneg he (Real.sqrt_nonneg h)
  have hg1 : 1 ≤ Real.sqrt L ^ ε := Real.one_le_rpow hs1 hε.le
  have hgL : 2 * Real.sqrt L ^ ε ≤ L := by
    have h1 : Real.sqrt L ^ ε ≤ Real.sqrt L := by
      calc Real.sqrt L ^ ε ≤ Real.sqrt L ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hs1 (by linarith)
        _ = Real.sqrt L := Real.rpow_one _
    have h2 := mul_le_mul_of_nonneg_right hs2 hs0
    linarith
  have hκx : ∀ j < J, ej j ^ ε ≤ (Real.sqrt L ^ ε) ^ j * (e * Real.sqrt h) ^ ε := fun j hj ↦ by
    calc ej j ^ ε ≤ (Real.sqrt L ^ j * (e * Real.sqrt h)) ^ ε :=
          Real.rpow_le_rpow (hej j hj.le).le (hejb j hj) hε.le
      _ = (Real.sqrt L ^ ε) ^ j * (e * Real.sqrt h) ^ ε := by
          rw [Real.mul_rpow (pow_nonneg hs0 j) hex, Real.rpow_pow_comm hs0]
  have hej1 : ∀ j ≤ J, ej j ≤ 1 := fun j hj ↦ by
    by_contra hcon
    have := Real.one_lt_rpow (not_le.1 hcon) hε
    linarith [hej48 j hj]
  have hω' : ∀ j ≤ J, ω j ≤ ej j ^ ε / (8 * (L ^ (j + 1) * h)) := fun j hj ↦
    (hω j hj).trans (div_le_div_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge (hej j hj) (hej1 j hj) (by linarith))
      (mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg hL0.le _) hh.le)))
  have hlow := le_of_chainOfClasses (κ := fun j ↦ ej j ^ ε) (g := Real.sqrt L ^ ε)
    (x := (e * Real.sqrt h) ^ ε) (A := CW * e ^ 2) (B := L * e ^ 2 / e1 ^ 2) hL hh hmbar
    hmbar1 hg1 hgL (Real.rpow_nonneg hex _) (fun j hj ↦ Real.rpow_nonneg (hej j hj).le _)
    hej48 hκx hω0 hω' hM hJ hanchor hflat
  have hmul : 4 * (Real.sqrt L * e * Real.sqrt h) ^ ε =
      4 * Real.sqrt L ^ ε * (e * Real.sqrt h) ^ ε := by
    rw [mul_assoc (Real.sqrt L), Real.mul_rpow hs0 hex, mul_assoc]
  have hC : (CW + 3 * L / e1 ^ 2) * e ^ 2 = CW * e ^ 2 + 3 * (L * e ^ 2 / e1 ^ 2) := by ring
  rw [hmul, hC]
  exact hlow

/-- **The two-sided bound in the print's letters** (QED3_supplement.tex 4c4750b, Theorem 6.1 (a),
l.4879–4883: for `e ≤ e_7 = (mbar/(4 C_♮))^{1/2}`, `mbar/2 ≤ φ_N(mbar) ≤ 2 mbar`; proof Step 4
l.5412–5413). Under the hypotheses of `le_of_chainOfClasses_rpow`, `e² ≤ mbar/(4 C_♮)` with
`C_♮ = C_W + 3 L/e_1²` and the upper bound `φ(mbar) ≤ mbar (1 + u)`, `u ≤ 1` (Theorem 5.16 (b)):
`mbar/2 ≤ φ(mbar) ≤ 2 mbar`. -/
theorem half_le_and_le_two_of_chainOfClasses_rpow {φ : ℝ → ℝ} {ej ω : ℕ → ℝ}
    {L h mbar e ε CW e1 u : ℝ} {J : ℕ}
    (hL : 4 ≤ L) (hh : 0 < h) (hmbar : (L * h)⁻¹ < mbar) (hmbar1 : mbar ≤ h⁻¹)
    (hε : 0 < ε) (hε' : 10 * ε ≤ 3 / 4) (he : 0 ≤ e) (hej : ∀ j ≤ J, 0 < ej j)
    (hej48 : ∀ j ≤ J, ej j ^ ε ≤ 1 / 48)
    (hejb : ∀ j < J, ej j ≤ Real.sqrt L ^ j * (e * Real.sqrt h))
    (hω0 : ∀ j ≤ J, 0 < ω j)
    (hω : ∀ j ≤ J, ω j ≤ ej j ^ (3 / 4 - 9 * ε) / (8 * (L ^ (j + 1) * h)))
    (hM : ∀ j ≤ J, ∀ m' m'', (L ^ (j + 1) * h)⁻¹ < m' → m' < m'' → m'' ≤ (L ^ j * h)⁻¹ →
      |φ m'' - φ m' - (m'' - m')| ≤ ej j ^ ε * ((m'' - m') + ω j))
    (hJ : ∀ j < J, ∀ m, (L ^ (j + 1) * h)⁻¹ < m → m ≤ (L ^ j * h)⁻¹ →
      m - (L ^ (j + 1) * h)⁻¹ ≤ ω j / 2 → -(ω j / 6) ≤ φ m - φ ((L ^ (j + 1) * h)⁻¹))
    (hanchor : -(CW * e ^ 2) ≤ φ ((L ^ J * h)⁻¹))
    (hflat : (L ^ J * h)⁻¹ ≤ L * e ^ 2 / e1 ^ 2)
    (he7 : e ^ 2 ≤ mbar / (4 * (CW + 3 * L / e1 ^ 2)))
    (hup : φ mbar ≤ mbar * (1 + u)) (hu : u ≤ 1) :
    mbar / 2 ≤ φ mbar ∧ φ mbar ≤ 2 * mbar := by
  have hmbar0 : 0 < mbar := (inv_pos.2 (mul_pos (by linarith) hh)).trans hmbar
  have h1 := le_of_chainOfClasses_rpow hL hh hmbar hmbar1 hε hε' he hej hej48 hejb hω0 hω hM hJ
    hanchor hflat
  have hC : (CW + 3 * L / e1 ^ 2) * e ^ 2 ≤ mbar / 4 := by
    rcases le_or_gt (CW + 3 * L / e1 ^ 2) 0 with hC0 | hC0
    · nlinarith [sq_nonneg e]
    · rw [le_div_iff₀ (by linarith)] at he7
      linarith
  have h2 := mul_le_mul_of_nonneg_left
    (min_le_left (1 / 12 : ℝ) (4 * (Real.sqrt L * e * Real.sqrt h) ^ ε)) hmbar0.le
  have h3 := mul_le_mul_of_nonneg_left hu hmbar0.le
  constructor <;> linarith

/-- **The charge of the class of `m̄` is below the ceiling on the range of Theorem 6.1**
(QED3_supplement.tex 4c4750b, proof of Theorem 6.1, l.5380–5413, with
`h(m̄) = L^{⌊log_L m̄⁻¹⌋}` of l.4812–4815): for a natural number `L > 1`, `0 < m̄ ≤ 1`,
`e, ē ≥ 0`, `1 ≤ 4 C ē²` and `e ≤ (m̄/(4C))^{1/2}`, `e h(m̄)^{1/2} ≤ ē`. Proof: `h(m̄) ≤ m̄⁻¹`,
so `e² h(m̄) ≤ (m̄/(4C)) m̄⁻¹ = (4C)⁻¹ ≤ ē²`. -/
theorem mul_sqrt_pow_toNat_log_inv_le_of_le_sqrt {L : ℕ} (hL : 1 < L) {mbar e C ē : ℝ}
    (hm : 0 < mbar) (hm1 : mbar ≤ 1) (he : 0 ≤ e) (hē : 0 ≤ ē) (hC : 1 ≤ 4 * C * ē ^ 2)
    (he7 : e ≤ Real.sqrt (mbar / (4 * C))) :
    e * Real.sqrt ((L : ℝ) ^ (Int.log L mbar⁻¹).toNat) ≤ ē := by
  have hC0 : 0 < 4 * C := pos_of_mul_pos_left (by linarith) (sq_nonneg ē)
  have hlog0 : 0 ≤ Int.log L mbar⁻¹ := by
    rw [Int.log_of_one_le_right _ (one_le_inv_iff₀.2 ⟨hm, hm1⟩)]
    exact Int.natCast_nonneg _
  have hup : (L : ℝ) ^ (Int.log L mbar⁻¹).toNat ≤ mbar⁻¹ := by
    rw [← zpow_natCast, Int.toNat_of_nonneg hlog0]
    exact Int.zpow_log_le_self hL (inv_pos.2 hm)
  have he2 : e ^ 2 ≤ mbar / (4 * C) :=
    (pow_le_pow_left₀ he he7 2).trans_eq (Real.sq_sqrt (div_nonneg hm.le hC0.le))
  have hsq : e ^ 2 * (L : ℝ) ^ (Int.log L mbar⁻¹).toNat ≤ ē ^ 2 := by
    have h1 : e ^ 2 * (L : ℝ) ^ (Int.log L mbar⁻¹).toNat ≤ mbar / (4 * C) * mbar⁻¹ :=
      mul_le_mul he2 hup (by positivity) (div_nonneg hm.le hC0.le)
    have h2 : mbar / (4 * C) * mbar⁻¹ = 1 / (4 * C) := by
      rw [div_mul_eq_mul_div, mul_inv_cancel₀ hm.ne']
    have h3 : 1 / (4 * C) ≤ ē ^ 2 := by
      rw [div_le_iff₀ hC0]
      linarith
    exact h1.trans (h2.trans_le h3)
  calc e * Real.sqrt ((L : ℝ) ^ (Int.log L mbar⁻¹).toNat)
      = Real.sqrt (e ^ 2) * Real.sqrt ((L : ℝ) ^ (Int.log L mbar⁻¹).toNat) := by
        rw [Real.sqrt_sq he]
    _ = Real.sqrt (e ^ 2 * (L : ℝ) ^ (Int.log L mbar⁻¹).toNat) :=
        (Real.sqrt_mul (sq_nonneg e) _).symm
    _ ≤ Real.sqrt (ē ^ 2) := Real.sqrt_le_sqrt hsq
    _ = ē := Real.sqrt_sq hē

/-- **The chain of classes below a ceiling** (QED3_supplement.tex 4c4750b, proof of Theorem 6.1,
l.5380–5413, with the classes `I_{L^i} = (L^{-i-1}, L^{-i}]` of l.4812–4815). Let `L ≥ 4` be a
natural number, `0 < ε`, `10 ε ≤ 3/4`, `e, ē > 0`, `0 ≤ C_W` and `0 < m̄ ≤ 1` with
`e ≤ (m̄/(4 C_♮))^{1/2}`, `C_♮ = C_W + 3 L ē⁻²`. Assume, on every class `I_{L^i}` with
`e L^{i/2} ≤ ē`: numbers `0 < e_i ≤ e L^{i/2}` with `e_i^ε ≤ 1/48` and
`0 < ω_i ≤ e_i^{3/4-9ε}/(8 L^{i+1})` (the print's `e_⋆` and `w_⋆/a_⋆` of the class, Step 3), and
(M) of Proposition 6.3 (c) with `κ = e_i^ε` and `ω_i`; at every junction `L^{-i-1}` with
`e L^{(i+1)/2} ≤ ē`, (J) of Proposition 6.3 (d); and at `m_♭ = L^{-i}` with
`e L^{i/2} ≤ ē < e L^{(i+1)/2}` (the print's `h_J = L^i`), the anchor `φ(m_♭) ≥ -C_W e²` of
Proposition 6.2 (a). Then `m̄/2 ≤ φ(m̄)`. Derived here: the class of `m̄`, the index `h_J`,
`e h(m̄)^{1/2} ≤ ē` (`mul_sqrt_pow_toNat_log_inv_le_of_le_sqrt`) and `m_♭ ≤ L e²/ē²`. -/
theorem half_le_of_chainOfClasses_ceiling {φ : ℝ → ℝ} {es ω : ℕ → ℝ} {L : ℕ}
    {mbar e ε CW ē : ℝ} (hL : 4 ≤ L) (hε : 0 < ε) (hε' : 10 * ε ≤ 3 / 4) (he : 0 < e)
    (hē : 0 < ē) (hm : 0 < mbar) (hm1 : mbar ≤ 1) (hCW : 0 ≤ CW)
    (hes : ∀ i : ℕ, e * Real.sqrt ((L : ℝ) ^ i) ≤ ē →
      0 < es i ∧ es i ≤ e * Real.sqrt ((L : ℝ) ^ i) ∧ es i ^ ε ≤ 1 / 48)
    (hω : ∀ i : ℕ, e * Real.sqrt ((L : ℝ) ^ i) ≤ ē →
      0 < ω i ∧ ω i ≤ es i ^ (3 / 4 - 9 * ε) / (8 * (L : ℝ) ^ (i + 1)))
    (hM : ∀ i : ℕ, e * Real.sqrt ((L : ℝ) ^ i) ≤ ē → ∀ m' m'', ((L : ℝ) ^ (i + 1))⁻¹ < m' →
      m' < m'' → m'' ≤ ((L : ℝ) ^ i)⁻¹ →
      |φ m'' - φ m' - (m'' - m')| ≤ es i ^ ε * ((m'' - m') + ω i))
    (hJ : ∀ i : ℕ, e * Real.sqrt ((L : ℝ) ^ (i + 1)) ≤ ē → ∀ m, ((L : ℝ) ^ (i + 1))⁻¹ < m →
      m ≤ ((L : ℝ) ^ i)⁻¹ → m - ((L : ℝ) ^ (i + 1))⁻¹ ≤ ω i / 2 →
      -(ω i / 6) ≤ φ m - φ ((L : ℝ) ^ (i + 1))⁻¹)
    (hanchor : ∀ i : ℕ, e * Real.sqrt ((L : ℝ) ^ i) ≤ ē →
      ē < e * Real.sqrt ((L : ℝ) ^ (i + 1)) → -(CW * e ^ 2) ≤ φ ((L : ℝ) ^ i)⁻¹)
    (he7 : e ≤ Real.sqrt (mbar / (4 * (CW + 3 * L / ē ^ 2)))) :
    mbar / 2 ≤ φ mbar := by
  classical
  have hL1n : 1 < L := by omega
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL1n
  have hL4 : (4 : ℝ) ≤ L := by exact_mod_cast hL
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = CW + 3 * L / ē ^ 2 := ⟨_, rfl⟩
  have hC3 : C * ē ^ 2 = CW * ē ^ 2 + 3 * L := by
    rw [hCdef, add_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hē.ne')]
  have hCē : 3 * (L : ℝ) ≤ C * ē ^ 2 := by
    rw [hC3]
    linarith [mul_nonneg hCW (sq_nonneg ē)]
  have hC : 0 < C := by
    rw [hCdef]
    positivity
  have he2 : e ^ 2 * (4 * C) ≤ mbar := by
    rw [hCdef]
    have h := (pow_le_pow_left₀ he.le he7 2).trans_eq (Real.sq_sqrt (by positivity))
    rwa [le_div_iff₀ (by positivity)] at h
  have hsp : ∀ n : ℕ, Real.sqrt ((L : ℝ) ^ n) = Real.sqrt L ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hL0.le n), ih, pow_succ]
  have hmono : ∀ i j : ℕ, i ≤ j →
      e * Real.sqrt ((L : ℝ) ^ i) ≤ e * Real.sqrt ((L : ℝ) ^ j) := fun i j hij ↦
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (pow_le_pow_right₀ hL1.le hij)) he.le
  -- the class of `m̄`
  have hlog0 : 0 ≤ Int.log L mbar⁻¹ := by
    rw [Int.log_of_one_le_right _ (one_le_inv_iff₀.2 ⟨hm, hm1⟩)]
    exact Int.natCast_nonneg _
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ℕ, (i₀ : ℤ) = Int.log L mbar⁻¹ := ⟨_, Int.toNat_of_nonneg hlog0⟩
  have hup : (L : ℝ) ^ i₀ ≤ mbar⁻¹ := by
    rw [← zpow_natCast, hi₀]
    exact Int.zpow_log_le_self hL1n (inv_pos.2 hm)
  have hlow : mbar⁻¹ < (L : ℝ) ^ (i₀ + 1) := by
    rw [← zpow_natCast, Nat.cast_add, Nat.cast_one, hi₀]
    exact Int.lt_zpow_succ_log_self hL1n _
  have hmc1 : mbar ≤ ((L : ℝ) ^ i₀)⁻¹ := (le_inv_comm₀ hm (pow_pos hL0 _)).2 hup
  have hmc0 : ((L : ℝ) ^ (i₀ + 1))⁻¹ < mbar := (inv_lt_comm₀ (pow_pos hL0 _) hm).2 hlow
  -- `e h(m̄)^{1/2} ≤ ē`
  have he0 : e * Real.sqrt ((L : ℝ) ^ i₀) ≤ ē := by
    have hi : (Int.log L mbar⁻¹).toNat = i₀ := by omega
    rw [← hi]
    exact mul_sqrt_pow_toNat_log_inv_le_of_le_sqrt hL1n hm hm1 he.le hē.le (C := C)
      (by linarith) (by rw [hCdef]; exact he7)
  -- the ceiling class `h_J = L^{i_J}`
  have hex : ∃ i : ℕ, ē < e * Real.sqrt ((L : ℝ) ^ (i + 1)) := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((ē / e) ^ 2) hL1
    refine ⟨n, ?_⟩
    have h1 : ē / e < Real.sqrt ((L : ℝ) ^ (n + 1)) :=
      ((Real.lt_sqrt (div_pos hē he).le).2 hn).trans_le
        (Real.sqrt_le_sqrt (pow_le_pow_right₀ hL1.le (Nat.le_succ n)))
    rwa [div_lt_iff₀ he, mul_comm] at h1
  have hiJ1 : ē < e * Real.sqrt ((L : ℝ) ^ (Nat.find hex + 1)) := Nat.find_spec hex
  have hceilJ : ∀ i ≤ Nat.find hex, e * Real.sqrt ((L : ℝ) ^ i) ≤ ē := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · rw [h0]
      exact (hmono 0 i₀ (Nat.zero_le _)).trans he0
    · have h1 := Nat.find_min hex (show i - 1 < Nat.find hex by omega)
      rw [Nat.sub_add_cancel hpos] at h1
      exact not_lt.1 h1
  have hi₀J : i₀ ≤ Nat.find hex :=
    le_of_not_gt fun h ↦ (lt_irrefl ē) (hiJ1.trans_le ((hmono _ _ h).trans he0))
  have hpow1 : ∀ j : ℕ, (L : ℝ) ^ (j + 1) * (L : ℝ) ^ i₀ = (L : ℝ) ^ (i₀ + j + 1) := by
    intro j
    rw [← pow_add]
    congr 1
    omega
  have hpow0 : ∀ j : ℕ, (L : ℝ) ^ j * (L : ℝ) ^ i₀ = (L : ℝ) ^ (i₀ + j) := by
    intro j
    rw [← pow_add, Nat.add_comm]
  have hJJ : (L : ℝ) ^ (Nat.find hex - i₀) * (L : ℝ) ^ i₀ = (L : ℝ) ^ Nat.find hex := by
    rw [← pow_add, Nat.sub_add_cancel hi₀J]
  have hflat : ((L : ℝ) ^ (Nat.find hex - i₀) * (L : ℝ) ^ i₀)⁻¹ ≤ L * e ^ 2 / ē ^ 2 := by
    rw [hJJ, le_div_iff₀ (pow_pos hē 2), inv_mul_le_iff₀ (pow_pos hL0 _)]
    have h1 := pow_lt_pow_left₀ hiJ1 hē.le two_ne_zero
    rw [mul_pow, Real.sq_sqrt (pow_nonneg hL0.le _), pow_succ (L : ℝ) (Nat.find hex)] at h1
    linarith
  have hchain := le_of_chainOfClasses_rpow (φ := φ) (ej := fun j ↦ es (i₀ + j))
    (ω := fun j ↦ ω (i₀ + j)) (h := (L : ℝ) ^ i₀) (J := Nat.find hex - i₀) (e1 := ē)
    (CW := CW) hL4 (pow_pos hL0 _) (by rw [← pow_succ']; exact hmc0) hmc1 hε hε' he.le
    (fun j hj ↦ (hes _ (hceilJ _ (by omega))).1)
    (fun j hj ↦ (hes _ (hceilJ _ (by omega))).2.2)
    (fun j hj ↦ by
      refine (hes _ (hceilJ _ (by omega))).2.1.trans_eq ?_
      rw [hsp, hsp, pow_add]
      ring)
    (fun j hj ↦ (hω _ (hceilJ _ (by omega))).1)
    (fun j hj ↦ by
      rw [hpow1]
      exact (hω _ (hceilJ _ (by omega))).2)
    (fun j hj m' m'' h1 h2 h3 ↦ by
      rw [hpow1] at h1
      rw [hpow0] at h3
      exact hM _ (hceilJ _ (by omega)) m' m'' h1 h2 h3)
    (fun j hj m h1 h2 h3 ↦ by
      rw [hpow1] at h1 h3 ⊢
      rw [hpow0] at h2
      exact hJ _ (hceilJ _ (by omega)) m h1 h2 h3)
    (by rw [hJJ]; exact hanchor _ (hceilJ _ le_rfl) hiJ1) hflat
  rw [← hCdef] at hchain
  have h2 := mul_le_mul_of_nonneg_left
    (min_le_left (1 / 12 : ℝ) (4 * (Real.sqrt L * e * Real.sqrt ((L : ℝ) ^ i₀)) ^ ε)) hm.le
  nlinarith

end AbelianGauge

/-- info: 'AbelianGauge.mul_sqrt_pow_toNat_log_inv_le_of_le_sqrt'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.mul_sqrt_pow_toNat_log_inv_le_of_le_sqrt

/-- info: 'AbelianGauge.half_le_of_chainOfClasses_ceiling'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.half_le_of_chainOfClasses_ceiling
