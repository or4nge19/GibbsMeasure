/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.ReferenceTransferPrinted

/-!
# The terminal input of the volume transfer from the reference error

QED3.tex 31a47c5 eq:transfer-terminal-input (l.19808–19816) asks `Θ_4⁽⁰⁾ ≤ C_ref e^𝔢` and
`(1 + |c_2|) Θ_2⁽⁰⁾ ≤ C_ref e^𝔢`. thm:interacting-reference-error gives eq:interacting-Theta-bound
`Θ_m⁽⁰⁾ ≤ 8 m! r^{-m} κ̄_1^s` and, by its proof (l.19409–19420), eq:interacting-final-terminal-error
at `r = e_*^{3ε}/(4C_b)`, `κ̄_1 = 6 e_*^{1/4-9ε}`.

* `le_mul_rpow_and_one_add_abs_mul_le_mul_rpow`: from eq:interacting-Theta-bound,
  `Θ_4 ≤ 3·10⁵ C_b⁴ h^{1/8} e^𝔢` (the print's constant) and, with the free-jet bound
  `|c_2| ≤ J e^{-6ε}` of eq:transfer-free-input in place of the Cauchy bound
  `1 + |c_2| ≤ (17/16) r^{-2}` (l.19413), `(1 + |c_2|) Θ_2 ≤ 1536 (1 + J) C_b² h^{1/8} e^𝔢`.
* `referenceWickBound_le_transferCU_of_referenceRoot_le`: `referenceWickBound_le_transferCU` with
  its terminal input from eq:interacting-Theta-bound at the reference roots,
  `C_ref = max (3·10⁵ C_b⁴) (1536 (1 + J) C_b²) h^{1/8}`.

## References

* QED3.tex 31a47c5: l.19335–19354, l.19409–19420, l.19808–19816, l.19842–19859, l.19860–19871.
-/

@[expose] public section

noncomputable section

namespace AbelianGauge

/-- WEAKER THAN THE PRINT, said first: the `m = 2` display uses the free-jet bound
`|c_2| ≤ J e^{-6ε}` (eq:transfer-free-input, l.19842–19846) in place of the Cauchy bound
`1 + |c_2| ≤ (17/16) r^{-2}` (l.19413), so its constant is `1536 (1 + J) C_b² h^{1/8}` in place of
`3·10⁴ C_b⁴ h^{1/8}`; `e ≤ 1` is asked and `𝔢 ≥ 0` in place of `𝔢 > 0`.
**eq:interacting-final-terminal-error from eq:interacting-Theta-bound** (QED3.tex 31a47c5
l.19346–19354, proof l.19409–19420), real arithmetic: for `Θ_4 ≤ 8·4! r^{-4} κ^s`,
`Θ_2 ≤ 8·2! r^{-2} κ^s`, `Θ_2 ≥ 0`, `r = e_*^{3ε}/(4C_b)`, `κ = 6 e_*^{1/4-9ε}`, `e_* > 0`,
`C_b ≥ 1`, `0 ≤ s ≤ 1`, `ε ≥ 0`, `𝔢 = s(1/4 - 9ε) - 12ε ≥ 0`, `h ≥ 1`, `0 < e ≤ 1` and
`e_* ≤ e √h`: `Θ_4 ≤ 3·10⁵ C_b⁴ h^{1/8} e^𝔢` and `(1 + |c_2|) Θ_2 ≤ 1536 (1 + J) C_b² h^{1/8} e^𝔢`.
Proof: `r^{-4} = 256 C_b⁴ e_*^{-12ε}`, `r^{-2} = 16 C_b² e_*^{-6ε}`,
`κ^s ≤ 6 e_*^{s(1/4-9ε)}`, `1 + |c_2| ≤ (1 + J) e^{-6ε}` and `e_*^x ≤ h^{1/8} e^x` for
`0 ≤ x ≤ 1/4`. -/
theorem le_mul_rpow_and_one_add_abs_mul_le_mul_rpow {Θ₄ Θ₂ c₂ J r κ s es Cb ε h e : ℝ}
    (hΘ₄ : Θ₄ ≤ 8 * (Nat.factorial 4 : ℝ) / r ^ 4 * κ ^ s)
    (hΘ₂ : Θ₂ ≤ 8 * (Nat.factorial 2 : ℝ) / r ^ 2 * κ ^ s) (hΘ₂0 : 0 ≤ Θ₂)
    (hc₂ : |c₂| ≤ J * e ^ (-6 * ε)) (hJ : 0 ≤ J) (hes0 : 0 < es) (hCb : 1 ≤ Cb)
    (hrdef : r = es ^ (3 * ε) / (4 * Cb)) (hκdef : κ = 6 * es ^ (1 / 4 - 9 * ε)) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) (hε : 0 ≤ ε) (hE : 0 ≤ s * (1 / 4 - 9 * ε) - 12 * ε) (hh : 1 ≤ h) (he : 0 < e)
    (he1 : e ≤ 1) (hesh : es ≤ e * √h) :
    Θ₄ ≤ 3 * 10 ^ 5 * Cb ^ 4 * h ^ ((1 : ℝ) / 8) * e ^ (s * (1 / 4 - 9 * ε) - 12 * ε) ∧
      (1 + |c₂|) * Θ₂ ≤
        1536 * (1 + J) * Cb ^ 2 * h ^ ((1 : ℝ) / 8) * e ^ (s * (1 / 4 - 9 * ε) - 12 * ε) := by
  have hes : 0 ≤ es := hes0.le
  have hr : 0 < r := by
    rw [hrdef]
    exact div_pos (Real.rpow_pos_of_pos hes0 _) (by linarith)
  have hpow : ∀ X : ℝ, 0 ≤ X → X ≤ 1 / 4 → es ^ X ≤ h ^ ((1 : ℝ) / 8) * e ^ X := by
    intro X hX0 hX1
    have hsq : 0 ≤ √h := Real.sqrt_nonneg h
    calc es ^ X ≤ (e * √h) ^ X := Real.rpow_le_rpow hes hesh hX0
      _ = e ^ X * h ^ (X / 2) := by
        rw [Real.mul_rpow he.le hsq, Real.sqrt_eq_rpow,
          ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ h)]
        congr 2
        ring
      _ ≤ e ^ X * h ^ ((1 : ℝ) / 8) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hh (by linarith))
          (Real.rpow_nonneg he.le _)
      _ = h ^ ((1 : ℝ) / 8) * e ^ X := mul_comm _ _
  have hκs : κ ^ s ≤ 6 * es ^ (s * (1 / 4 - 9 * ε)) := by
    rw [hκdef, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 6) (Real.rpow_nonneg hes _),
      ← Real.rpow_mul hes, mul_comm (1 / 4 - 9 * ε) s]
    have h6 : (6 : ℝ) ^ s ≤ 6 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 6) hs1
    exact mul_le_mul_of_nonneg_right h6 (Real.rpow_nonneg hes _)
  have hr4 : (1 : ℝ) / r ^ 4 = 256 * Cb ^ 4 * es ^ (-(12 * ε)) := by
    have h1 : (es ^ (3 * ε)) ^ 4 = es ^ (12 * ε) := by
      rw [← Real.rpow_mul_natCast hes]
      congr 1
      push_cast
      ring
    rw [hrdef, div_pow, one_div_div, h1, Real.rpow_neg hes, mul_pow]
    ring
  have hr2 : (1 : ℝ) / r ^ 2 = 16 * Cb ^ 2 * es ^ (-(6 * ε)) := by
    have h1 : (es ^ (3 * ε)) ^ 2 = es ^ (6 * ε) := by
      rw [← Real.rpow_mul_natCast hes]
      congr 1
      push_cast
      ring
    rw [hrdef, div_pow, one_div_div, h1, Real.rpow_neg hes, mul_pow]
    ring
  have hE1 : s * (1 / 4 - 9 * ε) - 12 * ε ≤ 1 / 4 := by nlinarith [mul_nonneg hs0 hε]
  have hE'0 : 0 ≤ s * (1 / 4 - 9 * ε) - 6 * ε := by linarith
  have hE'1 : s * (1 / 4 - 9 * ε) - 6 * ε ≤ 1 / 4 := by nlinarith [mul_nonneg hs0 hε]
  have hEe : es ^ (-(12 * ε)) * es ^ (s * (1 / 4 - 9 * ε)) =
      es ^ (s * (1 / 4 - 9 * ε) - 12 * ε) := by
    rw [← Real.rpow_add hes0]
    congr 1
    ring
  have hEe' : es ^ (-(6 * ε)) * es ^ (s * (1 / 4 - 9 * ε)) =
      es ^ (s * (1 / 4 - 9 * ε) - 6 * ε) := by
    rw [← Real.rpow_add hes0]
    congr 1
    ring
  have hCb4 : 0 ≤ 3 * 10 ^ 5 * Cb ^ 4 := mul_nonneg (by norm_num) (pow_nonneg (by linarith) _)
  have hCb2 : 0 ≤ 1536 * Cb ^ 2 := mul_nonneg (by norm_num) (pow_nonneg (by linarith) _)
  have h4 : Θ₄ ≤ 3 * 10 ^ 5 * Cb ^ 4 * es ^ (s * (1 / 4 - 9 * ε) - 12 * ε) := by
    rw [show (Nat.factorial 4 : ℝ) = 24 by norm_num [Nat.factorial]] at hΘ₄
    calc Θ₄ ≤ 8 * 24 / r ^ 4 * κ ^ s := hΘ₄
      _ = 192 * (1 / r ^ 4) * κ ^ s := by ring
      _ ≤ 192 * (1 / r ^ 4) * (6 * es ^ (s * (1 / 4 - 9 * ε))) :=
        mul_le_mul_of_nonneg_left hκs
          (mul_nonneg (by norm_num) (one_div_nonneg.2 (pow_nonneg hr.le _)))
      _ = 294912 * Cb ^ 4 * es ^ (s * (1 / 4 - 9 * ε) - 12 * ε) := by
        rw [hr4, ← hEe]
        ring
      _ ≤ 3 * 10 ^ 5 * Cb ^ 4 * es ^ (s * (1 / 4 - 9 * ε) - 12 * ε) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg (by linarith) _))
          (Real.rpow_nonneg hes _)
  have h2 : Θ₂ ≤ 1536 * Cb ^ 2 * es ^ (s * (1 / 4 - 9 * ε) - 6 * ε) := by
    rw [show (Nat.factorial 2 : ℝ) = 2 by norm_num [Nat.factorial]] at hΘ₂
    calc Θ₂ ≤ 8 * 2 / r ^ 2 * κ ^ s := hΘ₂
      _ = 16 * (1 / r ^ 2) * κ ^ s := by ring
      _ ≤ 16 * (1 / r ^ 2) * (6 * es ^ (s * (1 / 4 - 9 * ε))) :=
        mul_le_mul_of_nonneg_left hκs
          (mul_nonneg (by norm_num) (one_div_nonneg.2 (pow_nonneg hr.le _)))
      _ = 1536 * Cb ^ 2 * es ^ (s * (1 / 4 - 9 * ε) - 6 * ε) := by
        rw [hr2, ← hEe']
        ring
  have hinv : 1 ≤ e ^ (-6 * ε) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos he he1 (by linarith)
  have h1c : 1 + |c₂| ≤ (1 + J) * e ^ (-6 * ε) :=
    calc 1 + |c₂| ≤ e ^ (-6 * ε) + J * e ^ (-6 * ε) := add_le_add hinv hc₂
      _ = (1 + J) * e ^ (-6 * ε) := by ring
  have hee : e ^ (-6 * ε) * e ^ (s * (1 / 4 - 9 * ε) - 6 * ε) =
      e ^ (s * (1 / 4 - 9 * ε) - 12 * ε) := by
    rw [← Real.rpow_add he]
    congr 1
    ring
  refine ⟨h4.trans ?_, ?_⟩
  · calc 3 * 10 ^ 5 * Cb ^ 4 * es ^ (s * (1 / 4 - 9 * ε) - 12 * ε)
        ≤ 3 * 10 ^ 5 * Cb ^ 4 * (h ^ ((1 : ℝ) / 8) * e ^ (s * (1 / 4 - 9 * ε) - 12 * ε)) :=
          mul_le_mul_of_nonneg_left (hpow _ hE hE1) hCb4
      _ = 3 * 10 ^ 5 * Cb ^ 4 * h ^ ((1 : ℝ) / 8) * e ^ (s * (1 / 4 - 9 * ε) - 12 * ε) := by
          ring
  · calc (1 + |c₂|) * Θ₂
        ≤ ((1 + J) * e ^ (-6 * ε)) *
            (1536 * Cb ^ 2 * (h ^ ((1 : ℝ) / 8) * e ^ (s * (1 / 4 - 9 * ε) - 6 * ε))) :=
          mul_le_mul h1c (h2.trans (mul_le_mul_of_nonneg_left (hpow _ hE'0 hE'1) hCb2)) hΘ₂0
            (mul_nonneg (by linarith) (Real.rpow_nonneg he.le _))
      _ = 1536 * (1 + J) * Cb ^ 2 * h ^ ((1 : ℝ) / 8) *
            (e ^ (-6 * ε) * e ^ (s * (1 / 4 - 9 * ε) - 6 * ε)) := by ring
      _ = 1536 * (1 + J) * Cb ^ 2 * h ^ ((1 : ℝ) / 8) *
            e ^ (s * (1 / 4 - 9 * ε) - 12 * ε) := by rw [hee]

/-- WEAKER THAN THE PRINT, said first: everything said first in
`referenceWickBound_le_transferCU` and in `le_mul_rpow_and_one_add_abs_mul_le_mul_rpow` (the
`m = 2` constant from the free-jet bound); the terminal input is eq:interacting-Theta-bound at the
reference roots, with the print's `r = e_*^{3ε}/(4C_b)` and `κ̄_1 = 6 e_*^{1/4-9ε}` (l.17924,
l.19071) and `h ≥ 1`, `e_* ≤ e √h`.
**eq:transfer-small-Wick at the printed `C_U` with the terminal input from the reference error**
(QED3.tex 31a47c5 prop:transfer-UV-inputs l.19860–19871, eq:transfer-terminal-input
l.19808–19816 from thm:interacting-reference-error l.19335–19354), a REDUCTION. PREMISES, named
first: `D^mat ≤ C_mat`; eq:interacting-Theta-bound `Θ_4 ≤ 8·4! r^{-4} κ^s`,
`Θ_2 ≤ 8·2! r^{-2} κ^s` at the reference roots `Θ_m = referenceRoot … c_m … m`;
eq:transfer-free-input (`|c_2| ≤ J e^{-6ε}`, `|c_4| ≤ 16 J² e^{-12ε}`,
`|c_4 - 3c_2² - b| ≤ (C_β^fr + 1) e^σ`); the closed conditions of
`referenceWickBound_le_transferCU` and `v_η ≤ s_β²`. CONCLUSION: as
`referenceWickBound_le_transferCU` at `C_ref = max (3·10⁵ C_b⁴) (1536 (1 + J) C_b²) h^{1/8}`. -/
theorem referenceWickBound_le_transferCU_of_referenceRoot_le {L n : ℕ} [NeZero L] [NeZero n]
    (p : ℕ) (hL : 5 ≤ L) (hn : 2 ≤ n) {w : Fin 4 → ℝ} (hw : ∀ i, w i ≠ 0) (hw0 : 0 ≤ w 0)
    (hw3 : 0 ≤ w (Fin.last 3)) {ρ : ℝ} (hρ : |ρ| < 1) (μ : ℝ) {e η : ℝ} (he : 0 < e)
    (he3 : e ≤ 1 / 3) (hη : 0 < η) (hR : 1 ≤ n * η)
    (hW3 : 6 * (8 * (L : ℝ) ^ 3) * (e ^ 2 * (n * η)) * Real.log (1 / e) ≤ Real.pi ^ 2)
    {s ε : ℝ} (hs : 0 < s) (hs1 : s < 1) (hε : 0 < ε) (hε200 : ε ≤ 1 / 200)
    {Cmat sβ J Cfr : ℝ} (hJ : 0 ≤ J) (v : ProbeSpace) (β : Fin 3 → Fin 3 → ProbeSpace → ℝ)
    {c₂ c₄ b r κ es Cb h : ℝ} (hes0 : 0 < es) (hCb : 1 ≤ Cb)
    (hrdef : r = es ^ (3 * ε) / (4 * Cb)) (hκdef : κ = 6 * es ^ (1 / 4 - 9 * ε))
    (hE : 0 ≤ s * (1 / 4 - 9 * ε) - 12 * ε) (hh : 1 ≤ h) (hesh : es ≤ e * √h)
    (hmat : matterDefect L (matterPartition n (e * √η) Matrix.pauli w ρ (μ + ρ / 2 * ∑ i, w i))
      (matterPartition (L * n) (e * √η) Matrix.pauli w ρ (μ + ρ / 2 * ∑ i, w i)) ≤ Cmat)
    (hΘ₄ : referenceRoot n p L w ρ μ (e * √η) η e c₄ v β 4 ≤
      8 * (Nat.factorial 4 : ℝ) / r ^ 4 * κ ^ s)
    (hΘ₂ : referenceRoot n p L w ρ μ (e * √η) η e c₂ v β 2 ≤
      8 * (Nat.factorial 2 : ℝ) / r ^ 2 * κ ^ s)
    (hc₂ : |c₂| ≤ J * e ^ (-6 * ε)) (hc₄ : |c₄| ≤ 16 * J ^ 2 * e ^ (-12 * ε))
    (hcb : |c₄ - 3 * c₂ ^ 2 - b| ≤
      (Cfr + 1) * e ^ (s * (1 / 4 - 9 * ε) - 12 * ε - orderedTransferLoss L))
    (hv0 : 0 ≤ latticeVariance η β) (hv : latticeVariance η β ≤ sβ ^ 2) :
    referenceWickBound n p L w ρ μ (e * √η) η e c₄ v β 4 ≤
        transferCU L Cmat (max (3 * 10 ^ 5 * Cb ^ 4) (1536 * (1 + J) * Cb ^ 2) *
          h ^ ((1 : ℝ) / 8)) sβ J Cfr *
          e ^ (s * (1 / 4 - 9 * ε) - 12 * ε - orderedTransferLoss L) ∧
      (1 + |c₂|) * referenceWickBound n p L w ρ μ (e * √η) η e c₂ v β 2 ≤
        transferCU L Cmat (max (3 * 10 ^ 5 * Cb ^ 4) (1536 * (1 + J) * Cb ^ 2) *
          h ^ ((1 : ℝ) / 8)) sβ J Cfr *
          e ^ (s * (1 / 4 - 9 * ε) - 12 * ε - orderedTransferLoss L) ∧
      |c₄ - 3 * c₂ ^ 2 - b| ≤
        transferCU L Cmat (max (3 * 10 ^ 5 * Cb ^ 4) (1536 * (1 + J) * Cb ^ 2) *
          h ^ ((1 : ℝ) / 8)) sβ J Cfr *
          e ^ (s * (1 / 4 - 9 * ε) - 12 * ε - orderedTransferLoss L) := by
  have he1 : e ≤ 1 := by linarith
  obtain ⟨h4, h2⟩ := le_mul_rpow_and_one_add_abs_mul_le_mul_rpow hΘ₄ hΘ₂
    (referenceRoot_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _) hc₂ hJ hes0 hCb hrdef hκdef hs.le hs1.le
    hε.le hE hh he he1 hesh
  have hh8 : 0 ≤ h ^ ((1 : ℝ) / 8) := Real.rpow_nonneg (by linarith) _
  have hEe : 0 ≤ e ^ (s * (1 / 4 - 9 * ε) - 12 * ε) := Real.rpow_nonneg he.le _
  exact referenceWickBound_le_transferCU p hL hn hw hw0 hw3 hρ μ he he3 hη hR hW3 hs hs1 hε
    hε200 hJ v β hmat
    (h4.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hh8) hEe))
    (h2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hh8) hEe))
    hc₂ hc₄ hcb hv0 hv

end AbelianGauge
