/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.ReferenceTerminalInput

/-!
# The terminal input of the volume transfer at the print's constants

QED3.tex 31a47c5 eq:interacting-final-terminal-error (l.19346–19354, proof l.19409–19420): from
eq:interacting-Theta-bound at `r = e_*^{3ε}/(4C_b)`, `κ̄_1 = 6 e_*^{1/4-9ε}` and the Cauchy bound
`|c_2| ≤ 2!·(1/2)/(4r)²` of the free jet (`1 + |c_2| ≤ (17/16) r^{-2}`, l.19413),
`Θ_4 ≤ 3·10⁵ C_b⁴ h^{1/8} e^𝔢` and `(1 + |c_2|) Θ_2 ≤ 3·10⁴ C_b⁴ h^{1/8} e^𝔢`.

* `le_mul_rpow_and_one_add_abs_mul_le_mul_rpow_of_abs_le`: the two displays at the print's
  constants.
* `abs_le_mul_rpow_of_abs_le_factorial_div`: the free-jet bounds `|c_m| ≤ m!·(1/2)/(4r)^m` give the
  first two displays of eq:transfer-free-input, `|c_2| ≤ C_b² e_*^{-6ε}`,
  `|c_4| ≤ 16 C_b⁴ e_*^{-12ε}` and, with `e_* ≥ e/L`, `|c_2| ≤ J e^{-6ε}`,
  `|c_4| ≤ 16 J² e^{-12ε}`, `J = C_b² L^{6ε}` (l.19835–19846).
* `referenceWickBound_le_transferCU_of_referenceRoot_le_of_abs_le`: the transfer bounds at
  `C_ref = 3·10⁵ C_b⁴ h^{1/8}`.

## References

* QED3.tex 31a47c5: l.19346–19354, l.19409–19420, l.19808–19816, l.19835–19871.
-/

@[expose] public section

noncomputable section

namespace AbelianGauge

/-- **eq:interacting-final-terminal-error at the print's constants** (QED3.tex 31a47c5
l.19346–19354, proof l.19409–19420), real arithmetic: for `Θ_4 ≤ 8·4! r^{-4} κ^s`,
`Θ_2 ≤ 8·2! r^{-2} κ^s`, `Θ_2 ≥ 0`, the Cauchy bound `|c_2| ≤ 2!·(1/2)/(4r)²` (so that
`1 + |c_2| ≤ (17/16) r^{-2}`, l.19413), `r = e_*^{3ε}/(4C_b)`, `κ = 6 e_*^{1/4-9ε}`,
`0 < e_* ≤ 1`, `C_b ≥ 1`, `0 ≤ s ≤ 1`, `ε ≥ 0`, `𝔢 = s(1/4 - 9ε) - 12ε ≥ 0`, `h ≥ 1`, `e > 0`
and `e_* ≤ e √h`: `Θ_4 ≤ 3·10⁵ C_b⁴ h^{1/8} e^𝔢` and `(1 + |c_2|) Θ_2 ≤ 3·10⁴ C_b⁴ h^{1/8} e^𝔢`.
`𝔢 ≥ 0` in place of the print's `𝔢 > 0`. -/
theorem le_mul_rpow_and_one_add_abs_mul_le_mul_rpow_of_abs_le {Θ₄ Θ₂ c₂ r κ s es Cb ε h e : ℝ}
    (hΘ₄ : Θ₄ ≤ 8 * (Nat.factorial 4 : ℝ) / r ^ 4 * κ ^ s)
    (hΘ₂ : Θ₂ ≤ 8 * (Nat.factorial 2 : ℝ) / r ^ 2 * κ ^ s) (hΘ₂0 : 0 ≤ Θ₂)
    (hc₂ : |c₂| ≤ (Nat.factorial 2 : ℝ) * (1 / 2) / (4 * r) ^ 2) (hes0 : 0 < es) (hes1 : es ≤ 1)
    (hCb : 1 ≤ Cb) (hrdef : r = es ^ (3 * ε) / (4 * Cb)) (hκdef : κ = 6 * es ^ (1 / 4 - 9 * ε))
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hε : 0 ≤ ε) (hE : 0 ≤ s * (1 / 4 - 9 * ε) - 12 * ε)
    (hh : 1 ≤ h) (he : 0 < e) (hesh : es ≤ e * √h) :
    Θ₄ ≤ 3 * 10 ^ 5 * Cb ^ 4 * h ^ ((1 : ℝ) / 8) * e ^ (s * (1 / 4 - 9 * ε) - 12 * ε) ∧
      (1 + |c₂|) * Θ₂ ≤
        3 * 10 ^ 4 * Cb ^ 4 * h ^ ((1 : ℝ) / 8) * e ^ (s * (1 / 4 - 9 * ε) - 12 * ε) := by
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
  have hE1 : s * (1 / 4 - 9 * ε) - 12 * ε ≤ 1 / 4 := by nlinarith [mul_nonneg hs0 hε]
  have hEe : es ^ (-(12 * ε)) * es ^ (s * (1 / 4 - 9 * ε)) =
      es ^ (s * (1 / 4 - 9 * ε) - 12 * ε) := by
    rw [← Real.rpow_add hes0]
    congr 1
    ring
  have hesE := hpow _ hE hE1
  have hCb4 : 0 ≤ Cb ^ 4 := pow_nonneg (by linarith) _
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
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hCb4)
          (Real.rpow_nonneg hes _)
  have hc2 : |c₂| ≤ 1 / 16 * (1 / r ^ 2) := by
    refine hc₂.trans_eq ?_
    rw [show (Nat.factorial 2 : ℝ) = 2 by norm_num [Nat.factorial]]
    ring
  have hr1 : r ≤ 1 := by
    have h1 : es ^ (3 * ε) ≤ 1 := Real.rpow_le_one hes hes1 (by linarith)
    rw [hrdef, div_le_one (by linarith : (0 : ℝ) < 4 * Cb)]
    linarith
  have hone : 1 ≤ 1 / r ^ 2 := (one_le_div (by positivity)).2 (by nlinarith)
  rw [show (Nat.factorial 2 : ℝ) = 2 by norm_num [Nat.factorial]] at hΘ₂
  have hb2 : (1 + |c₂|) * Θ₂ ≤ 3 * 10 ^ 4 * Cb ^ 4 * es ^ (s * (1 / 4 - 9 * ε) - 12 * ε) := by
    calc (1 + |c₂|) * Θ₂
        ≤ (17 / 16 * (1 / r ^ 2)) * (8 * 2 / r ^ 2 * κ ^ s) :=
          mul_le_mul (by linarith) hΘ₂ hΘ₂0 (by positivity)
      _ = 17 * (1 / r ^ 4) * κ ^ s := by ring
      _ ≤ 17 * (1 / r ^ 4) * (6 * es ^ (s * (1 / 4 - 9 * ε))) :=
          mul_le_mul_of_nonneg_left hκs
            (mul_nonneg (by norm_num) (one_div_nonneg.2 (pow_nonneg hr.le _)))
      _ = 26112 * Cb ^ 4 * es ^ (s * (1 / 4 - 9 * ε) - 12 * ε) := by
          rw [hr4, ← hEe]
          ring
      _ ≤ 3 * 10 ^ 4 * Cb ^ 4 * es ^ (s * (1 / 4 - 9 * ε) - 12 * ε) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hCb4)
            (Real.rpow_nonneg hes _)
  refine ⟨h4.trans ?_, hb2.trans ?_⟩
  · calc 3 * 10 ^ 5 * Cb ^ 4 * es ^ (s * (1 / 4 - 9 * ε) - 12 * ε)
        ≤ 3 * 10 ^ 5 * Cb ^ 4 * (h ^ ((1 : ℝ) / 8) * e ^ (s * (1 / 4 - 9 * ε) - 12 * ε)) :=
          mul_le_mul_of_nonneg_left hesE (mul_nonneg (by norm_num) hCb4)
      _ = 3 * 10 ^ 5 * Cb ^ 4 * h ^ ((1 : ℝ) / 8) * e ^ (s * (1 / 4 - 9 * ε) - 12 * ε) := by
          ring
  · calc 3 * 10 ^ 4 * Cb ^ 4 * es ^ (s * (1 / 4 - 9 * ε) - 12 * ε)
        ≤ 3 * 10 ^ 4 * Cb ^ 4 * (h ^ ((1 : ℝ) / 8) * e ^ (s * (1 / 4 - 9 * ε) - 12 * ε)) :=
          mul_le_mul_of_nonneg_left hesE (mul_nonneg (by norm_num) hCb4)
      _ = 3 * 10 ^ 4 * Cb ^ 4 * h ^ ((1 : ℝ) / 8) * e ^ (s * (1 / 4 - 9 * ε) - 12 * ε) := by
          ring

/-- **The first two displays of eq:transfer-free-input from the free-jet bounds** (QED3.tex
31a47c5 l.19835–19846, the Cauchy estimate eq:interacting-free-jet l.18413–18421), real
arithmetic: for `|c_m| ≤ m!·(1/2)/(4r)^m` (`m = 2, 4`), `r = e_*^{3ε}/(4C_b)`, `e_*, C_b > 0`,
`ε ≥ 0`: `|c_2| ≤ C_b² e_*^{-6ε}`, `|c_4| ≤ 16 C_b⁴ e_*^{-12ε}`, and, for `e, L > 0` with
`e/L ≤ e_*`, `|c_2| ≤ J e^{-6ε}`, `|c_4| ≤ 16 J² e^{-12ε}`, `J = C_b² L^{6ε}`. -/
theorem abs_le_mul_rpow_of_abs_le_factorial_div {c₂ c₄ r es Cb ε e L : ℝ}
    (hc₂ : |c₂| ≤ (Nat.factorial 2 : ℝ) * (1 / 2) / (4 * r) ^ 2)
    (hc₄ : |c₄| ≤ (Nat.factorial 4 : ℝ) * (1 / 2) / (4 * r) ^ 4) (hes0 : 0 < es) (hCb : 0 < Cb)
    (hrdef : r = es ^ (3 * ε) / (4 * Cb)) (hε : 0 ≤ ε) (he : 0 < e) (hL : 0 < L)
    (heL : e / L ≤ es) :
    |c₂| ≤ Cb ^ 2 * es ^ (-6 * ε) ∧ |c₄| ≤ 16 * Cb ^ 4 * es ^ (-12 * ε) ∧
      |c₂| ≤ Cb ^ 2 * L ^ (6 * ε) * e ^ (-6 * ε) ∧
      |c₄| ≤ 16 * (Cb ^ 2 * L ^ (6 * ε)) ^ 2 * e ^ (-12 * ε) := by
  have hes : 0 ≤ es := hes0.le
  have h4r : 4 * r = es ^ (3 * ε) / Cb := by
    rw [hrdef]
    ring
  have hsq : ∀ a : ℝ, (es ^ a) ^ 2 = es ^ (2 * a) := fun a ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hes]
    congr 1
    push_cast
    ring
  have hneg : ∀ a : ℝ, es ^ (-a) = (es ^ a)⁻¹ := fun a ↦ Real.rpow_neg hes a
  have e2 : (Nat.factorial 2 : ℝ) * (1 / 2) / (4 * r) ^ 2 = Cb ^ 2 * es ^ (-6 * ε) := by
    rw [h4r, show -6 * ε = -(2 * (3 * ε)) by ring, hneg, ← hsq,
      show (Nat.factorial 2 : ℝ) = 2 by norm_num [Nat.factorial], div_pow, div_div_eq_mul_div]
    ring
  have e4 : (Nat.factorial 4 : ℝ) * (1 / 2) / (4 * r) ^ 4 = 12 * Cb ^ 4 * es ^ (-12 * ε) := by
    rw [h4r, show -12 * ε = -(2 * (2 * (3 * ε))) by ring, hneg, ← hsq, ← hsq,
      show (Nat.factorial 4 : ℝ) = 24 by norm_num [Nat.factorial], div_pow, div_div_eq_mul_div]
    ring
  have hc2 : |c₂| ≤ Cb ^ 2 * es ^ (-6 * ε) := hc₂.trans_eq e2
  have hc4 : |c₄| ≤ 16 * Cb ^ 4 * es ^ (-12 * ε) := by
    refine (hc₄.trans_eq e4).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num)
      (pow_nonneg hCb.le _)) (Real.rpow_nonneg hes _)
  have hmono : ∀ a : ℝ, 0 ≤ a → es ^ (-a) ≤ L ^ a * e ^ (-a) := fun a ha ↦ by
    calc es ^ (-a) ≤ (e / L) ^ (-a) :=
          Real.rpow_le_rpow_of_nonpos (div_pos he hL) heL (by linarith)
      _ = L ^ a * e ^ (-a) := by
          rw [Real.div_rpow he.le hL.le, Real.rpow_neg hL.le, div_inv_eq_mul, mul_comm]
  refine ⟨hc2, hc4, hc2.trans ?_, hc4.trans ?_⟩
  · have h := hmono (6 * ε) (by positivity)
    rw [show -6 * ε = -(6 * ε) by ring, mul_assoc]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  · have h := hmono (12 * ε) (by positivity)
    have hL2 : (L ^ (6 * ε)) ^ 2 = L ^ (12 * ε) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]
      congr 1
      push_cast
      ring
    rw [show -12 * ε = -(12 * ε) by ring, mul_pow, ← pow_mul, hL2]
    calc 16 * Cb ^ 4 * es ^ (-(12 * ε)) ≤ 16 * Cb ^ 4 * (L ^ (12 * ε) * e ^ (-(12 * ε))) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = 16 * (Cb ^ (2 * 2) * L ^ (12 * ε)) * e ^ (-(12 * ε)) := by ring

/-- WEAKER THAN THE PRINT, said first: everything said first in
`referenceWickBound_le_transferCU`; one `C_ref = 3·10⁵ C_b⁴ h^{1/8}` for both displays (the
print's `3·10⁴` for `m = 2` is below it).
**eq:transfer-small-Wick at the printed `C_U` with the terminal input from the reference error at
the print's constants** (QED3.tex 31a47c5 prop:transfer-UV-inputs l.19860–19871,
eq:transfer-terminal-input l.19808–19816 from eq:interacting-final-terminal-error
l.19346–19354), a REDUCTION. PREMISES, named first: `D^mat ≤ C_mat`; eq:interacting-Theta-bound
at the reference roots; the Cauchy bound `|c_2| ≤ 2!·(1/2)/(4r)²`; eq:transfer-free-input; the
closed conditions of `referenceWickBound_le_transferCU`, `e_* ≤ 1` and `v_η ≤ s_β²`.
CONCLUSION: as `referenceWickBound_le_transferCU` at `C_ref = 3·10⁵ C_b⁴ h^{1/8}`. -/
theorem referenceWickBound_le_transferCU_of_referenceRoot_le_of_abs_le {L n : ℕ} [NeZero L]
    [NeZero n] (p : ℕ) (hL : 5 ≤ L) (hn : 2 ≤ n) {w : Fin 4 → ℝ} (hw : ∀ i, w i ≠ 0)
    (hw0 : 0 ≤ w 0) (hw3 : 0 ≤ w (Fin.last 3)) {ρ : ℝ} (hρ : |ρ| < 1) (μ : ℝ) {e η : ℝ}
    (he : 0 < e) (he3 : e ≤ 1 / 3) (hη : 0 < η) (hR : 1 ≤ n * η)
    (hW3 : 6 * (8 * (L : ℝ) ^ 3) * (e ^ 2 * (n * η)) * Real.log (1 / e) ≤ Real.pi ^ 2)
    {s ε : ℝ} (hs : 0 < s) (hs1 : s < 1) (hε : 0 < ε) (hε200 : ε ≤ 1 / 200)
    {Cmat sβ J Cfr : ℝ} (hJ : 0 ≤ J) (v : ProbeSpace) (β : Fin 3 → Fin 3 → ProbeSpace → ℝ)
    {c₂ c₄ b r κ es Cb h : ℝ} (hes0 : 0 < es) (hes1 : es ≤ 1) (hCb : 1 ≤ Cb)
    (hrdef : r = es ^ (3 * ε) / (4 * Cb)) (hκdef : κ = 6 * es ^ (1 / 4 - 9 * ε))
    (hE : 0 ≤ s * (1 / 4 - 9 * ε) - 12 * ε) (hh : 1 ≤ h) (hesh : es ≤ e * √h)
    (hmat : matterDefect L (matterPartition n (e * √η) Matrix.pauli w ρ (μ + ρ / 2 * ∑ i, w i))
      (matterPartition (L * n) (e * √η) Matrix.pauli w ρ (μ + ρ / 2 * ∑ i, w i)) ≤ Cmat)
    (hΘ₄ : referenceRoot n p L w ρ μ (e * √η) η e c₄ v β 4 ≤
      8 * (Nat.factorial 4 : ℝ) / r ^ 4 * κ ^ s)
    (hΘ₂ : referenceRoot n p L w ρ μ (e * √η) η e c₂ v β 2 ≤
      8 * (Nat.factorial 2 : ℝ) / r ^ 2 * κ ^ s)
    (hc₂c : |c₂| ≤ (Nat.factorial 2 : ℝ) * (1 / 2) / (4 * r) ^ 2)
    (hc₂ : |c₂| ≤ J * e ^ (-6 * ε)) (hc₄ : |c₄| ≤ 16 * J ^ 2 * e ^ (-12 * ε))
    (hcb : |c₄ - 3 * c₂ ^ 2 - b| ≤
      (Cfr + 1) * e ^ (s * (1 / 4 - 9 * ε) - 12 * ε - orderedTransferLoss L))
    (hv0 : 0 ≤ latticeVariance η β) (hv : latticeVariance η β ≤ sβ ^ 2) :
    referenceWickBound n p L w ρ μ (e * √η) η e c₄ v β 4 ≤
        transferCU L Cmat (3 * 10 ^ 5 * Cb ^ 4 * h ^ ((1 : ℝ) / 8)) sβ J Cfr *
          e ^ (s * (1 / 4 - 9 * ε) - 12 * ε - orderedTransferLoss L) ∧
      (1 + |c₂|) * referenceWickBound n p L w ρ μ (e * √η) η e c₂ v β 2 ≤
        transferCU L Cmat (3 * 10 ^ 5 * Cb ^ 4 * h ^ ((1 : ℝ) / 8)) sβ J Cfr *
          e ^ (s * (1 / 4 - 9 * ε) - 12 * ε - orderedTransferLoss L) ∧
      |c₄ - 3 * c₂ ^ 2 - b| ≤
        transferCU L Cmat (3 * 10 ^ 5 * Cb ^ 4 * h ^ ((1 : ℝ) / 8)) sβ J Cfr *
          e ^ (s * (1 / 4 - 9 * ε) - 12 * ε - orderedTransferLoss L) := by
  obtain ⟨h4, h2⟩ := le_mul_rpow_and_one_add_abs_mul_le_mul_rpow_of_abs_le hΘ₄ hΘ₂
    (referenceRoot_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _) hc₂c hes0 hes1 hCb hrdef hκdef hs.le hs1.le
    hε.le hE hh he hesh
  have hh8 : 0 ≤ h ^ ((1 : ℝ) / 8) := Real.rpow_nonneg (by linarith) _
  have hEe : 0 ≤ e ^ (s * (1 / 4 - 9 * ε) - 12 * ε) := Real.rpow_nonneg he.le _
  have hCb4 : 0 ≤ Cb ^ 4 := pow_nonneg (by linarith) _
  exact referenceWickBound_le_transferCU p hL hn hw hw0 hw3 hρ μ he he3 hη hR hW3 hs hs1 hε
    hε200 hJ v β hmat h4
    (h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) hCb4) hh8) hEe))
    hc₂ hc₄ hcb hv0 hv

end AbelianGauge
