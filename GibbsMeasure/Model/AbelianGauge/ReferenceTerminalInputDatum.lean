/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.ReferenceTerminalInput
public import GibbsMeasure.Model.AbelianGauge.ReferenceProductBound
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A datum of the transfer bounds with the terminal input from the reference error

The premises of `referenceWickBound_le_transferCU_of_referenceRoot_le` hold together at a probe
that is not zero and has bounded support, with non-zero coefficients `c_2 = 1`, `c_4 = 3`: the
reference torus `(ℤ/2)³` at mesh `η = 1/2` (side `nη = 1`), `L = 5`, unit weights, `ρ = 1/2`,
mass `1`, charge `e = 10⁻³`, `s = 1/2`, `ε = 10⁻³`, `e_* = 1`, `h = 10⁶` (so `e_* ≤ e √h`), the
probe `β_{μν}(y) = 1` on the closed unit ball and `0` outside. The transfer premise
eq:transfer-W3 (QED3.tex 31a47c5 l.19860–19871) forces the small charge at this side.

What the datum exercises: the closed conditions of `referenceWickBound_le_transferCU` and of the
reduction (the window of `s, ε`, `𝔢 ≥ 0`, `nη ≥ 1` with eq:transfer-W3, `e ≤ 1/3`,
`e_* ≤ e √h`, `v_η ≤ s_β²`) together at a non-zero probe. What it does not exercise: the
eq:interacting-Theta-bound premises hold because `C_b` is taken at least the two reference roots
of the datum, the free input because `J = 1` and `c_4 - 3c_2² - b = 0`, and the matter bound
because `C_mat` is the matter defect itself; no estimate of the reference error is used.

* `AbelianGauge.referenceWickBound_le_transferCU_of_referenceRoot_le_datum`
-/

@[expose] public section

noncomputable section

namespace AbelianGauge

/-- **A datum of `referenceWickBound_le_transferCU_of_referenceRoot_le` at a non-zero probe of
bounded support** (QED3.tex 31a47c5 prop:transfer-UV-inputs l.19860–19871): the probe
`β_{μν} = 1_{‖y‖ ≤ 1}` is not zero and vanishes outside the unit ball, the transfer constant is
positive, and the three transferred bounds hold at `c_2 = 1`, `c_4 = 3`, `b = 0` on `(ℤ/2)³`,
`η = 1/2`, `L = 5`, `e = 10⁻³`, `s = 1/2`, `ε = 10⁻³`, `h = 10⁶`, with `C_b` the larger of `1`
and the sum of the two reference roots, `C_mat` the matter defect, `J = 1`, `C_β^fr = 0` and
`s_β = v_η + 1`. -/
theorem referenceWickBound_le_transferCU_of_referenceRoot_le_datum :
    let β : Fin 3 → Fin 3 → ProbeSpace → ℝ := fun _ _ y ↦ if ‖y‖ ≤ 1 then 1 else 0
    let w : Fin 4 → ℝ := fun _ ↦ 1
    let q : ℝ := 1 / 1000 * √(1 / 2)
    let Cb : ℝ := max 1 (referenceRoot 2 1 5 w (1 / 2) 1 q (1 / 2) (1 / 1000) 3 0 β 4 +
      referenceRoot 2 1 5 w (1 / 2) 1 q (1 / 2) (1 / 1000) 1 0 β 2)
    let Cmat : ℝ := matterDefect 5
      (matterPartition 2 q Matrix.pauli w (1 / 2) (1 + 1 / 2 / 2 * ∑ i, w i))
      (matterPartition (5 * 2) q Matrix.pauli w (1 / 2) (1 + 1 / 2 / 2 * ∑ i, w i))
    let Cref : ℝ :=
      max (3 * 10 ^ 5 * Cb ^ 4) (1536 * (1 + 1) * Cb ^ 2) * (10 ^ 6) ^ ((1 : ℝ) / 8)
    let sβ : ℝ := latticeVariance (1 / 2) β + 1
    let σ : ℝ := 1 / 2 * (1 / 4 - 9 * (1 / 1000)) - 12 * (1 / 1000) - orderedTransferLoss 5
    β ≠ 0 ∧ (∀ μ ν y, β μ ν y ≠ 0 → ‖y - 0‖ ≤ 1) ∧ 0 < transferCU 5 Cmat Cref sβ 1 0 ∧
      referenceWickBound 2 1 5 w (1 / 2) 1 q (1 / 2) (1 / 1000) 3 0 β 4 ≤
        transferCU 5 Cmat Cref sβ 1 0 * (1 / 1000) ^ σ ∧
      (1 + |(1 : ℝ)|) * referenceWickBound 2 1 5 w (1 / 2) 1 q (1 / 2) (1 / 1000) 1 0 β 2 ≤
        transferCU 5 Cmat Cref sβ 1 0 * (1 / 1000) ^ σ ∧
      |(3 : ℝ) - 3 * 1 ^ 2 - 0| ≤ transferCU 5 Cmat Cref sβ 1 0 * (1 / 1000) ^ σ := by
  intro β w q Cb Cmat Cref sβ σ
  have hβ0 : β ≠ 0 := by
    intro h
    have h0 := congrFun (congrFun (congrFun h 0) 0) 0
    norm_num [β] at h0
  have hsupp : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - 0‖ ≤ 1 := by
    intro μ ν y hy
    rw [sub_zero]
    by_contra hn
    exact hy (by simp [β, hn])
  have hpos : 0 < transferCU 5 Cmat Cref sβ 1 0 := by
    unfold transferCU
    exact lt_of_lt_of_le (by norm_num) ((le_max_right _ _).trans (le_max_right _ _))
  have hCb1 : (1 : ℝ) ≤ Cb := le_max_left _ _
  have hΘ : ∀ (k : ℕ) (Θ : ℝ), k ≠ 0 → Θ ≤ Cb →
      Θ ≤ 8 * (Nat.factorial k : ℝ) / ((1 : ℝ) ^ (3 * (1 / 1000 : ℝ)) / (4 * Cb)) ^ k *
        (6 * (1 : ℝ) ^ (1 / 4 - 9 * (1 / 1000 : ℝ))) ^ (1 / 2 : ℝ) := by
    intro k Θ hk hΘ
    rw [Real.one_rpow, Real.one_rpow, mul_one, one_div_pow, div_div_eq_mul_div, div_one]
    have h6 : (1 : ℝ) ≤ 6 ^ (1 / 2 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
    have hf : (1 : ℝ) ≤ Nat.factorial k := by exact_mod_cast Nat.factorial_pos k
    have h8 : (1 : ℝ) ≤ 8 * (Nat.factorial k : ℝ) := by linarith
    have h4 : Cb ≤ (4 * Cb) ^ k :=
      (by linarith : Cb ≤ 4 * Cb).trans (le_self_pow₀ (by linarith) hk)
    have h4' : 0 ≤ (4 * Cb) ^ k := pow_nonneg (by linarith) _
    calc Θ ≤ Cb := hΘ
      _ ≤ (4 * Cb) ^ k := h4
      _ ≤ 8 * (Nat.factorial k : ℝ) * (4 * Cb) ^ k := le_mul_of_one_le_left h4' h8
      _ ≤ 8 * (Nat.factorial k : ℝ) * (4 * Cb) ^ k * 6 ^ (1 / 2 : ℝ) :=
        le_mul_of_one_le_right (mul_nonneg (by positivity) h4') h6
  have h4le : referenceRoot 2 1 5 w (1 / 2) 1 q (1 / 2) (1 / 1000) 3 0 β 4 ≤ Cb :=
    (le_add_of_nonneg_right (referenceRoot_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _)).trans
      (le_max_right _ _)
  have h2le : referenceRoot 2 1 5 w (1 / 2) 1 q (1 / 2) (1 / 1000) 1 0 β 2 ≤ Cb :=
    (le_add_of_nonneg_left (referenceRoot_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _)).trans
      (le_max_right _ _)
  have hlog : Real.log (1 / (1 / 1000 : ℝ)) ≤ 999 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / (1 / 1000))
    have h1 : (1 / (1 / 1000 : ℝ)) - 1 = 999 := by norm_num
    linarith
  have hW3 : 6 * (8 * ((5 : ℕ) : ℝ) ^ 3) * ((1 / 1000 : ℝ) ^ 2 * (((2 : ℕ) : ℝ) * (1 / 2))) *
      Real.log (1 / (1 / 1000)) ≤ Real.pi ^ 2 := by
    have hpi := Real.pi_gt_three
    have hc : 6 * (8 * ((5 : ℕ) : ℝ) ^ 3) * ((1 / 1000 : ℝ) ^ 2 * (((2 : ℕ) : ℝ) * (1 / 2))) =
        6 / 1000 := by norm_num
    rw [hc]
    nlinarith
  have hsqrt : √((10 : ℝ) ^ 6) = 1000 := by
    rw [show (10 : ℝ) ^ 6 = 1000 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hesh : (1 : ℝ) ≤ 1 / 1000 * √(10 ^ 6) := by
    rw [hsqrt]
    norm_num
  have hc₂ : |(1 : ℝ)| ≤ 1 * (1 / 1000) ^ (-6 * (1 / 1000 : ℝ)) := by
    rw [abs_one, one_mul]
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by norm_num) (by norm_num) (by norm_num)
  have hc₄ : |(3 : ℝ)| ≤ 16 * 1 ^ 2 * (1 / 1000) ^ (-12 * (1 / 1000 : ℝ)) := by
    have hX : (1 : ℝ) ≤ (1 / 1000) ^ (-12 * (1 / 1000 : ℝ)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by norm_num) (by norm_num) (by norm_num)
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    linarith
  have hcb : |(3 : ℝ) - 3 * 1 ^ 2 - 0| ≤ ((0 : ℝ) + 1) * (1 / 1000) ^
      (1 / 2 * (1 / 4 - 9 * (1 / 1000)) - 12 * (1 / 1000) - orderedTransferLoss 5) := by
    rw [show (3 : ℝ) - 3 * 1 ^ 2 - 0 = 0 by norm_num, abs_zero]
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg (by norm_num) _)
  have hv0 : 0 ≤ latticeVariance (1 / 2) β := latticeVariance_nonneg (by norm_num) β
  have hv : latticeVariance (1 / 2) β ≤ sβ ^ 2 := by
    change latticeVariance (1 / 2) β ≤ (latticeVariance (1 / 2) β + 1) ^ 2
    nlinarith
  obtain ⟨h1, h2, h3⟩ := referenceWickBound_le_transferCU_of_referenceRoot_le (L := 5) (n := 2)
    (w := w) (ρ := 1 / 2) (e := 1 / 1000) (η := 1 / 2) (s := 1 / 2) (ε := 1 / 1000)
    (Cmat := Cmat) (sβ := sβ) (J := 1) (Cfr := 0) (c₂ := 1) (c₄ := 3) (b := 0) (es := 1)
    (Cb := Cb) (h := 10 ^ 6)
    1 le_rfl le_rfl (fun _ ↦ one_ne_zero) zero_le_one zero_le_one (by norm_num) 1 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hW3 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) zero_le_one 0 β one_pos hCb1 rfl rfl (by norm_num) (by norm_num) hesh le_rfl
    (hΘ 4 _ (by norm_num) h4le) (hΘ 2 _ (by norm_num) h2le) hc₂ hc₄ hcb hv0 hv
  exact ⟨hβ0, hsupp, hpos, h1, h2, h3⟩

end AbelianGauge
