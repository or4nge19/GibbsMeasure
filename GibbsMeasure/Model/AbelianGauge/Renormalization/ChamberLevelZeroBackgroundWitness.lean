/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import
  GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelZeroStepDeterminantQuotient
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalRemainderStep
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberBackgroundGauge

/-!
# A background of the level-zero step at a non-zero photon field

QED3.tex 31a47c5 l.12819–12825 at `k = 0` (the determinant quotient at `B = A + 𝒞`,
`A = 𝒜'_L`), l.10444–10454 (the scaled photon field `L^{1/2} H_1^ph A'`), l.7208–7209 (the
character stays in `G̃`): a WITNESS that the hypotheses of the determinant terms of the
level-zero step
(`exists_chargeCeiling_levelZero_det_div_det_eq_exp_sum_determinantShift_connectionScale`) hold
jointly at a non-zero block field `A'`: the background `B = L^{1/2} H_1^ph A' + 0_L + A_χ` (the
text of its premise `hB` at `𝒞' = 0`) lies in `G̃_0` (bound `q^{-1+ε}`, enlargement `5 M`) for
the constant block field `A' = q^{-1+ε}`, whose photon field is the non-zero constant
`L^{-1} q^{-1+ε}` (`chamberPhotonField_add_dirConst`: `H_k^ph` preserves constants, l.4357).

* `AbelianGauge.exists_ne_zero_isLocallyGaugeBounded_levelZero_chamberPhotonField`.

## References

* QED3.tex 31a47c5: l.4357, l.7208–7209, l.10444–10454, l.12819–12825.
-/

@[expose] public section

noncomputable section

open Finset LatticeGauge LatticeGauge.Abelian

namespace AbelianGauge

open Extraction

/-- **Witness of the hypotheses of the level-zero determinant terms at a non-zero photon field**
(QED3.tex 31a47c5 l.12819–12825 at `k = 0`, l.10444–10454, l.7208–7209). WHAT IT DOES NOT SHOW,
said first: it is one datum, the constant block field `A' = q^{-1+ε}` with `𝒞' = 0` (a pure
constant photon field, no curvature and no fluctuation); it says nothing about the premises `hF`,
`hΓ₀`, `hFb` of the frame theorem at that datum, nor about a non-constant `A'`, `𝒞' ≠ 0` or the
character condition `e^{2 i q α_χ} = 1` (which holds at `α_χ = 0`). STATEMENT: for every
`L > 1`, `M > 4 L`, `K' ≥ 13`, charge `q > 0`, exponent `ε` and character `α_χ` there is a
block field `A' ≠ 0` whose photon field `H_1^ph A'` is non-zero and such that the background
`L^{1/2} H_1^ph A' + 0_L + A_χ` of the premise `hB` at `𝒞' = 0` lies in `G̃_0` with bound
`q^{-1+ε}` and enlargement `5 M`: the premises `hB` and `IsLocallyGaugeBounded …` of
`exists_chargeCeiling_levelZero_det_div_det_eq_exp_sum_determinantShift_connectionScale` hold
jointly there, for every charge below its ceiling and every cube side above its threshold. -/
theorem exists_ne_zero_isLocallyGaugeBounded_levelZero_chamberPhotonField (L M K' : ℕ)
    [NeZero L] [NeZero M] [NeZero K'] (hL1 : 1 < L) (h4 : 4 * L < M) (hK' : 13 ≤ K') {q ε : ℝ}
    (hq : 0 < q) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (h : L ^ 0 * (L * (M * K')) = L ^ (0 + 1) * (M * K')) :
    ∃ A' : LatticeLink (Fin 3 → ZMod (M * K')) (Fin 3) → ℝ, A' ≠ 0 ∧
      chamberPhotonField L (0 + 1) (M * K') h A' ≠ 0 ∧
      IsLocallyGaugeBounded (L ^ 0) (L * (M * K')) M ((5 * M : ℕ) : ℝ) (q ^ (-1 + ε))
        ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (0 + 1) (M * K') h A' +
          (connectionScale L (L ^ 0) (M * K')
            ((0 : LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ), 0)).1 +
          chamberSeamField (L ^ 0 * (L * (M * K'))) αχ) := by
  have hc0 : 0 < q ^ (-1 + ε) := Real.rpow_pos_of_pos hq _
  have hL0 : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hL1' : (1 : ℝ) ≤ L := by exact_mod_cast hL1.le
  have h0 : chamberPhotonField L (0 + 1) (M * K') h 0 = 0 := by
    have h2 := chamberPhotonField_smul L (M * K') (0 + 1) h 0 0
    rwa [zero_smul, Complex.ofReal_zero, zero_smul] at h2
  have hPh : chamberPhotonField L (0 + 1) (M * K') h (fun _ ↦ q ^ (-1 + ε)) =
      fun _ ↦ ((((L : ℝ) ^ (0 + 1))⁻¹ * q ^ (-1 + ε) : ℝ) : ℂ) := by
    have h1 := chamberPhotonField_add_dirConst L (0 + 1) (M * K') h 0 (fun _ ↦ q ^ (-1 + ε))
    rw [zero_add (M := LatticeLink (Fin 3 → ZMod (M * K')) (Fin 3) → ℝ), h0,
      zero_add (M := LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)] at h1
    exact h1
  have hC0 : (connectionScale L (L ^ 0) (M * K')
      ((0 : LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ), 0)).1 = 0 := by
    funext l
    simp [connectionScale]
  have hs : (L : ℝ) ^ (1 / 2 : ℝ) ≤ L := by
    calc (L : ℝ) ^ (1 / 2 : ℝ) ≤ (L : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hL1' (by norm_num)
      _ = L := Real.rpow_one _
  have key : (L : ℝ) ^ (1 / 2 : ℝ) * (((L : ℝ) ^ (0 + 1))⁻¹ * q ^ (-1 + ε)) ≤ q ^ (-1 + ε) := by
    rw [zero_add, pow_one, ← mul_assoc]
    calc (L : ℝ) ^ (1 / 2 : ℝ) * (L : ℝ)⁻¹ * q ^ (-1 + ε)
        ≤ (L : ℝ) * (L : ℝ)⁻¹ * q ^ (-1 + ε) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs (inv_nonneg.2 hL0.le)) hc0.le
      _ = q ^ (-1 + ε) := by rw [mul_inv_cancel₀ hL0.ne', one_mul]
  have hnn : 0 ≤ (L : ℝ) ^ (1 / 2 : ℝ) * (((L : ℝ) ^ (0 + 1))⁻¹ * q ^ (-1 + ε)) :=
    mul_nonneg (Real.rpow_nonneg hL0.le _) (mul_nonneg (inv_nonneg.2 (pow_nonneg hL0.le _)) hc0.le)
  have hn : ∀ l, ((L ^ 0 : ℕ) : ℝ) *
      ‖((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
        fun _ : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) ↦
          ((((L : ℝ) ^ (0 + 1))⁻¹ * q ^ (-1 + ε) : ℝ) : ℂ)) l‖ ≤ q ^ (-1 + ε) := by
    intro l
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg hnn, pow_zero, Nat.cast_one,
      one_mul]
    exact key
  have hM2 : 2 ≤ M := by omega
  have h13 : 13 ≤ L * (M * K') / (L * M) := by
    rw [show L * (M * K') = L * M * K' by ring,
      Nat.mul_div_cancel_left K' (Nat.mul_pos (NeZero.pos L) (NeZero.pos M))]
    exact hK'
  refine ⟨fun _ ↦ q ^ (-1 + ε), fun hA ↦ hc0.ne' (by simpa using congrFun hA ⟨0, 0⟩), ?_, ?_⟩
  · rw [hPh]
    intro hz
    have hz1 := congrFun hz ⟨0, 0⟩
    simp only [Pi.zero_apply, Complex.ofReal_eq_zero] at hz1
    exact mul_ne_zero (inv_ne_zero (pow_ne_zero _ hL0.ne')) hc0.ne' hz1
  · rw [hPh, hC0, add_zero]
    exact (Extraction.isLocallyGaugeBounded_of_forall_norm_le (ι := Fin 3) (n := L ^ 0)
      (N := L * (M * K')) (M := M) (R := ((5 * M : ℕ) : ℝ)) hn).add_seam_of_thirteen_le
      (L := L) hM2 ⟨K', by ring⟩ h13 αχ

end AbelianGauge
