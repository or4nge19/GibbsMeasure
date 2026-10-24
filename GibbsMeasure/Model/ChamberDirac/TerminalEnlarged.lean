/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.TerminalInsertion

/-!
# The terminal block operators on an enlarged neighbourhood

[TP1] §7.2 (a complex neighbourhood and covariance bounds), the operator part, in the block
majorant norm `‖·‖_w` (`Matrix.blockMajorantNorm`, the weighted Schur norm of the block
majorant; [TP1]'s `‖·‖_{γ^F/2}` for `w = e^{(γ^F/2) d}`):

* `blockMajorantNorm_le_of_local`: a local insertion with `|F_B| ≤ ε (15 [z = z'] + 8 [z ~ z'])`,
  at most six neighbours on each side and `w ≤ e` across a neighbour, has `‖F_B‖_w ≤ 146 ε`
  (`ChamberDirac.terminalInsertionConstant_le`).
* `isUnit_det_and_blockMajorantNorm_terminalPropagatorMaps_le` ([TP1]
  (interacting-enlarged-inverse)): if the fine operator moves by `V` with `‖V‖_w 𝒮 ≤ 1/2` from
  one with `‖S‖_w ≤ 𝒮`, the moved operator is invertible and its propagator has `‖S‖_w ≤ 2 𝒮`
  (`Matrix.isUnit_det_add_and_blockMajorantNorm_inv_add_le`).
* `blockMajorantNorm_terminalCoarseMapsDeriv_le` ([TP1] (interacting-enlarged-derivative), the
  norm): with `‖S‖_w ≤ 2 𝒮`, `‖F_B‖_w ≤ 146 ε`, `‖Q‖_w, ‖Q'‖_w ≤ 3/2`,
  `‖∂_B Q‖_w, ‖∂_B Q'‖_w ≤ (9/4) ε`, `0 ≤ b ≤ 1` and `𝒮 ≥ 1`, the derivative of the coarse
  operator has `‖∂_B D‖_w ≤ C_K' ε`, `C_K' = 1328 𝒮²`
  (`ChamberDirac.terminalEnlargedDerivativeConstant_le`).

The mean value bound `‖F(A + A₁) - F(A)‖_w ≤ 146 c_τ` along a segment in the complex
neighbourhood, the unweighted total-sum form of (interacting-enlarged-derivative) and the
covariance bounds are not proved here.

## References

* [TP1] *Terminal measure and pressure* (`QED3/Submanuscripts/Terminal measure and pressure
  (TP1)/TPM1.tex`), §7.2.
-/

@[expose] public section

noncomputable section

open Finset Matrix
open scoped NNReal

namespace ChamberDirac

variable {Y ι κ : Type*} [Fintype Y] [DecidableEq Y] [Fintype ι] [Fintype κ]
  (π : ι → Y) (π' : κ → Y) {w : Y → Y → ℝ≥0}

/-- **The local insertion has block majorant norm at most `146 ε`**: if
`|F_B|(z, z') ≤ ε (15 [z = z'] + 8 [z ~ z'])`, every site has at most six neighbours on each
side, `w ≤ 1` on the diagonal and `w ≤ e` across a neighbour. -/
theorem blockMajorantNorm_le_of_local {nbr : Y → Y → Prop} [DecidableRel nbr]
    (hnbr : ∀ z, #{z' | nbr z z'} ≤ 6) (hnbr' : ∀ z', #{z | nbr z z'} ≤ 6)
    (hwd : ∀ y, w y y ≤ 1) (hwn : ∀ z z', nbr z z' → (w z z' : ℝ) ≤ Real.exp 1) {ε : ℝ}
    (hε : 0 ≤ ε) {FB : Matrix ι ι ℂ}
    (hFB : ∀ z z', blockMajorant π π FB z z' ≤
      ε * ((if z = z' then 15 else 0) + (if nbr z z' then 8 else 0))) :
    (blockMajorantNorm w π π FB : ℝ) ≤ 146 * ε := by
  have hK : 0 ≤ 146 * ε := by positivity
  have hentry : ∀ z z', (w z z' : ℝ) * blockMajorant π π FB z z' ≤
      ε * ((if z = z' then 15 else 0) + (if nbr z z' then 8 * Real.exp 1 else 0)) := by
    intro z z'
    refine (mul_le_mul_of_nonneg_left (hFB z z') (NNReal.coe_nonneg _)).trans ?_
    by_cases hzz : z = z'
    · subst hzz
      have h1 : (w z z : ℝ) ≤ 1 := by exact_mod_cast hwd z
      by_cases hn : nbr z z
      · simp only [ite_true, hn]
        have he := hwn z z hn
        nlinarith [Real.exp_pos 1]
      · simp only [ite_true, hn, ite_false, add_zero]
        nlinarith
    · by_cases hn : nbr z z'
      · simp only [hzz, hn, ite_true, ite_false, zero_add]
        have he := hwn z z' hn
        nlinarith [NNReal.coe_nonneg (w z z')]
      · simp [hzz, hn]
  have hrow : ∀ z, ∑ z', (w z z' : ℝ) * blockMajorant π π FB z z' ≤ 146 * ε := fun z ↦ by
    calc ∑ z', (w z z' : ℝ) * blockMajorant π π FB z z'
        ≤ ∑ z', ε * ((if z = z' then 15 else 0) + (if nbr z z' then 8 * Real.exp 1 else 0)) :=
          sum_le_sum fun z' _ ↦ hentry z z'
      _ = ε * (15 + 8 * Real.exp 1 * #{z' | nbr z z'}) := by
          rw [← mul_sum, sum_add_distrib, sum_ite_eq, sum_ite, sum_const_zero, add_zero,
            sum_const, nsmul_eq_mul]
          simp only [mem_univ, ite_true]
          ring
      _ ≤ ε * (15 + 8 * Real.exp 1 * 6) := by
          gcongr
          exact_mod_cast hnbr z
      _ ≤ 146 * ε := by nlinarith [terminalInsertionConstant_le]
  have hcol : ∀ z', ∑ z, (w z z' : ℝ) * blockMajorant π π FB z z' ≤ 146 * ε := fun z' ↦ by
    calc ∑ z, (w z z' : ℝ) * blockMajorant π π FB z z'
        ≤ ∑ z, ε * ((if z = z' then 15 else 0) + (if nbr z z' then 8 * Real.exp 1 else 0)) :=
          sum_le_sum fun z _ ↦ hentry z z'
      _ = ε * (15 + 8 * Real.exp 1 * #{z | nbr z z'}) := by
          rw [← mul_sum, sum_add_distrib, sum_ite_eq', sum_ite, sum_const_zero, add_zero,
            sum_const, nsmul_eq_mul]
          simp only [mem_univ, ite_true]
          ring
      _ ≤ ε * (15 + 8 * Real.exp 1 * 6) := by
          gcongr
          exact_mod_cast hnbr' z'
      _ ≤ 146 * ε := by nlinarith [terminalInsertionConstant_le]
  rw [blockMajorantNorm, ← Real.coe_toNNReal _ hK, NNReal.coe_le_coe, weightedSchurNorm_le_iff]
  have hnn : ∀ y y', ((‖(of (blockMajorant π π FB)) y y'‖₊ : ℝ≥0) : ℝ) =
      blockMajorant π π FB y y' := fun y y' ↦ by
    rw [coe_nnnorm, of_apply, Real.norm_of_nonneg (blockMajorant_nonneg _ _ _ _ _)]
  refine ⟨weightedRowNorm_le_iff.2 fun z ↦ ?_, weightedColNorm_le_iff.2 fun z' ↦ ?_⟩
  · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hK, NNReal.coe_sum]
    simp only [NNReal.coe_mul, hnn]
    exact hrow z
  · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hK, NNReal.coe_sum]
    simp only [NNReal.coe_mul, hnn]
    exact hcol z'

section Enlarged

variable [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq κ] in
/-- **[TP1] (interacting-enlarged-inverse)**: if `‖S‖_w ≤ 𝒮` for the terminal fine operator `F`
and the fine operator `F'` of other maps differs from it by `‖F' - F‖_w 𝒮 ≤ 1/2`, then `F'` is
invertible and its propagator has `‖S'‖_w ≤ 2 𝒮`; the weights are at least one, at most one on
the diagonal and submultiplicative. -/
theorem isUnit_det_and_blockMajorantNorm_terminalPropagatorMaps_le (hw1 : ∀ y y', 1 ≤ w y y')
    (hwd : ∀ y, w y y ≤ 1) (hw : ∀ i j k, w i k ≤ w i j * w j k) {R R' : Matrix ι ι ℂ}
    {Q Q₁ : Matrix κ ι ℂ} {Q' Q'₁ : Matrix ι κ ℂ} {b b' : ℝ} {𝒮 : ℝ≥0}
    (hF : IsUnit (terminalFineMaps R Q Q' b).det)
    (hS : blockMajorantNorm w π π (terminalPropagatorMaps R Q Q' b) ≤ 𝒮)
    (hV : blockMajorantNorm w π π (terminalFineMaps R' Q₁ Q'₁ b' - terminalFineMaps R Q Q' b) *
      𝒮 ≤ 1 / 2) :
    IsUnit (terminalFineMaps R' Q₁ Q'₁ b').det ∧
      blockMajorantNorm w π π (terminalPropagatorMaps R' Q₁ Q'₁ b') ≤ 2 * 𝒮 := by
  have h := isUnit_det_add_and_blockMajorantNorm_inv_add_le (p := π) hw1 hwd hw hF
    (V := terminalFineMaps R' Q₁ Q'₁ b' - terminalFineMaps R Q Q' b)
    ((mul_le_mul_of_nonneg_left hS zero_le).trans hV)
  rw [add_sub_cancel] at h
  exact ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_left hS zero_le)⟩

omit [DecidableEq κ] in
/-- **[TP1] (interacting-enlarged-derivative), the norm**: at a point where `‖S‖_w ≤ 2 𝒮`, with
`‖F_B‖_w ≤ 146 ε`, `‖Q‖_w, ‖Q'‖_w ≤ 3/2`, `‖∂_B Q‖_w, ‖∂_B Q'‖_w ≤ (9/4) ε`, `0 ≤ b ≤ 1`,
`𝒮 ≥ 1` and submultiplicative weights, the derivative of the coarse operator has
`‖∂_B D‖_w ≤ 1328 𝒮² ε = C_K' ε`. -/
theorem blockMajorantNorm_terminalCoarseMapsDeriv_le (hw : ∀ i j k, w i k ≤ w i j * w j k)
    {R R₁ : Matrix ι ι ℂ} {Q Q₁ : Matrix κ ι ℂ} {Q' Q'₁ : Matrix ι κ ℂ} {b : ℝ} (hb0 : 0 ≤ b)
    (hb1 : b ≤ 1) {𝒮 ε : ℝ} (h𝒮 : 1 ≤ 𝒮) (hε : 0 ≤ ε)
    (hS : (blockMajorantNorm w π π (terminalPropagatorMaps R Q Q' b) : ℝ) ≤ 2 * 𝒮)
    (hFB : (blockMajorantNorm w π π (terminalFineMapsDeriv b Q Q' R₁ Q₁ Q'₁) : ℝ) ≤ 146 * ε)
    (hQ : (blockMajorantNorm w π' π Q : ℝ) ≤ 3 / 2)
    (hQ' : (blockMajorantNorm w π π' Q' : ℝ) ≤ 3 / 2)
    (hQ₁ : (blockMajorantNorm w π' π Q₁ : ℝ) ≤ 9 / 4 * ε)
    (hQ'₁ : (blockMajorantNorm w π π' Q'₁ : ℝ) ≤ 9 / 4 * ε) :
    (blockMajorantNorm w π' π' (terminalCoarseMapsDeriv b R Q Q' R₁ Q₁ Q'₁) : ℝ) ≤
      1328 * 𝒮 ^ 2 * ε := by
  have hbn : ‖(b : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb0]; exact hb1
  have hH : (blockMajorantNorm w π π' (terminalFieldMaps R Q Q' b) : ℝ) ≤ 2 * 𝒮 * (3 / 2) := by
    have h1 : blockMajorantNorm w π π' (terminalFieldMaps R Q Q' b) ≤
        blockMajorantNorm w π π (terminalPropagatorMaps R Q Q' b) * blockMajorantNorm w π π' Q' :=
      (blockMajorantNorm_smul_le hbn _).trans (blockMajorantNorm_mul_le hw π π π' _ _)
    refine (NNReal.coe_le_coe.2 h1).trans ?_
    rw [NNReal.coe_mul]
    exact mul_le_mul hS hQ' (NNReal.coe_nonneg _) (by linarith)
  have hH₁ : (blockMajorantNorm w π π' (terminalFieldMapsDeriv b R Q Q' R₁ Q₁ Q'₁) : ℝ) ≤
      2 * 𝒮 * (146 * ε) * (2 * 𝒮 * (3 / 2)) + 2 * 𝒮 * (9 / 4 * ε) := by
    have h1 : blockMajorantNorm w π π' (terminalFieldMapsDeriv b R Q Q' R₁ Q₁ Q'₁) ≤
        blockMajorantNorm w π π (terminalPropagatorMaps R Q Q' b) *
            blockMajorantNorm w π π (terminalFineMapsDeriv b Q Q' R₁ Q₁ Q'₁) *
            blockMajorantNorm w π π' (terminalFieldMaps R Q Q' b) +
          blockMajorantNorm w π π (terminalPropagatorMaps R Q Q' b) *
            blockMajorantNorm w π π' Q'₁ := by
      refine (blockMajorantNorm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [blockMajorantNorm_neg]
        exact (blockMajorantNorm_mul_le hw π π π' _ _).trans
          (mul_le_mul_of_nonneg_right (blockMajorantNorm_mul_le hw π π π _ _) zero_le)
      · exact (blockMajorantNorm_smul_le hbn _).trans (blockMajorantNorm_mul_le hw π π π' _ _)
    refine (NNReal.coe_le_coe.2 h1).trans ?_
    push_cast
    have hS0 := NNReal.coe_nonneg (blockMajorantNorm w π π (terminalPropagatorMaps R Q Q' b))
    have hF0 := NNReal.coe_nonneg
      (blockMajorantNorm w π π (terminalFineMapsDeriv b Q Q' R₁ Q₁ Q'₁))
    have hH0 := NNReal.coe_nonneg (blockMajorantNorm w π π' (terminalFieldMaps R Q Q' b))
    have hQ0 := NNReal.coe_nonneg (blockMajorantNorm w π π' Q'₁)
    refine add_le_add (mul_le_mul (mul_le_mul hS hFB hF0 (by linarith)) hH hH0
      (by positivity)) (mul_le_mul hS hQ'₁ hQ0 (by linarith))
  have h1 : blockMajorantNorm w π' π' (terminalCoarseMapsDeriv b R Q Q' R₁ Q₁ Q'₁) ≤
      blockMajorantNorm w π' π Q₁ * blockMajorantNorm w π π' (terminalFieldMaps R Q Q' b) +
        blockMajorantNorm w π' π Q *
          blockMajorantNorm w π π' (terminalFieldMapsDeriv b R Q Q' R₁ Q₁ Q'₁) := by
    rw [terminalCoarseMapsDeriv, blockMajorantNorm_neg]
    exact (blockMajorantNorm_smul_le hbn _).trans ((blockMajorantNorm_add_le _ _).trans
      (add_le_add (blockMajorantNorm_mul_le hw π' π π' _ _)
        (blockMajorantNorm_mul_le hw π' π π' _ _)))
  refine (NNReal.coe_le_coe.2 h1).trans ?_
  push_cast
  have hQ₁0 := NNReal.coe_nonneg (blockMajorantNorm w π' π Q₁)
  have hQ0 := NNReal.coe_nonneg (blockMajorantNorm w π' π Q)
  have hH0 := NNReal.coe_nonneg (blockMajorantNorm w π π' (terminalFieldMaps R Q Q' b))
  have hH₁0 := NNReal.coe_nonneg
    (blockMajorantNorm w π π' (terminalFieldMapsDeriv b R Q Q' R₁ Q₁ Q'₁))
  have h2 := add_le_add (mul_le_mul hQ₁ hH hH0 (by positivity))
    (mul_le_mul hQ hH₁ hH₁0 (by norm_num))
  refine h2.trans ?_
  have h := terminalEnlargedDerivativeConstant_le h𝒮
  nlinarith

end Enlarged

end ChamberDirac
