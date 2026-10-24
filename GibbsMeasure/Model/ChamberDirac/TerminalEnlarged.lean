/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.TerminalInsertion
public import GibbsMeasure.Mathlib.Analysis.Matrix.BlockMajorantMeanValue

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

* `sum_sum_blockMajorant_terminalCoarseMapsDeriv_le` ([TP1] (interacting-enlarged-derivative),
  the total sum): keeping the support indicators of the local derivatives,
  `∑_{y, y'} |∂_B D|(y, y') ≤ C_K' ε |P_B|`; the indicators come from the local bounds
  (`sum_sum_blockMajorant_le_of_local`, `sum_sum_blockMajorant_le_of_diag`).

**Along a segment** of a complex curve, through the mean value bounds of
`Mathlib/Analysis/Matrix/BlockMajorantMeanValue`:

* `isUnit_det_and_blockMajorantNorm_terminalPropagatorMaps_le_of_segment`:
  `‖F(T) - F(0)‖_w ≤ 146 ε` for `T ∈ [0, 1]` from `‖F_B‖_w ≤ 146 ε` on the segment, hence
  (interacting-enlarged-inverse) at every point of the segment;
* `blockMajorantNorm_terminalCoarseMaps_sub_le_of_segment`,
  `sum_sum_blockMajorant_terminalCoarseMaps_sub_le_of_segment`: the same two bounds `C_K' ε` and
  `C_K' ε |P_B|` for `D(T) - D(0)`.

The Gaussian and complex covariance bounds of [TP1] §7.2 are not proved here.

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

/-- **The total of a local insertion**: if `|F_B|(z, z') ≤ ε (15 [z = z'] + 8 [z ~ z'])` on
`P × P` with at most six neighbours, then `∑_{z, z'} |F_B|(z, z') ≤ 146 ε |P|`. -/
theorem sum_sum_blockMajorant_le_of_local {nbr : Y → Y → Prop} [DecidableRel nbr]
    (hnbr : ∀ z, #{z' | nbr z z'} ≤ 6) {ε : ℝ} (hε : 0 ≤ ε) {P : Finset Y} {FB : Matrix ι ι ℂ}
    (hFB : ∀ z z', blockMajorant π π FB z z' ≤
      ε * ((if z = z' then 15 else 0) + (if nbr z z' then 8 else 0)) *
        (if z ∈ P ∧ z' ∈ P then 1 else 0)) :
    ∑ z, ∑ z', blockMajorant π π FB z z' ≤ 146 * ε * #P := by
  have hrow : ∀ z, ∑ z', blockMajorant π π FB z z' ≤
      (if z ∈ P then 1 else 0) * (63 * ε) := fun z ↦ by
    by_cases hz : z ∈ P
    · rw [ite_eq_left hz, one_mul]
      calc ∑ z', blockMajorant π π FB z z'
          ≤ ∑ z', ε * ((if z = z' then 15 else 0) + (if nbr z z' then 8 else 0)) :=
            sum_le_sum fun z' _ ↦ (hFB z z').trans (mul_le_of_le_one_right
              (mul_nonneg hε (by positivity)) (by split_ifs <;> norm_num))
        _ = ε * (15 + 8 * #{z' | nbr z z'}) := by
            rw [← mul_sum, sum_add_distrib, sum_ite_eq, sum_ite, sum_const_zero, add_zero,
              sum_const, nsmul_eq_mul]
            simp only [mem_univ, ite_true]
            ring
        _ ≤ ε * (15 + 8 * 6) := by
            gcongr
            exact_mod_cast hnbr z
        _ = 63 * ε := by ring
    · rw [ite_eq_right hz, zero_mul]
      exact le_of_eq (sum_eq_zero fun z' _ ↦ le_antisymm ((hFB z z').trans (by simp [hz]))
        (blockMajorant_nonneg _ _ _ _ _))
  calc ∑ z, ∑ z', blockMajorant π π FB z z' ≤ ∑ z, (if z ∈ P then 1 else 0) * (63 * ε) :=
        sum_le_sum fun z _ ↦ hrow z
    _ = 63 * ε * #P := by
        rw [← sum_mul, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one]
        ring
    _ ≤ 146 * ε * #P := by gcongr; norm_num

/-- **The total of a local diagonal map**: `|Q₁|(y, z) ≤ c [y = z ∈ P]` gives
`∑_{y, z} |Q₁|(y, z) ≤ c |P|`. -/
theorem sum_sum_blockMajorant_le_of_diag {α β : Type*} [Fintype α] [Fintype β] {p₁ : α → Y}
    {p₂ : β → Y} {c : ℝ} {P : Finset Y} {A : Matrix α β ℂ}
    (hA : ∀ y z, blockMajorant p₁ p₂ A y z ≤ c * (if y = z ∧ y ∈ P then 1 else 0)) :
    ∑ y, ∑ z, blockMajorant p₁ p₂ A y z ≤ c * #P := by
  calc ∑ y, ∑ z, blockMajorant p₁ p₂ A y z
      ≤ ∑ y, ∑ z, c * (if y = z ∧ y ∈ P then 1 else 0) :=
        sum_le_sum fun y _ ↦ sum_le_sum fun z _ ↦ hA y z
    _ = c * #P := by
        have h : ∀ y, ∑ z, c * (if y = z ∧ y ∈ P then (1 : ℝ) else 0) =
            c * (if y ∈ P then 1 else 0) := fun y ↦ by
          by_cases hy : y ∈ P <;> simp [hy]
        rw [sum_congr rfl fun y _ ↦ h y, ← mul_sum, sum_boole, filter_mem_eq_inter, univ_inter]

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

omit [DecidableEq κ] in
/-- **[TP1] (interacting-enlarged-derivative), the total sum**: at a point where `‖S‖_w ≤ 2 𝒮`,
`‖Q‖_w, ‖Q'‖_w ≤ 3/2`, `0 ≤ b ≤ 1`, `𝒮 ≥ 1`, for submultiplicative weights at least one, if the
local derivatives keep their support indicator, `∑ |F_B| ≤ 146 ε |P_B|` and
`∑ |∂_B Q|, ∑ |∂_B Q'| ≤ (9/4) ε |P_B|`, then
`∑_{y, y'} |∂_B D|(y, y') ≤ 1328 𝒮² ε |P_B| = C_K' ε |P_B|`: the outer factors are summed by their
row and column bounds, the local derivative over its sites
(`Matrix.sum_sum_blockMajorant_mul_le_left`, `Matrix.sum_sum_blockMajorant_mul_le_right`; the
support-indicator sums follow from the local bounds, `sum_sum_blockMajorant_le_of_local`,
`sum_sum_blockMajorant_le_of_diag`). -/
theorem sum_sum_blockMajorant_terminalCoarseMapsDeriv_le (hw1 : ∀ y y', 1 ≤ w y y')
    (hw : ∀ i j k, w i k ≤ w i j * w j k) {R R₁ : Matrix ι ι ℂ} {Q Q₁ : Matrix κ ι ℂ}
    {Q' Q'₁ : Matrix ι κ ℂ} {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) {𝒮 ε : ℝ} (h𝒮 : 1 ≤ 𝒮)
    (hε : 0 ≤ ε) {P : Finset Y}
    (hS : (blockMajorantNorm w π π (terminalPropagatorMaps R Q Q' b) : ℝ) ≤ 2 * 𝒮)
    (hQ : (blockMajorantNorm w π' π Q : ℝ) ≤ 3 / 2)
    (hQ' : (blockMajorantNorm w π π' Q' : ℝ) ≤ 3 / 2)
    (hFB : ∑ z, ∑ z', blockMajorant π π (terminalFineMapsDeriv b Q Q' R₁ Q₁ Q'₁) z z' ≤
      146 * ε * #P)
    (hQ₁ : ∑ y, ∑ z, blockMajorant π' π Q₁ y z ≤ 9 / 4 * ε * #P)
    (hQ'₁ : ∑ z, ∑ y, blockMajorant π π' Q'₁ z y ≤ 9 / 4 * ε * #P) :
    ∑ y, ∑ y', blockMajorant π' π' (terminalCoarseMapsDeriv b R Q Q' R₁ Q₁ Q'₁) y y' ≤
      1328 * 𝒮 ^ 2 * ε * #P := by
  have hbn : ‖(b : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb0]; exact hb1
  have hbn0 : 0 ≤ ‖(b : ℂ)‖ := norm_nonneg _
  have hP0 : (0 : ℝ) ≤ #P := Nat.cast_nonneg _
  -- the norm of the field
  have hH : (blockMajorantNorm w π π' (terminalFieldMaps R Q Q' b) : ℝ) ≤ 3 * 𝒮 := by
    have h1 : blockMajorantNorm w π π' (terminalFieldMaps R Q Q' b) ≤
        blockMajorantNorm w π π (terminalPropagatorMaps R Q Q' b) *
          blockMajorantNorm w π π' Q' :=
      (blockMajorantNorm_smul_le hbn _).trans (blockMajorantNorm_mul_le hw π π π' _ _)
    refine (NNReal.coe_le_coe.2 h1).trans ?_
    rw [NNReal.coe_mul]
    calc (blockMajorantNorm w π π (terminalPropagatorMaps R Q Q' b) : ℝ) *
          blockMajorantNorm w π π' Q' ≤ 2 * 𝒮 * (3 / 2) :=
          mul_le_mul hS hQ' (NNReal.coe_nonneg _) (by linarith)
      _ = 3 * 𝒮 := by ring
  rw [terminalCoarseMapsDeriv, terminalFieldMapsDeriv]
  generalize terminalFieldMaps R Q Q' b = H at hH ⊢
  generalize terminalFineMapsDeriv b Q Q' R₁ Q₁ Q'₁ = FB at hFB ⊢
  generalize terminalPropagatorMaps R Q Q' b = S at hS ⊢
  have hHrow : ∀ y', ∑ y'', blockMajorant π π' H y' y'' ≤ 3 * 𝒮 := fun y' ↦
    (sum_blockMajorant_le_blockMajorantNorm hw1 H y').trans hH
  have hScol : ∀ y', ∑ y, blockMajorant π π S y y' ≤ 2 * 𝒮 := fun y' ↦
    (sum_blockMajorant_le_blockMajorantNorm' hw1 S y').trans hS
  have hQcol : ∀ y', ∑ y, blockMajorant π' π Q y y' ≤ 3 / 2 := fun y' ↦
    (sum_blockMajorant_le_blockMajorantNorm' hw1 Q y').trans hQ
  -- the derivative of the field
  have hH₁ : ∑ y, ∑ y', blockMajorant π π' (-(S * FB * H) + (b : ℂ) • (S * Q'₁)) y y' ≤
      2 * 𝒮 * (146 * ε * #P) * (3 * 𝒮) + 2 * 𝒮 * (9 / 4 * ε * #P) := by
    refine (sum_sum_blockMajorant_add_le π π' _ _).trans (add_le_add ?_ ?_)
    · simp only [blockMajorant_neg]
      refine (sum_sum_blockMajorant_mul_le_right π π π' hHrow).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      refine (sum_sum_blockMajorant_mul_le_left π π π hScol).trans ?_
      exact mul_le_mul_of_nonneg_left hFB (by positivity)
    · refine (sum_sum_blockMajorant_smul_le π π' _ _).trans ((mul_le_of_le_one_left
        (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ blockMajorant_nonneg _ _ _ _ _) hbn).trans ?_)
      refine (sum_sum_blockMajorant_mul_le_left π π π' hScol).trans ?_
      exact mul_le_mul_of_nonneg_left hQ'₁ (by positivity)
  -- the derivative of the coarse operator
  simp only [blockMajorant_neg]
  refine (sum_sum_blockMajorant_smul_le π' π' _ _).trans ((mul_le_of_le_one_left
    (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ blockMajorant_nonneg _ _ _ _ _) hbn).trans ?_)
  refine (sum_sum_blockMajorant_add_le π' π' _ _).trans ?_
  have h1 := (sum_sum_blockMajorant_mul_le_right π' π π' (A := Q₁) hHrow).trans
    (mul_le_mul_of_nonneg_right hQ₁ (by positivity))
  have h2 := (sum_sum_blockMajorant_mul_le_left π' π π' hQcol
    (B := -(S * FB * H) + (b : ℂ) • (S * Q'₁))).trans
    (mul_le_mul_of_nonneg_left hH₁ (by norm_num))
  refine (add_le_add h1 h2).trans ?_
  have h := terminalEnlargedDerivativeConstant_le h𝒮
  have hε𝒮 : 0 ≤ ε * #P := mul_nonneg hε hP0
  nlinarith [mul_nonneg hε𝒮 (show (0 : ℝ) ≤ 𝒮 by linarith)]

/-! ### Along a segment -/

omit [DecidableEq κ] in
/-- **[TP1] (interacting-enlarged-inverse) along a segment**: if along the real segment of a curve
`s ↦ (R, Q, Q')` the derivative of the fine operator has `‖F_B‖_w ≤ 146 ε`, then
`‖F(T) - F(0)‖_w ≤ 146 ε` for `T ∈ [0, 1]` (`Matrix.blockMajorantNorm_sub_le_of_hasDerivAt_ofReal`);
hence if `‖S(0)‖_w ≤ 𝒮` and `146 ε 𝒮 ≤ 1/2`, `F(T)` is invertible with `‖S(T)‖_w ≤ 2 𝒮`. -/
theorem isUnit_det_and_blockMajorantNorm_terminalPropagatorMaps_le_of_segment
    (hw1 : ∀ y y', 1 ≤ w y y') (hwd : ∀ y, w y y ≤ 1) (hw : ∀ i j k, w i k ≤ w i j * w j k)
    {R : ℂ → Matrix ι ι ℂ} {Q : ℂ → Matrix κ ι ℂ} {Q' : ℂ → Matrix ι κ ℂ}
    {R₁ : ℝ → Matrix ι ι ℂ} {Q₁ : ℝ → Matrix κ ι ℂ} {Q'₁ : ℝ → Matrix ι κ ℂ} {b : ℝ}
    (hR : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt R (R₁ t) (t : ℂ))
    (hQ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Q (Q₁ t) (t : ℂ))
    (hQ' : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Q' (Q'₁ t) (t : ℂ))
    {ε : ℝ} (hε : 0 ≤ ε) {𝒮 : ℝ≥0}
    (hFB : ∀ t ∈ Set.Ico (0 : ℝ) 1, (blockMajorantNorm w π π
      (terminalFineMapsDeriv b (Q t) (Q' t) (R₁ t) (Q₁ t) (Q'₁ t)) : ℝ) ≤ 146 * ε)
    (hF : IsUnit (terminalFineMaps (R 0) (Q 0) (Q' 0) b).det)
    (hS : blockMajorantNorm w π π (terminalPropagatorMaps (R 0) (Q 0) (Q' 0) b) ≤ 𝒮)
    (hsmall : 146 * ε * 𝒮 ≤ 1 / 2) {T : ℝ} (hT : T ∈ Set.Icc (0 : ℝ) 1) :
    IsUnit (terminalFineMaps (R T) (Q T) (Q' T) b).det ∧
      blockMajorantNorm w π π (terminalPropagatorMaps (R T) (Q T) (Q' T) b) ≤ 2 * 𝒮 := by
  have hdiff := blockMajorantNorm_sub_le_of_hasDerivAt_ofReal (w := w) π π
    (G := fun s ↦ terminalFineMaps (R s) (Q s) (Q' s) b)
    (fun t ht ↦ hasDerivAt_terminalFineMaps (b := b) (hR t ht) (hQ t ht) (hQ' t ht))
    (by positivity) hFB hT
  refine isUnit_det_and_blockMajorantNorm_terminalPropagatorMaps_le π hw1 hwd hw hF hS ?_
  rw [← NNReal.coe_le_coe, NNReal.coe_mul]
  calc (blockMajorantNorm w π π (terminalFineMaps (R T) (Q T) (Q' T) b -
        terminalFineMaps (R 0) (Q 0) (Q' 0) b) : ℝ) * 𝒮 ≤ 146 * ε * 𝒮 :=
      mul_le_mul_of_nonneg_right hdiff (NNReal.coe_nonneg _)
    _ ≤ _ := by push_cast; exact hsmall

/-- **[TP1] (interacting-enlarged-derivative) along a segment, the norm**: if along the real
segment the fine operator stays invertible and the hypotheses of
`blockMajorantNorm_terminalCoarseMapsDeriv_le` hold, then
`‖D(T) - D(0)‖_w ≤ 1328 𝒮² ε = C_K' ε` for `T ∈ [0, 1]`. -/
theorem blockMajorantNorm_terminalCoarseMaps_sub_le_of_segment
    (hw : ∀ i j k, w i k ≤ w i j * w j k)
    {R : ℂ → Matrix ι ι ℂ} {Q : ℂ → Matrix κ ι ℂ} {Q' : ℂ → Matrix ι κ ℂ}
    {R₁ : ℝ → Matrix ι ι ℂ} {Q₁ : ℝ → Matrix κ ι ℂ} {Q'₁ : ℝ → Matrix ι κ ℂ} {b : ℝ}
    (hR : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt R (R₁ t) (t : ℂ))
    (hQ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Q (Q₁ t) (t : ℂ))
    (hQ' : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Q' (Q'₁ t) (t : ℂ))
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) {𝒮 ε : ℝ} (h𝒮 : 1 ≤ 𝒮) (hε : 0 ≤ ε)
    (hF : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsUnit (terminalFineMaps (R t) (Q t) (Q' t) b).det)
    (hS : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      (blockMajorantNorm w π π (terminalPropagatorMaps (R t) (Q t) (Q' t) b) : ℝ) ≤ 2 * 𝒮)
    (hFB : ∀ t ∈ Set.Ico (0 : ℝ) 1, (blockMajorantNorm w π π
      (terminalFineMapsDeriv b (Q t) (Q' t) (R₁ t) (Q₁ t) (Q'₁ t)) : ℝ) ≤ 146 * ε)
    (hQn : ∀ t ∈ Set.Ico (0 : ℝ) 1, (blockMajorantNorm w π' π (Q t) : ℝ) ≤ 3 / 2)
    (hQ'n : ∀ t ∈ Set.Ico (0 : ℝ) 1, (blockMajorantNorm w π π' (Q' t) : ℝ) ≤ 3 / 2)
    (hQ₁n : ∀ t ∈ Set.Ico (0 : ℝ) 1, (blockMajorantNorm w π' π (Q₁ t) : ℝ) ≤ 9 / 4 * ε)
    (hQ'₁n : ∀ t ∈ Set.Ico (0 : ℝ) 1, (blockMajorantNorm w π π' (Q'₁ t) : ℝ) ≤ 9 / 4 * ε)
    {T : ℝ} (hT : T ∈ Set.Icc (0 : ℝ) 1) :
    (blockMajorantNorm w π' π' (terminalCoarseMaps (R T) (Q T) (Q' T) b -
      terminalCoarseMaps (R 0) (Q 0) (Q' 0) b) : ℝ) ≤ 1328 * 𝒮 ^ 2 * ε :=
  blockMajorantNorm_sub_le_of_hasDerivAt_ofReal (w := w) π' π'
    (G := fun s ↦ terminalCoarseMaps (R s) (Q s) (Q' s) b)
    (fun t ht ↦ hasDerivAt_terminalCoarseMaps (b := b) (hR t ht) (hQ t ht) (hQ' t ht) (hF t ht))
    (by positivity) (fun t ht ↦ blockMajorantNorm_terminalCoarseMapsDeriv_le π π' hw hb0 hb1 h𝒮
      hε (hS t ht) (hFB t ht) (hQn t ht) (hQ'n t ht) (hQ₁n t ht) (hQ'₁n t ht)) hT

/-- **[TP1] (interacting-enlarged-derivative) along a segment, the total sum**: under the
hypotheses of `sum_sum_blockMajorant_terminalCoarseMapsDeriv_le` along the real segment,
`∑_{y, y'} |D(T) - D(0)|(y, y') ≤ 1328 𝒮² ε |P_B|` for `T ∈ [0, 1]`. -/
theorem sum_sum_blockMajorant_terminalCoarseMaps_sub_le_of_segment
    (hw1 : ∀ y y', 1 ≤ w y y') (hw : ∀ i j k, w i k ≤ w i j * w j k)
    {R : ℂ → Matrix ι ι ℂ} {Q : ℂ → Matrix κ ι ℂ} {Q' : ℂ → Matrix ι κ ℂ}
    {R₁ : ℝ → Matrix ι ι ℂ} {Q₁ : ℝ → Matrix κ ι ℂ} {Q'₁ : ℝ → Matrix ι κ ℂ} {b : ℝ}
    (hR : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt R (R₁ t) (t : ℂ))
    (hQ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Q (Q₁ t) (t : ℂ))
    (hQ' : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Q' (Q'₁ t) (t : ℂ))
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) {𝒮 ε : ℝ} (h𝒮 : 1 ≤ 𝒮) (hε : 0 ≤ ε) {P : Finset Y}
    (hF : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsUnit (terminalFineMaps (R t) (Q t) (Q' t) b).det)
    (hS : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      (blockMajorantNorm w π π (terminalPropagatorMaps (R t) (Q t) (Q' t) b) : ℝ) ≤ 2 * 𝒮)
    (hQn : ∀ t ∈ Set.Ico (0 : ℝ) 1, (blockMajorantNorm w π' π (Q t) : ℝ) ≤ 3 / 2)
    (hQ'n : ∀ t ∈ Set.Ico (0 : ℝ) 1, (blockMajorantNorm w π π' (Q' t) : ℝ) ≤ 3 / 2)
    (hFB : ∀ t ∈ Set.Ico (0 : ℝ) 1, ∑ z, ∑ z', blockMajorant π π
      (terminalFineMapsDeriv b (Q t) (Q' t) (R₁ t) (Q₁ t) (Q'₁ t)) z z' ≤ 146 * ε * #P)
    (hQ₁ : ∀ t ∈ Set.Ico (0 : ℝ) 1, ∑ y, ∑ z, blockMajorant π' π (Q₁ t) y z ≤ 9 / 4 * ε * #P)
    (hQ'₁ : ∀ t ∈ Set.Ico (0 : ℝ) 1, ∑ z, ∑ y, blockMajorant π π' (Q'₁ t) z y ≤
      9 / 4 * ε * #P) {T : ℝ} (hT : T ∈ Set.Icc (0 : ℝ) 1) :
    ∑ y, ∑ y', blockMajorant π' π' (terminalCoarseMaps (R T) (Q T) (Q' T) b -
      terminalCoarseMaps (R 0) (Q 0) (Q' 0) b) y y' ≤ 1328 * 𝒮 ^ 2 * ε * #P :=
  sum_sum_blockMajorant_sub_le_of_hasDerivAt_ofReal π' π'
    (G := fun s ↦ terminalCoarseMaps (R s) (Q s) (Q' s) b)
    (fun t ht ↦ hasDerivAt_terminalCoarseMaps (b := b) (hR t ht) (hQ t ht) (hQ' t ht) (hF t ht))
    (fun t ht ↦ sum_sum_blockMajorant_terminalCoarseMapsDeriv_le π π' hw1 hw hb0 hb1 h𝒮 hε
      (hS t ht) (hQn t ht) (hQ'n t ht) (hFB t ht) (hQ₁ t ht) (hQ'₁ t ht)) hT

end Enlarged

end ChamberDirac
