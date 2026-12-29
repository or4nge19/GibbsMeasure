/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.BlockSchurTest

/-!
# Perturbing inverses in the Hilbert block Schur norm

The weighted norm uses the Hilbert operator norm of each block and retains both
absolute sums. Small perturbations give an actual inverse and its difference bound.
No sum of scalar entry norms replaces a block norm.
-/

@[expose] public section

open scoped NNReal Matrix.Norms.L2Operator

namespace Matrix

variable {Y m 𝕜 : Type*} [Fintype Y] [DecidableEq Y] [Fintype m] [DecidableEq m]
  [RCLike 𝕜] {w : Y → Y → ℝ≥0} {p : m → Y}

/-- A block Schur contraction makes the perturbed identity invertible. -/
theorem isUnit_det_one_add_of_l2_blockSchurNorm_lt_one (hw : ∀ y y', 1 ≤ w y y')
    {X : Matrix m m 𝕜} (hX : blockSchurNorm w p p X < 1) : IsUnit (1 + X).det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.2 hdet
  let u : EuclideanSpace 𝕜 m := WithLp.toLp 2 v
  have hu : u ≠ 0 := fun h ↦ hv0 (by ext i; exact congrArg (fun z ↦ z i) h)
  have heq : X *ᵥ v = -v := by
    rw [add_mulVec, one_mulVec] at hv
    exact eq_neg_of_add_eq_zero_right hv
  have hequ : (EuclideanSpace.equiv m 𝕜).symm (X *ᵥ u) = -u := by
    ext i
    exact congrFun heq i
  have hle := l2_opNorm_mulVec X u
  rw [hequ, norm_neg] at hle
  have hX' : ‖X‖ < 1 := (l2_opNorm_le_blockSchurNorm hw p p X).trans_lt
    (show (blockSchurNorm w p p X : ℝ) < 1 by exact_mod_cast hX)
  nlinarith [norm_pos_iff.2 hu]

/-- The Neumann bound in the Hilbert block Schur norm, with both absolute sums. -/
theorem l2_blockSchurNorm_inv_one_add_le (hw1 : ∀ y y', 1 ≤ w y y')
    (hwd : ∀ y, w y y ≤ 1) (hw : ∀ i j k, w i k ≤ w i j * w j k)
    {X : Matrix m m 𝕜} (hX : blockSchurNorm w p p X < 1) :
    (blockSchurNorm w p p (1 + X)⁻¹ : ℝ) ≤
      (1 - (blockSchurNorm w p p X : ℝ))⁻¹ := by
  have hu := isUnit_det_one_add_of_l2_blockSchurNorm_lt_one hw1 hX
  have heq : (1 + X)⁻¹ = 1 - X * (1 + X)⁻¹ := by
    have h := mul_nonsing_inv (1 + X) hu
    rw [add_mul, one_mul] at h
    rw [eq_sub_iff_add_eq, h]
  have h1 : (blockSchurNorm w p p (1 + X)⁻¹ : ℝ) ≤
      1 + blockSchurNorm w p p X * blockSchurNorm w p p (1 + X)⁻¹ := by
    conv_lhs => rw [heq]
    exact (NNReal.coe_le_coe.2 (l2_blockSchurNorm_sub_le p p _ _)).trans
      (add_le_add (l2_blockSchurNorm_one_le hwd p)
        (NNReal.coe_le_coe.2 (l2_blockSchurNorm_mul_le hw p p p _ _)))
  have hX' : (blockSchurNorm w p p X : ℝ) < 1 := by exact_mod_cast hX
  conv_rhs => rw [← one_div]
  rw [le_div_iff₀ (sub_pos.2 hX')]
  nlinarith

/-- A small perturbation preserves invertibility and bounds its actual inverse in the
Hilbert block Schur norm. The bound is independent of the block dimensions. -/
theorem isUnit_det_add_and_l2_blockSchurNorm_inv_add_le
    (hw1 : ∀ y y', 1 ≤ w y y') (hwd : ∀ y, w y y ≤ 1)
    (hw : ∀ i j k, w i k ≤ w i j * w j k) {F V : Matrix m m 𝕜}
    (hF : IsUnit F.det) (hV : blockSchurNorm w p p V * blockSchurNorm w p p F⁻¹ ≤ 1 / 2) :
    IsUnit (F + V).det ∧ blockSchurNorm w p p (F + V)⁻¹ ≤ 2 * blockSchurNorm w p p F⁻¹ := by
  let X := F⁻¹ * V
  have hFV : F + V = F * (1 + X) := by
    rw [mul_add, mul_one, ← mul_assoc, mul_nonsing_inv F hF, one_mul]
  have hXn : blockSchurNorm w p p X ≤ 1 / 2 :=
    (l2_blockSchurNorm_mul_le hw p p p _ _).trans (by rw [mul_comm]; exact hV)
  have hX1 : blockSchurNorm w p p X < 1 := hXn.trans_lt (by norm_num)
  have hu := isUnit_det_one_add_of_l2_blockSchurNorm_lt_one hw1 hX1
  have hdet : IsUnit (F + V).det := by rw [hFV, det_mul]; exact hF.mul hu
  refine ⟨hdet, ?_⟩
  have hinv : (F + V)⁻¹ = (1 + X)⁻¹ * F⁻¹ := by rw [hFV, mul_inv_rev]
  have h2 := l2_blockSchurNorm_inv_one_add_le hw1 hwd hw hX1
  have hXn' : (blockSchurNorm w p p X : ℝ) ≤ 1 / 2 := by exact_mod_cast hXn
  have h2' : (blockSchurNorm w p p (1 + X)⁻¹ : ℝ) ≤ 2 := by
    refine h2.trans ?_
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  rw [hinv]
  exact (l2_blockSchurNorm_mul_le hw p p p _ _).trans
    (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.1 h2') zero_le)

/-- The inverse difference in the Hilbert block Schur norm. No invertibility of the
perturbed matrix is assumed: it follows from the same smallness condition. -/
theorem l2_blockSchurNorm_inv_add_sub_inv_le
    (hw1 : ∀ y y', 1 ≤ w y y') (hwd : ∀ y, w y y ≤ 1)
    (hw : ∀ i j k, w i k ≤ w i j * w j k) {F V : Matrix m m 𝕜}
    (hF : IsUnit F.det) (hV : blockSchurNorm w p p V * blockSchurNorm w p p F⁻¹ ≤ 1 / 2) :
    blockSchurNorm w p p ((F + V)⁻¹ - F⁻¹) ≤
      2 * blockSchurNorm w p p F⁻¹ ^ 2 * blockSchurNorm w p p V := by
  obtain ⟨hFV, hN⟩ := isUnit_det_add_and_l2_blockSchurNorm_inv_add_le hw1 hwd hw hF hV
  have heq : (F + V)⁻¹ - F⁻¹ = -((F + V)⁻¹ * V * F⁻¹) := by
    have h := inv_sub_inv (A := F + V) (B := F)
      (iff_of_true ((isUnit_iff_isUnit_det _).2 hFV) ((isUnit_iff_isUnit_det _).2 hF))
    rw [show F - (F + V) = -V by abel, mul_neg, neg_mul] at h
    exact h
  rw [heq, l2_blockSchurNorm_neg]
  calc
    _ ≤ blockSchurNorm w p p ((F + V)⁻¹ * V) * blockSchurNorm w p p F⁻¹ :=
      l2_blockSchurNorm_mul_le hw p p p _ _
    _ ≤ (2 * blockSchurNorm w p p F⁻¹ * blockSchurNorm w p p V) *
        blockSchurNorm w p p F⁻¹ :=
      mul_le_mul_of_nonneg_right
        ((l2_blockSchurNorm_mul_le hw p p p _ _).trans
          (mul_le_mul_of_nonneg_right hN zero_le)) zero_le
    _ = _ := by ring

/-- The three differences of a product with independent left and right read maps.
The right factor uses the transposed weight; no symmetry or common scale orientation
is imposed on the two reads. -/
theorem l2_blockSchurNorm_mul_mul_conjTranspose_sub_le
    {l n : Type*} [Fintype l] [Fintype n] [DecidableEq n]
    {wA wJ wB wAJ : Y → Y → ℝ≥0}
    (hAJ : ∀ i j k, wAJ i k ≤ wA i j * wJ j k)
    (hAB : ∀ i j k, w i k ≤ wAJ i j * wB j k)
    (pA : l → Y) (pJ : m → Y) (pB : n → Y)
    (A A₀ : Matrix l m 𝕜) (J J₀ : Matrix m m 𝕜) (B B₀ : Matrix n m 𝕜) :
    blockSchurNorm w pA pB (A * J * Bᴴ - A₀ * J₀ * B₀ᴴ) ≤
      blockSchurNorm wA pA pJ (A - A₀) * blockSchurNorm wJ pJ pJ J *
        blockSchurNorm (fun i j ↦ wB j i) pB pJ B +
      blockSchurNorm wA pA pJ A₀ * blockSchurNorm wJ pJ pJ (J - J₀) *
        blockSchurNorm (fun i j ↦ wB j i) pB pJ B +
      blockSchurNorm wA pA pJ A₀ * blockSchurNorm wJ pJ pJ J₀ *
        blockSchurNorm (fun i j ↦ wB j i) pB pJ (B - B₀) := by
  classical
  have hprod (T : Matrix l m 𝕜) (K : Matrix m m 𝕜) (V : Matrix n m 𝕜) :
      blockSchurNorm w pA pB (T * K * Vᴴ) ≤
        blockSchurNorm wA pA pJ T * blockSchurNorm wJ pJ pJ K *
          blockSchurNorm (fun i j ↦ wB j i) pB pJ V := by
    refine (l2_blockSchurNorm_mul_le hAB pA pJ pB _ _).trans ?_
    rw [l2_blockSchurNorm_conjTranspose]
    exact mul_le_mul_of_nonneg_right (l2_blockSchurNorm_mul_le hAJ pA pJ pJ _ _) zero_le
  have heq : A * J * Bᴴ - A₀ * J₀ * B₀ᴴ =
      (A - A₀) * J * Bᴴ + A₀ * (J - J₀) * Bᴴ + A₀ * J₀ * (B - B₀)ᴴ := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, conjTranspose_sub]
    abel
  rw [heq]
  exact (l2_blockSchurNorm_add_le pA pB _ _).trans
    (add_le_add ((l2_blockSchurNorm_add_le pA pB _ _).trans
      (add_le_add (hprod _ _ _) (hprod _ _ _))) (hprod _ _ _))

/-- Changing the columns changes both factors of their Gram matrix. The bound uses
Hilbert block norms, so it has no factor for the dimension of a colour block. -/
theorem l2_blockSchurNorm_conjTranspose_mul_sub_le
    {l : Type*} [Fintype l] (hw : ∀ i j k, w i k ≤ w i j * w j k)
    (hsymm : ∀ i j, w i j = w j i) (pF : l → Y) (pC : m → Y)
    (F F₀ : Matrix l m 𝕜) :
    blockSchurNorm w pC pC (Fᴴ * F - F₀ᴴ * F₀) ≤
      (blockSchurNorm w pF pC F + blockSchurNorm w pF pC F₀) *
        blockSchurNorm w pF pC (F - F₀) := by
  classical
  have hT (T : Matrix l m 𝕜) :
      blockSchurNorm w pC pF Tᴴ = blockSchurNorm w pF pC T := by
    have h := l2_blockSchurNorm_conjTranspose (w := w) pF pC T
    rwa [show (fun i j ↦ w j i) = w from funext fun i ↦ funext fun j ↦ hsymm j i] at h
  have heq : Fᴴ * F - F₀ᴴ * F₀ = (F - F₀)ᴴ * F + F₀ᴴ * (F - F₀) := by
    simp only [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [heq]
  calc
    _ ≤ blockSchurNorm w pC pC ((F - F₀)ᴴ * F) +
        blockSchurNorm w pC pC (F₀ᴴ * (F - F₀)) := l2_blockSchurNorm_add_le pC pC _ _
    _ ≤ blockSchurNorm w pF pC (F - F₀) * blockSchurNorm w pF pC F +
        blockSchurNorm w pF pC F₀ * blockSchurNorm w pF pC (F - F₀) := by
      exact add_le_add ((l2_blockSchurNorm_mul_le hw pC pF pC _ _).trans_eq
        (by rw [hT])) ((l2_blockSchurNorm_mul_le hw pC pF pC _ _).trans_eq (by rw [hT]))
    _ = _ := by ring

/-- Stability of the actual inverse Gram under a small change of its columns.
Invertibility of the changed Gram follows from the column comparison; no changed
inverse or changed spectral-gap premise is required. Both absolute sums are retained. -/
theorem isUnit_det_gram_and_l2_blockSchurNorm_inv_gram_sub_le
    {l : Type*} [Fintype l] (hw1 : ∀ i j, 1 ≤ w i j) (hwd : ∀ i, w i i ≤ 1)
    (hw : ∀ i j k, w i k ≤ w i j * w j k) (hsymm : ∀ i j, w i j = w j i)
    (pF : l → Y) (pC : m → Y) {F F₀ : Matrix l m 𝕜}
    (hF₀ : IsUnit (F₀ᴴ * F₀).det)
    (hsmall : (blockSchurNorm w pF pC F + blockSchurNorm w pF pC F₀) *
      blockSchurNorm w pF pC (F - F₀) * blockSchurNorm w pC pC (F₀ᴴ * F₀)⁻¹ ≤ 1 / 2) :
    IsUnit (Fᴴ * F).det ∧
      blockSchurNorm w pC pC (Fᴴ * F)⁻¹ ≤ 2 * blockSchurNorm w pC pC (F₀ᴴ * F₀)⁻¹ ∧
      blockSchurNorm w pC pC ((Fᴴ * F)⁻¹ - (F₀ᴴ * F₀)⁻¹) ≤
        2 * blockSchurNorm w pC pC (F₀ᴴ * F₀)⁻¹ ^ 2 *
          (blockSchurNorm w pF pC F + blockSchurNorm w pF pC F₀) *
            blockSchurNorm w pF pC (F - F₀) := by
  have hV := l2_blockSchurNorm_conjTranspose_mul_sub_le hw hsymm pF pC F F₀
  have hsmall' : blockSchurNorm w pC pC (Fᴴ * F - F₀ᴴ * F₀) *
      blockSchurNorm w pC pC (F₀ᴴ * F₀)⁻¹ ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right hV zero_le).trans hsmall
  have heq : F₀ᴴ * F₀ + (Fᴴ * F - F₀ᴴ * F₀) = Fᴴ * F := by abel
  obtain ⟨hunit, hinv⟩ := isUnit_det_add_and_l2_blockSchurNorm_inv_add_le
    hw1 hwd hw hF₀ hsmall'
  have hdiff := l2_blockSchurNorm_inv_add_sub_inv_le hw1 hwd hw hF₀ hsmall'
  rw [heq] at hunit hinv hdiff
  refine ⟨hunit, hinv, hdiff.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left hV zero_le).trans_eq (by ring)

end Matrix
