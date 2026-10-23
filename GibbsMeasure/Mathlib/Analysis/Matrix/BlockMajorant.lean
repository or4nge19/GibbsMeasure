/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.NNReal.Basic

/-!
# Block majorants of matrices

For a matrix `A : Matrix m n R` whose row and column indices are grouped into blocks by maps
`p : m → Y`, `q : n → Y`, the **block majorant** is the matrix of the `∞ → ∞` operator norms of
its blocks,

  `|A|(y, y') = max_{p a = y} ∑_{q b = y'} ‖A a b‖`

(`Matrix.blockMajorant`): the localized operator norm `sup_{‖v‖_∞ ≤ 1} ‖1_y A 1_{y'} v‖_∞` of
[TP1, §6] (interacting-operator-majorants) with the maximum-modulus norm on the components. It is
submultiplicative after summing over the intermediate blocks,
`|A B|(y, y'') ≤ ∑_{y'} |A|(y, y') |B|(y', y'')` (`Matrix.blockMajorant_mul_le`), subadditive
(`Matrix.blockMajorant_add_le`), and homogeneous (`Matrix.blockMajorant_smul_le`). A bound on the
weighted row sums `∑_b w a b ‖A a b‖ ≤ K` with `w ≥ W(y, y')` across the blocks `y, y'` gives
`|A|(y, y') ≤ K / W(y, y')` (`Matrix.blockMajorant_le_of_sum_mul_le`): the exponentially
weighted row norms of [FBM1] become pointwise block decay.

Searched (pin `d13f23b7`): `Matrix.linfty_opNorm` is the row-sum norm of the whole matrix; there
is no blockwise version.

## References

* [TP1] *Terminal measure and pressure*, §6, (interacting-operator-majorants).
-/

@[expose] public section

open Finset
open scoped NNReal

namespace Matrix

variable {Y l m n R : Type*} [Fintype l] [Fintype m] [Fintype n] [DecidableEq Y]

section Def

variable [SeminormedAddCommGroup R]

/-- **The block majorant** `|A|(y, y') = max_{p a = y} ∑_{q b = y'} ‖A a b‖` of a matrix whose
rows and columns are grouped into blocks by `p` and `q`. -/
noncomputable def blockMajorant (p : m → Y) (q : n → Y) (A : Matrix m n R) (y y' : Y) : ℝ :=
  (((univ.filter fun a ↦ p a = y).sup fun a ↦
    ∑ b ∈ univ.filter (fun b ↦ q b = y'), ‖A a b‖₊ : ℝ≥0) : ℝ)

theorem blockMajorant_nonneg (p : m → Y) (q : n → Y) (A : Matrix m n R) (y y' : Y) :
    0 ≤ blockMajorant p q A y y' :=
  NNReal.coe_nonneg _

/-- A row sum over a block is at most the block majorant. -/
theorem sum_norm_le_blockMajorant (p : m → Y) (q : n → Y) (A : Matrix m n R) {a : m} {y : Y}
    (ha : p a = y) (y' : Y) :
    ∑ b ∈ univ.filter (fun b ↦ q b = y'), ‖A a b‖ ≤ blockMajorant p q A y y' := by
  have h := le_sup (f := fun a ↦ ∑ b ∈ univ.filter (fun b ↦ q b = y'), ‖A a b‖₊)
    (s := univ.filter fun a ↦ p a = y) (mem_filter.2 ⟨mem_univ a, ha⟩)
  have h' := NNReal.coe_le_coe.2 h
  push_cast at h'
  exact h'

/-- **The block majorant is at most `c`** if every row sum over the block is. -/
theorem blockMajorant_le {p : m → Y} {q : n → Y} {A : Matrix m n R} {y y' : Y} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ a, p a = y → ∑ b ∈ univ.filter (fun b ↦ q b = y'), ‖A a b‖ ≤ c) :
    blockMajorant p q A y y' ≤ c := by
  rw [blockMajorant, ← Real.coe_toNNReal c hc, NNReal.coe_le_coe]
  refine Finset.sup_le fun a ha ↦ ?_
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal c hc]
  push_cast
  exact h a (mem_filter.1 ha).2

/-- **Weighted row sums give block decay**: if `∑_b w a b ‖A a b‖ ≤ K` for every row, `w ≥ 0`,
and the weight is at least `W > 0` between the blocks `y` and `y'`, then
`|A|(y, y') ≤ K / W`. -/
theorem blockMajorant_le_of_sum_mul_le {p : m → Y} {q : n → Y} {A : Matrix m n R}
    {w : m → n → ℝ} {K W : ℝ} {y y' : Y} (hW : 0 < W) (hK0 : 0 ≤ K) (hw0 : ∀ a b, 0 ≤ w a b)
    (hw : ∀ a b, p a = y → q b = y' → W ≤ w a b) (hK : ∀ a, ∑ b, w a b * ‖A a b‖ ≤ K) :
    blockMajorant p q A y y' ≤ K / W := by
  refine blockMajorant_le (div_nonneg hK0 hW.le) fun a ha ↦ ?_
  rw [le_div_iff₀ hW, sum_mul]
  calc ∑ b ∈ univ.filter (fun b ↦ q b = y'), ‖A a b‖ * W
      ≤ ∑ b ∈ univ.filter (fun b ↦ q b = y'), w a b * ‖A a b‖ :=
        sum_le_sum fun b hb ↦ by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (hw a b ha (mem_filter.1 hb).2) (norm_nonneg _)
    _ ≤ ∑ b, w a b * ‖A a b‖ :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun b _ _ ↦
          mul_nonneg (hw0 a b) (norm_nonneg _)
    _ ≤ K := hK a

/-- **The block majorant is subadditive.** -/
theorem blockMajorant_add_le (p : m → Y) (q : n → Y) (A B : Matrix m n R) (y y' : Y) :
    blockMajorant p q (A + B) y y' ≤ blockMajorant p q A y y' + blockMajorant p q B y y' :=
  blockMajorant_le (add_nonneg (blockMajorant_nonneg _ _ _ _ _)
    (blockMajorant_nonneg _ _ _ _ _)) fun a ha ↦
    (sum_le_sum fun b _ ↦ norm_add_le (A a b) (B a b)).trans (by
      rw [sum_add_distrib]
      exact add_le_add (sum_norm_le_blockMajorant p q A ha y')
        (sum_norm_le_blockMajorant p q B ha y'))

theorem blockMajorant_neg (p : m → Y) (q : n → Y) (A : Matrix m n R) (y y' : Y) :
    blockMajorant p q (-A) y y' = blockMajorant p q A y y' := by
  simp [blockMajorant]

theorem blockMajorant_sub_le (p : m → Y) (q : n → Y) (A B : Matrix m n R) (y y' : Y) :
    blockMajorant p q (A - B) y y' ≤ blockMajorant p q A y y' + blockMajorant p q B y y' := by
  rw [sub_eq_add_neg]
  exact (blockMajorant_add_le p q A (-B) y y').trans (by rw [blockMajorant_neg])

end Def

section Ring

variable [NormedRing R]

/-- **The block majorant is submultiplicative**:
`|A B|(y, y'') ≤ ∑_{y'} |A|(y, y') |B|(y', y'')`. -/
theorem blockMajorant_mul_le (p : l → Y) (q : m → Y) (r : n → Y) [Fintype Y]
    (A : Matrix l m R) (B : Matrix m n R) (y y'' : Y) :
    blockMajorant p r (A * B) y y'' ≤
      ∑ y', blockMajorant p q A y y' * blockMajorant q r B y' y'' := by
  refine blockMajorant_le (sum_nonneg fun y' _ ↦ mul_nonneg (blockMajorant_nonneg _ _ _ _ _)
    (blockMajorant_nonneg _ _ _ _ _)) fun a ha ↦ ?_
  calc ∑ c ∈ univ.filter (fun c ↦ r c = y''), ‖(A * B) a c‖
      ≤ ∑ c ∈ univ.filter (fun c ↦ r c = y''), ∑ b, ‖A a b‖ * ‖B b c‖ :=
        sum_le_sum fun c _ ↦ by
          rw [mul_apply]
          exact (norm_sum_le _ _).trans (sum_le_sum fun b _ ↦ norm_mul_le _ _)
    _ = ∑ b, ‖A a b‖ * ∑ c ∈ univ.filter (fun c ↦ r c = y''), ‖B b c‖ := by
        rw [sum_comm]
        exact sum_congr rfl fun b _ ↦ by rw [mul_sum]
    _ = ∑ y', ∑ b ∈ univ.filter (fun b ↦ q b = y'),
          ‖A a b‖ * ∑ c ∈ univ.filter (fun c ↦ r c = y''), ‖B b c‖ :=
        (sum_fiberwise_of_maps_to (fun b _ ↦ mem_univ (q b)) _).symm
    _ ≤ ∑ y', ∑ b ∈ univ.filter (fun b ↦ q b = y'), ‖A a b‖ * blockMajorant q r B y' y'' :=
        sum_le_sum fun y' _ ↦ sum_le_sum fun b hb ↦ mul_le_mul_of_nonneg_left
          (sum_norm_le_blockMajorant q r B (mem_filter.1 hb).2 y'') (norm_nonneg _)
    _ = ∑ y', (∑ b ∈ univ.filter (fun b ↦ q b = y'), ‖A a b‖) * blockMajorant q r B y' y'' :=
        sum_congr rfl fun y' _ ↦ by rw [sum_mul]
    _ ≤ ∑ y', blockMajorant p q A y y' * blockMajorant q r B y' y'' :=
        sum_le_sum fun y' _ ↦ mul_le_mul_of_nonneg_right
          (sum_norm_le_blockMajorant p q A ha y') (blockMajorant_nonneg _ _ _ _ _)

/-- **The block majorant is homogeneous.** -/
theorem blockMajorant_smul_le [NormOneClass R] (p : m → Y) (q : n → Y) (c : R)
    (A : Matrix m n R) (y y' : Y) :
    blockMajorant p q (c • A) y y' ≤ ‖c‖ * blockMajorant p q A y y' :=
  blockMajorant_le (mul_nonneg (norm_nonneg _) (blockMajorant_nonneg _ _ _ _ _)) fun a ha ↦
    (sum_le_sum fun b _ ↦ (show ‖(c • A) a b‖ ≤ ‖c‖ * ‖A a b‖ from by
      rw [smul_apply, smul_eq_mul]; exact norm_mul_le _ _)).trans (by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_norm_le_blockMajorant p q A ha y') (norm_nonneg _))

end Ring

end Matrix
