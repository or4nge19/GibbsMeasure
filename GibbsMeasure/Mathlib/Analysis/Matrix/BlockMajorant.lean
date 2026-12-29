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
public import GibbsMeasure.Mathlib.Analysis.Matrix.WeightedNorm

/-!
# Block norms and block majorants of matrices

**Block norms.** For a matrix `A : Matrix m n R` whose row and column indices are grouped into
blocks by maps `p : m → Y`, `q : n → Y`, the block `1_y A 1_{y'}` (`Matrix.blockIndicator`) keeps
the entries in the rows of block `y` and the columns of block `y'`. For a norm on the block space
`Matrix m n R`, the **block norm** is `|A|(y, y') = ‖1_y A 1_{y'}‖` (`Matrix.blockNorm`), and the
**block Schur norm** `𝒩_w(A)` is the weighted Schur norm of the matrix of block norms
(`Matrix.blockSchurNorm`). For any subadditive and submultiplicative norm,
`|A B|(y, y'') ≤ ∑_{y'} |A|(y, y') |B|(y', y'')` (**the block Schur product rule**,
`Matrix.blockNorm_mul_le`, from the block decomposition `Matrix.blockIndicator_mul`) and
`𝒩_w(A B) ≤ 𝒩_w(A) 𝒩_w(B)` (`Matrix.blockSchurNorm_mul_le`); for a norm invariant under the
adjoint, `|Aᴴ|(y', y) = |A|(y, y')` and `𝒩_{wᵀ}(Aᴴ) = 𝒩_w(A)` (**the block adjoint rule**,
`Matrix.blockNorm_conjTranspose`, `Matrix.blockSchurNorm_conjTranspose`). The norm hypotheses are
stated for the matrix operations, so that both instances below apply. The `ℓ²` operator norm is
the instance of rs17 (25.3) (`Mathlib/Analysis/Matrix/BlockSchurTest.lean`, with the block Schur
test bounding the `ℓ²` operator norm).

**The block majorant** is the instance for the `ℓ^∞ → ℓ^∞` operator norm
(`Matrix.blockMajorant_eq_blockNorm`), the matrix of the `∞ → ∞` operator norms of the blocks,

  `|A|(y, y') = max_{p a = y} ∑_{q b = y'} ‖A a b‖`

(`Matrix.blockMajorant`): the localized operator norm `sup_{‖v‖_∞ ≤ 1} ‖1_y A 1_{y'} v‖_∞` of
[TP1, §6] (interacting-operator-majorants) with the maximum-modulus norm on the components. It is
submultiplicative after summing over the intermediate blocks,
`|A B|(y, y'') ≤ ∑_{y'} |A|(y, y') |B|(y', y'')` (`Matrix.blockMajorant_mul_le`), subadditive
(`Matrix.blockMajorant_add_le`), and homogeneous (`Matrix.blockMajorant_smul_le`). A bound on the
weighted row sums `∑_b w a b ‖A a b‖ ≤ K` with `w ≥ W(y, y')` across the blocks `y, y'` gives
`|A|(y, y') ≤ K / W(y, y')` (`Matrix.blockMajorant_le_of_sum_mul_le`): the exponentially
weighted row norms of [FBM1] become pointwise block decay,
`|A|(y, y') ≤ K e^{α D} e^{-α ℓ d_Y(y, y')}` when `ℓ d_Y(p a, q b) ≤ d(a, b) + D`
(`Matrix.blockMajorant_le_of_weightedRowNorm_expWeight_le`).

**Chain kernels.** A kernel with `0 ≤ O(y, y') ≤ K ∑_{z ∈ P} e^{-γ d(y, z)} e^{-γ d(z, y')}`, for
a symmetric `d ≥ 0` with the triangle inequality and `∑_{y'} e^{-(γ/2) d(y, y')} ≤ κ`, has Schur
norm weighted by `e^{(γ/2) d}` at most `K κ²` (`Matrix.weightedSchurNorm_expWeight_le_of_le_chain`,
from the row sums `Matrix.sum_mul_exp_le_of_le_chain`) and total sum at most `K κ² |P|`
(`Matrix.sum_sum_le_of_le_chain`).

**The block majorant norm.** `‖A‖_w` (`Matrix.blockMajorantNorm`) is the weighted Schur norm
of the block majorant, [TP1]'s `‖·‖_γ` for `w = e^{γ d}`, i.e. the block Schur norm for the
`ℓ^∞` operator norm (`Matrix.blockMajorantNorm_eq_blockSchurNorm`). It is subadditive and
submultiplicative for submultiplicative weights (`Matrix.blockMajorantNorm_add_le`,
`Matrix.blockMajorantNorm_mul_le`), dominates the row sums for weights at least one
(`Matrix.sum_norm_le_blockMajorantNorm`), and gives the Neumann bounds: `1 + X` is invertible for
`‖X‖_w < 1` with `‖(1 + X)⁻¹‖_w ≤ (1 - ‖X‖_w)⁻¹`, and `‖V‖_w ‖F⁻¹‖_w ≤ 1/2` gives
`‖(F + V)⁻¹‖_w ≤ 2 ‖F⁻¹‖_w` (`Matrix.isUnit_det_one_add_of_blockMajorantNorm_lt_one`,
`Matrix.blockMajorantNorm_inv_one_add_le`,
`Matrix.isUnit_det_add_and_blockMajorantNorm_inv_add_le`).
Pointwise exponential decay with summable tails bounds this norm at any smaller rate
(`Matrix.blockMajorantNorm_expWeight_le_of_le`). For singleton blocks it is
`Matrix.weightedSchurNorm` (`Matrix.blockMajorantNorm_id`).

**Not `Matrix.IsKernelBounded`** (one line): that two-sided norm keeps the entries, normalizes the
two lines by different scales and uses the measured product `S * diagonal μ * T`
(`GibbsMeasure.Mathlib.Analysis.Matrix.MeasuredKernel`); this one takes the `ℓ^∞ → ℓ^∞` norm of
each block, one weight and the plain product.

**Implementation notes.** `Matrix.blockMajorant` and `Matrix.blockMajorantNorm` keep their closed
formulas as definitions and are identified with the `ℓ^∞` instances by the theorems above; their
`ℓ^∞` rules (`Matrix.blockMajorant_add_le`, `Matrix.blockMajorant_mul_le`,
`Matrix.blockMajorantNorm_mul_le`, …) are instances of the block-norm rules. Unfolding to the
operator norm instead would let elaboration of their consumers evaluate the norm of a concrete
index type.

Searched (pin `d13f23b7`): `Matrix.linfty_opNorm` is the row-sum norm of the whole matrix and
`Matrix.l2_opNorm` the `ℓ²` operator norm; `Matrix.toBlock` takes a block on subtypes. There is no
blockwise norm.

## References

* [TP1] *Terminal measure and pressure*, §6, (interacting-operator-majorants).
* rs17 `solution-r7.md`, §25.2, (25.3).
-/

@[expose] public section

open Finset
open scoped NNReal

namespace Matrix

variable {Y l m n R : Type*} [Fintype l] [Fintype m] [Fintype n] [DecidableEq Y]

/-! ### Block norms -/

section BlockNorm

omit [Fintype m] [Fintype n] in
/-- **The block `(y, y')` of a matrix** whose rows and columns are grouped into blocks by `p` and
`q`: the localized operator `1_y A 1_{y'}`, with the entries of `A` in the rows of block `y` and
the columns of block `y'`, and zero elsewhere. -/
def blockIndicator [Zero R] (p : m → Y) (q : n → Y) (A : Matrix m n R) (y y' : Y) :
    Matrix m n R :=
  of fun a b ↦ if p a = y ∧ q b = y' then A a b else 0

omit [Fintype m] [Fintype n] in
theorem blockIndicator_apply [Zero R] (p : m → Y) (q : n → Y) (A : Matrix m n R) (y y' : Y)
    (a : m) (b : n) :
    blockIndicator p q A y y' a b = if p a = y ∧ q b = y' then A a b else 0 :=
  rfl

omit [Fintype m] [Fintype n] in
theorem blockIndicator_add [AddZeroClass R] (p : m → Y) (q : n → Y) (A B : Matrix m n R)
    (y y' : Y) : blockIndicator p q (A + B) y y' =
      blockIndicator p q A y y' + blockIndicator p q B y y' := by
  ext a b
  simp only [blockIndicator_apply, Matrix.add_apply]
  split_ifs <;> simp

omit [Fintype m] [Fintype n] in
theorem blockIndicator_neg [NegZeroClass R] (p : m → Y) (q : n → Y) (A : Matrix m n R)
    (y y' : Y) : blockIndicator p q (-A) y y' = -blockIndicator p q A y y' := by
  ext a b
  simp only [blockIndicator_apply, Matrix.neg_apply]
  split_ifs <;> simp

omit [Fintype m] [Fintype n] in
theorem blockIndicator_smul {𝕜 : Type*} [Zero R] [SMulZeroClass 𝕜 R] (p : m → Y) (q : n → Y)
    (c : 𝕜) (A : Matrix m n R) (y y' : Y) :
    blockIndicator p q (c • A) y y' = c • blockIndicator p q A y y' := by
  ext a b
  simp only [blockIndicator_apply, Matrix.smul_apply]
  split_ifs <;> simp

omit [Fintype m] [Fintype n] in
/-- **The adjoint of a block is the transposed block of the adjoint.** -/
theorem blockIndicator_conjTranspose [AddMonoid R] [StarAddMonoid R] (p : m → Y) (q : n → Y)
    (A : Matrix m n R) (y y' : Y) :
    (blockIndicator p q A y y')ᴴ = blockIndicator q p Aᴴ y' y := by
  ext b a
  rw [conjTranspose_apply, blockIndicator_apply, blockIndicator_apply, conjTranspose_apply]
  by_cases h : p a = y ∧ q b = y'
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right fun h' ↦ h h'.symm, star_zero]

omit [Fintype l] [Fintype n] in
/-- **The block decomposition of a product**: `1_y A B 1_{y''} = ∑_{y'} (1_y A 1_{y'})
(1_{y'} B 1_{y''})`. -/
theorem blockIndicator_mul [NonUnitalNonAssocSemiring R] [Fintype Y] (p : l → Y) (q : m → Y)
    (r : n → Y) (A : Matrix l m R) (B : Matrix m n R) (y y'' : Y) :
    blockIndicator p r (A * B) y y'' =
      ∑ y', blockIndicator p q A y y' * blockIndicator q r B y' y'' := by
  ext a c
  simp only [blockIndicator_apply, Matrix.mul_apply, Matrix.sum_apply]
  rw [Finset.sum_comm]
  by_cases ha : p a = y <;> by_cases hc : r c = y'' <;> simp [ha, hc]

omit [Fintype n] in
theorem blockIndicator_diagonal_mul [NonUnitalNonAssocSemiring R] [DecidableEq m] (p : m → Y)
    (q : n → Y) (u : m → R) (A : Matrix m n R) (y y' : Y) :
    blockIndicator p q (diagonal u * A) y y' = diagonal u * blockIndicator p q A y y' := by
  ext a b
  simp only [blockIndicator_apply, diagonal_mul]
  split_ifs <;> simp

omit [Fintype m] in
theorem blockIndicator_mul_diagonal [NonUnitalNonAssocSemiring R] [DecidableEq n] (p : m → Y)
    (q : n → Y) (A : Matrix m n R) (u : n → R) (y y' : Y) :
    blockIndicator p q (A * diagonal u) y y' = blockIndicator p q A y y' * diagonal u := by
  ext a b
  simp only [blockIndicator_apply, mul_diagonal]
  split_ifs <;> simp

omit [Fintype m] [Fintype n] in
/-- **The rows of a block decompose the product**: on the rows of block `y`,
`(A v)_a = ∑_{y'} (1_y A 1_{y'} v)_a`. -/
theorem mulVec_apply_eq_sum_blockIndicator_mulVec [Fintype n] [Fintype Y]
    [NonUnitalNonAssocSemiring R] (p : m → Y) (q : n → Y) (A : Matrix m n R) (v : n → R)
    {a : m} {y : Y} (ha : p a = y) :
    (A *ᵥ v) a = ∑ y', (blockIndicator p q A y y' *ᵥ v) a := by
  simp only [mulVec, dotProduct, blockIndicator_apply, ha, true_and, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun b _ ↦ by rw [sum_ite_eq univ (q b), ite_eq_left (mem_univ _)]

omit [Fintype m] [Fintype n] in
/-- **A block vanishes off its rows.** -/
theorem blockIndicator_mulVec_apply_of_ne [Fintype n] [NonUnitalNonAssocSemiring R]
    (p : m → Y) (q : n → Y) (A : Matrix m n R) (v : n → R) {a : m} {y y' : Y} (ha : p a ≠ y) :
    (blockIndicator p q A y y' *ᵥ v) a = 0 := by
  simp [mulVec, dotProduct, blockIndicator_apply, ha]

omit [Fintype m] in
/-- **A block reads only its columns**: `1_y A 1_{y'} v = 1_y A 1_{y'} (1_{y'} v)`. -/
theorem blockIndicator_mulVec_eq [NonUnitalNonAssocSemiring R] (p : m → Y)
    (q : n → Y) (A : Matrix m n R) (v : n → R) (y y' : Y) :
    blockIndicator p q A y y' *ᵥ v =
      blockIndicator p q A y y' *ᵥ fun b ↦ if q b = y' then v b else 0 := by
  ext a
  simp only [mulVec, dotProduct, blockIndicator_apply]
  exact sum_congr rfl fun b _ ↦ by split_ifs with h1 h2 <;> simp_all

omit [Fintype m] [Fintype n] in
/-- **The block norm** `‖1_y A 1_{y'}‖` (`Matrix.blockIndicator`) of a matrix whose rows and
columns are grouped into blocks by `p` and `q`, for a norm on the block space `Matrix m n R`: the
localized operator norm of [TP1, §6]. For the `ℓ^∞ → ℓ^∞` operator norm
(`Matrix.linftyOpSeminormedAddCommGroup`) it is the block majorant `Matrix.blockMajorant`; for the
`ℓ² → ℓ²` operator norm (scope `Matrix.Norms.L2Operator`) it is the Hilbert block norm `‖A_{yy'}‖`
of rs17 (25.3). -/
noncomputable def blockNorm [Zero R] [Norm (Matrix m n R)] (p : m → Y) (q : n → Y)
    (A : Matrix m n R) (y y' : Y) : ℝ :=
  ‖blockIndicator p q A y y'‖

omit [Fintype m] [Fintype n] in
theorem blockNorm_nonneg [Zero R] [Norm (Matrix m n R)] (h0 : ∀ X : Matrix m n R, 0 ≤ ‖X‖)
    (p : m → Y) (q : n → Y) (A : Matrix m n R) (y y' : Y) : 0 ≤ blockNorm p q A y y' :=
  h0 _

omit [Fintype m] [Fintype n] in
theorem blockNorm_add_le [AddZeroClass R] [Norm (Matrix m n R)]
    (hadd : ∀ X X' : Matrix m n R, ‖X + X'‖ ≤ ‖X‖ + ‖X'‖) (p : m → Y) (q : n → Y)
    (A B : Matrix m n R) (y y' : Y) :
    blockNorm p q (A + B) y y' ≤ blockNorm p q A y y' + blockNorm p q B y y' := by
  rw [blockNorm, blockIndicator_add]
  exact hadd _ _

omit [Fintype m] [Fintype n] in
theorem blockNorm_neg [NegZeroClass R] [Norm (Matrix m n R)]
    (hneg : ∀ X : Matrix m n R, ‖-X‖ = ‖X‖) (p : m → Y) (q : n → Y) (A : Matrix m n R)
    (y y' : Y) : blockNorm p q (-A) y y' = blockNorm p q A y y' := by
  rw [blockNorm, blockIndicator_neg, hneg, blockNorm]

omit [Fintype m] [Fintype n] in
theorem blockNorm_smul {𝕜 : Type*} [Norm 𝕜] [Zero R] [SMulZeroClass 𝕜 R] [Norm (Matrix m n R)]
    (hsmul : ∀ (c : 𝕜) (X : Matrix m n R), ‖c • X‖ = ‖c‖ * ‖X‖) (p : m → Y) (q : n → Y)
    (c : 𝕜) (A : Matrix m n R) (y y' : Y) :
    blockNorm p q (c • A) y y' = ‖c‖ * blockNorm p q A y y' := by
  rw [blockNorm, blockIndicator_smul, hsmul, blockNorm]

omit [Fintype l] [Fintype n] in
/-- **The block Schur product rule** for any norm on the block spaces that is subadditive and
submultiplicative: `|A B|(y, y'') ≤ ∑_{y'} |A|(y, y') |B|(y', y'')` (block decomposition
`Matrix.blockIndicator_mul`). Instances: `Matrix.blockMajorant_mul_le` (`ℓ^∞` operator norm) and
the `ℓ²` operator norm (`Matrix.l2_blockNorm_mul_le`). -/
theorem blockNorm_mul_le [NonUnitalNonAssocSemiring R] [Fintype Y] [Norm (Matrix l m R)]
    [Norm (Matrix m n R)] [Norm (Matrix l n R)]
    (hsum : ∀ X : Y → Matrix l n R, ‖∑ y, X y‖ ≤ ∑ y, ‖X y‖)
    (hmul : ∀ (X : Matrix l m R) (X' : Matrix m n R), ‖X * X'‖ ≤ ‖X‖ * ‖X'‖)
    (p : l → Y) (q : m → Y) (r : n → Y) (A : Matrix l m R) (B : Matrix m n R) (y y'' : Y) :
    blockNorm p r (A * B) y y'' ≤ ∑ y', blockNorm p q A y y' * blockNorm q r B y' y'' := by
  rw [blockNorm, blockIndicator_mul p q r]
  exact (hsum _).trans (sum_le_sum fun y' _ ↦ hmul _ _)

omit [Fintype m] [Fintype n] in
/-- **The block adjoint rule** for a norm invariant under the adjoint:
`|Aᴴ|(y', y) = |A|(y, y')`. -/
theorem blockNorm_conjTranspose [AddMonoid R] [StarAddMonoid R] [Norm (Matrix m n R)]
    [Norm (Matrix n m R)] (hstar : ∀ X : Matrix m n R, ‖Xᴴ‖ = ‖X‖) (p : m → Y) (q : n → Y)
    (A : Matrix m n R) (y y' : Y) : blockNorm q p Aᴴ y' y = blockNorm p q A y y' := by
  rw [blockNorm, blockNorm, ← blockIndicator_conjTranspose, hstar]

end BlockNorm

section Def

variable [SeminormedAddCommGroup R]

/-- **The block majorant** `|A|(y, y') = max_{p a = y} ∑_{q b = y'} ‖A a b‖` of a matrix whose
rows and columns are grouped into blocks by `p` and `q`: the closed formula of the block norm
(`Matrix.blockNorm`) for the `ℓ^∞ → ℓ^∞` operator norm `Matrix.linftyOpSeminormedAddCommGroup`
(`Matrix.blockMajorant_eq_blockNorm`). -/
noncomputable def blockMajorant (p : m → Y) (q : n → Y) (A : Matrix m n R) (y y' : Y) : ℝ :=
  (((univ.filter fun a ↦ p a = y).sup fun a ↦
    ∑ b ∈ univ.filter (fun b ↦ q b = y'), ‖A a b‖₊ : ℝ≥0) : ℝ)

/-- **The block majorant is the block norm for the `ℓ^∞ → ℓ^∞` operator norm.** -/
theorem blockMajorant_eq_blockNorm (p : m → Y) (q : n → Y) (A : Matrix m n R) (y y' : Y) :
    blockMajorant p q A y y' =
      letI := Matrix.linftyOpSeminormedAddCommGroup (m := m) (n := n) (α := R)
      blockNorm p q A y y' := by
  let _ := Matrix.linftyOpSeminormedAddCommGroup (m := m) (n := n) (α := R)
  have hrow (a : m) : ∑ b, ‖blockIndicator p q A y y' a b‖₊ =
      if p a = y then ∑ b ∈ univ.filter (fun b ↦ q b = y'), ‖A a b‖₊ else 0 := by
    by_cases ha : p a = y
    · simp only [blockIndicator_apply, ha, true_and, ite_true, sum_filter]
      exact sum_congr rfl fun b _ ↦ by split_ifs <;> simp
    · simp [blockIndicator_apply, ha]
  rw [blockNorm, linfty_opNorm_def, blockMajorant]
  congr 1
  refine le_antisymm (Finset.sup_le fun a ha ↦ ?_) (Finset.sup_le fun a _ ↦ ?_)
  · have h := le_sup (f := fun a ↦ ∑ b, ‖blockIndicator p q A y y' a b‖₊) (mem_univ a)
    rwa [hrow, ite_eq_left (mem_filter.1 ha).2] at h
  · rw [hrow]
    split_ifs with ha
    · exact le_sup (f := fun a ↦ ∑ b ∈ univ.filter (fun b ↦ q b = y'), ‖A a b‖₊)
        (mem_filter.2 ⟨mem_univ a, ha⟩)
    · exact zero_le

theorem blockMajorant_nonneg (p : m → Y) (q : n → Y) (A : Matrix m n R) (y y' : Y) :
    0 ≤ blockMajorant p q A y y' :=
  NNReal.coe_nonneg _

omit [Fintype l] in
/-- The block majorant is exactly homogeneous when the entry norm is. -/
@[simp]
theorem blockMajorant_smul {𝕜 : Type*} [SeminormedRing 𝕜] [SMul 𝕜 R]
    [NormSMulClass 𝕜 R] (p : m → Y) (q : n → Y) (c : 𝕜) (A : Matrix m n R)
    (y y' : Y) : blockMajorant p q (c • A) y y' = ‖c‖ * blockMajorant p q A y y' := by
  simp only [blockMajorant, Matrix.smul_apply, nnnorm_smul, ← Finset.mul_sum,
    ← NNReal.mul_finset_sup, NNReal.coe_mul, coe_nnnorm]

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

/-- **Exponentially weighted row norms give exponential block decay**: if the row norm weighted
by `e^{α d}` is at most `K` (`Matrix.weightedRowNorm`, `Matrix.expWeight`) and the distance of the
blocks is controlled by that of the entries, `ℓ d_Y(p a, q b) ≤ d(a, b) + D`, then
`|A|(y, y') ≤ K e^{α D} e^{-α ℓ d_Y(y, y')}`. For the blocks of side `ℓ` of a torus
(`LatticeGauge.torusBlockIndex`) the comparison holds with `D = d (ℓ - 1)`
(`LatticeGauge.mul_torusDist_torusBlockIndex_le`). -/
theorem blockMajorant_le_of_weightedRowNorm_expWeight_le {p : m → Y} {q : n → Y}
    {A : Matrix m n R} {α ℓ D K : ℝ} (hα : 0 ≤ α) {d : m → n → ℝ} {dY : Y → Y → ℝ}
    (hd : ∀ a b, ℓ * dY (p a) (q b) ≤ d a b + D)
    (hK : (weightedRowNorm (expWeight α d) A : ℝ) ≤ K) (y y' : Y) :
    blockMajorant p q A y y' ≤ K * Real.exp (α * D) * Real.exp (-(α * ℓ * dY y y')) := by
  have hK0 : 0 ≤ K := (NNReal.coe_nonneg _).trans hK
  have h := blockMajorant_le_of_sum_mul_le (p := p) (q := q) (A := A)
    (w := fun a b ↦ Real.exp (α * d a b)) (K := K) (W := Real.exp (α * (ℓ * dY y y' - D)))
    (y := y) (y' := y') (Real.exp_pos _) hK0 (fun _ _ ↦ (Real.exp_pos _).le)
    (fun a b ha hb ↦ Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
      (by have := hd a b; rw [ha, hb] at this; linarith) hα)) fun a ↦ by
      have h' := NNReal.coe_le_coe.2 (sum_le_weightedRowNorm (w := expWeight α d) (A := A) a)
      push_cast [coe_expWeight] at h'
      exact h'.trans hK
  refine h.trans (le_of_eq ?_)
  rw [div_eq_mul_inv, ← Real.exp_neg, mul_assoc, ← Real.exp_add]
  congr 2
  ring

open scoped Matrix.Norms.Operator in
/-- **The block majorant is subadditive** (`Matrix.blockNorm_add_le`). -/
theorem blockMajorant_add_le (p : m → Y) (q : n → Y) (A B : Matrix m n R) (y y' : Y) :
    blockMajorant p q (A + B) y y' ≤ blockMajorant p q A y y' + blockMajorant p q B y y' := by
  have hadd (X X' : Matrix m n R) : ‖X + X'‖ ≤ ‖X‖ + ‖X'‖ := norm_add_le X X'
  simp only [blockMajorant_eq_blockNorm]
  exact blockNorm_add_le hadd p q A B y y'

open scoped Matrix.Norms.Operator in
theorem blockMajorant_neg (p : m → Y) (q : n → Y) (A : Matrix m n R) (y y' : Y) :
    blockMajorant p q (-A) y y' = blockMajorant p q A y y' := by
  have hneg (X : Matrix m n R) : ‖-X‖ = ‖X‖ := norm_neg X
  simp only [blockMajorant_eq_blockNorm]
  exact blockNorm_neg hneg p q A y y'

theorem blockMajorant_sub_le (p : m → Y) (q : n → Y) (A B : Matrix m n R) (y y' : Y) :
    blockMajorant p q (A - B) y y' ≤ blockMajorant p q A y y' + blockMajorant p q B y y' := by
  rw [sub_eq_add_neg]
  exact (blockMajorant_add_le p q A (-B) y y').trans (by rw [blockMajorant_neg])

/-- **The total of the block majorant is subadditive.** -/
theorem sum_sum_blockMajorant_add_le [Fintype Y] (p : m → Y) (q : n → Y) (A B : Matrix m n R) :
    ∑ y, ∑ y', blockMajorant p q (A + B) y y' ≤
      ∑ y, ∑ y', blockMajorant p q A y y' + ∑ y, ∑ y', blockMajorant p q B y y' := by
  rw [← sum_add_distrib]
  exact sum_le_sum fun y _ ↦ by
    rw [← sum_add_distrib]
    exact sum_le_sum fun y' _ ↦ blockMajorant_add_le _ _ _ _ _ _

end Def

section Ring

variable [NormedRing R]

open scoped Matrix.Norms.Operator in
/-- **The block majorant is submultiplicative**:
`|A B|(y, y'') ≤ ∑_{y'} |A|(y, y') |B|(y', y'')` (the block Schur product rule
`Matrix.blockNorm_mul_le` for the `ℓ^∞` operator norm, `Matrix.linfty_opNorm_mul`). -/
theorem blockMajorant_mul_le (p : l → Y) (q : m → Y) (r : n → Y) [Fintype Y]
    (A : Matrix l m R) (B : Matrix m n R) (y y'' : Y) :
    blockMajorant p r (A * B) y y'' ≤
      ∑ y', blockMajorant p q A y y' * blockMajorant q r B y' y'' := by
  have hsum (X : Y → Matrix l n R) : ‖∑ y, X y‖ ≤ ∑ y, ‖X y‖ := norm_sum_le _ X
  have hmul (X : Matrix l m R) (X' : Matrix m n R) : ‖X * X'‖ ≤ ‖X‖ * ‖X'‖ :=
    linfty_opNorm_mul X X'
  simp only [blockMajorant_eq_blockNorm]
  exact blockNorm_mul_le hsum hmul p q r A B y y''

/-- The submultiplicativity `blockMajorant_mul_le` as a product of real matrices. -/
theorem blockMajorant_mul_le_mul_apply (p : l → Y) (q : m → Y) (r : n → Y) [Fintype Y]
    (A : Matrix l m R) (B : Matrix m n R) (y y'' : Y) :
    blockMajorant p r (A * B) y y'' ≤
      (of (blockMajorant p q A) * of (blockMajorant q r B)) y y'' := by
  simpa only [Matrix.mul_apply, of_apply] using blockMajorant_mul_le p q r A B y y''

/-- **The block majorant is homogeneous.** -/
theorem blockMajorant_smul_le [NormOneClass R] (p : m → Y) (q : n → Y) (c : R)
    (A : Matrix m n R) (y y' : Y) :
    blockMajorant p q (c • A) y y' ≤ ‖c‖ * blockMajorant p q A y y' :=
  blockMajorant_le (mul_nonneg (norm_nonneg _) (blockMajorant_nonneg _ _ _ _ _)) fun a ha ↦
    (sum_le_sum fun b _ ↦ (show ‖(c • A) a b‖ ≤ ‖c‖ * ‖A a b‖ from by
      rw [Matrix.smul_apply, smul_eq_mul]; exact norm_mul_le _ _)).trans (by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_norm_le_blockMajorant p q A ha y') (norm_nonneg _))

/-- **The total of the block majorant is homogeneous.** -/
theorem sum_sum_blockMajorant_smul_le [Fintype Y] [NormOneClass R] (p : m → Y) (q : n → Y)
    (c : R) (A : Matrix m n R) :
    ∑ y, ∑ y', blockMajorant p q (c • A) y y' ≤ ‖c‖ * ∑ y, ∑ y', blockMajorant p q A y y' := by
  rw [mul_sum]
  exact sum_le_sum fun y _ ↦ by
    rw [mul_sum]
    exact sum_le_sum fun y' _ ↦ blockMajorant_smul_le _ _ _ _ _ _

omit [Fintype l] [Fintype n] in
/-- **The identity has block majorant at most one on the diagonal.** -/
theorem blockMajorant_one_le [NormOneClass R] [DecidableEq m] (p : m → Y) (y y' : Y) :
    blockMajorant p p (1 : Matrix m m R) y y' ≤ if y = y' then 1 else 0 :=
  blockMajorant_le (by split_ifs <;> norm_num) fun a ha ↦ by
    by_cases hay : p a = y'
    · rw [Finset.sum_eq_single a (fun b _ hb ↦ by rw [one_apply_ne' hb, norm_zero])
        (fun h ↦ absurd (mem_filter.2 ⟨mem_univ a, hay⟩) h), one_apply_eq, norm_one,
        ite_eq_left (ha.symm.trans hay)]
    · rw [sum_eq_zero fun b hb ↦ by
        have hab : a ≠ b := fun h ↦ hay (by rw [h]; exact (mem_filter.1 hb).2)
        rw [one_apply_ne hab, norm_zero]]
      split_ifs <;> norm_num

/-- **A local sandwich keeps exponential block decay** (FBM1, the bound of
`𝓑_{k,0} G 𝓑_{k,0}`): if the block majorants of `A` and `B` vanish beyond distances `R₁` and
`R₂`, have row sums at most `a₁` and column sums at most `a₂`, and `|G|(y, y') ≤ K e^{-γ d(y, y')}`
for a `d` with the triangle inequality, then
`|A G B|(y, y') ≤ a₁ a₂ K e^{γ (R₁ + R₂)} e^{-γ d(y, y')}`. -/
theorem blockMajorant_mul_mul_le_of_local [Fintype Y] {o : Type*} [Fintype o] (p : l → Y)
    (q : m → Y) (r : n → Y) (t : o → Y) {d : Y → Y → ℝ}
    (htri : ∀ x y z, d x z ≤ d x y + d y z) {γ R₁ R₂ a₁ a₂ K : ℝ} (hγ : 0 ≤ γ) (hK : 0 ≤ K)
    {A : Matrix l m R} {G : Matrix m n R} {B : Matrix n o R}
    (hA : ∀ y y', blockMajorant p q A y y' ≠ 0 → d y y' ≤ R₁)
    (hB : ∀ y y', blockMajorant r t B y y' ≠ 0 → d y y' ≤ R₂)
    (hArow : ∀ y, ∑ y', blockMajorant p q A y y' ≤ a₁)
    (hBcol : ∀ y', ∑ y, blockMajorant r t B y y' ≤ a₂)
    (hG : ∀ y y', blockMajorant q r G y y' ≤ K * Real.exp (-(γ * d y y'))) (y y' : Y) :
    blockMajorant p t (A * G * B) y y' ≤
      a₁ * a₂ * K * Real.exp (γ * (R₁ + R₂)) * Real.exp (-(γ * d y y')) := by
  set E := K * Real.exp (γ * (R₁ + R₂)) * Real.exp (-(γ * d y y')) with hE
  have hE0 : 0 ≤ E := by positivity
  have hterm : ∀ y₁ y₂, blockMajorant p q A y y₁ * blockMajorant q r G y₁ y₂ *
      blockMajorant r t B y₂ y' ≤ blockMajorant p q A y y₁ * E * blockMajorant r t B y₂ y' := by
    intro y₁ y₂
    by_cases h1 : blockMajorant p q A y y₁ = 0
    · simp [h1]
    by_cases h2 : blockMajorant r t B y₂ y' = 0
    · simp [h2]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((hG y₁ y₂).trans ?_)
      (blockMajorant_nonneg _ _ _ _ _)) (blockMajorant_nonneg _ _ _ _ _)
    rw [hE, mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK
    have key : d y y' ≤ R₁ + d y₁ y₂ + R₂ := by
      linarith [hA y y₁ h1, hB y₂ y' h2, htri y y₁ y', htri y₁ y₂ y']
    have := mul_le_mul_of_nonneg_left key hγ
    linarith
  have hA0 : 0 ≤ ∑ y₁, blockMajorant p q A y y₁ :=
    sum_nonneg fun _ _ ↦ blockMajorant_nonneg _ _ _ _ _
  have hB0 : 0 ≤ ∑ y₂, blockMajorant r t B y₂ y' :=
    sum_nonneg fun _ _ ↦ blockMajorant_nonneg _ _ _ _ _
  calc blockMajorant p t (A * G * B) y y'
      ≤ ∑ y₂, blockMajorant p r (A * G) y y₂ * blockMajorant r t B y₂ y' :=
        blockMajorant_mul_le p r t (A * G) B y y'
    _ ≤ ∑ y₂, (∑ y₁, blockMajorant p q A y y₁ * blockMajorant q r G y₁ y₂) *
          blockMajorant r t B y₂ y' :=
        sum_le_sum fun y₂ _ ↦ mul_le_mul_of_nonneg_right (blockMajorant_mul_le p q r A G y y₂)
          (blockMajorant_nonneg _ _ _ _ _)
    _ = ∑ y₂, ∑ y₁, blockMajorant p q A y y₁ * blockMajorant q r G y₁ y₂ *
          blockMajorant r t B y₂ y' := by simp_rw [sum_mul]
    _ ≤ ∑ y₂, ∑ y₁, blockMajorant p q A y y₁ * E * blockMajorant r t B y₂ y' :=
        sum_le_sum fun y₂ _ ↦ sum_le_sum fun y₁ _ ↦ hterm y₁ y₂
    _ = (∑ y₁, blockMajorant p q A y y₁) * E * ∑ y₂, blockMajorant r t B y₂ y' := by
        rw [mul_sum]
        refine sum_congr rfl fun y₂ _ ↦ ?_
        rw [sum_mul, sum_mul]
    _ ≤ a₁ * E * a₂ := mul_le_mul (mul_le_mul_of_nonneg_right (hArow y) hE0) (hBcol y') hB0
        (mul_nonneg (hA0.trans (hArow y)) hE0)
    _ = a₁ * a₂ * K * Real.exp (γ * (R₁ + R₂)) * Real.exp (-(γ * d y y')) := by
        rw [hE]
        ring

/-- **A diagonal on the right scales the columns**: if `‖d b‖ ≤ δ` on the column block `y'`, then
`|A diag(d)|(y, y') ≤ δ |A|(y, y')`. -/
theorem blockMajorant_mul_diagonal_le [DecidableEq n] (p : m → Y) (q : n → Y) (A : Matrix m n R)
    {d : n → R} {δ : ℝ} (hδ : 0 ≤ δ) {y y' : Y} (hd : ∀ b, q b = y' → ‖d b‖ ≤ δ) :
    blockMajorant p q (A * diagonal d) y y' ≤ δ * blockMajorant p q A y y' :=
  blockMajorant_le (mul_nonneg hδ (blockMajorant_nonneg _ _ _ _ _)) fun a ha ↦ by
    calc ∑ b ∈ univ.filter (fun b ↦ q b = y'), ‖(A * diagonal d) a b‖
        ≤ ∑ b ∈ univ.filter (fun b ↦ q b = y'), δ * ‖A a b‖ := sum_le_sum fun b hb ↦ by
          rw [mul_diagonal, mul_comm δ]
          exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hd b (mem_filter.1 hb).2)
            (norm_nonneg _))
      _ = δ * ∑ b ∈ univ.filter (fun b ↦ q b = y'), ‖A a b‖ := (mul_sum _ _ _).symm
      _ ≤ δ * blockMajorant p q A y y' :=
          mul_le_mul_of_nonneg_left (sum_norm_le_blockMajorant p q A ha y') hδ

/-- **A diagonal on the left scales the rows**: if `‖d a‖ ≤ δ` on the row block `y`, then
`|diag(d) A|(y, y') ≤ δ |A|(y, y')`. -/
theorem blockMajorant_diagonal_mul_le [DecidableEq m] (p : m → Y) (q : n → Y) (A : Matrix m n R)
    {d : m → R} {δ : ℝ} (hδ : 0 ≤ δ) {y y' : Y} (hd : ∀ a, p a = y → ‖d a‖ ≤ δ) :
    blockMajorant p q (diagonal d * A) y y' ≤ δ * blockMajorant p q A y y' :=
  blockMajorant_le (mul_nonneg hδ (blockMajorant_nonneg _ _ _ _ _)) fun a ha ↦ by
    calc ∑ b ∈ univ.filter (fun b ↦ q b = y'), ‖(diagonal d * A) a b‖
        ≤ ∑ b ∈ univ.filter (fun b ↦ q b = y'), δ * ‖A a b‖ := sum_le_sum fun b _ ↦ by
          rw [diagonal_mul]
          exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hd a ha) (norm_nonneg _))
      _ = δ * ∑ b ∈ univ.filter (fun b ↦ q b = y'), ‖A a b‖ := (mul_sum _ _ _).symm
      _ ≤ δ * blockMajorant p q A y y' :=
          mul_le_mul_of_nonneg_left (sum_norm_le_blockMajorant p q A ha y') hδ

/-- **The total sum of a product, column sums on the left**: if the block majorant of `A` has
column sums at most `a`, then `∑_{y, y''} |A B|(y, y'') ≤ a ∑_{y', y''} |B|(y', y'')`. -/
theorem sum_sum_blockMajorant_mul_le_left [Fintype Y] (p : l → Y) (q : m → Y) (r : n → Y)
    {A : Matrix l m R} {B : Matrix m n R} {a : ℝ} (hA : ∀ y', ∑ y, blockMajorant p q A y y' ≤ a) :
    ∑ y, ∑ y'', blockMajorant p r (A * B) y y'' ≤ a * ∑ y', ∑ y'', blockMajorant q r B y' y'' := by
  calc ∑ y, ∑ y'', blockMajorant p r (A * B) y y''
      ≤ ∑ y, ∑ y'', ∑ y', blockMajorant p q A y y' * blockMajorant q r B y' y'' :=
        sum_le_sum fun y _ ↦ sum_le_sum fun y'' _ ↦ blockMajorant_mul_le p q r A B y y''
    _ = ∑ y', (∑ y, blockMajorant p q A y y') * ∑ y'', blockMajorant q r B y' y'' := by
        simp_rw [sum_mul, mul_sum]
        conv_rhs => rw [sum_comm]
        exact sum_congr rfl fun y _ ↦ sum_comm
    _ ≤ ∑ y', a * ∑ y'', blockMajorant q r B y' y'' :=
        sum_le_sum fun y' _ ↦ mul_le_mul_of_nonneg_right (hA y')
          (sum_nonneg fun _ _ ↦ blockMajorant_nonneg _ _ _ _ _)
    _ = a * ∑ y', ∑ y'', blockMajorant q r B y' y'' := (mul_sum _ _ _).symm

/-- **The total sum of a product, row sums on the right**: if the block majorant of `B` has row
sums at most `c`, then `∑_{y, y''} |A B|(y, y'') ≤ (∑_{y, y'} |A|(y, y')) c`. -/
theorem sum_sum_blockMajorant_mul_le_right [Fintype Y] (p : l → Y) (q : m → Y) (r : n → Y)
    {A : Matrix l m R} {B : Matrix m n R} {c : ℝ}
    (hB : ∀ y', ∑ y'', blockMajorant q r B y' y'' ≤ c) :
    ∑ y, ∑ y'', blockMajorant p r (A * B) y y'' ≤ (∑ y, ∑ y', blockMajorant p q A y y') * c := by
  calc ∑ y, ∑ y'', blockMajorant p r (A * B) y y''
      ≤ ∑ y, ∑ y'', ∑ y', blockMajorant p q A y y' * blockMajorant q r B y' y'' :=
        sum_le_sum fun y _ ↦ sum_le_sum fun y'' _ ↦ blockMajorant_mul_le p q r A B y y''
    _ = ∑ y, ∑ y', blockMajorant p q A y y' * ∑ y'', blockMajorant q r B y' y'' := by
        refine sum_congr rfl fun y _ ↦ ?_
        rw [sum_comm]
        exact sum_congr rfl fun y' _ ↦ (mul_sum _ _ _).symm
    _ ≤ ∑ y, ∑ y', blockMajorant p q A y y' * c :=
        sum_le_sum fun y _ ↦ sum_le_sum fun y' _ ↦ mul_le_mul_of_nonneg_left (hB y')
          (blockMajorant_nonneg _ _ _ _ _)
    _ = (∑ y, ∑ y', blockMajorant p q A y y') * c := by simp_rw [sum_mul]

end Ring

/-! ### Products of nonnegative real matrices -/

section Nonneg

omit [Fintype l] [Fintype n] [DecidableEq Y] in
/-- **Products of nonnegative real matrices are monotone** in each factor, entrywise. -/
theorem mul_apply_le_mul_apply {A A' : Matrix l m ℝ} {B B' : Matrix m n ℝ}
    (hA : ∀ i j, A i j ≤ A' i j) (hB : ∀ j k, B j k ≤ B' j k) (hB0 : ∀ j k, 0 ≤ B j k)
    (hA'0 : ∀ i j, 0 ≤ A' i j) (i : l) (k : n) : (A * B) i k ≤ (A' * B') i k :=
  sum_le_sum fun j _ ↦ mul_le_mul (hA i j) (hB j k) (hB0 j k) (hA'0 i j)

omit [Fintype l] [Fintype n] [DecidableEq Y] in
/-- Products of nonnegative real matrices are nonnegative. -/
theorem mul_apply_nonneg {A : Matrix l m ℝ} {B : Matrix m n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hB : ∀ j k, 0 ≤ B j k) (i : l) (k : n) : 0 ≤ (A * B) i k :=
  sum_nonneg fun j _ ↦ mul_nonneg (hA i j) (hB j k)

/-- **Entrywise bounds on the block majorants of two factors bound the product**:
`|A| ≤ A'`, `|B| ≤ B'` and `A' ≥ 0` give `|A B| ≤ A' B'`. -/
theorem blockMajorant_mul_le_of_le [NormedRing R]
    (p : l → Y) (q : m → Y) (r : n → Y) [Fintype Y] {A : Matrix l m R} {B : Matrix m n R}
    {A' B' : Matrix Y Y ℝ} (hA : ∀ y y', blockMajorant p q A y y' ≤ A' y y')
    (hB : ∀ y y', blockMajorant q r B y y' ≤ B' y y') (hA'0 : ∀ y y', 0 ≤ A' y y')
    (y y'' : Y) : blockMajorant p r (A * B) y y'' ≤ (A' * B') y y'' :=
  (blockMajorant_mul_le_mul_apply p q r A B y y'').trans (mul_apply_le_mul_apply
    (fun i j ↦ by simpa only [of_apply] using hA i j)
    (fun i j ↦ by simpa only [of_apply] using hB i j)
    (fun _ _ ↦ blockMajorant_nonneg _ _ _ _ _) hA'0 y y'')

end Nonneg

/-! ### Chain kernels -/

section Chain

variable [Fintype Y] {d : Y → Y → ℝ} {γ κ K : ℝ} {P : Finset Y} {O : Y → Y → ℝ}

omit [DecidableEq Y] in
/-- The exponentially weighted row sums of a chain kernel: if
`0 ≤ O(y, y') ≤ K ∑_{z ∈ P} e^{-γ d(y, z)} e^{-γ d(z, y')}` for a `d` with the triangle
inequality and `∑_{y'} e^{-(γ/2) d(y, y')} ≤ κ` for all `y`, then
`∑_{y'} O(y, y') e^{(γ/2) d(y, y')} ≤ K κ²`. -/
theorem sum_mul_exp_le_of_le_chain (htri : ∀ x y z, d x z ≤ d x y + d y z) (hγ : 0 ≤ γ)
    (hK : 0 ≤ K) (hκ : ∀ y, ∑ y', Real.exp (-(γ / 2 * d y y')) ≤ κ)
    (hO : ∀ y y', O y y' ≤ K * ∑ z ∈ P, Real.exp (-(γ * d y z)) * Real.exp (-(γ * d z y')))
    (y : Y) : ∑ y', O y y' * Real.exp (γ / 2 * d y y') ≤ K * κ ^ 2 := by
  have hκ0 : 0 ≤ κ := (sum_nonneg fun _ _ ↦ (Real.exp_pos _).le).trans (hκ y)
  have hstep : ∀ z y', Real.exp (-(γ * d y z)) * Real.exp (-(γ * d z y')) *
      Real.exp (γ / 2 * d y y') ≤
        Real.exp (-(γ / 2 * d y z)) * Real.exp (-(γ / 2 * d z y')) := fun z y' ↦ by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    nlinarith [htri y z y']
  calc ∑ y', O y y' * Real.exp (γ / 2 * d y y')
      ≤ ∑ y', K * ∑ z ∈ P, Real.exp (-(γ * d y z)) * Real.exp (-(γ * d z y')) *
          Real.exp (γ / 2 * d y y') :=
        sum_le_sum fun y' _ ↦ (mul_le_mul_of_nonneg_right (hO y y')
          (Real.exp_pos _).le).trans (le_of_eq (by rw [mul_assoc, sum_mul]))
    _ ≤ ∑ y', K * ∑ z ∈ P, Real.exp (-(γ / 2 * d y z)) * Real.exp (-(γ / 2 * d z y')) :=
        sum_le_sum fun y' _ ↦ mul_le_mul_of_nonneg_left (sum_le_sum fun z _ ↦ hstep z y') hK
    _ = K * ∑ z ∈ P, Real.exp (-(γ / 2 * d y z)) * ∑ y', Real.exp (-(γ / 2 * d z y')) := by
        rw [← mul_sum, sum_comm]
        simp only [mul_sum]
    _ ≤ K * ∑ z ∈ P, Real.exp (-(γ / 2 * d y z)) * κ :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun z _ ↦
          mul_le_mul_of_nonneg_left (hκ z) (Real.exp_pos _).le) hK
    _ ≤ K * (κ * κ) := by
        rw [← sum_mul]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hκ0) hK
        exact (sum_le_sum_of_subset_of_nonneg (subset_univ P) fun _ _ _ ↦
          (Real.exp_pos _).le).trans (hκ y)
    _ = K * κ ^ 2 := by ring

omit [DecidableEq Y] in
/-- The unweighted total sum of a chain kernel: under the hypotheses of
`sum_mul_exp_le_of_le_chain` with `d ≥ 0` and the column sums
`∑_y e^{-(γ/2) d(y, y')} ≤ κ`, `∑_{y, y'} O(y, y') ≤ K κ² |P|`. -/
theorem sum_sum_le_of_le_chain (hd0 : ∀ y y', 0 ≤ d y y') (hγ : 0 ≤ γ) (hK : 0 ≤ K)
    (hκ : ∀ y, ∑ y', Real.exp (-(γ / 2 * d y y')) ≤ κ)
    (hκ' : ∀ y', ∑ y, Real.exp (-(γ / 2 * d y y')) ≤ κ)
    (hO : ∀ y y', O y y' ≤ K * ∑ z ∈ P, Real.exp (-(γ * d y z)) * Real.exp (-(γ * d z y'))) :
    ∑ y, ∑ y', O y y' ≤ K * κ ^ 2 * #P := by
  have hhalf : ∀ y y', Real.exp (-(γ * d y y')) ≤ Real.exp (-(γ / 2 * d y y')) := fun y y' ↦
    Real.exp_le_exp.2 (by nlinarith [hd0 y y'])
  calc ∑ y, ∑ y', O y y'
      ≤ ∑ y, ∑ y', K * ∑ z ∈ P, Real.exp (-(γ * d y z)) * Real.exp (-(γ * d z y')) :=
        sum_le_sum fun y _ ↦ sum_le_sum fun y' _ ↦ hO y y'
    _ = K * ∑ z ∈ P, (∑ y, Real.exp (-(γ * d y z))) * ∑ y', Real.exp (-(γ * d z y')) := by
        simp only [mul_sum, sum_mul]
        calc ∑ y, ∑ y', ∑ z ∈ P, K * (Real.exp (-(γ * d y z)) * Real.exp (-(γ * d z y')))
            = ∑ y, ∑ z ∈ P, ∑ y', K * (Real.exp (-(γ * d y z)) * Real.exp (-(γ * d z y'))) :=
              sum_congr rfl fun y _ ↦ sum_comm
          _ = ∑ z ∈ P, ∑ y, ∑ y', K * (Real.exp (-(γ * d y z)) *
                Real.exp (-(γ * d z y'))) := sum_comm
          _ = _ := sum_congr rfl fun z _ ↦ sum_comm
    _ ≤ K * ∑ _z ∈ P, κ * κ := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun z _ ↦ mul_le_mul
          ((sum_le_sum fun y _ ↦ hhalf y z).trans (hκ' z))
          ((sum_le_sum fun y' _ ↦ hhalf z y').trans (hκ z))
          (sum_nonneg fun _ _ ↦ (Real.exp_pos _).le) ?_) hK
        exact (sum_nonneg fun _ _ ↦ (Real.exp_pos _).le).trans (hκ' z)
    _ = K * κ ^ 2 * #P := by rw [sum_const, nsmul_eq_mul]; ring

omit [DecidableEq Y] in
/-- **The weighted Schur norm of a chain kernel** ([TP1] (interacting-coarse-first), second line):
if `0 ≤ O(y, y') ≤ K ∑_{z ∈ P} e^{-γ d(y, z)} e^{-γ d(z, y')}` for a symmetric `d` with the
triangle inequality and `∑_{y'} e^{-(γ/2) d(y, y')} ≤ κ`, then `‖O‖_{γ/2} ≤ K κ²`, the norm
weighted by `e^{(γ/2) d}` (`Matrix.weightedSchurNorm`, `Matrix.expWeight`). -/
theorem weightedSchurNorm_expWeight_le_of_le_chain {O : Matrix Y Y ℝ}
    (hsymm : ∀ y y', d y y' = d y' y) (htri : ∀ x y z, d x z ≤ d x y + d y z) (hγ : 0 ≤ γ)
    (hK : 0 ≤ K) (hκ : ∀ y, ∑ y', Real.exp (-(γ / 2 * d y y')) ≤ κ) (hO0 : ∀ y y', 0 ≤ O y y')
    (hO : ∀ y y', O y y' ≤ K * ∑ z ∈ P, Real.exp (-(γ * d y z)) * Real.exp (-(γ * d z y'))) :
    (weightedSchurNorm (expWeight (γ / 2) d) O : ℝ) ≤ K * κ ^ 2 := by
  have hκ0 : 0 ≤ K * κ ^ 2 := mul_nonneg hK (sq_nonneg κ)
  rw [← Real.coe_toNNReal _ hκ0, NNReal.coe_le_coe, weightedSchurNorm_le_iff]
  have hnorm : ∀ y y', ‖O y y'‖ = O y y' := fun y y' ↦ Real.norm_of_nonneg (hO0 y y')
  refine ⟨weightedRowNorm_le_iff.2 fun y ↦ ?_, weightedColNorm_le_iff.2 fun y' ↦ ?_⟩
  · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hκ0, NNReal.coe_sum]
    simp only [NNReal.coe_mul, coe_expWeight, coe_nnnorm, hnorm]
    simpa only [mul_comm] using sum_mul_exp_le_of_le_chain (O := O) htri hγ hK hκ hO y
  · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hκ0, NNReal.coe_sum]
    simp only [NNReal.coe_mul, coe_expWeight, coe_nnnorm, hnorm]
    have hO' : ∀ y y', O y' y ≤ K * ∑ z ∈ P, Real.exp (-(γ * d y z)) *
        Real.exp (-(γ * d z y')) := fun y y' ↦ (hO y' y).trans (le_of_eq (by
      congr 1
      exact sum_congr rfl fun z _ ↦ by rw [hsymm y' z, hsymm z y, mul_comm]))
    have h := sum_mul_exp_le_of_le_chain (O := fun y y' ↦ O y' y) htri hγ hK hκ hO' y'
    simpa only [mul_comm, hsymm y'] using h

end Chain

/-! ### The block majorant norm -/

section Norm

variable [Fintype Y] {w : Y → Y → ℝ≥0}

omit [Fintype m] [Fintype n] in
/-- **The block Schur norm** for a norm on the block space `Matrix m n R`: the weighted Schur norm
`max (sup_y ∑_{y'} w(y, y') |A|(y, y'), sup_{y'} ∑_y w(y, y') |A|(y, y'))` of the block norms
`|A|(y, y') = ‖1_y A 1_{y'}‖` (`Matrix.blockNorm`); rs17 (25.3)'s `𝒩_b` for `w = e^{b D}` and the
`ℓ²` operator norm. -/
noncomputable def blockSchurNorm [Zero R] [Norm (Matrix m n R)] (w : Y → Y → ℝ≥0) (p : m → Y)
    (q : n → Y) (A : Matrix m n R) : ℝ≥0 :=
  weightedSchurNorm w (of (blockNorm p q A))

/-- **The block majorant norm** ([TP1] (interacting-operator-majorants)): the weighted Schur norm
`max (sup_y ∑_{y'} w(y, y') |A|(y, y'), sup_{y'} ∑_y w(y, y') |A|(y, y'))` of the block
majorant; the block Schur norm (`Matrix.blockSchurNorm`) for the `ℓ^∞ → ℓ^∞` operator norm
(`Matrix.blockMajorantNorm_eq_blockSchurNorm`). -/
noncomputable def blockMajorantNorm [SeminormedAddCommGroup R] (w : Y → Y → ℝ≥0) (p : m → Y)
    (q : n → Y) (A : Matrix m n R) : ℝ≥0 :=
  weightedSchurNorm w (of (blockMajorant p q A))

/-- **The block majorant norm is the block Schur norm for the `ℓ^∞ → ℓ^∞` operator norm.** -/
theorem blockMajorantNorm_eq_blockSchurNorm [SeminormedAddCommGroup R] (w : Y → Y → ℝ≥0)
    (p : m → Y) (q : n → Y) (A : Matrix m n R) :
    blockMajorantNorm w p q A =
      letI := Matrix.linftyOpSeminormedAddCommGroup (m := m) (n := n) (α := R)
      blockSchurNorm w p q A := by
  have h : blockMajorant p q A = fun y y' ↦
      letI := Matrix.linftyOpSeminormedAddCommGroup (m := m) (n := n) (α := R)
      blockNorm p q A y y' :=
    funext fun y ↦ funext fun y' ↦ blockMajorant_eq_blockNorm p q A y y'
  rw [blockMajorantNorm, h]
  rfl

omit [Fintype l] in
/-- Exponential block decay with summable tails controls both rows and columns of the
weighted block majorant, with the decay rate reduced from `a` to `b`. -/
theorem blockMajorantNorm_expWeight_le_of_le [SeminormedAddCommGroup R]
    {p : m → Y} {q : n → Y} {A : Matrix m n R} {d : Y → Y → ℝ}
    {a b : ℝ} {c κ : ℝ≥0}
    (hA : ∀ y y', blockMajorant p q A y y' ≤ c * Real.exp (-(a * d y y')))
    (hrow : ∀ y, ∑ y', Real.exp (-((a - b) * d y y')) ≤ κ)
    (hcol : ∀ y', ∑ y, Real.exp (-((a - b) * d y y')) ≤ κ) :
    blockMajorantNorm (expWeight b d) p q A ≤ c * κ := by
  have hnorm (y y') : ‖(of (blockMajorant p q A)) y y'‖ ≤
      c * Real.exp (-(a * d y y')) := by
    rw [of_apply, Real.norm_of_nonneg (blockMajorant_nonneg _ _ _ _ _)]
    exact hA y y'
  exact weightedSchurNorm_le_iff.2
    ⟨weightedRowNorm_expWeight_le_of_norm_apply_le hnorm hrow,
      weightedColNorm_expWeight_le_of_norm_apply_le hnorm hcol⟩

omit [Fintype l] [Fintype m] [Fintype n] [DecidableEq Y] in
theorem nnnorm_le_nnnorm_of_nonneg_of_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : ‖a‖₊ ≤ ‖b‖₊ := by
  rw [← NNReal.coe_le_coe, coe_nnnorm, coe_nnnorm, Real.norm_of_nonneg ha,
    Real.norm_of_nonneg (ha.trans hab)]
  exact hab

omit [Fintype l] [Fintype m] [Fintype n] [DecidableEq Y] in
/-- The weighted Schur norm is monotone in the entrywise norms. -/
theorem weightedSchurNorm_mono_of_nnnorm_le {A B : Matrix Y Y ℝ}
    (h : ∀ i j, ‖A i j‖₊ ≤ ‖B i j‖₊) : weightedSchurNorm w A ≤ weightedSchurNorm w B :=
  max_le_max (weightedRowNorm_mono (fun _ _ ↦ le_rfl) h) (weightedColNorm_mono (fun _ _ ↦ le_rfl) h)

omit [Fintype l] [Fintype n] in
/-- The block Schur product rule for compatible, possibly different weights and a nonnegative,
subadditive and submultiplicative norm on the block spaces (`Matrix.blockNorm_mul_le`). -/
theorem blockSchurNorm_mul_le [NonUnitalNonAssocSemiring R] [Norm (Matrix l m R)]
    [Norm (Matrix m n R)] [Norm (Matrix l n R)] {w₂ w₃ : Y → Y → ℝ≥0}
    (hw : ∀ i j k, w i k ≤ w₂ i j * w₃ j k)
    (h0 : ∀ X : Matrix l n R, 0 ≤ ‖X‖)
    (hsum : ∀ X : Y → Matrix l n R, ‖∑ y, X y‖ ≤ ∑ y, ‖X y‖)
    (hmul : ∀ (X : Matrix l m R) (X' : Matrix m n R), ‖X * X'‖ ≤ ‖X‖ * ‖X'‖)
    (p : l → Y) (q : m → Y) (r : n → Y) (A : Matrix l m R) (B : Matrix m n R) :
    blockSchurNorm w p r (A * B) ≤ blockSchurNorm w₂ p q A * blockSchurNorm w₃ q r B :=
  (weightedSchurNorm_mono_of_nnnorm_le fun i j ↦ nnnorm_le_nnnorm_of_nonneg_of_le
    (show 0 ≤ blockNorm p r (A * B) i j from h0 _) (by
    simpa only [Matrix.mul_apply, of_apply] using blockNorm_mul_le hsum hmul p q r A B i j)).trans
    (weightedSchurNorm_mul_le hw _ _)

omit [Fintype m] [Fintype n] in
/-- **The block Schur norm is subadditive.** -/
theorem blockSchurNorm_add_le [AddZeroClass R] [Norm (Matrix m n R)]
    (h0 : ∀ X : Matrix m n R, 0 ≤ ‖X‖) (hadd : ∀ X X' : Matrix m n R, ‖X + X'‖ ≤ ‖X‖ + ‖X'‖)
    (p : m → Y) (q : n → Y) (A B : Matrix m n R) :
    blockSchurNorm w p q (A + B) ≤ blockSchurNorm w p q A + blockSchurNorm w p q B := by
  have h : weightedSchurNorm w (of (blockNorm p q (A + B))) ≤
      weightedSchurNorm w (of (blockNorm p q A) + of (blockNorm p q B)) :=
    weightedSchurNorm_mono_of_nnnorm_le fun i j ↦ nnnorm_le_nnnorm_of_nonneg_of_le
      (show 0 ≤ blockNorm p q (A + B) i j from h0 _)
      (by simpa only [Matrix.add_apply, of_apply] using blockNorm_add_le hadd p q A B i j)
  refine h.trans (max_le ?_ ?_)
  · exact weightedRowNorm_add_le.trans (add_le_add (le_max_left _ _) (le_max_left _ _))
  · exact weightedColNorm_add_le.trans (add_le_add (le_max_right _ _) (le_max_right _ _))

omit [Fintype m] [Fintype n] in
/-- **The block adjoint rule for the block Schur norm**: for a norm invariant under the adjoint,
`𝒩_{wᵀ}(Aᴴ) = 𝒩_w(A)`. -/
theorem blockSchurNorm_conjTranspose [AddMonoid R] [StarAddMonoid R] [Norm (Matrix m n R)]
    [Norm (Matrix n m R)] (hstar : ∀ X : Matrix m n R, ‖Xᴴ‖ = ‖X‖) (p : m → Y) (q : n → Y)
    (A : Matrix m n R) :
    blockSchurNorm (fun y y' ↦ w y' y) q p Aᴴ = blockSchurNorm w p q A := by
  have h : (of (blockNorm q p Aᴴ) : Matrix Y Y ℝ) = (of (blockNorm p q A))ᵀ := by
    ext y' y
    exact blockNorm_conjTranspose hstar p q A y y'
  rw [blockSchurNorm, blockSchurNorm, h]
  exact max_comm _ _

omit [Fintype m] [Fintype n] in
/-- **The weighted block rows are at most the block Schur norm**:
`∑_{y'} w(y, y') |A|(y, y') ≤ 𝒩_w(A)`. -/
theorem sum_mul_blockNorm_le_blockSchurNorm [Zero R] [Norm (Matrix m n R)]
    (h0 : ∀ X : Matrix m n R, 0 ≤ ‖X‖) (p : m → Y) (q : n → Y) (A : Matrix m n R) (y : Y) :
    ∑ y', (w y y' : ℝ) * blockNorm p q A y y' ≤ blockSchurNorm w p q A := by
  calc ∑ y', (w y y' : ℝ) * blockNorm p q A y y'
      = ((∑ y', w y y' * ‖(of (blockNorm p q A)) y y'‖₊ : ℝ≥0) : ℝ) := by
        push_cast
        exact sum_congr rfl fun y' _ ↦ by
          rw [of_apply, Real.norm_of_nonneg (blockNorm_nonneg h0 _ _ _ _ _)]
    _ ≤ blockSchurNorm w p q A := by
        exact_mod_cast (sum_le_weightedRowNorm y).trans (le_max_left _ _)

omit [Fintype m] [Fintype n] in
/-- **The weighted block columns are at most the block Schur norm**:
`∑_y w(y, y') |A|(y, y') ≤ 𝒩_w(A)`. -/
theorem sum_mul_blockNorm_le_blockSchurNorm' [Zero R] [Norm (Matrix m n R)]
    (h0 : ∀ X : Matrix m n R, 0 ≤ ‖X‖) (p : m → Y) (q : n → Y) (A : Matrix m n R) (y' : Y) :
    ∑ y, (w y y' : ℝ) * blockNorm p q A y y' ≤ blockSchurNorm w p q A := by
  calc ∑ y, (w y y' : ℝ) * blockNorm p q A y y'
      = ((∑ y, w y y' * ‖(of (blockNorm p q A)) y y'‖₊ : ℝ≥0) : ℝ) := by
        push_cast
        exact sum_congr rfl fun y _ ↦ by
          rw [of_apply, Real.norm_of_nonneg (blockNorm_nonneg h0 _ _ _ _ _)]
    _ ≤ blockSchurNorm w p q A := by
        exact_mod_cast (sum_le_weightedColNorm y').trans (le_max_right _ _)

omit [Fintype m] [Fintype n] in
/-- **The block rows are at most the block Schur norm**, for weights at least one. -/
theorem sum_blockNorm_le_blockSchurNorm [Zero R] [Norm (Matrix m n R)]
    (h0 : ∀ X : Matrix m n R, 0 ≤ ‖X‖) (hw : ∀ y y', 1 ≤ w y y') (p : m → Y) (q : n → Y)
    (A : Matrix m n R) (y : Y) : ∑ y', blockNorm p q A y y' ≤ blockSchurNorm w p q A :=
  (sum_le_sum fun y' _ ↦ le_mul_of_one_le_left (blockNorm_nonneg h0 p q A y y')
    (by exact_mod_cast hw y y')).trans (sum_mul_blockNorm_le_blockSchurNorm h0 p q A y)

omit [Fintype m] [Fintype n] in
/-- **The block columns are at most the block Schur norm**, for weights at least one. -/
theorem sum_blockNorm_le_blockSchurNorm' [Zero R] [Norm (Matrix m n R)]
    (h0 : ∀ X : Matrix m n R, 0 ≤ ‖X‖) (hw : ∀ y y', 1 ≤ w y y') (p : m → Y) (q : n → Y)
    (A : Matrix m n R) (y' : Y) : ∑ y, blockNorm p q A y y' ≤ blockSchurNorm w p q A :=
  (sum_le_sum fun y _ ↦ le_mul_of_one_le_left (blockNorm_nonneg h0 p q A y y')
    (by exact_mod_cast hw y y')).trans (sum_mul_blockNorm_le_blockSchurNorm' h0 p q A y')

omit [Fintype l] [Fintype m] [Fintype n] in
/-- **Singleton blocks**: the block majorant of `p = q = id` is the entrywise norm. -/
theorem blockMajorant_id [SeminormedAddCommGroup R] (A : Matrix Y Y R) (y y' : Y) :
    blockMajorant id id A y y' = ‖A y y'‖ := by
  simp [blockMajorant, Finset.filter_eq']

omit [Fintype l] [Fintype m] [Fintype n] in
/-- **Singleton blocks**: the block majorant norm of `p = q = id` is the weighted Schur norm. -/
theorem blockMajorantNorm_id [SeminormedAddCommGroup R] (A : Matrix Y Y R) :
    blockMajorantNorm w id id A = weightedSchurNorm w A := by
  have h : (of (blockMajorant id id A) : Matrix Y Y ℝ) = A.map (‖·‖) := by
    ext y y'
    simp [blockMajorant_id]
  rw [blockMajorantNorm, h, weightedSchurNorm, weightedSchurNorm, weightedRowNorm_map_norm,
    weightedColNorm_map_norm]

section Seminormed

variable [SeminormedAddCommGroup R] {p : m → Y} {q : n → Y}

omit [Fintype l] in
/-- Homogeneity of the weighted block-majorant norm, for arbitrary scalar norm actions. -/
@[simp]
theorem blockMajorantNorm_smul {𝕜 : Type*} [SeminormedRing 𝕜] [SMul 𝕜 R]
    [NormSMulClass 𝕜 R] (c : 𝕜) (A : Matrix m n R) :
    blockMajorantNorm w p q (c • A) = ‖c‖₊ * blockMajorantNorm w p q A := by
  have h : of (blockMajorant p q (c • A)) = ‖c‖ • of (blockMajorant p q A) := by
    ext i j
    exact blockMajorant_smul p q c A i j
  simp only [blockMajorantNorm, h, weightedSchurNorm_smul, nnnorm_norm]

open scoped Matrix.Norms.Operator in
/-- **The block majorant norm is subadditive** (`Matrix.blockSchurNorm_add_le`). -/
theorem blockMajorantNorm_add_le (A B : Matrix m n R) :
    blockMajorantNorm w p q (A + B) ≤ blockMajorantNorm w p q A + blockMajorantNorm w p q B := by
  have h0 (X : Matrix m n R) : 0 ≤ ‖X‖ := norm_nonneg X
  have hadd (X X' : Matrix m n R) : ‖X + X'‖ ≤ ‖X‖ + ‖X'‖ := norm_add_le X X'
  simp only [blockMajorantNorm_eq_blockSchurNorm]
  exact blockSchurNorm_add_le h0 hadd p q A B

theorem blockMajorantNorm_neg (A : Matrix m n R) :
    blockMajorantNorm w p q (-A) = blockMajorantNorm w p q A := by
  have h : (of (blockMajorant p q (-A)) : Matrix Y Y ℝ) = of (blockMajorant p q A) := by
    ext y y'
    exact blockMajorant_neg p q A y y'
  rw [blockMajorantNorm, blockMajorantNorm, h]

theorem blockMajorantNorm_sub_le (A B : Matrix m n R) :
    blockMajorantNorm w p q (A - B) ≤ blockMajorantNorm w p q A + blockMajorantNorm w p q B := by
  rw [sub_eq_add_neg]
  exact (blockMajorantNorm_add_le A (-B)).trans (by rw [blockMajorantNorm_neg])

/-- **Row sums are at most the block majorant norm** when the weights are at least one. -/
theorem sum_norm_le_blockMajorantNorm (hw : ∀ y y', 1 ≤ w y y') (A : Matrix m n R) (a : m) :
    ∑ b, ‖A a b‖ ≤ blockMajorantNorm w p q A := by
  calc ∑ b, ‖A a b‖
      = ∑ y', ∑ b ∈ univ.filter (fun b ↦ q b = y'), ‖A a b‖ :=
        (sum_fiberwise_of_maps_to (fun b _ ↦ mem_univ (q b)) _).symm
    _ ≤ ∑ y', (w (p a) y' : ℝ) * ‖(of (blockMajorant p q A)) (p a) y'‖₊ :=
        sum_le_sum fun y' _ ↦ by
          rw [coe_nnnorm, of_apply, Real.norm_of_nonneg (blockMajorant_nonneg _ _ _ _ _)]
          exact (sum_norm_le_blockMajorant p q A rfl y').trans (le_mul_of_one_le_left
            (blockMajorant_nonneg _ _ _ _ _) (by exact_mod_cast hw _ _))
    _ = ((∑ y', w (p a) y' * ‖(of (blockMajorant p q A)) (p a) y'‖₊ : ℝ≥0) : ℝ) := by
        push_cast; rfl
    _ ≤ blockMajorantNorm w p q A := by
        exact_mod_cast (sum_le_weightedRowNorm (p a)).trans (le_max_left _ _)

omit [Fintype l] in
open scoped Matrix.Norms.Operator in
/-- **The rows of the block majorant** are at most the block majorant norm, for weights at least
one. -/
theorem sum_blockMajorant_le_blockMajorantNorm (hw : ∀ y y', 1 ≤ w y y') (A : Matrix m n R)
    (y : Y) : ∑ y', blockMajorant p q A y y' ≤ blockMajorantNorm w p q A := by
  have h0 (X : Matrix m n R) : 0 ≤ ‖X‖ := norm_nonneg X
  simp only [blockMajorant_eq_blockNorm, blockMajorantNorm_eq_blockSchurNorm]
  exact sum_blockNorm_le_blockSchurNorm h0 hw p q A y

omit [Fintype l] in
open scoped Matrix.Norms.Operator in
/-- **The columns of the block majorant** are at most the block majorant norm, for weights at
least one. -/
theorem sum_blockMajorant_le_blockMajorantNorm' (hw : ∀ y y', 1 ≤ w y y') (A : Matrix m n R)
    (y' : Y) : ∑ y, blockMajorant p q A y y' ≤ blockMajorantNorm w p q A := by
  have h0 (X : Matrix m n R) : 0 ≤ ‖X‖ := norm_nonneg X
  simp only [blockMajorant_eq_blockNorm, blockMajorantNorm_eq_blockSchurNorm]
  exact sum_blockNorm_le_blockSchurNorm' h0 hw p q A y'

omit [Fintype l] in
/-- **A block-diagonal majorant bounds the norm**: if `|A|(y, y') ≤ c [y = y']` and the diagonal
weights are at most one, then `‖A‖_w ≤ c`. -/
theorem blockMajorantNorm_le_of_diag (hwd : ∀ y, w y y ≤ 1) {c : ℝ} (hc : 0 ≤ c)
    {A : Matrix m n R} (h : ∀ y y', blockMajorant p q A y y' ≤ c * (if y = y' then 1 else 0)) :
    (blockMajorantNorm w p q A : ℝ) ≤ c := by
  have hdiag : ∀ y y', (w y y' : ℝ) * ‖(of (blockMajorant p q A)) y y'‖ ≤
      c * (if y = y' then 1 else 0) := fun y y' ↦ by
    rw [of_apply, Real.norm_of_nonneg (blockMajorant_nonneg _ _ _ _ _)]
    by_cases hy : y = y'
    · subst hy
      rw [ite_eq_left rfl, mul_one]
      have h1 := h y y
      rw [ite_eq_left rfl, mul_one] at h1
      exact (mul_le_of_le_one_left (blockMajorant_nonneg _ _ _ _ _)
        (by exact_mod_cast hwd y)).trans h1
    · have h1 := h y y'
      rw [ite_eq_right hy, mul_zero] at h1 ⊢
      rw [le_antisymm h1 (blockMajorant_nonneg _ _ _ _ _), mul_zero]
  rw [blockMajorantNorm, ← Real.coe_toNNReal c hc, NNReal.coe_le_coe, weightedSchurNorm_le_iff]
  refine ⟨weightedRowNorm_le_iff.2 fun y ↦ ?_, weightedColNorm_le_iff.2 fun y' ↦ ?_⟩
  · rw [← NNReal.coe_le_coe, Real.coe_toNNReal c hc, NNReal.coe_sum]
    push_cast
    refine (sum_le_sum fun y' _ ↦ hdiag y y').trans (le_of_eq ?_)
    rw [← mul_sum, sum_ite_eq univ y, ite_eq_left (mem_univ _), mul_one]
  · rw [← NNReal.coe_le_coe, Real.coe_toNNReal c hc, NNReal.coe_sum]
    push_cast
    refine (sum_le_sum fun y _ ↦ hdiag y y').trans (le_of_eq ?_)
    rw [← mul_sum, sum_ite_eq' univ y', ite_eq_left (mem_univ _), mul_one]

end Seminormed

section Ring

variable [NormedRing R]

open scoped Matrix.Norms.Operator in
/-- **The block majorant norm is submultiplicative** for submultiplicative weights
(`Matrix.blockSchurNorm_mul_le`). -/
theorem blockMajorantNorm_mul_le (hw : ∀ i j k, w i k ≤ w i j * w j k) (p : l → Y) (q : m → Y)
    (r : n → Y) (A : Matrix l m R) (B : Matrix m n R) :
    blockMajorantNorm w p r (A * B) ≤ blockMajorantNorm w p q A * blockMajorantNorm w q r B := by
  have h0 (X : Matrix l n R) : 0 ≤ ‖X‖ := norm_nonneg X
  have hsum (X : Y → Matrix l n R) : ‖∑ y, X y‖ ≤ ∑ y, ‖X y‖ := norm_sum_le _ X
  have hmul (X : Matrix l m R) (X' : Matrix m n R) : ‖X * X'‖ ≤ ‖X‖ * ‖X'‖ :=
    linfty_opNorm_mul X X'
  simp only [blockMajorantNorm_eq_blockSchurNorm]
  exact blockSchurNorm_mul_le hw h0 hsum hmul p q r A B

/-- Multiplication by a scalar of norm at most one does not increase the block majorant norm. -/
theorem blockMajorantNorm_smul_le [NormOneClass R] {p : m → Y} {q : n → Y} {c : R}
    (hc : ‖c‖ ≤ 1) (A : Matrix m n R) :
    blockMajorantNorm w p q (c • A) ≤ blockMajorantNorm w p q A :=
  weightedSchurNorm_mono_of_nnnorm_le fun i j ↦ nnnorm_le_nnnorm_of_nonneg_of_le
    (blockMajorant_nonneg _ _ _ _ _) ((blockMajorant_smul_le p q c A i j).trans
      (mul_le_of_le_one_left (blockMajorant_nonneg _ _ _ _ _) hc))

/-- **The identity has block majorant norm at most one** when the diagonal weights are. -/
theorem blockMajorantNorm_one_le [NormOneClass R] [DecidableEq m] (hw : ∀ y, w y y ≤ 1)
    (p : m → Y) : blockMajorantNorm w p p (1 : Matrix m m R) ≤ 1 := by
  have h1 : ∀ y y', blockMajorant p p (1 : Matrix m m R) y y' ≤ if y = y' then 1 else 0 :=
    blockMajorant_one_le p
  have hdiag : ∀ y y', ‖(of (blockMajorant p p (1 : Matrix m m R))) y y'‖₊ ≤
      if y = y' then 1 else 0 := fun y y' ↦ by
    rw [← NNReal.coe_le_coe, coe_nnnorm, of_apply,
      Real.norm_of_nonneg (blockMajorant_nonneg _ _ _ _ _)]
    split_ifs with h
    · simpa [h] using h1 y y'
    · simpa [h] using h1 y y'
  refine max_le (weightedRowNorm_le_iff.2 fun y ↦ ?_) (weightedColNorm_le_iff.2 fun y' ↦ ?_)
  · rw [Finset.sum_eq_single y (fun y' _ hy' ↦ by
      have := hdiag y y'; rw [ite_eq_right (Ne.symm hy')] at this
      rw [nonpos_iff_eq_zero.1 this, mul_zero]) (by simp)]
    have := hdiag y y; rw [ite_eq_left rfl] at this
    exact (mul_le_mul' (hw y) this).trans (by rw [one_mul])
  · rw [Finset.sum_eq_single y' (fun y _ hy ↦ by
      have := hdiag y y'; rw [ite_eq_right hy] at this
      rw [nonpos_iff_eq_zero.1 this, mul_zero]) (by simp)]
    have := hdiag y' y'; rw [ite_eq_left rfl] at this
    exact (mul_le_mul' (hw y') this).trans (by rw [one_mul])

end Ring

section Field

variable {𝕜 : Type*} [NormedField 𝕜] [DecidableEq m] {p : m → Y}

/-- **A perturbation of the identity of block majorant norm below one is invertible**, for
weights at least one (the norm then dominates the `ℓ^∞` operator norm). -/
theorem isUnit_det_one_add_of_blockMajorantNorm_lt_one (hw : ∀ y y', 1 ≤ w y y')
    {X : Matrix m m 𝕜} (hX : blockMajorantNorm w p p X < 1) : IsUnit (1 + X).det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  obtain ⟨a₀, ha₀⟩ : ∃ a, v a ≠ 0 := by
    by_contra h
    exact hv0 (funext fun a ↦ not_not.1 fun ha ↦ h ⟨a, ha⟩)
  have : Nonempty m := ⟨a₀⟩
  obtain ⟨a, ha⟩ := Finite.exists_max fun a ↦ ‖v a‖
  have hva : 0 < ‖v a‖ := (norm_pos_iff.2 ha₀).trans_le (ha a₀)
  have heq : v a = -(X *ᵥ v) a := by
    have h := congrFun hv a
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.zero_apply] at h
    exact eq_neg_of_add_eq_zero_left h
  have hle : ‖v a‖ ≤ blockMajorantNorm w p p X * ‖v a‖ :=
    calc ‖v a‖ = ‖∑ b, X a b * v b‖ := by rw [heq, norm_neg]; rfl
      _ ≤ ∑ b, ‖X a b‖ * ‖v b‖ := (norm_sum_le _ _).trans (sum_le_sum fun b _ ↦ norm_mul_le _ _)
      _ ≤ ∑ b, ‖X a b‖ * ‖v a‖ :=
          sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (ha b) (norm_nonneg _)
      _ = (∑ b, ‖X a b‖) * ‖v a‖ := by rw [sum_mul]
      _ ≤ blockMajorantNorm w p p X * ‖v a‖ :=
          mul_le_mul_of_nonneg_right (sum_norm_le_blockMajorantNorm hw X a) (norm_nonneg _)
  have hX' : (blockMajorantNorm w p p X : ℝ) < 1 := by exact_mod_cast hX
  nlinarith

/-- **The Neumann bound in the block majorant norm**: `‖(1 + X)⁻¹‖ ≤ (1 - ‖X‖)⁻¹` for
`‖X‖ < 1`, weights at least one, at most one on the diagonal and submultiplicative. -/
theorem blockMajorantNorm_inv_one_add_le (hw1 : ∀ y y', 1 ≤ w y y') (hwd : ∀ y, w y y ≤ 1)
    (hw : ∀ i j k, w i k ≤ w i j * w j k) {X : Matrix m m 𝕜}
    (hX : blockMajorantNorm w p p X < 1) :
    (blockMajorantNorm w p p (1 + X)⁻¹ : ℝ) ≤ (1 - (blockMajorantNorm w p p X : ℝ))⁻¹ := by
  have hu := isUnit_det_one_add_of_blockMajorantNorm_lt_one hw1 hX
  have hYeq : (1 + X)⁻¹ = 1 - X * (1 + X)⁻¹ := by
    have h := Matrix.mul_nonsing_inv (1 + X) hu
    rw [Matrix.add_mul, Matrix.one_mul] at h
    rw [eq_sub_iff_add_eq, h]
  have h1 : blockMajorantNorm w p p (1 + X)⁻¹ ≤
      1 + blockMajorantNorm w p p X * blockMajorantNorm w p p (1 + X)⁻¹ := by
    conv_lhs => rw [hYeq]
    exact (blockMajorantNorm_sub_le _ _).trans (add_le_add (blockMajorantNorm_one_le hwd p)
      (blockMajorantNorm_mul_le hw p p p _ _))
  have h1' : (blockMajorantNorm w p p (1 + X)⁻¹ : ℝ) ≤
      1 + blockMajorantNorm w p p X * blockMajorantNorm w p p (1 + X)⁻¹ := by
    exact_mod_cast h1
  have hX' : (blockMajorantNorm w p p X : ℝ) < 1 := by exact_mod_cast hX
  rw [← one_div (1 - (blockMajorantNorm w p p X : ℝ)), le_div_iff₀ (by linarith)]
  nlinarith

/-- **Perturbation of an inverse in the block majorant norm**: if `‖V‖ ‖F⁻¹‖ ≤ 1/2` then `F + V`
is invertible and `‖(F + V)⁻¹‖ ≤ 2 ‖F⁻¹‖` ([TP1] (interacting-enlarged-inverse)). -/
theorem isUnit_det_add_and_blockMajorantNorm_inv_add_le (hw1 : ∀ y y', 1 ≤ w y y')
    (hwd : ∀ y, w y y ≤ 1) (hw : ∀ i j k, w i k ≤ w i j * w j k) {F V : Matrix m m 𝕜}
    (hF : IsUnit F.det) (hV : blockMajorantNorm w p p V * blockMajorantNorm w p p F⁻¹ ≤ 1 / 2) :
    IsUnit (F + V).det ∧ blockMajorantNorm w p p (F + V)⁻¹ ≤ 2 * blockMajorantNorm w p p F⁻¹ := by
  set X := F⁻¹ * V with hXdef
  have hFV : F + V = F * (1 + X) := by
    rw [Matrix.mul_add, Matrix.mul_one, hXdef, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv F hF,
      Matrix.one_mul]
  have hXn : blockMajorantNorm w p p X ≤ 1 / 2 :=
    (blockMajorantNorm_mul_le hw p p p _ _).trans (by rw [mul_comm]; exact hV)
  have hX1 : blockMajorantNorm w p p X < 1 := hXn.trans_lt (by norm_num)
  have hu := isUnit_det_one_add_of_blockMajorantNorm_lt_one hw1 hX1
  have hdet : IsUnit (F + V).det := by rw [hFV, Matrix.det_mul]; exact hF.mul hu
  refine ⟨hdet, ?_⟩
  have hinv : (F + V)⁻¹ = (1 + X)⁻¹ * F⁻¹ := by rw [hFV, Matrix.mul_inv_rev]
  have h2 := blockMajorantNorm_inv_one_add_le hw1 hwd hw hX1
  have hXn' : (blockMajorantNorm w p p X : ℝ) ≤ 1 / 2 := by exact_mod_cast hXn
  have h2' : (blockMajorantNorm w p p (1 + X)⁻¹ : ℝ) ≤ 2 := by
    refine h2.trans ?_
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  rw [hinv, ← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_ofNat]
  refine (NNReal.coe_le_coe.2 (blockMajorantNorm_mul_le hw p p p _ _)).trans ?_
  rw [NNReal.coe_mul]
  exact mul_le_mul_of_nonneg_right h2' (NNReal.coe_nonneg _)

end Field

end Norm

end Matrix
