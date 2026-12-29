/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.BlockMajorant
public import GibbsMeasure.Mathlib.Analysis.Matrix.SchurTest
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix
public import GibbsMeasure.Mathlib.Analysis.Matrix.Coercive

/-!
# The block Schur test for the `ℓ²` operator norm

For the `ℓ²` operator norm on `Matrix m n 𝕜` (scope `Matrix.Norms.L2Operator`), the block norm
`Matrix.blockNorm p q A y y' = ‖1_y A 1_{y'}‖` is the Hilbert operator norm of the block `A_{yy'}`
between the fibres of `q` and `p`, and the block Schur norm `Matrix.blockSchurNorm (expWeight b D)`
is the norm `𝒩_b` of rs17 (25.3). This file proves the `ℓ²` instances of the generic block rules
of `Mathlib/Analysis/Matrix/BlockMajorant.lean` and the block Schur test.

## Main results

* `Matrix.l2_blockNorm_mul_le`, `Matrix.l2_blockNorm_conjTranspose`, `Matrix.l2_blockNorm_add_le`:
  `|A B|(y, y'') ≤ ∑_{y'} |A|(y, y') |B|(y', y'')`, `|Aᴴ|(y', y) = |A|(y, y')`, subadditivity
  (instances of `Matrix.blockNorm_mul_le`, `Matrix.blockNorm_conjTranspose`).
* `Matrix.l2_blockSchurNorm_mul_le`, `Matrix.l2_blockSchurNorm_conjTranspose`,
  `Matrix.l2_blockSchurNorm_add_le`: `𝒩_b(A B) ≤ 𝒩_b(A) 𝒩_b(B)` for submultiplicative weights,
  `𝒩_{wᵀ}(Aᴴ) = 𝒩_w(A)`.
* **The block Schur test** (rs17 (25.3)):
  `Matrix.sum_norm_sq_mulVec_le_of_blockNorm_row_col_sum_le`,
  `Matrix.l2_opNorm_le_sqrt_mul_of_blockNorm_row_col_sum_le`. If the block row sums
  `∑_{y'} ‖A_{yy'}‖` are at most `R` and the block column sums at most `C`, then `‖A‖ ≤ √(R C)`.
  The proof is the scalar Schur test (`Matrix.sum_norm_sq_mulVec_le_of_row_col_sum_le`) applied
  to the real matrix of block norms and the vector of block norms of `v`; the block norms are
  never replaced by sums of entries.
* `Matrix.l2_opNorm_le_blockSchurNorm`: `‖A‖ ≤ 𝒩_w(A)` for weights `w ≥ 1`.
* **Block norms are localized form norms**: `Matrix.norm_star_dotProduct_mulVec_le_l2_blockNorm`
  (`‖⟨g, A f⟩‖ ≤ |A|(y, y') ‖g‖ ‖f‖` for `g` supported on block `y` and `f` on block `y'`) and
  conversely `Matrix.l2_blockNorm_le_of_norm_star_dotProduct_mulVec_le`: the `L²` localization
  estimates of a Green function (Combes–Thomas in `L²`) are block norm bounds.
* `Matrix.l2_blockNorm_diagonal_mul_le`, `Matrix.l2_blockNorm_mul_diagonal_le`: a diagonal bounded
  by `σ` on a block row (column) scales the block norms by `σ`.
* `Matrix.l2_blockNorm_le_l2_opNorm` (`|A|(y, y') ≤ ‖A‖`), `Matrix.l2_blockNorm_sum_le`,
  `Matrix.l2_blockNorm_eq_zero_of_apply_eq_zero`.
* `Matrix.l2_blockSchurNorm_le_of_sum_mul_le`, `Matrix.l2_blockSchurNorm_expWeight_le_of_le`: the
  block Schur norm from weighted block rows and columns, and from exponential block decay with
  summable tails on the occupied blocks (the counting step of rs17 (25.5)).
* `Matrix.l2_blockSchurNorm_le_of_injective`: relabelling the blocks injectively does not
  increase the block Schur norm (a norm over a pseudometric space of row labels and corners
  restricts to the corners, rs17 §25.3).
* `Matrix.l2_blockSchurNorm_one_le`, `Matrix.l2_blockSchurNorm_sub_le`,
  `Matrix.l2_blockSchurNorm_mul_mul_conjTranspose_le` (`𝒩(B J Bᴴ) ≤ 𝒩(B)² 𝒩(J)`, rs17 (25.7)), and
  `Matrix.mul_diagonal_inv_mul_conjTranspose_eq` (a self-adjoint rescaling of the middle
  coordinates leaves `X K Xᴴ` invariant, rs17 (25.6)).

Searched (pin `d13f23b7`): Mathlib has the `ℓ²` operator norm of matrices
(`Matrix.l2_opNorm_mul`, `Matrix.l2_opNorm_conjTranspose`) and no block or Schur bound for it.

## References

* rs17 `solution-r7.md`, §25.2, (25.3)–(25.7).
* [TP1] *Terminal measure and pressure*, §6, (interacting-operator-majorants).
-/

@[expose] public section

open Finset
open scoped NNReal Matrix.Norms.L2Operator

namespace Matrix

variable {Y l m n 𝕜 : Type*} [Fintype l] [Fintype m] [Fintype n] [DecidableEq Y] [RCLike 𝕜]

section Rules

variable [DecidableEq n]

/-- **The block Schur product rule for the `ℓ²` operator norm.** -/
theorem l2_blockNorm_mul_le [Fintype Y] [DecidableEq m] (p : l → Y) (q : m → Y) (r : n → Y)
    (A : Matrix l m 𝕜) (B : Matrix m n 𝕜) (y y'' : Y) :
    blockNorm p r (A * B) y y'' ≤ ∑ y', blockNorm p q A y y' * blockNorm q r B y' y'' := by
  have hsum (X : Y → Matrix l n 𝕜) : ‖∑ y, X y‖ ≤ ∑ y, ‖X y‖ := norm_sum_le _ X
  have hmul (X : Matrix l m 𝕜) (X' : Matrix m n 𝕜) : ‖X * X'‖ ≤ ‖X‖ * ‖X'‖ := l2_opNorm_mul X X'
  exact blockNorm_mul_le hsum hmul p q r A B y y''

/-- **The block adjoint rule for the `ℓ²` operator norm.** -/
theorem l2_blockNorm_conjTranspose [DecidableEq m] (p : m → Y) (q : n → Y) (A : Matrix m n 𝕜)
    (y y' : Y) : blockNorm q p Aᴴ y' y = blockNorm p q A y y' := by
  have hstar (X : Matrix m n 𝕜) : ‖Xᴴ‖ = ‖X‖ := l2_opNorm_conjTranspose X
  exact blockNorm_conjTranspose hstar p q A y y'

theorem l2_blockNorm_add_le (p : m → Y) (q : n → Y) (A B : Matrix m n 𝕜) (y y' : Y) :
    blockNorm p q (A + B) y y' ≤ blockNorm p q A y y' + blockNorm p q B y y' := by
  have hadd (X X' : Matrix m n 𝕜) : ‖X + X'‖ ≤ ‖X‖ + ‖X'‖ := norm_add_le X X'
  exact blockNorm_add_le hadd p q A B y y'

variable [Fintype Y] {w : Y → Y → ℝ≥0}

/-- The `ℓ²` block Schur product rule for compatible, possibly different weights. -/
theorem l2_blockSchurNorm_mul_le [DecidableEq m] {w₂ w₃ : Y → Y → ℝ≥0}
    (hw : ∀ i j k, w i k ≤ w₂ i j * w₃ j k)
    (p : l → Y) (q : m → Y) (r : n → Y) (A : Matrix l m 𝕜) (B : Matrix m n 𝕜) :
    blockSchurNorm w p r (A * B) ≤ blockSchurNorm w₂ p q A * blockSchurNorm w₃ q r B := by
  have h0 (X : Matrix l n 𝕜) : 0 ≤ ‖X‖ := norm_nonneg X
  have hsum (X : Y → Matrix l n 𝕜) : ‖∑ y, X y‖ ≤ ∑ y, ‖X y‖ := norm_sum_le _ X
  have hmul (X : Matrix l m 𝕜) (X' : Matrix m n 𝕜) : ‖X * X'‖ ≤ ‖X‖ * ‖X'‖ := l2_opNorm_mul X X'
  exact blockSchurNorm_mul_le hw h0 hsum hmul p q r A B

/-- **The `ℓ²` block Schur norm of the adjoint**: `𝒩_{wᵀ}(Aᴴ) = 𝒩_w(A)`. -/
theorem l2_blockSchurNorm_conjTranspose [DecidableEq m] (p : m → Y) (q : n → Y)
    (A : Matrix m n 𝕜) : blockSchurNorm (fun y y' ↦ w y' y) q p Aᴴ = blockSchurNorm w p q A := by
  have hstar (X : Matrix m n 𝕜) : ‖Xᴴ‖ = ‖X‖ := l2_opNorm_conjTranspose X
  exact blockSchurNorm_conjTranspose hstar p q A

theorem l2_blockSchurNorm_add_le (p : m → Y) (q : n → Y) (A B : Matrix m n 𝕜) :
    blockSchurNorm w p q (A + B) ≤ blockSchurNorm w p q A + blockSchurNorm w p q B := by
  have h0 (X : Matrix m n 𝕜) : 0 ≤ ‖X‖ := norm_nonneg X
  have hadd (X X' : Matrix m n 𝕜) : ‖X + X'‖ ≤ ‖X‖ + ‖X'‖ := norm_add_le X X'
  exact blockSchurNorm_add_le h0 hadd p q A B

theorem l2_blockSchurNorm_neg (p : m → Y) (q : n → Y) (A : Matrix m n 𝕜) :
    blockSchurNorm w p q (-A) = blockSchurNorm w p q A := by
  have h : blockNorm p q (-A) = blockNorm p q A := funext fun y ↦ funext fun y' ↦
    blockNorm_neg (fun X : Matrix m n 𝕜 ↦ norm_neg X) p q A y y'
  rw [blockSchurNorm, blockSchurNorm, h]

theorem l2_blockSchurNorm_sub_le (p : m → Y) (q : n → Y) (A B : Matrix m n 𝕜) :
    blockSchurNorm w p q (A - B) ≤ blockSchurNorm w p q A + blockSchurNorm w p q B := by
  rw [sub_eq_add_neg]
  exact (l2_blockSchurNorm_add_le p q A (-B)).trans_eq (by rw [l2_blockSchurNorm_neg])

/-- **The block Schur norm of `B J Bᴴ`** (rs17 (25.7)): for a symmetric submultiplicative weight,
`𝒩_w(B J Bᴴ) ≤ 𝒩_w(B)² 𝒩_w(J)`. -/
theorem l2_blockSchurNorm_mul_mul_conjTranspose_le [DecidableEq m]
    (hw : ∀ i j k, w i k ≤ w i j * w j k) (hsymm : ∀ y y', w y y' = w y' y) (p : m → Y)
    (q : n → Y) (B : Matrix m n 𝕜) (J : Matrix n n 𝕜) :
    blockSchurNorm w p p (B * J * Bᴴ) ≤ blockSchurNorm w p q B ^ 2 * blockSchurNorm w q q J := by
  have hT : blockSchurNorm w q p Bᴴ = blockSchurNorm w p q B := by
    have h := l2_blockSchurNorm_conjTranspose (w := w) p q B
    rwa [show (fun y y' ↦ w y' y) = w from funext fun y ↦ funext fun y' ↦ (hsymm y y').symm]
      at h
  calc blockSchurNorm w p p (B * J * Bᴴ)
      ≤ blockSchurNorm w p q (B * J) * blockSchurNorm w q p Bᴴ :=
        l2_blockSchurNorm_mul_le hw p q p (B * J) Bᴴ
    _ ≤ blockSchurNorm w p q B * blockSchurNorm w q q J * blockSchurNorm w p q B := by
        rw [hT]
        exact mul_le_mul_of_nonneg_right (l2_blockSchurNorm_mul_le hw p q q B J) (zero_le)
    _ = blockSchurNorm w p q B ^ 2 * blockSchurNorm w q q J := by ring

end Rules

section Rescaling

variable [DecidableEq m]

omit [Fintype l] [Fintype n] [DecidableEq Y] in
/-- **A self-adjoint rescaling of the middle coordinates leaves `X K Xᴴ` invariant**: for
nonvanishing `d` with `star d = d`, `(X d⁻¹) (d K d) (X d⁻¹)ᴴ = X K Xᴴ`. -/
theorem mul_diagonal_inv_mul_conjTranspose_eq (X : Matrix l m 𝕜) (K : Matrix m m 𝕜)
    {d : m → 𝕜} (hd : ∀ i, d i ≠ 0) (hstar : ∀ i, star (d i) = d i) :
    X * diagonal (fun i ↦ (d i)⁻¹) * (diagonal d * K * diagonal d) *
        (X * diagonal (fun i ↦ (d i)⁻¹))ᴴ = X * K * Xᴴ := by
  have h1 : diagonal (fun i ↦ (d i)⁻¹) * diagonal d = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun i ↦ inv_mul_cancel₀ (hd i))
  have h2 : diagonal d * diagonal (fun i ↦ (d i)⁻¹) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun i ↦ mul_inv_cancel₀ (hd i))
  have h3 : (diagonal (fun i ↦ (d i)⁻¹))ᴴ = diagonal (fun i ↦ (d i)⁻¹) := by
    rw [diagonal_conjTranspose]
    exact congrArg diagonal (funext fun i ↦ by rw [Pi.star_apply, star_inv₀, hstar])
  rw [conjTranspose_mul, h3]
  calc X * diagonal (fun i ↦ (d i)⁻¹) * (diagonal d * K * diagonal d) *
        (diagonal (fun i ↦ (d i)⁻¹) * Xᴴ)
      = X * (diagonal (fun i ↦ (d i)⁻¹) * diagonal d) * K *
          (diagonal d * diagonal (fun i ↦ (d i)⁻¹)) * Xᴴ := by
        simp only [Matrix.mul_assoc]
    _ = X * K * Xᴴ := by rw [h1, h2, Matrix.mul_one, Matrix.mul_one]

end Rescaling

section SchurTest

variable [DecidableEq n] [Fintype Y]

/-- The existing masked blocks are an operator-valued kernel, whose absolute
Schur norm is exactly the block Schur norm. No entrywise colour sum occurs. -/
theorem weightedSchurNorm_blockIndicator (w : Y → Y → ℝ≥0) (p : m → Y) (q : n → Y)
    (A : Matrix m n 𝕜) :
    weightedSchurNorm w (blockIndicator p q A) = blockSchurNorm w p q A := by
  have hnorm (y z : Y) : ‖blockIndicator p q A y z‖₊ =
      ‖(of (blockNorm p q A)) y z‖₊ := by
    apply NNReal.eq
    simp only [coe_nnnorm, of_apply, blockNorm, norm_norm]
  simp only [blockSchurNorm, weightedSchurNorm, weightedRowNorm, weightedColNorm, hnorm]

omit [Fintype Y] in
/-- **The `ℓ²` norm of a block applied to a vector**: the rows of `1_y A 1_{y'} v` have square
sum at most `|A|(y, y')² ∑_{q b = y'} ‖v b‖²`. -/
theorem sum_norm_sq_blockIndicator_mulVec_le (p : m → Y) (q : n → Y) (A : Matrix m n 𝕜)
    (v : n → 𝕜) (y y' : Y) :
    ∑ a, ‖(blockIndicator p q A y y' *ᵥ v) a‖ ^ 2 ≤
      blockNorm p q A y y' ^ 2 * ∑ b ∈ univ.filter (fun b ↦ q b = y'), ‖v b‖ ^ 2 := by
  rw [blockIndicator_mulVec_eq, blockNorm, sum_filter]
  refine (sum_norm_mulVec_sq_le _ _).trans (le_of_eq ?_)
  congr 1
  exact sum_congr rfl fun b _ ↦ by split_ifs <;> simp

/-- The norm on one output fibre is bounded by the sum of the block norms
against the input fibre norms. No multiplicity of a fibre is charged. -/
theorem sqrt_sum_norm_sq_mulVec_fiber_le (p : m → Y) (q : n → Y)
    (A : Matrix m n 𝕜) (v : n → 𝕜) (y : Y) :
    √(∑ a ∈ univ.filter (fun a ↦ p a = y), ‖(A *ᵥ v) a‖ ^ 2) ≤
      ∑ y', blockNorm p q A y y' *
        √(∑ b ∈ univ.filter (fun b ↦ q b = y'), ‖v b‖ ^ 2) := by
  let V : Y → ℝ := fun y' ↦ √(∑ b ∈ univ.filter (fun b ↦ q b = y'), ‖v b‖ ^ 2)
  let w : Y → EuclideanSpace 𝕜 m :=
    fun y' ↦ WithLp.toLp 2 (blockIndicator p q A y y' *ᵥ v)
  have hnorm (y' : Y) : ‖w y'‖ ≤ blockNorm p q A y y' * V y' := by
    dsimp only [w, V]
    rw [EuclideanSpace.norm_eq,
      ← Real.sqrt_sq (show 0 ≤ blockNorm p q A y y' from norm_nonneg _),
      ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt (sum_norm_sq_blockIndicator_mulVec_le p q A v y y')
  have hsum : ∑ a ∈ univ.filter (fun a ↦ p a = y), ‖(A *ᵥ v) a‖ ^ 2 =
      ∑ a, ‖(∑ y', w y') a‖ ^ 2 := by
    rw [sum_filter]
    refine sum_congr rfl fun a _ ↦ ?_
    simp only [w, WithLp.ofLp_sum, Finset.sum_apply]
    split_ifs with ha
    · rw [mulVec_apply_eq_sum_blockIndicator_mulVec p q A v ha]
    · rw [sum_eq_zero fun y' _ ↦ blockIndicator_mulVec_apply_of_ne p q A v ha,
        norm_zero, sq, zero_mul]
  rw [hsum, ← EuclideanSpace.norm_eq]
  exact (norm_sum_le _ _).trans (sum_le_sum fun y' _ ↦ hnorm y')

/-- An exponentially weighted block Schur bound preserves exponential
pointwise decay of the input fibre norms, at the same rate. -/
theorem sqrt_sum_norm_sq_mulVec_fiber_le_exp (p : m → Y) (q : n → Y)
    (A : Matrix m n 𝕜) {D : Y → Y → ℝ} (htri : ∀ x y z, D x z ≤ D x y + D y z)
    {r B M : ℝ} (hr : 0 ≤ r) (hM : 0 ≤ M)
    (hA : (blockSchurNorm (expWeight r D) p q A : ℝ) ≤ B)
    (v : n → 𝕜) (c : Y)
    (hv : ∀ y, √(∑ b ∈ univ.filter (fun b ↦ q b = y), ‖v b‖ ^ 2) ≤
      Real.exp (-(r * D y c)) * M) (y : Y) :
    √(∑ a ∈ univ.filter (fun a ↦ p a = y), ‖(A *ᵥ v) a‖ ^ 2) ≤
      B * Real.exp (-(r * D y c)) * M := by
  have he (z : Y) : Real.exp (-(r * D z c)) ≤
      Real.exp (r * D y z) * Real.exp (-(r * D y c)) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith only [mul_le_mul_of_nonneg_left (htri y z c) hr]
  refine (sqrt_sum_norm_sq_mulVec_fiber_le p q A v y).trans ?_
  calc
    _ ≤ ∑ z, blockNorm p q A y z *
        (Real.exp (r * D y z) * Real.exp (-(r * D y c)) * M) := by
      exact sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left
        ((hv z).trans (mul_le_mul_of_nonneg_right (he z) hM)) (norm_nonneg _)
    _ = (∑ z, Real.exp (r * D y z) * blockNorm p q A y z) *
        Real.exp (-(r * D y c)) * M := by
      simp only [sum_mul]
      exact sum_congr rfl fun z _ ↦ by ring
    _ ≤ B * Real.exp (-(r * D y c)) * M := by
      apply mul_le_mul_of_nonneg_right _ hM
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      simpa only [coe_expWeight] using
        (sum_mul_blockNorm_le_blockSchurNorm norm_nonneg p q A y).trans hA

/-- **The block Schur test, squared** (rs17 (25.3)): block row sums at most `R` and block column
sums at most `C` give `∑ ‖(A v) i‖² ≤ R C ∑ ‖v j‖²`. -/
theorem sum_norm_sq_mulVec_le_of_blockNorm_row_col_sum_le {p : m → Y} {q : n → Y}
    {A : Matrix m n 𝕜} {R C : ℝ} (hR0 : 0 ≤ R) (hR : ∀ y, ∑ y', blockNorm p q A y y' ≤ R)
    (hC : ∀ y', ∑ y, blockNorm p q A y y' ≤ C) (v : n → 𝕜) :
    ∑ i, ‖(A *ᵥ v) i‖ ^ 2 ≤ R * C * ∑ j, ‖v j‖ ^ 2 := by
  have h0 (y y' : Y) : 0 ≤ blockNorm p q A y y' := norm_nonneg _
  set V : Y → ℝ := fun y' ↦ √(∑ b ∈ univ.filter (fun b ↦ q b = y'), ‖v b‖ ^ 2) with hV
  have hrow (y : Y) : √(∑ a ∈ univ.filter (fun a ↦ p a = y), ‖(A *ᵥ v) a‖ ^ 2) ≤
      ∑ y', blockNorm p q A y y' * V y' :=
    sqrt_sum_norm_sq_mulVec_fiber_le p q A v y
  -- the scalar Schur test for the matrix of block norms
  have hM := sum_norm_sq_mulVec_le_of_row_col_sum_le (𝕜 := ℝ) (A := of (blockNorm p q A)) hR0
    (fun y ↦ by simpa only [of_apply, Real.norm_of_nonneg (h0 _ _)] using hR y)
    (fun y' ↦ by simpa only [of_apply, Real.norm_of_nonneg (h0 _ _)] using hC y') V
  calc ∑ i, ‖(A *ᵥ v) i‖ ^ 2
      = ∑ y, ∑ a ∈ univ.filter (fun a ↦ p a = y), ‖(A *ᵥ v) a‖ ^ 2 :=
        (sum_fiberwise_of_maps_to (fun a _ ↦ mem_univ (p a)) _).symm
    _ ≤ ∑ y, ‖(of (blockNorm p q A) *ᵥ V) y‖ ^ 2 := sum_le_sum fun y _ ↦ by
        have hs := Real.sq_sqrt (sum_nonneg fun a (_ : a ∈ univ.filter (fun a ↦ p a = y)) ↦
          sq_nonneg ‖(A *ᵥ v) a‖)
        rw [← hs, Real.norm_eq_abs, sq_abs]
        refine pow_le_pow_left₀ (Real.sqrt_nonneg _) ((hrow y).trans (le_of_eq ?_)) 2
        simp [mulVec, dotProduct]
    _ ≤ R * C * ∑ y', ‖V y'‖ ^ 2 := hM
    _ = R * C * ∑ j, ‖v j‖ ^ 2 := by
        congr 1
        rw [← sum_fiberwise_of_maps_to (fun b _ ↦ mem_univ (q b)) (fun b ↦ ‖v b‖ ^ 2)]
        refine sum_congr rfl fun y' _ ↦ ?_
        rw [Real.norm_eq_abs, sq_abs, hV, Real.sq_sqrt (sum_nonneg fun b _ ↦ sq_nonneg _)]

omit [DecidableEq n] [Fintype Y] in
/-- **A block reads the localized form**: for `g` supported on the rows of block `y` and `f` on
the columns of block `y'`, `⟨g, (1_y A 1_{y'}) f⟩ = ⟨g, A f⟩`. -/
theorem star_dotProduct_blockIndicator_mulVec {p : m → Y} {q : n → Y} (A : Matrix m n 𝕜)
    {y y' : Y} {g : m → 𝕜} {f : n → 𝕜} (hg : ∀ a, g a ≠ 0 → p a = y)
    (hf : ∀ b, f b ≠ 0 → q b = y') :
    star g ⬝ᵥ (blockIndicator p q A y y' *ᵥ f) = star g ⬝ᵥ (A *ᵥ f) := by
  simp only [dotProduct, mulVec, blockIndicator_apply, Pi.star_apply]
  refine sum_congr rfl fun a _ ↦ ?_
  by_cases ha : g a = 0
  · simp [ha]
  · congr 1
    refine sum_congr rfl fun b _ ↦ ?_
    by_cases hb : f b = 0
    · simp [hb]
    · rw [ite_eq_left ⟨hg a ha, hf b hb⟩]

omit [Fintype Y] in
/-- **The localized form is bounded by the block norm**: for `g` supported on the rows of block
`y` and `f` on the columns of block `y'`, `‖⟨g, A f⟩‖ ≤ |A|(y, y') ‖g‖ ‖f‖`. -/
theorem norm_star_dotProduct_mulVec_le_l2_blockNorm {p : m → Y} {q : n → Y} (A : Matrix m n 𝕜)
    {y y' : Y} {g : m → 𝕜} {f : n → 𝕜} (hg : ∀ a, g a ≠ 0 → p a = y)
    (hf : ∀ b, f b ≠ 0 → q b = y') :
    ‖star g ⬝ᵥ (A *ᵥ f)‖ ≤
      blockNorm p q A y y' * (√(∑ a, ‖g a‖ ^ 2) * √(∑ b, ‖f b‖ ^ 2)) := by
  rw [← star_dotProduct_blockIndicator_mulVec A hg hf, blockNorm]
  set X := blockIndicator p q A y y'
  calc ‖star g ⬝ᵥ (X *ᵥ f)‖ ≤ ∑ a, ‖g a‖ * ‖(X *ᵥ f) a‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun a _ ↦ ?_))
        rw [Pi.star_apply, norm_mul, norm_star]
    _ ≤ √(∑ a, ‖g a‖ ^ 2) * √(∑ a, ‖(X *ᵥ f) a‖ ^ 2) := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ √(∑ a, ‖g a‖ ^ 2) * (‖X‖ * √(∑ b, ‖f b‖ ^ 2)) := by
        gcongr
        rw [← Real.sqrt_sq (norm_nonneg X), ← Real.sqrt_mul (sq_nonneg _)]
        exact Real.sqrt_le_sqrt (sum_norm_mulVec_sq_le X f)
    _ = ‖X‖ * (√(∑ a, ‖g a‖ ^ 2) * √(∑ b, ‖f b‖ ^ 2)) := by ring

omit [Fintype Y] in
/-- **Localized form bounds are block norm bounds**: if `‖⟨g, A f⟩‖ ≤ c ‖g‖ ‖f‖` for all `g`
supported on the rows of block `y` and `f` on the columns of block `y'`, then `|A|(y, y') ≤ c`. -/
theorem l2_blockNorm_le_of_norm_star_dotProduct_mulVec_le {p : m → Y} {q : n → Y}
    {A : Matrix m n 𝕜} {y y' : Y} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ (g : m → 𝕜) (f : n → 𝕜), (∀ a, g a ≠ 0 → p a = y) → (∀ b, f b ≠ 0 → q b = y') →
      ‖star g ⬝ᵥ (A *ᵥ f)‖ ≤ c * (√(∑ a, ‖g a‖ ^ 2) * √(∑ b, ‖f b‖ ^ 2))) :
    blockNorm p q A y y' ≤ c := by
  rw [blockNorm]
  refine l2_opNorm_le_of_sum_norm_mulVec_sq_le hc fun f ↦ ?_
  set X := blockIndicator p q A y y'
  set f' : n → 𝕜 := fun b ↦ if q b = y' then f b else 0 with hf'def
  have hg : ∀ a, (X *ᵥ f) a ≠ 0 → p a = y := fun a ha ↦ by
    by_contra hpa
    exact ha (blockIndicator_mulVec_apply_of_ne p q A f hpa)
  have hf' : ∀ b, f' b ≠ 0 → q b = y' := fun b hb ↦ by
    by_contra hqb
    exact hb (by simp [hf'def, hqb])
  have hgf : X *ᵥ f = X *ᵥ f' := blockIndicator_mulVec_eq p q A f y y'
  have hG : ∑ a, ‖(X *ᵥ f) a‖ ^ 2 = RCLike.re (star (X *ᵥ f) ⬝ᵥ (A *ᵥ f')) := by
    rw [← star_dotProduct_blockIndicator_mulVec A hg hf', ← hgf, re_star_dotProduct_self]
  have hF : ∑ b, ‖f' b‖ ^ 2 ≤ ∑ b, ‖f b‖ ^ 2 :=
    sum_le_sum fun b _ ↦ by by_cases hb : q b = y' <;> simp [hf'def, hb]
  set G := √(∑ a, ‖(X *ᵥ f) a‖ ^ 2) with hGdef
  set F := √(∑ b, ‖f b‖ ^ 2) with hFdef
  have hG0 : 0 ≤ G := Real.sqrt_nonneg _
  have hGsq : G ^ 2 = ∑ a, ‖(X *ᵥ f) a‖ ^ 2 := Real.sq_sqrt (sum_nonneg fun _ _ ↦ by positivity)
  have h1 : G ^ 2 ≤ c * (G * F) := by
    rw [hGsq, hG]
    refine (RCLike.re_le_norm _).trans ((h _ f' hg hf').trans ?_)
    gcongr
    exact Real.sqrt_le_sqrt hF
  have hGF : G ≤ c * F := by
    rcases hG0.lt_or_eq with hGpos | hG00
    · refine le_of_mul_le_mul_left ?_ hGpos
      nlinarith
    · rw [← hG00]
      positivity
  rw [← hGsq, ← Real.sq_sqrt (sum_nonneg fun b (_ : b ∈ univ) ↦ sq_nonneg ‖f b‖), ← hFdef,
    ← mul_pow]
  exact pow_le_pow_left₀ hG0 hGF 2

omit [Fintype Y] in
/-- **A diagonal on the left scales the block rows**: if `‖s a‖ ≤ σ` on the rows of block `y`,
then `|diag(s) A|(y, y') ≤ σ |A|(y, y')`. -/
theorem l2_blockNorm_diagonal_mul_le [DecidableEq m] {p : m → Y} {q : n → Y}
    (A : Matrix m n 𝕜) {s : m → 𝕜} {σ : ℝ} (hσ : 0 ≤ σ) {y y' : Y}
    (hs : ∀ a, p a = y → ‖s a‖ ≤ σ) :
    blockNorm p q (diagonal s * A) y y' ≤ σ * blockNorm p q A y y' := by
  set s' : m → 𝕜 := fun a ↦ if p a = y then s a else 0 with hs'
  have he : blockIndicator p q (diagonal s * A) y y' =
      diagonal s' * blockIndicator p q A y y' := by
    rw [blockIndicator_diagonal_mul]
    ext a b
    simp only [diagonal_mul, hs', blockIndicator_apply]
    by_cases ha : p a = y <;> simp [ha]
  rw [blockNorm, he, blockNorm]
  refine (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg hσ).2 fun a ↦ ?_
  by_cases ha : p a = y
  · simp only [hs', ha, ↓reduceIte]
    exact hs a ha
  · simp [hs', ha, hσ]

omit [Fintype Y] in
/-- **A diagonal on the right scales the block columns**: if `‖s b‖ ≤ σ` on the columns of block
`y'`, then `|A diag(s)|(y, y') ≤ σ |A|(y, y')`. -/
theorem l2_blockNorm_mul_diagonal_le {p : m → Y} {q : n → Y} (A : Matrix m n 𝕜) {s : n → 𝕜}
    {σ : ℝ} (hσ : 0 ≤ σ) {y y' : Y} (hs : ∀ b, q b = y' → ‖s b‖ ≤ σ) :
    blockNorm p q (A * diagonal s) y y' ≤ σ * blockNorm p q A y y' := by
  set s' : n → 𝕜 := fun b ↦ if q b = y' then s b else 0 with hs'
  have he : blockIndicator p q (A * diagonal s) y y' =
      blockIndicator p q A y y' * diagonal s' := by
    rw [blockIndicator_mul_diagonal]
    ext a b
    simp only [mul_diagonal, hs', blockIndicator_apply]
    by_cases hb : q b = y' <;> simp [hb]
  rw [blockNorm, he, blockNorm, mul_comm σ]
  refine (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg hσ).2 fun b ↦ ?_
  by_cases hb : q b = y'
  · simp only [hs', hb, ↓reduceIte]
    exact hs b hb
  · simp [hs', hb, hσ]

/-- **The block Schur test** (rs17 (25.3)): block row sums at most `R` and block column sums at
most `C` bound the `ℓ²` operator norm, `‖A‖ ≤ √(R C)`. -/
theorem l2_opNorm_le_sqrt_mul_of_blockNorm_row_col_sum_le {p : m → Y} {q : n → Y}
    {A : Matrix m n 𝕜} {R C : ℝ} (hR0 : 0 ≤ R) (hC0 : 0 ≤ C)
    (hR : ∀ y, ∑ y', blockNorm p q A y y' ≤ R) (hC : ∀ y', ∑ y, blockNorm p q A y y' ≤ C) :
    ‖A‖ ≤ √(R * C) :=
  l2_opNorm_le_of_sum_norm_mulVec_sq_le (Real.sqrt_nonneg _) fun v ↦ by
    rw [Real.sq_sqrt (mul_nonneg hR0 hC0)]
    exact sum_norm_sq_mulVec_le_of_blockNorm_row_col_sum_le hR0 hR hC v

/-- **The `ℓ²` operator norm is at most the block Schur norm** for weights at least one:
`‖A‖ ≤ 𝒩_w(A)`. -/
theorem l2_opNorm_le_blockSchurNorm {w : Y → Y → ℝ≥0} (hw : ∀ y y', 1 ≤ w y y') (p : m → Y)
    (q : n → Y) (A : Matrix m n 𝕜) : ‖A‖ ≤ blockSchurNorm w p q A := by
  have h0 (X : Matrix m n 𝕜) : 0 ≤ ‖X‖ := norm_nonneg X
  refine (l2_opNorm_le_sqrt_mul_of_blockNorm_row_col_sum_le (NNReal.coe_nonneg _)
    (NNReal.coe_nonneg _) (sum_blockNorm_le_blockSchurNorm h0 hw p q A)
    (sum_blockNorm_le_blockSchurNorm' h0 hw p q A)).trans ?_
  rw [Real.sqrt_mul_self (NNReal.coe_nonneg _)]

omit [Fintype Y] in
/-- **A block is at most the whole matrix**: `|A|(y, y') ≤ ‖A‖`. -/
theorem l2_blockNorm_le_l2_opNorm (p : m → Y) (q : n → Y) (A : Matrix m n 𝕜) (y y' : Y) :
    blockNorm p q A y y' ≤ ‖A‖ :=
  l2_blockNorm_le_of_norm_star_dotProduct_mulVec_le (norm_nonneg _) fun g f _ _ ↦ by
    calc ‖star g ⬝ᵥ (A *ᵥ f)‖ ≤ ∑ a, ‖g a‖ * ‖(A *ᵥ f) a‖ := by
          refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun a _ ↦ ?_))
          rw [Pi.star_apply, norm_mul, norm_star]
      _ ≤ √(∑ a, ‖g a‖ ^ 2) * √(∑ a, ‖(A *ᵥ f) a‖ ^ 2) := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ ≤ √(∑ a, ‖g a‖ ^ 2) * (‖A‖ * √(∑ b, ‖f b‖ ^ 2)) := by
          gcongr
          rw [← Real.sqrt_sq (norm_nonneg A), ← Real.sqrt_mul (sq_nonneg _)]
          exact Real.sqrt_le_sqrt (sum_norm_mulVec_sq_le A f)
      _ = ‖A‖ * (√(∑ a, ‖g a‖ ^ 2) * √(∑ b, ‖f b‖ ^ 2)) := by ring

omit [Fintype Y] in
/-- **A block with vanishing entries vanishes.** -/
theorem l2_blockNorm_eq_zero_of_apply_eq_zero {p : m → Y} {q : n → Y} {A : Matrix m n 𝕜}
    {y y' : Y} (h : ∀ a b, p a = y → q b = y' → A a b = 0) : blockNorm p q A y y' = 0 := by
  rw [blockNorm, show blockIndicator p q A y y' = 0 from ?_, norm_zero]
  ext a b
  rw [blockIndicator_apply, Matrix.zero_apply]
  split_ifs with hab
  · exact h a b hab.1 hab.2
  · rfl

/-- A weight on empty block fibres does not affect the block Schur norm. -/
theorem l2_blockSchurNorm_congr_weight
    {m n Y : Type*} [Fintype m] [Fintype n] [Fintype Y]
    [DecidableEq n] [DecidableEq Y] {w v : Y → Y → ℝ≥0}
    (p : m → Y) (q : n → Y) (A : Matrix m n 𝕜)
    (h : ∀ i j, w (p i) (q j) = v (p i) (q j)) :
    blockSchurNorm w p q A = blockSchurNorm v p q A := by
  have hw (y z : Y) : w y z * ‖blockNorm p q A y z‖₊ =
      v y z * ‖blockNorm p q A y z‖₊ := by
    by_cases hrow : ∃ i, p i = y
    · obtain ⟨i, rfl⟩ := hrow
      by_cases hcol : ∃ j, q j = z
      · obtain ⟨j, rfl⟩ := hcol
        rw [h i j]
      · rw [l2_blockNorm_eq_zero_of_apply_eq_zero
          (fun _ j _ hj ↦ (hcol ⟨j, hj⟩).elim), nnnorm_zero, mul_zero, mul_zero]
    · rw [l2_blockNorm_eq_zero_of_apply_eq_zero
        (fun i _ hi _ ↦ (hrow ⟨i, hi⟩).elim), nnnorm_zero, mul_zero, mul_zero]
  simp only [blockSchurNorm, weightedSchurNorm, weightedRowNorm, weightedColNorm,
    of_apply, hw]

omit [Fintype Y] in
/-- **Block norms are subadditive over finite sums.** -/
theorem l2_blockNorm_sum_le {α : Type*} (s : Finset α) (p : m → Y) (q : n → Y)
    (X : α → Matrix m n 𝕜) (y y' : Y) :
    blockNorm p q (∑ μ ∈ s, X μ) y y' ≤ ∑ μ ∈ s, blockNorm p q (X μ) y y' := by
  have h : blockIndicator p q (∑ μ ∈ s, X μ) y y' = ∑ μ ∈ s, blockIndicator p q (X μ) y y' := by
    ext a b
    simp only [blockIndicator_apply, Matrix.sum_apply]
    split_ifs <;> simp
  rw [blockNorm, h]
  exact norm_sum_le _ _

/-- **The `ℓ²` block Schur norm from its weighted block rows and columns**: if
`∑_{y'} w(y, y') |A|(y, y') ≤ c` and `∑_y w(y, y') |A|(y, y') ≤ c`, then `𝒩_w(A) ≤ c`. -/
theorem l2_blockSchurNorm_le_of_sum_mul_le {w : Y → Y → ℝ≥0} {p : m → Y} {q : n → Y}
    {A : Matrix m n 𝕜} {c : ℝ} (hc : 0 ≤ c)
    (hrow : ∀ y, ∑ y', (w y y' : ℝ) * blockNorm p q A y y' ≤ c)
    (hcol : ∀ y', ∑ y, (w y y' : ℝ) * blockNorm p q A y y' ≤ c) :
    (blockSchurNorm w p q A : ℝ) ≤ c := by
  have h0 (y y' : Y) : 0 ≤ blockNorm p q A y y' := norm_nonneg _
  have he (y y' : Y) : ((w y y' * ‖(of (blockNorm p q A)) y y'‖₊ : ℝ≥0) : ℝ) =
      (w y y' : ℝ) * blockNorm p q A y y' := by
    rw [NNReal.coe_mul, coe_nnnorm, of_apply, Real.norm_of_nonneg (h0 y y')]
  rw [← Real.coe_toNNReal _ hc, NNReal.coe_le_coe, blockSchurNorm, weightedSchurNorm_le_iff]
  refine ⟨weightedRowNorm_le_iff.2 fun y ↦ ?_, weightedColNorm_le_iff.2 fun y' ↦ ?_⟩
  · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hc, NNReal.coe_sum]
    exact (sum_congr rfl fun y' _ ↦ he y y').trans_le (hrow y)
  · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hc, NNReal.coe_sum]
    exact (sum_congr rfl fun y _ ↦ he y y').trans_le (hcol y')

/-- **Exponential block decay with summable tails bounds the block Schur norm** (the counting
step of rs17 (25.5)): if the block maps take values in `T`, `|A|(y, y') ≤ c e^{-a D(y, y')}` on
`T` and the sums `∑_{y' ∈ T} e^{-(a - b) D(y, y')}`, `∑_{y ∈ T} e^{-(a - b) D(y, y')}` are at
most `κ` on `T`, then `𝒩_b(A) ≤ c κ` for the weight `e^{b D}`. -/
theorem l2_blockSchurNorm_expWeight_le_of_le {p : m → Y} {q : n → Y} {A : Matrix m n 𝕜}
    {D : Y → Y → ℝ} {T : Finset Y} {a b c κ : ℝ} (hc : 0 ≤ c) (hκ : 0 ≤ κ)
    (hp : ∀ i, p i ∈ T) (hq : ∀ j, q j ∈ T)
    (hA : ∀ y ∈ T, ∀ y' ∈ T, blockNorm p q A y y' ≤ c * Real.exp (-(a * D y y')))
    (hrow : ∀ y ∈ T, ∑ y' ∈ T, Real.exp (-((a - b) * D y y')) ≤ κ)
    (hcol : ∀ y' ∈ T, ∑ y ∈ T, Real.exp (-((a - b) * D y y')) ≤ κ) :
    (blockSchurNorm (expWeight b D) p q A : ℝ) ≤ c * κ := by
  have hp0 (y y' : Y) (hy : y ∉ T) : blockNorm p q A y y' = 0 := by
    rw [blockNorm, show blockIndicator p q A y y' = 0 from ?_, norm_zero]
    ext i j
    rw [blockIndicator_apply, ite_eq_right fun h : p i = y ∧ q j = y' ↦ hy (h.1 ▸ hp i),
      Matrix.zero_apply]
  have hq0 (y y' : Y) (hy' : y' ∉ T) : blockNorm p q A y y' = 0 := by
    rw [blockNorm, show blockIndicator p q A y y' = 0 from ?_, norm_zero]
    ext i j
    rw [blockIndicator_apply, ite_eq_right fun h : p i = y ∧ q j = y' ↦ hy' (h.2 ▸ hq j),
      Matrix.zero_apply]
  have hterm (y : Y) (hy : y ∈ T) (y' : Y) (hy' : y' ∈ T) :
      (expWeight b D y y' : ℝ) * blockNorm p q A y y' ≤
        c * Real.exp (-((a - b) * D y y')) := by
    rw [coe_expWeight]
    calc Real.exp (b * D y y') * blockNorm p q A y y'
        ≤ Real.exp (b * D y y') * (c * Real.exp (-(a * D y y'))) :=
          mul_le_mul_of_nonneg_left (hA y hy y' hy') (Real.exp_pos _).le
      _ = c * Real.exp (-((a - b) * D y y')) := by
          rw [mul_left_comm, ← Real.exp_add]
          ring_nf
  refine l2_blockSchurNorm_le_of_sum_mul_le (mul_nonneg hc hκ) (fun y ↦ ?_) fun y' ↦ ?_
  · by_cases hy : y ∈ T
    · rw [← sum_subset (subset_univ T) fun y' _ hy' ↦ by rw [hq0 y y' hy', mul_zero]]
      refine (sum_le_sum fun y' hy' ↦ hterm y hy y' hy').trans ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hrow y hy) hc
    · rw [sum_eq_zero fun y' _ ↦ by rw [hp0 y y' hy, mul_zero]]
      exact mul_nonneg hc hκ
  · by_cases hy' : y' ∈ T
    · rw [← sum_subset (subset_univ T) fun y _ hy ↦ by rw [hp0 y y' hy, mul_zero]]
      refine (sum_le_sum fun y hy ↦ hterm y hy y' hy').trans ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hcol y' hy') hc
    · rw [sum_eq_zero fun y _ ↦ by rw [hq0 y y' hy', mul_zero]]
      exact mul_nonneg hc hκ

/-- **The `ℓ²` block Schur norm of the identity** is at most one for weights at most one on the
diagonal: the blocks of `1` off the diagonal vanish and the diagonal blocks are projections. -/
theorem l2_blockSchurNorm_one_le {w : Y → Y → ℝ≥0} (hw : ∀ y, w y y ≤ 1) (p : n → Y) :
    (blockSchurNorm w p p (1 : Matrix n n 𝕜) : ℝ) ≤ 1 := by
  have hblock (y y' : Y) :
      blockNorm p p (1 : Matrix n n 𝕜) y y' ≤ if y = y' then 1 else 0 := by
    have he : blockIndicator p p (1 : Matrix n n 𝕜) y y' =
        diagonal fun a ↦ if p a = y ∧ p a = y' then 1 else 0 := by
      ext a b
      rw [blockIndicator_apply, Matrix.one_apply, diagonal_apply]
      by_cases hab : a = b
      · subst hab
        simp
      · simp [hab]
    rw [blockNorm, he, l2_opNorm_diagonal]
    split_ifs with hyy
    · refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun a ↦ ?_
      split_ifs <;> simp
    · refine (pi_norm_le_iff_of_nonneg le_rfl).2 fun a ↦ ?_
      rw [ite_eq_right fun h : p a = y ∧ p a = y' ↦ hyy (h.1.symm.trans h.2), norm_zero]
  have hterm (y y' : Y) :
      (w y y' : ℝ) * blockNorm p p (1 : Matrix n n 𝕜) y y' ≤ if y = y' then 1 else 0 := by
    refine (mul_le_mul_of_nonneg_left (hblock y y') (NNReal.coe_nonneg _)).trans ?_
    split_ifs with hyy
    · subst hyy
      simpa using (show (w y y : ℝ) ≤ 1 by exact_mod_cast hw y)
    · rw [mul_zero]
  refine l2_blockSchurNorm_le_of_sum_mul_le zero_le_one (fun y ↦ ?_) fun y' ↦ ?_
  · refine (sum_le_sum fun y' _ ↦ hterm y y').trans ?_
    rw [sum_ite_eq]
    simp
  · refine (sum_le_sum fun y _ ↦ hterm y y').trans ?_
    rw [sum_ite_eq']
    simp

/-- **Relabelling the blocks injectively does not increase the block Schur norm**: for an injective
`f : Y → Y'`, the block Schur norm for the weight `w (f ·) (f ·)` and the block maps `p`, `q` is at
most the block Schur norm for `w` and `f ∘ p`, `f ∘ q` (the blocks of `Y'` off the range of `f`
are empty). With `Y' = Y ⊕ Z` this restricts a block Schur norm over a pseudometric space of row
labels and corners (rs17 §25.3) to the corners. -/
theorem l2_blockSchurNorm_le_of_injective {Y' : Type*} [Fintype Y'] [DecidableEq Y']
    {f : Y → Y'} (hf : Function.Injective f) (w : Y' → Y' → ℝ≥0) (p : m → Y) (q : n → Y)
    (A : Matrix m n 𝕜) :
    (blockSchurNorm (fun y y' ↦ w (f y) (f y')) p q A : ℝ) ≤
      blockSchurNorm w (f ∘ p) (f ∘ q) A := by
  have hb (y y' : Y) : blockNorm (f ∘ p) (f ∘ q) A (f y) (f y') = blockNorm p q A y y' := by
    rw [blockNorm, blockNorm]
    congr 1
    ext a b
    simp only [blockIndicator_apply, Function.comp_apply, hf.eq_iff]
  have h0 (z z' : Y') : 0 ≤ blockNorm (f ∘ p) (f ∘ q) A z z' := norm_nonneg _
  have he (z z' : Y') : ((w z z' * ‖(of (blockNorm (f ∘ p) (f ∘ q) A)) z z'‖₊ : ℝ≥0) : ℝ) =
      (w z z' : ℝ) * blockNorm (f ∘ p) (f ∘ q) A z z' := by
    rw [NNReal.coe_mul, coe_nnnorm, of_apply, Real.norm_of_nonneg (h0 z z')]
  have hrow (z : Y') : ∑ z', (w z z' : ℝ) * blockNorm (f ∘ p) (f ∘ q) A z z' ≤
      blockSchurNorm w (f ∘ p) (f ∘ q) A := by
    have h := (sum_le_weightedRowNorm (w := w) (A := of (blockNorm (f ∘ p) (f ∘ q) A)) z).trans
      (weightedRowNorm_le_weightedSchurNorm (w := w))
    rw [← NNReal.coe_le_coe, NNReal.coe_sum] at h
    rw [blockSchurNorm]
    simpa only [he] using h
  have hcol (z' : Y') : ∑ z, (w z z' : ℝ) * blockNorm (f ∘ p) (f ∘ q) A z z' ≤
      blockSchurNorm w (f ∘ p) (f ∘ q) A := by
    have h := (sum_le_weightedColNorm (w := w) (A := of (blockNorm (f ∘ p) (f ∘ q) A)) z').trans
      (weightedColNorm_le_weightedSchurNorm (w := w))
    rw [← NNReal.coe_le_coe, NNReal.coe_sum] at h
    rw [blockSchurNorm]
    simpa only [he] using h
  have hinj : ∀ x ∈ (univ : Finset Y), ∀ y ∈ (univ : Finset Y), f x = f y → x = y :=
    fun x _ y _ h ↦ hf h
  refine l2_blockSchurNorm_le_of_sum_mul_le (NNReal.coe_nonneg _) (fun y ↦ ?_) fun y' ↦ ?_
  · calc ∑ y', (w (f y) (f y') : ℝ) * blockNorm p q A y y'
        = ∑ z' ∈ univ.image f, (w (f y) z' : ℝ) * blockNorm (f ∘ p) (f ∘ q) A (f y) z' := by
          rw [sum_image hinj]
          simp only [hb]
      _ ≤ ∑ z', (w (f y) z' : ℝ) * blockNorm (f ∘ p) (f ∘ q) A (f y) z' :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z' _ _ ↦
            mul_nonneg (NNReal.coe_nonneg _) (h0 _ _)
      _ ≤ _ := hrow (f y)
  · calc ∑ y, (w (f y) (f y') : ℝ) * blockNorm p q A y y'
        = ∑ z ∈ univ.image f, (w z (f y') : ℝ) * blockNorm (f ∘ p) (f ∘ q) A z (f y') := by
          rw [sum_image hinj]
          simp only [hb]
      _ ≤ ∑ z, (w z (f y') : ℝ) * blockNorm (f ∘ p) (f ∘ q) A z (f y') :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ ↦
            mul_nonneg (NNReal.coe_nonneg _) (h0 _ _)
      _ ≤ _ := hcol (f y')

end SchurTest

section ProductFibres

variable {X κ η : Type*} [Fintype X] [DecidableEq X]
  [Fintype κ] [Fintype η] [DecidableEq η]

/-- Acting on one colour fibre and reading another costs exactly their block norm.
The source and target colour spaces may have different dimensions. -/
theorem norm_toLp_prod_mulVec_single_le_blockNorm
    (G : Matrix (X × κ) (X × η) 𝕜) (x y : X) (v : EuclideanSpace 𝕜 η) :
    ‖WithLp.toLp 2 (fun i ↦ ∑ j, G (x, i) (y, j) * v j)‖ ≤
      blockNorm Prod.fst Prod.fst G x y * ‖v‖ := by
  classical
  let B := Matrix.blockIndicator Prod.fst Prod.fst G x y
  let u : X × η → 𝕜 := fun z ↦ if z.1 = y then v z.2 else 0
  have he (z : X × κ) : (B *ᵥ u) z =
      if z.1 = x then ∑ j, G (x, z.2) (y, j) * v j else 0 := by
    rcases z with ⟨z, i⟩
    by_cases hz : z = x
    · subst z
      simp [B, u, Matrix.mulVec, dotProduct, Matrix.blockIndicator_apply,
        Fintype.sum_prod_type]
    · simp [B, u, Matrix.mulVec, dotProduct, Matrix.blockIndicator_apply,
        hz]
  have h := Matrix.sum_norm_mulVec_sq_le B u
  simp only [he, Fintype.sum_prod_type, u] at h
  simp only [apply_ite norm, norm_zero, ite_pow, zero_pow (by norm_num : 2 ≠ 0)] at h
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at h
  change _ ≤ ‖B‖ * ‖v‖
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_pow]
  simpa only [PiLp.norm_sq_eq_of_L2, Real.rpow_two] using h

end ProductFibres

end Matrix
