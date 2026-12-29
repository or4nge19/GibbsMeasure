/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.UniformSpace.Matrix
public import GibbsMeasure.Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Weighted Schur norms of matrices and the uniform weighted-kernel inverse

For a weight `w : m → n → ℝ≥0` and a matrix `A` over a seminormed group, the **weighted row and
column norms** are

`‖A‖_{w,row} = sup_i ∑_j w i j ‖A i j‖`,  `‖A‖_{w,col} = sup_j ∑_i w i j ‖A i j‖`,

and the **weighted Schur norm** is their maximum. With `w = 1` the row norm is Mathlib's `L∞`
operator norm (`Matrix.weightedRowNorm_one`). With `w x y = exp (α d(x, y))`
(`Matrix.expWeight`) they are the exponentially weighted kernel norms of lattice field theory;
entries are bounded by `‖A x y‖ ≤ ‖A‖_w exp (-α d(x, y))`. Entries may lie in any normed ring:
block kernels with values in `E →L[𝕜] E` or in matrices `Matrix s s 𝕜` are included.

## Main results

* `Matrix.weightedRowNorm_mul_le`, `Matrix.weightedColNorm_mul_le`,
  `Matrix.weightedSchurNorm_mul_le`: for submultiplicative weights,
  `w₁ i k ≤ w₂ i j * w₃ j k`, the norms are submultiplicative.
* `Matrix.summable_of_summable_weightedRowNorm`, `Matrix.weightedRowNorm_tsum_le` (and `Col`):
  with positive weights and complete entries, a series of matrices with summable weighted norms
  converges, and its norm is at most the sum of the norms.
* `Matrix.weightedRowNorm_mul_tsum_pow_le` (and `Col`): `‖S ∑ₙ Tⁿ‖_w ≤ ‖S‖_w / (1 - ‖T‖_w)`;
  `Matrix.weightedRowNorm_pow_le` (and `Col`): `‖Tᵏ‖_w ≤ ‖T‖_wᵏ` when `w ≤ 1` on the diagonal.
* `Matrix.weightedRowNorm_submatrix_le` (and `Col`, `Schur`): submatrices along injective maps,
  for the pulled-back weight.
* `Matrix.isUnit_add_and_weightedRowNorm_ringInverse_add_le`: a perturbation `V` with
  `‖V‖_w ‖F⁻¹‖_w ≤ 1/2` keeps `F + V` invertible with `‖(F + V)⁻¹‖_w ≤ 2 ‖F⁻¹‖_w`.
* `Matrix.weightedRowNorm_expWeight_le_of_norm_apply_le` (and `Col`): entrywise decay
  `‖A x y‖ ≤ c exp (-a d(x, y))` with tails `∑_y exp (-(a - b) d(x, y)) ≤ κ` bounds the norm
  weighted by `exp (b d)` by `c κ`; `Matrix.weightedRowNorm_expWeight_le_of_apply_eq_zero` (and
  `Col`): a matrix of range `r` has weighted norm at most `exp (b r)` times the unweighted one.
* **The uniform weighted-kernel inverse** (Yang–Mills Research Audit, Lemma 10.1):
  `Matrix.isUnit_and_weightedSchurNorm_ringInverse_le`. If `A * S = 1 - T` with `‖S‖_w ≤ C` and
  `‖T‖_w ≤ q < 1`, then `A` is invertible, `A⁻¹ = S ∑ₙ Tⁿ`, and `‖A⁻¹‖_w ≤ C / (1 - q)`; the
  one-sided versions are `Matrix.isUnit_and_weightedRowNorm_ringInverse_le` (and `Col`). The
  entries obey `‖A⁻¹ x y‖ ≤ C / (1 - q) · exp (-α d(x, y))` for the exponential weight of a
  pseudometric (`Matrix.norm_ringInverse_apply_le_of_mul_eq_one_sub`). Nothing depends on the
  number of indices: the bound is uniform in the volume. Entries lie in a complete normed ring
  over which matrices are Dedekind-finite (`IsStablyFiniteRing`): fields, matrix rings, and
  `E →L[𝕜] E` for finite-dimensional `E` (`ContinuousLinearMap.isStablyFiniteRing`).

## Implementation notes

The norms take values in `ℝ≥0`, so that `Finset.sup` needs no nonemptiness. They are not norm
instances: there are many weights, and the ring `Matrix m m R` keeps its product topology, in which
the series converge (`Matrix.summable_of_summable_weightedRowNorm`). The inverse is
`Ring.inverse`, which is `Matrix.inv` over a commutative ring (`Matrix.nonsing_inv_eq_ringInverse`).

Searched (pin `d13f23b7`): `Matrix.linfty_opNNNorm_def`, `Matrix.linfty_opNNNorm_mul`
(`Mathlib/Analysis/Matrix/Normed.lean`, unweighted rows); `Units.oneSub`, `NormedRing.inverse`
(Neumann series in the ring's own norm). No weighted kernel norm, no Schur or Holmgren norm.
Mathlib PRs searched: "Schur test", "weighted norm kernel", "Neumann series matrix", "Holmgren",
"Combes-Thomas" (none).

## References

* Yang–Mills Research Audit (2026-10-16), §10, Lemma 10.1.
* J. Dimock, *The renormalization group according to Balaban I. Small fields*, arXiv:1108.1335,
  §2.4, the random walk expansion (84)–(99).
-/

@[expose] public section

open scoped NNReal

namespace Matrix

variable {ι l m n R R' : Type*}

section Seminormed

variable [Fintype m] [Fintype n] [SeminormedAddCommGroup R] [SeminormedAddCommGroup R']

/-- The **weighted row norm** `sup_i ∑_j w i j ‖A i j‖`. -/
def weightedRowNorm (w : m → n → ℝ≥0) (A : Matrix m n R) : ℝ≥0 :=
  Finset.univ.sup fun i ↦ ∑ j, w i j * ‖A i j‖₊

/-- The **weighted column norm** `sup_j ∑_i w i j ‖A i j‖`. -/
def weightedColNorm (w : m → n → ℝ≥0) (A : Matrix m n R) : ℝ≥0 :=
  Finset.univ.sup fun j ↦ ∑ i, w i j * ‖A i j‖₊

/-- The **weighted Schur norm**, the larger of the weighted row and column norms. -/
def weightedSchurNorm (w : m → n → ℝ≥0) (A : Matrix m n R) : ℝ≥0 :=
  max (weightedRowNorm w A) (weightedColNorm w A)

/-- Scalar multiplication is homogeneous for the weighted row norm, including empty indices. -/
@[simp]
theorem weightedRowNorm_smul {𝕜 : Type*} [SeminormedRing 𝕜] [SMul 𝕜 R]
    [NormSMulClass 𝕜 R] (w : m → n → ℝ≥0) (c : 𝕜) (A : Matrix m n R) :
    weightedRowNorm w (c • A) = ‖c‖₊ * weightedRowNorm w A := by
  simp only [weightedRowNorm, Matrix.smul_apply, nnNorm_smul, mul_left_comm _ ‖c‖₊,
    ← Finset.mul_sum, ← NNReal.mul_finset_sup]

@[simp]
theorem weightedColNorm_smul {𝕜 : Type*} [SeminormedRing 𝕜] [SMul 𝕜 R]
    [NormSMulClass 𝕜 R] (w : m → n → ℝ≥0) (c : 𝕜) (A : Matrix m n R) :
    weightedColNorm w (c • A) = ‖c‖₊ * weightedColNorm w A := by
  simp only [weightedColNorm, Matrix.smul_apply, nnNorm_smul, mul_left_comm _ ‖c‖₊,
    ← Finset.mul_sum, ← NNReal.mul_finset_sup]

@[simp]
theorem weightedSchurNorm_smul {𝕜 : Type*} [SeminormedRing 𝕜] [SMul 𝕜 R]
    [NormSMulClass 𝕜 R] (w : m → n → ℝ≥0) (c : 𝕜) (A : Matrix m n R) :
    weightedSchurNorm w (c • A) = ‖c‖₊ * weightedSchurNorm w A := by
  simp only [weightedSchurNorm, weightedRowNorm_smul, weightedColNorm_smul]
  exact (NNReal.mul_sup _ _ _).symm

variable {w w' : m → n → ℝ≥0} {A B : Matrix m n R} {c : ℝ≥0}

theorem weightedColNorm_eq_weightedRowNorm_transpose :
    weightedColNorm w A = weightedRowNorm (fun j i ↦ w i j) Aᵀ :=
  rfl

theorem weightedRowNorm_le_iff : weightedRowNorm w A ≤ c ↔ ∀ i, ∑ j, w i j * ‖A i j‖₊ ≤ c := by
  simp [weightedRowNorm, Finset.sup_le_iff]

theorem weightedColNorm_le_iff : weightedColNorm w A ≤ c ↔ ∀ j, ∑ i, w i j * ‖A i j‖₊ ≤ c := by
  simp [weightedColNorm, Finset.sup_le_iff]

theorem weightedSchurNorm_le_iff :
    weightedSchurNorm w A ≤ c ↔ weightedRowNorm w A ≤ c ∧ weightedColNorm w A ≤ c :=
  max_le_iff

theorem weightedRowNorm_le_weightedSchurNorm : weightedRowNorm w A ≤ weightedSchurNorm w A :=
  le_max_left _ _

theorem weightedColNorm_le_weightedSchurNorm : weightedColNorm w A ≤ weightedSchurNorm w A :=
  le_max_right _ _

theorem sum_le_weightedRowNorm (i : m) : ∑ j, w i j * ‖A i j‖₊ ≤ weightedRowNorm w A :=
  Finset.le_sup (f := fun i ↦ ∑ j, w i j * ‖A i j‖₊) (Finset.mem_univ i)

theorem sum_le_weightedColNorm (j : n) : ∑ i, w i j * ‖A i j‖₊ ≤ weightedColNorm w A :=
  Finset.le_sup (f := fun j ↦ ∑ i, w i j * ‖A i j‖₊) (Finset.mem_univ j)

theorem mul_nnnorm_le_weightedRowNorm (i : m) (j : n) : w i j * ‖A i j‖₊ ≤ weightedRowNorm w A :=
  (Finset.single_le_sum (f := fun j ↦ w i j * ‖A i j‖₊) (fun _ _ ↦ zero_le)
    (Finset.mem_univ j)).trans (sum_le_weightedRowNorm i)

theorem mul_nnnorm_le_weightedColNorm (i : m) (j : n) : w i j * ‖A i j‖₊ ≤ weightedColNorm w A :=
  (Finset.single_le_sum (f := fun i ↦ w i j * ‖A i j‖₊) (fun _ _ ↦ zero_le)
    (Finset.mem_univ i)).trans (sum_le_weightedColNorm j)

/-- **The row sums are at most the weighted row norm** for weights at least one. -/
theorem sum_nnnorm_le_weightedRowNorm (hw : ∀ i j, 1 ≤ w i j) (i : m) :
    ∑ j, ‖A i j‖₊ ≤ weightedRowNorm w A :=
  (Finset.sum_le_sum fun j _ ↦ le_mul_of_one_le_left zero_le (hw i j)).trans
    (sum_le_weightedRowNorm i)

/-- **Entries decay like the inverse weight**: `‖A i j‖ ≤ ‖A‖_{w,row} / w i j`. -/
theorem nnnorm_le_weightedRowNorm_div (i : m) (j : n) (h : w i j ≠ 0) :
    ‖A i j‖₊ ≤ weightedRowNorm w A / w i j := by
  rw [le_div_iff₀ (pos_iff_ne_zero.2 h), mul_comm]
  exact mul_nnnorm_le_weightedRowNorm i j

/-- **Entries decay like the inverse weight**: `‖A i j‖ ≤ ‖A‖_{w,col} / w i j`. -/
theorem nnnorm_le_weightedColNorm_div (i : m) (j : n) (h : w i j ≠ 0) :
    ‖A i j‖₊ ≤ weightedColNorm w A / w i j := by
  rw [le_div_iff₀ (pos_iff_ne_zero.2 h), mul_comm]
  exact mul_nnnorm_le_weightedColNorm i j

/-- The weighted row norm is monotone in the weight and in the entrywise norms; the two matrices
may have entries in different groups (e.g. `B = A.map (‖·‖)`). -/
theorem weightedRowNorm_mono {B : Matrix m n R'} (hw : ∀ i j, w i j ≤ w' i j)
    (h : ∀ i j, ‖A i j‖₊ ≤ ‖B i j‖₊) : weightedRowNorm w A ≤ weightedRowNorm w' B :=
  weightedRowNorm_le_iff.2 fun i ↦ (Finset.sum_le_sum fun j _ ↦ mul_le_mul' (hw i j) (h i j)).trans
    (sum_le_weightedRowNorm i)

/-- The weighted column norm is monotone in the weight and in the entrywise norms. -/
theorem weightedColNorm_mono {B : Matrix m n R'} (hw : ∀ i j, w i j ≤ w' i j)
    (h : ∀ i j, ‖A i j‖₊ ≤ ‖B i j‖₊) : weightedColNorm w A ≤ weightedColNorm w' B :=
  weightedColNorm_le_iff.2 fun j ↦ (Finset.sum_le_sum fun i _ ↦ mul_le_mul' (hw i j) (h i j)).trans
    (sum_le_weightedColNorm j)

@[simp]
theorem weightedRowNorm_map_norm : weightedRowNorm w (A.map (‖·‖)) = weightedRowNorm w A := by
  simp [weightedRowNorm]

@[simp]
theorem weightedColNorm_map_norm : weightedColNorm w (A.map (‖·‖)) = weightedColNorm w A := by
  simp [weightedColNorm]

@[simp]
theorem weightedRowNorm_zero : weightedRowNorm w (0 : Matrix m n R) = 0 := by
  simp [weightedRowNorm]

@[simp]
theorem weightedColNorm_zero : weightedColNorm w (0 : Matrix m n R) = 0 := by
  simp [weightedColNorm]

@[simp]
theorem weightedRowNorm_neg : weightedRowNorm w (-A) = weightedRowNorm w A := by
  simp [weightedRowNorm]

@[simp]
theorem weightedColNorm_neg : weightedColNorm w (-A) = weightedColNorm w A := by
  simp [weightedColNorm]

theorem weightedRowNorm_add_le :
    weightedRowNorm w (A + B) ≤ weightedRowNorm w A + weightedRowNorm w B :=
  weightedRowNorm_le_iff.2 fun i ↦ calc
    ∑ j, w i j * ‖(A + B) i j‖₊ ≤ ∑ j, (w i j * ‖A i j‖₊ + w i j * ‖B i j‖₊) :=
      Finset.sum_le_sum fun j _ ↦ by
        rw [Matrix.add_apply, ← mul_add]
        exact mul_le_mul_right (nnNorm_add_le _ _) _
    _ ≤ weightedRowNorm w A + weightedRowNorm w B := by
      rw [Finset.sum_add_distrib]
      exact add_le_add (sum_le_weightedRowNorm i) (sum_le_weightedRowNorm i)

theorem weightedColNorm_add_le :
    weightedColNorm w (A + B) ≤ weightedColNorm w A + weightedColNorm w B := by
  simpa only [weightedColNorm_eq_weightedRowNorm_transpose, transpose_add] using
    weightedRowNorm_add_le

theorem weightedRowNorm_sub_le :
    weightedRowNorm w (A - B) ≤ weightedRowNorm w A + weightedRowNorm w B := by
  simpa [sub_eq_add_neg] using weightedRowNorm_add_le (A := A) (B := -B) (w := w)

theorem weightedColNorm_sub_le :
    weightedColNorm w (A - B) ≤ weightedColNorm w A + weightedColNorm w B := by
  simpa [sub_eq_add_neg] using weightedColNorm_add_le (A := A) (B := -B) (w := w)

theorem weightedRowNorm_sum_le (s : Finset ι) (f : ι → Matrix m n R) :
    weightedRowNorm w (∑ k ∈ s, f k) ≤ ∑ k ∈ s, weightedRowNorm w (f k) :=
  Finset.le_sum_of_subadditive _ (by simp) (fun _ _ ↦ weightedRowNorm_add_le) s f

theorem weightedColNorm_sum_le (s : Finset ι) (f : ι → Matrix m n R) :
    weightedColNorm w (∑ k ∈ s, f k) ≤ ∑ k ∈ s, weightedColNorm w (f k) :=
  Finset.le_sum_of_subadditive _ (by simp) (fun _ _ ↦ weightedColNorm_add_le) s f

end Seminormed

section Linfty

attribute [local instance] Matrix.linftyOpSeminormedAddCommGroup

/-- With unit weights the weighted row norm is the `L∞` operator norm. -/
theorem weightedRowNorm_one [Fintype m] [Fintype n] [SeminormedAddCommGroup R]
    (A : Matrix m n R) : weightedRowNorm 1 A = ‖A‖₊ := by
  simp [weightedRowNorm, linfty_opNNNorm_def]

end Linfty

section Mul

variable [Fintype l] [Fintype m] [Fintype n] [NonUnitalSeminormedRing R]

/-- **The weighted row norm is submultiplicative** for submultiplicative weights. -/
theorem weightedRowNorm_mul_le {w₁ : l → n → ℝ≥0} {w₂ : l → m → ℝ≥0} {w₃ : m → n → ℝ≥0}
    (hw : ∀ i j k, w₁ i k ≤ w₂ i j * w₃ j k) (A : Matrix l m R) (B : Matrix m n R) :
    weightedRowNorm w₁ (A * B) ≤ weightedRowNorm w₂ A * weightedRowNorm w₃ B := by
  refine weightedRowNorm_le_iff.2 fun i ↦ ?_
  calc ∑ k, w₁ i k * ‖(A * B) i k‖₊
      ≤ ∑ k, ∑ j, w₂ i j * ‖A i j‖₊ * (w₃ j k * ‖B j k‖₊) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [Matrix.mul_apply]
        calc w₁ i k * ‖∑ j, A i j * B j k‖₊ ≤ w₁ i k * ∑ j, ‖A i j‖₊ * ‖B j k‖₊ :=
              mul_le_mul_right (nnNorm_sum_le_of_le _ fun j _ ↦ nnNorm_mul_le _ _) _
          _ = ∑ j, w₁ i k * (‖A i j‖₊ * ‖B j k‖₊) := Finset.mul_sum _ _ _
          _ ≤ ∑ j, w₂ i j * ‖A i j‖₊ * (w₃ j k * ‖B j k‖₊) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              calc w₁ i k * (‖A i j‖₊ * ‖B j k‖₊)
                  ≤ w₂ i j * w₃ j k * (‖A i j‖₊ * ‖B j k‖₊) := mul_le_mul_left (hw i j k) _
                _ = _ := by ring
    _ = ∑ j, w₂ i j * ‖A i j‖₊ * ∑ k, w₃ j k * ‖B j k‖₊ := by
        rw [Finset.sum_comm]
        simp_rw [Finset.mul_sum]
    _ ≤ ∑ j, w₂ i j * ‖A i j‖₊ * weightedRowNorm w₃ B :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_right (sum_le_weightedRowNorm j) _
    _ = (∑ j, w₂ i j * ‖A i j‖₊) * weightedRowNorm w₃ B := (Finset.sum_mul _ _ _).symm
    _ ≤ weightedRowNorm w₂ A * weightedRowNorm w₃ B :=
        mul_le_mul_left (sum_le_weightedRowNorm i) _

/-- **The weighted column norm is submultiplicative** for submultiplicative weights. -/
theorem weightedColNorm_mul_le {w₁ : l → n → ℝ≥0} {w₂ : l → m → ℝ≥0} {w₃ : m → n → ℝ≥0}
    (hw : ∀ i j k, w₁ i k ≤ w₂ i j * w₃ j k) (A : Matrix l m R) (B : Matrix m n R) :
    weightedColNorm w₁ (A * B) ≤ weightedColNorm w₂ A * weightedColNorm w₃ B := by
  refine weightedColNorm_le_iff.2 fun k ↦ ?_
  calc ∑ i, w₁ i k * ‖(A * B) i k‖₊
      ≤ ∑ i, ∑ j, w₂ i j * ‖A i j‖₊ * (w₃ j k * ‖B j k‖₊) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [Matrix.mul_apply]
        calc w₁ i k * ‖∑ j, A i j * B j k‖₊ ≤ w₁ i k * ∑ j, ‖A i j‖₊ * ‖B j k‖₊ :=
              mul_le_mul_right (nnNorm_sum_le_of_le _ fun j _ ↦ nnNorm_mul_le _ _) _
          _ = ∑ j, w₁ i k * (‖A i j‖₊ * ‖B j k‖₊) := Finset.mul_sum _ _ _
          _ ≤ ∑ j, w₂ i j * ‖A i j‖₊ * (w₃ j k * ‖B j k‖₊) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              calc w₁ i k * (‖A i j‖₊ * ‖B j k‖₊)
                  ≤ w₂ i j * w₃ j k * (‖A i j‖₊ * ‖B j k‖₊) := mul_le_mul_left (hw i j k) _
                _ = _ := by ring
    _ = ∑ j, (∑ i, w₂ i j * ‖A i j‖₊) * (w₃ j k * ‖B j k‖₊) := by
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_mul]
    _ ≤ ∑ j, weightedColNorm w₂ A * (w₃ j k * ‖B j k‖₊) :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_left (sum_le_weightedColNorm j) _
    _ = weightedColNorm w₂ A * ∑ j, w₃ j k * ‖B j k‖₊ := (Finset.mul_sum _ _ _).symm
    _ ≤ weightedColNorm w₂ A * weightedColNorm w₃ B :=
        mul_le_mul_right (sum_le_weightedColNorm k) _

/-- **The weighted Schur norm is submultiplicative** for submultiplicative weights. -/
theorem weightedSchurNorm_mul_le {w₁ : l → n → ℝ≥0} {w₂ : l → m → ℝ≥0} {w₃ : m → n → ℝ≥0}
    (hw : ∀ i j k, w₁ i k ≤ w₂ i j * w₃ j k) (A : Matrix l m R) (B : Matrix m n R) :
    weightedSchurNorm w₁ (A * B) ≤ weightedSchurNorm w₂ A * weightedSchurNorm w₃ B :=
  max_le ((weightedRowNorm_mul_le hw A B).trans (mul_le_mul' (le_max_left _ _) (le_max_left _ _)))
    ((weightedColNorm_mul_le hw A B).trans (mul_le_mul' (le_max_right _ _) (le_max_right _ _)))

end Mul

section Pow

variable [Fintype l] [Fintype m] [DecidableEq m] [SeminormedRing R] {w₀ : l → m → ℝ≥0}
  {w : m → m → ℝ≥0}

omit [Fintype l] in
/-- The identity has weighted row norm at most one when the diagonal weights are. -/
theorem weightedRowNorm_one_le [NormOneClass R] (hw : ∀ i, w i i ≤ 1) :
    weightedRowNorm w (1 : Matrix m m R) ≤ 1 := by
  refine weightedRowNorm_le_iff.2 fun i ↦ ?_
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [one_apply_ne' hj]) (by simp)]
  simpa using hw i

/-- `‖S Tᵏ‖_{w₀} ≤ ‖S‖_{w₀} ‖T‖_wᵏ` for a rectangular `S`, when `w₀ i k ≤ w₀ i j * w j k`. -/
theorem weightedRowNorm_mul_pow_le (hw : ∀ i j k, w₀ i k ≤ w₀ i j * w j k) (S : Matrix l m R)
    (T : Matrix m m R) (k : ℕ) :
    weightedRowNorm w₀ (S * T ^ k) ≤ weightedRowNorm w₀ S * weightedRowNorm w T ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Matrix.mul_assoc, pow_succ, ← mul_assoc]
    exact (weightedRowNorm_mul_le hw _ _).trans (mul_le_mul_left ih _)

/-- `‖S Tᵏ‖_{w₀} ≤ ‖S‖_{w₀} ‖T‖_wᵏ` in the column norms, for a rectangular `S`. -/
theorem weightedColNorm_mul_pow_le (hw : ∀ i j k, w₀ i k ≤ w₀ i j * w j k) (S : Matrix l m R)
    (T : Matrix m m R) (k : ℕ) :
    weightedColNorm w₀ (S * T ^ k) ≤ weightedColNorm w₀ S * weightedColNorm w T ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Matrix.mul_assoc, pow_succ, ← mul_assoc]
    exact (weightedColNorm_mul_le hw _ _).trans (mul_le_mul_left ih _)

/-- `‖Tᵏ S‖_{w₁} ≤ ‖T‖_wᵏ ‖S‖_{w₁}` for a rectangular `S`, when `w₁ i k ≤ w i j * w₁ j k`. -/
theorem weightedRowNorm_pow_mul_le {w₁ : m → l → ℝ≥0} (hw : ∀ i j k, w₁ i k ≤ w i j * w₁ j k)
    (T : Matrix m m R) (S : Matrix m l R) (k : ℕ) :
    weightedRowNorm w₁ (T ^ k * S) ≤ weightedRowNorm w T ^ k * weightedRowNorm w₁ S := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Matrix.mul_assoc, pow_succ', mul_assoc]
    exact (weightedRowNorm_mul_le hw _ _).trans (mul_le_mul_of_nonneg_left ih zero_le)

omit [Fintype l] in
/-- `‖Tᵏ‖_w ≤ ‖T‖_wᵏ` for a submultiplicative weight at most one on the diagonal. -/
theorem weightedRowNorm_pow_le [NormOneClass R] (hw1 : ∀ i, w i i ≤ 1)
    (hw : ∀ i j k, w i k ≤ w i j * w j k) (T : Matrix m m R) (k : ℕ) :
    weightedRowNorm w (T ^ k) ≤ weightedRowNorm w T ^ k := by
  have h := weightedRowNorm_mul_pow_le hw (1 : Matrix m m R) T k
  rw [Matrix.one_mul] at h
  exact h.trans (mul_le_of_le_one_left zero_le (weightedRowNorm_one_le hw1))

omit [Fintype l] in
/-- `‖Tᵏ‖_w ≤ ‖T‖_wᵏ` in the column norm, for a submultiplicative weight at most one on the
diagonal. -/
theorem weightedColNorm_pow_le [NormOneClass R] (hw1 : ∀ i, w i i ≤ 1)
    (hw : ∀ i j k, w i k ≤ w i j * w j k) (T : Matrix m m R) (k : ℕ) :
    weightedColNorm w (T ^ k) ≤ weightedColNorm w T ^ k := by
  have h := weightedColNorm_mul_pow_le hw (1 : Matrix m m R) T k
  rw [Matrix.one_mul] at h
  refine h.trans (mul_le_of_le_one_left zero_le ?_)
  rw [weightedColNorm_eq_weightedRowNorm_transpose, transpose_one]
  exact weightedRowNorm_one_le hw1

end Pow

section Submatrix

variable {m' n' : Type*} [Fintype m] [Fintype n] [Fintype m'] [Fintype n']
  [SeminormedAddCommGroup R] {w : m → n → ℝ≥0}

/-- A submatrix along an injective column map has at most the weighted row norm of the matrix,
for the pulled-back weight. -/
theorem weightedRowNorm_submatrix_le (A : Matrix m n R) (e : m' → m) {f : n' → n}
    (hf : Function.Injective f) :
    weightedRowNorm (fun a b ↦ w (e a) (f b)) (A.submatrix e f) ≤ weightedRowNorm w A :=
  weightedRowNorm_le_iff.2 fun a ↦ calc
    ∑ b, w (e a) (f b) * ‖A.submatrix e f a b‖₊
        = ∑ j ∈ Finset.univ.map ⟨f, hf⟩, w (e a) j * ‖A (e a) j‖₊ := by
          rw [Finset.sum_map]
          rfl
    _ ≤ ∑ j, w (e a) j * ‖A (e a) j‖₊ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ ≤ weightedRowNorm w A := sum_le_weightedRowNorm (e a)

/-- A submatrix along an injective row map has at most the weighted column norm of the matrix,
for the pulled-back weight. -/
theorem weightedColNorm_submatrix_le (A : Matrix m n R) {e : m' → m}
    (he : Function.Injective e) (f : n' → n) :
    weightedColNorm (fun a b ↦ w (e a) (f b)) (A.submatrix e f) ≤ weightedColNorm w A := by
  rw [weightedColNorm_eq_weightedRowNorm_transpose, weightedColNorm_eq_weightedRowNorm_transpose,
    transpose_submatrix]
  exact weightedRowNorm_submatrix_le (w := fun j i ↦ w i j) Aᵀ f he

/-- A submatrix along injective maps has at most the weighted Schur norm of the matrix, for the
pulled-back weight. -/
theorem weightedSchurNorm_submatrix_le (A : Matrix m n R) {e : m' → m} {f : n' → n}
    (he : Function.Injective e) (hf : Function.Injective f) :
    weightedSchurNorm (fun a b ↦ w (e a) (f b)) (A.submatrix e f) ≤ weightedSchurNorm w A :=
  max_le_max (weightedRowNorm_submatrix_le A e hf) (weightedColNorm_submatrix_le A he f)

end Submatrix

section Summable

variable [Fintype m] [Fintype n] [NormedAddCommGroup R] [CompleteSpace R]
  {w : m → n → ℝ≥0}

/-- **Absolute convergence in a weighted row norm**: with positive weights and complete entries, a
series of matrices with summable weighted row norms converges (in the product topology). -/
theorem summable_of_summable_weightedRowNorm (hw : ∀ i j, w i j ≠ 0) {f : ι → Matrix m n R}
    (hf : Summable fun k ↦ weightedRowNorm w (f k)) : Summable f :=
  Pi.summable.2 fun i ↦ Pi.summable.2 fun j ↦
    Summable.of_nnNorm_bounded (g := fun k ↦ weightedRowNorm w (f k) * (w i j)⁻¹)
      (hf.mul_right _) fun k ↦ by
        rw [← div_eq_mul_inv]
        exact nnnorm_le_weightedRowNorm_div i j (hw i j)

/-- **Absolute convergence in a weighted column norm.** -/
theorem summable_of_summable_weightedColNorm (hw : ∀ i j, w i j ≠ 0) {f : ι → Matrix m n R}
    (hf : Summable fun k ↦ weightedColNorm w (f k)) : Summable f :=
  summable_matrix_transpose.1 <| summable_of_summable_weightedRowNorm (w := fun j i ↦ w i j)
    (fun j i ↦ hw i j) hf

/-- The weighted row norm of a series is at most the sum of the weighted row norms. -/
theorem weightedRowNorm_tsum_le (hw : ∀ i j, w i j ≠ 0) {f : ι → Matrix m n R}
    (hf : Summable fun k ↦ weightedRowNorm w (f k)) :
    weightedRowNorm w (∑' k, f k) ≤ ∑' k, weightedRowNorm w (f k) := by
  have hs := summable_of_summable_weightedRowNorm hw hf
  have hent : ∀ i j, Summable fun k ↦ ‖f k i j‖₊ := fun i j ↦
    NNReal.summable_of_le (fun k ↦ (div_eq_mul_inv (weightedRowNorm w (f k)) (w i j)) ▸
      nnnorm_le_weightedRowNorm_div i j (hw i j)) (hf.mul_right (w i j)⁻¹)
  refine weightedRowNorm_le_iff.2 fun i ↦ ?_
  calc ∑ j, w i j * ‖(∑' k, f k) i j‖₊ ≤ ∑ j, w i j * ∑' k, ‖f k i j‖₊ := by
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_right ?_ _
        rw [((Pi.hasSum.1 (Pi.hasSum.1 hs.hasSum i) j).tsum_eq).symm]
        exact nnNorm_tsum_le (hent i j)
    _ = ∑' k, ∑ j, w i j * ‖f k i j‖₊ := by
        rw [Summable.tsum_finsetSum fun j _ ↦ (hent i j).mul_left (w i j)]
        simp_rw [NNReal.tsum_mul_left]
    _ ≤ ∑' k, weightedRowNorm w (f k) :=
        Summable.tsum_le_tsum (fun k ↦ sum_le_weightedRowNorm i)
          (NNReal.summable_of_le (fun k ↦ sum_le_weightedRowNorm i) hf) hf

/-- The weighted column norm of a series is at most the sum of the weighted column norms. -/
theorem weightedColNorm_tsum_le (hw : ∀ i j, w i j ≠ 0) {f : ι → Matrix m n R}
    (hf : Summable fun k ↦ weightedColNorm w (f k)) :
    weightedColNorm w (∑' k, f k) ≤ ∑' k, weightedColNorm w (f k) := by
  rw [weightedColNorm_eq_weightedRowNorm_transpose, transpose_tsum]
  exact weightedRowNorm_tsum_le (w := fun j i ↦ w i j) (fun j i ↦ hw i j) hf

end Summable

section Neumann

variable [Fintype m] [DecidableEq m] [NormedRing R] [CompleteSpace R] {w : m → m → ℝ≥0}
  {A S T : Matrix m m R}

theorem summable_mul_pow_of_weightedRowNorm_lt_one (hw0 : ∀ i j, w i j ≠ 0)
    (hw : ∀ i j k, w i k ≤ w i j * w j k) (S : Matrix m m R) (hT : weightedRowNorm w T < 1) :
    Summable fun k ↦ S * T ^ k :=
  summable_of_summable_weightedRowNorm hw0 <| NNReal.summable_of_le
    (weightedRowNorm_mul_pow_le hw S T) ((NNReal.summable_geometric hT).mul_left _)

theorem summable_mul_pow_of_weightedColNorm_lt_one (hw0 : ∀ i j, w i j ≠ 0)
    (hw : ∀ i j k, w i k ≤ w i j * w j k) (S : Matrix m m R) (hT : weightedColNorm w T < 1) :
    Summable fun k ↦ S * T ^ k :=
  summable_of_summable_weightedColNorm hw0 <| NNReal.summable_of_le
    (weightedColNorm_mul_pow_le hw S T) ((NNReal.summable_geometric hT).mul_left _)

theorem summable_pow_of_weightedRowNorm_lt_one (hw0 : ∀ i j, w i j ≠ 0)
    (hw : ∀ i j k, w i k ≤ w i j * w j k) (hT : weightedRowNorm w T < 1) :
    Summable (T ^ ·) := by
  simpa using summable_mul_pow_of_weightedRowNorm_lt_one hw0 hw 1 hT

theorem summable_pow_of_weightedColNorm_lt_one (hw0 : ∀ i j, w i j ≠ 0)
    (hw : ∀ i j k, w i k ≤ w i j * w j k) (hT : weightedColNorm w T < 1) :
    Summable (T ^ ·) := by
  simpa using summable_mul_pow_of_weightedColNorm_lt_one hw0 hw 1 hT

/-- **The Neumann series in a weighted row norm**: `‖S ∑ₙ Tⁿ‖_w ≤ ‖S‖_w / (1 - ‖T‖_w)`. -/
theorem weightedRowNorm_mul_tsum_pow_le (hw0 : ∀ i j, w i j ≠ 0)
    (hw : ∀ i j k, w i k ≤ w i j * w j k) (S : Matrix m m R) (hT : weightedRowNorm w T < 1) :
    weightedRowNorm w (S * ∑' k, T ^ k) ≤ weightedRowNorm w S / (1 - weightedRowNorm w T) := by
  have hg := (NNReal.summable_geometric hT).mul_left (weightedRowNorm w S)
  rw [← (summable_pow_of_weightedRowNorm_lt_one hw0 hw hT).tsum_mul_left]
  calc weightedRowNorm w (∑' k, S * T ^ k) ≤ ∑' k, weightedRowNorm w (S * T ^ k) :=
        weightedRowNorm_tsum_le hw0 (NNReal.summable_of_le (weightedRowNorm_mul_pow_le hw S T) hg)
    _ ≤ ∑' k, weightedRowNorm w S * weightedRowNorm w T ^ k :=
        Summable.tsum_le_tsum (weightedRowNorm_mul_pow_le hw S T)
          (NNReal.summable_of_le (weightedRowNorm_mul_pow_le hw S T) hg) hg
    _ = weightedRowNorm w S / (1 - weightedRowNorm w T) := by
        rw [NNReal.tsum_mul_left, NNReal.tsum_geometric hT, div_eq_mul_inv]

/-- **The Neumann series in a weighted column norm**: `‖S ∑ₙ Tⁿ‖_w ≤ ‖S‖_w / (1 - ‖T‖_w)`. -/
theorem weightedColNorm_mul_tsum_pow_le (hw0 : ∀ i j, w i j ≠ 0)
    (hw : ∀ i j k, w i k ≤ w i j * w j k) (S : Matrix m m R) (hT : weightedColNorm w T < 1) :
    weightedColNorm w (S * ∑' k, T ^ k) ≤ weightedColNorm w S / (1 - weightedColNorm w T) := by
  have hg := (NNReal.summable_geometric hT).mul_left (weightedColNorm w S)
  rw [← (summable_pow_of_weightedColNorm_lt_one hw0 hw hT).tsum_mul_left]
  calc weightedColNorm w (∑' k, S * T ^ k) ≤ ∑' k, weightedColNorm w (S * T ^ k) :=
        weightedColNorm_tsum_le hw0 (NNReal.summable_of_le (weightedColNorm_mul_pow_le hw S T) hg)
    _ ≤ ∑' k, weightedColNorm w S * weightedColNorm w T ^ k :=
        Summable.tsum_le_tsum (weightedColNorm_mul_pow_le hw S T)
          (NNReal.summable_of_le (weightedColNorm_mul_pow_le hw S T) hg) hg
    _ = weightedColNorm w S / (1 - weightedColNorm w T) := by
        rw [NNReal.tsum_mul_left, NNReal.tsum_geometric hT, div_eq_mul_inv]

theorem div_one_sub_le_div_one_sub {a b C q : ℝ≥0} (ha : a ≤ C) (hb : b ≤ q) (hq : q < 1) :
    a / (1 - b) ≤ C / (1 - q) :=
  div_le_div₀ zero_le ha (tsub_pos_of_lt hq) (tsub_le_tsub_left hb 1)

variable [IsStablyFiniteRing R]

/-- **The uniform weighted-kernel inverse, row form** (Research Audit Lemma 10.1). If
`A * S = 1 - T` with `‖S‖_{w,row} ≤ C` and `‖T‖_{w,row} ≤ q < 1` for a positive submultiplicative
weight, then `A` is a unit, `A⁻¹ = S ∑ₙ Tⁿ` and `‖A⁻¹‖_{w,row} ≤ C / (1 - q)`. -/
theorem isUnit_and_weightedRowNorm_ringInverse_le (hw0 : ∀ i j, w i j ≠ 0)
    (hw : ∀ i j k, w i k ≤ w i j * w j k) (hAS : A * S = 1 - T) {C q : ℝ≥0}
    (hS : weightedRowNorm w S ≤ C) (hT : weightedRowNorm w T ≤ q) (hq : q < 1) :
    IsUnit A ∧ Ring.inverse A = S * ∑' k, T ^ k ∧
      weightedRowNorm w (Ring.inverse A) ≤ C / (1 - q) := by
  have hT1 := hT.trans_lt hq
  have hs := summable_pow_of_weightedRowNorm_lt_one hw0 hw hT1
  refine ⟨hs.isUnit_of_mul_eq_one_sub hAS, hs.ringInverse_eq_mul_tsum_pow hAS, ?_⟩
  rw [hs.ringInverse_eq_mul_tsum_pow hAS]
  exact (weightedRowNorm_mul_tsum_pow_le hw0 hw S hT1).trans (div_one_sub_le_div_one_sub hS hT hq)

/-- **The uniform weighted-kernel inverse, column form** (Research Audit Lemma 10.1). -/
theorem isUnit_and_weightedColNorm_ringInverse_le (hw0 : ∀ i j, w i j ≠ 0)
    (hw : ∀ i j k, w i k ≤ w i j * w j k) (hAS : A * S = 1 - T) {C q : ℝ≥0}
    (hS : weightedColNorm w S ≤ C) (hT : weightedColNorm w T ≤ q) (hq : q < 1) :
    IsUnit A ∧ Ring.inverse A = S * ∑' k, T ^ k ∧
      weightedColNorm w (Ring.inverse A) ≤ C / (1 - q) := by
  have hT1 := hT.trans_lt hq
  have hs := summable_pow_of_weightedColNorm_lt_one hw0 hw hT1
  refine ⟨hs.isUnit_of_mul_eq_one_sub hAS, hs.ringInverse_eq_mul_tsum_pow hAS, ?_⟩
  rw [hs.ringInverse_eq_mul_tsum_pow hAS]
  exact (weightedColNorm_mul_tsum_pow_le hw0 hw S hT1).trans (div_one_sub_le_div_one_sub hS hT hq)

/-- **The uniform weighted-kernel inverse** (Yang–Mills Research Audit, Lemma 10.1). If
`A * S = 1 - T` with `‖S‖_w ≤ C` and `‖T‖_w ≤ q < 1` in the weighted Schur norm of a positive
submultiplicative weight, then `A` is a unit, `A⁻¹ = S ∑ₙ Tⁿ` and `‖A⁻¹‖_w ≤ C / (1 - q)`. The
constants do not depend on the index type. -/
theorem isUnit_and_weightedSchurNorm_ringInverse_le (hw0 : ∀ i j, w i j ≠ 0)
    (hw : ∀ i j k, w i k ≤ w i j * w j k) (hAS : A * S = 1 - T) {C q : ℝ≥0}
    (hS : weightedSchurNorm w S ≤ C) (hT : weightedSchurNorm w T ≤ q) (hq : q < 1) :
    IsUnit A ∧ Ring.inverse A = S * ∑' k, T ^ k ∧
      weightedSchurNorm w (Ring.inverse A) ≤ C / (1 - q) := by
  rw [weightedSchurNorm_le_iff] at hS hT
  obtain ⟨hA, hinv, hrow⟩ := isUnit_and_weightedRowNorm_ringInverse_le hw0 hw hAS hS.1 hT.1 hq
  exact ⟨hA, hinv, weightedSchurNorm_le_iff.2
    ⟨hrow, (isUnit_and_weightedColNorm_ringInverse_le hw0 hw hAS hS.2 hT.2 hq).2.2⟩⟩

end Neumann

/-! ### Exponential weights -/

section ExpWeight

/-- The **exponential weight** `exp (α d(x, y))` of a distance function `d`. -/
noncomputable def expWeight (α : ℝ) (d : m → n → ℝ) (x : m) (y : n) : ℝ≥0 :=
  ⟨Real.exp (α * d x y), (Real.exp_pos _).le⟩

@[simp, norm_cast]
theorem coe_expWeight (α : ℝ) (d : m → n → ℝ) (x : m) (y : n) :
    (expWeight α d x y : ℝ) = Real.exp (α * d x y) :=
  rfl

theorem expWeight_ne_zero (α : ℝ) (d : m → n → ℝ) (x : m) (y : n) : expWeight α d x y ≠ 0 :=
  ne_of_gt (Real.exp_pos _)

/-- The exponential weight of a nonnegative distance is at least one for `α ≥ 0`. -/
theorem one_le_expWeight {α : ℝ} (hα : 0 ≤ α) {d : m → n → ℝ} {x : m} {y : n} (h : 0 ≤ d x y) :
    1 ≤ expWeight α d x y := by
  rw [← NNReal.coe_le_coe, NNReal.coe_one, coe_expWeight]
  exact Real.one_le_exp (mul_nonneg hα h)

/-- The exponential weight of a distance satisfying the triangle inequality is submultiplicative. -/
theorem expWeight_le_mul {α : ℝ} (hα : 0 ≤ α) {d : m → m → ℝ}
    (hd : ∀ x y z, d x z ≤ d x y + d y z) (x y z : m) :
    expWeight α d x z ≤ expWeight α d x y * expWeight α d y z := by
  rw [← NNReal.coe_le_coe, NNReal.coe_mul, coe_expWeight, coe_expWeight, coe_expWeight,
    ← Real.exp_add, Real.exp_le_exp, ← mul_add]
  exact mul_le_mul_of_nonneg_left (hd x y z) hα

/-- **A smaller rate gives a smaller exponentially weighted row norm** for a nonnegative
distance. -/
theorem weightedRowNorm_expWeight_le_of_le [Fintype m] [Fintype n] [SeminormedAddCommGroup R]
    {α α' : ℝ} (h : α ≤ α') {d : m → n → ℝ} (hd : ∀ i j, 0 ≤ d i j) (A : Matrix m n R) :
    weightedRowNorm (expWeight α d) A ≤ weightedRowNorm (expWeight α' d) A :=
  weightedRowNorm_mono (fun i j ↦ by
    rw [← NNReal.coe_le_coe, coe_expWeight, coe_expWeight, Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right h (hd i j)) fun _ _ ↦ le_rfl

/-- **Exponential decay of the inverse kernel** (Research Audit Lemma 10.1, entrywise). If
`A * S = 1 - T` on a finite pseudometric space with `‖S‖_α ≤ C` and `‖T‖_α ≤ q < 1` in the
row norm weighted by `exp (α d(x, y))`, `α ≥ 0`, then `‖A⁻¹ x y‖ ≤ C / (1 - q) · exp (-α d(x, y))`.
-/
theorem norm_ringInverse_apply_le_of_mul_eq_one_sub [Fintype m] [DecidableEq m]
    [PseudoMetricSpace m] [NormedRing R] [CompleteSpace R] [IsStablyFiniteRing R]
    {A S T : Matrix m m R} {α : ℝ} (hα : 0 ≤ α) (hAS : A * S = 1 - T) {C q : ℝ≥0}
    (hS : weightedRowNorm (expWeight α dist) S ≤ C) (hT : weightedRowNorm (expWeight α dist) T ≤ q)
    (hq : q < 1) (x y : m) :
    ‖Ring.inverse A x y‖ ≤ C / (1 - q) * Real.exp (-(α * dist x y)) := by
  have hw : ∀ x y z : m, expWeight α dist x z ≤ expWeight α dist x y * expWeight α dist y z :=
    expWeight_le_mul hα dist_triangle
  have h := (isUnit_and_weightedRowNorm_ringInverse_le (expWeight_ne_zero α dist) hw hAS hS hT
    hq).2.2
  have he := (nnnorm_le_weightedRowNorm_div x y (expWeight_ne_zero α dist x y)
    (A := Ring.inverse A)).trans (div_le_div_of_nonneg_right h zero_le)
  rw [← NNReal.coe_le_coe, NNReal.coe_div, NNReal.coe_div, coe_nnNorm, coe_expWeight,
    NNReal.coe_sub hq.le, NNReal.coe_one] at he
  rwa [Real.exp_neg, ← div_eq_mul_inv]

/-- **Entrywise decay with summable tails bounds the weighted row norm.** If
`‖A x y‖ ≤ c exp (-a d(x, y))` and `∑_y exp (-(a - b) d(x, y)) ≤ κ` for every `x`, then the row
norm weighted by `exp (b d(x, y))` is at most `c κ`. -/
theorem weightedRowNorm_expWeight_le_of_norm_apply_le [Fintype m] [Fintype n]
    [SeminormedAddCommGroup R]
    {A : Matrix m n R} {d : m → n → ℝ} {a b : ℝ} {c κ : ℝ≥0}
    (hA : ∀ x y, ‖A x y‖ ≤ c * Real.exp (-(a * d x y)))
    (hκ : ∀ x, ∑ y, Real.exp (-((a - b) * d x y)) ≤ κ) :
    weightedRowNorm (expWeight b d) A ≤ c * κ := by
  refine weightedRowNorm_le_iff.2 fun x ↦ ?_
  rw [← NNReal.coe_le_coe, NNReal.coe_sum, NNReal.coe_mul]
  calc ∑ y, ((expWeight b d x y * ‖A x y‖₊ : ℝ≥0) : ℝ)
      ≤ ∑ y, (c : ℝ) * Real.exp (-((a - b) * d x y)) := by
        refine Finset.sum_le_sum fun y _ ↦ ?_
        rw [NNReal.coe_mul, coe_expWeight, coe_nnNorm]
        calc Real.exp (b * d x y) * ‖A x y‖
            ≤ Real.exp (b * d x y) * (c * Real.exp (-(a * d x y))) :=
              mul_le_mul_of_nonneg_left (hA x y) (Real.exp_pos _).le
          _ = c * Real.exp (-((a - b) * d x y)) := by
              rw [mul_left_comm, ← Real.exp_add]
              congr 2
              ring
    _ = c * ∑ y, Real.exp (-((a - b) * d x y)) := (Finset.mul_sum _ _ _).symm
    _ ≤ c * κ := mul_le_mul_of_nonneg_left (hκ x) c.2

/-- **Entrywise decay with summable tails bounds the weighted column norm.** If
`‖A x y‖ ≤ c exp (-a d(x, y))` and `∑_x exp (-(a - b) d(x, y)) ≤ κ` for every `y`, then the
column norm weighted by `exp (b d(x, y))` is at most `c κ`. -/
theorem weightedColNorm_expWeight_le_of_norm_apply_le [Fintype m] [Fintype n]
    [SeminormedAddCommGroup R]
    {A : Matrix m n R} {d : m → n → ℝ} {a b : ℝ} {c κ : ℝ≥0}
    (hA : ∀ x y, ‖A x y‖ ≤ c * Real.exp (-(a * d x y)))
    (hκ : ∀ y, ∑ x, Real.exp (-((a - b) * d x y)) ≤ κ) :
    weightedColNorm (expWeight b d) A ≤ c * κ := by
  rw [weightedColNorm_eq_weightedRowNorm_transpose]
  exact weightedRowNorm_expWeight_le_of_norm_apply_le (A := Aᵀ) (d := fun y x ↦ d x y)
    (fun y x ↦ hA x y) hκ

/-- **A finite-range matrix has all exponential weighted row norms**: if `A x y = 0` whenever
`r < d x y`, the row norm weighted by `exp (b d(x, y))`, `b ≥ 0`, is at most `exp (b r)` times the
unweighted row norm. -/
theorem weightedRowNorm_expWeight_le_of_apply_eq_zero [Fintype m] [Fintype n]
    [SeminormedAddCommGroup R]
    {A : Matrix m n R} {d : m → n → ℝ} {b r : ℝ} (hb : 0 ≤ b)
    (hA : ∀ x y, r < d x y → A x y = 0) :
    weightedRowNorm (expWeight b d) A ≤
      (Real.exp (b * r)).toNNReal * weightedRowNorm 1 A := by
  refine weightedRowNorm_le_iff.2 fun x ↦ ?_
  calc ∑ y, expWeight b d x y * ‖A x y‖₊
      ≤ ∑ y, (Real.exp (b * r)).toNNReal * ((1 : m → n → ℝ≥0) x y *
          ‖A x y‖₊) := by
        refine Finset.sum_le_sum fun y _ ↦ ?_
        by_cases h : r < d x y
        · simp [hA x y h]
        · rw [Pi.one_apply, Pi.one_apply, one_mul]
          refine mul_le_mul_left ?_ _
          rw [← NNReal.coe_le_coe, coe_expWeight, Real.coe_toNNReal _ (Real.exp_pos _).le]
          exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (not_lt.1 h) hb)
    _ = _ * ∑ y, (1 : m → n → ℝ≥0) x y * ‖A x y‖₊ := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_right (sum_le_weightedRowNorm x) _

/-- **A finite-range matrix has all exponential weighted column norms**: if `A x y = 0` whenever
`r < d x y`, the column norm weighted by `exp (b d(x, y))`, `b ≥ 0`, is at most `exp (b r)` times
the unweighted column norm. -/
theorem weightedColNorm_expWeight_le_of_apply_eq_zero [Fintype m] [Fintype n]
    [SeminormedAddCommGroup R]
    {A : Matrix m n R} {d : m → n → ℝ} {b r : ℝ} (hb : 0 ≤ b)
    (hA : ∀ x y, r < d x y → A x y = 0) :
    weightedColNorm (expWeight b d) A ≤ (Real.exp (b * r)).toNNReal * weightedColNorm 1 A := by
  rw [weightedColNorm_eq_weightedRowNorm_transpose, weightedColNorm_eq_weightedRowNorm_transpose]
  exact weightedRowNorm_expWeight_le_of_apply_eq_zero (A := Aᵀ) (d := fun y x ↦ d x y) hb
    fun y x h ↦ hA x y h

end ExpWeight

section Perturbation

variable [Fintype m] [DecidableEq m] [NormedRing R] [CompleteSpace R] [IsStablyFiniteRing R]
  {w : m → m → ℝ≥0}

/-- **A small perturbation of an invertible matrix** (the Neumann series in the weighted row
norm): if `‖F⁻¹‖_w ≤ C` and `‖V‖_w ≤ η` with `η C ≤ 1/2`, then `F + V` is a unit and
`‖(F + V)⁻¹‖_w ≤ 2 C`. -/
theorem isUnit_add_and_weightedRowNorm_ringInverse_add_le (hw0 : ∀ i j, w i j ≠ 0)
    (hw : ∀ i j k, w i k ≤ w i j * w j k) {F V : Matrix m m R} (hF : IsUnit F) {C η : ℝ≥0}
    (hFC : weightedRowNorm w (Ring.inverse F) ≤ C) (hV : weightedRowNorm w V ≤ η)
    (hCη : η * C ≤ 1 / 2) :
    IsUnit (F + V) ∧ weightedRowNorm w (Ring.inverse (F + V)) ≤ 2 * C := by
  have hAS : (F + V) * Ring.inverse F = 1 - (-(V * Ring.inverse F)) := by
    rw [add_mul, Ring.mul_inverse_cancel F hF, sub_neg_eq_add]
  have hT : weightedRowNorm w (-(V * Ring.inverse F)) ≤ 1 / 2 := by
    rw [weightedRowNorm_neg]
    exact ((weightedRowNorm_mul_le hw V _).trans (mul_le_mul' hV hFC)).trans hCη
  obtain ⟨hU, -, hN⟩ := isUnit_and_weightedRowNorm_ringInverse_le hw0 hw hAS hFC hT
    (by norm_num)
  refine ⟨hU, hN.trans (le_of_eq ?_)⟩
  have h12 : (1 : ℝ≥0) - 1 / 2 = 1 / 2 := by
    rw [← NNReal.coe_inj, NNReal.coe_sub (by norm_num)]
    norm_num
  rw [h12]
  field_simp

end Perturbation

end Matrix
