/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Matrices acting on vectors with values in a module

A matrix `X : Matrix m n R` over a semiring acts on vectors with values in an `R`-module,
`matrixAct X v = fun i ↦ ∑ⱼ X(i, j) • v(j)` (for `A = R` this is `X *ᵥ v`,
`matrixAct_eq_mulVec`): the rectangular form of the action of `Matrix.Module.matrixModule`, which
Mathlib has only for square matrices. It is multiplicative (`matrixAct_mul`, `one_matrixAct`),
additive in both arguments, commutes with scalars commuting with the entries (`matrixAct_smul`)
and with linear maps applied pointwise (`map_matrixAct`),
and is a continuous linear map `matrixActCLM 𝕜 X` for such scalars `𝕜`. In sup norms, a matrix
with rows `∑ⱼ |X(i, j)| ≤ C` acts with norm at most `C` (`norm_matrixAct_le`,
`norm_matrixActCLM_le`).

**Row sums.** Entries `|X(i, j)| ≤ C f(i, j)` with `∑ⱼ f(i, j) ≤ κ` give rows at most `C κ`
(`sum_abs_apply_le_of_abs_apply_le`), and the rows of a product are at most the products of the
row bounds (`sum_abs_mul_apply_le`).
-/

@[expose] public section

open Matrix

/-! ### Real matrices acting on vectors with values in a real module -/

section Act

variable {l m n R A : Type*} [Fintype n]

/-- A matrix acting coordinatewise on vectors with values in a module:
`(X v)(i) = ∑ⱼ X(i, j) • v(j)`; for `A = R` this is `X *ᵥ v` (`matrixAct_eq_mulVec`). -/
def matrixAct [Semiring R] [AddCommMonoid A] [Module R A] (X : Matrix m n R) (v : n → A) :
    m → A :=
  fun i ↦ ∑ j, X i j • v j

section Semiring

variable [Semiring R] [AddCommMonoid A] [Module R A]

theorem matrixAct_apply (X : Matrix m n R) (v : n → A) (i : m) :
    matrixAct X v i = ∑ j, X i j • v j :=
  rfl

theorem matrixAct_eq_mulVec (X : Matrix m n R) (v : n → R) : matrixAct X v = X *ᵥ v := by
  funext i
  simp [matrixAct, mulVec, dotProduct]

theorem matrixAct_mul [Fintype l] (X : Matrix m l R) (Y : Matrix l n R) (v : n → A) :
    matrixAct (X * Y) v = matrixAct X (matrixAct Y v) := by
  funext i
  simp only [matrixAct, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

theorem one_matrixAct [DecidableEq n] (v : n → A) : matrixAct (1 : Matrix n n R) v = v := by
  funext i
  simp [matrixAct, Matrix.one_apply]

theorem zero_matrixAct (v : n → A) : matrixAct (0 : Matrix m n R) v = 0 := by
  funext i
  simp [matrixAct]

theorem add_matrixAct (X Y : Matrix m n R) (v : n → A) :
    matrixAct (X + Y) v = matrixAct X v + matrixAct Y v := by
  funext i
  simp [matrixAct, add_smul, Finset.sum_add_distrib]

theorem matrixAct_zero (X : Matrix m n R) : matrixAct X (0 : n → A) = 0 := by
  funext i
  simp [matrixAct]

theorem matrixAct_add (X : Matrix m n R) (v w : n → A) :
    matrixAct X (v + w) = matrixAct X v + matrixAct X w := by
  funext i
  simp [matrixAct, smul_add, Finset.sum_add_distrib]

theorem matrixAct_smul {S : Type*} [Monoid S] [DistribMulAction S A] [SMulCommClass R S A]
    (X : Matrix m n R) (s : S) (v : n → A) : matrixAct X (s • v) = s • matrixAct X v := by
  funext i
  simp [matrixAct, smul_comm (X i _) s, Finset.smul_sum]

end Semiring

section Ring

variable [Ring R] [AddCommGroup A] [Module R A]

theorem neg_matrixAct (X : Matrix m n R) (v : n → A) : matrixAct (-X) v = -matrixAct X v := by
  funext i
  simp [matrixAct, neg_smul]

theorem sub_matrixAct (X Y : Matrix m n R) (v : n → A) :
    matrixAct (X - Y) v = matrixAct X v - matrixAct Y v := by
  rw [sub_eq_add_neg, add_matrixAct, neg_matrixAct, sub_eq_add_neg]

theorem matrixAct_neg (X : Matrix m n R) (v : n → A) : matrixAct X (-v) = -matrixAct X v := by
  funext i
  simp [matrixAct, smul_neg]

theorem matrixAct_sub (X : Matrix m n R) (v w : n → A) :
    matrixAct X (v - w) = matrixAct X v - matrixAct X w := by
  rw [sub_eq_add_neg, matrixAct_add, matrixAct_neg, sub_eq_add_neg]

end Ring

/-- A linear map applied pointwise commutes with a matrix acting coordinatewise. -/
theorem map_matrixAct {R B : Type*} [Semiring R] [AddCommMonoid A] [Module R A]
    [AddCommMonoid B] [Module R B] (f : A →ₗ[R] B) (X : Matrix m n R) (v : n → A) :
    (fun i ↦ f (matrixAct X v i)) = matrixAct X (fun j ↦ f (v j)) := by
  funext i
  simp [matrixAct_apply, map_sum, map_smul]

section Continuous

variable (𝕜 : Type*) [Semiring 𝕜] [Semiring R] [AddCommMonoid A]
  [Module R A] [Module 𝕜 A] [SMulCommClass R 𝕜 A] [TopologicalSpace A] [ContinuousAdd A]
  [ContinuousConstSMul R A]

/-- `v ↦ X v` as a continuous `𝕜`-linear map, for scalars `𝕜` commuting with `R`. -/
def matrixActCLM (X : Matrix m n R) : (n → A) →L[𝕜] (m → A) where
  toFun := matrixAct X
  map_add' := matrixAct_add X
  map_smul' c v := matrixAct_smul X c v
  cont := continuous_pi fun i ↦ continuous_finsetSum _ fun j _ ↦
    (continuous_apply j).const_smul (X i j)

theorem matrixActCLM_apply (X : Matrix m n R) (v : n → A) :
    matrixActCLM 𝕜 X v = matrixAct X v :=
  rfl

end Continuous

section Norm

variable [SeminormedAddCommGroup A] [NormedSpace ℝ A]

/-- `‖(X v)(i)‖ ≤ (∑ⱼ |X(i, j)|) ‖v‖`, `‖v‖` the sup norm. -/
theorem norm_matrixAct_apply_le (X : Matrix m n ℝ) (v : n → A) (i : m) :
    ‖matrixAct X v i‖ ≤ (∑ j, |X i j|) * ‖v‖ := by
  rw [matrixAct_apply, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (abs_nonneg _)

/-- **Sup norm of the action**: rows `∑ⱼ |X(i, j)| ≤ C` give `‖X v‖ ≤ C ‖v‖`. -/
theorem norm_matrixAct_le [Fintype m] {X : Matrix m n ℝ} {C : ℝ} (hC₀ : 0 ≤ C)
    (hC : ∀ i, ∑ j, |X i j| ≤ C) (v : n → A) : ‖matrixAct X v‖ ≤ C * ‖v‖ :=
  (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦
    (norm_matrixAct_apply_le X v i).trans (mul_le_mul_of_nonneg_right (hC i) (norm_nonneg v))

/-- The operator norm of the action in sup norms is at most any bound on its rows. -/
theorem norm_matrixActCLM_le (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 A]
    [SMulCommClass ℝ 𝕜 A] [Fintype m] {X : Matrix m n ℝ} {C : ℝ} (hC₀ : 0 ≤ C)
    (hC : ∀ i, ∑ j, |X i j| ≤ C) : ‖matrixActCLM 𝕜 (A := A) X‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC₀ (norm_matrixAct_le hC₀ hC)

end Norm

end Act

/-! ### Row sums -/

section RowSum

variable {I J K : Type*} [Fintype J]

/-- Entries `|X(i, j)| ≤ C f(i, j)` with `∑ⱼ f(i, j) ≤ κ` give rows `∑ⱼ |X(i, j)| ≤ C κ`. -/
theorem sum_abs_apply_le_of_abs_apply_le {X : Matrix I J ℝ} {C κ : ℝ} (f : I → J → ℝ)
    (hC : 0 ≤ C) (hX : ∀ i j, |X i j| ≤ C * f i j) (hκ : ∀ i, ∑ j, f i j ≤ κ) (i : I) :
    ∑ j, |X i j| ≤ C * κ :=
  calc ∑ j, |X i j| ≤ ∑ j, C * f i j := Finset.sum_le_sum fun j _ ↦ hX i j
    _ = C * ∑ j, f i j := (Finset.mul_sum _ _ _).symm
    _ ≤ C * κ := mul_le_mul_of_nonneg_left (hκ i) hC

/-- Rows of a product: `∑ₖ |(X Y)(i, k)| ≤ a b` for rows of `X` at most `a` and of `Y` at most
`b`. -/
theorem sum_abs_mul_apply_le [Fintype K] {X : Matrix I J ℝ} {Y : Matrix J K ℝ} {a b : ℝ}
    (hb : 0 ≤ b) (hX : ∀ i, ∑ j, |X i j| ≤ a) (hY : ∀ j, ∑ k, |Y j k| ≤ b) (i : I) :
    ∑ k, |(X * Y) i k| ≤ a * b :=
  calc ∑ k, |(X * Y) i k| ≤ ∑ k, ∑ j, |X i j| * |Y j k| :=
        Finset.sum_le_sum fun k _ ↦ by
          rw [Matrix.mul_apply]
          exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp only [abs_mul])
    _ = ∑ j, |X i j| * ∑ k, |Y j k| := by rw [Finset.sum_comm]; simp only [Finset.mul_sum]
    _ ≤ ∑ j, |X i j| * b :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hY j) (abs_nonneg _)
    _ = (∑ j, |X i j|) * b := (Finset.sum_mul _ _ _).symm
    _ ≤ a * b := mul_le_mul_of_nonneg_right (hX i) hb

end RowSum
