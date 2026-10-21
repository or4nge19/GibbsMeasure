/-
Copyright (c) 2026 AxiomaticX. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.MeanInequalities
public import GibbsMeasure.Mathlib.Analysis.Matrix.WeightedNorm

/-!
# The Schur test

A matrix whose row sums are bounded by `R` and column sums by `C` contracts the Euclidean norm by
`√(R * C)`. This is the Schur (or Holmgren) bound; it loses nothing when the two bounds agree, so
a row-sum estimate that also holds for columns controls the `L²` operator norm with the same
constant. In particular the `L²` operator norm is at most the weighted Schur norm for any weight
`w ≥ 1` (`Matrix.l2_opNorm_le_weightedSchurNorm`), e.g. `exp (α d(x, y))` with `α ≥ 0`: a
kernel inverse controlled by the uniform weighted-kernel inverse lemma is bounded on `ℓ²` by the
same constant. The `ℓ∞` bound is Mathlib's `Matrix.linfty_opNorm_mulVec` with
`Matrix.weightedRowNorm_one`.

## Main results

* `Finset.sq_sum_mul_le_sum_mul_sum_sq`: weighted Cauchy–Schwarz.
* `Matrix.sum_norm_sq_mulVec_le_of_row_col_sum_le`: the Schur test, squared.
* `Matrix.norm_mulVec_le_sqrt_mul_of_row_col_sum_le`,
  `Matrix.l2_opNorm_le_sqrt_mul_of_row_col_sum_le`: the Schur test on `EuclideanSpace` and for
  the `L²` operator norm.
* `Matrix.l2_opNorm_le_weightedSchurNorm`: `‖A‖_{ℓ²→ℓ²} ≤ ‖A‖_w` for weights `w ≥ 1`.
* `Matrix.norm_star_dotProduct_mulVec_le_of_row_col_sum_le`: the Schur test for the quadratic
  form, `‖⟨v, A v⟩‖ ≤ √(R * C) * ∑ ‖v i‖ ^ 2`.

Port of ManyBody `ManyBody/ToMathlib/Analysis/Matrix/SchurTest.lean` (`89879fb2`, Matteo
Cipollina) to the module system, generalized from square to rectangular matrices; the operator-norm
form and the weighted bridge are new.

Searched (pin `d13f23b7`): Mathlib bounds the `L∞` operator norm by row sums
(`Matrix.linfty_opNNNorm_def`) and has the weighted Hölder inequality
`Real.inner_le_weight_mul_Lp_of_nonneg`, but no bridge from row and column sums to the `L²`
operator norm (`Matrix.l2_opNorm_def`).
-/

@[expose] public section

open scoped NNReal

/-- **Weighted Cauchy–Schwarz**: `(∑ w f) ^ 2 ≤ (∑ w) * ∑ w f ^ 2` for nonnegative weights. The
`p = 2` case of the weighted Hölder inequality, squared. -/
theorem Finset.sq_sum_mul_le_sum_mul_sum_sq {ι : Type*} (s : Finset ι) (w f : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hf : ∀ i, 0 ≤ f i) :
    (∑ i ∈ s, w i * f i) ^ 2 ≤ (∑ i ∈ s, w i) * ∑ i ∈ s, w i * f i ^ 2 := by
  have hW : (0 : ℝ) ≤ ∑ i ∈ s, w i := Finset.sum_nonneg fun i _ => hw i
  have hWF : (0 : ℝ) ≤ ∑ i ∈ s, w i * f i ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (by positivity)
  have hS : (0 : ℝ) ≤ ∑ i ∈ s, w i * f i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hf i)
  have h := Real.inner_le_weight_mul_Lp_of_nonneg s (p := 2) one_le_two w f hw hf
  have hrw : ∀ i, w i * f i ^ (2 : ℝ) = w i * f i ^ 2 := fun i => by
    rw [Real.rpow_two]
  simp only [hrw] at h
  rw [show (1 : ℝ) - (2 : ℝ)⁻¹ = 1 / 2 by norm_num, show ((2 : ℝ))⁻¹ = 1 / 2 by norm_num,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h
  calc (∑ i ∈ s, w i * f i) ^ 2
      ≤ (Real.sqrt (∑ i ∈ s, w i) * Real.sqrt (∑ i ∈ s, w i * f i ^ 2)) ^ 2 :=
        pow_le_pow_left₀ hS h 2
    _ = (∑ i ∈ s, w i) * ∑ i ∈ s, w i * f i ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hW, Real.sq_sqrt hWF]

namespace Matrix

variable {m n 𝕜 : Type*} [Fintype m] [Fintype n] [RCLike 𝕜]

/-- **The Schur test, in squared form.** Row sums bounded by `R` and column sums by `C` give
`∑ ‖(A *ᵥ v) i‖ ^ 2 ≤ R * C * ∑ ‖v j‖ ^ 2`. -/
theorem sum_norm_sq_mulVec_le_of_row_col_sum_le {A : Matrix m n 𝕜} {R C : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ i, ∑ j, ‖A i j‖ ≤ R) (hC : ∀ j, ∑ i, ‖A i j‖ ≤ C) (v : n → 𝕜) :
    ∑ i, ‖(A *ᵥ v) i‖ ^ 2 ≤ R * C * ∑ j, ‖v j‖ ^ 2 := by
  have hrow : ∀ i, ‖(A *ᵥ v) i‖ ^ 2 ≤ R * ∑ j, ‖A i j‖ * ‖v j‖ ^ 2 := by
    intro i
    have htri : ‖(A *ᵥ v) i‖ ≤ ∑ j, ‖A i j‖ * ‖v j‖ := by
      have hval : (A *ᵥ v) i = ∑ j, A i j * v j := rfl
      rw [hval]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul]
    have hcs := Finset.sq_sum_mul_le_sum_mul_sum_sq Finset.univ (fun j => ‖A i j‖)
      (fun j => ‖v j‖) (fun j => norm_nonneg _) fun j => norm_nonneg _
    have hnn : (0 : ℝ) ≤ ∑ j, ‖A i j‖ * ‖v j‖ ^ 2 :=
      Finset.sum_nonneg fun j _ => by positivity
    calc ‖(A *ᵥ v) i‖ ^ 2 ≤ (∑ j, ‖A i j‖ * ‖v j‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ (∑ j, ‖A i j‖) * ∑ j, ‖A i j‖ * ‖v j‖ ^ 2 := hcs
      _ ≤ R * ∑ j, ‖A i j‖ * ‖v j‖ ^ 2 := mul_le_mul_of_nonneg_right (hR i) hnn
  calc ∑ i, ‖(A *ᵥ v) i‖ ^ 2 ≤ ∑ i, R * ∑ j, ‖A i j‖ * ‖v j‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => hrow i
    _ = R * ∑ j, (∑ i, ‖A i j‖) * ‖v j‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        exact Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
    _ ≤ R * ∑ j, C * ‖v j‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) hR0
        exact mul_le_mul_of_nonneg_right (hC j) (by positivity)
    _ = R * C * ∑ j, ‖v j‖ ^ 2 := by
        rw [← Finset.mul_sum, mul_assoc]

/-- **The Schur test for the quadratic form.** Row sums bounded by `R` and column sums by `C` give
`‖⟨v, A v⟩‖ ≤ √(R * C) * ∑ ‖v i‖ ^ 2`. -/
theorem norm_star_dotProduct_mulVec_le_of_row_col_sum_le {A : Matrix n n 𝕜} {R C : ℝ}
    (hR0 : 0 ≤ R) (hR : ∀ i, ∑ j, ‖A i j‖ ≤ R) (hC : ∀ j, ∑ i, ‖A i j‖ ≤ C) (v : n → 𝕜) :
    ‖star v ⬝ᵥ (A *ᵥ v)‖ ≤ Real.sqrt (R * C) * ∑ i, ‖v i‖ ^ 2 := by
  have hS : 0 ≤ ∑ i, ‖v i‖ ^ 2 := Finset.sum_nonneg fun i _ ↦ by positivity
  calc ‖star v ⬝ᵥ (A *ᵥ v)‖ ≤ ∑ i, ‖v i‖ * ‖(A *ᵥ v) i‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [Pi.star_apply, norm_mul, norm_star]
    _ ≤ Real.sqrt (∑ i, ‖v i‖ ^ 2) * Real.sqrt (∑ i, ‖(A *ᵥ v) i‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ Real.sqrt (∑ i, ‖v i‖ ^ 2) * Real.sqrt (R * C * ∑ i, ‖v i‖ ^ 2) := by
        gcongr
        exact sum_norm_sq_mulVec_le_of_row_col_sum_le hR0 hR hC v
    _ = Real.sqrt (R * C) * ∑ i, ‖v i‖ ^ 2 := by
        rw [Real.sqrt_mul' _ hS, mul_left_comm, Real.mul_self_sqrt hS]

/-- **The Schur test.** Row sums bounded by `R` and column sums by `C` give the Euclidean bound
`‖A v‖ ≤ √(R * C) * ‖v‖`. -/
theorem norm_mulVec_le_sqrt_mul_of_row_col_sum_le {A : Matrix m n 𝕜} {R C : ℝ}
    (hR0 : 0 ≤ R) (hC0 : 0 ≤ C) (hR : ∀ i, ∑ j, ‖A i j‖ ≤ R) (hC : ∀ j, ∑ i, ‖A i j‖ ≤ C)
    (v : EuclideanSpace 𝕜 n) :
    ‖(EuclideanSpace.equiv m 𝕜).symm (A *ᵥ WithLp.ofLp v)‖ ≤ Real.sqrt (R * C) * ‖v‖ := by
  have hsum := sum_norm_sq_mulVec_le_of_row_col_sum_le hR0 hR hC (WithLp.ofLp v)
  have hnormA : ‖(EuclideanSpace.equiv m 𝕜).symm (A *ᵥ WithLp.ofLp v)‖
      = Real.sqrt (∑ i, ‖(A *ᵥ WithLp.ofLp v) i‖ ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    rfl
  have hnormv : ‖v‖ = Real.sqrt (∑ j, ‖WithLp.ofLp v j‖ ^ 2) := by
    rw [EuclideanSpace.norm_eq]
  rw [hnormA, hnormv, ← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt hsum

variable [DecidableEq n]

open scoped Matrix.Norms.L2Operator in
/-- **The Schur test for the `L²` operator norm**: `‖A‖ ≤ √(R * C)`. -/
theorem l2_opNorm_le_sqrt_mul_of_row_col_sum_le {A : Matrix m n 𝕜} {R C : ℝ}
    (hR0 : 0 ≤ R) (hC0 : 0 ≤ C) (hR : ∀ i, ∑ j, ‖A i j‖ ≤ R) (hC : ∀ j, ∑ i, ‖A i j‖ ≤ C) :
    ‖A‖ ≤ Real.sqrt (R * C) := by
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v ↦ ?_
  exact norm_mulVec_le_sqrt_mul_of_row_col_sum_le hR0 hC0 hR hC v

open scoped Matrix.Norms.L2Operator in
/-- **The `L²` operator norm is at most any weighted Schur norm with weights at least one.** -/
theorem l2_opNorm_le_weightedSchurNorm {w : m → n → ℝ≥0} (hw : ∀ i j, 1 ≤ w i j)
    (A : Matrix m n 𝕜) : ‖A‖ ≤ weightedSchurNorm w A := by
  have hrow : ∀ i, ∑ j, ‖A i j‖ ≤ weightedSchurNorm w A := fun i ↦ by
    have h := (sum_le_weightedRowNorm (w := w) (A := A) i).trans
      weightedRowNorm_le_weightedSchurNorm
    refine le_trans ?_ (NNReal.coe_le_coe.2 h)
    push_cast
    exact Finset.sum_le_sum fun j _ ↦
      le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast hw i j)
  have hcol : ∀ j, ∑ i, ‖A i j‖ ≤ weightedSchurNorm w A := fun j ↦ by
    have h := (sum_le_weightedColNorm (w := w) (A := A) j).trans
      weightedColNorm_le_weightedSchurNorm
    refine le_trans ?_ (NNReal.coe_le_coe.2 h)
    push_cast
    exact Finset.sum_le_sum fun i _ ↦
      le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast hw i j)
  refine (l2_opNorm_le_sqrt_mul_of_row_col_sum_le (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
    hrow hcol).trans ?_
  rw [Real.sqrt_mul_self (NNReal.coe_nonneg _)]

end Matrix
