/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.TraceNormChain
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.Schatten.Powers

/-!
# The Schatten 4-norm of block-diagonal matrices

The Schatten `4`-norm is the Hilbert–Schmidt norm of `T†T`, `‖T‖₄⁴ = ‖T†T‖₂²`
(`LinearMap.schattenNorm_four_pow_eq`, from `s_j(T†T) = s_j(T)²`), so for a matrix it is the sum
of the squared entries of `Tᴴ T` (`Matrix.schattenNorm_four_pow_eq_sum`). Hence

* `Matrix.schattenNorm_four_pow_blockDiagonal_le`: a block-diagonal matrix with blocks `F_k` of
  size `m` has `‖⊕ F_k‖₄⁴ ≤ m ∑_k ‖F_k‖⁴`;
* `Matrix.schattenNorm_conjTranspose_mul_mul_le`: conjugation by a contraction `V`, `‖V‖ ≤ 1`,
  does not increase the Schatten norms, `‖Vᴴ B V‖_p ≤ ‖B‖_p`.

These bound the Schatten `4`-norm of a translation-invariant resolvent by its Bloch blocks
([TP1] eq:term-Bloch-Schatten).

## References

* [TP1] *Terminal measure and pressure* (`QED3/Submanuscripts/Terminal measure and pressure
  (TP1)/TPM1.tex`), proof of Proposition 4.2, eq:term-Bloch-Schatten.
-/

@[expose] public section

open Finset Module

namespace LinearMap

variable {𝕜 : Type*} [RCLike 𝕜] {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- **`‖T‖₄⁴ = ‖T†T‖₂²`**: the singular values of `T†T` are the squares of those of `T`. -/
theorem schattenNorm_four_pow_eq (T : E →ₗ[𝕜] F) :
    T.schattenNorm 4 ^ 4 = (adjoint T ∘ₗ T).schattenNorm 2 ^ 2 := by
  set D := finrank 𝕜 E
  have hσ : ∀ j, (adjoint T ∘ₗ T).singularValues j = T.singularValues j ^ 2 := fun j ↦ by
    simpa using T.singularValues_adjoint_comp_self_pow (N := 1) one_ne_zero j
  have h1 : T.schattenNorm 4 ^ (4 : ℝ) = ∑ i ∈ Finset.range D, T.singularValues i ^ (4 : ℝ) := by
    rw [T.schattenNorm_eq_sum_range (by norm_num) (finrank_range_le T),
      ← Real.rpow_mul (sum_nonneg fun i _ ↦ Real.rpow_nonneg (T.singularValues_nonneg i) _)]
    norm_num [D]
  have h2 : (adjoint T ∘ₗ T).schattenNorm 2 ^ (2 : ℝ) =
      ∑ i ∈ Finset.range D, (adjoint T ∘ₗ T).singularValues i ^ (2 : ℝ) := by
    rw [(adjoint T ∘ₗ T).schattenNorm_eq_sum_range (by norm_num) (finrank_range_le _),
      ← Real.rpow_mul (sum_nonneg fun i _ ↦ Real.rpow_nonneg
        ((adjoint T ∘ₗ T).singularValues_nonneg i) _)]
    norm_num [D]
  have e4 : T.schattenNorm 4 ^ 4 = T.schattenNorm 4 ^ (4 : ℝ) := by
    rw [← Real.rpow_natCast]; norm_num
  have e2 : (adjoint T ∘ₗ T).schattenNorm 2 ^ 2 = (adjoint T ∘ₗ T).schattenNorm 2 ^ (2 : ℝ) := by
    rw [← Real.rpow_natCast]; norm_num
  rw [e4, e2, h1, h2]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [hσ, ← Real.rpow_natCast, ← Real.rpow_mul (T.singularValues_nonneg i)]
  norm_num

end LinearMap

namespace Matrix

open scoped Matrix.Norms.L2Operator

variable {𝕜 : Type*} [RCLike 𝕜] {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
  [DecidableEq l] [DecidableEq m] [DecidableEq n]

omit [Fintype l] [DecidableEq l] in
theorem toEuclideanLin_mul_comp (A : Matrix l m 𝕜) (B : Matrix m n 𝕜) :
    toEuclideanLin (A * B) = (toEuclideanLin A).comp (toEuclideanLin B) := by
  ext x i
  simp [toEuclideanLin, mulVec_mulVec]

omit [DecidableEq m] in
/-- **The Schatten `4`-norm of a matrix**: `‖T‖₄⁴ = ∑_{i,j} |(Tᴴ T)_{ij}|²`. -/
theorem schattenNorm_four_pow_eq_sum (T : Matrix m n 𝕜) :
    (toEuclideanLin T).schattenNorm 4 ^ 4 = ∑ j, ∑ i, ‖(Tᴴ * T) i j‖ ^ 2 := by
  classical
  rw [LinearMap.schattenNorm_four_pow_eq, ← toEuclideanLin_conjTranspose_eq_adjoint,
    ← toEuclideanLin_mul_comp, LinearMap.schattenNorm_two_sq _ (EuclideanSpace.basisFun n 𝕜)]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine sum_congr rfl fun i _ ↦ ?_
  simp [toEuclideanLin, mulVec_single, mulVec, dotProduct, Matrix.col, Matrix.mul_apply]

/-- The squared entries of a matrix are at most its dimension times its squared norm. -/
theorem sum_sum_norm_sq_le_card_mul (K : Matrix m m 𝕜) :
    ∑ j, ∑ i, ‖K i j‖ ^ 2 ≤ Fintype.card m * ‖K‖ ^ 2 := by
  calc ∑ j, ∑ i, ‖K i j‖ ^ 2 ≤ ∑ _j : m, ‖K‖ ^ 2 := sum_le_sum fun j _ ↦ by
        have h := sum_norm_mulVec_sq_le K (Pi.single j 1)
        have hcol : ∀ k, (K *ᵥ Pi.single j 1) k = K k j := fun k ↦ by simp [mulVec_single]
        have hone : ∑ k, ‖(Pi.single j (1 : 𝕜) : m → 𝕜) k‖ ^ 2 = 1 := by
          simp [Pi.single_apply, apply_ite]
        simpa only [hcol, hone, mul_one] using h
    _ = Fintype.card m * ‖K‖ ^ 2 := by simp

/-- **The Schatten `4`-norm of a block-diagonal matrix**: `‖⊕ F_k‖₄⁴ ≤ m ∑_k ‖F_k‖⁴`. -/
theorem schattenNorm_four_pow_blockDiagonal_le {o : Type*} [Fintype o] [DecidableEq o]
    (F : o → Matrix m m 𝕜) :
    (toEuclideanLin (blockDiagonal F)).schattenNorm 4 ^ 4 ≤
      Fintype.card m * ∑ k, ‖F k‖ ^ 4 := by
  rw [schattenNorm_four_pow_eq_sum, blockDiagonal_conjTranspose, ← blockDiagonal_mul]
  have hent : ∀ (b : m × o), ∑ a : m × o, ‖blockDiagonal (fun k ↦ (F k)ᴴ * F k) a b‖ ^ 2 =
      ∑ i, ‖((F b.2)ᴴ * F b.2) i b.1‖ ^ 2 := fun b ↦ by
    rw [Fintype.sum_prod_type, sum_comm, sum_eq_single b.2 (fun k _ hk ↦ by
      simp [blockDiagonal_apply, hk]) (by simp)]
    simp [blockDiagonal_apply]
  rw [Fintype.sum_prod_type, sum_comm]
  simp only [hent]
  rw [mul_sum]
  refine sum_le_sum fun k _ ↦ ?_
  refine (sum_sum_norm_sq_le_card_mul _).trans ?_
  rw [l2_opNorm_conjTranspose_mul_self]
  ring_nf
  rfl

/-- **Conjugation by a contraction** does not increase the Schatten norms:
`‖Vᴴ B V‖_p ≤ ‖B‖_p` for `‖V‖ ≤ 1`. -/
theorem schattenNorm_conjTranspose_mul_mul_le {r c : Type*} [Fintype r] [Fintype c]
    [DecidableEq r] [DecidableEq c] {V : Matrix r c 𝕜} (hV : ‖V‖ ≤ 1) (B : Matrix r r 𝕜)
    {p : ℝ} (hp : 0 < p) :
    (toEuclideanLin (Vᴴ * B * V)).schattenNorm p ≤ (toEuclideanLin B).schattenNorm p := by
  rw [toEuclideanLin_mul_comp, toEuclideanLin_mul_comp]
  have h1 := LinearMap.schattenNorm_comp_le_norm_mul hp (toEuclideanLin Vᴴ)
    ((toEuclideanLin B).comp (toEuclideanLin V))
  have h2 := LinearMap.schattenNorm_comp_le_mul_norm hp (toEuclideanLin B) (toEuclideanLin V)
  rw [norm_toContinuousLinearMap_toEuclideanLin] at h1 h2
  rw [l2_opNorm_conjTranspose] at h1
  have hB := (toEuclideanLin B).schattenNorm_nonneg (p := p)
  have hV0 := norm_nonneg V
  calc _ ≤ ‖V‖ * ((toEuclideanLin B).comp (toEuclideanLin V)).schattenNorm p := h1
    _ ≤ 1 * ((toEuclideanLin B).schattenNorm p * ‖V‖) :=
        mul_le_mul hV h2 (LinearMap.schattenNorm_nonneg _) zero_le_one
    _ ≤ (toEuclideanLin B).schattenNorm p := by nlinarith

end Matrix
