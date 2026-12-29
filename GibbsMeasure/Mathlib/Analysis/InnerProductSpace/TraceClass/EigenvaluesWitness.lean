/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.TraceClass.Eigenvalues
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Witnesses for the trace formula of positive trace-class operators

The hypotheses of the trace formula
`ContinuousLinearMap.tsum_enorm_inner_pow_apply_eq_ofReal_tsum_approximationNumber_pow` hold at
displayed data, and its conclusion is evaluated there:

* `ContinuousLinearMap.traceWitness_diagonal_one_four`: on `ℂ²` (`EuclideanSpace ℂ (Fin 2)`), the
  operator `T₀ = diag(1, 4)` of the diagonal matrix, written as `D† D` with `D = diag(1, 2)`, is
  positive, has finite trace in the standard basis, and its singular values have the power sums
  `∑ₙ sₙ(T₀)^p = 1 + 4^p` for every `p ≥ 1`. These are `5` and `17` at `p = 1, 2`, which no
  operator with a single nonzero eigenvalue of multiplicity two gives: the two distinct eigenvalues
  are seen by the conclusion. The witness does not compute the singular values themselves.
* `ContinuousLinearMap.traceWitness_zero`: at `T = 0` every hypothesis holds, every singular value
  is `0`, and both sides of the conclusion vanish; this datum is degenerate and makes no clause
  non-trivial.
-/

@[expose] public section

open scoped ENNReal InnerProduct InnerProductSpace

namespace ContinuousLinearMap

/-- **A witness with two distinct nonzero eigenvalues.** The conclusion is evaluated, not only
the hypotheses: for `T₀ = diag(1, 4)` on `ℂ²`, `T₀ ≥ 0`, its trace in the standard basis is finite
and `∑ₙ sₙ(T₀)^p = 1 + 4^p` for every `p ≥ 1`. The singular values themselves are not computed. -/
theorem traceWitness_diagonal_one_four :
    0 ≤ Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (Matrix.diagonal ![1, 4]) ∧
      ∑' i, ‖⟪(EuclideanSpace.basisFun (Fin 2) ℂ).toHilbertBasis i,
        Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (Matrix.diagonal ![1, 4])
          ((EuclideanSpace.basisFun (Fin 2) ℂ).toHilbertBasis i)⟫_ℂ‖ₑ ≠ ∞ ∧
      ∀ p : ℕ, p ≠ 0 → ∑' n, (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
        (Matrix.diagonal ![1, 4])).approximationNumber n ^ p = 1 + 4 ^ p := by
  set b := (EuclideanSpace.basisFun (Fin 2) ℂ).toHilbertBasis with hb
  have hD : Matrix.diagonal ![(1 : ℂ), 4] =
      star (Matrix.diagonal ![(1 : ℂ), 2]) * Matrix.diagonal ![(1 : ℂ), 2] := by
    rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    fin_cases i <;> norm_num
  have h0 : 0 ≤ Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (Matrix.diagonal ![1, 4]) := by
    rw [hD, map_mul, map_star]
    exact star_mul_self_nonneg _
  have hentry : ∀ (w : Fin 2 → ℂ) (i : Fin 2),
      ⟪b i, Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (Matrix.diagonal w) (b i)⟫_ℂ = w i := by
    intro w i
    simp [hb, EuclideanSpace.inner_single_left, Matrix.mulVec_diagonal]
  have hpow : ∀ q : ℕ, Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (Matrix.diagonal ![1, 4]) ^ q =
      Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (Matrix.diagonal ![1, 4 ^ q]) := by
    intro q
    rw [← map_pow, Matrix.diagonal_pow]
    congr 2
    ext i
    fin_cases i <;> simp
  have htr : ∀ q : ℕ, ∑' i, ‖⟪b i, (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
      (Matrix.diagonal ![1, 4]) ^ q) (b i)⟫_ℂ‖ₑ = ENNReal.ofReal (1 + 4 ^ q) := by
    intro q
    rw [hpow, tsum_fintype, Fin.sum_univ_two, hentry, hentry,
      ENNReal.ofReal_add zero_le_one (by positivity), ← ofReal_norm, ← ofReal_norm]
    simp
  have h1 := htr 1
  rw [pow_one, pow_one] at h1
  have hfin : ∑' i, ‖⟪b i, Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
      (Matrix.diagonal ![1, 4]) (b i)⟫_ℂ‖ₑ ≠ ∞ := by
    rw [h1]
    exact ENNReal.ofReal_ne_top
  refine ⟨h0, hfin, fun p hp ↦ ?_⟩
  have h := (tsum_enorm_inner_pow_apply_eq_ofReal_tsum_approximationNumber_pow b h0 hfin hp).2
  rw [htr p] at h
  exact ((ENNReal.ofReal_eq_ofReal_iff (by positivity) (tsum_nonneg fun n ↦
    pow_nonneg (approximationNumber_nonneg _ n) p)).1 h).symm

/-- **A degenerate witness**: it makes no clause non-trivial. At `T = 0` on a complex Hilbert
space with a Hilbert basis `b`, `0 ≤ T`, the trace is finite, every singular value is `0`, and
the trace formula holds with both sides `0`. -/
theorem traceWitness_zero {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (b : HilbertBasis ι ℂ E) :
    0 ≤ (0 : E →L[ℂ] E) ∧ ∑' i, ‖⟪b i, (0 : E →L[ℂ] E) (b i)⟫_ℂ‖ₑ ≠ ∞ ∧
      (∀ n, (0 : E →L[ℂ] E).approximationNumber n = 0) ∧
      ∀ p : ℕ, p ≠ 0 → ∑' i, ‖⟪b i, ((0 : E →L[ℂ] E) ^ p) (b i)⟫_ℂ‖ₑ =
        ENNReal.ofReal (∑' n, (0 : E →L[ℂ] E).approximationNumber n ^ p) := by
  have htr : ∑' i, ‖⟪b i, (0 : E →L[ℂ] E) (b i)⟫_ℂ‖ₑ ≠ ∞ := by simp
  refine ⟨le_rfl, htr, fun n ↦ le_antisymm ?_ (approximationNumber_nonneg _ n),
    fun p hp ↦ (tsum_enorm_inner_pow_apply_eq_ofReal_tsum_approximationNumber_pow b le_rfl htr
      hp).2⟩
  simpa using approximationNumber_le_norm_sub (T := (0 : E →L[ℂ] E)) (R := 0) (n := n)
    (rank_zero_le n)

end ContinuousLinearMap
