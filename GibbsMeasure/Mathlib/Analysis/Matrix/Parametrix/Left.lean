/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.Parametrix

/-!
# Left random-walk expansions

A left parametrix `(∑ P) A = 1 - ∑ T` (`Matrix.sum_mul_eq_one_sub`: `P i = h i G i h i`,
`T i = h i G i ⁅A, h i⁆`) gives the **left walk expansion**

  `A⁻¹ = ∑_ω T ωₙ ⋯ T ω₁ P ω₀`  (`Parametrix.walkProdLeft`),

absolutely convergent with `‖A⁻¹‖_w ≤ C / (1 - q)` when `‖∑ |P|‖_w ≤ C` and `‖∑ |T|‖_w ≤ q < 1`
in the row norm of a positive submultiplicative weight
(`Matrix.isUnit_and_hasSum_walkProdLeft_of_weightedRowNorm`). Over a commutative ring it is the
transpose of the right expansion of `Aᵀ` (`Parametrix.transpose_walkProd_transpose`), whose
column norms are the row norms here.

## References

* J. Dimock, *The renormalization group according to Balaban I. Small fields*, arXiv:1108.1335,
  §2.4.
* FBM1: *Chamber fermion locality and local integration*, §4.1 (the left parametrix `S'_{y,ω}`).
-/

@[expose] public section

open Finset
open scoped NNReal Matrix

namespace Parametrix

variable {ι 𝒜 : Type*}

/-- The term `T ωₙ * ⋯ * T ω₁ * P ω₀` of a walk `ω = (ω₀, …, ωₙ)` in a left parametrix
expansion. -/
def walkProdLeft [Monoid 𝒜] (P T : ι → 𝒜) {n : ℕ} (ω : Fin (n + 1) → ι) : 𝒜 :=
  (List.ofFn fun k : Fin n ↦ T (ω k.succ)).reverse.prod * P (ω 0)

@[simp]
theorem walkProdLeft_zero [Monoid 𝒜] (P T : ι → 𝒜) (ω : Fin 1 → ι) :
    walkProdLeft P T ω = P (ω 0) := by
  simp [walkProdLeft]

/-- **The left walk terms are the transposes of the right walk terms of the transposes.** -/
theorem transpose_walkProd_transpose {X R : Type*} [Fintype X] [DecidableEq X] [CommSemiring R]
    (P T : ι → Matrix X X R) {n : ℕ} (ω : Fin (n + 1) → ι) :
    (walkProd (fun i ↦ (P i)ᵀ) (fun i ↦ (T i)ᵀ) ω)ᵀ = walkProdLeft P T ω := by
  rw [walkProd, Matrix.transpose_mul, Matrix.transpose_list_prod, Matrix.transpose_transpose,
    walkProdLeft, List.map_ofFn]
  congr 3

end Parametrix

namespace Matrix

open Parametrix

variable {ι X R : Type*} [Fintype ι] [Fintype X] [DecidableEq X] [NormedCommRing R]
  [CompleteSpace R] [IsStablyFiniteRing R] {w : X → X → ℝ≥0} {A : Matrix X X R}
  {P T : ι → Matrix X X R} {C q : ℝ≥0}

/-- **The left random-walk expansion of an inverse**, row form: if `(∑ P) A = 1 - ∑ T` and, for a
positive submultiplicative weight, `‖∑ |P|‖_w ≤ C` and `‖∑ |T|‖_w ≤ q < 1`, then `A` is a unit,
`A⁻¹ = ∑_ω T ωₙ ⋯ T ω₁ P ω₀` over all walks, absolutely convergent, and `‖A⁻¹‖_w ≤ C / (1 - q)`.
-/
theorem isUnit_and_hasSum_walkProdLeft_of_weightedRowNorm (hw0 : ∀ x y, w x y ≠ 0)
    (hw : ∀ x y z, w x z ≤ w x y * w y z) (hSA : (∑ i, P i) * A = 1 - ∑ i, T i)
    (hP : weightedRowNorm w (∑ i, (P i).map (‖·‖)) ≤ C)
    (hT : weightedRowNorm w (∑ i, (T i).map (‖·‖)) ≤ q) (hq : q < 1) :
    IsUnit A ∧
      HasSum (fun ω : (n : ℕ) × (Fin (n + 1) → ι) ↦ walkProdLeft P T ω.2) (Ring.inverse A) ∧
      weightedRowNorm w (Ring.inverse A) ≤ C / (1 - q) := by
  have hAS : Aᵀ * ∑ i, (P i)ᵀ = 1 - ∑ i, (T i)ᵀ := by
    have h := congrArg transpose hSA
    rw [transpose_mul, transpose_sub, transpose_one, transpose_sum, transpose_sum] at h
    exact h
  have hwT0 : ∀ x y, (fun j i ↦ w i j) x y ≠ 0 := fun x y ↦ hw0 y x
  have hwT : ∀ x y z, (fun j i ↦ w i j) x z ≤ (fun j i ↦ w i j) x y * (fun j i ↦ w i j) y z :=
    fun x y z ↦ by simpa only [mul_comm] using hw z y x
  have hmap : ∀ M : ι → Matrix X X R, ∑ i, ((M i)ᵀ).map (‖·‖) = (∑ i, (M i).map (‖·‖))ᵀ :=
    fun M ↦ by rw [transpose_sum]; rfl
  have hP' : weightedColNorm (fun j i ↦ w i j) (∑ i, ((P i)ᵀ).map (‖·‖)) ≤ C := by
    rw [hmap, weightedColNorm_eq_weightedRowNorm_transpose, transpose_transpose]
    exact hP
  have hT' : weightedColNorm (fun j i ↦ w i j) (∑ i, ((T i)ᵀ).map (‖·‖)) ≤ q := by
    rw [hmap, weightedColNorm_eq_weightedRowNorm_transpose, transpose_transpose]
    exact hT
  obtain ⟨hU, hsum, hN⟩ := isUnit_and_hasSum_walkProd_of_weightedColNorm hwT0 hwT hAS hP' hT' hq
  have hUA : IsUnit A := by
    rw [isUnit_iff_isUnit_det] at hU ⊢
    rwa [det_transpose] at hU
  have hinv : Ring.inverse Aᵀ = (Ring.inverse A)ᵀ := by
    rw [← nonsing_inv_eq_ringInverse, ← nonsing_inv_eq_ringInverse, transpose_nonsing_inv]
  refine ⟨hUA, ?_, ?_⟩
  · have h := hsum.matrix_transpose
    rw [hinv, transpose_transpose] at h
    simpa only [transpose_walkProd_transpose] using h
  · rw [hinv, weightedColNorm_eq_weightedRowNorm_transpose, transpose_transpose] at hN
    exact hN

end Matrix
