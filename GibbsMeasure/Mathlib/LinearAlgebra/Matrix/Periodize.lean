/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Periodization of a matrix along finite fibres

`Matrix.periodize rowLift colProj weight A` is the matrix obtained by lifting its row and
summing the columns of `A` over each fibre of `colProj`, with a prescribed weight.  This is the
finite image-kernel construction used for periodic and antiperiodic covers.

The file proves that periodization is linear, collapses to the unique supported lift when a row
is local, intertwines matrix-vector multiplication with the corresponding weighted pullback,
and transfers any summable entrywise majorant.  The construction is independent of a particular
lattice or character.
-/

@[expose] public section

namespace Matrix

variable {R : Type*} {ι ι' κ κ' : Type*}

/-- Periodize the columns of a matrix along the fibres of `colProj`, after choosing a lift of
each output row.  `weight` contains any periodic or antiperiodic character. -/
def periodize [Fintype κ'] [DecidableEq κ] [AddCommMonoid R] [Mul R]
    (rowLift : ι → ι') (colProj : κ' → κ) (weight : κ' → R) (A : Matrix ι' κ' R) :
    Matrix ι κ R :=
  fun i j ↦ ∑ t with colProj t = j, weight t * A (rowLift i) t

@[simp]
theorem periodize_apply [Fintype κ'] [DecidableEq κ] [AddCommMonoid R] [Mul R]
    (rowLift : ι → ι') (colProj : κ' → κ) (weight : κ' → R) (A : Matrix ι' κ' R)
    (i : ι) (j : κ) :
    periodize rowLift colProj weight A i j =
      ∑ t with colProj t = j, weight t * A (rowLift i) t :=
  rfl

@[simp]
theorem periodize_zero [Fintype κ'] [DecidableEq κ] [Semiring R]
    (rowLift : ι → ι') (colProj : κ' → κ) (weight : κ' → R) :
    periodize rowLift colProj weight (0 : Matrix ι' κ' R) = 0 := by
  ext i j
  simp [periodize]

theorem periodize_add [Fintype κ'] [DecidableEq κ] [Semiring R]
    (rowLift : ι → ι') (colProj : κ' → κ) (weight : κ' → R)
    (A B : Matrix ι' κ' R) :
    periodize rowLift colProj weight (A + B) =
      periodize rowLift colProj weight A + periodize rowLift colProj weight B := by
  ext i j
  simp [periodize, mul_add, Finset.sum_add_distrib]

theorem periodize_smul [Fintype κ'] [DecidableEq κ] [CommSemiring R]
    (rowLift : ι → ι') (colProj : κ' → κ) (weight : κ' → R) (c : R)
    (A : Matrix ι' κ' R) :
    periodize rowLift colProj weight (c • A) =
      c • periodize rowLift colProj weight A := by
  ext i j
  simp [periodize, Finset.mul_sum, mul_left_comm]

/-- **Periodization intertwines the weighted pullback.** Multiplying the periodized matrix by a
vector on the quotient is the restriction, along `rowLift`, of multiplying the original matrix
by the vector pulled back with the same weight. This is the operator form of periodic and signed
image-kernel projection. -/
theorem periodize_mulVec [Fintype κ] [Fintype κ'] [DecidableEq κ]
    [CommSemiring R] (rowLift : ι → ι') (colProj : κ' → κ) (weight : κ' → R)
    (A : Matrix ι' κ' R) (v : κ → R) :
    periodize rowLift colProj weight A *ᵥ v =
      fun i ↦ (A *ᵥ fun t ↦ weight t * v (colProj t)) (rowLift i) := by
  classical
  funext i
  simp only [mulVec, dotProduct, periodize_apply, Finset.sum_mul]
  calc
    (∑ j, ∑ t with colProj t = j, weight t * A (rowLift i) t * v j) =
        ∑ j ∈ Finset.univ, ∑ t ∈ Finset.univ with colProj t = j,
          weight t * A (rowLift i) t * v (colProj t) := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro t ht
      rw [(Finset.mem_filter.1 ht).2]
    _ = ∑ t ∈ Finset.univ, weight t * A (rowLift i) t * v (colProj t) :=
      Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
    _ = ∑ t, A (rowLift i) t * (weight t * v (colProj t)) := by
      apply Finset.sum_congr rfl
      intro t _
      ring

/-- A periodized entry is the single lifted entry when the row is supported at one point of the
fibre. -/
theorem periodize_eq_single_of_support [Fintype κ'] [DecidableEq κ]
    [Semiring R] (rowLift : ι → ι') (colProj : κ' → κ) (weight : κ' → R)
    (A : Matrix ι' κ' R) (i : ι) (j : κ) (t : κ') (ht : colProj t = j)
    (hsupp : ∀ u, colProj u = j → u ≠ t → A (rowLift i) u = 0) :
    periodize rowLift colProj weight A i j = weight t * A (rowLift i) t := by
  classical
  rw [periodize_apply, Finset.sum_eq_single t]
  · intro u hu hut
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    rw [hsupp u hu hut]
    simp
  · simp [ht]

/-- Entrywise triangle inequality for a periodized matrix. -/
theorem norm_periodize_apply_le [Fintype κ'] [DecidableEq κ] [NormedRing R]
    (rowLift : ι → ι') (colProj : κ' → κ) (weight : κ' → R)
    (A : Matrix ι' κ' R) (i : ι) (j : κ) :
    ‖periodize rowLift colProj weight A i j‖ ≤
      ∑ t with colProj t = j, ‖weight t‖ * ‖A (rowLift i) t‖ := by
  rw [periodize_apply]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ ↦ norm_mul_le _ _)

/-- A summable entrywise majorant passes through periodization.  In the signed case the weights
have norm one, so the right side is exactly the image sum of the original majorant. -/
theorem norm_periodize_apply_le_of_le [Fintype κ'] [DecidableEq κ] [NormedRing R]
    (rowLift : ι → ι') (colProj : κ' → κ) (weight : κ' → R)
    (A : Matrix ι' κ' R) (majorant : ι → κ' → ℝ)
    (hweight : ∀ t, ‖weight t‖ ≤ 1)
    (hA : ∀ i t, ‖A (rowLift i) t‖ ≤ majorant i t) (i : ι) (j : κ) :
    ‖periodize rowLift colProj weight A i j‖ ≤
      ∑ t with colProj t = j, majorant i t := by
  refine (norm_periodize_apply_le rowLift colProj weight A i j).trans ?_
  refine Finset.sum_le_sum fun t _ ↦ ?_
  calc
    ‖weight t‖ * ‖A (rowLift i) t‖ ≤ 1 * majorant i t :=
      mul_le_mul (hweight t) (hA i t) (norm_nonneg _) zero_le_one
    _ = majorant i t := one_mul _

/-- Transfer of exponential off-diagonal decay through an image sum. -/
theorem norm_periodize_apply_le_exp [Fintype κ'] [DecidableEq κ] [NormedRing R]
    (rowLift : ι → ι') (colProj : κ' → κ) (weight : κ' → R)
    (A : Matrix ι' κ' R) (d' : ι → κ' → ℝ) (d : ι → κ → ℝ) (C γ K : ℝ)
    (hweight : ∀ t, ‖weight t‖ ≤ 1)
    (hA : ∀ i t, ‖A (rowLift i) t‖ ≤ C * Real.exp (-γ * d' i t))
    (himage : ∀ i j, ∑ t with colProj t = j, Real.exp (-γ * d' i t) ≤
      K * Real.exp (-γ * d i j)) (hC : 0 ≤ C) (i : ι) (j : κ) :
    ‖periodize rowLift colProj weight A i j‖ ≤
      C * K * Real.exp (-γ * d i j) := by
  calc
    ‖periodize rowLift colProj weight A i j‖ ≤
        ∑ t with colProj t = j, C * Real.exp (-γ * d' i t) :=
      norm_periodize_apply_le_of_le rowLift colProj weight A
        (fun i t ↦ C * Real.exp (-γ * d' i t)) hweight hA i j
    _ = C * ∑ t with colProj t = j, Real.exp (-γ * d' i t) := by
      rw [Finset.mul_sum]
    _ ≤ C * (K * Real.exp (-γ * d i j)) := mul_le_mul_of_nonneg_left (himage i j) hC
    _ = C * K * Real.exp (-γ * d i j) := by ring

end Matrix
