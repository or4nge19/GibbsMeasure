/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.MarginalPrecision

/-!
# A tower of constrained Gaussian integrations

A renormalization group tower of Gaussian integrations (T. Bałaban, CMP 109 (1987), (1.3)–(1.5)
at order `g⁰`): levels `Y 0, Y 1, …` (`Y 0` the finest fields), surjective one-step constraints
`q j : Y j → Y (j + 1)` (the linearised averages), a form `P` on the finest fields and forms
`S j` on the fields of level `j + 1` (the gauge fixing of that level). The precision of level
`j + 1` is the marginal precision of level `j` along `q j` plus `S j`
(`Matrix.towerPrecision`), and the normaliser of step `j` is the constrained Gaussian normaliser
`Z^{(j)} = ∫ δ(q_j x) e^{-⟨x, P_j x⟩/2} dx` (`Matrix.logConstrainedGaussian`, CMP 109 (1.4)).

**Theorem** (`Matrix.sum_logConstrainedGaussian_towerPrecision`). If every `q j` is surjective
and every `P_j` is nondegenerate on `ker q_j`, then
`∑_{j < k} log Z^{(j)} = log Z(P + ∑_{j < k} Q_{j+1}ᵀ S_j Q_{j+1}, Q_k)`, `Q_k = q_{k-1} ⋯ q_0`
(`Matrix.towerConstraint`; the pulled-back forms `Matrix.towerPullback`,
`Matrix.towerPullback_eq_sum`): **the product of the normalisers of the tower is the one-shot
normaliser of the composed constraint**, with the gauge fixings of all levels pulled back to the
finest fields. The one-shot compression is then nondegenerate as well. No form is assumed
invertible: the precisions of the levels are degenerate along the coarse gauge directions, and
only their compressions to the kernels of the constraints enter.
-/

@[expose] public section

open Matrix

namespace Matrix

universe u

/-- **The composed constraint of a tower**: `Q_0 = 1`, `Q_{k+1} = Q'_k q_0` with `Q'` the
composed constraint of the tower shifted by one level, i.e. `Q_k = q_{k-1} ⋯ q_0`. -/
noncomputable def towerConstraint : {Y : ℕ → Type u} → [∀ j, Fintype (Y j)] →
    [∀ j, DecidableEq (Y j)] → (∀ j, Matrix (Y (j + 1)) (Y j) ℝ) → (k : ℕ) →
      Matrix (Y k) (Y 0) ℝ
  | _, _, _, _, 0 => 1
  | Y, _, _, q, k + 1 => towerConstraint (Y := fun j ↦ Y (j + 1)) (fun j ↦ q (j + 1)) k * q 0

/-- **The precisions of a tower**: `P_0 = P`, `P_{j+1} = marginalPrecision P_j q_j + S_j`. -/
noncomputable def towerPrecision : {Y : ℕ → Type u} → [∀ j, Fintype (Y j)] →
    [∀ j, DecidableEq (Y j)] → (∀ j, Matrix (Y (j + 1)) (Y j) ℝ) →
      (∀ j, Matrix (Y (j + 1)) (Y (j + 1)) ℝ) → Matrix (Y 0) (Y 0) ℝ → (k : ℕ) →
        Matrix (Y k) (Y k) ℝ
  | _, _, _, _, _, P, 0 => P
  | Y, _, _, q, S, P, k + 1 =>
      towerPrecision (Y := fun j ↦ Y (j + 1)) (fun j ↦ q (j + 1)) (fun j ↦ S (j + 1))
        (marginalPrecision P (q 0) + S 0) k

/-- **The forms of the levels pulled back to the finest fields**:
`∑_{j < k} Q_{j+1}ᵀ S_j Q_{j+1}` (`towerPullback_eq_sum`). -/
noncomputable def towerPullback : {Y : ℕ → Type u} → [∀ j, Fintype (Y j)] →
    [∀ j, DecidableEq (Y j)] → (∀ j, Matrix (Y (j + 1)) (Y j) ℝ) →
      (∀ j, Matrix (Y (j + 1)) (Y (j + 1)) ℝ) → (k : ℕ) → Matrix (Y 0) (Y 0) ℝ
  | _, _, _, _, _, 0 => 0
  | Y, _, _, q, S, k + 1 =>
      (q 0)ᵀ * (S 0 + towerPullback (Y := fun j ↦ Y (j + 1)) (fun j ↦ q (j + 1))
        (fun j ↦ S (j + 1)) k) * q 0

variable {Y : ℕ → Type u} [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)]

@[simp]
theorem towerConstraint_zero (q : ∀ j, Matrix (Y (j + 1)) (Y j) ℝ) : towerConstraint q 0 = 1 :=
  rfl

theorem towerConstraint_succ (q : ∀ j, Matrix (Y (j + 1)) (Y j) ℝ) (k : ℕ) :
    towerConstraint q (k + 1) =
      towerConstraint (Y := fun j ↦ Y (j + 1)) (fun j ↦ q (j + 1)) k * q 0 :=
  rfl

@[simp]
theorem towerPrecision_zero (q : ∀ j, Matrix (Y (j + 1)) (Y j) ℝ)
    (S : ∀ j, Matrix (Y (j + 1)) (Y (j + 1)) ℝ) (P : Matrix (Y 0) (Y 0) ℝ) :
    towerPrecision q S P 0 = P :=
  rfl

theorem towerPrecision_succ (q : ∀ j, Matrix (Y (j + 1)) (Y j) ℝ)
    (S : ∀ j, Matrix (Y (j + 1)) (Y (j + 1)) ℝ) (P : Matrix (Y 0) (Y 0) ℝ) (k : ℕ) :
    towerPrecision q S P (k + 1) =
      towerPrecision (Y := fun j ↦ Y (j + 1)) (fun j ↦ q (j + 1)) (fun j ↦ S (j + 1))
        (marginalPrecision P (q 0) + S 0) k :=
  rfl

/-- The composed constraint is `Q_{k+1} = q_k Q_k`. -/
theorem towerConstraint_succ' (q : ∀ j, Matrix (Y (j + 1)) (Y j) ℝ) (k : ℕ) :
    towerConstraint q (k + 1) = q k * towerConstraint q k := by
  induction k generalizing Y with
  | zero => rw [towerConstraint_succ, towerConstraint_zero, towerConstraint_zero, Matrix.one_mul,
      Matrix.mul_one]
  | succ k ih => rw [towerConstraint_succ, ih (Y := fun j ↦ Y (j + 1)) (fun j ↦ q (j + 1)),
      towerConstraint_succ q k, Matrix.mul_assoc]

/-- The pulled-back forms are `∑_{j < k} Q_{j+1}ᵀ S_j Q_{j+1}`. -/
theorem towerPullback_eq_sum (q : ∀ j, Matrix (Y (j + 1)) (Y j) ℝ)
    (S : ∀ j, Matrix (Y (j + 1)) (Y (j + 1)) ℝ) (k : ℕ) :
    towerPullback q S k = ∑ j ∈ Finset.range k,
      (towerConstraint q (j + 1))ᵀ * S j * towerConstraint q (j + 1) := by
  induction k generalizing Y with
  | zero => rfl
  | succ k ih =>
    rw [towerPullback, ih (Y := fun j ↦ Y (j + 1)) (fun j ↦ q (j + 1)) (fun j ↦ S (j + 1)),
      Finset.sum_range_succ', Matrix.mul_add, Matrix.add_mul, add_comm]
    congr 1
    · rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [towerConstraint_succ q (j + 1), transpose_mul]
      simp only [Matrix.mul_assoc]
    · rw [towerConstraint_succ, towerConstraint_zero, Matrix.one_mul]

/-- The composed constraint of surjective steps is surjective. -/
theorem isUnit_det_towerConstraint (q : ∀ j, Matrix (Y (j + 1)) (Y j) ℝ) (k : ℕ)
    (hq : ∀ j < k, IsUnit (q j * (q j)ᵀ).det) :
    IsUnit (towerConstraint q k * (towerConstraint q k)ᵀ).det := by
  induction k generalizing Y with
  | zero => simp
  | succ k ih =>
    rw [towerConstraint_succ]
    exact isUnit_det_mul_mul_transpose (hq 0 (by omega))
      (ih (Y := fun j ↦ Y (j + 1)) (fun j ↦ q (j + 1)) fun j hj ↦ hq (j + 1) (by omega))

/-- **The normalisers of a tower telescope to the one-shot normaliser** (CMP 109 (1.3)–(1.4) at
order `g⁰`; RS7 Proposition 6.2): if every step is surjective and every precision `P_j` is
nondegenerate on `ker q_j`, then
`∑_{j < k} log Z(P_j, q_j) = log Z(P + ∑_{j < k} Q_{j+1}ᵀ S_j Q_{j+1}, Q_k)`, and the one-shot
form is nondegenerate on `ker Q_k`. -/
theorem sum_logConstrainedGaussian_towerPrecision (q : ∀ j, Matrix (Y (j + 1)) (Y j) ℝ)
    (S : ∀ j, Matrix (Y (j + 1)) (Y (j + 1)) ℝ) (P : Matrix (Y 0) (Y 0) ℝ) (k : ℕ)
    (hq : ∀ j < k, IsUnit (q j * (q j)ᵀ).det)
    (hC : ∀ j < k, IsUnit (compression (kernelProj (q j)) (towerPrecision q S P j)).det) :
    ∑ j ∈ Finset.range k, logConstrainedGaussian (towerPrecision q S P j) (q j) =
        logConstrainedGaussian (P + towerPullback q S k) (towerConstraint q k) ∧
      IsUnit (compression (kernelProj (towerConstraint q k)) (P + towerPullback q S k)).det := by
  induction k generalizing Y with
  | zero =>
    have hK : kernelProj (1 : Matrix (Y 0) (Y 0) ℝ) = 0 := by simp [kernelProj]
    refine ⟨?_, ?_⟩
    · simp only [Finset.range_zero, Finset.sum_empty, towerConstraint_zero,
        logConstrainedGaussian, hK, compression, zero_add, sub_zero, det_one, Real.log_one,
        transpose_one, Matrix.mul_one, sub_self, zero_div, zero_mul]
    · simp only [towerConstraint_zero, hK, compression, Matrix.zero_mul, Matrix.mul_zero,
        zero_add, sub_zero, det_one, isUnit_one]
  | succ k ih =>
    set q' : ∀ j, Matrix (Y (j + 1 + 1)) (Y (j + 1)) ℝ := fun j ↦ q (j + 1)
    set S' : ∀ j, Matrix (Y (j + 1 + 1)) (Y (j + 1 + 1)) ℝ := fun j ↦ S (j + 1)
    set P' := marginalPrecision P (q 0) + S 0
    set T := towerPullback (Y := fun j ↦ Y (j + 1)) q' S' k
    have hq0 := hq 0 (by omega)
    obtain ⟨hsum, hT⟩ := ih (Y := fun j ↦ Y (j + 1)) q' S' P' (fun j hj ↦ hq (j + 1) (by omega))
      fun j hj ↦ hC (j + 1) (by omega)
    have hQ' := isUnit_det_towerConstraint (Y := fun j ↦ Y (j + 1)) q' k
      (fun j hj ↦ hq (j + 1) (by omega))
    have hpull : towerPullback q S (k + 1) = (q 0)ᵀ * (S 0 + T) * q 0 := rfl
    have hC0 : IsUnit (compression (kernelProj (q 0)) (P + towerPullback q S (k + 1))).det := by
      rw [hpull, compression_kernelProj_add hq0]
      exact hC 0 (by omega)
    have hM : marginalPrecision (P + towerPullback q S (k + 1)) (q 0) = P' + T := by
      rw [hpull, marginalPrecision_add hq0, add_assoc]
    have hC' : IsUnit (compression (kernelProj (towerConstraint (Y := fun j ↦ Y (j + 1)) q' k))
        (marginalPrecision (P + towerPullback q S (k + 1)) (q 0))).det := by
      rw [hM]
      exact hT
    rw [towerConstraint_succ]
    refine ⟨?_, ?_⟩
    · rw [logConstrainedGaussian_mul hq0 hQ' hC0 hC', Finset.sum_range_succ', hpull,
        logConstrainedGaussian_add hq0, ← hpull, hM, ← hsum, add_comm]
      rfl
    · have h := det_compression_kernelProj_mul_comp hq0 hQ' hC0
      have hr := isUnit_det_mul_mul_transpose hq0 hQ'
      refine isUnit_iff_ne_zero.2 fun h0 ↦ ?_
      rw [h0, zero_mul] at h
      exact (((hC0.mul hC').mul hq0).mul hQ').ne_zero h.symm

end Matrix
