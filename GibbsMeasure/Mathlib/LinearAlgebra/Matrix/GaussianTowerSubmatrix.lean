/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.GaussianTower
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.GaugeSlice

/-!
# The composed constraint and the composed slice of a tower reindexed or intertwined level by level

`Matrix.towerConstraint_submatrix`: if the first `k` steps of a tower `q'` are the steps of `q`
reindexed by permutations `e j` of the levels, `q' j = (q j).submatrix (e (j + 1)) (e j)`, then
the composed constraint `Q_k = q_{k-1} ⋯ q_0` of `q'` is that of `q` reindexed by `e k` on the
rows and `e 0` on the columns. It is the form in which a symmetry that permutes the indices of
every level passes from the steps to the composed constraint.

`Matrix.towerSlice_submatrix`: if moreover the slices `σ₀'`, `σ' j` are the slices `σ₀`, `σ j`
with the rows reindexed by permutations `f j` and the columns by `e j`, then the composed slice
`(σ₀; σ_1 Q_1; …; σ_k Q_k)` of `(q', σ₀', σ')` is that of `(q, σ₀, σ)` with the rows reindexed
by the `f j`, depth by depth, and the columns by `e 0`.

`Matrix.mul_towerConstraint_eq_towerConstraint_mul`: more generally, if matrices `P j` of the
levels intertwine the first `k` steps of two towers, `P (j + 1) * q' j = q j * P j`, then they
intertwine the composed constraints, `P k * Q'_k = Q_k * P 0`. It is the form in which a symmetry
acting linearly on every level passes from the steps to the composed constraint.

`Matrix.transpose_mul_towerPullback_mul`: if moreover the `P j` carry the forms `S j` of the
levels of the first tower to the forms `S' j` of the second,
`(P (j + 1))ᵀ * S j * P (j + 1) = S' j`, then they carry the pulled-back forms
`∑_{j < k} Q_{j+1}ᵀ S_j Q_{j+1}` (`Matrix.towerPullback`, `Matrix.towerPullback_eq_sum`):
`(P 0)ᵀ * towerPullback q S k * P 0 = towerPullback q' S' k`. The `P j` need not be invertible.

Searched: Mathlib at the pin (`Matrix.submatrix_mul_equiv`, `Matrix.submatrix_one_equiv` used);
the carrier: `Matrix.towerConstraint`, `Matrix.towerConstraint_succ'`
(`LinearAlgebra/Matrix/GaussianTower`), `Matrix.towerSlice` (`LinearAlgebra/Matrix/GaugeSlice`);
no statement on a reindexed tower.
-/

@[expose] public section

open Matrix

namespace Matrix

universe u

variable {Y : ℕ → Type u} [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)]

/-- **The composed constraint of a tower reindexed level by level**: if the first `k` steps of
`q'` are those of `q` reindexed by permutations `e j` of the levels,
`q' j = (q j).submatrix (e (j + 1)) (e j)` for `j < k`, then the composed constraint `Q_k` of `q'`
is that of `q` reindexed by `e k` on the rows and `e 0` on the columns. -/
theorem towerConstraint_submatrix (q q' : ∀ j, Matrix (Y (j + 1)) (Y j) ℝ)
    (e : ∀ j, Y j ≃ Y j) (k : ℕ) (h : ∀ j < k, q' j = (q j).submatrix (e (j + 1)) (e j)) :
    towerConstraint q' k = (towerConstraint q k).submatrix (e k) (e 0) := by
  induction k with
  | zero => rw [towerConstraint_zero, towerConstraint_zero, Matrix.submatrix_one_equiv]
  | succ k ih =>
    rw [towerConstraint_succ', towerConstraint_succ', h k (Nat.lt_succ_self k),
      ih fun j hj ↦ h j (Nat.lt_succ_of_lt hj), Matrix.submatrix_mul_equiv]

/-- **The composed constraints of intertwined towers**: if matrices `P j` of the levels
intertwine the first `k` steps of two towers, `P (j + 1) * q' j = q j * P j` for `j < k`, then
they intertwine the composed constraints `Q_k = q_{k-1} ⋯ q_0`: `P k * Q'_k = Q_k * P 0`. -/
theorem mul_towerConstraint_eq_towerConstraint_mul (q q' : ∀ j, Matrix (Y (j + 1)) (Y j) ℝ)
    (P : ∀ j, Matrix (Y j) (Y j) ℝ) (k : ℕ) (h : ∀ j < k, P (j + 1) * q' j = q j * P j) :
    P k * towerConstraint q' k = towerConstraint q k * P 0 := by
  induction k with
  | zero => rw [towerConstraint_zero, towerConstraint_zero, Matrix.mul_one, Matrix.one_mul]
  | succ k ih =>
    rw [towerConstraint_succ', towerConstraint_succ', ← Matrix.mul_assoc,
      h k (Nat.lt_succ_self k), Matrix.mul_assoc, ih fun j hj ↦ h j (Nat.lt_succ_of_lt hj),
      Matrix.mul_assoc]

/-- **The pulled-back forms of intertwined towers**: if matrices `P j` of the levels intertwine
the first `k` steps of two towers, `P (j + 1) * q' j = q j * P j` for `j < k`, and carry the
forms of the levels of the first tower to those of the second,
`(P (j + 1))ᵀ * S j * P (j + 1) = S' j` for `j < k`, then they carry the pulled-back forms
`∑_{j < k} Q_{j+1}ᵀ S_j Q_{j+1}` of the first tower to those of the second:
`(P 0)ᵀ * towerPullback q S k * P 0 = towerPullback q' S' k`. -/
theorem transpose_mul_towerPullback_mul (q q' : ∀ j, Matrix (Y (j + 1)) (Y j) ℝ)
    (S S' : ∀ j, Matrix (Y (j + 1)) (Y (j + 1)) ℝ) (P : ∀ j, Matrix (Y j) (Y j) ℝ) (k : ℕ)
    (h : ∀ j < k, P (j + 1) * q' j = q j * P j)
    (hS : ∀ j < k, (P (j + 1))ᵀ * S j * P (j + 1) = S' j) :
    (P 0)ᵀ * towerPullback q S k * P 0 = towerPullback q' S' k := by
  rw [towerPullback_eq_sum, towerPullback_eq_sum, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' : j < k := Finset.mem_range.1 hj
  have hQ : P (j + 1) * towerConstraint q' (j + 1) = towerConstraint q (j + 1) * P 0 :=
    mul_towerConstraint_eq_towerConstraint_mul q q' P (j + 1) fun i hi ↦ h i (by omega)
  have e₁ : (P 0)ᵀ * ((towerConstraint q (j + 1))ᵀ * S j * towerConstraint q (j + 1)) * P 0 =
      (towerConstraint q (j + 1) * P 0)ᵀ * S j * (towerConstraint q (j + 1) * P 0) := by
    rw [Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  have e₂ : (towerConstraint q' (j + 1))ᵀ * ((P (j + 1))ᵀ * S j * P (j + 1)) *
      towerConstraint q' (j + 1) =
      (P (j + 1) * towerConstraint q' (j + 1))ᵀ * S j *
        (P (j + 1) * towerConstraint q' (j + 1)) := by
    rw [Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  rw [← hS j hj', e₁, e₂, hQ]

section Slice

universe v

variable {G : ℕ → Type v}

/-- **The composed slice of a tower reindexed level by level**: if the first `k` steps of `q'`
are those of `q` reindexed by permutations `e j` of the levels, and the slices `σ₀'`, `σ' j`
(`j < k`) are the slices `σ₀`, `σ j` with the rows reindexed by permutations `f j` and the
columns by `e j`,
then the composed slice of `(q', σ₀', σ')` is that of `(q, σ₀, σ)` with the rows reindexed by
the `f j`, depth by depth, and the columns by `e 0`. -/
theorem towerSlice_submatrix (q q' : ∀ j, Matrix (Y (j + 1)) (Y j) ℝ)
    (σ₀ σ₀' : Matrix (G 0) (Y 0) ℝ) (σ σ' : ∀ j, Matrix (G (j + 1)) (Y (j + 1)) ℝ)
    (e : ∀ j, Y j ≃ Y j) (f : ∀ j, G j ≃ G j) (k : ℕ)
    (hq : ∀ j < k, q' j = (q j).submatrix (e (j + 1)) (e j))
    (h₀ : σ₀' = σ₀.submatrix (f 0) (e 0))
    (hσ : ∀ j < k, σ' j = (σ j).submatrix (f (j + 1)) (e (j + 1))) :
    towerSlice q' σ₀' σ' k = (towerSlice q σ₀ σ k).submatrix
      (Equiv.sumCongr (f 0) (Equiv.sigmaCongrRight fun j : Fin k ↦ f (j + 1))) (e 0) := by
  ext r x
  rcases r with g | ⟨j, g⟩
  · subst h₀
    rfl
  · have hj := j.2
    have hQ := towerConstraint_submatrix q q' e (j + 1) fun i hi ↦ hq i (by omega)
    change (σ' j * towerConstraint q' (j + 1)) g x =
      (σ j * towerConstraint q (j + 1)) (f (j + 1) g) (e 0 x)
    rw [hσ j j.2, hQ, Matrix.submatrix_mul_equiv]
    rfl

end Slice

end Matrix

/-! ### Axiom guards -/

/-- info:
'Matrix.towerConstraint_submatrix' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.towerConstraint_submatrix

/-- info:
'Matrix.towerSlice_submatrix' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.towerSlice_submatrix

/-- info:
'Matrix.mul_towerConstraint_eq_towerConstraint_mul' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.mul_towerConstraint_eq_towerConstraint_mul

/-- info:
'Matrix.transpose_mul_towerPullback_mul' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.transpose_mul_towerPullback_mul
