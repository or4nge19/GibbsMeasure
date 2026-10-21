/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Ring

/-!
# The Pfaffian of a square matrix

`Matrix.pfaffian A` is the Pfaffian of `A : Matrix (Fin m) (Fin m) R` over a commutative ring,
defined by expansion along the first row:
`pf A = ∑ⱼ (-1) ^ j A 0 (j + 1) pf (A with rows and columns 0 and j + 1 removed)`, with
`pf = 1` in size `0` and `pf = 0` in size `1`. This is the first-row recursion of the classical
Pfaffian of a skew-symmetric matrix; for every `A` it reads only the entries above the diagonal
(`pfaffian_congr_of_lt`).

## Main results

* `pfaffian_succ_succ`: the expansion along the first row.
* `pfaffian_fin_zero`, `pfaffian_fin_one`, `pfaffian_fin_two`, `pfaffian_fin_four`: sizes `0`, `1`,
  `2`, `4`.
* `pfaffian_of_odd`: the Pfaffian vanishes in odd size.
* `pfaffian_congr_of_lt`: matrices agreeing above the diagonal have the same Pfaffian.

Not proved here: `pf A ^ 2 = det A` for skew-symmetric `A`, and the perfect-matching sum.

Searched (pin `d13f23b7`): `rg -i pfaffian .lake/packages/mathlib/Mathlib` finds nothing;
`gh search prs --repo leanprover-community/mathlib4 Pfaffian --state open`: none.

## References

* FBM1 (*Chamber fermion locality and local integration*) (weighted-wick): Wick's formula as a
  Pfaffian, proved by this first-row expansion.
-/

@[expose] public section

open Finset

namespace Matrix

variable {R : Type*} [CommRing R]

/-- The **Pfaffian** of a square matrix, by expansion along the first row:
`pf A = ∑ⱼ (-1) ^ j A 0 (j + 1) pf (A without rows and columns 0, j + 1)`. -/
def pfaffian : {m : ℕ} → Matrix (Fin m) (Fin m) R → R
  | 0, _ => 1
  | 1, _ => 0
  | m + 2, A => ∑ j : Fin (m + 1), (-1) ^ (j : ℕ) * A 0 j.succ *
      pfaffian (A.submatrix (fun k ↦ (j.succAbove k).succ) (fun k ↦ (j.succAbove k).succ))

@[simp]
theorem pfaffian_fin_zero (A : Matrix (Fin 0) (Fin 0) R) : pfaffian A = 1 :=
  rfl

@[simp]
theorem pfaffian_fin_one (A : Matrix (Fin 1) (Fin 1) R) : pfaffian A = 0 :=
  rfl

/-- **Expansion of the Pfaffian along the first row.** -/
theorem pfaffian_succ_succ {m : ℕ} (A : Matrix (Fin (m + 2)) (Fin (m + 2)) R) :
    pfaffian A = ∑ j : Fin (m + 1), (-1) ^ (j : ℕ) * A 0 j.succ *
      pfaffian (A.submatrix (fun k ↦ (j.succAbove k).succ) (fun k ↦ (j.succAbove k).succ)) :=
  rfl

@[simp]
theorem pfaffian_fin_two (A : Matrix (Fin 2) (Fin 2) R) : pfaffian A = A 0 1 := by
  simp [pfaffian_succ_succ]

theorem pfaffian_fin_four (A : Matrix (Fin 4) (Fin 4) R) :
    pfaffian A = A 0 1 * A 2 3 - A 0 2 * A 1 3 + A 0 3 * A 1 2 := by
  rw [pfaffian_succ_succ, Fin.sum_univ_three]
  simp only [pfaffian_fin_two, submatrix_apply]
  have e1 : ((1 : Fin 3).succAbove 0).succ = 1 := rfl
  have e2 : ((1 : Fin 3).succAbove 1).succ = 3 := rfl
  have e3 : ((2 : Fin 3).succAbove 0).succ = 1 := rfl
  have e4 : ((2 : Fin 3).succAbove 1).succ = 2 := rfl
  simp only [Fin.succAbove_zero, e1, e2, e3, e4]
  simp
  ring

/-- The Pfaffian vanishes in odd size. -/
theorem pfaffian_of_odd : ∀ {m : ℕ} (A : Matrix (Fin m) (Fin m) R), Odd m → pfaffian A = 0
  | 0, _, h => absurd h (by decide)
  | 1, _, _ => rfl
  | m + 2, A, h => by
    rw [pfaffian_succ_succ]
    refine sum_eq_zero fun j _ ↦ ?_
    rw [pfaffian_of_odd _ (by simpa [Nat.odd_add] using h), mul_zero]

/-- The Pfaffian reads only the entries above the diagonal. -/
theorem pfaffian_congr_of_lt : ∀ {m : ℕ} {A B : Matrix (Fin m) (Fin m) R},
    (∀ i j, i < j → A i j = B i j) → pfaffian A = pfaffian B
  | 0, _, _, _ => rfl
  | 1, _, _, _ => rfl
  | m + 2, A, B, h => by
    rw [pfaffian_succ_succ, pfaffian_succ_succ]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [h 0 j.succ (Fin.succ_pos j)]
    congr 1
    exact pfaffian_congr_of_lt fun k l hkl ↦
      h _ _ (Fin.succ_lt_succ_iff.2 (Fin.strictMono_succAbove j hkl))

end Matrix
