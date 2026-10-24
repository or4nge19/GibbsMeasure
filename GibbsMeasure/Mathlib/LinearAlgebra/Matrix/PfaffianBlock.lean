/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.Pfaffian
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring

/-!
# The Pfaffian of the block matrix `[[0, N], [-Nᵀ, 0]]`

For `N : Matrix (Fin k) (Fin k) R` over a commutative ring, the skew-symmetric block matrix
`[[0, N], [-Nᵀ, 0]]`, indexed by `Fin (k + k)` through `finSumFinEquiv`, has Pfaffian
`(-1) ^ (k choose 2) * det N`. This evaluates the Pfaffian in Wick's theorem when the generators
split into `k` fields and `k` conjugate fields
(`ExteriorAlgebra.gaussianMoment_one_map_pairMap_ofFn_append`).

## Main results

* `pfaffian_submatrix_cast`: the Pfaffian is invariant under `Fin.cast`.
* `pfaffian_reindex_fromBlocks_zero_neg_transpose_zero`:
  `pf (reindex finSumFinEquiv finSumFinEquiv (fromBlocks 0 N (-Nᵀ) 0)) = (-1) ^ k.choose 2 * det N`.

Proof: induction on `k` by the first-row expansion `pfaffian_succ_succ` (after `Fin.cast` from
`Fin (k + 1 + (k + 1))` to `Fin (k + k + 2)`). Row `0` meets the first block only in zeros; in
the second block, column `k + 1 + b` carries `N 0 b` with sign `(-1) ^ (k + b)`, and deleting rows
and columns `0` and `k + 1 + b` leaves the same block matrix for `N` without row `0` and
column `b`. The Laplace expansion `det_succ_row_zero` and `(k + 1).choose 2 = k + k.choose 2`
close the induction.

## Searches

Pin `d13f23b7`: `rg -i pfaffian .lake/packages/mathlib/Mathlib` finds nothing, and
`gh search prs --repo leanprover-community/mathlib4 Pfaffian --state open` finds nothing
(2026-10-24). In the carrier, `rg -l pfaffian GibbsMeasure` hits only `Matrix/Pfaffian.lean`
(first-row definition, `pfaffian_congr_of_lt`, `pfaffian_of_odd`; it records that
`pf A ^ 2 = det A` and the perfect-matching sum are not proved) and `ExteriorAlgebra/Wick.lean`;
no Pfaffian of a block matrix. Block identities in Mathlib are determinantal only:
`det_fromBlocks_zero₂₁`, `det_fromBlocks_zero₁₂` (`Determinant/Basic.lean`), `det_fromBlocks₁₁`,
`det_fromBlocks₂₂`, `det_fromBlocks_one₁₁`, `det_fromBlocks_one₂₂` (`SchurComplement.lean`),
`SymplecticGroup.J` with `J_det_mul_J_det`. `Fin.succAbove` has no value lemma (`val_succAbove`,
`coe_succAbove`: none in Mathlib or core), hence the local `hval`.
-/

@[expose] public section

open Finset

namespace Matrix

variable {R : Type*} [CommRing R]

/-- The Pfaffian is invariant under `Fin.cast`. -/
theorem pfaffian_submatrix_cast {m n : ℕ} (h : m = n) (A : Matrix (Fin n) (Fin n) R) :
    pfaffian (A.submatrix (Fin.cast h) (Fin.cast h)) = pfaffian A := by
  subst h
  rfl

/-- **The Pfaffian of `[[0, N], [-Nᵀ, 0]]`** is `(-1) ^ (k choose 2) * det N`. -/
theorem pfaffian_reindex_fromBlocks_zero_neg_transpose_zero :
    ∀ {k : ℕ} (N : Matrix (Fin k) (Fin k) R),
      pfaffian (reindex finSumFinEquiv finSumFinEquiv (fromBlocks 0 N (-Nᵀ) 0)) =
        (-1) ^ k.choose 2 * det N
  | 0, N => by simp
  | k + 1, N => by
    have hval {n : ℕ} (p : Fin (n + 1)) (i : Fin n) :
        ((p.succAbove i : Fin (n + 1)) : ℕ) = if (i : ℕ) < p then (i : ℕ) else i + 1 := by
      simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
      split_ifs <;> simp
    have h : k + k + 2 = k + 1 + (k + 1) := by omega
    set B := reindex finSumFinEquiv finSumFinEquiv (fromBlocks 0 N (-Nᵀ) 0)
    have h0 : Fin.cast h 0 = Fin.castAdd (k + 1) 0 := Fin.ext rfl
    rw [← pfaffian_submatrix_cast h, pfaffian_succ_succ]
    refine (Fin.sum_univ_add (a := k) (b := k + 1) _).trans ?_
    rw [det_succ_row_zero, Finset.sum_eq_zero, zero_add, mul_sum]
    · refine sum_congr rfl fun b _ ↦ ?_
      have hb : Fin.cast h (Fin.succ (n := k + k + 1) (Fin.natAdd k b)) =
          Fin.natAdd (k + 1) b :=
        Fin.ext (by simp; omega)
      have hl (a : Fin k) : Fin.cast h (Fin.succAbove (n := k + k) (Fin.natAdd k b)
          (Fin.castAdd k a)).succ = Fin.castAdd (k + 1) a.succ := by
        refine Fin.ext ?_
        simp only [Fin.val_cast, Fin.val_succ, hval, Fin.val_castAdd, Fin.val_natAdd]
        split_ifs <;> omega
      have hr (c : Fin k) : Fin.cast h (Fin.succAbove (n := k + k) (Fin.natAdd k b)
          (Fin.natAdd k c)).succ = Fin.natAdd (k + 1) (b.succAbove c) := by
        refine Fin.ext ?_
        simp only [Fin.val_cast, Fin.val_succ, hval, Fin.val_natAdd]
        split_ifs <;> omega
      have hsub : ((B.submatrix (Fin.cast h) (Fin.cast h)).submatrix
          (fun l ↦ (Fin.succAbove (n := k + k) (Fin.natAdd k b) l).succ)
          (fun l ↦ (Fin.succAbove (n := k + k) (Fin.natAdd k b) l).succ)) =
          reindex finSumFinEquiv finSumFinEquiv (fromBlocks 0 (N.submatrix Fin.succ b.succAbove)
            (-(N.submatrix Fin.succ b.succAbove)ᵀ) 0) := by
        ext i j
        refine Fin.addCases (fun a ↦ ?_) (fun c ↦ ?_) i <;>
          refine Fin.addCases (fun a' ↦ ?_) (fun c' ↦ ?_) j <;>
          simp only [submatrix_apply, hl, hr] <;>
          simp [B, -Fin.natAdd_eq_addNat]
      rw [submatrix_apply, h0, hb, hsub, pfaffian_reindex_fromBlocks_zero_neg_transpose_zero]
      simp [B, Nat.choose_succ_succ, -Fin.natAdd_eq_addNat]
      ring
    · intro a _
      have ha : Fin.cast h (Fin.succ (n := k + k + 1) (Fin.castAdd (k + 1) a)) =
          Fin.castAdd (k + 1) a.succ := Fin.ext (by simp)
      simp [B, h0, ha]

end Matrix
