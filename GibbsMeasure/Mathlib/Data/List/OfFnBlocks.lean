/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Lists of functions on `Fin` cut into blocks of different lengths

`∑ⱼ nⱼ` consecutive positions are cut into `m` blocks, the block `J` of length `n J` starting at
`blockStart n J = ∑_{j < J} n j`. The ordered list of the values is the concatenation of the
lists of the blocks (`List.ofFn_eq_flatten_blocks`), so an ordered product over all positions
is the ordered product over the blocks of their ordered products
(`List.prod_ofFn_eq_prod_blocks`). The position of the entry `p` of the block `J` is
`finSigmaFinEquiv ⟨J, p⟩` (`val_finSigmaFinEquiv`). The equal lengths are `List.ofFn_mul`.
-/

@[expose] public section

open Finset

/-- **The start of the block `J`**: `∑_{j < J} n j`. -/
def blockStart (n : ℕ → ℕ) (J : ℕ) : ℕ := ∑ j ∈ range J, n j

@[simp]
theorem blockStart_zero (n : ℕ → ℕ) : blockStart n 0 = 0 := by
  simp [blockStart]

theorem blockStart_succ (n : ℕ → ℕ) (J : ℕ) : blockStart n (J + 1) = blockStart n J + n J := by
  rw [blockStart, sum_range_succ, ← blockStart]

theorem blockStart_add_le (n : ℕ → ℕ) {J m : ℕ} (hJ : J < m) :
    blockStart n J + n J ≤ blockStart n m := by
  rw [← blockStart_succ]
  exact Finset.sum_le_sum_of_subset (range_subset_range.2 hJ)

namespace List

variable {α : Type*}

/-- **The values at `∑ⱼ nⱼ` positions are the concatenation of the blocks.** -/
theorem ofFn_eq_flatten_blocks (n : ℕ → ℕ) (f : ℕ → α) (m : ℕ) :
    List.ofFn (fun i : Fin (blockStart n m) ↦ f i) =
      (List.ofFn fun J : Fin m ↦ List.ofFn fun p : Fin (n J) ↦ f (blockStart n J + p)).flatten := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ_last, List.flatten_concat]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [← ih]
    have h : blockStart n (m + 1) = blockStart n m + n m := blockStart_succ n m
    rw [List.ofFn_congr h, List.ofFn_add]
    rfl

variable {M : Type*} [Monoid M]

/-- **An ordered product over `∑ⱼ nⱼ` positions is the ordered product over the blocks.** -/
theorem prod_ofFn_eq_prod_blocks (n : ℕ → ℕ) (f : ℕ → M) (m : ℕ) :
    (List.ofFn fun i : Fin (blockStart n m) ↦ f i).prod =
      (List.ofFn fun J : Fin m ↦ (List.ofFn fun p : Fin (n J) ↦ f (blockStart n J + p)).prod).prod
    := by
  rw [ofFn_eq_flatten_blocks, List.prod_flatten, List.map_ofFn]
  rfl

end List

/-- The position of the entry `p` of the block `J` of `∑ⱼ nⱼ` positions. -/
theorem val_finSigmaFinEquiv {m : ℕ} (n : Fin m → ℕ) (n' : ℕ → ℕ)
    (hn : ∀ J : Fin m, n' J = n J) (J : Fin m) (p : Fin (n J)) :
    (finSigmaFinEquiv (⟨J, p⟩ : (i : Fin m) × Fin (n i)) : ℕ) = blockStart n' J + p := by
  rw [finSigmaFinEquiv_apply, blockStart, ← Fin.sum_univ_eq_sum_range]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ (hn _).symm

theorem sum_eq_blockStart {m : ℕ} (n : Fin m → ℕ) (n' : ℕ → ℕ) (hn : ∀ J : Fin m, n' J = n J) :
    ∑ J, n J = blockStart n' m := by
  rw [blockStart, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ ↦ (hn i).symm
