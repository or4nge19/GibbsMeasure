/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Data.Fintype.BigOperators

/-!
# The box of `ℕ`-valued functions below `n` as functions to `Fin n`

The finset `Fintype.piFinset fun _ : ι ↦ Finset.range n` of the functions `ι → ℕ` with all
values below `n` is equivalent to `ι → Fin n` by an equivalence that keeps each function (it
reads the same values in `Fin n`), and it has `n ^ card ι` elements.

## Main results

* `Fintype.exists_equiv_piFinset_range`: the equivalence, with the coercion property.
* `Fintype.card_coe_piFinset_range`: the number of elements.
-/

@[expose] public section

namespace Fintype

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The box `{f : ι → ℕ | ∀ i, f i < n}`, as the finset `piFinset fun _ ↦ range n`, is
equivalent to `ι → Fin n` by an equivalence `e` that keeps each function:
`(u : ι → ℕ) = fun i ↦ (e u i : ℕ)`. -/
theorem exists_equiv_piFinset_range (n : ℕ) :
    ∃ e : ↥(piFinset fun _ : ι ↦ Finset.range n) ≃ (ι → Fin n),
      ∀ u : ↥(piFinset fun _ : ι ↦ Finset.range n), (u : ι → ℕ) = fun i ↦ (e u i : ℕ) :=
  ⟨{ toFun := fun u i ↦ ⟨(u : ι → ℕ) i, Finset.mem_range.1 (mem_piFinset.1 u.2 i)⟩
     invFun := fun a ↦ ⟨fun i ↦ (a i : ℕ), mem_piFinset.2 fun i ↦ Finset.mem_range.2 (a i).2⟩
     left_inv := fun _ ↦ rfl
     right_inv := fun _ ↦ rfl }, fun _ ↦ rfl⟩

/-- The box `{f : ι → ℕ | ∀ i, f i < n}` has `n ^ card ι` elements. -/
theorem card_coe_piFinset_range (n : ℕ) :
    Fintype.card ↥(piFinset fun _ : ι ↦ Finset.range n) = n ^ Fintype.card ι := by
  rw [Fintype.card_coe, card_piFinset]
  simp

end Fintype

/-- info:
'Fintype.exists_equiv_piFinset_range'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fintype.exists_equiv_piFinset_range

/-- info:
'Fintype.card_coe_piFinset_range'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fintype.card_coe_piFinset_range
