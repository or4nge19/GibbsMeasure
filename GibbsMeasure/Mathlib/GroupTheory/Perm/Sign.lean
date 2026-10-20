/-
Copyright (c) 2026 AxiomaticX. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.End
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.List.Nodup
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.Perm.Sign
public import GibbsMeasure.Mathlib.GroupTheory.Perm.Cycle.Count
public import GibbsMeasure.Mathlib.Logic.Equiv.Option
public import GibbsMeasure.Mathlib.Logic.Equiv.Sigma

/-!
# Finite permutation sign sums

This file records reusable cancellation lemmas for the sign character of a finite symmetric group.
Multiplication by a fixed transposition bijects the positive and negative sign fibers, so the
signed sum over all permutations vanishes as soon as the underlying type has two distinct points.

## Tags

permutation, sign, symmetric group, finite sum

Ported from ManyBody `ManyBody/ToMathlib/GroupTheory/Perm/Sign.lean`
at `1a9977c0` (module patch `99c9a1fe`).
Adapted to the Mathlib linter set: an unused `change` is removed.
-/

@[expose] public section


open Equiv

namespace Equiv.Perm

variable {α R : Type*} [Fintype α] [DecidableEq α]

/-- The sign of a finite permutation as the product of the signs of the parts of its cycle-length
partition.

Fixed points appear as parts of size `1`, whose factor is `1`. -/
theorem sign_eq_prod_partition_parts (σ : Perm α) :
    sign σ = (σ.partition.parts.map fun n => (-1 : ℤˣ) ^ (n - 1)).prod := by
  rw [parts_partition]
  rw [Multiset.map_add, Multiset.prod_add]
  rw [sign_of_cycleType']
  have hmap :
      Multiset.map (fun n => -((-1 : ℤˣ) ^ n)) σ.cycleType =
        Multiset.map (fun n => (-1 : ℤˣ) ^ (n - 1)) σ.cycleType := by
    refine Multiset.map_congr rfl ?_
    intro n hn
    rcases n with _ | n
    · exact (not_lt_of_ge (two_le_of_mem_cycleType hn) zero_lt_two).elim
    rcases n with _ | n
    · exact (not_lt_of_ge (two_le_of_mem_cycleType hn) (by decide : 1 < 2)).elim
    simp [pow_succ]
  rw [hmap]
  simp

/-- Cast a product of the signs `(-1) ^ (n - 1)` from `ℤˣ` through `ℤ` into a commutative ring. -/
theorem intCast_multiset_prod_neg_one_pow_sub_one [CommRing R] (s : Multiset ℕ) :
    (((s.map fun n => (-1 : ℤˣ) ^ (n - 1)).prod : ℤ) : R) =
      (s.map fun n => (-1 : R) ^ (n - 1)).prod := by
  change (((Units.coeHom ℤ) ((s.map fun n => (-1 : ℤˣ) ^ (n - 1)).prod) : ℤ) : R) = _
  rw [map_multiset_prod (Units.coeHom ℤ)]
  rw [Int.cast_multiset_prod]
  rw [Multiset.map_map, Multiset.map_map]
  apply congrArg Multiset.prod
  refine Multiset.map_congr rfl ?_
  intro n _hn
  simp [Units.val_pow_eq_pow_val]

/-- The integer sign of a finite permutation, cast into any commutative ring, as a product over the
parts of its cycle-length partition. -/
theorem intCast_sign_eq_prod_partition_parts [CommRing R] (σ : Perm α) :
    (((sign σ : ℤ) : R)) =
      (σ.partition.parts.map fun n => (-1 : R) ^ (n - 1)).prod := by
  rw [sign_eq_prod_partition_parts σ]
  exact intCast_multiset_prod_neg_one_pow_sub_one (R := R) σ.partition.parts

/-- A full-support cycle has the one-block sign `(-1) ^ (card α - 1)`.

This is the sign contribution in the one-block fiber of the future partition-lattice Möbius
enumeration. -/
theorem intCast_sign_of_isCycle_support_eq_univ [CommRing R]
    {σ : Perm α} (hσ : σ.IsCycle) (hsupp : σ.support = Finset.univ) :
    (((sign σ : ℤ) : R)) = (-1 : R) ^ (Fintype.card α - 1) := by
  rw [intCast_sign_eq_prod_partition_parts (R := R), parts_partition, hσ.cycleType, hsupp]
  simp

/-- The signed sum over full-support cycles is the number of those cycles times the one-block
cycle sign.

The remaining combinatorial count is the standard `(card α - 1)!` count of cyclic orders. -/
theorem sum_intCast_sign_isCycle_support_eq_univ [CommRing R] :
    (∑ σ : {σ : Perm α // σ.IsCycle ∧ σ.support = Finset.univ},
        (((sign σ.1 : ℤ) : R))) =
      (Fintype.card {σ : Perm α // σ.IsCycle ∧ σ.support = Finset.univ} : R) *
        (-1 : R) ^ (Fintype.card α - 1) := by
  calc
    (∑ σ : {σ : Perm α // σ.IsCycle ∧ σ.support = Finset.univ},
        (((sign σ.1 : ℤ) : R))) =
        ∑ _σ : {σ : Perm α // σ.IsCycle ∧ σ.support = Finset.univ},
          (-1 : R) ^ (Fintype.card α - 1) := by
      refine Finset.sum_congr rfl ?_
      intro σ _hσ
      exact intCast_sign_of_isCycle_support_eq_univ (R := R) σ.2.1 σ.2.2
    _ = (Fintype.card {σ : Perm α // σ.IsCycle ∧ σ.support = Finset.univ} : R) *
        (-1 : R) ^ (Fintype.card α - 1) := by
      simp

/-- The signed sum over full-support cycles is the closed one-block Möbius factor
`(card α - 1)! * (-1) ^ (card α - 1)` when `α` has at least two elements. -/
theorem sum_intCast_sign_isCycle_support_eq_factorial_mul [CommRing R]
    (hα : 2 ≤ Fintype.card α) :
    (∑ σ : {σ : Perm α // σ.IsCycle ∧ σ.support = Finset.univ},
        (((sign σ.1 : ℤ) : R))) =
      (Nat.factorial (Fintype.card α - 1) : R) *
        (-1 : R) ^ (Fintype.card α - 1) := by
  rw [sum_intCast_sign_isCycle_support_eq_univ]
  rw [card_isCycle_support_univ_eq_factorial_pred (α := α) hα]

/-- Multiplication by a fixed transposition bijects the `+1` and `-1` sign fibers. -/
theorem card_ofSign_one_eq_card_ofSign_neg_one_of_ne {a b : α} (hab : a ≠ b) :
    (ofSign (α := α) (1 : ℤˣ)).card = (ofSign (α := α) (-1 : ℤˣ)).card := by
  refine Finset.card_bij
    (s := (ofSign (α := α) (1 : ℤˣ) : Finset (Perm α)))
    (t := (ofSign (α := α) (-1 : ℤˣ) : Finset (Perm α)))
    (fun σ _ => swap a b * σ) ?mem ?inj ?surj
  · intro σ hσ
    rw [mem_ofSign] at hσ ⊢
    rw [sign_mul, sign_swap hab, hσ]
    norm_num
  · intro σ _hσ τ _hτ h
    exact mul_left_cancel h
  · intro τ hτ
    refine ⟨swap a b * τ, ?_, ?_⟩
    · rw [mem_ofSign] at hτ ⊢
      rw [sign_mul, sign_swap hab, hτ]
      norm_num
    · rw [← mul_assoc, swap_mul_self, one_mul]

/-- The signed sum over a finite symmetric group is zero when two distinct points are fixed.

The target ring is arbitrary: the proof pairs signs through the `+1`/`-1` fibers, so it does not
use division by two or a characteristic assumption. -/
theorem sum_intCast_sign_eq_zero_of_ne [CommRing R] {a b : α} (hab : a ≠ b) :
    (∑ σ : Perm α, (((sign σ : ℤ) : R))) = 0 := by
  have hcard := card_ofSign_one_eq_card_ofSign_neg_one_of_ne (α := α) hab
  have hsplit :
      (∑ σ : Perm α, (((sign σ : ℤ) : R))) =
        (∑ σ ∈ ofSign (α := α) (1 : ℤˣ), (((sign σ : ℤ) : R))) +
          ∑ σ ∈ ofSign (α := α) (-1 : ℤˣ), (((sign σ : ℤ) : R)) := by
    rw [← ofSign_disjUnion (α := α)]
    exact Finset.sum_disjUnion ofSign_disjoint
  rw [hsplit]
  have hpos :
      (∑ σ ∈ ofSign (α := α) (1 : ℤˣ), (((sign σ : ℤ) : R))) =
        ((ofSign (α := α) (1 : ℤˣ)).card : R) := by
    calc
      (∑ σ ∈ ofSign (α := α) (1 : ℤˣ), (((sign σ : ℤ) : R))) =
          ∑ σ ∈ ofSign (α := α) (1 : ℤˣ), (1 : R) := by
        refine Finset.sum_congr rfl ?_
        intro σ hσ
        rw [mem_ofSign] at hσ
        simp [hσ]
      _ = ((ofSign (α := α) (1 : ℤˣ)).card : R) := by
        simp
  have hneg :
      (∑ σ ∈ ofSign (α := α) (-1 : ℤˣ), (((sign σ : ℤ) : R))) =
        -((ofSign (α := α) (-1 : ℤˣ)).card : R) := by
    calc
      (∑ σ ∈ ofSign (α := α) (-1 : ℤˣ), (((sign σ : ℤ) : R))) =
          ∑ σ ∈ ofSign (α := α) (-1 : ℤˣ), (-1 : R) := by
        refine Finset.sum_congr rfl ?_
        intro σ hσ
        rw [mem_ofSign] at hσ
        simp [hσ]
      _ = -((ofSign (α := α) (-1 : ℤˣ)).card : R) := by
        simp
  rw [hpos, hneg, hcard]
  exact add_neg_cancel _

/-- The signed sum over the symmetric group of a non-subsingleton finite type is zero. -/
theorem sum_intCast_sign_eq_zero_of_not_subsingleton [CommRing R] (hα : ¬ Subsingleton α) :
    (∑ σ : Perm α, (((sign σ : ℤ) : R))) = 0 := by
  have hex : ∃ a b : α, a ≠ b := by
    by_contra hn
    apply hα
    constructor
    intro a b
    by_contra hab
    exact hn ⟨a, b, hab⟩
  rcases hex with ⟨a, b, hab⟩
  exact sum_intCast_sign_eq_zero_of_ne (α := α) (R := R) hab

/-- The sum over all permutations of the sign product over the parts of their cycle-length
partitions vanishes on a non-subsingleton finite type. -/
theorem sum_prod_partition_parts_neg_one_pow_sub_one_eq_zero_of_not_subsingleton
    [CommRing R] (hα : ¬ Subsingleton α) :
    (∑ σ : Perm α, (σ.partition.parts.map fun n => (-1 : R) ^ (n - 1)).prod) = 0 := by
  rw [← sum_intCast_sign_eq_zero_of_not_subsingleton (α := α) (R := R) hα]
  refine Finset.sum_congr rfl ?_
  intro σ _hσ
  exact (intCast_sign_eq_prod_partition_parts (R := R) σ).symm

section Sigma

variable {ι : Type*} {β : ι → Type*}

/-- A one-fiber `sigmaCongrRight` is the extension of that fiber permutation to the whole sigma
type, fixing every other fiber. -/
theorem sigmaCongrRight_mulSingle_eq_extendDomain [DecidableEq ι]
    (i : ι) (σ : Perm (β i)) :
    sigmaCongrRight (Pi.mulSingle i σ) =
      σ.extendDomain (Equiv.sigmaFiberSubtypeEquiv β i) := by
  apply Equiv.ext
  intro x
  rcases x with ⟨j, b⟩
  by_cases hji : j = i
  · subst j
    change sigmaCongrRight (Pi.mulSingle i σ)
        (((Equiv.sigmaFiberSubtypeEquiv β i) b : {x : Sigma β // x.1 = i}) : Sigma β) =
      (σ.extendDomain (Equiv.sigmaFiberSubtypeEquiv β i))
        (((Equiv.sigmaFiberSubtypeEquiv β i) b : {x : Sigma β // x.1 = i}) : Sigma β)
    rw [Equiv.Perm.extendDomain_apply_image]
    simp [Pi.mulSingle]
  · rw [Equiv.Perm.extendDomain_apply_not_subtype]
    · simp [Pi.mulSingle, hji]
    · intro h
      exact hji h

/-- Sign of a one-fiber `sigmaCongrRight`: extending a permutation by fixed points preserves
its sign. -/
theorem sign_sigmaCongrRight_mulSingle [DecidableEq ι] [Fintype ι]
    [∀ i, DecidableEq (β i)] [∀ i, Fintype (β i)]
    (i : ι) (σ : Perm (β i)) :
    sign (sigmaCongrRight (Pi.mulSingle i σ)) = sign σ := by
  rw [sigmaCongrRight_mulSingle_eq_extendDomain]
  rw [sign_extendDomain]

/-- The sign of the permutation induced on a sigma type by independent fiber permutations is the
product of the fiber signs. -/
theorem sign_sigmaCongrRight [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
    (F : ∀ i, Perm (β i)) :
    sign (sigmaCongrRight F) = ∏ i, sign (F i) := by
  classical
  obtain ⟨l, hl, mem_l⟩ := Finite.exists_univ_list ι
  have l_to_finset : l.toFinset = Finset.univ := by
    apply eq_top_iff.mpr
    intro i _hi
    exact List.mem_toFinset.mpr (mem_l i)
  have hF : (l.map fun i => Pi.mulSingle i (F i)).prod = F := by
    ext j x
    rw [Pi.list_prod_apply]
    simp only [List.map_map]
    change ((l.map fun i => Pi.mulSingle i (F i) j).prod) x = F j x
    rw [List.prod_map_eq_pow_single j]
    · rw [List.count_eq_one_of_mem hl (mem_l j)]
      simp [Pi.mulSingle]
    · intro i hij _hi
      exact Pi.mulSingle_eq_of_ne' (M := fun i => Perm (β i)) hij (F i)
  calc
    sign (sigmaCongrRight F) =
        sign (sigmaCongrRight ((l.map fun i => Pi.mulSingle i (F i)).prod)) := by
      rw [hF]
    _ = sign ((l.map fun i => sigmaCongrRight (Pi.mulSingle i (F i))).prod) := by
      change sign ((sigmaCongrRightHom β) ((l.map fun i => Pi.mulSingle i (F i)).prod)) = _
      rw [map_list_prod]
      congr 1
      apply congrArg List.prod
      rw [List.map_map]
      apply List.map_congr_left
      intro i _hi
      exact sigmaCongrRightHom_apply β (Pi.mulSingle i (F i))
    _ = (l.map fun i => sign (sigmaCongrRight (Pi.mulSingle i (F i)))).prod := by
      rw [map_list_prod]
      apply congrArg List.prod
      rw [List.map_map]
      apply List.map_congr_left
      intro i _hi
      rfl
    _ = (l.map fun i => sign (F i)).prod := by
      apply congrArg List.prod
      apply List.map_congr_left
      intro i _hi
      exact sign_sigmaCongrRight_mulSingle i (F i)
    _ = ∏ i, sign (F i) := by
      rw [← l_to_finset, ← List.prod_toFinset _ hl]

end Sigma

section OptionSigma

variable {ι : Type*} {β : Option ι → Type*}

/-- Sign factorization for `sigmaCongrRight` over an `Option`-indexed dependent sigma type.  The
`none` fiber splits off, leaving the sigma over the `some` fibers. -/
theorem sign_sigmaCongrRight_option [Fintype ι] [DecidableEq ι]
    [∀ o, Fintype (β o)] [∀ o, DecidableEq (β o)]
    (F : ∀ o, Perm (β o)) :
    sign (Equiv.Perm.sigmaCongrRight F) =
      sign (F none) * sign (Equiv.Perm.sigmaCongrRight fun i : ι => F (some i)) := by
  classical
  let e := Equiv.sigmaOptionEquivSum β
  let G : Perm (β none ⊕ Σ i : ι, β (some i)) :=
    Equiv.Perm.sumCongr (F none) (Equiv.Perm.sigmaCongrRight fun i : ι => F (some i))
  have hconj : sign (Equiv.Perm.sigmaCongrRight F) = sign G := by
    refine sign_eq_sign_of_equiv _ _ e ?_
    intro x
    rcases x with ⟨(_ | i), b⟩ <;> rfl
  rw [hconj]
  simp [G]

/-- Induction-step form of `Equiv.Perm.sign_sigmaCongrRight_option`: if the sign factorization is
known for the `some` fibers, it follows for the `Option`-indexed sigma type. -/
theorem sign_sigmaCongrRight_option_eq_prod [Fintype ι] [DecidableEq ι]
    [∀ o, Fintype (β o)] [∀ o, DecidableEq (β o)]
    (F : ∀ o, Perm (β o))
    (hsome : sign (Equiv.Perm.sigmaCongrRight fun i : ι => F (some i)) =
      ∏ i : ι, sign (F (some i))) :
    sign (Equiv.Perm.sigmaCongrRight F) = ∏ o : Option ι, sign (F o) := by
  rw [sign_sigmaCongrRight_option (F := F), hsome]
  rw [Fintype.prod_option]

end OptionSigma

end Equiv.Perm
