/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Algebra.Module.BigOperators

/-!
# Möbius inversion on the lattice of subsets

For a family `f` of elements of an additive group indexed by the subsets of a finite set, the
subset sums `g U = ∑_{W ⊆ U} f W` determine `f`:

  `f Z = ∑_{U ⊆ Z} (-1)^{|Z \ U|} g U`

(`Finset.sum_powerset_neg_one_pow_card_sdiff_zsmul`). Consequently an additive map that sends
every subset sum of one family to the corresponding subset sum of another sends each member to
the corresponding member (`Finset.map_eq_of_map_sum_powerset_eq`). The additive map may be
antilinear.
-/

@[expose] public section

open Finset

namespace Finset

variable {α M : Type*} [DecidableEq α] [AddCommGroup M]

/-- The alternating sum over the subsets between `W` and `Z` is `1` if `W = Z` and `0`
otherwise. -/
theorem sum_filter_powerset_neg_one_pow_card_sdiff {W Z : Finset α} (hWZ : W ⊆ Z) :
    ∑ U ∈ Z.powerset with W ⊆ U, (-1 : ℤ) ^ #(Z \ U) = if W = Z then 1 else 0 := by
  have hbij : ∑ U ∈ Z.powerset with W ⊆ U, (-1 : ℤ) ^ #(Z \ U) =
      ∑ V ∈ (Z \ W).powerset, (-1 : ℤ) ^ #V := by
    refine sum_nbij' (fun U ↦ Z \ U) (fun V ↦ Z \ V) ?_ ?_ ?_ ?_ ?_
    · intro U hU
      rw [mem_filter, mem_powerset] at hU
      rw [mem_powerset]
      exact sdiff_subset_sdiff (subset_refl Z) hU.2
    · intro V hV
      rw [mem_powerset] at hV
      rw [mem_filter, mem_powerset]
      refine ⟨sdiff_subset, fun x hx ↦ mem_sdiff.2 ⟨hWZ hx, fun hxV ↦ ?_⟩⟩
      exact (mem_sdiff.1 (hV hxV)).2 hx
    · intro U hU
      rw [mem_filter, mem_powerset] at hU
      exact sdiff_sdiff_eq_self hU.1
    · intro V hV
      rw [mem_powerset] at hV
      exact sdiff_sdiff_eq_self (hV.trans sdiff_subset)
    · intro U _
      rfl
  rw [hbij, sum_powerset_neg_one_pow_card]
  by_cases h : W = Z
  · subst h
    simp
  · have hne : Z \ W ≠ ∅ := fun he ↦ h (subset_antisymm hWZ (sdiff_eq_empty_iff_subset.1 he))
    simp only [hne, h, ite_false]

/-- **Möbius inversion on the lattice of subsets**: `f Z = ∑_{U ⊆ Z} (-1)^{|Z \ U|} g U` for the
subset sums `g U = ∑_{W ⊆ U} f W`. -/
theorem sum_powerset_neg_one_pow_card_sdiff_zsmul (f : Finset α → M) (Z : Finset α) :
    ∑ U ∈ Z.powerset, (-1 : ℤ) ^ #(Z \ U) • ∑ W ∈ U.powerset, f W = f Z := by
  simp_rw [smul_sum]
  rw [sum_comm' (t' := Z.powerset) (s' := fun W ↦ Z.powerset.filter (W ⊆ ·))]
  · rw [sum_eq_single Z]
    · rw [← sum_smul, sum_filter_powerset_neg_one_pow_card_sdiff (subset_refl Z)]
      simp
    · intro W hW hWZ
      rw [mem_powerset] at hW
      rw [← sum_smul, sum_filter_powerset_neg_one_pow_card_sdiff hW]
      simp [hWZ]
    · intro h
      exact absurd (mem_powerset.2 (subset_refl Z)) h
  · intro U W
    simp only [mem_powerset, mem_filter]
    constructor
    · rintro ⟨hU, hW⟩
      exact ⟨⟨hU, hW⟩, hW.trans hU⟩
    · rintro ⟨⟨hU, hW⟩, -⟩
      exact ⟨hU, hW⟩

omit [DecidableEq α] in
/-- **A symmetry of the subset sums is a symmetry of each member**: if an additive map `T` sends
every subset sum `∑_{W ⊆ U} H W`, `U ⊆ Z`, to `∑_{W ⊆ U} H' W`, then `T (H Z) = H' Z`. -/
theorem map_eq_of_map_sum_powerset_eq {M' : Type*} [AddCommGroup M'] (T : M →+ M')
    (H : Finset α → M) (H' : Finset α → M') (Z : Finset α)
    (h : ∀ U ⊆ Z, T (∑ W ∈ U.powerset, H W) = ∑ W ∈ U.powerset, H' W) : T (H Z) = H' Z := by
  classical
  rw [← sum_powerset_neg_one_pow_card_sdiff_zsmul H Z, map_sum,
    ← sum_powerset_neg_one_pow_card_sdiff_zsmul H' Z]
  refine sum_congr rfl fun U hU ↦ ?_
  rw [map_zsmul, h U (mem_powerset.1 hU)]

end Finset
