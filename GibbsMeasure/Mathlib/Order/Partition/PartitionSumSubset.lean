/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Order.Partition.Finpartition

/-!
# Partition sums with trivial blocks outside a subset

For block weights `κ` on the finsets of `ι` and `t ⊆ s`, if `κ` vanishes on the blocks of at least
two points not contained in `t` and is `1` on the singletons of the points of `s \ t`, then the
partition sum `∑_P ∏_{C ∈ P} κ C` over the partitions of `s` is the partition sum over the
partitions of `t`: only the refinements of the partition `{t} ∪ {{w} : w ∈ s \ t}` contribute,
and their sum factors over its parts (`Finpartition.sum_Iic_prod`).

## Main results

* `Finpartition.sum_prod_parts_eq_of_subset`.

## Searches

`Order/Partition/` of this library has `sum_Iic_prod`, `bind`, `restrict` and the transport
`mapEmbedding`; Mathlib `d13f23b7` has `Finpartition.extend` and `Finpartition.parts_bot`. No
statement compares the partition sums of `s` and of a subset (declaration search for `Iic`,
`_sdiff` and `restrict` in `Order/Partition`, and for `.extend` of `⊥`).
-/

@[expose] public section

open Finset

namespace Finpartition

variable {ι R : Type*} [DecidableEq ι] [CommSemiring R]

/-- **Partition sums with trivial blocks outside a subset**: for `t ⊆ s` nonempty, if `κ C = 0`
for every `C ⊆ s` of at least two points with `C ⊄ t`, and `κ {w} = 1` for `w ∈ s \ t`, then
`∑_{P partition of s} ∏_{C ∈ P} κ C = ∑_{P partition of t} ∏_{C ∈ P} κ C`. -/
theorem sum_prod_parts_eq_of_subset {s t : Finset ι} (hts : t ⊆ s) (ht : t.Nonempty)
    {κ : Finset ι → R} (h0 : ∀ C ⊆ s, ¬ C ⊆ t → 1 < #C → κ C = 0)
    (h1 : ∀ w ∈ s, w ∉ t → κ {w} = 1) :
    ∑ P : Finpartition s, ∏ C ∈ P.parts, κ C = ∑ P : Finpartition t, ∏ C ∈ P.parts, κ C := by
  classical
  let : LocallyFiniteOrder (Finpartition s) := Fintype.toLocallyFiniteOrder
  have hdisj : Disjoint (s \ t) t := sdiff_disjoint
  have hsup : s \ t ⊔ t = s := by rw [sup_eq_union, sdiff_union_of_subset hts]
  obtain ⟨P₀, hP₀⟩ : ∃ P₀ : Finpartition s,
      P₀.parts = insert t (⊥ : Finpartition (s \ t)).parts :=
    ⟨_, extend_parts (⊥ : Finpartition (s \ t)) ht.ne_empty hdisj hsup⟩
  have htP₀ : t ∈ P₀.parts := by
    rw [hP₀]
    exact mem_insert_self _ _
  have hsingle : ∀ w ∈ s, w ∉ t → {w} ∈ P₀.parts := fun w hws hwt ↦ by
    rw [hP₀, parts_bot]
    exact mem_insert_of_mem (mem_map_of_mem _ (mem_sdiff.2 ⟨hws, hwt⟩))
  have hzero : ∀ P ∈ (univ : Finset (Finpartition s)), P ∉ Iic P₀ →
      ∏ C ∈ P.parts, κ C = 0 := by
    intro P _ hP
    rw [mem_Iic] at hP
    obtain ⟨C, hC, hCB⟩ : ∃ C ∈ P.parts, ∀ B ∈ P₀.parts, ¬ C ⊆ B := by
      by_contra hcon
      push Not at hcon
      exact hP hcon
    refine prod_eq_zero hC (h0 C (P.subset hC) (fun h ↦ hCB t htP₀ h) ?_)
    by_contra hle
    push Not at hle
    obtain ⟨w, hw⟩ := P.nonempty_of_mem_parts hC
    have hCw : C = {w} := eq_singleton_iff_unique_mem.2
      ⟨hw, fun x hx ↦ card_le_one.1 hle x hx w hw⟩
    have hws : w ∈ s := P.subset hC hw
    by_cases hwt : w ∈ t
    · exact hCB t htP₀ (by rw [hCw]; exact singleton_subset_iff.2 hwt)
    · exact hCB {w} (hsingle w hws hwt) hCw.le
  have htnot : t ∉ (⊥ : Finpartition (s \ t)).parts := fun h ↦ by
    obtain ⟨w, hw⟩ := ht
    exact (mem_sdiff.1 ((⊥ : Finpartition (s \ t)).subset h hw)).2 hw
  have hone : ∀ B ∈ (⊥ : Finpartition (s \ t)).parts,
      ∑ Q : Finpartition B, ∏ C ∈ Q.parts, κ C = 1 := by
    intro B hB
    obtain ⟨w, hw, rfl⟩ := mem_bot_iff.1 hB
    rw [sum_eq_single ⊤
      (fun Q _ hQ ↦ absurd (eq_top_of_card_eq_one (P := Q) (card_singleton w)) hQ)
      (fun h ↦ absurd (mem_univ _) h), parts_top (singleton_nonempty w), prod_singleton]
    exact h1 w (mem_sdiff.1 hw).1 (mem_sdiff.1 hw).2
  rw [← sum_subset (subset_univ (Iic P₀)) hzero, sum_Iic_prod, hP₀, prod_insert htnot,
    prod_eq_one hone, mul_one]

end Finpartition
