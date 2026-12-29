/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.ClusterExpansion.Mayer

/-!
# The Mayer activity of a connected block set by inclusion–exclusion

For terms with nonempty supports, a family whose union is `H`-connected is connected for contact.
So on an `H`-connected block set `Y` the Mayer activity is the sum over ALL families with union
`Y`, and inverting `∏_{sup t ⊆ U} (1 + f t) = ∑_{C, ⋃ C ⊆ U} ∏_{t ∈ C} f t` over the subsets
`U ⊆ Y` gives

`H.mayerActivity sup f Y = ∑_{U ⊆ Y} (-1)^{|Y \ U|} ∏_{sup t ⊆ U} (1 + f t)`.

* `SimpleGraph.Mayer.connected_induce_of_connected_induce_biUnion`: a family with an `H`-connected
  union is connected for contact (the converse of
  `SimpleGraph.Mayer.connected_induce_biUnion_of_connected_induce`);
* `SimpleGraph.mayerActivity_eq_sum_filter_biUnion_eq`: on an `H`-connected `Y` the Mayer
  activity is the sum over all families with union `Y`;
* `Finset.sum_powerset_filter_subset_neg_one_pow`: `∑_{S ⊆ U ⊆ Y} (-1)^{|Y \ U|} = [S = Y]`;
* `SimpleGraph.sum_powerset_neg_one_pow_mul_prod_one_add`: the inversion of the subset sums;
* `SimpleGraph.mayerActivity_eq_sum_powerset_neg_one_pow_mul_prod_one_add`: the Mayer activity of
  an `H`-connected block set by inclusion–exclusion.

This is the finite Mayer expansion `Ξ_U = ∑_{Z ⊆ U} H(Z)` and its inversion
`H(Z) = ∑_{U ⊆ Z} (-1)^{|Z \ U|} Ξ_U` in the proof of the charge symmetry of [NL1,
prop:rgnl-symmetries] (QED3.tex:12489–12494 at 31a47c5), with `K(Y)` of eq:rgnl-Mayer-activity
(QED3.tex:12004–12007, all distinct families with union `Y`).
-/

@[expose] public section

noncomputable section

open Finset

namespace Finset

variable {B R : Type*} [DecidableEq B] [CommRing R]

/-- **The signed sum over an interval of the subset lattice**:
`∑_{U ⊆ Y, S ⊆ U} (-1)^{|Y \ U|} = 1` if `S = Y` and `0` otherwise. -/
theorem sum_powerset_filter_subset_neg_one_pow (S Y : Finset B) :
    ∑ U ∈ Y.powerset with S ⊆ U, (-1 : R) ^ #(Y \ U) = if S = Y then 1 else 0 := by
  by_cases hSY : S ⊆ Y
  · have hbij : ∑ U ∈ Y.powerset with S ⊆ U, (-1 : R) ^ #(Y \ U) =
        ∑ W ∈ (Y \ S).powerset, (-1 : R) ^ #W := by
      refine sum_nbij' (fun U ↦ Y \ U) (fun W ↦ Y \ W) (fun U hU ↦ ?_) (fun W hW ↦ ?_)
        (fun U hU ↦ ?_) (fun W hW ↦ ?_) fun _ _ ↦ rfl
      · rw [mem_filter, mem_powerset] at hU
        exact mem_powerset.2 (sdiff_subset_sdiff le_rfl hU.2)
      · rw [mem_powerset] at hW
        refine mem_filter.2 ⟨mem_powerset.2 sdiff_subset, fun b hb ↦ mem_sdiff.2 ⟨hSY hb, ?_⟩⟩
        exact fun hbW ↦ (mem_sdiff.1 (hW hbW)).2 hb
      · rw [mem_filter, mem_powerset] at hU
        exact sdiff_sdiff_eq_self hU.1
      · rw [mem_powerset] at hW
        exact sdiff_sdiff_eq_self (hW.trans sdiff_subset)
    have hint := congrArg (Int.cast : ℤ → R) (sum_powerset_neg_one_pow_card (x := Y \ S))
    push_cast at hint
    have hiff : Y \ S = ∅ ↔ S = Y := sdiff_eq_empty_iff_subset.trans
      ⟨fun h ↦ subset_antisymm hSY h, fun h ↦ subset_of_eq h.symm⟩
    rw [hbij, hint]
    by_cases h : S = Y
    · rw [ite_eq_left (hiff.2 h), ite_eq_left h]
    · rw [ite_eq_right (mt hiff.1 h), ite_eq_right h]
  · rw [ite_eq_right fun h : S = Y ↦ hSY (subset_of_eq h)]
    refine sum_eq_zero fun U hU ↦ ?_
    rw [mem_filter, mem_powerset] at hU
    exact absurd (hU.2.trans hU.1) hSY

end Finset

namespace SimpleGraph

variable {B T : Type*} {H : SimpleGraph B} {sup : T → Finset B}

namespace Mayer

/-- **A family of terms with an `H`-connected union is connected for contact**, for nonempty
supports (the converse of `connected_induce_biUnion_of_connected_induce`): the blocks reachable
from a support of `s` lie in supports of the component of `s`. -/
theorem connected_induce_of_connected_induce_biUnion [DecidableEq B]
    (hne : ∀ t, (sup t).Nonempty) {C : Finset T}
    (hY : (H.induce (C.biUnion sup : Set B)).Connected) :
    ((H.overlapGraph.clusterGraph sup).induce (C : Set T)).Connected := by
  obtain ⟨⟨y₀, hy₀⟩, hch⟩ := connected_induce_iff_reflTransGen.1 hY
  refine connected_iff_reach.2 ⟨?_, fun s hs s' hs' ↦ ?_⟩
  · obtain ⟨t, ht, -⟩ := mem_biUnion.1 (mem_coe.1 hy₀)
    exact ⟨t, ht⟩
  · obtain ⟨a, ha⟩ := hne s
    have haY : a ∈ (C.biUnion sup : Set B) := mem_coe.2 (mem_biUnion.2 ⟨s, hs, ha⟩)
    have key : ∀ b, Relation.ReflTransGen (fun x y ↦ x ∈ (C.biUnion sup : Set B) ∧
        y ∈ (C.biUnion sup : Set B) ∧ H.Adj x y) a b →
        ∃ u ∈ component (H := H) (sup := sup) C s, b ∈ sup u := by
      intro b hr
      induction hr with
      | refl => exact ⟨s, self_mem_component hs, ha⟩
      | tail _ hcd ih =>
        obtain ⟨u, hu, hcu⟩ := ih
        obtain ⟨t, ht, hdt⟩ := mem_biUnion.1 (mem_coe.1 hcd.2.1)
        refine ⟨t, mem_component.2 ⟨ht, (mem_component.1 hu).2.trans ?_⟩, hdt⟩
        exact reach_of_touch hne (component_subset C s hu) ht ⟨_, hcu, _, hdt, Or.inr hcd.2.2⟩
    obtain ⟨b, hb⟩ := hne s'
    obtain ⟨u, hu, hbu⟩ := key b (hch a haY b (mem_coe.2 (mem_biUnion.2 ⟨s', hs', hb⟩)))
    exact (mem_component.1 hu).2.trans
      (reach_of_touch hne (component_subset C s hu) hs' ⟨b, hbu, b, hb, Or.inl rfl⟩)

end Mayer

variable [DecidableEq B] [Fintype T]

/-- **On an `H`-connected block set the Mayer activity is the sum over all families with union
`Y`** (nonempty supports; `Mayer.connected_induce_of_connected_induce_biUnion`): the source's
`K(Y)` of [NL1, eq:rgnl-Mayer-activity]. -/
theorem mayerActivity_eq_sum_filter_biUnion_eq {R : Type*} [CommSemiring R]
    (hne : ∀ t, (sup t).Nonempty) (f : T → R) {Y : Finset B}
    (hY : (H.induce (Y : Set B)).Connected) :
    H.mayerActivity sup f Y =
      ∑ C ∈ (univ : Finset (Finset T)).filter (fun C ↦ C.biUnion sup = Y), ∏ t ∈ C, f t := by
  unfold mayerActivity
  refine sum_congr (Finset.ext fun C ↦ ?_) fun _ _ ↦ rfl
  simp only [mem_filter, mem_univ, true_and]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨Mayer.connected_induce_of_connected_induce_biUnion hne ?_, h⟩⟩
  rw [h]
  exact hY

/-- **Inversion of the subset sums of `∏ (1 + f)`** (inclusion–exclusion):
`∑_{U ⊆ Y} (-1)^{|Y \ U|} ∏_{sup t ⊆ U} (1 + f t) = ∑_{C, ⋃_{t ∈ C} sup t = Y} ∏_{t ∈ C} f t`. -/
theorem sum_powerset_neg_one_pow_mul_prod_one_add {R : Type*} [CommRing R] (f : T → R)
    (Y : Finset B) :
    ∑ U ∈ Y.powerset, (-1 : R) ^ #(Y \ U) * ∏ t with sup t ⊆ U, (1 + f t) =
      ∑ C ∈ (univ : Finset (Finset T)).filter (fun C ↦ C.biUnion sup = Y), ∏ t ∈ C, f t := by
  have hset : ∀ U : Finset B, ((univ : Finset T).filter fun t ↦ sup t ⊆ U).powerset =
      (univ : Finset (Finset T)).filter fun C ↦ C.biUnion sup ⊆ U := fun U ↦ by
    ext C
    simp only [mem_powerset, mem_filter, mem_univ, true_and, biUnion_subset]
    exact ⟨fun h t ht ↦ (mem_filter.1 (h ht)).2, fun h t ht ↦ mem_filter.2 ⟨mem_univ _, h t ht⟩⟩
  calc ∑ U ∈ Y.powerset, (-1 : R) ^ #(Y \ U) * ∏ t with sup t ⊆ U, (1 + f t)
      = ∑ U ∈ Y.powerset, ∑ C : Finset T,
          if C.biUnion sup ⊆ U then (-1 : R) ^ #(Y \ U) * ∏ t ∈ C, f t else 0 := by
        refine sum_congr rfl fun U _ ↦ ?_
        rw [prod_one_add, hset, mul_sum, sum_filter]
    _ = ∑ C : Finset T, ∑ U ∈ Y.powerset,
          if C.biUnion sup ⊆ U then (-1 : R) ^ #(Y \ U) * ∏ t ∈ C, f t else 0 := sum_comm
    _ = ∑ C : Finset T, (∑ U ∈ Y.powerset with C.biUnion sup ⊆ U, (-1 : R) ^ #(Y \ U)) *
          ∏ t ∈ C, f t := by
        refine sum_congr rfl fun C _ ↦ ?_
        rw [sum_filter, sum_mul]
        refine sum_congr rfl fun U _ ↦ ?_
        split_ifs <;> simp
    _ = ∑ C : Finset T, if C.biUnion sup = Y then ∏ t ∈ C, f t else 0 := by
        refine sum_congr rfl fun C _ ↦ ?_
        rw [sum_powerset_filter_subset_neg_one_pow]
        split_ifs <;> simp
    _ = _ := (sum_filter _ _).symm

/-- **The Mayer activity of an `H`-connected block set by inclusion–exclusion** (nonempty
supports): `H.mayerActivity sup f Y = ∑_{U ⊆ Y} (-1)^{|Y \ U|} ∏_{sup t ⊆ U} (1 + f t)`. At
`f t = e^{V t} - 1` the products are `exp ∑_{sup t ⊆ U} V t` ([NL1, proof of
prop:rgnl-symmetries], `H(Z) = ∑_{U ⊆ Z} (-1)^{|Z \ U|} Ξ_U`, QED3.tex:12489–12492). -/
theorem mayerActivity_eq_sum_powerset_neg_one_pow_mul_prod_one_add {R : Type*} [CommRing R]
    (hne : ∀ t, (sup t).Nonempty) (f : T → R) {Y : Finset B}
    (hY : (H.induce (Y : Set B)).Connected) :
    H.mayerActivity sup f Y =
      ∑ U ∈ Y.powerset, (-1 : R) ^ #(Y \ U) * ∏ t with sup t ⊆ U, (1 + f t) := by
  rw [mayerActivity_eq_sum_filter_biUnion_eq hne f hY, sum_powerset_neg_one_pow_mul_prod_one_add]

end SimpleGraph
