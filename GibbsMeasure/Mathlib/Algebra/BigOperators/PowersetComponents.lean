/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Analysis.Normed.Group.Basic

/-!
# The components of a set function on the lattice of subsets

For `g : Finset α → M` with values in an additive group, the component of `g` with variable set
`S` is the alternating sum `∑_{C ⊆ S} (-1)^{|S \ C|} • g C`. At `g C = f(t^C)`, where `t^C` keeps
the coordinates of `t` indexed by `C` and sets the others to zero, it is the component `f_S` of a
function of finitely many marks (QED3.tex 31a47c5 l.18949–18963). Georgii's real-valued operator
`Potential.mobius` is the same sum at a vacuum configuration; here the values lie in any additive
group, and the normed statements in any seminormed group.

* `Finset.sum_powerset_neg_one_pow_card_sdiff_zsmul_eq_zero`: a component vanishes when adjoining
  one of its variables does not change `g` ("a variable absent from `f` therefore makes every
  component containing it zero", l.18957–18959).
* `Finset.sum_powerset_singleton_neg_one_pow_card_sdiff_zsmul`: `g_{c} = g {c} - g ∅`.
* `Finset.eq_add_sum_sub_add_sum_powerset_neg_one_pow_card_sdiff_zsmul`: `g Λ` is `g ∅` plus the
  singleton components plus the components with at least two variables ("Then `f = ∑_S f_S`",
  l.18956, split as at l.19329–19333).
* `Finset.norm_sum_powerset_neg_one_pow_card_sdiff_zsmul_le`: `‖g_S‖ ≤ 2^{|S|} B`.
* `Finset.norm_le_sum_add_sum_norm_sum_powerset_neg_one_pow_card_sdiff_zsmul`: for `g ∅ = 0`,
  `‖g Λ‖` is at most bounds of the singleton values plus the norms of the components with at
  least two variables.

The identity `∑_{S ⊆ Λ} g_S = g Λ` itself is proved inside
`eq_add_sum_sub_add_sum_powerset_neg_one_pow_card_sdiff_zsmul`; lgt stages it as
`Finset.sum_powerset_sum_powerset_neg_one_pow_card_sdiff_zsmul`
(EuclideanQFT/ToMathlib/Algebra/BigOperators/PowersetInversion.lean), which the carrier cannot
import.
-/

@[expose] public section

open Finset

namespace Finset

variable {α M : Type*} [DecidableEq α]

section AddCommGroup

variable [AddCommGroup M]

/-- **A component vanishes when one of its variables is absent**: if `i ∈ S` and adjoining `i`
does not change `g` on the subsets of `S \ {i}`, then `∑_{C ⊆ S} (-1)^{|S \ C|} • g C = 0`. -/
theorem sum_powerset_neg_one_pow_card_sdiff_zsmul_eq_zero {S : Finset α} {i : α} (hi : i ∈ S)
    {g : Finset α → M} (hg : ∀ C ⊆ S.erase i, g (insert i C) = g C) :
    ∑ C ∈ S.powerset, (-1 : ℤ) ^ #(S \ C) • g C = 0 := by
  have hiB : i ∉ S.erase i := notMem_erase i S
  have hSB : S = insert i (S.erase i) := (insert_erase hi).symm
  rw [hSB, sum_powerset_insert hiB, ← sum_add_distrib]
  refine sum_eq_zero fun C hC ↦ ?_
  have hCB : C ⊆ S.erase i := mem_powerset.1 hC
  have hiC : i ∉ C := fun h ↦ hiB (hCB h)
  have h1 : insert i (S.erase i) \ C = insert i (S.erase i \ C) := by
    ext x
    simp only [mem_sdiff, mem_insert]
    constructor
    · rintro ⟨hx | hx, hxC⟩
      · exact Or.inl hx
      · exact Or.inr ⟨hx, hxC⟩
    · rintro (rfl | ⟨hx, hxC⟩)
      · exact ⟨Or.inl rfl, hiC⟩
      · exact ⟨Or.inr hx, hxC⟩
  have h2 : insert i (S.erase i) \ insert i C = S.erase i \ C := by
    ext x
    simp only [mem_sdiff, mem_insert, not_or]
    constructor
    · rintro ⟨hx | hx, hxi, hxC⟩
      · exact absurd hx hxi
      · exact ⟨hx, hxC⟩
    · rintro ⟨hx, hxC⟩
      exact ⟨Or.inr hx, fun h ↦ hiB (h ▸ hx), hxC⟩
  have hcard : #(insert i (S.erase i \ C)) = #(S.erase i \ C) + 1 :=
    card_insert_of_notMem fun h ↦ hiB (mem_sdiff.1 h).1
  rw [h1, h2, hcard, hg C hCB, pow_succ, mul_neg_one, neg_smul, neg_add_cancel]

/-- **The component with one variable**: `∑_{C ⊆ {c}} (-1)^{|{c} \ C|} • g C = g {c} - g ∅`. -/
theorem sum_powerset_singleton_neg_one_pow_card_sdiff_zsmul (g : Finset α → M) (c : α) :
    ∑ C ∈ ({c} : Finset α).powerset, (-1 : ℤ) ^ #({c} \ C) • g C = g {c} - g ∅ := by
  rw [← insert_empty, sum_powerset_insert (notMem_empty c), powerset_empty, sum_singleton,
    sum_singleton, insert_empty]
  simp only [sdiff_empty, sdiff_self, bot_eq_empty, card_singleton, card_empty, pow_one,
    pow_zero, one_smul, neg_smul]
  abel

/-- **A set function is its value at `∅`, its singleton components and its components with at
least two variables**: `g Λ = g ∅ + ∑_{c ∈ Λ} (g {c} - g ∅) + ∑_{S ⊆ Λ, |S| ≥ 2} g_S` with
`g_S = ∑_{C ⊆ S} (-1)^{|S \ C|} • g C`. -/
theorem eq_add_sum_sub_add_sum_powerset_neg_one_pow_card_sdiff_zsmul (g : Finset α → M)
    (Λ : Finset α) :
    g Λ = g ∅ + ∑ c ∈ Λ, (g {c} - g ∅) + ∑ S ∈ Λ.powerset with 2 ≤ #S,
      ∑ C ∈ S.powerset, (-1 : ℤ) ^ #(S \ C) • g C := by
  have hsign : ∀ {C : Finset α}, C ⊆ Λ →
      ∑ S ∈ Λ.powerset with C ⊆ S, (-1 : ℤ) ^ #(S \ C) = if C = Λ then 1 else 0 := by
    intro C hCΛ
    have hbij : ∑ S ∈ Λ.powerset with C ⊆ S, (-1 : ℤ) ^ #(S \ C) =
        ∑ D ∈ (Λ \ C).powerset, (-1 : ℤ) ^ #D := by
      refine sum_nbij' (fun S ↦ S \ C) (fun D ↦ D ∪ C) ?_ ?_ ?_ ?_ ?_
      · intro S hS
        rw [mem_filter, mem_powerset] at hS
        rw [mem_powerset]
        exact sdiff_subset_sdiff hS.1 (subset_refl C)
      · intro D hD
        rw [mem_powerset] at hD
        rw [mem_filter, mem_powerset]
        exact ⟨union_subset (hD.trans sdiff_subset) hCΛ, subset_union_right⟩
      · intro S hS
        rw [mem_filter, mem_powerset] at hS
        exact sdiff_union_of_subset hS.2
      · intro D hD
        rw [mem_powerset] at hD
        have hdisj : Disjoint D C :=
          disjoint_left.2 fun x hx hxC ↦ (mem_sdiff.1 (hD hx)).2 hxC
        rw [union_sdiff_right, sdiff_eq_self_of_disjoint hdisj]
      · intro S _
        rfl
    rw [hbij, sum_powerset_neg_one_pow_card]
    by_cases h : C = Λ
    · subst h
      simp
    · have hne : Λ \ C ≠ ∅ := fun he ↦ h (subset_antisymm hCΛ (sdiff_eq_empty_iff_subset.1 he))
      simp only [hne, h, ite_false]
  have hzeta : ∑ S ∈ Λ.powerset, ∑ C ∈ S.powerset, (-1 : ℤ) ^ #(S \ C) • g C = g Λ := by
    rw [sum_comm' (t' := Λ.powerset) (s' := fun C ↦ Λ.powerset.filter (C ⊆ ·))]
    · rw [sum_eq_single Λ]
      · rw [← sum_smul, hsign (subset_refl Λ)]
        simp
      · intro C hC hCΛ
        rw [mem_powerset] at hC
        rw [← sum_smul, hsign hC]
        simp [hCΛ]
      · intro h
        exact absurd (mem_powerset.2 (subset_refl Λ)) h
    · intro S C
      simp only [mem_powerset, mem_filter]
      constructor
      · rintro ⟨hS, hC⟩
        exact ⟨⟨hS, hC⟩, hC.trans hS⟩
      · rintro ⟨⟨hS, hC⟩, -⟩
        exact ⟨hS, hC⟩
  have hset : Λ.powerset.filter (fun S ↦ ¬ 2 ≤ #S) =
      insert ∅ (Λ.map ⟨fun a ↦ {a}, singleton_injective⟩) := by
    ext S
    simp only [mem_filter, mem_powerset, mem_insert, mem_map, Function.Embedding.coeFn_mk,
      not_le]
    constructor
    · rintro ⟨hS, h2⟩
      rcases (show #S = 0 ∨ #S = 1 by omega) with h | h
      · exact Or.inl (card_eq_zero.1 h)
      · obtain ⟨a, rfl⟩ := card_eq_one.1 h
        exact Or.inr ⟨a, singleton_subset_iff.1 hS, rfl⟩
    · rintro (rfl | ⟨a, ha, rfl⟩)
      · exact ⟨empty_subset _, by simp⟩
      · exact ⟨singleton_subset_iff.2 ha, by simp⟩
  have hnot : (∅ : Finset α) ∉ Λ.map ⟨fun a ↦ {a}, singleton_injective⟩ := by
    simp
  have hid : ∑ S ∈ Λ.powerset with ¬ 2 ≤ #S, ∑ C ∈ S.powerset, (-1 : ℤ) ^ #(S \ C) • g C =
      g ∅ + ∑ c ∈ Λ, (g {c} - g ∅) := by
    rw [hset, sum_insert hnot, sum_map]
    simp only [Function.Embedding.coeFn_mk, powerset_empty, sum_singleton, sdiff_self,
      bot_eq_empty, card_empty, pow_zero, one_smul,
      sum_powerset_singleton_neg_one_pow_card_sdiff_zsmul]
  conv_lhs => rw [← hzeta, ← sum_filter_add_sum_filter_not Λ.powerset (fun S ↦ 2 ≤ #S), hid]
  abel

end AddCommGroup

section Normed

variable {E : Type*} [SeminormedAddCommGroup E]

/-- **A component is at most the number of subsets times a bound of the set function**:
`‖∑_{C ⊆ S} (-1)^{|S \ C|} • g C‖ ≤ 2^{|S|} B` when `‖g C‖ ≤ B` for every `C ⊆ S`. -/
theorem norm_sum_powerset_neg_one_pow_card_sdiff_zsmul_le (g : Finset α → E) (S : Finset α)
    {B : ℝ} (hg : ∀ C ⊆ S, ‖g C‖ ≤ B) :
    ‖∑ C ∈ S.powerset, (-1 : ℤ) ^ #(S \ C) • g C‖ ≤ 2 ^ #S * B := by
  calc ‖∑ C ∈ S.powerset, (-1 : ℤ) ^ #(S \ C) • g C‖
      ≤ ∑ C ∈ S.powerset, ‖(-1 : ℤ) ^ #(S \ C) • g C‖ := norm_sum_le _ _
    _ ≤ ∑ _C ∈ S.powerset, B := sum_le_sum fun C hC ↦ by
        rcases neg_one_pow_eq_or ℤ #(S \ C) with h | h <;>
          simp only [h, one_smul, neg_smul, norm_neg] <;>
          exact hg C (mem_powerset.1 hC)
    _ = 2 ^ #S * B := by
        rw [sum_const, card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- **A set function vanishing at `∅` is bounded by its singleton values and its components
with at least two variables**: if `g ∅ = 0` and `‖g {c}‖ ≤ b c` for `c ∈ Λ`, then
`‖g Λ‖ ≤ ∑_{c ∈ Λ} b c + ∑_{S ⊆ Λ, |S| ≥ 2} ‖∑_{C ⊆ S} (-1)^{|S \ C|} • g C‖`. -/
theorem norm_le_sum_add_sum_norm_sum_powerset_neg_one_pow_card_sdiff_zsmul (g : Finset α → E)
    (Λ : Finset α) (h0 : g ∅ = 0) (b : α → ℝ) (hb : ∀ c ∈ Λ, ‖g {c}‖ ≤ b c) :
    ‖g Λ‖ ≤ ∑ c ∈ Λ, b c + ∑ S ∈ Λ.powerset with 2 ≤ #S,
      ‖∑ C ∈ S.powerset, (-1 : ℤ) ^ #(S \ C) • g C‖ := by
  rw [eq_add_sum_sub_add_sum_powerset_neg_one_pow_card_sdiff_zsmul g Λ, h0, zero_add]
  simp only [sub_zero]
  exact (norm_add_le _ _).trans
    (add_le_add ((norm_sum_le _ _).trans (sum_le_sum hb)) (norm_sum_le _ _))

end Normed

end Finset
