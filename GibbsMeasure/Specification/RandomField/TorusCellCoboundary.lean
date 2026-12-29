/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Basic
public import GibbsMeasure.Specification.RandomField.PeriodicExtension

/-!
# The coboundary commutes with the image under the cell map

For a map `φ : X → Y` of additive groups that sends the unit steps to the unit steps
(`φ (x + e i) = φ x + e' i`, e.g. the quotient map `ℤᵈ → ∏ᵢ ℤ/mᵢ`), the image of a finitely
supported cochain under the cell map `RandomField.torusCell φ` (at each cell, the sum over its
fibre) commutes with the cubical coboundary: `d (φ_* u) = φ_* (d u)`. This is the companion of
`CubicalCochain.coboundary_comp`, by which the pullback `u ↦ u ∘ φ` commutes with `d`.

* `RandomField.coboundary_mapDomain_torusCell`: `d (φ_* u) = φ_* (d u)`.
-/

@[expose] public section

open Finset CubicalCochain

namespace RandomField

variable {X Y ι R : Type*} [AddCommGroup X] [AddCommGroup Y] [LinearOrder ι] [AddCommGroup R]

/-- **The coboundary commutes with the image under the cell map**: for `φ : X → Y` sending the
unit steps `e` to the unit steps `e'` and a finitely supported `k`-cochain `u` on `X` whose
coboundary is finitely supported, `d (φ_* u) = φ_* (d u)`, where `φ_*` is the image of a
finitely supported cochain under `torusCell φ` (at each cell, the sum over its fibre). -/
theorem coboundary_mapDomain_torusCell {e : ι → X} {e' : ι → Y} {φ : X → Y}
    (hφ : ∀ x i, φ (x + e i) = φ x + e' i) {k : ℕ} (u : CubicalCell X ι k →₀ R)
    (h : (Function.support (coboundary e k ⇑u)).Finite) :
    coboundary e' k ⇑(u.mapDomain (torusCell φ k)) =
      ⇑((Finsupp.ofSupportFinite _ h).mapDomain (torusCell φ (k + 1))) := by
  classical
  have hA : ∀ {n : ℕ} (v : CubicalCell X ι n →₀ R) (c : CubicalCell Y ι n),
      v.mapDomain (torusCell φ n) c = ∑ b ∈ v.support with torusCell φ n b = c, v b := by
    intro n v c
    rw [Finsupp.mapDomain_apply, Finsupp.sum, Finset.sum_filter]
    exact Finset.sum_congr rfl fun b _ ↦ Finsupp.single_apply
  funext c
  obtain ⟨T, hT⟩ : ∃ T : Finset (CubicalCell X ι (k + 1)), T =
      (Finsupp.ofSupportFinite _ h).support ∪
        ((c.dirs : Finset ι).biUnion fun j ↦ u.support.image fun b ↦
          (⟨b.site - e j, c.dirs⟩ : CubicalCell X ι (k + 1))) ∪
        u.support.image fun b ↦ (⟨b.site, c.dirs⟩ : CubicalCell X ι (k + 1)) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : Finset (CubicalCell X ι (k + 1)),
      W = T.filter fun c' ↦ torusCell φ (k + 1) c' = c := ⟨_, rfl⟩
  have hmemW : ∀ c', c' ∈ W ↔ c' ∈ T ∧ torusCell φ (k + 1) c' = c := fun c' ↦ by
    rw [hW, Finset.mem_filter]
  have hdirs : ∀ c' ∈ W, c'.dirs = c.dirs := fun c' hc' ↦
    congrArg CubicalCell.dirs ((hmemW c').1 hc').2
  have hsite : ∀ c' ∈ W, φ c'.site = c.site := fun c' hc' ↦
    congrArg CubicalCell.site ((hmemW c').1 hc').2
  have hR : (Finsupp.ofSupportFinite _ h).mapDomain (torusCell φ (k + 1)) c =
      ∑ c' ∈ W, coboundary e k ⇑u c' := by
    rw [hA]
    simp only [Finsupp.ofSupportFinite_coe]
    refine Finset.sum_subset (fun c' hc' ↦ ?_) fun c' hc' hn ↦ ?_
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hc'
      refine (hmemW c').2 ⟨?_, h2⟩
      rw [hT]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ h1)
    · have h3 : c' ∉ (Finsupp.ofSupportFinite _ h).support := fun h1 ↦
        hn (Finset.mem_filter.2 ⟨h1, ((hmemW c').1 hc').2⟩)
      rw [Finsupp.notMem_support_iff, Finsupp.ofSupportFinite_coe] at h3
      exact h3
  have hW' : ∑ c' ∈ W, coboundary e k ⇑u c' = ∑ c' ∈ W, ∑ j ∈ (c.dirs : Finset ι),
      (-1 : ℤ) ^ #{i ∈ (c.dirs : Finset ι) | i < j} •
        (extend k ⇑u (c'.site + e j) ((c.dirs : Finset ι).erase j) -
          extend k ⇑u c'.site ((c.dirs : Finset ι).erase j)) :=
    Finset.sum_congr rfl fun c' hc' ↦ by rw [coboundary_apply_zsmul, hdirs c' hc']
  rw [hR, hW', Finset.sum_comm, coboundary_apply_zsmul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' : ((c.dirs : Finset ι).erase j).card = k := by
    rw [Finset.card_erase_of_mem hj, Set.powersetCard.card_eq, Nat.add_sub_cancel]
  rw [← Finset.smul_sum, Finset.sum_sub_distrib]
  congr 2
  · rw [extend_apply_of_card_eq _ _ hj', hA]
    symm
    refine Finset.sum_bij_ne_zero
      (fun c' _ _ ↦ (⟨c'.site + e j, Set.powersetCard.ofCard hj'⟩ : CubicalCell X ι k))
      (fun c' h₁ h₂ ↦ ?_) (fun c₁ h₁₁ _ c₂ h₂₁ _ h12 ↦ ?_) (fun b hb hb0 ↦ ?_)
      (fun c' _ _ ↦ ?_)
    · rw [extend_apply_of_card_eq _ _ hj'] at h₂
      refine Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 h₂, ?_⟩
      change (⟨φ (c'.site + e j), Set.powersetCard.ofCard hj'⟩ : CubicalCell Y ι k) = _
      rw [hφ, hsite c' h₁]
    · have hs : c₁.site + e j = c₂.site + e j := congrArg CubicalCell.site h12
      exact CubicalCell.ext (add_right_cancel hs) ((hdirs c₁ h₁₁).trans (hdirs c₂ h₂₁).symm)
    · obtain ⟨hb1, hb2⟩ := Finset.mem_filter.1 hb
      have hbs : φ b.site = c.site + e' j := congrArg CubicalCell.site hb2
      have hbd : b.dirs = Set.powersetCard.ofCard hj' := congrArg CubicalCell.dirs hb2
      have hib : (⟨b.site - e j + e j, Set.powersetCard.ofCard hj'⟩ : CubicalCell X ι k) = b :=
        CubicalCell.ext (sub_add_cancel _ _) hbd.symm
      have hφb : φ (b.site - e j) = c.site := by
        have h4 := hφ (b.site - e j) j
        rw [sub_add_cancel, hbs] at h4
        exact (add_right_cancel h4).symm
      refine ⟨⟨b.site - e j, c.dirs⟩, (hmemW _).2 ⟨?_, CubicalCell.ext hφb rfl⟩, ?_, hib⟩
      · rw [hT]
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.2 ⟨j, hj, Finset.mem_image.2 ⟨b, hb1, rfl⟩⟩))
      · rw [extend_apply_of_card_eq _ _ hj']
        change u ⟨b.site - e j + e j, Set.powersetCard.ofCard hj'⟩ ≠ 0
        rw [hib]
        exact hb0
    · exact extend_apply_of_card_eq _ _ hj'
  · rw [extend_apply_of_card_eq _ _ hj', hA]
    symm
    refine Finset.sum_bij_ne_zero
      (fun c' _ _ ↦ (⟨c'.site, Set.powersetCard.ofCard hj'⟩ : CubicalCell X ι k))
      (fun c' h₁ h₂ ↦ ?_) (fun c₁ h₁₁ _ c₂ h₂₁ _ h12 ↦ ?_) (fun b hb hb0 ↦ ?_)
      (fun c' _ _ ↦ ?_)
    · rw [extend_apply_of_card_eq _ _ hj'] at h₂
      refine Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 h₂, ?_⟩
      change (⟨φ c'.site, Set.powersetCard.ofCard hj'⟩ : CubicalCell Y ι k) = _
      rw [hsite c' h₁]
    · have hs := congrArg CubicalCell.site h12
      exact CubicalCell.ext hs ((hdirs c₁ h₁₁).trans (hdirs c₂ h₂₁).symm)
    · obtain ⟨hb1, hb2⟩ := Finset.mem_filter.1 hb
      have hbs : φ b.site = c.site := congrArg CubicalCell.site hb2
      have hbd : b.dirs = Set.powersetCard.ofCard hj' := congrArg CubicalCell.dirs hb2
      have hib : (⟨b.site, Set.powersetCard.ofCard hj'⟩ : CubicalCell X ι k) = b :=
        CubicalCell.ext rfl hbd.symm
      refine ⟨⟨b.site, c.dirs⟩, (hmemW _).2 ⟨?_, CubicalCell.ext hbs rfl⟩, ?_, hib⟩
      · rw [hT]
        exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨b, hb1, rfl⟩)
      · rw [extend_apply_of_card_eq _ _ hj']
        change u ⟨b.site, Set.powersetCard.ofCard hj'⟩ ≠ 0
        rw [hib]
        exact hb0
    · exact extend_apply_of_card_eq _ _ hj'

end RandomField
