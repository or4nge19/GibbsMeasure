/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.MeasureTheory.Group.FundamentalDomain

/-!
# Fundamental domains of a subgroup from coset representatives

Let `s` be a fundamental domain of a countable abelian group `G` acting measurably and
measure-preservingly, `H ≤ G` a subgroup, and `ρ : J → G` a system of coset representatives
(`∀ g, ∃! j, g - ρ j ∈ H`). Then `⋃ⱼ ρ j +ᵥ s` is a fundamental domain of `H`
(`MeasureTheory.IsAddFundamentalDomain.iUnion_vadd_of_existsUnique_sub_mem`), and for every
fundamental domain `t` of `H` and every `H`-invariant `f` integrable on `t`,
`∫_t f = ∑ⱼ ∫_s f (ρ j +ᵥ x) dx`
(`MeasureTheory.IsAddFundamentalDomain.setIntegral_eq_tsum_of_existsUnique_sub_mem`). For
nonnegative `f` and any injective `ρ`, `∫⁻_{⋃ⱼ ρ j +ᵥ s} f = ∑ⱼ ∫⁻_s f (ρ j +ᵥ x) dx`
(`MeasureTheory.IsAddFundamentalDomain.setLIntegral_iUnion_vadd_eq_tsum`).

## Searches

Mathlib `d13f23b7`, `MeasureTheory/Group/FundamentalDomain.lean` (`grep iUnion\|Subgroup`):
`IsAddFundamentalDomain.mk'`, `setIntegral_eq` (two fundamental domains of one group) and
`integrableOn_iff` are consumed; no fundamental domain of a subgroup is built from coset
representatives.
-/

@[expose] public section

open MeasureTheory Set
open scoped Pointwise

namespace MeasureTheory.IsAddFundamentalDomain

variable {G α E : Type*} [AddCommGroup G] [AddAction G α] [MeasurableSpace α] {μ : Measure α}
  {H : AddSubgroup G} {J : Type*} {ρ : J → G} {s t : Set α}

omit [MeasurableSpace α] in
/-- Representatives of distinct cosets are distinct. -/
theorem injective_of_existsUnique_sub_mem (hρ : ∀ g, ∃! j, g - ρ j ∈ H) :
    Function.Injective ρ := fun j j' h ↦
  (hρ (ρ j)).unique (by rw [sub_self]; exact H.zero_mem) (by rw [h, sub_self]; exact H.zero_mem)

variable [Countable G] [MeasurableConstVAdd G α] [VAddInvariantMeasure G α μ]

/-- **Coset representatives give a fundamental domain of a subgroup**: if `s` is a fundamental
domain of an abelian group `G` and every `g : G` is congruent modulo the subgroup `H` to exactly
one `ρ j`, then the union of the translates `ρ j +ᵥ s` is a fundamental domain of `H`. -/
theorem iUnion_vadd_of_existsUnique_sub_mem (hs : IsAddFundamentalDomain G s μ)
    (hρ : ∀ g, ∃! j, g - ρ j ∈ H) : IsAddFundamentalDomain H (⋃ j, ρ j +ᵥ s) μ := by
  have hinj := injective_of_existsUnique_sub_mem hρ
  have : Countable J := hinj.countable
  refine ⟨.iUnion fun j ↦ hs.nullMeasurableSet_vadd (ρ j), ?_, fun h₁ h₂ hne ↦ ?_⟩
  · filter_upwards [hs.ae_covers] with x ⟨g, hg⟩
    obtain ⟨j, hj, -⟩ := hρ (-g)
    have hmem : g + ρ j ∈ H := by
      have := H.neg_mem hj
      rwa [neg_sub, sub_neg_eq_add, add_comm] at this
    refine ⟨⟨g + ρ j, hmem⟩, mem_iUnion.2 ⟨j, ?_⟩⟩
    rw [mem_vadd_set_iff_neg_vadd_mem, AddSubgroup.vadd_def, vadd_vadd]
    convert hg using 2
    change -ρ j + (g + ρ j) = g
    abel
  · have hset : ∀ h : H, h +ᵥ ⋃ j, ρ j +ᵥ s = ⋃ j, ((h : G) + ρ j) +ᵥ s := fun h ↦ by
      rw [vadd_set_iUnion]
      refine iUnion_congr fun j ↦ ?_
      rw [← vadd_vadd]
      rfl
    change AEDisjoint μ (h₁ +ᵥ ⋃ j, ρ j +ᵥ s) (h₂ +ᵥ ⋃ j, ρ j +ᵥ s)
    rw [hset, hset]
    refine AEDisjoint.iUnion_left_iff.2 fun j ↦ AEDisjoint.iUnion_right_iff.2 fun j' ↦ ?_
    refine hs.aedisjoint fun heq ↦ hne ?_
    have hjj : j = j' := (hρ ((h₁ : G) + ρ j)).unique (by rw [add_sub_cancel_right]; exact h₁.2)
      (by rw [heq, add_sub_cancel_right]; exact h₂.2)
    subst hjj
    exact Subtype.ext (add_right_cancel heq)

/-- **Unfolding over coset representatives**: if `s` is a fundamental domain of an abelian group
`G`, `t` one of a subgroup `H`, and every `g : G` is congruent modulo `H` to exactly one `ρ j`,
then for every `H`-invariant `f` integrable on `t`, `∫_t f = ∑ⱼ ∫_s f (ρ j +ᵥ x) dx`. -/
theorem setIntegral_eq_tsum_of_existsUnique_sub_mem [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hs : IsAddFundamentalDomain G s μ) (ht : IsAddFundamentalDomain H t μ)
    (hρ : ∀ g, ∃! j, g - ρ j ∈ H) {f : α → E} (hf : ∀ (h : H) x, f (h +ᵥ x) = f x)
    (hft : IntegrableOn f t μ) :
    ∫ x in t, f x ∂μ = ∑' j, ∫ x in s, f (ρ j +ᵥ x) ∂μ := by
  have hu := hs.iUnion_vadd_of_existsUnique_sub_mem hρ
  have hinj := injective_of_existsUnique_sub_mem hρ
  have : Countable J := hinj.countable
  rw [ht.setIntegral_eq hu hf, integral_iUnion_ae (fun j ↦ hs.nullMeasurableSet_vadd _)
    (fun j j' hjj ↦ by
      have := hs.aedisjoint (hinj.ne hjj)
      exact this)
    ((ht.integrableOn_iff hu hf).1 hft)]
  exact tsum_congr fun j ↦
    (measurePreserving_vadd (ρ j) μ).setIntegral_image_emb (measurableEmbedding_const_vadd _) _ _

/-- **The integral over translates of a fundamental domain**: if `s` is a fundamental domain of
`G` and `ρ : J → G` is injective, `∫⁻_{⋃ⱼ ρ j +ᵥ s} f = ∑ⱼ ∫⁻_s f (ρ j +ᵥ x) dx`. -/
theorem setLIntegral_iUnion_vadd_eq_tsum (hs : IsAddFundamentalDomain G s μ)
    (hρ : Function.Injective ρ) (f : α → ENNReal) :
    ∫⁻ x in ⋃ j, ρ j +ᵥ s, f x ∂μ = ∑' j, ∫⁻ x in s, f (ρ j +ᵥ x) ∂μ := by
  have : Countable J := hρ.countable
  rw [lintegral_iUnion₀ (fun j ↦ hs.nullMeasurableSet_vadd _) (fun j j' hjj ↦ by
    have := hs.aedisjoint (hρ.ne hjj)
    exact this)]
  refine tsum_congr fun j ↦ ?_
  rw [← image_vadd]
  exact ((measurePreserving_vadd (ρ j) μ).setLIntegral_comp_emb
    (measurableEmbedding_const_vadd _) f s).symm

end MeasureTheory.IsAddFundamentalDomain
