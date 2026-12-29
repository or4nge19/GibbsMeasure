/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Complex.Localize

/-!
# The localization restricted to a subvolume

For a localization whose parameters are the blocks themselves, `P₀ X = X` and
`Y'(X, P) = X ∪ P` (NL1's second localization), the localized terms on the block sets inside a
union `U` resum to the families at the indicator of `U`:

`∑_{Y ∈ 𝒴, Y ⊆ U} Loc G (Y) = ∑_{X ∈ 𝒳, X ⊆ U} G X 1_U`,

when every interpolated term reaching a block set outside `𝒴` vanishes. This is Newton's formula
(`sum_powerset_mixedFwdDiff`) on the parameters of `U \ X`.

* `Localization.sum_localize_union_filter_subset`.

This is the identity "interpolation restricted to cubes of `U`, with the disconnected terms
removed" behind eq:rgnl-subvolume-substitution of [NL1, proof of prop:rgnl-symmetries]
(QED3.tex:12428–12434 at 31a47c5).
-/

@[expose] public section

open Finset

namespace Localization

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup E]

/-- **The localization restricted to a subvolume** (`P₀ X = X`, `Y'(X, P) = X ∪ P`): if every
interpolated term `T_P G (X)` with `X ∪ P ∉ 𝒴` vanishes, then
`∑_{Y ∈ 𝒴, Y ⊆ U} Loc G (Y) = ∑_{X ∈ 𝒳, X ⊆ U} G X 1_U`. -/
theorem sum_localize_union_filter_subset (𝒳 𝒴 : Finset (Finset ι))
    (G : Finset ι → (ι → ℂ) → E) (U : Finset ι)
    (h𝒴 : ∀ X ∈ 𝒳, ∀ P ⊆ univ \ X, X ∪ P ∉ 𝒴 → interpolate X P (G X) = 0) :
    ∑ Y ∈ 𝒴 with Y ⊆ U, localize 𝒳 (fun X ↦ X) (fun X P ↦ X ∪ P) G Y =
      ∑ X ∈ 𝒳 with X ⊆ U, G X (vertex U) := by
  unfold localize
  rw [sum_comm, sum_filter]
  refine sum_congr rfl fun X hX ↦ ?_
  rw [sum_fiberwise_eq_sum_filter]
  have hdrop : ∑ P ∈ (univ \ X).powerset with X ∪ P ∈ 𝒴.filter (· ⊆ U),
      interpolate X P (G X) = ∑ P ∈ (univ \ X).powerset with X ∪ P ⊆ U,
        interpolate X P (G X) := by
    have e : ((univ \ X).powerset.filter fun P ↦ X ∪ P ∈ 𝒴.filter (· ⊆ U)) =
        ((univ \ X).powerset.filter fun P ↦ X ∪ P ⊆ U).filter fun P ↦ X ∪ P ∈ 𝒴 := by
      rw [filter_filter]
      exact filter_congr fun P _ ↦ by rw [mem_filter, and_comm]
    rw [e]
    refine sum_filter_of_ne fun P hP hne ↦ ?_
    by_contra hY
    exact hne (h𝒴 X hX P (mem_powerset.1 (mem_filter.1 hP).1) hY)
  rw [hdrop]
  split_ifs with hXU
  · have hP : ((univ \ X).powerset.filter fun P ↦ X ∪ P ⊆ U) = (U \ X).powerset := by
      ext P
      simp only [mem_filter, mem_powerset, union_subset_iff, subset_sdiff, subset_univ,
        true_and, hXU]
      exact ⟨fun h ↦ ⟨h.2, h.1⟩, fun h ↦ ⟨h.2, h.1⟩⟩
    rw [hP]
    unfold interpolate
    rw [sum_powerset_mixedFwdDiff]
    congr 1
    funext p
    by_cases hpX : p ∈ X
    · simp [vertex, hpX, hXU hpX, Finset.sum_apply, Pi.single_apply]
    · by_cases hpU : p ∈ U
      · simp [vertex, hpX, hpU, Finset.sum_apply, Pi.single_apply]
      · simp [vertex, hpX, hpU, Finset.sum_apply, Pi.single_apply]
  · refine sum_eq_zero fun P hP ↦ absurd ?_ hXU
    exact subset_union_left.trans (mem_filter.1 hP).2

end Localization
