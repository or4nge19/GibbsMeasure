/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Complex.PolydiscLocalization

/-!
# The rooted differences of the term substitution

YM3_main.tex (II-18-108, L38961–38965) localises a function `F` of cube parameters `s` by the
rooted bracket

`F[𝒦 | 𝒩] = ∑_{S ⊆ 𝒦} (-1)^{#𝒦 - #S} F(𝟏_{S ∪ 𝒩})`, `F^*[𝒦 | 𝒩] = (F - F(0))[𝒦 | 𝒩]`,

used with `𝒦 ∩ 𝒩 = ∅` (`𝒦 = Y \ X₁`, `𝒩 = X₁` in II-41-39, L39072–39081). This is the existing
unit-step mixed forward difference at the vertex `𝟏_𝒩`, `Localization.interpolate 𝒩 𝒦 F`; no
second operation is introduced. `Localization.interpolate_eq_sum_powerset_vertex_union` is the
identification with the printed sum. The existing API then gives the expansion II-18-110
(`Localization.sum_powerset_mixedFwdDiff_indicator`, at `W` the whole parameter set) and the
Cauchy bound II-18-113 (`norm_mixedFwdDiff_le_inv_sub_one`).
-/

@[expose] public section

open Finset

namespace Localization

variable {ι E : Type*} [DecidableEq ι] [AddCommGroup E]

/-- The sum of the unit steps over `S` added to the vertex `𝟏_𝒩` is the vertex `𝟏_{S ∪ 𝒩}` when
`S` and `𝒩` are disjoint. -/
theorem vertex_add_sum_single {S 𝒩 : Finset ι} (h : Disjoint S 𝒩) :
    vertex 𝒩 + ∑ p ∈ S, Pi.single p (1 : ℂ) = vertex (S ∪ 𝒩) := by
  funext q
  simp only [Pi.add_apply, vertex, Finset.sum_apply, Pi.single_apply, sum_ite_eq,
    mem_union]
  by_cases hS : q ∈ S
  · have hN : q ∉ 𝒩 := disjoint_left.1 h hS
    simp [hS, hN]
  · by_cases hN : q ∈ 𝒩 <;> simp [hS, hN]

/-- **The rooted bracket of YM3 (II-18-108, L38961–38965)**: for disjoint `𝒦`, `𝒩`, the unit-step
mixed difference at `𝟏_𝒩` is `F[𝒦 | 𝒩] = ∑_{S ⊆ 𝒦} (-1)^{#𝒦 - #S} F(𝟏_{S ∪ 𝒩})`. -/
theorem interpolate_eq_sum_powerset_vertex_union {𝒦 𝒩 : Finset ι} (h : Disjoint 𝒦 𝒩)
    (F : (ι → ℂ) → E) :
    interpolate 𝒩 𝒦 F = ∑ S ∈ 𝒦.powerset, (-1 : ℤ) ^ (#𝒦 - #S) • F (vertex (S ∪ 𝒩)) := by
  unfold interpolate mixedFwdDiff
  refine sum_congr rfl fun S hS ↦ ?_
  have hS' := mem_powerset.1 hS
  rw [card_sdiff_of_subset hS', vertex_add_sum_single (disjoint_of_subset_left hS' h)]

end Localization
