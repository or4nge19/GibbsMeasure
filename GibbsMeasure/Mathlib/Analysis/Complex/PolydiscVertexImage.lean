/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Complex.PolydiscLocalization
public import GibbsMeasure.Mathlib.Algebra.BigOperators.Group.Finset.Indicator

/-!
# The indicator vertices of the polydisc localization along an injection

The vertices `vertex P₀ + ∑_{j ∈ Q} e_j` at which the finite-difference localization reads a
family (`Localization.interpolate`) are sums of two indicators, so that their transport along an
injection of the parameter sets and their support are those of `Set.indicator`
(`Set.indicator_image`, `Set.indicator_of_notMem`).

* `Localization.vertex_eq_indicator`: `vertex P₀ = Set.indicator ↑P₀ 1`;
* `Localization.vertex_add_sum_single_eq_indicator`:
  `vertex P₀ + ∑_{j ∈ Q} e_j = Set.indicator ↑P₀ 1 + Set.indicator ↑Q 1`
  (`Finset.sum_pi_single_eq_indicator`);
* `Localization.vertex_add_sum_single_image_apply`: the vertex of the images, read at the image of
  a parameter, is the vertex at that parameter;
* `Localization.mem_union_of_vertex_add_sum_single_apply_ne_zero`: the vertex vanishes off
  `P₀ ∪ Q`.
-/

@[expose] public section

open Finset

namespace Localization

variable {ι ι' : Type*} [DecidableEq ι] [DecidableEq ι']

/-- **The vertex is the indicator of its parameter set**: `vertex P₀ = Set.indicator ↑P₀ 1`. -/
theorem vertex_eq_indicator (P₀ : Finset ι) : vertex P₀ = Set.indicator (↑P₀) 1 := by
  funext c
  by_cases h : c ∈ P₀ <;> simp [vertex, h]

/-- **The vertices read by the localization are sums of two indicators**:
`vertex P₀ + ∑_{j ∈ Q} e_j = Set.indicator ↑P₀ 1 + Set.indicator ↑Q 1`. -/
theorem vertex_add_sum_single_eq_indicator (P₀ Q : Finset ι) :
    vertex P₀ + ∑ j ∈ Q, Pi.single j (1 : ℂ) =
      Set.indicator (↑P₀) 1 + Set.indicator (↑Q) 1 := by
  rw [vertex_eq_indicator]
  exact congrArg _ (Finset.sum_pi_single_eq_indicator Q fun _ ↦ (1 : ℂ))

/-- **The vertex of the images at the image of a parameter**: for an injective `g`, the vertex
`vertex (g P₀) + ∑_{j ∈ g Q} e_j` read at `g c` is `vertex P₀ + ∑_{j ∈ Q} e_j` read at `c`
(`Set.indicator_image` for the two indicators). -/
theorem vertex_add_sum_single_image_apply {g : ι → ι'} (hg : Function.Injective g)
    (P₀ Q : Finset ι) (c : ι) :
    (vertex (P₀.image g) + ∑ j ∈ Q.image g, Pi.single j (1 : ℂ)) (g c) =
      (vertex P₀ + ∑ j ∈ Q, Pi.single j (1 : ℂ)) c := by
  rw [vertex_add_sum_single_eq_indicator, vertex_add_sum_single_eq_indicator, Finset.coe_image,
    Finset.coe_image, Pi.add_apply, Pi.add_apply, Set.indicator_image hg, Set.indicator_image hg]
  rfl

/-- **The vertex vanishes off `P₀ ∪ Q`**: a parameter at which `vertex P₀ + ∑_{j ∈ Q} e_j` is not
zero lies in `P₀` or in `Q` (an indicator vanishes off its set). -/
theorem mem_union_of_vertex_add_sum_single_apply_ne_zero {P₀ Q : Finset ι} {q : ι}
    (hq : (vertex P₀ + ∑ j ∈ Q, Pi.single j (1 : ℂ)) q ≠ 0) : q ∈ P₀ ∪ Q := by
  by_contra hn
  rw [Finset.mem_union, not_or] at hn
  refine hq ?_
  rw [vertex_add_sum_single_eq_indicator, Pi.add_apply,
    Set.indicator_of_notMem (fun h ↦ hn.1 (Finset.mem_coe.1 h)),
    Set.indicator_of_notMem (fun h ↦ hn.2 (Finset.mem_coe.1 h)), add_zero]

end Localization
