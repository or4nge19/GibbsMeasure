/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Interior minima from a gap at the frontier

A continuous function on the compact closure of an open set `C` which takes at some point of `C` a
value strictly below its values on the frontier of `C` attains its minimum over the closure, and
every minimiser lies in `C` (`IsCompact.exists_isMinOn_closure_mem_of_lt_frontier`,
`mem_of_isMinOn_closure_of_lt_frontier`). In a normed space the minimiser is then a local
minimum, hence a critical point (`fderiv_eq_zero_of_isMinOn_closure_of_mem`).

Compactness alone does not suffice: on `[-1, 1]` the function `1 - x` is minimised on the closure
of `(-1, 1)` only at the frontier point `1`. This is the minimum alternative of the large-field
box (research note RS11 `physical_box.md` Lemma 4.1, `solution.md` (3.9)).
-/

@[expose] public section

open Set Topology

variable {X : Type*} [TopologicalSpace X] {C : Set X} {f : X → ℝ} {x₀ : X}

/-- **A minimiser over the closure lies in the open set** when some point of the set is strictly
below the frontier values. -/
theorem mem_of_isMinOn_closure_of_lt_frontier (hC : IsOpen C)
    (hgap : ∀ y ∈ frontier C, f x₀ < f y) (hx₀ : x₀ ∈ C) {x : X} (hx : x ∈ closure C)
    (hmin : IsMinOn f (closure C) x) : x ∈ C := by
  by_contra hxC
  have hfr : x ∈ frontier C := by
    rw [hC.frontier_eq]
    exact ⟨hx, hxC⟩
  exact absurd (isMinOn_iff.1 hmin x₀ (subset_closure hx₀)) (not_le.2 (hgap x hfr))

/-- **Interior minimum from a frontier gap** (RS11 `physical_box.md` Lemma 4.1): a continuous
function on the compact closure of an open set `C`, with a point of `C` strictly below every
frontier value, attains its minimum over the closure at a point of `C`. -/
theorem IsCompact.exists_isMinOn_closure_mem_of_lt_frontier (hcpt : IsCompact (closure C))
    (hC : IsOpen C) (hf : ContinuousOn f (closure C)) (hx₀ : x₀ ∈ C)
    (hgap : ∀ y ∈ frontier C, f x₀ < f y) : ∃ x ∈ C, IsMinOn f (closure C) x := by
  obtain ⟨x, hx, hmin⟩ := hcpt.exists_isMinOn ⟨x₀, subset_closure hx₀⟩ hf
  exact ⟨x, mem_of_isMinOn_closure_of_lt_frontier hC hgap hx₀ hx hmin, hmin⟩

/-- **The interior minimum is critical**: in a normed space, a minimiser over the closure of an
open set `C` lying in `C` has vanishing derivative. -/
theorem fderiv_eq_zero_of_isMinOn_closure_of_mem {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {C : Set E} {f : E → ℝ} (hC : IsOpen C) {x : E} (hxC : x ∈ C)
    (hmin : IsMinOn f (closure C) x) : fderiv ℝ f x = 0 :=
  IsLocalMin.fderiv_eq_zero (Filter.mem_of_superset (hC.mem_nhds hxC) fun y hy ↦
    isMinOn_iff.1 hmin y (subset_closure hy))
