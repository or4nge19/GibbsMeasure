/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Smooth cutoffs near a compact set

`exists_contDiff_eventually_one_eventually_zero`: in a finite-dimensional real normed space, for a
compact `K` inside an open `U` there is a `C^∞` function equal to `1` on a neighbourhood of `K` and
to `0` on a neighbourhood of `Uᶜ`, the `ContDiff` form of
`exists_contMDiffMap_zero_one_nhds_of_isClosed`.

## Searches

Mathlib `d13f23b7` has `exists_contMDiffMap_zero_one_nhds_of_isClosed` (manifolds),
`exists_contDiff_support_eq_eq_one_iff` (equal to `1` exactly on a closed set, not near it) and
`exists_contDiff_tsupport_subset` (a bump at one point); no `ContDiff` cutoff equal to `1` near a
compact set.
-/

@[expose] public section

open Set Filter
open scoped ContDiff Topology Manifold

/-- A smooth function equal to `1` near a compact set `K` and to `0` near the complement of an
open set `U ⊇ K`, in a finite-dimensional real normed space. -/
theorem exists_contDiff_eventually_one_eventually_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {K U : Set E} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ (∀ᶠ y in 𝓝ˢ K, χ y = 1) ∧ ∀ᶠ y in 𝓝ˢ Uᶜ, χ y = 0 := by
  obtain ⟨f, h0, h1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, E) (n := (⊤ : ℕ∞))
    hU.isClosed_compl hK.isClosed (Set.disjoint_compl_left_iff_subset.2 hKU)
  exact ⟨f, contMDiff_iff_contDiff.1 f.contMDiff, h1, h0⟩
