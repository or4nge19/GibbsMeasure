/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.LieMean

/-!
# The derivative of the exponential mean at the constant family `1`

In a complete normed algebra over `𝕂 = ℝ` or `ℂ`, the mean `lieExpMean ⊤` of the families indexed
by a nonempty finite type has derivative the average `x ↦ (card ι)⁻¹ • ∑ j, x j` at the constant
family `1` (`NormedSpace.hasFDerivAt_lieExpMean_top_one`): near `1` the mean is the barycenter
chart `ψ` of `NormedSpace.exists_expBarycenterChart` (for every small `r` a family of units has at
most one barycenter within `r`, `NormedSpace.eventually_lieExpMean_top_eq`, and `ψ x` is one),
and `ψ` has that derivative. T. Bałaban, CMP 109 (1987), (0.8) to first order; the derivative of
the averaged contour variable in YM3/YM3_main.tex @5d883a6, L5919–5924 and (I-3-60).

Intended home: next to `NormedSpace.eventually_lieExpMean_top_eq`.
-/

@[expose] public section

open Filter Topology

namespace NormedSpace

variable {𝕂 A ι : Type*} [RCLike 𝕂] [NormedRing A] [NormedAlgebra 𝕂 A] [CompleteSpace A]
  [Fintype ι] [Nonempty ι]

variable (𝕂) in
/-- **The mean at `⊤` is differentiable at the constant family `1`, with derivative the
average** `x ↦ (card ι)⁻¹ • ∑ j, x j`. -/
theorem hasFDerivAt_lieExpMean_top_one :
    HasFDerivAt (lieExpMean (⊤ : Submodule 𝕂 A))
      ((Fintype.card ι : 𝕂)⁻¹ • ∑ j, ContinuousLinearMap.proj (R := 𝕂)
        (φ := fun _ : ι ↦ A) j) (1 : ι → A) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ 𝕂 A
  obtain ⟨ψ, -, -, hψ_d, hex, -⟩ := exists_expBarycenterChart 𝕂 A ι
  obtain ⟨r, hmean, hr⟩ := ((eventually_lieExpMean_top_eq 𝕂 (A := A) (ι := ι)
    (R := 𝕂)).and self_mem_nhdsWithin).exists
  have hunit : ∀ᶠ x in 𝓝 (1 : ι → A), ∀ j, IsUnit (x j) :=
    eventually_all.2 fun j ↦ (continuous_apply j).continuousAt.eventually
      (Units.isOpen.mem_nhds (by simp))
  refine hψ_d.congr_of_eventuallyEq ?_
  filter_upwards [hex r hr, hunit] with x hx hu
  exact hmean x (ψ x) hu hx.2

end NormedSpace
