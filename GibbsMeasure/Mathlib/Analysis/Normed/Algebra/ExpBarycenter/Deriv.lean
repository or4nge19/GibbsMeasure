/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter

/-!
# The exponential barycenter at the constant family `1`

For every sufficiently small radius `r`, the exponential barycenter `expBarycenter r` of the
families indexed by a nonempty finite type, in a complete normed algebra:
* is `1` at the constant family `1` (`NormedSpace.eventually_expBarycenter_one`);
* is analytic there, with derivative the average `x ↦ (card ι)⁻¹ • ∑ j, x j`
  (`NormedSpace.eventually_hasFDerivAt_expBarycenter_one`): T. Bałaban, CMP 109 (1987), (0.8) to
  first order, as a derivative.
Near `1` the barycenter is the chart `ψ` of `NormedSpace.exists_expBarycenterChart`, by uniqueness
(`NormedSpace.eventually_isExpBarycenter_unique`).

Intended home: next to `NormedSpace.eventually_analyticAt_expBarycenter`.
-/

@[expose] public section

open Filter Topology

namespace NormedSpace

variable {𝕂 A ι : Type*} [RCLike 𝕂] [NormedRing A] [NormedAlgebra 𝕂 A] [CompleteSpace A]
  [Fintype ι] [Nonempty ι]

variable (𝕂) in
include 𝕂 in
/-- **The barycenter of the constant family `1` is `1`**, for every small radius. -/
theorem eventually_expBarycenter_one :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), expBarycenter r (1 : ι → A) = 1 := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ 𝕂 A
  filter_upwards [eventually_isExpBarycenter_unique 𝕂 (A := A) (ι := ι), self_mem_nhdsWithin]
    with r huniq hr
  have h1 : IsExpBarycenter r (1 : ι → A) 1 :=
    ⟨0, fun _ ↦ by simpa using hr, fun _ ↦ by simp, by simp⟩
  exact h1.expBarycenter_eq fun V' hV' ↦ huniq 1 V' 1 (fun _ ↦ isUnit_one) hV' h1

variable (𝕂) in
include 𝕂 in
/-- **The barycenter is analytic at the constant family `1`, with derivative the average**, for
every small radius. -/
theorem eventually_hasFDerivAt_expBarycenter_one :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), AnalyticAt 𝕂 (expBarycenter r) (1 : ι → A) ∧
      HasFDerivAt (expBarycenter r) ((Fintype.card ι : 𝕂)⁻¹ • ∑ j, ContinuousLinearMap.proj
        (R := 𝕂) (φ := fun _ : ι ↦ A) j) (1 : ι → A) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ 𝕂 A
  obtain ⟨ψ, -, hψ_an, hψ_d, hex, -⟩ := exists_expBarycenterChart 𝕂 A ι
  filter_upwards [eventually_isExpBarycenter_unique 𝕂 (A := A) (ι := ι), self_mem_nhdsWithin]
    with r huniq hr
  have hunit : ∀ᶠ x in 𝓝 (1 : ι → A), ∀ j, IsUnit (x j) :=
    eventually_all.2 fun j ↦ (continuous_apply j).continuousAt.eventually
      (Units.isOpen.mem_nhds (by simp))
  have heq : ψ =ᶠ[𝓝 1] expBarycenter r := by
    filter_upwards [hex r hr, hunit] with x hx hu
    exact (hx.2.expBarycenter_eq fun V' hV' ↦ huniq x V' _ hu hV' hx.2).symm
  exact ⟨hψ_an.congr heq, hψ_d.congr_of_eventuallyEq heq.symm⟩

end NormedSpace
