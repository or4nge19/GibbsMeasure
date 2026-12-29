/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter

/-!
# The barycenter of a constant family

For all small `r` and `ε`, the unitary exponential barycenter of a constant family of unitaries
is its value, whatever the default (`NormedSpace.eventually_unitaryExpBarycenter_const`): the
value is an exponential barycenter of the family (all exponents `0`), and the barycenter of a
family of small diameter is unique (`NormedSpace.eventually_unitaryExpBarycenter`). The family
`1`: `NormedSpace.eventually_unitaryExpBarycenter_const_one`.
-/

@[expose] public section

open Filter Topology

namespace NormedSpace

variable {A ι : Type*} [CStarAlgebra A] [Fintype ι]

/-- **The barycenter of a constant family of unitaries is its value**, for all small `r` and
`ε`, whatever the default. -/
theorem eventually_unitaryExpBarycenter_const [Nonempty ι] :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u d : unitary A,
      unitaryExpBarycenter r ε (fun _ : ι ↦ u) d = u := by
  filter_upwards [eventually_unitaryExpBarycenter (A := A) (ι := ι), self_mem_nhdsWithin]
    with r h hr
  filter_upwards [h, self_mem_nhdsWithin] with ε hε hεpos u d
  have hU : ∀ _ _ : ι, ‖(u : A) - (u : A)‖ < ε := fun _ _ ↦ by simpa using hεpos
  have h1 : IsExpBarycenter r (fun _ : ι ↦ (u : A)) (u : A) :=
    ⟨0, fun _ ↦ by simpa using hr, fun _ ↦ by simp, by simp⟩
  exact Subtype.ext ((hε (fun _ ↦ u) d hU).2.1 _ h1).symm

/-- **The barycenter of the constant family `1` is `1`**, for all small `r` and `ε`. -/
theorem eventually_unitaryExpBarycenter_const_one [Nonempty ι] :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ d : unitary A,
      unitaryExpBarycenter r ε (fun _ : ι ↦ (1 : unitary A)) d = 1 :=
  (eventually_unitaryExpBarycenter_const (A := A) (ι := ι)).mono fun _ h ↦
    h.mono fun _ h' d ↦ h' 1 d

end NormedSpace
