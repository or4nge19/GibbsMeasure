/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Iterated derivatives of a composition with a linear map, locally

`ContinuousLinearMap.iteratedFDeriv_comp_right_of_isOpen`: if `f` is `C^n` on an open set `s` and
`g x ∈ s`, then `D^i (f ∘ g) x = D^i f (g x) ∘ (g, …, g)` for `i ≤ n`; Mathlib's
`ContinuousLinearMap.iteratedFDeriv_comp_right` asks `f` to be `C^n` everywhere.
-/

@[expose] public section

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {n : WithTop ℕ∞}

/-- **The iterated derivative of a composition with a linear map on the right, locally**: for `f`
of class `C^n` on an open set containing `g x`. -/
theorem ContinuousLinearMap.iteratedFDeriv_comp_right_of_isOpen {f : E → F} (g : G →L[𝕜] E)
    {s : Set E} (hs : IsOpen s) (hf : ContDiffOn 𝕜 n f s) {x : G} (hx : g x ∈ s) {i : ℕ}
    (hi : i ≤ n) :
    iteratedFDeriv 𝕜 i (f ∘ g) x =
      (iteratedFDeriv 𝕜 i f (g x)).compContinuousLinearMap fun _ ↦ g := by
  have hs' : IsOpen (g ⁻¹' s) := hs.preimage g.continuous
  rw [← iteratedFDerivWithin_of_isOpen i hs' hx, ← iteratedFDerivWithin_of_isOpen i hs hx]
  exact g.iteratedFDerivWithin_comp_right hf hs.uniqueDiffOn hs'.uniqueDiffOn hx hi
