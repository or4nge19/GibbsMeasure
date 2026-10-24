/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Bilinear
public import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# The Hessian of a pairing of two maps at a common zero

For a continuous bilinear map `B` and maps `s`, `w` vanishing at `x₀`, the second derivative of
`x ↦ B (s x) (w x)` at `x₀` is `(k, h) ↦ B (s' h) (w' k) + B (s' k) (w' h)`, `s'`, `w'` the first
derivatives at `x₀` (`ContinuousLinearMap.hasFDerivAt_fderiv_bilinear_of_eq_zero`): the terms
with a second derivative of one factor carry the other factor at `x₀`, which is zero.

This is the kernel identity (8.5) of the research note RS3 (`Π_T(c, c') = ∑_b ⟨S(b,c), K(b,c')⟩
+ ⟨K(b,c), S(b,c')⟩` for `T = ∑_b ⟨s(b), w(b)⟩` with `s(1) = w(1) = 0`), the first step of
[CA] §10.6, Lemma (terms linear in a vertex gradient drop).

Searched (pin `d13f23b7`): Mathlib has the first derivative of a bilinear map applied to two maps
(`ContinuousLinearMap.hasFDerivAt_of_bilinear`), not the second.

## References

* [CA] *Theorem 0: complete account*, §10.6, Lemma (terms linear in a vertex gradient drop).
-/

@[expose] public section

open Filter Topology

namespace ContinuousLinearMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E F G H : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] [NormedAddCommGroup H] [NormedSpace 𝕜 H]

/-- **The Hessian of `B (s x) (w x)` at a common zero of `s` and `w`**: if `s`, `w` have
derivatives `s' x`, `w' x` near `x₀`, these are differentiable at `x₀`, and `s x₀ = 0`,
`w x₀ = 0`, then the derivative of `x ↦ B (s x) (w x)` has at `x₀` the derivative `T` with
`T k h = B (s' x₀ h) (w' x₀ k) + B (s' x₀ k) (w' x₀ h)`. -/
theorem hasFDerivAt_fderiv_bilinear_of_eq_zero (B : F →L[𝕜] G →L[𝕜] H) {s : E → F}
    {w : E → G} {s' : E → E →L[𝕜] F} {w' : E → E →L[𝕜] G} {s'' : E →L[𝕜] E →L[𝕜] F}
    {w'' : E →L[𝕜] E →L[𝕜] G} {x₀ : E} (hs : ∀ᶠ x in 𝓝 x₀, HasFDerivAt s (s' x) x)
    (hw : ∀ᶠ x in 𝓝 x₀, HasFDerivAt w (w' x) x) (hs' : HasFDerivAt s' s'' x₀)
    (hw' : HasFDerivAt w' w'' x₀) (hs0 : s x₀ = 0) (hw0 : w x₀ = 0) :
    ∃ T : E →L[𝕜] E →L[𝕜] H, HasFDerivAt (fderiv 𝕜 fun x ↦ B (s x) (w x)) T x₀ ∧
      ∀ k h, T k h = B (s' x₀ h) (w' x₀ k) + B (s' x₀ k) (w' x₀ h) := by
  set B₁ := B.precompR E
  set B₂ := B.precompL E
  have h₁ : HasFDerivAt (fun x ↦ B₁ (s x) (w' x))
      (B₁.precompR E (s x₀) w'' + B₁.precompL E (s' x₀) (w' x₀)) x₀ :=
    B₁.hasFDerivAt_of_bilinear hs.self_of_nhds hw'
  have h₂ : HasFDerivAt (fun x ↦ B₂ (s' x) (w x))
      (B₂.precompR E (s' x₀) (w' x₀) + B₂.precompL E s'' (w x₀)) x₀ :=
    B₂.hasFDerivAt_of_bilinear hs' hw.self_of_nhds
  refine ⟨_, (h₁.add h₂).congr_of_eventuallyEq ?_, fun k h ↦ ?_⟩
  · filter_upwards [hs, hw] with x hsx hwx
    exact (B.hasFDerivAt_of_bilinear hsx hwx).fderiv
  · simp [B₁, B₂, hs0, hw0]
    abel

end ContinuousLinearMap
