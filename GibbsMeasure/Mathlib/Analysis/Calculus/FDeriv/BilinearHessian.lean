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

For a symmetric `B`, the quadratic form `y ↦ B y y / 2` has derivative `B x` and Hessian `B`
(`ContinuousLinearMap.fderiv_inv_two_smul_apply_self`,
`ContinuousLinearMap.fderiv_fderiv_inv_two_smul_apply_self`).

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

section Quadratic

variable [CharZero 𝕜] (B : F →L[𝕜] F →L[𝕜] G)

/-- **The derivative of the quadratic form of a symmetric bilinear map**: if `B v w = B w v`,
then `y ↦ B y y / 2` has derivative `B x` at `x`. -/
theorem hasFDerivAt_inv_two_smul_apply_self (hB : ∀ v w, B v w = B w v) (x : F) :
    HasFDerivAt (fun y ↦ (2 : 𝕜)⁻¹ • B y y) (B x) x := by
  refine ((B.hasFDerivAt_of_bilinear (hasFDerivAt_id x) (hasFDerivAt_id x)).const_smul
    (2 : 𝕜)⁻¹).congr_fderiv ?_
  ext v
  have h2 : (2 : 𝕜)⁻¹ • (B x v + B x v) = B x v := by
    rw [← two_smul 𝕜, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  simpa [hB v x] using h2

theorem fderiv_inv_two_smul_apply_self (hB : ∀ v w, B v w = B w v) :
    fderiv 𝕜 (fun y ↦ (2 : 𝕜)⁻¹ • B y y) = B :=
  funext fun x ↦ (B.hasFDerivAt_inv_two_smul_apply_self hB x).fderiv

/-- **The Hessian of the quadratic form of a symmetric bilinear map** is the map itself. -/
theorem fderiv_fderiv_inv_two_smul_apply_self (hB : ∀ v w, B v w = B w v) (x : F) :
    fderiv 𝕜 (fderiv 𝕜 fun y ↦ (2 : 𝕜)⁻¹ • B y y) x = B := by
  rw [B.fderiv_inv_two_smul_apply_self hB]
  exact B.fderiv

end Quadratic

end ContinuousLinearMap
