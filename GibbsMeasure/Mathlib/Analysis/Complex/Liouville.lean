/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Cauchy's estimate along a segment

`Complex.norm_sub_le_of_forall_mem_sphere_norm_le`: if `f : ℂ → F` is complex differentiable and
bounded by `C` on the circles of radius `R > 0` about the points of the real segment `[0, 1]`,
then `‖f 1 - f 0‖ ≤ C / R`. Cauchy's estimate `‖f'(s)‖ ≤ C / R`
(`Complex.norm_deriv_le_of_forall_mem_sphere_norm_le`) at every `s ∈ [0, 1]`, then the mean value
inequality on the segment (`norm_image_sub_le_of_norm_deriv_le_segment_01'`). This is the Lipschitz
step of a bound proved on a complex ball (the current remainder of the lattice gauge field,
rs19 (J14), (R6-17)).

Searched: Mathlib at the pin, `Analysis/Complex/{Liouville, CauchyIntegral, RemovableSingularity}`,
`Analysis/Calculus/MeanValue`: the pointwise estimate is there, the segment form is not.
-/

@[expose] public section

open Metric

namespace Complex

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **Cauchy's estimate along a segment**: if `f` is complex differentiable and `‖f z‖ ≤ C` on the
circles of radius `R > 0` about the points of `[0, 1]`, then `‖f 1 - f 0‖ ≤ C / R`. -/
theorem norm_sub_le_of_forall_mem_sphere_norm_le {f : ℂ → F} (hf : Differentiable ℂ f) {R C : ℝ}
    (hR : 0 < R) (hC : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ z ∈ sphere (s : ℂ) R, ‖f z‖ ≤ C) :
    ‖f 1 - f 0‖ ≤ C / R := by
  have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖deriv f s‖ ≤ C / R := fun s hs ↦
    norm_deriv_le_of_forall_mem_sphere_norm_le hR hf.diffContOnCl (hC s hs.1 hs.2)
  have hd (s : ℝ) : HasDerivAt (fun t : ℝ ↦ f t) (deriv f s) s := by
    have h := (hf (s : ℂ)).hasDerivAt.scomp s (ofRealCLM.hasDerivAt (x := s))
    simpa [Function.comp_def] using h
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun s : ℝ ↦ f s)
    (f' := fun s ↦ deriv f s) (fun s _ ↦ (hd s).hasDerivWithinAt)
    (fun s hs ↦ hderiv s ⟨hs.1, hs.2.le⟩)
  simpa using hmv

end Complex
