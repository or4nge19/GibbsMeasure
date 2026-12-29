/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.Activity
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.WeightedEvenAnalytic

/-!
# Analyticity of the substituted activity along a complex curve

An activity analytic in the connections (`AbelianGauge.Extraction.IsAnalyticOn`), evaluated along
a complex-differentiable curve `x ↦ ζ(x)` of connections in its domain and substituted by
generator maps `f(x)` with differentiable coordinates, has complex differentiable coefficients
(`IsAnalyticOn.map_sum_comp_mem_coeffDifferentiableOn`). With
`ExteriorAlgebra.WeightedEven.analyticOnNhd_of_mem_coeffDifferentiableOn` the corresponding
interaction is an analytic `WeightedEven`-valued map on an open set of `ℂ`: this is the
analyticity of the interaction `V` assumed in the terminal ratio of RRM1 Propositions 6.1 and
7.1 (`AffineSignedPerm.exists_log_terminalDensity_ratio`), for interactions of the substituted
activity form `map (pairMap P P') (∑_X 𝓔(X; ζ))` of the terminal step, with the external slot as
the curve parameter.

## References

* RNM1: *Relevant extraction and contraction of local interactions*, §2.2 (analyticity of the
  activities).
* RRM1: *Reference response*, Propositions 6.1 and 7.1 (the terminal ratio along the probe).
-/

@[expose] public section

open Finset ExteriorAlgebra

namespace AbelianGauge.Extraction

variable {C D G G' : Type*} [Finite G] [LinearOrder G] [Fintype G'] [LinearOrder G']
  [NormedAddCommGroup D] [NormedSpace ℂ D]

/-- **The substituted activity sum along a curve has differentiable coefficients**: for an
activity analytic on `U`, a complex-differentiable curve `ζ` of connections in `U` and generator
maps `f(x)` with differentiable coordinates, `x ↦ map (f x) (∑_{X ∈ 𝒮} E(X; ζ x))` has complex
differentiable coefficients on `s`. -/
theorem IsAnalyticOn.map_sum_comp_mem_coeffDifferentiableOn {U : Set D}
    {E : Finset C → D → ExteriorAlgebra ℂ (G → ℂ)} (hE : IsAnalyticOn U E) {s : Set ℂ}
    {ζ : ℂ → D} (hζ : DifferentiableOn ℂ ζ s) (hmaps : Set.MapsTo ζ s U)
    {f : ℂ → (G → ℂ) →ₗ[ℂ] (G' → ℂ)}
    (hf : ∀ i j, DifferentiableOn ℂ (fun x ↦ f x (Pi.basisFun ℂ G i) j) s)
    (𝒮 : Finset (Finset C)) :
    (fun x ↦ map (f x) (∑ X ∈ 𝒮, E X (ζ x))) ∈
      coeffDifferentiableOn (Pi.basisFun ℂ G') s := by
  have := Fintype.ofFinite G
  refine map_mem_coeffDifferentiableOn (b := Pi.basisFun ℂ G) (U := s)
    (fun i j ↦ by simpa only [Pi.basisFun_repr] using hf i j) ?_
  have hsum : (fun x ↦ ∑ X ∈ 𝒮, E X (ζ x)) = ∑ X ∈ 𝒮, fun x ↦ E X (ζ x) := by
    funext x
    rw [Finset.sum_apply]
  rw [hsum]
  exact Subalgebra.sum_mem _ fun X _ S ↦ (hE X S).comp hζ hmaps

end AbelianGauge.Extraction
