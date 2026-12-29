/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Gaussian measures charge every nonempty open set

* `ProbabilityTheory.isOpenPosMeasure_stdGaussian`: the standard Gaussian of a
  finite-dimensional real inner product space is positive on nonempty open sets. It is the image
  of a product of standard real Gaussians, each of which charges every nonempty open set
  (Lebesgue measure is absolutely continuous with respect to it,
  `gaussianReal_absolutelyContinuous'`), under the surjective continuous map `x ↦ ∑ᵢ xᵢ bᵢ` of an
  orthonormal basis.

The image of the standard Gaussian under a continuous map `T` then charges every open set that
meets the range of `T`.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **The standard Gaussian charges every nonempty open set.** -/
instance isOpenPosMeasure_stdGaussian : (stdGaussian E).IsOpenPosMeasure := by
  have : (gaussianReal 0 1).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  rw [stdGaussian]
  refine Continuous.isOpenPosMeasure_map
    (continuous_finsetSum _ fun i _ ↦ (continuous_apply i).smul continuous_const) fun y ↦ ?_
  exact ⟨fun i ↦ (stdOrthonormalBasis ℝ E).repr y i, (stdOrthonormalBasis ℝ E).sum_repr y⟩

end ProbabilityTheory
