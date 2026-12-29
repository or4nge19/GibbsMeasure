/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Normed.Algebra.Spectrum

/-!
# The spectral radius: points of the spectrum and submultiplicative norms

* `spectrum.nnnorm_le_spectralRadius`: `‖k‖₊ ≤ spectralRadius 𝕜 a` for `k ∈ spectrum 𝕜 a`;
  `spectrum.norm_lt_one_of_spectralRadius_lt_one`: `‖k‖ < 1` there if `spectralRadius 𝕜 a < 1`.
* `spectralRadius_lt_one_of_norm_lt_one`: `‖a‖ < 1` gives `spectralRadius 𝕜 a < 1` in every
  complete normed algebra, also without `NormOneClass` (the Frobenius norm of matrices, or the
  row-sum norm `Matrix.linftyOpNormedRing` of matrices over an empty index type).

Searched (pin d13f23b7): `Mathlib/Analysis/Normed/Algebra/Spectrum.lean` has
`spectrum.mem_resolventSet_of_spectralRadius_lt` (the first item is its contrapositive) and
`spectralRadius_le_nnnorm` (the second item up to the `ℝ≥0∞` cast), and no lemma bounding a point
of the spectrum by the spectral radius (`rg "≤ spectralRadius"` finds only the power lemmas
`spectrum.spectralRadius_pow_le`).
-/

@[expose] public section

open scoped NNReal ENNReal

variable {𝕜 A : Type*}

namespace spectrum

/-- Every point of the spectrum has norm at most the spectral radius. -/
theorem nnnorm_le_spectralRadius [NormedField 𝕜] [Ring A] [Algebra 𝕜 A] {a : A} {k : 𝕜}
    (hk : k ∈ spectrum 𝕜 a) : (‖k‖₊ : ℝ≥0∞) ≤ spectralRadius 𝕜 a :=
  not_lt.1 fun h ↦ hk (mem_resolventSet_of_spectralRadius_lt h)

/-- Every point of the spectrum has norm `< 1` if the spectral radius is `< 1`. -/
theorem norm_lt_one_of_spectralRadius_lt_one [NormedField 𝕜] [Ring A] [Algebra 𝕜 A] {a : A}
    {k : 𝕜} (ha : spectralRadius 𝕜 a < 1) (hk : k ∈ spectrum 𝕜 a) : ‖k‖ < 1 := by
  have h := ENNReal.coe_lt_one_iff.1 ((nnnorm_le_spectralRadius hk).trans_lt ha)
  exact_mod_cast h

end spectrum

/-- **`‖a‖ < 1` gives spectral radius `< 1`**, for every submultiplicative complete norm (no
`NormOneClass`). -/
theorem spectralRadius_lt_one_of_norm_lt_one [NormedField 𝕜] [NonUnitalNormedRing A]
    [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace 𝕜]
    [CompleteSpace A] {a : A} (h : ‖a‖ < 1) : spectralRadius 𝕜 a < 1 :=
  (spectralRadius_le_nnNorm a).trans_lt (ENNReal.coe_lt_one_iff.2 (by exact_mod_cast h))
