/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Probability.Distributions.Gaussian.BoxReflection

/-!
# Signed permutations of a Gaussian box

A permutation `π` of the coordinates together with signs `ε` acts on the box `∏_J [-q, q]` by
`(σ z)(π j) = ε_j z_j` (`ProbabilityTheory.boxSignedPerm`), a homeomorphism which preserves the
product of the normalized Gaussian laws `boxGaussian q` (`measurePreserving_boxSignedPerm`): the
marginals are symmetric (`measurePreserving_iccNeg`) and the product law of equal marginals is
invariant under permutations (`MeasureTheory.measurePreserving_piCongrLeft`). This is the box map
of the lattice symmetries of the truncated fluctuation integral in [NL1, prop:rgnl-symmetries]
(QED3.tex 31a47c5 l.12249–12260): the source basis of the photon fluctuations transforms by a
signed permutation (QED3.tex l.5598–5609), so the box `|ζ_Υ| ≤ p₀` and its normalized Gaussian
are invariant.

## References

* [NL1] *Nonlinear renormalization step*; QED3.tex 31a47c5, prop:rgnl-symmetries.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace ProbabilityTheory

variable {J : Type*}

/-- **A signed permutation of the coordinates of a box** `∏_J [-q, q]`: `(σ z)(π j) = ε_j z_j`,
as a homeomorphism (the reflections `iccNeg` at the coordinates with `ε_j = -1`, then the
permutation of the coordinates). -/
def boxSignedPerm (π : J ≃ J) (ε : J → ℤˣ) (q : ℝ) : (J → Icc (-q) q) ≃ₜ (J → Icc (-q) q) :=
  (Homeomorph.piCongrRight fun j ↦ if ε j = 1 then Homeomorph.refl _ else iccNeg q).trans
    (Homeomorph.piCongrLeft (Y := fun _ : J ↦ Icc (-q) q) π)

/-- The value of a signed permutation of a box: `(σ z)(π j) = ε_j z_j`. -/
theorem coe_boxSignedPerm_apply (π : J ≃ J) (ε : J → ℤˣ) (q : ℝ) (z : J → Icc (-q) q) (j : J) :
    (boxSignedPerm π ε q z (π j) : ℝ) = ((ε j : ℤ) : ℝ) * z j := by
  simp only [boxSignedPerm, Homeomorph.trans_apply, Homeomorph.piCongrLeft_apply_apply,
    Homeomorph.piCongrRight_apply]
  rcases Int.units_eq_one_or (ε j) with h | h
  · simp [h]
  · have hne : (-1 : ℤˣ) ≠ 1 := by decide
    simp [h, hne]

/-- **A signed permutation preserves the Gaussian box law**: for `q > 0` the product of the
normalized Gaussians `boxGaussian q` is invariant under every signed permutation of the
coordinates of `∏_J [-q, q]`. -/
theorem measurePreserving_boxSignedPerm [Fintype J] {q : ℝ} (hq : 0 < q) (π : J ≃ J)
    (ε : J → ℤˣ) :
    MeasurePreserving (boxSignedPerm π ε q) (Measure.pi fun _ ↦ boxGaussian q)
      (Measure.pi fun _ ↦ boxGaussian q) := by
  have := isProbabilityMeasure_boxGaussian hq
  have h₁ : MeasurePreserving (Homeomorph.piCongrRight fun j : J ↦
      if ε j = 1 then Homeomorph.refl (Icc (-q) q) else iccNeg q)
      (Measure.pi fun _ ↦ boxGaussian q) (Measure.pi fun _ ↦ boxGaussian q) := by
    refine measurePreserving_pi _ _ fun j ↦ ?_
    by_cases h : ε j = 1
    · simp only [h, ↓reduceIte]
      exact MeasurePreserving.id _
    · simp only [h, ↓reduceIte]
      exact measurePreserving_iccNeg q
  have h₂ : MeasurePreserving (Homeomorph.piCongrLeft (Y := fun _ : J ↦ Icc (-q) q) π)
      (Measure.pi fun _ ↦ boxGaussian q) (Measure.pi fun _ ↦ boxGaussian q) :=
    measurePreserving_piCongrLeft (fun _ : J ↦ boxGaussian q) π
  exact h₂.comp h₁

end ProbabilityTheory
