/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Probability.Distributions.Gaussian.BoxLaw

/-!
# The reflection of the Gaussian box

The reflection `x ↦ -x` of the interval `[-q, q]` (`ProbabilityTheory.iccNeg`) is a homeomorphism
which preserves the normalized Gaussian `boxGaussian q` (`measurePreserving_iccNeg`, from the
symmetry of the standard Gaussian), and its coordinatewise product preserves the product of these
laws on every box `∏ᵥ [-q, q]` (`measurePreserving_piCongrRight_iccNeg`). This is the invariance
of the photon box under the sign reversal `ζ ↦ -ζ` in the proofs of the charge and reality
symmetries of [NL1, prop:rgnl-symmetries] (QED3.tex:12384 and 12481–12483 at 31a47c5).

## References

* [NL1] *Nonlinear renormalization step*; QED3.tex 31a47c5, proof of prop:rgnl-symmetries.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace ProbabilityTheory

/-- **The reflection `x ↦ -x` of `[-q, q]`**, as a homeomorphism. -/
def iccNeg (q : ℝ) : Icc (-q) q ≃ₜ Icc (-q) q :=
  (Homeomorph.neg ℝ).subtype fun x ↦ by
    change -q ≤ x ∧ x ≤ q ↔ -q ≤ -x ∧ -x ≤ q
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

@[simp]
theorem coe_iccNeg {q : ℝ} (x : Icc (-q) q) : (iccNeg q x : ℝ) = -x :=
  rfl

/-- **The normalized Gaussian of `[-q, q]` is symmetric**: the reflection preserves it. -/
theorem measurePreserving_iccNeg (q : ℝ) :
    MeasurePreserving (iccNeg q) (boxGaussian q) (boxGaussian q) := by
  refine ⟨(iccNeg q).continuous.measurable, Measure.ext fun t ht ↦ ?_⟩
  have hmeas : Measurable (iccNeg q) := (iccNeg q).continuous.measurable
  have himg : Subtype.val '' (iccNeg q ⁻¹' t) = (fun x : ℝ ↦ -x) ⁻¹' (Subtype.val '' t) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨iccNeg q x, hx, rfl⟩
    · rintro ⟨x, hx, hxy⟩
      refine ⟨iccNeg q x, ?_, ?_⟩
      · change iccNeg q (iccNeg q x) ∈ t
        convert hx
        exact Subtype.ext (neg_neg _)
      · rw [coe_iccNeg, hxy, neg_neg]
  have hS : MeasurableSet (Subtype.val '' t) := MeasurableSet.subtype_image measurableSet_Icc ht
  rw [Measure.map_apply hmeas ht, boxGaussian_apply, boxGaussian_apply, himg,
    ← Measure.map_apply measurable_neg hS, gaussianReal_map_neg, neg_zero]

/-- **The reflection of a Gaussian box**: the coordinatewise reflection of `∏ᵥ [-q, q]` preserves
the product of the normalized laws `boxGaussian q`. -/
theorem measurePreserving_piCongrRight_iccNeg {V : Type*} [Fintype V] {q : ℝ} (hq : 0 < q) :
    MeasurePreserving (Homeomorph.piCongrRight fun _ : V ↦ iccNeg q)
      (Measure.pi fun _ ↦ boxGaussian q) (Measure.pi fun _ ↦ boxGaussian q) :=
  have := isProbabilityMeasure_boxGaussian hq
  measurePreserving_pi _ _ fun _ ↦ measurePreserving_iccNeg q

end ProbabilityTheory
