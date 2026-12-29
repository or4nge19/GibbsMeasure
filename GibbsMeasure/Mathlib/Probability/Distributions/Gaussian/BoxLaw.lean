/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Probability.Distributions.Gaussian.Box
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# The normalized law of the Gaussian box

For `q > 0` the standard Gaussian of `[-q, q]`, normalized (`boxGaussian q`), is a probability
measure on the compact interval. The product Gaussian restricted to a box `∏ᵥ [-qᵥ, qᵥ]`, `qᵥ > 0`,
is the box mass times the image of the product of these laws (`restrict_pi_box_eq_smul_map`), so
integrals over the box factor as `∫_{box} f dμ_I = μ_I(box) ∫ f dμ̂` (`setIntegral_pi_box_eq`).
For a constant `q ≥ 1` with `d` coordinates per site on `n` sites the box mass is `exp (-n δε⁰)`,
`0 ≤ δε⁰ ≤ 2 d e^{-q²/2}` (`pi_gaussianReal_box_toReal_eq_exp_mul`; `δε⁰ ≤ 6 e^{-q²/2} ≤
12 e^{-q²/2}` for `d ≤ 3`). This is the normalized photon box law `μ̂ = 1_Box μ_I / μ_I(Box)` of
[NL1, eq:rg-step-box-normalization], on the compact product consumed by
`ExteriorAlgebra.WeightedEven.fieldGaussianIntegral`; the box is the box of the coordinates of the
fluctuation space in its orthonormal basis (`Abelian/LineSliceBasis`), one `qⱼ` per level of the
photon tower (`Abelian/LineTowerDensity`).

## References

* [NL1] *Nonlinear renormalization step* (`NLM1.tex` of the paper host), §3.3,
  eq:rg-step-box-normalization.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace ProbabilityTheory

/-- `0 < P(|g| ≤ q)` for `q > 0`: Lebesgue measure is absolutely continuous with respect to the
standard Gaussian. -/
theorem gaussianReal_Icc_pos {q : ℝ} (hq : 0 < q) : 0 < gaussianReal 0 1 (Icc (-q) q) := by
  rw [pos_iff_ne_zero]
  intro h0
  have h := gaussianReal_absolutelyContinuous' 0 one_ne_zero h0
  rw [Real.volume_Icc, ENNReal.ofReal_eq_zero] at h
  linarith

variable (q : ℝ)

/-- **The normalized Gaussian of `[-q, q]`**: the standard Gaussian restricted to the interval,
divided by its mass. -/
def boxGaussian : Measure (Icc (-q) q) :=
  (gaussianReal 0 1 (Icc (-q) q))⁻¹ • (gaussianReal 0 1).comap Subtype.val

theorem boxGaussian_apply {q : ℝ} (t : Set (Icc (-q) q)) :
    boxGaussian q t = (gaussianReal 0 1 (Icc (-q) q))⁻¹ * gaussianReal 0 1 (Subtype.val '' t) := by
  rw [boxGaussian, smul_apply, comap_subtype_coe_apply measurableSet_Icc, smul_eq_mul]

theorem isProbabilityMeasure_boxGaussian {q : ℝ} (hq : 0 < q) :
    IsProbabilityMeasure (boxGaussian q) := by
  constructor
  rw [boxGaussian_apply, image_univ, Subtype.range_coe]
  exact ENNReal.inv_mul_cancel (gaussianReal_Icc_pos hq).ne' (measure_ne_top _ _)

/-- **The product Gaussian on the box** `∏ᵥ [-qᵥ, qᵥ]` is the box mass times the image of the
product of the normalized laws. -/
theorem restrict_pi_box_eq_smul_map {V : Type*} [Fintype V] {q : V → ℝ} (hq : ∀ v, 0 < q v) :
    (Measure.pi fun _ : V ↦ gaussianReal 0 1).restrict (univ.pi fun v ↦ Icc (-q v) (q v)) =
      (Measure.pi (fun _ : V ↦ gaussianReal 0 1) (univ.pi fun v ↦ Icc (-q v) (q v))) •
        (Measure.pi fun v ↦ boxGaussian (q v)).map fun Φ v ↦ (Φ v : ℝ) := by
  have hP0 v := (gaussianReal_Icc_pos (hq v)).ne'
  have hPt v : gaussianReal 0 1 (Icc (-q v) (q v)) ≠ ⊤ := measure_ne_top _ _
  have := fun v ↦ isProbabilityMeasure_boxGaussian (hq v)
  have hmeas : Measurable fun (Φ : (v : V) → Icc (-q v) (q v)) v ↦ (Φ v : ℝ) :=
    (continuous_pi fun v ↦ continuous_subtype_val.comp (continuous_apply v)).measurable
  rw [Measure.restrict_pi_pi]
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [smul_apply, Measure.map_apply hmeas (MeasurableSet.univ_pi hs), Measure.pi_pi,
    smul_eq_mul]
  have hpre : (fun (Φ : (v : V) → Icc (-q v) (q v)) v ↦ (Φ v : ℝ)) ⁻¹' univ.pi s =
      univ.pi fun v ↦ Subtype.val ⁻¹' s v := by
    ext Φ
    simp
  rw [hpre, Measure.pi_pi]
  simp only [boxGaussian_apply, Subtype.image_preimage_coe, Measure.restrict_apply (hs _)]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [← mul_assoc, ENNReal.mul_inv_cancel (hP0 v) (hPt v), one_mul, inter_comm]

/-- **Integrals over the box** ([NL1, eq:rg-step-box-normalization]):
`∫_{∏ᵥ [-qᵥ, qᵥ]} f dμ_I = μ_I(Box) ∫ f dμ̂` with the product `μ̂` of the normalized laws. -/
theorem setIntegral_pi_box_eq {V : Type*} [Fintype V] {q : V → ℝ} (hq : ∀ v, 0 < q v)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : (V → ℝ) → E) :
    ∫ x in univ.pi (fun v ↦ Icc (-q v) (q v)), f x ∂(Measure.pi fun _ : V ↦ gaussianReal 0 1) =
      (Measure.pi (fun _ : V ↦ gaussianReal 0 1) (univ.pi fun v ↦ Icc (-q v) (q v))).toReal •
        ∫ Φ, f (fun v ↦ (Φ v : ℝ)) ∂(Measure.pi fun v ↦ boxGaussian (q v)) := by
  have hemb : MeasurableEmbedding fun (Φ : (v : V) → Icc (-q v) (q v)) v ↦ (Φ v : ℝ) :=
    (continuous_pi fun v ↦ continuous_subtype_val.comp (continuous_apply v)).measurableEmbedding
      fun Φ Ψ h ↦ funext fun v ↦ Subtype.ext (congrFun h v)
  rw [restrict_pi_box_eq_smul_map hq, integral_smul_measure, hemb.integral_map]

/-- **The box mass per site** ([NL1, eq:rg-step-box-normalization]): with `d` coordinates per site
on `n` sites, the box has the mass `exp (-n δε⁰)`, `δε⁰ = d δ`, `0 ≤ δε⁰ ≤ 2 d e^{-q²/2}`. -/
theorem pi_gaussianReal_box_toReal_eq_exp_mul {V : Type*} [Fintype V] {q : ℝ} (hq : 1 ≤ q)
    {n d : ℕ} (hV : Fintype.card V = d * n) :
    (Measure.pi (fun _ : V ↦ gaussianReal 0 1) (univ.pi fun _ ↦ Icc (-q) q)).toReal =
        Real.exp (-(n * (d * -Real.log (gaussianReal 0 1 (Icc (-q) q)).toReal))) ∧
      0 ≤ d * -Real.log (gaussianReal 0 1 (Icc (-q) q)).toReal ∧
      d * -Real.log (gaussianReal 0 1 (Icc (-q) q)).toReal ≤ 2 * d * Real.exp (-q ^ 2 / 2) := by
  obtain ⟨h1, h2, h3⟩ := pi_gaussianReal_box_toReal (V := V) hq
  refine ⟨?_, mul_nonneg (Nat.cast_nonneg _) h2, ?_⟩
  · rw [h1, hV]
    push_cast
    ring_nf
  · have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    nlinarith

end ProbabilityTheory
