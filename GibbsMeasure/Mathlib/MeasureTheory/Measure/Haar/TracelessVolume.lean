/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.MeasureTheory.Measure.Haar.SpecialUnitaryDensity
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# The Lebesgue measure of the traceless Hermitian matrices for the normalised trace form

The real vector space `𝔤` of traceless Hermitian `n × n` matrices (`tracelessSelfAdjoint n`) is
Euclidean for `⟨X, Y⟩ = tr XY`, `tr = n⁻¹ Tr` the normalised trace. Its Lebesgue measure
(`Matrix.tracelessVolume n`) is the volume of the image of the isometry
`X ↦ n^{-1/2} (ℜ X_ij, ℑ X_ij)` (`Matrix.tracelessCoord`, `‖tracelessCoord X‖² = ℜ Tr X² / n`) in
the real Euclidean space of the coordinates, carried back to `𝔤`. It is an additive Haar measure
and its Gaussian integral is `∫ e^{-tr X² / 2} dX = (2π)^{(n² - 1) / 2}`
(`Matrix.integral_exp_neg_re_trace_mul_self_div_card_div_two_tracelessVolume`).

This is the measure `dX` of [CA] Lemma `4.36:lem-one-link-partition` (`tr = N⁻¹ Tr`, Notation
`4.36:not-group-norms`), at which the Gaussian constant is `ν_𝔤 = (D / 2) log 2π`.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {n : Type*} [Fintype n]

section Coord

variable (n) in
/-- **The coordinates of the normalised trace form**: `X ↦ n^{-1/2} (ℜ X_ij, ℑ X_ij)`, a linear
isometry of `(𝔤, ⟨X, Y⟩ = n⁻¹ ℜ Tr XY)` into a real Euclidean space (`norm_tracelessCoord_sq`). -/
noncomputable def tracelessCoord :
    tracelessSelfAdjoint n →ₗ[ℝ] EuclideanSpace ℝ ((n × n) × Bool) :=
  (WithLp.linearEquiv 2 ℝ ((n × n) × Bool → ℝ)).symm.toLinearMap ∘ₗ
    LinearMap.pi fun p : (n × n) × Bool ↦ (Real.sqrt (Fintype.card n))⁻¹ •
      ((if p.2 then Complex.reLm else Complex.imLm) ∘ₗ
        (entryLinearMap ℝ ℂ p.1.1 p.1.2) ∘ₗ (tracelessSelfAdjoint n).subtype)

theorem tracelessCoord_apply (X : tracelessSelfAdjoint n) (p : (n × n) × Bool) :
    tracelessCoord n X p = (Real.sqrt (Fintype.card n))⁻¹ *
      if p.2 then ((X : Matrix n n ℂ) p.1.1 p.1.2).re else ((X : Matrix n n ℂ) p.1.1 p.1.2).im := by
  rcases p with ⟨⟨i, j⟩, _ | _⟩ <;> rfl

/-- **`tracelessCoord` is an isometry for the normalised trace form**:
`‖tracelessCoord X‖² = ℜ Tr X² / n`. -/
theorem norm_tracelessCoord_sq (X : tracelessSelfAdjoint n) :
    ‖tracelessCoord n X‖ ^ 2 = ((X : Matrix n n ℂ) * X).trace.re / Fintype.card n := by
  rw [EuclideanSpace.norm_sq_eq, re_trace_mul_self_eq_norm_toHilbertSchmidt_sq,
    EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, div_eq_inv_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Fintype.sum_bool, tracelessCoord_apply, tracelessCoord_apply]
  simp only [ite_true, Bool.false_eq_true, ite_false, Real.norm_eq_abs, sq_abs, mul_pow,
    inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.sq_norm, Complex.normSq_apply,
    toHilbertSchmidt, WithLp.ofLp_toLp]
  ring

theorem tracelessCoord_injective [Nonempty n] : Function.Injective (tracelessCoord n) := by
  refine (injective_iff_map_eq_zero _).2 fun X hX ↦ ?_
  have h := norm_tracelessCoord_sq X
  rw [hX, norm_zero, re_trace_mul_self_eq_norm_toHilbertSchmidt_sq] at h
  have hn : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  have h0 : toHilbertSchmidt (X : Matrix n n ℂ) = 0 := by
    rw [← norm_eq_zero, ← pow_eq_zero_iff two_ne_zero]
    have h' : ‖toHilbertSchmidt (X : Matrix n n ℂ)‖ ^ 2 / Fintype.card n = 0 := by
      rw [← h]
      ring
    exact (div_eq_zero_iff.1 h').resolve_right hn.ne'
  refine Subtype.ext ?_
  rw [← ofHilbertSchmidt_toHilbertSchmidt (X : Matrix n n ℂ), h0]
  ext i j
  rfl

end Coord

section Volume

variable [Nonempty n] [MeasurableSpace (tracelessSelfAdjoint n)]
  [BorelSpace (tracelessSelfAdjoint n)]

/-- **The Gaussian of the normalised trace form is integrable** for every additive Haar measure
on `𝔰𝔲(n)`: `X ↦ e^{-tr X² / 2}`, `tr X² = ℜ Tr X² / n`. -/
theorem integrable_exp_neg_re_trace_mul_self_div_card_div_two
    (ν : Measure (tracelessSelfAdjoint n)) [ν.IsAddHaarMeasure] :
    Integrable (fun X : tracelessSelfAdjoint n ↦
      Real.exp (-(((X : Matrix n n ℂ) * X).trace.re / Fintype.card n) / 2)) ν := by
  classical
  obtain ⟨c, hc, hle⟩ := exists_pos_mul_norm_sq_le_re_trace_mul_self (n := n)
  have hn : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  refine (integrable_exp_neg_mul_sq_norm_addHaar ν (b := c / Fintype.card n / 2)
    (by positivity)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (Filter.Eventually.of_forall fun X ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  have h2 : c / Fintype.card n / 2 * ‖X‖ ^ 2 ≤
      ((X : Matrix n n ℂ) * X).trace.re / Fintype.card n / 2 := by
    rw [div_div, div_div, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hle X) (by positivity)
  linarith

/-- **The Gaussian integral of the normalised trace form is positive** for every additive Haar
measure on `𝔰𝔲(n)`. -/
theorem integral_exp_neg_re_trace_mul_self_div_card_div_two_pos
    (ν : Measure (tracelessSelfAdjoint n)) [ν.IsAddHaarMeasure] :
    0 < ∫ X : tracelessSelfAdjoint n,
      Real.exp (-(((X : Matrix n n ℂ) * X).trace.re / Fintype.card n) / 2) ∂ν :=
  integral_exp_pos (integrable_exp_neg_re_trace_mul_self_div_card_div_two ν)

variable (n) in
/-- The isometry `tracelessCoord` onto its range. -/
noncomputable def tracelessCoordEquiv :
    tracelessSelfAdjoint n ≃ₗ[ℝ] LinearMap.range (tracelessCoord n) :=
  LinearEquiv.ofInjective _ tracelessCoord_injective

variable (n) in
/-- **The Lebesgue measure of `(𝔤, ⟨X, Y⟩ = n⁻¹ ℜ Tr XY)`** ([CA] Lemma
`4.36:lem-one-link-partition`, `dX`): the volume of the Euclidean range of `tracelessCoord`
(`stdOrthonormalBasis`), carried back to `𝔤`. -/
noncomputable def tracelessVolume : Measure (tracelessSelfAdjoint n) :=
  Measure.map (tracelessCoordEquiv n).symm.toContinuousLinearEquiv
    (stdOrthonormalBasis ℝ (LinearMap.range (tracelessCoord n))).toBasis.addHaar

instance isAddHaarMeasure_tracelessVolume : (tracelessVolume n).IsAddHaarMeasure :=
  (tracelessCoordEquiv n).symm.toContinuousLinearEquiv.isAddHaarMeasure_map _

/-- **The Gaussian integral of the normalised trace form** ([CA] Lemma
`4.36:lem-one-link-partition` (iii)): `∫ e^{-tr X² / 2} dX = (2π)^{(n² - 1) / 2}`,
`tr X² = ℜ Tr X² / n`. -/
theorem integral_exp_neg_re_trace_mul_self_div_card_div_two_tracelessVolume :
    ∫ X, Real.exp (-(((X : Matrix n n ℂ) * X).trace.re / Fintype.card n) / 2)
        ∂tracelessVolume n =
      (2 * Real.pi) ^ (((Fintype.card n ^ 2 - 1 : ℕ) : ℝ) / 2) := by
  rw [tracelessVolume]
  set e := (tracelessCoordEquiv n).symm.toContinuousLinearEquiv
  have hme : MeasurableEmbedding (e : LinearMap.range (tracelessCoord n) → _) :=
    e.toHomeomorph.measurableEmbedding
  rw [hme.integral_map]
  have hX (w : LinearMap.range (tracelessCoord n)) :
      ((e w : Matrix n n ℂ) * e w).trace.re / Fintype.card n = ‖w‖ ^ 2 := by
    rw [← norm_tracelessCoord_sq, ← Submodule.norm_coe w]
    congr 2
    exact congrArg Subtype.val ((tracelessCoordEquiv n).apply_symm_apply w)
  have hfun (x : LinearMap.range (tracelessCoord n)) :
      Real.exp (-(((e x : Matrix n n ℂ) * e x).trace.re / Fintype.card n) / 2) =
        Real.exp (-2⁻¹ * ‖x‖ ^ 2) := by
    rw [hX x]
    ring_nf
  refine (integral_congr_ae (Filter.Eventually.of_forall hfun)).trans ?_
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := LinearMap.range (tracelessCoord n))
    (b := 2⁻¹) (by norm_num)
  rw [(tracelessCoordEquiv n).finrank_eq.symm, finrank_tracelessSelfAdjoint] at h
  rw [show (2 * Real.pi) = Real.pi / 2⁻¹ by field_simp]
  exact h

end Volume

end Matrix
