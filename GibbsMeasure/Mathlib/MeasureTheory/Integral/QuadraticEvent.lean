/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.Linarith

/-! # Restricting a bounded quadratic observable to an event -/

@[expose] public section

noncomputable section

open Finset Filter Matrix

/-- The real quadratic pairing with a positive penalty attains its maximum at half the
penalty times the first vector. The estimate holds on every real or complex inner product space. -/
theorem re_inner_sub_inv_mul_norm_sq_le {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {b : ℝ} (hb : 0 < b) (x y : H) :
    RCLike.re (inner 𝕜 x y) - b⁻¹ * ‖y‖ ^ 2 ≤ b / 4 * ‖x‖ ^ 2 := by
  refine (sub_le_sub_right (re_inner_le_norm (𝕜 := 𝕜) x y) _).trans ?_
  apply (mul_le_mul_iff_of_pos_left hb).mp
  rw [mul_sub, ← mul_assoc b b⁻¹, mul_inv_cancel₀ hb.ne', one_mul]
  nlinarith only [sq_nonneg (b * ‖x‖ - 2 * ‖y‖)]

namespace Matrix

/-- The penalty bound in the unnormalized counting inner product on complex coordinates. -/
theorem re_dotProduct_sub_inv_mul_sum_norm_sq_le {ι : Type*} [Fintype ι] {b : ℝ} (hb : 0 < b)
    (v Φ : ι → ℂ) :
    (star v ⬝ᵥ Φ).re - b⁻¹ * ∑ i, ‖Φ i‖ ^ 2 ≤ b / 4 * ∑ i, ‖v i‖ ^ 2 := by
  have h := re_inner_sub_inv_mul_norm_sq_le (𝕜 := ℂ) hb (WithLp.toLp 2 v) (WithLp.toLp 2 Φ)
  rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm Φ, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq] at h
  exact h

end Matrix

namespace MeasureTheory

/-- The integral of an integrable observable with an almost-everywhere upper bound is
controlled on an arbitrary measurable event by paying its upper bound on the complement. -/
theorem integral_le_setIntegral_add_mul_measureReal_compl {X : Type*} [MeasurableSpace X]
    {P : Measure X} [IsFiniteMeasure P] {f : X → ℝ} (hf : Integrable f P) {c : ℝ}
    (hfc : ∀ᵐ z ∂P, f z ≤ c) {E : Set X} (hE : MeasurableSet E) :
    ∫ z, f z ∂P ≤ (∫ z in E, f z ∂P) + c * P.real Eᶜ := by
  rw [← integral_add_compl hE hf]
  refine add_le_add_right ?_ _
  calc
    (∫ z in Eᶜ, f z ∂P) ≤ ∫ _ in Eᶜ, c ∂P :=
      setIntegral_mono_ae hf.integrableOn (integrable_const c).integrableOn hfc
    _ = c * P.real Eᶜ := by rw [setIntegral_const, smul_eq_mul, mul_comm]

/-- The event estimate for any unit-ball vector and any quadratic identity with penalty at most
one. Its complement contribution is bounded by one quarter of the probability of the complement. -/
theorem integral_re_dotProduct_sub_penalty_le_event {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    {P : Measure X} [IsFiniteMeasure P] {v : ι → ℂ} {Φ : X → ι → ℂ} {b K : ℝ}
    {F : X → ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (hv : ∑ i, ‖v i‖ ^ 2 ≤ 1) (hF : Integrable F P)
    (hSR : ∀ᵐ z ∂P, (star v ⬝ᵥ Φ z).re - b⁻¹ * ∑ i, ‖Φ z i‖ ^ 2 = K * F z)
    {E : Set X} (hE : MeasurableSet E) :
    (∫ z, (star v ⬝ᵥ Φ z).re - b⁻¹ * ∑ i, ‖Φ z i‖ ^ 2 ∂P) ≤
      K * (∫ z in E, F z ∂P) + (1 / 4) * P.real Eᶜ := by
  let R := fun z ↦ (star v ⬝ᵥ Φ z).re - b⁻¹ * ∑ i, ‖Φ z i‖ ^ 2
  have hR : Integrable R P := (hF.const_mul K).congr (hSR.mono fun _ h ↦ h.symm)
  have hcap (z) : R z ≤ 1 / 4 := calc
    R z ≤ b / 4 * ∑ i, ‖v i‖ ^ 2 := re_dotProduct_sub_inv_mul_sum_norm_sq_le hb v (Φ z)
    _ ≤ b / 4 * 1 := mul_le_mul_of_nonneg_left hv (by positivity)
    _ ≤ 1 / 4 := by rw [mul_one]; exact div_le_div_of_nonneg_right hb1 (by norm_num)
  have h := integral_le_setIntegral_add_mul_measureReal_compl hR (ae_of_all _ hcap) hE
  have hEq : (∫ z in E, R z ∂P) = K * ∫ z in E, F z ∂P :=
    (integral_congr_ae (ae_restrict_of_ae hSR)).trans (integral_const_mul K F)
  rwa [hEq] at h

/-- Equality at half a normalized scalar vector witnesses optimality of the uniform quarter. -/
example : ∃ v Φ : Unit → ℂ, (∑ i, ‖v i‖ ^ 2) = 1 ∧
    (star v ⬝ᵥ Φ).re - (1 : ℝ)⁻¹ * ∑ i, ‖Φ i‖ ^ 2 = 1 / 4 := by
  refine ⟨fun _ ↦ 1, fun _ ↦ ((1 / 2 : ℝ) : ℂ), ?_, ?_⟩
  · simp
  · norm_num [dotProduct, Complex.norm_real, Real.norm_eq_abs]

end MeasureTheory

/-- info: 'Matrix.re_dotProduct_sub_inv_mul_sum_norm_sq_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.re_dotProduct_sub_inv_mul_sum_norm_sq_le

/-- info: 'MeasureTheory.integral_le_setIntegral_add_mul_measureReal_compl' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.integral_le_setIntegral_add_mul_measureReal_compl

/-- info: 'MeasureTheory.integral_re_dotProduct_sub_penalty_le_event' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.integral_re_dotProduct_sub_penalty_le_event

/-- info: 're_inner_sub_inv_mul_norm_sq_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms re_inner_sub_inv_mul_norm_sq_le
