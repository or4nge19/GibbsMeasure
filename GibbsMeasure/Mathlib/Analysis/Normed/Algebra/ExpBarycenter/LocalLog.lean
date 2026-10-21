/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter

/-!
# The local logarithm under conjugation by exponentials, jointly

In a complete normed algebra over `𝕂 = ℝ` or `ℂ`, the analytic local logarithm
(`NormedSpace.localLog`) commutes with conjugation by `exp x`, jointly for `x` near `0` and `a`
near `1`: `log (exp x a exp (-x)) = exp x (log a) exp (-x)`
(`NormedSpace.eventually_localLog_exp_mul_mul_exp_neg`). For a fixed unit this is
`NormedSpace.eventually_localLog_units_conj`; the joint form is what a gauge transformation close
to `1` needs, its frames varying from site to site.
-/

@[expose] public section

open Filter Topology

namespace NormedSpace

variable {𝕂 A : Type*} [RCLike 𝕂] [NormedRing A] [NormedAlgebra 𝕂 A] [CompleteSpace A]

variable (𝕂 A) in
/-- **The local logarithm commutes with conjugation by exponentials, jointly**: for `x` near `0`
and `a` near `1`, `log (exp x a exp (-x)) = exp x (log a) exp (-x)`. -/
theorem eventually_localLog_exp_mul_mul_exp_neg :
    ∀ᶠ p : A × A in 𝓝 (0, 1), localLog 𝕂 A (exp p.1 * p.2 * exp (-p.1)) =
      exp p.1 * localLog 𝕂 A p.2 * exp (-p.1) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ 𝕂 A
  obtain ⟨han, h0, -, hleft, hright⟩ := localLog_spec 𝕂 A
  have hexp : Continuous (exp : A → A) := exp_continuous
  have hF : Tendsto (fun p : A × A ↦ exp p.1 * localLog 𝕂 A p.2 * exp (-p.1)) (𝓝 (0, 1))
      (𝓝 0) := by
    have h₁ : Tendsto (fun p : A × A ↦ exp p.1) (𝓝 (0, 1)) (𝓝 1) := by
      simpa [Function.comp_def] using (hexp.comp continuous_fst).tendsto ((0 : A), (1 : A))
    have h₂ : Tendsto (fun p : A × A ↦ localLog 𝕂 A p.2) (𝓝 (0, 1)) (𝓝 0) := by
      have := han.continuousAt.tendsto.comp (continuous_snd.tendsto ((0 : A), (1 : A)))
      simpa [Function.comp_def, h0] using this
    have h₃ : Tendsto (fun p : A × A ↦ exp (-p.1)) (𝓝 (0, 1)) (𝓝 1) := by
      simpa [Function.comp_def] using (hexp.comp continuous_fst.neg).tendsto ((0 : A), (1 : A))
    simpa using (h₁.mul h₂).mul h₃
  have hsnd : Tendsto (fun p : A × A ↦ p.2) (𝓝 (0, 1)) (𝓝 1) := continuous_snd.tendsto _
  filter_upwards [hF.eventually hleft, hsnd.eventually hright] with p hp hr
  set u : Aˣ := ⟨exp p.1, exp (-p.1),
    by rw [← exp_add_of_commute (Commute.refl p.1).neg_right, add_neg_cancel, exp_zero],
    by rw [← exp_add_of_commute (Commute.refl p.1).neg_left, neg_add_cancel, exp_zero]⟩
  have hc : exp (exp p.1 * localLog 𝕂 A p.2 * exp (-p.1)) =
      exp p.1 * p.2 * exp (-p.1) := by
    have h := exp_units_conj u (localLog 𝕂 A p.2)
    simp only [u, Units.inv_mk] at h
    rw [h, hr]
  rw [← hc, hp]

end NormedSpace
