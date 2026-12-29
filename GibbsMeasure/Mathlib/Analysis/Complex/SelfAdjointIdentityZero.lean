/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Complex.SelfAdjointIdentity

/-! # Vanishing on the self-adjoint part: from `0` to a star-closed preconnected domain -/

@[expose] public section

open Filter Topology Complex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [StarAddMonoid E]
  [StarModule ℂ E] [ContinuousStar E] [NormedAddCommGroup F] [NormedSpace ℂ F] [StarAddMonoid F]
  [StarModule ℂ F] [ContinuousStar F]

/-- A holomorphic map vanishing at the self-adjoint points near `0` vanishes on a preconnected
star-closed domain (`f` and `I • f` commute with the star, so `(f z)⋆ = -(f z)⋆`). -/
theorem AnalyticOnNhd.eq_zero_of_eventually_selfAdjoint [CompleteSpace F] {f : E → F}
    {U : Set E} (hf : AnalyticOnNhd ℂ f U) (hU : IsPreconnected U) (h0 : (0 : E) ∈ U)
    (hstar : ∀ x ∈ U, star x ∈ U) (hzero : ∀ᶠ x in 𝓝 (0 : E), star x = x → f x = 0)
    {z : E} (hz : z ∈ U) : f z = 0 := by
  have h1 := hf.apply_star_eq hU h0 hstar
    (hzero.mono fun x hx hxs ↦ by rw [hx hxs, star_zero]) hz
  have hIf : AnalyticOnNhd ℂ (I • f) U := fun w hw ↦ (hf w hw).const_smul
  have h2 : I • f (star z) = star (I • f z) := hIf.apply_star_eq hU h0 hstar
    (hzero.mono fun x hx hxs ↦ by rw [Pi.smul_apply, hx hxs, smul_zero, star_zero]) hz
  rw [h1, star_smul, Complex.star_def, Complex.conj_I] at h2
  have h4 : (2 * I) • star (f z) = 0 := by
    rw [two_mul, add_smul]
    nth_rewrite 1 [h2]
    rw [neg_smul, neg_add_cancel]
  rcases smul_eq_zero.1 h4 with h | h
  · exact absurd h (mul_ne_zero two_ne_zero I_ne_zero)
  · exact star_eq_zero.1 h
