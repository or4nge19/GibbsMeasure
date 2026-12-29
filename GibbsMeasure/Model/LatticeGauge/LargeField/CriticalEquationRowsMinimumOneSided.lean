/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic

/-!
# Minimality on the chart ball from a one-sided bound of the remainder

CMP 102 (1985), 277, (141)–(142) from a lower bound of `Re V` ((80)) on the constraint set only:
`LatticeGauge.re_apply_zero_le_re_apply_of_neg_le_re`.
-/

@[expose] public section

namespace LatticeGauge

/-- **Reduction of CMP 102 (141)–(142) to a one-sided bound of `V` (80)**: `-(c / 2) w ≤ Re V`,
(141), the Landau identity and `c w ≤ Re ⟨x, Δ₁ x⟩` on `S` give `Re 𝒜(0) ≤ Re 𝒜(T (χ x))`. -/
theorem re_apply_zero_le_re_apply_of_neg_le_re {E Fd : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup Fd] [NormedSpace ℂ Fd] {T : E →L[ℂ] Fd}
    {Act : Fd → ℂ} {P : Fd →L[ℂ] Fd →L[ℂ] ℂ} {χ K : E → E} {V : E → ℂ}
    (hV : ∀ B, V B = Act 0 + fderiv ℂ Act 0 (T (χ B)) + (1 / 2 : ℂ) * P (T (χ B)) (T (χ B)) +
      (Act (T (χ B)) - Act 0 - fderiv ℂ Act 0 (T (χ B)) -
        (1 / 2 : ℂ) * fderiv ℂ (fderiv ℂ Act) 0 (T (χ B)) (T (χ B))) -
      Act 0 - fderiv ℂ Act 0 (T B) - (1 / 2 : ℂ) * (P (T B) (T B) - fderiv ℂ Act 0 (T (K B))))
    {r c : ℝ} {w : E → ℝ} {S : Set E}
    (hVr : ∀ x ∈ S, ‖x‖ < r → -(c / 2 * w x) ≤ (V x).re)
    (hJ : ∀ x ∈ S, (fderiv ℂ Act 0 (T x)).re = 0)
    (hland : ∀ x ∈ S,
      0 ≤ (fderiv ℂ (fderiv ℂ Act) 0 (T (χ x)) (T (χ x)) - P (T (χ x)) (T (χ x))).re)
    (hcoer : ∀ x ∈ S, c * w x ≤ (P (T x) (T x) - fderiv ℂ Act 0 (T (K x))).re) :
    ∀ x ∈ S, ‖x‖ < r → (Act 0).re ≤ (Act (T (χ x))).re := by
  intro x hx hxr
  have hid : Act (T (χ x)) = V x + Act 0 + fderiv ℂ Act 0 (T x) +
      (1 / 2 : ℂ) * (P (T x) (T x) - fderiv ℂ Act 0 (T (K x))) +
      (1 / 2 : ℂ) * (fderiv ℂ (fderiv ℂ Act) 0 (T (χ x)) (T (χ x)) -
        P (T (χ x)) (T (χ x))) := by
    rw [hV x]; ring
  have h12 : ∀ z : ℂ, ((1 / 2 : ℂ) * z).re = 1 / 2 * z.re := fun z ↦ by
    simp [Complex.mul_re]
  have hre := congrArg Complex.re hid
  simp only [Complex.add_re, h12] at hre
  linarith [hJ x hx, hland x hx, hcoer x hx, hVr x hx hxr]

/-- **The remainder `V` (80) when the cross pairings vanish**: if `P(T x, T h) = P(T h, T x) = 0`,
`h = h(x)`, then `V(x) = V₀(T (x - h)) + ½ P(T h, T h) - 𝒜′(0)(T h) + ½ 𝒜′(0)(T K x)`, `V₀` the
Taylor remainder of order two of `𝒜` at `0`. -/
theorem apply_eq_taylor_add_of_apply_apply_eq_zero {E Fd : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup Fd] [NormedSpace ℂ Fd] {T : E →L[ℂ] Fd}
    {Act : Fd → ℂ} {P : Fd →L[ℂ] Fd →L[ℂ] ℂ} {h K : E → E} {V : E → ℂ}
    (hV : ∀ B, V B = Act 0 + fderiv ℂ Act 0 (T (B - h B)) +
      (1 / 2 : ℂ) * P (T (B - h B)) (T (B - h B)) +
      (Act (T (B - h B)) - Act 0 - fderiv ℂ Act 0 (T (B - h B)) -
        (1 / 2 : ℂ) * fderiv ℂ (fderiv ℂ Act) 0 (T (B - h B)) (T (B - h B))) -
      Act 0 - fderiv ℂ Act 0 (T B) - (1 / 2 : ℂ) * (P (T B) (T B) - fderiv ℂ Act 0 (T (K B))))
    {x : E} (h₁ : P (T x) (T (h x)) = 0) (h₂ : P (T (h x)) (T x) = 0) :
    V x = (Act (T (x - h x)) - Act 0 - fderiv ℂ Act 0 (T (x - h x)) -
        (1 / 2 : ℂ) * fderiv ℂ (fderiv ℂ Act) 0 (T (x - h x)) (T (x - h x))) +
      (1 / 2 : ℂ) * P (T (h x)) (T (h x)) - fderiv ℂ Act 0 (T (h x)) +
      (1 / 2 : ℂ) * fderiv ℂ Act 0 (T (K x)) := by
  have e3 : P (T (x - h x)) (T (x - h x)) = P (T x) (T x) - P (T x) (T (h x)) -
      P (T (h x)) (T x) + P (T (h x)) (T (h x)) := by
    simp only [map_sub, FunLike.coe_sub, Pi.sub_apply]
    ring
  have e2 : fderiv ℂ Act 0 (T (x - h x)) = fderiv ℂ Act 0 (T x) - fderiv ℂ Act 0 (T (h x)) := by
    rw [map_sub, map_sub]
  rw [hV x, e3, e2, h₁, h₂]
  ring

end LatticeGauge

/-- info:
'LatticeGauge.re_apply_zero_le_re_apply_of_neg_le_re'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.re_apply_zero_le_re_apply_of_neg_le_re

/-- info:
'LatticeGauge.apply_eq_taylor_add_of_apply_apply_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.apply_eq_taylor_add_of_apply_apply_eq_zero
