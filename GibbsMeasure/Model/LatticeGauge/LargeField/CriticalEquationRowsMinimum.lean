/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Analytic.TaylorRemainderVanishing
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Minimality of a critical configuration on the whole chart ball

CMP 102 (1985), 277, (141)–(142), in global form on a ball chosen before the volume (the print
shows a local minimum only): `LatticeGauge.re_apply_zero_le_re_apply_of_coercive`.
-/

@[expose] public section

open Filter Metric Topology

namespace LatticeGauge

/-- **Reduction of CMP 102 (141)–(142) to a quadratic bound of `V` (80)**: if `‖V‖ ≤ Cq w` on
the ball of radius `R` and `V = o(‖y‖²)`, and on `S` the linear term vanishes ((141)), the Landau
identity holds and `c w ≤ Re ⟨x, Δ₁ x⟩`, then `Re 𝒜(0) ≤ Re 𝒜(T (χ x))` whenever `‖x‖ < r`,
`2 Cq r ≤ c R`. -/
theorem re_apply_zero_le_re_apply_of_coercive {E Fd : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup Fd] [NormedSpace ℂ Fd] {T : E →L[ℂ] Fd}
    {Act : Fd → ℂ} {P : Fd →L[ℂ] Fd →L[ℂ] ℂ} {χ K : E → E} {V : E → ℂ}
    (hV : ∀ B, V B = Act 0 + fderiv ℂ Act 0 (T (χ B)) + (1 / 2 : ℂ) * P (T (χ B)) (T (χ B)) +
      (Act (T (χ B)) - Act 0 - fderiv ℂ Act 0 (T (χ B)) -
        (1 / 2 : ℂ) * fderiv ℂ (fderiv ℂ Act) 0 (T (χ B)) (T (χ B))) -
      Act 0 - fderiv ℂ Act 0 (T B) - (1 / 2 : ℂ) * (P (T B) (T B) - fderiv ℂ Act 0 (T (K B))))
    {R r c Cq : ℝ} {w : E → ℝ} {S : Set E}
    (hd : DifferentiableOn ℂ V (ball 0 R)) (hV0 : V =o[𝓝 0] fun y ↦ ‖y‖ ^ 2)
    (hVq : ∀ y ∈ ball (0 : E) R, ‖V y‖ ≤ Cq * w y)
    (hwz : ∀ (z : ℂ) y, w (z • y) = ‖z‖ ^ 2 * w y) (hw0 : ∀ y, 0 ≤ w y)
    (hJ : ∀ x ∈ S, (fderiv ℂ Act 0 (T x)).re = 0)
    (hland : ∀ x ∈ S,
      0 ≤ (fderiv ℂ (fderiv ℂ Act) 0 (T (χ x)) (T (χ x)) - P (T (χ x)) (T (χ x))).re)
    (hcoer : ∀ x ∈ S, c * w x ≤ (P (T x) (T x) - fderiv ℂ Act 0 (T (K x))).re)
    (hrR : r ≤ R) (hCq : 0 ≤ Cq) (hrc : 2 * Cq * r ≤ c * R) :
    ∀ x ∈ S, ‖x‖ < r → (Act 0).re ≤ (Act (T (χ x))).re := by
  intro x hx hxr
  have hxR : ‖x‖ < R := hxr.trans_le hrR
  have hR : 0 < R := (norm_nonneg x).trans_lt hxR
  have hb : ‖V x‖ ≤ ‖x‖ * (Cq * w x) / R :=
    norm_le_norm_mul_div_of_isLittleO_sq hd hV0 hxR fun z hz ↦ by
      have h := hVq (z • x) (mem_ball_zero_iff.2 hz)
      rwa [hwz, mul_left_comm] at h
  have h1 : ‖x‖ * Cq ≤ r * Cq := mul_le_mul_of_nonneg_right hxr.le hCq
  have hs : ‖x‖ * (Cq * w x) / R ≤ c * w x / 2 := by
    rw [div_le_iff₀ hR]
    calc ‖x‖ * (Cq * w x) = (‖x‖ * Cq) * w x := by ring
      _ ≤ (r * Cq) * w x := mul_le_mul_of_nonneg_right h1 (hw0 x)
      _ ≤ (c * R / 2) * w x := mul_le_mul_of_nonneg_right (by linarith) (hw0 x)
      _ = c * w x / 2 * R := by ring
  have hid : Act (T (χ x)) = V x + Act 0 + fderiv ℂ Act 0 (T x) +
      (1 / 2 : ℂ) * (P (T x) (T x) - fderiv ℂ Act 0 (T (K x))) +
      (1 / 2 : ℂ) * (fderiv ℂ (fderiv ℂ Act) 0 (T (χ x)) (T (χ x)) -
        P (T (χ x)) (T (χ x))) := by
    rw [hV x]; ring
  have h12 : ∀ z : ℂ, ((1 / 2 : ℂ) * z).re = 1 / 2 * z.re := fun z ↦ by
    simp [Complex.mul_re]
  have hre := congrArg Complex.re hid
  simp only [Complex.add_re, h12] at hre
  have hVre : -‖V x‖ ≤ (V x).re := by
    linarith [neg_abs_le (V x).re, Complex.abs_re_le_norm (V x)]
  linarith [hJ x hx, hland x hx, hcoer x hx]

end LatticeGauge

/-- info:
'LatticeGauge.re_apply_zero_le_re_apply_of_coercive'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.re_apply_zero_le_re_apply_of_coercive
