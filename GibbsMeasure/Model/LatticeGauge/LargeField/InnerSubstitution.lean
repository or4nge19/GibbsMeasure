/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# The quadratic response of a tower potential

YM3_main.tex (upstream `5d883a6`), §"Tower cores and substitution" (L39630–39765), the input
(eq:tower-quadratic-response) of Proposition prop:inner-substitution (L40417–40565, used in
eq:inner-linearization-error, L40503–40508): "Cauchy's estimate on the line `zB` also gives
`N_b(𝓗(B) - 𝖧B) ≤ 2B^♯ r_B⁻¹ (sup|B|)²`, `sup|B| ≤ r_B/2`" (L39758–39763), `𝖧 = D𝓗(0)`.

* `norm_apply_sub_fderiv_apply_le`: **reduction of (eq:tower-quadratic-response)** to the
  holomorphy of `𝓗` on the row ball `sup|B| < r_B` with `𝓗(0) = 0` (Lemma I-82-15) and the
  bound `N_b(𝓗(B)) ≤ B^♯ sup|B|` there ((I-93-61) at `B₂ = 0`), for a seminorm `N_b = ‖T ·‖`, `T`
  continuous linear (the maximum of the weighted potential, first difference and
  `D_{U₀}ᵀ D_{U₀}` of (I-93-47) is of this form): `N_b(𝓗(B) - 𝖧B) ≤ 2B^♯ r_B⁻¹ (sup|B|)²` on the
  whole ball `sup|B| < r_B` (the source states it on `sup|B| ≤ r_B/2`). Proof as printed:
  `‖T𝖧‖ ≤ B^♯` (the derivative of `T ∘ 𝓗` at `0`, `HasFDerivAt.le_of_lip'`), so
  `B ↦ T(𝓗(B) - 𝖧B)` maps the ball into `‖·‖ ≤ 2B^♯ r_B`, vanishes to second order at `0`, and
  the Schwarz lemma (`Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO`) gives the bound.

* `norm_apply_sub_apply_le_of_fderiv_single_le`: **reduction of (I-93-61) and
  (eq:tower-distant-data)** (L39745–39757) to the derivative bound (I-93-47): integrating the
  derivative along the segment and summing the row bounds gives
  `N_b(𝓗(B₁) - 𝓗(B₂)) ≤ (∑_{c ∉ Near} w_c) sup|B₁ - B₂|` for data agreeing on the rows `Near`.

The instances at the carrier's canonical potential `𝓗_{𝐁♭, V₀}` (`backgroundCoordinates`) need
Lemma I-82-15's holomorphy and (I-93-47), and the exponential summation bound of the tower for
`B^♯`, `B^♭`; owed (lgt Divergences YM3-CRITICAL-BACKGROUND).
-/

@[expose] public section

open Metric Filter Topology

namespace LatticeGauge.LargeField

/-- **Reduction of (eq:tower-quadratic-response)** (L39758–39763): if `𝓗` is holomorphic on the
ball `‖B‖ < r`, `𝓗(0) = 0` and `‖T 𝓗(B)‖ ≤ B♯ ‖B‖` there (`T` continuous linear, `B♯ ≥ 0`), then
`‖T (𝓗(B) - 𝖧B)‖ ≤ 2 B♯ r⁻¹ ‖B‖²` on the ball, `𝖧 = D𝓗(0)`. -/
theorem norm_apply_sub_fderiv_apply_le {E F G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G]
    [NormedSpace ℂ G] {H : E → F} (T : F →L[ℂ] G) {r Bs : ℝ}
    (hd : DifferentiableOn ℂ H (ball 0 r)) (h0 : H 0 = 0) (hBs : 0 ≤ Bs)
    (hB : ∀ x ∈ ball (0 : E) r, ‖T (H x)‖ ≤ Bs * ‖x‖) {x : E} (hx : x ∈ ball (0 : E) r) :
    ‖T (H x - fderiv ℂ H 0 x)‖ ≤ 2 * Bs / r * ‖x‖ ^ 2 := by
  have hr : 0 < r := nonempty_ball.mp ⟨x, hx⟩
  have hD : HasFDerivAt H (fderiv ℂ H 0) 0 :=
    (hd.differentiableAt (ball_mem_nhds 0 hr)).hasFDerivAt
  have hTD : ‖T.comp (fderiv ℂ H 0)‖ ≤ Bs := by
    refine (T.hasFDerivAt.comp 0 hD).le_of_lip' hBs ?_
    filter_upwards [ball_mem_nhds (0 : E) hr] with y hy
    rw [Function.comp_apply, Function.comp_apply, h0, map_zero, sub_zero, sub_zero]
    exact hB y hy
  set g : E → G := fun y ↦ T (H y - fderiv ℂ H 0 y) with hg
  have hg0 : g 0 = 0 := by simp [hg, h0]
  have hgd : DifferentiableOn ℂ g (ball 0 r) :=
    T.differentiable.comp_differentiableOn (hd.sub (fderiv ℂ H 0).differentiable.differentiableOn)
  have hgD : HasFDerivAt g (0 : E →L[ℂ] G) 0 := by
    have h1 := T.hasFDerivAt.comp 0 (hD.sub (fderiv ℂ H 0).hasFDerivAt)
    rw [sub_self, ContinuousLinearMap.comp_zero] at h1
    exact h1
  have ho : (g · - g 0) =o[𝓝 0] fun w ↦ ‖w - 0‖ ^ 1 := by
    have h := hgD.isLittleO
    simp only [hg0, sub_zero, zero_apply] at h ⊢
    simpa only [pow_one] using h.norm_right
  have hmaps : Set.MapsTo g (ball 0 r) (closedBall (g 0) (2 * Bs * r)) := by
    intro y hy
    rw [mem_closedBall, hg0, dist_zero_right]
    have hy' : ‖y‖ < r := mem_ball_zero_iff.1 hy
    have h1 : ‖T (fderiv ℂ H 0 y)‖ ≤ Bs * ‖y‖ :=
      ((T.comp (fderiv ℂ H 0)).le_opNorm y).trans (mul_le_mul_of_nonneg_right hTD (norm_nonneg y))
    calc ‖T (H y - fderiv ℂ H 0 y)‖ = ‖T (H y) - T (fderiv ℂ H 0 y)‖ := by rw [map_sub]
      _ ≤ ‖T (H y)‖ + ‖T (fderiv ℂ H 0 y)‖ := norm_sub_le _ _
      _ ≤ Bs * ‖y‖ + Bs * ‖y‖ := add_le_add (hB y hy) h1
      _ ≤ 2 * Bs * r := by nlinarith [norm_nonneg y]
  have h := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO hgd hmaps ho hx
  rw [hg0, dist_zero_right, dist_zero_right] at h
  calc ‖g x‖ ≤ 2 * Bs * r * (‖x‖ / r) ^ (1 + 1) := h
    _ = 2 * Bs / r * ‖x‖ ^ 2 := by
        rw [div_pow]
        field_simp

/-- **Reduction of (I-93-61) and (eq:tower-distant-data) to (I-93-47)** (L39745–39757: "These
inequalities follow by integrating the derivative along the segment between the two data and
summing (I-93-47)"): for a map `𝓗` of row fields `B : R → F` (sup norm), complex differentiable
on a convex set `S`, a seminorm `N_b = ‖T ·‖` (`T` continuous linear) and row weights `w ≥ 0`
with `N_b(D𝓗(B) e_c) ≤ w_c |e|` on `S` (the derivative bound (I-93-47),
`w_c = B₅ e^{-δ d(y, y_c)}`), two data of `S` agreeing on the rows of `Near` satisfy
`N_b(𝓗(B₁) - 𝓗(B₂)) ≤ (∑_{c ∉ Near} w_c) sup|B₁ - B₂|`. With `Near = ∅` this is (I-93-61) for
`B^♯ ≥ ∑_c w_c`; with `Near` the rows within distance `D` of `y` it is (eq:tower-distant-data)
for `B^♭ e^{-δD/2} ≥ ∑_{d(y, y_c) > D} w_c` (the exponential summation bound of the tower, owed
with I-82-15). -/
theorem norm_apply_sub_apply_le_of_fderiv_single_le {R F G G' : Type*} [Fintype R]
    [DecidableEq R] [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G]
    [NormedSpace ℂ G] [NormedAddCommGroup G'] [NormedSpace ℂ G'] (T : G →L[ℂ] G')
    {H : (R → F) → G} {S : Set (R → F)} (hS : Convex ℝ S)
    (hd : ∀ B ∈ S, DifferentiableAt ℂ H B) {w : R → ℝ} (hw0 : ∀ c, 0 ≤ w c)
    (hw : ∀ B ∈ S, ∀ c (e : F), ‖T (fderiv ℂ H B (Pi.single c e))‖ ≤ w c * ‖e‖)
    {B₁ B₂ : R → F} (h₁ : B₁ ∈ S) (h₂ : B₂ ∈ S) (Near : Finset R)
    (hnear : ∀ c ∈ Near, B₁ c = B₂ c) :
    ‖T (H B₁ - H B₂)‖ ≤ (∑ c ∈ Finset.univ \ Near, w c) * ‖B₁ - B₂‖ := by
  set Δ := B₁ - B₂ with hΔdef
  have hΔ : ∀ c ∈ Near, Δ c = 0 := fun c hc ↦ by rw [hΔdef, Pi.sub_apply, hnear c hc, sub_self]
  have key : ∀ B ∈ S, ‖T (fderiv ℂ H B Δ)‖ ≤ (∑ c ∈ Finset.univ \ Near, w c) * ‖Δ‖ := by
    intro B hB
    have hsum : Δ = ∑ c, Pi.single c (Δ c) := (Finset.univ_sum_single Δ).symm
    rw [hsum, map_sum, map_sum, ← hsum, Finset.sum_mul]
    refine (norm_sum_le _ _).trans ?_
    rw [← Finset.sum_sdiff (Finset.subset_univ Near)]
    have h0 : ∑ c ∈ Near, ‖T (fderiv ℂ H B (Pi.single c (Δ c)))‖ = 0 :=
      Finset.sum_eq_zero fun c hc ↦ by rw [hΔ c hc, Pi.single_zero, map_zero, map_zero, norm_zero]
    rw [h0, add_zero]
    exact Finset.sum_le_sum fun c _ ↦ (hw B hB c (Δ c)).trans
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm Δ c) (hw0 c))
  set f : ℝ → G' := fun t ↦ T (H (B₂ + t • Δ)) with hf
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, B₂ + t • Δ ∈ S := fun t ht ↦
    hS.add_smul_sub_mem h₂ h₁ ht
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt f (T (fderiv ℂ H (B₂ + t • Δ) Δ)) (Set.Icc 0 1) t := by
    intro t ht
    have hH := ((hd _ (hmem t ht)).hasFDerivAt).restrictScalars ℝ
    have hl : HasDerivAt (fun s : ℝ ↦ B₂ + s • Δ) Δ t := by
      simpa using ((hasDerivAt_id t).smul_const Δ).const_add B₂
    exact ((T.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
      (hH.comp_hasDerivAt t hl)).hasDerivWithinAt
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hderiv
    (fun t ht ↦ key _ (hmem t (Set.Ico_subset_Icc_self ht))) 1 (Set.right_mem_Icc.2 zero_le_one)
  have e₁ : f 1 - f 0 = T (H B₁ - H B₂) := by
    rw [hf, map_sub]
    simp [hΔdef]
  rw [← e₁]
  simpa using hmvt

end LatticeGauge.LargeField
