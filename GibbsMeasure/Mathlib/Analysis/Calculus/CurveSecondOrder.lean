/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Tactic.Module

/-!
# Second-order coefficients of a function along a curve

Let `f : E → F` (`𝕜 = ℝ` or `ℂ`) be differentiable near `0` with `f′` differentiable at `0`, and
let `γ` be a real curve with `γ(t) = t B + t² C + O(t³)` as `t → 0⁺` and `f (γ t) = f (t A)` for
all small `t > 0`. Then the first two Taylor coefficients of the two sides agree
(`fderiv_apply_eq_and_fderiv_fderiv_apply_add_two_smul_eq_of_eventually_eq`):

  `f′(0) B = f′(0) A`, `f″(0) B B + 2 f′(0) C = f″(0) A A`.

The proof compares the second-order Taylor polynomials of `f` at `γ t` and at `t A`
(`exists_norm_sub_taylor_two_le_mul_sq`: the remainder is `o(‖x‖²)`, from the symmetry of `f″(0)`,
`second_derivative_symmetric_of_eventually`, and the mean value inequality on a convex set) and uses
that the coefficients of `t a + t² b = o(t²)` vanish
(`eq_zero_and_eq_zero_of_eventually_norm_smul_add_le`).

## Searches

`git grep` of the patterns `eq_zero_and_eq_zero_of` and `exists_norm_sub[^ ]*taylor` in Mathlib
`d13f23b7` returned no declaration.
-/

@[expose] public section

open Filter Set Topology

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **The coefficients of `t a + t² b = o(t²)` vanish**: if for every `ε > 0`,
`‖t a + t² b‖ ≤ ε t² + M t³` for all small `t > 0`, then `a = 0` and `b = 0`. -/
theorem eq_zero_and_eq_zero_of_eventually_norm_smul_add_le {a b : F} {M : ℝ}
    (h : ∀ ε > 0, ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      ‖(t : 𝕜) • a + (t : 𝕜) ^ 2 • b‖ ≤ ε * t ^ 2 + M * t ^ 3) :
    a = 0 ∧ b = 0 := by
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hn (t : ℝ) (ht : 0 < t) (x : F) (k : ℕ) : ‖(t : 𝕜) ^ k • x‖ = t ^ k * ‖x‖ := by
    rw [norm_smul, norm_pow, RCLike.norm_ofReal, abs_of_pos ht]
  have ha : a = 0 := by
    have hle : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ‖a‖ ≤ t * (1 + ‖b‖) + M * t ^ 2 := by
      filter_upwards [h 1 one_pos, hpos] with t ht htp
      have e1 : ‖(t : 𝕜) • a‖ = t * ‖a‖ := by
        rw [norm_smul, RCLike.norm_ofReal, abs_of_pos htp]
      have h1 := norm_sub_le ((t : 𝕜) • a + (t : 𝕜) ^ 2 • b) ((t : 𝕜) ^ 2 • b)
      rw [add_sub_cancel_right, e1, hn t htp b 2] at h1
      have h2 : t * ‖a‖ ≤ t * (t * (1 + ‖b‖) + M * t ^ 2) := by
        calc t * ‖a‖ ≤ 1 * t ^ 2 + M * t ^ 3 + t ^ 2 * ‖b‖ := by linarith
          _ = t * (t * (1 + ‖b‖) + M * t ^ 2) := by ring
      exact le_of_mul_le_mul_left h2 htp
    have hT : Tendsto (fun t : ℝ ↦ t * (1 + ‖b‖) + M * t ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ ↦ t * (1 + ‖b‖) + M * t ^ 2) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    exact norm_le_zero_iff.1 (ge_of_tendsto hT hle)
  subst ha
  refine ⟨rfl, norm_le_zero_iff.1 ?_⟩
  by_contra hb
  have hb0 : 0 < ‖b‖ := lt_of_not_ge hb
  have hle : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ‖b‖ ≤ ‖b‖ / 2 + M * t := by
    filter_upwards [h (‖b‖ / 2) (half_pos hb0), hpos] with t ht htp
    rw [smul_zero, zero_add, hn t htp b 2] at ht
    have h2 : t ^ 2 * ‖b‖ ≤ t ^ 2 * (‖b‖ / 2 + M * t) := by
      calc t ^ 2 * ‖b‖ ≤ ‖b‖ / 2 * t ^ 2 + M * t ^ 3 := ht
        _ = t ^ 2 * (‖b‖ / 2 + M * t) := by ring
    exact le_of_mul_le_mul_left h2 (by positivity)
  have hT : Tendsto (fun t : ℝ ↦ ‖b‖ / 2 + M * t) (𝓝[>] 0) (𝓝 (‖b‖ / 2)) := by
    have hc : Continuous (fun t : ℝ ↦ ‖b‖ / 2 + M * t) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have := ge_of_tendsto hT hle
  linarith

/-- **Taylor's theorem to second order with a little-o remainder**: if `f` is differentiable near
`0` and `f′` is differentiable at `0`, then for every `ε > 0` there is `δ > 0` with
`‖f x - f 0 - f′(0) x - ½ f″(0) x x‖ ≤ ε ‖x‖²` for `‖x‖ < δ`. -/
theorem exists_norm_sub_taylor_two_le_mul_sq {f : E → F}
    (hf : ∀ᶠ y in 𝓝 (0 : E), DifferentiableAt 𝕜 f y)
    (hf' : DifferentiableAt 𝕜 (fderiv 𝕜 f) 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x : E, ‖x‖ < δ →
      ‖f x - f 0 - fderiv 𝕜 f 0 x - (2 : 𝕜)⁻¹ • fderiv 𝕜 (fderiv 𝕜 f) 0 x x‖ ≤ ε * ‖x‖ ^ 2 := by
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  have hsymm : ∀ v w : E,
      fderiv 𝕜 (fderiv 𝕜 f) 0 v w = fderiv 𝕜 (fderiv 𝕜 f) 0 w v := fun v w ↦
    second_derivative_symmetric_of_eventually (hf.mono fun y hy ↦ hy.hasFDerivAt)
      hf'.hasFDerivAt v w
  have hlo := (hasFDerivAt_iff_isLittleO_nhds_zero.1 hf'.hasFDerivAt).def hε
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hf.and hlo)
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  have hsc : Convex ℝ (Metric.ball (0 : E) δ ∩ Metric.closedBall (0 : E) ‖x‖) :=
    (convex_ball _ _).inter (convex_closedBall _ _)
  have h0s : (0 : E) ∈ Metric.ball (0 : E) δ ∩ Metric.closedBall (0 : E) ‖x‖ :=
    ⟨Metric.mem_ball_self hδ, Metric.mem_closedBall_self (norm_nonneg _)⟩
  have hxs : x ∈ Metric.ball (0 : E) δ ∩ Metric.closedBall (0 : E) ‖x‖ := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right]
      exact hx
    · exact Metric.mem_closedBall.2 (le_of_eq (dist_zero_right x))
  have hderiv : ∀ y ∈ Metric.ball (0 : E) δ ∩ Metric.closedBall (0 : E) ‖x‖,
      HasFDerivWithinAt (fun y ↦ f y - fderiv 𝕜 f 0 y -
          (2 : 𝕜)⁻¹ • fderiv 𝕜 (fderiv 𝕜 f) 0 y y)
        (fderiv 𝕜 f y - fderiv 𝕜 f 0 - fderiv 𝕜 (fderiv 𝕜 f) 0 y)
        (Metric.ball (0 : E) δ ∩ Metric.closedBall (0 : E) ‖x‖) y := by
    intro y hy
    have hq := (fderiv 𝕜 (fderiv 𝕜 f) 0).hasFDerivAt.clm_apply (hasFDerivAt_id (𝕜 := 𝕜) y)
    have h := ((hball y hy.1).1.hasFDerivAt.sub (fderiv 𝕜 f 0).hasFDerivAt).sub
      (hq.const_smul (2 : 𝕜)⁻¹)
    refine (h.congr_fderiv ?_).hasFDerivWithinAt
    ext v
    simp only [_root_.sub_apply, _root_.smul_apply, _root_.add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.flip_apply, id_eq, hsymm v y]
    module
  have hbound : ∀ y ∈ Metric.ball (0 : E) δ ∩ Metric.closedBall (0 : E) ‖x‖,
      ‖fderiv 𝕜 f y - fderiv 𝕜 f 0 - fderiv 𝕜 (fderiv 𝕜 f) 0 y‖ ≤ ε * ‖x‖ := fun y hy ↦ by
    have h1 := (hball y hy.1).2
    rw [zero_add] at h1
    have h2 : ‖y‖ ≤ ‖x‖ := by
      have := hy.2
      rwa [Metric.mem_closedBall, dist_zero_right] at this
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hε.le)
  have hmv : ‖(f x - fderiv 𝕜 f 0 x - (2 : 𝕜)⁻¹ • fderiv 𝕜 (fderiv 𝕜 f) 0 x x) -
      (f 0 - fderiv 𝕜 f 0 0 - (2 : 𝕜)⁻¹ • fderiv 𝕜 (fderiv 𝕜 f) 0 0 0)‖ ≤
        ε * ‖x‖ * ‖x - 0‖ :=
    Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hderiv hbound hsc h0s hxs
  have hg0 : f 0 - fderiv 𝕜 f 0 0 - (2 : 𝕜)⁻¹ • fderiv 𝕜 (fderiv 𝕜 f) 0 0 0 = f 0 := by
    simp
  rw [hg0, sub_zero] at hmv
  have he : f x - f 0 - fderiv 𝕜 f 0 x - (2 : 𝕜)⁻¹ • fderiv 𝕜 (fderiv 𝕜 f) 0 x x =
      f x - fderiv 𝕜 f 0 x - (2 : 𝕜)⁻¹ • fderiv 𝕜 (fderiv 𝕜 f) 0 x x - f 0 := by abel
  rw [he]
  calc _ ≤ ε * ‖x‖ * ‖x‖ := hmv
    _ = ε * ‖x‖ ^ 2 := by ring

/-- **The two second-order Taylor polynomials, compared**: with `p = s B + s² C`, the difference of
`y - y₀ - f₁ x - ½ f₂ x x` at `x = s A` and at `x = p + ρ` is
`s (f₁ B - f₁ A) + s² (f₁ C + ½ (f₂ B B - f₂ A A))` plus the terms in `ρ` and in `s³`. -/
theorem smul_add_sq_smul_eq_taylor_sub_taylor (f₁ : E →L[𝕜] F) (f₂ : E →L[𝕜] E →L[𝕜] F)
    (y y₀ : F) (A B C ρ : E) (s : 𝕜) :
    s • (f₁ B - f₁ A) + s ^ 2 • (f₁ C + (2 : 𝕜)⁻¹ • (f₂ B B - f₂ A A)) =
      (y - y₀ - f₁ (s • A) - (2 : 𝕜)⁻¹ • f₂ (s • A) (s • A)) -
        (y - y₀ - f₁ (s • B + s ^ 2 • C + ρ) -
          (2 : 𝕜)⁻¹ • f₂ (s • B + s ^ 2 • C + ρ) (s • B + s ^ 2 • C + ρ)) -
        (f₁ ρ + (2 : 𝕜)⁻¹ • (f₂ ρ (s • B + s ^ 2 • C + ρ) + f₂ (s • B + s ^ 2 • C) ρ) +
          (2 : 𝕜)⁻¹ • (s ^ 3 • (f₂ B C + f₂ C B + s • f₂ C C))) := by
  simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply]
  module

/-- **The terms in `ρ` and in `t³`** of `smul_add_sq_smul_eq_taylor_sub_taylor` are `O(t³)` when
`‖ρ‖ ≤ K t³`, `0 < t ≤ 1`. -/
theorem norm_taylor_cross_le (f₁ : E →L[𝕜] F) (f₂ : E →L[𝕜] E →L[𝕜] F) {B C ρ : E} {t K : ℝ}
    (htp : 0 < t) (ht1 : t ≤ 1) (hK : 0 ≤ K) (hρn : ‖ρ‖ ≤ K * t ^ 3) :
    ‖f₁ ρ + (2 : 𝕜)⁻¹ • (f₂ ρ ((t : 𝕜) • B + (t : 𝕜) ^ 2 • C + ρ) +
        f₂ ((t : 𝕜) • B + (t : 𝕜) ^ 2 • C) ρ) +
      (2 : 𝕜)⁻¹ • ((t : 𝕜) ^ 3 • (f₂ B C + f₂ C B + (t : 𝕜) • f₂ C C))‖ ≤
        (‖f₁‖ * K + ‖f₂‖ * K * (‖B‖ + ‖C‖ + K) + (‖f₂‖ * ‖B‖ * ‖C‖ + ‖f₂‖ * ‖C‖ ^ 2)) *
          t ^ 3 := by
  have hc0 : 0 ≤ ‖B‖ + ‖C‖ + K := by linarith [norm_nonneg B, norm_nonneg C]
  have ht2 : t ^ 2 ≤ t := pow_le_of_le_one htp.le ht1 two_ne_zero
  have ht3 : t ^ 3 ≤ t := pow_le_of_le_one htp.le ht1 (by norm_num)
  have ht4 : t ^ 4 ≤ t ^ 3 := pow_le_pow_of_le_one htp.le ht1 (by norm_num)
  have hpn : ‖(t : 𝕜) • B + (t : 𝕜) ^ 2 • C‖ ≤ (‖B‖ + ‖C‖ + K) * t := by
    have h1 := norm_add_le ((t : 𝕜) • B) ((t : 𝕜) ^ 2 • C)
    rw [norm_smul, norm_smul, norm_pow, RCLike.norm_ofReal, abs_of_pos htp] at h1
    have h2 : t ^ 2 * ‖C‖ ≤ t * ‖C‖ := mul_le_mul_of_nonneg_right ht2 (norm_nonneg C)
    have h3 : 0 ≤ K * t := mul_nonneg hK htp.le
    linarith
  have hρn' : ‖ρ‖ ≤ K * t := hρn.trans (mul_le_mul_of_nonneg_left ht3 hK)
  have hγn : ‖(t : 𝕜) • B + (t : 𝕜) ^ 2 • C + ρ‖ ≤ (‖B‖ + ‖C‖ + K) * t := by
    have h1 := norm_add_le ((t : 𝕜) • B + (t : 𝕜) ^ 2 • C) ρ
    have h2 := norm_add_le ((t : 𝕜) • B) ((t : 𝕜) ^ 2 • C)
    rw [norm_smul, norm_smul, norm_pow, RCLike.norm_ofReal, abs_of_pos htp] at h2
    have h3 : t ^ 2 * ‖C‖ ≤ t * ‖C‖ := mul_le_mul_of_nonneg_right ht2 (norm_nonneg C)
    linarith
  have hKt : 0 ≤ K * t ^ 3 := mul_nonneg hK (by positivity)
  have hf₂K : 0 ≤ ‖f₂‖ * K * (‖B‖ + ‖C‖ + K) :=
    mul_nonneg (mul_nonneg f₂.opNorm_nonneg hK) hc0
  have hE1 : ‖f₁ ρ‖ ≤ ‖f₁‖ * K * t ^ 3 := by
    calc ‖f₁ ρ‖ ≤ ‖f₁‖ * ‖ρ‖ := f₁.le_opNorm ρ
      _ ≤ ‖f₁‖ * (K * t ^ 3) := mul_le_mul_of_nonneg_left hρn f₁.opNorm_nonneg
      _ = ‖f₁‖ * K * t ^ 3 := by ring
  have hE2 : ‖f₂ ρ ((t : 𝕜) • B + (t : 𝕜) ^ 2 • C + ρ)‖ ≤
      ‖f₂‖ * K * (‖B‖ + ‖C‖ + K) * t ^ 3 := by
    calc _ ≤ ‖f₂‖ * ‖ρ‖ * ‖(t : 𝕜) • B + (t : 𝕜) ^ 2 • C + ρ‖ := f₂.le_opNorm₂ _ _
      _ ≤ ‖f₂‖ * (K * t ^ 3) * ((‖B‖ + ‖C‖ + K) * t) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hρn f₂.opNorm_nonneg) hγn (norm_nonneg _)
          (mul_nonneg f₂.opNorm_nonneg hKt)
      _ = ‖f₂‖ * K * (‖B‖ + ‖C‖ + K) * t ^ 4 := by ring
      _ ≤ ‖f₂‖ * K * (‖B‖ + ‖C‖ + K) * t ^ 3 := mul_le_mul_of_nonneg_left ht4 hf₂K
  have hE3 : ‖f₂ ((t : 𝕜) • B + (t : 𝕜) ^ 2 • C) ρ‖ ≤ ‖f₂‖ * K * (‖B‖ + ‖C‖ + K) * t ^ 3 := by
    calc _ ≤ ‖f₂‖ * ‖(t : 𝕜) • B + (t : 𝕜) ^ 2 • C‖ * ‖ρ‖ := f₂.le_opNorm₂ _ _
      _ ≤ ‖f₂‖ * ((‖B‖ + ‖C‖ + K) * t) * (K * t ^ 3) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpn f₂.opNorm_nonneg) hρn (norm_nonneg _)
          (mul_nonneg f₂.opNorm_nonneg (mul_nonneg hc0 htp.le))
      _ = ‖f₂‖ * K * (‖B‖ + ‖C‖ + K) * t ^ 4 := by ring
      _ ≤ ‖f₂‖ * K * (‖B‖ + ‖C‖ + K) * t ^ 3 := mul_le_mul_of_nonneg_left ht4 hf₂K
  have hE4 : ‖f₂ B C + f₂ C B + (t : 𝕜) • f₂ C C‖ ≤
      2 * (‖f₂‖ * ‖B‖ * ‖C‖) + ‖f₂‖ * ‖C‖ ^ 2 := by
    have h1 := f₂.le_opNorm₂ B C
    have h2 := f₂.le_opNorm₂ C B
    have h3 := f₂.le_opNorm₂ C C
    have h4 : ‖(t : 𝕜) • f₂ C C‖ ≤ ‖f₂‖ * ‖C‖ ^ 2 := by
      rw [norm_smul, RCLike.norm_ofReal, abs_of_pos htp]
      calc t * ‖f₂ C C‖ ≤ 1 * (‖f₂‖ * ‖C‖ * ‖C‖) :=
            mul_le_mul ht1 h3 (norm_nonneg _) zero_le_one
        _ = ‖f₂‖ * ‖C‖ ^ 2 := by ring
    have h5 := norm_add_le (f₂ B C + f₂ C B) ((t : 𝕜) • f₂ C C)
    have h6 := norm_add_le (f₂ B C) (f₂ C B)
    have h7 : ‖f₂‖ * ‖C‖ * ‖B‖ = ‖f₂‖ * ‖B‖ * ‖C‖ := by ring
    linarith
  have h2n : ‖(2 : 𝕜)⁻¹‖ = 2⁻¹ := by rw [norm_inv, RCLike.norm_two]
  have hY : ‖(2 : 𝕜)⁻¹ • (f₂ ρ ((t : 𝕜) • B + (t : 𝕜) ^ 2 • C + ρ) +
      f₂ ((t : 𝕜) • B + (t : 𝕜) ^ 2 • C) ρ)‖ ≤ ‖f₂‖ * K * (‖B‖ + ‖C‖ + K) * t ^ 3 := by
    rw [norm_smul, h2n]
    have := norm_add_le (f₂ ρ ((t : 𝕜) • B + (t : 𝕜) ^ 2 • C + ρ))
      (f₂ ((t : 𝕜) • B + (t : 𝕜) ^ 2 • C) ρ)
    linarith
  have hZ : ‖(2 : 𝕜)⁻¹ • ((t : 𝕜) ^ 3 • (f₂ B C + f₂ C B + (t : 𝕜) • f₂ C C))‖ ≤
      (‖f₂‖ * ‖B‖ * ‖C‖ + ‖f₂‖ * ‖C‖ ^ 2) * t ^ 3 := by
    rw [norm_smul, h2n, norm_smul, norm_pow, RCLike.norm_ofReal, abs_of_pos htp]
    have h0 : 0 ≤ ‖f₂‖ * ‖C‖ ^ 2 * t ^ 3 :=
      mul_nonneg (mul_nonneg f₂.opNorm_nonneg (pow_nonneg (norm_nonneg _) 2))
        (pow_nonneg htp.le 3)
    have h5 := mul_le_mul_of_nonneg_left hE4 (pow_nonneg htp.le 3)
    linarith
  have h1 := norm_add_le (f₁ ρ + (2 : 𝕜)⁻¹ • (f₂ ρ ((t : 𝕜) • B + (t : 𝕜) ^ 2 • C + ρ) +
      f₂ ((t : 𝕜) • B + (t : 𝕜) ^ 2 • C) ρ))
    ((2 : 𝕜)⁻¹ • ((t : 𝕜) ^ 3 • (f₂ B C + f₂ C B + (t : 𝕜) • f₂ C C)))
  have h2 := norm_add_le (f₁ ρ) ((2 : 𝕜)⁻¹ • (f₂ ρ ((t : 𝕜) • B + (t : 𝕜) ^ 2 • C + ρ) +
      f₂ ((t : 𝕜) • B + (t : 𝕜) ^ 2 • C) ρ))
  linarith

/-- **The first two Taylor coefficients along a curve**: if `f` is differentiable near `0`, `f′`
is differentiable at `0`, `‖γ t - (t B + t² C)‖ ≤ K t³` and `f (γ t) = f (t A)` for all small
`t > 0`, then `f′(0) B = f′(0) A` and `f″(0) B B + 2 f′(0) C = f″(0) A A`. -/
theorem fderiv_apply_eq_and_fderiv_fderiv_apply_add_two_smul_eq_of_eventually_eq {f : E → F}
    (hf : ∀ᶠ y in 𝓝 (0 : E), DifferentiableAt 𝕜 f y)
    (hf' : DifferentiableAt 𝕜 (fderiv 𝕜 f) 0) {γ : ℝ → E} {A B C : E} {K : ℝ}
    (hγ : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ‖γ t - ((t : 𝕜) • B + (t : 𝕜) ^ 2 • C)‖ ≤ K * t ^ 3)
    (he : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), f (γ t) = f ((t : 𝕜) • A)) :
    fderiv 𝕜 f 0 B = fderiv 𝕜 f 0 A ∧
      fderiv 𝕜 (fderiv 𝕜 f) 0 B B + (2 : 𝕜) • fderiv 𝕜 f 0 C =
        fderiv 𝕜 (fderiv 𝕜 f) 0 A A := by
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hK : 0 ≤ K := by
    obtain ⟨t, ht, htp⟩ := (hγ.and hpos).exists
    by_contra hneg
    have h3 : K * t ^ 3 < 0 := mul_neg_of_neg_of_pos (lt_of_not_ge hneg) (by positivity)
    linarith [norm_nonneg (γ t - ((t : 𝕜) • B + (t : 𝕜) ^ 2 • C))]
  have hd : 0 < ‖B‖ + ‖C‖ + K + ‖A‖ + 1 := by linarith [norm_nonneg A, norm_nonneg B, norm_nonneg C]
  have key : ∀ ε > 0, ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      ‖(t : 𝕜) • (fderiv 𝕜 f 0 B - fderiv 𝕜 f 0 A) + (t : 𝕜) ^ 2 • (fderiv 𝕜 f 0 C +
        (2 : 𝕜)⁻¹ • (fderiv 𝕜 (fderiv 𝕜 f) 0 B B - fderiv 𝕜 (fderiv 𝕜 f) 0 A A))‖ ≤
        ε * t ^ 2 + (‖fderiv 𝕜 f 0‖ * K + ‖fderiv 𝕜 (fderiv 𝕜 f) 0‖ * K * (‖B‖ + ‖C‖ + K) +
          (‖fderiv 𝕜 (fderiv 𝕜 f) 0‖ * ‖B‖ * ‖C‖ + ‖fderiv 𝕜 (fderiv 𝕜 f) 0‖ * ‖C‖ ^ 2)) *
            t ^ 3 := by
    intro ε hε
    set S := ‖A‖ ^ 2 + (‖B‖ + ‖C‖ + K) ^ 2 with hS
    have hS0 : 0 ≤ S := by positivity
    have hε' : 0 < ε / (S + 1) := div_pos hε (by linarith)
    have hεS : ε / (S + 1) * S ≤ ε := by
      calc _ ≤ ε / (S + 1) * (S + 1) := mul_le_mul_of_nonneg_left (by linarith) hε'.le
        _ = ε := div_mul_cancel₀ ε (by linarith)
    obtain ⟨r, hr, hT⟩ := exists_norm_sub_taylor_two_le_mul_sq hf hf' hε'
    have hm0 : 0 < min 1 (r / (‖B‖ + ‖C‖ + K + ‖A‖ + 1)) := lt_min one_pos (div_pos hr hd)
    have hsmall : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t < min 1 (r / (‖B‖ + ‖C‖ + K + ‖A‖ + 1)) :=
      (eventually_lt_nhds hm0).filter_mono nhdsWithin_le_nhds
    filter_upwards [hγ, he, hpos, hsmall] with t hγt het htp htm
    have ht1 : t ≤ 1 := (htm.trans_le (min_le_left _ _)).le
    have htr : t * (‖B‖ + ‖C‖ + K + ‖A‖ + 1) < r :=
      (lt_div_iff₀ hd).1 (htm.trans_le (min_le_right _ _))
    obtain ⟨ρ, hγρ, hρn⟩ : ∃ ρ : E, γ t = (t : 𝕜) • B + (t : 𝕜) ^ 2 • C + ρ ∧ ‖ρ‖ ≤ K * t ^ 3 :=
      ⟨γ t - ((t : 𝕜) • B + (t : 𝕜) ^ 2 • C), by abel, hγt⟩
    rw [hγρ] at het
    have hγn : ‖(t : 𝕜) • B + (t : 𝕜) ^ 2 • C + ρ‖ ≤ (‖B‖ + ‖C‖ + K) * t := by
      have ht2 : t ^ 2 ≤ t := pow_le_of_le_one htp.le ht1 two_ne_zero
      have ht3 : t ^ 3 ≤ t := pow_le_of_le_one htp.le ht1 (by norm_num)
      have h1 := norm_add_le ((t : 𝕜) • B + (t : 𝕜) ^ 2 • C) ρ
      have h2 := norm_add_le ((t : 𝕜) • B) ((t : 𝕜) ^ 2 • C)
      rw [norm_smul, norm_smul, norm_pow, RCLike.norm_ofReal, abs_of_pos htp] at h2
      have h3 : t ^ 2 * ‖C‖ ≤ t * ‖C‖ := mul_le_mul_of_nonneg_right ht2 (norm_nonneg C)
      have h4 : K * t ^ 3 ≤ K * t := mul_le_mul_of_nonneg_left ht3 hK
      linarith
    have hAn : ‖(t : 𝕜) • A‖ = t * ‖A‖ := by rw [norm_smul, RCLike.norm_ofReal, abs_of_pos htp]
    have hγr : ‖(t : 𝕜) • B + (t : 𝕜) ^ 2 • C + ρ‖ < r := by
      have : (‖B‖ + ‖C‖ + K) * t ≤ t * (‖B‖ + ‖C‖ + K + ‖A‖ + 1) := by
        nlinarith [norm_nonneg A]
      linarith
    have hAr : ‖(t : 𝕜) • A‖ < r := by
      rw [hAn]
      have : t * ‖A‖ ≤ t * (‖B‖ + ‖C‖ + K + ‖A‖ + 1) := by
        have : 0 ≤ ‖B‖ + ‖C‖ + K + 1 := by linarith [norm_nonneg B, norm_nonneg C]
        nlinarith
      linarith
    have hTA := hT _ hAr
    have hTγ := hT _ hγr
    rw [hAn] at hTA
    rw [het] at hTγ
    rw [smul_add_sq_smul_eq_taylor_sub_taylor (fderiv 𝕜 f 0) (fderiv 𝕜 (fderiv 𝕜 f) 0)
      (f ((t : 𝕜) • A)) (f 0) A B C ρ (t : 𝕜)]
    have hE := norm_taylor_cross_le (fderiv 𝕜 f 0) (fderiv 𝕜 (fderiv 𝕜 f) 0) (B := B) (C := C)
      htp ht1 hK hρn
    have hXγ : ε / (S + 1) * ‖(t : 𝕜) • B + (t : 𝕜) ^ 2 • C + ρ‖ ^ 2 ≤
        ε / (S + 1) * ((‖B‖ + ‖C‖ + K) * t) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hγn 2) hε'.le
    have hεt : ε / (S + 1) * (t * ‖A‖) ^ 2 + ε / (S + 1) * ((‖B‖ + ‖C‖ + K) * t) ^ 2 ≤
        ε * t ^ 2 := by
      have := mul_le_mul_of_nonneg_right hεS (sq_nonneg t)
      calc _ = ε / (S + 1) * S * t ^ 2 := by rw [hS]; ring
        _ ≤ ε * t ^ 2 := this
    have h1 := norm_sub_le (f ((t : 𝕜) • A) - f 0 - fderiv 𝕜 f 0 ((t : 𝕜) • A) -
        (2 : 𝕜)⁻¹ • fderiv 𝕜 (fderiv 𝕜 f) 0 ((t : 𝕜) • A) ((t : 𝕜) • A))
      (f ((t : 𝕜) • A) - f 0 - fderiv 𝕜 f 0 ((t : 𝕜) • B + (t : 𝕜) ^ 2 • C + ρ) -
        (2 : 𝕜)⁻¹ • fderiv 𝕜 (fderiv 𝕜 f) 0 ((t : 𝕜) • B + (t : 𝕜) ^ 2 • C + ρ)
          ((t : 𝕜) • B + (t : 𝕜) ^ 2 • C + ρ))
    refine (norm_sub_le _ _).trans ?_
    linarith
  obtain ⟨hα, hβ⟩ := eq_zero_and_eq_zero_of_eventually_norm_smul_add_le key
  refine ⟨sub_eq_zero.1 hα, ?_⟩
  have h2 : (2 : 𝕜) • (fderiv 𝕜 f 0 C + (2 : 𝕜)⁻¹ •
      (fderiv 𝕜 (fderiv 𝕜 f) 0 B B - fderiv 𝕜 (fderiv 𝕜 f) 0 A A)) = 0 := by
    rw [hβ, smul_zero]
  rw [smul_add, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul] at h2
  have h3 : fderiv 𝕜 (fderiv 𝕜 f) 0 B B + (2 : 𝕜) • fderiv 𝕜 f 0 C -
      fderiv 𝕜 (fderiv 𝕜 f) 0 A A = (2 : 𝕜) • fderiv 𝕜 f 0 C +
        (fderiv 𝕜 (fderiv 𝕜 f) 0 B B - fderiv 𝕜 (fderiv 𝕜 f) 0 A A) := by abel
  rw [← sub_eq_zero, h3, h2]
