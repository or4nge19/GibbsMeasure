/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# The Schwarz lemma at a critical point

The generalised Schwarz lemma `Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO` bounds
`f z - f c` by `R₂ (|z - c| / R₁)^(n + 1)` when `f w - f c = o(|w - c|^n)`. Its case `n = 1` is
the quadratic gain at a critical point, and in particular for an even function:

* `Complex.dist_le_mul_div_sq_of_mapsTo_ball_of_deriv_eq_zero`: if `f'(c) = 0`,
  `|f z - f c| ≤ R₂ (|z - c| / R₁)²`;
* `Complex.deriv_eq_zero_of_eventuallyEq_comp_neg`: an even function has `f'(0) = 0`;
* `Complex.norm_le_mul_div_sq_of_mapsTo_ball_of_even`: if `f` is even on the ball `|w| < R₁`,
  `f 0 = 0` and `|f| ≤ R₂` there, then `|f z| ≤ R₂ (|z| / R₁)²`.

In several variables (`E` a complex normed space, balls of a sup norm are polydiscs):

* `Complex.norm_le_mul_div_pow_of_mem_ball_of_isLittleO`: a map bounded by `M` on `‖w‖ < R`, with
  `g 0 = 0` and `g w = o(‖w‖ⁿ)`, has `‖g‖ ≤ M (r / R)^{n+1}` on `‖w‖ < r`;
* `Complex.norm_le_mul_div_sq_of_mem_ball_of_fderiv_eq_zero`: the case `g 0 = 0`, `Dg(0) = 0`, the
  quadratic gain `(r / R)²`.

The linear gain of a function vanishing at the centre is
`Complex.dist_le_div_mul_dist_of_mapsTo_ball`.

The sharp quadratic Taylor remainder from a bound `M` on a circle of radius `R` (Cauchy's
coefficient estimates) is `M (|w| / R)² / (1 - |w| / R)`
(`Complex.norm_sub_sub_smul_deriv_le_of_forall_mem_sphere_norm_le`); for an entire map bounded
by `K (c + a) a` in a complex-homogeneous gauge `a` it gives the fixed-radius Cauchy step
`‖Φ v - DΦ(0) v‖ ≤ 3 K a² / (1 - 2a) ≤ 6 K a²` (`a ≤ 1/4`) of research note rs19 (R5-10)
(`Complex.norm_sub_fderiv_apply_le_of_norm_le_mul`,
`Complex.norm_sub_fderiv_apply_le_six_mul_of_norm_le_mul`).
-/

@[expose] public section

open Metric Set Filter

open scoped Topology

namespace Complex

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {R₁ R₂ : ℝ} {f : ℂ → F} {c z : ℂ}

/-- **The Schwarz lemma at a critical point**: a holomorphic map of the disk `|w - c| < R₁` into
the closed ball of radius `R₂` about `f c`, with `f'(c) = 0`, satisfies
`|f z - f c| ≤ R₂ (|z - c| / R₁)²`. -/
theorem dist_le_mul_div_sq_of_mapsTo_ball_of_deriv_eq_zero (hd : DifferentiableOn ℂ f (ball c R₁))
    (h_maps : MapsTo f (ball c R₁) (closedBall (f c) R₂)) (h0 : deriv f c = 0)
    (hz : z ∈ ball c R₁) : dist (f z) (f c) ≤ R₂ * (dist z c / R₁) ^ 2 := by
  have hR₁ : 0 < R₁ := nonempty_ball.mp ⟨_, hz⟩
  have hc : HasDerivAt f 0 c := by
    rw [← h0]
    exact (hd.differentiableAt (ball_mem_nhds c hR₁)).hasDerivAt
  have h := hasDerivAt_iff_isLittleO.1 hc
  refine dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO (n := 1) hd h_maps ?_ hz
  simp only [smul_zero, sub_zero] at h
  simpa only [pow_one] using h.norm_right

/-- **A derivative of an even function vanishes at `0`.** -/
theorem deriv_eq_zero_of_eventuallyEq_comp_neg (h : (fun w ↦ f (-w)) =ᶠ[𝓝 0] f) :
    deriv f 0 = 0 := by
  have h1 : deriv (fun w ↦ f (-w)) 0 = deriv f 0 := h.deriv_eq
  rw [deriv_comp_neg, neg_zero] at h1
  have h2 : (2 : ℂ) • deriv f 0 = 0 := by
    rw [two_smul]
    nth_rw 1 [← h1]
    exact neg_add_cancel _
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- **The quadratic Cauchy gain of an even function**: a
holomorphic function on the disk `|w| < R₁`, even there, vanishing at `0` and bounded by `R₂`,
satisfies `|f z| ≤ R₂ (|z| / R₁)²`. -/
theorem norm_le_mul_div_sq_of_mapsTo_ball_of_even (hd : DifferentiableOn ℂ f (ball 0 R₁))
    (h_maps : MapsTo f (ball 0 R₁) (closedBall 0 R₂)) (hf0 : f 0 = 0)
    (heven : ∀ w ∈ ball (0 : ℂ) R₁, f (-w) = f w) (hz : z ∈ ball 0 R₁) :
    ‖f z‖ ≤ R₂ * (‖z‖ / R₁) ^ 2 := by
  have hR₁ : 0 < R₁ := nonempty_ball.mp ⟨_, hz⟩
  have h0 :=
    deriv_eq_zero_of_eventuallyEq_comp_neg (eventually_of_mem (ball_mem_nhds 0 hR₁) heven)
  have h := dist_le_mul_div_sq_of_mapsTo_ball_of_deriv_eq_zero hd (hf0 ▸ h_maps) h0 hz
  rwa [hf0, dist_zero_right, dist_zero_right] at h

/-! ### Several variables: the sup on a smaller ball -/

section Ball

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup G]
  [NormedSpace ℂ G] {g : E → G} {R M r : ℝ} {n : ℕ}

/-- **The sup on a smaller ball of a map vanishing to order `n + 1`**: a holomorphic map on the
ball `‖w‖ < R` of a complex normed space, bounded by `M` there, with `g 0 = 0` and
`g w = o(‖w‖ⁿ)`, satisfies `‖g z‖ ≤ M (r / R)^{n+1}` on the ball `‖z‖ < r ≤ R`. On a polydisc
(the ball of a sup norm) this compares the sup norms of a function on two concentric
polydiscs. -/
theorem norm_le_mul_div_pow_of_mem_ball_of_isLittleO (hd : DifferentiableOn ℂ g (ball 0 R))
    (hM : ∀ w ∈ ball (0 : E) R, ‖g w‖ ≤ M) (hg0 : g 0 = 0)
    (hn : g =o[𝓝 0] fun w ↦ ‖w‖ ^ n) (hr : r ≤ R) {z : E} (hz : z ∈ ball (0 : E) r) :
    ‖g z‖ ≤ M * (r / R) ^ (n + 1) := by
  have hzR : z ∈ ball (0 : E) R := ball_subset_ball hr hz
  have hR : 0 < R := nonempty_ball.mp ⟨_, hzR⟩
  have hmaps : MapsTo g (ball 0 R) (closedBall (g 0) M) := fun w hw ↦ by
    rw [mem_closedBall, hg0, dist_zero_right]; exact hM w hw
  have hn' : (g · - g 0) =o[𝓝 0] fun w ↦ ‖w - 0‖ ^ n := by
    simpa only [hg0, sub_zero] using hn
  have h := dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO hd hmaps hn' hzR
  rw [hg0, dist_zero_right, dist_zero_right] at h
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (mem_ball_self hR))
  refine h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) hM0)
  rw [mem_ball_zero_iff] at hz
  exact div_le_div_of_nonneg_right hz.le hR.le

/-- **The quadratic gain on a smaller ball**: a holomorphic map on `‖w‖ < R`, bounded by `M`, with
`g 0 = 0` and `Dg(0) = 0`, satisfies `‖g z‖ ≤ M (r / R)²` on `‖z‖ < r ≤ R`. -/
theorem norm_le_mul_div_sq_of_mem_ball_of_fderiv_eq_zero (hd : DifferentiableOn ℂ g (ball 0 R))
    (hM : ∀ w ∈ ball (0 : E) R, ‖g w‖ ≤ M) (hg0 : g 0 = 0) (hD : fderiv ℂ g 0 = 0)
    (hr : r ≤ R) {z : E} (hz : z ∈ ball (0 : E) r) :
    ‖g z‖ ≤ M * (r / R) ^ 2 := by
  have hR : 0 < R := nonempty_ball.mp ⟨_, ball_subset_ball hr hz⟩
  have hdiff : HasFDerivAt g (0 : E →L[ℂ] G) 0 := by
    rw [← hD]; exact (hd.differentiableAt (ball_mem_nhds 0 hR)).hasFDerivAt
  have ho : g =o[𝓝 0] fun w ↦ ‖w‖ ^ 1 := by
    have := hdiff.isLittleO
    simp only [hg0, sub_zero, _root_.zero_apply] at this
    simpa only [pow_one] using this.norm_right
  exact norm_le_mul_div_pow_of_mem_ball_of_isLittleO hd hM hg0 ho hr hz

end Ball

section CauchyStep

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]

open scoped NNReal

/-- **The quadratic Taylor remainder from a bound on a circle** (Cauchy's coefficient estimates
`‖pₙ‖ ≤ M R⁻ⁿ`, `norm_cauchyPowerSeries_le`): if `f` is holomorphic on the closed disc of radius
`R` about `0` and `‖f‖ ≤ M` on its boundary circle, then for `‖w‖ < R`,
`‖f w - f 0 - w f′(0)‖ ≤ M (‖w‖/R)² / (1 - ‖w‖/R)`, the sum of the coefficient bounds of order
at least two. -/
theorem norm_sub_sub_smul_deriv_le_of_forall_mem_sphere_norm_le {f : ℂ → G} {R : ℝ≥0} {M : ℝ}
    (hR : 0 < R) (hd : DifferentiableOn ℂ f (closedBall 0 R))
    (hM : ∀ z ∈ sphere (0 : ℂ) R, ‖f z‖ ≤ M) {w : ℂ} (hw : ‖w‖ < R) :
    ‖f w - f 0 - w • deriv f 0‖ ≤ M * (‖w‖ / R) ^ 2 / (1 - ‖w‖ / R) := by
  have hp := hd.hasFPowerSeriesOnBall hR
  set p := cauchyPowerSeries f 0 R
  have hR' : (0 : ℝ) < R := hR
  have hwe : w ∈ Metric.eball (0 : ℂ) R := by
    rw [Metric.mem_eball, edist_zero_right]
    exact_mod_cast hw
  have hsum := hp.hasSum hwe
  rw [zero_add] at hsum
  set t : ℕ → G := fun n ↦ p n (fun _ ↦ w)
  have ht0 : t 0 = f 0 := hp.coeff_zero _
  have hderiv : deriv f 0 = p.coeff 1 := hp.hasFPowerSeriesAt.deriv
  have ht1 : t 1 = w • deriv f 0 := by
    rw [hderiv]; simp [t]
  have hsum2 := (hasSum_nat_add_iff' 2).2 hsum
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hsum2
  rw [← ht0, ← ht1]
  -- the circle average is at most M
  have hcont : Continuous fun θ : ℝ ↦ ‖f (circleMap 0 R θ)‖ :=
    ((hd.continuousOn.mono sphere_subset_closedBall).comp_continuous (continuous_circleMap 0 R)
      fun θ ↦ circleMap_mem_sphere 0 hR'.le θ).norm
  have havg : (2 * Real.pi)⁻¹ * ∫ θ : ℝ in 0..2 * Real.pi, ‖f (circleMap 0 R θ)‖ ≤ M := by
    have h := intervalIntegral.integral_mono_on Real.two_pi_pos.le
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) _ _)
      (intervalIntegrable_const (c := M)) fun θ _ ↦ hM _ (circleMap_mem_sphere 0 hR'.le θ)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h
    calc (2 * Real.pi)⁻¹ * ∫ θ : ℝ in 0..2 * Real.pi, ‖f (circleMap 0 R θ)‖ ≤
          (2 * Real.pi)⁻¹ * (2 * Real.pi * M) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = M := by field_simp
  have hq0 : 0 ≤ ‖w‖ / R := by positivity
  have hq1 : ‖w‖ / R < 1 := (div_lt_one hR').2 hw
  have hbound (n : ℕ) : ‖t (n + 2)‖ ≤ M * (‖w‖ / R) ^ 2 * (‖w‖ / R) ^ n := by
    have e : t (n + 2) = w ^ (n + 2) • p.coeff (n + 2) := p.apply_eq_pow_smul_coeff
    rw [e, norm_smul, norm_pow, ← p.norm_apply_eq_norm_coef]
    have hc := norm_cauchyPowerSeries_le f 0 R (n + 2)
    rw [abs_of_pos hR'] at hc
    have hM0 : 0 ≤ (2 * Real.pi)⁻¹ * ∫ θ : ℝ in 0..2 * Real.pi, ‖f (circleMap 0 R θ)‖ :=
      mul_nonneg (inv_nonneg.2 Real.two_pi_pos.le)
        (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ norm_nonneg _)
    calc ‖w‖ ^ (n + 2) * ‖p (n + 2)‖ ≤ ‖w‖ ^ (n + 2) * (M * (R : ℝ)⁻¹ ^ (n + 2)) :=
          mul_le_mul_of_nonneg_left (hc.trans (mul_le_mul_of_nonneg_right havg (by positivity)))
            (by positivity)
      _ = M * (‖w‖ / R) ^ 2 * (‖w‖ / R) ^ n := by rw [div_eq_mul_inv]; ring
  have hgeom : HasSum (fun n : ℕ ↦ M * (‖w‖ / R) ^ 2 * (‖w‖ / R) ^ n)
      (M * (‖w‖ / R) ^ 2 * (1 - ‖w‖ / R)⁻¹) :=
    (hasSum_geometric_of_lt_one hq0 hq1).mul_left _
  have := hsum2.norm_le_of_bounded hgeom hbound
  rw [sub_sub, div_eq_mul_inv]
  exact this

/-- **The fixed-radius Cauchy step** (reduction of research note rs19 (R5-10) to (R5-9)): let
`Φ` be entire on a complex normed space with `‖Φ v‖ ≤ K (c + a v) a v` whenever `a v ≤ 1`, for a
complex-homogeneous gauge `a` (`a (z v) = |z| a v`) and `0 ≤ c ≤ 1`. Then for `0 ≤ a v < 1/2`,
`‖Φ v - DΦ(0) v‖ ≤ 3 K (a v)² / (1 - 2 a v)`: on the circle `|z| = 1/2` through the direction
`v / a v` the bound is `3K/4`, and the coefficients of order `m ≥ 2` sum to `3 K a² / (1 - 2a)`
(`norm_sub_sub_smul_deriv_le_of_forall_mem_sphere_norm_le`). The circle has fixed radius, so no
term linear in `c` survives. The instance owed is `Φ = ℓ³ F(U, ·)`, `F` the current remainder at a
complex background (rs19 (R4-40) = (R5-9)). -/
theorem norm_sub_fderiv_apply_le_of_norm_le_mul {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] {Φ : V → G} (hF : Differentiable ℂ Φ) (a : V → ℝ)
    (ha : ∀ (z : ℂ) v, a (z • v) = ‖z‖ * a v) {K c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ 1)
    (hK : ∀ v, a v ≤ 1 → ‖Φ v‖ ≤ K * (c + a v) * a v) {v : V} (hv0 : 0 ≤ a v)
    (hv : a v < 1 / 2) :
    ‖Φ v - fderiv ℂ Φ 0 v‖ ≤ 3 * K * a v ^ 2 / (1 - 2 * a v) := by
  have hden : 0 < 1 - 2 * a v := by linarith
  rcases hv0.eq_or_lt with h0 | hpos
  · -- a vanishes on the complex line through `v`: `Φ` vanishes there
    have hline (z : ℂ) : Φ (z • v) = 0 := by
      have h := hK (z • v) (by rw [ha, ← h0, mul_zero]; exact zero_le_one)
      rw [ha, ← h0, mul_zero, mul_zero] at h
      exact norm_le_zero_iff.1 h
    have hd : HasDerivAt (fun z : ℂ ↦ Φ (z • v)) (fderiv ℂ Φ 0 v) 0 := by
      have h1 : HasDerivAt (fun z : ℂ ↦ z • v) v 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).smul_const v
      have h2 : HasFDerivAt Φ (fderiv ℂ Φ 0) ((0 : ℂ) • v) := by
        rw [zero_smul]; exact (hF 0).hasFDerivAt
      exact h2.comp_hasDerivAt (0 : ℂ) h1
    have hd0 : HasDerivAt (fun z : ℂ ↦ Φ (z • v)) 0 0 := by
      simp only [hline]; exact hasDerivAt_const _ _
    have hFv : Φ v = 0 := by simpa using hline 1
    rw [hd.unique hd0, hFv, ← h0]
    simp
  · set u := (a v)⁻¹ • v with hu
    have hau : a ((a v : ℂ)⁻¹ • v) = 1 := by
      rw [ha, norm_inv, Complex.norm_real, Real.norm_of_nonneg hv0, inv_mul_cancel₀ hpos.ne']
    have hK0 : 0 ≤ K := by
      by_contra hneg
      have h := hK v (by linarith)
      have : K * (c + a v) * a v < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (not_le.1 hneg) (by linarith)) hpos
      linarith [norm_nonneg (Φ v)]
    set g : ℂ → G := fun z ↦ Φ (z • ((a v : ℂ)⁻¹ • v))
    have hg : Differentiable ℂ g := hF.comp (differentiable_id.smul_const _)
    have hgM : ∀ z ∈ sphere (0 : ℂ) (1 / 2 : ℝ≥0), ‖g z‖ ≤ 3 * K / 4 := by
      intro z hz
      have hz' : ‖z‖ = 1 / 2 := by simpa using hz
      have haz : a (z • ((a v : ℂ)⁻¹ • v)) = 1 / 2 := by rw [ha, hau, hz', mul_one]
      refine (hK _ (by rw [haz]; norm_num)).trans ?_
      rw [haz]
      nlinarith
    have hw : ‖(a v : ℂ)‖ < ((1 / 2 : ℝ≥0) : ℝ) := by
      rw [Complex.norm_real, Real.norm_of_nonneg hv0]; push_cast; exact hv
    have key := norm_sub_sub_smul_deriv_le_of_forall_mem_sphere_norm_le (by norm_num)
      hg.differentiableOn hgM hw
    have hg0 : g 0 = Φ 0 := by simp [g]
    have hgv : g (a v) = Φ v := by
      simp only [g, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hpos.ne'), one_smul]
    have hdg : deriv g 0 = fderiv ℂ Φ 0 ((a v : ℂ)⁻¹ • v) := by
      have h1 : HasDerivAt (fun z : ℂ ↦ z • ((a v : ℂ)⁻¹ • v)) ((a v : ℂ)⁻¹ • v) 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).smul_const ((a v : ℂ)⁻¹ • v)
      have h2 : HasFDerivAt Φ (fderiv ℂ Φ 0) ((0 : ℂ) • ((a v : ℂ)⁻¹ • v)) := by
        rw [zero_smul]; exact (hF 0).hasFDerivAt
      exact (h2.comp_hasDerivAt (0 : ℂ) h1).deriv
    have hF0 : Φ 0 = 0 := by
      have h := hK 0 (by rw [show (0 : V) = (0 : ℂ) • (0 : V) by simp, ha]; simp)
      rw [show (0 : V) = (0 : ℂ) • (0 : V) by simp, ha] at h
      simpa using h
    rw [hgv, hg0, hF0, sub_zero, hdg, ← map_smul, smul_smul,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hpos.ne'), one_smul] at key
    rw [Complex.norm_real, Real.norm_of_nonneg hv0] at key
    refine key.trans (le_of_eq ?_)
    push_cast
    field_simp
    ring

/-- **The fixed-radius Cauchy step, second form** (reduction of rs19 (R5-10)): under the
`norm_sub_fderiv_apply_le_of_norm_le_mul`, for `0 ≤ a v ≤ 1/4`,
`‖Φ v - DΦ(0) v‖ ≤ 6 K (a v)²`. -/
theorem norm_sub_fderiv_apply_le_six_mul_of_norm_le_mul {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] {Φ : V → G} (hΦ : Differentiable ℂ Φ) (a : V → ℝ)
    (ha : ∀ (z : ℂ) v, a (z • v) = ‖z‖ * a v) {K c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ 1)
    (hK : ∀ v, a v ≤ 1 → ‖Φ v‖ ≤ K * (c + a v) * a v) {v : V} (hv0 : 0 ≤ a v)
    (hv : a v ≤ 1 / 4) :
    ‖Φ v - fderiv ℂ Φ 0 v‖ ≤ 6 * K * a v ^ 2 := by
  have h := norm_sub_fderiv_apply_le_of_norm_le_mul hΦ a ha hc0 hc hK hv0 (by linarith)
  rcases hv0.eq_or_lt with h0 | hpos
  · rw [← h0] at h ⊢
    simpa using h
  have hK0 : 0 ≤ K := by
    by_contra hneg
    have h' := hK v (by linarith)
    have : K * (c + a v) * a v < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (not_le.1 hneg) (by linarith)) hpos
    linarith [norm_nonneg (Φ v)]
  refine h.trans ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_nonneg hK0 (sq_nonneg (a v))]

end CauchyStep

end Complex
