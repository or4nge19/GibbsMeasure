/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Cauchy estimates for the jets of real functions with a holomorphic extension

* `iteratedDeriv_comp_ofReal`: the iterated real derivatives of the restriction to the reals of a
  function complex differentiable on a disc centred on the real axis are its complex iterated
  derivatives;
* `norm_iteratedDeriv_le_of_eq_complex`: **Cauchy's estimate for a real function with a
  holomorphic extension**: if `ι ∘ f = g` on the real points of a disc of radius `ρ` centred at
  `0`, `ι` a real linear isometry into a complex Banach space, `g` holomorphic on the disc and
  continuous on its closure with `‖g‖ ≤ M` on the circle, then
  `‖f^{(j)}(0)‖ ≤ j! M / ρ^j`;
* `analyticAt_deriv_snd_of_analyticAt`: the derivative in the second variable of a jointly
  holomorphic function is holomorphic in the first;
* `norm_iteratedDeriv_le_of_eq_deriv_complex`: **the double Cauchy estimate**: if
  `ι (f s) = ∂_w Φ (s, 0)` for real `|s| < ρ`, `Φ` holomorphic on the closed polydisc of radii
  `ρ`, `δ` and bounded by `M` on its distinguished boundary, then `‖f^{(j)}(0)‖ ≤ j! (M / δ) / ρ^j`.

Searched: Mathlib at the pin (`Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le`,
`HasDerivAt.scomp`, `LinearIsometry.norm_iteratedFDeriv_comp_left`; no transfer of Cauchy's
estimate to the real restriction).
-/

@[expose] public section

open Complex Metric Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **The iterated real derivatives of the restriction to the reals** of a function complex
differentiable on a disc centred on the real axis are its complex iterated derivatives. -/
theorem iteratedDeriv_comp_ofReal [CompleteSpace E] {g : ℂ → E} {x r : ℝ}
    (hg : DifferentiableOn ℂ g (ball (x : ℂ) r)) (j : ℕ) {y : ℝ} (hy : y ∈ ball x r) :
    iteratedDeriv j (fun t : ℝ ↦ g t) y = iteratedDeriv j g y := by
  have hball : ∀ {t : ℝ}, t ∈ ball x r → (t : ℂ) ∈ ball (x : ℂ) r := fun {t} ht ↦ by
    rw [mem_ball, dist_eq, ← ofReal_sub, norm_real, Real.norm_eq_abs]
    rwa [mem_ball, Real.dist_eq] at ht
  have hdiff : ∀ n, DifferentiableOn ℂ (iteratedDeriv n g) (ball (x : ℂ) r) := fun n ↦ by
    induction n with
    | zero => simpa using hg
    | succ n ih =>
      rw [iteratedDeriv_succ]
      exact ih.deriv isOpen_ball
  induction j generalizing y with
  | zero => simp
  | succ j ih =>
    have hev : (iteratedDeriv j fun t : ℝ ↦ g t) =ᶠ[𝓝 y] fun t : ℝ ↦ iteratedDeriv j g t :=
      eventually_of_mem (isOpen_ball.mem_nhds hy) fun t ht ↦ ih ht
    rw [iteratedDeriv_succ, hev.deriv_eq, iteratedDeriv_succ]
    have hd : DifferentiableAt ℂ (iteratedDeriv j g) (y : ℂ) :=
      (hdiff j _ (hball hy)).differentiableAt (isOpen_ball.mem_nhds (hball hy))
    have hof : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 y := by
      simpa using (hasDerivAt_id y).ofReal_comp
    have h := HasDerivAt.scomp y hd.hasDerivAt hof
    rw [one_smul] at h
    exact h.deriv

/-- **Cauchy's estimate for a real function with a holomorphic extension**: for a real linear
isometry `ι` into a complex Banach space, `f` real analytic at `0` and `g` holomorphic on the disc
of radius `ρ` centred at `0` and continuous on its closure, with `ι (f s) = g s` for real
`|s| < ρ` and `‖g‖ ≤ M` on the circle, `‖f^{(j)}(0)‖ ≤ j! M / ρ^j`. -/
theorem norm_iteratedDeriv_le_of_eq_complex [CompleteSpace E] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (ι : F →ₗᵢ[ℝ] E) {f : ℝ → F} (hf : AnalyticAt ℝ f 0)
    {g : ℂ → E} {ρ M : ℝ} (hρ : 0 < ρ) (hg : DiffContOnCl ℂ g (ball 0 ρ))
    (hM : ∀ z ∈ sphere (0 : ℂ) ρ, ‖g z‖ ≤ M) (hfg : ∀ s : ℝ, |s| < ρ → ι (f s) = g s) (j : ℕ) :
    ‖iteratedDeriv j f 0‖ ≤ j.factorial * M / ρ ^ j := by
  have hev : (ι ∘ f) =ᶠ[𝓝 (0 : ℝ)] fun s : ℝ ↦ g s :=
    eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hρ)) fun s hs ↦
      hfg s (by simpa [Real.dist_eq] using hs)
  have h₁ : ‖iteratedDeriv j f 0‖ = ‖iteratedDeriv j (ι ∘ f) 0‖ := by
    rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      ι.norm_iteratedFDeriv_comp_left (hf.contDiffAt (n := j)) le_rfl]
  have h₂ : iteratedDeriv j (ι ∘ f) 0 = iteratedDeriv j (fun s : ℝ ↦ g s) 0 := by
    simp only [iteratedDeriv_eq_iteratedFDeriv]
    rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds]
  have h₃ : iteratedDeriv j (fun s : ℝ ↦ g s) 0 = iteratedDeriv j g 0 := by
    have := iteratedDeriv_comp_ofReal (x := 0) (r := ρ)
      (by simpa using hg.differentiableOn) j (mem_ball_self hρ)
    simpa using this
  rw [h₁, h₂, h₃]
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hρ hg hM

/-- **The derivative in the second variable of a jointly holomorphic function is holomorphic in the
first**: if `Φ` is analytic at `(z₀, w₀)`, then `z ↦ ∂_w Φ (z, w₀)` is analytic at `z₀`. -/
theorem analyticAt_deriv_snd_of_analyticAt [CompleteSpace E] {Φ : ℂ × ℂ → E} {z₀ w₀ : ℂ}
    (h : AnalyticAt ℂ Φ (z₀, w₀)) :
    AnalyticAt ℂ (fun z ↦ deriv (fun w ↦ Φ (z, w)) w₀) z₀ := by
  have ht : Tendsto (fun z : ℂ ↦ ((z, w₀) : ℂ × ℂ)) (𝓝 z₀) (𝓝 (z₀, w₀)) :=
    (continuous_id.prodMk continuous_const).tendsto' _ _ rfl
  have hev : ∀ᶠ z in 𝓝 z₀, fderiv ℂ Φ (z, w₀) (0, 1) = deriv (fun w ↦ Φ (z, w)) w₀ := by
    filter_upwards [ht.eventually h.eventually_analyticAt] with z hz
    have hd : HasDerivAt (fun w : ℂ ↦ ((z, w) : ℂ × ℂ)) (0, 1) w₀ :=
      (hasDerivAt_const w₀ z).prodMk (hasDerivAt_id w₀)
    exact (hz.differentiableAt.hasFDerivAt.comp_hasDerivAt w₀ hd).deriv.symm
  have h₂ : AnalyticAt ℂ (fun z : ℂ ↦ fderiv ℂ Φ (z, w₀)) z₀ :=
    h.fderiv.comp_of_eq (f := fun z : ℂ ↦ ((z, w₀) : ℂ × ℂ))
      (analyticAt_id.prod analyticAt_const) rfl
  have h₃ : AnalyticAt ℂ (fun z : ℂ ↦ fderiv ℂ Φ (z, w₀) (0, 1)) z₀ :=
    ((ContinuousLinearMap.apply ℂ E ((0, 1) : ℂ × ℂ)).analyticAt _).comp h₂
  exact h₃.congr hev

/-- **The double Cauchy estimate**: for a real linear isometry `ι` into a complex Banach space and
`f` real analytic at `0`, if `ι (f s) = ∂_w Φ (s, 0)` for real `|s| < ρ`, with `Φ` holomorphic on
the closed polydisc `‖z‖ ≤ ρ`, `‖w‖ ≤ δ` and `‖Φ‖ ≤ M` on its distinguished boundary, then
`‖f^{(j)}(0)‖ ≤ j! (M / δ) / ρ^j`: Cauchy's estimate in `w` bounds `∂_w Φ (·, 0)` by `M / δ` on the
circle of radius `ρ`, and `norm_iteratedDeriv_le_of_eq_complex` applies to it. -/
theorem norm_iteratedDeriv_le_of_eq_deriv_complex [CompleteSpace E] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (ι : F →ₗᵢ[ℝ] E) {f : ℝ → F}
    (hf : AnalyticAt ℝ f 0) {Φ : ℂ × ℂ → E} {ρ δ M : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (hΦ : ∀ z w : ℂ, ‖z‖ ≤ ρ → ‖w‖ ≤ δ → AnalyticAt ℂ Φ (z, w))
    (hM : ∀ z w : ℂ, ‖z‖ = ρ → ‖w‖ = δ → ‖Φ (z, w)‖ ≤ M)
    (hfg : ∀ s : ℝ, |s| < ρ → ι (f s) = deriv (fun w ↦ Φ (s, w)) 0) (j : ℕ) :
    ‖iteratedDeriv j f 0‖ ≤ j.factorial * (M / δ) / ρ ^ j := by
  have hgd : DiffContOnCl ℂ (fun z ↦ deriv (fun w ↦ Φ (z, w)) 0) (ball 0 ρ) := by
    refine DifferentiableOn.diffContOnCl fun z hz ↦ ?_
    rw [closure_ball 0 hρ.ne', mem_closedBall_zero_iff] at hz
    exact (analyticAt_deriv_snd_of_analyticAt
      (hΦ z 0 hz (by simp [hδ.le]))).differentiableAt.differentiableWithinAt
  refine norm_iteratedDeriv_le_of_eq_complex ι hf hρ hgd (fun z hz ↦ ?_) hfg j
  rw [mem_sphere_zero_iff_norm] at hz
  have hd : DiffContOnCl ℂ (fun w ↦ Φ (z, w)) (ball 0 δ) := by
    refine DifferentiableOn.diffContOnCl fun w hw ↦ ?_
    rw [closure_ball 0 hδ.ne', mem_closedBall_zero_iff] at hw
    have hpair : DifferentiableAt ℂ (fun w : ℂ ↦ ((z, w) : ℂ × ℂ)) w :=
      (differentiableAt_const z).prodMk differentiableAt_id
    exact ((hΦ z w hz.le hw).differentiableAt.comp w hpair).differentiableWithinAt
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ hd
    fun w hw ↦ hM z w hz (by rwa [mem_sphere_zero_iff_norm] at hw)
