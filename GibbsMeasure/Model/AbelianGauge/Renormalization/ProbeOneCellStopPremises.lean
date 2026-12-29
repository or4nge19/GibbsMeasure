/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Calculus.DiffContOnCl
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Complex.Exponential

/-!
# The one-cell premises of the reference error from the free and the one-cell logarithms

QED3.tex 31a47c5, prop:interacting-one-cell (l.18185–18216) feeds thm:interacting-reference-error
through the free logarithm `ℓ_0` and the one-cell error `w_c(t) = 𝒢(t e_c; θ, A) - ℓ_0(t)`. For
abstract data: the premises of the stop form of eq:interacting-Theta-bound on `ℓ_0` (holomorphy,
`|e^{ℓ_0} - 1| ≤ 1/2` on the circle `|t| = 4r = t_x` of l.18416) from the free-log bound
eq:interacting-free-log-bound (l.18207–18208) with `B_0 ≤ 1/4` (l.18191); and those on `w_c`
(holomorphy, a bound on a circle `|t| = R`) from a continuous logarithm of the one-cell ratio
within `M_1` of `ℓ_0` (eq:interacting-one-cell-error l.18213–18215, `M_1 = 3 e_*^{1/4-9ε}` on
`|t| < t_x^+`). The logarithm `𝒢(s e_c; x)` of the stop form is controlled on the smaller closed
disc of radius `tx/2` only; it is identified there with the one-cell logarithm by the uniqueness
of continuous logarithms on a disc (`Complex.eqOn_of_exp_comp_eqOn`) and by continuity on the
closed disc, so that the circle `|s| = R = tx/2 = 2r` of the print's radii (`r = t_x/4`,
eq:interacting-mark-radii l.17920–17925) is admitted.

* `AbelianGauge.diffContOnCl_cexp_and_norm_cexp_sub_one_le_of_norm_le`
* `AbelianGauge.diffContOnCl_sub_and_norm_sub_le_of_exp_comp_eqOn`
-/

@[expose] public section

open Set

namespace AbelianGauge

/-- **The premises of the stop form on the free logarithm, from its bound** (abstract data;
QED3.tex 31a47c5 prop:interacting-one-cell l.18185–18216: `ℓ_0` analytic on `|t| < t_x^+`,
`|ℓ_0| ≤ B_0` on `|t| ≤ t_x`, eq:interacting-free-log-bound l.18207–18208, and `B_0 ≤ 1/4`,
l.18191; the circle `|t| = t_x = 4r` of l.18416, eq:interacting-mark-radii l.17920–17925). For
`ℓ_0` analytic on the ball of radius `ρ` with `|ℓ_0(u)| ≤ B_0 ≤ 1/4` for `|u| ≤ ρ_1`, `4r ≤ ρ_1`,
`4r < ρ` and `tx/2 ≤ ρ`: `ℓ_0` is holomorphic on the ball of radius `tx/2`, `e^{ℓ_0}` is
holomorphic on the ball of radius `4r` and continuous on its closure, and
`|e^{ℓ_0(z)} - 1| ≤ 2 B_0 ≤ 1/2` on the circle `|z| = 4r`. -/
theorem diffContOnCl_cexp_and_norm_cexp_sub_one_le_of_norm_le {ℓ₀ : ℂ → ℂ} {ρ ρ₁ B₀ r tx : ℝ}
    (hℓ : AnalyticOnNhd ℂ ℓ₀ (Metric.ball 0 ρ)) (hℓB : ∀ u : ℂ, ‖u‖ ≤ ρ₁ → ‖ℓ₀ u‖ ≤ B₀)
    (hB₀ : B₀ ≤ 1 / 4) (h4r : 4 * r ≤ ρ₁) (h4rρ : 4 * r < ρ) (htx : tx / 2 ≤ ρ) :
    DifferentiableOn ℂ ℓ₀ (Metric.ball 0 (tx / 2)) ∧
      DiffContOnCl ℂ (fun s ↦ Complex.exp (ℓ₀ s)) (Metric.ball 0 (4 * r)) ∧
      ∀ z ∈ Metric.sphere (0 : ℂ) (4 * r), ‖Complex.exp (ℓ₀ z) - 1‖ ≤ 1 / 2 := by
  have hd : DifferentiableOn ℂ ℓ₀ (Metric.ball 0 ρ) := hℓ.differentiableOn
  refine ⟨hd.mono (Metric.ball_subset_ball htx),
    hd.cexp.diffContOnCl_ball (Metric.closedBall_subset_ball h4rρ), fun z hz ↦ ?_⟩
  have h1 := hℓB z ((mem_sphere_zero_iff_norm.1 hz).le.trans h4r)
  calc ‖Complex.exp (ℓ₀ z) - 1‖ ≤ 2 * ‖ℓ₀ z‖ := Complex.norm_exp_sub_one_le (by linarith)
    _ ≤ 1 / 2 := by linarith

/-- **The premises of the stop form on the one-cell error, from a continuous logarithm of the
one-cell ratio** (abstract data; QED3.tex 31a47c5 prop:interacting-one-cell l.18185–18216: the
one-cell error `w_c(t) = 𝒢(t e_c; θ, A) - ℓ_0(t)` is analytic with
`|w_c(t)| ≤ 3 e_*^{1/4-9ε}` on `|t| < t_x^+`, eq:interacting-one-cell-error l.18213–18215; the
identification of `Y_x ∘ 𝒞` with the terminal density and of `g_{c,x}` with the one-cell
logarithm is the consumer's). For every field `x` of a set `Ω_sf` and every cell `c`: if
`𝒢(·; x)` is holomorphic on the open and continuous on the closed polydisc of radius `tx/2`,
`𝒢(0; x) = 0` and `Y_x(𝒞(t)) = Y_x(𝒞(0)) e^{𝒢(t; x)}` on the polydisc of radius `tx`, `ℓ_0` is
holomorphic on the disc of radius `ρ`, and `g_{c,x}` is a continuous logarithm of
`s ↦ Y_x(𝒞(s e_c)) / Y_x(𝒞(0))` on the disc of radius `ρ` with `g_{c,x}(0) = 0` and
`|g_{c,x} - ℓ_0| ≤ M_1` there, then for `0 < R ≤ tx/2` with `R < ρ` the function
`s ↦ 𝒢(s e_c; x) - ℓ_0(s)` is holomorphic on the disc of radius `R`, continuous on its closure,
and bounded by `M_1` on the circle `|s| = R`. The two logarithms agree on the disc of radius
`min(ρ, tx/2)` by the uniqueness of continuous logarithms (`Complex.eqOn_of_exp_comp_eqOn`), and
on the closed disc of radius `R` by continuity; `Y_x(𝒞(0)) ≠ 0` since `g_{c,x}(0) = 0`. -/
theorem diffContOnCl_sub_and_norm_sub_le_of_exp_comp_eqOn {σ' Ω Cext : Type*} [Finite σ']
    [DecidableEq σ'] {G : (σ' → ℂ) → Ω → ℂ} {ℓ₀ : ℂ → ℂ} {Ωsf : Set Ω} {Y : Ω → Cext → ℂ}
    {𝒞 : (σ' → ℂ) → Cext} {g : σ' → Ω → ℂ → ℂ} {tx ρ R M₁ : ℝ}
    (hGa : ∀ x ∈ Ωsf, DifferentiableOn ℂ (fun t ↦ G t x)
      (Set.univ.pi fun _ : σ' ↦ Metric.ball (0 : ℂ) (tx / 2)))
    (hGc : ∀ x ∈ Ωsf, ContinuousOn (fun t ↦ G t x)
      (Set.univ.pi fun _ : σ' ↦ Metric.closedBall (0 : ℂ) (tx / 2)))
    (hG : ∀ x ∈ Ωsf, ∀ t : σ' → ℂ, (∀ i, ‖t i‖ < tx) →
      Y x (𝒞 t) = Y x (𝒞 0) * Complex.exp (G t x))
    (hG0 : ∀ x ∈ Ωsf, G 0 x = 0) (hℓ₀ : DifferentiableOn ℂ ℓ₀ (Metric.ball 0 ρ))
    (hgc : ∀ x ∈ Ωsf, ∀ c, ContinuousOn (g c x) (Metric.ball 0 ρ))
    (hge : ∀ x ∈ Ωsf, ∀ c, Set.EqOn (Complex.exp ∘ g c x)
      (fun s ↦ Y x (𝒞 (Pi.single c s)) / Y x (𝒞 0)) (Metric.ball 0 ρ))
    (hg0 : ∀ x ∈ Ωsf, ∀ c, g c x 0 = 0)
    (hgM : ∀ x ∈ Ωsf, ∀ c, ∀ s ∈ Metric.ball (0 : ℂ) ρ, ‖g c x s - ℓ₀ s‖ ≤ M₁)
    (hR0 : 0 < R) (hRtx : R ≤ tx / 2) (hRρ : R < ρ) :
    (∀ x ∈ Ωsf, ∀ c, DiffContOnCl ℂ (fun s ↦ G (Pi.single c s) x - ℓ₀ s) (Metric.ball 0 R)) ∧
      ∀ x ∈ Ωsf, ∀ c, ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖G (Pi.single c z) x - ℓ₀ z‖ ≤ M₁ := by
  have := Fintype.ofFinite σ'
  have htx : 0 < tx / 2 := hR0.trans_le hRtx
  have hmemB : ∀ (c : σ') (s : ℂ), s ∈ Metric.ball (0 : ℂ) (tx / 2) →
      (Pi.single c s : σ' → ℂ) ∈ Set.univ.pi fun _ : σ' ↦ Metric.ball (0 : ℂ) (tx / 2) := by
    intro c s hs
    refine Set.mem_univ_pi.2 fun i ↦ ?_
    by_cases hi : i = c
    · subst hi
      rw [Pi.single_eq_same]
      exact hs
    · rw [Pi.single_eq_of_ne hi]
      exact Metric.mem_ball_self htx
  have hmemC : ∀ (c : σ') (s : ℂ), s ∈ Metric.closedBall (0 : ℂ) (tx / 2) →
      (Pi.single c s : σ' → ℂ) ∈ Set.univ.pi fun _ : σ' ↦ Metric.closedBall (0 : ℂ) (tx / 2) := by
    intro c s hs
    refine Set.mem_univ_pi.2 fun i ↦ ?_
    by_cases hi : i = c
    · subst hi
      rw [Pi.single_eq_same]
      exact hs
    · rw [Pi.single_eq_of_ne hi]
      exact Metric.mem_closedBall_self htx.le
  have hsd : ∀ c : σ', Differentiable ℂ (fun s : ℂ ↦ (Pi.single c s : σ' → ℂ)) := fun c s ↦
    (hasDerivAt_single c s).differentiableAt
  have hd : ∀ x ∈ Ωsf, ∀ c, DifferentiableOn ℂ (fun s ↦ G (Pi.single c s) x)
      (Metric.ball 0 (tx / 2)) := fun x hx c ↦
    (hGa x hx).comp (hsd c).differentiableOn fun s hs ↦ hmemB c s hs
  have hcC : ∀ x ∈ Ωsf, ∀ c, ContinuousOn (fun s ↦ G (Pi.single c s) x)
      (Metric.closedBall 0 (tx / 2)) := fun x hx c ↦
    (hGc x hx).comp (hsd c).continuous.continuousOn fun s hs ↦ hmemC c s hs
  have hℓc : ContinuousOn ℓ₀ (Metric.closedBall 0 R) :=
    hℓ₀.continuousOn.mono (Metric.closedBall_subset_ball hRρ)
  refine ⟨fun x hx c ↦ DiffContOnCl.mk_ball
    (((hd x hx c).mono (Metric.ball_subset_ball hRtx)).sub
      (hℓ₀.mono (Metric.ball_subset_ball hRρ.le)))
    (((hcC x hx c).mono (Metric.closedBall_subset_closedBall hRtx)).sub hℓc),
    fun x hx c z hz ↦ ?_⟩
  have hρρ : Metric.ball (0 : ℂ) (min ρ (tx / 2)) ⊆ Metric.ball 0 ρ :=
    Metric.ball_subset_ball (min_le_left _ _)
  have htxρ : Metric.ball (0 : ℂ) (min ρ (tx / 2)) ⊆ Metric.ball 0 (tx / 2) :=
    Metric.ball_subset_ball (min_le_right _ _)
  have h0ρ : (0 : ℂ) ∈ Metric.ball (0 : ℂ) ρ := Metric.mem_ball_self (hR0.trans hRρ)
  have hY0 : Y x (𝒞 0) ≠ 0 := by
    intro h
    have h1 := hge x hx c h0ρ
    rw [Function.comp_apply, hg0 x hx c, Complex.exp_zero] at h1
    have h2 : (fun s ↦ Y x (𝒞 (Pi.single c s)) / Y x (𝒞 0)) 0 = 0 := by
      simp only [Pi.single_zero, h, div_zero]
    exact one_ne_zero (h1.trans h2)
  have heq : Set.EqOn (fun s ↦ G (Pi.single c s) x) (g c x) (Metric.ball 0 (min ρ (tx / 2))) := by
    refine Complex.eqOn_of_exp_comp_eqOn (convex_ball _ _).isPreconnected
      ((hd x hx c).continuousOn.mono htxρ) ((hgc x hx c).mono hρρ) (fun s hs ↦ ?_)
      (Metric.mem_ball_self (lt_min (hR0.trans hRρ) htx)) ?_
    · have hs' : ∀ i, ‖(Pi.single c s : σ' → ℂ) i‖ < tx := by
        intro i
        have hi := Set.mem_univ_pi.1 (hmemB c s (htxρ hs)) i
        rw [Metric.mem_ball, dist_zero_right] at hi
        linarith
      change Complex.exp (G (Pi.single c s) x) = (Complex.exp ∘ g c x) s
      rw [hge x hx c (hρρ hs)]
      change Complex.exp (G (Pi.single c s) x) = Y x (𝒞 (Pi.single c s)) / Y x (𝒞 0)
      rw [hG x hx _ hs', mul_div_cancel_left₀ _ hY0]
    · simp only [Pi.single_zero, hG0 x hx, hg0 x hx c]
  have heqR : Set.EqOn (fun s ↦ G (Pi.single c s) x) (g c x) (Metric.closedBall 0 R) :=
    (heq.mono (Metric.ball_subset_ball (le_min hRρ.le hRtx))).of_subset_closure
      ((hcC x hx c).mono (Metric.closedBall_subset_closedBall hRtx))
      ((hgc x hx c).mono (Metric.closedBall_subset_ball hRρ)) Metric.ball_subset_closedBall
      (closure_ball (0 : ℂ) hR0.ne').symm.subset
  have hzR := Metric.sphere_subset_closedBall hz
  calc ‖G (Pi.single c z) x - ℓ₀ z‖ = ‖g c x z - ℓ₀ z‖ := by
        rw [show G (Pi.single c z) x = g c x z from heqR hzR]
    _ ≤ M₁ := hgM x hx c z (Metric.closedBall_subset_ball hRρ hzR)

end AbelianGauge
