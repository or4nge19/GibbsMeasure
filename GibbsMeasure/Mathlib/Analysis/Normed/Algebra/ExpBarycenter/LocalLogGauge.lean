/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.LocalLogMul

/-!
# The local logarithm of a gauge-transformed exponential

A gauge transformation `e^{u}`, `e^{u + v}` at the two ends of a link carries the link variable
`e^{a}` to `e^{u} e^{a} e^{-(u + v)}`. Its local logarithm is `a - v` up to a defect

`n(a, u, v) = log (e^{u} e^{a} e^{-(u + v)}) - a + v`,

which vanishes for `a = v = 0` at every `u` (the transformation `u` alone is trivial on the
identity) and is `O(‖a‖ ‖v‖)` at `u = 0` (the Baker–Campbell–Hausdorff defect). Hence
`‖n(a, u, v)‖ ≤ C ((‖a‖ + ‖v‖) ‖u‖ + ‖a‖ ‖v‖)`: the size `‖u‖` of the gauge function itself
enters only multiplied by the link variable or by the gradient `v` of the gauge function
(rs17 (51.6), value part: the nonlinear Coulomb gauge of rs17 §51.2–51.3 needs exactly this,
because `‖u‖` is not small on the scale of the link).

* `norm_sub_le_of_vanish_axes`, `norm_le_of_vanish_axes`: **an analytic map vanishing on both
  axes is bilinearly small**, `‖f(x, y) - f(x′, y′)‖ ≤ M/(4ρ²) (‖y‖ ‖x - x′‖ + ‖x′‖ ‖y - y′‖)` on
  the polydisk of radius `2 ρ`, if `‖f‖ ≤ M` on the polydisk of radius `4 ρ` (two Cauchy
  estimates in each variable, `norm_sub_le_of_ball_zero`; the argument of
  `NormedSpace.exists_norm_localLog_exp_mul_exp_sub_sub_le`, for any map);
* `NormedSpace.norm_exp_mul_exp_mul_exp_sub_one_le`:
  `‖e^{a} e^{b} e^{c} - 1‖ ≤ e^{‖a‖ + ‖b‖ + ‖c‖} - 1`;
* `NormedSpace.exists_norm_localLog_exp_mul_exp_mul_exp_neg_sub_le`: **the gauge-log defect**,
  its value bound and its Lipschitz bound in the gauge function
  `‖n(a, u, v) - n(a, u′, v′)‖ ≤ C ((‖a‖ + ‖u‖) ‖v - v′‖ + (‖a‖ + ‖v′‖) ‖u - u′‖)`;
* `NormedSpace.exists_norm_localLog_exp_mul_exp_mul_exp_mul_exp_sub_le`: **the plaquette-log
  remainder** (rs17 (51.8)), `R = log (e^{a} e^{b} e^{c} e^{d}) - (a + b + c + d)` with
  `‖R‖ ≤ C s²` and `‖R - R′‖ ≤ C s (‖a - a′‖ + ‖b - b′‖ + ‖c - c′‖ + ‖d - d′‖)` for arguments of
  norm at most `s`.
-/

@[expose] public section

open Filter Topology Metric

section Axes

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]

/-- **An analytic map vanishing on both axes is bilinearly small, with its Lipschitz bound**: if
`f` is analytic and bounded by `M` on the polydisk of radius `4 ρ` and vanishes on both axes, then
on the polydisk of radius `2 ρ`,
`‖f(x, y) - f(x′, y′)‖ ≤ M / (4 ρ²) (‖y‖ ‖x - x′‖ + ‖x′‖ ‖y - y′‖)`: a Cauchy estimate in each
variable gives `‖f(x, y)‖ ≤ M / (2 ρ) min(‖x‖, ‖y‖)`, and two more the differences. -/
theorem norm_sub_le_of_vanish_axes {f : E × F → G} {ρ M : ℝ} (hρ : 0 < ρ)
    (hf : ∀ x y, ‖x‖ < 4 * ρ → ‖y‖ < 4 * ρ → AnalyticAt ℂ f (x, y))
    (hM : ∀ x y, ‖x‖ < 4 * ρ → ‖y‖ < 4 * ρ → ‖f (x, y)‖ ≤ M)
    (hx0 : ∀ y, ‖y‖ < 4 * ρ → f (0, y) = 0) (hy0 : ∀ x, ‖x‖ < 4 * ρ → f (x, 0) = 0)
    {x x' : E} {y y' : F} (hx : ‖x‖ ≤ 2 * ρ) (hy : ‖y‖ ≤ 2 * ρ) (hx' : ‖x'‖ ≤ 2 * ρ)
    (hy' : ‖y'‖ ≤ 2 * ρ) :
    ‖f (x, y) - f (x', y')‖ ≤ M / (4 * ρ ^ 2) * (‖y‖ * ‖x - x'‖ + ‖x'‖ * ‖y - y'‖) := by
  have h4 : 0 < 4 * ρ := by positivity
  have hR : 2 * ρ = 4 * ρ / 2 := by ring
  -- the slices are analytic
  have hanx (b : F) (hb : ‖b‖ < 4 * ρ) : AnalyticOnNhd ℂ (fun a ↦ f (a, b)) (ball 0 (4 * ρ)) :=
    fun a ha ↦ AnalyticAt.comp (f := fun a : E ↦ (a, b)) (hf a b (mem_ball_zero_iff.1 ha) hb)
      (AnalyticAt.prod analyticAt_id analyticAt_const)
  have hany (a : E) (ha : ‖a‖ < 4 * ρ) : AnalyticOnNhd ℂ (fun b ↦ f (a, b)) (ball 0 (4 * ρ)) :=
    fun b hb ↦ AnalyticAt.comp (f := fun b : F ↦ (a, b)) (hf a b ha (mem_ball_zero_iff.1 hb))
      (AnalyticAt.prod analyticAt_const analyticAt_id)
  -- first estimates: one variable at a time
  have hstep₁ (a : E) (b : F) (ha : ‖a‖ < 4 * ρ) (hb : ‖b‖ ≤ 2 * ρ) :
      ‖f (a, b)‖ ≤ M / (2 * ρ) * ‖b‖ := by
    have h := norm_sub_le_of_ball_zero h4 (hany a ha) (fun z hz ↦ hM a z ha
      (mem_ball_zero_iff.1 hz)) (x := b) (y := 0) (by rw [← hR]; exact hb)
      (by rw [norm_zero]; positivity)
    rw [hy0 a ha, sub_zero, sub_zero] at h
    calc ‖f (a, b)‖ ≤ 2 * M / (4 * ρ) * ‖b‖ := h
      _ = M / (2 * ρ) * ‖b‖ := by field_simp; ring
  have hstep₂ (a : E) (b : F) (ha : ‖a‖ ≤ 2 * ρ) (hb : ‖b‖ < 4 * ρ) :
      ‖f (a, b)‖ ≤ M / (2 * ρ) * ‖a‖ := by
    have h := norm_sub_le_of_ball_zero h4 (hanx b hb) (fun z hz ↦ hM z b
      (mem_ball_zero_iff.1 hz) hb) (x := a) (y := 0) (by rw [← hR]; exact ha)
      (by rw [norm_zero]; positivity)
    rw [hx0 b hb, sub_zero, sub_zero] at h
    calc ‖f (a, b)‖ ≤ 2 * M / (4 * ρ) * ‖a‖ := h
      _ = M / (2 * ρ) * ‖a‖ := by field_simp; ring
  -- second estimates: the differences
  have hy4 : ‖y‖ < 4 * ρ := by linarith
  have hx'4 : ‖x'‖ < 4 * ρ := by linarith
  have h₁ : ‖f (x, y) - f (x', y)‖ ≤ M / (4 * ρ ^ 2) * (‖y‖ * ‖x - x'‖) := by
    have h := norm_sub_le_of_ball_zero h4 (hanx y hy4) (fun z hz ↦
      hstep₁ z y (mem_ball_zero_iff.1 hz) hy) (x := x) (y := x') (by rw [← hR]; exact hx)
      (by rw [← hR]; exact hx')
    calc ‖f (x, y) - f (x', y)‖ ≤ 2 * (M / (2 * ρ) * ‖y‖) / (4 * ρ) * ‖x - x'‖ := h
      _ = M / (4 * ρ ^ 2) * (‖y‖ * ‖x - x'‖) := by field_simp
  have h₂ : ‖f (x', y) - f (x', y')‖ ≤ M / (4 * ρ ^ 2) * (‖x'‖ * ‖y - y'‖) := by
    have h := norm_sub_le_of_ball_zero h4 (hany x' hx'4) (fun z hz ↦
      hstep₂ x' z hx' (mem_ball_zero_iff.1 hz)) (x := y) (y := y') (by rw [← hR]; exact hy)
      (by rw [← hR]; exact hy')
    calc ‖f (x', y) - f (x', y')‖ ≤ 2 * (M / (2 * ρ) * ‖x'‖) / (4 * ρ) * ‖y - y'‖ := h
      _ = M / (4 * ρ ^ 2) * (‖x'‖ * ‖y - y'‖) := by field_simp
  calc ‖f (x, y) - f (x', y')‖ ≤ ‖f (x, y) - f (x', y)‖ + ‖f (x', y) - f (x', y')‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by rw [mul_add]; exact add_le_add h₁ h₂

/-- **An analytic map vanishing on both axes is bilinearly small**:
`‖f(x, y)‖ ≤ M / (4 ρ²) ‖x‖ ‖y‖` on the polydisk of radius `2 ρ`
(`norm_sub_le_of_vanish_axes` at `x′ = 0`). -/
theorem norm_le_of_vanish_axes {f : E × F → G} {ρ M : ℝ} (hρ : 0 < ρ)
    (hf : ∀ x y, ‖x‖ < 4 * ρ → ‖y‖ < 4 * ρ → AnalyticAt ℂ f (x, y))
    (hM : ∀ x y, ‖x‖ < 4 * ρ → ‖y‖ < 4 * ρ → ‖f (x, y)‖ ≤ M)
    (hx0 : ∀ y, ‖y‖ < 4 * ρ → f (0, y) = 0) (hy0 : ∀ x, ‖x‖ < 4 * ρ → f (x, 0) = 0)
    {x : E} {y : F} (hx : ‖x‖ ≤ 2 * ρ) (hy : ‖y‖ ≤ 2 * ρ) :
    ‖f (x, y)‖ ≤ M / (4 * ρ ^ 2) * ‖x‖ * ‖y‖ := by
  have h := norm_sub_le_of_vanish_axes hρ hf hM hx0 hy0 hx hy (x' := 0) (y' := y)
    (by rw [norm_zero]; positivity) hy
  rw [hx0 y (by linarith), sub_zero, sub_zero, norm_zero, zero_mul, add_zero] at h
  calc ‖f (x, y)‖ ≤ M / (4 * ρ ^ 2) * (‖y‖ * ‖x‖) := h
    _ = M / (4 * ρ ^ 2) * ‖x‖ * ‖y‖ := by ring

end Axes

namespace NormedSpace

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- `‖e^{a} e^{b} e^{c} - 1‖ ≤ e^{‖a‖ + ‖b‖ + ‖c‖} - 1`. -/
theorem norm_exp_mul_exp_mul_exp_sub_one_le (a b c : A) :
    ‖exp a * exp b * exp c - 1‖ ≤ Real.exp (‖a‖ + ‖b‖ + ‖c‖) - 1 := by
  refine (norm_mul_sub_one_le _ _).trans ?_
  have h₁ := norm_exp_mul_exp_sub_one_le a b
  have h₂ := norm_exp_sub_one_le c
  have := mul_le_mul (show 1 + ‖exp a * exp b - 1‖ ≤ Real.exp (‖a‖ + ‖b‖) by linarith)
    (show 1 + ‖exp c - 1‖ ≤ Real.exp ‖c‖ by linarith) (by positivity) (by positivity)
  rw [Real.exp_add (‖a‖ + ‖b‖)]
  linarith

/-- `e^{u} e^{-u} = 1`. -/
theorem exp_mul_exp_neg (u : A) : exp u * exp (-u) = 1 := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  rw [← exp_add_of_commute (Commute.neg_right (Commute.refl u)), add_neg_cancel, exp_zero]

variable (A) in
/-- **The local logarithm of a gauge-transformed exponential** (rs17 (51.6), value part): there are
`ρ > 0` and `C ≥ 0`, depending on `A` only, such that for `‖a‖, ‖u‖, ‖v‖ ≤ ρ` the defect
`n(a, u, v) = log (e^{u} e^{a} e^{-(u + v)}) - a + v` obeys
`‖n(a, u, v)‖ ≤ C ((‖a‖ + ‖v‖) ‖u‖ + ‖a‖ ‖v‖)` and, for `‖u′‖, ‖v′‖ ≤ ρ`,
`‖n(a, u, v) - n(a, u′, v′)‖ ≤ C ((‖a‖ + ‖u‖) ‖v - v′‖ + (‖a‖ + ‖v′‖) ‖u - u′‖)`; moreover the
product lies in a ball about `1` on which `log` is analytic and inverse to `exp`. The proof
splits `n(a, u, v) = n(a, 0, v) + (n(a, u, v) - n(a, 0, v))`: the first term is the
Baker–Campbell–Hausdorff defect of `(a, -v)` (`exists_norm_localLog_exp_mul_exp_sub_sub_le`),
the second vanishes at `(a, v) = 0` (`e^{u} e^{-u} = 1`) and at `u = 0`
(`norm_sub_le_of_vanish_axes`). -/
theorem exists_norm_localLog_exp_mul_exp_mul_exp_neg_sub_le : ∃ ρ > 0, ∃ C ≥ 0, ∃ ρ₁ > 0,
    AnalyticOnNhd ℂ (localLog ℂ A) (ball 1 ρ₁) ∧
    ∀ a u v : A, ‖a‖ ≤ ρ → ‖u‖ ≤ ρ → ‖v‖ ≤ ρ →
      ‖exp u * exp a * exp (-(u + v)) - 1‖ < ρ₁ ∧
      exp (localLog ℂ A (exp u * exp a * exp (-(u + v)))) = exp u * exp a * exp (-(u + v)) ∧
      ‖localLog ℂ A (exp u * exp a * exp (-(u + v))) - a + v‖ ≤
        C * ((‖a‖ + ‖v‖) * ‖u‖ + ‖a‖ * ‖v‖) ∧
      ∀ u' v' : A, ‖u'‖ ≤ ρ → ‖v'‖ ≤ ρ →
        ‖(localLog ℂ A (exp u * exp a * exp (-(u + v))) - a + v) -
            (localLog ℂ A (exp u' * exp a * exp (-(u' + v'))) - a + v')‖ ≤
          C * ((‖a‖ + ‖u‖) * ‖v - v'‖ + (‖a‖ + ‖v'‖) * ‖u - u'‖) := by
  obtain ⟨ρB, hρB, CB, hCB, ρB₁, -, -, hB⟩ := exists_norm_localLog_exp_mul_exp_sub_sub_le A
  obtain ⟨ρ₁, hρ₁, han, hlog⟩ := exists_ball_localLog A
  have hl0 : 0 < Real.log (1 + ρ₁ / 2) := Real.log_pos (by linarith)
  set r : ℝ := min (ρB / 2) (Real.log (1 + ρ₁ / 2) / 16) with hr
  have hr0 : 0 < r := lt_min (by positivity) (by positivity)
  have hrB : 2 * r ≤ ρB := by
    have := min_le_left (ρB / 2) (Real.log (1 + ρ₁ / 2) / 16)
    linarith
  have hrL : 16 * r ≤ Real.log (1 + ρ₁ / 2) := by
    have := min_le_right (ρB / 2) (Real.log (1 + ρ₁ / 2) / 16)
    linarith
  set P : A → A → A → A := fun a u v ↦ exp u * exp a * exp (-(u + v)) with hP
  set Nf : A → A → A → A := fun a u v ↦ localLog ℂ A (P a u v) - a + v with hNf
  -- the product stays in the ball of the logarithm
  have hP1 (a u v : A) (ha : ‖a‖ < 4 * r) (hu : ‖u‖ < 4 * r) (hv : ‖v‖ < 4 * r) :
      ‖P a u v - 1‖ ≤ ρ₁ / 2 := by
    refine (norm_exp_mul_exp_mul_exp_sub_one_le u a (-(u + v))).trans ?_
    have huv : ‖-(u + v)‖ ≤ ‖u‖ + ‖v‖ := by rw [norm_neg]; exact norm_add_le u v
    have h16 : ‖u‖ + ‖a‖ + ‖-(u + v)‖ ≤ Real.log (1 + ρ₁ / 2) := by linarith
    have := Real.exp_le_exp.2 h16
    rw [Real.exp_log (by linarith)] at this
    linarith
  have hlogP (a u v : A) (ha : ‖a‖ < 4 * r) (hu : ‖u‖ < 4 * r) (hv : ‖v‖ < 4 * r) :
      ‖P a u v - 1‖ < ρ₁ :=
    (hP1 a u v ha hu hv).trans_lt (by linarith)
  have hNle (a u v : A) (ha : ‖a‖ < 4 * r) (hu : ‖u‖ < 4 * r) (hv : ‖v‖ < 4 * r) :
      ‖Nf a u v‖ ≤ 1 + 8 * r := by
    have h1 := (hlog _ (hlogP a u v ha hu hv)).2
    have h2 : 2 / ρ₁ * ‖P a u v - 1‖ ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one hρ₁]
      linarith [hP1 a u v ha hu hv]
    calc ‖Nf a u v‖ ≤ ‖localLog ℂ A (P a u v)‖ + ‖a‖ + ‖v‖ := by
          refine (norm_add_le _ _).trans ?_
          gcongr
          exact norm_sub_le _ _
      _ ≤ 1 + 8 * r := by linarith
  -- the second term, as a map of `((a, v), u)`
  set f : (A × A) × A → A := fun q ↦ Nf q.1.1 q.2 q.1.2 - Nf q.1.1 0 q.1.2 with hf
  have hΨ (w : A × A × A) :
      AnalyticAt ℂ (fun w : A × A × A ↦ exp w.2.1 * exp w.1 * exp (-(w.2.1 + w.2.2))) w := by
    have hexp (g : A × A × A → A) (hg : AnalyticAt ℂ g w) :
        AnalyticAt ℂ (fun w ↦ exp (g w)) w := (exp_analytic (g w)).comp hg
    have h1 : AnalyticAt ℂ (fun w : A × A × A ↦ w.2.1) w :=
      (analyticAt_fst (𝕜 := ℂ) (p := w.2)).comp (analyticAt_snd (p := w))
    have h2 : AnalyticAt ℂ (fun w : A × A × A ↦ w.1) w := analyticAt_fst
    have h4 : AnalyticAt ℂ (fun w : A × A × A ↦ w.2.2) w :=
      (analyticAt_snd (𝕜 := ℂ) (p := w.2)).comp (analyticAt_snd (p := w))
    have h3 : AnalyticAt ℂ (fun w : A × A × A ↦ -(w.2.1 + w.2.2)) w := (h1.add h4).neg
    exact ((hexp _ h1).mul (hexp _ h2)).mul (hexp _ h3)
  have hanN (g : (A × A) × A → A × A × A) (q : (A × A) × A) (hg : AnalyticAt ℂ g q)
      (hg1 : ‖(g q).1‖ < 4 * r) (hg2 : ‖(g q).2.1‖ < 4 * r) (hg3 : ‖(g q).2.2‖ < 4 * r) :
      AnalyticAt ℂ (fun q ↦ Nf (g q).1 (g q).2.1 (g q).2.2) q := by
    have hl : AnalyticAt ℂ (localLog ℂ A) (P (g q).1 (g q).2.1 (g q).2.2) :=
      han _ (by rw [mem_ball, dist_eq_norm]; exact hlogP _ _ _ hg1 hg2 hg3)
    have hPg : AnalyticAt ℂ (fun q ↦ P (g q).1 (g q).2.1 (g q).2.2) q :=
      AnalyticAt.comp (g := fun w : A × A × A ↦ exp w.2.1 * exp w.1 * exp (-(w.2.1 + w.2.2)))
        (hΨ (g q)) hg
    have h1 : AnalyticAt ℂ (fun q ↦ (g q).1) q := (analyticAt_fst (𝕜 := ℂ) (p := g q)).comp hg
    have h3 : AnalyticAt ℂ (fun q ↦ (g q).2.2) q :=
      ((analyticAt_snd (𝕜 := ℂ) (p := (g q).2)).comp (analyticAt_snd (p := g q))).comp hg
    exact ((AnalyticAt.comp (g := localLog ℂ A)
      (f := fun q ↦ P (g q).1 (g q).2.1 (g q).2.2) hl hPg).sub h1).add h3
  -- `f` is analytic and bounded on the polydisk of radius `4 r`, and vanishes on both axes
  have hfan (x : A × A) (y : A) (hx : ‖x‖ < 4 * r) (hy : ‖y‖ < 4 * r) :
      AnalyticAt ℂ f (x, y) := by
    have hx1 : ‖x.1‖ < 4 * r := (norm_fst_le x).trans_lt hx
    have hx2 : ‖x.2‖ < 4 * r := (norm_snd_le x).trans_lt hx
    have p11 : AnalyticAt ℂ (fun q : (A × A) × A ↦ q.1.1) (x, y) :=
      (analyticAt_fst (𝕜 := ℂ) (p := x)).comp (analyticAt_fst (p := (x, y)))
    have p12 : AnalyticAt ℂ (fun q : (A × A) × A ↦ q.1.2) (x, y) :=
      (analyticAt_snd (𝕜 := ℂ) (p := x)).comp (analyticAt_fst (p := (x, y)))
    have p2 : AnalyticAt ℂ (fun q : (A × A) × A ↦ q.2) (x, y) := analyticAt_snd
    have g1 : AnalyticAt ℂ (fun q : (A × A) × A ↦ (q.1.1, q.2, q.1.2)) (x, y) :=
      p11.prod (p2.prod p12)
    have g0 : AnalyticAt ℂ (fun q : (A × A) × A ↦ (q.1.1, (0 : A), q.1.2)) (x, y) :=
      p11.prod (analyticAt_const.prod p12)
    exact (hanN _ (x, y) g1 hx1 hy hx2).sub
      (hanN _ (x, y) g0 hx1 (by rw [norm_zero]; positivity) hx2)
  have hfM (x : A × A) (y : A) (hx : ‖x‖ < 4 * r) (hy : ‖y‖ < 4 * r) :
      ‖f (x, y)‖ ≤ 2 * (1 + 8 * r) := by
    have hx1 : ‖x.1‖ < 4 * r := (norm_fst_le x).trans_lt hx
    have hx2 : ‖x.2‖ < 4 * r := (norm_snd_le x).trans_lt hx
    have h1 := hNle x.1 y x.2 hx1 hy hx2
    have h2 := hNle x.1 0 x.2 hx1 (by rw [norm_zero]; positivity) hx2
    calc ‖f (x, y)‖ ≤ ‖Nf x.1 y x.2‖ + ‖Nf x.1 0 x.2‖ := norm_sub_le _ _
      _ ≤ 2 * (1 + 8 * r) := by linarith
  have hx0 (y : A) (_ : ‖y‖ < 4 * r) : f (0, y) = 0 := by
    change Nf 0 y 0 - Nf 0 0 0 = 0
    simp only [hNf, hP, exp_zero, mul_one, add_zero, neg_zero, exp_mul_exp_neg]
    exact sub_self _
  have hy0 (x : A × A) (_ : ‖x‖ < 4 * r) : f (x, 0) = 0 := sub_self _
  set M' : ℝ := 2 * (1 + 8 * r) / (4 * r ^ 2) with hM'
  have hM'0 : 0 ≤ M' := by positivity
  refine ⟨2 * r, by positivity, CB + M', by positivity, ρ₁, hρ₁, han, fun a u v ha hu hv ↦ ?_⟩
  have ha4 : ‖a‖ < 4 * r := by linarith
  have hu4 : ‖u‖ < 4 * r := by linarith
  have hv4 : ‖v‖ < 4 * r := by linarith
  have hN0 (v : A) : Nf a 0 v = localLog ℂ A (exp a * exp (-v)) - a - -v := by
    simp only [hNf, hP, exp_zero, one_mul, zero_add, sub_neg_eq_add]
  have hav (v : A) (hv : ‖v‖ ≤ 2 * r) : ‖((a, v) : A × A)‖ ≤ 2 * r := by
    rw [Prod.norm_mk]
    exact max_le ha hv
  refine ⟨hlogP a u v ha4 hu4 hv4, (hlog _ (hlogP a u v ha4 hu4 hv4)).1, ?_, fun u' v' hu' hv' ↦ ?_⟩
  · change ‖Nf a u v‖ ≤ _
    have hdec : Nf a u v = Nf a 0 v + f ((a, v), u) := by
      change Nf a u v = Nf a 0 v + (Nf a u v - Nf a 0 v)
      abel
    have h0 : ‖Nf a 0 v‖ ≤ CB * ‖a‖ * ‖v‖ := by
      have h := (hB a (-v) (by linarith) (by rw [norm_neg]; linarith)).2.2.1
      rw [hN0]
      rwa [norm_neg] at h
    have h1 := norm_le_of_vanish_axes hr0 hfan hfM hx0 hy0 (hav v hv) hu
    have h2 : ‖((a, v) : A × A)‖ ≤ ‖a‖ + ‖v‖ := by
      rw [Prod.norm_mk]
      exact max_le (by linarith [norm_nonneg v]) (by linarith [norm_nonneg a])
    have h3 : M' * ‖((a, v) : A × A)‖ * ‖u‖ ≤ M' * (‖a‖ + ‖v‖) * ‖u‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hM'0) (norm_nonneg u)
    rw [hdec]
    refine (norm_add_le _ _).trans ?_
    have h4 : 0 ≤ ‖a‖ * ‖v‖ := by positivity
    have h5 : 0 ≤ (‖a‖ + ‖v‖) * ‖u‖ := by positivity
    nlinarith [h0, h1, h3, h4, h5]
  · change ‖Nf a u v - Nf a u' v'‖ ≤ _
    have hdec : Nf a u v - Nf a u' v' =
        (Nf a 0 v - Nf a 0 v') + (f ((a, v), u) - f ((a, v'), u')) := by
      change Nf a u v - Nf a u' v' =
        (Nf a 0 v - Nf a 0 v') + ((Nf a u v - Nf a 0 v) - (Nf a u' v' - Nf a 0 v'))
      abel
    have h0 : ‖Nf a 0 v - Nf a 0 v'‖ ≤ CB * (‖a‖ * ‖v - v'‖) := by
      have h := (hB a (-v) (by linarith) (by rw [norm_neg]; linarith)).2.2.2 a (-v')
        (by linarith) (by rw [norm_neg]; linarith)
      rw [hN0, hN0]
      rw [sub_self, norm_zero, mul_zero, zero_add, neg_sub_neg, norm_sub_rev v' v] at h
      exact h
    have h1 := norm_sub_le_of_vanish_axes hr0 hfan hfM hx0 hy0 (hav v hv) hu (hav v' hv') hu'
    have h2 : ‖((a, v) : A × A) - (a, v')‖ = ‖v - v'‖ := by
      rw [Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero]
      exact max_eq_right (norm_nonneg _)
    have h3 : ‖((a, v') : A × A)‖ ≤ ‖a‖ + ‖v'‖ := by
      rw [Prod.norm_mk]
      exact max_le (by linarith [norm_nonneg v']) (by linarith [norm_nonneg a])
    rw [h2] at h1
    have h4 : M' * (‖u‖ * ‖v - v'‖ + ‖((a, v') : A × A)‖ * ‖u - u'‖) ≤
        M' * (‖u‖ * ‖v - v'‖ + (‖a‖ + ‖v'‖) * ‖u - u'‖) :=
      mul_le_mul_of_nonneg_left (add_le_add_right
        (mul_le_mul_of_nonneg_right h3 (norm_nonneg _)) _) hM'0
    rw [hdec]
    refine (norm_add_le _ _).trans ?_
    have h5 : 0 ≤ ‖a‖ * ‖v - v'‖ := by positivity
    have h6 : 0 ≤ ‖u‖ * ‖v - v'‖ := by positivity
    have h7 : 0 ≤ (‖a‖ + ‖v'‖) * ‖u - u'‖ := by positivity
    nlinarith [h0, h1, h4, h5, h6, h7]

variable (A) in
/-- **The local logarithm of a product of four exponentials, to second order, with its Lipschitz
bound** (rs17 (51.8), the plaquette-log remainder): there are `ρ > 0` and `C ≥ 0`, depending on
`A` only, such that for `s ≤ ρ` and `a, b, c, d` of norms at most `s` the remainder
`R(a, b, c, d) = log (e^{a} e^{b} e^{c} e^{d}) - (a + b + c + d)` obeys `‖R‖ ≤ C s²` and, for
`a′, b′, c′, d′` of norms at most `s`,
`‖R(a, b, c, d) - R(a′, b′, c′, d′)‖ ≤ C s (‖a - a′‖ + ‖b - b′‖ + ‖c - c′‖ + ‖d - d′‖)`; moreover
the product lies in a ball about `1` on which `log` is analytic and inverse to `exp`. The proof
writes `e^{a} e^{b} e^{c} e^{d} = e^{y} e^{z}` with `y = log (e^{a} e^{b})`,
`z = log (e^{c} e^{d})`, so that `R = n(y, z) + n(a, b) + n(c, d)` for the two-factor defect `n`
(`exists_norm_localLog_exp_mul_exp_sub_sub_le`). -/
theorem exists_norm_localLog_exp_mul_exp_mul_exp_mul_exp_sub_le : ∃ ρ > 0, ∃ C ≥ 0, ∃ ρ₁ > 0,
    AnalyticOnNhd ℂ (localLog ℂ A) (ball 1 ρ₁) ∧
    ∀ s ≤ ρ, ∀ a b c d : A, ‖a‖ ≤ s → ‖b‖ ≤ s → ‖c‖ ≤ s → ‖d‖ ≤ s →
      ‖exp a * exp b * exp c * exp d - 1‖ < ρ₁ ∧
      exp (localLog ℂ A (exp a * exp b * exp c * exp d)) = exp a * exp b * exp c * exp d ∧
      ‖localLog ℂ A (exp a * exp b * exp c * exp d) - (a + b + c + d)‖ ≤ C * s ^ 2 ∧
      ∀ a' b' c' d' : A, ‖a'‖ ≤ s → ‖b'‖ ≤ s → ‖c'‖ ≤ s → ‖d'‖ ≤ s →
        ‖(localLog ℂ A (exp a * exp b * exp c * exp d) - (a + b + c + d)) -
            (localLog ℂ A (exp a' * exp b' * exp c' * exp d') - (a' + b' + c' + d'))‖ ≤
          C * s * (‖a - a'‖ + ‖b - b'‖ + ‖c - c'‖ + ‖d - d'‖) := by
  obtain ⟨ρB, hρB, CB, hCB, ρ₁, hρ₁, han, hB⟩ := exists_norm_localLog_exp_mul_exp_sub_sub_le A
  have hρ0 : 0 < min (ρB / 4) (1 / (CB + 1)) := lt_min (by positivity) (by positivity)
  refine ⟨min (ρB / 4) (1 / (CB + 1)), hρ0, 11 * CB, by positivity, ρ₁, hρ₁, han,
    fun s hs a b c d ha hb hc hd ↦ ?_⟩
  have hs0 : 0 ≤ s := (norm_nonneg a).trans ha
  have hs4 : 4 * s ≤ ρB := by linarith [min_le_left (ρB / 4) (1 / (CB + 1))]
  have hsB : s ≤ ρB := by linarith
  have hCs : CB * s ≤ 1 := by
    have h := hs.trans (min_le_right (ρB / 4) (1 / (CB + 1)))
    calc CB * s ≤ (CB + 1) * s := by nlinarith
      _ ≤ (CB + 1) * (1 / (CB + 1)) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = 1 := by field_simp
  -- the logarithm of a pair has norm at most `3 s`
  have hpair (a b : A) (ha : ‖a‖ ≤ s) (hb : ‖b‖ ≤ s) :
      ‖localLog ℂ A (exp a * exp b)‖ ≤ 3 * s := by
    have h := (hB a b (ha.trans hsB) (hb.trans hsB)).2.2.1
    have hab : CB * ‖a‖ * ‖b‖ ≤ s :=
      calc CB * ‖a‖ * ‖b‖ ≤ CB * s * s := by gcongr
        _ ≤ 1 * s := mul_le_mul_of_nonneg_right hCs hs0
        _ = s := one_mul s
    calc ‖localLog ℂ A (exp a * exp b)‖
        = ‖(localLog ℂ A (exp a * exp b) - a - b) + a + b‖ := by congr 1; abel
      _ ≤ ‖localLog ℂ A (exp a * exp b) - a - b‖ + ‖a‖ + ‖b‖ := norm_add₃_le
      _ ≤ 3 * s := by linarith
  -- the product is `e^{y} e^{z}`
  have hprod (a b c d : A) (ha : ‖a‖ ≤ s) (hb : ‖b‖ ≤ s) (hc : ‖c‖ ≤ s) (hd : ‖d‖ ≤ s) :
      exp (localLog ℂ A (exp a * exp b)) * exp (localLog ℂ A (exp c * exp d)) =
        exp a * exp b * exp c * exp d := by
    rw [(hB a b (ha.trans hsB) (hb.trans hsB)).2.1, (hB c d (hc.trans hsB) (hd.trans hsB)).2.1,
      ← mul_assoc]
  obtain ⟨y, hy⟩ : ∃ y, y = localLog ℂ A (exp a * exp b) := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = localLog ℂ A (exp c * exp d) := ⟨_, rfl⟩
  have hy3 : ‖y‖ ≤ 3 * s := hy ▸ hpair a b ha hb
  have hz3 : ‖z‖ ≤ 3 * s := hz ▸ hpair c d hc hd
  have hP : exp y * exp z = exp a * exp b * exp c * exp d := hy ▸ hz ▸ hprod a b c d ha hb hc hd
  obtain ⟨hyz1, hyz2, hyz3, hyz4⟩ := hB y z (by linarith) (by linarith)
  have hab3 := (hB a b (ha.trans hsB) (hb.trans hsB)).2.2.1
  have hcd3 := (hB c d (hc.trans hsB) (hd.trans hsB)).2.2.1
  rw [← hy] at hab3
  rw [← hz] at hcd3
  rw [← hP]
  refine ⟨hyz1, hyz2, ?_, fun a' b' c' d' ha' hb' hc' hd' ↦ ?_⟩
  · have hdec : localLog ℂ A (exp y * exp z) - (a + b + c + d) =
        (localLog ℂ A (exp y * exp z) - y - z) + (y - a - b) + (z - c - d) := by abel
    rw [hdec]
    refine (norm_add₃_le).trans ?_
    have h1 : CB * ‖y‖ * ‖z‖ ≤ CB * (3 * s) * (3 * s) := by gcongr
    have h2 : CB * ‖a‖ * ‖b‖ ≤ CB * s * s := by gcongr
    have h3 : CB * ‖c‖ * ‖d‖ ≤ CB * s * s := by gcongr
    calc _ ≤ CB * ‖y‖ * ‖z‖ + CB * ‖a‖ * ‖b‖ + CB * ‖c‖ * ‖d‖ :=
          add_le_add (add_le_add hyz3 hab3) hcd3
      _ ≤ CB * (3 * s) * (3 * s) + CB * s * s + CB * s * s :=
          add_le_add (add_le_add h1 h2) h3
      _ = 11 * CB * s ^ 2 := by ring
  · obtain ⟨y', hy'⟩ : ∃ y', y' = localLog ℂ A (exp a' * exp b') := ⟨_, rfl⟩
    obtain ⟨z', hz'⟩ : ∃ z', z' = localLog ℂ A (exp c' * exp d') := ⟨_, rfl⟩
    have hy3' : ‖y'‖ ≤ 3 * s := hy' ▸ hpair a' b' ha' hb'
    have hz3' : ‖z'‖ ≤ 3 * s := hz' ▸ hpair c' d' hc' hd'
    have hP' : exp y' * exp z' = exp a' * exp b' * exp c' * exp d' :=
      hy' ▸ hz' ▸ hprod a' b' c' d' ha' hb' hc' hd'
    rw [← hP']
    have hab4 := (hB a b (ha.trans hsB) (hb.trans hsB)).2.2.2 a' b' (ha'.trans hsB)
      (hb'.trans hsB)
    have hcd4 := (hB c d (hc.trans hsB) (hd.trans hsB)).2.2.2 c' d' (hc'.trans hsB)
      (hd'.trans hsB)
    rw [← hy, ← hy'] at hab4
    rw [← hz, ← hz'] at hcd4
    have hyz := hyz4 y' z' (by linarith) (by linarith)
    -- the pair defects
    have hnab : ‖(y - a - b) - (y' - a' - b')‖ ≤ CB * s * (‖a - a'‖ + ‖b - b'‖) :=
      calc _ ≤ CB * (‖b‖ * ‖a - a'‖ + ‖a'‖ * ‖b - b'‖) := hab4
        _ ≤ CB * (s * ‖a - a'‖ + s * ‖b - b'‖) := by gcongr
        _ = CB * s * (‖a - a'‖ + ‖b - b'‖) := by ring
    have hncd : ‖(z - c - d) - (z' - c' - d')‖ ≤ CB * s * (‖c - c'‖ + ‖d - d'‖) :=
      calc _ ≤ CB * (‖d‖ * ‖c - c'‖ + ‖c'‖ * ‖d - d'‖) := hcd4
        _ ≤ CB * (s * ‖c - c'‖ + s * ‖d - d'‖) := by gcongr
        _ = CB * s * (‖c - c'‖ + ‖d - d'‖) := by ring
    -- the logarithms of the pairs are `2`-Lipschitz
    have hyy : ‖y - y'‖ ≤ 2 * (‖a - a'‖ + ‖b - b'‖) := by
      have h0 : 0 ≤ ‖a - a'‖ + ‖b - b'‖ := by positivity
      calc ‖y - y'‖ = ‖(a - a') + (b - b') + ((y - a - b) - (y' - a' - b'))‖ := by
            congr 1; abel
        _ ≤ ‖a - a'‖ + ‖b - b'‖ + ‖(y - a - b) - (y' - a' - b')‖ := norm_add₃_le
        _ ≤ ‖a - a'‖ + ‖b - b'‖ + 1 * (‖a - a'‖ + ‖b - b'‖) :=
            add_le_add le_rfl (hnab.trans (mul_le_mul_of_nonneg_right hCs h0))
        _ = 2 * (‖a - a'‖ + ‖b - b'‖) := by ring
    have hzz : ‖z - z'‖ ≤ 2 * (‖c - c'‖ + ‖d - d'‖) := by
      have h0 : 0 ≤ ‖c - c'‖ + ‖d - d'‖ := by positivity
      calc ‖z - z'‖ = ‖(c - c') + (d - d') + ((z - c - d) - (z' - c' - d'))‖ := by
            congr 1; abel
        _ ≤ ‖c - c'‖ + ‖d - d'‖ + ‖(z - c - d) - (z' - c' - d')‖ := norm_add₃_le
        _ ≤ ‖c - c'‖ + ‖d - d'‖ + 1 * (‖c - c'‖ + ‖d - d'‖) :=
            add_le_add le_rfl (hncd.trans (mul_le_mul_of_nonneg_right hCs h0))
        _ = 2 * (‖c - c'‖ + ‖d - d'‖) := by ring
    have hnyz : ‖(localLog ℂ A (exp y * exp z) - y - z) -
        (localLog ℂ A (exp y' * exp z') - y' - z')‖ ≤
          CB * (3 * s * (2 * (‖a - a'‖ + ‖b - b'‖)) + 3 * s * (2 * (‖c - c'‖ + ‖d - d'‖))) :=
      calc _ ≤ CB * (‖z‖ * ‖y - y'‖ + ‖y'‖ * ‖z - z'‖) := hyz
        _ ≤ _ := by gcongr
    have hdec : (localLog ℂ A (exp y * exp z) - (a + b + c + d)) -
        (localLog ℂ A (exp y' * exp z') - (a' + b' + c' + d')) =
          ((localLog ℂ A (exp y * exp z) - y - z) - (localLog ℂ A (exp y' * exp z') - y' - z')) +
            ((y - a - b) - (y' - a' - b')) + ((z - c - d) - (z' - c' - d')) := by abel
    rw [hdec]
    have h0 : 0 ≤ CB * s * (‖a - a'‖ + ‖b - b'‖ + ‖c - c'‖ + ‖d - d'‖) := by positivity
    calc _ ≤ _ := norm_add₃_le
      _ ≤ CB * (3 * s * (2 * (‖a - a'‖ + ‖b - b'‖)) + 3 * s * (2 * (‖c - c'‖ + ‖d - d'‖))) +
            CB * s * (‖a - a'‖ + ‖b - b'‖) + CB * s * (‖c - c'‖ + ‖d - d'‖) :=
          add_le_add (add_le_add hnyz hnab) hncd
      _ = 7 * (CB * s * (‖a - a'‖ + ‖b - b'‖ + ‖c - c'‖ + ‖d - d'‖)) := by ring
      _ ≤ 11 * (CB * s * (‖a - a'‖ + ‖b - b'‖ + ‖c - c'‖ + ‖d - d'‖)) := by linarith
      _ = 11 * CB * s * (‖a - a'‖ + ‖b - b'‖ + ‖c - c'‖ + ‖d - d'‖) := by ring

end NormedSpace
