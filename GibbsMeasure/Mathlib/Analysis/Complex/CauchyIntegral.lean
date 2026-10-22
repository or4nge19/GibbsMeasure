/-
Copyright (c) 2026 Anthropic, PBC, Axiomatic_AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.MellinTransform

/-!
# Shifting a vertical line integral across a pole-free strip

Let `f : ℂ → E` be continuous on the closed strip `a ≤ re z ≤ b` and complex differentiable in
the open strip off a countable set. Cauchy's theorem on the rectangles `[a, b] × [-R, R]` says
that the two horizontal sides of the rectangle converge to `I` times the difference of the two
vertical line integrals, with no decay hypothesis at all. The line `re = a` therefore moves to
`re = b` as soon as the horizontal sides tend to `0`, or merely become arbitrarily small along
some sequence `R → ∞`. This file proves the shift in three forms: horizontal interval integrals
vanishing at `±∞`; `f → 0` uniformly in the closed strip as `|im z| → ∞`; and an integrable
majorant of `f` on the vertical lines, with no decay hypothesis on the majorant itself. These are
the contour moves of Mellin–Barnes integrals.

This is a port, generalized to `E`-valued functions holomorphic off a countable set and to
majorants that need not tend to `0`, of `Zeta23.WeilEF.vertical_line_shift` from
anthropics/formal-math, `zeta23/Zeta23/WeilEF/VerticalLine.lean` at commit `e1a4e650`
(Copyright (c) 2026 Anthropic, PBC; Apache 2.0).

## Main statements

* `Complex.tendsto_intervalIntegral_add_mul_I_sub_intervalIntegral_sub_mul_I`: the horizontal
  sides of the rectangles `[a, b] × [-R, R]` converge to `I • (∫ f (b + t I) - ∫ f (a + t I))`.
* `Complex.integral_add_mul_I_eq_of_tendsto_intervalIntegral`: the shift when the horizontal
  interval integrals tend to `0` at `±∞`.
* `Complex.tendsto_intervalIntegral_add_mul_I_of_tendsto`: the horizontal sides vanish when
  `f → 0` uniformly in the closed strip as `|im z| → ∞`.
* `Complex.integral_add_mul_I_eq_of_tendsto`: the shift under that uniform decay.
* `Complex.integral_add_mul_I_eq_of_norm_le`: the shift under an integrable majorant on the
  vertical lines of the closed strip.

## Implementation notes

* No statement needs `CompleteSpace E`: when `E` is not complete, every Bochner and interval
  integral here is the junk value `0`, and each statement reduces to `0 = 0` or `0 → 0`.
* `a ≤ b` is forced in this closed-strip form: for `a > b` the strip hypotheses are vacuous and
  every conclusion fails for some `f`.
* Integrability on a vertical line is Mathlib's `Complex.VerticalIntegrable`, the only reason
  `Mathlib.Analysis.MellinTransform` is imported. Upstream, these statements go to a new file
  importing both modules, not into `Mathlib/Analysis/Complex/CauchyIntegral.lean`.

## Provenance

Ported from or4nge19/DeSitterObservers `3e2b731`,
`DeSitterObservers/ToMathlib/Analysis/Complex/CauchyIntegral.lean`. DSO's
`Differentiable.eq_of_forall_ofReal_eq` (identity theorem on the real points of `ℂ^ι`) is not
part of the contour shift and is not ported. The horizontal shift of the carrier,
`Complex.integral_add_mul_I_eq` in `ContourShift.lean`, is the rotated form of
`Complex.integral_add_mul_I_eq_of_norm_le`.
-/

public section

open Filter Set MeasureTheory Topology intervalIntegral

namespace Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Cauchy's theorem on tall rectangles.** By
**`Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable`** on
`[a, b] × [-R, R]` the horizontal sides equal `I` times the vertical sides, and the vertical
sides converge to the line integrals by integrability. No decay of `f` is assumed: this is the
exact defect that every vertical contour shift has to kill. -/
theorem tendsto_intervalIntegral_add_mul_I_sub_intervalIntegral_sub_mul_I {f : ℂ → E}
    {a b : ℝ} {s : Set ℂ} (hab : a ≤ b) (hs : s.Countable)
    (Hc : ContinuousOn f (re ⁻¹' Icc a b))
    (Hd : ∀ z ∈ re ⁻¹' Ioo a b \ s, DifferentiableAt ℂ f z)
    (ha : VerticalIntegrable f a) (hb : VerticalIntegrable f b) :
    Tendsto (fun R : ℝ ↦ (∫ x in a..b, f (x + R * I)) - ∫ x in a..b, f (x - R * I)) atTop
      (𝓝 (I • ((∫ t : ℝ, f (b + t * I)) - ∫ t : ℝ, f (a + t * I)))) := by
  have hV (σ : ℝ) (hσ : Integrable fun y : ℝ ↦ f (σ + y * I)) :
      Tendsto (fun R : ℝ ↦ ∫ y in -R..R, f (σ + y * I)) atTop (𝓝 (∫ t : ℝ, f (σ + t * I))) :=
    intervalIntegral_tendsto_integral hσ tendsto_neg_atTop_atBot tendsto_id
  refine (((hV b hb).sub (hV a ha)).const_smul I).congr fun R ↦ ?_
  have H := integral_boundary_rect_eq_zero_of_differentiable_on_off_countable f
    ⟨a, -R⟩ ⟨b, R⟩ s hs (Hc.mono fun z hz ↦ by simpa [uIcc_of_le hab] using hz.1)
    (fun z hz ↦ Hd z ⟨by simpa [min_eq_left hab, max_eq_right hab] using hz.1.1, hz.2⟩)
  dsimp only at H
  simp only [ofReal_neg, neg_mul, ← sub_eq_add_neg] at H
  rw [smul_sub, ← sub_eq_zero, ← H]
  abel

/-- **Vertical contour shift.** Cauchy's theorem on the rectangles `[a, b] × [-R, R]`
(**`Complex.tendsto_intervalIntegral_add_mul_I_sub_intervalIntegral_sub_mul_I`**) moves the line
`re = a` to `re = b` once the horizontal sides vanish as `R → ±∞`. No `CompleteSpace E` is
needed: when `E` is not complete, both sides are the junk value `0` of the Bochner integral. -/
theorem integral_add_mul_I_eq_of_tendsto_intervalIntegral {f : ℂ → E} {a b : ℝ} {s : Set ℂ}
    (hab : a ≤ b) (hs : s.Countable) (Hc : ContinuousOn f (re ⁻¹' Icc a b))
    (Hd : ∀ z ∈ re ⁻¹' Ioo a b \ s, DifferentiableAt ℂ f z)
    (ha : VerticalIntegrable f a) (hb : VerticalIntegrable f b)
    (htop : Tendsto (fun T : ℝ ↦ ∫ x in a..b, f (x + T * I)) atTop (𝓝 0))
    (hbot : Tendsto (fun T : ℝ ↦ ∫ x in a..b, f (x + T * I)) atBot (𝓝 0)) :
    ∫ t : ℝ, f (a + t * I) = ∫ t : ℝ, f (b + t * I) := by
  have h0 : Tendsto (fun R : ℝ ↦ (∫ x in a..b, f (x + R * I)) - ∫ x in a..b, f (x - R * I))
      atTop (𝓝 (0 - 0)) :=
    (htop.sub (hbot.comp tendsto_neg_atTop_atBot)).congr fun R ↦ by
      simp only [Function.comp_apply, ofReal_neg, neg_mul, ← sub_eq_add_neg]
  have h := tendsto_nhds_unique
    (tendsto_intervalIntegral_add_mul_I_sub_intervalIntegral_sub_mul_I hab hs Hc Hd ha hb) h0
  rw [sub_zero, smul_eq_zero] at h
  exact (h.resolve_left I_ne_zero |> sub_eq_zero.1).symm

/-- Uniform decay of `f` in the closed strip as `|im z| → ∞` (the closed-strip form of the
filter of **`PhragmenLindelof.vertical_strip`**) kills the horizontal sides as `|T| → ∞`: the side
at height `T` is at most `(b - a) sup ‖f‖` over the segment. -/
theorem tendsto_intervalIntegral_add_mul_I_of_tendsto {f : ℂ → E} {a b : ℝ} (hab : a ≤ b)
    (hf : Tendsto f (comap (_root_.abs ∘ im) atTop ⊓ 𝓟 (re ⁻¹' Icc a b)) (𝓝 0)) :
    Tendsto (fun T : ℝ ↦ ∫ x in a..b, f (x + T * I)) (comap _root_.abs atTop) (𝓝 0) := by
  refine NormedAddGroup.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  have hδ : 0 < ε / (b - a + 1) := div_pos hε (by linarith)
  have hev := NormedAddGroup.tendsto_nhds_zero.1 hf _ hδ
  rw [eventually_inf_principal, eventually_comap] at hev
  refine eventually_comap.2 (hev.mono fun y hy T hT ↦ ?_)
  have hle : ‖∫ x in a..b, f (x + T * I)‖ ≤ ε / (b - a + 1) * |b - a| :=
    norm_integral_le_of_norm_le_const fun x hx ↦ by
      rw [uIoc_of_le hab] at hx
      refine (hy (x + T * I) (by simpa using hT) ?_).le
      simpa using Ioc_subset_Icc_self hx
  refine hle.trans_lt ?_
  rw [abs_of_nonneg (sub_nonneg.2 hab), div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
  nlinarith

/-- The contour shift under uniform decay of `f` in the closed strip as `|im z| → ∞`: the
horizontal sides vanish (**`Complex.tendsto_intervalIntegral_add_mul_I_of_tendsto`**). -/
theorem integral_add_mul_I_eq_of_tendsto {f : ℂ → E} {a b : ℝ} {s : Set ℂ}
    (hab : a ≤ b) (hs : s.Countable) (Hc : ContinuousOn f (re ⁻¹' Icc a b))
    (Hd : ∀ z ∈ re ⁻¹' Ioo a b \ s, DifferentiableAt ℂ f z)
    (ha : VerticalIntegrable f a) (hb : VerticalIntegrable f b)
    (hf : Tendsto f (comap (_root_.abs ∘ im) atTop ⊓ 𝓟 (re ⁻¹' Icc a b)) (𝓝 0)) :
    ∫ t : ℝ, f (a + t * I) = ∫ t : ℝ, f (b + t * I) := by
  have hcomap := tendsto_intervalIntegral_add_mul_I_of_tendsto hab hf
  exact integral_add_mul_I_eq_of_tendsto_intervalIntegral hab hs Hc Hd ha hb
    (hcomap.comp (tendsto_comap_iff.2 tendsto_abs_atTop_atTop))
    (hcomap.comp (tendsto_comap_iff.2 tendsto_abs_atBot_atTop))

/-- The contour shift under an integrable majorant `φ` of `f` on every vertical line of the closed
strip (no decay of `φ` itself is assumed): line integrability comes from `φ`, and since
`φ(T) + φ(-T)` is integrable it is frequently small as `T → ∞`, which kills the horizontal sides
along a sequence. -/
theorem integral_add_mul_I_eq_of_norm_le {f : ℂ → E} {a b : ℝ} {s : Set ℂ} (hab : a ≤ b)
    (hs : s.Countable) (Hc : ContinuousOn f (re ⁻¹' Icc a b))
    (Hd : ∀ z ∈ re ⁻¹' Ioo a b \ s, DifferentiableAt ℂ f z) {φ : ℝ → ℝ} (hφ : Integrable φ)
    (hbound : ∀ σ ∈ Icc a b, ∀ t : ℝ, ‖f (σ + t * I)‖ ≤ φ t) :
    ∫ t : ℝ, f (a + t * I) = ∫ t : ℝ, f (b + t * I) := by
  have hline (σ : ℝ) (hσ : σ ∈ Icc a b) : Integrable fun t : ℝ ↦ f (σ + t * I) :=
    hφ.mono' (Hc.comp_continuous (by fun_prop) fun t ↦ by simpa using hσ).aestronglyMeasurable
      (.of_forall (hbound σ hσ))
  have hD := tendsto_intervalIntegral_add_mul_I_sub_intervalIntegral_sub_mul_I hab hs Hc Hd
    (hline a ⟨le_rfl, hab⟩) (hline b ⟨hab, le_rfl⟩)
  set Λ := (∫ t : ℝ, f (b + t * I)) - ∫ t : ℝ, f (a + t * I)
  -- the horizontal sides are bounded by the majorant at height `±R`
  have hside (R : ℝ) :
      ‖(∫ x in a..b, f (x + R * I)) - ∫ x in a..b, f (x - R * I)‖ ≤
        (b - a) * (φ R + φ (-R)) := by
    have h1 : ‖∫ x in a..b, f (x + R * I)‖ ≤ φ R * |b - a| :=
      norm_integral_le_of_norm_le_const fun x hx ↦ by
        rw [uIoc_of_le hab] at hx
        exact hbound x (Ioc_subset_Icc_self hx) R
    have h2 : ‖∫ x in a..b, f (x - R * I)‖ ≤ φ (-R) * |b - a| :=
      norm_integral_le_of_norm_le_const fun x hx ↦ by
        rw [uIoc_of_le hab] at hx
        simpa only [ofReal_neg, neg_mul, ← sub_eq_add_neg] using
          hbound x (Ioc_subset_Icc_self hx) (-R)
    rw [abs_of_nonneg (sub_nonneg.2 hab)] at h1 h2
    linarith [norm_sub_le (∫ x in a..b, f (x + R * I)) (∫ x in a..b, f (x - R * I))]
  -- an integrable function is frequently small at `+∞`, since constants are not integrable on
  -- `Ioi M`
  have hfreq (ε : ℝ) (hε : 0 < ε) : ∃ᶠ R in atTop, (b - a) * (φ R + φ (-R)) < ε := by
    intro h
    obtain ⟨M, hM⟩ := eventually_atTop.1 h
    have hint : IntegrableOn (fun _ : ℝ ↦ ε) (Ioi M) := by
      refine ((hφ.add hφ.comp_neg).const_mul (b - a)).integrableOn.mono'
        aestronglyMeasurable_const ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_pos hε]
      exact not_lt.1 (hM t ht.le)
    rw [integrableOn_const_iff] at hint
    simp [hε.ne'] at hint
  have hΛ : ‖I • Λ‖ = 0 := by
    refine le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_) (norm_nonneg _)
    obtain ⟨R, hR, hRΛ⟩ := ((hfreq _ (half_pos hε)).and_eventually
      (Metric.tendsto_nhds.1 hD _ (half_pos hε))).exists
    rw [dist_eq_norm, norm_sub_rev] at hRΛ
    linarith [norm_le_norm_add_norm_sub' (I • Λ)
      ((∫ x in a..b, f (x + R * I)) - ∫ x in a..b, f (x - R * I)), hside R]
  rw [norm_smul, norm_I, one_mul, norm_eq_zero, sub_eq_zero] at hΛ
  exact hΛ.symm

end Complex
