/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Analytic.LinearizingMapConj
public import GibbsMeasure.Mathlib.Analysis.Analytic.LinearizingMapRange
public import GibbsMeasure.Mathlib.Analysis.Analytic.LinearizingMapSpecMem

/-!
# The linearising change on the real points of a constrained subspace

For a constraint `F` with a right inverse `h` of `F'(0)`, the change `χ(x) = x - h D(x)` of
`linearizingMap_spec_of_fderiv` is a chart of the real points near `0` of a closed subspace `𝒮`
which `F'(0)`, `F` and `h` respect, and `F(χ(x)) = F'(0) x`. So it identifies the real points of
`ker F'(0)` with those of the zero set of `F`, also inside the kernel of a linear map `ℓ` with
`ℓ h = 0`. T. Bałaban, CMP 102 (1985), 277, Proposition 3, (47), (48), pp. 285, 289; there `ℓ = 0`
is the Landau gauge condition of (42).

* `linearizingMap_real_chart_of_fderiv`: the chart, every value of `F`;
* `linearizingMap_slice_of_fderiv`: the constrained slice.
-/

@[expose] public section

open Metric

variable {E Y Z : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y] [NormedAddCommGroup Z]
  [NormedSpace ℂ Z]

/-- **The linearising change as a chart of the real points**: let `F` be analytic and bounded by `M`
on the ball of radius `ρ`, `F 0 = 0`, `F'(0) h = 1`, `‖h‖ ≤ η`, `K = 24 M / ρ²`, and let the
isometries `σ`, `s` satisfy `F (σ z) = s (F z)` and `h (s w) = σ (h w)`. Let `𝒮`, `𝒮'` be subspaces
with `F'(0)`, `F` from `𝒮` to `𝒮'` and `h` from `𝒮'` to `𝒮`, `𝒮'` closed. For
`8 r ≤ min (min (ρ/8) (1/(4 K η + 1))) (1/(8 K η + 1))` the change `χ(x) = x - h D(x)` is analytic
on the ball of radius `r`, where `D` maps `𝒮` to `𝒮'`; it maps the real points of `𝒮` in the ball to
real points of `𝒮`, with `F (χ x) = F'(0) x` and `‖χ x‖ ≤ 2 ‖x‖`; and every real point `y` of `𝒮` in
the ball is `χ x` for a real `x` of `𝒮` with `F'(0) x = F y` and `‖x‖ ≤ 2 ‖y‖`. -/
theorem linearizingMap_real_chart_of_fderiv (h : Y →L[ℂ] E) {F : E → Y} {ρ M η r : ℝ} (hρ : 0 < ρ)
    (hF : AnalyticOnNhd ℂ F (ball 0 ρ)) (hM : ∀ z ∈ ball (0 : E) ρ, ‖F z‖ ≤ M) (hF0 : F 0 = 0)
    (hFh : ∀ w, fderiv ℂ F 0 (h w) = w) (hη : ‖h‖ ≤ η)
    (hr : 8 * r ≤ min (min (ρ / 8) (1 / (4 * (24 * M / ρ ^ 2) * η + 1)))
      (1 / (4 * η * (2 * (24 * M / ρ ^ 2)) + 1)))
    (σ : E →L[ℝ] E) (s : Y →L[ℝ] Y) (hσ : ∀ x, ‖σ x‖ = ‖x‖) (hs : ∀ y, ‖s y‖ = ‖y‖)
    (hFσ : ∀ z ∈ ball (0 : E) ρ, F (σ z) = s (F z)) (hhσ : ∀ w, h (s w) = σ (h w))
    {𝒮 : Submodule ℂ E} {𝒮' : Submodule ℂ Y} (h𝒮' : IsClosed (𝒮' : Set Y))
    (hF1𝒮 : ∀ v ∈ 𝒮, fderiv ℂ F 0 v ∈ 𝒮') (hF𝒮 : ∀ v ∈ 𝒮, v ∈ ball (0 : E) ρ → F v ∈ 𝒮')
    (hh𝒮 : ∀ w ∈ 𝒮', h w ∈ 𝒮) :
    let D := linearizingMap (fun z ↦ F z - fderiv ℂ F 0 z) h
    let χ := fun x ↦ x - h (D x)
    AnalyticOnNhd ℂ D (ball 0 r) ∧ AnalyticOnNhd ℂ χ (ball 0 r) ∧
    (∀ x ∈ ball (0 : E) r, x ∈ 𝒮 → D x ∈ 𝒮') ∧
    (∀ x ∈ ball (0 : E) r, x ∈ 𝒮 → σ x = x →
      χ x ∈ 𝒮 ∧ σ (χ x) = χ x ∧ F (χ x) = fderiv ℂ F 0 x ∧ ‖χ x‖ ≤ 2 * ‖x‖) ∧
    ∀ y ∈ ball (0 : E) r, y ∈ 𝒮 → σ y = y →
      ∃ x ∈ 𝒮, σ x = x ∧ fderiv ℂ F 0 x = F y ∧ ‖x‖ ≤ 2 * ‖y‖ ∧ χ x = y := by
  intro D₀ χ
  obtain ⟨hDan, hD⟩ := linearizingMap_spec_of_fderiv h hρ hF hM hF0 hFh hη
  have hmem := fun {B : E} hB ↦ linearizingMap_mem_of_spec_of_fderiv h hρ hF hM hF0 hFh hη
    (B := B) hB (S := (𝒮' : Set Y)) h𝒮' 𝒮'.zero_mem
  have hconj := fun {B : E} hB ↦ linearizingMap_conj_of_fderiv h hρ hF hM hF0 hFh hη σ s hσ hs hFσ
    hhσ (B := B) hB
  have hrange := fun {c : ℝ} hc {A₀ : E} hA₀ ↦ exists_unique_sub_linearizingMap_eq_of_fderiv h hρ hF
    hM hF0 hFh hη (c := c) hc (A₀ := A₀) hA₀
  have hM0 : 0 ≤ M := nonneg_of_forall_mem_ball_zero hρ hM
  have hη0 : 0 ≤ η := (norm_nonneg h).trans hη
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 24 * M / ρ ^ 2 := ⟨_, rfl⟩
  rw [← hK] at hDan hD hmem hconj hrange hr
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  obtain ⟨D, hDd⟩ : ∃ D : E → Y, D = linearizingMap (fun z ↦ F z - fderiv ℂ F 0 z) h := ⟨_, rfl⟩
  have hχ (x : E) : χ x = x - h (D x) := by rw [hDd]
  rw [← hDd] at hDan hD hmem hconj hrange
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = min (min (ρ / 8) (1 / (4 * K * η + 1)))
    (1 / (4 * η * (2 * K) + 1)) := ⟨_, rfl⟩
  rw [← hβ] at hr hrange
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = min (ρ / 8) (1 / (4 * K * η + 1)) := ⟨_, rfl⟩
  rw [← ht] at hDan hD hmem hconj
  have hβt : β ≤ t := by rw [hβ, ht]; exact min_le_left _ _
  have htρ : t ≤ ρ / 8 := by rw [ht]; exact min_le_left _ _
  have hβη : 4 * η * (2 * K) * β ≤ 1 := by
    have h1 : β ≤ 1 / (4 * η * (2 * K) + 1) := by rw [hβ]; exact min_le_right _ _
    have h2 : 0 ≤ 4 * η * (2 * K) := by positivity
    have h3 := (le_div_iff₀ (by positivity)).1 h1
    rcases le_or_gt 0 β with h4 | h4
    · linarith
    · exact (mul_nonpos_of_nonneg_of_nonpos h2 h4.le).trans zero_le_one
  have hadd (x y : E) (hx : σ x = x) (hy : σ y = y) : σ (x - y) = x - y := by rw [map_sub, hx, hy]
  -- the correction is at most half of the field
  have hhD (x : E) (hx : ‖x‖ ≤ β) (hxt : ‖x‖ < t) : ‖h (D x)‖ ≤ 1 / 2 * ‖x‖ := by
    have h1 := (hD x (mem_ball_zero_iff.2 hxt)).2.1
    calc ‖h (D x)‖ ≤ η * ‖D x‖ := h.le_of_opNorm_le hη _
      _ ≤ η * (2 * K * ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left h1 hη0
      _ = η * (2 * K) * ‖x‖ * ‖x‖ := by ring
      _ ≤ η * (2 * K) * β * ‖x‖ := by gcongr
      _ ≤ 1 / 2 * ‖x‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  -- `D` maps `𝒮` to `𝒮'`
  have hD𝒮 (x : E) (hx : ‖x‖ < t) (hx𝒮 : x ∈ 𝒮) : D x ∈ 𝒮' := by
    refine hmem (mem_ball_zero_iff.2 hx) fun X hX _ hXρ ↦ ?_
    have h1 : x - h X ∈ 𝒮 := 𝒮.sub_mem hx𝒮 (hh𝒮 X hX)
    exact 𝒮'.sub_mem (hF𝒮 _ h1 (mem_ball_zero_iff.2 (by linarith))) (hF1𝒮 _ h1)
  refine ⟨?_, ?_, fun x hx hx𝒮 ↦ ?_, fun x hx hx𝒮 hxσ ↦ ?_, fun y hy hy𝒮 hyσ ↦ ?_⟩
  · intro x hx
    have hx' := mem_ball_zero_iff.1 hx
    have hx0 := norm_nonneg x
    change AnalyticAt ℂ (linearizingMap (fun z ↦ F z - fderiv ℂ F 0 z) h) x
    rw [← hDd]
    exact hDan x (mem_ball_zero_iff.2 (by linarith))
  · intro x hx
    have hx' := mem_ball_zero_iff.1 hx
    have hx0 := norm_nonneg x
    have h1 := hDan x (mem_ball_zero_iff.2 (by linarith))
    have h2 : χ = fun x ↦ x - h (D x) := funext hχ
    rw [h2]
    exact analyticAt_id.sub ((h.analyticAt _).comp h1)
  · have hx' := mem_ball_zero_iff.1 hx
    have hx0 := norm_nonneg x
    change linearizingMap (fun z ↦ F z - fderiv ℂ F 0 z) h x ∈ 𝒮'
    rw [← hDd]
    exact hD𝒮 x (by linarith) hx𝒮
  · have hx' := mem_ball_zero_iff.1 hx
    have hxn := norm_nonneg x
    have hxt : ‖x‖ < t := by linarith
    have h1 := hD x (mem_ball_zero_iff.2 hxt)
    have h2 : σ (h (D x)) = h (D x) := by
      rw [← hhσ, ← hconj (mem_ball_zero_iff.2 hxt), hxσ]
    rw [hχ]
    refine ⟨𝒮.sub_mem hx𝒮 (hh𝒮 _ (hD𝒮 x hxt hx𝒮)), hadd _ _ hxσ h2, h1.1, ?_⟩
    have h3 := hhD x (by linarith) hxt
    have h4 := norm_sub_le x (h (D x))
    linarith
  · have hy' := mem_ball_zero_iff.1 hy
    have hyn := norm_nonneg y
    obtain ⟨x, hxn, hxy, hu⟩ := hrange (c := β / 72) (by linarith) (A₀ := y) (by linarith)
    have hx0 := norm_nonneg x
    have hxt : ‖x‖ < t := by linarith
    have h1 := hD x (mem_ball_zero_iff.2 hxt)
    have hFx : fderiv ℂ F 0 x = F y := by rw [← h1.1, hxy]
    -- the preimage is `y + h (F y - F'(0) y)`
    have hDx : D x = F y - fderiv ℂ F 0 y := by
      have h2 := congrArg (fderiv ℂ F 0) hxy
      rw [map_sub, hFh, hFx] at h2
      rw [← h2, sub_sub_cancel]
    have hxe : x = y + h (D x) := (sub_eq_iff_eq_add).1 hxy
    have hx𝒮 : x ∈ 𝒮 := by
      rw [hxe]
      refine 𝒮.add_mem hy𝒮 (hh𝒮 _ ?_)
      rw [hDx]
      exact 𝒮'.sub_mem (hF𝒮 _ hy𝒮 (mem_ball_zero_iff.2 (by linarith))) (hF1𝒮 _ hy𝒮)
    have hxσ : σ x = x := by
      refine hu (σ x) (by rw [hσ]; exact hxn.le) ?_
      rw [hconj (mem_ball_zero_iff.2 hxt), hhσ, ← map_sub, hxy, hyσ]
    refine ⟨x, hx𝒮, hxσ, hFx, ?_, (hχ x).trans hxy⟩
    have h3 := hhD x (by linarith) hxt
    have h4 : ‖x‖ ≤ ‖y‖ + ‖h (D x)‖ := by
      conv_lhs => rw [hxe]
      exact norm_add_le _ _
    linarith

/-- **The chart of the constrained slice on its real points**: in the situation of
`linearizingMap_real_chart_of_fderiv` let `ℓ h = 0`. The change `χ` maps the real points of
`𝒮 ∩ ker F'(0) ∩ ker ℓ` in the ball of radius `r` to real points of `𝒮 ∩ {F = 0} ∩ ker ℓ`, and every
such point `y` of the ball is `χ x` for such an `x` with `‖x‖ ≤ 2 ‖y‖`. -/
theorem linearizingMap_slice_of_fderiv (h : Y →L[ℂ] E) {F : E → Y} {ρ M η r : ℝ} (hρ : 0 < ρ)
    (hF : AnalyticOnNhd ℂ F (ball 0 ρ)) (hM : ∀ z ∈ ball (0 : E) ρ, ‖F z‖ ≤ M) (hF0 : F 0 = 0)
    (hFh : ∀ w, fderiv ℂ F 0 (h w) = w) (hη : ‖h‖ ≤ η)
    (hr : 8 * r ≤ min (min (ρ / 8) (1 / (4 * (24 * M / ρ ^ 2) * η + 1)))
      (1 / (4 * η * (2 * (24 * M / ρ ^ 2)) + 1)))
    (σ : E →L[ℝ] E) (s : Y →L[ℝ] Y) (hσ : ∀ x, ‖σ x‖ = ‖x‖) (hs : ∀ y, ‖s y‖ = ‖y‖)
    (hFσ : ∀ z ∈ ball (0 : E) ρ, F (σ z) = s (F z)) (hhσ : ∀ w, h (s w) = σ (h w))
    {𝒮 : Submodule ℂ E} {𝒮' : Submodule ℂ Y} (h𝒮' : IsClosed (𝒮' : Set Y))
    (hF1𝒮 : ∀ v ∈ 𝒮, fderiv ℂ F 0 v ∈ 𝒮') (hF𝒮 : ∀ v ∈ 𝒮, v ∈ ball (0 : E) ρ → F v ∈ 𝒮')
    (hh𝒮 : ∀ w ∈ 𝒮', h w ∈ 𝒮) (ℓ : E →L[ℂ] Z) (hℓ : ∀ w, ℓ (h w) = 0) :
    let χ := fun x ↦ x - h (linearizingMap (fun z ↦ F z - fderiv ℂ F 0 z) h x)
    AnalyticOnNhd ℂ χ (ball 0 r) ∧
    (∀ x ∈ ball (0 : E) r, x ∈ 𝒮 → σ x = x → fderiv ℂ F 0 x = 0 → ℓ x = 0 →
      χ x ∈ 𝒮 ∧ σ (χ x) = χ x ∧ F (χ x) = 0 ∧ ℓ (χ x) = 0 ∧ ‖χ x‖ ≤ 2 * ‖x‖) ∧
    ∀ y ∈ ball (0 : E) r, y ∈ 𝒮 → σ y = y → F y = 0 → ℓ y = 0 →
      ∃ x ∈ 𝒮, σ x = x ∧ fderiv ℂ F 0 x = 0 ∧ ℓ x = 0 ∧ ‖x‖ ≤ 2 * ‖y‖ ∧ χ x = y := by
  intro χ
  obtain ⟨-, h1, -, h2, h3⟩ := linearizingMap_real_chart_of_fderiv h hρ hF hM hF0 hFh hη hr σ s
    hσ hs hFσ hhσ h𝒮' hF1𝒮 hF𝒮 hh𝒮
  have hℓχ (x : E) : ℓ (χ x) = ℓ x := by
    change ℓ (x - h _) = _
    rw [map_sub, hℓ, sub_zero]
  refine ⟨h1, fun x hx hx𝒮 hxσ hx0 hxℓ ↦ ?_, fun y hy hy𝒮 hyσ hy0 hyℓ ↦ ?_⟩
  · obtain ⟨h4, h5, h6, h7⟩ := h2 x hx hx𝒮 hxσ
    exact ⟨h4, h5, h6.trans hx0, (hℓχ x).trans hxℓ, h7⟩
  · obtain ⟨x, hx𝒮, hxσ, hxF, hxn, hxy⟩ := h3 y hy hy𝒮 hyσ
    exact ⟨x, hx𝒮, hxσ, hxF.trans hy0, by rw [← hℓχ, ← hyℓ]; exact congrArg ℓ hxy, hxn, hxy⟩
