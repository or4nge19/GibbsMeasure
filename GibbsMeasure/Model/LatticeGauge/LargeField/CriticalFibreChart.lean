/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.LocallyConvex.HahnBanach
public import GibbsMeasure.Mathlib.Analysis.Calculus.CriticalFibre
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalChart

/-!
# Uniqueness on a slice near a reference fibre

Flatten the data by the submersion theorem. On this chart a critical configuration
has zero vertical derivative. A quadratic bound for the representative of a configuration
on the central fibre then gives uniqueness on the slice for all nearby data.
-/

@[expose] public section

open Filter Topology Function

namespace LatticeGauge

variable {C D H X Y : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {j : C → H} {S : C → ℝ} {M : C → D} {R : Set C}

/-- Product coordinates. The slice is the coincidence set of the ambient coordinates
and a differentiable observation `u`, for instance the coordinates after gauge fixing. -/
theorem exists_unique_critical_of_prod_chart [FiniteDimensional ℝ Y]
    {Ψ : X × Y → C} {a : X × Y}
    (hf : ContDiffAt ℝ 2 (S ∘ Ψ) a)
    (hj : ContDiffAt ℝ 1 (j ∘ Ψ) a)
    (hi : ∀ w : Y, fderiv ℝ (fun x ↦
        (fderiv ℝ (S ∘ Ψ) x).comp (ContinuousLinearMap.inr ℝ X Y)) a (0, w) = 0 →
      fderiv ℝ (j ∘ Ψ) a (0, w) = 0 → w = 0)
    {u : X × Y → H} (hu : HasStrictFDerivAt u (fderiv ℝ u a) a) {B : ℝ}
    (hq : ∀ᶠ x in 𝓝 a, x.1 = a.1 → ‖u x - u a‖ ^ 2 ≤ B * (S (Ψ x) - S (Ψ a)))
    (hr : ∀ᶠ x in 𝓝 a, Ψ x ∈ R)
    (hd : ∃ t ∈ 𝓝 a, ∀ x ∈ t, ∀ y ∈ t, M (Ψ x) = M (Ψ y) ↔ x.1 = y.1) :
    ∃ s ∈ 𝓝 a, ∀ x ∈ s, ∀ y ∈ s, ∀ V, j (Ψ x) = u x → j (Ψ y) = u y →
      IsCriticalConfiguration j S M R V (Ψ x) → IsCriticalConfiguration j S M R V (Ψ y) →
      x = y := by
  obtain ⟨s, hs, hinj⟩ := hf.exists_injOn_fderiv_of_quadratic_bound
    (hj.hasStrictFDerivAt_fderiv one_ne_zero) hi hu hq
  obtain ⟨t, ht, htM⟩ := hd
  let T := ContinuousLinearMap.fst ℝ X Y
  let I := ContinuousLinearMap.inr ℝ X Y
  have hz : ∀ᶠ x in 𝓝 a, ∀ V, IsCriticalConfiguration j S M R V (Ψ x) →
      (fderiv ℝ (S ∘ Ψ) x).comp I = 0 := by
    filter_upwards [hf.eventually (by norm_num), hj.eventually (by norm_num),
      eventually_eventually_nhds.mpr (hr.and (eventually_mem_set.mpr ht))] with x hx hcx hxR
    intro V hV
    have hz := hV.apply_eq_zero_of_chart (Ψ := Ψ) (x₀ := x) rfl T
      (by
        filter_upwards [hxR] with y hy hxy
        exact ⟨hy.1, ((htM y hy.2 x hxR.self_of_nhds.2).2 hxy).trans hV.2.1⟩)
      (fun δ _ ↦ by
        have hdx : DifferentiableAt ℝ (j ∘ Ψ) (x + (0 : ℝ) • δ) := by
          simpa using hcx.differentiableAt one_ne_zero
        have hh := hdx.comp 0 (show DifferentiableAt ℝ (fun t : ℝ ↦ x + t • δ) 0 by fun_prop)
        exact hh)
      (hx.differentiableAt (by norm_num)).hasFDerivAt
    exact ContinuousLinearMap.ext fun v ↦ hz (I v) rfl
  refine ⟨s ∩ t ∩ {x | ∀ V, IsCriticalConfiguration j S M R V (Ψ x) →
    (fderiv ℝ (S ∘ Ψ) x).comp I = 0}, inter_mem (inter_mem hs ht) hz, ?_⟩
  rintro x ⟨⟨xs, xt⟩, xz⟩ y ⟨⟨ys, yt⟩, yz⟩ V ex ey hx hy
  exact hinj xs ys (Prod.ext ((htM x xt y yt).1 (hx.2.1.trans hy.2.1.symm))
    (Prod.ext ((xz V hx).trans (yz V hy).symm) (by simp [ex, ey])))

/-- A submersion of the data suffices. The quadratic bound is required only for
configurations with the reference data. -/
theorem exists_unique_critical_of_submersion [CompleteSpace X] [CompleteSpace Y]
    {Ψ : X → C} {a : X} {G : X → Y} {D₀ : X →L[ℝ] Y}
    [FiniteDimensional ℝ D₀.ker]
    (hf : ContDiffAt ℝ 2 (S ∘ Ψ) a)
    (hj : ContDiffAt ℝ 1 (j ∘ Ψ) a)
    (hi : ∀ v, D₀ v = 0 → fderiv ℝ (j ∘ Ψ) a v = 0 → v = 0)
    {u : X → H} (hu : HasStrictFDerivAt u (fderiv ℝ u a) a) {B : ℝ}
    (hq : ∀ᶠ x in 𝓝 a, M (Ψ x) = M (Ψ a) → ‖u x - u a‖ ^ 2 ≤ B * (S (Ψ x) - S (Ψ a)))
    (hr : ∀ᶠ x in 𝓝 a, Ψ x ∈ R)
    (hG : ContDiffAt ℝ 2 G a) (hdG : HasFDerivAt G D₀ a) (hs : Surjective D₀)
    (hd : ∃ t ∈ 𝓝 a, ∀ x ∈ t, ∀ y ∈ t, M (Ψ x) = M (Ψ y) ↔ G x = G y) :
    ∃ s ∈ 𝓝 a, ∀ x ∈ s, ∀ y ∈ s, ∀ V, j (Ψ x) = u x → j (Ψ y) = u y →
      IsCriticalConfiguration j S M R V (Ψ x) → IsCriticalConfiguration j S M R V (Ψ y) →
      x = y := by
  obtain ⟨e, ha, he, hc, hi'⟩ :=
    hG.exists_implicit_chart_of_surjective (by norm_num) hdG hs
      (Submodule.ClosedComplemented.of_finiteDimensional D₀.ker)
  have ht : Tendsto e.symm (𝓝 (e a)) (𝓝 a) := (e.symm_map_nhds_eq ha).le
  have he' : ∀ᶠ x in 𝓝 (e a), G (e.symm x) = x.1 := by
    filter_upwards [e.eventually_right_inverse (e.map_source ha)] with x hx
    rw [← he, hx]
  obtain ⟨t, ht', hM⟩ := hd
  have hd' : ∃ t' ∈ 𝓝 (e a), ∀ x ∈ t', ∀ y ∈ t',
      M (Ψ (e.symm x)) = M (Ψ (e.symm y)) ↔ x.1 = y.1 := by
    refine ⟨{x | G (e.symm x) = x.1 ∧ e.symm x ∈ t}, he'.and (ht.eventually ht'), ?_⟩
    rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩
    rw [hM _ hx' _ hy', hx, hy]
  have hc' : ContDiffAt ℝ 1 e.symm (e a) := hc.of_le (by norm_num)
  rw [← e.left_inv ha] at hf hj hu hi hdG
  have hd := (hdG.comp (e a) (hc'.differentiableAt one_ne_zero).hasFDerivAt)
  have he'' : G ∘ e.symm =ᶠ[𝓝 (e a)] ⇑(ContinuousLinearMap.fst ℝ Y D₀.ker) := he'
  have heq := (hd.congr_of_eventuallyEq he''.symm).unique
    (ContinuousLinearMap.fst ℝ Y D₀.ker).hasFDerivAt
  have hinj (w : D₀.ker) (hw : fderiv ℝ (j ∘ Ψ ∘ e.symm) (e a) (0, w) = 0) :
      w = 0 := by
    rw [← comp_assoc, fderiv_comp _ (hj.differentiableAt one_ne_zero)
      (hc'.differentiableAt one_ne_zero)] at hw
    have hz := hi (fderiv ℝ e.symm (e a) (0, w))
      (DFunLike.congr_fun heq (0, w)) hw
    exact congrArg Prod.snd (hi' (hz.trans (map_zero _).symm))
  have hq' : ∀ᶠ x in 𝓝 (e a), x.1 = (e a).1 →
      ‖(u ∘ e.symm) x - (u ∘ e.symm) (e a)‖ ^ 2 ≤
        B * (S ((Ψ ∘ e.symm) x) - S ((Ψ ∘ e.symm) (e a))) := by
    filter_upwards [ht.eventually hq, ht.eventually ht', he'] with x hx hx' heq hxa
    simp only [comp_apply, e.left_inv ha]
    exact hx ((hM _ hx' a (mem_of_mem_nhds ht')).2 (heq.trans (hxa.trans (he a))))
  have hu' := hu.comp (e a) (hc'.hasStrictFDerivAt_fderiv one_ne_zero)
  obtain ⟨s, hs', h⟩ := exists_unique_critical_of_prod_chart (Ψ := Ψ ∘ e.symm)
    (hf.comp _ hc) (hj.comp _ hc') (fun w _ ↦ hinj w) (hu'.hasFDerivAt.fderiv.symm ▸ hu') hq'
    (ht.eventually hr) hd'
  refine ⟨e.source ∩ e ⁻¹' s, inter_mem (e.open_source.mem_nhds ha)
    ((e.continuousAt ha).preimage_mem_nhds hs'), ?_⟩
  rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩ V
  have H := h _ hx' _ hy' V
  simp only [comp_apply, e.left_inv hx, e.left_inv hy] at H
  exact fun a b c d ↦ e.injOn hx hy (H a b c d)

end LatticeGauge
