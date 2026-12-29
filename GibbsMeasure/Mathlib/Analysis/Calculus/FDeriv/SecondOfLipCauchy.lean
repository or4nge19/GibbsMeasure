/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Calculus.FDeriv.SecondOfLip
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Second derivatives on a half region from a Lipschitz bound of the first derivative at `0`

* `norm_fderiv_fderiv_apply_le_of_forall_norm_fderiv_sub_le`: a Lipschitz bound of `g′` at `0` on
  `{p < e}` (`g` complex differentiable there) bounds `g″` on `{p < e / 2}` (Cauchy estimate).
-/

@[expose] public section

open Filter Metric Topology Set

/-- If `‖(g′(z) - g′(0)) δ‖ ≤ C · p z · Q` on `{p < e}`, then `‖g″(z₀)(u, δ)‖ ≤ 2 C · p u · Q` for
`p z₀ < e / 2`: the Cauchy estimate for `τ ↦ (g′(z₀ + τ u) - g′(0)) δ` on a disc of radius
`(e / 2) / p u` (every radius if `p u = 0`). -/
theorem norm_fderiv_fderiv_apply_le_of_forall_norm_fderiv_sub_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {g : E → F} (p : Seminorm ℂ E)
    (hp : Continuous p) {e C Q : ℝ} (hC : 0 ≤ C) (hQ : 0 ≤ Q)
    (hd : ∀ z, p z < e → DifferentiableAt ℂ g z) {δ : E}
    (hb : ∀ z, p z < e → ‖(fderiv ℂ g z - fderiv ℂ g 0) δ‖ ≤ C * p z * Q)
    {z₀ : E} (hz₀ : p z₀ < e / 2) (u : E) :
    ‖fderiv ℂ (fderiv ℂ g) z₀ u δ‖ ≤ 2 * C * p u * Q := by
  have he : 0 < e := by linarith [apply_nonneg p z₀]
  have hS : IsOpen {z : E | p z < e} := isOpen_lt hp continuous_const
  have hdd : ∀ z, p z < e → DifferentiableAt ℂ (fderiv ℂ g) z := fun z hz ↦
    (DifferentiableOn.analyticAt_of_finiteDimensional
      (fun y hy ↦ (hd y hy).differentiableWithinAt) (hS.mem_nhds hz)).fderiv.differentiableAt
  obtain ⟨φ, hφ⟩ : ∃ φ : ℂ → F,
      φ = fun t ↦ fderiv ℂ g (z₀ + t • u) δ - fderiv ℂ g 0 δ := ⟨_, rfl⟩
  have hφd : ∀ τ : ℂ, p (z₀ + τ • u) < e →
      HasDerivAt φ (fderiv ℂ (fderiv ℂ g) (z₀ + τ • u) u δ) τ := fun τ hτ ↦ by
    have h1 : HasDerivAt (fun t : ℂ ↦ z₀ + t • u) u τ := by
      simpa using ((hasDerivAt_id τ).smul_const u).const_add z₀
    have h2 : HasFDerivAt (fderiv ℂ g) (fderiv ℂ (fderiv ℂ g) (z₀ + τ • u)) (z₀ + τ • u) :=
      (hdd _ hτ).hasFDerivAt
    have h3 := h2.comp_hasDerivAt τ h1
    have h4 : HasDerivAt (fun t : ℂ ↦ fderiv ℂ g (z₀ + t • u) δ)
        (fderiv ℂ (fderiv ℂ g) (z₀ + τ • u) u δ) τ :=
      (ContinuousLinearMap.apply ℂ F δ).hasFDerivAt.comp_hasDerivAt τ h3
    rw [hφ]
    exact h4.sub_const _
  have hR : ∀ R : ℝ, 0 < R → p z₀ + R * p u < e →
      ‖fderiv ℂ (fderiv ℂ g) z₀ u δ‖ ≤ C * e * Q / R := fun R hR0 hlt ↦ by
    have hin : ∀ τ ∈ closedBall (0 : ℂ) R, p (z₀ + τ • u) < e := fun τ hτ ↦ by
      have h1 : p (z₀ + τ • u) ≤ p z₀ + ‖τ‖ * p u := by
        have := map_add_le_add p z₀ (τ • u)
        rwa [map_smul_eq_mul] at this
      have h2 : ‖τ‖ ≤ R := mem_closedBall_zero_iff.1 hτ
      have h3 : ‖τ‖ * p u ≤ R * p u := mul_le_mul_of_nonneg_right h2 (apply_nonneg p u)
      linarith
    have hdc : DiffContOnCl ℂ φ (ball 0 R) := by
      refine DifferentiableOn.diffContOnCl fun τ hτ ↦ ?_
      rw [closure_ball (0 : ℂ) hR0.ne'] at hτ
      exact (hφd τ (hin τ hτ)).differentiableAt.differentiableWithinAt
    have hsph : ∀ τ ∈ sphere (0 : ℂ) R, ‖φ τ‖ ≤ C * e * Q := fun τ hτ ↦ by
      have hτ' := hin τ (sphere_subset_closedBall hτ)
      have h1 : ‖fderiv ℂ g (z₀ + τ • u) δ - fderiv ℂ g 0 δ‖ ≤ C * p (z₀ + τ • u) * Q := by
        have h1' := hb _ hτ'
        rwa [_root_.sub_apply] at h1'
      rw [hφ]
      exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτ'.le hC) hQ)
    have key := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR0 hdc hsph
    have h0 := (hφd 0 (hin 0 (mem_closedBall_self hR0.le))).deriv
    rw [zero_smul, add_zero] at h0
    rwa [h0] at key
  rcases (apply_nonneg p u).eq_or_lt with hpu | hpu
  · have hle : ∀ᶠ n : ℕ in atTop, ‖fderiv ℂ (fderiv ℂ g) z₀ u δ‖ ≤ C * e * Q / (n : ℝ) :=
      eventually_atTop.2 ⟨1, fun n hn ↦ hR n (by exact_mod_cast hn) (by
        rw [← hpu, mul_zero, add_zero]
        linarith)⟩
    have h0 := ge_of_tendsto (tendsto_const_div_atTop_nhds_zero_nat (C * e * Q)) hle
    rw [← hpu, mul_zero, zero_mul]
    exact h0
  · have h := hR (e / 2 / p u) (div_pos (half_pos he) hpu) (by
      rw [div_mul_cancel₀ _ hpu.ne']
      linarith)
    refine h.trans (le_of_eq ?_)
    field_simp

/-! ### Axiom guards -/

/-- info:
'norm_fderiv_fderiv_apply_le_of_forall_norm_fderiv_sub_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_fderiv_fderiv_apply_le_of_forall_norm_fderiv_sub_le
