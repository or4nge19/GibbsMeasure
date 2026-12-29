/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Positivity on the kernel of a constraint is an open condition

On a finite-dimensional real normed space `E`, let `q p` be a family of `2`-homogeneous functions
(quadratic forms) and `C p` a family of constraints whose zero sets are cones, both jointly
continuous at `p₀`. If `q p₀ ≥ 0` and `q p₀` vanishes on the kernel of `C p₀` only at `0`, then
for `p` near `p₀`, `q p` is positive on the nonzero vectors of the kernel of `C p`
(`eventually_forall_pos_of_continuousAt`): `q p + ‖C p‖` is positive on the unit sphere at
`p₀`, hence near `p₀` by compactness of the sphere.
-/

@[expose] public section

open Filter Topology

/-- **Positivity on the kernel of a constraint is open.** -/
theorem eventually_forall_pos_of_continuousAt {P E F : Type*} [TopologicalSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
    {p₀ : P} {q : P → E → ℝ} {C : P → E → F}
    (hq : ∀ Y, ContinuousAt (fun z : P × E ↦ q z.1 z.2) (p₀, Y))
    (hC : ∀ Y, ContinuousAt (fun z : P × E ↦ C z.1 z.2) (p₀, Y))
    (hq_smul : ∀ p (t : ℝ) Y, q p (t • Y) = t ^ 2 * q p Y)
    (hC_smul : ∀ p (t : ℝ) Y, C p Y = 0 → C p (t • Y) = 0)
    (h₀ : ∀ Y, 0 ≤ q p₀ Y) (h₁ : ∀ Y, q p₀ Y = 0 → C p₀ Y = 0 → Y = 0) :
    ∀ᶠ p in 𝓝 p₀, ∀ Y, C p Y = 0 → Y ≠ 0 → 0 < q p Y := by
  have hpos : ∀ y ∈ Metric.sphere (0 : E) 1,
      ∀ᶠ z : P × E in 𝓝 (p₀, y), 0 < q z.1 z.2 + ‖C z.1 z.2‖ := by
    intro y hy
    have hy0 : y ≠ 0 := by
      rintro rfl
      simp at hy
    have h : 0 < q p₀ y + ‖C p₀ y‖ := by
      rcases (h₀ y).lt_or_eq with h | h
      · exact add_pos_of_pos_of_nonneg h (norm_nonneg _)
      · have hC0 : C p₀ y ≠ 0 := fun hc ↦ hy0 (h₁ y h.symm hc)
        rw [← h, zero_add]
        exact norm_pos_iff.2 hC0
    exact ((hq y).add (hC y).norm).eventually (lt_mem_nhds h)
  filter_upwards [(isCompact_sphere (0 : E) 1).eventually_forall_of_forall_eventually
    (P := fun p y ↦ 0 < q p y + ‖C p y‖) hpos]
    with p hp Y hCY hY
  have hY0 : 0 < ‖Y‖ := norm_pos_iff.2 hY
  set y : E := ‖Y‖⁻¹ • Y with hydef
  have hy : y ∈ Metric.sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, hydef, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hY0.ne']
  have h := hp y hy
  rw [hC_smul p _ Y hCY, norm_zero, add_zero] at h
  have hYy : Y = ‖Y‖ • y := by
    rw [hydef, smul_smul, mul_inv_cancel₀ hY0.ne', one_smul]
  rw [hYy, hq_smul]
  exact mul_pos (pow_pos hY0 2) h
