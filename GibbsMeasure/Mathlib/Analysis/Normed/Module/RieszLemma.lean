/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Normed.Module.RieszLemma
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Approximately onto linear maps into finite-dimensional spaces are onto

`LinearMap.surjective_of_forall_exists_norm_sub_le`: a linear map into a finite-dimensional
normed space whose image comes within `θ ‖y‖` of every `y`, for some `θ < 1`, is onto. Its range
is closed, and a point off a closed proper subspace at relative distance `> θ` exists by Riesz's
lemma (`riesz_lemma`).

Searched: Mathlib at the pin (`riesz_lemma`, `Submodule.closed_of_finiteDimensional`,
`ContinuousLinearMap.exists_approx_preimage_norm_le`; no surjectivity from approximate
surjectivity in finite dimension).
-/

@[expose] public section

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- **An approximately onto linear map into a finite-dimensional space is onto**: if every `y`
is within `θ ‖y‖` of the image of `f`, with `θ < 1`, then `f` is onto. -/
theorem LinearMap.surjective_of_forall_exists_norm_sub_le (f : E →ₗ[𝕜] F) {θ : ℝ} (hθ : θ < 1)
    (h : ∀ y, ∃ x, ‖f x - y‖ ≤ θ * ‖y‖) : Function.Surjective f := by
  by_contra hf
  have hF : ∃ y, y ∉ LinearMap.range f := by
    simp only [Function.Surjective, not_forall, not_exists] at hf
    obtain ⟨y, hy⟩ := hf
    exact ⟨y, fun ⟨x, hx⟩ ↦ hy x hx⟩
  obtain ⟨y, hy, hr⟩ := riesz_lemma (Submodule.isClosed_of_finiteDimensional (LinearMap.range f))
    hF (r := (θ + 1) / 2) (by linarith)
  obtain ⟨x, hx⟩ := h y
  have h₁ := hr (f x) (LinearMap.mem_range_self f x)
  rw [norm_sub_rev] at h₁
  have hy₀ : 0 < ‖y‖ := norm_pos_iff.2 fun h₀ ↦ hy (h₀ ▸ (LinearMap.range f).zero_mem)
  nlinarith
