/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Tactic

/-!
# Energy and coercivity of a penalized Schur complement

For a block equation `s A ψ + b R† R ψ = b R† v`, the residual `b (v - R ψ)` has
energy equal to its penalty energy plus the fine energy. This identity holds for arbitrary
bounded operators on real or complex Hilbert spaces, with no self-adjointness or sign
assumption. Accretivity of `A` and contraction of `R` give the harmonic coercivity constant.
No new operator or inverse is defined.
-/

@[expose] public section

open RCLike
open scoped InnerProductSpace

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- The real part of a Schur residual equals its penalty energy plus the fine energy.
The block equation alone is needed; the scalars and the fine operator may have either sign. -/
theorem re_inner_schur_residual (A : E →L[𝕜] E) (R : E →L[𝕜] F) (b s : ℝ)
    (v : F) (ψ : E)
    (hψ : (s : 𝕜) • A ψ + (b : 𝕜) • R.adjoint (R ψ) = (b : 𝕜) • R.adjoint v) :
    re ⟪v, (b : 𝕜) • (v - R ψ)⟫_𝕜 =
      b * ‖v - R ψ‖ ^ 2 + s * re ⟪ψ, A ψ⟫_𝕜 := by
  have hres : R.adjoint ((b : 𝕜) • (v - R ψ)) = (s : 𝕜) • A ψ := by
    rw [map_smul, map_sub, smul_sub]
    exact (eq_sub_iff_add_eq.2 hψ).symm
  calc re ⟪v, (b : 𝕜) • (v - R ψ)⟫_𝕜 =
        re ⟪(v - R ψ) + R ψ, (b : 𝕜) • (v - R ψ)⟫_𝕜 := by
          rw [sub_add_cancel]
    _ = b * ‖v - R ψ‖ ^ 2 + s * re ⟪ψ, A ψ⟫_𝕜 := by
      rw [inner_add_left, ← adjoint_inner_right, hres, inner_smul_real_right,
        inner_smul_real_right, map_add, smul_re, smul_re, inner_self_eq_norm_sq_to_K,
        re_ofReal_pow]

/-- The residual identity in inverse-penalty units, including the zero penalty. -/
theorem re_inner_schur_residual_eq_inv_mul (A : E →L[𝕜] E) (R : E →L[𝕜] F)
    (b s : ℝ) (v : F) (ψ : E)
    (hψ : (s : 𝕜) • A ψ + (b : 𝕜) • R.adjoint (R ψ) = (b : 𝕜) • R.adjoint v) :
    re ⟪v, (b : 𝕜) • (v - R ψ)⟫_𝕜 =
      b⁻¹ * ‖(b : 𝕜) • (v - R ψ)‖ ^ 2 + s * re ⟪ψ, A ψ⟫_𝕜 := by
  by_cases hb : b = 0
  · subst b
    simpa using re_inner_schur_residual A R 0 s v ψ hψ
  rw [re_inner_schur_residual A R b s v ψ hψ, norm_smul, norm_ofReal, mul_pow,
    sq_abs]
  congr 1
  field_simp

/-- The harmonic lower bound for a Schur residual of a strictly accretive operator and a
contractive block map. Neither finite dimension nor self-adjointness is required. -/
theorem inv_add_inv_mul_norm_sq_le_re_inner_schur_residual
    (A : E →L[𝕜] E) (R : E →L[𝕜] F) {b μ : ℝ} (hb : 0 < b) (hμ : 0 < μ)
    (hA : ∀ x, μ * ‖x‖ ^ 2 ≤ re ⟪x, A x⟫_𝕜)
    (hR : ∀ x, ‖R x‖ ≤ ‖x‖) (v : F) (ψ : E)
    (hψ : A ψ + (b : 𝕜) • R.adjoint (R ψ) = (b : 𝕜) • R.adjoint v) :
    (b⁻¹ + μ⁻¹)⁻¹ * ‖v‖ ^ 2 ≤ re ⟪v, (b : 𝕜) • (v - R ψ)⟫_𝕜 := by
  have heq := re_inner_schur_residual A R b 1 v ψ (by simpa using hψ)
  simp only [one_mul] at heq
  have hv : ‖v‖ ≤ ‖v - R ψ‖ + ‖ψ‖ := by
    calc ‖v‖ = ‖(v - R ψ) + R ψ‖ := by rw [sub_add_cancel]
      _ ≤ ‖v - R ψ‖ + ‖R ψ‖ := norm_add_le _ _
      _ ≤ ‖v - R ψ‖ + ‖ψ‖ := add_le_add_right (hR ψ) _
  have hv2 := pow_le_pow_left₀ (norm_nonneg v) hv 2
  have henergy : b * ‖v - R ψ‖ ^ 2 + μ * ‖ψ‖ ^ 2 ≤
      re ⟪v, (b : 𝕜) • (v - R ψ)⟫_𝕜 := by linarith [hA ψ]
  have hmul : b * μ * ‖v‖ ^ 2 ≤
      (b + μ) * re ⟪v, (b : 𝕜) • (v - R ψ)⟫_𝕜 := by
    have h1 := mul_le_mul_of_nonneg_left hv2 (mul_pos hb hμ).le
    have h2 := mul_le_mul_of_nonneg_left henergy (add_pos hb hμ).le
    nlinarith [sq_nonneg (b * ‖v - R ψ‖ - μ * ‖ψ‖)]
  have hconst : (b⁻¹ + μ⁻¹)⁻¹ = b * μ / (b + μ) := by
    field_simp
    ring
  rw [hconst, div_mul_eq_mul_div, div_le_iff₀ (add_pos hb hμ)]
  simpa only [mul_comm] using hmul

end ContinuousLinearMap
