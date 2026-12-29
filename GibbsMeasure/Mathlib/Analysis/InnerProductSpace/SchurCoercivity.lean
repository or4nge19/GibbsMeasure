/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.SchurEnergy

/-!
# Harmonic coercivity of a Schur residual with a weighted contraction

A bounded operator `R` with `R R† = κ` multiplies squared norms by at most `κ`. For a
`μ`-accretive operator `A`, a block map with `‖R x‖² ≤ κ ‖x‖²` and a penalty `b > 0`, the
residual `b (v - R ψ)` of the block equation `A ψ + b R† R ψ = b R† v` satisfies
`(b⁻¹ + κ μ⁻¹)⁻¹ ‖v‖² ≤ re ⟪v, b (v - R ψ)⟫`. At `κ = 1` this is
`ContinuousLinearMap.inv_add_inv_mul_norm_sq_le_re_inner_schur_residual`. Neither finite
dimension nor self-adjointness is assumed.

* `ContinuousLinearMap.norm_map_sq_le_of_apply_adjoint_apply_eq`: `R R† = κ` gives
  `‖R x‖² ≤ κ ‖x‖²`;
* `ContinuousLinearMap.inv_add_mul_inv_mul_norm_sq_le_re_inner_schur_residual`: the harmonic
  lower bound with the weighted contraction.
-/

@[expose] public section

open RCLike
open scoped InnerProductSpace

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- A bounded operator with `R R† = κ` multiplies squared norms by at most `κ`. -/
theorem norm_map_sq_le_of_apply_adjoint_apply_eq (R : E →L[𝕜] F) {κ : ℝ} (hκ : 0 ≤ κ)
    (hR : ∀ y, R (R.adjoint y) = (κ : 𝕜) • y) (x : E) :
    ‖R x‖ ^ 2 ≤ κ * ‖x‖ ^ 2 := by
  have h1 : κ * ‖R x‖ ^ 2 = ‖R.adjoint (R x)‖ ^ 2 := by
    have h := inner_self_eq_norm_sq (𝕜 := 𝕜) (R.adjoint (R x))
    rw [adjoint_inner_left, hR, inner_smul_real_right, smul_re,
      inner_self_eq_norm_sq] at h
    exact h
  have h2 : ‖R x‖ ^ 2 ≤ ‖R.adjoint (R x)‖ * ‖x‖ := by
    have h := inner_self_eq_norm_sq (𝕜 := 𝕜) (R x)
    rw [← adjoint_inner_left R x (R x)] at h
    rw [← h]
    exact re_inner_le_norm _ _
  have h3 : (‖R x‖ ^ 2) ^ 2 ≤ κ * ‖R x‖ ^ 2 * ‖x‖ ^ 2 := by
    have h := pow_le_pow_left₀ (sq_nonneg ‖R x‖) h2 2
    rw [mul_pow, ← h1] at h
    exact h
  rcases (sq_nonneg ‖R x‖).eq_or_lt with h0 | h0
  · rw [← h0]
    exact mul_nonneg hκ (sq_nonneg _)
  · nlinarith [h3, h0]

/-- **Harmonic coercivity with a weighted contraction.** For a `μ`-accretive `A`, a block map
with `‖R x‖² ≤ κ ‖x‖²`, `b, μ > 0`, `κ ≥ 0`, and `A ψ + b R† R ψ = b R† v`, the residual energy
is at least `(b⁻¹ + κ μ⁻¹)⁻¹ ‖v‖²`. -/
theorem inv_add_mul_inv_mul_norm_sq_le_re_inner_schur_residual
    (A : E →L[𝕜] E) (R : E →L[𝕜] F) {b μ κ : ℝ} (hb : 0 < b) (hμ : 0 < μ) (hκ : 0 ≤ κ)
    (hA : ∀ x, μ * ‖x‖ ^ 2 ≤ re ⟪x, A x⟫_𝕜)
    (hR : ∀ x, ‖R x‖ ^ 2 ≤ κ * ‖x‖ ^ 2) (v : F) (ψ : E)
    (hψ : A ψ + (b : 𝕜) • R.adjoint (R ψ) = (b : 𝕜) • R.adjoint v) :
    (b⁻¹ + κ * μ⁻¹)⁻¹ * ‖v‖ ^ 2 ≤ re ⟪v, (b : 𝕜) • (v - R ψ)⟫_𝕜 := by
  have heq := re_inner_schur_residual A R b 1 v ψ (by simpa using hψ)
  simp only [one_mul] at heq
  have hv : ‖v‖ ≤ ‖v - R ψ‖ + ‖R ψ‖ := by
    calc ‖v‖ = ‖(v - R ψ) + R ψ‖ := by rw [sub_add_cancel]
      _ ≤ ‖v - R ψ‖ + ‖R ψ‖ := norm_add_le _ _
  have hv2 := pow_le_pow_left₀ (norm_nonneg v) hv 2
  have hE : b * ‖v - R ψ‖ ^ 2 + μ * ‖ψ‖ ^ 2 ≤ re ⟪v, (b : 𝕜) • (v - R ψ)⟫_𝕜 := by
    linarith [hA ψ]
  have hr := hR ψ
  have hsq : (2 * b * μ * ‖v - R ψ‖ * ‖R ψ‖) ^ 2 ≤
      (κ * b ^ 2 * ‖v - R ψ‖ ^ 2 + μ ^ 2 * ‖ψ‖ ^ 2) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hr
        (by positivity : (0 : ℝ) ≤ 4 * b ^ 2 * μ ^ 2 * ‖v - R ψ‖ ^ 2),
      sq_nonneg (κ * b ^ 2 * ‖v - R ψ‖ ^ 2 - μ ^ 2 * ‖ψ‖ ^ 2)]
  have hcross : 2 * b * μ * ‖v - R ψ‖ * ‖R ψ‖ ≤
      κ * b ^ 2 * ‖v - R ψ‖ ^ 2 + μ ^ 2 * ‖ψ‖ ^ 2 :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 hsq
  have key : b * μ * (‖v - R ψ‖ + ‖R ψ‖) ^ 2 ≤
      (μ + κ * b) * (b * ‖v - R ψ‖ ^ 2 + μ * ‖ψ‖ ^ 2) := by
    nlinarith [hcross, mul_le_mul_of_nonneg_left hr (mul_pos hb hμ).le]
  have hpos : 0 < μ + κ * b := by positivity
  have hsum : b⁻¹ + κ * μ⁻¹ = (μ + κ * b) / (b * μ) := by
    field_simp
  have hconst : (b⁻¹ + κ * μ⁻¹)⁻¹ = b * μ / (μ + κ * b) := by
    rw [hsum, inv_div]
  have h1 := mul_le_mul_of_nonneg_left hv2 (mul_pos hb hμ).le
  have h2 := mul_le_mul_of_nonneg_left hE hpos.le
  rw [hconst, div_mul_eq_mul_div, div_le_iff₀ hpos]
  nlinarith [h1, h2, key]

end ContinuousLinearMap

/-! ### Axiom guards -/

/-- info:
'ContinuousLinearMap.norm_map_sq_le_of_apply_adjoint_apply_eq' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ContinuousLinearMap.norm_map_sq_le_of_apply_adjoint_apply_eq

/-- info:
'ContinuousLinearMap.inv_add_mul_inv_mul_norm_sq_le_re_inner_schur_residual' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ContinuousLinearMap.inv_add_mul_inv_mul_norm_sq_le_re_inner_schur_residual
