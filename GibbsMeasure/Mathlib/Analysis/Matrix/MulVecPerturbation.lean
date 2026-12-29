/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Mul

/-!
# A nonzero entry of `H w` survives a small linear perturbation of `H`

`Matrix.exists_pos_forall_sub_mulVec_apply_ne_zero`: if `(H w)_p ≠ 0`, the entry `p` of
`(H - ∑_{c,i} φ_{c,i} X_{c,i}) w` stays nonzero for every family of coefficients with
`‖φ_{c,i}‖ ≤ B ω_c`, `B ≤ B₀`, for an explicit `B₀ > 0` and nonnegative weights `ω`.
-/

@[expose] public section

open Finset

namespace Matrix

/-- **A nonzero entry of `H w` survives a small linear perturbation of `H`**: for nonnegative
weights `ω`, if `(H w)_p ≠ 0` there is `B₀ > 0` such that `((H - ∑_{c,i} φ_{c,i} X_{c,i}) w)_p ≠ 0`
whenever `‖φ_{c,i}‖ ≤ B ω_c` with `B ≤ B₀`. -/
theorem exists_pos_forall_sub_mulVec_apply_ne_zero {m ι κ : Type*} [Fintype m] [Fintype ι]
    [Fintype κ] (H : Matrix m m ℂ) (X : ι → κ → Matrix m m ℂ) {ω : ι → ℝ} (hω : ∀ c, 0 ≤ ω c)
    (w : m → ℂ) {p : m} (hp : (H *ᵥ w) p ≠ 0) :
    ∃ B₀ : ℝ, 0 < B₀ ∧ ∀ (B : ℝ) (φ : ι → κ → ℂ), B ≤ B₀ → (∀ c i, ‖φ c i‖ ≤ B * ω c) →
      ((H - of fun r s ↦ ∑ c, ∑ i, φ c i * X c i r s) *ᵥ w) p ≠ 0 := by
  have hK0 : 0 ≤ ∑ c, ∑ i, ω c * ‖(X c i *ᵥ w) p‖ :=
    sum_nonneg fun c _ ↦ sum_nonneg fun i _ ↦ mul_nonneg (hω c) (norm_nonneg _)
  have hH : 0 < ‖(H *ᵥ w) p‖ := norm_pos_iff.2 hp
  refine ⟨‖(H *ᵥ w) p‖ / (∑ c, ∑ i, ω c * ‖(X c i *ᵥ w) p‖ + 1), div_pos hH (by linarith),
    fun B φ hB hφ h0 ↦ ?_⟩
  have hΞ : ((of fun r s ↦ ∑ c, ∑ i, φ c i * X c i r s) *ᵥ w) p =
      ∑ c, ∑ i, φ c i * (X c i *ᵥ w) p := by
    simp only [mulVec, dotProduct, of_apply, sum_mul, mul_sum, mul_assoc]
    rw [sum_comm]
    exact sum_congr rfl fun c _ ↦ sum_comm
  have hle : ‖∑ c, ∑ i, φ c i * (X c i *ᵥ w) p‖ ≤ B * ∑ c, ∑ i, ω c * ‖(X c i *ᵥ w) p‖ := by
    rw [mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun c _ ↦ ?_)
    rw [mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ ?_)
    rw [norm_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hφ c i) (norm_nonneg _)
  have hlt : B * ∑ c, ∑ i, ω c * ‖(X c i *ᵥ w) p‖ < ‖(H *ᵥ w) p‖ := by
    have hK1 : 0 < ∑ c, ∑ i, ω c * ‖(X c i *ᵥ w) p‖ + 1 := by linarith
    calc B * ∑ c, ∑ i, ω c * ‖(X c i *ᵥ w) p‖ ≤
          ‖(H *ᵥ w) p‖ / (∑ c, ∑ i, ω c * ‖(X c i *ᵥ w) p‖ + 1) *
            ∑ c, ∑ i, ω c * ‖(X c i *ᵥ w) p‖ := mul_le_mul_of_nonneg_right hB hK0
      _ < ‖(H *ᵥ w) p‖ := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hK1]
        nlinarith
  rw [sub_mulVec, Pi.sub_apply, sub_eq_zero, hΞ] at h0
  rw [h0] at hlt
  exact absurd hle (not_le.2 hlt)

end Matrix

/-- info:
'Matrix.exists_pos_forall_sub_mulVec_apply_ne_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.exists_pos_forall_sub_mulVec_apply_ne_zero
