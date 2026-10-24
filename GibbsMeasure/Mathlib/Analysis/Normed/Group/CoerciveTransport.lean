/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Coercivity through a transport

`mul_norm_sq_le_of_abs_comp_sub_le`: if a quadratic form `q₁` on `E` is `γ`-coercive, `T : E → F`
is onto with `‖T x‖ ≤ τ ‖x‖`, and `q ∘ T` is within `γ / 2 ‖x‖²` of `q₁`, then `q` is
`γ / (2 τ²)`-coercive on `F`: a transported perturbative estimate gives the coercivity of a
quadratic form on a moving constraint space.

Intended home: `Mathlib/Analysis/Normed/Group/Basic.lean`.

## Searches

Mathlib `d13f23b7` has `IsCoercive` for continuous bilinear forms on one space
(`Mathlib/Analysis/Normed/Operator/NormedSpace.lean`, Lax–Milgram); no comparison through a map.
-/

@[expose] public section

/-- **Coercivity through a transport**: if `q₁ x ≥ γ ‖x‖²`, `T` is onto,
`‖T x‖ ≤ τ ‖x‖` with `τ > 0`, `γ ≥ 0`, and `|q (T x) - q₁ x| ≤ γ / 2 ‖x‖²`, then
`q z ≥ γ / (2 τ²) ‖z‖²` for every `z`. -/
theorem mul_norm_sq_le_of_abs_comp_sub_le {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] {q₁ : E → ℝ} {q : F → ℝ} {T : E → F} {γ τ : ℝ} (hγ : 0 ≤ γ)
    (hτ : 0 < τ) (hT : Function.Surjective T) (hTn : ∀ x, ‖T x‖ ≤ τ * ‖x‖)
    (hq₁ : ∀ x, γ * ‖x‖ ^ 2 ≤ q₁ x) (hq : ∀ x, |q (T x) - q₁ x| ≤ γ / 2 * ‖x‖ ^ 2)
    (z : F) : γ / (2 * τ ^ 2) * ‖z‖ ^ 2 ≤ q z := by
  obtain ⟨x, rfl⟩ := hT z
  have h1 := hq₁ x
  have h2 := (abs_le.1 (hq x)).1
  have hTx : ‖T x‖ ^ 2 ≤ τ ^ 2 * ‖x‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hTn x) 2
  have hτ2 : 0 < 2 * τ ^ 2 := by positivity
  calc γ / (2 * τ ^ 2) * ‖T x‖ ^ 2 ≤ γ / (2 * τ ^ 2) * (τ ^ 2 * ‖x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hTx (div_nonneg hγ hτ2.le)
    _ = γ / 2 * ‖x‖ ^ 2 := by field_simp
    _ ≤ q (T x) := by linarith
