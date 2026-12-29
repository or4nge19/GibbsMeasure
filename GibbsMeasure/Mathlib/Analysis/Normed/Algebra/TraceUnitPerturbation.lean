/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.Basic

/-!
# The trace of `1 - (V + V⁻¹)/2` under a perturbation of a unit

For a unit `V` of a complete normed `ℂ`-algebra with `‖1‖ = 1` and a bounded tracial functional
`τ`, the summand `a(V) = τ 1 - (τ V + τ V⁻¹) / 2` of the Wilson action. Its perturbation by a
right factor `V = U (1 + E)`, `E = U⁻¹ V - 1`, `‖E‖ < 1`:

* `trace_one_sub_add_inv_sub_eq` (exact): `a(V) - a(U) = -τ((U - U⁻¹) E + E² V⁻¹) / 2`. Only the
  cyclicity of `τ` and the unit relations are used.
* `norm_trace_one_sub_add_inv_sub_le`: `|a(V) - a(U)| ≤ ‖τ‖ / 2 ((1 + b) f δ + b δ² / (1 - δ))`,
  `f = ‖U - 1‖`, `b = ‖U⁻¹‖`, `δ = ‖E‖`, from `U - U⁻¹ = (U - 1)(1 + U⁻¹)` and the geometric series
  `‖(1 + E)⁻¹‖ ≤ (1 - δ)⁻¹`.
* `trace_one_sub_add_inv_eq`, `norm_trace_one_sub_add_inv_le`: `a(V) = -τ((V - 1)² V⁻¹) / 2` and
  `|a(V)| ≤ ‖τ‖ / 2 ‖V - 1‖² ‖V⁻¹‖`.

These are the estimates (2.3) and (2.5)–(2.6) of the research note RS18 (round 2, §2), used for
the full difference of the Wilson actions of two configurations, plaquette by plaquette (T.
Bałaban, CMP 122 (1989) 355, (1.16)–(1.17)).
-/

@[expose] public section

variable {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℂ 𝒜] [NormOneClass 𝒜] [CompleteSpace 𝒜]
  (τ : 𝒜 →L[ℂ] ℂ)

omit [NormOneClass 𝒜] [CompleteSpace 𝒜] in
/-- **The summand at a unit**: `τ 1 - (τ V + τ V⁻¹) / 2 = -τ((V - 1)² V⁻¹) / 2`. -/
theorem trace_one_sub_add_inv_eq (V : 𝒜ˣ) :
    τ 1 - (τ V + τ ↑V⁻¹) / 2 = -τ ((V - 1) ^ 2 * ↑V⁻¹) / 2 := by
  have h1 : ((V : 𝒜) - 1) * ↑V⁻¹ = 1 - ↑V⁻¹ := by rw [sub_mul, Units.mul_inv, one_mul]
  have h : ((V : 𝒜) - 1) ^ 2 * ↑V⁻¹ = V - 1 - 1 + ↑V⁻¹ := by
    rw [sq, mul_assoc, h1, mul_sub, mul_one, sub_mul, one_mul, Units.mul_inv]
    abel
  rw [h, map_add, map_sub, map_sub]
  ring

omit [NormOneClass 𝒜] [CompleteSpace 𝒜] in
/-- **The summand at a unit is quadratic in its distance to `1`**:
`|τ 1 - (τ V + τ V⁻¹) / 2| ≤ ‖τ‖ / 2 ‖V - 1‖² ‖V⁻¹‖`. -/
theorem norm_trace_one_sub_add_inv_le (V : 𝒜ˣ) :
    ‖τ 1 - (τ V + τ ↑V⁻¹) / 2‖ ≤ ‖τ‖ / 2 * (‖(V : 𝒜) - 1‖ ^ 2 * ‖(↑V⁻¹ : 𝒜)‖) := by
  rw [trace_one_sub_add_inv_eq, norm_div, norm_neg, RCLike.norm_ofNat]
  have h1 : ‖τ (((V : 𝒜) - 1) ^ 2 * ↑V⁻¹)‖ ≤ ‖τ‖ * (‖(V : 𝒜) - 1‖ ^ 2 * ‖(↑V⁻¹ : 𝒜)‖) := by
    refine (τ.le_opNorm _).trans ?_
    gcongr
    refine (norm_mul_le _ _).trans ?_
    gcongr
    exact norm_pow_le' _ two_pos
  calc ‖τ (((V : 𝒜) - 1) ^ 2 * ↑V⁻¹)‖ / 2
      ≤ ‖τ‖ * (‖(V : 𝒜) - 1‖ ^ 2 * ‖(↑V⁻¹ : 𝒜)‖) / 2 := by gcongr
    _ = _ := by ring

variable {τ}

omit [NormOneClass 𝒜] [CompleteSpace 𝒜] in
/-- **The perturbation of the summand, exactly** (RS18 (2.5)): for units `U`, `V` and
`E = U⁻¹ V - 1`, `a(V) - a(U) = -τ((U - U⁻¹) E + E² V⁻¹) / 2`, `a(W) = τ 1 - (τ W + τ W⁻¹) / 2`,
for a tracial `τ`. -/
theorem trace_one_sub_add_inv_sub_eq (hτ : ∀ a b, τ (a * b) = τ (b * a)) (U V : 𝒜ˣ) :
    (τ 1 - (τ V + τ ↑V⁻¹) / 2) - (τ 1 - (τ U + τ ↑U⁻¹) / 2) =
      -τ ((U - ↑U⁻¹) * (↑U⁻¹ * V - 1) + (↑U⁻¹ * V - 1) ^ 2 * ↑V⁻¹) / 2 := by
  have key : ((U : 𝒜) - ↑U⁻¹) * (↑U⁻¹ * V - 1) + (↑U⁻¹ * V - 1) ^ 2 * ↑V⁻¹ =
      V - U - ↑U⁻¹ + ↑V⁻¹ + (↑U⁻¹ * (V * ↑U⁻¹) - ↑U⁻¹ * ↑U⁻¹ * V) := by
    simp only [sq, sub_mul, mul_sub, mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv,
      mul_one, one_mul]
    abel
  have hc : τ (↑U⁻¹ * (V * ↑U⁻¹)) = τ (↑U⁻¹ * ↑U⁻¹ * V) :=
    calc τ (↑U⁻¹ * (V * ↑U⁻¹)) = τ (V * ↑U⁻¹ * ↑U⁻¹) := hτ _ _
      _ = τ (V * (↑U⁻¹ * ↑U⁻¹)) := by rw [mul_assoc]
      _ = τ (↑U⁻¹ * ↑U⁻¹ * V) := hτ _ _
  rw [key, map_add, map_sub, hc, sub_self, add_zero, map_add, map_sub, map_sub]
  ring

omit [NormedAlgebra ℂ 𝒜] in
/-- The inverse of a unit within `δ < 1` of `1` has norm at most `(1 - δ)⁻¹`. -/
theorem norm_inv_le_of_norm_sub_one_lt (W : 𝒜ˣ) (h : ‖(W : 𝒜) - 1‖ < 1) :
    ‖(↑W⁻¹ : 𝒜)‖ ≤ (1 - ‖(W : 𝒜) - 1‖)⁻¹ := by
  have h' : ‖-((W : 𝒜) - 1)‖ < 1 := by rwa [norm_neg]
  have hinv : (↑W⁻¹ : 𝒜) = ∑' n : ℕ, (-((W : 𝒜) - 1)) ^ n := by
    refine Units.inv_eq_of_mul_eq_one_right ?_
    have := mul_neg_geom_series _ h'
    rwa [sub_neg_eq_add, add_sub_cancel] at this
  have hb := tsum_geometric_le_of_norm_lt_one _ h'
  rw [norm_one, sub_self, zero_add, norm_neg] at hb
  rw [hinv]
  exact hb

/-- **The perturbation of the summand, estimated** (RS18 (2.6)): for units `U`, `V` with
`E = U⁻¹ V - 1`, `‖E‖ < 1`, and a tracial `τ`,
`|a(V) - a(U)| ≤ ‖τ‖ / 2 ((1 + ‖U⁻¹‖) ‖U - 1‖ ‖E‖ + ‖U⁻¹‖ ‖E‖² / (1 - ‖E‖))`. -/
theorem norm_trace_one_sub_add_inv_sub_le (hτ : ∀ a b, τ (a * b) = τ (b * a)) (U V : 𝒜ˣ)
    (hE : ‖(↑U⁻¹ * V : 𝒜) - 1‖ < 1) :
    ‖(τ 1 - (τ V + τ ↑V⁻¹) / 2) - (τ 1 - (τ U + τ ↑U⁻¹) / 2)‖ ≤
      ‖τ‖ / 2 * ((1 + ‖(↑U⁻¹ : 𝒜)‖) * ‖(U : 𝒜) - 1‖ * ‖(↑U⁻¹ * V : 𝒜) - 1‖ +
        ‖(↑U⁻¹ : 𝒜)‖ * ‖(↑U⁻¹ * V : 𝒜) - 1‖ ^ 2 / (1 - ‖(↑U⁻¹ * V : 𝒜) - 1‖)) := by
  have hW := norm_inv_le_of_norm_sub_one_lt (U⁻¹ * V) (by rw [Units.val_mul]; exact hE)
  set δ := ‖(↑U⁻¹ * V : 𝒜) - 1‖ with hδ
  have hδ1 : 0 < 1 - δ := by linarith
  -- `V⁻¹ = (U⁻¹ V)⁻¹ U⁻¹`
  have hVinv : ‖(↑V⁻¹ : 𝒜)‖ ≤ ‖(↑U⁻¹ : 𝒜)‖ * (1 - δ)⁻¹ := by
    have e : (↑V⁻¹ : 𝒜) = ↑(U⁻¹ * V)⁻¹ * ↑U⁻¹ := by
      rw [mul_inv_rev, inv_inv, Units.val_mul, mul_assoc, Units.mul_inv, mul_one]
    rw [e, mul_comm ‖(↑U⁻¹ : 𝒜)‖]
    refine (norm_mul_le _ _).trans ?_
    gcongr
    rw [hδ]
    simpa using hW
  have hUU : (U : 𝒜) - ↑U⁻¹ = (U - 1) * (1 + ↑U⁻¹) := by
    rw [sub_mul, mul_add, mul_one, Units.mul_inv, one_mul]
    abel
  have hX : ‖((U : 𝒜) - ↑U⁻¹) * (↑U⁻¹ * V - 1) + (↑U⁻¹ * V - 1) ^ 2 * ↑V⁻¹‖ ≤
      (1 + ‖(↑U⁻¹ : 𝒜)‖) * ‖(U : 𝒜) - 1‖ * δ + ‖(↑U⁻¹ : 𝒜)‖ * δ ^ 2 / (1 - δ) := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [hUU]
      calc ‖((U : 𝒜) - 1) * (1 + ↑U⁻¹) * (↑U⁻¹ * V - 1)‖
          ≤ ‖((U : 𝒜) - 1) * (1 + ↑U⁻¹)‖ * δ := norm_mul_le _ _
        _ ≤ ‖(U : 𝒜) - 1‖ * (1 + ‖(↑U⁻¹ : 𝒜)‖) * δ := by
            gcongr
            refine (norm_mul_le _ _).trans ?_
            gcongr
            exact (norm_add_le _ _).trans (by rw [norm_one])
        _ = (1 + ‖(↑U⁻¹ : 𝒜)‖) * ‖(U : 𝒜) - 1‖ * δ := by ring
    · calc ‖((↑U⁻¹ * V : 𝒜) - 1) ^ 2 * ↑V⁻¹‖
          ≤ ‖((↑U⁻¹ * V : 𝒜) - 1) ^ 2‖ * ‖(↑V⁻¹ : 𝒜)‖ := norm_mul_le _ _
        _ ≤ δ ^ 2 * (‖(↑U⁻¹ : 𝒜)‖ * (1 - δ)⁻¹) := by
            gcongr
            exact norm_pow_le' _ two_pos
        _ = ‖(↑U⁻¹ : 𝒜)‖ * δ ^ 2 / (1 - δ) := by
            rw [div_eq_mul_inv]
            ring
  rw [trace_one_sub_add_inv_sub_eq hτ, norm_div, norm_neg, RCLike.norm_ofNat]
  calc ‖τ (((U : 𝒜) - ↑U⁻¹) * (↑U⁻¹ * V - 1) + (↑U⁻¹ * V - 1) ^ 2 * ↑V⁻¹)‖ / 2
      ≤ ‖τ‖ * ((1 + ‖(↑U⁻¹ : 𝒜)‖) * ‖(U : 𝒜) - 1‖ * δ +
          ‖(↑U⁻¹ : 𝒜)‖ * δ ^ 2 / (1 - δ)) / 2 := by
        gcongr
        exact (τ.le_opNorm _).trans (by gcongr)
    _ = _ := by ring
