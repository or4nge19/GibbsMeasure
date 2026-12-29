/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.List
public import Mathlib.Tactic.NoncommRing

/-!
# Distances from `1` of products and inverses in a normed ring

* `norm_mul_sub_one_le_mul_one_add`: `‖a b - 1‖ ≤ (1 + s) (1 + t) - 1` for `‖a - 1‖ ≤ s`,
  `‖b - 1‖ ≤ t`;
* `List.norm_prod_sub_one_le`: `‖∏ aᵢ - 1‖ ≤ ∏ (1 + ‖aᵢ - 1‖) - 1`;
* `Units.norm_inv_sub_one_le`: `‖u⁻¹ - 1‖ ≤ t / (1 - t)` for a unit with `‖u - 1‖ ≤ t < 1`,
  when `‖1‖ = 1`.

Intended home: `Mathlib/Analysis/Normed/Ring/Basic.lean`. The carrier's
`NormedSpace.norm_mul_sub_one_le` (in a normed `𝕂`-algebra) and
`LatticeGauge.norm_mul_sub_one_le_of_le` (in a C⋆-algebra) are special cases of the first item.
-/

@[expose] public section

variable {R : Type*} [NormedRing R]

/-- **The distance of a product from `1`** under bounds on the factors:
`‖a b - 1‖ ≤ (1 + s) (1 + t) - 1` for `‖a - 1‖ ≤ s`, `‖b - 1‖ ≤ t`. -/
theorem norm_mul_sub_one_le_mul_one_add {a b : R} {s t : ℝ} (ha : ‖a - 1‖ ≤ s)
    (hb : ‖b - 1‖ ≤ t) : ‖a * b - 1‖ ≤ (1 + s) * (1 + t) - 1 := by
  have h : a * b - 1 = (a - 1) * (b - 1) + (a - 1) + (b - 1) := by noncomm_ring
  rw [h]
  have h1 : ‖(a - 1) * (b - 1)‖ ≤ s * t :=
    (norm_mul_le _ _).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))
  have h2 := norm_add₃_le (a := (a - 1) * (b - 1)) (b := a - 1) (c := b - 1)
  nlinarith

/-- The distance of a list product from `1`: `‖∏ aᵢ - 1‖ ≤ ∏ (1 + ‖aᵢ - 1‖) - 1`. -/
theorem List.norm_prod_sub_one_le (l : List R) :
    ‖l.prod - 1‖ ≤ (l.map fun a ↦ 1 + ‖a - 1‖).prod - 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.prod_cons, List.map_cons, List.prod_cons]
    exact (norm_mul_sub_one_le_mul_one_add le_rfl ih).trans (le_of_eq (by ring))

/-- The distance of an inverse from `1`: `‖u⁻¹ - 1‖ ≤ t / (1 - t)` for a unit `u` with
`‖u - 1‖ ≤ t < 1`, when `‖1‖ = 1`. -/
theorem Units.norm_inv_sub_one_le [NormOneClass R] (u : Rˣ) {t : ℝ} (hu : ‖(u : R) - 1‖ ≤ t)
    (ht : t < 1) : ‖(↑u⁻¹ : R) - 1‖ ≤ t / (1 - t) := by
  have he : (↑u⁻¹ : R) - 1 = ↑u⁻¹ * (1 - u) := by rw [mul_sub, mul_one, Units.inv_mul]
  have hn : ‖(↑u⁻¹ : R)‖ ≤ ‖(↑u⁻¹ : R) - 1‖ + 1 := by
    simpa using norm_le_norm_sub_add (↑u⁻¹ : R) 1
  have hx : ‖(↑u⁻¹ : R) - 1‖ ≤ (‖(↑u⁻¹ : R) - 1‖ + 1) * t := by
    calc ‖(↑u⁻¹ : R) - 1‖ = ‖↑u⁻¹ * (1 - (u : R))‖ := by rw [he]
      _ ≤ ‖(↑u⁻¹ : R)‖ * ‖1 - (u : R)‖ := norm_mul_le _ _
      _ ≤ (‖(↑u⁻¹ : R) - 1‖ + 1) * t :=
        mul_le_mul hn (by rwa [norm_sub_rev]) (norm_nonneg _) (by positivity)
  rw [le_div_iff₀ (by linarith)]
  linarith
