/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Regrouping the weights of a Mayer expansion by a key

Terms `t ∈ U` carry weights `f t` and keys `key t`; grouping them by key gives the weights
`F x = ∏_{t ∈ U, key t = x} (1 + f t) - 1`, the factor of the key `x` in `∏_{t ∈ U} (1 + f t)`
minus one. If
every product `∏_{t ∈ C} f t`, `C ⊆ U`, is integrable and obeys the product bound
`‖∫ ∏_{t ∈ C} f t‖ ≤ ∏_{t ∈ C} b t`, then the grouped weights obey the product bound with the
grouped weights `∏_{t ∈ U, key t = x} (1 + b t) - 1` of `b`
(`MeasureTheory.norm_integral_prod_regroup_le`, `MeasureTheory.integrable_prod_regroup`). This
is the form in which link or plaquette terms are regrouped into terms on cubes before the Mayer
expansion (`SimpleGraph.norm_integral_mayerActivity_le` consumes the product bound).

Proof: `F x = ∑_{∅ ≠ A ⊆ T_x} ∏_{t ∈ A} f t`, so a product over a family of keys is a sum of
products of weights over disjoint unions of nonempty subsets of the `T_x`
(`MeasureTheory.integrable_mul_prod_regroup_and_norm_integral_le`, by induction on the family).

## Provenance

Ported from scottnarmstrong/balaban-lean `ed64dadd`, `Balaban/Polymer/Regroup.lean`. The origin's
definitions `keyTerms`, `keyWeight` are unfolded into the statements;
`regroup_prod_bound_aux` ↦ `integrable_mul_prod_regroup_and_norm_integral_le`,
`regroup_prod_bound` ↦ `integrable_prod_regroup` and `norm_integral_prod_regroup_le`.
-/

@[expose] public section

open Finset

namespace MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {T X : Type*} [DecidableEq X]
  {key : T → X} {U : Finset T}

theorem prod_filter_one_add_sub_one_eq_sum [DecidableEq T] {R : Type*} [CommRing R] (key : T → X)
    (U : Finset T) (g : T → R) (x : X) :
    ∏ t ∈ U with key t = x, (1 + g t) - 1 =
      ∑ A ∈ (U.filter fun t => key t = x).powerset.erase ∅, ∏ t ∈ A, g t := by
  rw [prod_one_add, sum_erase_eq_sub (empty_mem_powerset _), prod_empty]

/-- **The product bound of the grouped weights**, strengthened by a product of weights whose keys
lie outside the family of keys. -/
theorem integrable_mul_prod_regroup_and_norm_integral_le (f : T → Ω → ℂ) (b : T → ℝ)
    (hint : ∀ C ⊆ U, Integrable (fun ω => ∏ t ∈ C, f t ω) μ)
    (hprod : ∀ C ⊆ U, ‖∫ ω, ∏ t ∈ C, f t ω ∂μ‖ ≤ ∏ t ∈ C, b t) (𝒞 : Finset X) :
    ∀ C₀ ⊆ U, (∀ t ∈ C₀, key t ∉ 𝒞) →
      Integrable (fun ω => (∏ t ∈ C₀, f t ω) *
        ∏ x ∈ 𝒞, (∏ t ∈ U with key t = x, (1 + f t ω) - 1)) μ ∧
      ‖∫ ω, (∏ t ∈ C₀, f t ω) * ∏ x ∈ 𝒞, (∏ t ∈ U with key t = x, (1 + f t ω) - 1) ∂μ‖ ≤
        (∏ t ∈ C₀, b t) * ∏ x ∈ 𝒞, (∏ t ∈ U with key t = x, (1 + b t) - 1) := by
  classical
  induction 𝒞 using Finset.induction_on with
  | empty =>
    intro C₀ hC₀ _
    simp only [prod_empty, mul_one]
    exact ⟨hint C₀ hC₀, hprod C₀ hC₀⟩
  | insert x 𝒞' hx ih =>
    intro C₀ hC₀ hkey
    have hdisj : ∀ A ∈ (U.filter fun t => key t = x).powerset.erase ∅, Disjoint C₀ A := by
      intro A hA
      rw [Finset.disjoint_left]
      intro t ht htA
      have : key t = x := (mem_filter.1 (mem_powerset.1 (mem_of_mem_erase hA) htA)).2
      exact hkey t ht (this ▸ mem_insert_self _ _)
    have hsplit : ∀ ω, (∏ t ∈ C₀, f t ω) *
        ∏ y ∈ insert x 𝒞', (∏ t ∈ U with key t = y, (1 + f t ω) - 1) =
          ∑ A ∈ (U.filter fun t => key t = x).powerset.erase ∅,
            (∏ t ∈ C₀ ∪ A, f t ω) * ∏ y ∈ 𝒞', (∏ t ∈ U with key t = y, (1 + f t ω) - 1) := by
      intro ω
      rw [prod_insert hx, prod_filter_one_add_sub_one_eq_sum, sum_mul, mul_sum]
      refine sum_congr rfl fun A hA => ?_
      rw [prod_union (hdisj A hA)]
      ring
    have hsub : ∀ A ∈ (U.filter fun t => key t = x).powerset.erase ∅, C₀ ∪ A ⊆ U ∧
        ∀ t ∈ C₀ ∪ A, key t ∉ 𝒞' := by
      intro A hA
      have hAT := mem_powerset.1 (mem_of_mem_erase hA)
      refine ⟨union_subset hC₀ (hAT.trans (filter_subset _ _)), fun t ht => ?_⟩
      rcases mem_union.1 ht with ht | ht
      · exact fun h => hkey t ht (mem_insert_of_mem h)
      · have : key t = x := (mem_filter.1 (hAT ht)).2
        rw [this]; exact hx
    refine ⟨?_, ?_⟩
    · simp_rw [hsplit]
      exact integrable_finsetSum _ fun A hA => (ih (C₀ ∪ A) (hsub A hA).1 (hsub A hA).2).1
    · simp_rw [hsplit]
      rw [integral_finsetSum _ fun A hA => (ih (C₀ ∪ A) (hsub A hA).1 (hsub A hA).2).1]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ A ∈ (U.filter fun t => key t = x).powerset.erase ∅,
            ‖∫ ω, (∏ t ∈ C₀ ∪ A, f t ω) *
              ∏ y ∈ 𝒞', (∏ t ∈ U with key t = y, (1 + f t ω) - 1) ∂μ‖
          ≤ ∑ A ∈ (U.filter fun t => key t = x).powerset.erase ∅,
            (∏ t ∈ C₀ ∪ A, b t) * ∏ y ∈ 𝒞', (∏ t ∈ U with key t = y, (1 + b t) - 1) :=
            sum_le_sum fun A hA => (ih (C₀ ∪ A) (hsub A hA).1 (hsub A hA).2).2
        _ = (∏ t ∈ C₀, b t) *
            ∏ y ∈ insert x 𝒞', (∏ t ∈ U with key t = y, (1 + b t) - 1) := by
            rw [prod_insert hx, prod_filter_one_add_sub_one_eq_sum, sum_mul, mul_sum]
            refine sum_congr rfl fun A hA => ?_
            rw [prod_union (hdisj A hA)]
            ring

/-- The products of the grouped weights over a family of keys are integrable. -/
theorem integrable_prod_regroup (f : T → Ω → ℂ) (b : T → ℝ)
    (hint : ∀ C ⊆ U, Integrable (fun ω => ∏ t ∈ C, f t ω) μ)
    (hprod : ∀ C ⊆ U, ‖∫ ω, ∏ t ∈ C, f t ω ∂μ‖ ≤ ∏ t ∈ C, b t) (𝒞 : Finset X) :
    Integrable (fun ω => ∏ x ∈ 𝒞, (∏ t ∈ U with key t = x, (1 + f t ω) - 1)) μ := by
  simpa using (integrable_mul_prod_regroup_and_norm_integral_le μ f b hint hprod 𝒞 ∅
    (empty_subset _) fun t ht => absurd ht (notMem_empty t)).1

/-- **The product bound of the grouped weights**:
`‖∫ ∏_{x ∈ 𝒞} F x‖ ≤ ∏_{x ∈ 𝒞} (∏_{t ∈ U, key t = x} (1 + b t) - 1)` for the grouped weights
`F x = ∏_{t ∈ U, key t = x} (1 + f t) - 1`. -/
theorem norm_integral_prod_regroup_le (f : T → Ω → ℂ) (b : T → ℝ)
    (hint : ∀ C ⊆ U, Integrable (fun ω => ∏ t ∈ C, f t ω) μ)
    (hprod : ∀ C ⊆ U, ‖∫ ω, ∏ t ∈ C, f t ω ∂μ‖ ≤ ∏ t ∈ C, b t) (𝒞 : Finset X) :
    ‖∫ ω, ∏ x ∈ 𝒞, (∏ t ∈ U with key t = x, (1 + f t ω) - 1) ∂μ‖ ≤
      ∏ x ∈ 𝒞, (∏ t ∈ U with key t = x, (1 + b t) - 1) := by
  simpa using (integrable_mul_prod_regroup_and_norm_integral_le μ f b hint hprod 𝒞 ∅
    (empty_subset _) fun t ht => absurd ht (notMem_empty t)).2

end MeasureTheory
