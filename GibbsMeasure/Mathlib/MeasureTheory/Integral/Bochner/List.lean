/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Integrals of sums over a list

* `MeasureTheory.integrable_list_sum_map`: a list sum of integrable functions is integrable;
* `MeasureTheory.integral_list_sum_map`: the integral of a list sum is the list sum of the
  integrals.

Intended home: `Mathlib/MeasureTheory/Integral/Bochner/Basic.lean`.

## Searches

Mathlib `d13f23b7` has `MeasureTheory.integrable_finsetSum` and `MeasureTheory.integral_finsetSum`
for `Finset` sums; no form for the sum over a list (with repetitions).
-/

@[expose] public section

namespace MeasureTheory

variable {α ι E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]

theorem integrable_list_sum_map (l : List ι) {f : ι → α → E}
    (h : ∀ i ∈ l, Integrable (f i) μ) : Integrable (fun a ↦ (l.map fun i ↦ f i a).sum) μ := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h i (by simp)).add (ih fun j hj ↦ h j (by simp [hj]))

theorem integral_list_sum_map [NormedSpace ℝ E] (l : List ι) {f : ι → α → E}
    (h : ∀ i ∈ l, Integrable (f i) μ) :
    ∫ a, (l.map fun i ↦ f i a).sum ∂μ = (l.map fun i ↦ ∫ a, f i a ∂μ).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [integral_add (h i (by simp)) (integrable_list_sum_map l fun j hj ↦ h j (by simp [hj])),
      ih fun j hj ↦ h j (by simp [hj])]

end MeasureTheory
