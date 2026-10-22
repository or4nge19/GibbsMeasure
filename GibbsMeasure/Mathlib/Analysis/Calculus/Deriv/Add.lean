/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# The derivative of a sum over a list

`HasDerivAt.list_sum_map`: the derivative of `y ↦ ∑_{i ∈ l} f i y` is `∑_{i ∈ l} f' i`.

Intended home: `Mathlib/Analysis/Calculus/Deriv/Add.lean`.

## Searches

Mathlib `d13f23b7` has `HasDerivAt.sum` for `Finset` sums; no form for the sum over a list.
-/

@[expose] public section

theorem HasDerivAt.list_sum_map {𝕜 ι E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (l : List ι) {f : ι → 𝕜 → E} {f' : ι → E} {x : 𝕜}
    (h : ∀ i ∈ l, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun y ↦ (l.map fun i ↦ f i y).sum) (l.map f').sum x := by
  induction l with
  | nil => simpa using hasDerivAt_const x (0 : E)
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h i (by simp)).add (ih fun j hj ↦ h j (by simp [hj]))
