/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Probability.Moments.Hermite

/-!
# The centred mixed derivative under a relabelling of the sources

`ProbabilityTheory.centeredMixedDeriv m c l Φ` applies `∂_i^m - c` along the source coordinates of
the list `l`, one after the other, and evaluates at `0`. It sees the index type only through the
coordinates it differentiates: along an equivalence `e : ι ≃ κ` of index types, the list `l.map e`
acting on `Φ` gives the number that the list `l` gives on `z ↦ Φ (z ∘ e.symm)`.

* `ProbabilityTheory.centeredMixedDeriv_map_equiv`: the relabelling identity.
-/

@[expose] public section

namespace ProbabilityTheory

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- **The centred mixed derivative under a relabelling of the sources**: for an equivalence
`e : ι ≃ κ` of index types, `∏_{i ∈ l} (∂_{e i}^m - c) Φ (0)` equals
`∏_{i ∈ l} (∂_i^m - c) (z ↦ Φ (z ∘ e.symm)) (0)`. -/
theorem centeredMixedDeriv_map_equiv (e : ι ≃ κ) (m : ℕ) (c : ℝ) (l : List ι)
    (Φ : (κ → ℝ) → ℝ) :
    centeredMixedDeriv m c (l.map e) Φ = centeredMixedDeriv m c l fun z ↦ Φ (z ∘ e.symm) := by
  induction l generalizing Φ with
  | nil => simp only [List.map_nil, centeredMixedDeriv, Pi.zero_comp]
  | cons i l ih =>
    have hu : ∀ (z : ι → ℝ) (t : ℝ),
        Function.update z i t ∘ e.symm = Function.update (z ∘ e.symm) (e i) t := fun z t ↦ by
      rw [Function.update_comp_equiv, Equiv.symm_symm]
    simp only [List.map_cons, centeredMixedDeriv, ih, hu]

end ProbabilityTheory
