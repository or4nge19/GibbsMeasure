/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Bochner integrals are determined by their images under continuous linear functionals

Two integrable functions into a real Banach space have the same Bochner integral as soon as every
continuous linear functional has the same integral along both
(`MeasureTheory.integral_eq_of_forall_dual_integral_eq`): Bochner integration commutes with
continuous linear maps (`ContinuousLinearMap.integral_comp_comm`), and continuous linear
functionals separate points (`SeparatingDual.eq_iff_forall_dual_eq`). This is how a scalar
identity between integrals (an integration by parts, a change of variables) is lifted to
vector-valued integrands.
-/

@[expose] public section

namespace MeasureTheory

variable {α G : Type*} {mα : MeasurableSpace α} {μ : Measure α}
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

/-- Two integrable `G`-valued functions have equal Bochner integrals if every continuous linear
functional `ℓ` gives `∫ ℓ ∘ f = ∫ ℓ ∘ g`. -/
theorem integral_eq_of_forall_dual_integral_eq {f g : α → G} (hf : Integrable f μ)
    (hg : Integrable g μ) (h : ∀ ℓ : StrongDual ℝ G, ∫ a, ℓ (f a) ∂μ = ∫ a, ℓ (g a) ∂μ) :
    ∫ a, f a ∂μ = ∫ a, g a ∂μ :=
  (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun ℓ ↦ by
    rw [← ℓ.integral_comp_comm hf, ← ℓ.integral_comp_comm hg]
    exact h ℓ

end MeasureTheory
