/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.WeylAlgebra

/-!
# Reparametrization of gauge gradings

A surjective change of gauge parameters preserves every homogeneous subspace.
Neither injectivity of the parametrization nor faithfulness of the action is needed.
-/

@[expose] public section

open scoped InnerProductSpace

variable {V F G G' : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [AddCommGroup G] [AddCommGroup G']

/-- Testing the gauge relation after a surjective change of parameters tests
exactly the original homogeneous subspace. -/
theorem gaugeGrading_comp_surjective (u : G → F →L[ℂ] F) (d : G →+ V)
    (f : G' →+ G) (hf : Function.Surjective f) (δ : V) :
    gaugeGrading (u ∘ f) (d.comp f) δ = gaugeGrading u d δ := by
  ext Υ
  constructor
  · intro h a
    obtain ⟨b, rfl⟩ := hf a
    exact h b
  · intro h a
    exact h (f a)
