/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.MeasureTheory.Measure.Sigma
public import GibbsMeasure.Mathlib.MeasureTheory.Measure.Count
public import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-!
# Fibrewise equivalences of a disjoint union, and permutations of a countable space

* `MeasurableEquiv.sigmaCongrRight`: fibrewise measurable equivalences `β a ≃ᵐ γ a` give a
  measurable equivalence `Σ a, β a ≃ᵐ Σ a, γ a`; it carries `Measure.sigma μ` to
  `Measure.sigma ν` when each fibre map carries `μ a` to `ν a`
  (`MeasureTheory.MeasurePreserving.sigmaCongrRight`).
* `MeasurableEquiv.ofCountable`: an equivalence of countable spaces with measurable singletons is
  a measurable equivalence; it preserves counting measure
  (`MeasurableEquiv.measurePreserving_count`).
-/

@[expose] public section

open MeasureTheory

namespace MeasurableEquiv

variable {ι : Type*} {β γ : ι → Type*} [∀ a, MeasurableSpace (β a)] [∀ a, MeasurableSpace (γ a)]

/-- **Fibrewise measurable equivalences of a disjoint union**: `⟨a, x⟩ ↦ ⟨a, e a x⟩`. -/
def sigmaCongrRight (e : ∀ a, β a ≃ᵐ γ a) : (Σ a, β a) ≃ᵐ Σ a, γ a where
  toEquiv := Equiv.sigmaCongrRight fun a ↦ (e a).toEquiv
  measurable_toFun := measurable_sigma_iff.2 fun a ↦ (measurable_sigmaMk a).comp (e a).measurable
  measurable_invFun :=
    measurable_sigma_iff.2 fun a ↦ (measurable_sigmaMk a).comp (e a).symm.measurable

@[simp]
theorem sigmaCongrRight_apply (e : ∀ a, β a ≃ᵐ γ a) (z : Σ a, β a) :
    sigmaCongrRight e z = ⟨z.1, e z.1 z.2⟩ :=
  rfl

/-- **An equivalence of countable spaces with measurable singletons is measurable.** -/
def ofCountable {α α' : Type*} [MeasurableSpace α] [MeasurableSpace α'] [Countable α]
    [Countable α'] [MeasurableSingletonClass α] [MeasurableSingletonClass α'] (π : α ≃ α') :
    α ≃ᵐ α' where
  toEquiv := π
  measurable_toFun := measurable_of_countable _
  measurable_invFun := measurable_of_countable _

@[simp]
theorem ofCountable_apply {α α' : Type*} [MeasurableSpace α] [MeasurableSpace α'] [Countable α]
    [Countable α'] [MeasurableSingletonClass α] [MeasurableSingletonClass α'] (π : α ≃ α')
    (x : α) : ofCountable π x = π x :=
  rfl

end MeasurableEquiv

namespace MeasureTheory.MeasurePreserving

variable {ι : Type*} {β γ : ι → Type*} [∀ a, MeasurableSpace (β a)] [∀ a, MeasurableSpace (γ a)]

/-- **Fibrewise measure-preserving equivalences preserve the disjoint-union measure.** -/
theorem sigmaCongrRight {μ : ∀ a, Measure (β a)} {ν : ∀ a, Measure (γ a)}
    (e : ∀ a, β a ≃ᵐ γ a) (he : ∀ a, MeasurePreserving (e a) (μ a) (ν a)) :
    MeasurePreserving (MeasurableEquiv.sigmaCongrRight e) (Measure.sigma μ)
      (Measure.sigma ν) := by
  refine ⟨(MeasurableEquiv.sigmaCongrRight e).measurable, ?_⟩
  rw [Measure.sigma, Measure.sigma,
    Measure.map_sum (MeasurableEquiv.sigmaCongrRight e).measurable.aemeasurable]
  congr 1
  funext a
  rw [Measure.map_map (MeasurableEquiv.sigmaCongrRight e).measurable (measurable_sigmaMk a),
    ← (he a).map_eq, Measure.map_map (measurable_sigmaMk a) (e a).measurable]
  rfl

end MeasureTheory.MeasurePreserving
