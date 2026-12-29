/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepSources
public import Mathlib.MeasureTheory.Measure.Count

/-!
# Counterexamples for reference normalizer hypotheses

Zero and infinite reference normalizers give zero normalized fibre mass. The infinite
example uses an S-finite counting slice, so S-finiteness alone does not ensure unit mass.
-/

@[expose] public section

noncomputable section

open MeasureTheory LatticeGauge.LargeField Set
open scoped ENNReal

/-- A zero reference normalizer gives zero fibre mass. -/
theorem normalizer_nonzero_falsifier :
    let ν : Measure (ZMod 2) := Measure.dirac 1
    let Λ : Finset Unit := Finset.univ
    referenceNormalizer ν Λ ∅ ∅ (fun _ ↦ 0) = 0 ∧
      (∫⁻ ξ, referenceWeight Λ ∅ (fun _ ↦ 0) ξ /
        referenceNormalizer ν Λ ∅ ∅ (fun _ ↦ 0) ∂islandSlice ν Λ ∅) ≠ 1 := by
  dsimp only
  have hw : referenceWeight (Finset.univ : Finset Unit) (∅ : Set (ZMod 2))
      (fun _ ↦ 0) = 0 := by ext ξ; simp [referenceWeight]
  simp only [referenceNormalizer]
  simp_rw [hw]
  simp

/-- An infinite reference normalizer gives zero fibre mass even on an S-finite slice. -/
theorem normalizer_finite_falsifier :
    let ν : Measure ℕ := Measure.count
    let Λ : Finset Unit := Finset.univ
    SFinite (islandSlice ν Λ ∅) ∧
      referenceNormalizer ν Λ ∅ univ (fun _ ↦ 0) = ∞ ∧
      (∫⁻ ξ, referenceWeight Λ univ (fun _ ↦ 0) ξ /
        referenceNormalizer ν Λ ∅ univ (fun _ ↦ 0) ∂islandSlice ν Λ ∅) ≠ 1 := by
  dsimp only
  have hZ : referenceNormalizer (Measure.count : Measure ℕ) (Finset.univ : Finset Unit)
      ∅ univ (fun _ ↦ 0) = ∞ := by
    simp only [referenceNormalizer, referenceWeight, mem_univ, implies_true,
      Set.ofPred_true, indicator_univ, neg_zero, Real.exp_zero, ENNReal.ofReal_one,
      lintegral_one]
    change Measure.pi (fun _ : Unit ↦ (Measure.count : Measure ℕ)) univ = ∞
    simp [Measure.pi_univ]
  refine ⟨?_, hZ, ?_⟩
  · simp only [islandSlice]
    infer_instance
  · rw [hZ]
    simp
