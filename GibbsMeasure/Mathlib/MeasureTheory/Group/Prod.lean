/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Splitting the coordinates of a product of Haar measures

For a left-invariant probability `ν` on a group, `(a, b) ↦ a⁻¹ * b` sends `ν ⊗ ν` to `ν`
(`measurePreserving_prod_inv_mul` followed by the second projection). Coordinatewise, gluing two
independent `ν`-distributed halves into one coordinate is measure preserving from `ν^{ι ⊕ ι}` to
`ν^ι` (`MeasureTheory.measurePreserving_pi_sum_inv_mul`). This is how a lattice gauge field is
split into half-links at the midpoints of its links. For `ν` also invariant under inversion, the
product Haar measure is invariant under `W' ↦ W W'⁻¹` (`MeasureTheory.integral_pi_mul_inv`).
-/

public section

namespace MeasureTheory

variable {G ι : Type*} [MeasurableSpace G] [Group G] [MeasurableMul₂ G] [MeasurableInv G]
  [Fintype ι]

theorem measurePreserving_pi_sum_inv_mul (ν : Measure G) [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] :
    MeasurePreserving (fun (V : ι ⊕ ι → G) (i : ι) ↦ (V (.inl i))⁻¹ * V (.inr i))
      (Measure.pi fun _ ↦ ν) (Measure.pi fun _ ↦ ν) :=
  (measurePreserving_pi (fun _ ↦ ν.prod ν) (fun _ ↦ ν) (f := fun _ z ↦ z.1⁻¹ * z.2)
    fun _ ↦ measurePreserving_snd.comp (measurePreserving_prod_inv_mul ν ν)).comp
    ((MeasurePreserving.symm _ (measurePreserving_arrowProdEquivProdArrow G G ι
      (fun _ ↦ ν) (fun _ ↦ ν))).comp (measurePreserving_sumPiEquivProdPi fun _ ↦ ν))

omit [Fintype ι] in
/-- **A product of invariant measures is invariant under `W' ↦ W W'⁻¹`**, for a measure on the
factor invariant under left multiplication and inversion. -/
theorem integral_pi_mul_inv {V : Type*} [Fintype V] (ν : Measure G) [SigmaFinite ν]
    [ν.IsMulLeftInvariant] [ν.IsInvInvariant] (W : V → G) {f : (V → G) → ℝ} (hf : Measurable f) :
    ∫ W', f (fun x ↦ W x * (W' x)⁻¹) ∂Measure.pi (fun _ ↦ ν) =
      ∫ X, f X ∂Measure.pi fun _ ↦ ν := by
  have hmp : MeasurePreserving (fun (W' : V → G) (x : V) ↦ W x * (W' x)⁻¹)
      (Measure.pi fun _ ↦ ν) (Measure.pi fun _ ↦ ν) :=
    measurePreserving_pi _ _ fun x ↦
      (measurePreserving_mul_left ν (W x)).comp (Measure.measurePreserving_inv ν)
  conv_rhs => rw [← hmp.map_eq]
  rw [integral_map hmp.measurable.aemeasurable hf.aestronglyMeasurable]

end MeasureTheory
