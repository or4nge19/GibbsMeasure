/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.Complex.RealForm

/-!
# Complex coordinates on a real subspace of self-adjoint elements

The same real basis gives coordinates for both components of the complex span.
-/

@[expose] public section

open Complex ComplexStarModule

namespace Submodule

variable {A : Type*} [AddCommGroup A] [Module ℂ A] [StarAddMonoid A] [StarModule ℂ A]
  {S : Submodule ℝ A}

theorem mem_span_complex_iff_of_selfAdjoint (hS : S ≤ selfAdjoint.submodule ℝ A) {z : A} :
    z ∈ span ℂ (S : Set A) ↔ (ℜ z : A) ∈ S ∧ (ℑ z : A) ∈ S := by
  rw [mem_span_complex_iff]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    let a : selfAdjoint A := ⟨x, hS hx⟩
    let b : selfAdjoint A := ⟨y, hS hy⟩
    change (ℜ ((a : A) + I • (b : A)) : A) ∈ S ∧ (ℑ ((a : A) + I • (b : A)) : A) ∈ S
    simp only [map_add, realPart_I_smul, imaginaryPart_I_smul, selfAdjoint.realPart_coe,
      selfAdjoint.imaginaryPart_coe, neg_zero, add_zero, zero_add]
    exact ⟨hx, hy⟩
  · exact fun h ↦ ⟨_, h.1, _, h.2, realPart_add_I_smul_imaginaryPart z⟩

/-- Reconstruction on the complex span in the coordinates of the two real components. -/
theorem sum_repr_smul_of_mem_span_complex {κ : Type*} [Fintype κ] (b : Module.Basis κ ℝ S)
    (hS : S ≤ selfAdjoint.submodule ℝ A) {z : A} (hz : z ∈ span ℂ (S : Set A)) :
    let h := (mem_span_complex_iff_of_selfAdjoint hS).1 hz
    ∑ i, ((b.repr ⟨ℜ z, h.1⟩ i : ℂ) + I * (b.repr ⟨ℑ z, h.2⟩ i : ℂ)) • (b i : A) = z := by
  intro h
  have he (x : S) : ∑ i, b.repr x i • (b i : A) = (x : A) := by
    simpa only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul] using
      congrArg (fun y : S ↦ (y : A)) (b.sum_repr x)
  simp only [add_smul, mul_smul, Complex.coe_smul, Finset.sum_add_distrib, ← Finset.smul_sum,
    he]
  exact realPart_add_I_smul_imaginaryPart z

end Submodule
