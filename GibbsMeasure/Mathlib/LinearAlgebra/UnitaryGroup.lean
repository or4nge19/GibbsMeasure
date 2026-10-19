/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Traces on the unitary group

A unitary matrix has `A⁻¹ = star A`, so `tr (A * B⁻¹) = ∑ᵢⱼ Aᵢⱼ * star Bᵢⱼ` is the Frobenius
pairing of the entries, `tr A⁻¹ = star (tr A)`, and the trace is a class function. For a unitary
representation `ρ` these make `re tr ρ` an inversion-invariant class function and
`(g, h) ↦ re tr ρ (g * h⁻¹)` the real part of a Gram kernel, the form in which a plaquette cut by a
reflection plane enters reflection positivity.
-/

public section

namespace Matrix.UnitaryGroup

variable {n α : Type*} [Fintype n] [DecidableEq n] [CommRing α] [StarRing α]

theorem trace_mul_inv (A B : unitaryGroup n α) :
    trace ((A * B⁻¹ : unitaryGroup n α) : Matrix n n α) = ∑ i, ∑ j, A i j * star (B i j) := by
  simp [trace, Matrix.mul_apply, Matrix.star_apply]

theorem trace_inv (A : unitaryGroup n α) :
    trace ((A⁻¹ : unitaryGroup n α) : Matrix n n α) = star (trace (A : Matrix n n α)) := by
  rw [inv_val, star_eq_conjTranspose, trace_conjTranspose]

theorem trace_mul_mul_inv (A B : unitaryGroup n α) :
    trace ((A * B * A⁻¹ : unitaryGroup n α) : Matrix n n α) = trace (B : Matrix n n α) := by
  rw [mul_val, mul_val, trace_mul_cycle, ← mul_val, inv_mul_cancel, one_val, one_mul]

end Matrix.UnitaryGroup
