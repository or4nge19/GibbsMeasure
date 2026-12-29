/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Basic.Complex.BigOperators

/-!
# The real coordinates of a complex matrix

`Matrix.realCoord M : (n × n) ⊕ (n × n) → ℝ` lists the real and the imaginary parts of the entries
of `M`; the real inner product of the coordinates is `Re tr (M M'ᴴ)`
(`Matrix.sum_realCoord_mul_realCoord`).
-/

@[expose] public section

open scoped ComplexConjugate

namespace Matrix

variable {n : Type*} [Fintype n]

/-- The real coordinates of a complex square matrix: the real and imaginary parts of the
entries. -/
def realCoord (M : Matrix n n ℂ) : (n × n) ⊕ (n × n) → ℝ :=
  Sum.elim (fun ij ↦ (M ij.1 ij.2).re) fun ij ↦ (M ij.1 ij.2).im

/-- `⟨M, M'⟩_ℝ = Re tr (M M'ᴴ)`. -/
theorem sum_realCoord_mul_realCoord (M M' : Matrix n n ℂ) :
    ∑ j, realCoord M j * realCoord M' j = (trace (M * M'ᴴ)).re := by
  simp only [realCoord, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, trace, diag_apply,
    Matrix.mul_apply, conjTranspose_apply, Complex.re_sum, Fintype.sum_prod_type,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Complex.mul_re]

end Matrix
