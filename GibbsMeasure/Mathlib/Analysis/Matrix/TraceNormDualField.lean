/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.TraceNormDual
public import GibbsMeasure.Mathlib.Analysis.Matrix.TraceNormChain
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.TraceDual

/-!
# Functionals on matrix fields bounded on each coordinate

For a finite index type `β` and a continuous linear functional `φ` on the fields
`β → Matrix n n ℂ` whose restriction to the coordinate `b` is bounded in the operator norm,
`‖φ (u at b)‖ ≤ K b ‖u‖`, the trace-pairing kernel of `φ` (`φ w = ∑_b tr (w b * g b)`,
`Matrix.apply_eq_sum_trace_mul_sum_single`) satisfies `‖g b‖ ≤ K b`: the operator norm is the
trace-norm dual (`Matrix.norm_le_of_forall_norm_trace_mul_le`) and the operator norm is at most
the trace norm.

## Main statements

* `Matrix.norm_le_traceNorm`: `‖z‖ ≤ ‖z‖₁` (the `L²` operator norm is at most the trace norm).
* `Matrix.exists_forall_eq_sum_trace_mul_and_norm_le`: the kernel of a functional on matrix fields
  bounded on each coordinate is bounded by the same constants.
-/

@[expose] public section

namespace Matrix

open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The operator norm is at most the trace norm**: `‖z‖ ≤ ‖z‖₁` (the largest singular value is
at most their sum, `LinearMap.norm_le_schattenNorm` at `p = 1`). -/
theorem norm_le_traceNorm (z : Matrix n n ℂ) : ‖z‖ ≤ traceNorm z := by
  rw [← norm_toContinuousLinearMap_toEuclideanLin z]
  exact LinearMap.norm_le_schattenNorm (toEuclideanLin z) one_pos

/-- **The kernel of a functional on matrix fields bounded on each coordinate**: if
`‖φ (u at b)‖ ≤ K b ‖u‖` for every coordinate `b` and every matrix `u`, then
`φ w = ∑_b tr (w b * g b)` for a field `g` with `‖g b‖ ≤ K b` (the kernel of
`apply_eq_sum_trace_mul_sum_single`, bounded by trace-norm duality). -/
theorem exists_forall_eq_sum_trace_mul_and_norm_le {β : Type*} [Fintype β] [DecidableEq β]
    (φ : (β → Matrix n n ℂ) →L[ℂ] ℂ) (K : β → ℝ) (hK0 : ∀ b, 0 ≤ K b)
    (hK : ∀ b (u : Matrix n n ℂ), ‖φ (Pi.single b u)‖ ≤ K b * ‖u‖) :
    ∃ g : β → Matrix n n ℂ, (∀ w, φ w = ∑ b, (w b * g b).trace) ∧ ∀ b, ‖g b‖ ≤ K b := by
  refine ⟨fun b ↦ ∑ i, ∑ j, φ (Pi.single b (single i j 1)) • single j i 1,
    fun w ↦ apply_eq_sum_trace_mul_sum_single φ.toLinearMap w, fun b ↦ ?_⟩
  refine norm_le_of_forall_norm_trace_mul_le (hK0 b) fun z ↦ ?_
  have h := apply_eq_sum_trace_mul_sum_single φ.toLinearMap (Pi.single b z)
  rw [Finset.sum_eq_single b (fun b' _ hb' ↦ by rw [Pi.single_eq_of_ne hb', zero_mul,
    trace_zero]) (fun hb ↦ absurd (Finset.mem_univ b) hb), Pi.single_eq_same] at h
  simp only [ContinuousLinearMap.coe_coe] at h
  rw [← h]
  exact (hK b z).trans (mul_le_mul_of_nonneg_left (norm_le_traceNorm z) (hK0 b))

end Matrix
