/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.Matrix.Basis

/-!
# Linear functionals on matrix fields as trace pairings

For a finite index type `β` and square matrices over a commutative ring `R`, every `R`-linear
functional `ℓ` on the fields `β → Matrix m m R` is the bilinear trace pairing with the field of its
values on the matrix units: `ℓ δ = ∑_b tr (δ b F b)`, `F b = ∑_{i,j} ℓ (E_{ij} at b) E_{ji}`
(`Matrix.apply_eq_sum_trace_mul_sum_single`), and the pairing is nondegenerate
(`Matrix.eq_of_forall_sum_trace_mul_eq`), so the representing field is unique. This is the
gradient of a functional of matrix-valued lattice fields for the pairing `∑_b tr (A(b) B(b))`
(T. Bałaban, CMP 102 (1985) 277, the pairing `⟨·, ·⟩` of (84)–(90) up to the normalisation of
the trace).

## Searches

Mathlib `d13f23b7` has `Matrix.trace_mul_single`, `Matrix.trace_single_mul` and
`Matrix.matrix_eq_sum_single`; no representation of functionals on matrix fields by the trace
pairing (grep `single j i`, `trace_mul_single`, `traceDual` over Mathlib and the carrier; the
carrier's `LatticeGauge.traceRiesz` is the abstract Riesz map of a faithful trace on one copy).
-/

@[expose] public section

open Finset

namespace Matrix

variable {β m R : Type*} [Fintype β] [DecidableEq β] [Fintype m] [DecidableEq m] [CommRing R]

/-- A linear functional on matrices reads the entries: `φ M = ∑_{i,j} M_{ij} φ (E_{ij})`. -/
theorem linearMap_apply_eq_sum_mul_single (φ : Matrix m m R →ₗ[R] R) (M : Matrix m m R) :
    φ M = ∑ i, ∑ j, M i j * φ (single i j 1) := by
  conv_lhs => rw [matrix_eq_sum_single M]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show single i j (M i j) = M i j • single i j (1 : R) by rw [smul_single, smul_eq_mul,
    mul_one], map_smul, smul_eq_mul]

/-- **A linear functional on matrix fields is a trace pairing**: for `ℓ` linear on
`β → Matrix m m R`, `ℓ δ = ∑_b tr (δ b F b)` with `F b = ∑_{i,j} ℓ (E_{ij} at b) E_{ji}`. -/
theorem apply_eq_sum_trace_mul_sum_single (ℓ : (β → Matrix m m R) →ₗ[R] R)
    (δ : β → Matrix m m R) :
    ℓ δ = ∑ b, (δ b * ∑ i, ∑ j, ℓ (Pi.single b (single i j 1)) • single j i 1).trace := by
  conv_lhs => rw [← Finset.univ_sum_single δ]
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have h := linearMap_apply_eq_sum_mul_single
    (ℓ ∘ₗ LinearMap.single R (fun _ : β ↦ Matrix m m R) b) (δ b)
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_single] at h
  rw [h, Matrix.mul_sum, trace_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_sum, trace_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_smul, trace_smul, trace_mul_single, MulOpposite.op_one, one_smul, smul_eq_mul,
    mul_comm]

omit [DecidableEq β] [DecidableEq m] in
/-- **The trace pairing of matrix fields is nondegenerate**: two fields with the same pairing
against every field are equal (test against the matrix units, `tr (E_{ij} F) = F_{ji}`). -/
theorem eq_of_forall_sum_trace_mul_eq {F G : β → Matrix m m R}
    (h : ∀ δ : β → Matrix m m R, ∑ b, (δ b * F b).trace = ∑ b, (δ b * G b).trace) : F = G := by
  classical
  funext b
  ext j i
  have hb := h (Pi.single b (single i j 1))
  have hs (H : β → Matrix m m R) :
      ∑ b', ((Pi.single b (single i j (1 : R)) : β → Matrix m m R) b' * H b').trace = H b j i := by
    rw [Finset.sum_eq_single b (fun b' _ hb' ↦ by rw [Pi.single_eq_of_ne hb', Matrix.zero_mul,
      trace_zero]) (fun hb' ↦ absurd (Finset.mem_univ b) hb'), Pi.single_eq_same,
      trace_single_mul, one_smul]
  rw [hs, hs] at hb
  exact hb

end Matrix
