/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina

# Traces Against the Pauli Matrices

The Pauli matrices are a complete orthogonal family for the trace form on `M₂(ℂ)`:
`∑_b tr(σ^b A) tr(σ^b B) = 2 tr(AB) − tr A tr B` (`Matrix.sum_trace_pauli_mul_mul_trace_pauli_mul`),
so the colour contraction `∑_b Re tr(iσ^b A) Re tr(iσ^b B)` is invariant under simultaneous unitary
conjugation of `A` and `B` (`Matrix.sum_re_trace_I_smul_pauli_mul_conj`). An element of `SU(n)`
has `star W = adj W` (`Matrix.star_eq_adjugate_of_mem_specialUnitaryGroup`; for a unitary `V`,
`(adj V)⋆ = conj (det V) • V`, `Matrix.star_adjugate_of_mem_unitaryGroup`); for `n = 2` this is
the quaternion form `W = w⁰ + i w⃗·σ⃗`, `(w⁰)² + |w⃗|² = 1`, read through the traces:
`∑_b (Re tr(iσ^b W))² + (Re tr W)² = 4` (`Matrix.sum_sq_re_trace_I_smul_pauli_mul_add_sq`).

Staged for Mathlib (`Mathlib.LinearAlgebra.Matrix.Pauli`, next to the Pauli matrices staged in
GibbsMeasure). Searched at the pin `d13f23b7`: Mathlib has no Pauli matrices and no quaternion
form of `SU(2)`.
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.Pauli
public import Mathlib.LinearAlgebra.Matrix.Adjugate

@[expose] public section

open Complex

namespace Matrix

/-- **The adjugate of a unitary**: `(adj V)⋆ = conj (det V) • V`; at `det V = 1` this is
`star_eq_adjugate_of_mem_specialUnitaryGroup`. -/
theorem star_adjugate_of_mem_unitaryGroup {n α : Type*} [Fintype n] [DecidableEq n]
    [CommRing α] [StarRing α] {V : Matrix n n α} (hV : V ∈ unitaryGroup n α) :
    star V.adjugate = star V.det • V := by
  have h1 : V.adjugate = V.det • star V := by
    have hs : star V * V = 1 := (mem_unitaryGroup_iff').1 hV
    calc V.adjugate = (star V * V) * V.adjugate := by rw [hs, one_mul]
      _ = star V * (V * V.adjugate) := by rw [mul_assoc]
      _ = V.det • star V := by rw [Matrix.mul_adjugate, mul_smul_comm, mul_one]
  rw [h1, star_smul, star_star]

/-- An element of `SU(n)` has `star W = adj W`: both are its inverse. -/
theorem star_eq_adjugate_of_mem_specialUnitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℂ} (hW : W ∈ specialUnitaryGroup n ℂ) : star W = adjugate W := by
  obtain ⟨hu, hd⟩ := mem_specialUnitaryGroup_iff.1 hW
  have h1 : star W * W = 1 := (mem_unitaryGroup_iff'.1 hu)
  have h2 : W * adjugate W = 1 := by rw [mul_adjugate, hd, one_smul]
  calc star W = star W * (W * adjugate W) := by rw [h2, Matrix.mul_one]
    _ = adjugate W := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]

/-- **Completeness of the Pauli matrices**: `∑_b tr(σ^b A) tr(σ^b B) = 2 tr(AB) − tr A tr B`. -/
theorem sum_trace_pauli_mul_mul_trace_pauli_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ b, trace (pauli b * A) * trace (pauli b * B) = 2 * trace (A * B) - trace A * trace B := by
  simp only [Fin.sum_univ_three, trace, diag, Matrix.mul_apply, Fin.sum_univ_two, pauli]
  simp
  ring_nf
  rw [I_sq]
  ring

/-- **The `SU(2)` quaternion identity**: `∑_b (Re tr(iσ^b W))² + (Re tr W)² = 4`. -/
theorem sum_sq_re_trace_I_smul_pauli_mul_add_sq {W : Matrix (Fin 2) (Fin 2) ℂ}
    (hW : W ∈ specialUnitaryGroup (Fin 2) ℂ) :
    ∑ b, (trace ((I • pauli b) * W)).re ^ 2 + (trace W).re ^ 2 = 4 := by
  have hs := star_eq_adjugate_of_mem_specialUnitaryGroup hW
  rw [adjugate_fin_two] at hs
  have h11 : W 1 1 = star (W 0 0) := by
    have := congrArg (fun M ↦ M 0 0) hs
    simpa [star_apply] using this.symm
  have h10 : W 1 0 = -star (W 0 1) := by
    have := congrArg (fun M ↦ M 1 0) hs
    simp only [Fin.isValue, star_apply, RCLike.star_def, of_apply, cons_val', cons_val_zero,
      cons_val_fin_one, cons_val_one] at this
    rw [star_def, this, neg_neg]
  have hu : W * star W = 1 := mem_unitaryGroup_iff.1 (mem_specialUnitaryGroup_iff.1 hW).1
  have hn := congrArg (fun M ↦ M 0 0) hu
  simp only [Matrix.mul_apply, Fin.sum_univ_two, star_apply, one_apply_eq] at hn
  have hn' := congrArg re hn
  simp only [add_re, mul_re, star_def, conj_re, conj_im, one_re] at hn'
  simp only [Fin.sum_univ_three, trace, diag, Matrix.mul_apply, Fin.sum_univ_two, pauli,
    Matrix.smul_apply, smul_eq_mul, h11, h10]
  simp
  nlinarith [hn']

/-- The colour contraction through the trace forms:
`∑_b Re tr(iσ^b A) Re tr(iσ^b B) = (Re(2 tr(A Bᴴ) − tr A tr Bᴴ) − Re(2 tr(AB) − tr A tr B)) / 2`. -/
theorem sum_re_trace_I_smul_pauli_mul_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ b, (trace ((I • pauli b) * A)).re * (trace ((I • pauli b) * B)).re =
      ((2 * trace (A * Bᴴ) - trace A * trace Bᴴ).re - (2 * trace (A * B) - trace A * trace B).re) /
        2 := by
  have hc (b : Fin 3) : trace (pauli b * Bᴴ) = star (trace (pauli b * B)) := by
    rw [← trace_conjTranspose, conjTranspose_mul, (isHermitian_pauli b).eq, trace_mul_comm]
  have h1 := sum_trace_pauli_mul_mul_trace_pauli_mul A Bᴴ
  have h2 := sum_trace_pauli_mul_mul_trace_pauli_mul A B
  simp only [hc] at h1
  rw [← h1, ← h2, Complex.re_sum, Complex.re_sum, ← Finset.sum_sub_distrib, div_eq_mul_inv,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [smul_mul_assoc, trace_smul, smul_eq_mul, mul_re, I_re, I_im, star_def, conj_re,
    conj_im]
  ring

/-- **The colour contraction is invariant under unitary conjugation**: for unitary `h`,
`∑_b Re tr(iσ^b hAh*) Re tr(iσ^b hBh*) = ∑_b Re tr(iσ^b A) Re tr(iσ^b B)`. -/
theorem sum_re_trace_I_smul_pauli_mul_conj {h : Matrix (Fin 2) (Fin 2) ℂ}
    (hh : h ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ)) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ b, (trace ((I • pauli b) * (h * A * star h))).re *
        (trace ((I • pauli b) * (h * B * star h))).re =
      ∑ b, (trace ((I • pauli b) * A)).re * (trace ((I • pauli b) * B)).re := by
  have hu : star h * h = 1 := Unitary.star_mul_self_of_mem hh
  have htr (X : Matrix (Fin 2) (Fin 2) ℂ) : trace (h * X * star h) = trace X := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, hu, Matrix.one_mul]
  have hmul (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
      h * X * star h * (h * Y * star h) = h * (X * Y) * star h := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star h) h, hu, Matrix.one_mul]
  have hct (X : Matrix (Fin 2) (Fin 2) ℂ) : (h * X * star h)ᴴ = h * Xᴴ * star h := by
    rw [conjTranspose_mul, conjTranspose_mul, ← star_eq_conjTranspose, star_star,
      star_eq_conjTranspose, Matrix.mul_assoc]
  rw [sum_re_trace_I_smul_pauli_mul_mul, sum_re_trace_I_smul_pauli_mul_mul, hct, hmul, hmul, htr,
    htr, htr, htr, htr]

end Matrix
