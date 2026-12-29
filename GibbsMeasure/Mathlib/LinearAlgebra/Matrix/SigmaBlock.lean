/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.TraceListProd
public import GibbsMeasure.Mathlib.Algebra.BigOperators.Group.List.OfFn

/-!
# Adjoints and scalars of blocks placed between pieces

The adjoint of a block `B : Φ a → Φ b` placed between the pieces `a` and `b` of a disjoint union
(`Matrix.sigmaBlock`) is the adjoint block placed between the pieces exchanged
(`Matrix.conjTranspose_sigmaBlock`); scalars pass through the placement
(`Matrix.sigmaBlock_smul`). The trace of the transposed scaled factors listed backwards is the
product of the scalars times the trace of the factors (`Matrix.trace_list_ofFn_transpose_smul`):
the slab integrands `G_l = (c_l • F_l)ᵀ` of a chain, listed from the top, have the trace
`(∏_l c_l) tr (F_0 ⋯ F_{r-1})`; two such lists have the same trace when their scalar products and
factor traces agree (`Matrix.trace_list_ofFn_rev_eq_of_transpose_smul`).
-/

@[expose] public section

namespace Matrix

variable {O : Type*} {Φ : O → Type*} [DecidableEq O]

/-- **The adjoint of a block placed between two pieces** is the adjoint block placed between the
pieces exchanged. -/
theorem conjTranspose_sigmaBlock {S : Type*} [CommSemiring S] [StarRing S] (a b : O)
    (B : Matrix (Φ a) (Φ b) S) : (sigmaBlock a b B)ᴴ = sigmaBlock b a Bᴴ := by
  ext x y
  simp only [conjTranspose_apply, sigmaBlock, of_apply]
  by_cases h : y.1 = a ∧ x.1 = b
  · rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true ⟨h.2, h.1⟩)]
  · rw [dite_eq_right_of_eq_false (eq_false h),
      dite_eq_right_of_eq_false (eq_false fun h' ↦ h ⟨h'.2, h'.1⟩), star_zero]

/-- **Scalars pass through the placement of a block.** -/
theorem sigmaBlock_smul {S : Type*} [CommSemiring S] (a b : O) (c : S) (B : Matrix (Φ a) (Φ b) S) :
    sigmaBlock a b (c • B) = c • sigmaBlock a b B := by
  ext x y
  simp only [sigmaBlock, of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- **The trace of transposed scaled factors listed backwards**:
`tr ((c_{r-1} F_{r-1})ᵀ ⋯ (c_0 F_0)ᵀ) = (∏_l c_l) tr (F_0 ⋯ F_{r-1})`. -/
theorem trace_list_ofFn_transpose_smul {J S : Type*} [Fintype J] [DecidableEq J] [CommSemiring S]
    {n : ℕ} (c : Fin n → S) (F : Fin n → Matrix J J S) :
    trace (List.ofFn fun l ↦ (c l.rev • F l.rev)ᵀ).prod =
      (∏ l, c l) * trace (List.ofFn F).prod := by
  have h : (List.ofFn fun l ↦ (c l.rev • F l.rev)ᵀ).prod =
      (List.ofFn fun l ↦ c l • F l).prodᵀ := by
    rw [transpose_list_prod, List.map_ofFn, List.reverse_ofFn]
    rfl
  rw [h, trace_transpose, List.prod_ofFn_smul, trace_smul, smul_eq_mul]

/-- **Two lists of transposed scaled factors listed backwards have the same trace** if the
products of the scalars and the traces of the products of the factors agree. -/
theorem trace_list_ofFn_rev_eq_of_transpose_smul {J S : Type*} [Fintype J] [DecidableEq J]
    [CommSemiring S] {n : ℕ} {c c' : Fin n → S} {F F' G G' : Fin n → Matrix J J S}
    (hG : ∀ l, G l = (c l • F l)ᵀ) (hG' : ∀ l, G' l = (c' l • F' l)ᵀ)
    (hc : ∏ l, c l = ∏ l, c' l) (hF : trace (List.ofFn F).prod = trace (List.ofFn F').prod) :
    trace (List.ofFn fun l ↦ G l.rev).prod = trace (List.ofFn fun l ↦ G' l.rev).prod := by
  simp only [hG, hG']
  rw [trace_list_ofFn_transpose_smul, trace_list_ofFn_transpose_smul, hc, hF]

end Matrix
