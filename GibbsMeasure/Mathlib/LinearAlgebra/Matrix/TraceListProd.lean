/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.MeasureTheory.Function.L2Kernel.Trace
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The trace of a product of matrices as a sum over closed paths

For square matrices `M₀, …, M_{N-1}` over a commutative semiring,

`tr (M₀ M₁ ⋯ M_{N-1}) = ∑_{x : Fin N → J} ∏ᵢ Mᵢ(xᵢ, x_{i+1})`,

the indices modulo `N` (`Matrix.trace_list_ofFn_prod`). It is the finite-dimensional form of the
cyclic trace formula of kernel operators (`MeasureTheory.tsum_inner_list_prod_apply_eq_integral_
cyclicKernel`), and is proved the same way: the first two matrices are merged and the second
index of the cycle is summed out (`Fin.insertNth`).

Searched (pin `d13f23b7`): `LinearAlgebra/Matrix/{Trace,Mul}.lean`, `Data/Matrix/*` have
`trace_mul_comm` and `trace_mul_cycle` for two and three factors, and no closed-path formula for
`List.prod`.
-/

@[expose] public section

open MeasureTheory.CyclicKernel

namespace Matrix

variable {R J : Type*} [CommSemiring R] [Fintype J] [DecidableEq J]

/-- **The trace of a product of matrices** is the sum over the closed paths of the products of
the entries: `tr (M₀ M₁ ⋯ M_{n+1}) = ∑_x ∏ᵢ Mᵢ(xᵢ, x_{i+1})`, indices modulo `n + 2`. -/
theorem trace_list_ofFn_prod :
    ∀ {n : ℕ} (M : Fin (n + 2) → Matrix J J R),
      trace (List.ofFn M).prod = ∑ x : Fin (n + 2) → J, ∏ i, M i (x i) (x (finRotate (n + 2) i))
  | 0, M => by
    calc trace (List.ofFn M).prod = ∑ a, ∑ b, M 0 a b * M 1 b a := by
          simp [trace, mul_apply]
      _ = ∑ p : J × J, M 0 p.1 p.2 * M 1 p.2 p.1 :=
          (Fintype.sum_prod_type' (fun a b ↦ M 0 a b * M 1 b a)).symm
      _ = ∑ x : Fin 2 → J, ∏ i, M i (x i) (x (finRotate 2 i)) := by
          refine Fintype.sum_equiv (piFinTwoEquiv fun _ ↦ J).symm _ _ fun p ↦ ?_
          rw [Fin.prod_univ_two]
          rfl
  | n + 1, M => by
    set M' : Fin (n + 2) → Matrix J J R := Fin.cons (M 0 * M 1) fun j ↦ M j.succ.succ with hM'
    have hprod : (List.ofFn M').prod = (List.ofFn M).prod := by
      rw [List.ofFn_succ, List.ofFn_succ (n := n + 2), List.ofFn_succ (n := n + 1),
        List.prod_cons, List.prod_cons, List.prod_cons, ← mul_assoc]
      simp [hM']
    rw [← hprod, trace_list_ofFn_prod M']
    symm
    rw [← (Fin.insertNthEquiv (fun _ ↦ J) 1).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [Fin.insertNthEquiv_apply]
    have hx0 : ∀ y : J, Fin.insertNth (α := fun _ ↦ J) 1 y x 0 = x 0 := fun y ↦ by
      rw [← one_succAbove_zero n, Fin.insertNth_apply_succAbove]
    have hxs : ∀ (y : J) (i : Fin (n + 1)),
        Fin.insertNth (α := fun _ ↦ J) 1 y x i.succ.succ = x i.succ := fun y i ↦ by
      rw [← one_succAbove_succ i, Fin.insertNth_apply_succAbove]
    have h1 : ∀ y : J, Fin.insertNth (α := fun _ ↦ J) 1 y x 1 = y := fun y ↦
      Fin.insertNth_apply_same _ _ _
    have h1' : ∀ y : J, Fin.insertNth (α := fun _ ↦ J) 1 y x (Fin.succ (0 : Fin (n + 2))) = y :=
      h1
    rw [Fin.prod_univ_succ (n := n + 1), hM', Fin.cons_zero, mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Fin.prod_univ_succ (n := n + 2), Fin.prod_univ_succ (n := n + 1), finRotate_zero_eq,
      hx0, h1, finRotate_one_eq, h1', hxs, mul_assoc, finRotate_apply, zero_add]
    congr 2
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Fin.cons_succ, finRotate_succ_succ, hxs, Fin.insertNth_apply_succAbove]

end Matrix
