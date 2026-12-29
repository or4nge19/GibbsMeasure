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

On a disjoint union `J = Σ q, Φ q` of index sets, a matrix whose rows vanish off the piece
`Φ (a i)` contributes only along the closed paths through the pieces `a 0, a 1, …`
(`Matrix.trace_list_ofFn_prod_sigma`): the trace is the sum over the families `I i ∈ Φ (a i)`.
For the block `B : Matrix (Φ a) (Φ b) R` placed between the pieces `a` and `b`
(`Matrix.sigmaBlock`), this is the transfer sum of a cycle whose index sets change from one cut
to the next (`Matrix.trace_list_ofFn_prod_sigmaBlock`).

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
          simp [trace, Matrix.mul_apply]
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
    rw [Fin.prod_univ_succ (n := n + 1), hM', Fin.cons_zero, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Fin.prod_univ_succ (n := n + 2), Fin.prod_univ_succ (n := n + 1), finRotate_zero_eq,
      hx0, h1, finRotate_one_eq, h1', hxs, mul_assoc, finRotate_apply, zero_add]
    congr 2
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Fin.cons_succ, finRotate_succ_succ, hxs, Fin.insertNth_apply_succAbove]

/-! ### Matrices supported on pieces of a disjoint union -/

section Sigma

variable {O : Type*} {Φ : O → Type*} [∀ q, Fintype (Φ q)] [Fintype O]
  [DecidableEq (Σ q, Φ q)]

omit [∀ q, Fintype (Φ q)] [Fintype O] [DecidableEq (Σ q, Φ q)] in
/-- An element of a disjoint union read in the piece of its first coordinate. -/
theorem sigma_mk_cast_snd (z : Σ q, Φ q) {q : O} (hz : z.1 = q) :
    (⟨q, cast (congrArg Φ hz) z.2⟩ : Σ q, Φ q) = z := by
  obtain ⟨q', y⟩ := z
  subst hz
  rfl

/-- **The trace of a product of matrices supported on pieces of a disjoint union**: if the rows
of `Mᵢ` vanish off the piece `Φ (a i)`, the trace is the sum over the closed paths through the
pieces, `tr (M₀ ⋯ M_{n+1}) = ∑_{I i ∈ Φ (a i)} ∏ᵢ Mᵢ((a i, I i), (a (i + 1), I (i + 1)))`. -/
theorem trace_list_ofFn_prod_sigma {n : ℕ} (a : Fin (n + 2) → O)
    (M : Fin (n + 2) → Matrix (Σ q, Φ q) (Σ q, Φ q) R)
    (hM : ∀ i x y, M i x y ≠ 0 → x.1 = a i) :
    trace (List.ofFn M).prod = ∑ I : (i : Fin (n + 2)) → Φ (a i), ∏ i,
      M i ⟨a i, I i⟩ ⟨a (finRotate (n + 2) i), I (finRotate (n + 2) i)⟩ := by
  rw [trace_list_ofFn_prod]
  symm
  refine Fintype.sum_of_injective (fun I i ↦ (⟨a i, I i⟩ : Σ q, Φ q)) (fun I I' hI ↦ ?_) _ _
    (fun x hx ↦ ?_) fun I ↦ rfl
  · funext i
    exact eq_of_heq (Sigma.mk.inj_iff.1 (congrFun hI i)).2
  · have hx' : ∃ i, (x i).1 ≠ a i := by
      by_contra hne
      push Not at hne
      exact hx ⟨fun i ↦ cast (congrArg Φ (hne i)) (x i).2,
        funext fun i ↦ sigma_mk_cast_snd (x i) (hne i)⟩
    obtain ⟨i, hi⟩ := hx'
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by
      by_contra h0
      exact hi (hM i _ _ h0))

variable [DecidableEq O]

/-- **The block `B` placed between the pieces `a` and `b`** of a disjoint union: the matrix on
`Σ q, Φ q` with the entries of `B` from `Φ a` to `Φ b`, and `0` elsewhere. -/
def sigmaBlock (a b : O) (B : Matrix (Φ a) (Φ b) R) : Matrix (Σ q, Φ q) (Σ q, Φ q) R :=
  of fun x y ↦ if h : x.1 = a ∧ y.1 = b then
    B (cast (congrArg Φ h.1) x.2) (cast (congrArg Φ h.2) y.2) else 0

omit [∀ q, Fintype (Φ q)] [Fintype O] [DecidableEq (Σ q, Φ q)] in
@[simp]
theorem sigmaBlock_apply_mk (a b : O) (B : Matrix (Φ a) (Φ b) R) (x : Φ a) (y : Φ b) :
    sigmaBlock a b B ⟨a, x⟩ ⟨b, y⟩ = B x y := by
  simp [sigmaBlock]

omit [∀ q, Fintype (Φ q)] [Fintype O] [DecidableEq (Σ q, Φ q)] in
theorem sigmaBlock_apply_of_not (a b : O) (B : Matrix (Φ a) (Φ b) R) {x y : Σ q, Φ q}
    (h : ¬(x.1 = a ∧ y.1 = b)) : sigmaBlock a b B x y = 0 := by
  simp [sigmaBlock, h]

omit [∀ q, Fintype (Φ q)] [Fintype O] [DecidableEq (Σ q, Φ q)] in
theorem fst_eq_of_sigmaBlock_apply_ne_zero (a b : O) (B : Matrix (Φ a) (Φ b) R)
    {x y : Σ q, Φ q} (h : sigmaBlock a b B x y ≠ 0) : x.1 = a ∧ y.1 = b := by
  by_contra h'
  exact h (sigmaBlock_apply_of_not a b B h')

/-- **The transfer sum of a cycle of blocks between changing index sets**: for blocks
`Bᵢ : Φ (a i) → Φ (a (i + 1))` (indices modulo `n + 2`), placed between their pieces,
`tr (B₀ ⋯ B_{n+1}) = ∑_{I i ∈ Φ (a i)} ∏ᵢ Bᵢ(I i, I (i + 1))`. -/
theorem trace_list_ofFn_prod_sigmaBlock {n : ℕ} (a : Fin (n + 2) → O)
    (B : (i : Fin (n + 2)) → Matrix (Φ (a i)) (Φ (a (finRotate (n + 2) i))) R) :
    trace (List.ofFn fun i ↦ sigmaBlock (a i) (a (finRotate (n + 2) i)) (B i)).prod =
      ∑ I : (i : Fin (n + 2)) → Φ (a i), ∏ i, B i (I i) (I (finRotate (n + 2) i)) := by
  rw [trace_list_ofFn_prod_sigma a (fun i ↦ sigmaBlock (a i) (a (finRotate (n + 2) i)) (B i))
    fun i x y h ↦ (fst_eq_of_sigmaBlock_apply_ne_zero _ _ _ h).1]
  simp only [sigmaBlock_apply_mk]

end Sigma

end Matrix
