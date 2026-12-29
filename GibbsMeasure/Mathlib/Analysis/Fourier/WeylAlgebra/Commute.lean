/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.WeylAlgebra

/-!
# Commutation of Weyl normal forms

The Weyl rule computes the product of two normal forms. If each coefficient field is
invariant under the other exponent and the fields commute, their normal forms commute.
-/

@[expose] public section

namespace WeylPair
open BoundedContinuousFunction
variable {V F A : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [Ring A] [StarRing A]
  [Algebra ℂ A] (P : WeylPair V F A)

/-- Multiplication of two normal forms, with the Weyl translation of the first symbol. -/
theorem W_mul_M_mul_W_mul_M (δ δ' : V) (g h : V →ᵇ (F →L[ℂ] F)) :
    P.W δ * P.M g * (P.W δ' * P.M h) =
      P.W (δ + δ') * P.M (g.compContinuous (ContinuousMap.addRight δ') * h) := by
  rw [P.W_add, map_mul]
  calc P.W δ * P.M g * (P.W δ' * P.M h) =
      P.W δ * (P.M g * P.W δ') * P.M h := by simp only [mul_assoc]
    _ = _ := by rw [P.M_mul_W]; simp only [mul_assoc]

/-- Invariant commuting symbol fields give commuting Weyl normal forms. -/
theorem commute_W_mul_M {δ δ' : V} {g h : V →ᵇ (F →L[ℂ] F)}
    (hg : g.compContinuous (ContinuousMap.addRight δ') = g)
    (hh : h.compContinuous (ContinuousMap.addRight δ) = h) (hgh : Commute g h) :
    Commute (P.W δ * P.M g) (P.W δ' * P.M h) := by
  change _ = _
  rw [P.W_mul_M_mul_W_mul_M, P.W_mul_M_mul_W_mul_M, hg, hh, add_comm δ δ', hgh.eq]

/-- Conjugating a normal form translates its momentum symbol and preserves its exponent. -/
theorem W_mul_W_mul_M_mul_W_neg (β δ : V) (g : V →ᵇ (F →L[ℂ] F)) :
    P.W β * (P.W δ * P.M g) * P.W (-β) =
      P.W δ * P.M (g.compContinuous (ContinuousMap.addRight (-β))) := by
  calc P.W β * (P.W δ * P.M g) * P.W (-β) =
      P.W (β + δ + -β) * P.M (g.compContinuous (ContinuousMap.addRight (-β))) := by
        simp only [P.W_add, mul_assoc, P.M_mul_W]
    _ = _ := by rw [add_right_comm β δ, add_neg_cancel, zero_add]

/-- The local normal-form algebra is invariant under every potential character, including
characters outside its charge lattice. Only the momentum symbols are translated. -/
theorem W_mul_mul_W_neg_mem_subalgebra [FiniteDimensional ℝ V] [StarModule ℂ A]
    {C : V → Submodule ℂ (F →L[ℂ] F)} [SetLike.GradedMonoid C]
    (hC : ∀ δ, ∀ Υ ∈ C δ, star Υ ∈ C (-δ)) (β : V) {x : A}
    (hx : x ∈ P.subalgebra C hC) :
    P.W β * x * P.W (-β) ∈ P.subalgebra C hC := by
  refine P.subalgebra_induction (p := fun x ↦
    P.W β * x * P.W (-β) ∈ P.subalgebra C hC)
    (fun δ g Υ hg hΥ _ ↦ ?_)
    (fun x hx y hy ihx ihy ↦ ?_) (fun a x hx ih ↦ ?_) hx
  · rw [P.W_mul_W_mul_M_mul_W_neg]
    have he : (g • const V Υ).compContinuous (ContinuousMap.addRight (-β)) =
        g.compContinuous (ContinuousMap.addRight (-β)) • const V Υ := by
      ext1 ξ
      rfl
    rw [he]
    exact P.W_mul_M_mem_subalgebra hC (hg.compContinuous_addRight (-β)) hΥ
  · rw [mul_add, add_mul]
    exact add_mem ihx ihy
  · rw [mul_smul_comm, smul_mul_assoc]
    exact (P.subalgebra C hC).smul_mem ih a

end WeylPair
