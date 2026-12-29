/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.MonomialSubstitution
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Charge balance of elements invariant under constant phases

Give each generator `e_i` of a complex Grassmann algebra a charge `χ i ∈ ℤ`, and let the constant
phase `θ` act by the diagonal substitution `e_i ↦ e^{i θ χ i} e_i`. The coefficient of a basis
monomial `e_S` is multiplied by `∏_{i ∈ S} λ_i` under a diagonal substitution
(`ExteriorAlgebra.repr_map_monomialSubst_refl`), here by `e^{i θ ∑_{i ∈ S} χ i}`. An element fixed
by every constant phase therefore has no monomial of nonzero total charge
(`ExteriorAlgebra.repr_eq_zero_of_forall_map_exp_eq`).
-/

@[expose] public section

open Finset

namespace ExteriorAlgebra

/-- **The coefficients after a diagonal substitution**: `e_i ↦ λ_i e_i` multiplies the
coefficient of `e_S` by `∏_{i ∈ S} λ_i`. -/
theorem repr_map_monomialSubst_refl {R I : Type*} [CommRing R] [Finite I] [LinearOrder I]
    (lam : I → R) (x : ExteriorAlgebra R (I → R)) (S : Finset I) :
    (Pi.basisFun R I).ExteriorAlgebra.repr (map (monomialSubst (Equiv.refl I) lam) x) S =
      (∏ i ∈ S, lam i) * (Pi.basisFun R I).ExteriorAlgebra.repr x S := by
  classical
  have := Fintype.ofFinite I
  conv_lhs => rw [← (Pi.basisFun R I).ExteriorAlgebra.sum_repr x]
  rw [map_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finset.sum_eq_single S (fun T _ hT ↦ ?_) (by simp)]
  · rw [map_smul, map_monomialSubst_refl_basis, smul_smul, map_smul, Module.Basis.repr_self,
      Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one, mul_comm]
  · rw [map_smul, map_monomialSubst_refl_basis, smul_smul, map_smul, Module.Basis.repr_self,
      Finsupp.smul_apply, Finsupp.single_apply, ite_eq_right_iff.2 fun h ↦ absurd h hT,
      smul_zero]

/-- **An element fixed by the constant phases is charge balanced**: if the diagonal substitution
`e_i ↦ e^{i θ χ i} e_i` fixes `x` for every real `θ`, every basis monomial `e_S` of nonzero
total charge `∑_{i ∈ S} χ i` has coefficient zero. -/
theorem repr_eq_zero_of_forall_map_exp_eq {I : Type*} [Finite I] [LinearOrder I] (χ : I → ℤ)
    (x : ExteriorAlgebra ℂ (I → ℂ))
    (hx : ∀ θ : ℝ, map (monomialSubst (Equiv.refl I)
      fun i ↦ Complex.exp (Complex.I * θ * χ i)) x = x)
    (S : Finset I) (hS : ∑ i ∈ S, χ i ≠ 0) :
    (Pi.basisFun ℂ I).ExteriorAlgebra.repr x S = 0 := by
  set c : ℤ := ∑ i ∈ S, χ i
  have hc : (c : ℂ) ≠ 0 := by exact_mod_cast hS
  have h := congrArg (fun y ↦ (Pi.basisFun ℂ I).ExteriorAlgebra.repr y S) (hx (Real.pi / c))
  simp only [repr_map_monomialSubst_refl] at h
  have hprod : ∏ i ∈ S, Complex.exp (Complex.I * ((Real.pi / c : ℝ) : ℂ) * χ i) = -1 := by
    rw [← Complex.exp_sum, ← Finset.mul_sum, ← Complex.exp_pi_mul_I]
    congr 1
    have hsum : ∑ i ∈ S, ((χ i : ℤ) : ℂ) = (c : ℂ) := by push_cast [c]; rfl
    rw [hsum]
    push_cast
    field_simp
  rw [hprod] at h
  linear_combination -h / 2

end ExteriorAlgebra
