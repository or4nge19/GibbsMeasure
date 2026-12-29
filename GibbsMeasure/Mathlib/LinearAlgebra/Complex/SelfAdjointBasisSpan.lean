/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.Complex.SelfAdjointBasis
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# The norm on the real span of a basis of the self-adjoint part

* `Module.Basis.sq_norm_le_mul_sum_sq_norm_ofSelfAdjoint_repr`
-/

@[expose] public section

namespace Module.Basis

variable {A κ : Type*} [CStarAlgebra A] [Fintype κ]

/-- For `y` in the real span of `b`, `‖y‖² ≤ (∑ᵢ ‖bᵢ‖²) ∑ᵢ ‖cᵢ(y)‖²`, `c` the coordinates in
`b.ofSelfAdjoint`. -/
theorem sq_norm_le_mul_sum_sq_norm_ofSelfAdjoint_repr (b : Module.Basis κ ℝ (selfAdjoint A))
    {y : A} (hy : y ∈ Submodule.span ℝ (Set.range fun i ↦ (b i : A))) :
    ‖y‖ ^ 2 ≤ (∑ i, ‖(b i : A)‖ ^ 2) * ∑ i, ‖b.ofSelfAdjoint.repr y i‖ ^ 2 := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hy
  have hc : ∑ i, c i • (b i : A) = ∑ i, (c i : ℂ) • b.ofSelfAdjoint i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ofSelfAdjoint_apply, Complex.coe_smul]
  have hr : ∀ i, b.ofSelfAdjoint.repr (∑ i, c i • (b i : A)) i = (c i : ℂ) := fun i ↦ by
    rw [hc, Module.Basis.repr_sum_self]
  simp only [hr, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h1 : ‖∑ i, c i • (b i : A)‖ ≤ ∑ i, ‖(b i : A)‖ * |c i| := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ ‖(b i : A)‖) fun i ↦ |c i|
  simp only [sq_abs] at h2
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

end Module.Basis

/-- info:
'Module.Basis.sq_norm_le_mul_sum_sq_norm_ofSelfAdjoint_repr'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Module.Basis.sq_norm_le_mul_sum_sq_norm_ofSelfAdjoint_repr
