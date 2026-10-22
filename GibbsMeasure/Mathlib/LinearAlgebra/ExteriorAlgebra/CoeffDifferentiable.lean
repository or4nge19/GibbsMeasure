/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.CoeffRestrict
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Grassmann-valued maps with differentiable coefficients

For a basis `b` of `M` indexed by a finite linearly ordered type and a normed space `D` over a
nontrivially normed field `𝕜`, the maps `x : D → ExteriorAlgebra 𝕜 M` whose coefficients
`ζ ↦ x(ζ)_S` in the ordered monomial basis are differentiable on a set `U` form a subalgebra of
the pointwise algebra (`coeffDifferentiableOn`): the coefficients of a product are bilinear in
those of the factors. It contains `ζ ↦ ι (m ζ)` for differentiable coordinates of `m`
(`ι_mem_coeffDifferentiableOn`), is stable under multiplication by differentiable scalars
(`smul_mem_coeffDifferentiableOn`), under restriction to monomials
(`coeffRestrict_mem_coeffDifferentiableOn`) and under substitutions of the generators depending
differentiably on `ζ` (`map_mem_coeffDifferentiableOn`).

This is the analyticity statement of [RN1, §3.2] for the adjustment: the substituted transports
are entire in the connection.

## References

* [RN1] *Relevant extraction and contraction of local interactions* (`RNM1.tex` of the paper
  host), §3.2.
-/

@[expose] public section

open Module Finset

namespace ExteriorAlgebra

variable {𝕜 M I D : Type*} [NontriviallyNormedField 𝕜] [AddCommGroup M] [Module 𝕜 M]
  [Fintype I] [LinearOrder I] [NormedAddCommGroup D] [NormedSpace 𝕜 D] (b : Basis I 𝕜 M)
  (U : Set D)

/-- The coefficients of a product: `(x y)_S = ∑_{A, B} x_A y_B (b_A b_B)_S`. -/
theorem repr_mul_apply (x y : ExteriorAlgebra 𝕜 M) (S : Finset I) :
    b.ExteriorAlgebra.repr (x * y) S = ∑ A, ∑ B, b.ExteriorAlgebra.repr x A *
      b.ExteriorAlgebra.repr y B * b.ExteriorAlgebra.repr (b.ExteriorAlgebra A *
        b.ExteriorAlgebra B) S := by
  conv_lhs => rw [← b.ExteriorAlgebra.sum_repr x, ← b.ExteriorAlgebra.sum_repr y]
  simp only [sum_mul, mul_sum, smul_mul_smul_comm, map_sum, map_smul, Finsupp.coe_finsetSum,
    Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul]
  exact Finset.sum_comm

/-- **The maps with coefficients differentiable on `U`**, a subalgebra of the pointwise
algebra. -/
def coeffDifferentiableOn : Subalgebra 𝕜 (D → ExteriorAlgebra 𝕜 M) where
  carrier := {x | ∀ S, DifferentiableOn 𝕜 (fun ζ ↦ b.ExteriorAlgebra.repr (x ζ) S) U}
  mul_mem' {x y} hx hy S := by
    have h : (fun ζ ↦ b.ExteriorAlgebra.repr ((x * y) ζ) S) = fun ζ ↦ ∑ A, ∑ B,
        b.ExteriorAlgebra.repr (x ζ) A * b.ExteriorAlgebra.repr (y ζ) B *
          b.ExteriorAlgebra.repr (b.ExteriorAlgebra A * b.ExteriorAlgebra B) S :=
      funext fun ζ ↦ repr_mul_apply b (x ζ) (y ζ) S
    rw [h]
    exact DifferentiableOn.fun_sum fun A _ ↦ DifferentiableOn.fun_sum fun B _ ↦
      ((hx A).fun_mul (hy B)).mul_const _
  add_mem' {x y} hx hy S := by
    have h : (fun ζ ↦ b.ExteriorAlgebra.repr ((x + y) ζ) S) =
        fun ζ ↦ b.ExteriorAlgebra.repr (x ζ) S + b.ExteriorAlgebra.repr (y ζ) S :=
      funext fun ζ ↦ by simp only [Pi.add_apply, map_add, Finsupp.add_apply]
    rw [h]
    exact (hx S).fun_add (hy S)
  algebraMap_mem' r S :=
    (differentiableOn_const (b.ExteriorAlgebra.repr (algebraMap 𝕜 (ExteriorAlgebra 𝕜 M) r) S)).congr
      fun ζ _ ↦ by rw [Pi.algebraMap_apply]

variable {b U}

theorem mem_coeffDifferentiableOn {x : D → ExteriorAlgebra 𝕜 M} :
    x ∈ coeffDifferentiableOn b U ↔
      ∀ S, DifferentiableOn 𝕜 (fun ζ ↦ b.ExteriorAlgebra.repr (x ζ) S) U :=
  Iff.rfl

/-- **Multiplication by a differentiable scalar.** -/
theorem smul_mem_coeffDifferentiableOn {c : D → 𝕜} (hc : DifferentiableOn 𝕜 c U)
    {x : D → ExteriorAlgebra 𝕜 M} (hx : x ∈ coeffDifferentiableOn b U) :
    (fun ζ ↦ c ζ • x ζ) ∈ coeffDifferentiableOn b U := by
  intro S
  have h : (fun ζ ↦ b.ExteriorAlgebra.repr (c ζ • x ζ) S) =
      fun ζ ↦ c ζ * b.ExteriorAlgebra.repr (x ζ) S :=
    funext fun ζ ↦ by simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
  rw [h]
  exact hc.fun_mul (hx S)

/-- **Generators with differentiable coordinates.** -/
theorem ι_mem_coeffDifferentiableOn {m : D → M}
    (hm : ∀ i, DifferentiableOn 𝕜 (fun ζ ↦ b.repr (m ζ) i) U) :
    (fun ζ ↦ ι 𝕜 (m ζ)) ∈ coeffDifferentiableOn b U := by
  intro S
  by_cases hS : ∃ i, S = {i}
  · obtain ⟨i, rfl⟩ := hS
    refine (hm i).congr fun ζ _ ↦ ?_
    rw [basis_repr_ι, Finsupp.mapDomain_apply_of_injective Finset.singleton_injective]
  · refine (differentiableOn_const 0).congr fun ζ _ ↦ ?_
    rw [basis_repr_ι, Finsupp.mapDomain_of_notMem_range]
    rintro ⟨i, rfl⟩
    exact hS ⟨i, rfl⟩

/-- **Restriction to monomials.** -/
theorem coeffRestrict_mem_coeffDifferentiableOn (p : Finset I → Prop) [DecidablePred p]
    {x : D → ExteriorAlgebra 𝕜 M} (hx : x ∈ coeffDifferentiableOn b U) :
    (fun ζ ↦ coeffRestrict b p (x ζ)) ∈ coeffDifferentiableOn b U := by
  intro S
  by_cases hp : p S
  · exact (hx S).congr fun ζ _ ↦ by
      rw [repr_coeffRestrict, ite_eq_left_of_eq_true _ _ (eq_true hp)]
  · exact (differentiableOn_const 0).congr fun ζ _ ↦ by
      rw [repr_coeffRestrict, ite_eq_right_of_eq_false _ _ (eq_false hp)]

/-- **Substitutions depending differentiably on the parameter**: if the coordinates of the
images `f ζ (b i)` are differentiable, `ζ ↦ map (f ζ) (x ζ)` has differentiable coefficients
whenever `x` does. -/
theorem map_mem_coeffDifferentiableOn {N J : Type*} [AddCommGroup N] [Module 𝕜 N] [Fintype J]
    [LinearOrder J] {b' : Basis J 𝕜 N} {f : D → M →ₗ[𝕜] N}
    (hf : ∀ i j, DifferentiableOn 𝕜 (fun ζ ↦ b'.repr (f ζ (b i)) j) U)
    {x : D → ExteriorAlgebra 𝕜 M} (hx : x ∈ coeffDifferentiableOn b U) :
    (fun ζ ↦ map (f ζ) (x ζ)) ∈ coeffDifferentiableOn b' U := by
  have hbasis (T : Finset I) :
      (fun ζ ↦ map (f ζ) (b.ExteriorAlgebra T)) ∈ coeffDifferentiableOn b' U := by
    induction T using Finset.induction_on_min with
    | empty =>
      have h1 : (fun ζ ↦ map (f ζ) (b.ExteriorAlgebra (∅ : Finset I))) = 1 := by
        funext ζ
        simp [basis_empty]
      rw [h1]
      exact one_mem _
    | insert j T hj ih =>
      have h : (fun ζ ↦ map (f ζ) (b.ExteriorAlgebra (insert j T))) =
          (fun ζ ↦ ι 𝕜 (f ζ (b j))) * fun ζ ↦ map (f ζ) (b.ExteriorAlgebra T) := by
        funext ζ
        rw [Pi.mul_apply, ← ι_mul_basis_of_forall_lt b hj, map_mul, map_apply_ι]
      rw [h]
      exact mul_mem (ι_mem_coeffDifferentiableOn (hf j)) ih
  have h : (fun ζ ↦ map (f ζ) (x ζ)) =
      ∑ T, fun ζ ↦ b.ExteriorAlgebra.repr (x ζ) T • map (f ζ) (b.ExteriorAlgebra T) := by
    funext ζ
    conv_lhs => rw [← b.ExteriorAlgebra.sum_repr (x ζ)]
    rw [map_sum, Finset.sum_apply]
    simp only [map_smul]
  rw [h]
  exact sum_mem fun T _ ↦ smul_mem_coeffDifferentiableOn (hx T) (hbasis T)

end ExteriorAlgebra
