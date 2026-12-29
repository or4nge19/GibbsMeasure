/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ShiftDifference
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.WeightedEvenAnalytic

/-!
# Grassmann-valued maps with continuous coefficients

Continuity counterparts, on an arbitrary topological parameter space, of the coefficientwise
differentiability of `CoeffDifferentiable` and `WeightedEvenAnalytic`.

* `ExteriorAlgebra.continuous_repr_map_pairMap_sum`: the coefficients of
  `map (pairMap P Q) (∑_T c_T e_T)` are continuous (indeed polynomial) in the data `(P, Q, c)`.
* `ExteriorAlgebra.continuousOn_repr_map_pairMap`: hence the coefficients of
  `map (pairMap (P e) (Q e)) (x e)` are continuous on `t` where the entries of `P e`, `Q e` and the
  coefficients of `x e` are.
* `ExteriorAlgebra.WeightedEven.continuousOn_of_repr`: a map into `WeightedEven b w` is continuous
  on `t` where its coefficients in the ordered monomial basis are.
-/

@[expose] public section

open Module

namespace ExteriorAlgebra

section PairMap

variable {κ V : Type*} [Fintype κ] [LinearOrder κ] [Fintype V] [LinearOrder V]

/-- **The coefficients of a substitution are continuous in its data**: on the finite-dimensional
space of the two substitution matrices and the coefficients of the argument, the coefficients of
`map (pairMap P Q) (∑_T c_T e_T)` are continuous (they are differentiable,
`map_mem_coeffDifferentiableOn`, `differentiableOn_pairMap_apply`). -/
theorem continuous_repr_map_pairMap_sum (S : Finset (V ×ₗ Fin 2)) :
    Continuous fun p : (V → κ → ℂ) × (V → κ → ℂ) × (Finset (κ ×ₗ Fin 2) → ℂ) ↦
      (Pi.basisFun ℂ (V ×ₗ Fin 2)).ExteriorAlgebra.repr (map (pairMap (Matrix.of p.1)
        (Matrix.of p.2.1)) (∑ T, p.2.2 T • (Pi.basisFun ℂ (κ ×ₗ Fin 2)).ExteriorAlgebra T)) S := by
  have hy : (∑ T, fun p : (V → κ → ℂ) × (V → κ → ℂ) × (Finset (κ ×ₗ Fin 2) → ℂ) ↦
      p.2.2 T • (Pi.basisFun ℂ (κ ×ₗ Fin 2)).ExteriorAlgebra T) ∈
      coeffDifferentiableOn (Pi.basisFun ℂ (κ ×ₗ Fin 2)) Set.univ :=
    Subalgebra.sum_mem _ fun T _ ↦ smul_mem_coeffDifferentiableOn
      (by fun_prop : Differentiable ℂ fun p : (V → κ → ℂ) × (V → κ → ℂ) ×
        (Finset (κ ×ₗ Fin 2) → ℂ) ↦ p.2.2 T).differentiableOn
      (mem_coeffDifferentiableOn.2 fun _ ↦ differentiableOn_const _)
  have hf : ∀ i j, DifferentiableOn ℂ
      (fun p : (V → κ → ℂ) × (V → κ → ℂ) × (Finset (κ ×ₗ Fin 2) → ℂ) ↦
        (Pi.basisFun ℂ (V ×ₗ Fin 2)).repr
          (pairMap (Matrix.of p.1) (Matrix.of p.2.1) (Pi.basisFun ℂ (κ ×ₗ Fin 2) i)) j)
        Set.univ :=
    fun i j ↦ by
      simpa only [Pi.basisFun_repr] using differentiableOn_pairMap_apply
        (P := fun p : (V → κ → ℂ) × (V → κ → ℂ) × (Finset (κ ×ₗ Fin 2) → ℂ) ↦ Matrix.of p.1)
        (Q := fun p ↦ Matrix.of p.2.1) (U := Set.univ)
        (fun k i ↦ by simpa only [Matrix.of_apply] using (by fun_prop : Differentiable ℂ
          fun p : (V → κ → ℂ) × (V → κ → ℂ) × (Finset (κ ×ₗ Fin 2) → ℂ) ↦
            p.1 k i).differentiableOn)
        (fun k i ↦ by simpa only [Matrix.of_apply] using (by fun_prop : Differentiable ℂ
          fun p : (V → κ → ℂ) × (V → κ → ℂ) × (Finset (κ ×ₗ Fin 2) → ℂ) ↦
            p.2.1 k i).differentiableOn)
        (Pi.basisFun ℂ (κ ×ₗ Fin 2) i) j
  have h := map_mem_coeffDifferentiableOn (b' := Pi.basisFun ℂ (V ×ₗ Fin 2)) hf hy S
  rw [← continuousOn_univ]
  refine h.continuousOn.congr fun p _ ↦ ?_
  simp only [Finset.sum_apply]

/-- **The coefficients of a substitution are continuous where its data are**: on a topological
parameter space, if the entries of `P e`, `Q e` and the coefficients of `x e` are continuous on
`t`, so are the coefficients of `map (pairMap (P e) (Q e)) (x e)`. -/
theorem continuousOn_repr_map_pairMap {D : Type*} [TopologicalSpace D] {t : Set D}
    {P Q : D → Matrix V κ ℂ} {x : D → ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)}
    (hP : ∀ i j, ContinuousOn (fun e ↦ P e i j) t) (hQ : ∀ i j, ContinuousOn (fun e ↦ Q e i j) t)
    (hx : ∀ T, ContinuousOn
      (fun e ↦ (Pi.basisFun ℂ (κ ×ₗ Fin 2)).ExteriorAlgebra.repr (x e) T) t)
    (S : Finset (V ×ₗ Fin 2)) :
    ContinuousOn (fun e ↦ (Pi.basisFun ℂ (V ×ₗ Fin 2)).ExteriorAlgebra.repr
      (map (pairMap (P e) (Q e)) (x e)) S) t := by
  have hg : ContinuousOn (fun e ↦ ((P e : V → κ → ℂ), (Q e : V → κ → ℂ),
      fun T ↦ (Pi.basisFun ℂ (κ ×ₗ Fin 2)).ExteriorAlgebra.repr (x e) T)) t :=
    (continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦ hP i j).prodMk
      ((continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦ hQ i j).prodMk (continuousOn_pi.2 hx))
  refine ((continuous_repr_map_pairMap_sum S).comp_continuousOn hg).congr fun e _ ↦ ?_
  conv_lhs => rw [← (Pi.basisFun ℂ (κ ×ₗ Fin 2)).ExteriorAlgebra.sum_repr (x e)]
  rfl

end PairMap

namespace WeightedEven

variable {M I : Type*} [AddCommGroup M] [Module ℂ M] (b : Module.Basis I ℂ M) (w : I → ℝ)
  [Fintype I] [LinearOrder I] [Fact (∀ i, 0 < w i)]

/-- **Continuity from the coefficients**: a map into `WeightedEven b w` is continuous on `s` if
each of its coefficients in the ordered monomial basis is (the twin of
`differentiableOn_of_repr`). -/
theorem continuousOn_of_repr {E : Type*} [TopologicalSpace E] {V : E → WeightedEven b w}
    {s : Set E} (h : ∀ S, ContinuousOn (fun x ↦ b.ExteriorAlgebra.repr (val b w (V x)) S) s) :
    ContinuousOn V s := by
  let Φ : WeightedEven b w →ₗ[ℂ] (Finset I → ℂ) :=
    Finsupp.lcoeFun ∘ₗ b.ExteriorAlgebra.repr.toLinearMap ∘ₗ (val b w).toLinearMap
  have hΦ : LinearMap.ker Φ = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro x y hxy
    apply val_injective b w
    apply b.ExteriorAlgebra.repr.injective
    exact DFunLike.coe_injective hxy
  obtain ⟨Ψ, hΨ⟩ := Φ.exists_leftInverse_of_injective hΦ
  have hV : V = fun x ↦ LinearMap.toContinuousLinearMap Ψ
      (fun S ↦ b.ExteriorAlgebra.repr (val b w (V x)) S) := by
    funext x
    have h' := LinearMap.congr_fun hΨ (V x)
    exact h'.symm
  rw [hV]
  exact (LinearMap.toContinuousLinearMap Ψ).continuous.comp_continuousOn (continuousOn_pi.2 h)

end WeightedEven

end ExteriorAlgebra
