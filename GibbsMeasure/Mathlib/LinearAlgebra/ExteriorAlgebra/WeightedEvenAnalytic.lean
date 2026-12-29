/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.WeightedEven
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.CoeffDifferentiable
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Analytic maps into the weighted even Grassmann algebra

A map into the weighted even Grassmann algebra `WeightedEven b w` (a finite-dimensional normed
algebra) is analytic where its coefficients in the ordered monomial basis are
(`ExteriorAlgebra.WeightedEven.analyticOnNhd_of_repr`): the coefficient map is a linear injection
of finite-dimensional spaces, with a continuous linear left inverse. On an open set of `ℂ`,
complex differentiable coefficients suffice
(`ExteriorAlgebra.WeightedEven.analyticOnNhd_of_mem_coeffDifferentiableOn`), so every
interaction built in the subalgebra `coeffDifferentiableOn` (products, substitutions depending
differentiably on the parameter, restrictions to monomials) is analytic as a `WeightedEven`-valued
map.
-/

@[expose] public section

open Module

namespace ExteriorAlgebra.WeightedEven

variable {M I : Type*} [AddCommGroup M] [Module ℂ M] (b : Module.Basis I ℂ M) (w : I → ℝ)
  [Fintype I] [LinearOrder I] [Fact (∀ i, 0 < w i)]

/-- **Analyticity from the coefficients**: a map into `WeightedEven b w` is analytic on `s` if
each of its coefficients in the ordered monomial basis is. -/
theorem analyticOnNhd_of_repr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {V : E → WeightedEven b w} {s : Set E}
    (h : ∀ S, AnalyticOnNhd ℂ (fun x ↦ b.ExteriorAlgebra.repr (val b w (V x)) S) s) :
    AnalyticOnNhd ℂ V s := by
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
  intro x hx
  exact (ContinuousLinearMap.analyticAt _ _).comp (AnalyticAt.pi fun S ↦ h S x hx)

/-- **Analyticity from differentiable coefficients** on an open set of `ℂ`: a map into
`WeightedEven b w` whose underlying Grassmann element has coefficients complex differentiable on
`s` is analytic on `s`. -/
theorem analyticOnNhd_of_mem_coeffDifferentiableOn {V : ℂ → WeightedEven b w} {s : Set ℂ}
    (hs : IsOpen s) (h : (fun x ↦ val b w (V x)) ∈ coeffDifferentiableOn b s) :
    AnalyticOnNhd ℂ V s :=
  analyticOnNhd_of_repr b w fun S ↦ (h S).analyticOnNhd hs

/-- **Differentiability from the coefficients**: a map into `WeightedEven b w` is differentiable
on `s` if each of its coefficients in the ordered monomial basis is. -/
theorem differentiableOn_of_repr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {V : E → WeightedEven b w} {s : Set E}
    (h : ∀ S, DifferentiableOn ℂ (fun x ↦ b.ExteriorAlgebra.repr (val b w (V x)) S) s) :
    DifferentiableOn ℂ V s := by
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
  exact (LinearMap.toContinuousLinearMap Ψ).differentiable.comp_differentiableOn
    (differentiableOn_pi.2 h)

end ExteriorAlgebra.WeightedEven
