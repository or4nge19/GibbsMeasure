/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Distribution.DiracQuarticResponse

/-!
# The quartic response under a unitary change of the spin space

For finite-dimensional Hilbert spaces `F`, `F'` and a linear isometry equivalence
`e : F ≃ₗᵢ[ℂ] F'`, the conjugation `T ↦ e T e⁻¹` (`LinearIsometryEquiv.conjStarAlgEquiv`) carries a
Clifford family `γ` on `F` to the family `γ'_μ = e γ_μ e⁻¹` on `F'`, and an operator field `A` to
`A' = e A e⁻¹`. The Dirac symbol, the open Dirac chains and the vertex fields are carried along, the
finite-dimensional trace does not change (`LinearMap.trace_conj'`), and the Fourier transform
commutes with the conjugation; so the quartic moment and the quartic response
`q_{4,M}(A) = -¼ tr (S_M A)⁴` do not change.

## Main results

* `ContinuousLinearMap.diracSymbol_conjStarAlgEquiv`,
  `ContinuousLinearMap.diracChainOpen_map_conjStarAlgEquiv`: the symbol and the open chains.
* `ContinuousLinearMap.clmTrace_conjStarAlgEquiv`: the trace.
* `ContinuousLinearMap.quarticMoment_conjStarAlgEquiv`: the quartic moment.
* `ContinuousLinearMap.IsCliffordFamily.quarticResponse_conjStarAlgEquiv`: the quartic response,
  through the momentum formula `IsCliffordFamily.trace_diracResolvent_mul_mulL_pow_four`.
* `SchwartzMap.vertexField_conjStarAlgEquiv`: the vertex field `iγ·a`.

## Searches

Mathlib `d13f23b7` and master (`upstream-master-20261111`): `LinearIsometryEquiv.conjStarAlgEquiv`,
`LinearMap.trace_conj'`, `ContinuousLinearEquiv.integral_comp_comm`; no Dirac symbol and no
quartic response; open pull requests (search `conjStarAlgEquiv`): none. physlib, QuantumlibCore,
DeSitterObservers, lgt: no Dirac quartic response.
-/

@[expose] public section

open MeasureTheory
open scoped FourierTransform SchwartzMap

namespace ContinuousLinearMap

variable {F F' : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup F'] [InnerProductSpace ℂ F'] [CompleteSpace F']

section General

variable {d : ℕ} {γ : Fin d → F →L[ℂ] F} {γ' : Fin d → F' →L[ℂ] F'}

/-- The Clifford contraction is carried along a unitary change of the spin space. -/
theorem cliffordDot_conjStarAlgEquiv (e : F ≃ₗᵢ[ℂ] F')
    (he : ∀ μ, γ' μ = e.conjStarAlgEquiv (γ μ)) (ξ : EuclideanSpace ℝ (Fin d)) :
    cliffordDot γ' ξ = e.conjStarAlgEquiv (cliffordDot γ ξ) := by
  simp only [cliffordDot, map_sum, map_smul, he]

/-- The Dirac symbol is carried along a unitary change of the spin space. -/
theorem diracSymbol_conjStarAlgEquiv (e : F ≃ₗᵢ[ℂ] F')
    (he : ∀ μ, γ' μ = e.conjStarAlgEquiv (γ μ)) (M : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    diracSymbol γ' M ξ = e.conjStarAlgEquiv (diracSymbol γ M ξ) := by
  simp only [diracSymbol, map_smul, map_sub, map_one, cliffordDot_conjStarAlgEquiv e he]

/-- The open Dirac chains are carried along a unitary change of the spin space. -/
theorem diracChainOpen_map_conjStarAlgEquiv (e : F ≃ₗᵢ[ℂ] F')
    (he : ∀ μ, γ' μ = e.conjStarAlgEquiv (γ μ)) (M : ℝ)
    (L : List (EuclideanSpace ℝ (Fin d) × (F →L[ℂ] F))) (v : EuclideanSpace ℝ (Fin d)) :
    diracChainOpen γ' M (L.map (Prod.map id e.conjStarAlgEquiv)) v =
      e.conjStarAlgEquiv (diracChainOpen γ M L v) := by
  induction L generalizing v with
  | nil => simp [diracChainOpen]
  | cons p L ih =>
    obtain ⟨κ, X⟩ := p
    simp [diracChainOpen, ih, diracSymbol_conjStarAlgEquiv e he]

end General

section Three

variable [FiniteDimensional ℂ F] [FiniteDimensional ℂ F']

/-- The trace of a finite-dimensional operator does not change under a unitary change of
space. -/
theorem clmTrace_conjStarAlgEquiv (e : F ≃ₗᵢ[ℂ] F') (T : F →L[ℂ] F) :
    clmTrace F' (e.conjStarAlgEquiv T) = clmTrace F T := by
  have h : ((e.conjStarAlgEquiv T : F' →L[ℂ] F') : F' →ₗ[ℂ] F') =
      e.toLinearEquiv.conj (T : F →ₗ[ℂ] F) := by
    ext x
    rfl
  change LinearMap.trace ℂ F' ((e.conjStarAlgEquiv T : F' →L[ℂ] F') : F' →ₗ[ℂ] F') =
    LinearMap.trace ℂ F (T : F →ₗ[ℂ] F)
  rw [h, LinearMap.trace_conj']

omit [FiniteDimensional ℂ F] [FiniteDimensional ℂ F'] in
/-- The Fourier transform commutes with the conjugation by a unitary change of the spin space. -/
theorem fourier_conjStarAlgEquiv (e : F ≃ₗᵢ[ℂ] F')
    (f : EuclideanSpace ℝ (Fin 3) → F →L[ℂ] F) (ξ : EuclideanSpace ℝ (Fin 3)) :
    𝓕 (fun x ↦ e.conjStarAlgEquiv (f x)) ξ = e.conjStarAlgEquiv (𝓕 f ξ) := by
  set Φ : (F →L[ℂ] F) ≃L[ℂ] (F' →L[ℂ] F') :=
    e.toContinuousLinearEquiv.arrowCongr e.toContinuousLinearEquiv
  have hΦ : ∀ T, e.conjStarAlgEquiv T = Φ T := fun T ↦ rfl
  simp only [hΦ]
  rw [Real.fourier_eq, Real.fourier_eq, ← Φ.integral_comp_comm]
  refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
  simp only [Circle.smul_def, map_smul]

/-- **The quartic moment does not change under a unitary change of the spin space**: for
`γ'_μ = e γ_μ e⁻¹`, `quarticMoment γ' M (e X e⁻¹) = quarticMoment γ M X`. -/
theorem quarticMoment_conjStarAlgEquiv {γ : Fin 3 → F →L[ℂ] F} {γ' : Fin 3 → F' →L[ℂ] F'}
    (e : F ≃ₗᵢ[ℂ] F') (he : ∀ μ, γ' μ = e.conjStarAlgEquiv (γ μ)) (M : ℝ)
    (X : EuclideanSpace ℝ (Fin 3) → F →L[ℂ] F) :
    quarticMoment γ' M (fun ξ ↦ e.conjStarAlgEquiv (X ξ)) = quarticMoment γ M X := by
  unfold quarticMoment
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  have hL : List.ofFn (conservedLegsOf (fun ξ ↦ e.conjStarAlgEquiv (X ξ)) p.2) =
      (List.ofFn (conservedLegsOf X p.2)).map (Prod.map id e.conjStarAlgEquiv) :=
    List.ofFn_comp' (conservedLegsOf X p.2) (Prod.map id e.conjStarAlgEquiv)
  simp only [hL, diracChainOpen_map_conjStarAlgEquiv e he, clmTrace_conjStarAlgEquiv]

/-- **The quartic response does not change under a unitary change of the spin space**: for
`γ'_μ = e γ_μ e⁻¹` and `A' = e A e⁻¹` pointwise, `q_{4,M}(A') = q_{4,M}(A)`. -/
theorem IsCliffordFamily.quarticResponse_conjStarAlgEquiv {γ : Fin 3 → F →L[ℂ] F}
    {γ' : Fin 3 → F' →L[ℂ] F'} (hγ : IsCliffordFamily γ) (hγ' : IsCliffordFamily γ')
    (e : F ≃ₗᵢ[ℂ] F') (he : ∀ μ, γ' μ = e.conjStarAlgEquiv (γ μ)) {M : ℝ} (hM : 0 < M)
    (A : 𝓢(EuclideanSpace ℝ (Fin 3), F →L[ℂ] F))
    (A' : 𝓢(EuclideanSpace ℝ (Fin 3), F' →L[ℂ] F'))
    (hA : ∀ x, A' x = e.conjStarAlgEquiv (A x)) :
    quarticResponse hγ' hM A' = quarticResponse hγ hM A := by
  have hA' : (A' : EuclideanSpace ℝ (Fin 3) → F' →L[ℂ] F') =
      fun x ↦ e.conjStarAlgEquiv (A x) := funext hA
  have hF : 𝓕 (fun x ↦ e.conjStarAlgEquiv (A x)) =
      fun ξ ↦ e.conjStarAlgEquiv (𝓕 (A : EuclideanSpace ℝ (Fin 3) → F →L[ℂ] F) ξ) :=
    funext (fourier_conjStarAlgEquiv e A)
  rw [quarticResponse, quarticResponse, hγ'.trace_diracResolvent_mul_mulL_pow_four,
    hγ.trace_diracResolvent_mul_mulL_pow_four, hA', hF, quarticMoment_conjStarAlgEquiv e he]

end Three

end ContinuousLinearMap

namespace SchwartzMap

/-- The vertex field `iγ·a` is carried along a unitary change of the spin space. -/
theorem vertexField_conjStarAlgEquiv {ι V F F' : Type*} [Fintype ι] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup F'] [InnerProductSpace ℂ F'] [CompleteSpace F'] {γ : ι → F →L[ℂ] F}
    {γ' : ι → F' →L[ℂ] F'} (e : F ≃ₗᵢ[ℂ] F') (he : ∀ μ, γ' μ = e.conjStarAlgEquiv (γ μ))
    (a : ι → 𝓢(V, ℝ)) (x : V) :
    vertexField γ' a x = e.conjStarAlgEquiv (vertexField γ a x) := by
  simp only [vertexField_apply, map_sum, map_smul, he]

end SchwartzMap

/-- info: 'ContinuousLinearMap.cliffordDot_conjStarAlgEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ContinuousLinearMap.cliffordDot_conjStarAlgEquiv

/-- info: 'ContinuousLinearMap.diracSymbol_conjStarAlgEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ContinuousLinearMap.diracSymbol_conjStarAlgEquiv

/-- info: 'ContinuousLinearMap.diracChainOpen_map_conjStarAlgEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ContinuousLinearMap.diracChainOpen_map_conjStarAlgEquiv

/-- info: 'ContinuousLinearMap.clmTrace_conjStarAlgEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ContinuousLinearMap.clmTrace_conjStarAlgEquiv

/-- info: 'ContinuousLinearMap.fourier_conjStarAlgEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ContinuousLinearMap.fourier_conjStarAlgEquiv

/-- info: 'ContinuousLinearMap.quarticMoment_conjStarAlgEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ContinuousLinearMap.quarticMoment_conjStarAlgEquiv

/-- info: 'ContinuousLinearMap.IsCliffordFamily.quarticResponse_conjStarAlgEquiv' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ContinuousLinearMap.IsCliffordFamily.quarticResponse_conjStarAlgEquiv

/-- info: 'SchwartzMap.vertexField_conjStarAlgEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SchwartzMap.vertexField_conjStarAlgEquiv
