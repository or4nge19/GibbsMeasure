/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.WeylRealization

/-!
# Constant changes of basis in Weyl fibres

An operator commuting with the covariant pair acts on the finite Fock coefficients.
No normal-form uniqueness or geometric hypothesis is required for this identity.
-/

@[expose] public section

noncomputable section

namespace MeasureTheory.Lp

variable {V H J : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype J]

/-- A constant change of basis commuting with the covariant pair conjugates each
coefficient of its Weyl fibre. -/
theorem weylFibre_conj (T W : V → H →L[ℂ] H) (A : H →L[ℂ] H)
    (hT : ∀ v, ‖T v‖ ≤ 1)
    (hTm : ∀ v w, StronglyMeasurable fun t ↦ inner ℂ v (T t w))
    (hAT : ∀ t, A * T t = T t * A) (hAW : ∀ t, A * W t = W t * A)
    (δ : J → V) (ν : J → Measure V) (h : J → V → ℂ)
    (hh : ∀ j, Integrable (h j) (ν j)) (ρ : J → H →L[ℂ] H) (ξ : V) :
    A * weylFibre T W δ ν h ρ ξ * star A =
      weylFibre T W δ ν h (fun j ↦ A * ρ j * star A) ξ := by
  simp only [weylFibre, ← ContinuousLinearMap.mul_def, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hc : A * twistedOp (ν j) (h j) T ξ = twistedOp (ν j) (h j) T ξ * A :=
    (twistedOp_comp_eq_comp_twistedOp (hh j) hT hTm (fun t ↦ (hAT t).symm) ξ).symm
  rw [← mul_assoc A, hAW]
  simp only [mul_assoc]
  rw [← mul_assoc A, hc]
  simp only [mul_assoc]

section Schroedinger

variable [FiniteDimensional ℝ V]

open _root_.BoundedContinuousFunction

/-- A constant Fourier multiplier is pointwise composition on L². -/
theorem fourierMultiplier_const_eq_compLpL (A : H →L[ℂ] H) :
    fourierMultiplierStarAlgHom H (const V A) = A.compLpL 2 (volume : Measure V) := by
  rw [fourierMultiplier_const]
  ext1 f
  refine Lp.ext ?_
  filter_upwards [coeFn_mulL (const V A) f,
    A.coeFn_compLpL (p := 2) (μ := volume) f] with x h1 h2
  exact h1.trans h2.symm

/-- A constant unitary basis change conjugates the Fock coefficients of a Schrödinger
Weyl presentation. -/
theorem fourierMultiplier_const_conj_weylPresentation (A : H →L[ℂ] H)
    (hA : A ∈ unitary (H →L[ℂ] H)) (δ : J → V) (ν : J → Measure V)
    (h : J → V → ℂ) (hh : ∀ j, Integrable (h j) (ν j)) (ρ : J → H →L[ℂ] H) :
    let U := fourierMultiplierStarAlgHom H (const V A)
    U * weylPresentation H δ ν h ρ * star U =
      weylPresentation H δ ν h (fun j ↦ A * ρ j * star A) := by
  intro U
  have hcoeff (j) : A ∘L ρ j = (A * ρ j * star A) ∘L A := by
    simp only [← ContinuousLinearMap.mul_def, mul_assoc, hA.1, mul_one]
  have hint := compLpL_comp_weylPresentation (δ := δ) A hcoeff hh
  rw [← fourierMultiplier_const_eq_compLpL] at hint
  have hV : const V A ∈ unitary (V →ᵇ (H →L[ℂ] H)) := by
    constructor
    · exact BoundedContinuousFunction.ext fun _ ↦ hA.1
    · exact BoundedContinuousFunction.ext fun _ ↦ hA.2
  have hU : U ∈ unitary _ := Unitary.map_mem (fourierMultiplierStarAlgHom H) hV
  have heq := congrArg (fun v ↦ v * star U) hint
  change U * weylPresentation H δ ν h ρ * star U =
    weylPresentation H δ ν h (fun j ↦ A * ρ j * star A) * U * star U at heq
  exact heq.trans (by rw [mul_assoc, hU.2, mul_one])

end Schroedinger

end MeasureTheory.Lp
