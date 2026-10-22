/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.PoissonSummation.EuclideanSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Poisson summation over a full-rank lattice

* `Real.fourier_comp_continuousLinearEquiv`: for a linear automorphism `A` of a finite-dimensional
  real inner product space, `𝓕 (f ∘ A) w = |det A|⁻¹ 𝓕 f ((A⁻¹)† w)`, the change of variables
  `u = A v` (`MeasureTheory.Measure.map_linearMap_addHaar_eq_smul_addHaar`).
* **Poisson summation over the lattice `A ℤ^ι`** (`SchwartzMap.tsum_comp_add_eq_tsum_fourier`): for
  a Schwartz function `f` on `ℝ^ι` and a linear automorphism `A`,
  `∑_{n ∈ ℤ^ι} f (x + A n) = |det A|⁻¹ ∑_{m ∈ ℤ^ι} 𝓕 f (ξₘ) e^{2πi ⟪x, ξₘ⟫}`, `ξₘ = (A⁻¹)† m`,
  the dual lattice `(A⁻¹)† ℤ^ι`; `|det A|` is the covolume of `A ℤ^ι`. It is the case `A = 1`
  (`SchwartzMap.tsum_eq_tsum_fourier_euclideanSpace`) applied to `f ∘ A`.
-/

@[expose] public section

open MeasureTheory Real
open scoped FourierTransform InnerProductSpace SchwartzMap

section ChangeOfVariables

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **The Fourier transform under a linear change of variables**:
`𝓕 (f ∘ A) w = |det A|⁻¹ 𝓕 f ((A⁻¹)† w)`. -/
theorem Real.fourier_comp_continuousLinearEquiv (A : V ≃L[ℝ] V) (f : V → E) (w : V) :
    𝓕 (f ∘ A) w = |LinearMap.det (A : V →ₗ[ℝ] V)|⁻¹ •
      𝓕 f (ContinuousLinearMap.adjoint (A.symm : V →L[ℝ] V) w) := by
  have hdet : LinearMap.det (A : V →ₗ[ℝ] V) ≠ 0 :=
    (LinearEquiv.isUnit_det' (A : V ≃ₗ[ℝ] V)).ne_zero
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure V) hdet
  set g : V → E := fun u ↦ 𝐞 (-⟪u, ContinuousLinearMap.adjoint (A.symm : V →L[ℝ] V) w⟫_ℝ) • f u
  have hg : ∀ v, 𝐞 (-⟪v, w⟫_ℝ) • (f ∘ A) v = g (A v) := fun v ↦ by
    simp only [g, Function.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
  rw [Real.fourier_eq, Real.fourier_eq]
  simp only [hg]
  have hemb : MeasurableEmbedding (A : V → V) := A.toHomeomorph.measurableEmbedding
  rw [← hemb.integral_map, show (A : V → V) = ((A : V →ₗ[ℝ] V) : V → V) from rfl, hmap,
    integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), abs_inv]

end ChangeOfVariables

/-- **Poisson summation over the full-rank lattice `A ℤ^ι`**: for a Schwartz function `f`,
`∑ₙ f (x + A n) = |det A|⁻¹ ∑ₘ 𝓕 f ((A⁻¹)† m) e^{2πi ⟪x, (A⁻¹)† m⟫}`. -/
theorem SchwartzMap.tsum_comp_add_eq_tsum_fourier {ι : Type*} [Fintype ι]
    (f : 𝓢(EuclideanSpace ℝ ι, ℂ)) (A : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι) :
    ∑' n : ι → ℤ, f (x + A (WithLp.toLp 2 (Int.cast ∘ n : ι → ℝ))) =
      ((|LinearMap.det (A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)|⁻¹ : ℝ) : ℂ) *
        ∑' m : ι → ℤ, 𝓕 f (ContinuousLinearMap.adjoint (A.symm : EuclideanSpace ℝ ι →L[ℝ] _)
          (WithLp.toLp 2 (Int.cast ∘ m : ι → ℝ))) *
          𝐞 ⟪x, ContinuousLinearMap.adjoint (A.symm : EuclideanSpace ℝ ι →L[ℝ] _)
            (WithLp.toLp 2 (Int.cast ∘ m : ι → ℝ))⟫_ℝ := by
  set g : 𝓢(EuclideanSpace ℝ ι, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A f
  have h := g.tsum_eq_tsum_fourier_euclideanSpace (A.symm x)
  have hl : ∀ n : ι → ℤ, g (A.symm x + WithLp.toLp 2 (Int.cast ∘ n : ι → ℝ)) =
      f (x + A (WithLp.toLp 2 (Int.cast ∘ n : ι → ℝ))) := fun n ↦ by
    simp [g, map_add]
  simp only [hl] at h
  rw [h, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  have hF : 𝓕 g = 𝓕 ((f : EuclideanSpace ℝ ι → ℂ) ∘ A) := rfl
  rw [hF, Real.fourier_comp_continuousLinearEquiv, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearEquiv.coe_coe, Complex.real_smul, SchwartzMap.fourier_coe]
  ring
