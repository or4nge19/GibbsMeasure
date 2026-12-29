/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.Complex
public import GibbsMeasure.Model.LatticeGauge.BackgroundField
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.Nondegenerate

/-!
# Analyticity of complex contour means

The complex contour mean of YM3_main.tex @5d883a6, I-3-48, is analytic wherever its
existing Lie mean has a nondegenerate barycenter. Constant unit backgrounds witness
this condition at zero perturbation. No volume-uniform radius is asserted here.
-/

@[expose] public section

noncomputable section

open NormedSpace
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

variable {X ι A : Type*} [AddCommGroup X] [Fintype X] [Fintype ι] [LinearOrder ι]
  [CStarAlgebra A] [ProperSpace A]

/-- The contour mean is analytic at every perturbation whose actual contour family
has a nondegenerate Lie barycenter. The transports are the existing path holonomies. -/
theorem analyticAt_complexContourMean_expField_mul (e : ι → X)
    (V : LatticeLink X ι → Aˣ) (y : X) (m : ι → ℤ) (Z : LatticeLink X ι → A)
    {r : ℝ} {H : contourFamily m → A} {W : A}
    (h : IsNondegenerateLieExpBarycenter ℂ (⊤ : Submodule ℂ A) r
      (fun Γ : contourFamily m ↦
        ((pathHolonomy e (expField Z * V) y Γ : Aˣ) : A)) H W) :
    AnalyticAt ℂ (fun Z ↦ complexContourMean e (expField Z * V) y m) Z := by
  have hm := h.eventually_analyticAt_lieExpMean_top.self_of_nhds.2
  unfold complexContourMean
  refine hm.comp (f := fun Z : LatticeLink X ι → A ↦
    fun Γ : contourFamily m ↦ ((pathHolonomy e (expField Z * V) y Γ : Aˣ) : A)) ?_
  refine analyticAt_pi_iff.2 fun Γ ↦ ?_
  simpa only [show (MonoidHom.smulOneHom : Aˣ →* A).toHomUnits ∘ V = V from
    funext fun l ↦ Units.ext (by simp [Units.smul_def])] using
      analyticAt_coe_pathHolonomy_expField_mul e V y Γ Z

/-- At the identity configuration the contour mean is analytic near zero. This uses
the nondegeneracy of constant unit families, rather than the selector's fallback. -/
theorem analyticAt_complexContourMean_expField_zero [FiniteDimensional ℂ A]
    (e : ι → X) (y : X) (m : ι → ℤ) :
    AnalyticAt ℂ (fun Z : LatticeLink X ι → A ↦
      complexContourMean e (expField Z) y m) 0 := by
  obtain ⟨r, hr⟩ := (eventually_isNondegenerateLieExpBarycenter_const ℂ
    (ι := contourFamily m) (⊤ : Submodule ℂ A) (1 : Aˣ)).exists
  have h := analyticAt_complexContourMean_expField_mul e (1 : LatticeLink X ι → Aˣ)
    y m 0 (H := 0) (W := 1) (r := r) (by simpa using hr)
  simpa using h

end LatticeGauge
