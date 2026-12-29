/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Analytic.Constructions
public import GibbsMeasure.Mathlib.Analysis.Normed.Operator.ProjectedSystemFixedPoint

/-!
# Analytic families of projected equations

The inverse in the projected iteration is analytic at units when the
endomorphism algebra admits summable geometric series.
-/

@[expose] public section

variable {𝕜 𝕜' E Y Z : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜']
  [NormedAlgebra 𝕜 𝕜'] [NormedAddCommGroup E] [NormedSpace 𝕜' E]
  [NormedAddCommGroup Y] [NormedSpace 𝕜' Y] [NormedAddCommGroup Z] [NormedSpace 𝕜' Z]

/-- The fixed-point map for a projected system is analytic wherever the
multiplier gives an invertible perturbation. The parameter field can be
smaller than the operator field. -/
theorem analyticAt_projected_fixedPointMap
    [NormedSpace 𝕜 E] [IsScalarTower 𝕜 𝕜' E] [NormedSpace 𝕜 Y] [IsScalarTower 𝕜 𝕜' Y]
    [NormedSpace 𝕜 Z] [IsScalarTower 𝕜 𝕜' Z] [HasSummableGeomSeries (Y →L[𝕜'] Y)]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] {x : X}
    (G : Y →L[𝕜'] E) (H : Z →L[𝕜'] E) (P : Y →L[𝕜'] Y) (K : Z →L[𝕜'] Y)
    {r : X → Z} {a f : X → Y} {V : X → Y →L[𝕜'] Y}
    (hr : AnalyticAt 𝕜 r x) (ha : AnalyticAt 𝕜 a x) (hf : AnalyticAt 𝕜 f x)
    (hv : AnalyticAt 𝕜 V x) (hu : IsUnit (1 + P ∘L V x ∘L P)) :
    AnalyticAt 𝕜 (fun t ↦ H (r t) + G (Ring.inverse (1 + P ∘L V t ∘L P)
      (f t - P (K (r t) + V t (K (r t)) + a t)))) x := by
  have ev {U : X → Y →L[𝕜'] Y} {y : X → Y} (hU : AnalyticAt 𝕜 U x)
      (hy : AnalyticAt 𝕜 y x) : AnalyticAt 𝕜 (fun t ↦ U t (y t)) x :=
    AnalyticAt.comp₂ (h := fun p : (Y →L[𝕜'] Y) × Y ↦ p.1 p.2)
      (((ContinuousLinearMap.id 𝕜' (Y →L[𝕜'] Y)).analyticAt_bilinear _).restrictScalars)
      hU hy
  have hK := ((K.restrictScalars 𝕜).analyticAt _).comp hr
  have hT : AnalyticAt 𝕜 (fun t ↦ 1 + P ∘L V t ∘L P) x := by
    let C := ContinuousLinearMap.compL 𝕜' Y Y Y
    exact analyticAt_const.add
      ((((C P).comp (C.flip P)).restrictScalars 𝕜).analyticAt _ |>.comp hv)
  have hi := (analyticAt_inverse (𝕜 := 𝕜') hu.unit).restrictScalars.comp_of_eq hT rfl
  exact (((H.restrictScalars 𝕜).analyticAt _).comp hr).add
    (((G.restrictScalars 𝕜).analyticAt _).comp (ev hi
      (hf.sub (((P.restrictScalars 𝕜).analyticAt _).comp ((hK.add (ev hv hK)).add ha)))))
