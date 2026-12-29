/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.BackgroundSystem
public import GibbsMeasure.Model.LatticeGauge.LargeField.PivotChart
public import GibbsMeasure.Model.LatticeGauge.RetainedConstraintC
public import GibbsMeasure.Model.LatticeGauge.GaugeFunctionLevelLinear

/-!
# The background system of the new-average chart on the reduced rows

Three definitions, data only; no statement here. Each body transcribes displays of the print
and carries one of the three readings listed at the end of this header.

T. Bałaban, CMP 99 (1985), 389, (3.13)–(3.14) (PDF pp. 392–393): the scaled rows
`(L^jη)⁻¹ Q_j(U, ηA)` of the continued new-average chart; (3.18)–(3.19) (PDF p. 393): the average
`Q′` of gauge functions. The operator data of the constrained background system
`backgroundSystemIn L N K Ω (Ω 0) (U₀, J)` at a unitary background, with its two means and the
second derivative of the constraint replaced by those of the new-average chart, on the reduced
rows `reducedRows L N K Ω` (the inward bare rows removed), the Dirichlet Laplacian `Δ°` and the
gradient of the region kept ("All operators we will consider will be defined by using Dirichlet
boundary conditions on Ω₀", PDF p. 394).

* `towerReducedRowConstraint`: the scaled rows on the reduced rows, read through the traceless
  part;
* `towerScalarMean`: the average of gauge functions at the tops, at the contour family;
* `towerBackgroundSystem`: the three-field update of `backgroundSystemIn`.

READINGS (registered): the contour family `contourFamily` in place of the single contour of the
print; the bonds of `Ω₀` are its inner bonds; the traceless part of the chart.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
variable (L N K : ℕ) [NeZero L] [NeZero N]

/-- **The scaled rows of the continued new-average chart on the reduced rows**, at
a unitary background, read through the traceless part: at a row `c` of level `i`,
`ξ_c⁻¹ Q_{K-i}(U₀, ξ A)(c)`, `ξ = L^{-K}`, `ξ_c = L^{-i}`, `A` extended by zero from the inner
bonds of `Ω 0` (CMP 99b (3.13)–(3.14), PDF pp. 392–393: `(L^jη)⁻¹ Q_j(U, ηA)`, the scaled
rows). CMP 102b (42) states the rows unscaled; the source operator `H` of CMP 102b (45), with
`L^jη Q_j H B = B`, is the physical lift of this system composed with the row factor. Data
only. The body is the left side of (3.14) (PDF p. 393), with `Q_j` of (3.13) (PDF p. 392), on
the reduced rows; the reading it carries is the traceless part of the chart (its averages are at
the contour family, the reading of `towerScalarMean`). -/
noncomputable def towerReducedRowConstraint (Ω : ℕ → Finset (BareSite ι L N K))
    (U₀ : LatticeLink (BareSite ι L N K) ι → unitary (Matrix n n ℂ))
    (A : ↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n) :
    RowIndex (reducedRows L N K Ω) → tracelessSubmodule n := fun c ↦
  toTraceless n (scaledStructureNewCoordC contourFamily U₀ (reducedRows L N K Ω)
    (levelSpacing L K) (fun l ↦ ((levelSpacing L K : ℝ) : ℂ) •
      (innerExtend n (Pi.single · 1) (Ω 0) A l : Matrix n n ℂ)) c.1 c.2)

/-- **The average of gauge functions at the tops**, at the contour family and the
averaged fields of `U₀`: at a top `y` of level `i`, the value at `y` of
`finestGaugeAverageLinear … i` of the zero extension from `Ω 0` (CMP 99b (3.18)–(3.19), PDF
p. 393, with the contour family in place of the single contour). Data only. The body is
(3.18)–(3.19) (PDF p. 393) at the tops, on the gauge functions extended by zero off `Ω 0`; the
reading it carries is the contour family in place of the single contour `Γ_{y,x}^{(j)}`. -/
noncomputable def towerScalarMean (Ω : ℕ → Finset (BareSite ι L N K))
    (U₀ : LatticeLink (BareSite ι L N K) ι → unitary (Matrix n n ℂ)) :
    (↥(Ω 0) → tracelessSubmodule n) →ₗ[ℂ] TopIndex ι L N K Ω → tracelessSubmodule n :=
  LinearMap.pi fun y ↦ (toTraceless n).toLinearMap ∘ₗ
    LinearMap.proj (R := ℂ) (φ := fun _ : ι → ZMod (towerSize L N y.1) ↦ Matrix n n ℂ) y.2.1 ∘ₗ
    (finestGaugeAverageLinear contourFamily L N K
      (fun j ↦ Unitary.toUnits ∘ levelFieldN (Matrix n n ℂ) L N K U₀ j) y.1).toLinearMap ∘ₗ
    LinearMap.pi fun x ↦ if h : x ∈ Ω 0 then
      (tracelessSubmodule n).subtype ∘ₗ
        LinearMap.proj (φ := fun _ : ↥(Ω 0) ↦ tracelessSubmodule n) ⟨x, h⟩
    else 0

/-- **The background system of the new-average chart on the reduced rows**: every
field of `backgroundSystemIn L N K Ω (Ω 0) (Unitary.toUnits ∘ U₀, J)` except the two means and the
second derivative of the constraint. Data only. The body is the system of the operators with
Dirichlet conditions on `Ω₀ᶜ` (PDF p. 393; "All operators we will consider will be defined by
using Dirichlet boundary conditions on Ω₀", PDF p. 394): the covariant Laplacian (3.23) and the
gradient of the region at `U₀`, the mean `Q′` of (3.18)–(3.19), the linear part `Q_j(U)A` of
(3.14) as the derivative at `0` of the rows, and their second derivative there; the reading it
carries is that the bonds of `Ω₀` are its inner bonds. At a proper first domain these are narrower
than the source's bonds of `Ω₀`, the bonds with at least one end point in `Ω₀` (T. Bałaban, CMP 96
(1984), 223, p. 224); at the first domain equal to the torus the two sets agree. -/
noncomputable def towerBackgroundSystem (Ω : ℕ → Finset (BareSite ι L N K))
    (U₀ : LatticeLink (BareSite ι L N K) ι → unitary (Matrix n n ℂ))
    (J : LatticeLink (BareSite ι L N K) ι → Matrix n n ℂ) :
    BackgroundSystem n ↥(Ω 0) ↥(innerBonds (Pi.single · 1) (Ω 0)) (TopIndex ι L N K Ω)
      (RowIndex (reducedRows L N K Ω)) :=
  { backgroundSystemIn L N K Ω (Ω 0) (Unitary.toUnits ∘ U₀, J) with
    scalarMean := towerScalarMean L N K Ω U₀
    physicalMean := (fderiv ℂ (towerReducedRowConstraint L N K Ω U₀) 0).toLinearMap
    meanSecond := ContinuousLinearMap.coeLM ℂ ∘ₗ
      (fderiv ℂ (fderiv ℂ (towerReducedRowConstraint L N K Ω U₀)) 0).toLinearMap }

end LatticeGauge.LargeField
