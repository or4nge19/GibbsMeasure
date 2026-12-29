/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.PointedHessian
public import GibbsMeasure.Model.LatticeGauge.RegularClass

/-!
# Coordinate lattice gradients are forward differences

The site gradient in the pointed Hessian and the scaled translation gradient of a link field
are instances of Mathlib's forward difference, with the direction of the link held fixed.
-/

@[expose] public section

namespace LatticeGauge

variable {ι : Type*}

/-- The pointed-Hessian site gradient is Mathlib's forward difference. -/
theorem linkGrad_eq_fwdDiff [DecidableEq ι] (u : (ι → ℤ) → ℝ)
    (l : LatticeLink (ι → ℤ) ι) :
    linkGrad u l = fwdDiff (Pi.single l.dir 1) u l.site :=
  rfl

/-- The gradient of a link field is the scaled forward difference of its fixed component. -/
theorem latticeGrad_eq_fwdDiff {X A : Type*} [AddCommGroup X] [CStarAlgebra A]
    (e : ι → X) (ξ : ℝ) (Y : LatticeLink X ι → A) (j : ι) (l : LatticeLink X ι) :
    latticeGrad e ξ Y j l = ξ⁻¹ • fwdDiff (e j) (fun x ↦ Y ⟨x, l.dir⟩) l.site :=
  rfl

end LatticeGauge
