/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CochainBridge.Basic
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineLandau

/-!
# The abelian lattice gradient, curl and divergence as cubical operators

Function equalities strengthen the existing pointwise gradient and curl bridges. The
coordinate divergence is the degree-zero cubical codifferential.
-/

@[expose] public section

open CubicalCell CubicalCochain

namespace LatticeGauge.Abelian

variable {X ι : Type*} [AddCommGroup X] [LinearOrder ι] [Fintype ι] (e : ι → X)

omit [Fintype ι] in
/-- The gradient is the degree-zero cubical differential transported to lattice links. -/
theorem gradient_eq_coboundary :
    (gradient e : (X → ℝ) → LatticeLink X ι → ℝ) =
      fun u l ↦ coboundary e 0 (u ∘ vertexEquiv.symm) l.equivCubicalCell := by
  funext u l
  exact (coboundary_zero_apply_equivCubicalCell e u l).symm

omit [Fintype ι] in
/-- The curl is the degree-one cubical differential transported to lattice plaquettes. -/
theorem curl_eq_coboundary :
    (curl e : (LatticeLink X ι → ℝ) → LatticePlaquette X ι → ℝ) =
      fun u p ↦ coboundary e 1
        (u ∘ LatticeLink.equivCubicalCell.symm) p.equivCubicalCell := by
  rfl

/-- The abelian divergence is the cubical codifferential. -/
theorem divergence_eq_codiff (v : LatticeLink X ι → ℝ) (x : X) :
    divergence e v x = codiff e 0
      (v ∘ LatticeLink.equivCubicalCell.symm) (vertexEquiv x) :=
  by rw [divergence_apply, codiff_zero_apply_equivCubicalCell]

end LatticeGauge.Abelian
