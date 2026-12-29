/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Basic
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Hodge

/-!
# Cubical calculus through lattice link and plaquette equivalences

These formulas transport the module-valued cubical operators through the existing cell
bijections, providing comparison formulas for lattice fields.
-/

@[expose] public section

open CubicalCell CubicalCochain

namespace LatticeGauge

variable {X ι M : Type*} [AddCommGroup X] [LinearOrder ι] [Fintype ι] [AddCommGroup M]

omit [Fintype ι] in
/-- The cubical coboundary evaluated on a lattice link. -/
theorem coboundary_zero_apply_equivCubicalCell (e : ι → X) (u : X → M)
    (l : LatticeLink X ι) :
    coboundary e 0 (fun c ↦ u c.site) l.equivCubicalCell =
      u (l.site + e l.dir) - u l.site := by
  rw [LatticeLink.equivCubicalCell_apply, coboundary_zero_apply]
  rfl

omit [Fintype ι] in
/-- The cubical coboundary evaluated on a lattice plaquette. -/
theorem coboundary_one_apply_equivCubicalCell (e : ι → X) (u : LatticeLink X ι → M)
    (p : LatticePlaquette X ι) :
    coboundary e 1 (u ∘ LatticeLink.equivCubicalCell.symm) p.equivCubicalCell =
      u ⟨p.site, p.dir1⟩ + u ⟨p.site + e p.dir1, p.dir2⟩ -
        u ⟨p.site + e p.dir2, p.dir1⟩ - u ⟨p.site, p.dir2⟩ := by
  rw [LatticePlaquette.equivCubicalCell_apply, coboundary_one_apply]
  simp only [Function.comp_apply, LatticeLink.equivCubicalCell_symm_linkEquiv]

/-- The cubical codifferential evaluated at a lattice site. -/
theorem codiff_zero_apply_equivCubicalCell (e : ι → X) (v : LatticeLink X ι → M) (x : X) :
    codiff e 0 (v ∘ LatticeLink.equivCubicalCell.symm) (vertexEquiv x) =
      ∑ j, (v ⟨x - e j, j⟩ - v ⟨x, j⟩) := by
  rw [codiff_zero_apply]
  simp only [Function.comp_apply, LatticeLink.equivCubicalCell_symm_linkEquiv]

/-- The module-valued lattice divergence is the transported cubical adjoint. -/
theorem divergence_eq_codiff (e : ι → X) (v : LatticeLink X ι → M) (x : X) :
    divergence e v x = codiff e 0
      (v ∘ LatticeLink.equivCubicalCell.symm) (vertexEquiv x) := by
  rw [divergence_apply, codiff_zero_apply_equivCubicalCell]

end LatticeGauge
