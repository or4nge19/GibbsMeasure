/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BlockSumAverage
public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormCoercive

/-!
# The matrix of the averages on the bonds of the levels

`Multiscale.levelBondAverageMatrix`: the rows of the block-sum averages (T. Bałaban, CMP 99 (1985),
389, (3.15)) at the bonds of the levels of a multiscale geometry, on fields with values in a real
subspace `𝔤` of the self-adjoint elements, in the trace coordinates of a basis of `𝔤`.
-/

@[expose] public section

open Finset

namespace LatticeGauge.Multiscale

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] {𝔤 : Submodule ℝ A}

/-- **The matrix of the averages on the bonds of the levels**: at a bond `r = (y, ν)` of level `j`
and a colour `i`, on the field `b_{i'}` on one link `l`, `L^{d j} τ(b_i (Q_j(W) δ_l b_{i'})(r))`,
`Q_j(W)` the block-sum average over `j` steps at the background `W` with the contour family
`contourFamily`. The factor `L^{d j}` is the volume of the block: the row is the sum over the block
of the covariant line sums, not their mean. -/
noncomputable abbrev levelBondAverageMatrix (b : Module.Basis κ ℝ 𝔤) (τ : A →L[ℝ] ℝ)
    (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A) {L N K : ℕ} [NeZero L] [NeZero N]
    (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (k : ℕ)
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) :
    Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ :=
  Matrix.of fun r p ↦ (((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
    τ ((b r.2 : A) * (towerBlockSumAverage contourFamily W (K - r.1.1.1.1)
      (Pi.single ⟨p.1.1, p.1.2⟩ (Submodule.inclusion h𝔤 (b p.2)))
      ⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩ : A)) : ℝ) : ℂ)

end LatticeGauge.Multiscale
