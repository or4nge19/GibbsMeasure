/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LandauTrick

/-!
# The Landau projection of the centre restriction is that of its averaged complex

`Abelian.landauProjection` is the orthogonal projection onto `Δ N(Q')` with `Q'` the
restriction to the block centres, built from the columns `Δ λ`, `λ` the potentials vanishing at
the centres (`Abelian.landauBasis`). `Matrix.landauProjectionOf G Q'` is the orthogonal
projection onto `Δ (ker Q')` of any averaged complex, built from a basis of `ker Q'`. The two
column spaces agree, so the projections agree
(`Abelian.landauProjection_eq_landauProjectionOf`, by `Matrix.mul_inv_mul_transpose_eq`): there
is one Landau projection, `Matrix.landauProjectionOf`, and `Abelian.landauProjection` is its
value at the centre restriction. Bałaban's Landau gauge (T. Bałaban, CMP 99 (1985), 75, (1.27);
CMP 99 (1985), 389, (3.18)–(3.21)) is its value at the block mean instead.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N]

/-- **The Landau projection of the centre restriction is the Landau projection of its averaged
complex**: `Abelian.landauProjection = Matrix.landauProjectionOf ∂ Q'`, `Q'` the restriction to
the block centres. -/
theorem landauProjection_eq_landauProjectionOf :
    landauProjection ι L N =
      Matrix.landauProjectionOf (gradientMatrix ι L N) (centreRestriction ι L N) := by
  set G := gradientMatrix ι L N
  set Q' := centreRestriction ι L N
  set S : Matrix (ι → ZMod (L * N)) (NonCentre ι L N) ℝ := LinearMap.toMatrix' (siteExtend ι L N)
  have hS : ∀ w, S *ᵥ w = siteExtend ι L N w := fun w ↦ LinearMap.toMatrix'_mulVec _ w
  -- the columns of `S` are in `ker Q'`, and those of the kernel basis are extensions
  have hcol : ∀ i : NonCentre ι L N, Q' *ᵥ (S *ᵥ Pi.single i 1) = 0 := fun i ↦ by
    rw [centreRestriction_mulVec, hS]
    funext z
    exact siteExtend_torusBlockCenter _ z
  set M : Matrix (Fin (Module.finrank ℝ (LinearMap.ker Q'.mulVecLin))) (NonCentre ι L N) ℝ :=
    of fun j i ↦ (exists_kerBasis_mulVec_eq Q' (hcol i)).choose j
  set M' : Matrix (NonCentre ι L N) (Fin (Module.finrank ℝ (LinearMap.ker Q'.mulVecLin))) ℝ :=
    of fun x j ↦ (kerBasis Q' *ᵥ Pi.single j 1) x
  have hM : S = kerBasis Q' * M := by
    ext s i
    have h := congrFun (exists_kerBasis_mulVec_eq Q' (hcol i)).choose_spec s
    simp only [mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    rw [Matrix.mul_apply, ← h]
    rfl
  have hM' : kerBasis Q' = S * M' := by
    ext s j
    have hv : ∀ z, (kerBasis Q' *ᵥ Pi.single j 1) (torusBlockCenter L N z) = 0 := fun z ↦ by
      have := congrFun (mulVec_kerBasis_mulVec Q' (Pi.single j 1)) z
      rwa [centreRestriction_mulVec] at this
    have h := congrFun (siteExtend_restrict hv) s
    rw [← hS] at h
    simp only [mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    rw [Matrix.mul_apply, ← h]
    refine sum_congr rfl fun x _ ↦ ?_
    simp [M', mulVec, dotProduct, Pi.single_apply]
  have hK : landauBasis ι L N = (Gᵀ * G * kerBasis Q') * M := by
    rw [landauBasis, Matrix.mul_assoc _ (kerBasis Q') M, ← hM]
  have hK' : Gᵀ * G * kerBasis Q' = landauBasis ι L N * M' := by
    rw [landauBasis, Matrix.mul_assoc _ S M', ← hM']
  rw [landauProjection, Matrix.landauProjectionOf]
  exact mul_inv_mul_transpose_eq injective_landauBasis_mulVec
    (injective_mulVec_transpose_mul_mul_kerBasis isAveragedComplex_blockAverageMatrix.eq_zero)
    hK hK'

end LatticeGauge.Abelian
