/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.RetainedConstraintLift

/-!
# Every right inverse is a lift; the flat variational `H` as a lift

* `retainedLift_toMatrix`: every continuous linear map `T` from the data of the rows into a scaled
  space of the fields is `retainedLift` of its own matrix in the bases `retainedRowBasis b R` and
  `levelComplexBasis b K` (`Matrix.toLin_toMatrix`);
* `exists_retainedRowMatrix_mul_toMatrix_eq_one`: at the backgrounds of `TowerLoopsNear`, if `T`
  is a right inverse of the derivative at `0` of the rows on a scaled space, its matrix `H₀`
  satisfies `retainedRowMatrix b F U R * H₀ = 1` (the converse of
  `exists_fderiv_structureNewCoordC_retainedLift`);
* `exists_towerFlatVariationalH_eq_retainedLift_and_retainedRowMatrix_one_mul_eq_one`: AT THE UNIT
  BACKGROUND ONLY (the datum does not read the background), the flat variational `H` of
  `towerFlatVariationalH` is the lift of its displayed matrix `H₀`, and `Q̂(1) H₀ = 1`, for every
  volume, depth, domain sequence separated beyond a threshold depending on `d` and `L` only and
  axial order: the first instance of the hypothesis `Q̂ H₀ = 1` of the right-inverse statements,
  the first clause of T. Bałaban, CMP 102 (1985), 277, (45), p. 285, at `U = 1`, in the variable
  `Z = η A`.

The torus is the finest torus of the tower with every bond of the first domain constrained; the
print's operators are on `Ω₀` with Dirichlet conditions (T. Bałaban, CMP 99 (1985), 389, p. 417).

## References

* T. Bałaban, *Variational problem and background fields for lattice gauge theories*, Comm.
  Math. Phys. 102 (1985), 277–309, (44)–(46), p. 285.
-/

@[expose] public section

open Complex
open scoped Matrix

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]
  {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqRetainedRows

/-- **Every continuous linear map into a scaled space is the lift of its own matrix**: for `T`
from the data of the rows into `ScaledSup S`, `T = retainedLift S b R H₀` with `H₀` the matrix of
the field map of `T` in `retainedRowBasis b R` and `levelComplexBasis b K`. -/
theorem retainedLift_toMatrix [FiniteDimensional ℂ A] {N K : ℕ} [NeZero N]
    (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι)
      (LatticePlaquette (ι → ZMod (towerSize L N K)) ι) A)
    (b : Module.Basis κ ℝ (selfAdjoint A))
    (R : (j : Fin (K + 1)) → Finset (LatticeLink (ι → ZMod (towerSize L N j)) ι))
    (T : ((j : Fin (K + 1)) → R j → A) →L[ℂ] ScaledSup S) :
    retainedLift S b R (LinearMap.toMatrix (retainedRowBasis b R) (levelComplexBasis b K)
      ((ScaledSup.equiv S).toLinearEquiv.toLinearMap ∘ₗ T.toLinearMap)) = T := by
  ext w : 1
  apply (ScaledSup.equiv S).injective
  change Matrix.toLin (retainedRowBasis b R) (levelComplexBasis b K)
      (LinearMap.toMatrix (retainedRowBasis b R) (levelComplexBasis b K)
        ((ScaledSup.equiv S).toLinearEquiv.toLinearMap ∘ₗ T.toLinearMap)) w =
    (ScaledSup.equiv S) (T w)
  rw [Matrix.toLin_toMatrix]
  rfl

variable (A L) in
/-- **A right inverse has a right-inverse matrix** (at the backgrounds whose loops of every level
are within `r` of `1` only): with the radius of
`exists_fderiv_structureNewCoordC_eq_toLin_retainedRowMatrix`, for every background `U` as there,
every scaling `S` and every continuous linear `T` from the data of the rows into `ScaledSup S`
with `Φ′_U(0) (T w) = w` for every `w`, the matrix `H₀` of `T` (`retainedLift_toMatrix`)
satisfies `retainedRowMatrix b F U R * H₀ = 1`. -/
theorem exists_retainedRowMatrix_mul_toMatrix_eq_one [FiniteDimensional ℂ A]
    (b : Module.Basis κ ℝ (selfAdjoint A)) : ∃ r > 0,
    ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))) (N K : ℕ) [NeZero N]
      (R : (j : Fin (K + 1)) → Finset (LatticeLink (ι → ZMod (towerSize L N j)) ι))
      (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A), TowerLoopsNear A L N K r U →
      ∀ (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι)
          (LatticePlaquette (ι → ZMod (towerSize L N K)) ι) A)
        (T : ((j : Fin (K + 1)) → R j → A) →L[ℂ] ScaledSup S),
        (∀ w, fderiv ℂ (fun Z : ScaledSup S ↦ structureNewCoordC F U R (ScaledSup.toFun Z)) 0
          (T w) = w) →
        retainedRowMatrix b F U R * LinearMap.toMatrix (retainedRowBasis b R)
          (levelComplexBasis b K)
          ((ScaledSup.equiv S).toLinearEquiv.toLinearMap ∘ₗ T.toLinearMap) = 1 := by
  obtain ⟨r, hr, H⟩ := exists_fderiv_structureNewCoordC_eq_toLin_retainedRowMatrix A L (ι := ι) b
  refine ⟨r, hr, fun F N K _ R U hU S T hT ↦ ?_⟩
  apply (Matrix.toLin (retainedRowBasis b R) (retainedRowBasis b R)).injective
  rw [Matrix.toLin_mul (retainedRowBasis b R) (levelComplexBasis b K), Matrix.toLin_toMatrix,
    Matrix.toLin_one]
  refine LinearMap.ext fun w ↦ ?_
  change Matrix.toLin (levelComplexBasis b K) (retainedRowBasis b R) (retainedRowMatrix b F U R)
    (ScaledSup.toFun (T w)) = w
  rw [← H F N K R U hU S (T w)]
  exact hT w

variable (A L) in
/-- **The flat variational `H` is a lift with `Q̂(1) H₀ = 1`** (AT THE UNIT BACKGROUND ONLY: the
datum does not read the background; the first clause of T. Bałaban, CMP 102 (1985), 277, (45),
p. 285, at `U = 1` in the variable `Z = η A`, on the flat layered space; the torus is the finest
torus of the tower with every bond of the first domain constrained, the print's operators are on
`Ω₀`): for `L ≥ 2` there is a threshold `ϱ₀`, depending on `d` and `L` only (that of
`exists_rightInverse_towerFlatVariationalH`), such that for every separation `ϱ ≥ ϱ₀`, volume,
depth, domain sequence separated by `ϱ` and axial order `o`, with `H₀` the displayed matrix of the
field map of `towerFlatVariationalH A L K N Ω o` in `retainedRowBasis b (retainedBonds L N K Ω)`
and `levelComplexBasis b K`: `towerFlatVariationalH A L K N Ω o` is
`retainedLift (layerCurlScaling A L K N Ω) b (retainedBonds L N K Ω) H₀`, and
`retainedRowMatrix b contourFamily 1 (retainedBonds L N K Ω) * H₀ = 1`. At depth `K = 0` the rows
are those of the finest level only. -/
theorem exists_towerFlatVariationalH_eq_retainedLift_and_retainedRowMatrix_one_mul_eq_one
    [Nonempty ι] [FiniteDimensional ℂ A] (hL : 2 ≤ L) (b : Module.Basis κ ℝ (selfAdjoint A)) :
    ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
    ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsDomainSequence L N K Mc ϱ Ω → ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
      towerFlatVariationalH A L K N Ω o =
          retainedLift (layerCurlScaling A L K N Ω) b (retainedBonds L N K Ω)
            (LinearMap.toMatrix (retainedRowBasis b (retainedBonds L N K Ω)) (levelComplexBasis b K)
              ((ScaledSup.equiv (layerCurlScaling A L K N Ω)).toLinearEquiv.toLinearMap ∘ₗ
                (towerFlatVariationalH A L K N Ω o).toLinearMap)) ∧
        retainedRowMatrix b contourFamily
            (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (retainedBonds L N K Ω) *
          LinearMap.toMatrix (retainedRowBasis b (retainedBonds L N K Ω)) (levelComplexBasis b K)
            ((ScaledSup.equiv (layerCurlScaling A L K N Ω)).toLinearEquiv.toLinearMap ∘ₗ
              (towerFlatVariationalH A L K N Ω o).toLinearMap) = 1 := by
  obtain ⟨_, ϱ₀, -, Hri⟩ := exists_rightInverse_towerFlatVariationalH (ι := ι) A L hL
  obtain ⟨r, hr, Hm⟩ := exists_retainedRowMatrix_mul_toMatrix_eq_one A L (ι := ι) b
  refine ⟨ϱ₀, fun ϱ hϱ N K Mc _ Ω hΩ o ho ho' ↦
    ⟨(retainedLift_toMatrix _ b _ _).symm, ?_⟩⟩
  exact Hm contourFamily N K (retainedBonds L N K Ω) 1 (towerLoopsNear_one hr) _ _
    (Hri ϱ hϱ N K Mc Ω hΩ o ho ho').1

end LatticeGauge
