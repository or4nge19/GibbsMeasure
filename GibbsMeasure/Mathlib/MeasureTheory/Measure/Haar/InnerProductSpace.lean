/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Lebesgue measure along a frame: the Gram determinant

* `Pi.basisFun_addHaar`: Lebesgue measure of `ℝ^ι` is the Haar measure of the standard basis;
* **the volume of a parallelepiped is the square root of its Gram determinant**
  (`MeasureTheory.volume_parallelepiped_eq_ofReal_sqrt_det`), for a basis of `ℝ^ι` indexed by
  any type;
* **Lebesgue measure along a frame and an orthogonal Euclidean complement**
  (`MeasureTheory.volume_eq_sqrt_det_gram_smul_map`,
  `MeasureTheory.measurePreserving_sqrt_det_gram_smul_prod`): if
  `L (s, y) = ∑ᵢ sᵢ vᵢ + f y : ℝ^κ × F ≃ ℝ^ι` with `f` a linear isometry from a Euclidean space
  onto a complement orthogonal to the `vᵢ`, then Lebesgue measure of `ℝ^ι` is
  `√(det (vᵢ ⬝ᵥ vⱼ))` times the image of Lebesgue measure under `L`.

## Searches

Mathlib `d13f23b7`: `Module.Basis.addHaar`, `Module.Basis.map_addHaar`,
`Module.Basis.prod_addHaar`, `MeasureTheory.Measure.addHaar_parallelepiped`,
`MeasureTheory.addHaarMeasure_eq_volume_pi` and `OrthonormalBasis.addHaar_eq_volume` are consumed;
there is no Gram-determinant formula for the volume of a parallelepiped (`grep -i gram` in
`MeasureTheory`: `L2Space` only; `GramMatrix.lean`: linear independence only) and no
`Pi.basisFun` Haar lemma.
-/

@[expose] public section

open MeasureTheory Set

open Module Matrix in
/-- **Lebesgue measure of `ℝ^ι` is the Haar measure of the standard basis.** -/
theorem Pi.basisFun_addHaar (ι : Type*) [Fintype ι] :
    (Pi.basisFun ℝ ι).addHaar = volume := by
  rw [Basis.addHaar_def, Basis.parallelepiped_basisFun, addHaarMeasure_eq_volume_pi]

namespace MeasureTheory

open Module Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- **The volume of a parallelepiped is the square root of its Gram determinant**: for a basis
`w` of `ℝ^ι` (indexed by any type), `vol (parallelepiped w) = √(det (w i ⬝ᵥ w j))`. -/
theorem volume_parallelepiped_eq_ofReal_sqrt_det (w : Basis κ ℝ (ι → ℝ)) :
    volume (parallelepiped w) = ENNReal.ofReal √(Matrix.of fun i j ↦ w i ⬝ᵥ w j).det := by
  classical
  set σ := (Pi.basisFun ℝ ι).indexEquiv w
  set M := (Pi.basisFun ℝ ι).toMatrix (w ∘ σ)
  have hM : Mᵀ * M = (Matrix.of fun i j ↦ w i ⬝ᵥ w j).submatrix σ σ := by
    ext a b
    simp [M, Matrix.mul_apply, Basis.toMatrix_apply, dotProduct]
  have hdet : (Matrix.of fun i j ↦ w i ⬝ᵥ w j).det = M.det ^ 2 := by
    rw [← det_submatrix_equiv_self σ, ← hM, det_mul, det_transpose, sq]
  rw [← parallelepiped_comp_equiv w σ, ← Pi.basisFun_addHaar, Measure.addHaar_parallelepiped,
    Basis.det_apply, hdet, Real.sqrt_sq_eq_abs]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- **Lebesgue measure along a frame and an orthogonal Euclidean complement**: let
`L (s, y) = ∑ᵢ sᵢ vᵢ + f y` be a linear equivalence `ℝ^κ × F ≃ ℝ^ι`, where `f` is a linear isometry
from a Euclidean space `F` into `ℝ^ι` with the Euclidean norm whose range is orthogonal to every
`vᵢ`. Then Lebesgue measure of `ℝ^ι` is `√(det (vᵢ ⬝ᵥ vⱼ))` times the image of Lebesgue measure
under `L`. -/
theorem volume_eq_sqrt_det_gram_smul_map (v : κ → ι → ℝ) (f : F →ₗᵢ[ℝ] EuclideanSpace ℝ ι)
    (L : ((κ → ℝ) × F) ≃ₗ[ℝ] (ι → ℝ)) (hL : ∀ p, L p = ∑ i, p.1 i • v i + (f p.2).ofLp)
    (hvf : ∀ i y, v i ⬝ᵥ (f y).ofLp = 0) :
    (volume : Measure (ι → ℝ)) =
      ENNReal.ofReal √(Matrix.of fun i j ↦ v i ⬝ᵥ v j).det •
        (volume.prod volume).map L := by
  classical
  set o := stdOrthonormalBasis ℝ F
  set B := (Pi.basisFun ℝ κ).prod o.toBasis
  have hB : B.addHaar = (volume : Measure (κ → ℝ)).prod (volume : Measure F) := by
    rw [Basis.prod_addHaar, Pi.basisFun_addHaar, o.addHaar_eq_volume]
  set ω := B.map L
  have hmap : (volume.prod volume).map L = ω.addHaar := by
    rw [← hB]
    exact B.map_addHaar L.toContinuousLinearEquiv
  have hω : ∀ i, ω i = Sum.elim v (fun j ↦ (f (o j)).ofLp) i := by
    rintro (i | j)
    · simp [ω, B, hL, Pi.single_apply]
    · simp [ω, B, hL]
  have hgram : (Matrix.of fun i j ↦ ω i ⬝ᵥ ω j) =
      Matrix.fromBlocks (Matrix.of fun i j ↦ v i ⬝ᵥ v j) 0 0 1 := by
    ext (i | i) (j | j)
    · simp [hω]
    · simp [hω, hvf]
    · simp [hω, dotProduct_comm _ (v j), hvf]
    · simp only [hω, Sum.elim_inr, of_apply, fromBlocks_apply₂₂]
      have h := EuclideanSpace.inner_eq_star_dotProduct (f (o j)) (f (o i))
      rw [star_trivial, LinearIsometry.inner_map_map, orthonormal_iff_ite.1 o.orthonormal] at h
      rw [← h, one_apply]
      by_cases hij : i = j
      · simp [hij]
      · simp [hij, Ne.symm hij]
  have hvol : (volume : Measure (ι → ℝ)) = volume (parallelepiped ω) • ω.addHaar := by
    rw [ω.addHaar_def, ← ω.coe_parallelepiped]
    exact Measure.addHaarMeasure_unique volume ω.parallelepiped
  rw [hvol, volume_parallelepiped_eq_ofReal_sqrt_det, hgram, det_fromBlocks_zero₂₁, det_one,
    mul_one, hmap]

/-- `volume_eq_sqrt_det_gram_smul_map` as a measure-preserving map. -/
theorem measurePreserving_sqrt_det_gram_smul_prod (v : κ → ι → ℝ) (f : F →ₗᵢ[ℝ] EuclideanSpace ℝ ι)
    (L : ((κ → ℝ) × F) ≃ₗ[ℝ] (ι → ℝ)) (hL : ∀ p, L p = ∑ i, p.1 i • v i + (f p.2).ofLp)
    (hvf : ∀ i y, v i ⬝ᵥ (f y).ofLp = 0) :
    MeasurePreserving L
      (ENNReal.ofReal √(Matrix.of fun i j ↦ v i ⬝ᵥ v j).det • volume.prod volume) volume := by
  have hmeas := L.toLinearMap.continuous_of_finiteDimensional.measurable
  refine ⟨hmeas, ?_⟩
  rw [Measure.map_smul, ← volume_eq_sqrt_det_gram_smul_map v f L hL hvf]
  all_goals exact hmeas.aemeasurable

end MeasureTheory
