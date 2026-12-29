/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.RetainedConstraintScale
public import GibbsMeasure.Model.LatticeGauge.MultiscaleColourFree
public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatCurlUnbounded
public import GibbsMeasure.Model.AbelianGauge.Renormalization.OperatorSymmetry

/-!
# The flat variational `H` is real

T. Bałaban, CMP 102 (1985) 277, §C at `U = 1` (C.md:7–11, F.md:101): every operator of the flat
chain — the differences `∇`, the curl, the axial cell sum `Q'`, the line sums `Q`, the Green
operator `G'`, `Q' G'² Q'*`, the Landau projection, the operator `T` of the `1`-forms and
`H = T⁻¹ Q* (Q T⁻¹ Q*)⁻¹` (`Multiscale.flatVariationalH`) — has real entries: the entrywise
conjugate is the matrix itself (the base matrices have entries in `ℤ`, and the entrywise conjugate
commutes with products, sums, real multiples, conjugate transposes and inverses,
`Matrix.map_starRingEnd_nonsing_inv`). So the source `H` on the retained rows
(`towerFlatVariationalH`) commutes with the adjoint of the data: `H (w⋆) = (H w)⋆`, the reality
of the linear part of CMP 102b (157) at `U₀ = 1` needed for the Hermitian clause of Proposition 4
(`δV/δA′` Hermitian at Hermitian `A′`).

## Main statements

* `Multiscale.map_starRingEnd_flatVariationalH`: `H̄ = H` (every colour type `κ`).
* `towerFlatVariationalH_star`: `H (w⋆) = (H w)⋆` on a domain sequence.

The averaging enters only through the flat line sums `levelLineSumMatrix … 1` and the axial cell
sums `layerCellSumMatrix … 1` (entries `0`, `1` and their counts): any averaging whose linear part
at `U = 1` has real entries gives the same statement.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ]

/-- The flat gauge field. -/
local notation "𝟙" => (1 : LatticeLink (ι → ZMod n) ι →
  unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))

attribute [local instance] instDecidableEqLevelBondRows

/-! ### The base matrices at `U = 1` -/

/-- **The flat differences are real.** -/
theorem map_starRingEnd_torusDiffMatrix_one :
    (torusDiffMatrix 𝟙).map (starRingEnd ℂ) = torusDiffMatrix 𝟙 := by
  ext ⟨⟨x, μ⟩, i⟩ ⟨y, j⟩
  rw [Matrix.map_apply, torusDiffMatrix_one_apply]
  split_ifs
  · have h := torusDiffMatrix_one_mulVec_unit (Pi.single (y, ()) (1 : ℂ)) x μ
    rw [Matrix.mulVec_single_one, Matrix.col_apply] at h
    simp only [h, map_sub, Pi.single_apply, apply_ite, map_one, map_zero]
    split_ifs <;> rfl
  · exact map_zero _

/-- **The flat curl is real.** -/
theorem map_starRingEnd_covariantCurlMatrix_one :
    (covariantCurlMatrix (Pi.single · 1) 𝟙).map (starRingEnd ℂ) =
      covariantCurlMatrix (Pi.single · 1) 𝟙 := by
  ext ⟨r, i⟩ ⟨b, j⟩
  have h := apply_eq_of_submatrix_eq_kronecker_one
    (covariantCurlMatrix_one_submatrix_eq_kronecker_one (n := n) (κ := κ)) r i b j
  simp only [Equiv.refl_symm, Equiv.refl_apply, of_apply] at h
  rw [Matrix.map_apply, h]
  split_ifs <;> simp

omit [NeZero n] in
/-- **The flat axial cell sums are real.** -/
theorem map_starRingEnd_layerCellSumMatrix_one (o : List ι) (L k : ℕ)
    (Ω : ℕ → Finset (ι → ZMod n)) :
    (layerCellSumMatrix o L k Ω 𝟙).map (starRingEnd ℂ) = layerCellSumMatrix o L k Ω 𝟙 := by
  ext b y
  rw [Matrix.map_apply, layerCellSumMatrix_one_apply_colour]
  split_ifs <;> simp

/-- **The flat line sums are real.** -/
theorem map_starRingEnd_levelLineSumMatrix_one (S : Finset (ι → ZMod n)) (o : List ι)
    {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} :
    (levelLineSumMatrix S o L k Ω 𝟙).map (starRingEnd ℂ) = levelLineSumMatrix S o L k Ω 𝟙 := by
  ext ⟨r, i⟩ ⟨b, j⟩
  have h := apply_eq_of_submatrix_eq_kronecker_one
    (levelLineSumMatrix_one_submatrix_eq_kronecker_one (n := n) (κ := κ) (L := L) (k := k)
      (Ω := Ω) S o) r i b j
  simp only [Equiv.refl_symm, Equiv.refl_apply, of_apply] at h
  rw [Matrix.map_apply, h]
  split_ifs <;> simp [map_sum]

/-! ### The chain -/

variable {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

omit [NeZero n] in
/-- The conjugate transpose commutes with the entrywise conjugate. -/
theorem map_starRingEnd_conjTranspose {m m' : Type*} (M : Matrix m m' ℂ) :
    Mᴴ.map (starRingEnd ℂ) = (M.map (starRingEnd ℂ))ᴴ :=
  conjTranspose_map _ fun _ ↦ rfl

/-- **The multiscale operator `Dᴴ D + Q′ᴴ W Q′` at `U = 1` is real** for a real `Q′`. -/
theorem map_starRingEnd_multiscaleOperatorW_one
    {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} (hQ : Q.map (starRingEnd ℂ) = Q)
    (W : (ι → ZMod n) → ℝ) :
    (multiscaleOperatorW 𝟙 Q W).map (starRingEnd ℂ) = multiscaleOperatorW 𝟙 Q W := by
  simp only [multiscaleOperatorW, Matrix.map_add _ (map_add _), Matrix.map_mul,
    map_starRingEnd_conjTranspose, map_starRingEnd_torusDiffMatrix_one, hQ,
    diagonal_map (map_zero _), Complex.conj_ofReal]

/-- **The Dirichlet multiscale operator `G′⁻¹` at `U = 1` is real.** -/
theorem map_starRingEnd_multiscaleOperatorOn_one (S : Finset (ι → ZMod n))
    {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} (hQ : Q.map (starRingEnd ℂ) = Q)
    (a : ℝ) :
    (multiscaleOperatorOn S L k Ω 𝟙 Q a).map (starRingEnd ℂ) =
      multiscaleOperatorOn S L k Ω 𝟙 Q a := by
  rw [multiscaleOperatorOn, ← submatrix_map, multiscaleOperator,
    map_starRingEnd_multiscaleOperatorW_one hQ]

/-- **The coarse operator `Q′ G′² Q′*` at `U = 1` is real.** -/
theorem map_starRingEnd_cornerGreenSq_one (S : Finset (ι → ZMod n))
    {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} (hQ : Q.map (starRingEnd ℂ) = Q)
    (a : ℝ) :
    (cornerGreenSq S L k Ω 𝟙 Q a).map (starRingEnd ℂ) = cornerGreenSq S L k Ω 𝟙 Q a := by
  have hA : (averageOn S L k Ω Q).map (starRingEnd ℂ) = averageOn S L k Ω Q := by
    rw [averageOn, ← submatrix_map, hQ]
  simp only [cornerGreenSq, Matrix.map_mul, map_starRingEnd_conjTranspose, hA,
    Matrix.map_starRingEnd_nonsing_inv, map_starRingEnd_multiscaleOperatorOn_one S hQ]

/-- **The Landau projection at `U = 1` is real.** -/
theorem map_starRingEnd_multiscaleLandauProjection_one (S : Finset (ι → ZMod n))
    {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} (hQ : Q.map (starRingEnd ℂ) = Q)
    (a : ℝ) :
    (multiscaleLandauProjection S L k Ω 𝟙 Q a).map (starRingEnd ℂ) =
      multiscaleLandauProjection S L k Ω 𝟙 Q a := by
  have hA : (averageOn S L k Ω Q).map (starRingEnd ℂ) = averageOn S L k Ω Q := by
    rw [averageOn, ← submatrix_map, hQ]
  simp only [multiscaleLandauProjection, Matrix.map_sub _ (map_sub _),
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_mul, map_starRingEnd_conjTranspose, hA,
    Matrix.map_starRingEnd_nonsing_inv, map_starRingEnd_multiscaleOperatorOn_one S hQ,
    map_starRingEnd_cornerGreenSq_one S hQ]

/-- **The operator `T` of the `1`-forms at `U = 1` is real** for real averages `Q′`, `Q`. -/
theorem map_starRingEnd_multiscaleOneFormOperator_one (S : Finset (ι → ZMod n))
    {Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} (hQ' : Q'.map (starRingEnd ℂ) = Q')
    {Q : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ}
    (hQ : Q.map (starRingEnd ℂ) = Q) (a : ℝ) :
    (multiscaleOneFormOperator S L k Ω 𝟙 Q' Q a).map (starRingEnd ℂ) =
      multiscaleOneFormOperator S L k Ω 𝟙 Q' Q a := by
  have hs : ∀ z : ℂ, starRingEnd ℂ (((1 / 2 : ℝ) : ℂ) • z) =
      ((1 / 2 : ℝ) : ℂ) • starRingEnd ℂ z := fun z ↦ by
    rw [smul_eq_mul, smul_eq_mul, map_mul, Complex.conj_ofReal]
  simp only [multiscaleOneFormOperator, ← submatrix_map, Matrix.map_add _ (map_add _),
    Matrix.map_smul _ _ hs, Matrix.map_mul, map_starRingEnd_conjTranspose,
    map_starRingEnd_covariantCurlMatrix_one, map_starRingEnd_torusDiffMatrix_one,
    map_starRingEnd_multiscaleLandauProjection_one S hQ', hQ, diagonal_map (map_zero _),
    Complex.conj_ofReal]

/-- **The flat variational `H` is real** (CMP 102b §C at `U = 1`, C.md:7–11): every entry of
`H = T⁻¹ Q* (Q T⁻¹ Q*)⁻¹` is real, for every colour type, axial order and domain sequence. -/
theorem map_starRingEnd_flatVariationalH (o : List ι) (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) :
    (flatVariationalH κ o L k Ω).map (starRingEnd ℂ) = flatVariationalH κ o L k Ω := by
  have hQ := map_starRingEnd_levelLineSumMatrix_one (κ := κ) (L := L) (k := k) (Ω := Ω) univ o
  have hQs : ((levelLineSumMatrix univ o L k Ω 𝟙).submatrix id
      (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ)).map
        (starRingEnd ℂ) = (levelLineSumMatrix univ o L k Ω 𝟙).submatrix id Subtype.val := by
    rw [← submatrix_map, hQ]
  simp only [flatVariationalH, constrainedMinimizer, Matrix.map_mul, map_starRingEnd_conjTranspose,
    Matrix.map_starRingEnd_nonsing_inv, hQs,
    map_starRingEnd_multiscaleOneFormOperator_one univ (map_starRingEnd_layerCellSumMatrix_one o L k
      Ω) hQ]

end LatticeGauge.Multiscale

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

/-- **The source `H` on the retained rows commutes with the adjoint** (CMP 102b §C at `U = 1`,
C.md:7–11, F.md:101): on a domain sequence, `H (w⋆) = (H w)⋆` for every datum `w` of the retained
rows, since the kernel `m_c^d H(l, c)` of `towerFlatVariationalH` is real
(`Multiscale.map_starRingEnd_flatVariationalH`). -/
theorem towerFlatVariationalH_star [FiniteDimensional ℂ A] {N K Mc : ℕ} [NeZero N] {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K Mc ϱ Ω)
    (o : List ι) (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) :
    ScaledSup.toFun (towerFlatVariationalH A L K N Ω o (star w)) =
      star (ScaledSup.toFun (towerFlatVariationalH A L K N Ω o w)) := by
  have hH (i : Multiscale.BondOn (Finset.univ : Finset (ι → ZMod (towerSize L N K))) Unit)
      (c : Multiscale.LevelBond (Finset.univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × Unit) :
      starRingEnd ℂ (Multiscale.flatVariationalH Unit o L K Ω i c) =
        Multiscale.flatVariationalH Unit o L K Ω i c := by
    have h := congrFun (congrFun (Multiscale.map_starRingEnd_flatVariationalH (κ := Unit) o L K Ω)
      i) c
    rwa [Matrix.map_apply] at h
  funext l
  rw [Pi.star_apply, towerFlatVariationalH_apply hΩ, towerFlatVariationalH_apply hΩ, star_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [star_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Pi.star_apply, Pi.star_apply, star_smul, Complex.star_def, map_mul, hH, map_pow, map_pow,
    map_natCast]

end LatticeGauge
