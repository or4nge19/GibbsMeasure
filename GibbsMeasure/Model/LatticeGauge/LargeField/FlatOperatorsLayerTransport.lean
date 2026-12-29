/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.RetainedConstraintScale
public import GibbsMeasure.Model.LatticeGauge.LargeField.CubeTowerOuterRetained

/-!
# The flat operators of two domain sequences with the same layers

At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
T. Bałaban, CMP 102 (1985) 277 (CMP 102b), the extract `balaban1985-3/sections` (not a scan), and
CMP 99 (1985) 75 (CMP 99a), §F, the extract `10.1007@BF01466594/sections` (not a scan). The flat
`H` of the retained rows (`towerFlatVariationalH`, CMP 102b C.md:7–11 at `U = 1`) and every
operator it is built from read the domains only through their layers (`Multiscale.layer`). For
two sequences `Ω`, `Ω′` with the same layers this file transports them; the dependent index types
(the bonds of the levels, the cell corners) are identified by `Equiv.subtypeEquivRight`.

* `Multiscale.layerCorner_eq_of_layer`, `Multiscale.layerScale_eq_of_layer`,
  `Multiscale.isLevelBond_iff_of_layer`: the cell corners, the scales, the bonds of the levels;
* `Multiscale.layerCellSumMatrix_eq_of_layer`, `Multiscale.multiscaleOperatorOn_eq_of_layer`,
  `Multiscale.multiscaleLandauProjection_eq_of_layer`: the cell sums, the operator of the fields
  and its Landau projection;
* `Multiscale.levelLineSumMatrix_eq_submatrix_of_layer` (reindexed),
  `Multiscale.multiscaleOneFormOperator_eq_of_layer`: the line sums and the operator of 1-forms;
* `Matrix.constrainedMinimizer_submatrix_equiv`,
  `Multiscale.flatVariationalH_eq_submatrix_of_layer`, `Multiscale.flatVariationalH_apply_of_layer`:
  the flat variational `H` as a matrix, reindexed;
* `layerCurlScaling_eq_of_layer`, `towerFlatVariationalH_toFun_eq_of_layer`: the layered norm, and
  the flat `H` of the retained rows on data extended by `0` to the rows of `Ω′`.

**The data of CMP 102b (148) at the tower with the larger cube.**
* `levelSites_subset_ite_zero_univ`, `levelInnerSites_ite_zero_univ`,
  `retainedBonds_subset_ite_zero_univ`: the rows of a domain sequence are rows of the torus-rooted
  tower (`Ω₀` replaced by the torus, the set-up of CMP 99a F.md:53, (1.131), "`Λ′₀ = T ∖ □₁`");
* `towerFlatVariationalH_eq_ite_zero_univ`: the flat `H` of a domain sequence on its data is that
  of the torus-rooted tower on the data extended by `0`, with the same layered norm;
* `exists_towerFlatVariationalH_eq_ite_zero_univ_inter_cubeTowerOuter`: the same at the tower
  `Ω′_n = Ω_n ∩ □′_n`, `□′₀ = □̃`, whose finest rows are the bonds of (148)'s `Λ′₀`
  (`mem_retainedBonds_last_inter_cubeTowerOuter_iff`). A READING, quoted in that statement.

WEAKER THAN THE PRINT, said first: the torus-rooted `H` is the source's by the docstring claim of
`towerFlatVariationalH` ("For `Ω₀` the torus this is the source's `H`"), which is not re-proved
here; the reading of F.md:65 is a reading.
-/

@[expose] public section

open Finset Matrix

namespace Matrix

/-- **A congruence is invariant under a reindexing of its middle index**:
`(X.submatrix e id)ᴴ (C.submatrix e e) (X.submatrix e id) = Xᴴ C X` for an equivalence `e`. At the
flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed. -/
theorem conjTranspose_submatrix_mul_submatrix_mul_submatrix_equiv {m m' p R : Type*} [Fintype m]
    [Fintype m'] [Semiring R] [Star R] (e : m ≃ m') (X : Matrix m' p R) (C : Matrix m' m' R) :
    (X.submatrix e id)ᴴ * C.submatrix e e * X.submatrix e id = Xᴴ * C * X := by
  rw [conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, submatrix_id_id]

/-- **The constrained minimiser of reindexed constraints is the reindexed minimiser**:
`H(G, Q.submatrix e id) = H(G, Q).submatrix id e`, `H = G Qᴴ (Q G Qᴴ)⁻¹`, for an equivalence `e`
of the constraint indices. At the flat background (U₀ = 1), the §F use of CMP 102b; the
regular-background form is owed. -/
theorem constrainedMinimizer_submatrix_equiv {m κ κ' R : Type*} [Fintype m] [Fintype κ]
    [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] [CommRing R] [StarRing R] (G : Matrix m m R)
    (Q : Matrix κ' m R) (e : κ ≃ κ') :
    constrainedMinimizer G (Q.submatrix e id) = (constrainedMinimizer G Q).submatrix id e := by
  have h1 : Q.submatrix e id * G * (Q.submatrix e id)ᴴ = (Q * G * Qᴴ).submatrix e e := by
    rw [conjTranspose_submatrix]
    ext i j
    rfl
  have h2 : G * (Q.submatrix e id)ᴴ = (G * Qᴴ).submatrix id e := by
    rw [conjTranspose_submatrix]
    ext i j
    rfl
  unfold constrainedMinimizer
  rw [h1, h2, inv_submatrix_equiv, submatrix_mul_equiv]

end Matrix

namespace LatticeGauge.Multiscale

/-! ### The layer-level objects -/

/-- **The cell corners read the domains only through the layers.** At the flat background
(U₀ = 1), the §F use of CMP 102b; the regular-background form is owed. -/
theorem layerCorner_eq_of_layer {ι : Type*} [Fintype ι] {n : ℕ} [NeZero n]
    {k : ℕ} {Ω Ω' : ℕ → Finset (ι → ZMod n)} (hl : ∀ x, layer k Ω x = layer k Ω' x) (L : ℕ) :
    layerCorner L k Ω = layerCorner L k Ω' := by
  funext x
  simp only [layerCorner, hl]

/-- **The scales read the domains only through the layers.** At the flat background (U₀ = 1), the
§F use of CMP 102b; the regular-background form is owed. -/
theorem layerScale_eq_of_layer {ι : Type*} [Fintype ι] {n : ℕ} [NeZero n]
    {k : ℕ} {Ω Ω' : ℕ → Finset (ι → ZMod n)} (hl : ∀ x, layer k Ω x = layer k Ω' x) (L : ℕ) :
    layerScale L k Ω = layerScale L k Ω' := by
  funext x
  simp only [layerScale, hl]

/-- **The bonds of the levels read the domains only through the layers** (CMP 99 (1985), 389,
(3.16)). At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is
owed. -/
theorem isLevelBond_iff_of_layer {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n]
    {k : ℕ} {Ω Ω' : ℕ → Finset (ι → ZMod n)} (hl : ∀ x, layer k Ω x = layer k Ω' x)
    (S : Finset (ι → ZMod n)) (L j : ℕ) (y : ι → ZMod n) (μ : ι) :
    IsLevelBond S L k Ω j y μ ↔ IsLevelBond S L k Ω' j y μ := by
  unfold IsLevelBond
  simp only [hl]

/-- **The covariant cell sums read the domains only through the layers.** At the flat background
(U₀ = 1), the §F use of CMP 102b; the regular-background form is owed. -/
theorem layerCellSumMatrix_eq_of_layer {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    [NeZero n] {k : ℕ} {Ω Ω' : ℕ → Finset (ι → ZMod n)} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hl : ∀ x, layer k Ω x = layer k Ω' x) (o : List ι) (L : ℕ)
    (U : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
    layerCellSumMatrix o L k Ω U = layerCellSumMatrix o L k Ω' U := by
  unfold layerCellSumMatrix layerTransport
  rw [layerCorner_eq_of_layer hl L]

/-- **The multiscale operator with Dirichlet conditions reads the domains only through the
layers** (its cell weights, `cellWeight`). At the flat background (U₀ = 1), the §F use of
CMP 102b; the regular-background form is owed. -/
theorem multiscaleOperatorOn_eq_of_layer {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    [NeZero n] {k : ℕ} {Ω Ω' : ℕ → Finset (ι → ZMod n)} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hl : ∀ x, layer k Ω x = layer k Ω' x) (S : Finset (ι → ZMod n)) (L : ℕ)
    (U : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (a : ℝ) :
    multiscaleOperatorOn S L k Ω U Q a = multiscaleOperatorOn S L k Ω' U Q a := by
  have hw : cellWeight L k Ω a = cellWeight L k Ω' a := by
    funext c
    simp only [cellWeight, layerScale_eq_of_layer hl L]
  simp only [multiscaleOperatorOn, multiscaleOperator, hw]

/-- **The Landau projection reads the domains only through the layers** (CMP 99 (1985), 389,
(3.25)): its coarse index set (`CornerIndex`) is identified by `Equiv.subtypeEquivRight` of the
equality of the cell corners, and `Q′ G′² Q′*` is invariant under the reindexing. At the flat
background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed. -/
theorem multiscaleLandauProjection_eq_of_layer {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    [NeZero n] {k : ℕ} {Ω Ω' : ℕ → Finset (ι → ZMod n)} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hl : ∀ x, layer k Ω x = layer k Ω' x) (S : Finset (ι → ZMod n)) (L : ℕ)
    (U : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (a : ℝ) :
    multiscaleLandauProjection S L k Ω U Q a = multiscaleLandauProjection S L k Ω' U Q a := by
  have hc := layerCorner_eq_of_layer hl L
  obtain ⟨τ, hτ⟩ : ∃ τ : CornerIndex L k Ω S κ ≃ CornerIndex L k Ω' S κ, ∀ b, (τ b).1 = b.1 :=
    ⟨Equiv.subtypeEquivRight fun b ↦ by rw [hc], fun _ ↦ rfl⟩
  have hG := multiscaleOperatorOn_eq_of_layer hl S L U Q a
  have hA : averageOn S L k Ω Q = (averageOn S L k Ω' Q).submatrix τ id := by
    ext b x
    simp only [averageOn, submatrix_apply, id_eq, hτ]
  have hC : cornerGreenSq S L k Ω U Q a = (cornerGreenSq S L k Ω' U Q a).submatrix τ τ := by
    unfold cornerGreenSq
    rw [hA, hG]
    ext b b'
    rfl
  have key : ∀ (G : Matrix {x : (ι → ZMod n) × κ // x.1 ∈ S} {x : (ι → ZMod n) × κ // x.1 ∈ S} ℂ)
      (X : Matrix (CornerIndex L k Ω' S κ) {x : (ι → ZMod n) × κ // x.1 ∈ S} ℂ)
      (C : Matrix (CornerIndex L k Ω' S κ) (CornerIndex L k Ω' S κ) ℂ),
      G * (X.submatrix τ id)ᴴ * (C.submatrix τ τ)⁻¹ * (X.submatrix τ id * G) =
        G * Xᴴ * C⁻¹ * (X * G) := by
    intro G X C
    rw [inv_submatrix_equiv]
    calc G * (X.submatrix τ id)ᴴ * C⁻¹.submatrix τ τ * (X.submatrix τ id * G)
        = G * ((X.submatrix τ id)ᴴ * C⁻¹.submatrix τ τ * X.submatrix τ id) * G := by
          simp only [Matrix.mul_assoc]
      _ = G * (Xᴴ * C⁻¹ * X) * G := by
          rw [conjTranspose_submatrix_mul_submatrix_mul_submatrix_equiv]
      _ = G * Xᴴ * C⁻¹ * (X * G) := by simp only [Matrix.mul_assoc]
  unfold multiscaleLandauProjection
  rw [hA, hC, hG, key]

/-- **The line sums of the bonds of the levels, reindexed**: with
`e = Equiv.subtypeEquivRight (isLevelBond_iff_of_layer hl …)` between the bonds of the levels of
`Ω` and of `Ω′`, the line-sum matrix of `Ω` is that of `Ω′` with its rows reindexed by `e × 1`. At
the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed. -/
theorem levelLineSumMatrix_eq_submatrix_of_layer {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    [NeZero n] {k : ℕ} {Ω Ω' : ℕ → Finset (ι → ZMod n)} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hl : ∀ x, layer k Ω x = layer k Ω' x) (S : Finset (ι → ZMod n)) (o : List ι) (L : ℕ)
    (U : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
    levelLineSumMatrix S o L k Ω U = (levelLineSumMatrix S o L k Ω' U).submatrix
      (Equiv.prodCongr (Equiv.subtypeEquivRight fun r : (Fin (k + 1) × (ι → ZMod n)) × ι ↦
        isLevelBond_iff_of_layer hl S L r.1.1 r.1.2 r.2) (Equiv.refl κ)) id := by
  ext b v
  rfl

/-- **The operator of the `1`-forms reads the domains only through the layers** (CMP 99 (1985),
389, (3.26)–(3.27)): at the line sums of each sequence and one averaging `Q′` of the cells, the
operators of `Ω` and `Ω′` are equal (the averaging energy `Qᴴ W Q` is invariant under the
reindexing of the bonds of the levels, the weight reading only the level). At the flat background
(U₀ = 1), the §F use of CMP 102b; the regular-background form is owed. -/
theorem multiscaleOneFormOperator_eq_of_layer {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    [NeZero n] {k : ℕ} {Ω Ω' : ℕ → Finset (ι → ZMod n)} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hl : ∀ x, layer k Ω x = layer k Ω' x) (S : Finset (ι → ZMod n)) (o : List ι) (L : ℕ)
    (U : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (a : ℝ) :
    multiscaleOneFormOperator S L k Ω U Q' (levelLineSumMatrix S o L k Ω U) a =
      multiscaleOneFormOperator S L k Ω' U Q' (levelLineSumMatrix S o L k Ω' U) a := by
  obtain ⟨σ, hσ, hQ⟩ : ∃ σ : LevelBond S L k Ω × κ ≃ LevelBond S L k Ω' × κ,
      (∀ b, (σ b).1.1 = b.1.1) ∧
        levelLineSumMatrix S o L k Ω U = (levelLineSumMatrix S o L k Ω' U).submatrix σ id :=
    ⟨Equiv.prodCongr (Equiv.subtypeEquivRight fun r : (Fin (k + 1) × (ι → ZMod n)) × ι ↦
      isLevelBond_iff_of_layer hl S L r.1.1 r.1.2 r.2) (Equiv.refl κ), fun _ ↦ rfl,
      levelLineSumMatrix_eq_submatrix_of_layer hl S o L U⟩
  have hD : diagonal (fun b : LevelBond S L k Ω × κ ↦
      ((levelBondWeight (Fintype.card ι) L b.1.1.1.1 a : ℝ) : ℂ)) =
      (diagonal (fun b : LevelBond S L k Ω' × κ ↦
        ((levelBondWeight (Fintype.card ι) L b.1.1.1.1 a : ℝ) : ℂ))).submatrix σ σ := by
    rw [submatrix_diagonal_equiv]
    congr 1
    funext b
    simp only [Function.comp_apply, hσ]
  unfold multiscaleOneFormOperator
  rw [multiscaleLandauProjection_eq_of_layer hl S L U Q' a, hQ, hD,
    conjTranspose_submatrix_mul_submatrix_mul_submatrix_equiv]

/-! ### The flat variational `H` -/

attribute [local instance] instDecidableEqLevelBondRows

/-- **The flat variational `H` reads the domains only through the layers** (CMP 102b C.md:7–11 at
`U = 1`): with `σ = e × 1`, `e = Equiv.subtypeEquivRight (isLevelBond_iff_of_layer hl …)` between
the bonds of the levels of `Ω` and `Ω′`, the matrix of `Ω` is that of `Ω′` with its columns
reindexed by `σ`. At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background
form is owed. -/
theorem flatVariationalH_eq_submatrix_of_layer {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ}
    [NeZero n] {k : ℕ} {Ω Ω' : ℕ → Finset (ι → ZMod n)} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hl : ∀ x, layer k Ω x = layer k Ω' x) (o : List ι) (L : ℕ) :
    ∃ σ : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ≃
        LevelBond (univ : Finset (ι → ZMod n)) L k Ω' × κ,
      (∀ c i, σ (c, i) =
        (⟨c.1, (isLevelBond_iff_of_layer hl univ L c.1.1.1 c.1.1.2 c.1.2).1 c.2⟩, i)) ∧
      flatVariationalH κ o L k Ω = (flatVariationalH κ o L k Ω').submatrix id σ := by
  obtain ⟨σ, hσ, hQ⟩ : ∃ σ : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ≃
        LevelBond (univ : Finset (ι → ZMod n)) L k Ω' × κ,
      (∀ c i, σ (c, i) =
        (⟨c.1, (isLevelBond_iff_of_layer hl univ L c.1.1.1 c.1.1.2 c.1.2).1 c.2⟩, i)) ∧
      levelLineSumMatrix univ o L k Ω (1 : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) =
        (levelLineSumMatrix univ o L k Ω' 1).submatrix σ id :=
    ⟨Equiv.prodCongr (Equiv.subtypeEquivRight fun r : (Fin (k + 1) × (ι → ZMod n)) × ι ↦
      isLevelBond_iff_of_layer hl univ L r.1.1 r.1.2 r.2) (Equiv.refl κ), fun _ _ ↦ rfl,
      levelLineSumMatrix_eq_submatrix_of_layer (κ := κ) hl univ o L 1⟩
  have hT : multiscaleOneFormOperator univ L k Ω (1 : LatticeLink (ι → ZMod n) ι →
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
        (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix univ o L k Ω 1) 1 =
      multiscaleOneFormOperator univ L k Ω' 1 (layerCellSumMatrix o L k Ω' 1)
        (levelLineSumMatrix univ o L k Ω' 1) 1 := by
    rw [layerCellSumMatrix_eq_of_layer (κ := κ) hl o L 1]
    exact multiscaleOneFormOperator_eq_of_layer (κ := κ) hl univ o L 1 _ 1
  refine ⟨σ, hσ, ?_⟩
  unfold flatVariationalH
  rw [hT, hQ]
  exact Matrix.constrainedMinimizer_submatrix_equiv _
    ((levelLineSumMatrix univ o L k Ω' 1).submatrix id Subtype.val) σ

/-- **An entry of the flat variational `H` of `Ω` is the entry of that of `Ω′` at the same bond of
the levels** (`flatVariationalH_eq_submatrix_of_layer`). At the flat background (U₀ = 1), the §F
use of CMP 102b; the regular-background form is owed. -/
theorem flatVariationalH_apply_of_layer {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ}
    [NeZero n] {k : ℕ} {Ω Ω' : ℕ → Finset (ι → ZMod n)} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hl : ∀ x, layer k Ω x = layer k Ω' x) (o : List ι) (L : ℕ)
    (b : BondOn (univ : Finset (ι → ZMod n)) κ) (c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω)
    (i : κ) :
    flatVariationalH κ o L k Ω b (c, i) = flatVariationalH κ o L k Ω' b
      (⟨c.1, (isLevelBond_iff_of_layer hl univ L c.1.1.1 c.1.1.2 c.1.2).1 c.2⟩, i) := by
  obtain ⟨σ, hσ, h⟩ := flatVariationalH_eq_submatrix_of_layer (κ := κ) hl o L
  rw [h, submatrix_apply, id_eq, hσ]

end LatticeGauge.Multiscale

namespace LatticeGauge

/-! ### The flat `H` of the retained rows -/

/-- **The layered scaling reads the domains only through the layers** (`layerCurlScaling`, the
norm of CMP 102b (43), (152) with the curl). At the flat background (U₀ = 1), the §F use of
CMP 102b; the regular-background form is owed. -/
theorem layerCurlScaling_eq_of_layer {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]
    {L : ℕ} [NeZero L] {N K : ℕ} [NeZero N] {Ω Ω' : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hl : ∀ x, Multiscale.layer K Ω x = Multiscale.layer K Ω' x) :
    layerCurlScaling A L K N Ω = layerCurlScaling A L K N Ω' := by
  unfold layerCurlScaling
  congr 1
  funext x
  rw [Multiscale.layerScale_eq_of_layer hl L]

/-- **The flat `H` of the retained rows of two domain sequences with the same layers** (CMP 102b
C.md:7–11 at `U = 1`, F.md:101): if every row of `Ω` is a row of `Ω′` and the datum `w′` of the
rows of `Ω′` is `w` on the rows of `Ω` and `0` on the others, then `H w` and `H w′` are the same
field on the links of the finest torus and have the same layered norm. At the flat background
(U₀ = 1), the §F use of CMP 102b; the regular-background form is owed. -/
theorem towerFlatVariationalH_toFun_eq_of_layer {ι A : Type*} [CStarAlgebra A] [Fintype ι]
    [LinearOrder ι] {L : ℕ} [NeZero L] [FiniteDimensional ℂ A] {N K M M' : ℕ} [NeZero N]
    {ϱ ϱ' : ℝ} {Ω Ω' : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K M ϱ Ω) (hΩ' : IsDomainSequence L N K M' ϱ' Ω')
    (hl : ∀ x, Multiscale.layer K Ω x = Multiscale.layer K Ω' x)
    (hsub : ∀ j, retainedBonds L N K Ω j ⊆ retainedBonds L N K Ω' j) (o : List ι)
    (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A)
    (w' : (j : Fin (K + 1)) → retainedBonds L N K Ω' j → A)
    (hw : ∀ j b (h : b.1 ∈ retainedBonds L N K Ω j), w' j b = w j ⟨b.1, h⟩)
    (hw0 : ∀ j b, b.1 ∉ retainedBonds L N K Ω j → w' j b = 0) :
    (∀ l, ScaledSup.toFun (towerFlatVariationalH A L K N Ω o w) l =
      ScaledSup.toFun (towerFlatVariationalH A L K N Ω' o w') l) ∧
    ‖towerFlatVariationalH A L K N Ω o w‖ = ‖towerFlatVariationalH A L K N Ω' o w'‖ := by
  have h1 : ∀ l, ScaledSup.toFun (towerFlatVariationalH A L K N Ω o w) l =
      ScaledSup.toFun (towerFlatVariationalH A L K N Ω' o w') l := by
    intro l
    rw [towerFlatVariationalH_apply hΩ, towerFlatVariationalH_apply hΩ']
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    refine Fintype.sum_of_injective (fun b ↦ ⟨b.1, hsub j b.2⟩)
      (fun b b' h ↦ Subtype.ext (Subtype.mk.inj h)) _ _ (fun b' hb' ↦ ?_) (fun b ↦ ?_)
    · have hn : b'.1 ∉ retainedBonds L N K Ω j := fun h ↦ hb' ⟨⟨b'.1, h⟩, rfl⟩
      rw [hw0 j b' hn, smul_zero]
    · rw [hw j ⟨b.1, hsub j b.2⟩ b.2, Multiscale.flatVariationalH_apply_of_layer hl]
      rfl
  refine ⟨h1, ?_⟩
  rw [ScaledSup.norm_def, ScaledSup.norm_def,
    show ScaledSup.toFun (towerFlatVariationalH A L K N Ω o w) =
      ScaledSup.toFun (towerFlatVariationalH A L K N Ω' o w') from funext h1,
    layerCurlScaling_eq_of_layer hl]

/-! ### The torus-rooted tower and the tower with the larger cube -/

/-- **The sites of a level of a sequence are sites of that level of the torus-rooted tower**
(`Ω₀` replaced by the torus; the layers are the same, `Multiscale.layer_ite_zero_univ`). At the
flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed. -/
theorem levelSites_subset_ite_zero_univ {ι : Type*} [Fintype ι] [LinearOrder ι] {L N K : ℕ}
    [NeZero L] [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (i : ℕ) :
    levelSites L N K Ω i ⊆ levelSites L N K (fun n ↦ if n = 0 then univ else Ω n) i := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
  refine Finset.mem_image.2 ⟨y, ?_, rfl⟩
  rw [Finset.mem_filter] at hy ⊢
  exact ⟨by simp, by rw [Multiscale.layer_ite_zero_univ]; exact hy.2⟩

/-- **The inner sites of a level are those of the torus-rooted tower**, for a domain sequence: a
site of layer above `K - i` lies in `Ω₀`. At the flat background (U₀ = 1), the §F use of CMP 102b;
the regular-background form is owed. -/
theorem levelInnerSites_ite_zero_univ {ι : Type*} [Fintype ι] [LinearOrder ι] {L N K M : ℕ}
    [NeZero L] [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K M ϱ Ω) (i : ℕ) :
    levelInnerSites L N K (fun n ↦ if n = 0 then univ else Ω n) i =
      levelInnerSites L N K Ω i := by
  unfold levelInnerSites
  congr 1
  ext x
  simp only [Finset.mem_filter, Multiscale.layer_ite_zero_univ, ↓reduceIte, Finset.mem_univ,
    true_and]
  refine ⟨fun h ↦ ⟨?_, h⟩, fun h ↦ h.2⟩
  have hx : x ∈ Ω (Multiscale.layer K Ω x) :=
    Multiscale.mem_of_le_layer (fun j _ hj ↦ hΩ.antitone j hj) (by omega) le_rfl
  exact hΩ.antitone_le (Nat.zero_le _) (Multiscale.layer_le K Ω x) hx

/-- **The rows of a domain sequence are rows of the torus-rooted tower** (CMP 99a §F, the extract,
F.md:53, (1.131): "`Λ′₀ = T ∖ □₁`"): at every level the retained bonds of `Ω` are retained bonds
of `n ↦ if n = 0 then T else Ω n` (equal below the finest level; at the finest level
`Ω₀ ∖ Ω₁ ⊆ T ∖ Ω₁`). At the flat background (U₀ = 1), the §F use of CMP 102b; the
regular-background form is owed. -/
theorem retainedBonds_subset_ite_zero_univ {ι : Type*} [Fintype ι] [LinearOrder ι] {L N K M : ℕ}
    [NeZero L] [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K M ϱ Ω) (j : Fin (K + 1)) :
    retainedBonds L N K Ω j ⊆ retainedBonds L N K (fun n ↦ if n = 0 then univ else Ω n) j := by
  intro b hb
  rw [mem_retainedBonds] at hb ⊢
  rw [levelInnerSites_ite_zero_univ hΩ]
  exact ⟨hb.1.imp (fun h ↦ levelSites_subset_ite_zero_univ Ω _ h)
    (fun h ↦ levelSites_subset_ite_zero_univ Ω _ h), hb.2⟩

/-- **The flat `H` of a domain sequence is the flat `H` of the torus-rooted tower on the data
extended by `0`** (CMP 102b C.md:7–11 at `U = 1`; CMP 99a F.md:53, (1.131)): the two towers have
the same layers (`Multiscale.layer_ite_zero_univ`) and the rows of `Ω` are rows of the
torus-rooted tower (`retainedBonds_subset_ite_zero_univ`); for a datum `w′` of the rows of the
torus-rooted tower equal to `w` on the rows of `Ω` and to `0` on the others, `H w = H w′` on every
link, with the same layered norm. At the flat background (U₀ = 1), the §F use of CMP 102b; the
regular-background form is owed. -/
theorem towerFlatVariationalH_eq_ite_zero_univ {ι A : Type*} [CStarAlgebra A] [Fintype ι]
    [LinearOrder ι] {L : ℕ} [NeZero L] [FiniteDimensional ℂ A] {N K M : ℕ} [NeZero N] {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K M ϱ Ω)
    (o : List ι) (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A)
    (w' : (j : Fin (K + 1)) → retainedBonds L N K (fun n ↦ if n = 0 then univ else Ω n) j → A)
    (hw : ∀ j b (h : b.1 ∈ retainedBonds L N K Ω j), w' j b = w j ⟨b.1, h⟩)
    (hw0 : ∀ j b, b.1 ∉ retainedBonds L N K Ω j → w' j b = 0) :
    (∀ l, ScaledSup.toFun (towerFlatVariationalH A L K N Ω o w) l =
      ScaledSup.toFun (towerFlatVariationalH A L K N (fun n ↦ if n = 0 then univ else Ω n) o w')
        l) ∧
    ‖towerFlatVariationalH A L K N Ω o w‖ =
      ‖towerFlatVariationalH A L K N (fun n ↦ if n = 0 then univ else Ω n) o w'‖ :=
  towerFlatVariationalH_toFun_eq_of_layer hΩ hΩ.ite_zero_univ
    (fun x ↦ (Multiscale.layer_ite_zero_univ K Ω x).symm) (retainedBonds_subset_ite_zero_univ hΩ)
    o w w' hw hw0

/-- **CMP 102b (148) and (153) at the tower with the larger cube, read in the set-up of Sect. F of
CMP 99a** (the extracts, not scans). At the flat background (U₀ = 1), the §F use of CMP 102b; the
regular-background form is owed. A READING, said first, with the lines quoted. CMP 102b F.md:65
reads "where the operator `R` is defined for the sequence `{Ω′_j}`" (`H` is not named there);
F.md:33, (148), reads "`Λ′₀ = □₁^c ∩ □̃`"; F.md:51 reads "where `Ω′_j = □_j`, `j = 0, 1, …, k-1`,
`Ω′_k = □″_k`". CMP 99a F.md:53, (1.131), reads "`Λ′₀ = T ∖ □₁`", and F.md:59 "a configuration
`U₀″` as equal to `U₀′` on `□̃`, and equal to `1` outside `□̃`". This statement reads the operators
for `{Ω′_j}` with `Ω′₀ = □̃` as the flat operators of the torus-rooted tower on data that vanish
off the rows of `Ω′` (the datum `0` outside `□̃`, `U₀″ = 1` there). WEAKER THAN THE PRINT: that
the torus-rooted `H` is the source's is the docstring claim of `towerFlatVariationalH`, not
re-proved here. With `□′₀ = □̃ = c + [-r̃, r̃)^ι`, `r̃ = P L^K + 2 a L^K`, and
`□′_n = c + [-r_n, r_n)^ι`, `r_n = P L^K + a ∑_{n ≤ i ≤ K} L^i`, under the hypotheses of
`IsDomainSequence.inter_cubeTowerOuter`: for every datum `w` on the rows of `Ω′_n = Ω_n ∩ □′_n`
(at the finest level the bonds of (148)'s `Λ′₀` when `K ≥ 2` and `□̃ ⊆ Ω_{K-1}`,
`mem_retainedBonds_last_inter_cubeTowerOuter_iff`), its extension `w′` by `0` to the rows of the
torus-rooted tower gives the same flat `H` on every link, with the same layered norm. -/
theorem exists_towerFlatVariationalH_eq_ite_zero_univ_inter_cubeTowerOuter {ι A : Type*}
    [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L] [FiniteDimensional ℂ A]
    {N K M : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K M ϱ Ω) (hL : 2 ≤ L) {a P : ℕ} (hMN : M ∣ N) (hMA : M ∣ a)
    (hMP : M ∣ P) {c : ι → ZMod (towerSize L N K)} (hc : ∀ ν, M * L ^ K ∣ (c ν).val)
    (h0 : 2 * (P * L ^ K + 2 * a * L ^ K) ≤ towerSize L N K) (o : List ι)
    (Ω' : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (hΩ' : Ω' = fun n ↦ Ω n ∩ torusBox
      (c - fun _ ↦ ((if n = 0 then P * L ^ K + 2 * a * L ^ K else
        P * L ^ K + a * ∑ i ∈ Ico n (K + 1), L ^ i : ℕ) : ZMod (towerSize L N K)))
      (2 * (if n = 0 then P * L ^ K + 2 * a * L ^ K else
        P * L ^ K + a * ∑ i ∈ Ico n (K + 1), L ^ i)))
    (w : (j : Fin (K + 1)) → retainedBonds L N K Ω' j → A) :
    ∃ w' : (j : Fin (K + 1)) → retainedBonds L N K (fun n ↦ if n = 0 then univ else Ω' n) j → A,
      (∀ j b (h : b.1 ∈ retainedBonds L N K Ω' j), w' j b = w j ⟨b.1, h⟩) ∧
      (∀ j b, b.1 ∉ retainedBonds L N K Ω' j → w' j b = 0) ∧
      (∀ l, ScaledSup.toFun (towerFlatVariationalH A L K N Ω' o w) l =
        ScaledSup.toFun (towerFlatVariationalH A L K N
          (fun n ↦ if n = 0 then univ else Ω' n) o w') l) ∧
      ‖towerFlatVariationalH A L K N Ω' o w‖ =
        ‖towerFlatVariationalH A L K N (fun n ↦ if n = 0 then univ else Ω' n) o w'‖ := by
  have hD : IsDomainSequence L N K M (min ϱ a) Ω' := by
    rw [hΩ']
    exact (hΩ.inter_cubeTowerOuter hL hMN hMA hMP hc h0).1
  refine ⟨fun j b ↦ if h : b.1 ∈ retainedBonds L N K Ω' j then w j ⟨b.1, h⟩ else 0,
    fun j b h ↦ dite_eq_left h, fun j b h ↦ dite_eq_right h, ?_⟩
  exact towerFlatVariationalH_eq_ite_zero_univ hD o w _ (fun j b h ↦ dite_eq_left h)
    (fun j b h ↦ dite_eq_right h)

end LatticeGauge
