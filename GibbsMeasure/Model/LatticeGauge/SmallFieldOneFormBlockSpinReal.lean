/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.SmallFieldOneFormBlockSpinTower
public import GibbsMeasure.Mathlib.Analysis.Matrix.PenaltySchurReal

/-!
# The block-spin chain of the `1`-forms is real at every background

The fields of T. Bałaban, CMP 99 (1985), 389, and CMP 102 (1985), 255, are real (Lie-algebra
valued). On the carrier the colour of a link is the adjoint representation in the coordinates
of a basis orthonormal for `τ` (`selfAdjoint.adjointColour`), whose entries are real
(`selfAdjoint.adjointColour_apply_single`), and the averages of the tower are real. Every
operator of the chain is then fixed by the entrywise conjugation, at every background whose link
matrices have real entries and for real averages `Q′`, `Q`: the covariant differences
(`map_starRingEnd_covariantDiffMatrix`), the transported shifts and the curl
(`Multiscale.map_starRingEnd_covariantCurlMatrix`), `Dᴴ D + Q′ᴴ W Q′` and its Dirichlet
restriction, `Q′ G′² Q′*`, the Landau projection and the operator `T_U` of the `1`-forms
(`Multiscale.map_starRingEnd_multiscaleOneFormOperator`). The forms at `U = 1` are
`Multiscale.map_starRingEnd_multiscaleOneFormOperator_one` and the lemmas before it
(`GibbsMeasure.Model.LatticeGauge.LargeField.FlatVariationalReal`).

* `penaltySchurIter_blockSumStepMatrix_eq_map_ofRealHom`: **the soft block-spin chain is real**:
  at every background `U`, for real averages `Q′`, `Q`, every coupling `a`, all penalties `β` and
  every depth `s`, `D_s = penaltySchurIter T_U (q_t) β s` is the complexification of the chain
  `penaltySchurIter (Re T_U) (q_t) β s` of the real operator `Re T_U` along the real steps
  `q_t = blockSumStepMatrix b U t`;
* `map_re_penaltySchurIter_blockSumStepMatrix`: at the averages of the tower (the matrices of
  `towerGaugeAverage` and `towerBlockSumAverage` at the carrier's `contourFamily`) the real form
  `Re D_s` read by `SmallFieldOneFormBlockSpinDelta` is that real chain and `D_s` is its
  complexification. So the δ-precision `Δ_{s+1} = M(Re D_s, q_s)` of that file is the marginal
  precision of the soft operator itself, at every background.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge

/-- **The covariant difference at a real background is real**: if every link matrix of `U` has
real entries, the matrix of `(D v) (x, μ) = U(x, μ) v (x + e μ) - v x` is fixed by the entrywise
conjugation. -/
theorem map_starRingEnd_covariantDiffMatrix {ι κ X : Type*} [Fintype κ] [DecidableEq κ] [Add X]
    [DecidableEq X] (e : ι → X) (S : X → ι → Prop)
    [∀ x μ, Decidable (S x μ)]
    {U : LatticeLink X ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    (hU : ∀ l i j, starRingEnd ℂ (((U l : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
        (EuclideanSpace.single j 1)) i) =
      ((U l : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (EuclideanSpace.single j 1)) i) :
    (covariantDiffMatrix e S U).map (starRingEnd ℂ) = covariantDiffMatrix e S U := by
  ext b y
  rw [Matrix.map_apply]
  simp only [covariantDiffMatrix, Matrix.of_apply]
  split_ifs <;> simp only [map_sub, hU, map_one, map_zero]

namespace Multiscale

/-- **The transported shift at a real background is real.** -/
theorem map_starRingEnd_transportShift {ι κ X : Type*} [AddCommGroup X] [DecidableEq X]
    [Fintype κ] [DecidableEq κ] (e : ι → X)
    {U : LatticeLink X ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    (hU : ∀ l i j, starRingEnd ℂ (((U l : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
        (EuclideanSpace.single j 1)) i) =
      ((U l : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (EuclideanSpace.single j 1)) i)
    (ν : ι) : (transportShift e U ν).map (starRingEnd ℂ) = transportShift e U ν := by
  ext r s
  rw [Matrix.map_apply]
  simp only [transportShift, Matrix.of_apply]
  split_ifs <;> simp only [hU, map_zero]

/-- **The covariant curl at a real background is real.** -/
theorem map_starRingEnd_covariantCurlMatrix {ι κ X : Type*} [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [AddCommGroup X] [DecidableEq X] (e : ι → X)
    {U : LatticeLink X ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    (hU : ∀ l i j, starRingEnd ℂ (((U l : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
        (EuclideanSpace.single j 1)) i) =
      ((U l : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (EuclideanSpace.single j 1)) i) :
    (covariantCurlMatrix e U).map (starRingEnd ℂ) = covariantCurlMatrix e U := by
  have hS : ∀ ν p q, starRingEnd ℂ (covariantStep e U ν p q) = covariantStep e U ν p q :=
    fun ν p q ↦ by
      have h := congrFun (congrFun (map_starRingEnd_transportShift e hU ν) p) q
      rw [Matrix.map_apply] at h
      simp only [covariantStep, Matrix.sub_apply, map_sub, h, Matrix.one_apply]
      split_ifs <;> simp only [map_one, map_zero]
  ext r b
  rw [Matrix.map_apply]
  simp only [covariantCurlMatrix, Matrix.of_apply]
  split_ifs <;> simp only [map_sub, hS, map_zero]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

omit [NeZero n] in
/-- **The covariant differences of the torus at a real background are real.** -/
theorem map_starRingEnd_torusDiffMatrix
    {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    (hU : ∀ l i j, starRingEnd ℂ (((U l : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
        (EuclideanSpace.single j 1)) i) =
      ((U l : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (EuclideanSpace.single j 1)) i) :
    (torusDiffMatrix U).map (starRingEnd ℂ) = torusDiffMatrix U :=
  map_starRingEnd_covariantDiffMatrix _ _ hU

/-- **The multiscale operator `Dᴴ D + Q′ᴴ W Q′` at a real background is real** for a real
`Q′`. -/
theorem map_starRingEnd_multiscaleOperatorW
    {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    (hU : ∀ l i j, starRingEnd ℂ (((U l : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
        (EuclideanSpace.single j 1)) i) =
      ((U l : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (EuclideanSpace.single j 1)) i)
    {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} (hQ : Q.map (starRingEnd ℂ) = Q)
    (W : (ι → ZMod n) → ℝ) :
    (multiscaleOperatorW U Q W).map (starRingEnd ℂ) = multiscaleOperatorW U Q W := by
  simp only [multiscaleOperatorW, Matrix.map_add _ (map_add _), Matrix.map_mul,
    conjTranspose_map (starRingEnd ℂ) fun _ ↦ rfl, map_starRingEnd_torusDiffMatrix hU, hQ,
    diagonal_map (map_zero _), Complex.conj_ofReal]

/-- **The Dirichlet multiscale operator `G′⁻¹` at a real background is real.** -/
theorem map_starRingEnd_multiscaleOperatorOn (S : Finset (ι → ZMod n))
    {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    (hU : ∀ l i j, starRingEnd ℂ (((U l : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
        (EuclideanSpace.single j 1)) i) =
      ((U l : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (EuclideanSpace.single j 1)) i)
    {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} (hQ : Q.map (starRingEnd ℂ) = Q)
    (a : ℝ) :
    (multiscaleOperatorOn S L k Ω U Q a).map (starRingEnd ℂ) =
      multiscaleOperatorOn S L k Ω U Q a := by
  rw [multiscaleOperatorOn, ← submatrix_map, multiscaleOperator,
    map_starRingEnd_multiscaleOperatorW hU hQ]

/-- **The coarse operator `Q′ G′² Q′*` at a real background is real.** -/
theorem map_starRingEnd_cornerGreenSq (S : Finset (ι → ZMod n))
    {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    (hU : ∀ l i j, starRingEnd ℂ (((U l : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
        (EuclideanSpace.single j 1)) i) =
      ((U l : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (EuclideanSpace.single j 1)) i)
    {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} (hQ : Q.map (starRingEnd ℂ) = Q)
    (a : ℝ) :
    (cornerGreenSq S L k Ω U Q a).map (starRingEnd ℂ) = cornerGreenSq S L k Ω U Q a := by
  have hA : (averageOn S L k Ω Q).map (starRingEnd ℂ) = averageOn S L k Ω Q := by
    rw [averageOn, ← submatrix_map, hQ]
  simp only [cornerGreenSq, Matrix.map_mul, conjTranspose_map (starRingEnd ℂ) fun _ ↦ rfl, hA,
    Matrix.map_nonsing_inv (starRingEnd ℂ), map_starRingEnd_multiscaleOperatorOn S hU hQ]

/-- **The Landau projection at a real background is real.** -/
theorem map_starRingEnd_multiscaleLandauProjection (S : Finset (ι → ZMod n))
    {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    (hU : ∀ l i j, starRingEnd ℂ (((U l : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
        (EuclideanSpace.single j 1)) i) =
      ((U l : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (EuclideanSpace.single j 1)) i)
    {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} (hQ : Q.map (starRingEnd ℂ) = Q)
    (a : ℝ) :
    (multiscaleLandauProjection S L k Ω U Q a).map (starRingEnd ℂ) =
      multiscaleLandauProjection S L k Ω U Q a := by
  have hA : (averageOn S L k Ω Q).map (starRingEnd ℂ) = averageOn S L k Ω Q := by
    rw [averageOn, ← submatrix_map, hQ]
  simp only [multiscaleLandauProjection, Matrix.map_sub _ (map_sub _),
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_mul,
    conjTranspose_map (starRingEnd ℂ) fun _ ↦ rfl, hA, Matrix.map_nonsing_inv (starRingEnd ℂ),
    map_starRingEnd_multiscaleOperatorOn S hU hQ, map_starRingEnd_cornerGreenSq S hU hQ]

/-- **The operator `T_U` of the `1`-forms at a real background is real** for real averages
`Q′`, `Q`: every link matrix of `U` with real entries makes
`S (½ Cᴴ C + D R Dᴴ + Qᴴ W Q) S` fixed by the entrywise conjugation. -/
theorem map_starRingEnd_multiscaleOneFormOperator (S : Finset (ι → ZMod n))
    {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    (hU : ∀ l i j, starRingEnd ℂ (((U l : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
        (EuclideanSpace.single j 1)) i) =
      ((U l : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (EuclideanSpace.single j 1)) i)
    {Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} (hQ' : Q'.map (starRingEnd ℂ) = Q')
    {Q : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ}
    (hQ : Q.map (starRingEnd ℂ) = Q) (a : ℝ) :
    (multiscaleOneFormOperator S L k Ω U Q' Q a).map (starRingEnd ℂ) =
      multiscaleOneFormOperator S L k Ω U Q' Q a := by
  have hs : ∀ z : ℂ, starRingEnd ℂ (((1 / 2 : ℝ) : ℂ) • z) =
      ((1 / 2 : ℝ) : ℂ) • starRingEnd ℂ z := fun z ↦ by
    rw [smul_eq_mul, smul_eq_mul, map_mul, Complex.conj_ofReal]
  simp only [multiscaleOneFormOperator, ← submatrix_map, Matrix.map_add _ (map_add _),
    Matrix.map_smul _ _ hs, Matrix.map_mul, conjTranspose_map (starRingEnd ℂ) fun _ ↦ rfl,
    map_starRingEnd_covariantCurlMatrix _ hU, map_starRingEnd_torusDiffMatrix hU,
    map_starRingEnd_multiscaleLandauProjection S hU hQ', hQ, diagonal_map (map_zero _),
    Complex.conj_ofReal]

end Multiscale

section Tower

open Multiscale

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [Fintype κ]
  [DecidableEq κ] [Nonempty ι] {L : ℕ} [NeZero L]

omit [Nonempty ι] in
/-- **The soft block-spin chain of the `1`-forms is real at every background**: for a basis `b`
orthonormal for a cyclic `τ`, every background `U` of the tower, every level `i`, real averages
`Q′`, `Q`, every coupling `a`, all penalties `β` and every depth `s`, the iterated penalty Schur
complement `D_s` of `T_U` along the steps `q_t = blockSumStepMatrix b U t` is the
complexification of the iterated complement of the real operator `Re T_U` along the same real
steps. -/
theorem penaltySchurIter_blockSumStepMatrix_eq_map_ofRealHom {τ : A →L[ℝ] ℝ}
    (hτ : ∀ x y, τ (x * y) = τ (y * x)) {b : Module.Basis κ ℝ (selfAdjoint A)}
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) {N K : ℕ} [NeZero N]
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (i : ℕ)
    {Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ}
    {Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L (K - i)
      (fun _ ↦ univ) × κ) (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ}
    (hQ' : Q'.map (starRingEnd ℂ) = Q') (hQ : Q.map (starRingEnd ℂ) = Q) (a : ℝ)
    (β : ℕ → ℝ) (s : ℕ) :
    Matrix.penaltySchurIter (X := fun t ↦ levelCoordIndex ι κ L N (K - t))
        ((multiscaleOneFormOperator univ L (K - i) (fun _ ↦ univ)
          (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) Q' Q a).submatrix
            (levelCoordEquivBondOn ι κ L N K) (levelCoordEquivBondOn ι κ L N K))
        (fun t ↦ (blockSumStepMatrix b U t).map Complex.ofRealHom) β s =
      (Matrix.penaltySchurIter (X := fun t ↦ levelCoordIndex ι κ L N (K - t))
        (((multiscaleOneFormOperator univ L (K - i) (fun _ ↦ univ)
          (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) Q' Q a).submatrix
            (levelCoordEquivBondOn ι κ L N K) (levelCoordEquivBondOn ι κ L N K)).map Complex.re)
        (fun t ↦ blockSumStepMatrix b U t) β s).map Complex.ofRealHom := by
  refine Matrix.penaltySchurIter_eq_map_ofRealHom_of_map_starRingEnd
    (X := fun t ↦ levelCoordIndex ι κ L N (K - t)) ?_ (fun t ↦ blockSumStepMatrix b U t) β s
  have hT := Multiscale.map_starRingEnd_multiscaleOneFormOperator
    (U := fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) univ
    (fun l i j ↦ by simp only [selfAdjoint.adjointColour_apply_single, Complex.conj_ofReal])
    hQ' hQ a
  rw [← submatrix_map, hT]

omit [Nonempty ι] in
/-- **The real form of the soft block-spin chain at the averages of the tower is the real
chain**: under the hypotheses of `penaltySchurIter_blockSumStepMatrix_eq_map_ofRealHom`, with
`Q′` and `Q` the matrices of `towerGaugeAverage` and `towerBlockSumAverage` at the carrier's
`contourFamily` (as in `SmallFieldOneFormBlockSpinDelta`), `Re D_s` is the iterated penalty
Schur complement of `Re T_U` along the real steps and `D_s` is its complexification. -/
theorem map_re_penaltySchurIter_blockSumStepMatrix {τ : A →L[ℝ] ℝ}
    (hτ : ∀ x y, τ (x * y) = τ (y * x)) {b : Module.Basis κ ℝ (selfAdjoint A)}
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) {N K : ℕ} [NeZero N]
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (i : ℕ)
    {Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ}
    {Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L (K - i)
      (fun _ ↦ univ) × κ) (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ}
    (hQ' : Q' = Matrix.of (fun r p ↦ if Multiscale.blockCorner L (K - i) r.1 = r.1 then
        ((LinearMap.toMatrix (levelSiteBasis b K) (levelSiteBasis b i)
          (towerGaugeAverage contourFamily U i) (towerIndex L N K i r.1, r.2) p : ℝ) : ℂ)
        else 0))
    (hQ : Q = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (K - i)) ^ Fintype.card ι *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b i)
          (towerBlockSumAverage contourFamily U i)
            (⟨towerIndex L N K i r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) : ℝ) : ℂ)))
    (a : ℝ) (β : ℕ → ℝ) (s : ℕ) :
    (Matrix.penaltySchurIter (X := fun t ↦ levelCoordIndex ι κ L N (K - t))
        ((multiscaleOneFormOperator univ L (K - i) (fun _ ↦ univ)
          (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) Q' Q a).submatrix
            (levelCoordEquivBondOn ι κ L N K) (levelCoordEquivBondOn ι κ L N K))
        (fun t ↦ (blockSumStepMatrix b U t).map Complex.ofRealHom) β s).map Complex.re =
      Matrix.penaltySchurIter (X := fun t ↦ levelCoordIndex ι κ L N (K - t))
        (((multiscaleOneFormOperator univ L (K - i) (fun _ ↦ univ)
          (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) Q' Q a).submatrix
            (levelCoordEquivBondOn ι κ L N K) (levelCoordEquivBondOn ι κ L N K)).map Complex.re)
        (fun t ↦ blockSumStepMatrix b U t) β s ∧
    Matrix.penaltySchurIter (X := fun t ↦ levelCoordIndex ι κ L N (K - t))
        ((multiscaleOneFormOperator univ L (K - i) (fun _ ↦ univ)
          (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) Q' Q a).submatrix
            (levelCoordEquivBondOn ι κ L N K) (levelCoordEquivBondOn ι κ L N K))
        (fun t ↦ (blockSumStepMatrix b U t).map Complex.ofRealHom) β s =
      (Matrix.penaltySchurIter (X := fun t ↦ levelCoordIndex ι κ L N (K - t))
        (((multiscaleOneFormOperator univ L (K - i) (fun _ ↦ univ)
          (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) Q' Q a).submatrix
            (levelCoordEquivBondOn ι κ L N K) (levelCoordEquivBondOn ι κ L N K)).map Complex.re)
        (fun t ↦ blockSumStepMatrix b U t) β s).map Complex.ofRealHom := by
  have hQ'c : Q'.map (starRingEnd ℂ) = Q' := by
    subst hQ'
    ext r p
    simp only [Matrix.map_apply, Matrix.of_apply]
    split_ifs <;> simp
  have hQc : Q.map (starRingEnd ℂ) = Q := by
    subst hQ
    ext r p
    simp only [Matrix.map_apply, Matrix.of_apply, Complex.conj_ofReal]
  have h := penaltySchurIter_blockSumStepMatrix_eq_map_ofRealHom hτ hb U i hQ'c hQc a β s
  refine ⟨?_, h⟩
  rw [h]
  ext x y
  simp

end Tower

end LatticeGauge

/-- info:
'LatticeGauge.map_starRingEnd_covariantDiffMatrix' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.map_starRingEnd_covariantDiffMatrix

/-- info:
'LatticeGauge.Multiscale.map_starRingEnd_transportShift' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.map_starRingEnd_transportShift

/-- info:
'LatticeGauge.Multiscale.map_starRingEnd_covariantCurlMatrix' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.map_starRingEnd_covariantCurlMatrix

/-- info:
'LatticeGauge.Multiscale.map_starRingEnd_torusDiffMatrix' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.map_starRingEnd_torusDiffMatrix

/-- info:
'LatticeGauge.Multiscale.map_starRingEnd_multiscaleOperatorW' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.map_starRingEnd_multiscaleOperatorW

/-- info:
'LatticeGauge.Multiscale.map_starRingEnd_multiscaleOperatorOn' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.map_starRingEnd_multiscaleOperatorOn

/-- info:
'LatticeGauge.Multiscale.map_starRingEnd_cornerGreenSq' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.map_starRingEnd_cornerGreenSq

/-- info:
'LatticeGauge.Multiscale.map_starRingEnd_multiscaleLandauProjection' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.map_starRingEnd_multiscaleLandauProjection

/-- info:
'LatticeGauge.Multiscale.map_starRingEnd_multiscaleOneFormOperator' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.map_starRingEnd_multiscaleOneFormOperator

/-- info:
'LatticeGauge.penaltySchurIter_blockSumStepMatrix_eq_map_ofRealHom' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.penaltySchurIter_blockSumStepMatrix_eq_map_ofRealHom

/-- info:
'LatticeGauge.map_re_penaltySchurIter_blockSumStepMatrix' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.map_re_penaltySchurIter_blockSumStepMatrix
