/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.RetainedConstraintBackground
public import GibbsMeasure.Model.LatticeGauge.LargeField.LayeredChart
public import GibbsMeasure.Mathlib.LinearAlgebra.Complex.SelfAdjointBasis
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.ConstrainedMinimizer

/-!
# The lift of the retained rows at a background into a scaled space

In the complex coordinates of a real basis `b` of `selfAdjoint A`: the matrix `Q̂` of the
block-sum averages on a family `R` of rows (`retainedRowMatrix`) and the operator of a matrix `H₀`
into a scaled space `ScaledSup S` (`retainedLift`). At the backgrounds of `TowerLoopsNear` the
rows have derivative `Matrix.toLin Q̂` at `0`, so `Q̂ H₀ = 1` makes the lift a right inverse of
it, the first clause of CMP 102 (45) (`exists_fderiv_structureNewCoordC_retainedLift`).

## References

* T. Bałaban, Comm. Math. Phys. 99 (1985), 389–434, and 102 (1985), 277–309.
-/

@[expose] public section

open Complex Metric
open scoped Matrix

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]
  {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The decidable equality of the retained rows, named to keep instance terms small. -/
local instance instDecidableEqRetainedRows {N K : ℕ}
    {R : (j : Fin (K + 1)) → Finset (LatticeLink (ι → ZMod (towerSize L N j)) ι)} :
    DecidableEq (Σ j : Fin (K + 1), R j) :=
  inferInstance

/-- **The matrix `Q̂` of the block-sum averages on a family of rows**: the entry `((j, c), a)`,
`(l, a')` is that of `towerBlockSumAverage F U j` in the bases `levelBasis b`, cast to `ℂ`. Its
rows of level `j` are `L^{K-j} Q_{K-j}(U)` of CMP 99 (3.14)–(3.15). -/
noncomputable def retainedRowMatrix (b : Module.Basis κ ℝ (selfAdjoint A))
    (F : (ι → ℤ) → Finset (List (ι × Bool))) {N K : ℕ} [NeZero N]
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (R : (j : Fin (K + 1)) → Finset (LatticeLink (ι → ZMod (towerSize L N j)) ι)) :
    Matrix ((Σ j : Fin (K + 1), R j) × κ) (levelCoordIndex ι κ L N K) ℂ :=
  fun q c ↦ (LinearMap.toMatrix (levelBasis b K) (levelBasis b q.1.1)
    (towerBlockSumAverage F U q.1.1) (q.1.2.1, q.2) c : ℂ)

theorem retainedRowMatrix_apply (b : Module.Basis κ ℝ (selfAdjoint A))
    (F : (ι → ℤ) → Finset (List (ι × Bool))) {N K : ℕ} [NeZero N]
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (R : (j : Fin (K + 1)) → Finset (LatticeLink (ι → ZMod (towerSize L N j)) ι))
    (q : (Σ j : Fin (K + 1), R j) × κ) (c : levelCoordIndex ι κ L N K) :
    retainedRowMatrix b F U R q c = (LinearMap.toMatrix (levelBasis b K) (levelBasis b q.1.1)
      (towerBlockSumAverage F U q.1.1) (q.1.2.1, q.2) c : ℂ) :=
  rfl

omit [DecidableEq κ] in
/-- The complex basis of the fields of level `i`: `Module.Basis.ofSelfAdjoint b` on every link
(the complex twin of `levelBasis b i`). -/
noncomputable def levelComplexBasis (b : Module.Basis κ ℝ (selfAdjoint A)) {N : ℕ} [NeZero N]
    (i : ℕ) : Module.Basis (levelCoordIndex ι κ L N i) ℂ
      (LatticeLink (ι → ZMod (towerSize L N i)) ι → A) :=
  (Pi.basis fun _ ↦ b.ofSelfAdjoint).reindex (Equiv.sigmaEquivProd _ _)

omit [DecidableEq κ] in
theorem levelComplexBasis_repr_apply (b : Module.Basis κ ℝ (selfAdjoint A)) {N : ℕ} [NeZero N]
    (i : ℕ) (X : LatticeLink (ι → ZMod (towerSize L N i)) ι → A) (c : levelCoordIndex ι κ L N i) :
    (levelComplexBasis b i).repr X c = b.ofSelfAdjoint.repr (X c.1) c.2 := by
  rw [levelComplexBasis, Module.Basis.repr_reindex_apply]
  rfl

omit [Fintype ι] [LinearOrder ι] [NeZero L] [DecidableEq κ] in
/-- The complex basis of the data of the rows: `Module.Basis.ofSelfAdjoint b` on every row. -/
noncomputable def retainedRowBasis (b : Module.Basis κ ℝ (selfAdjoint A)) {N K : ℕ}
    (R : (j : Fin (K + 1)) → Finset (LatticeLink (ι → ZMod (towerSize L N j)) ι)) :
    Module.Basis ((Σ j : Fin (K + 1), R j) × κ) ℂ ((j : Fin (K + 1)) → R j → A) :=
  (Pi.basis fun j ↦ Pi.basis fun _ : R j ↦ b.ofSelfAdjoint).reindex
    ((Equiv.sigmaAssoc fun (j : Fin (K + 1)) (_ : R j) ↦ κ).symm.trans
      (Equiv.sigmaEquivProd _ κ))

omit [Fintype ι] [LinearOrder ι] [NeZero L] [DecidableEq κ] in
theorem retainedRowBasis_repr_apply (b : Module.Basis κ ℝ (selfAdjoint A)) {N K : ℕ}
    (R : (j : Fin (K + 1)) → Finset (LatticeLink (ι → ZMod (towerSize L N j)) ι))
    (w : (j : Fin (K + 1)) → R j → A) (q : (Σ j : Fin (K + 1), R j) × κ) :
    (retainedRowBasis b R).repr w q = b.ofSelfAdjoint.repr (w q.1.1 q.1.2) q.2 := by
  rw [retainedRowBasis, Module.Basis.repr_reindex_apply]
  rfl

/-- **The operator of a matrix `H₀` into a scaled space**: `Matrix.toLin` of `H₀` in
`retainedRowBasis b R` and `levelComplexBasis b K`, followed by the identity of the fields into
`ScaledSup S`, of any derivative index `P`. -/
noncomputable def retainedLift [FiniteDimensional ℂ A] {N K : ℕ} [NeZero N]
    {P : Type*} [Fintype P]
    (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) P A)
    (b : Module.Basis κ ℝ (selfAdjoint A))
    (R : (j : Fin (K + 1)) → Finset (LatticeLink (ι → ZMod (towerSize L N j)) ι))
    (H₀ : Matrix (levelCoordIndex ι κ L N K) ((Σ j : Fin (K + 1), R j) × κ) ℂ) :
    ((j : Fin (K + 1)) → R j → A) →L[ℂ] ScaledSup S :=
  (ScaledSup.equiv S).symm.toContinuousLinearMap.comp
    (LinearMap.toContinuousLinearMap
      (Matrix.toLin (retainedRowBasis b R) (levelComplexBasis b K) H₀))

theorem retainedLift_apply [FiniteDimensional ℂ A] {N K : ℕ} [NeZero N]
    {P : Type*} [Fintype P]
    (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) P A)
    (b : Module.Basis κ ℝ (selfAdjoint A))
    (R : (j : Fin (K + 1)) → Finset (LatticeLink (ι → ZMod (towerSize L N j)) ι))
    (H₀ : Matrix (levelCoordIndex ι κ L N K) ((Σ j : Fin (K + 1), R j) × κ) ℂ)
    (w : (j : Fin (K + 1)) → R j → A) (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
    ScaledSup.toFun (retainedLift S b R H₀ w) l = b.ofSelfAdjoint.equivFun.symm fun a ↦
      (H₀ *ᵥ fun q : (Σ j : Fin (K + 1), R j) × κ ↦ b.ofSelfAdjoint.repr (w q.1.1 q.1.2) q.2)
        (l, a) := by
  have h := LinearMap.toMatrix_mulVec_repr (retainedRowBasis b R) (levelComplexBasis b K)
    (Matrix.toLin (retainedRowBasis b R) (levelComplexBasis b K) H₀) w
  rw [LinearMap.toMatrix_toLin] at h
  have hw : ⇑((retainedRowBasis b R).repr w) =
      fun q : (Σ j : Fin (K + 1), R j) × κ ↦ b.ofSelfAdjoint.repr (w q.1.1 q.1.2) q.2 :=
    funext fun q ↦ retainedRowBasis_repr_apply b R w q
  rw [hw] at h
  change Matrix.toLin (retainedRowBasis b R) (levelComplexBasis b K) H₀ w l = _
  rw [← b.ofSelfAdjoint.equivFun.symm_apply_apply
    (Matrix.toLin (retainedRowBasis b R) (levelComplexBasis b K) H₀ w l)]
  congr 1
  funext a
  rw [Module.Basis.equivFun_apply, h, levelComplexBasis_repr_apply]

variable (A L) in
/-- At the backgrounds of `TowerLoopsNear`, on every scaled space, the coordinates of the
derivative at `0` of the retained rows are `retainedRowMatrix b F U R` applied to those of `B`. -/
theorem exists_repr_fderiv_structureNewCoordC_eq_retainedRowMatrix_mulVec
    [FiniteDimensional ℂ A] (b : Module.Basis κ ℝ (selfAdjoint A)) : ∃ r > 0,
    ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))) (N K : ℕ) [NeZero N]
      (R : (j : Fin (K + 1)) → Finset (LatticeLink (ι → ZMod (towerSize L N j)) ι))
      (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A), TowerLoopsNear A L N K r U →
      ∀ {P : Type*} [Fintype P]
        (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) P A) (B : ScaledSup S),
        (fun q : (Σ j : Fin (K + 1), R j) × κ ↦ b.ofSelfAdjoint.repr
          (fderiv ℂ (fun Z : ScaledSup S ↦
            structureNewCoordC F U R (ScaledSup.toFun Z)) 0 B q.1.1 q.1.2) q.2) =
          retainedRowMatrix b F U R *ᵥ fun c : levelCoordIndex ι κ L N K ↦
            b.ofSelfAdjoint.repr (ScaledSup.toFun B c.1) c.2 := by
  obtain ⟨r, hr, H⟩ := exists_repr_fderiv_structureNewCoordC_layer A L (ι := ι) b
  refine ⟨r, hr, fun F N K _ R U hU P _ S B ↦ funext fun q ↦ ?_⟩
  have he : fderiv ℂ (fun Z : ScaledSup S ↦ structureNewCoordC F U R (ScaledSup.toFun Z)) 0 B =
      fderiv ℂ (fun Y : ScaledSup (layerCurlScaling A L K N fun _ ↦ Finset.univ) ↦
        structureNewCoordC F U R (ScaledSup.toFun Y)) 0
          (ScaledSup.ofFun (layerCurlScaling A L K N fun _ ↦ Finset.univ) (ScaledSup.toFun B)) := by
    have hcomp : (fun Z : ScaledSup S ↦ structureNewCoordC F U R (ScaledSup.toFun Z)) =
        (fun Y : ScaledSup (layerCurlScaling A L K N fun _ ↦ Finset.univ) ↦
          structureNewCoordC F U R (ScaledSup.toFun Y)) ∘
          ((ScaledSup.equiv S).trans
            (ScaledSup.equiv (layerCurlScaling A L K N fun _ ↦ Finset.univ)).symm) := rfl
    rw [hcomp, ContinuousLinearEquiv.comp_right_fderiv, map_zero]
    rfl
  obtain ⟨h1, h2⟩ := H F N K (fun _ ↦ Finset.univ) R U hU
    (ScaledSup.ofFun (layerCurlScaling A L K N fun _ ↦ Finset.univ) (ScaledSup.toFun B))
    q.1.1 q.1.2 q.2
  rw [he, Module.Basis.ofSelfAdjoint_repr_apply, h1, h2]
  simp only [Matrix.mulVec, dotProduct, retainedRowMatrix, Module.Basis.ofSelfAdjoint_repr_apply,
    levelBasis_repr_apply, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib, ScaledSup.toFun_ofFun]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  ring

variable (A L) in
theorem exists_fderiv_structureNewCoordC_eq_toLin_retainedRowMatrix [FiniteDimensional ℂ A]
    (b : Module.Basis κ ℝ (selfAdjoint A)) : ∃ r > 0,
    ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))) (N K : ℕ) [NeZero N]
      (R : (j : Fin (K + 1)) → Finset (LatticeLink (ι → ZMod (towerSize L N j)) ι))
      (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A), TowerLoopsNear A L N K r U →
      ∀ {P : Type*} [Fintype P]
        (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) P A) (B : ScaledSup S),
        fderiv ℂ (fun Z : ScaledSup S ↦ structureNewCoordC F U R (ScaledSup.toFun Z)) 0 B =
          Matrix.toLin (levelComplexBasis b K) (retainedRowBasis b R) (retainedRowMatrix b F U R)
            (ScaledSup.toFun B) := by
  obtain ⟨r, hr, H⟩ :=
    exists_repr_fderiv_structureNewCoordC_eq_retainedRowMatrix_mulVec A L (ι := ι) b
  refine ⟨r, hr, fun F N K _ R U hU P _ S B ↦
    (retainedRowBasis b R).repr.injective (Finsupp.ext fun q ↦ ?_)⟩
  have h2 := LinearMap.toMatrix_mulVec_repr (levelComplexBasis b K) (retainedRowBasis b R)
    (Matrix.toLin (levelComplexBasis b K) (retainedRowBasis b R) (retainedRowMatrix b F U R))
    (ScaledSup.toFun B)
  rw [LinearMap.toMatrix_toLin] at h2
  have hc : (fun c : levelCoordIndex ι κ L N K ↦ b.ofSelfAdjoint.repr (ScaledSup.toFun B c.1) c.2) =
      ⇑((levelComplexBasis b K).repr (ScaledSup.toFun B)) :=
    funext fun c ↦ (levelComplexBasis_repr_apply b K (ScaledSup.toFun B) c).symm
  refine (retainedRowBasis_repr_apply b R _ q).trans ((congrFun (H F N K R U hU S B) q).trans ?_)
  rw [hc, h2]

variable (A L) in
/-- **The lift is a right inverse of the derivative of the retained rows**: `Q̂ H₀ = 1` gives
`Φ′_U(0) (retainedLift S b R H₀ w) = w`, the first clause of CMP 102 (45) in `Z = η A`. -/
theorem exists_fderiv_structureNewCoordC_retainedLift [FiniteDimensional ℂ A]
    (b : Module.Basis κ ℝ (selfAdjoint A)) : ∃ r > 0,
    ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))) (N K : ℕ) [NeZero N]
      (R : (j : Fin (K + 1)) → Finset (LatticeLink (ι → ZMod (towerSize L N j)) ι))
      (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A), TowerLoopsNear A L N K r U →
      ∀ {P : Type*} [Fintype P]
        (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) P A)
        (H₀ : Matrix (levelCoordIndex ι κ L N K) ((Σ j : Fin (K + 1), R j) × κ) ℂ),
        retainedRowMatrix b F U R * H₀ = 1 →
        ∀ w : (j : Fin (K + 1)) → R j → A,
          fderiv ℂ (fun Z : ScaledSup S ↦ structureNewCoordC F U R (ScaledSup.toFun Z)) 0
            (retainedLift S b R H₀ w) = w := by
  obtain ⟨r, hr, H⟩ := exists_fderiv_structureNewCoordC_eq_toLin_retainedRowMatrix A L (ι := ι) b
  refine ⟨r, hr, fun F N K _ R U hU P _ S H₀ hQH w ↦ ?_⟩
  rw [H F N K R U hU S]
  change Matrix.toLin (levelComplexBasis b K) (retainedRowBasis b R) (retainedRowMatrix b F U R)
    (Matrix.toLin (retainedRowBasis b R) (levelComplexBasis b K) H₀ w) = w
  rw [← Matrix.toLin_mul_apply, hQH, Matrix.toLin_one, LinearMap.id_apply]

variable (A L) in
/-- The lift by the constrained minimiser `G Q̂ᴴ (Q̂ G Q̂ᴴ)⁻¹` (the form of CMP 99 (3.126)) is a
right inverse of the derivative of the rows, for every `G` with `Q̂ G Q̂ᴴ` invertible. -/
theorem exists_fderiv_structureNewCoordC_retainedLift_constrainedMinimizer
    [FiniteDimensional ℂ A] (b : Module.Basis κ ℝ (selfAdjoint A)) : ∃ r > 0,
    ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))) (N K : ℕ) [NeZero N]
      (R : (j : Fin (K + 1)) → Finset (LatticeLink (ι → ZMod (towerSize L N j)) ι))
      (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A), TowerLoopsNear A L N K r U →
      ∀ {P : Type*} [Fintype P]
        (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) P A)
        (G : Matrix (levelCoordIndex ι κ L N K) (levelCoordIndex ι κ L N K) ℂ),
        IsUnit (retainedRowMatrix b F U R * G * (retainedRowMatrix b F U R)ᴴ).det →
        ∀ w : (j : Fin (K + 1)) → R j → A,
          fderiv ℂ (fun Z : ScaledSup S ↦ structureNewCoordC F U R (ScaledSup.toFun Z)) 0
            (retainedLift S b R (Matrix.constrainedMinimizer G (retainedRowMatrix b F U R)) w) =
            w := by
  obtain ⟨r, hr, H⟩ := exists_fderiv_structureNewCoordC_retainedLift A L (ι := ι) b
  exact ⟨r, hr, fun F N K _ R U hU P _ S G hG ↦
    H F N K R U hU S _ (Matrix.mul_constrainedMinimizer hG)⟩

variable (A L) in
/-- The chart premise `IsLayeredChart` with the lift as its operator: the first clause of (45) is
proved; holomorphy, the bound `M`, `Φ_U 0 = 0` and `‖H‖ ≤ η` are hypotheses. -/
theorem exists_isLayeredChart_retainedLift [FiniteDimensional ℂ A]
    (b : Module.Basis κ ℝ (selfAdjoint A)) : ∃ r > 0,
    ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))) (N K : ℕ) [NeZero N]
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
      (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A), TowerLoopsNear A L N K r U →
      ∀ H₀ : Matrix (levelCoordIndex ι κ L N K)
          ((Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ) ℂ,
        retainedRowMatrix b F U (retainedBonds L N K Ω) * H₀ = 1 →
      ∀ ρ M η : ℝ, 0 < ρ →
        AnalyticOnNhd ℂ (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
          structureNewCoordC F U (retainedBonds L N K Ω) (ScaledSup.toFun Z)) (ball 0 ρ) →
        (∀ z ∈ ball (0 : ScaledSup (layerCurlScaling A L K N Ω)) ρ,
          ‖structureNewCoordC F U (retainedBonds L N K Ω) (ScaledSup.toFun z)‖ ≤ M) →
        structureNewCoordC F U (retainedBonds L N K Ω)
            (ScaledSup.toFun (0 : ScaledSup (layerCurlScaling A L K N Ω))) = 0 →
        ‖retainedLift (layerCurlScaling A L K N Ω) b (retainedBonds L N K Ω) H₀‖ ≤ η →
        IsLayeredChart (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
            structureNewCoordC F U (retainedBonds L N K Ω) (ScaledSup.toFun Z))
          (retainedLift (layerCurlScaling A L K N Ω) b (retainedBonds L N K Ω) H₀) ρ M η := by
  obtain ⟨r, hr, H⟩ := exists_fderiv_structureNewCoordC_retainedLift A L (ι := ι) b
  exact ⟨r, hr, fun F N K _ Ω U hU H₀ hQH ρ M η hρ han hM h0 hη ↦
    ⟨hρ, han, hM, h0, H F N K (retainedBonds L N K Ω) U hU (layerCurlScaling A L K N Ω) H₀ hQH,
      hη⟩⟩

end LatticeGauge
