/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.RetainedConstraintLift
public import GibbsMeasure.Model.LatticeGauge.LargeField.DomainActionVariationStar
public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatVariationalReal
public import GibbsMeasure.Model.AbelianGauge.Renormalization.OperatorSymmetry
public import GibbsMeasure.Mathlib.LinearAlgebra.Complex.SelfAdjointBasisStar
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.MapStarRingEndInv

/-!
# The lift of a real matrix is real

On the finest torus of the tower with every bond of the first domain constrained (the print's
operators are on `Ω₀` with Dirichlet conditions, T. Bałaban, CMP 99 (1985), 389, p. 417).

Said first: reality is a READING (`IsLayeredChart.IsReal`: implicit in the construction, the
print's `Q_j` and `H` being defined on configurations with values in `𝔤`). Its second field,
`H (w⋆) = (H w)⋆`, is proved here for the lift `retainedLift S b R H₀` of a matrix `H₀` fixed by
the entrywise conjugation, `H₀.map (starRingEnd ℂ) = H₀`, and holds for no other matrix
(`toFun_retainedLift_star_iff`). Its first field, the reality of the chart `Φ_U`, stays a PREMISE
at a background `U ≠ 1`; at `U = 1` it is `exists_structureNewCoordC_star`.

* `toFun_retainedLift_star`, `map_starRingEnd_toMatrix_of_toFun_star`,
  `toFun_retainedLift_star_iff`: the lift commutes with the adjoint exactly for a real matrix.
* `map_starRingEnd_retainedRowMatrix`, `map_starRingEnd_toMatrix_towerFlatVariationalH`,
  `Matrix.map_starRingEnd_mul_mul_nonsing_inv`: the rows `Q̂(U)` at every background, the matrix
  `H₁` of the flat variational `H`, and `H₁ (Q̂(U) H₁)⁻¹` are real.
* `isReal_retainedLift_of_star_apply`, `isReal_retainedLift_neumann_of_star_apply`: reductions of
  `IsLayeredChart.IsReal` at the lift to the reality of the chart.
* `exists_isReal_structureNewCoordC_one_retainedLift`: `IsLayeredChart.IsReal` at `U = 1` with the
  lift of every real matrix.
-/

@[expose] public section

open Complex Metric
open scoped Matrix

namespace LatticeGauge

variable {ι A : Type*} {L : ℕ} {κ : Type*}

attribute [local instance] instDecidableEqRetainedRows

/-! ### The two bases and the adjoint -/

/-- **The coordinates of `star w` in `retainedRowBasis b R`** are the conjugates of those of
`w`. -/
theorem retainedRowBasis_repr_star [CStarAlgebra A] [Fintype κ]
    (b : Module.Basis κ ℝ (selfAdjoint A)) {N K : ℕ}
    (R : (j : Fin (K + 1)) → Finset (LatticeLink (ι → ZMod (towerSize L N j)) ι))
    (w : (j : Fin (K + 1)) → R j → A) (q : (Σ j : Fin (K + 1), R j) × κ) :
    (retainedRowBasis b R).repr (star w) q =
      starRingEnd ℂ ((retainedRowBasis b R).repr w q) := by
  rw [retainedRowBasis_repr_apply, retainedRowBasis_repr_apply, Pi.star_apply, Pi.star_apply,
    Module.Basis.ofSelfAdjoint_repr_star]

/-- **The vectors of `retainedRowBasis b R` are fixed by the adjoint.** -/
theorem star_retainedRowBasis [CStarAlgebra A] [Fintype κ]
    (b : Module.Basis κ ℝ (selfAdjoint A)) {N K : ℕ}
    (R : (j : Fin (K + 1)) → Finset (LatticeLink (ι → ZMod (towerSize L N j)) ι))
    (q : (Σ j : Fin (K + 1), R j) × κ) :
    star (retainedRowBasis b R q) = retainedRowBasis b R q := by
  classical
  refine (retainedRowBasis b R).repr.injective (Finsupp.ext fun q' ↦ ?_)
  rw [retainedRowBasis_repr_star, Module.Basis.repr_self, Finsupp.single_apply]
  split_ifs
  · exact map_one _
  · exact map_zero _

/-- **The coordinates of `star X` in `levelComplexBasis b i`** are the conjugates of those of
`X`. -/
theorem levelComplexBasis_repr_star [CStarAlgebra A] [Fintype ι] [LinearOrder ι] [NeZero L]
    [Fintype κ] (b : Module.Basis κ ℝ (selfAdjoint A)) {N : ℕ} [NeZero N] (i : ℕ)
    (X : LatticeLink (ι → ZMod (towerSize L N i)) ι → A) (c : levelCoordIndex ι κ L N i) :
    (levelComplexBasis b i).repr (star X) c =
      starRingEnd ℂ ((levelComplexBasis b i).repr X c) := by
  rw [levelComplexBasis_repr_apply, levelComplexBasis_repr_apply, Pi.star_apply,
    Module.Basis.ofSelfAdjoint_repr_star]

/-! ### The lift commutes with the adjoint exactly for a real matrix -/

/-- On the finest torus of the tower (the print's operators are on `Ω₀` with Dirichlet
conditions).

**The lift of a real matrix commutes with the adjoint** (the second field of
`IsLayeredChart.IsReal`, a reading: the print's `H` of T. Bałaban, CMP 102 (1985), 277,
(45)–(46), p. 285, is read on fields with values in `A`): for every scaling `S`, real basis `b`,
family of rows `R` and matrix `H₀` fixed by the entrywise conjugation,
`H (w⋆) = (H w)⋆` for `H = retainedLift S b R H₀` and every datum `w` of the rows. No
right-inverse property of `H₀` is used. -/
theorem toFun_retainedLift_star [CStarAlgebra A] [Fintype ι] [LinearOrder ι] [NeZero L]
    [Fintype κ] [DecidableEq κ] [FiniteDimensional ℂ A] {N K : ℕ} [NeZero N] {P : Type*}
    [Fintype P] (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) P A)
    (b : Module.Basis κ ℝ (selfAdjoint A))
    (R : (j : Fin (K + 1)) → Finset (LatticeLink (ι → ZMod (towerSize L N j)) ι))
    {H₀ : Matrix (levelCoordIndex ι κ L N K) ((Σ j : Fin (K + 1), R j) × κ) ℂ}
    (hH₀ : H₀.map (starRingEnd ℂ) = H₀) (w : (j : Fin (K + 1)) → R j → A) :
    ScaledSup.toFun (retainedLift S b R H₀ (star w)) =
      star (ScaledSup.toFun (retainedLift S b R H₀ w)) := by
  funext l
  rw [Pi.star_apply, retainedLift_apply, retainedLift_apply,
    ← Module.Basis.ofSelfAdjoint_equivFun_symm_star]
  congr 1
  funext a
  change (H₀ *ᵥ fun q : (Σ j : Fin (K + 1), R j) × κ ↦
      b.ofSelfAdjoint.repr (star (w q.1.1 q.1.2)) q.2) (l, a) =
    starRingEnd ℂ ((H₀ *ᵥ fun q : (Σ j : Fin (K + 1), R j) × κ ↦
      b.ofSelfAdjoint.repr (w q.1.1 q.1.2) q.2) (l, a))
  rw [RingHom.map_mulVec, hH₀]
  refine congrFun (congrArg (H₀ *ᵥ ·) (funext fun q ↦ ?_)) (l, a)
  exact Module.Basis.ofSelfAdjoint_repr_star b (w q.1.1 q.1.2) q.2

/-- On the finest torus of the tower (the print's operators are on `Ω₀` with Dirichlet
conditions).

**A map that commutes with the adjoint has a real matrix** (the converse of
`toFun_retainedLift_star`): for a continuous linear `T` from the data of the rows into
`ScaledSup S` with `T (w⋆) = (T w)⋆` for every `w`, the matrix of the field map of `T` in
`retainedRowBasis b R` and `levelComplexBasis b K` (the matrix of `retainedLift_toMatrix`) is
fixed by the entrywise conjugation. -/
theorem map_starRingEnd_toMatrix_of_toFun_star [CStarAlgebra A] [Fintype ι] [LinearOrder ι]
    [NeZero L] [Fintype κ] [DecidableEq κ] [FiniteDimensional ℂ A] {N K : ℕ} [NeZero N] {P : Type*}
    [Fintype P] (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) P A)
    (b : Module.Basis κ ℝ (selfAdjoint A))
    (R : (j : Fin (K + 1)) → Finset (LatticeLink (ι → ZMod (towerSize L N j)) ι))
    (T : ((j : Fin (K + 1)) → R j → A) →L[ℂ] ScaledSup S)
    (hT : ∀ w, ScaledSup.toFun (T (star w)) = star (ScaledSup.toFun (T w))) :
    (LinearMap.toMatrix (retainedRowBasis b R) (levelComplexBasis b K)
        ((ScaledSup.equiv S).toLinearEquiv.toLinearMap ∘ₗ T.toLinearMap)).map (starRingEnd ℂ) =
      LinearMap.toMatrix (retainedRowBasis b R) (levelComplexBasis b K)
        ((ScaledSup.equiv S).toLinearEquiv.toLinearMap ∘ₗ T.toLinearMap) := by
  have hf : ∀ w, ((ScaledSup.equiv S).toLinearEquiv.toLinearMap ∘ₗ T.toLinearMap) (star w) =
      star (((ScaledSup.equiv S).toLinearEquiv.toLinearMap ∘ₗ T.toLinearMap) w) :=
    fun w ↦ hT w
  exact LinearMap.toMatrix_map_starRingEnd_of_star (retainedRowBasis b R)
    (levelComplexBasis b K) (star_retainedRowBasis b R) (levelComplexBasis_repr_star b K) _ hf

/-- On the finest torus of the tower (the print's operators are on `Ω₀` with Dirichlet
conditions).

**The lift commutes with the adjoint exactly for a real matrix**: for every scaling `S`, real
basis `b`, family of rows `R` and matrix `H₀`, `H (w⋆) = (H w)⋆` for every datum `w`, with
`H = retainedLift S b R H₀`, if and only if `H₀` is fixed by the entrywise conjugation. -/
theorem toFun_retainedLift_star_iff [CStarAlgebra A] [Fintype ι] [LinearOrder ι] [NeZero L]
    [Fintype κ] [DecidableEq κ] [FiniteDimensional ℂ A] {N K : ℕ} [NeZero N] {P : Type*}
    [Fintype P] (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) P A)
    (b : Module.Basis κ ℝ (selfAdjoint A))
    (R : (j : Fin (K + 1)) → Finset (LatticeLink (ι → ZMod (towerSize L N j)) ι))
    (H₀ : Matrix (levelCoordIndex ι κ L N K) ((Σ j : Fin (K + 1), R j) × κ) ℂ) :
    (∀ w, ScaledSup.toFun (retainedLift S b R H₀ (star w)) =
        star (ScaledSup.toFun (retainedLift S b R H₀ w))) ↔
      H₀.map (starRingEnd ℂ) = H₀ := by
  refine ⟨fun h ↦ ?_, fun h w ↦ toFun_retainedLift_star S b R h w⟩
  have h1 := map_starRingEnd_toMatrix_of_toFun_star S b R (retainedLift S b R H₀) h
  have h3 : (ScaledSup.equiv S).toLinearEquiv.toLinearMap ∘ₗ
      (retainedLift S b R H₀).toLinearMap =
      Matrix.toLin (retainedRowBasis b R) (levelComplexBasis b K) H₀ :=
    LinearMap.ext fun w ↦ by
      change (ScaledSup.equiv S) (retainedLift S b R H₀ w) =
        Matrix.toLin (retainedRowBasis b R) (levelComplexBasis b K) H₀ w
      rfl
  rwa [h3, LinearMap.toMatrix_toLin] at h1

/-! ### The matrices of the rows, of the flat `H` and of the Neumann lift are real -/

/-- On the finest torus of the tower (the print's operators are on `Ω₀` with Dirichlet
conditions).

**The matrix of the rows is real**: `retainedRowMatrix b F U R` is fixed by the entrywise
conjugation, at every background `U` (its entries are casts of real numbers). -/
theorem map_starRingEnd_retainedRowMatrix [CStarAlgebra A] [Fintype ι] [LinearOrder ι]
    [NeZero L] [Fintype κ] [DecidableEq κ] (b : Module.Basis κ ℝ (selfAdjoint A))
    (F : (ι → ℤ) → Finset (List (ι × Bool))) {N K : ℕ} [NeZero N]
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (R : (j : Fin (K + 1)) → Finset (LatticeLink (ι → ZMod (towerSize L N j)) ι)) :
    (retainedRowMatrix b F U R).map (starRingEnd ℂ) = retainedRowMatrix b F U R :=
  Matrix.ext fun q c ↦ by
    rw [Matrix.map_apply, retainedRowMatrix_apply, Complex.conj_ofReal]

/-- AT THE UNIT BACKGROUND; on the finest torus of the tower with every bond of the first domain
constrained (the print's operators are on `Ω₀` with Dirichlet conditions).

**The matrix of the flat variational `H` is real**: on a domain sequence, for every axial order
`o` and real basis `b`, the matrix of the field map of `towerFlatVariationalH A L K N Ω o` in
`retainedRowBasis b (retainedBonds L N K Ω)` and `levelComplexBasis b K` is fixed by the entrywise
conjugation (`towerFlatVariationalH_star`). -/
theorem map_starRingEnd_toMatrix_towerFlatVariationalH [CStarAlgebra A] [Fintype ι]
    [LinearOrder ι] [NeZero L] [Fintype κ] [DecidableEq κ] [FiniteDimensional ℂ A]
    {N K Mc : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K Mc ϱ Ω) (b : Module.Basis κ ℝ (selfAdjoint A)) (o : List ι) :
    (LinearMap.toMatrix (retainedRowBasis b (retainedBonds L N K Ω)) (levelComplexBasis b K)
        ((ScaledSup.equiv (layerCurlScaling A L K N Ω)).toLinearEquiv.toLinearMap ∘ₗ
          (towerFlatVariationalH A L K N Ω o).toLinearMap)).map (starRingEnd ℂ) =
      LinearMap.toMatrix (retainedRowBasis b (retainedBonds L N K Ω)) (levelComplexBasis b K)
        ((ScaledSup.equiv (layerCurlScaling A L K N Ω)).toLinearEquiv.toLinearMap ∘ₗ
          (towerFlatVariationalH A L K N Ω o).toLinearMap) :=
  map_starRingEnd_toMatrix_of_toFun_star (layerCurlScaling A L K N Ω) b (retainedBonds L N K Ω)
    (towerFlatVariationalH A L K N Ω o) (towerFlatVariationalH_star hΩ o)

/-! ### The reality of the chart with the lift as its operator -/

/-- A REDUCTION; the PREMISE, first: the chart `Φ` is real on the ball of radius `ρ`,
`Φ(Z⋆) = Φ(Z)⋆`. On the finest torus of the tower with every bond of the first domain constrained
(the print's operators are on `Ω₀` with Dirichlet conditions).

**A real chart and the lift of a real matrix form a real chart**: for a chart `Φ` on the layered
space with that premise, every real basis `b` and every matrix `H₀` fixed by the entrywise
conjugation, `IsLayeredChart.IsReal Φ (retainedLift … b … H₀) ρ`
(`toFun_retainedLift_star`). -/
theorem isReal_retainedLift_of_star_apply [CStarAlgebra A] [Fintype ι] [LinearOrder ι]
    [NeZero L] [Fintype κ] [DecidableEq κ] [FiniteDimensional ℂ A] {N K : ℕ} [NeZero N]
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    {Φ : ScaledSup (layerCurlScaling A L K N Ω) →
      (j : Fin (K + 1)) → retainedBonds L N K Ω j → A} {ρ : ℝ}
    (hΦ : ∀ z ∈ ball (0 : ScaledSup (layerCurlScaling A L K N Ω)) ρ,
      Φ (ScaledSup.ofFun _ (star (ScaledSup.toFun z))) = star (Φ z))
    (b : Module.Basis κ ℝ (selfAdjoint A))
    {H₀ : Matrix (levelCoordIndex ι κ L N K)
      ((Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ) ℂ}
    (hH₀ : H₀.map (starRingEnd ℂ) = H₀) :
    IsLayeredChart.IsReal Φ
      (retainedLift (layerCurlScaling A L K N Ω) b (retainedBonds L N K Ω) H₀) ρ :=
  ⟨hΦ, toFun_retainedLift_star _ b _ hH₀⟩

variable (A L) in
/-- AT THE UNIT BACKGROUND ONLY; on the finest torus of the tower with every bond of the first
domain constrained (the print's operators are on `Ω₀` with Dirichlet conditions).

**At `U = 1` the retained rows and the lift of a real matrix form a real chart**: for `L ≥ 2`
there is `r > 0` (that of `exists_structureNewCoordC_star`, bound before the basis, the contour
choice, the volume, the depth and the domains) such that for every real basis `b`, contour choice
`F`, volume with `2 (R + 1) ≤ L N`, depth, domain sequence separated by `ϱ ≥ (d (d + 3) + 2) L`
and matrix `H₀` fixed by the entrywise conjugation,
`IsLayeredChart.IsReal Φ₀ (retainedLift … b … H₀) r` for the rows
`Φ₀ = structureNewCoordC F 1 (retainedBonds …)` on the layered space. No right-inverse property
of `H₀` is used. -/
theorem exists_isReal_structureNewCoordC_one_retainedLift [CStarAlgebra A] [Fintype ι]
    [LinearOrder ι] [NeZero L] [Fintype κ] [DecidableEq κ] [FiniteDimensional ℂ A]
    (hL : 2 ≤ L) :
    ∃ r > 0, ∀ (b : Module.Basis κ ℝ (selfAdjoint A))
      (F : (ι → ℤ) → Finset (List (ι × Bool))), IsContourChoice F →
    ∀ (N K Mc : ℕ) [NeZero N] (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsDomainSequence L N K Mc ϱ Ω → 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
      ((Fintype.card ι : ℝ) * (Fintype.card ι + 3) + 2) * L ≤ ϱ →
      ∀ H₀ : Matrix (levelCoordIndex ι κ L N K)
          ((Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ) ℂ,
        H₀.map (starRingEnd ℂ) = H₀ →
        IsLayeredChart.IsReal (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
            structureNewCoordC F (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
              (retainedBonds L N K Ω) (ScaledSup.toFun Z))
          (retainedLift (layerCurlScaling A L K N Ω) b (retainedBonds L N K Ω) H₀) r := by
  obtain ⟨r, hr, _, _, Hst⟩ := exists_structureNewCoordC_star (ι := ι) A L hL
  refine ⟨r, hr, fun b F hF N K Mc _ ϱ Ω hΩ hN hϱ H₀ hH₀ ↦ ?_⟩
  obtain ⟨-, -, -, hΦs⟩ := Hst F hF N K Mc ϱ Ω hΩ hN hϱ
  exact ⟨fun z hz ↦ hΦs z hz, toFun_retainedLift_star (H₀ := H₀) _ b _ hH₀⟩

/-- A REDUCTION; the PREMISE, first: the chart `Φ` is real on the ball of radius `ρ`,
`Φ(Z⋆) = Φ(Z)⋆` (at a background `U ≠ 1` this is not proved here). On the finest torus of the
tower with every bond of the first domain constrained (the print's operators are on `Ω₀` with
Dirichlet conditions).

**The Neumann lift is real where the chart is**: on a domain sequence, for every contour choice
`F`, background `U`, axial order `o` and real basis `b`, with
`Q = retainedRowMatrix b F U (retainedBonds L N K Ω)` and `H₁` the matrix of the flat variational
`H`, `IsLayeredChart.IsReal Φ (retainedLift … b … (H₁ (Q H₁)⁻¹)) ρ`; the operator is the lift of
`exists_retainedRowMatrix_mul_neumann_eq_one`. No smallness of `U` is used: where `Q H₁` is not
invertible the matrix inverse is `0` and the lift is `0`. -/
theorem isReal_retainedLift_neumann_of_star_apply [CStarAlgebra A] [Fintype ι] [LinearOrder ι]
    [NeZero L] [Fintype κ] [DecidableEq κ] [FiniteDimensional ℂ A] {N K Mc : ℕ} [NeZero N]
    {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K Mc ϱ Ω)
    {Φ : ScaledSup (layerCurlScaling A L K N Ω) →
      (j : Fin (K + 1)) → retainedBonds L N K Ω j → A} {ρ : ℝ}
    (hΦ : ∀ z ∈ ball (0 : ScaledSup (layerCurlScaling A L K N Ω)) ρ,
      Φ (ScaledSup.ofFun _ (star (ScaledSup.toFun z))) = star (Φ z))
    (b : Module.Basis κ ℝ (selfAdjoint A)) (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (o : List ι) :
    IsLayeredChart.IsReal Φ
      (retainedLift (layerCurlScaling A L K N Ω) b (retainedBonds L N K Ω)
        (LinearMap.toMatrix (retainedRowBasis b (retainedBonds L N K Ω)) (levelComplexBasis b K)
            ((ScaledSup.equiv (layerCurlScaling A L K N Ω)).toLinearEquiv.toLinearMap ∘ₗ
              (towerFlatVariationalH A L K N Ω o).toLinearMap) *
          (retainedRowMatrix b F U (retainedBonds L N K Ω) *
            LinearMap.toMatrix (retainedRowBasis b (retainedBonds L N K Ω))
              (levelComplexBasis b K)
              ((ScaledSup.equiv (layerCurlScaling A L K N Ω)).toLinearEquiv.toLinearMap ∘ₗ
                (towerFlatVariationalH A L K N Ω o).toLinearMap))⁻¹)) ρ :=
  ⟨hΦ, toFun_retainedLift_star _ b _
    (Matrix.map_starRingEnd_mul_mul_nonsing_inv (map_starRingEnd_retainedRowMatrix b F U _)
      (map_starRingEnd_toMatrix_towerFlatVariationalH hΩ b o))⟩

end LatticeGauge
