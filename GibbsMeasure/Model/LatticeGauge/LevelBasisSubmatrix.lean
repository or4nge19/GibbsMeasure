/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.TraceBasisExtension
public import GibbsMeasure.Model.LatticeGauge.TowerAxialSlice

/-!
# Colour blocks of level matrices

Restricting the two colour indices of an ambient matrix in an adapted basis gives
the trace pairings of its values on elementary fields. The map need not preserve
the subspace. The same adapted basis works at all levels and for all maps.
-/

@[expose] public section

namespace LatticeGauge

variable {ι A κ η : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A]
  [Fintype η] [DecidableEq η] {L N K i : ℕ} [NeZero L] [NeZero N]
  {τ : A →L[ℝ] ℝ} {𝔤 : Submodule ℝ A} {b : Module.Basis κ ℝ 𝔤}
  {B : Module.Basis η ℝ (selfAdjoint.submodule ℝ A)}

/-- In full colour coordinates each row reads off a trace pairing. -/
theorem toMatrix_levelBasis_apply_eq_trace_mul
    (hB : ∀ a a', τ ((B a : A) * B a') = if a = a' then 1 else 0)
    (T : FineField ι A L N K →ₗ[ℝ] FineField ι A L N i)
    (p : levelCoordIndex ι η L N i) (q : levelCoordIndex ι η L N K) :
    LinearMap.toMatrix (levelBasis B K) (levelBasis B i) T p q =
      τ ((B p.2 : A) * (T (levelBasis B K q) p.1 : A)) := by
  rw [LinearMap.toMatrix_apply]
  exact (levelBasis_repr_apply B (T (levelBasis B K q)) p).trans
    (Submodule.repr_eq_trace_mul hB (T (levelBasis B K q) p.1) p.2)

/-- The selected block has trace coordinates in the smaller basis. Combine with
`Submodule.exists_basis_extension_of_trace_mul` to choose the ambient basis and embedding. -/
theorem submatrix_toMatrix_levelBasis_apply
    (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A)
    (hB : ∀ a a', τ ((B a : A) * B a') = if a = a' then 1 else 0)
    {e : κ ↪ η} (he : ∀ a, (B (e a) : A) = b a)
    (T : FineField ι A L N K →ₗ[ℝ] FineField ι A L N i)
    (p : levelCoordIndex ι κ L N i) (q : levelCoordIndex ι κ L N K) :
    (LinearMap.toMatrix (levelBasis B K) (levelBasis B i) T).submatrix
        (Prod.map id e) (Prod.map id e) p q =
      τ ((b p.2 : A) * (T (Pi.single q.1 (Submodule.inclusion h𝔤 (b q.2))) p.1 : A)) := by
  have hv : levelBasis B K (Prod.map id e q) =
      Pi.single q.1 (Submodule.inclusion h𝔤 (b q.2)) := by
    let B' : Module.Basis η ℝ (selfAdjoint A) := B
    have h : B' (e q.2) = Submodule.inclusion h𝔤 (b q.2) := Subtype.ext (he _)
    change levelBasis (ι := ι) (L := L) (N := N) B' K (q.1, e q.2) = _
    simp [levelBasis, h]
  rw [Matrix.submatrix_apply, toMatrix_levelBasis_apply_eq_trace_mul hB, hv]
  change τ ((B (e p.2) : A) * _) = _
  rw [he]
  rfl

/-- The absolute row sum in subspace trace coordinates is bounded by the corresponding
ambient row sum. No invariance of the linear map is required. -/
theorem sum_abs_trace_mul_le_sum_abs_toMatrix_levelBasis [Fintype κ]
    (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A)
    (hB : ∀ a a', τ ((B a : A) * B a') = if a = a' then 1 else 0)
    {e : κ ↪ η} (he : ∀ a, (B (e a) : A) = b a)
    (T : FineField ι A L N K →ₗ[ℝ] FineField ι A L N i)
    (p : levelCoordIndex ι κ L N i) :
    ∑ q : levelCoordIndex ι κ L N K,
        |τ ((b p.2 : A) * (T (Pi.single q.1 (Submodule.inclusion h𝔤 (b q.2))) p.1 : A))| ≤
      ∑ q, |LinearMap.toMatrix (levelBasis B K) (levelBasis B i) T (p.1, e p.2) q| := by
  let j : levelCoordIndex ι κ L N K ↪ levelCoordIndex ι η L N K :=
    (Function.Embedding.refl _).prodMap e
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (Finset.univ.map j)) fun _ _ _ ↦ abs_nonneg _)
  rw [Finset.sum_map]
  exact le_of_eq (Finset.sum_congr rfl fun q _ ↦
    congrArg abs (submatrix_toMatrix_levelBasis_apply h𝔤 hB he T p q).symm)

end LatticeGauge
