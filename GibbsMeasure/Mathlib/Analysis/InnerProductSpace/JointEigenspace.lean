/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.InnerProductSpace.JointEigenspace
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# A common orthonormal eigenbasis of commuting symmetric operators

Mathlib decomposes a finite-dimensional inner product space into the joint eigenspaces of a
commuting family of symmetric operators
(`LinearMap.IsSymmetric.directSum_isInternal_of_pairwise_commute`).
Collecting orthonormal bases of the finitely many nonzero joint eigenspaces
(`DirectSum.IsInternal.collectedOrthonormalBasis`, `DirectSum.isInternal_ne_bot_iff`) gives one
orthonormal basis of joint eigenvectors
(`LinearMap.IsSymmetric.exists_orthonormalBasis_apply_eq_smul_of_pairwise_commute`).
-/

@[expose] public section

open Function

namespace LinearMap.IsSymmetric

variable {𝕜 E n : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] {T : n → Module.End 𝕜 E}

/-- **Commuting symmetric operators have a common orthonormal eigenbasis.** -/
theorem exists_orthonormalBasis_apply_eq_smul_of_pairwise_commute
    (hT : ∀ i, (T i).IsSymmetric) (hC : Pairwise (Commute on T)) :
    ∃ b : OrthonormalBasis (Fin (Module.finrank 𝕜 E)) 𝕜 E,
      ∀ i k, ∃ c : 𝕜, T i (b k) = c • b k := by
  classical
  set A : (n → 𝕜) → Submodule 𝕜 E := fun γ ↦ ⨅ j, Module.End.eigenspace (T j) (γ j) with hA
  have hint : DirectSum.IsInternal A := directSum_isInternal_of_pairwise_commute hT hC
  have hint' : DirectSum.IsInternal fun γ : {γ // A γ ≠ ⊥} ↦ A γ :=
    DirectSum.isInternal_ne_bot_iff.2 hint
  let _ : Fintype {γ // A γ ≠ ⊥} := hint.submodule_iSupIndep.fintypeNeBotOfFiniteDimensional
  have horth := (orthogonalFamily_iInf_eigenspaces hT).comp
    (Subtype.val_injective (p := fun γ ↦ A γ ≠ ⊥))
  let b₀ := hint'.collectedOrthonormalBasis horth fun γ ↦ stdOrthonormalBasis 𝕜 (A γ)
  have hcard : Fintype.card (Σ γ : {γ // A γ ≠ ⊥}, Fin (Module.finrank 𝕜 (A γ))) =
      Module.finrank 𝕜 E :=
    (Module.finrank_eq_card_basis b₀.toBasis).symm
  refine ⟨b₀.reindex (Fintype.equivFinOfCardEq hcard),
    fun i k ↦ ⟨((Fintype.equivFinOfCardEq hcard).symm k).1.1 i, ?_⟩⟩
  have hmem := hint'.collectedOrthonormalBasis_mem horth
    (fun γ ↦ stdOrthonormalBasis 𝕜 (A γ)) ((Fintype.equivFinOfCardEq hcard).symm k)
  rw [OrthonormalBasis.reindex_apply]
  exact Module.End.mem_eigenspace_iff.1 ((Submodule.mem_iInf _).1 hmem i)

end LinearMap.IsSymmetric
