/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.EuclideanConjugation
public import GibbsMeasure.Mathlib.Analysis.Normed.Operator.IsometryEquivCongr
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Matrices under coordinate conjugation

The coordinate antiunitary intertwines a rectangular matrix with its entrywise
conjugate. On square matrices this identifies antiunitary operator transport with
entrywise conjugation, using the existing matrix-to-operator equivalence. The inverse of that
equivalence does not depend on the decidable-equality instance of the index type
(`Matrix.toEuclideanCLM_symm_congr`), which bridges statements elaborated under different
instance paths (for example `instDecidableEqProd` and `LinearOrder.toDecidableEq`), and it sends
adjoints to conjugate transposes (`Matrix.toEuclideanCLM_symm_adjoint`).
-/

@[expose] public section

namespace Matrix

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- Coordinate conjugation intertwines a rectangular matrix with its entrywise conjugate. -/
theorem conjLIE_toEuclideanLin (M : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 n) :
    EuclideanSpace.conjLIE (toEuclideanLin M x) =
      toEuclideanLin (M.map star) (EuclideanSpace.conjLIE x) := by
  ext i
  exact RingHom.map_mulVec (starRingEnd 𝕜) M x.ofLp i

/-- Antiunitary conjugation on the original coordinate space conjugates each matrix entry. -/
theorem conjLIE_arrowCongrSL_toEuclideanCLM (M : Matrix n n 𝕜) :
    (EuclideanSpace.conjLIE (𝕜 := 𝕜) (ι := n)).arrowCongrSL
      EuclideanSpace.conjLIE (toEuclideanCLM (𝕜 := 𝕜) M) =
      toEuclideanCLM (𝕜 := 𝕜) (M.map star) := by
  apply ContinuousLinearMap.ext
  intro x
  change EuclideanSpace.conjLIE (toEuclideanLin M (EuclideanSpace.conjLIE x)) = _
  rw [conjLIE_toEuclideanLin]
  have hc : EuclideanSpace.conjLIE (EuclideanSpace.conjLIE x) = x := by
    ext i
    exact star_star (x i)
  rw [hc]
  rfl

omit [DecidableEq n] in
/-- The matrix of an operator does not depend on the decidable-equality instance of the indices:
`DecidableEq n` is a subsingleton. -/
theorem toEuclideanCLM_symm_congr (i₁ i₂ : DecidableEq n)
    (T : EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 n) :
    (@toEuclideanCLM 𝕜 n _ _ i₁).symm T = (@toEuclideanCLM 𝕜 n _ _ i₂).symm T := by
  cases Subsingleton.elim i₁ i₂
  rfl

/-- The matrix of the adjoint of an operator on the coordinate space is the conjugate transpose of
its matrix. -/
theorem toEuclideanCLM_symm_adjoint (T : EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 n) :
    (toEuclideanCLM (𝕜 := 𝕜) (n := n)).symm (ContinuousLinearMap.adjoint T) =
      ((toEuclideanCLM (𝕜 := 𝕜) (n := n)).symm T)ᴴ := by
  apply EquivLike.injective (toEuclideanCLM (𝕜 := 𝕜) (n := n))
  rw [StarAlgEquiv.apply_symm_apply, ← star_eq_conjTranspose,
    map_star (toEuclideanCLM (𝕜 := 𝕜) (n := n)), StarAlgEquiv.apply_symm_apply,
    ContinuousLinearMap.star_eq_adjoint]

end Matrix
