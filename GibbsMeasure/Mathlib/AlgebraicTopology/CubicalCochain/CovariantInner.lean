/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Covariant
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.HodgeInner

/-!
# Adjoint covariant cubical differentials

The incoming covariant codifferential is adjoint to the covariant coboundary in every degree
when link transports preserve the coefficient inner product. Fields of linear isometries provide
the canonical instance of this hypothesis.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace CubicalCochain

variable {X ι G M : Type*} [AddCommGroup X] [LinearOrder ι] [Fintype ι] [Fintype X]
  [Group G] [NormedAddCommGroup M] [InnerProductSpace ℝ M] [DistribMulAction G M]
  {e : ι → X} {A : CubicalCell X ι 1 → G}

/-- Linkwise inner product preservation suffices for the adjoint identity. -/
theorem sum_covariantCoboundary_inner
    (hA : ∀ (l : CubicalCell X ι 1) (v w : M), ⟪A l • v, A l • w⟫ = ⟪v, w⟫)
    {k : ℕ} (u : CubicalCell X ι k → M) (v : CubicalCell X ι (k + 1) → M) :
    ∑ c, ⟪covariantCoboundary e A k u c, v c⟫ =
      ∑ c, ⟪u c, covariantCodiff e A k v c⟫ :=
  sum_covariantCoboundary_bilinear (innerₗ M) hA u v

omit [Group G] [DistribMulAction G M] in
/-- Linear isometry transports satisfy the adjointness hypothesis. -/
theorem sum_covariantCoboundary_inner_isometry
    (A : CubicalCell X ι 1 → M ≃ₗᵢ[ℝ] M)
    {k : ℕ} (u : CubicalCell X ι k → M) (v : CubicalCell X ι (k + 1) → M) :
    ∑ c, ⟪covariantCoboundary e (fun l ↦ (A l).toLinearEquiv) k u c, v c⟫ =
      ∑ c, ⟪u c, covariantCodiff e (fun l ↦ (A l).toLinearEquiv) k v c⟫ :=
  sum_covariantCoboundary_inner (fun l a b ↦ (A l).inner_map_map a b) u v

end CubicalCochain
