/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# Continuous endomorphisms of a finite free module are stably finite

`M →L[R] M` embeds in `Module.End R M` (`ContinuousLinearMap.toLinearMapRingHom`), which is stably
finite for `M` finite free over a stably finite ring. Hence every square matrix ring over
`M →L[R] M` is Dedekind-finite: a right inverse of a block matrix with finite-dimensional fibres is
an inverse. This is what makes a parametrix `A * S = 1 - T` with summable `Tⁿ` produce a two-sided
inverse of a block kernel (`Summable.ringInverse_eq_mul_tsum_pow`).

Searched (pin `d13f23b7`): the instance `IsStablyFiniteRing (Module.End R M)`
(`Mathlib/LinearAlgebra/FiniteDimensional/Basic.lean`), `IsStablyFiniteRing.of_injective`
(`Mathlib/Data/Matrix/Mul.lean`); no instance for `ContinuousLinearMap`.
-/

@[expose] public section

namespace ContinuousLinearMap

/-- Continuous endomorphisms of a finite free module over a stably finite ring form a stably
finite ring. -/
instance isStablyFiniteRing {R M : Type*} [Semiring R] [TopologicalSpace M] [AddCommMonoid M]
    [Module R M] [ContinuousAdd M] [Module.Free R M] [Module.Finite R M] [IsStablyFiniteRing R] :
    IsStablyFiniteRing (M →L[R] M) :=
  .of_injective toLinearMapRingHom coe_injective

end ContinuousLinearMap
