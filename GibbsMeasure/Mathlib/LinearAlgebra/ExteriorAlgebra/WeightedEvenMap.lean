/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.WeightedEven
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.Cycle
public import Mathlib.Topology.Algebra.Algebra.Equiv

/-!
# Linear substitutions on the weighted even Grassmann algebra

A linear map `f` of the generators induces the algebra map `ExteriorAlgebra.map f`, which keeps
the even part (`ExteriorAlgebra.map_mem_even`).

* `ExteriorAlgebra.WeightedEven.mapAlgHom`: its restriction to the even part, with
  `val_mapAlgHom` (`val ∘ mapAlgHom f = map f ∘ val`), `mapAlgHom_comp` and `mapAlgHom_id`.
* `ExteriorAlgebra.WeightedEven.mapAlgEquiv`: for a linear automorphism `f`, a continuous algebra
  automorphism of the weighted even algebra (continuity is automatic in finite dimension). These
  are the maps `Φ` of the symmetries of the connected logarithm
  (`AbelianGauge.fluctuationLogarithm_map`): charge conjugation and the real gauge
  transformations act on the generators by linear automorphisms.
-/

@[expose] public section

noncomputable section

namespace ExteriorAlgebra.WeightedEven

variable {M I : Type*} [AddCommGroup M] [Module ℂ M] (b : Module.Basis I ℂ M) (w : I → ℝ)

/-- **The exterior map of a linear map on the even part.** -/
def mapAlgHom (f : M →ₗ[ℂ] M) : WeightedEven b w →ₐ[ℂ] WeightedEven b w :=
  ((ExteriorAlgebra.map f).comp (val b w)).codRestrict
    (CliffordAlgebra.even (0 : QuadraticForm ℂ M)) fun x ↦ map_mem_even f x.2

theorem val_mapAlgHom (f : M →ₗ[ℂ] M) (x : WeightedEven b w) :
    val b w (mapAlgHom b w f x) = ExteriorAlgebra.map f (val b w x) :=
  rfl

theorem mapAlgHom_comp (f g : M →ₗ[ℂ] M) :
    (mapAlgHom b w f).comp (mapAlgHom b w g) = mapAlgHom b w (f ∘ₗ g) := by
  ext x
  refine val_injective b w ?_
  rw [AlgHom.comp_apply, val_mapAlgHom, val_mapAlgHom, val_mapAlgHom, ← AlgHom.comp_apply,
    map_comp_map]

theorem mapAlgHom_id : mapAlgHom b w (LinearMap.id : M →ₗ[ℂ] M) = AlgHom.id ℂ _ := by
  ext x
  refine val_injective b w ?_
  rw [val_mapAlgHom, map_id, AlgHom.id_apply, AlgHom.id_apply]

variable [Fintype I] [LinearOrder I] [Fact (∀ i, 0 < w i)]

/-- **The exterior map of a linear automorphism** of the generators, as a continuous algebra
automorphism of the weighted even algebra. -/
def mapAlgEquiv (f : M ≃ₗ[ℂ] M) : WeightedEven b w ≃A[ℂ] WeightedEven b w :=
  { AlgEquiv.ofAlgHom (mapAlgHom b w f) (mapAlgHom b w f.symm)
      (by rw [mapAlgHom_comp, LinearEquiv.comp_symm, mapAlgHom_id])
      (by rw [mapAlgHom_comp, LinearEquiv.symm_comp, mapAlgHom_id]) with
    continuous_toFun := (mapAlgHom b w f).toLinearMap.continuous_of_finiteDimensional
    continuous_invFun := (mapAlgHom b w f.symm).toLinearMap.continuous_of_finiteDimensional }

theorem val_mapAlgEquiv (f : M ≃ₗ[ℂ] M) (x : WeightedEven b w) :
    val b w (mapAlgEquiv b w f x) = ExteriorAlgebra.map (f : M →ₗ[ℂ] M) (val b w x) :=
  rfl

end ExteriorAlgebra.WeightedEven
