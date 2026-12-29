/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.BlockMarginal
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.CoeffRestrict

/-!
# The scalar part of a Gaussian block integral

The partial Berezin integral over the fine generators of the exponential of the block action
`-⟨Ψ̄, 𝒟 Ψ⟩ - b ⟨Φ̄ - 𝒜' Ψ̄, Φ - 𝒜 Ψ⟩` has the scalar part `det (𝒟 + b 𝒜'ᵀ 𝒜)`, for EVERY
matrix `𝒟`: setting the external generators to zero leaves the Gaussian form of
`K = 𝒟 + b 𝒜'ᵀ 𝒜`, whose Berezin integral is `det K`. No invertibility of `K` is assumed
(`ExteriorAlgebra.blockIntegration_eq` gives the whole integral where `det K` is a unit).

* `ExteriorAlgebra.map_prodMap_id_zero_blockAction`: the block action at zero external
  generators is the Gaussian form of `K`;
* `ExteriorAlgebra.algebraMapInv_berezinPartial_exp_blockAction`: the scalar part.
-/

@[expose] public section

open Finset Module Matrix

namespace ExteriorAlgebra

variable {R κ μ N : Type*} [CommRing R] [Fintype κ] [LinearOrder κ] [Fintype μ]
  [AddCommGroup N] [Module R N]

/-- **The block action at zero external generators**: the substitution `Φ, Φ̄ ↦ 0` sends the
block action to the Gaussian form of `K = 𝒟 + b 𝒜'ᵀ 𝒜` in the fine generators. -/
theorem map_prodMap_id_zero_blockAction (𝒟 : Matrix κ κ R) (𝒜 𝒜' : Matrix μ κ R) (b : R)
    (φ φ' : μ → N) :
    map ((LinearMap.id : (κ ×ₗ Fin 2 → R) →ₗ[R] κ ×ₗ Fin 2 → R).prodMap (0 : N →ₗ[R] N))
        (blockAction 𝒟 𝒜 𝒜' b φ φ') =
      map (LinearMap.inl R (κ ×ₗ Fin 2 → R) N) (gaussianForm (𝒟 + b • (𝒜'ᵀ * 𝒜))) := by
  obtain ⟨F, hF⟩ : ∃ F : (κ ×ₗ Fin 2 → R) × N →ₗ[R] (κ ×ₗ Fin 2 → R) × N,
      F = (LinearMap.id : (κ ×ₗ Fin 2 → R) →ₗ[R] κ ×ₗ Fin 2 → R).prodMap (0 : N →ₗ[R] N) :=
    ⟨_, rfl⟩
  have h0 (y : N) : F (LinearMap.inr R (κ ×ₗ Fin 2 → R) N y) = 0 := by
    rw [hF]
    simp
  have hl : F ∘ₗ LinearMap.inl R (κ ×ₗ Fin 2 → R) N = LinearMap.inl R (κ ×ₗ Fin 2 → R) N := by
    rw [hF]
    exact LinearMap.ext fun _ ↦ by simp
  have hinr (y : N) : map F (ι R (LinearMap.inr R (κ ×ₗ Fin 2 → R) N y)) = 0 := by
    rw [map_apply_ι, h0, LinearMap.map_zero]
  have e3 : map (F ∘ₗ LinearMap.inr R (κ ×ₗ Fin 2 → R) N)
      (-(b • ∑ z, ι R (φ' z) * ι R (φ z))) = 0 := by
    simp only [map_neg, map_smul, map_sum, map_mul, map_apply_ι, LinearMap.comp_apply, h0,
      LinearMap.map_zero, mul_zero, Finset.sum_const_zero, smul_zero, neg_zero]
  rw [← hF, blockAction_eq, map_add, map_add, map_add, map_map_apply, hl, map_map_apply, e3,
    add_zero]
  simp only [map_sum, map_mul, hinr, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]

/-- **The scalar part of the Gaussian block integral is `det (𝒟 + b 𝒜'ᵀ 𝒜)`**, for every
matrix `𝒟`, every pair of block maps, every `b` and all external fields: no invertibility is
assumed. -/
theorem algebraMapInv_berezinPartial_exp_blockAction [Algebra ℚ R]
    [Module ℚ (ExteriorAlgebra R N)] [Module ℚ (ExteriorAlgebra R ((κ ×ₗ Fin 2 → R) × N))]
    (𝒟 : Matrix κ κ R) (𝒜 𝒜' : Matrix μ κ R) (b : R) (φ φ' : μ → N) :
    algebraMapInv (berezinPartial (Pi.basisFun R (κ ×ₗ Fin 2))
        (IsNilpotent.exp (blockAction 𝒟 𝒜 𝒜' b φ φ'))) = (𝒟 + b • (𝒜'ᵀ * 𝒜)).det := by
  rw [← algebraMapInv_map (0 : N →ₗ[R] N), map_berezinPartial,
    IsNilpotent.map_exp (isNilpotent_blockAction 𝒟 𝒜 𝒜' b φ φ'),
    map_prodMap_id_zero_blockAction, ← IsNilpotent.map_exp (isNilpotent_gaussianForm _),
    berezinPartial_map_inl, berezin_exp_gaussianForm]
  simp

end ExteriorAlgebra

/-! ### Axiom guards -/

/-- info:
'ExteriorAlgebra.map_prodMap_id_zero_blockAction'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ExteriorAlgebra.map_prodMap_id_zero_blockAction

/-- info:
'ExteriorAlgebra.algebraMapInv_berezinPartial_exp_blockAction'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ExteriorAlgebra.algebraMapInv_berezinPartial_exp_blockAction
