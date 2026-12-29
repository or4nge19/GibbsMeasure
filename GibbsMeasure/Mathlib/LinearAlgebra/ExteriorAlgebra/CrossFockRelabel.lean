/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.CrossFock
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.HalfSlabRelabel

/-!
# Crossing Fock matrices under a relabeling of the lower modes

Placing the lower crossing modes through a relabeling `Ψ` of the modes, `L ∘ Ψ`, reorders the
monomial of a set `I` of modes into the monomial of `Ψ(I)` up to the mode sign
`s(I) = ±1` (`ExteriorAlgebra.relabelSign`): `crossLoMonomial_comp`. Hence the crossing Fock
matrix with the relabeled placement has the columns of the original one, relabeled and signed:
`𝔑_{U, L ∘ Ψ}[x](I, I') = s(I') 𝔑_{U, L}[x](I, Ψ(I'))` (`crossFock_comp_right`). This is the
translation of the modes of the upper level of a slab whose step is moved along the mirrors
([LP1] `eq:slab-operator-rules`, the signs `s_v`).

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex`), §4.2,
  `eq:slab-operator-rules`.
-/

@[expose] public section

open Module

namespace ExteriorAlgebra

variable {R : Type*} [CommRing R] {κ : Type*} [LinearOrder κ] {M M' : Type*}
  [LinearOrder M] [LinearOrder M'] [Finite M']

omit [LinearOrder M'] [Finite M'] in
/-- The lower generator placed through a relabeling is the lower generator of the relabeled
mode. -/
theorem crossLower_comp (L : M' → κ) (Ψ : M' ≃ M') (q : M' ×ₗ Fin 2) :
    crossLower (R := R) (L ∘ Ψ) q = crossLower L (modeRelabel Ψ q) :=
  rfl

/-- **The lower monomial placed through a relabeling** is the signed lower monomial of the
relabeled modes. -/
theorem crossLoMonomial_comp (L : M' → κ) (Ψ : M' ≃ M') (I : Finset (M' ×ₗ Fin 2)) :
    crossLoMonomial (R := R) (L ∘ Ψ) I =
      ((relabelSign R Ψ I : ℤ) : ℤ) • crossLoMonomial L (I.map (modeRelabel Ψ).toEmbedding) := by
  classical
  have := Fintype.ofFinite M'
  let f : (M' ×ₗ Fin 2 → R) →ₗ[R] (κ ×ₗ Fin 2 → R) :=
    (Pi.basisFun R (M' ×ₗ Fin 2)).constr R fun q ↦ crossLower L q
  have hf : ∀ q, f (upGenerator q) = crossLower L q := fun q ↦ by
    simp only [f, upGenerator]
    rw [← Pi.basisFun_apply, Basis.constr_basis]
  have hmono : ∀ J : Finset (M' ×ₗ Fin 2),
      map f (upMonomial J) = crossLoMonomial (R := R) L J := fun J ↦ by
    simp only [upMonomial, crossLoMonomial, map_list_prod, List.map_map, Function.comp_def,
      map_apply_ι, hf]
  have h := congrArg (map f) (map_relabel_upMonomial (R := R) Ψ I)
  rw [map_zsmul, hmono, ← AlgHom.comp_apply, map_comp_map] at h
  rw [← h]
  simp only [upMonomial, crossLoMonomial, map_list_prod, List.map_map, Function.comp_def,
    map_apply_ι, LinearMap.comp_apply, LinearEquiv.coe_coe, relabel_upGenerator, hf]
  rfl

variable [Fintype κ]

/-- **The crossing Fock matrix with the lower modes placed through a relabeling** has the
relabeled columns with the mode signs: `𝔑_{U, L ∘ Ψ}[x](I, I') = s(I') 𝔑_{U, L}[x](I, Ψ(I'))`. -/
theorem crossFock_comp_right (U : M → κ) (L : M' → κ) (Ψ : M' ≃ M')
    (x : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)) (I : Finset (M ×ₗ Fin 2))
    (I' : Finset (M' ×ₗ Fin 2)) :
    crossFock U (L ∘ Ψ) x I I' =
      ((relabelSign R Ψ I' : ℤ) : R) * crossFock U L x I (I'.map (modeRelabel Ψ).toEmbedding) := by
  rw [crossFock_apply, crossFock_apply, crossLoMonomial_comp, map_zsmul, mul_smul_comm,
    map_zsmul, zsmul_eq_mul]

end ExteriorAlgebra
