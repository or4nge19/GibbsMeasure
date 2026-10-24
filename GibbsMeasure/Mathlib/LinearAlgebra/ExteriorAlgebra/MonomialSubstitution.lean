/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.WeightedNorm
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.FieldReplacement
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.CoeffRestrict

/-!
# Monomial substitutions of the generators of a Grassmann algebra

A **monomial substitution** sends each generator `e_i` of the Grassmann algebra of `I → R` to a
multiple `λ_i e_{σ i}` of a generator, `σ : I ≃ J` a bijection (`monomialSubst σ λ`). The
lattice symmetries of [RN1] act this way on the fermion generators: they permute the sites, and the
spin matrices `γ₁, γ₂, γ₃, γ₅` are monomial in the Dirac basis. A monomial substitution maps every
basis monomial to a multiple of a basis monomial (`map_monomialSubst_basis`), so the coefficient of
`e_{σ S}` in the image is a fixed multiple of the coefficient of `e_S`
(`exists_repr_map_monomialSubst`): the coefficients of the image of a covariant element are read
from those of the element.

Mathlib's `ExteriorAlgebra.map` of the linear substitution and the ordered basis
`Module.Basis.ExteriorAlgebra` with `basis_mul_of_disjoint` are used. A monomial substitution
commutes with the restrictions to corresponding sets of monomials
(`coeffRestrict_map_monomialSubst`).

## References

* [RN1] *Relevant extraction and contraction of local interactions* (`RNM1.tex` of the paper
  host), §2.2 (the generator actions) and the proof of Proposition 3.1.
-/

@[expose] public section

open Finset

namespace ExteriorAlgebra

variable {R I J : Type*} [CommRing R] [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]

/-- **The monomial substitution** `e_i ↦ λ_i e_{σ i}` of the generators. -/
def monomialSubst (σ : I ≃ J) (lam : I → R) : (I → R) →ₗ[R] (J → R) where
  toFun v j := lam (σ.symm j) * v (σ.symm j)
  map_add' v w := funext fun j ↦ by simp [mul_add]
  map_smul' c v := funext fun j ↦ by simp [mul_left_comm]

theorem monomialSubst_basisFun (σ : I ≃ J) (lam : I → R) (i : I) :
    monomialSubst σ lam (Pi.basisFun R I i) = lam i • Pi.basisFun R J (σ i) := by
  classical
  funext j
  simp only [monomialSubst, LinearMap.coe_mk, AddHom.coe_mk, Pi.basisFun_apply, Pi.smul_apply,
    Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases h : j = σ i
  · subst h
    simp
  · have h' : σ.symm j ≠ i := by rintro rfl; simp at h
    simp [h, h']

/-- **A monomial substitution maps a basis monomial to a multiple of a basis monomial.** -/
theorem map_monomialSubst_basis (σ : I ≃ J) (lam : I → R) (S : Finset I) :
    ∃ u : R, map (monomialSubst σ lam) ((Pi.basisFun R I).ExteriorAlgebra S) =
      u • (Pi.basisFun R J).ExteriorAlgebra (S.map σ.toEmbedding) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by simp [basis_empty]⟩
  | insert k S hk ih =>
    obtain ⟨u, hu⟩ := ih
    have hdisj : Disjoint ({k} : Finset I) S := Finset.disjoint_singleton_left.2 hk
    obtain ⟨s₁, hs₁⟩ : ∃ s₁ : ℤˣ, (Pi.basisFun R I).ExteriorAlgebra {k} *
        (Pi.basisFun R I).ExteriorAlgebra S =
          s₁ • (Pi.basisFun R I).ExteriorAlgebra (({k} : Finset I).disjUnion S hdisj) :=
      ⟨_, basis_mul_of_disjoint _ (Set.powersetCard.ofCard (rfl : ({k} : Finset I).card = _))
        (Set.powersetCard.ofCard (rfl : S.card = S.card)) hdisj⟩
    have hdisj' : Disjoint ({σ k} : Finset J) (S.map σ.toEmbedding) := by
      rw [Finset.disjoint_singleton_left, Finset.mem_map_equiv, Equiv.symm_apply_apply]
      exact hk
    obtain ⟨s₂, hs₂⟩ : ∃ s₂ : ℤˣ, (Pi.basisFun R J).ExteriorAlgebra {σ k} *
        (Pi.basisFun R J).ExteriorAlgebra (S.map σ.toEmbedding) =
          s₂ • (Pi.basisFun R J).ExteriorAlgebra
            (({σ k} : Finset J).disjUnion (S.map σ.toEmbedding) hdisj') :=
      ⟨_, basis_mul_of_disjoint _ (Set.powersetCard.ofCard (rfl : ({σ k} : Finset J).card = _))
        (Set.powersetCard.ofCard (rfl : (S.map σ.toEmbedding).card = _)) hdisj'⟩
    rw [Finset.disjUnion_eq_union, Finset.singleton_union] at hs₁ hs₂
    have hins : (insert k S).map σ.toEmbedding = insert (σ k) (S.map σ.toEmbedding) := by
      simp [Finset.map_insert]
    refine ⟨((s₁ : ℤ) : R) * lam k * u * ((s₂ : ℤ) : R), ?_⟩
    have hs₁' : (Pi.basisFun R I).ExteriorAlgebra (insert k S) =
        ((s₁ : ℤ) : R) • ((Pi.basisFun R I).ExteriorAlgebra {k} *
          (Pi.basisFun R I).ExteriorAlgebra S) := by
      rw [hs₁, Units.smul_def, ← Int.cast_smul_eq_zsmul R, smul_smul, ← Int.cast_mul,
        ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one, one_smul]
    rw [hs₁', map_smul, map_mul, hu, ← ι_eq_basis_singleton, map_apply_ι,
      monomialSubst_basisFun, map_smul, ι_eq_basis_singleton, mul_smul_comm, smul_mul_assoc, hs₂,
      Units.smul_def, ← Int.cast_smul_eq_zsmul R, hins]
    simp only [smul_smul]
    ring_nf

/-- **A diagonal substitution scales each basis monomial by the product of its factors**:
`e_i ↦ λ_i e_i` sends `e_S` to `(∏_{i ∈ S} λ_i) e_S`. -/
theorem map_monomialSubst_refl_basis (lam : I → R) (S : Finset I) :
    map (monomialSubst (Equiv.refl I) lam) ((Pi.basisFun R I).ExteriorAlgebra S) =
      (∏ i ∈ S, lam i) • (Pi.basisFun R I).ExteriorAlgebra S := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [basis_empty]
  | insert k S hk ih =>
    have hdisj : Disjoint ({k} : Finset I) S := Finset.disjoint_singleton_left.2 hk
    obtain ⟨s₁, hs₁⟩ : ∃ s₁ : ℤˣ, (Pi.basisFun R I).ExteriorAlgebra {k} *
        (Pi.basisFun R I).ExteriorAlgebra S =
          s₁ • (Pi.basisFun R I).ExteriorAlgebra (({k} : Finset I).disjUnion S hdisj) :=
      ⟨_, basis_mul_of_disjoint _ (Set.powersetCard.ofCard (rfl : ({k} : Finset I).card = _))
        (Set.powersetCard.ofCard (rfl : S.card = S.card)) hdisj⟩
    rw [Finset.disjUnion_eq_union, Finset.singleton_union] at hs₁
    have hs₁' : (Pi.basisFun R I).ExteriorAlgebra (insert k S) =
        ((s₁ : ℤ) : R) • ((Pi.basisFun R I).ExteriorAlgebra {k} *
          (Pi.basisFun R I).ExteriorAlgebra S) := by
      rw [hs₁, Units.smul_def, ← Int.cast_smul_eq_zsmul R, smul_smul, ← Int.cast_mul,
        ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one, one_smul]
    rw [hs₁', map_smul, map_mul, ih, ← ι_eq_basis_singleton, map_apply_ι,
      monomialSubst_basisFun, map_smul, Equiv.refl_apply, smul_mul_smul_comm,
      Finset.prod_insert hk, smul_comm]

/-- **The coefficients of the image of a monomial substitution**: there are scalars `c S` with
`(map f x)_{σ S} = c S · x_S` for every `x`. -/
theorem exists_repr_map_monomialSubst (σ : I ≃ J) (lam : I → R) :
    ∃ c : Finset I → R, ∀ (x : ExteriorAlgebra R (I → R)) (S : Finset I),
      (Pi.basisFun R J).ExteriorAlgebra.repr (map (monomialSubst σ lam) x)
          (S.map σ.toEmbedding) = c S * (Pi.basisFun R I).ExteriorAlgebra.repr x S := by
  classical
  have := Fintype.ofFinite I
  choose u hu using map_monomialSubst_basis σ lam
  refine ⟨u, fun x S ↦ ?_⟩
  conv_lhs => rw [← (Pi.basisFun R I).ExteriorAlgebra.sum_repr x]
  rw [map_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finset.sum_eq_single S (fun T _ hT ↦ ?_) (by simp)]
  · rw [map_smul, hu, smul_smul, map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
      Finsupp.single_eq_same, smul_eq_mul, mul_one, mul_comm]
  · rw [map_smul, hu, smul_smul, map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
      Finsupp.single_apply, ite_eq_right_iff.2 fun h ↦ absurd (Finset.map_injective _ h) hT,
      smul_zero]

/-- **A change of the coefficient ring fixes the basis monomials.** -/
theorem mapRingHom_basis {S : Type*} [CommRing S] (τ : R →+* S) (T : Finset I) :
    mapRingHom τ ((Pi.basisFun R I).ExteriorAlgebra T) = (Pi.basisFun S I).ExteriorAlgebra T := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [basis_empty]
  | insert k T hk ih =>
    have hdisj : Disjoint ({k} : Finset I) T := Finset.disjoint_singleton_left.2 hk
    obtain ⟨u, hR, hS⟩ : ∃ u : ℤˣ, (Pi.basisFun R I).ExteriorAlgebra {k} *
        (Pi.basisFun R I).ExteriorAlgebra T =
          u • (Pi.basisFun R I).ExteriorAlgebra (({k} : Finset I).disjUnion T hdisj) ∧
        (Pi.basisFun S I).ExteriorAlgebra {k} * (Pi.basisFun S I).ExteriorAlgebra T =
          u • (Pi.basisFun S I).ExteriorAlgebra (({k} : Finset I).disjUnion T hdisj) :=
      ⟨_, basis_mul_of_disjoint (Pi.basisFun R I)
        (Set.powersetCard.ofCard (rfl : ({k} : Finset I).card = _))
        (Set.powersetCard.ofCard (rfl : T.card = T.card)) hdisj,
        basis_mul_of_disjoint (Pi.basisFun S I)
        (Set.powersetCard.ofCard (rfl : ({k} : Finset I).card = _))
        (Set.powersetCard.ofCard (rfl : T.card = T.card)) hdisj⟩
    rw [Finset.disjUnion_eq_union, Finset.singleton_union] at hR hS
    have hR' : (Pi.basisFun R I).ExteriorAlgebra (insert k T) = ((u : ℤ) : R) •
        ((Pi.basisFun R I).ExteriorAlgebra {k} * (Pi.basisFun R I).ExteriorAlgebra T) := by
      rw [hR, Units.smul_def, ← Int.cast_smul_eq_zsmul R, smul_smul, ← Int.cast_mul,
        ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one, one_smul]
    have hS' : (Pi.basisFun S I).ExteriorAlgebra (insert k T) = ((u : ℤ) : S) •
        ((Pi.basisFun S I).ExteriorAlgebra {k} * (Pi.basisFun S I).ExteriorAlgebra T) := by
      rw [hS, Units.smul_def, ← Int.cast_smul_eq_zsmul S, smul_smul, ← Int.cast_mul,
        ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one, one_smul]
    rw [hR', hS', mapRingHom_smul, map_mul, ih, map_intCast, ← ι_eq_basis_singleton,
      mapRingHom_ι_basisFun, ι_eq_basis_singleton]

/-- **The coefficients after a change of the coefficient ring.** -/
theorem repr_mapRingHom {S : Type*} [CommRing S] (τ : R →+* S) (x : ExteriorAlgebra R (I → R))
    (T : Finset I) :
    (Pi.basisFun S I).ExteriorAlgebra.repr (mapRingHom τ x) T =
      τ ((Pi.basisFun R I).ExteriorAlgebra.repr x T) := by
  classical
  have := Fintype.ofFinite I
  conv_lhs => rw [← (Pi.basisFun R I).ExteriorAlgebra.sum_repr x]
  rw [map_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finset.sum_eq_single T (fun U _ hU ↦ ?_) (by simp)]
  · rw [mapRingHom_smul, mapRingHom_basis, map_smul, Module.Basis.repr_self,
      Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  · rw [mapRingHom_smul, mapRingHom_basis, map_smul, Module.Basis.repr_self,
      Finsupp.smul_apply, Finsupp.single_apply, ite_eq_right_iff.2 fun h ↦ absurd h hU,
      smul_zero]

/-- **A monomial substitution carries a restriction to monomials to the image restriction**: if
`p' (σ S) ↔ p S`, then `(map f x)|_{p'} = map f (x|_p)`. -/
theorem coeffRestrict_map_monomialSubst (σ : I ≃ J) (lam : I → R) (p : Finset I → Prop)
    [DecidablePred p] (p' : Finset J → Prop) [DecidablePred p']
    (hp : ∀ S, p' (S.map σ.toEmbedding) ↔ p S) (x : ExteriorAlgebra R (I → R)) :
    coeffRestrict (Pi.basisFun R J) p' (map (monomialSubst σ lam) x) =
      map (monomialSubst σ lam) (coeffRestrict (Pi.basisFun R I) p x) := by
  classical
  have := Fintype.ofFinite I
  have := Fintype.ofFinite J
  have h : (coeffRestrict (Pi.basisFun R J) p').comp (map (monomialSubst σ lam)).toLinearMap =
      (map (monomialSubst σ lam)).toLinearMap.comp (coeffRestrict (Pi.basisFun R I) p) := by
    refine (Pi.basisFun R I).ExteriorAlgebra.ext fun S ↦ ?_
    obtain ⟨u, hu⟩ := map_monomialSubst_basis σ lam S
    simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply, hu, map_smul,
      coeffRestrict_basis, hp S]
    split_ifs
    · rw [hu]
    · rw [map_zero, smul_zero]
  exact LinearMap.congr_fun h x

end ExteriorAlgebra
