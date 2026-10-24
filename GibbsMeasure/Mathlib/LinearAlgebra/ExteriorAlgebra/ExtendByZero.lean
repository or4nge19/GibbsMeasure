/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ContractionNatural
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.MonomialSubstitution
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ReflectionPositivity

/-!
# The Grassmann algebra along an injection of the generators

An injection `g : I → J` of the indices extends coordinate vectors by zero
(`Function.ExtendByZero.linearMap`), and so maps the Grassmann algebra of `I → R` into that of
`J → R`. It maps a basis monomial `e_S` to a multiple of the basis monomial `e_{g S}`
(`map_extendByZero_basis`), and the Gaussian form of a matrix to the Gaussian form of its
extension by zero along the induced injection of `κ ×ₗ Fin 2`
(`map_extendByZero_gaussianForm`).

Searched (pin `d13f23b7`): `Mathlib/LinearAlgebra/ExteriorAlgebra/*`,
`Mathlib/LinearAlgebra/CliffordAlgebra/*`; Mathlib has `ExteriorAlgebra.map` and the ordered basis
`Module.Basis.ExteriorAlgebra`, but no behaviour of the basis under maps of the generators.
-/

@[expose] public section

open Finset

namespace ExteriorAlgebra

variable {R : Type*} [CommRing R]

section Basis

variable {I J : Type*} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J] {g : I → J}

/-- **An injection of the generators maps a basis monomial to a multiple of a basis
monomial.** -/
theorem map_extendByZero_basis (hg : Function.Injective g) (S : Finset I) :
    ∃ u : R, map (Function.ExtendByZero.linearMap R g) ((Pi.basisFun R I).ExteriorAlgebra S) =
      u • (Pi.basisFun R J).ExteriorAlgebra (S.map ⟨g, hg⟩) := by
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
    have hdisj' : Disjoint ({g k} : Finset J) (S.map ⟨g, hg⟩) := by
      rw [Finset.disjoint_singleton_left, Finset.mem_map]
      rintro ⟨k', hk', h⟩
      exact hk (hg h ▸ hk')
    obtain ⟨s₂, hs₂⟩ : ∃ s₂ : ℤˣ, (Pi.basisFun R J).ExteriorAlgebra {g k} *
        (Pi.basisFun R J).ExteriorAlgebra (S.map ⟨g, hg⟩) =
          s₂ • (Pi.basisFun R J).ExteriorAlgebra
            (({g k} : Finset J).disjUnion (S.map ⟨g, hg⟩) hdisj') :=
      ⟨_, basis_mul_of_disjoint _ (Set.powersetCard.ofCard (rfl : ({g k} : Finset J).card = _))
        (Set.powersetCard.ofCard (rfl : (S.map ⟨g, hg⟩).card = _)) hdisj'⟩
    rw [Finset.disjUnion_eq_union, Finset.singleton_union] at hs₁ hs₂
    have hins : (insert k S).map ⟨g, hg⟩ = insert (g k) (S.map ⟨g, hg⟩) := by
      simp [Finset.map_insert]
    refine ⟨((s₁ : ℤ) : R) * u * ((s₂ : ℤ) : R), ?_⟩
    have hs₁' : (Pi.basisFun R I).ExteriorAlgebra (insert k S) =
        ((s₁ : ℤ) : R) • ((Pi.basisFun R I).ExteriorAlgebra {k} *
          (Pi.basisFun R I).ExteriorAlgebra S) := by
      rw [hs₁, Units.smul_def, ← Int.cast_smul_eq_zsmul R, smul_smul, ← Int.cast_mul,
        ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one, one_smul]
    rw [hs₁', map_smul, map_mul, hu, ← ι_eq_basis_singleton, map_apply_ι, Pi.basisFun_apply,
      extendByZero_single hg, ← Pi.basisFun_apply, ι_eq_basis_singleton, mul_smul_comm, hs₂,
      Units.smul_def, ← Int.cast_smul_eq_zsmul R, hins]
    simp only [smul_smul]
    ring_nf

end Basis

section Gaussian

variable {κ κ' : Type*} {g : κ → κ'}

/-- The injection of `κ ×ₗ Fin 2` induced by an injection of `κ`. -/
def lexMap (g : κ → κ') (q : κ ×ₗ Fin 2) : κ' ×ₗ Fin 2 :=
  toLex (g (ofLex q).1, (ofLex q).2)

theorem lexMap_injective (hg : Function.Injective g) : Function.Injective (lexMap g) := by
  intro q q' h
  have h' := congrArg ofLex h
  simp only [lexMap, ofLex_toLex, Prod.mk.injEq] at h'
  exact ofLex.injective (Prod.ext (hg h'.1) h'.2)

variable [Fintype κ] [LinearOrder κ] [Fintype κ'] [LinearOrder κ']

/-- **The Gaussian form of the extension by zero of a matrix**: if `D'` agrees with `D` on the
image of `g` and vanishes elsewhere, the Gaussian form of `D` is mapped to that of `D'`. -/
theorem map_extendByZero_gaussianForm (hg : Function.Injective g) (D : Matrix κ κ R)
    (D' : Matrix κ' κ' R) (hD : ∀ a b, D' (g a) (g b) = D a b)
    (hD' : ∀ a' b', D' a' b' ≠ 0 → a' ∈ Set.range g ∧ b' ∈ Set.range g) :
    map (Function.ExtendByZero.linearMap R (lexMap g)) (gaussianForm D) = gaussianForm D' := by
  rw [gaussianForm, gaussianForm, map_neg, map_sum]
  congr 1
  have hterm (a b : κ) : map (Function.ExtendByZero.linearMap R (lexMap g))
      (D a b • (ι R (Pi.single (toLex (a, 1)) 1 : κ ×ₗ Fin 2 → R) *
        ι R (Pi.single (toLex (b, 0)) 1 : κ ×ₗ Fin 2 → R))) =
      D' (g a) (g b) • (ι R (Pi.single (toLex (g a, 1)) 1 : κ' ×ₗ Fin 2 → R) *
        ι R (Pi.single (toLex (g b, 0)) 1 : κ' ×ₗ Fin 2 → R)) := by
    rw [map_smul, map_mul, map_apply_ι, map_apply_ι, extendByZero_single (lexMap_injective hg),
      extendByZero_single (lexMap_injective hg), hD]
    rfl
  simp only [map_sum, hterm]
  rw [← Fintype.sum_of_injective g hg _ _ ?_ fun a ↦ rfl]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    exact Fintype.sum_of_injective g hg _ _ (fun b' hb' ↦ by
      rw [show D' (g a) b' = 0 from by_contra fun h ↦ hb' (hD' _ _ h).2, zero_smul]) fun b ↦ rfl
  · intro a' ha'
    refine Finset.sum_eq_zero fun b' _ ↦ ?_
    rw [show D' a' b' = 0 from by_contra fun h ↦ ha' (hD' _ _ h).1, zero_smul]

/-- **A finite exponential series of a nilpotent Gaussian form** with coefficients in a ring `S`
carrying the complex constants (`L`) maps, under a homomorphism `σ` to `ℂ` fixing the constants,
to the exponential of the Gaussian form of the image matrix. -/
theorem mapRingHom_sum_smul_pow_gaussianForm {S : Type*} [CommRing S] (L : ℂ →+* S)
    (σ : S →+* ℂ) (hσ : σ.comp L = RingHom.id ℂ) (D : Matrix κ κ S) {K : ℕ}
    (hK : (-gaussianForm D) ^ K = 0) :
    mapRingHom σ (∑ i ∈ Finset.range K, L ((i.factorial : ℂ)⁻¹) • (-gaussianForm D) ^ i) =
      IsNilpotent.exp (-gaussianForm (D.map σ)) := by
  have hY : mapRingHom σ (-gaussianForm D) = -gaussianForm (D.map σ) := by
    rw [map_neg, mapRingHom_gaussianForm]
  have hK' : (-gaussianForm (D.map σ)) ^ K = 0 := by
    have h0 := (congrArg (mapRingHom σ) hK).trans (map_zero _)
    rw [map_pow, hY] at h0
    exact h0
  rw [map_sum]
  refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) (IsNilpotent.exp_eq_sum hK').symm
  refine (mapRingHom_smul _ _ _).trans ?_
  refine Eq.trans ?_ (Rat.cast_smul_eq_qsmul ℂ _ _)
  refine congrArg₂ (· • ·) ?_ ((map_pow _ _ _).trans (congrArg (· ^ i) hY))
  rw [← RingHom.comp_apply, hσ, RingHom.id_apply]
  push_cast
  rfl

end Gaussian

end ExteriorAlgebra
