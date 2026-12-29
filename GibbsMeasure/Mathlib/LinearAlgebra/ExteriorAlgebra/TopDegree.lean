/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.CoeffRestrict
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ReflectionPositivity

/-!
# The top exterior power sees only the scalar part

Let `M` be a free module with a finite ordered basis `b : Basis I R M`. Every element of positive
degree annihilates the top exterior power `⋀^{card I} M`, so an element `a` of the exterior algebra
acts on it through its augmentation (scalar part) `algebraMapInv a`.

* `ExteriorAlgebra.mul_eq_algebraMapInv_smul_of_mem_exteriorPower`: `a * t = algebraMapInv a • t`
  for `t ∈ ⋀^{card I} M`.
* `ExteriorAlgebra.berezin_mul_gaussianForm_pow_card`: for `m` modes (generators `κ ×ₗ Fin 2`,
  `m = card κ`), `∫ a (-ψ̄ D ψ)^m = algebraMapInv a · m! · det D`; with
  `berezin_gaussian_pow_card` this is the top coefficient of a Gaussian integral against `a`.
-/

@[expose] public section

open Module Finset

namespace ExteriorAlgebra

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- **The top exterior power absorbs all but the scalar part**: for a basis `b` indexed by a
finite ordered type `I` and `t ∈ ⋀^{card I} M`, `a * t = algebraMapInv a • t` for every `a`.
Expanding `a` in the monomial basis, a monomial `b_s` with `s ≠ ∅` has degree `#s > 0`, so
`b_s * t` has degree `> card I` and vanishes (`eq_zero_of_mem_exteriorPower`); the coefficient of
`b_∅ = 1` is `algebraMapInv a` (`repr_empty_eq_algebraMapInv`). -/
theorem mul_eq_algebraMapInv_smul_of_mem_exteriorPower {I : Type*} [Fintype I] [LinearOrder I]
    (b : Basis I R M) {t : ExteriorAlgebra R M} (ht : t ∈ ⋀[R]^(Fintype.card I) M)
    (a : ExteriorAlgebra R M) : a * t = algebraMapInv a • t := by
  conv_lhs => rw [← b.ExteriorAlgebra.sum_repr a]
  rw [Finset.sum_mul, Finset.sum_eq_single (∅ : Finset I)]
  · rw [basis_empty b, smul_mul_assoc, one_mul, repr_empty_eq_algebraMapInv]
  · intro s _ hs
    have hb : b.ExteriorAlgebra s ∈ ⋀[R]^(s.card) M := by
      simpa using map_basis_mem_exteriorPower b LinearMap.id s
    have hcard : Fintype.card I < s.card + Fintype.card I := by
      have := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hs)
      omega
    rw [smul_mul_assoc, eq_zero_of_mem_exteriorPower b (SetLike.mul_mem_graded hb ht) hcard,
      smul_zero]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- **The Gaussian top power against an element** ([M] (2.1) at the top degree): for `m = card κ`
modes, generators `ψᵢ = e (i, 0)`, `ψ̄ᵢ = e (i, 1)` of `κ ×ₗ Fin 2 → R` and `D : Matrix κ κ R`,
`∫ a (-ψ̄ D ψ)^m = algebraMapInv a · m! · det D` for every `a`
(`mul_eq_algebraMapInv_smul_of_mem_exteriorPower`, `berezin_gaussian_pow_card`). -/
theorem berezin_mul_gaussianForm_pow_card {κ : Type*} [Fintype κ] [LinearOrder κ]
    (a : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)) (D : Matrix κ κ R) :
    berezin (Pi.basisFun R (κ ×ₗ Fin 2)) (a * gaussianForm D ^ Fintype.card κ) =
      algebraMapInv a * ((Fintype.card κ).factorial * D.det) := by
  have hcard : Fintype.card (κ ×ₗ Fin 2) = Fintype.card κ * 2 := by simp
  have hG : gaussianForm D ^ Fintype.card κ ∈
      ⋀[R]^(Fintype.card (κ ×ₗ Fin 2)) (κ ×ₗ Fin 2 → R) := by
    rw [hcard, ← smul_eq_mul]
    exact SetLike.pow_mem_graded _ (gaussianForm_mem_exteriorPower D)
  have hpow := berezin_gaussian_pow_card (Pi.basisFun R (κ ×ₗ Fin 2))
    (Pi.basisFun R (κ ×ₗ Fin 2)) D
  rw [Basis.det_self, mul_one] at hpow
  rw [mul_eq_algebraMapInv_smul_of_mem_exteriorPower (Pi.basisFun R (κ ×ₗ Fin 2)) hG a,
    map_smul, smul_eq_mul]
  congr 1
  simpa only [gaussianForm, Pi.basisFun_apply] using hpow

end ExteriorAlgebra
