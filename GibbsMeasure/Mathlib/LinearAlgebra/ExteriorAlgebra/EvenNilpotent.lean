/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.CoeffRestrict
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.Nilpotent
public import Mathlib.LinearAlgebra.CliffordAlgebra.Even

/-!
# The coefficients of even elements and of powers in an exterior algebra

For a module `M` over a commutative ring `R` with a basis `b` indexed by a finite linearly ordered
type, an element of the exterior algebra is read in the ordered monomial basis `b_S`. An even
element has no coefficient on the sets of odd cardinality; an element without coefficients on the
sets of at most one generator has an `n`-th power without coefficients on the sets of fewer than
`2 n` generators. (Every element without scalar part is nilpotent, even or not, with or without a
basis: `ExteriorAlgebra.isNilpotent_of_algebraMapInv_eq_zero`, in
`GibbsMeasure/Mathlib/LinearAlgebra/ExteriorAlgebra/Nilpotent.lean`.) This file owns:

* `ExteriorAlgebra.basis_mem_exteriorPower_card`: the monomial `b_S` has degree `#S`;
* `ExteriorAlgebra.repr_eq_zero_of_mem_even_of_odd_card`: the coefficients of odd degree of an
  even element vanish;
* `ExteriorAlgebra.basis_repr_mul_apply`: the coefficients of a product, over a commutative ring
  (`ExteriorAlgebra.repr_mul_apply` is this statement over a normed field);
* `ExteriorAlgebra.repr_pow_eq_zero_of_card_lt`, `ExteriorAlgebra.isNilpotent_of_repr_eq_zero`:
  the powers of an element without coefficients of degree at most one;
* `ExteriorAlgebra.repr_eq_zero_of_mem_even_of_card_le_one`: an even element without scalar part
  has no coefficient of degree at most one.
-/

@[expose] public section

open Module Finset

namespace ExteriorAlgebra

variable {R M I : Type*} [CommRing R] [AddCommGroup M] [Module R M] [LinearOrder I]
  (b : Basis I R M)

/-- **A basis monomial `b_S` has degree `#S`.** -/
theorem basis_mem_exteriorPower_card (S : Finset I) : b.ExteriorAlgebra S ∈ ⋀[R]^S.card M := by
  have h := map_basis_mem_exteriorPower b (LinearMap.id : M →ₗ[R] M) S
  rwa [ExteriorAlgebra.map_id, AlgHom.id_apply] at h

/-- **The coefficients of odd degree of an even element vanish**: the even part is spanned by the
homogeneous elements of even degree, and a homogeneous element has no coefficient on the monomials
of another degree. -/
theorem repr_eq_zero_of_mem_even_of_odd_card {x : ExteriorAlgebra R M}
    (hx : x ∈ CliffordAlgebra.even (0 : QuadraticForm R M)) {T : Finset I} (hT : Odd T.card) :
    b.ExteriorAlgebra.repr x T = 0 := by
  have hx' : x ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R M) 0 := hx
  rw [CliffordAlgebra.evenOdd] at hx'
  refine Submodule.iSup_induction (motive := fun y ↦ b.ExteriorAlgebra.repr y T = 0) _ hx'
    (fun j y hy ↦ ?_) (by simp)
    (fun y z (hy : b.ExteriorAlgebra.repr y T = 0) (hz : b.ExteriorAlgebra.repr z T = 0) ↦ by
      rw [map_add, Finsupp.add_apply, hy, hz, add_zero])
  refine basis_repr_eq_zero_of_mem_exteriorPower b (n := (j : ℕ)) hy fun h ↦ ?_
  have h1 := hT.natCast_zmod_two
  rw [h, j.2] at h1
  exact absurd h1 (by decide)

/-- **The coefficients of a product** over a commutative ring:
`(x y)_S = ∑_{A, B} x_A y_B (b_A b_B)_S`. -/
theorem basis_repr_mul_apply [Fintype I] (x y : ExteriorAlgebra R M) (S : Finset I) :
    b.ExteriorAlgebra.repr (x * y) S = ∑ A, ∑ B, b.ExteriorAlgebra.repr x A *
      b.ExteriorAlgebra.repr y B * b.ExteriorAlgebra.repr (b.ExteriorAlgebra A *
        b.ExteriorAlgebra B) S := by
  conv_lhs => rw [← b.ExteriorAlgebra.sum_repr x, ← b.ExteriorAlgebra.sum_repr y]
  simp only [sum_mul, mul_sum, smul_mul_smul_comm, map_sum, map_smul, Finsupp.coe_finsetSum,
    Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul]
  exact Finset.sum_comm

/-- **The powers of an element without coefficients of degree at most one**: if `y` has no
coefficient on the sets of at most one generator, then `y^n` has none on the sets of fewer than
`2 n` generators. -/
theorem repr_pow_eq_zero_of_card_lt [Finite I] {y : ExteriorAlgebra R M}
    (hy : ∀ S : Finset I, S.card ≤ 1 → b.ExteriorAlgebra.repr y S = 0) :
    ∀ (n : ℕ) (S : Finset I), S.card < 2 * n → b.ExteriorAlgebra.repr (y ^ n) S = 0
  | 0, S, h => absurd h (by omega)
  | n + 1, S, h => by
    have := Fintype.ofFinite I
    rw [pow_succ, basis_repr_mul_apply]
    refine Finset.sum_eq_zero fun S₁ _ ↦ Finset.sum_eq_zero fun S₂ _ ↦ ?_
    by_cases h₁ : S₁.card < 2 * n
    · rw [repr_pow_eq_zero_of_card_lt hy n S₁ h₁, zero_mul, zero_mul]
    · by_cases h₂ : S₂.card ≤ 1
      · rw [hy S₂ h₂, mul_zero, zero_mul]
      · have h0 := basis_repr_eq_zero_of_mem_exteriorPower b
          (SetLike.mul_mem_graded (A := fun i : ℕ ↦ ⋀[R]^i M)
            (basis_mem_exteriorPower_card b S₁) (basis_mem_exteriorPower_card b S₂)) (s := S)
          (by omega)
        rw [h0, mul_zero]

/-- **An element without coefficients of degree at most one is nilpotent.** -/
theorem isNilpotent_of_repr_eq_zero [Finite I] {y : ExteriorAlgebra R M}
    (hy : ∀ S : Finset I, S.card ≤ 1 → b.ExteriorAlgebra.repr y S = 0) : IsNilpotent y := by
  have := Fintype.ofFinite I
  refine ⟨Fintype.card I + 1, ?_⟩
  apply b.ExteriorAlgebra.repr.injective
  ext S
  rw [repr_pow_eq_zero_of_card_lt b hy (Fintype.card I + 1) S
    (by have := Finset.card_le_univ S; omega)]
  simp

/-- **An even element without scalar part has no coefficient of degree at most one.** -/
theorem repr_eq_zero_of_mem_even_of_card_le_one {x : ExteriorAlgebra R M}
    (hx : x ∈ CliffordAlgebra.even (0 : QuadraticForm R M)) (h0 : algebraMapInv x = 0)
    {S : Finset I} (hS : S.card ≤ 1) : b.ExteriorAlgebra.repr x S = 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hS with h | h
  · rw [Finset.card_eq_zero] at h
    rw [h, repr_empty_eq_algebraMapInv, h0]
  · exact repr_eq_zero_of_mem_even_of_odd_card b hx (by rw [h]; exact odd_one)

end ExteriorAlgebra
