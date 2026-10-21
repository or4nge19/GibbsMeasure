/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.Berezin

/-!
# Slab matrices of a Grassmann chain and their composition through an insertion

Let the generators of a Grassmann algebra split into two consecutive blocks, a lower slab `M₁`
and an upper slab `M₂`, and let `θ_J ∈ Λ(M₁)` and `ζ_K ∈ Λ(M₂)` be two families of elements on
either side of the cut between them (in a transfer-matrix construction: the reflected and the
direct monomials of the crossing modes at a mirror). An even matrix `Υ` is **inserted** at the
cut as `Ins[Υ] = ∑_{K, J} Υ_{K J} θ_J ζ_K` (`insertAtCut`; row on the upper side, column on the
lower side). For families `α_I ∈ Λ(M₁)` at the lower end and `β_{I''} ∈ Λ(M₂)` at the upper end,
the **slab matrices** of `x ∈ Λ(M₁)` and `y ∈ Λ(M₂)` are
`𝔑₁[x]_{J I} = ∫ α_I x θ_J` and `𝔑₂[y]_{I'' K} = ∫ ζ_K y β_{I''}` (`slabMatrix`).

* `berezin_map_mul_insertAtCut_mul_map` (the composition law): the integral of the chain through
  the insertion is the matrix product, `∫ α_I x Ins[Υ] y β_{I''} = (𝔑₂[y] Υ 𝔑₁[x])_{I'' I}`.
  It is Berezin–Fubini (`berezin_map_mul_map`) term by term: the two brackets
  `α_I x θ_J` and `ζ_K y β_{I''}` live on disjoint blocks of generators.

## References

* [M] the lattice field-strength Osterwalder–Schrader manuscript of the paper host: Definition 7.9,
  Lemma 7.10 (7.8), Proposition 7.20.
-/

@[expose] public section

open Module

namespace ExteriorAlgebra

variable {R M M₁ M₂ ι₁ ι₂ : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
  [Fintype ι₁] [LinearOrder ι₁] [Fintype ι₂] [LinearOrder ι₂]

/-- **The insertion of a matrix at the cut between two slabs**,
`Ins[Υ] = ∑_{K, J} Υ_{K J} θ_J ζ_K`, with `θ_J` in the lower and `ζ_K` in the upper slab. -/
noncomputable def insertAtCut {J K : Type*} [Fintype J] [Fintype K] (f₁ : M₁ →ₗ[R] M)
    (f₂ : M₂ →ₗ[R] M) (θ : J → ExteriorAlgebra R M₁) (ζ : K → ExteriorAlgebra R M₂)
    (Υ : Matrix K J R) : ExteriorAlgebra R M :=
  ∑ k, ∑ j, Υ k j • (map f₁ (θ j) * map f₂ (ζ k))

/-- **The slab matrix** `𝔑[x]_{J I} = ∫ α_I x θ_J` of an element `x` of a slab, between the
families `α` at its lower and `θ` at its upper end. -/
noncomputable def slabMatrix {I J : Type*} {ι : Type*} [Fintype ι] [LinearOrder ι] {N : Type*}
    [AddCommGroup N] [Module R N] (b : Basis ι R N) (α : I → ExteriorAlgebra R N)
    (θ : J → ExteriorAlgebra R N) (x : ExteriorAlgebra R N) : Matrix J I R :=
  Matrix.of fun j i ↦ berezin b (α i * x * θ j)

/-- **The composition law of slab matrices through an insertion** ([M] Lemma 7.10, (7.8)): with
the generators of `M₁` listed before those of `M₂`,
`∫ α_I x Ins[Υ] y β_{I''} = (𝔑₂[y] Υ 𝔑₁[x])_{I'' I}`, where `𝔑₁[x]_{J I} = ∫ α_I x θ_J` and
`𝔑₂[y]_{I'' K} = ∫ ζ_K y β_{I''}`. -/
theorem berezin_map_mul_insertAtCut_mul_map {I I' J K : Type*} [Fintype J] [Fintype K]
    (b : Basis (ι₁ ⊕ₗ ι₂) R M) (b₁ : Basis ι₁ R M₁) (b₂ : Basis ι₂ R M₂) {f₁ : M₁ →ₗ[R] M}
    {f₂ : M₂ →ₗ[R] M} (h₁ : ∀ i, f₁ (b₁ i) = b (toLex (.inl i)))
    (h₂ : ∀ j, f₂ (b₂ j) = b (toLex (.inr j))) (α : I → ExteriorAlgebra R M₁)
    (θ : J → ExteriorAlgebra R M₁) (ζ : K → ExteriorAlgebra R M₂) (β : I' → ExteriorAlgebra R M₂)
    (x : ExteriorAlgebra R M₁) (y : ExteriorAlgebra R M₂) (Υ : Matrix K J R) (i : I) (i' : I') :
    berezin b (map f₁ (α i * x) * insertAtCut f₁ f₂ θ ζ Υ * map f₂ (y * β i')) =
      (slabMatrix b₂ ζ β y * Υ * slabMatrix b₁ α θ x) i' i := by
  simp only [insertAtCut, Finset.mul_sum, Finset.sum_mul, Matrix.mul_apply, slabMatrix,
    Matrix.of_apply, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul]
  have hprod : map f₁ (α i * x) * (map f₁ (θ j) * map f₂ (ζ k)) * map f₂ (y * β i') =
      map f₁ (α i * x * θ j) * map f₂ (ζ k * (y * β i')) := by
    simp only [map_mul, mul_assoc]
  rw [hprod, berezin_map_mul_map b b₁ b₂ h₁ h₂, ← mul_assoc (ζ k) y]
  ring

end ExteriorAlgebra
