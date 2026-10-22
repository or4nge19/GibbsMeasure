/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.ReducedDetMomentum

/-!
# The reduced determinant of the scalar Laplacian of `∏ᵢ ℤ/nᵢ` in momentum space

The characters of the discrete torus `∏ᵢ ℤ/nᵢ` with arbitrary sides `nᵢ` are the
`x ↦ ∏_μ e^{2πi p_μ x_μ / n_μ}`, `p ∈ ∏ᵢ ℤ/nᵢ` (`ZMod.piAddCharEquiv`, an isomorphism of groups).
At the unit steps the character `p` takes the value `e^{2πi p_μ / n_μ}`, so the eigenvalue of the
scalar Laplacian at `p` is `∑_μ 4 sin²(π p_μ / n_μ)`, and

  `det′Δ₀ = ∏_{p ≠ 0} ∑_μ 4 sin²(π p_μ / n_μ)` (`CubicalCochain.scalarReducedDet_pi_zmod`).

For equal sides this is `CubicalCochain.scalarReducedDet_pi_single`.

## Searches

Mathlib `d13f23b7` has the injective map `(⨁ i, ZMod (n i)) → AddChar _ Circle` only as the
non-exported `AddChar.mkZModAux` of `Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality`,
with no exported form on the product `∀ i, ZMod (n i)`; the carrier has the equal-sides
`ZMod.torusAddCharEquiv` only.
-/

@[expose] public section

open Finset
open scoped Real

namespace AddChar

/-- A character `AddChar.zmod M a` of `ℤ/M` is determined by its value at `1`. -/
theorem zmod_apply_one_injective {M : ℕ} [NeZero M] :
    Function.Injective fun a : ZMod M ↦ zmod M a 1 := fun a b h ↦
  zmod_injective <| ext _ _ fun t ↦ by
    rw [← ZMod.natCast_zmod_val t, ← nsmul_one, map_nsmul_eq_pow, map_nsmul_eq_pow]
    exact congrArg (· ^ t.val) h

end AddChar

namespace ZMod

variable {ι : Type*} [Fintype ι] {n : ι → ℕ} [∀ i, NeZero (n i)]

/-- The character `x ↦ ∏_μ e^{2πi p_μ x_μ / n_μ}` of `∏ᵢ ℤ/nᵢ` with momentum `p`. -/
noncomputable def piAddChar (p : ∀ i, ZMod (n i)) : AddChar (∀ i, ZMod (n i)) ℂ where
  toFun x := ∏ μ, ((AddChar.zmod (n μ) (p μ) (x μ) : Circle) : ℂ)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by
    simp only [← prod_mul_distrib, Pi.add_apply, AddChar.map_add_eq_mul, Circle.coe_mul]

theorem piAddChar_apply (p x : ∀ i, ZMod (n i)) :
    piAddChar p x = ∏ μ, ((AddChar.zmod (n μ) (p μ) (x μ) : Circle) : ℂ) :=
  rfl

theorem piAddChar_add (p q : ∀ i, ZMod (n i)) :
    piAddChar (p + q) = piAddChar p + piAddChar q := by
  ext x
  simp [piAddChar_apply, prod_mul_distrib]

@[simp]
theorem piAddChar_zero : piAddChar (0 : ∀ i, ZMod (n i)) = 0 := by
  ext x
  simp [piAddChar_apply]

/-- At the unit step along `μ` the character `p` is `e^{2πi p_μ / n_μ}`. -/
theorem piAddChar_single_one [DecidableEq ι] (p : ∀ i, ZMod (n i)) (μ : ι) :
    piAddChar p (Pi.single μ 1) = ((AddChar.zmod (n μ) (p μ) 1 : Circle) : ℂ) := by
  rw [piAddChar_apply, Fintype.prod_eq_single μ fun ν hν ↦ by simp [Pi.single_eq_of_ne hν],
    Pi.single_eq_same]

theorem piAddChar_injective : Function.Injective (piAddChar (n := n)) := by
  classical
  intro p q h
  funext μ
  have hμ := congrArg (fun ψ : AddChar (∀ i, ZMod (n i)) ℂ ↦ ψ (Pi.single μ 1)) h
  simp only [piAddChar_single_one] at hμ
  exact AddChar.zmod_apply_one_injective (Circle.coe_injective hμ)

/-- **The momenta index the characters of `∏ᵢ ℤ/nᵢ`**, as an isomorphism of groups. -/
noncomputable def piAddCharEquiv [DecidableEq ι] :
    (∀ i, ZMod (n i)) ≃+ AddChar (∀ i, ZMod (n i)) ℂ :=
  AddEquiv.ofBijective (AddMonoidHom.mk' piAddChar piAddChar_add)
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨piAddChar_injective, AddChar.card_eq.symm⟩)

@[simp]
theorem piAddCharEquiv_apply [DecidableEq ι] (p : ∀ i, ZMod (n i)) :
    piAddCharEquiv p = piAddChar p :=
  rfl

end ZMod

namespace CubicalCochain

/-- **`det′Δ₀` of the discrete torus `∏ᵢ ℤ/nᵢ` in momentum space**:
`det′Δ₀ = ∏_{p ≠ 0} ∑_μ 4 sin²(π p_μ / n_μ)`. -/
theorem scalarReducedDet_pi_zmod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ι → ℕ) [∀ i, NeZero (n i)] :
    scalarReducedDet (fun μ : ι ↦ (Pi.single μ 1 : ∀ i, ZMod (n i))) =
      ∏ p ∈ univ.erase (0 : ∀ i, ZMod (n i)), ∑ μ, 4 * Real.sin (π * (p μ).val / n μ) ^ 2 := by
  rw [scalarReducedDet]
  refine (prod_equiv ZMod.piAddCharEquiv.toEquiv (fun p ↦ ?_) fun p _ ↦ ?_).symm
  · simp only [mem_erase, mem_univ, and_true, ne_eq, AddEquiv.toEquiv_eq_coe,
      EquivLike.coe_coe, AddEquivClass.map_eq_zero_iff]
  · refine sum_congr rfl fun μ _ ↦ ?_
    rw [AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe, ZMod.piAddCharEquiv_apply,
      ZMod.piAddChar_single_one, ZMod.norm_zmod_one_sub_one_sq]

end CubicalCochain
