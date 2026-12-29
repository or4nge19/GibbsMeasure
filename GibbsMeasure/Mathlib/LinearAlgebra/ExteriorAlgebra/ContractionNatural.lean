/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.FieldReplacement

/-!
# Naturality of the contraction

The contraction `d⌋` of the Grassmann algebra commutes with maps of the generators,
`d⌋(map f x) = map f ((d ∘ f)⌋x)` (`contractLeft_map`), and with changes of the coefficients
along a ring homomorphism, for the coordinate duals of `I → R` (`mapRingHom_contractLeft_proj`).
Along an injection `j` of the indices, the extension by zero sends each coordinate generator to
the coordinate generator of the image (`extendByZero_single`) and pulls the coordinate dual at
`j q` back to the coordinate dual at `q` (`proj_comp_extendByZero`).

Searched (pin `d13f23b7`): `Mathlib/LinearAlgebra/CliffordAlgebra/Contraction.lean`,
`Mathlib/LinearAlgebra/ExteriorAlgebra/*`; Mathlib has `contractLeft_ι_mul` but no naturality of
the contraction under `ExteriorAlgebra.map`.
-/

@[expose] public section

namespace ExteriorAlgebra

section Map

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- **The contraction is natural in the generators**: `d⌋(map f x) = map f ((d ∘ f)⌋x)`. -/
theorem contractLeft_map (f : M →ₗ[R] N) (d : Module.Dual R N) (x : ExteriorAlgebra R M) :
    CliffordAlgebra.contractLeft d (map f x) = map f (CliffordAlgebra.contractLeft (d ∘ₗ f) x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [AlgHom.commutes, CliffordAlgebra.contractLeft_algebraMap,
      CliffordAlgebra.contractLeft_algebraMap, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | ι_mul x m hx =>
    have h := map_apply_ι f m
    change CliffordAlgebra.contractLeft d (map f (ι R m * x)) =
      map f (CliffordAlgebra.contractLeft (d ∘ₗ f) (ι R m * x))
    rw [map_mul, h, CliffordAlgebra.contractLeft_ι_mul, CliffordAlgebra.contractLeft_ι_mul, hx,
      map_sub, map_smul, map_mul, h]
    rfl

end Map

section Coefficients

variable {R S : Type*} [CommRing R] [CommRing S] {I : Type*}

/-- **Change of coefficients carries the scalars**: `σ (algebraMap r) = algebraMap (σ r)`. -/
theorem mapRingHom_algebraMap (σ : R →+* S) (r : R) :
    mapRingHom (I := I) σ (algebraMap R _ r) = algebraMap S _ (σ r) := by
  rw [Algebra.algebraMap_eq_smul_one, mapRingHom_smul, map_one, ← Algebra.algebraMap_eq_smul_one]

/-- **The contraction by a coordinate commutes with the change of coefficients.** -/
theorem mapRingHom_contractLeft_proj (σ : R →+* S) (q : I) (x : ExteriorAlgebra R (I → R)) :
    mapRingHom σ (CliffordAlgebra.contractLeft (LinearMap.proj q) x) =
      CliffordAlgebra.contractLeft (LinearMap.proj q) (mapRingHom σ x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [CliffordAlgebra.contractLeft_algebraMap, map_zero, mapRingHom_algebraMap,
      CliffordAlgebra.contractLeft_algebraMap]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | ι_mul x v hx =>
    change mapRingHom σ (CliffordAlgebra.contractLeft (LinearMap.proj q) (ι R v * x)) =
      CliffordAlgebra.contractLeft (LinearMap.proj q) (mapRingHom σ (ι R v * x))
    rw [CliffordAlgebra.contractLeft_ι_mul, map_mul, mapRingHom_ι, map_sub, mapRingHom_smul,
      map_mul, mapRingHom_ι, hx]
    change _ = CliffordAlgebra.contractLeft (LinearMap.proj q) (ι S (σ ∘ v) * mapRingHom σ x)
    rw [CliffordAlgebra.contractLeft_ι_mul]
    rfl

end Coefficients

section Extend

variable {R : Type*} [CommRing R] {I J : Type*} [DecidableEq I] [DecidableEq J] {j : I → J}

/-- **The extension by zero of a coordinate vector** along an injection is the coordinate vector
of the image. -/
theorem extendByZero_single (hj : Function.Injective j) (q : I) (a : R) :
    Function.ExtendByZero.linearMap R R j (Pi.single q a) = Pi.single (j q) a := by
  funext q'
  simp only [Function.ExtendByZero.linearMap_apply]
  by_cases hq : ∃ q₀, j q₀ = q'
  · obtain ⟨q₀, rfl⟩ := hq
    rw [hj.extend_apply]
    by_cases h : q₀ = q
    · subst h
      simp
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (hj.ne h)]
  · rw [Function.extend_apply' _ _ _ hq, Pi.zero_apply, Pi.single_eq_of_ne]
    exact fun h ↦ hq ⟨q, h.symm⟩

omit [DecidableEq I] [DecidableEq J] in
/-- **The coordinate dual at `j q` restricts to the coordinate dual at `q`.** -/
theorem proj_comp_extendByZero (hj : Function.Injective j) (q : I) :
    (LinearMap.proj (j q) : (J → R) →ₗ[R] R) ∘ₗ Function.ExtendByZero.linearMap R R j =
      LinearMap.proj q := by
  ext v
  simp [Function.ExtendByZero.linearMap_apply, hj.extend_apply]

end Extend

end ExteriorAlgebra
