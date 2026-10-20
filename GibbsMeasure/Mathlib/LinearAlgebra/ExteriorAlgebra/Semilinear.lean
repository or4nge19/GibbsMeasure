/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation

/-!
# Semilinear maps of exterior algebras

A semilinear map of modules extends to a ring homomorphism of exterior algebras. Its action
on scalars is the underlying ring homomorphism. In particular this construction supports
conjugate-linear changes of generators, which ordinary `ExteriorAlgebra.map` does not.
-/

@[expose] public section

namespace ExteriorAlgebra

variable {R S M N : Type*} [CommRing R] [CommRing S]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
  {σ : R →+* S}

/-- Extension of a semilinear generator map to a ring homomorphism of exterior algebras. -/
def mapSemilinear (f : M →ₛₗ[σ] N) : ExteriorAlgebra R M →+* ExteriorAlgebra S N := by
  letI : Algebra R (ExteriorAlgebra S N) :=
    Algebra.compHom (ExteriorAlgebra S N) σ
  let g : M →ₗ[R] ExteriorAlgebra S N :=
    { toFun := fun m ↦ ι S (f m)
      map_add' := fun x y ↦ by simp
      map_smul' := fun r m ↦ by
        change ι S (f (r • m)) = algebraMap S _ (σ r) * ι S (f m)
        rw [map_smulₛₗ, map_smul, Algebra.smul_def] }
  exact (lift R ⟨g, fun m ↦ ι_sq_zero (f m)⟩).toRingHom

@[simp]
theorem mapSemilinear_ι (f : M →ₛₗ[σ] N) (m : M) :
    mapSemilinear f (ι R m) = ι S (f m) := by
  simp [mapSemilinear]

@[simp]
theorem mapSemilinear_algebraMap (f : M →ₛₗ[σ] N) (r : R) :
    mapSemilinear f (algebraMap R _ r) = algebraMap S _ (σ r) := by
  simp [mapSemilinear]
  rfl

@[simp]
theorem mapSemilinear_smul (f : M →ₛₗ[σ] N) (r : R) (x : ExteriorAlgebra R M) :
    mapSemilinear f (r • x) = σ r • mapSemilinear f x := by
  simp only [Algebra.smul_def, map_mul, mapSemilinear_algebraMap]

@[simp]
theorem mapSemilinear_ιMulti (f : M →ₛₗ[σ] N) {n : ℕ} (v : Fin n → M) :
    mapSemilinear f (ιMulti R n v) = ιMulti S n (f ∘ v) := by
  simp [ιMulti_apply, map_list_prod, Function.comp_def]

/-- Ring homomorphisms out of an exterior algebra agree if they agree on scalars and
generators. Unlike `hom_ext`, this does not require them to fix scalars. -/
@[ext]
theorem ringHom_ext {A : Type*} [Semiring A] {f g : ExteriorAlgebra R M →+* A}
    (hR : ∀ r, f (algebraMap R _ r) = g (algebraMap R _ r))
    (hM : ∀ m, f (ι R m) = g (ι R m)) : f = g := by
  ext x
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => exact hR r
  | ι m => exact hM m
  | add x y hx hy => simp [hx, hy]
  | mul x y hx hy => simp [hx, hy]

/-- The semilinear extension agrees with `map` when the scalar homomorphism is the identity. -/
@[simp]
theorem mapSemilinear_eq_map {P : Type*} [AddCommGroup P] [Module R P] (f : M →ₗ[R] P) :
    mapSemilinear f = (map f).toRingHom := by
  apply ringHom_ext <;> intro x <;> simp

@[simp]
theorem mapSemilinear_comp {T P : Type*} [CommRing T] [AddCommGroup P] [Module T P]
    {τ : S →+* T} {υ : R →+* T} [RingHomCompTriple σ τ υ]
    (g : N →ₛₗ[τ] P) (f : M →ₛₗ[σ] N) :
    (mapSemilinear g).comp (mapSemilinear f) = mapSemilinear (g.comp f : M →ₛₗ[υ] P) := by
  apply ringHom_ext <;> intro x <;> simp [RingHomCompTriple.comp_apply]

/-- Semilinear substitution commutes with grade reversal. -/
@[simp]
theorem mapSemilinear_reverse (f : M →ₛₗ[σ] N) (x : ExteriorAlgebra R M) :
    mapSemilinear f (CliffordAlgebra.reverse x) =
      CliffordAlgebra.reverse (mapSemilinear f x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => simp
  | ι m => simp
  | add x y hx hy => simp [hx, hy]
  | mul x y hx hy => simp [hx, hy]

end ExteriorAlgebra
