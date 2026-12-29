/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.MapDeriv

/-!
# Basic properties of the derivative of a substitution

For a commutative ring `R`, `R`-modules `M`, `N` and linear maps `f g : M →ₗ[R] N` (no basis, no
finiteness), the derivative `mapDeriv f g` of `ExteriorAlgebra.map` at `f` in the direction `g`
(`MapDeriv`).

* `snd_mapDualNumber`, `mapDeriv_one`, and the simp attribute on `mapDualNumber_ι`,
  `fst_mapDualNumber`.
* `mapDeriv_zero_right`, `mapDeriv_add_right`, `mapDeriv_smul_right`: `mapDeriv f g` is linear in
  the direction `g` (by induction on the generators, `mapDeriv_ι`, `mapDeriv_mul`).
* `mapDeriv_unique`: a linear map `D` with `D (ι m) = ι (g m)` and
  `D (x * y) = map f x * D y + D x * map f y` is `mapDeriv f g`.
* `mapDeriv_ιMulti`: on a product of generators one factor at a time is differentiated,
  `mapDeriv f g (ιMulti R n v) = ∑ₖ ιMulti R n (update (f ∘ v) k (g (v k)))`.
* `mapDeriv_self_of_mem_exteriorPower`: the Euler identity `mapDeriv f f x = p • map f x` for `x` of
  degree `p`.
-/

@[expose] public section

noncomputable section

open Finset Module

namespace ExteriorAlgebra

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N]

attribute [simp] mapDualNumber_ι fst_mapDualNumber

/-- The second component of `mapDualNumber f g` is `mapDeriv f g`. -/
@[simp]
theorem snd_mapDualNumber (f g : M →ₗ[R] N) (x : ExteriorAlgebra R M) :
    (mapDualNumber f g x).snd = mapDeriv f g x :=
  rfl

@[simp]
theorem mapDeriv_one (f g : M →ₗ[R] N) : mapDeriv f g 1 = 0 := by
  rw [← map_one (algebraMap R (ExteriorAlgebra R M)), mapDeriv_algebraMap]

/-- **The derivative in the zero direction vanishes**: `mapDeriv f 0 = 0`. -/
@[simp]
theorem mapDeriv_zero_right (f : M →ₗ[R] N) : mapDeriv f (0 : M →ₗ[R] N) = 0 := by
  refine LinearMap.ext fun x ↦ ?_
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => simp
  | ι m => simp
  | mul x y hx hy => rw [mapDeriv_mul, hx, hy]; simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- **The derivative of a substitution is additive in the direction**:
`mapDeriv f (g + g') = mapDeriv f g + mapDeriv f g'`. -/
theorem mapDeriv_add_right (f g g' : M →ₗ[R] N) :
    mapDeriv f (g + g') = mapDeriv f g + mapDeriv f g' := by
  refine LinearMap.ext fun x ↦ ?_
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => simp
  | ι m => simp
  | mul x y hx hy =>
    rw [mapDeriv_mul, hx, hy]
    simp only [LinearMap.add_apply, mapDeriv_mul, mul_add, add_mul]
    abel
  | add x y hx hy => simp only [map_add, hx, hy]

/-- **The derivative of a substitution is homogeneous in the direction**:
`mapDeriv f (c • g) = c • mapDeriv f g`. -/
theorem mapDeriv_smul_right (f g : M →ₗ[R] N) (c : R) :
    mapDeriv f (c • g) = c • mapDeriv f g := by
  refine LinearMap.ext fun x ↦ ?_
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => simp
  | ι m => simp
  | mul x y hx hy =>
    rw [mapDeriv_mul, hx, hy]
    simp only [LinearMap.smul_apply, mapDeriv_mul, mul_smul_comm, smul_mul_assoc, smul_add]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- **Uniqueness of the derivation**: an `R`-linear map `D` with `D (ι m) = ι (g m)` and
`D (x * y) = map f x * D y + D x * map f y` is `mapDeriv f g` (it vanishes on `1` by the product
rule at `1 * 1`, hence on the scalars). -/
theorem mapDeriv_unique {f g : M →ₗ[R] N} (D : ExteriorAlgebra R M →ₗ[R] ExteriorAlgebra R N)
    (hι : ∀ m, D (ι R m) = ι R (g m))
    (hmul : ∀ x y, D (x * y) = map f x * D y + D x * map f y) : D = mapDeriv f g := by
  have h1 : D 1 = 0 := by
    have h := hmul 1 1
    rw [mul_one, map_one (map f), one_mul, mul_one] at h
    have h' : D 1 + D 1 = D 1 + 0 := by rw [add_zero]; exact h.symm
    exact add_left_cancel h'
  refine LinearMap.ext fun x ↦ ?_
  induction x using ExteriorAlgebra.induction with
  | algebraMap r =>
    rw [mapDeriv_algebraMap, Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero]
  | ι m => rw [hι, mapDeriv_ι]
  | mul x y hx hy => rw [hmul, mapDeriv_mul, hx, hy]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- **The derivative of a substitution on a product of generators**: one factor at a time is
differentiated,
`mapDeriv f g (ιMulti R n v) = ∑ₖ ιMulti R n (Function.update (f ∘ v) k (g (v k)))`. -/
theorem mapDeriv_ιMulti (f g : M →ₗ[R] N) {n : ℕ} (v : Fin n → M) :
    mapDeriv f g (ιMulti R n v) = ∑ k, ιMulti R n (Function.update (f ∘ v) k (g (v k))) := by
  induction n with
  | zero => simp [ιMulti_zero_apply]
  | succ n ih =>
    have h0 : Matrix.vecTail (Function.update (f ∘ v) 0 (g (v 0))) = f ∘ Matrix.vecTail v := by
      funext i
      simp [Matrix.vecTail, Fin.succ_ne_zero]
    have hk : ∀ k : Fin n, Matrix.vecTail (Function.update (f ∘ v) k.succ (g (v k.succ))) =
        Function.update (f ∘ Matrix.vecTail v) k (g (Matrix.vecTail v k)) := by
      intro k
      funext i
      simp [Matrix.vecTail, Function.update_apply]
    have hk0 : ∀ k : Fin n, Function.update (f ∘ v) k.succ (g (v k.succ)) 0 = f (v 0) :=
      fun k ↦ Function.update_of_ne (Fin.succ_ne_zero k).symm _ _
    rw [ιMulti_succ_apply, mapDeriv_mul, mapDeriv_ι, map_apply_ι, ih, map_apply_ιMulti,
      Fin.sum_univ_succ, ιMulti_succ_apply, h0, Function.update_self]
    simp only [ιMulti_succ_apply, hk, hk0]
    rw [mul_sum, add_comm]

/-- **The Euler identity**: on the exterior power of degree `p`, differentiating every leg in its
own direction counts the legs, `mapDeriv f f x = p • map f x` (`mapDeriv_ιMulti` on the products
of generators, which span `⋀[R]^p M`). -/
theorem mapDeriv_self_of_mem_exteriorPower (f : M →ₗ[R] N) {p : ℕ} {x : ExteriorAlgebra R M}
    (hx : x ∈ ⋀[R]^p M) : mapDeriv f f x = p • map f x := by
  rw [← ιMulti_span_fixedDegree] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨v, rfl⟩ := hy
    have hu : ∀ k, Function.update (f ∘ v) k (f (v k)) = f ∘ v := fun k ↦
      Function.update_eq_self k (f ∘ v)
    rw [mapDeriv_ιMulti, map_apply_ιMulti]
    simp only [hu, sum_const, card_univ, Fintype.card_fin]
  | zero => simp
  | add y z _ _ hy hz => rw [map_add, map_add, hy, hz, smul_add]
  | smul r y _ hy => rw [map_smul, map_smul, hy, smul_comm]

end ExteriorAlgebra
