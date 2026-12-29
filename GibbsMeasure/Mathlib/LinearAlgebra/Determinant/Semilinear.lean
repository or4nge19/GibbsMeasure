/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# The determinant of a map conjugated by an antilinear involution

For a finite-dimensional complex vector space `V`, an antilinear involution `σ` of `V` and complex
linear maps `S, T` with `S ∘ σ = σ ∘ T`, `det S = conj (det T)`: in the basis `σ e` (the image of
a basis `e`, `basisSemilinearImage`) the matrix of `S` is the entrywise conjugate of the matrix of
`T` in `e`.

* `Module.Basis.semilinearImageEquiv`, `Module.Basis.basisSemilinearImage`: the basis `σ e`
  (`Module.Basis.basisSemilinearImage_apply`), with coordinates `x ↦ conj (e.repr (σ x))`;
* `LinearMap.det_eq_conj_of_semiconj`: `det S = conj (det T)`.

Searched (pin `d13f23b7`): `LinearMap.det_conj` (conjugation by a linear equivalence) and
`Matrix.det_conjTranspose`; no statement for semilinear conjugation.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate

namespace Module.Basis

variable {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℂ V]

/-- **The coordinates of the image basis** `σ e` of an antilinear involution `σ`:
`x ↦ conj (e.repr (σ x))`, a complex linear equivalence. -/
def semilinearImageEquiv (e : Basis ι ℂ V) (σ : V →ₛₗ[starRingEnd ℂ] V)
    (hσ : ∀ x, σ (σ x) = x) : V ≃ₗ[ℂ] (ι → ℂ) where
  toFun x i := conj (e.equivFun (σ x) i)
  invFun v := σ (e.equivFun.symm fun i ↦ conj (v i))
  map_add' x y := by
    funext i
    simp only [map_add, Pi.add_apply]
  map_smul' c x := by
    funext i
    simp only [LinearMap.map_smulₛₗ, map_smul, Pi.smul_apply, smul_eq_mul, map_mul,
      starRingEnd_self_apply, RingHom.id_apply]
  left_inv x := by
    simp only [starRingEnd_self_apply]
    change σ (e.equivFun.symm (e.equivFun (σ x))) = x
    rw [LinearEquiv.symm_apply_apply, hσ]
  right_inv v := by
    funext i
    simp only [hσ, LinearEquiv.apply_symm_apply, starRingEnd_self_apply]

/-- **The image of a basis under an antilinear involution is a basis.** -/
def basisSemilinearImage (e : Basis ι ℂ V) (σ : V →ₛₗ[starRingEnd ℂ] V)
    (hσ : ∀ x, σ (σ x) = x) : Basis ι ℂ V :=
  Basis.ofEquivFun (semilinearImageEquiv e σ hσ)

theorem basisSemilinearImage_repr_apply (e : Basis ι ℂ V) (σ : V →ₛₗ[starRingEnd ℂ] V)
    (hσ : ∀ x, σ (σ x) = x) (x : V) (i : ι) :
    (basisSemilinearImage e σ hσ).repr x i = conj (e.repr (σ x) i) :=
  rfl

theorem basisSemilinearImage_apply (e : Basis ι ℂ V)
    (σ : V →ₛₗ[starRingEnd ℂ] V) (hσ : ∀ x, σ (σ x) = x) (i : ι) :
    basisSemilinearImage e σ hσ i = σ (e i) := by
  classical
  rw [basisSemilinearImage, Basis.coe_ofEquivFun]
  change σ (e.equivFun.symm fun j ↦ conj ((Pi.single i (1 : ℂ) : ι → ℂ) j)) = σ (e i)
  congr 1
  have h : (fun j ↦ conj ((Pi.single i (1 : ℂ) : ι → ℂ) j)) = Pi.single i 1 := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]
  rw [h, Basis.equivFun_symm_single]

end Module.Basis

namespace LinearMap

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- **The determinant of a map conjugated by an antilinear involution**: if `S (σ x) = σ (T x)`
for an antilinear involution `σ` and complex linear `S`, `T`, then `det S = conj (det T)`. -/
theorem det_eq_conj_of_semiconj (σ : V →ₛₗ[starRingEnd ℂ] V) (hσ : ∀ x, σ (σ x) = x)
    {S T : V →ₗ[ℂ] V} (h : ∀ x, S (σ x) = σ (T x)) :
    LinearMap.det S = conj (LinearMap.det T) := by
  classical
  let e := Module.finBasis ℂ V
  let e' := Module.Basis.basisSemilinearImage e σ hσ
  have hM : LinearMap.toMatrix e' e' S = (LinearMap.toMatrix e e T).map conj := by
    ext i j
    rw [Matrix.map_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply,
      Module.Basis.basisSemilinearImage_apply, h, Module.Basis.basisSemilinearImage_repr_apply, hσ]
  rw [← LinearMap.det_toMatrix e', ← LinearMap.det_toMatrix e, hM, RingHom.map_det]
  rfl

end LinearMap
