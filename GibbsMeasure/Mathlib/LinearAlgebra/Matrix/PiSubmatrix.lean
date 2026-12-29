/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.StdBasis

/-!
# Restriction of maps between finite products

A map between powers of a module that preserves a submodule induces a unique map on its
powers. In adapted bases its matrix is the corresponding submatrix, with no hypothesis
on the complementary coordinates.
-/

@[expose] public section

open Module

/-- A linear map carrying basis vectors to distinct basis vectors preserves the corresponding
coordinates. This also applies to infinite bases. -/
theorem Module.Basis.repr_map_apply_of_injective {R U V κ η : Type*} [Semiring R]
    [AddCommMonoid U] [Module R U] [AddCommMonoid V] [Module R V]
    {b : Basis κ R U} {B : Basis η R V} {e : κ → η} (he : Function.Injective e)
    {j : U →ₗ[R] V} (hj : ∀ a, j (b a) = B (e a)) (x : U) (a : κ) :
    B.repr (j x) (e a) = b.repr x a := by
  classical
  have h : B.coord (e a) ∘ₗ j = b.coord a := by
    refine b.ext fun c ↦ ?_
    simp [hj, Basis.coord_apply, Finsupp.single_apply, he.eq_iff]
  exact DFunLike.congr_fun h x

/-- For a map from `Vˣ` to `Vʸ` taking `Uˣ` into `Uʸ`, selecting the `U` coordinates on
both sides gives the actual matrix of the restriction in product bases. -/
theorem Submodule.existsUnique_toMatrix_eq_submatrix
    {R M X Y κ η : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [Fintype X] [DecidableEq X] [Fintype Y]
    [Fintype κ] [DecidableEq κ] [Fintype η] [DecidableEq η]
    {U V : Submodule R M} (h : U ≤ V) {b : Basis κ R U} {B : Basis η R V}
    {e : κ ↪ η} (he : ∀ a, (B (e a) : M) = b a)
    (T : (X → V) →ₗ[R] Y → V) (hT : ∀ f, (∀ x, (f x : M) ∈ U) → ∀ y, (T f y : M) ∈ U) :
    ∃! S : (X → U) →ₗ[R] Y → U,
      (∀ f y, (S f y : M) = T (Submodule.inclusion h ∘ f) y) ∧
      LinearMap.toMatrix ((Pi.basis fun _ : X ↦ b).reindex (Equiv.sigmaEquivProd X κ))
          ((Pi.basis fun _ : Y ↦ b).reindex (Equiv.sigmaEquivProd Y κ)) S =
        (LinearMap.toMatrix ((Pi.basis fun _ : X ↦ B).reindex (Equiv.sigmaEquivProd X η))
          ((Pi.basis fun _ : Y ↦ B).reindex (Equiv.sigmaEquivProd Y η)) T).submatrix
            (Prod.map id e) (Prod.map id e) := by
  let j := Submodule.inclusion h
  let S : (X → U) →ₗ[R] Y → U := LinearMap.pi fun y ↦
    (V.subtype ∘ₗ (LinearMap.proj y : (Y → V) →ₗ[R] V) ∘ₗ T ∘ₗ j.compLeft X).codRestrict U
      (fun f ↦ hT (j ∘ f) (fun x ↦ (f x).2) y)
  have hj (a : κ) : j (b a) = B (e a) := Subtype.ext (he a).symm
  refine ⟨S, ⟨fun _ _ ↦ rfl, ?_⟩, ?_⟩
  · ext ⟨y, a⟩ ⟨x, c⟩
    simp only [Matrix.submatrix_apply, Prod.map_apply, id_eq, LinearMap.toMatrix_apply,
      Basis.reindex_apply, Basis.repr_reindex_apply, Pi.basis_apply, Pi.basis_repr,
      Equiv.sigmaEquivProd_symm_apply]
    have hs : j ∘ (Pi.single x (b c) : X → U) = Pi.single x (B (e c)) := by
      funext z
      by_cases hz : z = x <;> simp [hz, hj]
    rw [← Basis.repr_map_apply_of_injective e.injective hj]
    change B.repr (T (j ∘ Pi.single x (b c)) y) (e a) = _
    rw [hs]
  · intro S' hS'
    exact LinearMap.ext fun f ↦ funext fun y ↦ Subtype.ext (hS'.1 f y)
