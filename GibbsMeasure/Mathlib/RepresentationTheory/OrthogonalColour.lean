/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RepresentationTheory.Basic

/-!
# Orthogonal real representations as unitary operators

A real representation `ρ` of a monoid `G` whose matrices in a finite basis `b` are orthogonal
(`hρ : ∀ g, Mᵀ M = 1` for `M` the matrix of `ρ g` in `b`) acts, with complex entries, by unitary
operators of `EuclideanSpace ℂ κ`: `Representation.toEuclideanUnitary ρ b hρ`.

* `Matrix.map_mem_unitary_of_transpose_mul_self`: a real orthogonal matrix is unitary over `ℂ`;
* `Representation.toEuclideanUnitary_apply_single`: its entries are those of the matrices of `ρ`;
* `Representation.toEuclideanUnitary_toLp`: on complexified coordinates it acts as `ρ`.

The adjoint representation of a C⋆-algebra in an orthonormal basis of a stable real subspace is
the instance at a subrepresentation of `Unitary.conjRep`.

Host: none. Searched at Mathlib `d13f23b7` and the carrier `b277aece8` (`mapMatrix` with
`unitary` / `orthogonalGroup`, `toEuclideanCLM`, `G →* unitary (EuclideanSpace`): Mathlib has
`Matrix.toEuclideanCLM` and `Unitary.map_mem`, no real-to-complex map of orthogonal matrices and
no representation in matrices; the carrier has the instance `selfAdjoint.adjointColour` only.
-/

@[expose] public section

namespace Matrix

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **A real orthogonal matrix is unitary with complex entries.** -/
theorem map_mem_unitary_of_transpose_mul_self {M : Matrix κ κ ℝ} (hM : Mᵀ * M = 1) :
    (algebraMap ℝ ℂ).mapMatrix M ∈ unitary (Matrix κ κ ℂ) := by
  rw [← Matrix.unitaryGroup, Matrix.mem_unitaryGroup_iff']
  have hs : star ((algebraMap ℝ ℂ).mapMatrix M) = (algebraMap ℝ ℂ).mapMatrix Mᵀ := by
    ext i j
    simp
  rw [hs, ← map_mul, hM, map_one]

end Matrix

section

open Matrix LinearMap

variable {V κ : Type*} [AddCommGroup V] [Module ℝ V] [Fintype κ] [DecidableEq κ]
  (T : V →ₗ[ℝ] V) (b : Module.Basis κ ℝ V)
  (hT : (toMatrix b b T)ᵀ * toMatrix b b T = 1)

/-- The complex unitary operator of a real endomorphism orthogonal in the basis `b`.
This is the value of `Representation.toEuclideanUnitary` at a single transformation. -/
noncomputable def LinearMap.toEuclideanUnitary :
    unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) :=
  ⟨toEuclideanCLM (n := κ) (𝕜 := ℂ) ((algebraMap ℝ ℂ).mapMatrix (toMatrix b b T)),
    Unitary.map_mem (toEuclideanCLM (n := κ) (𝕜 := ℂ))
      (map_mem_unitary_of_transpose_mul_self hT)⟩

theorem LinearMap.toEuclideanUnitary_apply_single (i j : κ) :
    (T.toEuclideanUnitary b hT : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
      (EuclideanSpace.single j 1) i = (toMatrix b b T i j : ℂ) := by
  rw [toEuclideanUnitary, ofLp_toEuclideanCLM]
  simp [EuclideanSpace.single]

end

namespace Representation

open Matrix

variable {G V κ : Type*} [Monoid G] [AddCommGroup V] [Module ℝ V] [Fintype κ] [DecidableEq κ]
  (ρ : Representation ℝ G V) (b : Module.Basis κ ℝ V)
  (hρ : ∀ g, (LinearMap.toMatrix b b (ρ g))ᵀ * LinearMap.toMatrix b b (ρ g) = 1)

/-- **An orthogonal real representation as unitary operators**: `g ↦` the matrix of `ρ g` in the
basis `b`, with complex entries, acting on `EuclideanSpace ℂ κ`. -/
noncomputable def toEuclideanUnitary :
    G →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) where
  toFun g := (ρ g).toEuclideanUnitary b (hρ g)
  map_one' := Subtype.ext (by
    simp only [LinearMap.toEuclideanUnitary, map_one, LinearMap.toMatrix_one]
    rfl)
  map_mul' g h := Subtype.ext (by
    simp only [LinearMap.toEuclideanUnitary, map_mul, LinearMap.toMatrix_mul]
    rfl)


theorem coe_toEuclideanUnitary (g : G) :
    (toEuclideanUnitary ρ b hρ g : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) =
      toEuclideanCLM (n := κ) (𝕜 := ℂ)
        ((algebraMap ℝ ℂ).mapMatrix (LinearMap.toMatrix b b (ρ g))) :=
  rfl

/-- The entries of `toEuclideanUnitary ρ b hρ g` are those of the matrix of `ρ g` in `b`. -/
theorem toEuclideanUnitary_apply_single (g : G) (i j : κ) :
    (toEuclideanUnitary ρ b hρ g : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
        (EuclideanSpace.single j 1) i = (LinearMap.toMatrix b b (ρ g) i j : ℂ) :=
  LinearMap.toEuclideanUnitary_apply_single (ρ g) b (hρ g) i j

/-- On the complexified coordinates of `v` it gives those of `ρ g v`. -/
theorem toEuclideanUnitary_toLp (g : G) (v : V) :
    (toEuclideanUnitary ρ b hρ g : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
        (WithLp.toLp 2 fun a ↦ (b.repr v a : ℂ)) =
      WithLp.toLp 2 fun a ↦ (b.repr (ρ g v) a : ℂ) := by
  rw [coe_toEuclideanUnitary, toEuclideanCLM_toLp]
  congr 1
  funext a
  have h := RingHom.map_mulVec (algebraMap ℝ ℂ) (LinearMap.toMatrix b b (ρ g)) (b.repr v) a
  rw [LinearMap.toMatrix_mulVec_repr] at h
  rw [show (fun a ↦ (b.repr v a : ℂ)) = (algebraMap ℝ ℂ) ∘ ⇑(b.repr v) from rfl]
  exact h.symm
end Representation

/-! ### Axiom guards -/

/-- info:
'Matrix.map_mem_unitary_of_transpose_mul_self'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.map_mem_unitary_of_transpose_mul_self
/-- info:
'Representation.toEuclideanUnitary'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Representation.toEuclideanUnitary
/-- info:
'Representation.coe_toEuclideanUnitary'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Representation.coe_toEuclideanUnitary
/-- info:
'Representation.toEuclideanUnitary_apply_single'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Representation.toEuclideanUnitary_apply_single
/-- info:
'Representation.toEuclideanUnitary_toLp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Representation.toEuclideanUnitary_toLp
