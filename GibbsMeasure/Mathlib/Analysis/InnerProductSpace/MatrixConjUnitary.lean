/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Conjugation by a unitary matrix as a unitary operator

The `n × n` complex matrices with the Hilbert–Schmidt inner product `⟪X, Y⟫ = tr (Xᴴ Y)` are the
Euclidean space `EuclideanSpace ℂ (n × n)` of their entries. Conjugation `X ↦ U X Uᴴ` by a unitary
matrix `U` preserves this inner product, so it is a unitary operator `Matrix.conjUnitary U` on
that space: the adjoint representation of `U(n)` on `𝔤𝔩(n, ℂ)`, which contains the complexified
Lie algebra of `SU(n)` (the traceless matrices) as an invariant subspace. In T. Bałaban's lattice
gauge theory the covariant derivative of a Lie-algebra valued field `λ` along a bond `b` at a
background `U` is `R(U(b)) λ(b₊) - λ(b₋)`, `R(U) = Ad U` (CMP 99 (1985), 75, (1.17)); with
`Matrix.conjUnitary` it is the colour-field covariant difference of the carrier.

* `Matrix.inner_toHilbertSchmidt`: `⟪X, Y⟫ = tr (Xᴴ Y)` on the entries;
* `Matrix.conjLinearIsometryEquiv U`, `Matrix.conjUnitary U`: conjugation by `U`, a linear
  isometry equivalence and a unitary operator;
* `Matrix.conjUnitary_mul`, `Matrix.conjUnitary_one`: a group homomorphism.

## Searches

Mathlib `d13f23b7`: `Matrix.unitaryGroup`, `Matrix.toEuclideanCLM` (matrices acting on
`EuclideanSpace ℂ n`), the Frobenius norm (`Matrix.frobenius_norm_def`),
`unitary.linearIsometryEquiv` (unitary operators are linear isometry equivalences); no adjoint
representation of `U(n)` on the matrices. The carrier: `Matrix.ConjInvariantForm` (bilinear forms
invariant under conjugation), no operator.
-/

@[expose] public section

noncomputable section

open Finset

namespace Matrix

variable {n : Type*}

/-- The vector of the entries of a matrix. -/
def toHilbertSchmidt (X : Matrix n n ℂ) : EuclideanSpace ℂ (n × n) :=
  WithLp.toLp 2 fun p => X p.1 p.2

/-- The matrix of a vector of entries. -/
def ofHilbertSchmidt (v : EuclideanSpace ℂ (n × n)) : Matrix n n ℂ :=
  of fun i j => v (i, j)

@[simp]
theorem ofHilbertSchmidt_toHilbertSchmidt (X : Matrix n n ℂ) :
    ofHilbertSchmidt (toHilbertSchmidt X) = X := by
  ext i j
  rfl

@[simp]
theorem toHilbertSchmidt_ofHilbertSchmidt (v : EuclideanSpace ℂ (n × n)) :
    toHilbertSchmidt (ofHilbertSchmidt v) = v := by
  ext p
  rfl

theorem ofHilbertSchmidt_add (v w : EuclideanSpace ℂ (n × n)) :
    ofHilbertSchmidt (v + w) = ofHilbertSchmidt v + ofHilbertSchmidt w := by
  ext i j
  simp [ofHilbertSchmidt]

theorem ofHilbertSchmidt_smul (c : ℂ) (v : EuclideanSpace ℂ (n × n)) :
    ofHilbertSchmidt (c • v) = c • ofHilbertSchmidt v := by
  ext i j
  simp [ofHilbertSchmidt]

theorem toHilbertSchmidt_add (X Y : Matrix n n ℂ) :
    toHilbertSchmidt (X + Y) = toHilbertSchmidt X + toHilbertSchmidt Y := by
  ext p
  simp [toHilbertSchmidt]

theorem toHilbertSchmidt_smul (c : ℂ) (X : Matrix n n ℂ) :
    toHilbertSchmidt (c • X) = c • toHilbertSchmidt X := by
  ext p
  simp [toHilbertSchmidt]

variable [Fintype n]

/-- **The Hilbert–Schmidt inner product**: `⟪X, Y⟫ = tr (Xᴴ Y)`. -/
theorem inner_toHilbertSchmidt (X Y : Matrix n n ℂ) :
    inner ℂ (toHilbertSchmidt X) (toHilbertSchmidt Y) = (Xᴴ * Y).trace := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, trace, dotProduct]
  simp only [Fintype.sum_prod_type, toHilbertSchmidt]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  simp [mul_comm]

variable [DecidableEq n]

/-- **Conjugation by a unitary matrix**, `X ↦ U X Uᴴ`, as a linear isometry equivalence of the
entries with the Hilbert–Schmidt inner product. -/
def conjLinearIsometryEquiv (U : unitaryGroup n ℂ) :
    EuclideanSpace ℂ (n × n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (n × n) :=
  LinearEquiv.isometryOfInner
    { toFun := fun v =>
        toHilbertSchmidt ((U : Matrix n n ℂ) * ofHilbertSchmidt v * star (U : Matrix n n ℂ))
      invFun := fun v =>
        toHilbertSchmidt (star (U : Matrix n n ℂ) * ofHilbertSchmidt v * (U : Matrix n n ℂ))
      map_add' := fun v w => by
        simp only [ofHilbertSchmidt_add, Matrix.mul_add, Matrix.add_mul, toHilbertSchmidt_add]
      map_smul' := fun c v => by
        simp only [ofHilbertSchmidt_smul, Matrix.mul_smul, Matrix.smul_mul, toHilbertSchmidt_smul,
          RingHom.id_apply]
      left_inv := fun v => by
        simp only [ofHilbertSchmidt_toHilbertSchmidt]
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Unitary.star_mul_self_of_mem U.2,
          Matrix.one_mul, Matrix.mul_assoc, Unitary.star_mul_self_of_mem U.2, Matrix.mul_one,
          toHilbertSchmidt_ofHilbertSchmidt]
      right_inv := fun v => by
        simp only [ofHilbertSchmidt_toHilbertSchmidt]
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Unitary.mul_star_self_of_mem U.2,
          Matrix.one_mul, Matrix.mul_assoc, Unitary.mul_star_self_of_mem U.2, Matrix.mul_one,
          toHilbertSchmidt_ofHilbertSchmidt] }
    fun v w => by
      change inner ℂ (toHilbertSchmidt _) (toHilbertSchmidt _) = inner ℂ v w
      rw [← toHilbertSchmidt_ofHilbertSchmidt v, ← toHilbertSchmidt_ofHilbertSchmidt w,
        inner_toHilbertSchmidt, inner_toHilbertSchmidt, ofHilbertSchmidt_toHilbertSchmidt,
        ofHilbertSchmidt_toHilbertSchmidt]
      set X := ofHilbertSchmidt v
      set Y := ofHilbertSchmidt w
      set u : Matrix n n ℂ := (U : Matrix n n ℂ)
      have hu : star u * u = 1 := Unitary.star_mul_self_of_mem U.2
      have e : (u * X * star u)ᴴ * (u * Y * star u) = u * (Xᴴ * Y) * star u := by
        rw [conjTranspose_mul, conjTranspose_mul, ← star_eq_conjTranspose (star u), star_star,
          ← star_eq_conjTranspose u]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (star u) u, hu, Matrix.one_mul]
      rw [e, trace_mul_comm (u * (Xᴴ * Y)) (star u), ← Matrix.mul_assoc, hu, Matrix.one_mul]

@[simp]
theorem conjLinearIsometryEquiv_apply (U : unitaryGroup n ℂ) (v : EuclideanSpace ℂ (n × n)) :
    conjLinearIsometryEquiv U v =
      toHilbertSchmidt ((U : Matrix n n ℂ) * ofHilbertSchmidt v * star (U : Matrix n n ℂ)) :=
  rfl

/-- **The adjoint representation**: conjugation by a unitary matrix `U`, `X ↦ U X Uᴴ`, as a
unitary operator on the matrices with the Hilbert–Schmidt inner product. -/
def conjUnitary (U : unitaryGroup n ℂ) :
    unitary (EuclideanSpace ℂ (n × n) →L[ℂ] EuclideanSpace ℂ (n × n)) :=
  Unitary.linearIsometryEquiv.symm (conjLinearIsometryEquiv U)

theorem conjUnitary_apply (U : unitaryGroup n ℂ) (v : EuclideanSpace ℂ (n × n)) :
    (conjUnitary U : EuclideanSpace ℂ (n × n) →L[ℂ] EuclideanSpace ℂ (n × n)) v =
      toHilbertSchmidt ((U : Matrix n n ℂ) * ofHilbertSchmidt v * star (U : Matrix n n ℂ)) :=
  rfl

/-- The adjoint representation is multiplicative. -/
theorem conjUnitary_mul (U V : unitaryGroup n ℂ) :
    conjUnitary (U * V) = conjUnitary U * conjUnitary V := by
  refine Subtype.ext (ContinuousLinearMap.ext fun v => ?_)
  change (conjUnitary (U * V) : EuclideanSpace ℂ (n × n) →L[ℂ] EuclideanSpace ℂ (n × n)) v =
    (conjUnitary U : EuclideanSpace ℂ (n × n) →L[ℂ] EuclideanSpace ℂ (n × n))
      ((conjUnitary V : EuclideanSpace ℂ (n × n) →L[ℂ] EuclideanSpace ℂ (n × n)) v)
  simp only [conjUnitary_apply, ofHilbertSchmidt_toHilbertSchmidt]
  congr 1
  change (U : Matrix n n ℂ) * (V : Matrix n n ℂ) * ofHilbertSchmidt v *
      star ((U : Matrix n n ℂ) * (V : Matrix n n ℂ)) = _
  simp only [star_mul, Matrix.mul_assoc]

/-- The adjoint representation of the identity is the identity. -/
theorem conjUnitary_one : conjUnitary (1 : unitaryGroup n ℂ) = 1 := by
  refine Subtype.ext (ContinuousLinearMap.ext fun v => ?_)
  change (conjUnitary (1 : unitaryGroup n ℂ) :
    EuclideanSpace ℂ (n × n) →L[ℂ] EuclideanSpace ℂ (n × n)) v = v
  rw [conjUnitary_apply]
  change toHilbertSchmidt ((1 : Matrix n n ℂ) * ofHilbertSchmidt v * star (1 : Matrix n n ℂ)) = v
  rw [star_one, Matrix.one_mul, Matrix.mul_one, toHilbertSchmidt_ofHilbertSchmidt]

end Matrix
