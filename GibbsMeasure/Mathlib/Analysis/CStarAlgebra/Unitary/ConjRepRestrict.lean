/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Algebra.Star.UnitaryConjRep
public import GibbsMeasure.Mathlib.MeasureTheory.Measure.Lebesgue.LinearIsometryDet
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.CStarAlgebra.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The conjugation by a unitary on a stable real subspace

For a unitary `u` of a C⋆-algebra `A` and a real subspace `𝔤` with
`h : 𝔤 ≤ 𝔤.comap (Unitary.conjRep ℝ A u)`, the conjugation `x ↦ u x u⋆` restricts to the real
linear map `(Unitary.conjRep ℝ A u).restrict h` of `𝔤`; for all `u` in the image of
`ρ : G →* unitary A` these are the values of `Representation.subrepresentation`.

* `Unitary.norm_restrict_conjRep_apply`: the restriction preserves the norm;
* `Unitary.abs_det_restrict_conjRep`: its determinant has absolute value one, in every
  dimension (`LinearIsometry.abs_det_toLinearMap`);
* `Unitary.transpose_toMatrix_restrict_conjRep_mul_self`: in a basis orthonormal for a trace its
  matrix is orthogonal.

No other invariance than that of `𝔤` under the one unitary `u` is assumed.
-/

@[expose] public section

namespace Unitary

variable {A : Type*} [CStarAlgebra A]

/-- The conjugation by a unitary preserves the norm. -/
theorem norm_conjRep_apply {S : Type*} [CommSemiring S] [Algebra S A] (u : unitary A) (x : A) :
    ‖conjRep S A u x‖ = ‖x‖ := by
  rw [conjRep_apply, mul_assoc, CStarRing.norm_coe_unitary_mul, ← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary]

variable {𝔤 : Submodule ℝ A} {u : unitary A}

/-- The conjugation by `u` on a real subspace stable under it preserves the norm. -/
theorem norm_restrict_conjRep_apply (h : 𝔤 ≤ 𝔤.comap (conjRep ℝ A u)) (x : 𝔤) :
    ‖(conjRep ℝ A u).restrict h x‖ = ‖x‖ :=
  norm_conjRep_apply (S := ℝ) u (x : A)

/-- **The determinant of the conjugation by `u` on a stable real subspace has absolute value
one**, in every dimension. -/
theorem abs_det_restrict_conjRep (h : 𝔤 ≤ 𝔤.comap (conjRep ℝ A u)) :
    |LinearMap.det ((conjRep ℝ A u).restrict h)| = 1 :=
  LinearIsometry.abs_det_toLinearMap ⟨(conjRep ℝ A u).restrict h, norm_restrict_conjRep_apply h⟩

/-- The matrix form: `|det (Ad u)| = 1` in every finite basis of a stable real subspace. -/
theorem abs_det_toMatrix_restrict_conjRep {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : Module.Basis κ ℝ 𝔤) (h : 𝔤 ≤ 𝔤.comap (conjRep ℝ A u)) :
    |(LinearMap.toMatrix b b ((conjRep ℝ A u).restrict h)).det| = 1 := by
  rw [LinearMap.det_toMatrix]
  exact abs_det_restrict_conjRep h

section Orthonormal

open Matrix

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {τ : A →L[ℝ] ℝ} {b : Module.Basis κ ℝ 𝔤}

/-- **A real functional in an orthonormal basis of a real subspace**: if
`τ (b a b a') = δ_{a a'}`, then `τ (x y) = ∑_a x_a y_a` for `x`, `y` in the subspace. -/
theorem _root_.Submodule.trace_mul_eq_sum_repr_mul
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) (x y : 𝔤) :
    τ ((x : A) * y) = ∑ a, b.repr x a * b.repr y a := by
  have hx : (x : A) = ∑ a, b.repr x a • (b a : A) := by
    calc (x : A) = ((∑ a, b.repr x a • b a : 𝔤) : A) := by rw [b.sum_repr]
      _ = _ := by simp only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul]
  have hy : (y : A) = ∑ a, b.repr y a • (b a : A) := by
    calc (y : A) = ((∑ a, b.repr y a • b a : 𝔤) : A) := by rw [b.sum_repr]
      _ = _ := by simp only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul]
  rw [hx, hy, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum, map_sum, Finset.sum_eq_single a]
  · rw [smul_mul_smul_comm, map_smul, hb, ite_eq_left_iff.2 (fun h ↦ absurd rfl h),
      smul_eq_mul, mul_one]
  · intro a' _ ha'
    rw [smul_mul_smul_comm, map_smul, hb, ite_eq_right_iff.2 (fun h ↦ absurd h.symm ha'),
      smul_zero]
  · intro h
    exact absurd (Finset.mem_univ a) h


/-- **The conjugation by `u` on a stable real subspace is orthogonal in an orthonormal basis for
a trace**: if `τ` is a trace and `τ (b a b a') = δ_{a a'}`, its matrix `M` satisfies `Mᵀ M = 1`. -/
theorem transpose_toMatrix_restrict_conjRep_mul_self (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0)
    (h : 𝔤 ≤ 𝔤.comap (conjRep ℝ A u)) :
    (LinearMap.toMatrix b b ((conjRep ℝ A u).restrict h))ᵀ *
      LinearMap.toMatrix b b ((conjRep ℝ A u).restrict h) = 1 := by
  ext a a'
  simp only [Matrix.mul_apply, Matrix.transpose_apply, LinearMap.toMatrix_apply]
  rw [← Submodule.trace_mul_eq_sum_repr_mul hb, LinearMap.coe_restrict_apply,
    LinearMap.coe_restrict_apply, conjRep_apply, conjRep_apply]
  have hu : star (u : A) * u = 1 := Unitary.star_mul_self_of_mem u.2
  have e : (u : A) * b a * star (u : A) * ((u : A) * b a' * star (u : A)) =
      (u : A) * ((b a : A) * b a' * star (u : A)) := by
    simp only [mul_assoc, ← mul_assoc (star (u : A)) (u : A), hu, one_mul]
  rw [e, hτ, mul_assoc, hu, mul_one, hb, Matrix.one_apply]
end Orthonormal

/-- **In finite dimension the conjugation by `u` on a stable real subspace is a linear isometric
equivalence**, whose inverse is the conjugation by `u⋆`. -/
theorem exists_linearIsometryEquiv_restrict_conjRep [FiniteDimensional ℝ 𝔤]
    (h : 𝔤 ≤ 𝔤.comap (conjRep ℝ A u)) :
    ∃ T : 𝔤 ≃ₗᵢ[ℝ] 𝔤, (∀ x, T x = (conjRep ℝ A u).restrict h x) ∧
      ∀ x, (T.symm x : A) = star (u : A) * x * u := by
  let f : 𝔤 →ₗᵢ[ℝ] 𝔤 := ⟨(conjRep ℝ A u).restrict h, norm_restrict_conjRep_apply h⟩
  have hsurj : Function.Surjective f :=
    (LinearMap.injective_iff_surjective (f := f.toLinearMap)).1 f.injective
  have hu2 (z : A) : star (u : A) * ((u : A) * z) = z := by
    rw [← mul_assoc, Unitary.star_mul_self_of_mem u.2, one_mul]
  have hu3 (z : A) : z * star (u : A) * u = z := by
    rw [mul_assoc, Unitary.star_mul_self_of_mem u.2, mul_one]
  obtain ⟨T, hT⟩ : ∃ T : 𝔤 ≃ₗᵢ[ℝ] 𝔤, ⇑T = f :=
    ⟨_, LinearIsometryEquiv.coe_ofSurjective f hsurj⟩
  refine ⟨T, fun x ↦ congrFun hT x, fun x ↦ ?_⟩
  have hx : (u : A) * (T.symm x : A) * star (u : A) = x := by
    have h1 := congrArg Subtype.val (T.apply_symm_apply x)
    rw [congrFun hT] at h1
    exact h1
  calc ((T.symm x : 𝔤) : A) = star (u : A) * ((u : A) * (T.symm x : A) * star (u : A) * u) := by
        rw [hu3, hu2]
    _ = star (u : A) * ((u : A) * (T.symm x : A) * star (u : A)) * u := by
        simp only [mul_assoc]
    _ = _ := by rw [hx]
end Unitary

/-! ### Axiom guards -/

/-- info:
'Unitary.norm_conjRep_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Unitary.norm_conjRep_apply
/-- info:
'Unitary.norm_restrict_conjRep_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Unitary.norm_restrict_conjRep_apply
/-- info:
'Unitary.abs_det_restrict_conjRep'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Unitary.abs_det_restrict_conjRep
/-- info:
'Unitary.abs_det_toMatrix_restrict_conjRep'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Unitary.abs_det_toMatrix_restrict_conjRep
/-- info:
'Submodule.trace_mul_eq_sum_repr_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Submodule.trace_mul_eq_sum_repr_mul
/-- info:
'Unitary.transpose_toMatrix_restrict_conjRep_mul_self'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Unitary.transpose_toMatrix_restrict_conjRep_mul_self
/-- info:
'Unitary.exists_linearIsometryEquiv_restrict_conjRep'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Unitary.exists_linearIsometryEquiv_restrict_conjRep
