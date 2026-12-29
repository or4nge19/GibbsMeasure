/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.BackgroundSystem
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.TracelessAdjointColour
public import GibbsMeasure.Mathlib.LinearAlgebra.Complex.RealForm

/-!
# The complexified basis of the traceless matrices and the traceless adjoint colour

A real basis `β` of the traceless self-adjoint matrices is a complex basis of the traceless matrices
(`tracelessComplexBasis`, the real-form basis `Submodule.realFormBasis`: the traceless self-adjoint
matrices are the real form of `𝔰𝔩(n, ℂ)`, `tracelessSelfAdjoint_eq_realForm`). In its
coordinates the adjoint action `tracelessConj` of a unitary has the complexified matrix of
`Matrix.tracelessUnitaryConj` (`toMatrix_tracelessComplexBasis_tracelessConj`), so the traceless
adjoint colour acts on the coordinates of `X` as `X ↦ u X u⋆`
(`tracelessAdjointColour_toLp_repr_tracelessComplexBasis`).
-/

@[expose] public section

open Finset ComplexConjugate
open scoped ComplexStarModule

namespace LatticeGauge.LargeField

variable {n : Type*} [Fintype n] [DecidableEq n] {κ : Type*} [Fintype κ]

omit [Fintype n] [DecidableEq n] in
/-- A real multiple of a complex matrix is the multiple by the real number as a complex one. -/
theorem real_smul_matrix_eq_coe_smul (r : ℝ) (M : Matrix n n ℂ) : r • M = (r : ℂ) • M :=
  RCLike.real_smul_eq_coe_smul (K := ℂ) r M

omit [DecidableEq n] in
theorem coe_mem_tracelessSubmodule (X : Matrix.tracelessSelfAdjoint n) :
    (X : Matrix n n ℂ) ∈ tracelessSubmodule n := by
  rw [tracelessSubmodule, LinearMap.mem_ker, Matrix.traceLinearMap_apply]
  exact X.2.2

omit [DecidableEq n] in
/-- The traceless self-adjoint matrices are the real form of the traceless matrices. -/
theorem tracelessSelfAdjoint_eq_realForm :
    Matrix.tracelessSelfAdjoint n = (tracelessSubmodule n).realForm := by
  ext X
  rw [Submodule.mem_realForm, Matrix.mem_tracelessSelfAdjoint, tracelessSubmodule,
    LinearMap.mem_ker, Matrix.traceLinearMap_apply]
  exact And.comm

/-- **The complexified basis of the traceless matrices** of a real basis `β` of the traceless
self-adjoint matrices: the same matrices, as a basis of `𝔰𝔩(n, ℂ)` over `ℂ`. -/
noncomputable def tracelessComplexBasis (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) :
    Module.Basis κ ℂ (tracelessSubmodule n) :=
  Submodule.realFormBasis (V := tracelessSubmodule n) (fun _ hx ↦ star_mem_tracelessSubmodule hx)
    (β.map (LinearEquiv.ofEq _ _ tracelessSelfAdjoint_eq_realForm))

omit [DecidableEq n] in
@[simp]
theorem coe_tracelessComplexBasis (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n))
    (a : κ) : (tracelessComplexBasis β a : Matrix n n ℂ) = β a := by
  rw [tracelessComplexBasis, Submodule.coe_realFormBasis_apply, Module.Basis.map_apply,
    LinearEquiv.coe_ofEq_apply]

/-- **The adjoint action of a unitary in the complexified basis** is the complexified matrix of
the adjoint action on the traceless self-adjoint matrices. -/
theorem toMatrix_tracelessComplexBasis_tracelessConj [DecidableEq κ]
    (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (u : unitary (Matrix n n ℂ)) :
    LinearMap.toMatrix (tracelessComplexBasis β) (tracelessComplexBasis β)
        (tracelessConj n (u : Matrix n n ℂ)) =
      (algebraMap ℝ ℂ).mapMatrix (LinearMap.toMatrix β β (Matrix.tracelessUnitaryConj u)) := by
  have hinv : Ring.inverse (u : Matrix n n ℂ) = star (u : Matrix n n ℂ) := by
    have e : ((Unitary.toUnits u : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) = u := rfl
    rw [← e, Ring.inverse_unit]
    rfl
  ext i j
  rw [LinearMap.toMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
    LinearMap.toMatrix_apply]
  have e : tracelessConj n (u : Matrix n n ℂ) (tracelessComplexBasis β j) =
      ∑ a, ((β.repr (Matrix.tracelessUnitaryConj u (β j)) a : ℝ) : ℂ) •
        tracelessComplexBasis β a := by
    apply Subtype.ext
    have h := congrArg (fun Y : Matrix.tracelessSelfAdjoint n ↦ (Y : Matrix n n ℂ))
      (β.sum_repr (Matrix.tracelessUnitaryConj u (β j)))
    simp only [Submodule.coe_sum, Submodule.coe_smul, Matrix.coe_tracelessUnitaryConj_apply] at h
    rw [coe_tracelessConj_apply, coe_tracelessComplexBasis, hinv, ← Matrix.mul_assoc, ← h,
      Submodule.coe_sum]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [Submodule.coe_smul, coe_tracelessComplexBasis, real_smul_matrix_eq_coe_smul]
  rw [e, Module.Basis.repr_sum_self]
  rfl

/-- **The traceless adjoint colour on the complexified coordinates**: `Ad u` sends the coordinates
of `X ∈ 𝔰𝔩(n, ℂ)` in `tracelessComplexBasis β` to those of `u X u⋆`. -/
theorem tracelessAdjointColour_toLp_repr_tracelessComplexBasis [DecidableEq κ] {c : ℂ}
    (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n))
    (hβ : ∀ a a', ((β a : Matrix n n ℂ) * β a').trace = if a = a' then c else 0) (hc : c ≠ 0)
    (u : unitary (Matrix n n ℂ)) (X : tracelessSubmodule n) :
    (Matrix.tracelessAdjointColour β hβ hc u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
        (WithLp.toLp 2 ⇑((tracelessComplexBasis β).repr X)) =
      WithLp.toLp 2 ⇑((tracelessComplexBasis β).repr (tracelessConj n (u : Matrix n n ℂ) X)) := by
  rw [Matrix.coe_tracelessAdjointColour, Matrix.toEuclideanCLM_toLp,
    ← toMatrix_tracelessComplexBasis_tracelessConj, LinearMap.toMatrix_mulVec_repr]

/-- The colour on complexified coordinates at the Pauli basis (`c = 2`) and `u = σ₃`. Exercises:
(i) premise satisfiability only (the trace-orthogonality of the basis at `c = 2`). -/
example (X : tracelessSubmodule (Fin 2)) :
    (Matrix.tracelessAdjointColour Matrix.pauliTracelessBasis
        (fun a a' ↦ by rw [Matrix.coe_pauliTracelessBasis, Matrix.coe_pauliTracelessBasis,
          Matrix.trace_pauli_mul_pauli])
        (two_ne_zero : (2 : ℂ) ≠ 0) ⟨Matrix.pauli 2, Matrix.pauli_two_mem_unitary⟩ :
        EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3))
        (WithLp.toLp 2 ⇑((tracelessComplexBasis Matrix.pauliTracelessBasis).repr X)) =
      WithLp.toLp 2 ⇑((tracelessComplexBasis Matrix.pauliTracelessBasis).repr
        (tracelessConj (Fin 2) (Matrix.pauli 2) X)) :=
  tracelessAdjointColour_toLp_repr_tracelessComplexBasis _ _ _ _ X

end LatticeGauge.LargeField

/-- info:
'LatticeGauge.LargeField.real_smul_matrix_eq_coe_smul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.real_smul_matrix_eq_coe_smul

/-- info:
'LatticeGauge.LargeField.coe_mem_tracelessSubmodule'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.coe_mem_tracelessSubmodule

/-- info:
'LatticeGauge.LargeField.tracelessSelfAdjoint_eq_realForm'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.tracelessSelfAdjoint_eq_realForm

/-- info:
'LatticeGauge.LargeField.tracelessComplexBasis'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.tracelessComplexBasis

/-- info:
'LatticeGauge.LargeField.coe_tracelessComplexBasis'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.coe_tracelessComplexBasis

/-- info:
'LatticeGauge.LargeField.toMatrix_tracelessComplexBasis_tracelessConj'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.toMatrix_tracelessComplexBasis_tracelessConj

/-- info:
'LatticeGauge.LargeField.tracelessAdjointColour_toLp_repr_tracelessComplexBasis'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.tracelessAdjointColour_toLp_repr_tracelessComplexBasis
