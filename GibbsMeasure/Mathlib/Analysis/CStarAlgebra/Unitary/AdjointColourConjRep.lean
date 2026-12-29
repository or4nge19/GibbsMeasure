/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.AdjointColour
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.ConjInvariant
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.ConjRepRestrict
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.TracelessAdjointColour
public import GibbsMeasure.Mathlib.RepresentationTheory.OrthogonalColour

/-!
# The adjoint colours as colours of the conjugation representation

The colour homomorphisms of the self-adjoint part and of the traceless self-adjoint matrices are
`Representation.toEuclideanUnitary` of the subrepresentations of `Unitary.conjRep` on these
invariant submodules:

* `Unitary.sum_smul_toEuclideanUnitary`: reconstruction intertwines the colour of a
  representation acting by conjugations with the conjugation on `A`;
* `selfAdjoint.adjointColour_eq_toEuclideanUnitary`;
* `Matrix.tracelessAdjointColour_eq_toEuclideanUnitary`;
* `Matrix.conjRep_pauli_two_pauli_zero` and
  `Matrix.toEuclideanUnitary_conjRep_pauli_apply_single_zero`: the conjugation by the non-scalar
  unitary `σ₃` moves `σ₁`, and its colour is not trivial.
-/

@[expose] public section

namespace Unitary

open scoped Matrix

variable {A : Type*} [CStarAlgebra A] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Reconstruction intertwines one orthogonal endomorphism with conjugation by `u`.
Only the action of this one unitary on the subspace is needed. -/
theorem sum_smul_toEuclideanUnitary_of_apply {𝔤 : Submodule ℝ A} (T : 𝔤 →ₗ[ℝ] 𝔤)
    (u : unitary A) (hu : ∀ x, (T x : A) = (u : A) * x * star (u : A))
    (b : Module.Basis κ ℝ 𝔤)
    (hT : (LinearMap.toMatrix b b T)ᵀ * LinearMap.toMatrix b b T = 1)
    (v : EuclideanSpace ℂ κ) :
    ∑ i, (T.toEuclideanUnitary b hT : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) v i •
        (b i : A) = (u : A) * (∑ i, v i • (b i : A)) * star (u : A) := by
  classical
  have hsmul (r : ℝ) (a : A) : (r : ℂ) • a = r • a := IsScalarTower.algebraMap_smul ℂ r a
  have hcol (j : κ) :
      ∑ i, (T.toEuclideanUnitary b hT : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
          (EuclideanSpace.single j 1) i • (b i : A) = (u : A) * (b j : A) * star (u : A) := by
    simp only [LinearMap.toEuclideanUnitary_apply_single, LinearMap.toMatrix_apply]
    have hh := congrArg (fun z : 𝔤 ↦ (z : A)) (b.sum_repr (T (b j)))
    simpa only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul, hsmul, hu] using hh
  have hv : v = ∑ j, v j • EuclideanSpace.single j 1 := by
    ext i
    simp [EuclideanSpace.single, Pi.single_apply]
  conv_lhs => rw [hv, map_sum]
  simp only [map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.smul_sum, hcol, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
    smul_mul_assoc]

/-- **Reconstruction intertwines the colour with the conjugation**: if `ρ` acts on a real subspace
`𝔤` of `A` by the conjugations `x ↦ w g x (w g)⋆`, reconstructing complex coordinates in the basis
`b` of `𝔤` intertwines `ρ.toEuclideanUnitary b hρ g` with the conjugation by `w g` on `A`. -/
theorem sum_smul_toEuclideanUnitary {G : Type*} [Monoid G] {𝔤 : Submodule ℝ A}
    (ρ : Representation ℝ G 𝔤) (w : G → unitary A)
    (hw : ∀ g x, (ρ g x : A) = (w g : A) * x * star (w g : A)) (b : Module.Basis κ ℝ 𝔤)
    (hρ : ∀ g, (LinearMap.toMatrix b b (ρ g))ᵀ * LinearMap.toMatrix b b (ρ g) = 1) (g : G)
    (v : EuclideanSpace ℂ κ) :
    ∑ i, (ρ.toEuclideanUnitary b hρ g : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) v i •
        (b i : A) = (w g : A) * (∑ i, v i • (b i : A)) * star (w g : A) :=
  sum_smul_toEuclideanUnitary_of_apply (ρ g) (w g) (hw g) b (hρ g) v

end Unitary

namespace selfAdjoint

variable {A : Type*} [CStarAlgebra A] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **The adjoint colour is the colour of the conjugation representation** on the self-adjoint
part, in the basis `b`. -/
theorem adjointColour_eq_toEuclideanUnitary (b : Module.Basis κ ℝ (selfAdjoint A))
    {τ : A →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) :
    adjointColour b τ hτ hb =
      ((Unitary.conjRep ℝ A).subrepresentation (selfAdjoint.submodule ℝ A)
        Submodule.IsUnitaryConjInvariant.le_comap).toEuclideanUnitary b
        (fun u ↦ transpose_toMatrix_unitaryConjLinear_mul_self hτ hb u) :=
  MonoidHom.ext fun _ ↦ rfl

end selfAdjoint

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {κ : Type*} [Fintype κ] [DecidableEq κ] {c : ℂ}

/-- **The traceless adjoint colour is the colour of the conjugation representation** on the
traceless self-adjoint matrices, in the basis `β`. -/
theorem tracelessAdjointColour_eq_toEuclideanUnitary
    (β : Module.Basis κ ℝ (tracelessSelfAdjoint n))
    (hβ : ∀ a a', ((β a : Matrix n n ℂ) * β a').trace = if a = a' then c else 0) (hc : c ≠ 0) :
    tracelessAdjointColour β hβ hc =
      ((Unitary.conjRep ℝ (Matrix n n ℂ)).subrepresentation (tracelessSelfAdjoint n)
        Submodule.IsUnitaryConjInvariant.le_comap).toEuclideanUnitary β
        (fun u ↦ transpose_toMatrix_tracelessUnitaryConj_mul_self hβ hc u) :=
  MonoidHom.ext fun _ ↦ rfl


/-- **Witness of `Unitary.conjRep` at a non-scalar unitary.** Exercises: (iii) NON-DEGENERACY.
The conjugation by `σ₃` sends `σ₁` to `-σ₁`, and `-σ₁ ≠ σ₁`. -/
theorem conjRep_pauli_two_pauli_zero :
    Unitary.conjRep ℝ (Matrix (Fin 2) (Fin 2) ℂ) ⟨pauli 2, pauli_two_mem_unitary⟩ (pauli 0) =
      -pauli 0 ∧ -pauli 0 ≠ pauli 0 := by
  have hstar : star (pauli 2) = pauli 2 := (isHermitian_pauli 2).eq
  refine ⟨?_, fun h ↦ ?_⟩
  · rw [Unitary.conjRep_apply]
    change pauli 2 * pauli 0 * star (pauli 2) = -pauli 0
    rw [hstar]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]
  · have h01 := congrFun (congrFun h 0) 1
    norm_num [pauli] at h01

/-- **Witness of `Representation.toEuclideanUnitary`.** Exercises: (iii) NON-DEGENERACY. At the
traceless `2 × 2` matrices with the Pauli basis, the colour of the conjugation by `σ₃` sends the
coordinate of `σ₁` to `-1` times itself (`σ₃ σ₁ σ₃⋆ = -σ₁`); the entry `-1 ≠ 1` is stated. -/
theorem toEuclideanUnitary_conjRep_pauli_apply_single_zero :
    (((Unitary.conjRep ℝ (Matrix (Fin 2) (Fin 2) ℂ)).subrepresentation
        (tracelessSelfAdjoint (Fin 2)) Submodule.IsUnitaryConjInvariant.le_comap).toEuclideanUnitary
        pauliTracelessBasis
        (fun u ↦ transpose_toMatrix_tracelessUnitaryConj_mul_self
          (fun a a' ↦ by
            rw [coe_pauliTracelessBasis, coe_pauliTracelessBasis, trace_pauli_mul_pauli])
          (two_ne_zero : (2 : ℂ) ≠ 0) u)
        ⟨pauli 2, pauli_two_mem_unitary⟩ :
        EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3))
      (EuclideanSpace.single 0 1) 0 = -1 := by
  have h := tracelessAdjointColour_pauli_apply_single_zero
  rwa [tracelessAdjointColour_eq_toEuclideanUnitary] at h

end Matrix

/-! ### Inference of `Submodule.IsUnitaryConjInvariant`

The class discharges the stability of a submodule under every unitary once the basis is typed at
the submodule (`selfAdjoint.submodule ℝ A`, `Matrix.tracelessSelfAdjoint n`); an old-typed basis
`Module.Basis κ ℝ (selfAdjoint A)` is retyped by `show … from` (a plain type ascription keeps the
old type). At matrices the lemmas over a C⋆-algebra need the `L²` operator norm
(`Matrix.Norms.L2Operator`). -/

section Inference

variable {A : Type*} [CStarAlgebra A] {κ : Type*} [Fintype κ] [DecidableEq κ]

example : (selfAdjoint.submodule ℝ A).IsUnitaryConjInvariant := inferInstance

example (n : Type*) [Fintype n] [DecidableEq n] :
    (Matrix.tracelessSelfAdjoint n).IsUnitaryConjInvariant :=
  inferInstance

example (b : Module.Basis κ ℝ (selfAdjoint.submodule ℝ A)) (u : unitary A) : True := by
  have := Unitary.abs_det_toMatrix_restrict_conjRep b (Submodule.IsUnitaryConjInvariant.le_comap u)
  trivial

open scoped Matrix.Norms.L2Operator in
example (n : Type*) [Fintype n] [DecidableEq n]
    (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (u : unitary (Matrix n n ℂ)) :
    True := by
  have := Unitary.abs_det_toMatrix_restrict_conjRep β (Submodule.IsUnitaryConjInvariant.le_comap u)
  trivial

example (b : Module.Basis κ ℝ (selfAdjoint.submodule ℝ A)) (u : unitary A) :
    |(LinearMap.toMatrix b b ((Unitary.conjRep ℝ A u).restrict
      (Submodule.IsUnitaryConjInvariant.le_comap u))).det| + 0 = 1 := by
  rw [Unitary.abs_det_toMatrix_restrict_conjRep, add_zero]

open scoped Matrix.Norms.L2Operator in
example (n : Type*) [Fintype n] [DecidableEq n]
    (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (u : unitary (Matrix n n ℂ)) :
    |(LinearMap.toMatrix β β ((Unitary.conjRep ℝ (Matrix n n ℂ) u).restrict
      (Submodule.IsUnitaryConjInvariant.le_comap u))).det| + 0 = 1 := by
  rw [Unitary.abs_det_toMatrix_restrict_conjRep, add_zero]

example (b : Module.Basis κ ℝ (selfAdjoint A)) (u : unitary A) : True := by
  have := Unitary.abs_det_toMatrix_restrict_conjRep
    (show Module.Basis κ ℝ (selfAdjoint.submodule ℝ A) from b)
    (Submodule.IsUnitaryConjInvariant.le_comap u)
  trivial

end Inference

/-! ### Axiom guards -/

/-- info:
'Unitary.sum_smul_toEuclideanUnitary'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Unitary.sum_smul_toEuclideanUnitary
/-- info:
'selfAdjoint.adjointColour_eq_toEuclideanUnitary'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms selfAdjoint.adjointColour_eq_toEuclideanUnitary
/-- info:
'Matrix.tracelessAdjointColour_eq_toEuclideanUnitary'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.tracelessAdjointColour_eq_toEuclideanUnitary
/-- info:
'Matrix.conjRep_pauli_two_pauli_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.conjRep_pauli_two_pauli_zero
/-- info:
'Matrix.toEuclideanUnitary_conjRep_pauli_apply_single_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.toEuclideanUnitary_conjRep_pauli_apply_single_zero
