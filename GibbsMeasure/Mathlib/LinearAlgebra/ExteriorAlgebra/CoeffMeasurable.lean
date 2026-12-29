/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.CoeffContinuousFinite
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ConnectedTreeContinuous
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ReflectionPositivity
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

/-!
# Grassmann-valued maps with measurable coefficients

Measurability counterparts, on an arbitrary measurable parameter space, of the coefficientwise
continuity of `CoeffContinuous` and `ConnectedTreeContinuous`: a map into the exterior algebra
whose coefficients in the ordered monomial basis are measurable stays so under substitutions with
measurable matrices, and the Gaussian quadratic form, linear functionals and the connected tree
functional of such maps are measurable.

* `ExteriorAlgebra.measurable_repr_map_pairMap`, `ExteriorAlgebra.measurable_repr_gaussianForm`,
  `ExteriorAlgebra.measurable_apply_of_measurable_repr`, `ExteriorAlgebra.measurable_connectedTree`.

## Searches

Pinned Mathlib and Mathlib master `upstream-master-20261111`: no measurability statement under
`Mathlib/LinearAlgebra/ExteriorAlgebra` or `Mathlib/LinearAlgebra/CliffordAlgebra` (declaration
search for `measurable`), and no file of `Mathlib/MeasureTheory` mentions `ExteriorAlgebra`. In the
carrier, `ExteriorAlgebra.measurable_repr_of_expansion` (a FIXED map with a monomial expansion) and
`ExteriorAlgebra.measurable_repr_mul` (products), both in `CoeffBound.lean`, are the nearest
statements; the substitution by parameter-dependent matrices, the Gaussian form of a measurable
matrix family and the tree functional at a measurable covariance are not among them. The
model-level `measurable_repr_*` statements of `Model/AbelianGauge` are about specific insertions.
-/

@[expose] public section

open Finset Module

namespace ExteriorAlgebra

variable {α : Type*} [MeasurableSpace α]

/-- **A linear functional of a map with measurable coefficients is measurable.** -/
theorem measurable_apply_of_measurable_repr {I M : Type*} [AddCommGroup M] [Module ℂ M]
    [Finite I] [LinearOrder I] (b : Basis I ℂ M) (L : ExteriorAlgebra ℂ M →ₗ[ℂ] ℂ)
    {x : α → ExteriorAlgebra ℂ M} (hx : ∀ S, Measurable fun a ↦ b.ExteriorAlgebra.repr (x a) S) :
    Measurable fun a ↦ L (x a) := by
  have := Fintype.ofFinite I
  have h : (fun a ↦ L (x a)) =
      fun a ↦ ∑ S, b.ExteriorAlgebra.repr (x a) S * L (b.ExteriorAlgebra S) := by
    funext a
    conv_lhs => rw [← b.ExteriorAlgebra.sum_repr (x a)]
    simp only [map_sum, map_smul, smul_eq_mul]
  rw [h]
  exact Finset.measurable_sum _ fun S _ ↦ (hx S).mul_const _

section PairMap

variable {κ V : Type*} [Fintype κ] [LinearOrder κ] [Finite V] [LinearOrder V]

/-- **The coefficients of a substitution are measurable where its data are**: if the entries of
`P a`, `Q a` and the coefficients of `x a` are measurable, so are the coefficients of
`map (pairMap (P a) (Q a)) (x a)` (they are continuous in the data,
`continuous_repr_map_pairMap_sum_of_finite`). -/
theorem measurable_repr_map_pairMap {P Q : α → Matrix V κ ℂ}
    {x : α → ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)}
    (hP : ∀ i j, Measurable fun a ↦ P a i j) (hQ : ∀ i j, Measurable fun a ↦ Q a i j)
    (hx : ∀ T, Measurable fun a ↦ (Pi.basisFun ℂ (κ ×ₗ Fin 2)).ExteriorAlgebra.repr (x a) T)
    (S : Finset (V ×ₗ Fin 2)) :
    haveI : Finite (V ×ₗ Fin 2) := inferInstanceAs (Finite (V × Fin 2))
    Measurable fun a ↦ (Pi.basisFun ℂ (V ×ₗ Fin 2)).ExteriorAlgebra.repr
      (map (pairMap (P a) (Q a)) (x a)) S := by
  have : Finite (V ×ₗ Fin 2) := inferInstanceAs (Finite (V × Fin 2))
  have hg : Measurable fun a ↦ ((fun i j ↦ P a i j : V → κ → ℂ), (fun i j ↦ Q a i j : V → κ → ℂ),
      fun T ↦ (Pi.basisFun ℂ (κ ×ₗ Fin 2)).ExteriorAlgebra.repr (x a) T) :=
    (measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun j ↦ hP i j).prodMk
      ((measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun j ↦ hQ i j).prodMk
        (measurable_pi_iff.2 hx))
  have h : (fun a ↦ (Pi.basisFun ℂ (V ×ₗ Fin 2)).ExteriorAlgebra.repr
      (map (pairMap (P a) (Q a)) (x a)) S) =
      (fun p : (V → κ → ℂ) × (V → κ → ℂ) × (Finset (κ ×ₗ Fin 2) → ℂ) ↦
        (Pi.basisFun ℂ (V ×ₗ Fin 2)).ExteriorAlgebra.repr (map (pairMap (Matrix.of p.1)
          (Matrix.of p.2.1)) (∑ T, p.2.2 T • (Pi.basisFun ℂ (κ ×ₗ Fin 2)).ExteriorAlgebra T))
            S) ∘ fun a ↦ ((fun i j ↦ P a i j : V → κ → ℂ), (fun i j ↦ Q a i j : V → κ → ℂ),
              fun T ↦ (Pi.basisFun ℂ (κ ×ₗ Fin 2)).ExteriorAlgebra.repr (x a) T) := by
    funext a
    simp only [Function.comp_apply]
    conv_lhs => rw [← (Pi.basisFun ℂ (κ ×ₗ Fin 2)).ExteriorAlgebra.sum_repr (x a)]
    rfl
  rw [h]
  exact (continuous_repr_map_pairMap_sum_of_finite S).measurable.comp hg

end PairMap

section Gaussian

variable {κ : Type*} [Fintype κ] [LinearOrder κ]

/-- **The Gaussian quadratic form of a measurable matrix has measurable coefficients**:
`-ψ̄ D ψ = -∑ᵢⱼ Dᵢⱼ ψ̄ᵢ ψⱼ` is linear in the entries. -/
theorem measurable_repr_gaussianForm {D : α → Matrix κ κ ℂ}
    (hD : ∀ i j, Measurable fun a ↦ D a i j) (S : Finset (κ ×ₗ Fin 2)) :
    Measurable fun a ↦
      (Pi.basisFun ℂ (κ ×ₗ Fin 2)).ExteriorAlgebra.repr (gaussianForm (D a)) S := by
  have h : (fun a ↦ (Pi.basisFun ℂ (κ ×ₗ Fin 2)).ExteriorAlgebra.repr (gaussianForm (D a)) S) =
      fun a ↦ -∑ i, ∑ j, D a i j * (Pi.basisFun ℂ (κ ×ₗ Fin 2)).ExteriorAlgebra.repr
        (ι ℂ (Pi.single (toLex (i, 1)) 1 : κ ×ₗ Fin 2 → ℂ) *
          ι ℂ (Pi.single (toLex (j, 0)) 1 : κ ×ₗ Fin 2 → ℂ)) S := by
    funext a
    simp only [gaussianForm, map_neg, map_sum, map_smul, Finsupp.neg_apply,
      Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul]
  rw [h]
  exact (Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
    (hD i j).mul_const _).neg

end Gaussian

section Tree

variable {X : Type*} [Fintype X] [LinearOrder X]

/-- **The connected tree functional of measurable data is measurable**: for measurable covariance
entries `G a i j` and arguments `V a i` with measurable coefficients, `a ↦ T_n(V a)` at `G a` is
measurable (`continuous_connectedTree`). -/
theorem measurable_connectedTree {m : ℕ} (e : ∀ σ : Finset (Sym2 (Fin m)), Fin #σ ≃ σ)
    {G : α → Matrix X X ℂ} (hG : ∀ i j, Measurable fun a ↦ G a i j)
    {V : α → Fin m → ExteriorAlgebra ℂ (X ×ₗ Fin 2 → ℂ)}
    (hV : ∀ i S, Measurable fun a ↦ (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (V a i) S) :
    Measurable fun a ↦ connectedTree (G a) e (V a) := by
  have hg : Measurable fun a ↦ ((fun i j ↦ G a i j : X → X → ℂ),
      fun i S ↦ (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (V a i) S) :=
    (measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun j ↦ hG i j).prodMk
      (measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun S ↦ hV i S)
  have h : (fun a ↦ connectedTree (G a) e (V a)) =
      (fun p : (X → X → ℂ) × (Fin m → Finset (X ×ₗ Fin 2) → ℂ) ↦
        connectedTree (Matrix.of p.1) e fun i ↦
          (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.equivFun.symm (p.2 i)) ∘
        fun a ↦ ((fun i j ↦ G a i j : X → X → ℂ),
          fun i S ↦ (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (V a i) S) := by
    funext a
    simp only [Function.comp_apply]
    congr 1
    funext i
    have hv : (fun S ↦ (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (V a i) S) =
        (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.equivFun (V a i) := by
      funext S
      rw [Module.Basis.equivFun_apply]
    rw [hv, LinearEquiv.symm_apply_apply]
  rw [h]
  exact (continuous_connectedTree e).measurable.comp hg

end Tree

end ExteriorAlgebra

/-- info:
'ExteriorAlgebra.measurable_apply_of_measurable_repr'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ExteriorAlgebra.measurable_apply_of_measurable_repr

/-- info:
'ExteriorAlgebra.measurable_repr_map_pairMap'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ExteriorAlgebra.measurable_repr_map_pairMap

/-- info:
'ExteriorAlgebra.measurable_repr_gaussianForm'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ExteriorAlgebra.measurable_repr_gaussianForm

/-- info:
'ExteriorAlgebra.measurable_connectedTree'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ExteriorAlgebra.measurable_connectedTree
