/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ConnectedTreeContraction
public import GibbsMeasure.Mathlib.MeasureTheory.Integral.CubeIntegral
public import GibbsMeasure.Mathlib.Topology.Algebra.Module.Multilinear.FinitePi

/-!
# The connected tree functional as a multilinear map

The block term `replicaTreeSum r G x e B` of the connected tree expansion is the sum over the
spanning trees `T` of `B` of cube integrals of Gaussian expectations of the contractions of `x`
along `T` (`replicaTreeSum_eq_sum_setIntegral`); each integrand is linear in `x` and continuous
on the compact cube, so the block term is linear in `x` (`ExteriorAlgebra.replicaTreeSum_add`,
`ExteriorAlgebra.replicaTreeSum_smul`). The copies `F_i(Ψ^{(i)})` are linear in `F_i` and their
product is multilinear, so the connected tree functional `T_n(F_1, …, F_n)` is a multilinear map
(`ExteriorAlgebra.connectedTreeMultilinearMap`, with `connectedTree_update_add` and
`connectedTree_update_smul`). In the coefficients of its arguments in the monomial basis it is a
continuous multilinear map (`ExteriorAlgebra.connectedTreeCoeffMap`), the form in which it is
differentiated along a family of arguments.

## References

* A. Abdesselam and V. Rivasseau, *Trees, forests and jungles: a botanical garden for cluster
  expansions*, arXiv:hep-th/9409094 (1994), Thm. III.1.

## Searches

No declaration states the linearity of `replicaTreeSum` or the multilinearity of
`connectedTree` (declaration search for `replicaTreeSum` and `connectedTree` with `add`, `smul`,
`update`, `linear`, `Multilinear`, and for `replicaTreeSum r G (x + y)`).
-/

@[expose] public section

open Finset MeasureTheory SimpleGraph
open scoped ContDiff

namespace ExteriorAlgebra

open WeightedEven

section Block

variable {κ V : Type*} [Fintype κ] [LinearOrder κ] [Fintype V] [DecidableEq V]

/-- **The integrand of the block term is integrable on the cube**: for every edge set `T`, the
expectation of `x` at the forest interpolation point of `T`, restricted to the pairs inside `B`,
is continuous in the parameters `h ∈ [0, 1]^T`. -/
theorem integrableOn_replicaExpectation_forestInterpolation (r : κ → V) (G : Matrix κ κ ℂ)
    (x : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)) (B : Finset V) (T : Finset (Sym2 V)) :
    IntegrableOn (fun h : T → ℝ ↦ replicaExpectation r G x fun p ↦ if p ∈ B.sym2 then
      (forestInterpolation T (Function.updateFinset 0 T h) 0 p : ℂ) else 0) (Set.Icc 0 1) := by
  have hres : ContDiff ℝ ∞ fun s : Sym2 V → ℝ ↦
      fun p ↦ if p ∈ B.sym2 then (s p : ℂ) else 0 :=
    contDiff_pi.2 fun p ↦ by
      by_cases hp : p ∈ B.sym2
      · simp only [hp, ↓reduceIte]
        exact Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ (fun _ ↦ ℝ) p)
      · simp only [hp, ↓reduceIte]
        exact contDiff_const
  exact ((contDiff_replicaExpectation hres r G x).continuous.comp
    ((continuous_forestInterpolation T 0).comp
      (continuous_updateFinset T 0))).continuousOn.integrableOn_compact isCompact_Icc

/-- **The block term is additive** in the element `x`. -/
theorem replicaTreeSum_add (r : κ → V) (G : Matrix κ κ ℂ)
    (x y : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)) (e : ∀ σ : Finset (Sym2 V), Fin #σ ≃ σ)
    (B : Finset V) :
    replicaTreeSum r G (x + y) e B = replicaTreeSum r G x e B + replicaTreeSum r G y e B := by
  simp only [replicaTreeSum_eq_sum_setIntegral]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun T _ ↦ ?_
  refine (integral_congr_ae (Filter.Eventually.of_forall fun h ↦ ?_)).trans
    (integral_add (integrableOn_replicaExpectation_forestInterpolation r G _ B T)
      (integrableOn_replicaExpectation_forestInterpolation r G _ B T))
  simp only [replicaExpectation, map_add]

/-- **The block term is homogeneous** in the element `x`. -/
theorem replicaTreeSum_smul (r : κ → V) (G : Matrix κ κ ℂ) (c : ℂ)
    (x : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)) (e : ∀ σ : Finset (Sym2 V), Fin #σ ≃ σ)
    (B : Finset V) :
    replicaTreeSum r G (c • x) e B = c • replicaTreeSum r G x e B := by
  simp only [replicaTreeSum_eq_sum_setIntegral, Finset.smul_sum]
  refine sum_congr rfl fun T _ ↦ ?_
  rw [← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun h ↦ ?_)
  simp only [replicaExpectation, map_smul]

end Block

section Copies

variable {X : Type*} [Fintype X] [LinearOrder X]

/-- **The connected tree functional as a multilinear map**: `T_n(F_1, …, F_n)` is the block term
of all `n` copies, a linear function of the product of the copies `F_i(Ψ^{(i)})`, which is
multilinear in `(F_1, …, F_n)`. -/
noncomputable def connectedTreeMultilinearMap (G : Matrix X X ℂ) {n : ℕ}
    (e : ∀ σ : Finset (Sym2 (Fin n)), Fin #σ ≃ σ) :
    MultilinearMap (RingHom.id ℂ) (fun _ : Fin n ↦ ExteriorAlgebra ℂ (X ×ₗ Fin 2 → ℂ)) ℂ :=
  LinearMap.compMultilinearMap
    { toFun := fun x ↦ replicaTreeSum (fun a : Fin n ×ₗ X ↦ (ofLex a).1)
        (Matrix.of fun a b : Fin n ×ₗ X ↦ G (ofLex a).2 (ofLex b).2) x e univ
      map_add' := fun x y ↦ replicaTreeSum_add _ _ x y e univ
      map_smul' := fun c x ↦ replicaTreeSum_smul _ _ c x e univ }
    ((MultilinearMap.mkPiAlgebraFin ℂ n
        (ExteriorAlgebra ℂ ((Fin n ×ₗ X) ×ₗ Fin 2 → ℂ))).compLinearMap
      fun i ↦ (map (Function.ExtendByZero.linearMap ℂ ℂ
        (lexMap fun x : X ↦ (toLex (i, x) : Fin n ×ₗ X)))).toLinearMap)

@[simp]
theorem connectedTreeMultilinearMap_apply (G : Matrix X X ℂ) {n : ℕ}
    (e : ∀ σ : Finset (Sym2 (Fin n)), Fin #σ ≃ σ)
    (F : Fin n → ExteriorAlgebra ℂ (X ×ₗ Fin 2 → ℂ)) :
    connectedTreeMultilinearMap G e F = connectedTree G e F :=
  rfl

/-- **`T_n` is additive in each argument.** -/
theorem connectedTree_update_add (G : Matrix X X ℂ) {n : ℕ}
    (e : ∀ σ : Finset (Sym2 (Fin n)), Fin #σ ≃ σ)
    (F : Fin n → ExteriorAlgebra ℂ (X ×ₗ Fin 2 → ℂ)) (i : Fin n)
    (x y : ExteriorAlgebra ℂ (X ×ₗ Fin 2 → ℂ)) :
    connectedTree G e (Function.update F i (x + y)) =
      connectedTree G e (Function.update F i x) + connectedTree G e (Function.update F i y) :=
  (connectedTreeMultilinearMap G e).map_update_add F i x y

/-- **`T_n` is homogeneous in each argument.** -/
theorem connectedTree_update_smul (G : Matrix X X ℂ) {n : ℕ}
    (e : ∀ σ : Finset (Sym2 (Fin n)), Fin #σ ≃ σ)
    (F : Fin n → ExteriorAlgebra ℂ (X ×ₗ Fin 2 → ℂ)) (i : Fin n) (c : ℂ)
    (x : ExteriorAlgebra ℂ (X ×ₗ Fin 2 → ℂ)) :
    connectedTree G e (Function.update F i (c • x)) =
      c * connectedTree G e (Function.update F i x) :=
  (connectedTreeMultilinearMap G e).map_update_smul F i c x

/-- **The connected tree functional of the coefficient vectors**: `T_n` as a continuous
multilinear map of the coefficients `(F_i)_S` of its arguments in the monomial basis,
`v ↦ T_n(∑_S v_1(S) e_S, …, ∑_S v_n(S) e_S)`. -/
noncomputable def connectedTreeCoeffMap (G : Matrix X X ℂ) {n : ℕ}
    (e : ∀ σ : Finset (Sym2 (Fin n)), Fin #σ ≃ σ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin n ↦ Finset (X ×ₗ Fin 2) → ℂ) ℂ where
  toMultilinearMap := (connectedTreeMultilinearMap G e).compLinearMap fun _ ↦
    (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.equivFun.symm.toLinearMap
  cont := MultilinearMap.continuous_of_pi _

@[simp]
theorem connectedTreeCoeffMap_apply (G : Matrix X X ℂ) {n : ℕ}
    (e : ∀ σ : Finset (Sym2 (Fin n)), Fin #σ ≃ σ)
    (v : Fin n → Finset (X ×ₗ Fin 2) → ℂ) :
    connectedTreeCoeffMap G e v = connectedTree G e fun i ↦
      (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.equivFun.symm (v i) :=
  rfl

/-- `connectedTreeCoeffMap` at the coefficient vectors of `F_1, …, F_n` is `T_n(F_1, …, F_n)`. -/
theorem connectedTreeCoeffMap_apply_equivFun (G : Matrix X X ℂ) {n : ℕ}
    (e : ∀ σ : Finset (Sym2 (Fin n)), Fin #σ ≃ σ)
    (F : Fin n → ExteriorAlgebra ℂ (X ×ₗ Fin 2 → ℂ)) :
    connectedTreeCoeffMap G e (fun i ↦ (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.equivFun (F i))
      = connectedTree G e F := by
  simp only [connectedTreeCoeffMap_apply, LinearEquiv.symm_apply_apply]

end Copies

end ExteriorAlgebra
