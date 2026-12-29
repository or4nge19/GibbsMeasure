/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ConnectedTreeMultilinear
public import GibbsMeasure.Mathlib.Analysis.Calculus.FDeriv.MultilinearDiagonal

/-!
# Derivatives of the connected tree functional along a family of elements

For a family `V s` of elements whose coefficients `s ↦ (V s)_S` in the monomial basis are analytic
on an open set, `s ↦ T_n(V s, …, V s)` is analytic there
(`ExteriorAlgebra.analyticOnNhd_connectedTree_comp`): it is the continuous multilinear map
`connectedTreeCoeffMap` on the diagonal of the coefficient vectors. Its second derivative along
`[u, v]` is the sum over the vertices `i` of `T_n` with `A` at `i` plus the sum over the ordered
pairs `i ≠ j` of `T_n` with `B` at `i` and `C` at `j`, `V t` at the other vertices, where
`A_S = D²(V_S)(t)[u, v]`, `B_S = D(V_S)(t) u` and `C_S = D(V_S)(t) v`
(`ExteriorAlgebra.iteratedFDeriv_two_connectedTree_apply`): two derivatives of the multilinear
tree expression act on one vertex or on two different vertices.

## References

* A. Abdesselam and V. Rivasseau, *Trees, forests and jungles: a botanical garden for cluster
  expansions*, arXiv:hep-th/9409094 (1994).
-/

@[expose] public section

open Finset Function

namespace ExteriorAlgebra

variable {X : Type*} [Fintype X] [LinearOrder X] {H : Type*} [NormedAddCommGroup H]
  [NormedSpace ℂ H]

/-- **The connected tree functional along a coefficient-analytic family is analytic**: if every
coefficient `s ↦ (V s)_S` in the monomial basis is analytic on `U`, so is
`s ↦ T_n(V s, …, V s)`. -/
theorem analyticOnNhd_connectedTree_comp (G : Matrix X X ℂ) {n : ℕ}
    (e : ∀ σ : Finset (Sym2 (Fin n)), Fin #σ ≃ σ) {V : H → ExteriorAlgebra ℂ (X ×ₗ Fin 2 → ℂ)}
    {U : Set H}
    (hV : ∀ S, AnalyticOnNhd ℂ
      (fun s ↦ (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (V s) S) U) :
    AnalyticOnNhd ℂ (fun s ↦ connectedTree G e fun _ ↦ V s) U := by
  have hc : AnalyticOnNhd ℂ
      (fun s ↦ (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.equivFun (V s)) U :=
    AnalyticOnNhd.pi fun S ↦ by simpa only [Module.Basis.equivFun_apply] using hV S
  have hfun : (fun s ↦ connectedTree G e fun _ ↦ V s) = fun s ↦ connectedTreeCoeffMap G e
      fun _ ↦ (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.equivFun (V s) :=
    funext fun s ↦ (connectedTreeCoeffMap_apply_equivFun G e _).symm
  rw [hfun]
  exact fun s hs ↦ (connectedTreeCoeffMap G e).analyticAt.comp (AnalyticAt.pi fun _ ↦ hc s hs)

/-- **The second derivative of the connected tree functional along a family**: if the
coefficients `s ↦ (V s)_S` are `C²` at `t` and `A`, `B`, `C` have the coefficients
`A_S = D²(V_S)(t)[u, v]`, `B_S = D(V_S)(t) u` and `C_S = D(V_S)(t) v`, then
`D²(s ↦ T_n(V s, …, V s))(t)[u, v]` is `∑_i T_n(A at i) + ∑_i ∑_{j ≠ i} T_n(B at i, C at j)`, with
`V t` at the other vertices. -/
theorem iteratedFDeriv_two_connectedTree_apply (G : Matrix X X ℂ) {n : ℕ}
    (e : ∀ σ : Finset (Sym2 (Fin n)), Fin #σ ≃ σ) {V : H → ExteriorAlgebra ℂ (X ×ₗ Fin 2 → ℂ)}
    {t : H}
    (hV : ∀ S, ContDiffAt ℂ 2
      (fun s ↦ (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (V s) S) t)
    (u v : H) (A B C : ExteriorAlgebra ℂ (X ×ₗ Fin 2 → ℂ))
    (hA : ∀ S, (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr A S = iteratedFDeriv ℂ 2
      (fun s ↦ (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (V s) S) t ![u, v])
    (hB : ∀ S, (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr B S =
      fderiv ℂ (fun s ↦ (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (V s) S) t u)
    (hC : ∀ S, (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr C S =
      fderiv ℂ (fun s ↦ (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (V s) S) t v) :
    iteratedFDeriv ℂ 2 (fun s ↦ connectedTree G e fun _ ↦ V s) t ![u, v] =
      ∑ i, connectedTree G e (update (fun _ ↦ V t) i A) +
        ∑ i, ∑ j ∈ univ.erase i,
          connectedTree G e (update (update (fun _ ↦ V t) j C) i B) := by
  have hc : ContDiffAt ℂ 2
      (fun s ↦ (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.equivFun (V s)) t :=
    contDiffAt_pi.2 fun S ↦ by simpa only [Module.Basis.equivFun_apply] using hV S
  have hcd := (hc.differentiableAt (by simp)).hasFDerivAt
  have hfun : (fun s ↦ connectedTree G e fun _ ↦ V s) = fun s ↦ connectedTreeCoeffMap G e
      fun _ ↦ (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.equivFun (V s) :=
    funext fun s ↦ (connectedTreeCoeffMap_apply_equivFun G e _).symm
  have hD1 : ∀ (w : H) (W : ExteriorAlgebra ℂ (X ×ₗ Fin 2 → ℂ)),
      (∀ S, (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr W S =
        fderiv ℂ (fun s ↦ (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.repr (V s) S) t w) →
      fderiv ℂ (fun s ↦ (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.equivFun (V s)) t w =
        (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.equivFun W := fun w W hW ↦ by
    funext S
    have h := congrArg (fun L ↦ L w) (hasFDerivAt_pi'.1 hcd S).fderiv
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply] at h
    rw [← h]
    simp only [Module.Basis.equivFun_apply]
    exact (hW S).symm
  have hD2 : iteratedFDeriv ℂ 2
      (fun s ↦ (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.equivFun (V s)) t ![u, v] =
        (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.equivFun A := by
    funext S
    have h := congrArg (fun M ↦ M ![u, v])
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Finset (X ×ₗ Fin 2) ↦ ℂ)
        S).iteratedFDeriv_comp_left hc (i := 2) (by norm_num))
    simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
      ContinuousLinearMap.proj_apply] at h
    rw [← h]
    simp only [Function.comp_def, ContinuousLinearMap.proj_apply, Module.Basis.equivFun_apply]
    exact (hA S).symm
  have key : ∀ (F : Fin n → ExteriorAlgebra ℂ (X ×ₗ Fin 2 → ℂ))
      (w : Fin n → Finset (X ×ₗ Fin 2) → ℂ),
      (∀ k, w k = (Pi.basisFun ℂ (X ×ₗ Fin 2)).ExteriorAlgebra.equivFun (F k)) →
      connectedTreeCoeffMap G e w = connectedTree G e F := fun F w hw ↦ by
    rw [← connectedTreeCoeffMap_apply_equivFun]
    exact congrArg _ (funext hw)
  rw [hfun, (connectedTreeCoeffMap G e).iteratedFDeriv_two_apply_diagonal_comp hc u v, hD2,
    hD1 u B hB, hD1 v C hC]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine sum_congr rfl fun i _ ↦ key _ _ fun k ↦ ?_
    rcases eq_or_ne k i with rfl | hki
    · simp only [update_self]
    · simp only [update_of_ne hki]
  · refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ key _ _ fun k ↦ ?_
    rcases eq_or_ne k i with rfl | hki
    · simp only [update_self]
    · rcases eq_or_ne k j with rfl | hkj
      · simp only [update_of_ne hki, update_self]
      · simp only [update_of_ne hki, update_of_ne hkj]

end ExteriorAlgebra
