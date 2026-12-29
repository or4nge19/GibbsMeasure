/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ConnectedTreeContraction
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.PairContractionChangeForm

/-!
# The block term of the connected tree expansion in operator form

The block term `replicaTreeSum r G x e B` is the sum over the spanning trees `T` of `B` of the
cube integrals of the replicated expectation of `Δ_{ℓ₀} ⋯ Δ_{ℓ_{k-1}} x` at the forest
interpolation point restricted to the pairs inside `B` (`replicaTreeSum_eq_sum_setIntegral`). The
replicated expectation at weights `ζ` is the constant term of Bourbaki's change-of-form map along
an alternating form of the replicated covariance `C(ζ)`
(`replicaExpectation_eq_algebraMapInv_changeForm`), and the change of form commutes with every
second-order contraction `Δ_ℓ` (`changeForm_pairContraction`). Together:

* `exists_replicaTreeSum_eq_sum_setIntegral_algebraMapInv_changeForm`: there are alternating forms
  `β ζ` with the values `∑ a b, C(ζ) a b (ū_b v_a - u_a v̄_b)` such that the block term is
  `∑_T ∫_{[0,1]^T} ε₀ (Δ_{e_T 0} ⋯ Δ_{e_T (k-1)} (changeForm (β ζ_T(h)) x)) dh`, with
  `ε₀ = algebraMapInv` the constant term and `ζ_T(h)` the restricted forest interpolation point.

No exponential of a contraction is defined: the change of form along `β ζ` is the object used,
with `changeForm (u y) = u changeForm y - β ζ (u, ·) ⌋ changeForm y`
(`CliffordAlgebra.changeForm_ι_mul`), while `Δ_{C(ζ)} (u y) = u Δ_{C(ζ)} y - β ζ (u, ·) ⌋ y`
(`pairContraction_ι_mul_eq_sub_contractLeft`).
-/

@[expose] public section

open Finset MeasureTheory SimpleGraph

namespace ExteriorAlgebra

variable {κ V : Type*} [Fintype κ] [LinearOrder κ] [Fintype V] [DecidableEq V]

/-- **The block term in operator form.** In place of an exponential `e^{Δ[s]}` this uses the
change of form along an alternating form of the replicated covariance (no exponential is defined),
and `x` is any element in place of a product of copies. There are bilinear forms `β ζ`,
alternating (`hβ ζ : (β ζ).toQuadraticMap = 0 - 0`), with
`β ζ u v = ∑ a b, C(ζ) a b (ū_b v_a - u_a v̄_b)` for `C(ζ) = replicaCovariance r G ζ`, such that
`replicaTreeSum r G x e B` is the sum over the spanning trees `T` of `B` of
`∫_{[0,1]^T} ε₀ (Δ_{e_T 0} ⋯ Δ_{e_T (k-1)} (changeForm (hβ ζ_T(h)) x)) dh`: the constant term
`ε₀ = algebraMapInv` of the contractions along the edges of `T`, applied after the change of form
at the forest interpolation point `ζ_T(h)` restricted to the pairs inside `B`. -/
theorem exists_replicaTreeSum_eq_sum_setIntegral_algebraMapInv_changeForm (r : κ → V)
    (G : Matrix κ κ ℂ) (x : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ))
    (e : ∀ σ : Finset (Sym2 V), Fin #σ ≃ σ) (B : Finset V) :
    ∃ (β : (Sym2 V → ℂ) → LinearMap.BilinForm ℂ (κ ×ₗ Fin 2 → ℂ))
      (hβ : ∀ ζ, (β ζ).toQuadraticMap = 0 - 0),
      (∀ ζ u v, β ζ u v = ∑ a, ∑ b, replicaCovariance r G ζ a b *
        (u (toLex (b, 1)) * v (toLex (a, 0)) - u (toLex (a, 0)) * v (toLex (b, 1)))) ∧
      replicaTreeSum r G x e B = ∑ T ∈ treesOn B, ∫ h in Set.Icc (0 : T → ℝ) 1,
        algebraMapInv ((List.ofFn fun l ↦ pairContraction
          (Matrix.of fun a b ↦ if s(r a, r b) = (e T l : Sym2 V) then G a b else 0)).prod
          (CliffordAlgebra.changeForm (hβ fun p ↦ if p ∈ B.sym2 then
            (forestInterpolation T (Function.updateFinset 0 T h) 0 p : ℂ) else 0) x)) := by
  choose β hβv hβ using fun ζ : Sym2 V → ℂ ↦
    exists_bilinForm_eq_sum_mul_sub (replicaCovariance r G ζ)
  refine ⟨β, hβ, hβv, ?_⟩
  rw [replicaTreeSum_eq_sum_setIntegral]
  refine sum_congr rfl fun T _ ↦ ?_
  congr 1
  funext h
  set ζ : Sym2 V → ℂ := fun p ↦ if p ∈ B.sym2 then
    (forestInterpolation T (Function.updateFinset 0 T h) 0 p : ℂ) else 0
  rw [replicaExpectation_eq_algebraMapInv_changeForm r G ζ (hβv ζ) (hβ ζ)]
  congr 1
  have hc : Commute (CliffordAlgebra.changeForm (hβ ζ) :
      Module.End ℂ (ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)))
      (List.ofFn fun l ↦ pairContraction
        (Matrix.of fun a b ↦ if s(r a, r b) = (e T l : Sym2 V) then G a b else 0)).prod := by
    refine Commute.list_prod_right _ _ fun D hD ↦ ?_
    obtain ⟨l, rfl⟩ := List.mem_ofFn.1 hD
    refine LinearMap.ext fun y ↦ ?_
    rw [Module.End.mul_apply, Module.End.mul_apply]
    exact changeForm_pairContraction _ (hβ ζ) y
  have h2 := LinearMap.congr_fun hc.eq x
  rwa [Module.End.mul_apply, Module.End.mul_apply] at h2

end ExteriorAlgebra
