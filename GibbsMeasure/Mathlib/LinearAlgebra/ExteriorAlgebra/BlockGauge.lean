/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.BlockIntegration
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.FieldReplacement

/-!
# Gauge covariance of the Gaussian block integration

A gauge `g : κ → Rˣ` of the integrated generator pairs, `ψₜ ↦ gₜ ψₜ`, `ψ̄ₜ ↦ gₜ⁻¹ ψ̄ₜ`
(`pairMap (diagonal g) (diagonal g⁻¹)`), has determinant `∏ gₜ ∏ gₜ⁻¹ = 1`, so it leaves the
partial Berezin integral unchanged (`berezinPartial_map_pairMap`,
`berezinPartial_map_pairMap_gauge`). It carries the block action with the external fields
`h Φ`, `h⁻¹ Φ̄` (`h : μ → Rˣ` a gauge of the coarse sites) to the block action of the
conjugated operators `g⁻¹ 𝒟 g`, `h⁻¹ 𝒜 g`, `h 𝒜' g⁻¹` with the external fields `Φ`, `Φ̄`
(`map_blockAction_gauge`). Hence (`berezinPartial_exp_blockAction_mul_gauge`)

  `∫ exp (blockAction 𝒟 𝒜 𝒜' b (h Φ) (h⁻¹ Φ̄)) F =`
  `  ∫ exp (blockAction (g⁻¹ 𝒟 g) (h⁻¹ 𝒜 g) (h 𝒜' g⁻¹) b Φ Φ̄) (F ∘ gauge)`.

This is the Grassmann part of the removal of the real gauge `ω_k` in the exact block density
identity ([NL1, prop:rg-step-density-identity]): the change of variables `Ψ ↦ e^{i e ω} Ψ`,
`Ψ̄ ↦ e^{-i e ω} Ψ̄` leaves the Berezin functional unchanged, and the outgoing phases
`e^{± i e ω}` of the block Gaussian are absorbed by the coarse gauge `h`.

## References

* [NL1] *Nonlinear renormalization step* (`NLM1.tex` of the paper host), proof of
  prop:rg-step-density-identity.
-/

@[expose] public section

open Finset Module Matrix

namespace ExteriorAlgebra

variable {R κ μ N : Type*} [CommRing R] [Fintype κ] [LinearOrder κ] [Fintype μ]
  [AddCommGroup N] [Module R N]

/-- The determinant of a substitution `pairMap P Q` of the generator pairs is `det P * det Q`. -/
theorem det_comp_basisFun_pairMap (P Q : Matrix κ κ R) :
    (Pi.basisFun R (κ ×ₗ Fin 2)).det (pairMap P Q ∘ Pi.basisFun R (κ ×ₗ Fin 2)) =
      P.det * Q.det := by
  have h1 := berezin_map (Pi.basisFun R (κ ×ₗ Fin 2)) (Pi.basisFun R (κ ×ₗ Fin 2)) (pairMap P Q)
    ((Pi.basisFun R (κ ×ₗ Fin 2)).ExteriorAlgebra Finset.univ)
  rw [berezin_map_pairMap, berezin_basis_univ] at h1
  simp only [mul_one] at h1
  exact h1.symm

/-- **A substitution of the integration pairs** multiplies the partial integral by
`det P * det Q`. -/
theorem berezinPartial_map_pairMap (P Q : Matrix κ κ R)
    (x : ExteriorAlgebra R ((κ ×ₗ Fin 2 → R) × N)) :
    berezinPartial (Pi.basisFun R (κ ×ₗ Fin 2)) (map ((pairMap P Q).prodMap LinearMap.id) x) =
      (P.det * Q.det) • berezinPartial (Pi.basisFun R (κ ×ₗ Fin 2)) x := by
  rw [berezinPartial_map_prodMap, det_comp_basisFun_pairMap]

/-- **A gauge of the integration pairs** `ψₜ ↦ gₜ ψₜ`, `ψ̄ₜ ↦ gₜ⁻¹ ψ̄ₜ` leaves the partial integral
unchanged. -/
theorem berezinPartial_map_pairMap_gauge (g : κ → Rˣ)
    (x : ExteriorAlgebra R ((κ ×ₗ Fin 2 → R) × N)) :
    berezinPartial (Pi.basisFun R (κ ×ₗ Fin 2))
        (map ((pairMap (diagonal fun t ↦ (g t : R))
          (diagonal fun t ↦ (((g t)⁻¹ : Rˣ) : R))).prodMap LinearMap.id) x) =
      berezinPartial (Pi.basisFun R (κ ×ₗ Fin 2)) x := by
  rw [berezinPartial_map_pairMap, det_diagonal, det_diagonal, ← Finset.prod_mul_distrib,
    Finset.prod_eq_one fun t _ ↦ Units.mul_inv (g t), one_smul]

theorem pairMap_diagonal_sum_zero (p q a : κ → R) :
    pairMap (diagonal p) (diagonal q) (∑ t, a t • Pi.single (toLex (t, 0)) 1 : κ ×ₗ Fin 2 → R) =
      ∑ t, (a t * p t) • Pi.single (toLex (t, 0)) 1 := by
  simp only [map_sum, map_smul, pairMap_single_zero, diagonal_apply, ite_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, smul_smul]

theorem pairMap_diagonal_sum_one (p q a : κ → R) :
    pairMap (diagonal p) (diagonal q) (∑ t, a t • Pi.single (toLex (t, 1)) 1 : κ ×ₗ Fin 2 → R) =
      ∑ t, (a t * q t) • Pi.single (toLex (t, 1)) 1 := by
  simp only [map_sum, map_smul, pairMap_single_one, diagonal_apply, ite_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, smul_smul]

/-- **The block action is nilpotent**: a central Gaussian form minus a sum of products of pairs
of generators. -/
theorem isNilpotent_blockAction (𝒟 : Matrix κ κ R) (𝒜 𝒜' : Matrix μ κ R) (b : R)
    (φ φ' : μ → N) : IsNilpotent (blockAction 𝒟 𝒜 𝒜' b φ φ') := by
  have h1 : IsNilpotent (map (LinearMap.inl R (κ ×ₗ Fin 2 → R) N) (gaussianForm 𝒟)) :=
    (isNilpotent_gaussianForm 𝒟).map _
  have hc : map (LinearMap.inl R (κ ×ₗ Fin 2 → R) N) (gaussianForm 𝒟) ∈
      Subalgebra.center R (ExteriorAlgebra R ((κ ×ₗ Fin 2 → R) × N)) := by
    rw [map_gaussianForm]
    exact Subalgebra.neg_mem _ (sum_ι_mul_ι_mem_center _ _ _)
  refine Commute.isNilpotent_sub (Subalgebra.mem_center_iff.1 hc _).symm h1 ?_
  rw [Finset.smul_sum]
  exact isNilpotent_sum_smul_ι_mul_ι _ (fun _ ↦ b) _ _

variable [DecidableEq μ]

/-- **Gauge covariance of the block action**: the gauge `g` of the integration pairs carries the
block action of `𝒟, 𝒜, 𝒜'` with the external fields `h Φ`, `h⁻¹ Φ̄` to that of the conjugated
operators `g⁻¹ 𝒟 g`, `h⁻¹ 𝒜 g`, `h 𝒜' g⁻¹` with the external fields `Φ`, `Φ̄`. -/
theorem map_blockAction_gauge (𝒟 : Matrix κ κ R) (𝒜 𝒜' : Matrix μ κ R) (b : R) (φ φ' : μ → N)
    (g : κ → Rˣ) (h : μ → Rˣ) :
    map ((pairMap (diagonal fun t ↦ (g t : R))
        (diagonal fun t ↦ (((g t)⁻¹ : Rˣ) : R))).prodMap LinearMap.id)
      (blockAction 𝒟 𝒜 𝒜' b (fun z ↦ (h z : R) • φ z) fun z ↦ (((h z)⁻¹ : Rˣ) : R) • φ' z) =
    blockAction ((diagonal fun t ↦ (((g t)⁻¹ : Rˣ) : R)) * 𝒟 * diagonal fun t ↦ (g t : R))
      ((diagonal fun z ↦ (((h z)⁻¹ : Rˣ) : R)) * 𝒜 * diagonal fun t ↦ (g t : R))
      ((diagonal fun z ↦ (h z : R)) * 𝒜' * diagonal fun t ↦ (((g t)⁻¹ : Rˣ) : R)) b φ φ' := by
  set P : Matrix κ κ R := diagonal fun t ↦ (g t : R)
  set Q : Matrix κ κ R := diagonal fun t ↦ (((g t)⁻¹ : Rˣ) : R)
  set σ := (pairMap P Q).prodMap (LinearMap.id : N →ₗ[R] N)
  have hl : σ ∘ₗ LinearMap.inl R _ N = LinearMap.inl R _ N ∘ₗ pairMap P Q :=
    LinearMap.ext fun _ ↦ by simp [σ]
  have hr (v : N) : σ (LinearMap.inr R _ N v) = LinearMap.inr R _ N v := by simp [σ]
  have hG : map σ (map (LinearMap.inl R _ N) (gaussianForm 𝒟)) =
      map (LinearMap.inl R _ N) (gaussianForm (Q * 𝒟 * P)) := by
    have hP : Pᵀ = P := diagonal_transpose _
    rw [← hP, ← map_pairMap_gaussianForm]
    have e1 := DFunLike.congr_fun (map_comp_map (LinearMap.inl R _ N) σ) (gaussianForm 𝒟)
    have e2 := DFunLike.congr_fun (map_comp_map (pairMap P Q) (LinearMap.inl R _ N))
      (gaussianForm 𝒟)
    simp only [AlgHom.comp_apply] at e1 e2
    rw [e1, e2, hl]
  have hbar (z : μ) : σ (LinearMap.inr R _ N ((((h z)⁻¹ : Rˣ) : R) • φ' z) -
      LinearMap.inl R _ N (∑ t, 𝒜' z t • Pi.single (toLex (t, 1)) 1)) =
      (((h z)⁻¹ : Rˣ) : R) • (LinearMap.inr R _ N (φ' z) -
        LinearMap.inl R _ N (∑ t, ((diagonal fun z ↦ (h z : R)) * 𝒜' * Q) z t •
          Pi.single (toLex (t, 1)) 1)) := by
    have hs : (∑ t, (𝒜' z t * (((g t)⁻¹ : Rˣ) : R)) • Pi.single (toLex (t, 1)) 1 :
        κ ×ₗ Fin 2 → R) = (((h z)⁻¹ : Rˣ) : R) •
          ∑ t, ((diagonal fun z ↦ (h z : R)) * 𝒜' * Q) z t • Pi.single (toLex (t, 1)) 1 := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp only [Q, smul_smul, mul_diagonal, diagonal_mul]
      rw [← mul_assoc, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    rw [map_sub, hr, ← LinearMap.comp_apply σ, hl, LinearMap.comp_apply,
      pairMap_diagonal_sum_one, hs, map_smul, map_smul, smul_sub]
  have hunb (z : μ) : σ (LinearMap.inr R _ N ((h z : R) • φ z) -
      LinearMap.inl R _ N (∑ t, 𝒜 z t • Pi.single (toLex (t, 0)) 1)) =
      (h z : R) • (LinearMap.inr R _ N (φ z) -
        LinearMap.inl R _ N (∑ t, ((diagonal fun z ↦ (((h z)⁻¹ : Rˣ) : R)) * 𝒜 * P) z t •
          Pi.single (toLex (t, 0)) 1)) := by
    have hs : (∑ t, (𝒜 z t * (g t : R)) • Pi.single (toLex (t, 0)) 1 : κ ×ₗ Fin 2 → R) =
        (h z : R) • ∑ t, ((diagonal fun z ↦ (((h z)⁻¹ : Rˣ) : R)) * 𝒜 * P) z t •
          Pi.single (toLex (t, 0)) 1 := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp only [P, smul_smul, mul_diagonal, diagonal_mul]
      rw [← mul_assoc, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
    rw [map_sub, hr, ← LinearMap.comp_apply σ, hl, LinearMap.comp_apply,
      pairMap_diagonal_sum_zero, hs, map_smul, map_smul, smul_sub]
  rw [blockAction, blockAction, map_sub, hG, map_smul, map_sum]
  congr 2
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [map_mul, map_apply_ι, map_apply_ι, hbar, hunb, map_smul, map_smul, smul_mul_smul_comm,
    ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]

/-- **The gauge covariance of the block integration** (the Grassmann part of the removal of the
real gauge in [NL1, prop:rg-step-density-identity]): the partial integral of
`exp (blockAction 𝒟 𝒜 𝒜' b (h Φ) (h⁻¹ Φ̄)) F` equals that of the block action of the conjugated
operators `g⁻¹ 𝒟 g`, `h⁻¹ 𝒜 g`, `h 𝒜' g⁻¹` with the external fields `Φ`, `Φ̄`, times the gauge
transform of `F`. -/
theorem berezinPartial_exp_blockAction_mul_gauge
    [Module ℚ (ExteriorAlgebra R ((κ ×ₗ Fin 2 → R) × N))]
    (𝒟 : Matrix κ κ R) (𝒜 𝒜' : Matrix μ κ R) (b : R) (φ φ' : μ → N) (g : κ → Rˣ) (h : μ → Rˣ)
    (F : ExteriorAlgebra R ((κ ×ₗ Fin 2 → R) × N)) :
    berezinPartial (Pi.basisFun R (κ ×ₗ Fin 2))
        (IsNilpotent.exp (blockAction 𝒟 𝒜 𝒜' b (fun z ↦ (h z : R) • φ z)
          fun z ↦ (((h z)⁻¹ : Rˣ) : R) • φ' z) * F) =
      berezinPartial (Pi.basisFun R (κ ×ₗ Fin 2))
        (IsNilpotent.exp (blockAction
          ((diagonal fun t ↦ (((g t)⁻¹ : Rˣ) : R)) * 𝒟 * diagonal fun t ↦ (g t : R))
          ((diagonal fun z ↦ (((h z)⁻¹ : Rˣ) : R)) * 𝒜 * diagonal fun t ↦ (g t : R))
          ((diagonal fun z ↦ (h z : R)) * 𝒜' * diagonal fun t ↦ (((g t)⁻¹ : Rˣ) : R)) b φ φ') *
          map ((pairMap (diagonal fun t ↦ (g t : R))
            (diagonal fun t ↦ (((g t)⁻¹ : Rˣ) : R))).prodMap LinearMap.id) F) := by
  rw [← berezinPartial_map_pairMap_gauge g, map_mul,
    IsNilpotent.map_exp (isNilpotent_blockAction _ _ _ _ _ _) (map ((pairMap
      (diagonal fun t ↦ (g t : R)) (diagonal fun t ↦ (((g t)⁻¹ : Rˣ) : R))).prodMap
        (LinearMap.id : N →ₗ[R] N))), map_blockAction_gauge]

end ExteriorAlgebra
