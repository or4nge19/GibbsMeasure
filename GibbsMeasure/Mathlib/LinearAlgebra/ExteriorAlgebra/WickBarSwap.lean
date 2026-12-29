/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.WickComparison
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ExtendByZero
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Pair expectations after a bar-swapping substitution

For the weighted identity Gaussian `exp (-∑ₜ νₜ ψ̄ₜ ψₜ)` and a pair substitution `ψ ↦ P ψ`,
`ψ̄ ↦ Q ψ̄`, the pair expectations are the kernel `K = Pᵀ ν⁻¹ Q`
(`prod_inv_mul_gaussianMoment_diagonal_pairMap_pair`). A substitution `g` of the generators that
exchanges the bars by matrices, `(g u)(j, 0) = ∑ₐ C₀ⱼₐ u(a, 1)`, `(g u)(j, 1) = ∑ₐ C₁ⱼₐ u(a, 0)`
(a charge conjugation `ψ ↦ 𝖢 ψ̄`, `ψ̄ ↦ -𝖢 ψ`), changes the kernel `K'` of a second substitution
into `-C₁ᵀ K'ᵀ C₀`.

## Main results

* `gaussianMoment_diagonal_pairMap_eq_of_barSwap`: if `Pᵀ ν⁻¹ Q = -C₁ᵀ (P'ᵀ ν⁻¹ Q')ᵀ C₀`, then
  `∫ exp (-∑ ν ψ̄ ψ) (P × Q) u (P × Q) v = ∫ exp (-∑ ν ψ̄ ψ) (P' × Q') (g u) (P' × Q') (g v)` for
  all `u`, `v`.
* `pairMap_fromCols_zero`: a pair substitution whose matrices vanish on the left columns reads
  only the right generators, `pairMap (fromCols 0 X) (fromCols 0 Y) = pairMap X Y ∘ (· ∘ inr)`.

The first statement is the comparison of the Wick covariances in the charge symmetry of
[NL1, prop:rgnl-symmetries] (QED3.tex:12450–12474 at 31a47c5): the kernel identity there is
`𝒢_U(-B)ᵀ = -𝖢⁻¹ 𝒢_U(B) 𝖢⁻¹`.

## References

* [NL1] *Nonlinear renormalization step*; QED3.tex 31a47c5, proof of prop:rgnl-symmetries.
-/

@[expose] public section

open Finset Module Matrix

namespace ExteriorAlgebra

variable {R κ κ' : Type*} [CommRing R] [Algebra ℚ R] [Fintype κ] [LinearOrder κ] [Fintype κ']
  [LinearOrder κ'] (ν : κ → Rˣ)

/-- **Pair expectations after a bar-swapping substitution**: for `g` with
`(g u)(j, 0) = ∑ₐ C₀ⱼₐ u(a, 1)` and `(g u)(j, 1) = ∑ₐ C₁ⱼₐ u(a, 0)`, if the kernels satisfy
`Pᵀ ν⁻¹ Q = -C₁ᵀ (P'ᵀ ν⁻¹ Q')ᵀ C₀`, the pair substitutions `(P, Q)` and `(P', Q') ∘ g` have the
same pair expectations for the weighted identity Gaussian. -/
theorem gaussianMoment_diagonal_pairMap_eq_of_barSwap (P Q P' Q' : Matrix κ κ' R)
    (C₀ C₁ : Matrix κ' κ' R) (g : (κ' ×ₗ Fin 2 → R) → κ' ×ₗ Fin 2 → R)
    (hg₀ : ∀ u j, g u (toLex (j, 0)) = ∑ a, C₀ j a * u (toLex (a, 1)))
    (hg₁ : ∀ u j, g u (toLex (j, 1)) = ∑ a, C₁ j a * u (toLex (a, 0)))
    (hK : Pᵀ * diagonal (fun t ↦ (((ν t)⁻¹ : Rˣ) : R)) * Q =
      -(C₁ᵀ * (P'ᵀ * diagonal (fun t ↦ (((ν t)⁻¹ : Rˣ) : R)) * Q')ᵀ * C₀))
    (u v : κ' ×ₗ Fin 2 → R) :
    gaussianMoment (diagonal fun t ↦ (ν t : R)) [pairMap P Q u, pairMap P Q v] =
      gaussianMoment (diagonal fun t ↦ (ν t : R)) [pairMap P' Q' (g u), pairMap P' Q' (g v)] := by
  have hu : IsUnit (∏ t, (((ν t)⁻¹ : Rˣ) : R)) := by
    rw [← Units.coe_prod]
    exact Units.isUnit _
  have hf : ∀ (M : Matrix κ' κ' R) (a b : κ' ×ₗ Fin 2 → R),
      ∑ j, ∑ k, M j k * (a (toLex (j, 0)) * b (toLex (k, 1)) -
        b (toLex (j, 0)) * a (toLex (k, 1))) =
      (fun j ↦ a (toLex (j, 0))) ⬝ᵥ M *ᵥ (fun k ↦ b (toLex (k, 1))) -
        (fun j ↦ b (toLex (j, 0))) ⬝ᵥ M *ᵥ (fun k ↦ a (toLex (k, 1))) := fun M a b ↦ by
    simp only [dotProduct, mulVec, mul_sum, mul_sub, sum_sub_distrib]
    congr 1 <;> exact sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ by ring
  have hg : ∀ (w : κ' ×ₗ Fin 2 → R),
      (fun j ↦ g w (toLex (j, 0))) = C₀ *ᵥ (fun a ↦ w (toLex (a, 1))) ∧
        (fun j ↦ g w (toLex (j, 1))) = C₁ *ᵥ (fun a ↦ w (toLex (a, 0))) := fun w ↦
    ⟨funext fun j ↦ hg₀ w j, funext fun j ↦ hg₁ w j⟩
  have hd : ∀ (K : Matrix κ' κ' R) (x y : κ' → R),
      (C₀ *ᵥ x) ⬝ᵥ K *ᵥ (C₁ *ᵥ y) = y ⬝ᵥ (C₁ᵀ * Kᵀ * C₀) *ᵥ x := fun K x y ↦ by
    rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, dotProduct_comm,
      ← vecMul_transpose, ← dotProduct_mulVec]
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  refine hu.mul_left_cancel ?_
  rw [prod_inv_mul_gaussianMoment_diagonal_pairMap_pair,
    prod_inv_mul_gaussianMoment_diagonal_pairMap_pair, hK, hf, hf, (hg u).1, (hg u).2, (hg v).1,
    (hg v).2, hd, hd, neg_mulVec, neg_mulVec, dotProduct_neg, dotProduct_neg]
  abel

omit [Algebra ℚ R] [Fintype κ] [LinearOrder κ] [Fintype κ'] [LinearOrder κ'] in
/-- **A pair substitution with zero left columns reads only the right generators**:
`pairMap (fromCols 0 X) (fromCols 0 Y) u = pairMap X Y (u ∘ inr)`. -/
theorem pairMap_fromCols_zero {α β : Type*} [Fintype α] [Fintype β] [LinearOrder β]
    [LinearOrder (α ⊕ β)] (X Y : Matrix κ β R) (u : (α ⊕ β) ×ₗ Fin 2 → R) :
    pairMap (fromCols (0 : Matrix κ α R) X) (fromCols 0 Y) u =
      pairMap X Y (u ∘ lexMap Sum.inr) := by
  ext q
  obtain ⟨⟨k, c⟩, rfl⟩ := toLex.surjective q
  simp only [pairMap, mulVecLin_apply, mulVec, dotProduct, reindex_apply, submatrix_apply,
    Equiv.symm_apply_apply]
  rw [← Equiv.sum_comp toLex, ← Equiv.sum_comp toLex]
  simp only [Fintype.sum_prod_type, Fintype.sum_sum_type, Function.comp_apply, lexMap,
    ofLex_toLex, Equiv.symm_apply_apply]
  fin_cases c <;> simp [blockDiagonal_apply]

end ExteriorAlgebra
