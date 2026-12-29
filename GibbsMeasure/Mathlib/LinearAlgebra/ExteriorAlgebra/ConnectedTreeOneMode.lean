/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ConnectedTreeCopies

/-!
# The connected tree functionals at one mode

A datum for the connected tree functionals: one mode, covariance `g`, and the even element
`ψ̄ψ`. Its Gaussian expectation is `⟨ψ̄ψ⟩_g = -g` and its square vanishes, so
`T_1(ψ̄ψ) = -g` (`connectedTree_fin_one_unit_ι_mul_ι`) and the truncated expectation gives
`T_2(ψ̄ψ, ψ̄ψ) = -g²` (`connectedTree_fin_two_unit_ι_mul_ι`), non-zero for `g ≠ 0`.
-/

@[expose] public section

open Finset

namespace ExteriorAlgebra

open Matrix in
/-- **The Gaussian expectation of `ψ̄ψ` at one mode** with covariance `g` is `-g`. -/
theorem replicaExpectation_unit_ι_mul_ι (g : ℂ) :
    replicaExpectation (fun _ : Unit ↦ ()) (Matrix.of fun _ _ : Unit ↦ g)
      (ι ℂ (Pi.single (toLex ((), 1)) 1 : Unit ×ₗ Fin 2 → ℂ) *
        ι ℂ (Pi.single (toLex ((), 0)) 1 : Unit ×ₗ Fin 2 → ℂ)) 1 = -g := by
  have h0 : ∀ (P Q : Matrix Unit Unit ℂ) (w : Unit ×ₗ Fin 2 → ℂ) (t : Unit),
      pairMap P Q w (toLex (t, 0)) = ∑ j, P t j * w (toLex (j, 0)) := fun P Q w t ↦ by
    simp only [pairMap, mulVecLin_apply, mulVec, dotProduct, reindex_apply, submatrix_apply]
    simp only [blockDiagonal_apply, Equiv.symm_apply_apply]
    rw [← Equiv.sum_comp toLex]
    simp [Fintype.sum_prod_type]
  have h1 : ∀ (P Q : Matrix Unit Unit ℂ) (w : Unit ×ₗ Fin 2 → ℂ) (t : Unit),
      pairMap P Q w (toLex (t, 1)) = ∑ k, Q t k * w (toLex (k, 1)) := fun P Q w t ↦ by
    simp only [pairMap, mulVecLin_apply, mulVec, dotProduct, reindex_apply, submatrix_apply]
    simp only [blockDiagonal_apply, Equiv.symm_apply_apply]
    rw [← Equiv.sum_comp toLex]
    simp [Fintype.sum_prod_type]
  have hl := replicaExpectation_list_prod (fun _ : Unit ↦ ()) (Matrix.of fun _ _ : Unit ↦ g)
    [(Pi.single (toLex ((), 1)) 1 : Unit ×ₗ Fin 2 → ℂ), Pi.single (toLex ((), 0)) 1] 1
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hl
  rw [hl, gaussianMoment_one_pair, pairForm_apply]
  simp [h0, h1, replicaCovariance_one]

/-- **The connected tree functional of `ψ̄ψ` at one mode**: `T_1(ψ̄ψ) = -g`. -/
theorem connectedTree_fin_one_unit_ι_mul_ι (g : ℂ)
    (e : ∀ σ : Finset (Sym2 (Fin 1)), Fin #σ ≃ σ) :
    connectedTree (Matrix.of fun _ _ : Unit ↦ g) e (fun _ ↦
      ι ℂ (Pi.single (toLex ((), 1)) 1 : Unit ×ₗ Fin 2 → ℂ) *
        ι ℂ (Pi.single (toLex ((), 0)) 1 : Unit ×ₗ Fin 2 → ℂ)) = -g := by
  rw [connectedTree_fin_one]
  exact replicaExpectation_unit_ι_mul_ι g

/-- **The connected tree functional of two copies of `ψ̄ψ` at one mode**: `T_2(ψ̄ψ, ψ̄ψ) = -g²`,
non-zero for `g ≠ 0`; the truncated expectation `⟨(ψ̄ψ)²⟩ - ⟨ψ̄ψ⟩² = 0 - (-g)²`. -/
theorem connectedTree_fin_two_unit_ι_mul_ι (g : ℂ)
    (e : ∀ σ : Finset (Sym2 (Fin 2)), Fin #σ ≃ σ) :
    connectedTree (Matrix.of fun _ _ : Unit ↦ g) e (fun _ ↦
      ι ℂ (Pi.single (toLex ((), 1)) 1 : Unit ×ₗ Fin 2 → ℂ) *
        ι ℂ (Pi.single (toLex ((), 0)) 1 : Unit ×ₗ Fin 2 → ℂ)) = -g ^ 2 := by
  have hzero : replicaExpectation (fun _ : Unit ↦ ()) (Matrix.of fun _ _ : Unit ↦ g) 0 1 = 0 := by
    simp only [replicaExpectation, map_zero]
  rw [connectedTree_fin_two (F := fun _ ↦
      ι ℂ (Pi.single (toLex ((), 1)) 1 : Unit ×ₗ Fin 2 → ℂ) *
        ι ℂ (Pi.single (toLex ((), 0)) 1 : Unit ×ₗ Fin 2 → ℂ)) _ e
      fun _ ↦ ι_mul_ι_mem_even _ _,
    ι_mul_ι_mul_self, replicaExpectation_unit_ι_mul_ι, hzero]
  ring

end ExteriorAlgebra
