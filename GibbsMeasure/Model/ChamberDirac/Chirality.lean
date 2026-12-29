/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.Gauge

/-!
# Spin conjugation of the chamber Dirac matrix and the chirality identity

A spin matrix `S` with right inverse `S'` acts on chamber fields site by site, `1 ⊗ S`. Conjugating
the chamber Dirac matrix by it conjugates its spin matrices:
`(1 ⊗ S) 𝒟_γ (1 ⊗ S') = 𝒟_{S γ S'}` (`one_kronecker_mul_chamberDirac_mul_one_kronecker`). For a
chirality `γ₅` (`γ₅² = 1`, `γ₅ γ_μ γ₅ = -γ_μ`) and Hermitian `γ`, this is FBM1's adjoint identity
`D_A^* = γ₅ D_A γ₅` (`one_kronecker_mul_chamberDirac_mul_one_kronecker_eq_conjTranspose`).

## References

* FBM1: *Chamber fermion locality and local integration*, §2.1 (dirac-realpart).
-/

@[expose] public section

open Finset Function Matrix
open scoped Kronecker

namespace AffineSignedPerm

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
  (u : CubicalCell X (Fin (n + 1)) 1 → Circle)

omit [Fintype X] [Fintype s] in
/-- The blocks of the chamber Dirac matrix between two chamber sites. -/
theorem chamberDirac_submatrix (γ : Fin (n + 1) → Matrix s s ℂ)
    (x y : X × SignedPerm (Fin (n + 1))) :
    (chamberDirac p γ w ρ M u).submatrix (Prod.mk x) (Prod.mk y) =
      (if x = y then (M : ℂ) • (1 : Matrix s s ℂ) else 0) -
        ∑ i, if chamberNeighbor p x i = y then
          (bondPhase p u x i : ℂ) • bondHopping γ w ρ x.2 i else 0 := by
  ext α β
  simp only [submatrix_apply, chamberDirac_apply, Matrix.sub_apply, Matrix.sum_apply]
  congr 1
  · by_cases h : x = y
    · subst h
      simp [Matrix.one_apply]
    · simp [h]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp

/-- Spin conjugation of a hopping block. -/
theorem mul_bondHopping_mul {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (γ : Fin (n + 1) → Matrix s s ℂ) (r : SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) :
    S * bondHopping γ w ρ r i * S' = bondHopping (fun μ ↦ S * γ μ * S') w ρ r i := by
  simp only [bondHopping, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_one, hS, Finset.mul_sum, Finset.sum_mul]

/-- **Spin conjugation of the chamber Dirac matrix**: `(1 ⊗ S) 𝒟_γ (1 ⊗ S') = 𝒟_{S γ S'}` for
`S S' = 1`. -/
theorem one_kronecker_mul_chamberDirac_mul_one_kronecker {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (γ : Fin (n + 1) → Matrix s s ℂ) :
    (1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S *
        chamberDirac p γ w ρ M u * ((1 : Matrix _ _ ℂ) ⊗ₖ S') =
      chamberDirac p (fun μ ↦ S * γ μ * S') w ρ M u := by
  ext a b
  rw [one_kronecker_mul_mul_one_kronecker_apply, chamberDirac_submatrix]
  change _ = (chamberDirac p (fun μ ↦ S * γ μ * S') w ρ M u).submatrix (Prod.mk a.1)
    (Prod.mk b.1) a.2 b.2
  rw [chamberDirac_submatrix]
  have key : S * ((if a.1 = b.1 then (M : ℂ) • (1 : Matrix s s ℂ) else 0) -
      ∑ i, if chamberNeighbor p a.1 i = b.1 then
        (bondPhase p u a.1 i : ℂ) • bondHopping γ w ρ a.1.2 i else 0) * S' =
      (if a.1 = b.1 then (M : ℂ) • (1 : Matrix s s ℂ) else 0) -
        ∑ i, if chamberNeighbor p a.1 i = b.1 then
          (bondPhase p u a.1 i : ℂ) • bondHopping (fun μ ↦ S * γ μ * S') w ρ a.1.2 i else 0 := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Finset.mul_sum, Finset.sum_mul]
    congr 1
    · split_ifs <;> simp [hS]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs
      · rw [Matrix.mul_smul, Matrix.smul_mul, mul_bondHopping_mul w ρ hS]
      · simp
  rw [key]

/-- **The chirality identity** (FBM1 (dirac-realpart)): for a chirality `γ₅` (`γ₅² = 1`,
`γ₅ γ_μ γ₅ = -γ_μ`) and Hermitian spin matrices, `(1 ⊗ γ₅) 𝒟 (1 ⊗ γ₅) = 𝒟ᴴ`, i.e.
`D_A^* = γ₅ D_A γ₅`. -/
theorem one_kronecker_mul_chamberDirac_mul_one_kronecker_eq_conjTranspose
    {γ : Fin (n + 1) → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian) {γ₅ : Matrix s s ℂ}
    (h₅ : γ₅ * γ₅ = 1) (hanti : ∀ μ, γ₅ * γ μ * γ₅ = -γ μ) :
    (1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ γ₅ *
        chamberDirac p γ w ρ M u * ((1 : Matrix _ _ ℂ) ⊗ₖ γ₅) =
      (chamberDirac p γ w ρ M u)ᴴ := by
  rw [one_kronecker_mul_chamberDirac_mul_one_kronecker p w ρ M u h₅,
    conjTranspose_chamberDirac p w ρ M u hγ]
  congr 1
  funext μ
  rw [hanti]
  rfl

end AffineSignedPerm
