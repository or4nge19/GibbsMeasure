/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.BlockCyclic
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.Substitution

/-!
# Unitary changes of spin coordinates in half-slab coefficients

A unitary substitution rotates the Gaussian action and the boundary monomials together.
The Berezin integral is unchanged. These identities use the existing slab fermion and
weighted half-slab matrices; they do not identify a source's spin coordinates on their own.
-/

@[expose] public section

noncomputable section

open Matrix
namespace ExteriorAlgebra
variable {R κ : Type*} [CommRing R] [StarRing R] [Fintype κ] [LinearOrder κ]

/-- A substituted insertion has the original Berezin coefficients in the inverse boundary frame.
The two determinants cancel, including for the empty index type. -/
theorem slabFermionMatrix_map_pairMap_apply (U : unitaryGroup κ R)
    (x : ExteriorAlgebra R (κ ×ₗ Fin 2 → R))
    (I I' : Finset (κ ×ₗ Fin 2)) :
    slabFermionMatrix (map (pairMap (U : Matrix κ κ R)ᵀ (star (U : Matrix κ κ R))) x) I I' =
      berezin (Pi.basisFun R (κ ×ₗ Fin 2))
        (map (pairMap (star (U : Matrix κ κ R))ᵀ (U : Matrix κ κ R)) (upMonomial I) * x *
          CliffordAlgebra.reverse
            (map (pairMap (star (U : Matrix κ κ R))ᵀ (U : Matrix κ κ R)) (loMonomial I'))) := by
  have hdet : (star (U : Matrix κ κ R))ᵀ.det * (U : Matrix κ κ R).det = 1 := by
    rw [det_transpose, ← det_mul, Unitary.coe_star_mul_self, det_one]
  have hU : (U : Matrix κ κ R) * star (U : Matrix κ κ R) = 1 :=
    Unitary.coe_mul_star_self U
  rw [slabFermionMatrix_apply,
    ← one_mul (berezin _ _), ← hdet, ← berezin_map_pairMap]
  simp only [map_mul, map_reverse, ← AlgHom.comp_apply, map_comp_map,
    pairMap_comp_pairMap, ← transpose_mul]
  rw [hU, transpose_one, pairMap_one_one, ExteriorAlgebra.map_id]
  rfl

variable [Algebra ℚ R]

/-- Conjugating a Gaussian block is equivalent to rotating both boundary monomials. -/
theorem halfSlabMatrix_conj_apply (U : unitaryGroup κ R) (A : Matrix κ κ R)
    (I I' : Finset (κ ×ₗ Fin 2)) :
    halfSlabMatrix (star (U : Matrix κ κ R) * A * (U : Matrix κ κ R)) I I' =
      berezin (Pi.basisFun R (κ ×ₗ Fin 2))
        (map (pairMap (star (U : Matrix κ κ R))ᵀ (U : Matrix κ κ R)) (upMonomial I) *
          IsNilpotent.exp (gaussianForm A) * CliffordAlgebra.reverse
            (map (pairMap (star (U : Matrix κ κ R))ᵀ (U : Matrix κ κ R)) (loMonomial I'))) := by
  have h := slabFermionMatrix_map_pairMap_apply U
    (IsNilpotent.exp (gaussianForm A)) I I'
  rw [IsNilpotent.map_exp
    (isNilpotent_of_mem_exteriorPower (Pi.basisFun R _) two_ne_zero
      (gaussianForm_mem_exteriorPower A)), map_pairMap_gaussianForm,
    transpose_transpose] at h
  exact h

/-- A unitary spin substitution preserves every Gaussian Berezin contraction. -/
theorem berezin_exp_gaussianForm_conj_mul (U : unitaryGroup κ R) (A : Matrix κ κ R)
    (G : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)) :
    berezin (Pi.basisFun R (κ ×ₗ Fin 2))
      (IsNilpotent.exp (gaussianForm (star (U : Matrix κ κ R) * A * (U : Matrix κ κ R))) *
        map (pairMap (U : Matrix κ κ R)ᵀ (star (U : Matrix κ κ R))) G) =
      berezin (Pi.basisFun R (κ ×ₗ Fin 2)) (IsNilpotent.exp (gaussianForm A) * G) := by
  have hm := map_pairMap_gaussianForm (U : Matrix κ κ R)ᵀ
    (star (U : Matrix κ κ R)) A
  rw [transpose_transpose] at hm
  have hU : (U : Matrix κ κ R) * star (U : Matrix κ κ R) = 1 :=
    Unitary.coe_mul_star_self U
  have hdet : (U : Matrix κ κ R)ᵀ.det * (star (U : Matrix κ κ R)).det = 1 := by
    rw [det_transpose, ← det_mul, hU, det_one]
  rw [← hm, ← IsNilpotent.map_exp
    (isNilpotent_of_mem_exteriorPower (Pi.basisFun R _) two_ne_zero
      (gaussianForm_mem_exteriorPower A)), ← map_mul, berezin_map_pairMap, hdet, one_mul]

/-- The same boundary-frame identity for the existing weighted half-slab matrix.
The weights are unchanged on the occupation labels; their square roots need no sign premise. -/
theorem weightedHalfSlabMatrix_conj_apply {κ : Type*} [Fintype κ] [LinearOrder κ]
    (U : unitaryGroup κ ℂ) (ω ω' : κ ×ₗ Fin 2 → ℝ) (A : Matrix κ κ ℂ)
    (I I' : Finset (κ ×ₗ Fin 2)) :
    weightedHalfSlabMatrix ω ω' (star (U : Matrix κ κ ℂ) * A * (U : Matrix κ κ ℂ)) I I' =
      (∏ m ∈ I, (√(ω m) : ℂ)) *
        berezin (Pi.basisFun ℂ (κ ×ₗ Fin 2))
          (map (pairMap (star (U : Matrix κ κ ℂ))ᵀ (U : Matrix κ κ ℂ)) (upMonomial I) *
            IsNilpotent.exp (gaussianForm A) * CliffordAlgebra.reverse
              (map (pairMap (star (U : Matrix κ κ ℂ))ᵀ (U : Matrix κ κ ℂ)) (loMonomial I'))) *
        (∏ m ∈ I', (√(ω' m) : ℂ)) := by
  simp only [weightedHalfSlabMatrix, weightedSlabFermionMatrix, fockWeight,
    diagonal_mul, mul_diagonal]
  rw [← halfSlabMatrix, halfSlabMatrix_conj_apply]

end ExteriorAlgebra
