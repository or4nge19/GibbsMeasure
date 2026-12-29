/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.PartialBerezinNorm
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.BlockCyclic
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpSubOne
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpNilpotent
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.WeightedEven

/-!
# Weighted bounds for Gaussian Berezin integrals

The substitution `ψ ↦ C ψ`, with barred generators fixed, identifies the normalized Gaussian
of covariance `C` with the identity Gaussian. Bounds on the rows of `C` therefore give a
weighted coefficient norm bound for every insertion. The exponential bounds apply both to
nilpotent elements over real normed coefficient rings and to arbitrary complex even interactions,
including scalar terms. Changing the reference matrix adds its quadratic difference to the
interaction. This gives a relative error estimate for the original Berezin integral directly in
terms of the matrix entries and the interaction norm. Weights may depend on the generator.
-/

@[expose] public section

noncomputable section

open Module Matrix Finset

namespace ExteriorAlgebra

section Algebra

variable {R κ : Type*} [CommRing R] [Algebra ℚ R] [Fintype κ] [LinearOrder κ]

/-- Covariance substitution for an arbitrary insertion, with its determinant normalization. -/
theorem det_mul_berezin_exp_gaussianForm_inv_mul (C : Matrix κ κ R) (hC : IsUnit C.det)
    (F : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)) :
    C.det * berezin (Pi.basisFun R (κ ×ₗ Fin 2))
        (IsNilpotent.exp (gaussianForm C⁻¹) * F) =
      berezin (Pi.basisFun R (κ ×ₗ Fin 2))
        (IsNilpotent.exp (gaussianForm 1) * map (pairMap Cᵀ 1) F) := by
  have hnil := isNilpotent_of_mem_exteriorPower (Pi.basisFun R (κ ×ₗ Fin 2))
    two_ne_zero (gaussianForm_mem_exteriorPower C⁻¹)
  have h := berezin_map_pairMap Cᵀ 1 (IsNilpotent.exp (gaussianForm C⁻¹) * F)
  rw [map_mul, IsNilpotent.map_exp hnil, map_pairMap_gaussianForm, one_mul,
    transpose_transpose, nonsing_inv_mul C hC, det_transpose, det_one, mul_one] at h
  exact h.symm

end Algebra

section Norm

variable {R κ κ' : Type*} [SeminormedCommRing R] [NormOneClass R]
  [Fintype κ] [LinearOrder κ] [Fintype κ'] [LinearOrder κ']

/-- Weighted column bounds on the two substitution matrices imply contraction on the entire
exterior algebra, including inhomogeneous insertions. -/
theorem weightedCoeffNorm_map_pairMap_le (P Q : Matrix κ' κ R)
    {w : κ ×ₗ Fin 2 → ℝ} {w' : κ' ×ₗ Fin 2 → ℝ} (hw' : 0 ≤ w')
    (hP : ∀ j, ∑ k, ‖P k j‖ * w' (toLex (k, 0)) ≤ w (toLex (j, 0)))
    (hQ : ∀ j, ∑ k, ‖Q k j‖ * w' (toLex (k, 1)) ≤ w (toLex (j, 1)))
    (F : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)) :
    weightedCoeffNorm (Pi.basisFun R (κ' ×ₗ Fin 2)) w' (map (pairMap P Q) F) ≤
      weightedCoeffNorm (Pi.basisFun R (κ ×ₗ Fin 2)) w F := by
  apply weightedCoeffNorm_map_le hw' ?_ F
  intro q
  obtain ⟨⟨j, c⟩, rfl⟩ := toLex.surjective q
  have hc : c = (0 : Fin 2) ∨ c = 1 := by omega
  rcases hc with rfl | rfl
  · rw [Pi.basisFun_apply, pairMap_single_zero, map_sum]
    refine (weightedCoeffNorm_sum_le hw' _ _).trans ?_
    refine le_trans (sum_le_sum fun k _ ↦ ?_) (hP j)
    rw [map_smul]
    have h := weightedCoeffNorm_smul_le (b := Pi.basisFun R (κ' ×ₗ Fin 2)) hw' (P k j)
      (ι R ((Pi.basisFun R (κ' ×ₗ Fin 2)) (toLex (k, 0))))
    rw [weightedCoeffNorm_ι_basis] at h
    simpa only [Pi.basisFun_apply] using h
  · rw [Pi.basisFun_apply, pairMap_single_one, map_sum]
    refine (weightedCoeffNorm_sum_le hw' _ _).trans ?_
    refine le_trans (sum_le_sum fun k _ ↦ ?_) (hQ j)
    rw [map_smul]
    have h := weightedCoeffNorm_smul_le (b := Pi.basisFun R (κ' ×ₗ Fin 2)) hw' (Q k j)
      (ι R ((Pi.basisFun R (κ' ×ₗ Fin 2)) (toLex (k, 1))))
    rw [weightedCoeffNorm_ι_basis] at h
    simpa only [Pi.basisFun_apply] using h

/-- The norm of a Gaussian quadratic form is bounded by the weighted sum of its matrix entries.
-/
theorem weightedCoeffNorm_gaussianForm_le (D : Matrix κ κ R) {w : κ ×ₗ Fin 2 → ℝ}
    (hw : 0 ≤ w) :
    weightedCoeffNorm (Pi.basisFun R (κ ×ₗ Fin 2)) w (gaussianForm D) ≤
      ∑ i, ∑ j, ‖D i j‖ * (w (toLex (i, 1)) * w (toLex (j, 0))) := by
  have hg (q : κ ×ₗ Fin 2) :
      weightedCoeffNorm (Pi.basisFun R (κ ×ₗ Fin 2)) w
        (ι R (Pi.single q 1)) = w q := by
    simpa only [Pi.basisFun_apply] using weightedCoeffNorm_ι_basis
      (b := Pi.basisFun R (κ ×ₗ Fin 2)) (w := w) q
  rw [gaussianForm, weightedCoeffNorm_neg]
  refine (weightedCoeffNorm_sum_le hw _ _).trans (sum_le_sum fun i _ ↦ ?_)
  refine (weightedCoeffNorm_sum_le hw _ _).trans (sum_le_sum fun j _ ↦ ?_)
  refine (weightedCoeffNorm_smul_le hw _ _).trans
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  simpa only [hg] using weightedCoeffNorm_mul_le (b := Pi.basisFun R (κ ×ₗ Fin 2)) hw
    (ι R (Pi.single (toLex (i, 1)) 1)) (ι R (Pi.single (toLex (j, 0)) 1))

variable [Algebra ℚ R]

/-- The identity Gaussian is bounded by the coefficient norm with all weights equal to one. -/
theorem norm_berezin_exp_gaussianForm_one_mul_le
    (F : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)) :
    ‖berezin (Pi.basisFun R (κ ×ₗ Fin 2)) (IsNilpotent.exp (gaussianForm 1) * F)‖ ≤
      weightedCoeffNorm (Pi.basisFun R (κ ×ₗ Fin 2)) (fun _ ↦ 1) F := by
  let b := Pi.basisFun R (κ ×ₗ Fin 2)
  have hmono (s : Finset (κ ×ₗ Fin 2)) :
      ‖berezin b (IsNilpotent.exp (gaussianForm 1) * b.ExteriorAlgebra s)‖ ≤ 1 := by
    simpa using norm_prod_inv_mul_berezin_exp_gaussianForm_diagonal_mul_basis_le
      (fun _ : κ ↦ (1 : Rˣ)) (wW := 1) zero_le_one (by simp) s
  conv_lhs => rw [← b.ExteriorAlgebra.sum_repr F]
  rw [Finset.mul_sum, map_sum]
  refine (norm_sum_le _ _).trans ?_
  simp only [weightedCoeffNorm, prod_const_one, mul_one]
  apply sum_le_sum
  intro s _
  rw [mul_smul_comm, map_smul, smul_eq_mul]
  exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left (hmono s) (norm_nonneg _)).trans_eq
    (mul_one _))

/-- A row bound on the covariance and unit weights on barred variables control every normalized
Gaussian insertion. No positivity or self-adjointness of the covariance is required. -/
theorem norm_det_mul_berezin_exp_gaussianForm_inv_mul_le (C : Matrix κ κ R)
    (hC : IsUnit C.det) {w : κ ×ₗ Fin 2 → ℝ}
    (hrow : ∀ j, ∑ k, ‖C j k‖ ≤ w (toLex (j, 0)))
    (hbar : ∀ j, 1 ≤ w (toLex (j, 1))) (F : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)) :
    ‖C.det * berezin (Pi.basisFun R (κ ×ₗ Fin 2))
        (IsNilpotent.exp (gaussianForm C⁻¹) * F)‖ ≤
      weightedCoeffNorm (Pi.basisFun R (κ ×ₗ Fin 2)) w F := by
  rw [det_mul_berezin_exp_gaussianForm_inv_mul C hC]
  refine (norm_berezin_exp_gaussianForm_one_mul_le _).trans
    (weightedCoeffNorm_map_pairMap_le Cᵀ 1 (w' := fun _ ↦ 1) (fun _ ↦ zero_le_one) ?_ ?_ F)
  · simpa using hrow
  · simpa [Matrix.one_apply, apply_ite norm] using hbar

end Norm

section Exponential

variable {R κ : Type*} [SeminormedCommRing R] [NormOneClass R] [NormedSpace ℝ R]
  [Algebra ℚ R] [Fintype κ] [LinearOrder κ]

/-- The normalized Gaussian exponential has remainder at most `exp |V|_w - 1`. -/
theorem norm_det_mul_berezin_exp_gaussianForm_inv_mul_exp_sub_one_le
    (C : Matrix κ κ R) (hC : IsUnit C.det) {w : κ ×ₗ Fin 2 → ℝ} (hw : 0 ≤ w)
    (hrow : ∀ j, ∑ k, ‖C j k‖ ≤ w (toLex (j, 0)))
    (hbar : ∀ j, 1 ≤ w (toLex (j, 1)))
    {V : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)} (hV : IsNilpotent V) :
    ‖C.det * berezin (Pi.basisFun R (κ ×ₗ Fin 2))
        (IsNilpotent.exp (gaussianForm C⁻¹) * IsNilpotent.exp V) - 1‖ ≤
      Real.exp (weightedCoeffNorm (Pi.basisFun R (κ ×ₗ Fin 2)) w V) - 1 := by
  have hnorm : C.det * berezin (Pi.basisFun R (κ ×ₗ Fin 2))
      (IsNilpotent.exp (gaussianForm C⁻¹)) = 1 := by
    rw [berezin_exp_gaussianForm, ← det_mul, mul_nonsing_inv C hC, det_one]
  calc
    _ = ‖C.det * berezin (Pi.basisFun R (κ ×ₗ Fin 2))
        (IsNilpotent.exp (gaussianForm C⁻¹) * (IsNilpotent.exp V - 1))‖ := by
          rw [mul_sub, mul_one, map_sub, mul_sub, hnorm]
    _ ≤ weightedCoeffNorm (Pi.basisFun R (κ ×ₗ Fin 2)) w (IsNilpotent.exp V - 1) :=
      norm_det_mul_berezin_exp_gaussianForm_inv_mul_le C hC hrow hbar _
    _ ≤ _ := weightedCoeffNorm_exp_sub_one_le hw hV

/-- On the weighted unit ball, the normalized Gaussian remainder is at most twice the
interaction norm. -/
theorem norm_det_mul_berezin_exp_gaussianForm_inv_mul_exp_sub_one_le_two_mul
    (C : Matrix κ κ R) (hC : IsUnit C.det) {w : κ ×ₗ Fin 2 → ℝ} (hw : 0 ≤ w)
    (hrow : ∀ j, ∑ k, ‖C j k‖ ≤ w (toLex (j, 0)))
    (hbar : ∀ j, 1 ≤ w (toLex (j, 1)))
    {V : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)} (hV : IsNilpotent V)
    (hsmall : weightedCoeffNorm (Pi.basisFun R (κ ×ₗ Fin 2)) w V ≤ 1) :
    ‖C.det * berezin (Pi.basisFun R (κ ×ₗ Fin 2))
        (IsNilpotent.exp (gaussianForm C⁻¹) * IsNilpotent.exp V) - 1‖ ≤
      2 * weightedCoeffNorm (Pi.basisFun R (κ ×ₗ Fin 2)) w V :=
  (norm_det_mul_berezin_exp_gaussianForm_inv_mul_exp_sub_one_le C hC hw hrow hbar hV).trans
    (Real.exp_sub_one_le_two_mul (weightedCoeffNorm_nonneg hw V) hsmall)

end Exponential

namespace WeightedEven

/-- On nilpotent interactions the analytic exponential has the usual finite Grassmann value. -/
theorem val_exp_of_isNilpotent {M I : Type*} [AddCommGroup M] [Module ℂ M]
    [Module ℚ M] [IsScalarTower ℚ ℂ M]
    [Fintype I] [LinearOrder I] (b : Basis I ℂ M) (w : I → ℝ) [Fact (∀ i, 0 < w i)]
    {V : WeightedEven b w} (hV : IsNilpotent (val b w V)) :
    val b w (NormedSpace.exp V) = IsNilpotent.exp (val b w V) := by
  let : Algebra ℚ (WeightedEven b w) :=
    ((algebraMap ℂ (WeightedEven b w)).comp (algebraMap ℚ ℂ)).toAlgebra
  have hn : IsNilpotent V := by
    obtain ⟨n, hn⟩ := hV
    refine ⟨n, val_injective b w ?_⟩
    simpa only [map_pow, map_zero] using hn
  rw [NormedSpace.exp_eq_isNilpotent_exp hn, IsNilpotent.map_exp hn]

variable {κ : Type*} [Fintype κ] [LinearOrder κ] {w : κ ×ₗ Fin 2 → ℝ}
  [Fact (∀ q, 0 < w q)]

/-- The covariance remainder bound for every even interaction, including a nonzero scalar part.
-/
theorem norm_det_mul_berezin_exp_gaussianForm_inv_mul_exp_sub_one_le
    (C : Matrix κ κ ℂ) (hC : IsUnit C.det)
    (hrow : ∀ j, ∑ k, ‖C j k‖ ≤ w (toLex (j, 0)))
    (hbar : ∀ j, 1 ≤ w (toLex (j, 1)))
    (V : WeightedEven (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w) :
    ‖C.det * berezin (Pi.basisFun ℂ (κ ×ₗ Fin 2))
        (IsNilpotent.exp (gaussianForm C⁻¹) * val _ _ (NormedSpace.exp V)) - 1‖ ≤
      Real.exp ‖V‖ - 1 := by
  have hnorm : C.det * berezin (Pi.basisFun ℂ (κ ×ₗ Fin 2))
      (IsNilpotent.exp (gaussianForm C⁻¹)) = 1 := by
    rw [berezin_exp_gaussianForm, ← det_mul, mul_nonsing_inv C hC, det_one]
  calc
    _ = ‖C.det * berezin (Pi.basisFun ℂ (κ ×ₗ Fin 2))
        (IsNilpotent.exp (gaussianForm C⁻¹) * val _ _ (NormedSpace.exp V - 1))‖ := by
          rw [map_sub, map_one, mul_sub, mul_one, map_sub, mul_sub, hnorm]
    _ ≤ ‖NormedSpace.exp V - 1‖ :=
      norm_det_mul_berezin_exp_gaussianForm_inv_mul_le C hC hrow hbar _
    _ ≤ _ := NormedSpace.norm_exp_sub_one_le V

/-- The normalized covariance integral has remainder at most `2 ‖V‖` on the unit ball. -/
theorem norm_det_mul_berezin_exp_gaussianForm_inv_mul_exp_sub_one_le_two_mul
    (C : Matrix κ κ ℂ) (hC : IsUnit C.det)
    (hrow : ∀ j, ∑ k, ‖C j k‖ ≤ w (toLex (j, 0)))
    (hbar : ∀ j, 1 ≤ w (toLex (j, 1)))
    {V : WeightedEven (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w} (hV : ‖V‖ ≤ 1) :
    ‖C.det * berezin (Pi.basisFun ℂ (κ ×ₗ Fin 2))
        (IsNilpotent.exp (gaussianForm C⁻¹) * val _ _ (NormedSpace.exp V)) - 1‖ ≤
      2 * ‖V‖ :=
  (norm_det_mul_berezin_exp_gaussianForm_inv_mul_exp_sub_one_le C hC hrow hbar V).trans
    (Real.exp_sub_one_le_two_mul (norm_nonneg V) hV)

/-- Changing the Gaussian background adds its quadratic difference to the interaction. This
identity holds before integration and allows scalar terms in the interaction. -/
theorem exp_gaussianForm_mul_val_exp_eq (A D : Matrix κ κ ℂ)
    (V : WeightedEven (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w) :
    let Q : WeightedEven (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w :=
      ⟨gaussianForm (A - D),
        mem_even_of_mem_exteriorPower_two (gaussianForm_mem_exteriorPower _)⟩
    IsNilpotent.exp (gaussianForm A) * val _ _ (NormedSpace.exp V) =
      IsNilpotent.exp (gaussianForm D) * val _ _ (NormedSpace.exp (Q + V)) := by
  intro Q
  let : NormedAlgebra ℚ (WeightedEven (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  have hn (B : Matrix κ κ ℂ) : IsNilpotent (gaussianForm B) :=
    isNilpotent_of_mem_exteriorPower (Pi.basisFun ℂ (κ ×ₗ Fin 2))
      two_ne_zero (gaussianForm_mem_exteriorPower B)
  have hQ : val _ _ (NormedSpace.exp Q) = IsNilpotent.exp (gaussianForm (A - D)) :=
    val_exp_of_isNilpotent _ _ (hn _)
  have hA : gaussianForm A = gaussianForm D + gaussianForm (A - D) := by
    rw [← gaussianForm_add, ← add_sub_assoc, add_sub_cancel_left]
  have hc : Commute (gaussianForm D) (gaussianForm (A - D)) :=
    ((Subalgebra.mem_center_iff.1
      (mem_center_of_mem_exteriorPower_two (gaussianForm_mem_exteriorPower D))) _).symm
  rw [NormedSpace.exp_add, map_mul, hQ, ← mul_assoc,
    ← IsNilpotent.exp_add_of_commute hc (hn D) (hn (A - D)), ← hA]

/-- Relative error of an interacting Berezin integral with respect to any invertible reference
matrix. The quadratic error uses its weighted coefficient norm, so analytic estimates can be
applied without replacing them by separate entry bounds. -/
theorem norm_berezin_exp_gaussianForm_mul_exp_div_det_sub_one_le_exp_norm
    (A D : Matrix κ κ ℂ) (hD : IsUnit D.det)
    (hrow : ∀ j, ∑ k, ‖D⁻¹ j k‖ ≤ w (toLex (j, 0)))
    (hbar : ∀ j, 1 ≤ w (toLex (j, 1)))
    (V : WeightedEven (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w) :
    ‖berezin (Pi.basisFun ℂ (κ ×ₗ Fin 2))
        (IsNilpotent.exp (gaussianForm A) * val _ _ (NormedSpace.exp V)) / D.det - 1‖ ≤
      Real.exp (weightedCoeffNorm (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w
        (gaussianForm (A - D)) + ‖V‖) - 1 := by
  let Q : WeightedEven (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w :=
    ⟨gaussianForm (A - D),
      mem_even_of_mem_exteriorPower_two (gaussianForm_mem_exteriorPower _)⟩
  have h := norm_det_mul_berezin_exp_gaussianForm_inv_mul_exp_sub_one_le
    D⁻¹ (D.isUnit_nonsing_inv_det hD) hrow hbar (Q + V)
  rw [D.nonsing_inv_nonsing_inv hD, Matrix.det_nonsing_inv, Ring.inverse_eq_inv,
    mul_comm D.det⁻¹, ← div_eq_mul_inv, ← exp_gaussianForm_mul_val_exp_eq A D V] at h
  refine h.trans (sub_le_sub_right (Real.exp_le_exp.mpr ?_) 1)
  exact norm_add_le Q V

/-- Relative error of an interacting Berezin integral with respect to any invertible reference
matrix. The quadratic error is measured directly by its entries; the remaining interaction
uses the native weighted even norm. -/
theorem norm_berezin_exp_gaussianForm_mul_exp_div_det_sub_one_le
    (A D : Matrix κ κ ℂ) (hD : IsUnit D.det)
    (hrow : ∀ j, ∑ k, ‖D⁻¹ j k‖ ≤ w (toLex (j, 0)))
    (hbar : ∀ j, 1 ≤ w (toLex (j, 1)))
    (V : WeightedEven (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w) :
    ‖berezin (Pi.basisFun ℂ (κ ×ₗ Fin 2))
        (IsNilpotent.exp (gaussianForm A) * val _ _ (NormedSpace.exp V)) / D.det - 1‖ ≤
      Real.exp ((∑ i, ∑ j, ‖(A - D) i j‖ *
        (w (toLex (i, 1)) * w (toLex (j, 0)))) + ‖V‖) - 1 := by
  refine (norm_berezin_exp_gaussianForm_mul_exp_div_det_sub_one_le_exp_norm
    A D hD hrow hbar V).trans (sub_le_sub_right (Real.exp_le_exp.mpr ?_) 1)
  exact add_le_add
    (weightedCoeffNorm_gaussianForm_le (A - D) (fun q ↦ (Fact.out (p := ∀ q, 0 < w q) q).le))
    le_rfl

/-- The relative error is at most twice the sum of the quadratic and interaction bounds when
that sum is at most one. -/
theorem norm_berezin_exp_gaussianForm_mul_exp_div_det_sub_one_le_two_mul
    (A D : Matrix κ κ ℂ) (hD : IsUnit D.det)
    (hrow : ∀ j, ∑ k, ‖D⁻¹ j k‖ ≤ w (toLex (j, 0)))
    (hbar : ∀ j, 1 ≤ w (toLex (j, 1)))
    (V : WeightedEven (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w)
    (hsmall : (∑ i, ∑ j, ‖(A - D) i j‖ *
      (w (toLex (i, 1)) * w (toLex (j, 0)))) + ‖V‖ ≤ 1) :
    ‖berezin (Pi.basisFun ℂ (κ ×ₗ Fin 2))
        (IsNilpotent.exp (gaussianForm A) * val _ _ (NormedSpace.exp V)) / D.det - 1‖ ≤
      2 * ((∑ i, ∑ j, ‖(A - D) i j‖ *
        (w (toLex (i, 1)) * w (toLex (j, 0)))) + ‖V‖) := by
  refine (norm_berezin_exp_gaussianForm_mul_exp_div_det_sub_one_le A D hD hrow hbar V).trans
    (Real.exp_sub_one_le_two_mul ?_ hsmall)
  have hw : ∀ q, 0 < w q := Fact.out
  exact add_nonneg (sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦
    mul_nonneg (norm_nonneg _) (mul_nonneg (hw _).le (hw _).le)) (norm_nonneg V)

end WeightedEven

end ExteriorAlgebra
