/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.PartialBerezinNorm

/-!
# Gaussian Berezin integrals with a general covariance

On the Grassmann algebra of `κ ×ₗ Fin 2 → R` with generators `ψᵢ = e (i, 0)`, `ψ̄ᵢ = e (i, 1)`,
the Gaussian of an invertible matrix `D` (covariance `D⁻¹`) is `exp (gaussianForm D)`,
`gaussianForm D = -∑ᵢⱼ Dᵢⱼ ψ̄ᵢ ψⱼ`, and its normalized integral is
`F ↦ (det D)⁻¹ ∫ exp (gaussianForm D) * F` (the full Berezin integral
`berezin (Pi.basisFun R (κ ×ₗ Fin 2))`). This file reduces it to the identity Gaussian by the
substitution `ψ ↦ D⁻¹ ψ`, `ψ̄ ↦ ψ̄` (`pairMap D⁻¹ᵀ 1`), and bounds it in the weighted coefficient
norm.

## Main results

* `berezin_exp_gaussianForm_mul_map_pairMap`: the substitution `pairMap P Q`
  (`ψⱼ ↦ ∑ₖ P k j ψₖ`, `ψ̄ᵢ ↦ ∑ₗ Q l i ψ̄ₗ`) in a Gaussian integral of an arbitrary integrand,
  `∫ e^{-⟨ψ̄, Q A Pᵀ ψ⟩} (pairMap P Q) F = det P det Q ∫ e^{-⟨ψ̄, A ψ⟩} F`, no invertibility.
* `exp_gaussianForm_add`: `e^{gaussianForm D + V} = e^{gaussianForm D} e^V` for nilpotent `V`.
* `det_mul_berezin_exp_gaussianForm_inv_mul`: for an invertible covariance `C`,
  `det C ∫ e^{-⟨ψ̄, C⁻¹ ψ⟩} F(ψ̄, ψ) = ∫ e^{-⟨ψ̄, ψ⟩} F(ψ̄, C ψ)`, and
  `berezin_exp_gaussianForm_mul_eq_det_mul`, its form for `D = C⁻¹`:
  `∫ e^{-⟨ψ̄, D ψ⟩} F = det D ∫ e^{-⟨ψ̄, ψ⟩} F(ψ̄, D⁻¹ ψ)` (**change of covariance**).
* `weightedCoeffNorm_map_pairMap_le`: the substitution `pairMap P Q` maps the weights `w` into
  the weights `w'` if `∑ₖ ‖P k j‖ w'(k, 0) ≤ w(j, 0)` and `∑ₗ ‖Q l i‖ w'(l, 1) ≤ w(i, 1)`;
  `weightedCoeffNorm_map_pairMap_transpose_one_le`: `ψ ↦ C ψ`, `ψ̄ ↦ ψ̄` maps the weights `w` into
  the unit weights if the row sums `∑ₖ ‖C j k‖` are at most `w(j, 0)` and `1 ≤ w(i, 1)`.
* `norm_berezin_exp_gaussianForm_one_mul_le`: the identity Gaussian integral is contractive for
  the unit-weight norm, `‖∫ e^{-⟨ψ̄, ψ⟩} y‖ ≤ ‖y‖₁`; hence
  `norm_berezin_exp_gaussianForm_mul_le`: `‖∫ e^{-⟨ψ̄, D ψ⟩} F‖ ≤ ‖det D‖ ‖F‖_w` when the rows of
  `D⁻¹` have sums at most `w(j, 0)` and `1 ≤ w(i, 1)`.
* **The crude Gaussian bound** under the same hypotheses, for every nilpotent `V`:
  `norm_berezin_exp_gaussianForm_mul_exp_sub_det_le`,
  `‖∫ e^{-⟨ψ̄, D ψ⟩} e^V - det D‖ ≤ ‖det D‖ (e^{‖V‖_w} - 1)` over a seminormed ring, and over a
  normed field `norm_inv_det_mul_berezin_exp_gaussianForm_mul_exp_sub_one_le`,
  `‖(det D)⁻¹ ∫ e^{-⟨ψ̄, D ψ⟩} e^V - 1‖ ≤ e^{‖V‖_w} - 1`, and
  `norm_inv_det_mul_berezin_exp_gaussianForm_mul_exp_sub_one_le_two_mul` (`≤ 2 ‖V‖_w` when
  `‖V‖_w ≤ 1`).

The weights `w : κ ×ₗ Fin 2 → ℝ` are arbitrary; the weight `a` on every unbarred and `1` on every
barred generator is the case of a covariance with row sums at most `a`. Only the full integral is
treated here; the partial integral with external generators is not.

Searched (pin `d13f23b7`): Mathlib has no Berezin integral (`rg -il berezin` over
`.lake/packages/mathlib/Mathlib` is empty); `Real.abs_exp_sub_one_le` is consumed. In the carrier,
`det_mul_gaussianMoment_inv`, `gaussianMoment_mul_transpose_map_pairMap` (`Wick`) and
`gaussianMoment_map_pairMap` (`WickDeterminant`) substitute in moments of products of generators
only; `berezinPartial_map_inl_exp_gaussianForm_mul_map_pairMap` (`GaussianTranslate`) is the
partial integral with `Q = 1`; the weighted integration bounds of `PartialBerezinNorm` and
`WeightedEven.norm_gaussianIntegralExp_sub_one_le` (`GaussianExponential`) are for diagonal
covariances only. Consumed: `berezin_map_pairMap`, `map_pairMap_gaussianForm`,
`pairMap_single_zero`, `pairMap_single_one` (`Substitution`), `berezin_exp_gaussianForm`,
`mem_center_of_mem_exteriorPower_two` (`ReflectionPositivity`),
`norm_prod_inv_mul_berezin_exp_gaussianForm_diagonal_mul_basis_le` at `ν = 1`
(`PartialBerezinNorm`), `weightedCoeffNorm_map_le` and `weightedCoeffNorm_exp_sub_one_le`
(`WeightedNorm`).

## References

* RRM1 (*Reference response*, `QED3/Submanuscripts/Reference response (RR1)/RRM1.tex`), proof of
  Proposition `prop:interacting-factor`, (interacting-crude-Gaussian) and the paragraph after it
  (lines 2224–2238), with `C_t = D⁻¹` and `w(j, 0) = a_w`, `w(i, 1) = 1`.
-/

@[expose] public section

open Module Finset Matrix

namespace ExteriorAlgebra

variable {R κ : Type*} [Fintype κ] [LinearOrder κ]

/-! ### Change of covariance -/

section Covariance

variable [CommRing R] [Algebra ℚ R]

/-- **Substitution in a Gaussian integral**, both families, for every integrand: the substitution
`ψⱼ ↦ ∑ₖ P k j ψₖ`, `ψ̄ᵢ ↦ ∑ₗ Q l i ψ̄ₗ` carries the Gaussian integral of `A` to that of
`Q A Pᵀ`, up to `det P det Q`. -/
theorem berezin_exp_gaussianForm_mul_map_pairMap (A P Q : Matrix κ κ R)
    (F : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)) :
    berezin (Pi.basisFun R (κ ×ₗ Fin 2))
        (IsNilpotent.exp (gaussianForm (Q * A * Pᵀ)) * map (pairMap P Q) F) =
      P.det * Q.det *
        berezin (Pi.basisFun R (κ ×ₗ Fin 2)) (IsNilpotent.exp (gaussianForm A) * F) := by
  have hnil : IsNilpotent (gaussianForm A) :=
    isNilpotent_of_mem_exteriorPower (Pi.basisFun R (κ ×ₗ Fin 2)) two_ne_zero
      (gaussianForm_mem_exteriorPower A)
  rw [← berezin_map_pairMap, map_mul (map (pairMap P Q)), IsNilpotent.map_exp hnil,
    map_pairMap_gaussianForm]

/-- **The Gaussian factor splits off**: `e^{gaussianForm D + V} = e^{gaussianForm D} e^V` for
every nilpotent `V`, the quadratic form being central. -/
theorem exp_gaussianForm_add (D : Matrix κ κ R) {V : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)}
    (hV : IsNilpotent V) :
    IsNilpotent.exp (gaussianForm D + V) =
      IsNilpotent.exp (gaussianForm D) * IsNilpotent.exp V :=
  IsNilpotent.exp_add_of_commute ((Subalgebra.mem_center_iff.1
      (mem_center_of_mem_exteriorPower_two (gaussianForm_mem_exteriorPower D)) V).symm)
    (isNilpotent_of_mem_exteriorPower (Pi.basisFun R (κ ×ₗ Fin 2)) two_ne_zero
      (gaussianForm_mem_exteriorPower D)) hV

/-- **Covariance substitution** for every integrand: for an invertible covariance `C`,
`det C ∫ e^{-⟨ψ̄, C⁻¹ ψ⟩} F(ψ̄, ψ) = ∫ e^{-⟨ψ̄, ψ⟩} F(ψ̄, C ψ)`, where `pairMap Cᵀ 1` is the
substitution `ψ ↦ C ψ`, `ψ̄ ↦ ψ̄`. -/
theorem det_mul_berezin_exp_gaussianForm_inv_mul (C : Matrix κ κ R) (hC : IsUnit C.det)
    (F : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)) :
    C.det * berezin (Pi.basisFun R (κ ×ₗ Fin 2)) (IsNilpotent.exp (gaussianForm C⁻¹) * F) =
      berezin (Pi.basisFun R (κ ×ₗ Fin 2))
        (IsNilpotent.exp (gaussianForm 1) * map (pairMap Cᵀ 1) F) := by
  have h := berezin_exp_gaussianForm_mul_map_pairMap C⁻¹ Cᵀ 1 F
  rw [one_mul, transpose_transpose, nonsing_inv_mul C hC, det_transpose, det_one, mul_one] at h
  exact h.symm

/-- **Change of covariance**: `∫ e^{-⟨ψ̄, D ψ⟩} F(ψ̄, ψ) = det D ∫ e^{-⟨ψ̄, ψ⟩} F(ψ̄, D⁻¹ ψ)`; the
normalized Gaussian integral of covariance `D⁻¹` is the identity Gaussian integral after the
substitution `ψ ↦ D⁻¹ ψ`, `ψ̄ ↦ ψ̄` of the unbarred generators. -/
theorem berezin_exp_gaussianForm_mul_eq_det_mul (D : Matrix κ κ R) (hD : IsUnit D.det)
    (F : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)) :
    berezin (Pi.basisFun R (κ ×ₗ Fin 2)) (IsNilpotent.exp (gaussianForm D) * F) =
      D.det * berezin (Pi.basisFun R (κ ×ₗ Fin 2))
        (IsNilpotent.exp (gaussianForm 1) * map (pairMap D⁻¹ᵀ 1) F) := by
  have hD' : IsUnit D⁻¹.det := by rw [det_nonsing_inv]; exact hD.ringInverse
  rw [← det_mul_berezin_exp_gaussianForm_inv_mul D⁻¹ hD', nonsing_inv_nonsing_inv D hD,
    ← mul_assoc, ← det_mul, mul_nonsing_inv D hD, det_one, one_mul]

end Covariance

/-! ### The weighted norm of a substitution and of the identity Gaussian integral -/

section Norm

variable [SeminormedCommRing R] [NormOneClass R]

/-- **Substitution bound for `pairMap`**: the substitution `ψⱼ ↦ ∑ₖ P k j ψₖ`,
`ψ̄ᵢ ↦ ∑ₗ Q l i ψ̄ₗ` maps the weighted norm with weights `w` into the one with weights `w'` if
`∑ₖ ‖P k j‖ w'(k, 0) ≤ w(j, 0)` and `∑ₗ ‖Q l i‖ w'(l, 1) ≤ w(i, 1)`. -/
theorem weightedCoeffNorm_map_pairMap_le {κ' : Type*} [Fintype κ'] [LinearOrder κ']
    {w : κ ×ₗ Fin 2 → ℝ} {w' : κ' ×ₗ Fin 2 → ℝ} (hw' : 0 ≤ w') {P Q : Matrix κ' κ R}
    (hP : ∀ j, ∑ k, ‖P k j‖ * w' (toLex (k, 0)) ≤ w (toLex (j, 0)))
    (hQ : ∀ i, ∑ l, ‖Q l i‖ * w' (toLex (l, 1)) ≤ w (toLex (i, 1)))
    (x : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)) :
    weightedCoeffNorm (Pi.basisFun R (κ' ×ₗ Fin 2)) w' (map (pairMap P Q) x) ≤
      weightedCoeffNorm (Pi.basisFun R (κ ×ₗ Fin 2)) w x := by
  refine weightedCoeffNorm_map_le hw' (fun q ↦ ?_) x
  obtain ⟨⟨j, c⟩, rfl⟩ := toLex.surjective q
  fin_cases c
  · rw [Pi.basisFun_apply, Fin.zero_eta, pairMap_single_zero, map_sum]
    refine (weightedCoeffNorm_sum_le hw' _ _).trans ((sum_le_sum fun k _ ↦ ?_).trans (hP j))
    rw [map_smul]
    refine (weightedCoeffNorm_smul_le hw' _ _).trans_eq ?_
    rw [← Pi.basisFun_apply, weightedCoeffNorm_ι_basis]
  · rw [Pi.basisFun_apply, Fin.mk_one, pairMap_single_one, map_sum]
    refine (weightedCoeffNorm_sum_le hw' _ _).trans ((sum_le_sum fun l _ ↦ ?_).trans (hQ j))
    rw [map_smul]
    refine (weightedCoeffNorm_smul_le hw' _ _).trans_eq ?_
    rw [← Pi.basisFun_apply, weightedCoeffNorm_ι_basis]

/-- **Substituting the covariance in the unbarred generators**: if the rows of `C` have
`∑ₖ ‖C j k‖ ≤ w(j, 0)` and `1 ≤ w(i, 1)`, then the substitution `ψ ↦ C ψ`, `ψ̄ ↦ ψ̄` maps the
weighted norm with weights `w` into the unit-weight norm. -/
theorem weightedCoeffNorm_map_pairMap_transpose_one_le {w : κ ×ₗ Fin 2 → ℝ} {C : Matrix κ κ R}
    (hw₀ : ∀ j, ∑ k, ‖C j k‖ ≤ w (toLex (j, 0))) (hw₁ : ∀ i, 1 ≤ w (toLex (i, 1)))
    (x : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)) :
    weightedCoeffNorm (Pi.basisFun R (κ ×ₗ Fin 2)) (fun _ ↦ 1) (map (pairMap Cᵀ 1) x) ≤
      weightedCoeffNorm (Pi.basisFun R (κ ×ₗ Fin 2)) w x :=
  weightedCoeffNorm_map_pairMap_le (fun _ ↦ zero_le_one) (fun j ↦ by simpa using hw₀ j)
    (fun i ↦ by simpa [one_apply, apply_ite] using hw₁ i) x

omit [LinearOrder κ] [NormOneClass R] in
/-- Weights dominating the row sums of `C` on the unbarred generators and `1` on the barred ones
are nonnegative. -/
theorem nonneg_of_sum_norm_le_of_one_le {w : κ ×ₗ Fin 2 → ℝ} {C : Matrix κ κ R}
    (hw₀ : ∀ j, ∑ k, ‖C j k‖ ≤ w (toLex (j, 0))) (hw₁ : ∀ i, 1 ≤ w (toLex (i, 1))) : 0 ≤ w := by
  intro q
  obtain ⟨⟨j, c⟩, rfl⟩ := toLex.surjective q
  fin_cases c
  · exact (sum_nonneg fun k _ ↦ norm_nonneg (C j k)).trans (hw₀ j)
  · exact zero_le_one.trans (hw₁ j)

variable [Algebra ℚ R]

/-- **The identity Gaussian integral is contractive** for the unit-weight coefficient norm:
`‖∫ e^{-⟨ψ̄, ψ⟩} y‖ ≤ ‖y‖₁`. -/
theorem norm_berezin_exp_gaussianForm_one_mul_le (y : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)) :
    ‖berezin (Pi.basisFun R (κ ×ₗ Fin 2)) (IsNilpotent.exp (gaussianForm 1) * y)‖ ≤
      weightedCoeffNorm (Pi.basisFun R (κ ×ₗ Fin 2)) (fun _ ↦ 1) y := by
  set b := Pi.basisFun R (κ ×ₗ Fin 2)
  have hA (A : Finset (κ ×ₗ Fin 2)) :
      ‖berezin b (IsNilpotent.exp (gaussianForm 1) * b.ExteriorAlgebra A)‖ ≤ 1 := by
    simpa [diagonal_one] using norm_prod_inv_mul_berezin_exp_gaussianForm_diagonal_mul_basis_le
      (1 : κ → Rˣ) zero_le_one (fun t ↦ by simp) A
  conv_lhs => rw [← b.ExteriorAlgebra.sum_repr y, mul_sum, map_sum]
  refine (norm_sum_le _ _).trans ?_
  rw [weightedCoeffNorm]
  refine sum_le_sum fun s _ ↦ ?_
  rw [mul_smul_comm, map_smul, smul_eq_mul, prod_const_one, mul_one]
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (hA s))

/-- **Gaussian integration of covariance `D⁻¹` in the weighted norm**: if the rows of `D⁻¹` have
`∑ₖ ‖(D⁻¹) j k‖ ≤ w(j, 0)` and `1 ≤ w(i, 1)`, then
`‖∫ e^{-⟨ψ̄, D ψ⟩} F‖ ≤ ‖det D‖ ‖F‖_w`. -/
theorem norm_berezin_exp_gaussianForm_mul_le (D : Matrix κ κ R) (hD : IsUnit D.det)
    {w : κ ×ₗ Fin 2 → ℝ} (hw₀ : ∀ j, ∑ k, ‖D⁻¹ j k‖ ≤ w (toLex (j, 0)))
    (hw₁ : ∀ i, 1 ≤ w (toLex (i, 1))) (F : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)) :
    ‖berezin (Pi.basisFun R (κ ×ₗ Fin 2)) (IsNilpotent.exp (gaussianForm D) * F)‖ ≤
      ‖D.det‖ * weightedCoeffNorm (Pi.basisFun R (κ ×ₗ Fin 2)) w F := by
  rw [berezin_exp_gaussianForm_mul_eq_det_mul D hD]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
    ((norm_berezin_exp_gaussianForm_one_mul_le _).trans
      (weightedCoeffNorm_map_pairMap_transpose_one_le hw₀ hw₁ F)) (norm_nonneg _))

end Norm

/-! ### The crude Gaussian bound -/

section Exp

variable [SeminormedCommRing R] [NormOneClass R] [NormedSpace ℝ R] [Algebra ℚ R]

/-- **The crude Gaussian bound**, division free: if the rows of `D⁻¹` have
`∑ₖ ‖(D⁻¹) j k‖ ≤ w(j, 0)` and `1 ≤ w(i, 1)`, then for every nilpotent `V`,
`‖∫ e^{-⟨ψ̄, D ψ⟩} e^V - det D‖ ≤ ‖det D‖ (e^{‖V‖_w} - 1)`. -/
theorem norm_berezin_exp_gaussianForm_mul_exp_sub_det_le (D : Matrix κ κ R) (hD : IsUnit D.det)
    {w : κ ×ₗ Fin 2 → ℝ} (hw₀ : ∀ j, ∑ k, ‖D⁻¹ j k‖ ≤ w (toLex (j, 0)))
    (hw₁ : ∀ i, 1 ≤ w (toLex (i, 1))) {V : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)}
    (hV : IsNilpotent V) :
    ‖berezin (Pi.basisFun R (κ ×ₗ Fin 2))
        (IsNilpotent.exp (gaussianForm D) * IsNilpotent.exp V) - D.det‖ ≤
      ‖D.det‖ * (Real.exp (weightedCoeffNorm (Pi.basisFun R (κ ×ₗ Fin 2)) w V) - 1) := by
  have h := norm_berezin_exp_gaussianForm_mul_le D hD hw₀ hw₁ (IsNilpotent.exp V - 1)
  rw [mul_sub, mul_one, map_sub, berezin_exp_gaussianForm] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (weightedCoeffNorm_exp_sub_one_le (nonneg_of_sum_norm_le_of_one_le hw₀ hw₁) hV)
    (norm_nonneg _))

end Exp

section Field

variable {𝕜 : Type*} [NormedField 𝕜] [NormedSpace ℝ 𝕜] [Algebra ℚ 𝕜]

/-- **The crude Gaussian bound** for the normalized Gaussian integral of covariance `D⁻¹`: if the
rows of `D⁻¹` have `∑ₖ ‖(D⁻¹) j k‖ ≤ w(j, 0)` and `1 ≤ w(i, 1)`, then for every nilpotent `V`,
`‖(det D)⁻¹ ∫ e^{-⟨ψ̄, D ψ⟩} e^V - 1‖ ≤ e^{‖V‖_w} - 1`. -/
theorem norm_inv_det_mul_berezin_exp_gaussianForm_mul_exp_sub_one_le (D : Matrix κ κ 𝕜)
    (hD : D.det ≠ 0) {w : κ ×ₗ Fin 2 → ℝ} (hw₀ : ∀ j, ∑ k, ‖D⁻¹ j k‖ ≤ w (toLex (j, 0)))
    (hw₁ : ∀ i, 1 ≤ w (toLex (i, 1))) {V : ExteriorAlgebra 𝕜 (κ ×ₗ Fin 2 → 𝕜)}
    (hV : IsNilpotent V) :
    ‖(D.det)⁻¹ * berezin (Pi.basisFun 𝕜 (κ ×ₗ Fin 2))
        (IsNilpotent.exp (gaussianForm D) * IsNilpotent.exp V) - 1‖ ≤
      Real.exp (weightedCoeffNorm (Pi.basisFun 𝕜 (κ ×ₗ Fin 2)) w V) - 1 := by
  have h := norm_berezin_exp_gaussianForm_mul_exp_sub_det_le D (isUnit_iff_ne_zero.2 hD) hw₀
    hw₁ hV
  rw [← inv_mul_cancel₀ hD, ← mul_sub, norm_mul, norm_inv,
    inv_mul_le_iff₀ (norm_pos_iff.2 hD)]
  exact h

/-- **The crude Gaussian bound on the unit ball**: under the hypotheses of
`norm_inv_det_mul_berezin_exp_gaussianForm_mul_exp_sub_one_le`, if moreover `‖V‖_w ≤ 1`, then
`‖(det D)⁻¹ ∫ e^{-⟨ψ̄, D ψ⟩} e^V - 1‖ ≤ 2 ‖V‖_w`. -/
theorem norm_inv_det_mul_berezin_exp_gaussianForm_mul_exp_sub_one_le_two_mul
    (D : Matrix κ κ 𝕜) (hD : D.det ≠ 0) {w : κ ×ₗ Fin 2 → ℝ}
    (hw₀ : ∀ j, ∑ k, ‖D⁻¹ j k‖ ≤ w (toLex (j, 0))) (hw₁ : ∀ i, 1 ≤ w (toLex (i, 1)))
    {V : ExteriorAlgebra 𝕜 (κ ×ₗ Fin 2 → 𝕜)} (hV : IsNilpotent V)
    (hV₁ : weightedCoeffNorm (Pi.basisFun 𝕜 (κ ×ₗ Fin 2)) w V ≤ 1) :
    ‖(D.det)⁻¹ * berezin (Pi.basisFun 𝕜 (κ ×ₗ Fin 2))
        (IsNilpotent.exp (gaussianForm D) * IsNilpotent.exp V) - 1‖ ≤
      2 * weightedCoeffNorm (Pi.basisFun 𝕜 (κ ×ₗ Fin 2)) w V := by
  have h0 := weightedCoeffNorm_nonneg (b := Pi.basisFun 𝕜 (κ ×ₗ Fin 2))
    (nonneg_of_sum_norm_le_of_one_le hw₀ hw₁) V
  have h := Real.abs_exp_sub_one_le (by rwa [abs_of_nonneg h0])
  rw [abs_of_nonneg h0] at h
  exact (norm_inv_det_mul_berezin_exp_gaussianForm_mul_exp_sub_one_le D hD hw₀ hw₁ hV).trans
    ((le_abs_self _).trans h)

end Field

end ExteriorAlgebra
