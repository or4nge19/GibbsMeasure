/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.BlockOperatorAccretive
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.SchurEnergy

/-!
# Energy of the terminal block maps with their actual reverse average

The reverse block map is `c Qᴴ`, where `c` is the fiber cardinality for the chamber average.
The fine energy therefore has weight `c⁻¹`. This file specializes the Hilbert-space Schur
energy identity to the existing terminal maps, at every real mass and invertible penalized
operator. No positivity or self-adjointness of the fine operator is assumed.
-/

@[expose] public section

noncomputable section

open Finset Matrix
open scoped InnerProductSpace

namespace ChamberDirac

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq κ] in
/-- The actual fine field solves the penalized block equation, with no sign assumption. -/
theorem terminalFineMaps_mul_terminalFieldMaps (R : Matrix ι ι ℂ) (Q : Matrix κ ι ℂ)
    (Q' : Matrix ι κ ℂ) (b : ℝ) (hF : IsUnit (terminalFineMaps R Q Q' b).det) :
    terminalFineMaps R Q Q' b * terminalFieldMaps R Q Q' b = (b : ℂ) • Q' := by
  rw [terminalFieldMaps, terminalPropagatorMaps, Matrix.mul_smul, ← Matrix.mul_assoc,
    mul_nonsing_inv _ hF, Matrix.one_mul]

/-- The residual of the actual fine field is the existing coarse operator. -/
theorem terminalCoarseMaps_mulVec_eq_smul_sub (R : Matrix ι ι ℂ) (Q : Matrix κ ι ℂ)
    (Q' : Matrix ι κ ℂ) (b : ℝ) (v : κ → ℂ) :
    terminalCoarseMaps R Q Q' b *ᵥ v =
      (b : ℂ) • (v - Q *ᵥ (terminalFieldMaps R Q Q' b *ᵥ v)) := by
  simp only [terminalCoarseMaps, sub_mulVec, smul_mulVec, one_mulVec, mulVec_mulVec,
    smul_sub]

/-- The weighted Schur energy identity without division by either scalar. It applies to
arbitrary real `b,c`; for chamber blocks `c` is the fiber cardinality. -/
theorem mul_re_star_dotProduct_terminalCoarseMaps (R : Matrix ι ι ℂ) (Q : Matrix κ ι ℂ)
    (b c : ℝ) (hF : IsUnit (terminalFineMaps R Q ((c : ℂ) • Qᴴ) b).det) (v : κ → ℂ) :
    let ψ := terminalFieldMaps R Q ((c : ℂ) • Qᴴ) b *ᵥ v
    let Φ := terminalCoarseMaps R Q ((c : ℂ) • Qᴴ) b *ᵥ v
    c * (star v ⬝ᵥ Φ).re = c * b * ∑ i, ‖(v - Q *ᵥ ψ) i‖ ^ 2 +
      (star ψ ⬝ᵥ (R *ᵥ ψ)).re := by
  dsimp only
  let ψ := terminalFieldMaps R Q ((c : ℂ) • Qᴴ) b *ᵥ v
  let A := R.toEuclideanLin.toContinuousLinearMap
  let S := Q.toEuclideanLin.toContinuousLinearMap
  have hadj (u : κ → ℂ) : S.adjoint (WithLp.toLp 2 u) =
      WithLp.toLp 2 (Qᴴ *ᵥ u) := by
    change Q.toEuclideanLin.toContinuousLinearMap.adjoint _ = _
    rw [← LinearMap.adjoint_toContinuousLinearMap,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    rfl
  have hblock : R *ᵥ ψ + ((b * c : ℝ) : ℂ) • (Qᴴ *ᵥ (Q *ᵥ ψ)) =
      ((b * c : ℝ) : ℂ) • (Qᴴ *ᵥ v) := by
    have H := congrArg (fun M ↦ M *ᵥ v)
      (terminalFineMaps_mul_terminalFieldMaps R Q ((c : ℂ) • Qᴴ) b hF)
    rw [← mulVec_mulVec] at H
    change terminalFineMaps R Q ((c : ℂ) • Qᴴ) b *ᵥ ψ = _ at H
    simp only [terminalFineMaps, add_mulVec, Matrix.smul_mul, smul_mulVec, smul_smul] at H
    simpa only [mulVec_mulVec, Complex.ofReal_mul] using H
  have hψ : (1 : ℂ) • A (WithLp.toLp 2 ψ) +
      ((b * c : ℝ) : ℂ) • S.adjoint (S (WithLp.toLp 2 ψ)) =
        ((b * c : ℝ) : ℂ) • S.adjoint (WithLp.toLp 2 v) := by
    change (1 : ℂ) • A (WithLp.toLp 2 ψ) +
      ((b * c : ℝ) : ℂ) • S.adjoint (WithLp.toLp 2 (Q *ᵥ ψ)) = _
    rw [hadj, hadj, one_smul]
    ext i
    exact congrFun hblock i
  have H := ContinuousLinearMap.re_inner_schur_residual A S (b * c) 1
    (WithLp.toLp 2 v) (WithLp.toLp 2 ψ) hψ
  have hin (x y : ι → ℂ) : ⟪WithLp.toLp 2 x, WithLp.toLp 2 y⟫_ℂ = star x ⬝ᵥ y := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have hcoarse (x y : κ → ℂ) : ⟪WithLp.toLp 2 x, WithLp.toLp 2 y⟫_ℂ = star x ⬝ᵥ y := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  change (⟪WithLp.toLp 2 v, WithLp.toLp 2
      (((b * c : ℝ) : ℂ) • (v - Q *ᵥ ψ))⟫_ℂ).re =
    b * c * ‖WithLp.toLp 2 (v - Q *ᵥ ψ)‖ ^ 2 +
      1 * (⟪WithLp.toLp 2 ψ, WithLp.toLp 2 (R *ᵥ ψ)⟫_ℂ).re at H
  rw [hcoarse, hin, EuclideanSpace.norm_sq_eq, dotProduct_smul, smul_eq_mul,
    Complex.re_ofReal_mul, one_mul] at H
  rw [terminalCoarseMaps_mulVec_eq_smul_sub, dotProduct_smul, smul_eq_mul,
    Complex.re_ofReal_mul]
  dsimp only [ψ] at H
  nlinarith only [H]

/-- The inverse-penalty energy identity, with fine weight `c⁻¹`. It requires only
invertibility, and allows every real mass and every real penalty and reverse-map scale. -/
theorem re_star_dotProduct_terminalCoarseMaps_eq (R : Matrix ι ι ℂ) (Q : Matrix κ ι ℂ)
    (b c : ℝ)
    (hF : IsUnit (terminalFineMaps R Q ((c : ℂ) • Qᴴ) b).det) (v : κ → ℂ) :
    let ψ := terminalFieldMaps R Q ((c : ℂ) • Qᴴ) b *ᵥ v
    let Φ := terminalCoarseMaps R Q ((c : ℂ) • Qᴴ) b *ᵥ v
    (star v ⬝ᵥ Φ).re = b⁻¹ * ∑ i, ‖Φ i‖ ^ 2 + c⁻¹ * (star ψ ⬝ᵥ (R *ᵥ ψ)).re := by
  dsimp only
  have hb : b⁻¹ * b ^ 2 = b := by
    by_cases h : b = 0
    · simp [h]
    · field_simp
  by_cases hc : c = 0
  · subst c
    have hH : terminalFieldMaps R Q ((0 : ℂ) • Qᴴ) b = 0 := by
      simp [terminalFieldMaps]
    simp only [Complex.ofReal_zero, _root_.inv_zero, zero_mul, add_zero]
    have hv : (star v ⬝ᵥ v).re = ∑ i, ‖v i‖ ^ 2 := by
      simpa using Matrix.re_star_dotProduct_self (𝕜 := ℂ) v
    rw [terminalCoarseMaps_mulVec_eq_smul_sub, hH, Matrix.zero_mulVec,
      Matrix.mulVec_zero, sub_zero, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul,
      hv]
    simp only [Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
      sq_abs, ← mul_sum, ← mul_assoc, hb]
  have H := mul_re_star_dotProduct_terminalCoarseMaps R Q b c hF v
  dsimp only at H
  have hn : ∑ i, ‖(terminalCoarseMaps R Q ((c : ℂ) • Qᴴ) b *ᵥ v) i‖ ^ 2 =
      b ^ 2 * ∑ i, ‖(v - Q *ᵥ (terminalFieldMaps R Q ((c : ℂ) • Qᴴ) b *ᵥ v)) i‖ ^ 2 := by
    rw [terminalCoarseMaps_mulVec_eq_smul_sub]
    simp only [Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
      sq_abs, mul_sum]
  rw [hn, ← mul_assoc, hb]
  apply mul_left_cancel₀ hc
  rw [H]
  simp only [mul_add, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]

end ChamberDirac
