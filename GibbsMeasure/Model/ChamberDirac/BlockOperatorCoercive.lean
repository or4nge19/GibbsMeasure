/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.BlockOperatorEnergy
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.SchurCoercivity

/-!
# Harmonic coercivity of the terminal coarse operator at a normalized average

For a normalized block average, `Q (c Qᴴ) = 1` with `c > 0` (the reverse map is `c Qᴴ`, `c` the
fiber cardinality of a chamber block), the average contracts squared norms by `c⁻¹`. For a
strictly accretive fine operator `R` (`μ ‖x‖² ≤ Re ⟨x, R x⟩`, `μ > 0`) and a penalty `b > 0`, the
existing coarse operator `D = terminalCoarseMaps R Q (c Qᴴ) b` then satisfies
`Re ⟨v, D v⟩ ≥ (b⁻¹ + μ⁻¹)⁻¹ ‖v‖²` (QED3_supplement.tex l.4517–4534, Step 3 of the proof of
Theorem 5.16, at the generality of its proof). The fiber weight cancels: the fine accretivity
and the contraction are both taken in the weight `c⁻¹`. No invertibility premise is needed.

* `ChamberDirac.sum_norm_sq_mulVec_le_of_mul_smul_conjTranspose_eq_one`: the contraction;
* `ChamberDirac.inv_add_inv_mul_sum_norm_sq_le_re_terminalCoarseMaps`: the coercivity.
-/

@[expose] public section

noncomputable section

open Finset Matrix
open scoped InnerProductSpace

namespace ChamberDirac

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [Fintype κ] [DecidableEq ι] in
/-- `Q (c Qᴴ) = 1` with `c > 0` is `Q Qᴴ = c⁻¹`. -/
theorem mul_conjTranspose_eq_smul_one_of_mul_smul_conjTranspose_eq_one (Q : Matrix κ ι ℂ)
    {c : ℝ} (hc : 0 < c) (hQ : Q * ((c : ℂ) • Qᴴ) = 1) :
    Q * Qᴴ = ((c⁻¹ : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) := by
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
  rw [Matrix.mul_smul] at hQ
  rw [← hQ, smul_smul, Complex.ofReal_inv, inv_mul_cancel₀ hc', one_smul]

/-- **A normalized average contracts in the fiber weight**: `Q (c Qᴴ) = 1`, `c > 0`, gives
`∑ ‖(Q x)ᵢ‖² ≤ c⁻¹ ∑ ‖xⱼ‖²`. -/
theorem sum_norm_sq_mulVec_le_of_mul_smul_conjTranspose_eq_one (Q : Matrix κ ι ℂ) {c : ℝ}
    (hc : 0 < c) (hQ : Q * ((c : ℂ) • Qᴴ) = 1) (x : ι → ℂ) :
    ∑ i, ‖(Q *ᵥ x) i‖ ^ 2 ≤ c⁻¹ * ∑ j, ‖x j‖ ^ 2 := by
  let S := Q.toEuclideanLin.toContinuousLinearMap
  have hadj (u : κ → ℂ) : S.adjoint (WithLp.toLp 2 u) =
      WithLp.toLp 2 (Qᴴ *ᵥ u) := by
    change Q.toEuclideanLin.toContinuousLinearMap.adjoint _ = _
    rw [← LinearMap.adjoint_toContinuousLinearMap,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    rfl
  have hQQ := mul_conjTranspose_eq_smul_one_of_mul_smul_conjTranspose_eq_one Q hc hQ
  have hSS : ∀ y, S (S.adjoint y) = ((c⁻¹ : ℝ) : ℂ) • y := by
    intro y
    rcases y with ⟨u⟩
    rw [hadj]
    change WithLp.toLp 2 (Q *ᵥ (Qᴴ *ᵥ u)) = _
    rw [mulVec_mulVec, hQQ, smul_mulVec, one_mulVec]
    rfl
  have H := ContinuousLinearMap.norm_map_sq_le_of_apply_adjoint_apply_eq S
    (inv_nonneg.2 hc.le) hSS (WithLp.toLp 2 x)
  change ‖WithLp.toLp 2 (Q *ᵥ x)‖ ^ 2 ≤ c⁻¹ * ‖WithLp.toLp 2 x‖ ^ 2 at H
  rwa [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at H

/-- **Harmonic coercivity of the coarse operator at a normalized average** (QED3_supplement.tex
l.4465 and l.4517–4534): for a strictly accretive fine operator `R` with constant `μ > 0`, a
normalized average `Q (c Qᴴ) = 1` with `c > 0` and a penalty `b > 0`, the coarse operator
`D = b - b² Q (R + b c QᴴQ)⁻¹ c Qᴴ` has `Re ⟨v, D v⟩ ≥ (b⁻¹ + μ⁻¹)⁻¹ ‖v‖²` for every `v`.
The penalized operator is invertible by the accretivity; it is not a premise. -/
theorem inv_add_inv_mul_sum_norm_sq_le_re_terminalCoarseMaps (R : Matrix ι ι ℂ)
    (Q : Matrix κ ι ℂ) {b c μ : ℝ} (hb : 0 < b) (hc : 0 < c) (hμ : 0 < μ)
    (hR : ∀ x, μ * (star x ⬝ᵥ x).re ≤ (star x ⬝ᵥ (R *ᵥ x)).re)
    (hQ : Q * ((c : ℂ) • Qᴴ) = 1) (v : κ → ℂ) :
    (b⁻¹ + μ⁻¹)⁻¹ * ∑ i, ‖v i‖ ^ 2 ≤
      (star v ⬝ᵥ (terminalCoarseMaps R Q ((c : ℂ) • Qᴴ) b *ᵥ v)).re := by
  have hF : IsUnit (terminalFineMaps R Q ((c : ℂ) • Qᴴ) b).det :=
    isUnit_det_terminalFineMaps_of_accretive Q hμ (mul_pos hb hc).le hR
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
  have hψ : A (WithLp.toLp 2 ψ) +
      ((b * c : ℝ) : ℂ) • S.adjoint (S (WithLp.toLp 2 ψ)) =
        ((b * c : ℝ) : ℂ) • S.adjoint (WithLp.toLp 2 v) := by
    change WithLp.toLp 2 (R *ᵥ ψ) +
      ((b * c : ℝ) : ℂ) • S.adjoint (WithLp.toLp 2 (Q *ᵥ ψ)) = _
    rw [hadj, hadj]
    ext i
    exact congrFun hblock i
  have hQQ := mul_conjTranspose_eq_smul_one_of_mul_smul_conjTranspose_eq_one Q hc hQ
  have hSS : ∀ y, S (S.adjoint y) = ((c⁻¹ : ℝ) : ℂ) • y := by
    intro y
    rcases y with ⟨u⟩
    rw [hadj]
    change WithLp.toLp 2 (Q *ᵥ (Qᴴ *ᵥ u)) = _
    rw [mulVec_mulVec, hQQ, smul_mulVec, one_mulVec]
    rfl
  have hin (x y : ι → ℂ) : ⟪WithLp.toLp 2 x, WithLp.toLp 2 y⟫_ℂ = star x ⬝ᵥ y := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have hcoarse (x y : κ → ℂ) : ⟪WithLp.toLp 2 x, WithLp.toLp 2 y⟫_ℂ = star x ⬝ᵥ y := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have hA : ∀ x, μ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, A x⟫_ℂ := by
    intro x
    rcases x with ⟨u⟩
    change μ * ‖WithLp.toLp 2 u‖ ^ 2 ≤ RCLike.re ⟪WithLp.toLp 2 u, WithLp.toLp 2 (R *ᵥ u)⟫_ℂ
    rw [hin, EuclideanSpace.norm_sq_eq, RCLike.re_to_complex]
    have h2 : (star u ⬝ᵥ u).re = ∑ a, ‖u a‖ ^ 2 := Matrix.re_star_dotProduct_self u
    have h3 := hR u
    rw [h2] at h3
    exact h3
  have H := ContinuousLinearMap.inv_add_mul_inv_mul_norm_sq_le_re_inner_schur_residual A S
    (mul_pos hb hc) hμ (inv_nonneg.2 hc.le) hA
    (ContinuousLinearMap.norm_map_sq_le_of_apply_adjoint_apply_eq S (inv_nonneg.2 hc.le) hSS)
    (WithLp.toLp 2 v) (WithLp.toLp 2 ψ) hψ
  change ((b * c)⁻¹ + c⁻¹ * μ⁻¹)⁻¹ * ‖WithLp.toLp 2 v‖ ^ 2 ≤
    RCLike.re ⟪WithLp.toLp 2 v, WithLp.toLp 2 (((b * c : ℝ) : ℂ) • (v - Q *ᵥ ψ))⟫_ℂ at H
  rw [hcoarse, EuclideanSpace.norm_sq_eq, RCLike.re_to_complex, dotProduct_smul, smul_eq_mul,
    Complex.re_ofReal_mul] at H
  rw [terminalCoarseMaps_mulVec_eq_smul_sub, dotProduct_smul, smul_eq_mul,
    Complex.re_ofReal_mul]
  have hconst : ((b * c)⁻¹ + c⁻¹ * μ⁻¹)⁻¹ = c * (b⁻¹ + μ⁻¹)⁻¹ := by
    rw [mul_inv, mul_comm b⁻¹ c⁻¹, ← mul_add, mul_inv, inv_inv]
  rw [hconst] at H
  dsimp only [ψ] at H
  nlinarith [H, hc]

end ChamberDirac

/-! ### Axiom guards -/

/-- info:
'ChamberDirac.mul_conjTranspose_eq_smul_one_of_mul_smul_conjTranspose_eq_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ChamberDirac.mul_conjTranspose_eq_smul_one_of_mul_smul_conjTranspose_eq_one

/-- info:
'ChamberDirac.sum_norm_sq_mulVec_le_of_mul_smul_conjTranspose_eq_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ChamberDirac.sum_norm_sq_mulVec_le_of_mul_smul_conjTranspose_eq_one

/-- info:
'ChamberDirac.inv_add_inv_mul_sum_norm_sq_le_re_terminalCoarseMaps' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ChamberDirac.inv_add_inv_mul_sum_norm_sq_le_re_terminalCoarseMaps
