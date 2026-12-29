/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.BlockCombesThomas
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.ConstrainedMinimizerCoercive

/-!
# Block decay of the inverse of a compressed inverse

Let `M : Matrix ι ι 𝕜` be Hermitian with a weighted lower bound
`∑ i, w i ‖v i‖² ≤ C re (vᴴ M v)` (`w > 0`, `C > 0`), and let `Q : Matrix κ ι 𝕜` have a right
inverse `T` whose quadratic form is bounded, `re ((T y)ᴴ M (T y)) ≤ c ∑ σ² ‖y‖²`. For real
nonvanishing scalings `σ` of `κ` and `s` of `ι`, the normalised compression
`Ĉ = diag σ (Q M⁻¹ Qᴴ) diag σ` factors as `Y A Yᴴ` with `Y = diag σ Q diag s` and
`A = diag s⁻¹ M⁻¹ diag s⁻¹`.

* `Matrix.l2_blockNorm_inv_diagonal_mul_mul_inv_mul_conjTranspose_mul_diagonal_le`: if the blocks
  of `κ` and `ι` carry a pseudometric `D`, `𝒩_ν(A) ≤ a₀` and `𝒩_ν(Y) ≤ y₀` for the exponential
  weight of rate `ν > 0`, then `|Ĉ⁻¹|(y, y') ≤ 2 c e^{-t D(y, y')}`,
  `t = min (ν / 2) (e ν / (4 c y₀² a₀))`: `c⁻¹ ≤ Ĉ` by
  `Matrix.posDef_mul_inv_mul_conjTranspose_and_sum_mul_norm_sq_le_of_mul_eq_one`,
  `𝒩_ν(Ĉ) ≤ y₀² a₀` by `Matrix.l2_blockSchurNorm_mul_mul_conjTranspose_le`, and the block
  Combes–Thomas bound `Matrix.l2_blockNorm_inv_le_two_mul_of_blockSchurNorm_expWeight_le`.
-/

@[expose] public section

open Finset RCLike
open scoped Matrix NNReal ComplexOrder Matrix.Norms.L2Operator

namespace Matrix

variable {Y ι κ 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [DecidableEq Y] [Fintype Y] [RCLike 𝕜]

/-- The hypotheses are, first, a bound `hA` on the block Schur norm of the rescaled inverse
`diag s⁻¹ M⁻¹ diag s⁻¹`; then the weighted lower bound `hB` of the Hermitian matrix `M`, a right
inverse `T` of `Q` with the bound `hE` of the quadratic form of `M` on its image, a pseudometric
`D` of the blocks, and a bound `hY` on the block Schur norm of `diag σ Q diag s`.

**Block decay of the inverse of a normalised compressed inverse**: the blocks of the inverse of
`diag σ (Q M⁻¹ Qᴴ) diag σ` decay as `2 c e^{-t D(y, y')}`,
`t = min (ν / 2) (e ν / (4 c y₀² a₀))`. -/
theorem l2_blockNorm_inv_diagonal_mul_mul_inv_mul_conjTranspose_mul_diagonal_le
    {M : Matrix ι ι 𝕜} {q : ι → Y} {D : Y → Y → ℝ} {ν : ℝ} {s : ι → ℝ} {a₀ : ℝ}
    (hA : (blockSchurNorm (expWeight ν D) q q
      (diagonal (fun i ↦ (s i : 𝕜)⁻¹) * M⁻¹ * diagonal (fun i ↦ (s i : 𝕜)⁻¹)) : ℝ) ≤ a₀)
    {w : ι → ℝ} {C : ℝ}
    (hB : ∀ v : ι → 𝕜, ∑ i, w i * ‖v i‖ ^ 2 ≤ C * re (star v ⬝ᵥ M *ᵥ v))
    (hw : ∀ i, 0 < w i) (hC : 0 < C) (hM : M.IsHermitian) {Q : Matrix κ ι 𝕜}
    {T : Matrix ι κ 𝕜} (hT : Q * T = 1) {σ : κ → ℝ} (hσ : ∀ k, σ k ≠ 0) {c : ℝ} (hc : 0 < c)
    (hE : ∀ y : κ → 𝕜,
      re (star (T *ᵥ y) ⬝ᵥ M *ᵥ (T *ᵥ y)) ≤ c * ∑ k, σ k ^ 2 * ‖y k‖ ^ 2)
    (hD : ∀ y y', 0 ≤ D y y') (hself : ∀ y, D y y = 0)
    (htri : ∀ x y z, D x z ≤ D x y + D y z) (hsymm : ∀ y y', D y y' = D y' y) (hν : 0 < ν)
    (hs : ∀ i, s i ≠ 0) {p : κ → Y} {y₀ : ℝ}
    (hY : (blockSchurNorm (expWeight ν D) p q
      (diagonal (fun k ↦ (σ k : 𝕜)) * Q * diagonal (fun i ↦ (s i : 𝕜))) : ℝ) ≤ y₀)
    (y y' : Y) :
    blockNorm p p (diagonal (fun k ↦ (σ k : 𝕜)) * (Q * M⁻¹ * Qᴴ) *
        diagonal (fun k ↦ (σ k : 𝕜)))⁻¹ y y' ≤
      2 * c * Real.exp (-(min (ν / 2) (Real.exp 1 * ν / (4 * c * (y₀ ^ 2 * a₀))) * D y y')) := by
  obtain ⟨-, hlow⟩ := posDef_mul_inv_mul_conjTranspose_and_sum_mul_norm_sq_le_of_mul_eq_one hB hw
    hC hM hT (ω := fun k ↦ σ k ^ 2) (fun k ↦ sq_pos_of_ne_zero (hσ k)) hE
  have hBC : ∀ v : κ → 𝕜, c⁻¹ * re (star v ⬝ᵥ v) ≤
      re (star v ⬝ᵥ ((diagonal (fun k ↦ (σ k : 𝕜)) * (Q * M⁻¹ * Qᴴ) *
        diagonal (fun k ↦ (σ k : 𝕜))) *ᵥ v)) := by
    intro v
    have h1 := hlow fun k ↦ (σ k : 𝕜)⁻¹ * v k
    have hy1 : ∑ k, σ k ^ 2 * ‖(σ k : 𝕜)⁻¹ * v k‖ ^ 2 = ∑ k, ‖v k‖ ^ 2 :=
      sum_congr rfl fun k _ ↦ by
        rw [norm_mul, norm_inv, RCLike.norm_ofReal, mul_pow, inv_pow, sq_abs, ← mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero 2 (hσ k)), one_mul]
    have hy2 : (fun k ↦ ((σ k ^ 2 : ℝ) : 𝕜) * ((σ k : 𝕜)⁻¹ * v k)) =
        fun k ↦ (σ k : 𝕜) * v k := funext fun k ↦ by
      rw [RCLike.ofReal_pow, sq, ← mul_assoc, mul_assoc (σ k : 𝕜),
        mul_inv_cancel₀ (ofReal_ne_zero.2 (hσ k)), mul_one]
    have hdiag (u : κ → 𝕜) : diagonal (fun k ↦ (σ k : 𝕜)) *ᵥ u = fun k ↦ (σ k : 𝕜) * u k :=
      funext fun k ↦ mulVec_diagonal _ u k
    have hy3 : star v ⬝ᵥ ((diagonal (fun k ↦ (σ k : 𝕜)) * (Q * M⁻¹ * Qᴴ) *
        diagonal (fun k ↦ (σ k : 𝕜))) *ᵥ v) =
        star (fun k ↦ (σ k : 𝕜) * v k) ⬝ᵥ ((Q * M⁻¹ * Qᴴ) *ᵥ fun k ↦ (σ k : 𝕜) * v k) := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, hdiag, hdiag]
      simp only [dotProduct, Pi.star_apply, star_mul', star_def, conj_ofReal]
      exact sum_congr rfl fun k _ ↦ by ring
    simp only [hy1, hy2] at h1
    rw [re_star_dotProduct_self, inv_mul_le_iff₀ hc, hy3]
    exact h1
  have hwm : ∀ a b e, expWeight ν D a e ≤ expWeight ν D a b * expWeight ν D b e :=
    expWeight_le_mul hν.le htri
  have hws : ∀ a b, expWeight ν D a b = expWeight ν D b a := fun a b ↦
    NNReal.coe_inj.1 (by rw [coe_expWeight, coe_expWeight, hsymm])
  have hfac : diagonal (fun k ↦ (σ k : 𝕜)) * (Q * M⁻¹ * Qᴴ) * diagonal (fun k ↦ (σ k : 𝕜)) =
      diagonal (fun k ↦ (σ k : 𝕜)) * Q * diagonal (fun i ↦ (s i : 𝕜)) *
        (diagonal (fun i ↦ (s i : 𝕜)⁻¹) * M⁻¹ * diagonal (fun i ↦ (s i : 𝕜)⁻¹)) *
          (diagonal (fun k ↦ (σ k : 𝕜)) * Q * diagonal (fun i ↦ (s i : 𝕜)))ᴴ := by
    have key := mul_diagonal_inv_mul_conjTranspose_eq (diagonal (fun k ↦ (σ k : 𝕜)) * Q) M⁻¹
      (d := fun i ↦ (s i : 𝕜)⁻¹) (fun i ↦ inv_ne_zero (ofReal_ne_zero.2 (hs i)))
      (fun i ↦ by simp only [star_inv₀, star_def, conj_ofReal])
    simp only [inv_inv] at key
    have hst : (star fun k ↦ (σ k : 𝕜)) = fun k ↦ (σ k : 𝕜) :=
      funext fun k ↦ by simp only [Pi.star_apply, star_def, conj_ofReal]
    rw [key, conjTranspose_mul, diagonal_conjTranspose, hst]
    simp only [Matrix.mul_assoc]
  have hN : (blockSchurNorm (expWeight ν D) p p (diagonal (fun k ↦ (σ k : 𝕜)) *
      (Q * M⁻¹ * Qᴴ) * diagonal (fun k ↦ (σ k : 𝕜))) : ℝ) ≤ y₀ ^ 2 * a₀ := by
    rw [hfac]
    refine (NNReal.coe_le_coe.2 (l2_blockSchurNorm_mul_mul_conjTranspose_le hwm hws p q
      (diagonal (fun k ↦ (σ k : 𝕜)) * Q * diagonal (fun i ↦ (s i : 𝕜)))
      (diagonal (fun i ↦ (s i : 𝕜)⁻¹) * M⁻¹ * diagonal (fun i ↦ (s i : 𝕜)⁻¹)))).trans ?_
    rw [NNReal.coe_mul, NNReal.coe_pow]
    exact mul_le_mul (pow_le_pow_left₀ (NNReal.coe_nonneg _) hY 2) hA (NNReal.coe_nonneg _)
      (by positivity)
  exact l2_blockNorm_inv_le_two_mul_of_blockSchurNorm_expWeight_le hD hself htri hsymm hc hν hBC
    hN y y'

end Matrix
