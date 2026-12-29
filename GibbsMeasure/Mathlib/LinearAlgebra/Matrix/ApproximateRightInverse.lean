/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import GibbsMeasure.Mathlib.Data.Matrix.Block

/-!
# An exact right inverse from an approximate one, with its energy

Let `Q : Matrix κ ι 𝕜` and `J : Matrix ι κ 𝕜` with `Q J` close to the identity in a weighted
`ℓ²` norm, `|y|_ω² = ∑ ω_k ‖y_k‖²` (`ω > 0`): `|(Q J - 1) y|_ω ≤ δ |y|_ω` with `0 ≤ δ < 1`.

* `Matrix.isUnit_mul_and_re_star_dotProduct_mulVec_mul_inv_le`: `Q J` is invertible,
  `T = J (Q J)⁻¹` is a right inverse of `Q`, and an energy bound
  `Re ⟨J z, M J z⟩ ≤ c |z|_ω²` (`c ≥ 0`) of the approximate right inverse gives
  `Re ⟨T y, M T y⟩ ≤ c (1 - δ)⁻² |y|_ω²`: the weighted norm of `Q J z` is at least
  `(1 - δ) |z|_ω`, so `Q J` is injective and `|(Q J)⁻¹ y|_ω ≤ (1 - δ)⁻¹ |y|_ω`.
* `Matrix.exists_mul_eq_one_and_re_star_dotProduct_mulVec_le_of_model`: the same for rows `Q`
  that are close, on the range of `J`, to `W Qm` for model rows `Qm` of which `J` is an
  approximate right inverse and a matrix `W` with `W Wᴴ = 1` preserving the weighted norm (one
  unitary per block of rows of equal weight): `T = J Wᴴ (Q J Wᴴ)⁻¹`, the two defects add.
* `Matrix.sum_mul_norm_mul_mulVec_sq_le_of_model`: under the same premises the rows read on `J`
  are bounded, `|Q J z|_ω ≤ (1 + δ₁ + δ₂) |z|_ω`.
* `Matrix.exists_mul_conjTranspose_eq_one_and_toLp_mulVec_eq`: such a `W` from one unitary of
  `EuclideanSpace 𝕜 κ` per block of rows: the block-diagonal matrix of their matrices.
-/

@[expose] public section

open Finset RCLike
open scoped Matrix

namespace Matrix

variable {ι κ 𝕜 : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [RCLike 𝕜]

/-- **An approximate right inverse with bounded energy gives an exact one**: if
`∑ ω ‖(Q J y - y)_k‖² ≤ δ² ∑ ω ‖y_k‖²` for every `y`, with `ω > 0` and `0 ≤ δ < 1`, then `Q J`
is a unit, `Q (J (Q J)⁻¹) = 1`, and `Re ⟨J z, M J z⟩ ≤ c ∑ ω ‖z_k‖²` for every `z` (`c ≥ 0`)
gives `Re ⟨T y, M T y⟩ ≤ c (1 - δ)⁻² ∑ ω ‖y_k‖²` for `T = J (Q J)⁻¹`. -/
theorem isUnit_mul_and_re_star_dotProduct_mulVec_mul_inv_le {Q : Matrix κ ι 𝕜}
    {J : Matrix ι κ 𝕜} {M : Matrix ι ι 𝕜} {ω : κ → ℝ} (hω : ∀ k, 0 < ω k) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ < 1)
    (hJ : ∀ y : κ → 𝕜, ∑ k, ω k * ‖((Q * J) *ᵥ y - y) k‖ ^ 2 ≤ δ ^ 2 * ∑ k, ω k * ‖y k‖ ^ 2)
    {c : ℝ} (hc : 0 ≤ c)
    (hE : ∀ z : κ → 𝕜, re (star (J *ᵥ z) ⬝ᵥ (M *ᵥ (J *ᵥ z))) ≤ c * ∑ k, ω k * ‖z k‖ ^ 2) :
    IsUnit (Q * J) ∧ Q * (J * (Q * J)⁻¹) = 1 ∧
      ∀ y : κ → 𝕜, re (star ((J * (Q * J)⁻¹) *ᵥ y) ⬝ᵥ (M *ᵥ ((J * (Q * J)⁻¹) *ᵥ y))) ≤
        c * ((1 - δ)⁻¹) ^ 2 * ∑ k, ω k * ‖y k‖ ^ 2 := by
  -- the weighted vector in the Euclidean space
  set D : (κ → 𝕜) → EuclideanSpace 𝕜 κ :=
    fun y ↦ WithLp.toLp 2 (diagonal (fun k ↦ ((√(ω k) : ℝ) : 𝕜)) *ᵥ y) with hD
  have hDsub (a b : κ → 𝕜) : D (a - b) = D a - D b := by
    simp only [hD, mulVec_sub, WithLp.toLp_sub]
  have hD0 : D 0 = 0 := by simp only [hD, mulVec_zero, WithLp.toLp_zero]
  have hDn (y : κ → 𝕜) : ‖D y‖ ^ 2 = ∑ k, ω k * ‖y k‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine sum_congr rfl fun k _ ↦ ?_
    simp only [hD, PiLp.toLp_apply, mulVec_diagonal]
    rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (hω k).le]
  have hlow (z : κ → 𝕜) : (1 - δ) * ‖D z‖ ≤ ‖D ((Q * J) *ᵥ z)‖ := by
    have h1 : ‖D ((Q * J) *ᵥ z - z)‖ ≤ δ * ‖D z‖ := by
      have h := hJ z
      rw [← hDn ((Q * J) *ᵥ z - z), ← hDn z, ← mul_pow] at h
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hδ0 (norm_nonneg _))
        two_ne_zero).1 h
    have h2 : ‖D z‖ ≤ ‖D ((Q * J) *ᵥ z)‖ + ‖D ((Q * J) *ᵥ z - z)‖ := by
      rw [hDsub]
      calc ‖D z‖ = ‖D ((Q * J) *ᵥ z) - (D ((Q * J) *ᵥ z) - D z)‖ := by rw [sub_sub_cancel]
        _ ≤ _ := norm_sub_le _ _
    linarith
  have hδ1 : 0 < 1 - δ := sub_pos.2 hδ
  have hinj : Function.Injective (Q * J).mulVec := by
    intro z z' hzz
    have h := hlow (z - z')
    rw [mulVec_sub, hzz, sub_self, hD0, norm_zero] at h
    have h0 : ‖D (z - z')‖ ≤ 0 := by nlinarith [norm_nonneg (D (z - z'))]
    have hs : ∑ k, ω k * ‖(z - z') k‖ ^ 2 = 0 := by
      rw [← hDn (z - z'), le_antisymm h0 (norm_nonneg _)]
      norm_num
    have hw : ∀ k, (z - z') k = 0 := fun k ↦ by
      have hk := (sum_eq_zero_iff_of_nonneg fun k _ ↦
        mul_nonneg (hω k).le (sq_nonneg _)).1 hs k (mem_univ k)
      rcases mul_eq_zero.1 hk with h' | h'
      · exact absurd h' (hω k).ne'
      · exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h')
    exact sub_eq_zero.1 (funext hw)
  have hu : IsUnit (Q * J) := mulVec_injective_iff_isUnit.1 hinj
  have hmul : Q * J * (Q * J)⁻¹ = 1 := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hu)
  refine ⟨hu, by rw [← Matrix.mul_assoc, hmul], fun y ↦ ?_⟩
  have hQz : (Q * J) *ᵥ ((Q * J)⁻¹ *ᵥ y) = y := by rw [mulVec_mulVec, hmul, one_mulVec]
  rw [← mulVec_mulVec]
  refine (hE _).trans ?_
  have hb : (1 - δ) * ‖D ((Q * J)⁻¹ *ᵥ y)‖ ≤ ‖D y‖ := by
    have h := hlow ((Q * J)⁻¹ *ᵥ y)
    rwa [hQz] at h
  have hz : ‖D ((Q * J)⁻¹ *ᵥ y)‖ ≤ (1 - δ)⁻¹ * ‖D y‖ := (le_inv_mul_iff₀ hδ1).2 hb
  have hz2 : ‖D ((Q * J)⁻¹ *ᵥ y)‖ ^ 2 ≤ ((1 - δ)⁻¹) ^ 2 * ‖D y‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hz 2
  rw [← hDn ((Q * J)⁻¹ *ᵥ y), ← hDn y, mul_assoc]
  exact mul_le_mul_of_nonneg_left hz2 hc

/-- **An exact right inverse of rows near unitary images of model rows, with its energy**: let
`J` be an approximate right inverse of model rows `Qm`, `∑ ω ‖(Qm J z - z)_k‖² ≤ δ₁² ∑ ω ‖z_k‖²`,
let the rows `Q` be close to `W Qm` on the range of `J`,
`∑ ω ‖((Q - W Qm) J z)_k‖² ≤ δ₂² ∑ ω ‖z_k‖²`, for a matrix `W` with `W Wᴴ = 1` that preserves the
weighted norm `∑ ω ‖y_k‖²` (`ω > 0`; e.g. one unitary per block of rows of equal weight), and let
`Re ⟨J z, M J z⟩ ≤ c ∑ ω ‖z_k‖²` (`c ≥ 0`). If `δ₁, δ₂ ≥ 0` and `δ₁ + δ₂ < 1`, then
`T = J Wᴴ (Q J Wᴴ)⁻¹` has `Q T = 1` and `Re ⟨T y, M T y⟩ ≤ c (1 - δ₁ - δ₂)⁻² ∑ ω ‖y_k‖²`. -/
theorem exists_mul_eq_one_and_re_star_dotProduct_mulVec_le_of_model {Q Qm : Matrix κ ι 𝕜}
    {J : Matrix ι κ 𝕜} {W : Matrix κ κ 𝕜} {M : Matrix ι ι 𝕜} {ω : κ → ℝ} (hω : ∀ k, 0 < ω k)
    (hWW : W * Wᴴ = 1)
    (hWω : ∀ y : κ → 𝕜, ∑ k, ω k * ‖(W *ᵥ y) k‖ ^ 2 = ∑ k, ω k * ‖y k‖ ^ 2)
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (hδ : δ₁ + δ₂ < 1)
    (hJ : ∀ z : κ → 𝕜,
      ∑ k, ω k * ‖((Qm * J) *ᵥ z - z) k‖ ^ 2 ≤ δ₁ ^ 2 * ∑ k, ω k * ‖z k‖ ^ 2)
    (hQ : ∀ z : κ → 𝕜,
      ∑ k, ω k * ‖(((Q - W * Qm) * J) *ᵥ z) k‖ ^ 2 ≤ δ₂ ^ 2 * ∑ k, ω k * ‖z k‖ ^ 2)
    {c : ℝ} (hc : 0 ≤ c)
    (hE : ∀ z : κ → 𝕜, re (star (J *ᵥ z) ⬝ᵥ (M *ᵥ (J *ᵥ z))) ≤ c * ∑ k, ω k * ‖z k‖ ^ 2) :
    ∃ T : Matrix ι κ 𝕜, Q * T = 1 ∧ ∀ y : κ → 𝕜,
      re (star (T *ᵥ y) ⬝ᵥ (M *ᵥ (T *ᵥ y))) ≤
        c * ((1 - (δ₁ + δ₂))⁻¹) ^ 2 * ∑ k, ω k * ‖y k‖ ^ 2 := by
  -- the weighted vector in the Euclidean space
  set D : (κ → 𝕜) → EuclideanSpace 𝕜 κ :=
    fun y ↦ WithLp.toLp 2 (diagonal (fun k ↦ ((√(ω k) : ℝ) : 𝕜)) *ᵥ y) with hD
  have hDadd (a b : κ → 𝕜) : D (a + b) = D a + D b := by
    simp only [hD, mulVec_add, WithLp.toLp_add]
  have hDn (y : κ → 𝕜) : ‖D y‖ ^ 2 = ∑ k, ω k * ‖y k‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine sum_congr rfl fun k _ ↦ ?_
    simp only [hD, PiLp.toLp_apply, mulVec_diagonal]
    rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (hω k).le]
  have hle {a b : κ → 𝕜} {δ : ℝ} (hδ0 : 0 ≤ δ)
      (h : ∑ k, ω k * ‖a k‖ ^ 2 ≤ δ ^ 2 * ∑ k, ω k * ‖b k‖ ^ 2) : ‖D a‖ ≤ δ * ‖D b‖ := by
    rw [← hDn a, ← hDn b, ← mul_pow] at h
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hδ0 (norm_nonneg _))
      two_ne_zero).1 h
  have hWn (y : κ → 𝕜) : ‖D (W *ᵥ y)‖ = ‖D y‖ := by
    have h := hWω y
    rw [← hDn, ← hDn] at h
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h
  have hWWv (z : κ → 𝕜) : W *ᵥ (Wᴴ *ᵥ z) = z := by rw [mulVec_mulVec, hWW, one_mulVec]
  have hWHn (z : κ → 𝕜) : ‖D (Wᴴ *ᵥ z)‖ = ‖D z‖ := by
    rw [← hWn (Wᴴ *ᵥ z), hWWv]
  -- the defect of `J Wᴴ` against the actual rows
  have hJ' : ∀ z : κ → 𝕜, ∑ k, ω k * ‖((Q * (J * Wᴴ)) *ᵥ z - z) k‖ ^ 2 ≤
      (δ₁ + δ₂) ^ 2 * ∑ k, ω k * ‖z k‖ ^ 2 := fun z ↦ by
    have e1 : (Q * (J * Wᴴ)) *ᵥ z = (Q * J) *ᵥ (Wᴴ *ᵥ z) := by
      rw [mulVec_mulVec, Matrix.mul_assoc]
    have e2 : W *ᵥ ((Qm * J) *ᵥ (Wᴴ *ᵥ z)) = (W * Qm * J) *ᵥ (Wᴴ *ᵥ z) := by
      rw [mulVec_mulVec, Matrix.mul_assoc]
    have hsplit : (Q * (J * Wᴴ)) *ᵥ z - z =
        ((Q - W * Qm) * J) *ᵥ (Wᴴ *ᵥ z) + W *ᵥ ((Qm * J) *ᵥ (Wᴴ *ᵥ z) - Wᴴ *ᵥ z) := by
      rw [e1, Matrix.sub_mul, sub_mulVec, mulVec_sub, e2, hWWv]
      abel
    have h1 : ‖D (((Q - W * Qm) * J) *ᵥ (Wᴴ *ᵥ z))‖ ≤ δ₂ * ‖D z‖ := by
      rw [← hWHn z]
      exact hle hδ₂ (hQ (Wᴴ *ᵥ z))
    have h2 : ‖D (W *ᵥ ((Qm * J) *ᵥ (Wᴴ *ᵥ z) - Wᴴ *ᵥ z))‖ ≤ δ₁ * ‖D z‖ := by
      rw [hWn, ← hWHn z]
      exact hle hδ₁ (hJ (Wᴴ *ᵥ z))
    have h3 : ‖D ((Q * (J * Wᴴ)) *ᵥ z - z)‖ ≤ (δ₁ + δ₂) * ‖D z‖ := by
      rw [hsplit, hDadd]
      calc _ ≤ ‖D (((Q - W * Qm) * J) *ᵥ (Wᴴ *ᵥ z))‖ +
            ‖D (W *ᵥ ((Qm * J) *ᵥ (Wᴴ *ᵥ z) - Wᴴ *ᵥ z))‖ := norm_add_le _ _
        _ ≤ δ₂ * ‖D z‖ + δ₁ * ‖D z‖ := add_le_add h1 h2
        _ = (δ₁ + δ₂) * ‖D z‖ := by ring
    rw [← hDn, ← hDn, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) h3 2
  -- the energy of `J Wᴴ`
  have hE' : ∀ z : κ → 𝕜, re (star ((J * Wᴴ) *ᵥ z) ⬝ᵥ (M *ᵥ ((J * Wᴴ) *ᵥ z))) ≤
      c * ∑ k, ω k * ‖z k‖ ^ 2 := fun z ↦ by
    rw [← mulVec_mulVec]
    refine (hE _).trans_eq ?_
    rw [← hDn, ← hDn, hWHn]
  obtain ⟨-, hQT, hT⟩ := isUnit_mul_and_re_star_dotProduct_mulVec_mul_inv_le hω
    (add_nonneg hδ₁ hδ₂) hδ hJ' hc hE'
  exact ⟨J * Wᴴ * (Q * (J * Wᴴ))⁻¹, hQT, hT⟩

omit [DecidableEq κ] in
/-- **The rows read on an approximate right inverse of nearby model rows are bounded**: under the
premises `hWω`, `hJ`, `hQ` of `exists_mul_eq_one_and_re_star_dotProduct_mulVec_le_of_model`
(`ω > 0`, `δ₁, δ₂ ≥ 0`), `∑ ω ‖(Q J z)_k‖² ≤ (1 + δ₁ + δ₂)² ∑ ω ‖z_k‖²` for every `z`:
`Q J z = (Q - W Qm) J z + W (Qm J z - z) + W z`, and the weighted `ℓ²` norm is a norm that `W`
preserves. -/
theorem sum_mul_norm_mul_mulVec_sq_le_of_model {Q Qm : Matrix κ ι 𝕜} {J : Matrix ι κ 𝕜}
    {W : Matrix κ κ 𝕜} {ω : κ → ℝ} (hω : ∀ k, 0 < ω k)
    (hWω : ∀ y : κ → 𝕜, ∑ k, ω k * ‖(W *ᵥ y) k‖ ^ 2 = ∑ k, ω k * ‖y k‖ ^ 2)
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (hJ : ∀ z : κ → 𝕜,
      ∑ k, ω k * ‖((Qm * J) *ᵥ z - z) k‖ ^ 2 ≤ δ₁ ^ 2 * ∑ k, ω k * ‖z k‖ ^ 2)
    (hQ : ∀ z : κ → 𝕜,
      ∑ k, ω k * ‖(((Q - W * Qm) * J) *ᵥ z) k‖ ^ 2 ≤ δ₂ ^ 2 * ∑ k, ω k * ‖z k‖ ^ 2)
    (z : κ → 𝕜) :
    ∑ k, ω k * ‖((Q * J) *ᵥ z) k‖ ^ 2 ≤ (1 + δ₁ + δ₂) ^ 2 * ∑ k, ω k * ‖z k‖ ^ 2 := by
  classical
  -- the weighted vector in the Euclidean space
  set D : (κ → 𝕜) → EuclideanSpace 𝕜 κ :=
    fun y ↦ WithLp.toLp 2 (diagonal (fun k ↦ ((√(ω k) : ℝ) : 𝕜)) *ᵥ y) with hD
  have hDadd (a b : κ → 𝕜) : D (a + b) = D a + D b := by
    simp only [hD, mulVec_add, WithLp.toLp_add]
  have hDn (y : κ → 𝕜) : ‖D y‖ ^ 2 = ∑ k, ω k * ‖y k‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine sum_congr rfl fun k _ ↦ ?_
    simp only [hD, PiLp.toLp_apply, mulVec_diagonal]
    rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (hω k).le]
  have hle {a b : κ → 𝕜} {δ : ℝ} (hδ0 : 0 ≤ δ)
      (h : ∑ k, ω k * ‖a k‖ ^ 2 ≤ δ ^ 2 * ∑ k, ω k * ‖b k‖ ^ 2) : ‖D a‖ ≤ δ * ‖D b‖ := by
    rw [← hDn a, ← hDn b, ← mul_pow] at h
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hδ0 (norm_nonneg _))
      two_ne_zero).1 h
  have hWn (y : κ → 𝕜) : ‖D (W *ᵥ y)‖ = ‖D y‖ := by
    have h := hWω y
    rw [← hDn, ← hDn] at h
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h
  have hsplit : (Q * J) *ᵥ z =
      ((Q - W * Qm) * J) *ᵥ z + (W *ᵥ ((Qm * J) *ᵥ z - z) + W *ᵥ z) := by
    rw [mulVec_sub, sub_add_cancel, mulVec_mulVec, Matrix.sub_mul, sub_mulVec, Matrix.mul_assoc,
      sub_add_cancel]
  have h1 : ‖D (((Q - W * Qm) * J) *ᵥ z)‖ ≤ δ₂ * ‖D z‖ := hle hδ₂ (hQ z)
  have h2 : ‖D (W *ᵥ ((Qm * J) *ᵥ z - z))‖ ≤ δ₁ * ‖D z‖ := by
    rw [hWn]
    exact hle hδ₁ (hJ z)
  have h3 : ‖D ((Q * J) *ᵥ z)‖ ≤ (1 + δ₁ + δ₂) * ‖D z‖ := by
    rw [hsplit, hDadd, hDadd]
    calc ‖D (((Q - W * Qm) * J) *ᵥ z) + (D (W *ᵥ ((Qm * J) *ᵥ z - z)) + D (W *ᵥ z))‖
        ≤ ‖D (((Q - W * Qm) * J) *ᵥ z)‖ +
          (‖D (W *ᵥ ((Qm * J) *ᵥ z - z))‖ + ‖D (W *ᵥ z)‖) :=
          (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
      _ ≤ δ₂ * ‖D z‖ + (δ₁ * ‖D z‖ + ‖D z‖) := add_le_add h1 (add_le_add h2 (hWn z).le)
      _ = (1 + δ₁ + δ₂) * ‖D z‖ := by ring
  rw [← hDn, ← hDn, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h3 2

/-- **One unitary per block of rows**: for unitaries `V_c` of `EuclideanSpace 𝕜 κ` indexed by the
blocks `c ∈ o` of the index `o × κ`, the block-diagonal matrix `W` whose block `c` is the matrix of
`V_c` (`Matrix.toEuclideanCLM`) has `W Wᴴ = 1`, acts on the block `c` of a vector as `V_c`, and
preserves every weighted norm `∑_q ω_{q.1} ‖y_q‖²` whose weight is constant on the blocks. -/
theorem exists_mul_conjTranspose_eq_one_and_toLp_mulVec_eq {o : Type*} [Fintype o]
    [DecidableEq o] (V : o → unitary (EuclideanSpace 𝕜 κ →L[𝕜] EuclideanSpace 𝕜 κ)) :
    ∃ W : Matrix (o × κ) (o × κ) 𝕜, W * Wᴴ = 1 ∧
      (∀ (y : o × κ → 𝕜) (c : o),
        (WithLp.toLp 2 fun i ↦ (W *ᵥ y) (c, i) : EuclideanSpace 𝕜 κ) =
          ((V c : unitary (EuclideanSpace 𝕜 κ →L[𝕜] EuclideanSpace 𝕜 κ)) :
            EuclideanSpace 𝕜 κ →L[𝕜] EuclideanSpace 𝕜 κ) (WithLp.toLp 2 fun i ↦ y (c, i))) ∧
      ∀ (ω : o → ℝ) (y : o × κ → 𝕜),
        ∑ q, ω q.1 * ‖(W *ᵥ y) q‖ ^ 2 = ∑ q, ω q.1 * ‖y q‖ ^ 2 := by
  obtain ⟨M, hM⟩ : ∃ M : o → Matrix κ κ 𝕜, ∀ c, M c =
      (toEuclideanCLM (n := κ) (𝕜 := 𝕜)).symm
        ((V c : unitary (EuclideanSpace 𝕜 κ →L[𝕜] EuclideanSpace 𝕜 κ)) :
          EuclideanSpace 𝕜 κ →L[𝕜] EuclideanSpace 𝕜 κ) := ⟨_, fun _ ↦ rfl⟩
  have hMM : ∀ c, M c * (M c)ᴴ = 1 := fun c ↦ by
    rw [hM, ← star_eq_conjTranspose, ← map_star, ← map_mul,
      Unitary.mul_star_self_of_mem (V c).2, map_one]
  have hMv : ∀ (c : o) (u : κ → 𝕜), (WithLp.toLp 2 (M c *ᵥ u) : EuclideanSpace 𝕜 κ) =
      ((V c : unitary (EuclideanSpace 𝕜 κ →L[𝕜] EuclideanSpace 𝕜 κ)) :
        EuclideanSpace 𝕜 κ →L[𝕜] EuclideanSpace 𝕜 κ) (WithLp.toLp 2 u) := fun c u ↦ by
    rw [← toEuclideanCLM_toLp, hM, StarAlgEquiv.apply_symm_apply]
  have hW : ∀ (y : o × κ → 𝕜) (c : o),
      (WithLp.toLp 2 fun i ↦ ((blockDiagonal M).submatrix (Equiv.prodComm o κ)
        (Equiv.prodComm o κ) *ᵥ y) (c, i) : EuclideanSpace 𝕜 κ) =
        ((V c : unitary (EuclideanSpace 𝕜 κ →L[𝕜] EuclideanSpace 𝕜 κ)) :
          EuclideanSpace 𝕜 κ →L[𝕜] EuclideanSpace 𝕜 κ) (WithLp.toLp 2 fun i ↦ y (c, i)) :=
    fun y c ↦ by
      rw [← hMv, submatrix_mulVec_equiv]
      congr 1
      funext i
      rw [Function.comp_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
        blockDiagonal_mulVec_apply]
      rfl
  refine ⟨(blockDiagonal M).submatrix (Equiv.prodComm o κ) (Equiv.prodComm o κ), ?_, hW, ?_⟩
  · have h1 : (fun c ↦ M c * (M c)ᴴ) = 1 := funext hMM
    rw [conjTranspose_submatrix, submatrix_mul_equiv, blockDiagonal_conjTranspose,
      ← blockDiagonal_mul, h1, blockDiagonal_one, submatrix_one_equiv]
  · intro ω y
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine sum_congr rfl fun c _ ↦ ?_
    dsimp only
    rw [← mul_sum, ← mul_sum]
    congr 1
    have hn : ∀ f : κ → 𝕜, ∑ i, ‖f i‖ ^ 2 = ‖(WithLp.toLp 2 f : EuclideanSpace 𝕜 κ)‖ ^ 2 :=
      fun f ↦ (EuclideanSpace.norm_sq_eq _).symm
    rw [hn (fun i ↦ ((blockDiagonal M).submatrix (Equiv.prodComm o κ) (Equiv.prodComm o κ) *ᵥ y)
      (c, i)), hn (fun i ↦ y (c, i)), hW y c, Unitary.norm_map]

end Matrix

/-- info:
'Matrix.exists_mul_eq_one_and_re_star_dotProduct_mulVec_le_of_model'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.exists_mul_eq_one_and_re_star_dotProduct_mulVec_le_of_model

/-- info:
'Matrix.sum_mul_norm_mul_mulVec_sq_le_of_model'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.sum_mul_norm_mul_mulVec_sq_le_of_model

/-- info:
'Matrix.exists_mul_conjTranspose_eq_one_and_toLp_mulVec_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.exists_mul_conjTranspose_eq_one_and_toLp_mulVec_eq
