/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.FreeContactBound
public import Mathlib.Algebra.Order.Chebyshev

/-!
# The Fourier majorants of the bond charges through the probe connection

The Fourier majorants `fⱼ(k) = ∑_g |N^{-3} ∑_x \bar e_k(x) q(x, g)ʲ|` of the bond charges
(`chargeFourier`, [PR1] §3.2 `Fⱼ`) of a real probe connection `B` on the torus `(ℤ/N)³` are
controlled by `B` alone: each external bond `(x, g)` carries `q = ±iB` of the photon link
`(x + δ_g, μ_g)` (`exists_bondChargeC_eq`), so with `|SP|` the number of chamber labels

* `chargeFourier_le`: `fⱼ(k) ≤ |SP| N^{-3} ∑_{x,μ} |B(x, μ)|ʲ` (the sup bound);
* `sum_chargeFourier_mul_neg_le`: `∑_k fⱼ(k) fⱼ(-k) ≤ |SP|² N^{-3} ∑_{x,μ} |B(x, μ)|^{2j}`
  (Parseval, `ZMod.sum_norm_sq_fourierCoeff`);
* `sum_chargeFourier_one_le`: `∑_k f₁(k) ≤ |SP| ∑_μ ∑_k |N^{-3} ∑_x \bar e_k(x) B(x, μ)|` (the shift
  `δ_g` is a phase, `ZMod.sum_star_torusChar_mul_add`).

## References

* [PR1] *Positive probes and free response* (`QED3/Submanuscripts/Positive probes and free
  response (PR1)/PRM1.tex`), §3.2, eq:response-probe-fourier-norms.
-/

@[expose] public section

noncomputable section

open Finset Complex

namespace AffineSignedPerm

variable {N : ℕ} [NeZero N] (pM : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N))
  (B : CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℝ)

omit [NeZero N] in
/-- The charge of the external bond at `(x, g)` is `σ B(x + δ, μ)` for a unit `σ = ±i`, a shift `δ`
and the direction `μ` of the photon link under the bond, all independent of `x`. -/
theorem exists_bondChargeC_eq (g : SignedPerm (Fin 3)) :
    ∃ (δ : Fin 3 → ZMod N) (μ : Fin 3) (σ : ℂ), ‖σ‖ = 1 ∧ ∀ x,
      bondChargeC pM (fun b ↦ (B b : ℂ) * I) (x, g) (Fin.last 3) =
        σ * B (CubicalCell.linkEquiv (x + δ, μ)) := by
  by_cases hs : g.left (g.right 0) = 1
  · refine ⟨0, g.right 0, I, by simp, fun x ↦ ?_⟩
    simp only [bondChargeC, ite_true, hs, add_zero]
    ring
  · refine ⟨-pM (Pi.single (g.right 0) 1), g.right 0, -I, by simp, fun x ↦ ?_⟩
    simp only [bondChargeC, ite_true, hs, ite_false, ← sub_eq_add_neg]
    ring

/-- `∑_x |q(x, g)|ʲ ≤ ∑_{x,μ} |B(x, μ)|ʲ`. -/
theorem sum_norm_bondChargeC_pow_le (g : SignedPerm (Fin 3)) (j : ℕ) :
    ∑ x, ‖bondChargeC pM (fun b ↦ (B b : ℂ) * I) (x, g) (Fin.last 3)‖ ^ j ≤
      ∑ x, ∑ μ, |B (CubicalCell.linkEquiv (x, μ))| ^ j := by
  obtain ⟨δ, μ, σ, hσ, h⟩ := exists_bondChargeC_eq pM B g
  calc ∑ x, ‖bondChargeC pM (fun b ↦ (B b : ℂ) * I) (x, g) (Fin.last 3)‖ ^ j
      = ∑ x, |B (CubicalCell.linkEquiv (x + δ, μ))| ^ j := sum_congr rfl fun x _ ↦ by
        rw [h, norm_mul, hσ, one_mul, norm_real, Real.norm_eq_abs]
    _ = ∑ x, |B (CubicalCell.linkEquiv (x, μ))| ^ j :=
        Equiv.sum_comp (Equiv.addRight δ) fun x ↦ |B (CubicalCell.linkEquiv (x, μ))| ^ j
    _ ≤ ∑ x, ∑ μ, |B (CubicalCell.linkEquiv (x, μ))| ^ j :=
        sum_le_sum fun x _ ↦ single_le_sum (f := fun μ ↦ |B (CubicalCell.linkEquiv (x, μ))| ^ j)
          (fun _ _ ↦ by positivity) (mem_univ μ)

/-- **The sup bound of the charge Fourier majorants**: `fⱼ(k) ≤ |SP| N^{-3} ∑_{x,μ} |B(x, μ)|ʲ`. -/
theorem chargeFourier_le (j : ℕ) (k : Fin 3 → ZMod N) :
    chargeFourier pM B j k ≤ Fintype.card (SignedPerm (Fin 3)) *
      (((N : ℝ) ^ 3)⁻¹ * ∑ x, ∑ μ, |B (CubicalCell.linkEquiv (x, μ))| ^ j) := by
  have hg : ∀ g : SignedPerm (Fin 3), ‖((N : ℂ) ^ 3)⁻¹ * ∑ x, star (ZMod.torusChar N k x) *
      bondChargeC pM (fun b ↦ (B b : ℂ) * I) (x, g) (Fin.last 3) ^ j‖ ≤
        ((N : ℝ) ^ 3)⁻¹ * ∑ x, ∑ μ, |B (CubicalCell.linkEquiv (x, μ))| ^ j := fun g ↦ by
    rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (by positivity)
    refine le_trans (le_of_eq ?_) (sum_norm_bondChargeC_pow_le pM B g j)
    refine sum_congr rfl fun x _ ↦ ?_
    rw [norm_mul, norm_star, ZMod.norm_torusChar, one_mul, norm_pow]
  calc chargeFourier pM B j k ≤ ∑ _g : SignedPerm (Fin 3),
        ((N : ℝ) ^ 3)⁻¹ * ∑ x, ∑ μ, |B (CubicalCell.linkEquiv (x, μ))| ^ j :=
        sum_le_sum fun g _ ↦ hg g
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

/-- **The charge Fourier majorants in `ℓ²`** (Parseval):
`∑_k fⱼ(k) fⱼ(-k) ≤ |SP|² N^{-3} ∑_{x,μ} |B(x, μ)|^{2j}`. -/
theorem sum_chargeFourier_mul_neg_le (j : ℕ) :
    ∑ k, chargeFourier pM B j k * chargeFourier pM B j (-k) ≤
      Fintype.card (SignedPerm (Fin 3)) ^ 2 *
        (((N : ℝ) ^ 3)⁻¹ * ∑ x, ∑ μ, |B (CubicalCell.linkEquiv (x, μ))| ^ (2 * j)) := by
  set f := chargeFourier pM B j
  set c : SignedPerm (Fin 3) → (Fin 3 → ZMod N) → ℝ := fun g k ↦
    ‖((N : ℂ) ^ 3)⁻¹ * ∑ x, star (ZMod.torusChar N k x) *
      bondChargeC pM (fun b ↦ (B b : ℂ) * I) (x, g) (Fin.last 3) ^ j‖
  have hfc : ∀ k, f k = ∑ g, c g k := fun k ↦ rfl
  have hN : (0 : ℝ) < (N : ℝ) ^ 3 := by
    have : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    positivity
  -- `∑ f(k) f(-k) ≤ ∑ f(k)²`
  have h1 : ∑ k, f k * f (-k) ≤ ∑ k, f k ^ 2 := by
    have hneg : ∑ k, f (-k) ^ 2 = ∑ k, f k ^ 2 := Equiv.sum_comp (Equiv.neg _) fun k ↦ f k ^ 2
    have : ∑ k, f k * f (-k) ≤ ∑ k, (f k ^ 2 + f (-k) ^ 2) / 2 :=
      sum_le_sum fun k _ ↦ by nlinarith [sq_nonneg (f k - f (-k))]
    rw [← sum_div, sum_add_distrib, hneg] at this
    linarith
  -- Cauchy–Schwarz over the labels and Parseval
  have h2 : ∀ k, f k ^ 2 ≤ Fintype.card (SignedPerm (Fin 3)) * ∑ g, c g k ^ 2 := fun k ↦ by
    rw [hfc]
    exact sq_sum_le_card_mul_sum_sq
  have h3 : ∀ g, ∑ k, c g k ^ 2 = ((N : ℝ) ^ 3)⁻¹ *
      ∑ x, ‖bondChargeC pM (fun b ↦ (B b : ℂ) * I) (x, g) (Fin.last 3)‖ ^ (2 * j) := fun g ↦ by
    have hP := ZMod.sum_norm_sq_fourierCoeff (fun x ↦
      bondChargeC pM (fun b ↦ (B b : ℂ) * I) (x, g) (Fin.last 3) ^ j)
    rw [Fintype.card_fin] at hP
    have hck : ∀ k, c g k ^ 2 = (((N : ℝ) ^ 3)⁻¹) ^ 2 * ‖∑ x, star (ZMod.torusChar N k x) *
        bondChargeC pM (fun b ↦ (B b : ℂ) * I) (x, g) (Fin.last 3) ^ j‖ ^ 2 := fun k ↦ by
      simp only [c, norm_mul, norm_inv, norm_pow, Complex.norm_natCast, mul_pow]
    simp only [hck]
    rw [← mul_sum, hP]
    have hx : ∀ x, ‖bondChargeC pM (fun b ↦ (B b : ℂ) * I) (x, g) (Fin.last 3) ^ j‖ ^ 2 =
        ‖bondChargeC pM (fun b ↦ (B b : ℂ) * I) (x, g) (Fin.last 3)‖ ^ (2 * j) := fun x ↦ by
      rw [norm_pow, ← pow_mul, mul_comm]
    simp only [hx]
    rw [sq, mul_assoc, inv_mul_cancel_left₀ hN.ne']
  calc ∑ k, f k * f (-k) ≤ ∑ k, f k ^ 2 := h1
    _ ≤ ∑ k, Fintype.card (SignedPerm (Fin 3)) * ∑ g, c g k ^ 2 := sum_le_sum fun k _ ↦ h2 k
    _ = Fintype.card (SignedPerm (Fin 3)) * ∑ g, ((N : ℝ) ^ 3)⁻¹ *
          ∑ x, ‖bondChargeC pM (fun b ↦ (B b : ℂ) * I) (x, g) (Fin.last 3)‖ ^ (2 * j) := by
        rw [← mul_sum, sum_comm]
        simp only [h3]
    _ ≤ Fintype.card (SignedPerm (Fin 3)) * ∑ _g : SignedPerm (Fin 3), ((N : ℝ) ^ 3)⁻¹ *
          ∑ x, ∑ μ, |B (CubicalCell.linkEquiv (x, μ))| ^ (2 * j) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun g _ ↦ mul_le_mul_of_nonneg_left
          (sum_norm_bondChargeC_pow_le pM B g (2 * j)) (by positivity)) (by positivity)
    _ = _ := by
        rw [sum_const, card_univ, nsmul_eq_mul]
        ring

/-- **The `ℓ¹` norm of the first charge majorant**:
`∑_k f₁(k) ≤ |SP| ∑_μ ∑_k |N^{-3} ∑_x \bar e_k(x) B(x, μ)|`. -/
theorem sum_chargeFourier_one_le :
    ∑ k, chargeFourier pM B 1 k ≤ Fintype.card (SignedPerm (Fin 3)) *
      ∑ μ, ∑ k, ‖((N : ℂ) ^ 3)⁻¹ *
        ∑ x, star (ZMod.torusChar N k x) * B (CubicalCell.linkEquiv (x, μ))‖ := by
  have hg : ∀ g : SignedPerm (Fin 3), ∑ k, ‖((N : ℂ) ^ 3)⁻¹ * ∑ x, star (ZMod.torusChar N k x) *
      bondChargeC pM (fun b ↦ (B b : ℂ) * I) (x, g) (Fin.last 3) ^ 1‖ ≤
        ∑ μ, ∑ k, ‖((N : ℂ) ^ 3)⁻¹ *
          ∑ x, star (ZMod.torusChar N k x) * B (CubicalCell.linkEquiv (x, μ))‖ := fun g ↦ by
    obtain ⟨δ, μ, σ, hσ, h⟩ := exists_bondChargeC_eq pM B g
    refine le_trans (le_of_eq ?_) (single_le_sum (f := fun μ ↦ ∑ k, ‖((N : ℂ) ^ 3)⁻¹ *
      ∑ x, star (ZMod.torusChar N k x) * B (CubicalCell.linkEquiv (x, μ))‖)
      (fun _ _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _) (mem_univ μ))
    refine sum_congr rfl fun k _ ↦ ?_
    have hs := ZMod.sum_star_torusChar_mul_add k
      (fun x ↦ (B (CubicalCell.linkEquiv (x, μ)) : ℂ)) δ
    simp only [pow_one, h]
    have e : ∑ x, star (ZMod.torusChar N k x) * (σ * B (CubicalCell.linkEquiv (x + δ, μ))) =
        σ * ∑ x, star (ZMod.torusChar N k x) * B (CubicalCell.linkEquiv (x + δ, μ)) := by
      rw [mul_sum]
      exact sum_congr rfl fun x _ ↦ by ring
    rw [e, hs, norm_mul, norm_mul, norm_mul, hσ, ZMod.norm_torusChar, one_mul, one_mul,
      norm_mul]
  calc ∑ k, chargeFourier pM B 1 k
      = ∑ g : SignedPerm (Fin 3), ∑ k, ‖((N : ℂ) ^ 3)⁻¹ * ∑ x, star (ZMod.torusChar N k x) *
          bondChargeC pM (fun b ↦ (B b : ℂ) * I) (x, g) (Fin.last 3) ^ 1‖ := by
        simp only [chargeFourier]
        exact sum_comm
    _ ≤ ∑ _g : SignedPerm (Fin 3), ∑ μ, ∑ k, ‖((N : ℂ) ^ 3)⁻¹ *
          ∑ x, star (ZMod.torusChar N k x) * B (CubicalCell.linkEquiv (x, μ))‖ :=
        sum_le_sum fun g _ ↦ hg g
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

end AffineSignedPerm
