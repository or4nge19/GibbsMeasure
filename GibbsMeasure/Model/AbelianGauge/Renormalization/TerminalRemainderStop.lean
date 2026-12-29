/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalCovariance

/-!
# The covariance and the stop arithmetic of the terminal remainder

The proof of prop:term-remainder (QED3.tex 31a47c5 l.14974–14999) at the print's stop conditions
eq:term-stop-conditions (l.14831–14843), in the order of the print:

* `AffineSignedPerm.norm_inv_coarseOperatorC_le_inv_add_inv_of_circle`: the real covariance
  formula of l.14979–14980, `‖D_k⁻¹‖ ≤ b⁻¹ + μ⁻¹` at a `U(1)` connection with unimodular block
  phases (accretivity of the fine operator with constant `μ`, and `D_k⁻¹ = b⁻¹ + Q R⁻¹ Q♯`);
  `AffineSignedPerm.sum_norm_inv_coarseOperatorC_apply_le_inv_add_inv_of_circle`: every row
  of `D_k⁻¹` sums to at most `|B × s| (b⁻¹ + μ⁻¹)` (`|B × s| = 4 ℓ_*³` at the chamber data).
  The carrier's perturbative bound `b⁻¹ + 2/μ` (`norm_inv_coarseOperatorC_le_of_circle`) is
  weaker by the factor two on `μ⁻¹`.
* `AbelianGauge.termStop_covariance_le`: the first stop condition gives
  `4 ℓ³ (b⁻¹ + μ⁻¹) ≤ e^{-ε/2} / (2 C₀² ℓ³) ≤ a₂ = C₀⁻¹ e^{-1/4+ε}` and `a₂ ≥ 1` (l.14981–14986).
* `AbelianGauge.termStop_interaction_le`: the coarse quadratic row of the lemma (l.14929–14931),
  the sum of the table into eq:term-terminal-interaction-bound (l.14931–14953), and the second
  and third stop conditions with `e^x - 1 ≤ 2x` into `ε₁ = ½ e^{1/4-9ε}` (l.14992–14995).
* `AbelianGauge.termStop_witness`: the first four stop conditions hold together at one datum.

## References

* QED3.tex 31a47c5: l.14815–14999 (§subsec:term-remainder).
-/

@[expose] public section

noncomputable section

open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace AffineSignedPerm

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ : ℝ) {B : Type*} [DecidableEq B] [Fintype B] (β : X → B)
  (η b μ : ℝ)

/-- **The real covariance formula** (QED3.tex 31a47c5, proof of prop:term-remainder
l.14979–14980: "the real covariance formula gives `‖K_0‖_op ≤ b_-⁻¹ + μ_*⁻¹`"): at a `U(1)` link
field `u` with block phases of unit modulus, equal blocks, Hermitian spins, `ρ ≥ 0`, nonnegative
balanced weights, `η, b, μ > 0` and an invertible fine block operator, the coarse operator is
invertible and `‖D_k(u, ψ)⁻¹‖ ≤ b⁻¹ + μ⁻¹`. The fine operator `R(u)` is accretive with constant
`μ` (`mul_sum_norm_sq_le_re_dotProduct_fineOperator_mulVec`), so `‖R(u)⁻¹‖ ≤ μ⁻¹`, and
`D_k⁻¹ = b⁻¹ + Q R⁻¹ Q♯` with `‖Q A Q♯‖ ≤ ‖A‖` at unimodular phases. -/
theorem norm_inv_coarseOperatorC_le_inv_add_inv_of_circle (hγ : ∀ ν, (γ ν).IsHermitian)
    (hρ : 0 ≤ ρ) (hw0 : ∀ i, 0 ≤ w i) (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0)
    (hη : 0 < η) (hb : 0 < b) (hμ : 0 < μ) {N : ℕ} (hN0 : N ≠ 0)
    (hN : ∀ e, #{x | β x = e} = N) (u : CubicalCell X (Fin (n + 1)) 1 → Circle) (ψ : X → ℂˣ)
    (hψ : ∀ x, ‖(ψ x : ℂ)‖ = 1)
    (hF : IsUnit (blockedOperatorC p γ w ρ β η b μ (fun l ↦ (u l : ℂ)) ψ).det) :
    IsUnit (coarseOperatorC p γ w ρ β η b μ (fun l ↦ (u l : ℂ)) ψ).det ∧
      ‖(coarseOperatorC p γ w ρ β η b μ (fun l ↦ (u l : ℂ)) ψ)⁻¹‖ ≤ b⁻¹ + μ⁻¹ := by
  have hψ' : ∀ x, ‖(((ψ x)⁻¹ : ℂˣ) : ℂ)‖ ≤ 1 := fun x ↦ by
    rw [Units.val_inv_eq_inv_val, norm_inv, hψ x, inv_one]
  have hK : ∀ v : (X × SignedPerm (Fin (n + 1))) × s → ℂ, ∑ a, ‖v a‖ ^ 2 ≤ μ⁻¹ ^ 2 *
      ∑ a, ‖(((η : ℂ)⁻¹ • ∑ i, bondDifferenceC p γ w ρ (fun l ↦ (u l : ℂ)) i +
        (μ : ℂ) • 1) *ᵥ v) a‖ ^ 2 := fun v ↦ by
    have h := sq_mul_sum_norm_sq_le_sum_norm_mulVec_sq hμ.le v
      (mul_sum_norm_sq_le_re_dotProduct_fineOperator_mulVec p γ w ρ η μ hγ hρ hw0 hwb hη u v)
    rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity), mul_comm]
    exact h
  obtain ⟨hRu, hRn⟩ := Matrix.isUnit_and_l2_opNorm_inv_le_of_sum_norm_sq_le
    (inv_nonneg.2 hμ.le) hK
  have hRd := (Matrix.isUnit_iff_isUnit_det _).1 hRu
  have hinv := ChamberDirac.inv_terminalCoarseMaps hb hRd hF
  have hD : IsUnit (coarseOperatorC p γ w ρ β η b μ (fun l ↦ (u l : ℂ)) ψ).det :=
    (Matrix.isUnit_iff_isUnit_det _).1
      ((ChamberDirac.isUnit_terminalCoarseMaps_iff hb.ne' hF).2 hRu)
  refine ⟨hD, ?_⟩
  rw [coarseOperatorC, hinv]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb]
    exact mul_le_of_le_one_right (inv_nonneg.2 hb.le) Matrix.l2_opNorm_one_le
  · refine (l2_opNorm_blockAverageUnits_mul_mul_blockLiftUnits_le
      (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
      (Nat.mul_ne_zero hN0 Fintype.card_ne_zero) (card_filter_chamber_eq β hN) zero_le_one
      zero_le_one (fun v ↦ (hψ v.1).le) (fun v ↦ hψ' v.1) _).trans ?_
    rw [one_mul, one_mul]
    exact hRn

/-- **The covariance rows of the real covariance formula** (QED3.tex 31a47c5, proof of
prop:term-remainder l.14979–14984: the rows of `K_0` are bounded through `4 ℓ_*³ ‖K_0‖_op`):
under the hypotheses of `norm_inv_coarseOperatorC_le_inv_add_inv_of_circle`, every row of
`D_k(u, ψ)⁻¹` sums to at most `|B × s| (b⁻¹ + μ⁻¹)`. -/
theorem sum_norm_inv_coarseOperatorC_apply_le_inv_add_inv_of_circle
    (hγ : ∀ ν, (γ ν).IsHermitian) (hρ : 0 ≤ ρ) (hw0 : ∀ i, 0 ≤ w i)
    (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0) (hη : 0 < η) (hb : 0 < b) (hμ : 0 < μ)
    {N : ℕ} (hN0 : N ≠ 0) (hN : ∀ e, #{x | β x = e} = N)
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle) (ψ : X → ℂˣ) (hψ : ∀ x, ‖(ψ x : ℂ)‖ = 1)
    (hF : IsUnit (blockedOperatorC p γ w ρ β η b μ (fun l ↦ (u l : ℂ)) ψ).det) (j : B × s) :
    ∑ k, ‖(coarseOperatorC p γ w ρ β η b μ (fun l ↦ (u l : ℂ)) ψ)⁻¹ j k‖ ≤
      Fintype.card (B × s) * (b⁻¹ + μ⁻¹) := by
  have h := (norm_inv_coarseOperatorC_le_inv_add_inv_of_circle p γ w ρ β η b μ hγ hρ hw0 hwb
    hη hb hμ hN0 hN u ψ hψ hF).2
  calc
    _ ≤ ∑ _k : B × s, (b⁻¹ + μ⁻¹) :=
      sum_le_sum fun k _ ↦ (norm_apply_le_l2_opNorm _ j k).trans h
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

end AffineSignedPerm

namespace AbelianGauge

/-- **The covariance part of the proof of prop:term-remainder at the first stop condition**
(QED3.tex 31a47c5 l.14981–14986, with the first line of eq:term-stop-conditions l.14832–14833
and `a_2 = C_0⁻¹ e_*^{-1/4+ε}`, l.14918): if `8 C₀² ℓ⁶ (b⁻¹ + μ⁻¹) ≤ e^{-ε/2}` with
`0 < e ≤ 1`, `ε ≤ 1/6`, `C₀ ≥ 1`, `ℓ ≥ 1`, `0 < b ≤ 1`, `μ > 0`, then
`4 ℓ³ (b⁻¹ + μ⁻¹) ≤ e^{-ε/2} / (2 C₀² ℓ³) ≤ a₂`, the left side is at least one, and so is `a₂`.
The print uses `e_* ≤ 1` and `ε ≤ 1/6` tacitly in the second inequality (`2 C₀ ℓ³ ≥ 2`). -/
theorem termStop_covariance_le {e ε C₀ ℓ b μ : ℝ} (he0 : 0 < e) (he1 : e ≤ 1)
    (hε : ε ≤ 1 / 6) (hC₀ : 1 ≤ C₀) (hℓ : 1 ≤ ℓ) (hb0 : 0 < b) (hb1 : b ≤ 1) (hμ : 0 < μ)
    (hs₁ : 8 * C₀ ^ 2 * ℓ ^ 6 * (b⁻¹ + μ⁻¹) ≤ e ^ (-ε / 2)) :
    4 * ℓ ^ 3 * (b⁻¹ + μ⁻¹) ≤ e ^ (-ε / 2) / (2 * C₀ ^ 2 * ℓ ^ 3) ∧
      e ^ (-ε / 2) / (2 * C₀ ^ 2 * ℓ ^ 3) ≤ C₀⁻¹ * e ^ (-(1 / 4) + ε) ∧
      1 ≤ 4 * ℓ ^ 3 * (b⁻¹ + μ⁻¹) ∧ 1 ≤ C₀⁻¹ * e ^ (-(1 / 4) + ε) := by
  have hC0 : 0 < C₀ := by linarith
  have hl3 : 1 ≤ ℓ ^ 3 := one_le_pow₀ hℓ
  have hden : 0 < 2 * C₀ ^ 2 * ℓ ^ 3 := by positivity
  have h1 : 4 * ℓ ^ 3 * (b⁻¹ + μ⁻¹) ≤ e ^ (-ε / 2) / (2 * C₀ ^ 2 * ℓ ^ 3) := by
    rw [le_div_iff₀ hden]
    calc 4 * ℓ ^ 3 * (b⁻¹ + μ⁻¹) * (2 * C₀ ^ 2 * ℓ ^ 3)
        = 8 * C₀ ^ 2 * ℓ ^ 6 * (b⁻¹ + μ⁻¹) := by ring
      _ ≤ _ := hs₁
  have h2 : e ^ (-ε / 2) / (2 * C₀ ^ 2 * ℓ ^ 3) ≤ C₀⁻¹ * e ^ (-(1 / 4) + ε) := by
    have hsplit : e ^ (-ε / 2) = e ^ (-(1 / 4) + ε) * e ^ (1 / 4 - 3 * ε / 2) := by
      rw [← Real.rpow_add he0]
      congr 1
      ring
    have hA : e ^ (1 / 4 - 3 * ε / 2) ≤ 1 := Real.rpow_le_one he0.le he1 (by linarith)
    have hP : 0 < e ^ (-(1 / 4) + ε) := Real.rpow_pos_of_pos he0 _
    have hCl : 1 ≤ 2 * C₀ * ℓ ^ 3 := by nlinarith
    rw [div_le_iff₀ hden]
    calc e ^ (-ε / 2) = e ^ (-(1 / 4) + ε) * e ^ (1 / 4 - 3 * ε / 2) := hsplit
      _ ≤ e ^ (-(1 / 4) + ε) * (2 * C₀ * ℓ ^ 3) :=
          mul_le_mul_of_nonneg_left (hA.trans hCl) hP.le
      _ = e ^ (-(1 / 4) + ε) * (2 * C₀ * ℓ ^ 3) * (C₀⁻¹ * C₀) := by
          rw [inv_mul_cancel₀ hC0.ne', mul_one]
      _ = C₀⁻¹ * e ^ (-(1 / 4) + ε) * (2 * C₀ ^ 2 * ℓ ^ 3) := by ring
  have h3 : 1 ≤ 4 * ℓ ^ 3 * (b⁻¹ + μ⁻¹) := by
    have hbi : 1 ≤ b⁻¹ := (one_le_inv₀ hb0).2 hb1
    have hmi : 0 < μ⁻¹ := inv_pos.2 hμ
    nlinarith
  exact ⟨h1, h2, h3, h3.trans (h1.trans h2)⟩

/-- **The interaction part of the proof of prop:term-remainder** (QED3.tex 31a47c5, the proof of
lem:terminal-common-perturbation l.14929–14953 and of prop:term-remainder l.14992–14995): with
`a_2 = C₀⁻¹ e^{-1/4+ε}`, `0 < e ≤ 1`, `ε ≥ 0`, `C₀ ≥ 1`, `0 ≤ C_K ≤ C₀²`, `0 ≤ c_κ ≤ K_pol`,
`c_fl ≥ 0`, `ℓ ≥ 0` and the second and third stop conditions (l.14834–14836):
* "four spin components and `a₂²`" turn the block-entry sum `C_K e^{1-ε} ℓ³/2` into the coarse
  quadratic row `2 C_K C₀⁻² e^{1/2+ε} ℓ³`;
* the three rows of the table sum to at most `(2C₀ + c_κ + 4) e^{1/4-8ε} ℓ³` and at most
  `(2C_K + K_pol + 4) e^{1/4-7ε} ℓ³` (eq:term-terminal-interaction-bound);
* `(2C₀ + c_κ + 4) e^{1/4-8ε} ℓ³ ≤ e^{1/4-9ε}/4 ≤ 1/32`, and every `y` between zero and that bound
  has `e^y - 1 ≤ ½ e^{1/4-9ε} = ε₁` (eq:term-remainder-errors). -/
theorem termStop_interaction_le {e ε C₀ ℓ CK Kpol cκ cfl : ℝ} (he0 : 0 < e) (he1 : e ≤ 1)
    (hε0 : 0 ≤ ε) (hC₀ : 1 ≤ C₀) (hℓ : 0 ≤ ℓ) (hCK0 : 0 ≤ CK) (hCK : CK ≤ C₀ ^ 2)
    (hcκ0 : 0 ≤ cκ) (hcκ : cκ ≤ Kpol) (hcfl : 0 ≤ cfl)
    (hs₂ : 4 * (2 * C₀ + cκ + 5 * cfl + 6) * ℓ ^ 3 ≤ e ^ (-ε))
    (hs₃ : e ^ (1 / 4 - 9 * ε) ≤ 1 / 8) :
    4 * (C₀⁻¹ * e ^ (-(1 / 4) + ε)) ^ 2 * (CK * e ^ (1 - ε) * ℓ ^ 3 / 2) =
        2 * CK * (C₀ ^ 2)⁻¹ * e ^ (1 / 2 + ε) * ℓ ^ 3 ∧
      2 * CK * (C₀ ^ 2)⁻¹ * e ^ (1 / 2 + ε) * ℓ ^ 3 + 4 * e ^ (1 / 4 - 6 * ε) * ℓ ^ 3 +
          cκ * e ^ (1 / 4 - 7 * ε) * ℓ ^ 3 ≤ (2 * C₀ + cκ + 4) * e ^ (1 / 4 - 8 * ε) * ℓ ^ 3 ∧
      2 * CK * (C₀ ^ 2)⁻¹ * e ^ (1 / 2 + ε) * ℓ ^ 3 + 4 * e ^ (1 / 4 - 6 * ε) * ℓ ^ 3 +
          cκ * e ^ (1 / 4 - 7 * ε) * ℓ ^ 3 ≤ (2 * CK + Kpol + 4) * e ^ (1 / 4 - 7 * ε) * ℓ ^ 3 ∧
      (2 * C₀ + cκ + 4) * e ^ (1 / 4 - 8 * ε) * ℓ ^ 3 ≤ e ^ (1 / 4 - 9 * ε) / 4 ∧
      e ^ (1 / 4 - 9 * ε) / 4 ≤ 1 / 32 ∧
      ∀ y : ℝ, 0 ≤ y → y ≤ (2 * C₀ + cκ + 4) * e ^ (1 / 4 - 8 * ε) * ℓ ^ 3 →
        Real.exp y - 1 ≤ 1 / 2 * e ^ (1 / 4 - 9 * ε) := by
  have hC0 : 0 < C₀ := by linarith
  have hl3 : 0 ≤ ℓ ^ 3 := pow_nonneg hℓ 3
  have hmono : ∀ a c : ℝ, c ≤ a → e ^ a ≤ e ^ c := fun a c h ↦
    Real.rpow_le_rpow_of_exponent_ge he0 he1 h
  have hpos : ∀ a : ℝ, 0 < e ^ a := fun a ↦ Real.rpow_pos_of_pos he0 a
  have hq : 0 ≤ CK * (C₀ ^ 2)⁻¹ := mul_nonneg hCK0 (inv_nonneg.2 (by positivity))
  have hq1 : CK * (C₀ ^ 2)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    exact hCK
  have hinv1 : (C₀ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hC₀)
  have h0 : 4 * (C₀⁻¹ * e ^ (-(1 / 4) + ε)) ^ 2 * (CK * e ^ (1 - ε) * ℓ ^ 3 / 2) =
      2 * CK * (C₀ ^ 2)⁻¹ * e ^ (1 / 2 + ε) * ℓ ^ 3 := by
    have he : (e ^ (-(1 / 4) + ε)) ^ 2 * e ^ (1 - ε) = e ^ (1 / 2 + ε) := by
      rw [sq, ← Real.rpow_add he0, ← Real.rpow_add he0]
      congr 1
      ring
    calc 4 * (C₀⁻¹ * e ^ (-(1 / 4) + ε)) ^ 2 * (CK * e ^ (1 - ε) * ℓ ^ 3 / 2)
        = 2 * CK * (C₀ ^ 2)⁻¹ * ((e ^ (-(1 / 4) + ε)) ^ 2 * e ^ (1 - ε)) * ℓ ^ 3 := by ring
      _ = _ := by rw [he]
  have hA := hmono (1 / 2 + ε) (1 / 4 - 8 * ε) (by linarith)
  have hB := hmono (1 / 4 - 6 * ε) (1 / 4 - 8 * ε) (by linarith)
  have hC := hmono (1 / 4 - 7 * ε) (1 / 4 - 8 * ε) (by linarith)
  have hA' := hmono (1 / 2 + ε) (1 / 4 - 7 * ε) (by linarith)
  have hB' := hmono (1 / 4 - 6 * ε) (1 / 4 - 7 * ε) (by linarith)
  have h1 : 2 * CK * (C₀ ^ 2)⁻¹ * e ^ (1 / 2 + ε) * ℓ ^ 3 + 4 * e ^ (1 / 4 - 6 * ε) * ℓ ^ 3 +
      cκ * e ^ (1 / 4 - 7 * ε) * ℓ ^ 3 ≤ (2 * C₀ + cκ + 4) * e ^ (1 / 4 - 8 * ε) * ℓ ^ 3 := by
    have t1 : CK * (C₀ ^ 2)⁻¹ * e ^ (1 / 2 + ε) ≤ C₀ * e ^ (1 / 4 - 8 * ε) := by
      calc CK * (C₀ ^ 2)⁻¹ * e ^ (1 / 2 + ε) ≤ 1 * e ^ (1 / 4 - 8 * ε) :=
            mul_le_mul hq1 hA (hpos _).le zero_le_one
        _ ≤ C₀ * e ^ (1 / 4 - 8 * ε) := mul_le_mul_of_nonneg_right hC₀ (hpos _).le
    have t3 : cκ * e ^ (1 / 4 - 7 * ε) ≤ cκ * e ^ (1 / 4 - 8 * ε) :=
      mul_le_mul_of_nonneg_left hC hcκ0
    have key : 2 * (CK * (C₀ ^ 2)⁻¹ * e ^ (1 / 2 + ε)) + 4 * e ^ (1 / 4 - 6 * ε) +
        cκ * e ^ (1 / 4 - 7 * ε) ≤ (2 * C₀ + cκ + 4) * e ^ (1 / 4 - 8 * ε) := by
      linarith
    calc _ = (2 * (CK * (C₀ ^ 2)⁻¹ * e ^ (1 / 2 + ε)) + 4 * e ^ (1 / 4 - 6 * ε) +
          cκ * e ^ (1 / 4 - 7 * ε)) * ℓ ^ 3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right key hl3
  have h2 : 2 * CK * (C₀ ^ 2)⁻¹ * e ^ (1 / 2 + ε) * ℓ ^ 3 + 4 * e ^ (1 / 4 - 6 * ε) * ℓ ^ 3 +
      cκ * e ^ (1 / 4 - 7 * ε) * ℓ ^ 3 ≤ (2 * CK + Kpol + 4) * e ^ (1 / 4 - 7 * ε) * ℓ ^ 3 := by
    have t1 : CK * (C₀ ^ 2)⁻¹ * e ^ (1 / 2 + ε) ≤ CK * e ^ (1 / 4 - 7 * ε) := by
      calc CK * (C₀ ^ 2)⁻¹ * e ^ (1 / 2 + ε) ≤ CK * 1 * e ^ (1 / 4 - 7 * ε) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hinv1 hCK0) hA' (hpos _).le (by linarith)
        _ = CK * e ^ (1 / 4 - 7 * ε) := by ring
    have t3 : cκ * e ^ (1 / 4 - 7 * ε) ≤ Kpol * e ^ (1 / 4 - 7 * ε) :=
      mul_le_mul_of_nonneg_right hcκ (hpos _).le
    have key : 2 * (CK * (C₀ ^ 2)⁻¹ * e ^ (1 / 2 + ε)) + 4 * e ^ (1 / 4 - 6 * ε) +
        cκ * e ^ (1 / 4 - 7 * ε) ≤ (2 * CK + Kpol + 4) * e ^ (1 / 4 - 7 * ε) := by
      linarith
    calc _ = (2 * (CK * (C₀ ^ 2)⁻¹ * e ^ (1 / 2 + ε)) + 4 * e ^ (1 / 4 - 6 * ε) +
          cκ * e ^ (1 / 4 - 7 * ε)) * ℓ ^ 3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right key hl3
  have h3 : (2 * C₀ + cκ + 4) * e ^ (1 / 4 - 8 * ε) * ℓ ^ 3 ≤ e ^ (1 / 4 - 9 * ε) / 4 := by
    have hsum : (2 * C₀ + cκ + 4) * ℓ ^ 3 ≤ e ^ (-ε) / 4 := by nlinarith
    have hsplit : e ^ (1 / 4 - 9 * ε) = e ^ (1 / 4 - 8 * ε) * e ^ (-ε) := by
      rw [← Real.rpow_add he0]
      congr 1
      ring
    calc (2 * C₀ + cκ + 4) * e ^ (1 / 4 - 8 * ε) * ℓ ^ 3
        = e ^ (1 / 4 - 8 * ε) * ((2 * C₀ + cκ + 4) * ℓ ^ 3) := by ring
      _ ≤ e ^ (1 / 4 - 8 * ε) * (e ^ (-ε) / 4) :=
          mul_le_mul_of_nonneg_left hsum (hpos _).le
      _ = e ^ (1 / 4 - 9 * ε) / 4 := by rw [hsplit]; ring
  have h4 : e ^ (1 / 4 - 9 * ε) / 4 ≤ 1 / 32 := by linarith
  refine ⟨h0, h1, h2, h3, h4, fun y hy0 hy ↦ ?_⟩
  have hy1 : y ≤ 1 := by linarith
  have hexp := Real.exp_sub_one_le_two_mul hy0 hy1
  linarith

/-- **The first four stop conditions hold together** (a WITNESS of the hypotheses of
`termStop_covariance_le` and `termStop_interaction_le`, eq:term-stop-conditions l.14831–14836, at
`ℓ = C₀ = b = μ = 1`, `c_κ = c_fl = 0`, `ε = 1/200`, `p = 1` and the charge `e = 2^{-1600}`). It
does NOT show them at the stop of the trajectory on the reference tori: that is the substitution
of the scale estimates of l.14844–14850 into prop:ordered-constants. -/
theorem termStop_witness :
    ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧
      8 * (1 : ℝ) ^ 2 * (1 : ℝ) ^ 6 * ((1 : ℝ)⁻¹ + (1 : ℝ)⁻¹) ≤ e ^ (-(1 / 200 : ℝ) / 2) ∧
      4 * (2 * (1 : ℝ) + 0 + 5 * 0 + 6) * (1 : ℝ) ^ 3 ≤ e ^ (-(1 / 200 : ℝ)) ∧
      e ^ (1 / 4 - 9 * (1 / 200 : ℝ)) ≤ 1 / 8 ∧
      4 * (1 : ℝ) * (1 : ℝ) ^ 2 * 1 < e ^ (-(1 / 200 : ℝ)) := by
  have h2 : (0 : ℝ) < 2 := two_pos
  have key : ∀ x : ℝ, ((2 : ℝ) ^ (-(1600 : ℝ))) ^ x = (2 : ℝ) ^ (-1600 * x) := fun x ↦ by
    rw [← Real.rpow_mul h2.le]
  have hA : ((2 : ℝ) ^ (-(1600 : ℝ))) ^ (-(1 / 200 : ℝ) / 2) = 16 := by
    rw [key, show (-1600 : ℝ) * (-(1 / 200) / 2) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hB : ((2 : ℝ) ^ (-(1600 : ℝ))) ^ (-(1 / 200 : ℝ)) = 256 := by
    rw [key, show (-1600 : ℝ) * (-(1 / 200)) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hC : ((2 : ℝ) ^ (-(1600 : ℝ))) ^ (1 / 4 - 9 * (1 / 200 : ℝ)) = ((2 : ℝ) ^ 328)⁻¹ := by
    rw [key, show (-1600 : ℝ) * (1 / 4 - 9 * (1 / 200)) = ((-328 : ℤ) : ℝ) by norm_num,
      Real.rpow_intCast, _root_.zpow_neg]
    norm_num
  refine ⟨(2 : ℝ) ^ (-(1600 : ℝ)), Real.rpow_pos_of_pos h2 _,
    Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by norm_num), ?_, ?_, ?_, ?_⟩
  · rw [hA]
    norm_num
  · rw [hB]
    norm_num
  · rw [hC]
    calc ((2 : ℝ) ^ 328)⁻¹ ≤ ((2 : ℝ) ^ 3)⁻¹ :=
          inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two (by norm_num))
      _ = 1 / 8 := by norm_num
  · rw [hB]
    norm_num

end AbelianGauge
