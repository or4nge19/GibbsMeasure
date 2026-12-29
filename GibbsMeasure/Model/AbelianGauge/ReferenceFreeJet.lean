/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.ReferenceCellResponse
public import GibbsMeasure.Model.AbelianGauge.TerminalLogarithm

/-!
# The free-jet bounds of the reference coefficients

[QED3] eq:transfer-free-input, first two displays (QED3.tex 31a47c5 L19835–19846): "On the
reference torus take `c_j = N_0^{(j)}(0)` from eq:response-coefficient-relations for the same
placed probe. The free-jet estimate eq:interacting-free-jet and `r = e_*^{3ε}/(4C_b)` give
`|c_2| ≤ C_b² e_*^{-6ε}` and `|c_4| ≤ 16 C_b⁴ e_*^{-12ε}`. Since `a_* ≥ h/L²` and `h ≥ 1`, one has
`e_* ≥ e/L`. Put `J = C_b² L^{6ε}`. Thus `|c_2| ≤ J e^{-6ε}`, `|c_4| ≤ 16 J² e^{-12ε}`."

eq:interacting-free-jet (L18413–18421) is Cauchy's estimate applied to `|N_0(t) - 1| ≤ 2B_0` on
`|t| = t_x = 4r` (`TerminalLog.freeJet_bounds`); the bound `|N_0 - 1| ≤ 2B_0 ≤ 1/2` comes from
`N_0 = exp ℓ_0`, `|ℓ_0| ≤ B_0 ≤ 1/4` on `|t| ≤ t_x` (eq:interacting-free-log-bound,
`prop:interacting-one-cell` L18186–18216, with `B_0 ≤ 1/4` from
eq:interacting-one-cell-conditions, and `t_x = e_*^{3ε}/C_b` eq:interacting-mark-radii
L17919–17925).

* `abs_referenceFreeCoeff_le_of_freeLog`: a **reduction of the first two displays of
  eq:transfer-free-input at the reference coefficients `referenceFreeCoeff` to
  eq:interacting-free-log-bound**. The free logarithm bound on the circle `|t| = t_x` at the
  reference objects is a hypothesis here; it is `prop:interacting-one-cell` at the reference torus,
  owed (Divergences QED3-RG-LEAF). NOT the source statement.
-/

@[expose] public section

noncomputable section

open Matrix CubicalCochain

namespace AbelianGauge

/-- **Reduction of [QED3] eq:transfer-free-input (first two displays) to
eq:interacting-free-log-bound** (QED3.tex 31a47c5 L19835–19846, L18413–18421): at the reference
coefficients `c_j = referenceFreeCoeff … j` (the derivatives at `0` of the free ratio `N_0` on
`(ℤ/n)³` with the connection `t √η â_0` of the placed probe), for `C_b > 0`, `0 < e`, `0 < L`,
`ε ≥ 0` and `e_* ≥ e/L`: if on the circle `|t| = t_x = e_*^{3ε}/C_b` every value `N_0(t)` is
`exp ℓ` with `|ℓ| ≤ B_0 ≤ 1/4` (the owed `prop:interacting-one-cell`), then
`|c_2| ≤ C_b² e_*^{-6ε}`, `|c_4| ≤ 16 C_b⁴ e_*^{-12ε}`, and with `J = C_b² L^{6ε}`,
`|c_2| ≤ J e^{-6ε}`, `|c_4| ≤ 16 J² e^{-12ε}`. NOT the source statement (the free-log bound is a
hypothesis; Divergences QED3-RG-LEAF). -/
theorem abs_referenceFreeCoeff_le_of_freeLog {n p : ℕ} [NeZero n] {w : Fin 4 → ℝ}
    {ρ mbar η : ℝ} (hρ : 0 ≤ ρ) (hw : ∀ i, 0 ≤ w i) (hm : 0 < mbar * η) (v : ProbeSpace)
    (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) {Cb eStar e ε L B₀ : ℝ} (hCb : 0 < Cb) (he : 0 < e)
    (hL : 0 < L) (hε : 0 ≤ ε) (heL : e / L ≤ eStar) (hB₀ : B₀ ≤ 1 / 4)
    (hlog : ∀ t : ℂ, ‖t‖ = eStar ^ (3 * ε) / Cb → ∃ ℓ : ℂ,
      AffineSignedPerm.chamberFreeRatio (cubicProjHom fun _ : Fin 3 ↦ n)
        (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ (mbar * η + ρ / 2 * ∑ i, w i)
        (cubicBackground (fun _ : Fin 3 ↦ n) 1)
        (fun b ↦ √η * periodizedSource (fun _ ↦ n) η (referenceCellForm p η v β 0) b) t =
          Complex.exp ℓ ∧ ‖ℓ‖ ≤ B₀) :
    |referenceFreeCoeff n p w ρ mbar η v β 2| ≤ Cb ^ 2 * eStar ^ (-6 * ε) ∧
      |referenceFreeCoeff n p w ρ mbar η v β 4| ≤ 16 * Cb ^ 4 * eStar ^ (-12 * ε) ∧
      |referenceFreeCoeff n p w ρ mbar η v β 2| ≤ Cb ^ 2 * L ^ (6 * ε) * e ^ (-6 * ε) ∧
      |referenceFreeCoeff n p w ρ mbar η v β 4| ≤
        16 * (Cb ^ 2 * L ^ (6 * ε)) ^ 2 * e ^ (-12 * ε) := by
  set B := fun b ↦ √η * periodizedSource (fun _ ↦ n) η (referenceCellForm p η v β 0) b
  set N := AffineSignedPerm.chamberFreeRatio (cubicProjHom fun _ : Fin 3 ↦ n)
    (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ (mbar * η + ρ / 2 * ∑ i, w i)
    (cubicBackground (fun _ : Fin 3 ↦ n) 1) B with hNdef
  have heS : 0 < eStar := (div_pos he hL).trans_le heL
  set r := eStar ^ (3 * ε) / (4 * Cb) with hrdef
  have hx : 0 < eStar ^ (3 * ε) := Real.rpow_pos_of_pos heS _
  have hr : 0 < r := div_pos hx (by positivity)
  have h4r : 4 * r = eStar ^ (3 * ε) / Cb := by
    rw [hrdef]
    ring
  have hN : DiffContOnCl ℂ N (Metric.ball 0 (4 * r)) :=
    (AffineSignedPerm.differentiable_chamberFreeRatio _ _ w ρ _ _ B).diffContOnCl
  have hC : ∀ z ∈ Metric.sphere (0 : ℂ) (4 * r), ‖N z - 1‖ ≤ 1 / 2 := fun z hz ↦ by
    rw [mem_sphere_zero_iff_norm, h4r] at hz
    obtain ⟨ℓ, hℓ, hℓB⟩ := hlog z hz
    rw [hℓ]
    exact (Complex.norm_exp_sub_one_le (hℓB.trans (by linarith))).trans (by linarith)
  obtain ⟨h2, h4, -⟩ := TerminalLog.freeJet_bounds hr hN hC
  have hc : ∀ k, |referenceFreeCoeff n p w ρ mbar η v β k| = ‖iteratedDeriv k N 0‖ := fun k ↦ by
    rw [hNdef, ← ofReal_freeResponseCoeff B hρ hw hm k, Complex.norm_real, Real.norm_eq_abs]
    rfl
  have hsq : ∀ a : ℝ, (eStar ^ a) ^ 2 = eStar ^ (2 * a) := fun a ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul heS.le]
    congr 1
    push_cast
    ring
  have hneg : ∀ a : ℝ, eStar ^ (-a) = (eStar ^ a)⁻¹ := fun a ↦ Real.rpow_neg heS.le a
  have e2 : (r ^ 2)⁻¹ / 16 = Cb ^ 2 * eStar ^ (-6 * ε) := by
    rw [show -6 * ε = -(2 * (3 * ε)) by ring, hneg, ← hsq, hrdef, div_pow, inv_div]
    ring
  have e4 : (r ^ 4)⁻¹ / 16 = 16 * Cb ^ 4 * eStar ^ (-12 * ε) := by
    rw [show -12 * ε = -(2 * (2 * (3 * ε))) by ring, hneg, ← hsq, ← hsq, hrdef, div_pow,
      inv_div]
    ring
  have hmono : ∀ a : ℝ, 0 ≤ a → eStar ^ (-a) ≤ L ^ a * e ^ (-a) := fun a ha ↦ by
    calc eStar ^ (-a) ≤ (e / L) ^ (-a) :=
          Real.rpow_le_rpow_of_nonpos (div_pos he hL) heL (by linarith)
      _ = L ^ a * e ^ (-a) := by
          rw [Real.div_rpow he.le hL.le, Real.rpow_neg hL.le, div_inv_eq_mul, mul_comm]
  have hc2 : |referenceFreeCoeff n p w ρ mbar η v β 2| ≤ Cb ^ 2 * eStar ^ (-6 * ε) := by
    rw [hc, ← e2]
    exact h2
  have hc4 : |referenceFreeCoeff n p w ρ mbar η v β 4| ≤ 16 * Cb ^ 4 * eStar ^ (-12 * ε) := by
    rw [hc, ← e4]
    exact h4
  refine ⟨hc2, hc4, hc2.trans ?_, hc4.trans ?_⟩
  · have h := hmono (6 * ε) (by positivity)
    rw [show -6 * ε = -(6 * ε) by ring, mul_assoc]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  · have h := hmono (12 * ε) (by positivity)
    have hL2 : (L ^ (6 * ε)) ^ 2 = L ^ (12 * ε) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]
      congr 1
      push_cast
      ring
    rw [show -12 * ε = -(12 * ε) by ring, mul_pow, ← pow_mul, hL2]
    calc 16 * Cb ^ 4 * eStar ^ (-(12 * ε)) ≤ 16 * Cb ^ 4 * (L ^ (12 * ε) * e ^ (-(12 * ε))) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = 16 * (Cb ^ (2 * 2) * L ^ (12 * ε)) * e ^ (-(12 * ε)) := by ring

end AbelianGauge
