/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.ReferenceFreeJet

/-!
# The one-cell free logarithm

[QED3] prop:interacting-one-cell (QED3.tex 31a47c5 l.18185–18209), its free part: the free ratio
`N_0` of one marked cell has the logarithm `ℓ_0(t) = ∑_X 𝔓_*(X, t ĉ_c) + g_D^0(t)`
(eq:interacting-one-cell-free-log), the accumulated determinant activities at the stop plus the
terminal coarse log determinant `g_D^0` (eq:interacting-free-coarse-log), and
`|ℓ_0(t)| ≤ B_0 = C_fr e_*^{4ε} + B_wr + B_1` on `|t| ≤ t_x = e_*^{3ε}/C_b`
(eq:interacting-free-log-bound, eq:interacting-free-log-constants l.18176–18182). The proof
(l.18340–18341) combines eq:interacting-P-probe-gain `|∑_X 𝔓_*| ≤ C_fr e_*^{-2ε}|t|² + B_wr` with
`|g_D^0| ≤ B_1`; at `|t| ≤ t_x` and `C_b ≥ 1`, `C_fr e_*^{-2ε}|t|² ≤ C_fr e_*^{4ε}`.

* `norm_add_le_freeLogConst`: that arithmetic.
* `exists_exp_eq_and_norm_le_of_telescope`: **reduction of eq:interacting-free-log-bound** to the
  telescope `N_0(t) = e^{S(t)} e^{g(t)}` (eq:interacting-determinant-telescope with the
  triangularization `det D_*(t ĉ_c)/det D_*(0) = e^{g_D^0(t)}`, l.18231–18235), the probe gain for
  `S` and the bound `|g| ≤ B_1`.
* `abs_referenceFreeCoeff_le_of_telescope`: the inputs `hc₂`, `hc₄` of
  `referenceWickBound_le_transferCU` (eq:transfer-free-input, first two displays) at the reference
  coefficients, through `abs_referenceFreeCoeff_le_of_freeLog`, as a **reduction** to those three
  inputs on the circle `|t| = t_x` with `B_0 ≤ 1/4` (eq:interacting-one-cell-conditions).

Owed (not here): the telescope at the reference torus's level family, eq:interacting-P-probe-gain
(l.18240–18339) and `|g_D^0| ≤ B_1` (l.18220–18233); Divergences QED3-RG-LEAF.
-/

@[expose] public section

noncomputable section

open Matrix CubicalCochain

namespace AbelianGauge

/-- **The arithmetic of eq:interacting-free-log-bound** (QED3.tex 31a47c5 l.18340–18341,
eq:interacting-free-log-constants l.18176–18182): for `C_b ≥ 1`, `e_* > 0`, `C_fr ≥ 0` and
`|t| ≤ t_x = e_*^{3ε}/C_b`, `|S| ≤ C_fr e_*^{-2ε}|t|² + B_wr` and `|g| ≤ B_1` give
`|S + g| ≤ C_fr e_*^{4ε} + B_wr + B_1 = B_0`. -/
theorem norm_add_le_freeLogConst {S g t : ℂ} {Cfr Bwr B₁ eStar ε Cb : ℝ} (hCb : 1 ≤ Cb)
    (heS : 0 < eStar) (hCfr : 0 ≤ Cfr) (ht : ‖t‖ ≤ eStar ^ (3 * ε) / Cb)
    (hS : ‖S‖ ≤ Cfr * eStar ^ (-2 * ε) * ‖t‖ ^ 2 + Bwr) (hg : ‖g‖ ≤ B₁) :
    ‖S + g‖ ≤ Cfr * eStar ^ (4 * ε) + Bwr + B₁ := by
  have hx : 0 < eStar ^ (3 * ε) := Real.rpow_pos_of_pos heS _
  have htx : eStar ^ (3 * ε) / Cb ≤ eStar ^ (3 * ε) := div_le_self hx.le hCb
  have ht2 : ‖t‖ ^ 2 ≤ eStar ^ (6 * ε) := by
    have h1 : ‖t‖ ^ 2 ≤ (eStar ^ (3 * ε)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg t) (ht.trans htx) 2
    have h2 : (eStar ^ (3 * ε)) ^ 2 = eStar ^ (6 * ε) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul heS.le]
      congr 1
      push_cast
      ring
    exact h1.trans_eq h2
  have h3 : eStar ^ (-2 * ε) * eStar ^ (6 * ε) = eStar ^ (4 * ε) := by
    rw [← Real.rpow_add heS]
    congr 1
    ring
  have h4 : Cfr * eStar ^ (-2 * ε) * ‖t‖ ^ 2 ≤ Cfr * eStar ^ (4 * ε) := by
    rw [← h3, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left ht2
      (mul_nonneg hCfr (Real.rpow_pos_of_pos heS _).le)
  calc ‖S + g‖ ≤ ‖S‖ + ‖g‖ := norm_add_le _ _
    _ ≤ Cfr * eStar ^ (-2 * ε) * ‖t‖ ^ 2 + Bwr + B₁ := add_le_add hS hg
    _ ≤ Cfr * eStar ^ (4 * ε) + Bwr + B₁ := by linarith

/-- **Reduction of eq:interacting-free-log-bound** (QED3.tex 31a47c5 l.18195–18209, proof
l.18229–18235, l.18340–18341): if `N(t) = e^{S(t)} e^{g(t)}` (the determinant telescope
eq:interacting-determinant-telescope with `det D_*(t ĉ_c)/det D_*(0) = e^{g_D^0(t)}`),
`|S(t)| ≤ C_fr e_*^{-2ε}|t|² + B_wr` (eq:interacting-P-probe-gain) and `|g(t)| ≤ B_1` at a point
`|t| ≤ t_x = e_*^{3ε}/C_b`, `C_b ≥ 1`, then `N(t) = e^ℓ` with `|ℓ| ≤ C_fr e_*^{4ε} + B_wr + B_1`.
NOT the source statement (the telescope, the probe gain and the coarse-log bound are hypotheses). -/
theorem exists_exp_eq_and_norm_le_of_telescope {N S g : ℂ → ℂ} {t : ℂ}
    {Cfr Bwr B₁ eStar ε Cb : ℝ} (hCb : 1 ≤ Cb) (heS : 0 < eStar) (hCfr : 0 ≤ Cfr)
    (ht : ‖t‖ ≤ eStar ^ (3 * ε) / Cb) (hN : N t = Complex.exp (S t) * Complex.exp (g t))
    (hS : ‖S t‖ ≤ Cfr * eStar ^ (-2 * ε) * ‖t‖ ^ 2 + Bwr) (hg : ‖g t‖ ≤ B₁) :
    ∃ ℓ : ℂ, N t = Complex.exp ℓ ∧ ‖ℓ‖ ≤ Cfr * eStar ^ (4 * ε) + Bwr + B₁ :=
  ⟨S t + g t, by rw [Complex.exp_add, hN], norm_add_le_freeLogConst hCb heS hCfr ht hS hg⟩

/-- **Reduction of eq:transfer-free-input (first two displays) at the reference coefficients to
the one-cell telescope, eq:interacting-P-probe-gain and the coarse-log bound** (QED3.tex 31a47c5
L19835–19846 with l.18195–18209, l.18220–18235, l.18340–18341): on the circle
`|t| = t_x = e_*^{3ε}/C_b` with `C_b ≥ 1`, if the free ratio `N_0` of the placed probe on `(ℤ/n)³`
(`AffineSignedPerm.chamberFreeRatio` at the connection `t √η â_0`) is `e^{S(t)} e^{g(t)}` with
`|S(t)| ≤ C_fr e_*^{-2ε}|t|² + B_wr`, `|g(t)| ≤ B_1`, `C_fr ≥ 0` and
`B_0 = C_fr e_*^{4ε} + B_wr + B_1 ≤ 1/4`, then for `e_* ≥ e/L` the reference coefficients obey
`|c_2| ≤ C_b² e_*^{-6ε}`, `|c_4| ≤ 16 C_b⁴ e_*^{-12ε}` and, with `J = C_b² L^{6ε}`,
`|c_2| ≤ J e^{-6ε}`, `|c_4| ≤ 16 J² e^{-12ε}` (the inputs `hc₂`, `hc₄` of
`referenceWickBound_le_transferCU`). NOT the source statement (Divergences QED3-RG-LEAF). -/
theorem abs_referenceFreeCoeff_le_of_telescope {n p : ℕ} [NeZero n] {w : Fin 4 → ℝ}
    {ρ mbar η : ℝ} (hρ : 0 ≤ ρ) (hw : ∀ i, 0 ≤ w i) (hm : 0 < mbar * η) (v : ProbeSpace)
    (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) {Cb eStar e ε L Cfr Bwr B₁ : ℝ} (hCb : 1 ≤ Cb)
    (he : 0 < e) (hL : 0 < L) (hε : 0 ≤ ε) (heL : e / L ≤ eStar) (hCfr : 0 ≤ Cfr)
    (hB₀ : Cfr * eStar ^ (4 * ε) + Bwr + B₁ ≤ 1 / 4) (S g : ℂ → ℂ)
    (htel : ∀ t : ℂ, ‖t‖ = eStar ^ (3 * ε) / Cb →
      AffineSignedPerm.chamberFreeRatio (cubicProjHom fun _ : Fin 3 ↦ n)
        (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ (mbar * η + ρ / 2 * ∑ i, w i)
        (cubicBackground (fun _ : Fin 3 ↦ n) 1)
        (fun b ↦ √η * periodizedSource (fun _ ↦ n) η (referenceCellForm p η v β 0) b) t =
          Complex.exp (S t) * Complex.exp (g t))
    (hS : ∀ t : ℂ, ‖t‖ = eStar ^ (3 * ε) / Cb →
      ‖S t‖ ≤ Cfr * eStar ^ (-2 * ε) * ‖t‖ ^ 2 + Bwr)
    (hg : ∀ t : ℂ, ‖t‖ = eStar ^ (3 * ε) / Cb → ‖g t‖ ≤ B₁) :
    |referenceFreeCoeff n p w ρ mbar η v β 2| ≤ Cb ^ 2 * eStar ^ (-6 * ε) ∧
      |referenceFreeCoeff n p w ρ mbar η v β 4| ≤ 16 * Cb ^ 4 * eStar ^ (-12 * ε) ∧
      |referenceFreeCoeff n p w ρ mbar η v β 2| ≤ Cb ^ 2 * L ^ (6 * ε) * e ^ (-6 * ε) ∧
      |referenceFreeCoeff n p w ρ mbar η v β 4| ≤
        16 * (Cb ^ 2 * L ^ (6 * ε)) ^ 2 * e ^ (-12 * ε) := by
  have heS : 0 < eStar := (div_pos he hL).trans_le heL
  exact abs_referenceFreeCoeff_le_of_freeLog hρ hw hm v β (zero_lt_one.trans_le hCb) he hL hε
    heL hB₀ fun t ht ↦ ⟨S t + g t, by rw [Complex.exp_add]; exact htel t ht,
      norm_add_le_freeLogConst hCb heS hCfr ht.le (hS t ht) (hg t ht)⟩

end AbelianGauge
