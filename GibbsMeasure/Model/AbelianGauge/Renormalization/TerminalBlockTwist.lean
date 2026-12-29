/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoarseTwistDeriv
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalTwistMeasure

/-!
# The coarse twist ratio of `prop:term-block-twist` at the antiperiodic base point

QED3.tex 31a47c5 `prop:term-block-twist` (l.14731–14742, proof l.14743–14794). The print's fine
operator `D^ch` is antiperiodic (the plane waves of l.14568–14570 have the momenta
`(2πj + π𝟙 + θ)/n`), and so is the coarse operator `D_k` built from it; at the carrier object
`twistCoarseOperatorC` (whose twist `θ` puts `e^{iθ_ν/n}` on every fine link, and the nested
contour phases of that constant connection on the block averages) the print's
`R^tw_θ = det D_k(c_θ) / det D_k(0)` is the ratio at the twists `θ + π𝟙` and `π𝟙`. The carrier's
coarse bound `abs_log_det_twistCoarseOperatorC_div_le_of_terminalInput` (part (i), the Fourier
decay of the derivative trace `PolystripLogDeriv`, and part (ii), the derivative bound, at the
source's chamber data) is stated at the periodic base point `0`.

* `abs_log_div_le_two_mul_of_abs_log_div_le` (local helper): `|log (a/b)| ≤ 2X` from
  `|log (a/c)|, |log (b/c)| ≤ X`.
* `twistCoarseRatio_antiperiodic_pos`: the antiperiodic coarse ratio is positive at real twists
  (l.14754–14756).
* `continuous_twistCoarseRatio_antiperiodic`, `integrable_twistCoarseRatio_antiperiodic`: it is
  continuous in the twist, hence integrable for the normalised twist measure on `[-π, π]³` (the
  integrability premise of the partition-free bound, discharged at this ratio).
* `abs_log_twistCoarseRatio_antiperiodic_le_of_terminalInput`: weaker than the print's proof,
  first: the constant is `2 C_D`, not `C_D` (two uses of the periodic-base bound; the print's
  Fourier argument gives `C_D` at every base point), and the bound is a REDUCTION on the terminal
  input `hS` (eq:interacting-terminal-input; Divergences QED3-ORDERED-CALIBRATION), at the
  source's chamber data (Pauli spins, the standard weights, `ρ = 1/2`):
  `|log R^tw_θ| ≤ 2 C_D J² e^{-c_τ J}`.

## References

* QED3.tex 31a47c5 prop:term-free-pressure l.14537–14583, prop:term-block-twist l.14731–14810.
-/

@[expose] public section

noncomputable section

open Matrix Finset ChamberDirac MeasureTheory ProbabilityTheory
open scoped NNReal

namespace AbelianGauge

/-- **Two log ratios against a common reference** (local helper): for `a, b, c > 0`, if
`|log (a/c)| ≤ X` and `|log (b/c)| ≤ X` then `|log (a/b)| ≤ 2X`. -/
theorem abs_log_div_le_two_mul_of_abs_log_div_le {a b c X : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (h₁ : |Real.log (a / c)| ≤ X) (h₂ : |Real.log (b / c)| ≤ X) :
    |Real.log (a / b)| ≤ 2 * X := by
  have e : Real.log (a / b) = Real.log (a / c) - Real.log (b / c) := by
    rw [Real.log_div ha.ne' hb.ne', Real.log_div ha.ne' hc.ne', Real.log_div hb.ne' hc.ne']
    ring
  rw [e]
  calc |Real.log (a / c) - Real.log (b / c)| ≤ |Real.log (a / c)| + |Real.log (b / c)| :=
        abs_sub _ _
    _ ≤ X + X := add_le_add h₁ h₂
    _ = 2 * X := by ring

end AbelianGauge

namespace AffineSignedPerm

open CubicalCell LatticeGauge AbelianGauge

section Source

variable {L k J : ℕ} [NeZero L] [NeZero J] (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * J)))

/-- **The antiperiodic coarse twist ratio is positive at real twists** (QED3.tex 31a47c5
l.14754–14756), at the source's chamber data, `k ≥ 1`, `L > 1`, mesh `L⁻ᵏ`, the running
penalty and `0 < μ ≤ 1`: `det D_k(c_{θ+π𝟙}) / det D_k(c_{π𝟙}) > 0` in real parts. -/
theorem twistCoarseRatio_antiperiodic_pos (hL : 1 < L) (hk : 1 ≤ k)
    (hp : ∀ ν, p (Pi.single ν 1) = Pi.single ν 1) {μ : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (θ : Fin 3 → ℝ) :
    0 < (twistCoarseOperatorC p (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
        (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) ((L ^ k : ℕ) : ℝ)⁻¹
        ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)) μ
        (fun i ↦ ((θ i + Real.pi : ℝ) : ℂ))).det.re /
      (twistCoarseOperatorC p (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
        (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) ((L ^ k : ℕ) : ℝ)⁻¹
        ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)) μ
        (fun _ ↦ ((Real.pi : ℝ) : ℂ))).det.re :=
  div_pos
    (Complex.pos_iff.1 (det_twistCoarseOperatorC_ofReal_pos p isHermitian_pauli
      pauli_mul_add_pauli_mul sum_smul_bondDirection_standard (by norm_num) standardWeights_pos
      (by norm_num) le_rfl hL hk hp hμ hμ1 (fun i ↦ θ i + Real.pi))).1
    (Complex.pos_iff.1 (det_twistCoarseOperatorC_ofReal_pos p isHermitian_pauli
      pauli_mul_add_pauli_mul sum_smul_bondDirection_standard (by norm_num) standardWeights_pos
      (by norm_num) le_rfl hL hk hp hμ hμ1 (fun _ ↦ Real.pi))).1

/-- **The antiperiodic coarse twist ratio is continuous in the twist**, at the source's chamber
data, `L > 1`, `k ≥ 1`, mesh `L⁻ᵏ`, the running penalty and `μ ≥ 0`
(`continuous_det_coarseOperatorC_twist` through `twistCoarseOperatorC_ofReal`). -/
theorem continuous_twistCoarseRatio_antiperiodic (hL : 1 < L) (hk : 1 ≤ k)
    (hp : ∀ ν, p (Pi.single ν 1) = Pi.single ν 1) {μ : ℝ} (hμ : 0 ≤ μ) :
    Continuous fun θ : Fin 3 → ℝ ↦
      (twistCoarseOperatorC p (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
        (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) ((L ^ k : ℕ) : ℝ)⁻¹
        ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)) μ
        (fun i ↦ ((θ i + Real.pi : ℝ) : ℂ))).det.re /
      (twistCoarseOperatorC p (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
        (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) ((L ^ k : ℕ) : ℝ)⁻¹
        ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)) μ
        (fun _ ↦ ((Real.pi : ℝ) : ℂ))).det.re := by
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  have hinv : (0 : ℝ) < (L : ℝ)⁻¹ := inv_pos.2 (by linarith)
  have hinv1 : (L : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hL1
  have hpow1 : ((L : ℝ)⁻¹) ^ k < 1 := pow_lt_one₀ hinv.le hinv1 (by omega)
  have hb : 0 < (1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k) := div_pos (by linarith) (by linarith)
  have hc0 := continuous_det_coarseOperatorC_twist p
    (fun ν ↦ (isHermitian_pauli ν).fromBlocks (by simp) (isHermitian_pauli ν).neg)
    (Matrix.fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) sum_smul_bondDirection_standard
    (by norm_num : (0 : ℝ) < 1 / 2) standardWeights_pos hp hμ hb
  have hcont : Continuous fun θ : Fin 3 → ℝ ↦
      (twistCoarseOperatorC p (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
        (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) ((L ^ k : ℕ) : ℝ)⁻¹
        ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)) μ
        (fun i ↦ ((θ i + Real.pi : ℝ) : ℂ))).det := by
    refine (hc0.comp (f := fun θ : Fin 3 → ℝ ↦ fun ν ↦ (θ ν + Real.pi) / J)
      (by fun_prop)).congr fun θ ↦ ?_
    simp only [Function.comp_apply]
    rw [twistCoarseOperatorC_ofReal]
  exact (Complex.continuous_re.comp hcont).div_const _

/-- **The antiperiodic coarse twist ratio is integrable for the normalised twist measure** on
`[-π, π]³` (the premise `R` integrable of the partition-free bound, discharged at this ratio). -/
theorem integrable_twistCoarseRatio_antiperiodic (hL : 1 < L) (hk : 1 ≤ k)
    (hp : ∀ ν, p (Pi.single ν 1) = Pi.single ν 1) {μ : ℝ} (hμ : 0 ≤ μ) :
    Integrable (fun θ : Fin 3 → ℝ ↦
      (twistCoarseOperatorC p (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
        (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) ((L ^ k : ℕ) : ℝ)⁻¹
        ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)) μ
        (fun i ↦ ((θ i + Real.pi : ℝ) : ℂ))).det.re /
      (twistCoarseOperatorC p (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
        (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) ((L ^ k : ℕ) : ℝ)⁻¹
        ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)) μ
        (fun _ ↦ ((Real.pi : ℝ) : ℂ))).det.re)
      (volume[|Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi]) :=
  integrable_cond_twistBox_of_continuous (continuous_twistCoarseRatio_antiperiodic p hL hk hp hμ)

/-- **The coarse twist bound of `prop:term-block-twist` at the antiperiodic base point, as a
reduction to the terminal input at the real twists** (QED3.tex 31a47c5 l.14731–14794): weaker than
the print, first: the constant is `2 C_D` (two uses of the periodic-base bound
`abs_log_det_twistCoarseOperatorC_div_le_of_terminalInput`, at `θ + π𝟙` and at `π𝟙`; the print's
Fourier argument gives `C_D`), and the terminal input `hS` (eq:interacting-terminal-input; the
calibration of `C^F`, `γ^F`; Divergences QED3-ORDERED-CALIBRATION) is a hypothesis. At the
source's chamber data and the printed `c_τ`, `C_K'`, `g₁`, `C_D` as in that lemma:
`|log (det D_k(c_{θ+π𝟙}) / det D_k(c_{π𝟙}))| ≤ 2 C_D J² e^{-c_τ J}` for real `θ`. -/
theorem abs_log_twistCoarseRatio_antiperiodic_le_of_terminalInput (hL : 1 < L)
    (hLodd : Odd L) (hk : 1 ≤ k) (hp : ∀ ν, p (Pi.single ν 1) = Pi.single ν 1) {μ μm : ℝ}
    (hμm : 0 < μm) (hμmμ : μm ≤ μ) (hμ1 : μ ≤ 1) {CF γF : ℝ} (hγF : 0 < γF) (hγF1 : γF ≤ 1)
    (h𝒮 : 1 ≤ responseScaleConst CF γF)
    (hS : ∀ (θ : Fin 3 → ℝ) (y y' : Fin 3 → ZMod J), blockMajorant
      (fun a : ((Fin 3 → ZMod (L ^ k * J)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) J a.1.1) (fun a ↦ torusBlockIndex (L ^ k) J a.1.1)
      (blockedOperatorC p (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
        (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) (torusBlockIndex (L ^ k) J)
        ((L ^ k : ℕ) : ℝ)⁻¹ ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)) μ
        (constantLinkC fun ν ↦ (θ ν : ℂ) / ((L ^ k * J : ℕ) : ℂ))
        (twistBlockPhase L k J fun ν ↦ (θ ν : ℂ)))⁻¹ y y' ≤
        CF * Real.exp (-(γF * (ZMod.torusSupDist y y' : ℝ))))
    (θ : Fin 3 → ℝ) :
    |Real.log ((twistCoarseOperatorC p (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
        (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) ((L ^ k : ℕ) : ℝ)⁻¹
        ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)) μ
        (fun i ↦ ((θ i + Real.pi : ℝ) : ℂ))).det.re /
      (twistCoarseOperatorC p (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
        (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) ((L ^ k : ℕ) : ℝ)⁻¹
        ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)) μ
        (fun _ ↦ ((Real.pi : ℝ) : ℂ))).det.re)| ≤
      2 * (twistDetConst ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm)
        (enlargedDerivConst (responseScaleConst CF γF))
        (enlargedRadiusConst μm (responseScaleConst CF γF)) * (J : ℝ) ^ 2 *
        Real.exp (-(enlargedRadiusConst μm (responseScaleConst CF γF) * J))) := by
  have hμ : 0 < μ := hμm.trans_le hμmμ
  have hpos : ∀ θ' : Fin 3 → ℝ,
      0 < (twistCoarseOperatorC p (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
        (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) ((L ^ k : ℕ) : ℝ)⁻¹
        ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)) μ (fun ν ↦ (θ' ν : ℂ))).det.re :=
    fun θ' ↦ (Complex.pos_iff.1 (det_twistCoarseOperatorC_ofReal_pos p isHermitian_pauli
      pauli_mul_add_pauli_mul sum_smul_bondDirection_standard (by norm_num) standardWeights_pos
      (by norm_num) le_rfl hL hk hp hμ hμ1 θ')).1
  have hz : (fun ν ↦ (((0 : Fin 3 → ℝ) ν : ℝ) : ℂ)) = 0 := by
    funext ν
    simp
  have h0 : 0 < (twistCoarseOperatorC p (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
      (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) ((L ^ k : ℕ) : ℝ)⁻¹
      ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)) μ 0).det.re := by
    have h := hpos 0
    rw [hz] at h
    exact h
  exact abs_log_div_le_two_mul_of_abs_log_div_le (hpos fun i ↦ θ i + Real.pi)
    (hpos fun _ ↦ Real.pi) h0
    (abs_log_det_twistCoarseOperatorC_div_le_of_terminalInput p hL hLodd hk hp hμm hμmμ hμ1 hγF
      hγF1 h𝒮 hS fun i ↦ θ i + Real.pi)
    (abs_log_det_twistCoarseOperatorC_div_le_of_terminalInput p hL hLodd hk hp hμm hμmμ hμ1 hγF
      hγF1 h𝒮 hS fun _ ↦ Real.pi)

end Source

end AffineSignedPerm
