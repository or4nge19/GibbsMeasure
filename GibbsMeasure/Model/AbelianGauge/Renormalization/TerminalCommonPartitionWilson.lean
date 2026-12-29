/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoarseTwistDerivWilson
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalPenaltyTwist
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalCommonPartitionConstants
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalRemainderWilson

/-!
# The coarse twist ratio and the common partition comparison at every Wilson parameter

QED3.tex 31a47c5 `prop:term-block-twist` (l.14731–14810) and `thm:term-common-partition`
(l.15103–15149) at the source's chamber data (Pauli spins doubled, the standard weights
`(6, 6√2, 6√2, 6)`) with the Wilson parameter `ρ` a binder. The statements at `ρ = 1/2` use the
value `1/2` only through the coarse bound
`AffineSignedPerm.abs_log_det_twistCoarseOperatorC_div_le_of_terminalInput`, whose form at
`0 < ρ ≤ 1` is `CoarseTwistDerivWilson`; everything else is an instantiation of statements that
hold at every `ρ > 0`. The ratio statements hold at `0 < ρ ≤ 1`; the comparisons at `0 < ρ < 1`,
the range of the partition-free bound (`|ρ| < 1`, `TerminalPrintedErrors`) and of the RG sections
(l.10244); the continuum theorem fixes `ρ = 1/2` (l.949–950). Each statement at `ρ = 1/2` is
recovered as the case `ρ = 1/2` of its form here (an example after each). All are REDUCTIONS where
the statement at `ρ = 1/2` is, on the same premises at `ρ`.

* `AffineSignedPerm.twistCoarseRatio_antiperiodic_pos_wilson`,
  `AffineSignedPerm.continuous_twistCoarseRatio_antiperiodic_wilson`,
  `AffineSignedPerm.integrable_twistCoarseRatio_antiperiodic_wilson`,
  `AffineSignedPerm.abs_log_twistCoarseRatio_antiperiodic_le_of_terminalInput_wilson`.
* `AffineSignedPerm.exists_abs_log_twistCoarseRatio_sub_log_fineTwistRatio_le_wilson`.
* `AbelianGauge.exists_blockMajorant_inv_blockedOperatorC_twist_le_pauli_wilson`.
* `AbelianGauge.exists_matterDefect_matterPartition_le_of_remainder_terminalInput_perStop_wilson`,
  `AbelianGauge.exists_matterDefect_matterPartition_le_of_remainder_perStop_wilson`.
* `AbelianGauge.exists_constants_matterDefect_matterPartition_le_of_flowStops_printedUnits_wilson`.

## References

* QED3.tex 31a47c5: l.949–950, l.10244, l.14731–14810, l.14961–14971, l.15103–15149,
  l.17409–17413, l.20847–20849.
-/

@[expose] public section

noncomputable section

universe u v w

section BlockTwist

open Matrix Finset ChamberDirac MeasureTheory ProbabilityTheory
open scoped NNReal

namespace AffineSignedPerm

open CubicalCell LatticeGauge AbelianGauge

section Source

variable {L k J : ℕ} [NeZero L] [NeZero J] (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * J)))

/-- **The antiperiodic coarse twist ratio is positive at real twists, at every Wilson parameter
`ρ > 0`** (QED3.tex 31a47c5 l.14754–14756): the form of `twistCoarseRatio_antiperiodic_pos`
(`ρ = 1/2`) at `ρ > 0`, the same proof. -/
theorem twistCoarseRatio_antiperiodic_pos_wilson {ρ : ℝ} (hρ : 0 < ρ) (hL : 1 < L)
    (hk : 1 ≤ k)
    (hp : ∀ ν, p (Pi.single ν 1) = Pi.single ν 1) {μ : ℝ} (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (θ : Fin 3 → ℝ) :
    0 < (twistCoarseOperatorC p (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
        (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ ((L ^ k : ℕ) : ℝ)⁻¹
        ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)) μ
        (fun i ↦ ((θ i + Real.pi : ℝ) : ℂ))).det.re /
      (twistCoarseOperatorC p (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
        (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ ((L ^ k : ℕ) : ℝ)⁻¹
        ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)) μ
        (fun _ ↦ ((Real.pi : ℝ) : ℂ))).det.re :=
  div_pos
    (Complex.pos_iff.1 (det_twistCoarseOperatorC_ofReal_pos p isHermitian_pauli
      pauli_mul_add_pauli_mul sum_smul_bondDirection_standard hρ standardWeights_pos
      (by norm_num) le_rfl hL hk hp hμ hμ1 (fun i ↦ θ i + Real.pi))).1
    (Complex.pos_iff.1 (det_twistCoarseOperatorC_ofReal_pos p isHermitian_pauli
      pauli_mul_add_pauli_mul sum_smul_bondDirection_standard hρ standardWeights_pos
      (by norm_num) le_rfl hL hk hp hμ hμ1 (fun _ ↦ Real.pi))).1

-- The statement at `ρ = 1/2` is the instance `ρ = 1/2` of the statement above.
example : type_of% @twistCoarseRatio_antiperiodic_pos := by
  intro _ _ _ _ _ p hL hk hp _ hμ hμ1 θ
  exact twistCoarseRatio_antiperiodic_pos_wilson p (by norm_num) hL hk hp hμ hμ1 θ

/-- **The antiperiodic coarse twist ratio is continuous in the twist, at every Wilson parameter
`ρ > 0`**: the form of `continuous_twistCoarseRatio_antiperiodic` (`ρ = 1/2`) at `ρ > 0`, the same
proof. -/
theorem continuous_twistCoarseRatio_antiperiodic_wilson {ρ : ℝ} (hρ : 0 < ρ) (hL : 1 < L)
    (hk : 1 ≤ k)
    (hp : ∀ ν, p (Pi.single ν 1) = Pi.single ν 1) {μ : ℝ} (hμ : 0 ≤ μ) :
    Continuous fun θ : Fin 3 → ℝ ↦
      (twistCoarseOperatorC p (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
        (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ ((L ^ k : ℕ) : ℝ)⁻¹
        ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)) μ
        (fun i ↦ ((θ i + Real.pi : ℝ) : ℂ))).det.re /
      (twistCoarseOperatorC p (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
        (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ ((L ^ k : ℕ) : ℝ)⁻¹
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
    hρ standardWeights_pos hp hμ hb
  have hcont : Continuous fun θ : Fin 3 → ℝ ↦
      (twistCoarseOperatorC p (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
        (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ ((L ^ k : ℕ) : ℝ)⁻¹
        ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)) μ
        (fun i ↦ ((θ i + Real.pi : ℝ) : ℂ))).det := by
    refine (hc0.comp (f := fun θ : Fin 3 → ℝ ↦ fun ν ↦ (θ ν + Real.pi) / J)
      (by fun_prop)).congr fun θ ↦ ?_
    simp only [Function.comp_apply]
    rw [twistCoarseOperatorC_ofReal]
  exact (Complex.continuous_re.comp hcont).div_const _

-- The statement at `ρ = 1/2` is the instance `ρ = 1/2` of the statement above.
example : type_of% @continuous_twistCoarseRatio_antiperiodic := by
  intro _ _ _ _ _ p hL hk hp _ hμ
  exact continuous_twistCoarseRatio_antiperiodic_wilson p (by norm_num) hL hk hp hμ

/-- **The antiperiodic coarse twist ratio is integrable for the normalised twist measure, at
every Wilson parameter `ρ > 0`**: the form of `integrable_twistCoarseRatio_antiperiodic`
(`ρ = 1/2`) at `ρ > 0`, the same proof. -/
theorem integrable_twistCoarseRatio_antiperiodic_wilson {ρ : ℝ} (hρ : 0 < ρ) (hL : 1 < L)
    (hk : 1 ≤ k)
    (hp : ∀ ν, p (Pi.single ν 1) = Pi.single ν 1) {μ : ℝ} (hμ : 0 ≤ μ) :
    Integrable (fun θ : Fin 3 → ℝ ↦
      (twistCoarseOperatorC p (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
        (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ ((L ^ k : ℕ) : ℝ)⁻¹
        ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)) μ
        (fun i ↦ ((θ i + Real.pi : ℝ) : ℂ))).det.re /
      (twistCoarseOperatorC p (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
        (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ ((L ^ k : ℕ) : ℝ)⁻¹
        ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)) μ
        (fun _ ↦ ((Real.pi : ℝ) : ℂ))).det.re)
      (volume[|Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi]) :=
  integrable_cond_twistBox_of_continuous
    (continuous_twistCoarseRatio_antiperiodic_wilson p hρ hL hk hp hμ)

-- The statement at `ρ = 1/2` is the instance `ρ = 1/2` of the statement above.
example : type_of% @integrable_twistCoarseRatio_antiperiodic := by
  intro _ _ _ _ _ p hL hk hp _ hμ
  exact integrable_twistCoarseRatio_antiperiodic_wilson p (by norm_num) hL hk hp hμ

/-- WEAKER THAN THE PRINT, said first: as
`abs_log_twistCoarseRatio_antiperiodic_le_of_terminalInput` but the restriction `ρ = 1/2`: the
constant `2 C_D` (two uses of the periodic-base bound), and the terminal input `hS`
(eq:interacting-terminal-input) a hypothesis.
**The coarse twist bound of `prop:term-block-twist` at the antiperiodic base point, at every
Wilson parameter `0 < ρ ≤ 1`** (QED3.tex 31a47c5 l.14731–14794; the RG sections have
`0 < ρ < 1`, l.10244): `|log (det D_k(c_{θ+π𝟙}) / det D_k(c_{π𝟙}))| ≤ 2 C_D J² e^{-c_τ J}` for real
`θ`, with `c_τ`, `C_K'`, `g₁`, `C_D` as at `ρ = 1/2` (they do not involve `ρ`). GENERALISATION:
the proof at `ρ = 1/2` with `abs_log_det_twistCoarseOperatorC_div_le_of_terminalInput_wilson`. -/
theorem abs_log_twistCoarseRatio_antiperiodic_le_of_terminalInput_wilson {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hL : 1 < L)
    (hLodd : Odd L) (hk : 1 ≤ k) (hp : ∀ ν, p (Pi.single ν 1) = Pi.single ν 1) {μ μm : ℝ}
    (hμm : 0 < μm) (hμmμ : μm ≤ μ) (hμ1 : μ ≤ 1) {CF γF : ℝ} (hγF : 0 < γF) (hγF1 : γF ≤ 1)
    (h𝒮 : 1 ≤ responseScaleConst CF γF)
    (hS : ∀ (θ : Fin 3 → ℝ) (y y' : Fin 3 → ZMod J), blockMajorant
      (fun a : ((Fin 3 → ZMod (L ^ k * J)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) J a.1.1) (fun a ↦ torusBlockIndex (L ^ k) J a.1.1)
      (blockedOperatorC p (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
        (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ (torusBlockIndex (L ^ k) J)
        ((L ^ k : ℕ) : ℝ)⁻¹ ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)) μ
        (constantLinkC fun ν ↦ (θ ν : ℂ) / ((L ^ k * J : ℕ) : ℂ))
        (twistBlockPhase L k J fun ν ↦ (θ ν : ℂ)))⁻¹ y y' ≤
        CF * Real.exp (-(γF * (ZMod.torusSupDist y y' : ℝ))))
    (θ : Fin 3 → ℝ) :
    |Real.log ((twistCoarseOperatorC p (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
        (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ ((L ^ k : ℕ) : ℝ)⁻¹
        ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)) μ
        (fun i ↦ ((θ i + Real.pi : ℝ) : ℂ))).det.re /
      (twistCoarseOperatorC p (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
        (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ ((L ^ k : ℕ) : ℝ)⁻¹
        ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)) μ
        (fun _ ↦ ((Real.pi : ℝ) : ℂ))).det.re)| ≤
      2 * (twistDetConst ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm)
        (enlargedDerivConst (responseScaleConst CF γF))
        (enlargedRadiusConst μm (responseScaleConst CF γF)) * (J : ℝ) ^ 2 *
        Real.exp (-(enlargedRadiusConst μm (responseScaleConst CF γF) * J))) := by
  have hμ : 0 < μ := hμm.trans_le hμmμ
  have hpos : ∀ θ' : Fin 3 → ℝ,
      0 < (twistCoarseOperatorC p (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
        (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ ((L ^ k : ℕ) : ℝ)⁻¹
        ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)) μ (fun ν ↦ (θ' ν : ℂ))).det.re :=
    fun θ' ↦ (Complex.pos_iff.1 (det_twistCoarseOperatorC_ofReal_pos p isHermitian_pauli
      pauli_mul_add_pauli_mul sum_smul_bondDirection_standard hρ standardWeights_pos
      (by norm_num) le_rfl hL hk hp hμ hμ1 θ')).1
  have hz : (fun ν ↦ (((0 : Fin 3 → ℝ) ν : ℝ) : ℂ)) = 0 := by
    funext ν
    simp
  have h0 : 0 < (twistCoarseOperatorC p (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
      (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ ((L ^ k : ℕ) : ℝ)⁻¹
      ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)) μ 0).det.re := by
    have h := hpos 0
    rw [hz] at h
    exact h
  exact abs_log_div_le_two_mul_of_abs_log_div_le (hpos fun i ↦ θ i + Real.pi)
    (hpos fun _ ↦ Real.pi) h0
    (abs_log_det_twistCoarseOperatorC_div_le_of_terminalInput_wilson p hρ hρ1 hL hLodd hk hp hμm
      hμmμ hμ1 hγF hγF1 h𝒮 hS fun i ↦ θ i + Real.pi)
    (abs_log_det_twistCoarseOperatorC_div_le_of_terminalInput_wilson p hρ hρ1 hL hLodd hk hp hμm
      hμmμ hμ1 hγF hγF1 h𝒮 hS fun _ ↦ Real.pi)

-- The statement at `ρ = 1/2` is the instance `ρ = 1/2` of the statement above.
example : type_of% @abs_log_twistCoarseRatio_antiperiodic_le_of_terminalInput := by
  intro _ _ _ _ _ p hL hLodd hk hp _ _ hμm hμmμ hμ1 _ _ hγF hγF1 h𝒮 hS θ
  exact abs_log_twistCoarseRatio_antiperiodic_le_of_terminalInput_wilson p (by norm_num)
    (by norm_num) hL hLodd hk hp hμm hμmμ hμ1 hγF hγF1 h𝒮 hS θ

end Source

end AffineSignedPerm

end BlockTwist

section PenaltyTwist

open Matrix Finset ChamberDirac MeasureTheory
open scoped NNReal

namespace AffineSignedPerm

open CubicalCell LatticeGauge AbelianGauge

/-- WEAKER THAN THE PRINT, said first: as
`exists_abs_log_twistCoarseRatio_sub_log_fineTwistRatio_le` but the restriction `ρ = 1/2`: a
REDUCTION on the terminal input `hS` at the real twists; the coarse constant `2 C_D` for the
print's `C_D`; `κ`, `C` those of the free pressure error (existential, here after `ρ`).
**`prop:term-block-twist` at the carrier objects, at every Wilson parameter `0 < ρ ≤ 1`**
(QED3.tex 31a47c5 l.14731–14742, eq:term-penalty-twist-bound, proof l.14743–14810): there are
`κ > 0`, `C ≥ 0` such that `γ_Σ = min{c_τ, κ μ₋} ∈ (0, 1]`, both ratios are positive and
`|log R^tw_θ - log (fine ratio)| ≤ C_Σ J² e^{-γ_Σ J}`, `C_Σ = 2C_D + 2C/(1 - e^{-κ μ₋})`, the fine
mass being `m + (ρ/2) ∑ w`. GENERALISATION: the proof at `ρ = 1/2` with the forms at `ρ` of the
free ratio bound (`exists_abs_log_fineTwistRatio_le`, stated at every `ρ > 0`), of the coarse bound
and of the positivity. -/
theorem exists_abs_log_twistCoarseRatio_sub_log_fineTwistRatio_le_wilson {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ κ > 0, ∃ C ≥ 0, ∀ {L k J : ℕ} [NeZero L] [NeZero J]
      (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * J))) (n : ℕ) [NeZero n]
      {μ μm CF γF m : ℝ}, 1 < L → Odd L → 1 ≤ k → (∀ ν, p (Pi.single ν 1) = Pi.single ν 1) →
      0 < μm → μm ≤ μ → μ ≤ 1 → 0 < γF → γF ≤ 1 → 1 ≤ responseScaleConst CF γF →
      (∀ (θ : Fin 3 → ℝ) (y y' : Fin 3 → ZMod J), blockMajorant
        (fun a : ((Fin 3 → ZMod (L ^ k * J)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) J a.1.1) (fun a ↦ torusBlockIndex (L ^ k) J a.1.1)
        (blockedOperatorC p (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ (torusBlockIndex (L ^ k) J)
          ((L ^ k : ℕ) : ℝ)⁻¹ ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)) μ
          (constantLinkC fun ν ↦ (θ ν : ℂ) / ((L ^ k * J : ℕ) : ℂ))
          (twistBlockPhase L k J fun ν ↦ (θ ν : ℂ)))⁻¹ y y' ≤
          CF * Real.exp (-(γF * (ZMod.torusSupDist y y' : ℝ)))) →
      0 < m → m ≤ 1 → m * (n : ℝ) = μ * J → ∀ θ : Fin 3 → ℝ,
      0 < twistPenaltyRate (enlargedRadiusConst μm (responseScaleConst CF γF)) κ μm ∧
      twistPenaltyRate (enlargedRadiusConst μm (responseScaleConst CF γF)) κ μm ≤ 1 ∧
      0 < (twistCoarseOperatorC p (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ ((L ^ k : ℕ) : ℝ)⁻¹
          ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)) μ
          (fun i ↦ ((θ i + Real.pi : ℝ) : ℂ))).det.re /
        (twistCoarseOperatorC p (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ ((L ^ k : ℕ) : ℝ)⁻¹
          ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)) μ
          (fun _ ↦ ((Real.pi : ℝ) : ℂ))).det.re ∧
      0 < (det (chamberDirac (ZMod.torusCast n) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ
          (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
          ((constantLink fun _ ↦ Real.pi / (n : ℝ)) * constantLink fun μ ↦ θ μ / (n : ℝ)))).re /
        (det (chamberDirac (ZMod.torusCast n) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ
          (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
          (constantLink fun _ ↦ Real.pi / (n : ℝ)))).re ∧
      |Real.log ((twistCoarseOperatorC p (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ ((L ^ k : ℕ) : ℝ)⁻¹
          ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)) μ
          (fun i ↦ ((θ i + Real.pi : ℝ) : ℂ))).det.re /
        (twistCoarseOperatorC p (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ ((L ^ k : ℕ) : ℝ)⁻¹
          ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)) μ
          (fun _ ↦ ((Real.pi : ℝ) : ℂ))).det.re) -
        Real.log ((det (chamberDirac (ZMod.torusCast n)
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ
          (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
          ((constantLink fun _ ↦ Real.pi / (n : ℝ)) * constantLink fun μ ↦ θ μ / (n : ℝ)))).re /
        (det (chamberDirac (ZMod.torusCast n) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ
          (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
          (constantLink fun _ ↦ Real.pi / (n : ℝ)))).re)| ≤
        twistPenaltyConst (2 * twistDetConst ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm)
          (enlargedDerivConst (responseScaleConst CF γF))
          (enlargedRadiusConst μm (responseScaleConst CF γF))) C κ μm * (J : ℝ) ^ 2 *
          Real.exp (-(twistPenaltyRate (enlargedRadiusConst μm (responseScaleConst CF γF)) κ μm *
            J)) := by
  obtain ⟨κ, hκ, C, hC, hfine⟩ := exists_abs_log_fineTwistRatio_le isHermitian_pauli
    pauli_mul_add_pauli_mul sum_smul_bondDirection_standard hρ
    standardWeights_pos
  refine ⟨κ, hκ, C, hC, ?_⟩
  intro L k J _ _ p n _ μ μm CF γF m hL hLodd hk hp hμm hμmμ hμ1 hγF hγF1 h𝒮 hS hm hm1 hmn θ
  have hμ : 0 < μ := hμm.trans_le hμmμ
  obtain ⟨hcτ0, hcτ8, -, -⟩ :=
    enlargedRadiusConst_bounds hμm (by linarith : (0 : ℝ) < responseScaleConst CF γF)
  have hJ : (1 : ℝ) ≤ J := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne J)
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  have hLinv : 0 < 1 - (L : ℝ)⁻¹ := by
    have := inv_lt_one_of_one_lt₀ hL1
    linarith
  have hg1 : 0 ≤ (1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm := add_nonneg (inv_pos.2 hLinv).le (by positivity)
  have hd : 0 < 1 - Real.exp (-enlargedRadiusConst μm (responseScaleConst CF γF)) := by
    have := Real.exp_lt_one_iff.2 (neg_lt_zero.2 hcτ0)
    linarith
  have hCD0 : 0 ≤ twistDetConst ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm)
      (enlargedDerivConst (responseScaleConst CF γF))
      (enlargedRadiusConst μm (responseScaleConst CF γF)) := by
    unfold twistDetConst enlargedDerivConst
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hg1) (by positivity))
      (pow_nonneg hd.le 3)
  have hCD : 0 ≤ 2 * twistDetConst ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm)
      (enlargedDerivConst (responseScaleConst CF γF))
      (enlargedRadiusConst μm (responseScaleConst CF γF)) := mul_nonneg (by norm_num) hCD0
  have hco := abs_log_twistCoarseRatio_antiperiodic_le_of_terminalInput_wilson p hρ hρ1 hL
    hLodd hk hp hμm hμmμ hμ1 hγF hγF1 h𝒮 hS θ
  have hfi := hfine m hm hm1 n θ
  rw [hmn] at hfi
  have key := abs_sub_le_twistPenaltyConst (cτ := enlargedRadiusConst μm (responseScaleConst CF γF))
    hCD hC hκ hμm hμmμ hJ (hco.trans_eq (by ring)) hfi
  refine ⟨lt_min hcτ0 (mul_pos hκ hμm), (min_le_left _ _).trans (hcτ8.trans (by norm_num)),
    twistCoarseRatio_antiperiodic_pos_wilson p hρ hL hk hp hμ hμ1 θ, ?_, key⟩
  exact div_pos
    (Complex.pos_iff.1 (det_chamberDirac_fromBlocks_neg_pos (ZMod.torusCast n)
      (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ
      (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) isHermitian_pauli
      hρ.le (fun i ↦ (standardWeights_pos i).le) (by simpa using hm)
      ((constantLink fun _ ↦ Real.pi / (n : ℝ)) * constantLink fun μ ↦ θ μ / (n : ℝ)))).1
    (Complex.pos_iff.1 (det_chamberDirac_fromBlocks_neg_pos (ZMod.torusCast n)
      (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ
      (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) isHermitian_pauli
      hρ.le (fun i ↦ (standardWeights_pos i).le) (by simpa using hm)
      (constantLink fun _ ↦ Real.pi / (n : ℝ)))).1

-- The statement at `ρ = 1/2` is the instance `ρ = 1/2` of the statement above.
example : type_of% @exists_abs_log_twistCoarseRatio_sub_log_fineTwistRatio_le :=
  exists_abs_log_twistCoarseRatio_sub_log_fineTwistRatio_le_wilson (ρ := 1 / 2) (by norm_num)
    (by norm_num)

end AffineSignedPerm

end PenaltyTwist

section PerStop

open MeasureTheory ProbabilityTheory CubicalCochain CubicalCell AffineSignedPerm Matrix
  LatticeGauge LatticeGauge.Abelian ChamberDirac
open scoped ComplexOrder

namespace AbelianGauge

/-- WEAKER THAN THE PRINT, said first: as
`exists_blockMajorant_inv_blockedOperatorC_twist_le_pauli` but the restriction `ρ = 1/2`: `C^F`,
`γ^F` existential (not the calibrated `C^F`), the entry `S_*` only, constant real twists only;
ALTERNATIVE PROOF through the block torus operator.
**eq:interacting-terminal-input at the real twists at the source's chamber data, at every Wilson
parameter `ρ > 0`, on the penalty interval `[1/2, 1]`** (QED3.tex 31a47c5 l.17409–17413 at the
constant connections of l.14747–14748): `exists_blockMajorant_inv_blockedOperatorC_twist_le` at
`ρ`. -/
theorem exists_blockMajorant_inv_blockedOperatorC_twist_le_pauli_wilson {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ CF ≥ 1, ∃ γF > 0, γF ≤ 1 ∧ 1 ≤ responseScaleConst CF γF ∧
      ∀ (L : ℕ) [NeZero L] (k J : ℕ) [NeZero J]
      (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * J))),
      (∀ ν, p (Pi.single ν 1) = Pi.single ν 1) →
      ∀ (μ b : ℝ), 0 ≤ μ → μ ≤ 1 → 1 / 2 ≤ b → b ≤ 1 → ∀ θ : Fin 3 → ℝ,
      IsUnit (blockedOperatorC p (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ (torusBlockIndex (L ^ k) J)
          ((L ^ k : ℕ) : ℝ)⁻¹ b μ
          (constantLinkC fun ν ↦ (θ ν : ℂ) / ((L ^ k * J : ℕ) : ℂ))
          (twistBlockPhase L k J fun ν ↦ (θ ν : ℂ))).det ∧
      ∀ y y' : Fin 3 → ZMod J, blockMajorant
        (fun a : ((Fin 3 → ZMod (L ^ k * J)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) J a.1.1) (fun a ↦ torusBlockIndex (L ^ k) J a.1.1)
        (blockedOperatorC p (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ (torusBlockIndex (L ^ k) J)
          ((L ^ k : ℕ) : ℝ)⁻¹ b μ
          (constantLinkC fun ν ↦ (θ ν : ℂ) / ((L ^ k * J : ℕ) : ℂ))
          (twistBlockPhase L k J fun ν ↦ (θ ν : ℂ)))⁻¹ y y' ≤
        CF * Real.exp (-(γF * (ZMod.torusSupDist y y' : ℝ))) :=
  exists_blockMajorant_inv_blockedOperatorC_twist_le (by norm_num)
    (fun ν ↦ (isHermitian_pauli ν).fromBlocks (by simp) (isHermitian_pauli ν).neg)
    (Matrix.fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) sum_smul_bondDirection_standard
    hρ standardWeights_pos (by norm_num : (0 : ℝ) < 1 / 2)

-- The statement at `ρ = 1/2` is the instance `ρ = 1/2` of the statement above.
example : type_of% @exists_blockMajorant_inv_blockedOperatorC_twist_le_pauli :=
  exists_blockMajorant_inv_blockedOperatorC_twist_le_pauli_wilson (ρ := 1 / 2) (by norm_num)

/-- WEAKER THAN THE PRINT, said first: as
`exists_matterDefect_matterPartition_le_of_remainder_terminalInput_perStop` but the restriction
`ρ = 1/2` (the premises `hrem` and the terminal input `hS` at both stops, three of the six stop
conditions, the terminal vacuum and the threshold data; the coarse constant `2C_D`).
**thm:term-common-partition at the source's chamber data, a log-charge and a curvature threshold
per stop, at every Wilson parameter `0 < ρ < 1`** (QED3.tex 31a47c5 l.15103–15149; the RG
sections have `0 < ρ < 1`, l.10244): REDUCTION, NOT the source statement, on the premises of that
statement at `ρ`. GENERALISATION: the proof at `ρ = 1/2` with
`exists_matterDefect_matterPartition_le_of_remainder_twist_perStop` at `0 < ρ < 1` and the forms
at `ρ` of the penalty twist bound and of the integrability. -/
theorem exists_matterDefect_matterPartition_le_of_remainder_terminalInput_perStop_wilson
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ κ > 0, ∃ C, 0 ≤ C ∧ ∃ κ' > 0, ∃ C' ≥ 0, ∀ {L : ℕ} [NeZero L] {ιb : Type v} [Fintype ιb]
      (b : OrthonormalBasis ιb ℝ (blockAxialKernel (Fin 3) L)) (N₁ k₁ N₂ k₂ : ℕ) [NeZero N₁]
      [NeZero N₂] {F₁ F₂ : Type u} [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁]
      [FiniteDimensional ℝ F₁] [MeasurableSpace F₁] [BorelSpace F₁] [NormedAddCommGroup F₂]
      [InnerProductSpace ℝ F₂] [FiniteDimensional ℝ F₂] [MeasurableSpace F₂] [BorelSpace F₂]
      (f₁ : F₁ →ₗᵢ[ℝ] EuclideanSpace ℝ
        (CubicalCell (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ towerSize L N₁ k₁) i)) (Fin 3) 1))
      (f₂ : F₂ →ₗᵢ[ℝ] EuclideanSpace ℝ
        (CubicalCell (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ towerSize L N₂ k₂) i)) (Fin 3) 1))
      {dl : List (Fin 3)} {q m mc εv v₁ v₂ C₀ Cs γs p₁ p₂ ε e₁ e₂ V₁ V₂ mbar μm CF γF : ℝ} {p₀ T d
        : ℕ}
      {R₁ R₂ : (Fin 3 → ℝ) → ℝ},
      Odd L → 2 ≤ L → 0 < q →
      (∀ x, x ∈ Set.range f₁ ↔ ∀ u ∈ cocycles ℝ
        (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N₁ k₁) i))) 1,
          ∑ c, u c * x.ofLp c = 0) →
      (∀ x, x ∈ Set.range f₂ ↔ ∀ u ∈ cocycles ℝ
        (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N₂ k₂) i))) 1,
          ∑ c, u c * x.ofLp c = 0) →
      dl.Nodup → 2 + 1 < 2 + dl.length → (∀ μ ∈ dl, 2 ≤ towerSize L N₁ k₁) →
      (∀ μ ∈ dl, 2 ≤ towerSize L N₂ k₂) →
      1 ≤ v₁ → 1 ≤ v₂ → 28 ≤ p₀ * v₁ ^ (p₀ - 1) → 28 ≤ p₀ * v₂ ^ (p₀ - 1) → 1 ≤ C₀ →
      0 ≤ p₁ → 0 ≤ p₂ →
      0 ≤ ε → ε ≤ 1 / 200 → 0 < e₁ → 0 < e₂ →
      e₁ ^ (1 / 4 - 9 * ε) ≤ 1 / 8 → e₂ ^ (1 / 4 - 9 * ε) ≤ 1 / 8 →
      12 * (N₁ : ℝ) ^ 3 * (Real.exp (-v₁ ^ p₀ / 2) + Real.exp (-p₁ ^ 2 / (2 * C₀ ^ 2))) ≤ e₁ →
      12 * (N₂ : ℝ) ^ 3 * (Real.exp (-v₂ ^ p₀ / 2) + Real.exp (-p₂ ^ 2 / (2 * C₀ ^ 2))) ≤ e₂ →
      Cs * (N₁ : ℝ) ^ 2 * Real.exp (-(γs * N₁)) ≤ e₁ →
      Cs * (N₂ : ℝ) ^ 2 * Real.exp (-(γs * N₂)) ≤ e₂ →
      (∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) N₁ (towerCurlScale L (Fin 3) k₁ * p₁),
        dirMean A = 0 → ∃ r : ℂ, towerFineDensity L (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ b
          k₁ N₁ (fun j : Fin k₁ ↦ (v₁ + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀) εv q
          (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) mc
          (fun _ ↦ ((Real.pi / (q * (towerSize L N₁ k₁ : ℕ)) : ℝ) : ℂ))
          (A + fun l ↦ θ l.dir / (q * N₁)) =
          (((det (chamberDirac (ZMod.torusCast (towerSize L N₁ k₁))
              (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ)
              ρ (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
              (constantLink fun _ ↦ Real.pi / ((towerSize L N₁ k₁ : ℕ) : ℝ)))).re /
            (det (chamberDiracC (ZMod.torusCast (towerSize L N₁ k₁))
              (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ)
              ρ (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) 1)).re *
            (Real.exp (-V₁) * R₁ θ) : ℝ) : ℂ) * (1 + r) ∧ ‖r‖ ≤ 1 / 2 * e₁ ^ (1 / 4 - 9 * ε)) →
      (∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) N₂ (towerCurlScale L (Fin 3) k₂ * p₂),
        dirMean A = 0 → ∃ r : ℂ, towerFineDensity L (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ b
          k₂ N₂ (fun j : Fin k₂ ↦ (v₂ + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀) εv q
          (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) mc
          (fun _ ↦ ((Real.pi / (q * (towerSize L N₂ k₂ : ℕ)) : ℝ) : ℂ))
          (A + fun l ↦ θ l.dir / (q * N₂)) =
          (((det (chamberDirac (ZMod.torusCast (towerSize L N₂ k₂))
              (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ)
              ρ (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
              (constantLink fun _ ↦ Real.pi / ((towerSize L N₂ k₂ : ℕ) : ℝ)))).re /
            (det (chamberDiracC (ZMod.torusCast (towerSize L N₂ k₂))
              (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ)
              ρ (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) 1)).re *
            (Real.exp (-V₂) * R₂ θ) : ℝ) : ℂ) * (1 + r) ∧ ‖r‖ ≤ 1 / 2 * e₂ ^ (1 / 4 - 9 * ε)) →
      1 ≤ k₁ → 1 ≤ k₂ → 0 < μm → μm ≤ m * (L : ℝ) ^ k₁ → m * (L : ℝ) ^ k₁ ≤ 1 →
      μm ≤ m * (L : ℝ) ^ k₂ → m * (L : ℝ) ^ k₂ ≤ 1 → 0 < γF → γF ≤ 1 →
      1 ≤ responseScaleConst CF γF →
      (∀ (θ : Fin 3 → ℝ) (y y' : Fin 3 → ZMod N₁), blockMajorant
        (fun a : ((Fin 3 → ZMod (L ^ k₁ * N₁)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k₁) N₁ a.1.1) (fun a ↦ torusBlockIndex (L ^ k₁) N₁ a.1.1)
        (blockedOperatorC (ZMod.torusCast (L ^ k₁ * N₁))
          (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ (torusBlockIndex (L ^ k₁) N₁)
          ((L ^ k₁ : ℕ) : ℝ)⁻¹ ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k₁)) (m * (L : ℝ) ^ k₁)
          (constantLinkC fun ν ↦ (θ ν : ℂ) / ((L ^ k₁ * N₁ : ℕ) : ℂ))
          (twistBlockPhase L k₁ N₁ fun ν ↦ (θ ν : ℂ)))⁻¹ y y' ≤
          CF * Real.exp (-(γF * (ZMod.torusSupDist y y' : ℝ)))) →
      (∀ (θ : Fin 3 → ℝ) (y y' : Fin 3 → ZMod N₂), blockMajorant
        (fun a : ((Fin 3 → ZMod (L ^ k₂ * N₂)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k₂) N₂ a.1.1) (fun a ↦ torusBlockIndex (L ^ k₂) N₂ a.1.1)
        (blockedOperatorC (ZMod.torusCast (L ^ k₂ * N₂))
          (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ (torusBlockIndex (L ^ k₂) N₂)
          ((L ^ k₂ : ℕ) : ℝ)⁻¹ ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k₂)) (m * (L : ℝ) ^ k₂)
          (constantLinkC fun ν ↦ (θ ν : ℂ) / ((L ^ k₂ * N₂ : ℕ) : ℂ))
          (twistBlockPhase L k₂ N₂ fun ν ↦ (θ ν : ℂ)))⁻¹ y y' ≤
          CF * Real.exp (-(γF * (ZMod.torusSupDist y y' : ℝ)))) →
      R₁ = (fun θ : Fin 3 → ℝ ↦
        (twistCoarseOperatorC (ZMod.torusCast (L ^ k₁ * N₁))
          (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ ((L ^ k₁ : ℕ) : ℝ)⁻¹
          ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k₁)) (m * (L : ℝ) ^ k₁)
          (fun i ↦ ((θ i + Real.pi : ℝ) : ℂ))).det.re /
        (twistCoarseOperatorC (ZMod.torusCast (L ^ k₁ * N₁))
          (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ ((L ^ k₁ : ℕ) : ℝ)⁻¹
          ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k₁)) (m * (L : ℝ) ^ k₁)
          (fun _ ↦ ((Real.pi : ℝ) : ℂ))).det.re) →
      R₂ = (fun θ : Fin 3 → ℝ ↦
        (twistCoarseOperatorC (ZMod.torusCast (L ^ k₂ * N₂))
          (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ ((L ^ k₂ : ℕ) : ℝ)⁻¹
          ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k₂)) (m * (L : ℝ) ^ k₂)
          (fun i ↦ ((θ i + Real.pi : ℝ) : ℂ))).det.re /
        (twistCoarseOperatorC (ZMod.torusCast (L ^ k₂ * N₂))
          (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ ((L ^ k₂ : ℕ) : ℝ)⁻¹
          ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k₂)) (m * (L : ℝ) ^ k₂)
          (fun _ ↦ ((Real.pi : ℝ) : ℂ))).det.re) →
      Cs = twistPenaltyConst (2 * twistDetConst ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm)
          (enlargedDerivConst (responseScaleConst CF γF))
          (enlargedRadiusConst μm (responseScaleConst CF γF))) C' κ' μm →
      γs = twistPenaltyRate (enlargedRadiusConst μm (responseScaleConst CF γF)) κ' μm →
      |V₁| ≤ e₁ ^ (1 / 4 - 9 * ε) → |V₂| ≤ e₂ ^ (1 / 4 - 9 * ε) →
      towerSize L N₂ k₂ = L * towerSize L N₁ k₁ → 0 < m → m ≤ 1 → 0 < mbar →
      m * ((towerSize L N₁ k₁ : ℕ) : ℝ) = depthMass L mbar d * (L : ℝ) ^ (T + d) →
      |matterDefect L (matterPartition (towerSize L N₁ k₁) q pauli
            (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ
            ((m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) + mc))
          (matterPartition (L * towerSize L N₁ k₁) q pauli
            (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ
            ((m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) + mc))| ≤
          ((L : ℝ) ^ 3 + 1) * (C * -Real.log (1 - Real.exp (-(κ * (L : ℝ)⁻¹))) + 1) ∧
        matterDefect L (matterPartition (towerSize L N₁ k₁) q pauli
            (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ
            ((m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) + mc))
          (matterPartition (L * towerSize L N₁ k₁) q pauli
            (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ
            ((m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) + mc)) ≤
          ((L : ℝ) ^ 3 + 1) * (C * -Real.log (1 - Real.exp (-(κ * (L : ℝ)⁻¹))) + 1) := by
  obtain ⟨κ, hκ, C, hC, hcp⟩ :=
    exists_matterDefect_matterPartition_le_of_remainder_twist_perStop
    isHermitian_pauli pauli_mul_add_pauli_mul sum_smul_bondDirection_standard standardWeights_pos
    hρ hρ1
  obtain ⟨κ', hκ', C', hC', htw⟩ :=
    exists_abs_log_twistCoarseRatio_sub_log_fineTwistRatio_le_wilson hρ hρ1.le
  refine ⟨κ, hκ, C, hC, κ', hκ', C', hC', ?_⟩
  intro L _ ιb _ b N₁ k₁ N₂ k₂ _ _ F₁ F₂ _ _ _ _ _ _ _ _ _ _ f₁ f₂ dl q m mc εv v₁ v₂ C₀ Cs γs p₁ p₂
    ε e₁ e₂ V₁ V₂ mbar μm CF γF p₀ T d R₁ R₂ hL hL2 hq hf₁ hf₂ hdl hdl3 hm₁ hm₂ hv₁ hv₂ h28₁ h28₂
    hC₀ hp₁ hp₂ hε hε200 he₁ he₂ hs₃₁ hs₃₂ hs₅₁ hs₅₂ hs₆₁ hs₆₂ hrem₁ hrem₂ hk₁ hk₂ hμm hμm₁ hμ₁ hμm₂
    hμ₂ hγF hγF1 h𝒮 hS₁ hS₂ hR₁ hR₂ hCs hγs hV₁ hV₂ h₁₂ hm hm1 hmbar hmn
  subst hR₁ hR₂ hCs hγs
  have hL1 : 1 < L := by omega
  have T₁ := htw (L := L) (k := k₁) (J := N₁) (ZMod.torusCast (L ^ k₁ * N₁))
    (towerSize L N₁ k₁) hL1 hL hk₁ (fun ν ↦ ZMod.torusCast_single _ ν) hμm hμm₁ hμ₁ hγF hγF1 h𝒮
    hS₁ hm hm1 (mul_towerSize_eq_mul_pow_mul L N₁ k₁ m)
  have T₂ := htw (L := L) (k := k₂) (J := N₂) (ZMod.torusCast (L ^ k₂ * N₂))
    (towerSize L N₂ k₂) hL1 hL hk₂ (fun ν ↦ ZMod.torusCast_single _ ν) hμm hμm₂ hμ₂ hγF hγF1 h𝒮
    hS₂ hm hm1 (mul_towerSize_eq_mul_pow_mul L N₂ k₂ m)
  have hμ0₁ : 0 ≤ m * (L : ℝ) ^ k₁ := hμm.le.trans hμm₁
  have hμ0₂ : 0 ≤ m * (L : ℝ) ^ k₂ := hμm.le.trans hμm₂
  exact hcp b N₁ k₁ N₂ k₂ f₁ f₂ hL hL2 hq hf₁ hf₂ hdl hdl3 hm₁ hm₂ hv₁ hv₂ h28₁ h28₂ hC₀ hp₁ hp₂ hε
    hε200 he₁
    he₂ hs₃₁ hs₃₂ hs₅₁ hs₅₂ hs₆₁ hs₆₂ hrem₁ hrem₂ (fun θ ↦ (T₁ θ).2.2.2.2)
    (fun θ ↦ (T₂ θ).2.2.2.2) (fun θ ↦ (T₁ θ).2.2.1) (fun θ ↦ (T₂ θ).2.2.1)
    (integrable_twistCoarseRatio_antiperiodic_wilson _ hρ hL1 hk₁
      (fun ν ↦ ZMod.torusCast_single _ ν) hμ0₁)
    (integrable_twistCoarseRatio_antiperiodic_wilson _ hρ hL1 hk₂
      (fun ν ↦ ZMod.torusCast_single _ ν) hμ0₂)
    hV₁ hV₂ h₁₂ hm hm1 hmbar hmn

-- The statement at `ρ = 1/2` is the instance `ρ = 1/2` of the statement above.
example : type_of% @exists_matterDefect_matterPartition_le_of_remainder_terminalInput_perStop :=
  exists_matterDefect_matterPartition_le_of_remainder_terminalInput_perStop_wilson (ρ := 1 / 2)
    (by norm_num) (by norm_num)

/-- WEAKER THAN THE PRINT, said first: as
`exists_matterDefect_matterPartition_le_of_remainder_perStop` but the restriction `ρ = 1/2` (the
premise `hrem` at both stops with `R_i = R^tw`, the stop data; the coarse constant `2C_D` at
existential `C^F`, `γ^F`).
**thm:term-common-partition at the source's chamber data with the terminal input discharged, a
log-charge and a curvature threshold per stop, at every Wilson parameter `0 < ρ < 1`** (QED3.tex
31a47c5 l.15103–15149): REDUCTION, NOT the source statement, on the premises of that statement at
`ρ`; the constants after `ρ`. GENERALISATION: the proof at `ρ = 1/2` with the forms at `ρ` of
`exists_matterDefect_matterPartition_le_of_remainder_terminalInput_perStop` and of the terminal
input. -/
theorem exists_matterDefect_matterPartition_le_of_remainder_perStop_wilson {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ κ > 0, ∃ C, 0 ≤ C ∧ ∃ κ' > 0, ∃ C' ≥ 0, ∃ CF ≥ 1, ∃ γF > 0, γF ≤ 1 ∧
      1 ≤ responseScaleConst CF γF ∧ ∀ {L : ℕ} [NeZero L] {ιb : Type v} [Fintype ιb]
      (b : OrthonormalBasis ιb ℝ (blockAxialKernel (Fin 3) L)) (N₁ k₁ N₂ k₂ : ℕ) [NeZero N₁]
      [NeZero N₂] {F₁ F₂ : Type u} [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁]
      [FiniteDimensional ℝ F₁] [MeasurableSpace F₁] [BorelSpace F₁] [NormedAddCommGroup F₂]
      [InnerProductSpace ℝ F₂] [FiniteDimensional ℝ F₂] [MeasurableSpace F₂] [BorelSpace F₂]
      (f₁ : F₁ →ₗᵢ[ℝ] EuclideanSpace ℝ
        (CubicalCell (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ towerSize L N₁ k₁) i)) (Fin 3) 1))
      (f₂ : F₂ →ₗᵢ[ℝ] EuclideanSpace ℝ
        (CubicalCell (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ towerSize L N₂ k₂) i)) (Fin 3) 1))
      {dl : List (Fin 3)} {q m mc εv v₁ v₂ C₀ Cs γs p₁ p₂ ε e₁ e₂ V₁ V₂ mbar μm : ℝ} {p₀ T d : ℕ}
      {R₁ R₂ : (Fin 3 → ℝ) → ℝ},
      Odd L → 2 ≤ L → 0 < q →
      (∀ x, x ∈ Set.range f₁ ↔ ∀ u ∈ cocycles ℝ
        (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N₁ k₁) i))) 1,
          ∑ c, u c * x.ofLp c = 0) →
      (∀ x, x ∈ Set.range f₂ ↔ ∀ u ∈ cocycles ℝ
        (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N₂ k₂) i))) 1,
          ∑ c, u c * x.ofLp c = 0) →
      dl.Nodup → 2 + 1 < 2 + dl.length → (∀ μ ∈ dl, 2 ≤ towerSize L N₁ k₁) →
      (∀ μ ∈ dl, 2 ≤ towerSize L N₂ k₂) →
      1 ≤ v₁ → 1 ≤ v₂ → 28 ≤ p₀ * v₁ ^ (p₀ - 1) → 28 ≤ p₀ * v₂ ^ (p₀ - 1) → 1 ≤ C₀ →
      0 ≤ p₁ → 0 ≤ p₂ →
      0 ≤ ε → ε ≤ 1 / 200 → 0 < e₁ → 0 < e₂ →
      e₁ ^ (1 / 4 - 9 * ε) ≤ 1 / 8 → e₂ ^ (1 / 4 - 9 * ε) ≤ 1 / 8 →
      12 * (N₁ : ℝ) ^ 3 * (Real.exp (-v₁ ^ p₀ / 2) + Real.exp (-p₁ ^ 2 / (2 * C₀ ^ 2))) ≤ e₁ →
      12 * (N₂ : ℝ) ^ 3 * (Real.exp (-v₂ ^ p₀ / 2) + Real.exp (-p₂ ^ 2 / (2 * C₀ ^ 2))) ≤ e₂ →
      Cs * (N₁ : ℝ) ^ 2 * Real.exp (-(γs * N₁)) ≤ e₁ →
      Cs * (N₂ : ℝ) ^ 2 * Real.exp (-(γs * N₂)) ≤ e₂ →
      (∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) N₁ (towerCurlScale L (Fin 3) k₁ * p₁),
        dirMean A = 0 → ∃ r : ℂ, towerFineDensity L (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ b
          k₁ N₁ (fun j : Fin k₁ ↦ (v₁ + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀) εv q
          (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) mc
          (fun _ ↦ ((Real.pi / (q * (towerSize L N₁ k₁ : ℕ)) : ℝ) : ℂ))
          (A + fun l ↦ θ l.dir / (q * N₁)) =
          (((det (chamberDirac (ZMod.torusCast (towerSize L N₁ k₁))
              (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ)
              ρ (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
              (constantLink fun _ ↦ Real.pi / ((towerSize L N₁ k₁ : ℕ) : ℝ)))).re /
            (det (chamberDiracC (ZMod.torusCast (towerSize L N₁ k₁))
              (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ)
              ρ (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) 1)).re *
            (Real.exp (-V₁) * R₁ θ) : ℝ) : ℂ) * (1 + r) ∧ ‖r‖ ≤ 1 / 2 * e₁ ^ (1 / 4 - 9 * ε)) →
      (∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) N₂ (towerCurlScale L (Fin 3) k₂ * p₂),
        dirMean A = 0 → ∃ r : ℂ, towerFineDensity L (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ b
          k₂ N₂ (fun j : Fin k₂ ↦ (v₂ + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀) εv q
          (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) mc
          (fun _ ↦ ((Real.pi / (q * (towerSize L N₂ k₂ : ℕ)) : ℝ) : ℂ))
          (A + fun l ↦ θ l.dir / (q * N₂)) =
          (((det (chamberDirac (ZMod.torusCast (towerSize L N₂ k₂))
              (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ)
              ρ (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
              (constantLink fun _ ↦ Real.pi / ((towerSize L N₂ k₂ : ℕ) : ℝ)))).re /
            (det (chamberDiracC (ZMod.torusCast (towerSize L N₂ k₂))
              (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ)
              ρ (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) 1)).re *
            (Real.exp (-V₂) * R₂ θ) : ℝ) : ℂ) * (1 + r) ∧ ‖r‖ ≤ 1 / 2 * e₂ ^ (1 / 4 - 9 * ε)) →
      1 ≤ k₁ → 1 ≤ k₂ → 0 < μm → μm ≤ m * (L : ℝ) ^ k₁ → m * (L : ℝ) ^ k₁ ≤ 1 →
      μm ≤ m * (L : ℝ) ^ k₂ → m * (L : ℝ) ^ k₂ ≤ 1 →
      R₁ = (fun θ : Fin 3 → ℝ ↦
        (twistCoarseOperatorC (ZMod.torusCast (L ^ k₁ * N₁))
          (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ ((L ^ k₁ : ℕ) : ℝ)⁻¹
          ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k₁)) (m * (L : ℝ) ^ k₁)
          (fun i ↦ ((θ i + Real.pi : ℝ) : ℂ))).det.re /
        (twistCoarseOperatorC (ZMod.torusCast (L ^ k₁ * N₁))
          (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ ((L ^ k₁ : ℕ) : ℝ)⁻¹
          ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k₁)) (m * (L : ℝ) ^ k₁)
          (fun _ ↦ ((Real.pi : ℝ) : ℂ))).det.re) →
      R₂ = (fun θ : Fin 3 → ℝ ↦
        (twistCoarseOperatorC (ZMod.torusCast (L ^ k₂ * N₂))
          (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ ((L ^ k₂ : ℕ) : ℝ)⁻¹
          ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k₂)) (m * (L : ℝ) ^ k₂)
          (fun i ↦ ((θ i + Real.pi : ℝ) : ℂ))).det.re /
        (twistCoarseOperatorC (ZMod.torusCast (L ^ k₂ * N₂))
          (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ ((L ^ k₂ : ℕ) : ℝ)⁻¹
          ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k₂)) (m * (L : ℝ) ^ k₂)
          (fun _ ↦ ((Real.pi : ℝ) : ℂ))).det.re) →
      Cs = twistPenaltyConst (2 * twistDetConst ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm)
          (enlargedDerivConst (responseScaleConst CF γF))
          (enlargedRadiusConst μm (responseScaleConst CF γF))) C' κ' μm →
      γs = twistPenaltyRate (enlargedRadiusConst μm (responseScaleConst CF γF)) κ' μm →
      |V₁| ≤ e₁ ^ (1 / 4 - 9 * ε) → |V₂| ≤ e₂ ^ (1 / 4 - 9 * ε) →
      towerSize L N₂ k₂ = L * towerSize L N₁ k₁ → 0 < m → m ≤ 1 → 0 < mbar →
      m * ((towerSize L N₁ k₁ : ℕ) : ℝ) = depthMass L mbar d * (L : ℝ) ^ (T + d) →
      |matterDefect L (matterPartition (towerSize L N₁ k₁) q pauli
            (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ
            ((m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) + mc))
          (matterPartition (L * towerSize L N₁ k₁) q pauli
            (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ
            ((m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) + mc))| ≤
          ((L : ℝ) ^ 3 + 1) * (C * -Real.log (1 - Real.exp (-(κ * (L : ℝ)⁻¹))) + 1) ∧
        matterDefect L (matterPartition (towerSize L N₁ k₁) q pauli
            (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ
            ((m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) + mc))
          (matterPartition (L * towerSize L N₁ k₁) q pauli
            (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ
            ((m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) + mc)) ≤
          ((L : ℝ) ^ 3 + 1) * (C * -Real.log (1 - Real.exp (-(κ * (L : ℝ)⁻¹))) + 1) := by
  obtain ⟨κ, hκ, C, hC, κ', hκ', C', hC', hcp⟩ :=
    exists_matterDefect_matterPartition_le_of_remainder_terminalInput_perStop_wilson hρ hρ1
  obtain ⟨CF, hCF, γF, hγF, hγF1, h𝒮, hT⟩ :=
    exists_blockMajorant_inv_blockedOperatorC_twist_le_pauli_wilson hρ
  refine ⟨κ, hκ, C, hC, κ', hκ', C', hC', CF, hCF, γF, hγF, hγF1, h𝒮, ?_⟩
  intro L _ ιb _ b N₁ k₁ N₂ k₂ _ _ F₁ F₂ _ _ _ _ _ _ _ _ _ _ f₁ f₂ dl q m mc εv v₁ v₂ C₀ Cs γs p₁ p₂
    ε e₁ e₂ V₁ V₂ mbar μm p₀ T d R₁ R₂ hL hL2 hq hf₁ hf₂ hdl hdl3 hm₁ hm₂ hv₁ hv₂ h28₁ h28₂ hC₀ hp₁
    hp₂ hε hε200 he₁ he₂ hs₃₁ hs₃₂ hs₅₁ hs₅₂ hs₆₁ hs₆₂ hrem₁ hrem₂ hk₁ hk₂ hμm hμm₁ hμ₁ hμm₂ hμ₂ hR₁
    hR₂ hCs hγs hV₁ hV₂ h₁₂ hm hm1 hmbar hmn
  have hL1 : 1 < L := by omega
  obtain ⟨hb₁, hb₁'⟩ := half_le_runningPenalty_and_le_one hL1 hk₁
  obtain ⟨hb₂, hb₂'⟩ := half_le_runningPenalty_and_le_one hL1 hk₂
  exact hcp b N₁ k₁ N₂ k₂ f₁ f₂ hL hL2 hq hf₁ hf₂ hdl hdl3 hm₁ hm₂ hv₁ hv₂ h28₁ h28₂ hC₀ hp₁ hp₂ hε
    hε200 he₁
    he₂ hs₃₁ hs₃₂ hs₅₁ hs₅₂ hs₆₁ hs₆₂ hrem₁ hrem₂ hk₁ hk₂ hμm hμm₁ hμ₁ hμm₂ hμ₂ hγF hγF1 h𝒮
    (fun θ y y' ↦ (hT L k₁ N₁ (ZMod.torusCast (L ^ k₁ * N₁)) (fun ν ↦ ZMod.torusCast_single _ ν)
      _ _ (hμm.le.trans hμm₁) hμ₁ hb₁ hb₁' θ).2 y y')
    (fun θ y y' ↦ (hT L k₂ N₂ (ZMod.torusCast (L ^ k₂ * N₂)) (fun ν ↦ ZMod.torusCast_single _ ν)
      _ _ (hμm.le.trans hμm₂) hμ₂ hb₂ hb₂' θ).2 y y')
    hR₁ hR₂ hCs hγs hV₁ hV₂ h₁₂ hm hm1 hmbar hmn

-- The statement at `ρ = 1/2` is the instance `ρ = 1/2` of the statement above.
example : type_of% @exists_matterDefect_matterPartition_le_of_remainder_perStop :=
  exists_matterDefect_matterPartition_le_of_remainder_perStop_wilson (ρ := 1 / 2) (by norm_num)
    (by norm_num)

end AbelianGauge

end PerStop

section CommonPartition

open MeasureTheory ProbabilityTheory CubicalCochain CubicalCell AffineSignedPerm Matrix
  LatticeGauge LatticeGauge.Abelian ChamberDirac Finset
open AbelianGauge.Extraction
open scoped NNReal ComplexOrder

namespace AbelianGauge

/-- WEAKER THAN THE PRINT, said first: as
`exists_constants_matterDefect_matterPartition_le_of_flowStops_printedUnits` but the restriction
`ρ = 1/2` (its premises, all standing: at each stop M1, VAC, M2 in print units and the reading
`ε_B = 2 e_i C₀ ℓ_i² P_i ≤ c_δ`, the kernel clause, the reading of the tower density, the
premises of the per-stop comparison other than `hrem`; the two cube index types in one
universe).
**thm:term-common-partition with prop:term-remainder in the print's units at two stops of one
flow, with `𝒮`, `M₀`, `c_δ` bound after `ρ` and `α` and before `L`, at every Wilson parameter
`0 < ρ < 1`** (QED3.tex 31a47c5 l.15103–15149 through l.14961–14971; the RG sections have
`0 < ρ < 1`, l.10244): REDUCTION, NOT the source statement, on the premises of that statement at
`ρ`. GENERALISATION: the proof at `ρ = 1/2` with
`exists_matterDefect_matterPartition_le_of_remainder_perStop_wilson` and
`exists_constants_forall_density_eq_mul_one_add_of_flowStop_printedUnits_wilson`. BINDER ORDER:
`ρ`, `α`; then as that statement (the comparison's constants, then `𝒮`, `M₀`, `c_δ`, then `L`, the
basis, `m`, `p`, `ε`, then `ē`; no constant later than in the print's order, l.20847–20849). -/
theorem exists_constants_matterDefect_matterPartition_le_of_flowStops_printedUnits_wilson
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ κ > 0, ∃ C, 0 ≤ C ∧ ∃ κ' > 0, ∃ C' ≥ 0, ∃ CF ≥ 1, ∃ γF > 0, γF ≤ 1 ∧
      1 ≤ responseScaleConst CF γF ∧
      ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ M₀ : ℝ, ∃ cδ : ℝ, 0 < cδ ∧
      ∀ (L : ℕ) [NeZero L], Odd L → 13 ≤ L → ∀ {κb : Type*} [Fintype κb],
        OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L) → ∀ (m : ℕ) (p : ℝ) {ε : ℝ},
      0 ≤ ε → ε ≤ 1 / 200 →
      ∃ ē : ℝ, 0 < ē ∧
      ∀ {CP γP : ℝ}, 0 ≤ CP → 0 < γP →
      (∀ (n N : ℕ) [NeZero n] [NeZero N], Odd n →
        ∀ (z' : Fin 3 → ZMod N) (ν : Fin 3) (y : Fin 3 → ZMod (n * N)) (μ : Fin 3),
          |(lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
              LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ) ⟨y, μ⟩| ≤
            CP * (n : ℝ)⁻¹ *
              Real.exp (-(γP * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖))) →
      ∀ {ιb : Type v} [Fintype ιb] (b : OrthonormalBasis ιb ℝ (blockAxialKernel (Fin 3) L))
        {mf mc εvf v₁ v₂ V₁ V₂ : ℝ} {p₀ : ℕ} {R₁ R₂ : (Fin 3 → ℝ) → ℝ},
      ∀ (r K : ℕ) (vK : ℝ), 0 < vK →
      (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) → (31 * L + 16 : ℝ) < vK ^ r →
      ∀ {q : ℝ}, q = Real.exp (-depthLogCharge L vK K) →
      ∀ T₁ : ℕ,
      depthSizeIndex L m r T₁ vK 0 ≤ 0 → stopDepth L m r T₁ vK < K →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T₁ K vK)) ≤ ē →
      ∀ j₁ : ℕ, j₁ + 1 = stopLevel L m r T₁ K vK →
      ∀ P₁ : ℝ, 0 ≤ P₁ → P₁ ≤ depthLogCharge L vK (K - (j₁ + 1)) ^ p →
      ∀ {N₁ : ℕ} [NeZero N₁], N₁ = L * (L ^ m * chamberFlowSide L m T₁ K (j₁ + 1)) →
      ∀ {e₁ : ℝ}, e₁ = Real.exp (-depthLogCharge L vK (K - (j₁ + 1))) →
      ∀ (μk₁ : ℝ) (sc₁ K'₁ : ℕ) [NeZero K'₁] [LinearOrder ((Fin 3 → ZMod N₁) × (Fin 2 ⊕ Fin 2))]
        [LinearOrder (ActivityLeg (L ^ (j₁ + 1) * N₁) sc₁ (Fin 2 ⊕ Fin 2))] {Cb₁ : Type w}
        [Fintype Cb₁] [DecidableEq Cb₁] (cube₁ : ChamberSite (L ^ (j₁ + 1) * N₁) → Cb₁)
            (εv₁ ms₁ : ℂ)
        (Pol₁ : Finset (Finset Cb₁))
        (𝔓₁ : Finset Cb₁ → (LatticeLink (Fin 3 → ZMod (L ^ (j₁ + 1) * N₁)) (Fin 3) → ℂ) → ℂ)
        (𝓔₁ : Finset Cb₁ → (LatticeLink (Fin 3 → ZMod (L ^ (j₁ + 1) * N₁)) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ (j₁ + 1) * N₁)) (Fin 3) → ℂ) →
            ExteriorAlgebra ℂ (ActivityLeg (L ^ (j₁ + 1) * N₁) sc₁ (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
        (h𝓔₁ : ∀ X ζ, 𝓔₁ X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _))
        (Y₁ : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod N₁) (Fin 3) → ℝ) → ℂ)
        (Λ₁ : (Fin 3 → ℝ) → ℂ) (cR₁ : (Fin 3 → ℝ) → ℝ) (cκ₁ cfl₁ κ₁ : ℝ)
        (h₁ : ActivityLeg (L ^ (j₁ + 1) * N₁) sc₁ (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
            (d₁ : Finset Cb₁ → ℝ)
        (wt₁ : ((Fin 3 → ZMod N₁) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℝ) [Fact (∀ g, 0 < wt₁ g)],
      (∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) N₁ P₁,
        dirMean A = 0 →
        Y₁ θ A = Λ₁ θ * chamberTerminalDensity ρ μk₁ L (j₁ + 1) N₁ sc₁ rfl cube₁ e₁ α
          (fun _ ↦ Real.pi / e₁) εv₁ ms₁ Pol₁ 𝔓₁ 𝓔₁ h𝓔₁
          (A - gradient (Pi.single · 1) (basePointPotential A 0) +
            fun l : LatticeLink (Fin 3 → ZMod N₁) (Fin 3) ↦ θ l.dir / (e₁ * N₁)) 0) →
      (∀ θ : Fin 3 → ℝ, Λ₁ θ * (Complex.exp (-(εv₁ * (N₁ : ℂ) ^ 3) + ∑ X ∈ Pol₁, 𝔓₁ X 0) *
          ((twistCoarseOperatorC (ZMod.torusCast (L ^ (j₁ + 1) * N₁)) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ ((L ^ (j₁ + 1) : ℕ) : ℝ)⁻¹
              (blockPenaltyCoeff L (j₁ + 1)) μk₁
              (fun ν ↦ ((θ ν + Real.pi : ℝ) : ℂ))).det /
            (twistCoarseOperatorC (ZMod.torusCast (L ^ (j₁ + 1) * N₁)) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ ((L ^ (j₁ + 1) : ℕ) : ℝ)⁻¹
              (blockPenaltyCoeff L (j₁ + 1)) μk₁
              (fun _ ↦ ((Real.pi : ℝ) : ℂ))).det)) = ((cR₁ θ : ℝ) : ℂ)) →
      activityNorm h₁ κ₁ d₁ (connectionDomain (ι := Fin 3) (L ^ (j₁ + 1)) N₁ (L ^ m)
          ((L : ℝ) * ((L ^ m : ℕ) : ℝ)) α (connectionThreshold e₁ ε 1) (connectionThreshold e₁ ε 2)
          (connectionThreshold e₁ ε 3) (e₁ ^ (-1 + 2 * ε)) (e₁ ^ (-1 + 3 * ε))) 𝓔₁ ≤
        ENNReal.ofReal (e₁ ^ (1 / 4 - 7 * ε)) →
      ‖ms₁‖ ≤ e₁ ^ (3 / 4 - 8 * ε) →
      2 * e₁ * terminalCalibConst CP γP CF γF * (N₁ : ℝ) ^ 2 * P₁ ≤ cδ →
      4 * terminalCalibConst CP γP CF γF * (N₁ : ℝ) ^ 2 * P₁ ≤ e₁ ^ (-ε) →
      0 < μk₁ → μk₁ ≤ 1 →
      sc₁ * K'₁ = L ^ (j₁ + 1) * N₁ → L ^ (j₁ + 1) ∣ sc₁ → Odd (sc₁ / L ^ (j₁ + 1)) →
      3 * sc₁ + L ^ (j₁ + 1) ≤ L ^ (j₁ + 1) * N₁ → 4 * L ^ (j₁ + 1) < sc₁ →
      M₀ * ((L ^ (j₁ + 1) : ℕ) : ℝ) ≤ sc₁ →
      226 * 𝒮 ^ 2 ≤ terminalCalibConst CP γP CF γF ^ 2 →
      0 ≤ cκ₁ → 0 ≤ cfl₁ →
      8 * terminalCalibConst CP γP CF γF ^ 2 * (N₁ : ℝ) ^ 6 *
          ((blockPenaltyCoeff (L : ℝ) (j₁ + 1))⁻¹ + μk₁⁻¹) ≤ e₁ ^ (-ε / 2) →
      4 * (2 * terminalCalibConst CP γP CF γF + cκ₁ + 5 * cfl₁ + 6) * (N₁ : ℝ) ^ 3 ≤ e₁ ^ (-ε) →
      e₁ ^ (1 / 4 - 9 * ε) ≤ 1 / 8 →
      (∀ g, e₁ ^ (-(1 / 4) + ε) ≤ h₁ g) → (∀ Z ∈ Pol₁, Z.Nonempty) →
      (∀ y, ∑ Z ∈ Pol₁ with y ∈ Z, Real.exp (-κ₁ * d₁ Z) ≤ cκ₁) →
      (Fintype.card Cb₁ : ℝ) ≤ (N₁ : ℝ) ^ 3 →
      (∀ g, wt₁ g = (terminalCalibConst CP γP CF γF)⁻¹ * e₁ ^ (-(1 / 4) + ε)) →
      (∀ (θ : Fin 3 → ℝ) (A : LatticeLink (Fin 3 → ZMod N₁) (Fin 3) → ℝ),
        Y₁ θ A =
          towerFineDensity L (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
              (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ b (j₁ + 1) N₁
              (fun j : Fin (j₁ + 1) ↦ (v₁ + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀) εvf q
              (mf + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) mc
              (fun _ ↦ ((Real.pi / (q * (towerSize L N₁ (j₁ + 1) : ℕ)) : ℝ) : ℂ))
              (towerCurlScale L (Fin 3) (j₁ + 1) • (A + fun l ↦
                θ l.dir / (q * towerCurlScale L (Fin 3) (j₁ + 1) * N₁)))) →
      (∀ θ : Fin 3 → ℝ, cR₁ θ =
          (det (chamberDirac (ZMod.torusCast (towerSize L N₁ (j₁ + 1)))
              (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
              (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ)
              ρ (mf + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
              (constantLink fun _ ↦ Real.pi / ((towerSize L N₁ (j₁ + 1) : ℕ) : ℝ)))).re /
          (det (chamberDiracC (ZMod.torusCast (towerSize L N₁ (j₁ + 1)))
              (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
              (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ)
              ρ (mf + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) 1)).re *
          (Real.exp (-V₁) * R₁ θ)) →
      ∀ T₂ : ℕ,
      depthSizeIndex L m r T₂ vK 0 ≤ 0 → stopDepth L m r T₂ vK < K →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T₂ K vK)) ≤ ē →
      ∀ j₂ : ℕ, j₂ + 1 = stopLevel L m r T₂ K vK →
      ∀ P₂ : ℝ, 0 ≤ P₂ → P₂ ≤ depthLogCharge L vK (K - (j₂ + 1)) ^ p →
      ∀ {N₂ : ℕ} [NeZero N₂], N₂ = L * (L ^ m * chamberFlowSide L m T₂ K (j₂ + 1)) →
      ∀ {e₂ : ℝ}, e₂ = Real.exp (-depthLogCharge L vK (K - (j₂ + 1))) →
      ∀ (μk₂ : ℝ) (sc₂ K'₂ : ℕ) [NeZero K'₂] [LinearOrder ((Fin 3 → ZMod N₂) × (Fin 2 ⊕ Fin 2))]
        [LinearOrder (ActivityLeg (L ^ (j₂ + 1) * N₂) sc₂ (Fin 2 ⊕ Fin 2))] {Cb₂ : Type w}
        [Fintype Cb₂] [DecidableEq Cb₂] (cube₂ : ChamberSite (L ^ (j₂ + 1) * N₂) → Cb₂)
            (εv₂ ms₂ : ℂ)
        (Pol₂ : Finset (Finset Cb₂))
        (𝔓₂ : Finset Cb₂ → (LatticeLink (Fin 3 → ZMod (L ^ (j₂ + 1) * N₂)) (Fin 3) → ℂ) → ℂ)
        (𝓔₂ : Finset Cb₂ → (LatticeLink (Fin 3 → ZMod (L ^ (j₂ + 1) * N₂)) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ (j₂ + 1) * N₂)) (Fin 3) → ℂ) →
            ExteriorAlgebra ℂ (ActivityLeg (L ^ (j₂ + 1) * N₂) sc₂ (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
        (h𝓔₂ : ∀ X ζ, 𝓔₂ X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _))
        (Y₂ : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod N₂) (Fin 3) → ℝ) → ℂ)
        (Λ₂ : (Fin 3 → ℝ) → ℂ) (cR₂ : (Fin 3 → ℝ) → ℝ) (cκ₂ cfl₂ κ₂ : ℝ)
        (h₂ : ActivityLeg (L ^ (j₂ + 1) * N₂) sc₂ (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
            (d₂ : Finset Cb₂ → ℝ)
        (wt₂ : ((Fin 3 → ZMod N₂) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℝ) [Fact (∀ g, 0 < wt₂ g)],
      (∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) N₂ P₂,
        dirMean A = 0 →
        Y₂ θ A = Λ₂ θ * chamberTerminalDensity ρ μk₂ L (j₂ + 1) N₂ sc₂ rfl cube₂ e₂ α
          (fun _ ↦ Real.pi / e₂) εv₂ ms₂ Pol₂ 𝔓₂ 𝓔₂ h𝓔₂
          (A - gradient (Pi.single · 1) (basePointPotential A 0) +
            fun l : LatticeLink (Fin 3 → ZMod N₂) (Fin 3) ↦ θ l.dir / (e₂ * N₂)) 0) →
      (∀ θ : Fin 3 → ℝ, Λ₂ θ * (Complex.exp (-(εv₂ * (N₂ : ℂ) ^ 3) + ∑ X ∈ Pol₂, 𝔓₂ X 0) *
          ((twistCoarseOperatorC (ZMod.torusCast (L ^ (j₂ + 1) * N₂)) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ ((L ^ (j₂ + 1) : ℕ) : ℝ)⁻¹
              (blockPenaltyCoeff L (j₂ + 1)) μk₂
              (fun ν ↦ ((θ ν + Real.pi : ℝ) : ℂ))).det /
            (twistCoarseOperatorC (ZMod.torusCast (L ^ (j₂ + 1) * N₂)) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ ((L ^ (j₂ + 1) : ℕ) : ℝ)⁻¹
              (blockPenaltyCoeff L (j₂ + 1)) μk₂
              (fun _ ↦ ((Real.pi : ℝ) : ℂ))).det)) = ((cR₂ θ : ℝ) : ℂ)) →
      activityNorm h₂ κ₂ d₂ (connectionDomain (ι := Fin 3) (L ^ (j₂ + 1)) N₂ (L ^ m)
          ((L : ℝ) * ((L ^ m : ℕ) : ℝ)) α (connectionThreshold e₂ ε 1) (connectionThreshold e₂ ε 2)
          (connectionThreshold e₂ ε 3) (e₂ ^ (-1 + 2 * ε)) (e₂ ^ (-1 + 3 * ε))) 𝓔₂ ≤
        ENNReal.ofReal (e₂ ^ (1 / 4 - 7 * ε)) →
      ‖ms₂‖ ≤ e₂ ^ (3 / 4 - 8 * ε) →
      2 * e₂ * terminalCalibConst CP γP CF γF * (N₂ : ℝ) ^ 2 * P₂ ≤ cδ →
      4 * terminalCalibConst CP γP CF γF * (N₂ : ℝ) ^ 2 * P₂ ≤ e₂ ^ (-ε) →
      0 < μk₂ → μk₂ ≤ 1 →
      sc₂ * K'₂ = L ^ (j₂ + 1) * N₂ → L ^ (j₂ + 1) ∣ sc₂ → Odd (sc₂ / L ^ (j₂ + 1)) →
      3 * sc₂ + L ^ (j₂ + 1) ≤ L ^ (j₂ + 1) * N₂ → 4 * L ^ (j₂ + 1) < sc₂ →
      M₀ * ((L ^ (j₂ + 1) : ℕ) : ℝ) ≤ sc₂ →
      226 * 𝒮 ^ 2 ≤ terminalCalibConst CP γP CF γF ^ 2 →
      0 ≤ cκ₂ → 0 ≤ cfl₂ →
      8 * terminalCalibConst CP γP CF γF ^ 2 * (N₂ : ℝ) ^ 6 *
          ((blockPenaltyCoeff (L : ℝ) (j₂ + 1))⁻¹ + μk₂⁻¹) ≤ e₂ ^ (-ε / 2) →
      4 * (2 * terminalCalibConst CP γP CF γF + cκ₂ + 5 * cfl₂ + 6) * (N₂ : ℝ) ^ 3 ≤ e₂ ^ (-ε) →
      e₂ ^ (1 / 4 - 9 * ε) ≤ 1 / 8 →
      (∀ g, e₂ ^ (-(1 / 4) + ε) ≤ h₂ g) → (∀ Z ∈ Pol₂, Z.Nonempty) →
      (∀ y, ∑ Z ∈ Pol₂ with y ∈ Z, Real.exp (-κ₂ * d₂ Z) ≤ cκ₂) →
      (Fintype.card Cb₂ : ℝ) ≤ (N₂ : ℝ) ^ 3 →
      (∀ g, wt₂ g = (terminalCalibConst CP γP CF γF)⁻¹ * e₂ ^ (-(1 / 4) + ε)) →
      (∀ (θ : Fin 3 → ℝ) (A : LatticeLink (Fin 3 → ZMod N₂) (Fin 3) → ℝ),
        Y₂ θ A =
          towerFineDensity L (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
              (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ b (j₂ + 1) N₂
              (fun j : Fin (j₂ + 1) ↦ (v₂ + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀) εvf q
              (mf + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) mc
              (fun _ ↦ ((Real.pi / (q * (towerSize L N₂ (j₂ + 1) : ℕ)) : ℝ) : ℂ))
              (towerCurlScale L (Fin 3) (j₂ + 1) • (A + fun l ↦
                θ l.dir / (q * towerCurlScale L (Fin 3) (j₂ + 1) * N₂)))) →
      (∀ θ : Fin 3 → ℝ, cR₂ θ =
          (det (chamberDirac (ZMod.torusCast (towerSize L N₂ (j₂ + 1)))
              (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
              (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ)
              ρ (mf + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
              (constantLink fun _ ↦ Real.pi / ((towerSize L N₂ (j₂ + 1) : ℕ) : ℝ)))).re /
          (det (chamberDiracC (ZMod.torusCast (towerSize L N₂ (j₂ + 1)))
              (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
              (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ)
              ρ (mf + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) 1)).re *
          (Real.exp (-V₂) * R₂ θ)) →
      ∀ {F₁ F₂ : Type u} [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁]
        [FiniteDimensional ℝ F₁] [MeasurableSpace F₁] [BorelSpace F₁] [NormedAddCommGroup F₂]
        [InnerProductSpace ℝ F₂] [FiniteDimensional ℝ F₂] [MeasurableSpace F₂] [BorelSpace F₂]
        (f₁ : F₁ →ₗᵢ[ℝ] EuclideanSpace ℝ
          (CubicalCell (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ towerSize L N₁ (j₁ + 1)) i)) (Fin 3) 1))
        (f₂ : F₂ →ₗᵢ[ℝ] EuclideanSpace ℝ
          (CubicalCell (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ towerSize L N₂ (j₂ + 1)) i)) (Fin 3) 1))
        {dl : List (Fin 3)} {Cs γs mbar μm : ℝ} {Tm d : ℕ},
      (∀ x, x ∈ Set.range f₁ ↔ ∀ u ∈ cocycles ℝ
        (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N₁
            (j₁ + 1)) i))) 1,
          ∑ c, u c * x.ofLp c = 0) →
      (∀ x, x ∈ Set.range f₂ ↔ ∀ u ∈ cocycles ℝ
        (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N₂
            (j₂ + 1)) i))) 1,
          ∑ c, u c * x.ofLp c = 0) →
      dl.Nodup → 2 + 1 < 2 + dl.length → (∀ μ ∈ dl, 2 ≤ towerSize L N₁ (j₁ + 1)) →
      (∀ μ ∈ dl, 2 ≤ towerSize L N₂ (j₂ + 1)) →
      1 ≤ v₁ → 1 ≤ v₂ → 28 ≤ p₀ * v₁ ^ (p₀ - 1) → 28 ≤ p₀ * v₂ ^ (p₀ - 1) →
      12 * (N₁ : ℝ) ^ 3 * (Real.exp (-v₁ ^ p₀ / 2) + Real.exp (-P₁ ^ 2 / (2 *
          terminalCalibConst CP γP CF γF ^ 2))) ≤ e₁ →
      12 * (N₂ : ℝ) ^ 3 * (Real.exp (-v₂ ^ p₀ / 2) + Real.exp (-P₂ ^ 2 / (2 *
          terminalCalibConst CP γP CF γF ^ 2))) ≤ e₂ →
      Cs * (N₁ : ℝ) ^ 2 * Real.exp (-(γs * N₁)) ≤ e₁ →
      Cs * (N₂ : ℝ) ^ 2 * Real.exp (-(γs * N₂)) ≤ e₂ →
      0 < μm → μm ≤ mf * (L : ℝ) ^ (j₁ + 1) → mf * (L : ℝ) ^ (j₁ + 1) ≤ 1 →
      μm ≤ mf * (L : ℝ) ^ (j₂ + 1) → mf * (L : ℝ) ^ (j₂ + 1) ≤ 1 →
      R₁ = (fun θ : Fin 3 → ℝ ↦
        (twistCoarseOperatorC (ZMod.torusCast (L ^ (j₁ + 1) * N₁))
          (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ ((L ^ (j₁ + 1) : ℕ) : ℝ)⁻¹
          ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ (j₁ + 1))) (mf * (L : ℝ) ^ (j₁ + 1))
          (fun i ↦ ((θ i + Real.pi : ℝ) : ℂ))).det.re /
        (twistCoarseOperatorC (ZMod.torusCast (L ^ (j₁ + 1) * N₁))
          (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ ((L ^ (j₁ + 1) : ℕ) : ℝ)⁻¹
          ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ (j₁ + 1))) (mf * (L : ℝ) ^ (j₁ + 1))
          (fun _ ↦ ((Real.pi : ℝ) : ℂ))).det.re) →
      R₂ = (fun θ : Fin 3 → ℝ ↦
        (twistCoarseOperatorC (ZMod.torusCast (L ^ (j₂ + 1) * N₂))
          (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ ((L ^ (j₂ + 1) : ℕ) : ℝ)⁻¹
          ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ (j₂ + 1))) (mf * (L : ℝ) ^ (j₂ + 1))
          (fun i ↦ ((θ i + Real.pi : ℝ) : ℂ))).det.re /
        (twistCoarseOperatorC (ZMod.torusCast (L ^ (j₂ + 1) * N₂))
          (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ ((L ^ (j₂ + 1) : ℕ) : ℝ)⁻¹
          ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ (j₂ + 1))) (mf * (L : ℝ) ^ (j₂ + 1))
          (fun _ ↦ ((Real.pi : ℝ) : ℂ))).det.re) →
      Cs = twistPenaltyConst (2 * twistDetConst ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm)
          (enlargedDerivConst (responseScaleConst CF γF))
          (enlargedRadiusConst μm (responseScaleConst CF γF))) C' κ' μm →
      γs = twistPenaltyRate (enlargedRadiusConst μm (responseScaleConst CF γF)) κ' μm →
      |V₁| ≤ e₁ ^ (1 / 4 - 9 * ε) → |V₂| ≤ e₂ ^ (1 / 4 - 9 * ε) →
      towerSize L N₂ (j₂ + 1) = L * towerSize L N₁ (j₁ + 1) → 0 < mf → mf ≤ 1 → 0 < mbar →
      mf * ((towerSize L N₁ (j₁ + 1) : ℕ) : ℝ) = depthMass L mbar d * (L : ℝ) ^ (Tm + d) →
      |matterDefect L (matterPartition (towerSize L N₁ (j₁ + 1)) q pauli
            (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ
            ((mf + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) + mc))
          (matterPartition (L * towerSize L N₁ (j₁ + 1)) q pauli
            (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ
            ((mf + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) + mc))| ≤
          ((L : ℝ) ^ 3 + 1) * (C * -Real.log (1 - Real.exp (-(κ * (L : ℝ)⁻¹))) + 1) ∧
        matterDefect L (matterPartition (towerSize L N₁ (j₁ + 1)) q pauli
            (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ
            ((mf + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) + mc))
          (matterPartition (L * towerSize L N₁ (j₁ + 1)) q pauli
            (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ
            ((mf + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) + mc)) ≤
          ((L : ℝ) ^ 3 + 1) * (C * -Real.log (1 - Real.exp (-(κ * (L : ℝ)⁻¹))) + 1) := by
  obtain ⟨κ, hκ, C, hC, κ', hκ', C', hC', CF, hCF, γF, hγF, hγF1, h𝒮F, H358⟩ :=
    exists_matterDefect_matterPartition_le_of_remainder_perStop_wilson hρ hρ1
  refine (exists_constants_forall_density_eq_mul_one_add_of_flowStop_printedUnits_wilson hρ
    hρ1.le hα0 hα1).elim fun 𝒮 h𝒮H ↦ h𝒮H.2.elim fun M₀ hM ↦ hM.elim fun cδ hcδH ↦ ?_
  refine ⟨κ, hκ, C, hC, κ', hκ', C', hC', CF, hCF, γF, hγF, hγF1, h𝒮F, 𝒮, h𝒮H.1, M₀, cδ,
    hcδH.1, ?_⟩
  intro L _ hL hL13 κb _ bE m p ε hε0 hε
  obtain ⟨ē, hē, H⟩ := hcδH.2 L hL hL13 bE m p hε0 hε
  refine ⟨ē, hē, ?_⟩
  intro CP γP hCP hγP hP ιb _ b mf mc εvf v₁ v₂ V₁ V₂ p₀ R₁ R₂ r K vK hvK hscale h31 q hq T₁ hTd₁
    hK₁ hē₁ j₁ hj₁ P₁ hP0₁ hPle₁ N₁ _ hN₁ e₁ he₁ μk₁ sc₁ K'₁ _ _ _ Cb₁ _ _ cube₁ εv₁ ms₁ Pol₁ 𝔓₁ 𝓔₁
    h𝓔₁ Y₁ Λ₁ cR₁ cκ₁ cfl₁ κ₁ h₁ d₁ wt₁ _ hM1₁ hvac₁ hE₁ hm₁ hεδ₁ hs4₁ hμ₁ hμ1₁ hNK₁ hdvd₁ hodd₁
    hN3₁ h4₁ hM₁ h226₁ hcκ0₁ hcfl₁ hsa₁ hsb₁ hsc₁ hh₁ hne₁ hcκ₁ hCb₁ hwt₁ hY₁ hcR₁ T₂ hTd₂ hK₂ hē₂
    j₂ hj₂ P₂ hP0₂ hPle₂ N₂ _ hN₂ e₂ he₂ μk₂ sc₂ K'₂ _ _ _ Cb₂ _ _ cube₂ εv₂ ms₂ Pol₂ 𝔓₂ 𝓔₂ h𝓔₂ Y₂
    Λ₂ cR₂ cκ₂ cfl₂ κ₂ h₂ d₂ wt₂ _ hM1₂ hvac₂ hE₂ hm₂ hεδ₂ hs4₂ hμ₂ hμ1₂ hNK₂ hdvd₂ hodd₂ hN3₂ h4₂
    hM₂ h226₂ hcκ0₂ hcfl₂ hsa₂ hsb₂ hsc₂ hh₂ hne₂ hcκ₂ hCb₂ hwt₂ hY₂ hcR₂ F₁ F₂ _ _ _ _ _ _ _ _ _ _
    f₁ f₂ dl Cs γs mbar μm Tm d hf₁ hf₂ hdl hdl3 hdl₁ hdl₂ hv₁ hv₂ h28₁ h28₂ hgt₁ hgt₂ htt₁ htt₂
    hμm hμm₁ hμu₁ hμm₂ hμu₂ hR₁ hR₂ hCs hγs hV₁ hV₂ h₁₂ hmf hmf1 hmbar hmn
  have hCF0 : 0 ≤ CF := by linarith
  have hq0 : 0 < q := by
    rw [hq]
    exact Real.exp_pos _
  have he₁0 : 0 < e₁ := by
    rw [he₁]
    exact Real.exp_pos _
  have he₂0 : 0 < e₂ := by
    rw [he₂]
    exact Real.exp_pos _
  have hC₀1 : 1 ≤ terminalCalibConst CP γP CF γF := one_le_terminalCalibConst CP γP hCF0 hγF
  obtain ⟨-, hc₁⟩ := H hCP hγP hP hCF0 hγF r T₁ K vK hvK hscale h31 hTd₁ hK₁ hē₁ j₁ hj₁ P₁ hP0₁
    hPle₁ hN₁ he₁ μk₁ sc₁ K'₁ cube₁ εv₁ ms₁ Pol₁ 𝔓₁ 𝓔₁ h𝓔₁ Y₁ Λ₁ cR₁ cκ₁ cfl₁ κ₁ h₁ d₁ wt₁ hM1₁
    hvac₁ hE₁ hm₁ hεδ₁ hs4₁ hμ₁ hμ1₁ hNK₁ hdvd₁ hodd₁ hN3₁ h4₁ hM₁ h226₁ hcκ0₁ hcfl₁ hsa₁ hsb₁ hsc₁
    hh₁ hne₁ hcκ₁ hCb₁ hwt₁
  have hrem₁ : ∀ θ : Fin 3 → ℝ,
      ∀ A ∈ terminalSmall (Fin 3) N₁ (towerCurlScale L (Fin 3) (j₁ + 1) * P₁),
      dirMean A = 0 → ∃ r : ℂ, towerFineDensity L (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ b (j₁ + 1) N₁
          (fun j : Fin (j₁ + 1) ↦ (v₁ + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀) εvf q
          (mf + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) mc
          (fun _ ↦ ((Real.pi / (q * (towerSize L N₁ (j₁ + 1) : ℕ)) : ℝ) : ℂ))
          (A + fun l ↦ θ l.dir / (q * N₁)) =
          (((det (chamberDirac (ZMod.torusCast (towerSize L N₁ (j₁ + 1)))
              (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ)
              ρ (mf + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
              (constantLink fun _ ↦ Real.pi / ((towerSize L N₁ (j₁ + 1) : ℕ) : ℝ)))).re /
            (det (chamberDiracC (ZMod.torusCast (towerSize L N₁ (j₁ + 1)))
              (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ)
              ρ (mf + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) 1)).re *
            (Real.exp (-V₁) * R₁ θ) : ℝ) : ℂ) * (1 + r) ∧ ‖r‖ ≤ 1 / 2 * e₁ ^ (1 / 4 - 9 * ε) := by
    intro θ A hA hmean
    obtain ⟨r', hr', hb'⟩ := hc₁ (towerCurlScale L (Fin 3) (j₁ + 1)) q
      (fun B ↦ towerFineDensity L (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ b (j₁ + 1) N₁
          (fun j : Fin (j₁ + 1) ↦ (v₁ + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀) εvf q
          (mf + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) mc
          (fun _ ↦ ((Real.pi / (q * (towerSize L N₁ (j₁ + 1) : ℕ)) : ℝ) : ℂ)) B)
      (towerCurlScale_pos _) hY₁ θ A hA hmean
    rw [hcR₁ θ] at hr'
    exact ⟨r', hr', hb'⟩
  obtain ⟨-, hc₂⟩ := H hCP hγP hP hCF0 hγF r T₂ K vK hvK hscale h31 hTd₂ hK₂ hē₂ j₂ hj₂ P₂ hP0₂
    hPle₂ hN₂ he₂ μk₂ sc₂ K'₂ cube₂ εv₂ ms₂ Pol₂ 𝔓₂ 𝓔₂ h𝓔₂ Y₂ Λ₂ cR₂ cκ₂ cfl₂ κ₂ h₂ d₂ wt₂ hM1₂
    hvac₂ hE₂ hm₂ hεδ₂ hs4₂ hμ₂ hμ1₂ hNK₂ hdvd₂ hodd₂ hN3₂ h4₂ hM₂ h226₂ hcκ0₂ hcfl₂ hsa₂ hsb₂ hsc₂
    hh₂ hne₂ hcκ₂ hCb₂ hwt₂
  have hrem₂ : ∀ θ : Fin 3 → ℝ,
      ∀ A ∈ terminalSmall (Fin 3) N₂ (towerCurlScale L (Fin 3) (j₂ + 1) * P₂),
      dirMean A = 0 → ∃ r : ℂ, towerFineDensity L (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ b (j₂ + 1) N₂
          (fun j : Fin (j₂ + 1) ↦ (v₂ + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀) εvf q
          (mf + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) mc
          (fun _ ↦ ((Real.pi / (q * (towerSize L N₂ (j₂ + 1) : ℕ)) : ℝ) : ℂ))
          (A + fun l ↦ θ l.dir / (q * N₂)) =
          (((det (chamberDirac (ZMod.torusCast (towerSize L N₂ (j₂ + 1)))
              (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ)
              ρ (mf + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
              (constantLink fun _ ↦ Real.pi / ((towerSize L N₂ (j₂ + 1) : ℕ) : ℝ)))).re /
            (det (chamberDiracC (ZMod.torusCast (towerSize L N₂ (j₂ + 1)))
              (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ)
              ρ (mf + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) 1)).re *
            (Real.exp (-V₂) * R₂ θ) : ℝ) : ℂ) * (1 + r) ∧ ‖r‖ ≤ 1 / 2 * e₂ ^ (1 / 4 - 9 * ε) := by
    intro θ A hA hmean
    obtain ⟨r', hr', hb'⟩ := hc₂ (towerCurlScale L (Fin 3) (j₂ + 1)) q
      (fun B ↦ towerFineDensity L (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ b (j₂ + 1) N₂
          (fun j : Fin (j₂ + 1) ↦ (v₂ + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀) εvf q
          (mf + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) mc
          (fun _ ↦ ((Real.pi / (q * (towerSize L N₂ (j₂ + 1) : ℕ)) : ℝ) : ℂ)) B)
      (towerCurlScale_pos _) hY₂ θ A hA hmean
    rw [hcR₂ θ] at hr'
    exact ⟨r', hr', hb'⟩
  exact H358 b N₁ (j₁ + 1) N₂ (j₂ + 1) f₁ f₂ hL (by omega) hq0 hf₁ hf₂ hdl hdl3 hdl₁ hdl₂ hv₁ hv₂
    h28₁ h28₂ hC₀1 hP0₁ hP0₂ hε0 hε he₁0 he₂0 hsc₁ hsc₂ hgt₁ hgt₂ htt₁ htt₂ hrem₁ hrem₂ (by omega)
    (by omega) hμm hμm₁ hμu₁ hμm₂ hμu₂ hR₁ hR₂ hCs hγs hV₁ hV₂ h₁₂ hmf hmf1 hmbar hmn

-- The statement at `ρ = 1/2` is the instance `ρ = 1/2` of the statement above.
example :
    type_of% @exists_constants_matterDefect_matterPartition_le_of_flowStops_printedUnits :=
  exists_constants_matterDefect_matterPartition_le_of_flowStops_printedUnits_wilson
    (ρ := 1 / 2) (by norm_num) (by norm_num)

end AbelianGauge

end CommonPartition
