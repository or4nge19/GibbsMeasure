/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalBlockTwist
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalFreePartition
public import GibbsMeasure.Model.ChamberDirac.FreePressureError

/-!
# `prop:term-block-twist` at the carrier objects

QED3.tex 31a47c5 `prop:term-block-twist` (l.14731–14742, proof l.14743–14810),
eq:term-penalty-twist-bound, in the shape of the premise `hpen` of the partition-free bound
(`abs_log_matterPartition_sub_log_freeMatterPartition_le_printed`): the coarse twist ratio
`R^tw_θ` at the antiperiodic base point (`TerminalBlockTwist`) against the fine antiperiodic ratio
`det 𝒟_n[e^{iπ/n} e^{iθ/n}] / det 𝒟_n[e^{iπ/n}]` (the print's
`det(D^ch[qH_θ] + m̄η) / det(D^ch[0] + m̄η)`).

* `exists_abs_log_fineTwistRatio_le` (part (iii), l.14796–14803): for doubled Hermitian Clifford
  spins, positive balanced weights and `ρ > 0` there are `κ > 0`, `C ≥ 0` with
  `|log (fine ratio)| ≤ 2 ε₅(m n)`, `ε₅(x) = C log (1 - e^{-κ x})⁻¹` (`freePressureError`), at
  every side `n`, free lattice mass `0 < m ≤ 1` and real twist (eq:term-free-pressure-error at `θ`
  and `0`, `exists_abs_log_det_chamberDirac_div_le`; the constants are existential, RV118-f).
* `exists_abs_log_twistCoarseRatio_sub_log_fineTwistRatio_le`: eq:term-penalty-twist-bound with
  `γ_Σ = min{c_τ, κ μ₋} ∈ (0, 1]` and `C_Σ = 2C_D + 2C/(1 - e^{-κ μ₋})`, both ratios positive.
  Weaker than the print, first: a REDUCTION on the terminal input `hS`
  (eq:interacting-terminal-input; Divergences QED3-ORDERED-CALIBRATION), at the source's chamber
  data (Pauli spins, the standard weights, `ρ = 1/2`), with `2C_D` for the print's `C_D` (the
  antiperiodic base point, `TerminalBlockTwist`); `C` and `κ` are those of the free pressure error
  (existential, depending on the chamber data only).
* `twistPenalty_hypotheses_witness`: the elementary hypotheses hold jointly (not `hS`).

## References

* QED3.tex 31a47c5 prop:term-free-pressure l.14537–14583, prop:term-block-twist l.14731–14810.
-/

@[expose] public section

noncomputable section

open Matrix Finset ChamberDirac MeasureTheory
open scoped NNReal

namespace AffineSignedPerm

open CubicalCell LatticeGauge AbelianGauge

variable {s : Type*} [DecidableEq s] [Fintype s]

/-- **The fine antiperiodic twist ratio, part (iii) of `prop:term-block-twist`** (QED3.tex 31a47c5
l.14796–14803, eq:term-free-pressure-error at `θ` and `0`): for the doubled spins of Hermitian
Clifford `σ`, positive balanced weights and `ρ > 0` there are `κ > 0`, `C ≥ 0` such that for every
free lattice mass `0 < m ≤ 1`, side `n` and real twist `θ`,
`|log (det 𝒟_n[e^{iπ/n} e^{iθ/n}] / det 𝒟_n[e^{iπ/n}])| ≤ 2 ε₅(m n)` (real parts), with
`ε₅ = freePressureError C κ`. The constants are existential (RV118-f), depending on the chamber
data only. -/
theorem exists_abs_log_fineTwistRatio_le {σ : Fin 3 → Matrix s s ℂ} {w : Fin 4 → ℝ} {ρ : ℝ}
    (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i) :
    ∃ κ > 0, ∃ C ≥ 0, ∀ m : ℝ, 0 < m → m ≤ 1 → ∀ (n : ℕ) [NeZero n] (θ : Fin 3 → ℝ),
      |Real.log ((det (chamberDirac (ZMod.torusCast n) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ
          (m + ρ / 2 * ∑ i, w i)
          ((constantLink fun _ ↦ Real.pi / (n : ℝ)) * constantLink fun μ ↦ θ μ / (n : ℝ)))).re /
        (det (chamberDirac (ZMod.torusCast n) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ
          (m + ρ / 2 * ∑ i, w i) (constantLink fun _ ↦ Real.pi / (n : ℝ)))).re)| ≤
        2 * freePressureError C κ (m * n) := by
  obtain ⟨κ, hκ, C, hC, h⟩ :=
    exists_abs_log_det_chamberDirac_div_le (n := 2) (by norm_num) hσ hσσ hw hρ hw0
  refine ⟨κ, hκ, C / 2, div_nonneg hC (by norm_num), fun m hm hm1 n _ θ ↦ ?_⟩
  rw [constantLink_mul_constantLink]
  refine (h m hm hm1 n (ZMod.torusCast n) (fun μ ↦ ZMod.torusCast_single n μ)
    (fun μ ↦ Real.pi / n + θ μ / n) (fun _ ↦ Real.pi / n)).trans (le_of_eq ?_)
  unfold freePressureError
  rw [one_div, Real.log_inv, mul_assoc κ m]
  ring

section Source

/-- Label RV124-f: "eq:term-penalty-twist-bound at the carrier objects, a REDUCTION on the terminal
input hS at every real twist. READING, not compiled: the print's R^tw_θ is the carrier ratio at θ+π𝟙
over π𝟙, and the print's fine ratio is at the links e^{i(π+θ)/n}. Source chamber data only. γ_Σ =
min{c_τ, κμ₋}, C_Σ = 2C_D + 2C/(1−e^{−κμ₋}), with κ, C existential (RV118-f) for κ_(0), C_6, and
2C_D for the proof's C_D; the proposition's own C_Σ is existential, so this weakens the proof's
constant, not the statement. The fine side n is free with m n = μJ (the print: n = L^k J).
Positivity of both ratios is a theorem. hS is not witnessed."
**`prop:term-block-twist` at the carrier objects** (QED3.tex 31a47c5 l.14731–14742,
eq:term-penalty-twist-bound, proof l.14743–14810): REDUCTION, NOT the source statement. Weaker
than the print, first: the terminal input `hS` at the real twists (eq:interacting-terminal-input;
the calibration of `C^F`, `γ^F`; Divergences QED3-ORDERED-CALIBRATION) is a hypothesis; the
chamber data are the source's (Pauli spins doubled, the standard weights, `ρ = 1/2`); the coarse
constant is `2C_D` for the print's `C_D` (antiperiodic base point,
`abs_log_twistCoarseRatio_antiperiodic_le_of_terminalInput`). There are `κ > 0`, `C ≥ 0` (those
of the free pressure error, `exists_abs_log_fineTwistRatio_le`) such that for odd `L > 1`, `k ≥ 1`,
the coarse side `J`, the fine side `n` with `m n = μ J` (`m̄R = μℓ`), `0 < μ₋ ≤ μ ≤ 1`,
`0 < m ≤ 1`, `0 < γ^F ≤ 1`, `𝒮 = C^F (24/γ^F)³ ≥ 1` and the printed `c_τ`, `C_K'`, `g₁`, `C_D`:
`γ_Σ = min{c_τ, κ μ₋} ∈ (0, 1]`, both ratios are positive and
`|log R^tw_θ - log (fine ratio)| ≤ C_Σ J² e^{-γ_Σ J}`, `C_Σ = 2C_D + 2C/(1 - e^{-κ μ₋})`. The
constants depend on `L`, `μ₋`, `C^F`, `γ^F` and the chamber data only: not on the charge, the
mesh, the sides or the twist. -/
theorem exists_abs_log_twistCoarseRatio_sub_log_fineTwistRatio_le :
    ∃ κ > 0, ∃ C ≥ 0, ∀ {L k J : ℕ} [NeZero L] [NeZero J]
      (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * J))) (n : ℕ) [NeZero n]
      {μ μm CF γF m : ℝ}, 1 < L → Odd L → 1 ≤ k → (∀ ν, p (Pi.single ν 1) = Pi.single ν 1) →
      0 < μm → μm ≤ μ → μ ≤ 1 → 0 < γF → γF ≤ 1 → 1 ≤ responseScaleConst CF γF →
      (∀ (θ : Fin 3 → ℝ) (y y' : Fin 3 → ZMod J), blockMajorant
        (fun a : ((Fin 3 → ZMod (L ^ k * J)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) J a.1.1) (fun a ↦ torusBlockIndex (L ^ k) J a.1.1)
        (blockedOperatorC p (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) (torusBlockIndex (L ^ k) J)
          ((L ^ k : ℕ) : ℝ)⁻¹ ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)) μ
          (constantLinkC fun ν ↦ (θ ν : ℂ) / ((L ^ k * J : ℕ) : ℂ))
          (twistBlockPhase L k J fun ν ↦ (θ ν : ℂ)))⁻¹ y y' ≤
          CF * Real.exp (-(γF * (ZMod.torusSupDist y y' : ℝ)))) →
      0 < m → m ≤ 1 → m * (n : ℝ) = μ * J → ∀ θ : Fin 3 → ℝ,
      0 < twistPenaltyRate (enlargedRadiusConst μm (responseScaleConst CF γF)) κ μm ∧
      twistPenaltyRate (enlargedRadiusConst μm (responseScaleConst CF γF)) κ μm ≤ 1 ∧
      0 < (twistCoarseOperatorC p (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) ((L ^ k : ℕ) : ℝ)⁻¹
          ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)) μ
          (fun i ↦ ((θ i + Real.pi : ℝ) : ℂ))).det.re /
        (twistCoarseOperatorC p (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) ((L ^ k : ℕ) : ℝ)⁻¹
          ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)) μ
          (fun _ ↦ ((Real.pi : ℝ) : ℂ))).det.re ∧
      0 < (det (chamberDirac (ZMod.torusCast n) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2)
          (m + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
          ((constantLink fun _ ↦ Real.pi / (n : ℝ)) * constantLink fun μ ↦ θ μ / (n : ℝ)))).re /
        (det (chamberDirac (ZMod.torusCast n) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2)
          (m + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
          (constantLink fun _ ↦ Real.pi / (n : ℝ)))).re ∧
      |Real.log ((twistCoarseOperatorC p (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) ((L ^ k : ℕ) : ℝ)⁻¹
          ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)) μ
          (fun i ↦ ((θ i + Real.pi : ℝ) : ℂ))).det.re /
        (twistCoarseOperatorC p (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) ((L ^ k : ℕ) : ℝ)⁻¹
          ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k)) μ
          (fun _ ↦ ((Real.pi : ℝ) : ℂ))).det.re) -
        Real.log ((det (chamberDirac (ZMod.torusCast n)
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2)
          (m + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
          ((constantLink fun _ ↦ Real.pi / (n : ℝ)) * constantLink fun μ ↦ θ μ / (n : ℝ)))).re /
        (det (chamberDirac (ZMod.torusCast n) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2)
          (m + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
          (constantLink fun _ ↦ Real.pi / (n : ℝ)))).re)| ≤
        twistPenaltyConst (2 * twistDetConst ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm)
          (enlargedDerivConst (responseScaleConst CF γF))
          (enlargedRadiusConst μm (responseScaleConst CF γF))) C κ μm * (J : ℝ) ^ 2 *
          Real.exp (-(twistPenaltyRate (enlargedRadiusConst μm (responseScaleConst CF γF)) κ μm *
            J)) := by
  obtain ⟨κ, hκ, C, hC, hfine⟩ := exists_abs_log_fineTwistRatio_le isHermitian_pauli
    pauli_mul_add_pauli_mul sum_smul_bondDirection_standard (by norm_num : (0 : ℝ) < 1 / 2)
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
  have hco := abs_log_twistCoarseRatio_antiperiodic_le_of_terminalInput p hL hLodd hk hp hμm
    hμmμ hμ1 hγF hγF1 h𝒮 hS θ
  have hfi := hfine m hm hm1 n θ
  rw [hmn] at hfi
  have key := abs_sub_le_twistPenaltyConst (cτ := enlargedRadiusConst μm (responseScaleConst CF γF))
    hCD hC hκ hμm hμmμ hJ (hco.trans_eq (by ring)) hfi
  refine ⟨lt_min hcτ0 (mul_pos hκ hμm), (min_le_left _ _).trans (hcτ8.trans (by norm_num)),
    twistCoarseRatio_antiperiodic_pos p hL hk hp hμ hμ1 θ, ?_, key⟩
  exact div_pos
    (Complex.pos_iff.1 (det_chamberDirac_fromBlocks_neg_pos (ZMod.torusCast n)
      (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2)
      (m + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) isHermitian_pauli
      (by norm_num) (fun i ↦ (standardWeights_pos i).le) (by simpa using hm)
      ((constantLink fun _ ↦ Real.pi / (n : ℝ)) * constantLink fun μ ↦ θ μ / (n : ℝ)))).1
    (Complex.pos_iff.1 (det_chamberDirac_fromBlocks_neg_pos (ZMod.torusCast n)
      (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2)
      (m + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) isHermitian_pauli
      (by norm_num) (fun i ↦ (standardWeights_pos i).le) (by simpa using hm)
      (constantLink fun _ ↦ Real.pi / (n : ℝ)))).1

/-- **The elementary hypotheses of `exists_abs_log_twistCoarseRatio_sub_log_fineTwistRatio_le`
hold jointly** (witness): `L = 3`, `k = 1`, `J = 1`, the fine side `n = 3`, `μ = μ₋ = 1`,
`m = 1/3` (`m n = μ J`), `C^F = γ^F = 1` (`𝒮 = 24³ ≥ 1`) and `p = ZMod.torusCast 3`; the terminal
input `hS` is the remaining premise and is not witnessed here. -/
theorem twistPenalty_hypotheses_witness :
    1 < 3 ∧ Odd 3 ∧
      (∀ ν : Fin 3, ZMod.torusCast (3 ^ 1 * 1) (Pi.single ν (1 : ℤ)) = Pi.single ν 1) ∧
      1 ≤ responseScaleConst 1 1 ∧ (0 : ℝ) < 1 / 3 ∧ (1 / 3 : ℝ) ≤ 1 ∧
      (1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = 1 * ((1 : ℕ) : ℝ) := by
  refine ⟨by norm_num, ⟨1, by norm_num⟩, fun ν ↦ ZMod.torusCast_single (3 ^ 1 * 1) ν, ?_,
    by norm_num, by norm_num, by norm_num⟩
  unfold responseScaleConst
  norm_num

end Source

end AffineSignedPerm
