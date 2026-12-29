/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalInputTwist
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalCommonPartitionSource

/-!
# The penalty twist bound and the common partition with the terminal input discharged

QED3.tex 31a47c5 prop:term-block-twist (l.14731–14742, eq:term-penalty-twist-bound) and
thm:term-common-partition (l.15103–15149) at the source's chamber data (Pauli spins doubled, the
standard weights `(6, 6√2, 6√2, 6)`, `ρ = 1/2`), with the terminal input at the real twists
(eq:interacting-terminal-input, l.17409–17413) supplied by
`exists_blockMajorant_inv_blockedOperatorC_twist_le` (the block torus operator; ALTERNATIVE
PROOF of the print's walk-expansion route) at the penalty interval `[1/2, 1]`, which contains the
running penalty `b_k = (1 - L⁻¹)/(1 - L⁻ᵏ)` for `L ≥ 2`, `k ≥ 1`.

* `half_le_runningPenalty_and_le_one`: `1/2 ≤ b_k ≤ 1`.
* `exists_abs_log_twistCoarseRatio_sub_log_fineTwistRatio_le_pauli`: prop:term-block-twist at the
  carrier objects WITHOUT premise. Weaker than the print, first: the coarse constant is `2C_D`
  (antiperiodic base point) at existential `C^F`, `γ^F`; the print's statement has existential
  `C_Σ`, `γ_Σ` (l.14735–14736), which this gives at the formulas
  `γ_Σ = min{c_τ, κμ₋} ∈ (0, 1]`, `C_Σ = 2C_D + 2C/(1 - e^{-κμ₋})`.
* `exists_matterDefect_matterPartition_le_of_remainder`: thm:term-common-partition at the source's
  chamber data as a REDUCTION on eq:term-density-remainder (prop:term-remainder) and the stop
  data only: the penalty twist bound, the terminal input, `R > 0` and `R` integrable discharged.

## References

* QED3.tex 31a47c5 prop:term-block-twist l.14731–14810, thm:term-common-partition
  l.15103–15149, eq:interacting-terminal-input l.17409–17413.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory CubicalCochain CubicalCell AffineSignedPerm Matrix
  LatticeGauge LatticeGauge.Abelian ChamberDirac
open scoped ComplexOrder

universe u v

namespace AbelianGauge

/-- **The running penalty lies in `[1/2, 1]`**: `1/2 ≤ (1 - L⁻¹)/(1 - L⁻ᵏ) ≤ 1` for an integer
`L ≥ 2` and `k ≥ 1` (QED3.tex 31a47c5 l.6893–6895, `b_k = b(1 - L⁻¹)/(1 - L⁻ᵏ)` at `b = 1`). -/
theorem half_le_runningPenalty_and_le_one {L k : ℕ} (hL : 1 < L) (hk : 1 ≤ k) :
    1 / 2 ≤ (1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k) ∧
      (1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k) ≤ 1 := by
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hinv : (0 : ℝ) < (L : ℝ)⁻¹ := inv_pos.2 (by linarith)
  have hinv2 : (L : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) hL2
  have hpow : ((L : ℝ)⁻¹) ^ k ≤ (L : ℝ)⁻¹ := pow_le_of_le_one hinv.le (by linarith) (by omega)
  have hpow0 : 0 ≤ ((L : ℝ)⁻¹) ^ k := pow_nonneg hinv.le k
  have hden : 0 < 1 - ((L : ℝ)⁻¹) ^ k := by linarith
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hden]
    linarith
  · rw [div_le_one hden]
    linarith

/-- Weaker than the print, first: `C^F` and `γ^F` are existential (not the calibrated `C^F`);
the entry `S_*` only; constant real twists only; `ρ = 1/2`. ALTERNATIVE PROOF through the block
torus operator at constant connections
(`exists_isUnit_blockedOperator_constant_and_blockMajorantNorm_inv_le`), not the walk expansion.
The terminal input at the real twists at the source's chamber data and the penalty interval
`[1/2, 1]` (`exists_blockMajorant_inv_blockedOperatorC_twist_le`; QED3.tex 31a47c5
l.17409–17413 at the constant connections of l.14747–14748). -/
theorem exists_blockMajorant_inv_blockedOperatorC_twist_le_pauli :
    ∃ CF ≥ 1, ∃ γF > 0, γF ≤ 1 ∧ 1 ≤ responseScaleConst CF γF ∧
      ∀ (L : ℕ) [NeZero L] (k J : ℕ) [NeZero J]
      (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * J))),
      (∀ ν, p (Pi.single ν 1) = Pi.single ν 1) →
      ∀ (μ b : ℝ), 0 ≤ μ → μ ≤ 1 → 1 / 2 ≤ b → b ≤ 1 → ∀ θ : Fin 3 → ℝ,
      IsUnit (blockedOperatorC p (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) (torusBlockIndex (L ^ k) J)
          ((L ^ k : ℕ) : ℝ)⁻¹ b μ
          (constantLinkC fun ν ↦ (θ ν : ℂ) / ((L ^ k * J : ℕ) : ℂ))
          (twistBlockPhase L k J fun ν ↦ (θ ν : ℂ))).det ∧
      ∀ y y' : Fin 3 → ZMod J, blockMajorant
        (fun a : ((Fin 3 → ZMod (L ^ k * J)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) J a.1.1) (fun a ↦ torusBlockIndex (L ^ k) J a.1.1)
        (blockedOperatorC p (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) (torusBlockIndex (L ^ k) J)
          ((L ^ k : ℕ) : ℝ)⁻¹ b μ
          (constantLinkC fun ν ↦ (θ ν : ℂ) / ((L ^ k * J : ℕ) : ℂ))
          (twistBlockPhase L k J fun ν ↦ (θ ν : ℂ)))⁻¹ y y' ≤
        CF * Real.exp (-(γF * (ZMod.torusSupDist y y' : ℝ))) :=
  exists_blockMajorant_inv_blockedOperatorC_twist_le (by norm_num)
    (fun ν ↦ (isHermitian_pauli ν).fromBlocks (by simp) (isHermitian_pauli ν).neg)
    (Matrix.fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) sum_smul_bondDirection_standard
    (by norm_num : (0 : ℝ) < 1 / 2) standardWeights_pos (by norm_num : (0 : ℝ) < 1 / 2)

/-- READING, not compiled: the print's R^tw_θ is the carrier ratio at θ+π𝟙 over π𝟙, and the print's
fine ratio is at the links e^{i(π+θ)/n}.
**prop:term-block-twist at the source's chamber data** (QED3.tex 31a47c5 l.14731–14742,
eq:term-penalty-twist-bound, proof l.14743–14810), with NO premise: the terminal input is
`exists_blockMajorant_inv_blockedOperatorC_twist_le_pauli`. Weaker than the print, first: the
coarse constant is `2C_D` (antiperiodic base point) at existential `C^F`, `γ^F`, and `C` and `κ`
are those of the free pressure error (existential, RV118-f); the statement of the print has
existential `C_Σ`, `γ_Σ` (l.14735–14736). There are `κ > 0`, `C ≥ 0`, `C^F ≥ 1`,
`0 < γ^F ≤ 1` with `𝒮 = C^F (24/γ^F)³ ≥ 1` such that for odd `L > 1`, `k ≥ 1`, the coarse side
`J`, the fine side `n` with `m n = μ J`, `0 < μ₋ ≤ μ ≤ 1`, `0 < m ≤ 1` and real `θ`:
`γ_Σ = min{c_τ, κ μ₋} ∈ (0, 1]`, both ratios are positive and
`|log R^tw_θ - log (fine ratio)| ≤ C_Σ J² e^{-γ_Σ J}`, `C_Σ = 2C_D + 2C/(1 - e^{-κ μ₋})`, with
`c_τ`, `C_K'`, `g₁`, `C_D` at the printed formulas in `𝒮`, `μ₋`, `L`. -/
theorem exists_abs_log_twistCoarseRatio_sub_log_fineTwistRatio_le_pauli :
    ∃ κ > 0, ∃ C ≥ 0, ∃ CF ≥ 1, ∃ γF > 0, γF ≤ 1 ∧ 1 ≤ responseScaleConst CF γF ∧
      ∀ {L k J : ℕ} [NeZero L] [NeZero J]
      (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * J))) (n : ℕ) [NeZero n] {μ μm m : ℝ},
      1 < L → Odd L → 1 ≤ k → (∀ ν, p (Pi.single ν 1) = Pi.single ν 1) →
      0 < μm → μm ≤ μ → μ ≤ 1 → 0 < m → m ≤ 1 → m * (n : ℝ) = μ * J → ∀ θ : Fin 3 → ℝ,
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
  obtain ⟨κ, hκ, C, hC, htw⟩ := exists_abs_log_twistCoarseRatio_sub_log_fineTwistRatio_le
  obtain ⟨CF, hCF, γF, hγF, hγF1, h𝒮, hT⟩ :=
    exists_blockMajorant_inv_blockedOperatorC_twist_le_pauli
  refine ⟨κ, hκ, C, hC, CF, hCF, γF, hγF, hγF1, h𝒮, ?_⟩
  intro L k J _ _ p n _ μ μm m hL hLodd hk hp hμm hμmμ hμ1 hm hm1 hmn θ
  obtain ⟨hb₁, hb₂⟩ := half_le_runningPenalty_and_le_one hL hk
  exact htw p n hL hLodd hk hp hμm hμmμ hμ1 hγF hγF1 h𝒮
    (fun θ' y y' ↦ (hT L k J p hp μ _ (hμm.le.trans hμmμ) hμ1 hb₁ hb₂ θ').2 y y') hm hm1 hmn θ

/-- **thm:term-common-partition at the source's chamber data, with the terminal input
discharged** (QED3.tex 31a47c5 l.15103–15149, eq:term-matter-comparison): REDUCTION, NOT the
source statement. Weaker than the print, first: the premise `hrem` = eq:term-density-remainder
(prop:term-remainder, C9/C9-B) at BOTH stops with the twist density `R_i = R^tw`, and the stop
data (eq:term-stop-conditions with the tails at `C_s = C_Σ`, `γ_s = γ_Σ`; the terminal vacuum
`|V_k| ≤ e_*^α`, l.15119–15124) are premises; the coarse constant of `C_Σ` is `2C_D` at
existential `C^F`, `γ^F`. DISCHARGED: the penalty twist bound (prop:term-block-twist), the
terminal input at the real twists (`exists_blockMajorant_inv_blockedOperatorC_twist_le_pauli`),
`R_i > 0` and `R_i` integrable. Pauli spins doubled, the standard weights and `ρ = 1/2`.
There are `κ > 0`, `C ≥ 0` (the free average error), `κ' > 0`, `C' ≥ 0` (the fine twist ratio)
and `C^F ≥ 1`, `0 < γ^F ≤ 1` with `𝒮 ≥ 1` (the terminal input) such that, in the setting of
`exists_matterDefect_matterPartition_le_of_remainder_terminalInput` without its premises on
`C^F`, `γ^F` and `hS`: `|D_mat| ≤ (L³ + 1)(ε₅(1/L) + 1)` and `D_mat` is at most the same. -/
theorem exists_matterDefect_matterPartition_le_of_remainder :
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
      {dl : List (Fin 3)} {q m mc εv v C₀ Cs γs p ε e₁ e₂ V₁ V₂ mbar μm : ℝ} {p₀ T d : ℕ}
      {R₁ R₂ : (Fin 3 → ℝ) → ℝ},
      Odd L → 2 ≤ L → 0 < q →
      (∀ x, x ∈ Set.range f₁ ↔ ∀ u ∈ cocycles ℝ
        (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N₁ k₁) i))) 1,
          ∑ c, u c * x.ofLp c = 0) →
      (∀ x, x ∈ Set.range f₂ ↔ ∀ u ∈ cocycles ℝ
        (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N₂ k₂) i))) 1,
          ∑ c, u c * x.ofLp c = 0) →
      dl.Nodup → 2 + 1 < 2 + dl.length → (∀ μ ∈ dl, 2 ≤ towerSize L N₁ k₁) →
      (∀ μ ∈ dl, 2 ≤ towerSize L N₂ k₂) → 1 ≤ v → 28 ≤ p₀ * v ^ (p₀ - 1) → 1 ≤ C₀ → 0 ≤ p →
      0 ≤ ε → ε ≤ 1 / 200 → 0 < e₁ → 0 < e₂ →
      e₁ ^ (1 / 4 - 9 * ε) ≤ 1 / 8 → e₂ ^ (1 / 4 - 9 * ε) ≤ 1 / 8 →
      12 * (N₁ : ℝ) ^ 3 * (Real.exp (-v ^ p₀ / 2) + Real.exp (-p ^ 2 / (2 * C₀ ^ 2))) ≤ e₁ →
      12 * (N₂ : ℝ) ^ 3 * (Real.exp (-v ^ p₀ / 2) + Real.exp (-p ^ 2 / (2 * C₀ ^ 2))) ≤ e₂ →
      Cs * (N₁ : ℝ) ^ 2 * Real.exp (-(γs * N₁)) ≤ e₁ →
      Cs * (N₂ : ℝ) ^ 2 * Real.exp (-(γs * N₂)) ≤ e₂ →
      (∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) N₁ (towerCurlScale L (Fin 3) k₁ * p),
        dirMean A = 0 → ∃ r : ℂ, towerFineDensity L (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) b
          k₁ N₁ (fun j : Fin k₁ ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀) εv q
          (m + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) mc
          (fun _ ↦ ((Real.pi / (q * (towerSize L N₁ k₁ : ℕ)) : ℝ) : ℂ))
          (A + fun l ↦ θ l.dir / (q * N₁)) =
          (((det (chamberDirac (ZMod.torusCast (towerSize L N₁ k₁))
              (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ)
              (1 / 2) (m + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
              (constantLink fun _ ↦ Real.pi / ((towerSize L N₁ k₁ : ℕ) : ℝ)))).re /
            (det (chamberDiracC (ZMod.torusCast (towerSize L N₁ k₁))
              (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ)
              (1 / 2) (m + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) 1)).re *
            (Real.exp (-V₁) * R₁ θ) : ℝ) : ℂ) * (1 + r) ∧ ‖r‖ ≤ 1 / 2 * e₁ ^ (1 / 4 - 9 * ε)) →
      (∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) N₂ (towerCurlScale L (Fin 3) k₂ * p),
        dirMean A = 0 → ∃ r : ℂ, towerFineDensity L (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) b
          k₂ N₂ (fun j : Fin k₂ ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀) εv q
          (m + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) mc
          (fun _ ↦ ((Real.pi / (q * (towerSize L N₂ k₂ : ℕ)) : ℝ) : ℂ))
          (A + fun l ↦ θ l.dir / (q * N₂)) =
          (((det (chamberDirac (ZMod.torusCast (towerSize L N₂ k₂))
              (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ)
              (1 / 2) (m + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
              (constantLink fun _ ↦ Real.pi / ((towerSize L N₂ k₂ : ℕ) : ℝ)))).re /
            (det (chamberDiracC (ZMod.torusCast (towerSize L N₂ k₂))
              (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ)
              (1 / 2) (m + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) 1)).re *
            (Real.exp (-V₂) * R₂ θ) : ℝ) : ℂ) * (1 + r) ∧ ‖r‖ ≤ 1 / 2 * e₂ ^ (1 / 4 - 9 * ε)) →
      1 ≤ k₁ → 1 ≤ k₂ → 0 < μm → μm ≤ m * (L : ℝ) ^ k₁ → m * (L : ℝ) ^ k₁ ≤ 1 →
      μm ≤ m * (L : ℝ) ^ k₂ → m * (L : ℝ) ^ k₂ ≤ 1 →
      R₁ = (fun θ : Fin 3 → ℝ ↦
        (twistCoarseOperatorC (ZMod.torusCast (L ^ k₁ * N₁))
          (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) ((L ^ k₁ : ℕ) : ℝ)⁻¹
          ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k₁)) (m * (L : ℝ) ^ k₁)
          (fun i ↦ ((θ i + Real.pi : ℝ) : ℂ))).det.re /
        (twistCoarseOperatorC (ZMod.torusCast (L ^ k₁ * N₁))
          (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) ((L ^ k₁ : ℕ) : ℝ)⁻¹
          ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k₁)) (m * (L : ℝ) ^ k₁)
          (fun _ ↦ ((Real.pi : ℝ) : ℂ))).det.re) →
      R₂ = (fun θ : Fin 3 → ℝ ↦
        (twistCoarseOperatorC (ZMod.torusCast (L ^ k₂ * N₂))
          (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) ((L ^ k₂ : ℕ) : ℝ)⁻¹
          ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k₂)) (m * (L : ℝ) ^ k₂)
          (fun i ↦ ((θ i + Real.pi : ℝ) : ℂ))).det.re /
        (twistCoarseOperatorC (ZMod.torusCast (L ^ k₂ * N₂))
          (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) ((L ^ k₂ : ℕ) : ℝ)⁻¹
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
            (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2)
            ((m + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) + mc))
          (matterPartition (L * towerSize L N₁ k₁) q pauli
            (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2)
            ((m + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) + mc))| ≤
          ((L : ℝ) ^ 3 + 1) * (C * -Real.log (1 - Real.exp (-(κ * (L : ℝ)⁻¹))) + 1) ∧
        matterDefect L (matterPartition (towerSize L N₁ k₁) q pauli
            (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2)
            ((m + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) + mc))
          (matterPartition (L * towerSize L N₁ k₁) q pauli
            (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2)
            ((m + 1 / 2 / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) + mc)) ≤
          ((L : ℝ) ^ 3 + 1) * (C * -Real.log (1 - Real.exp (-(κ * (L : ℝ)⁻¹))) + 1) := by
  obtain ⟨κ, hκ, C, hC, κ', hκ', C', hC', hcp⟩ :=
    exists_matterDefect_matterPartition_le_of_remainder_terminalInput
  obtain ⟨CF, hCF, γF, hγF, hγF1, h𝒮, hT⟩ :=
    exists_blockMajorant_inv_blockedOperatorC_twist_le_pauli
  refine ⟨κ, hκ, C, hC, κ', hκ', C', hC', CF, hCF, γF, hγF, hγF1, h𝒮, ?_⟩
  intro L _ ιb _ b N₁ k₁ N₂ k₂ _ _ F₁ F₂ _ _ _ _ _ _ _ _ _ _ f₁ f₂ dl q m mc εv v C₀ Cs γs p ε
    e₁ e₂ V₁ V₂ mbar μm p₀ T d R₁ R₂ hL hL2 hq hf₁ hf₂ hdl hdl3 hm₁ hm₂ hv h28 hC₀ hp hε
    hε200 he₁ he₂ hs₃₁ hs₃₂ hs₅₁ hs₅₂ hs₆₁ hs₆₂ hrem₁ hrem₂ hk₁ hk₂ hμm hμm₁ hμ₁ hμm₂ hμ₂ hR₁
    hR₂ hCs hγs hV₁ hV₂ h₁₂ hm hm1 hmbar hmn
  have hL1 : 1 < L := by omega
  obtain ⟨hb₁, hb₁'⟩ := half_le_runningPenalty_and_le_one hL1 hk₁
  obtain ⟨hb₂, hb₂'⟩ := half_le_runningPenalty_and_le_one hL1 hk₂
  exact hcp b N₁ k₁ N₂ k₂ f₁ f₂ hL hL2 hq hf₁ hf₂ hdl hdl3 hm₁ hm₂ hv h28 hC₀ hp hε hε200 he₁
    he₂ hs₃₁ hs₃₂ hs₅₁ hs₅₂ hs₆₁ hs₆₂ hrem₁ hrem₂ hk₁ hk₂ hμm hμm₁ hμ₁ hμm₂ hμ₂ hγF hγF1 h𝒮
    (fun θ y y' ↦ (hT L k₁ N₁ (ZMod.torusCast (L ^ k₁ * N₁)) (fun ν ↦ ZMod.torusCast_single _ ν)
      _ _ (hμm.le.trans hμm₁) hμ₁ hb₁ hb₁' θ).2 y y')
    (fun θ y y' ↦ (hT L k₂ N₂ (ZMod.torusCast (L ^ k₂ * N₂)) (fun ν ↦ ZMod.torusCast_single _ ν)
      _ _ (hμm.le.trans hμm₂) hμ₂ hb₂ hb₂' θ).2 y y')
    hR₁ hR₂ hCs hγs hV₁ hV₂ h₁₂ hm hm1 hmbar hmn

end AbelianGauge
