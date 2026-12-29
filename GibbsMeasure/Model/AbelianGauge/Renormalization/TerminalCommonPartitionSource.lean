/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalCommonPartitionPrinted
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalPenaltyTwist

/-!
# The common partition comparison at the source's chamber data

QED3.tex 31a47c5 thm:term-common-partition (l.15103–15149) at the source's chamber data (Pauli
spins doubled, the standard weights `(6, 6√2, 6√2, 6)`, `ρ = 1/2`; l.732–733, l.949–951), with
the twist density of each stop the antiperiodic coarse ratio
`R^tw_θ = det D_k(c_{θ+π𝟙}) / det D_k(c_{π𝟙})` (prop:term-block-twist, l.14731–14742).

* Weaker than the print, first: a REDUCTION on eq:term-density-remainder (`hrem`,
  prop:term-remainder, for the iterated box density with this `R^tw`) and on the terminal input
  `hS` at the real twists (eq:interacting-terminal-input l.17409–17413; Divergences
  QED3-ORDERED-CALIBRATION) at BOTH stops; the stop data (eq:term-stop-conditions l.14831–14840,
  the terminal vacuum `|V_k| ≤ e_*^α` l.15119–15124) are premises; the coarse constant of `C_Σ` is
  `2C_D` (antiperiodic base point, `TerminalBlockTwist`).
* Discharged here: the penalty twist bound `hpen` (eq:term-penalty-twist-bound, by
  `exists_abs_log_twistCoarseRatio_sub_log_fineTwistRatio_le`), the positivity of `R^tw` and its
  integrability for the normalised twist measure (`integrable_twistCoarseRatio_antiperiodic`), at
  `C_s = C_Σ`, `γ_s = γ_Σ`, one `μ₋`, `C^F`, `γ^F` at both stops and the running masses
  `μ_i = m L^{k_i}` (`m n_i = μ_i N_i`, `n_i = L^{k_i} N_i`).
* `commonPartitionSource_hypotheses_witness`: the elementary hypotheses added here hold jointly.

## References

* QED3.tex 31a47c5 thm:term-common-partition l.15103–15149, prop:term-block-twist l.14731–14810.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory CubicalCochain CubicalCell AffineSignedPerm Matrix
  LatticeGauge LatticeGauge.Abelian ChamberDirac
open scoped ComplexOrder

universe u v

namespace AbelianGauge

/-- The free mass relation of the twist bound at a stop: `m n = μ J` for the fine side
`n = L^k N` (`towerSize_eq`), the coarse side `J = N` and the running mass `μ = m L^k`. -/
theorem mul_towerSize_eq_mul_pow_mul (L N k : ℕ) (m : ℝ) :
    m * ((towerSize L N k : ℕ) : ℝ) = (m * (L : ℝ) ^ k) * (N : ℝ) := by
  rw [towerSize_eq]
  push_cast
  ring

/-- **thm:term-common-partition at the source's chamber data** (QED3.tex 31a47c5 l.15103–15149,
eq:term-matter-comparison): REDUCTION, NOT the source statement. Weaker than the print, first:
the premises `hrem` = eq:term-density-remainder (prop:term-remainder) with the twist density
`R_i = R^tw` and `hS` = eq:interacting-terminal-input at the real twists (Divergences
QED3-ORDERED-CALIBRATION) at BOTH stops, and the stop data (eq:term-stop-conditions with the tails
at `C_s = C_Σ`, `γ_s = γ_Σ`; the terminal vacuum `|V_k| ≤ e_*^α`, l.15119–15124) are premises; the
coarse constant of `C_Σ` is `2C_D`. Pauli spins doubled, the standard weights and `ρ = 1/2`
(l.732–733, l.949–951). There are `κ > 0`, `C ≥ 0` (the free average error) and `κ' > 0`,
`C' ≥ 0` (the fine twist ratio) such that for the two tori `n₁ = L^{k₁} N₁`, `n₂ = L^{k₂} N₂ =
L n₁` (`k_i ≥ 1`), the twist densities `R_i θ = det D_{k_i}(c_{θ+π𝟙}) / det D_{k_i}(c_{π𝟙})` on
`(ℤ/L^{k_i} N_i)³` at the running masses `μ_i = m L^{k_i}` with `μ₋ ≤ μ_i ≤ 1`, one `C^F`, one
`γ^F ∈ (0, 1]` with `𝒮 ≥ 1`, `C_s = twistPenaltyConst (2C_D) C' κ' μ₋` and
`γ_s = twistPenaltyRate c_τ κ' μ₋`: `|D_mat| ≤ (L³ + 1)(ε₅(1/L) + 1)` and `D_mat` is at most the
same (the shape of `hmat`). The penalty twist bound, `R_i > 0` and `R_i` integrable are
discharged. -/
theorem exists_matterDefect_matterPartition_le_of_remainder_terminalInput :
    ∃ κ > 0, ∃ C, 0 ≤ C ∧ ∃ κ' > 0, ∃ C' ≥ 0, ∀ {L : ℕ} [NeZero L] {ιb : Type v} [Fintype ιb]
      (b : OrthonormalBasis ιb ℝ (blockAxialKernel (Fin 3) L)) (N₁ k₁ N₂ k₂ : ℕ) [NeZero N₁]
      [NeZero N₂] {F₁ F₂ : Type u} [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁]
      [FiniteDimensional ℝ F₁] [MeasurableSpace F₁] [BorelSpace F₁] [NormedAddCommGroup F₂]
      [InnerProductSpace ℝ F₂] [FiniteDimensional ℝ F₂] [MeasurableSpace F₂] [BorelSpace F₂]
      (f₁ : F₁ →ₗᵢ[ℝ] EuclideanSpace ℝ
        (CubicalCell (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ towerSize L N₁ k₁) i)) (Fin 3) 1))
      (f₂ : F₂ →ₗᵢ[ℝ] EuclideanSpace ℝ
        (CubicalCell (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ towerSize L N₂ k₂) i)) (Fin 3) 1))
      {dl : List (Fin 3)} {q m mc εv v C₀ Cs γs p ε e₁ e₂ V₁ V₂ mbar μm CF γF : ℝ} {p₀ T d : ℕ}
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
      μm ≤ m * (L : ℝ) ^ k₂ → m * (L : ℝ) ^ k₂ ≤ 1 → 0 < γF → γF ≤ 1 →
      1 ≤ responseScaleConst CF γF →
      (∀ (θ : Fin 3 → ℝ) (y y' : Fin 3 → ZMod N₁), blockMajorant
        (fun a : ((Fin 3 → ZMod (L ^ k₁ * N₁)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k₁) N₁ a.1.1) (fun a ↦ torusBlockIndex (L ^ k₁) N₁ a.1.1)
        (blockedOperatorC (ZMod.torusCast (L ^ k₁ * N₁))
          (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) (torusBlockIndex (L ^ k₁) N₁)
          ((L ^ k₁ : ℕ) : ℝ)⁻¹ ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k₁)) (m * (L : ℝ) ^ k₁)
          (constantLinkC fun ν ↦ (θ ν : ℂ) / ((L ^ k₁ * N₁ : ℕ) : ℂ))
          (twistBlockPhase L k₁ N₁ fun ν ↦ (θ ν : ℂ)))⁻¹ y y' ≤
          CF * Real.exp (-(γF * (ZMod.torusSupDist y y' : ℝ)))) →
      (∀ (θ : Fin 3 → ℝ) (y y' : Fin 3 → ZMod N₂), blockMajorant
        (fun a : ((Fin 3 → ZMod (L ^ k₂ * N₂)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k₂) N₂ a.1.1) (fun a ↦ torusBlockIndex (L ^ k₂) N₂ a.1.1)
        (blockedOperatorC (ZMod.torusCast (L ^ k₂ * N₂))
          (fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν))
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) (1 / 2) (torusBlockIndex (L ^ k₂) N₂)
          ((L ^ k₂ : ℕ) : ℝ)⁻¹ ((1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k₂)) (m * (L : ℝ) ^ k₂)
          (constantLinkC fun ν ↦ (θ ν : ℂ) / ((L ^ k₂ * N₂ : ℕ) : ℂ))
          (twistBlockPhase L k₂ N₂ fun ν ↦ (θ ν : ℂ)))⁻¹ y y' ≤
          CF * Real.exp (-(γF * (ZMod.torusSupDist y y' : ℝ)))) →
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
  obtain ⟨κ, hκ, C, hC, hcp⟩ := exists_matterDefect_matterPartition_le_of_remainder_twist
    isHermitian_pauli pauli_mul_add_pauli_mul sum_smul_bondDirection_standard standardWeights_pos
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨κ', hκ', C', hC', htw⟩ := exists_abs_log_twistCoarseRatio_sub_log_fineTwistRatio_le
  refine ⟨κ, hκ, C, hC, κ', hκ', C', hC', ?_⟩
  intro L _ ιb _ b N₁ k₁ N₂ k₂ _ _ F₁ F₂ _ _ _ _ _ _ _ _ _ _ f₁ f₂ dl q m mc εv v C₀ Cs γs p ε
    e₁ e₂ V₁ V₂ mbar μm CF γF p₀ T d R₁ R₂ hL hL2 hq hf₁ hf₂ hdl hdl3 hm₁ hm₂ hv h28 hC₀ hp hε
    hε200 he₁ he₂ hs₃₁ hs₃₂ hs₅₁ hs₅₂ hs₆₁ hs₆₂ hrem₁ hrem₂ hk₁ hk₂ hμm hμm₁ hμ₁ hμm₂ hμ₂ hγF
    hγF1 h𝒮 hS₁ hS₂ hR₁ hR₂ hCs hγs hV₁ hV₂ h₁₂ hm hm1 hmbar hmn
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
  exact hcp b N₁ k₁ N₂ k₂ f₁ f₂ hL hL2 hq hf₁ hf₂ hdl hdl3 hm₁ hm₂ hv h28 hC₀ hp hε hε200 he₁
    he₂ hs₃₁ hs₃₂ hs₅₁ hs₅₂ hs₆₁ hs₆₂ hrem₁ hrem₂ (fun θ ↦ (T₁ θ).2.2.2.2)
    (fun θ ↦ (T₂ θ).2.2.2.2) (fun θ ↦ (T₁ θ).2.2.1) (fun θ ↦ (T₂ θ).2.2.1)
    (integrable_twistCoarseRatio_antiperiodic _ hL1 hk₁ (fun ν ↦ ZMod.torusCast_single _ ν) hμ0₁)
    (integrable_twistCoarseRatio_antiperiodic _ hL1 hk₂ (fun ν ↦ ZMod.torusCast_single _ ν) hμ0₂)
    hV₁ hV₂ h₁₂ hm hm1 hmbar hmn

/-- **The elementary hypotheses added in
`exists_matterDefect_matterPartition_le_of_remainder_terminalInput` hold jointly** (witness):
`L = 3`, `k₁ = k₂ = 1`, `N₁ = 1`, `N₂ = 3` (so `n₂ = 9 = 3 n₁`), `m = 1/3`, `μ₋ = μ₁ = μ₂ = 1`
and `C^F = γ^F = 1` (`𝒮 = 24³ ≥ 1`). The other elementary hypotheses are those of
`exists_matterDefect_matterPartition_le_of_remainder_twist` (witnessed with
`terminalErrors_le_of_stop_witness` and `abs_matterDefect_le_of_partitionFreeBound_witness`); the
premises `hrem`, `hS` and the stop data are not witnessed here. -/
theorem commonPartitionSource_hypotheses_witness :
    Odd 3 ∧ 2 ≤ 3 ∧ 1 ≤ 1 ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1 / 3 * ((3 : ℕ) : ℝ) ^ (1 : ℕ) ∧
      (1 / 3 : ℝ) * ((3 : ℕ) : ℝ) ^ (1 : ℕ) ≤ 1 ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1 ∧
      1 ≤ responseScaleConst 1 1 ∧ towerSize 3 3 1 = 3 * towerSize 3 1 1 ∧ (0 : ℝ) < 1 / 3 ∧
      (1 / 3 : ℝ) ≤ 1 := by
  refine ⟨⟨1, by norm_num⟩, by norm_num, le_rfl, by norm_num, by norm_num, by norm_num,
    by norm_num, le_rfl, ?_, by norm_num [towerSize_eq], by norm_num, by norm_num⟩
  unfold responseScaleConst
  norm_num

end AbelianGauge
