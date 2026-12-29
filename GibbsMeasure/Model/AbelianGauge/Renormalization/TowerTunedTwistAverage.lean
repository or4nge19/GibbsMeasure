/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerTwistAverageLaw
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalCommonPartitionWilson
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerDensityTunedStopComposed
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalMatterNormalization
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalPrintedUnitsMass
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalPhotonCalibration
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceStopComplementConditions

/-!
# The twist-averaged law of Step 7 of Proposition 6.2 at the tuned stop

QED3_supplement.tex 4c4750b, proof of Proposition 6.2, Step 7 (l.5269–5310): the factor `ϖ` at
the objects of the tuned stop, the inputs the print quotes from [QEDConstruction] discharged.

* `exists_abs_log_twistCoarseRatio_antiperiodic_le`: the twist bound `|log Rtw_θ| ≤ c_tw`
  (l.5288–5290) at the antiperiodic base point and every Wilson parameter `0 < ρ ≤ 1`, with the
  terminal input at the real twists discharged; `c_tw` depends on the lower mass bound, the
  coarse side and the constants of the terminal input only.
* `re_eq_inv_mul_one_add_of_eq_ofReal_mul`, `exists_re_towerFineDensity_eq_of_berezin`: the
  identity `Y = K Rtw (1 + vrem)` (l.5286) for the real part of the iterated box density, read
  off its Berezin form; `K` is the inverse of the carrier's normaliser.
* `exists_twistAverage_measure_step_seven_seam`: Step 7 at the print's twist `H_θ = θ/(qn)` with
  the antiperiodic seam and the input `ν̄(1) ≤ ν̄(𝔊)/(1 - ε_3)` of l.5291 discharged, a REDUCTION
  on the density identity and the twist bound on the print's domain.
* `exists_constants_twistAverage_measure_step_seven_of_mem_terminalCeilingSet_wilson`: Step 7
  at the stop of the tuned trajectory with no numerical premise: the identity, the twist bound,
  `ε_1 < 1`, `ε_3 < 1` and the radii from the terminal ceiling set.
* `exists_stopDatum_stopLevel_mem_terminalCeilingSet`: a datum at which its hypotheses hold.

## References

* QED3_supplement.tex 4c4750b, proof of Proposition 6.2, Step 7, l.5269–5310; Definition
  qcm:zero-flux-law, l.8293–8306.
* QED3.tex 31a47c5 prop:term-block-twist, l.14731–14794; eq:term-stop-conditions,
  l.14831–14843; eq:interacting-complement-constants, l.19053–19054.
-/

@[expose] public section

noncomputable section

open Matrix Finset ChamberDirac CubicalCell LatticeGauge AffineSignedPerm

namespace AbelianGauge

open Extraction

/-- **The twist bound `|log Rtw_θ| ≤ c_tw` of Step 7 at the antiperiodic base point, with the
terminal input discharged, at every Wilson parameter `0 < ρ ≤ 1`** (QED3_supplement.tex
l.5288–5290, [QEDConstruction, Propositions 22.4–22.5]; QED3.tex 31a47c5 prop:term-block-twist,
l.14731–14794): there are `C^F ≥ 1` and `0 < γ^F ≤ 1` such that for every odd `L > 1`, level
`k ≥ 1`, coarse side `J`, coarse mass `μ ∈ [μ_-, 1]` with `μ_- > 0` and real `θ`, the ratio
`Rtw_θ = det D_k(c_{θ+π𝟙}) / det D_k(c_{π𝟙})` of the twisted coarse operators at the chamber
spins, the standard weights and the blocking coefficient `b_k` satisfies
`|log Rtw_θ| ≤ c_tw = 2 C_D J² e^{-c_τ J}`, with `C_D`, `c_τ` formulas in `L`, `μ_-`, `C^F`,
`γ^F` only (not in `θ`, `μ`, `k` or `J`; `C^F`, `γ^F` are chosen once for `ρ`). Proof:
`abs_log_twistCoarseRatio_antiperiodic_le_of_terminalInput_wilson`, its terminal input from
`exists_blockMajorant_inv_blockedOperatorC_twist_le_pauli_wilson` at `b_k ∈ [1/2, 1]`
(`half_le_runningPenalty_and_le_one`). -/
theorem exists_abs_log_twistCoarseRatio_antiperiodic_le {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ CF ≥ 1, ∃ γF > 0, γF ≤ 1 ∧ 1 ≤ responseScaleConst CF γF ∧
      ∀ (L : ℕ) [NeZero L], 1 < L → Odd L → ∀ (k J : ℕ) [NeZero J], 1 ≤ k →
      ∀ {μ μm : ℝ}, 0 < μm → μm ≤ μ → μ ≤ 1 → ∀ θ : Fin 3 → ℝ,
      |Real.log ((twistCoarseOperatorC (ZMod.torusCast (L ^ k * J)) chamberGamma
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (fun ν ↦ ((θ ν + Real.pi : ℝ) : ℂ))).det.re /
        (twistCoarseOperatorC (ZMod.torusCast (L ^ k * J)) chamberGamma
          (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (fun _ ↦ ((Real.pi : ℝ) : ℂ))).det.re)| ≤
      2 * (twistDetConst ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm)
        (enlargedDerivConst (responseScaleConst CF γF))
        (enlargedRadiusConst μm (responseScaleConst CF γF)) * (J : ℝ) ^ 2 *
        Real.exp (-(enlargedRadiusConst μm (responseScaleConst CF γF) * J))) := by
  obtain ⟨CF, hCF, γF, hγF, hγF1, h𝒮, hT⟩ :=
    exists_blockMajorant_inv_blockedOperatorC_twist_le_pauli_wilson hρ
  refine ⟨CF, hCF, γF, hγF, hγF1, h𝒮, fun L _ hL hLodd k J _ hk μ μm hμm hμmμ hμ1 θ ↦ ?_⟩
  obtain ⟨hb, hb'⟩ := half_le_runningPenalty_and_le_one hL hk
  have e1 : (chamberGamma : Fin 3 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) =
      fun ν ↦ fromBlocks (pauli ν) 0 0 (-pauli ν) := rfl
  have e2 : blockPenaltyCoeff (L : ℝ) k = (1 - (L : ℝ)⁻¹) / (1 - ((L : ℝ)⁻¹) ^ k) := rfl
  rw [e1, e2]
  exact abs_log_twistCoarseRatio_antiperiodic_le_of_terminalInput_wilson
    (ZMod.torusCast (L ^ k * J)) hρ hρ1 hL hLodd hk (fun ν ↦ ZMod.torusCast_single _ ν) hμm hμmμ
    hμ1 hγF hγF1 h𝒮
    (fun θ' y y' ↦ (hT L k J (ZMod.torusCast (L ^ k * J)) (fun ν ↦ ZMod.torusCast_single _ ν)
      _ _ (hμm.le.trans hμmμ) hμ1 hb hb' θ').2 y y') θ

end AbelianGauge

open Finset Filter Topology MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm EuclideanSpace
open scoped ComplexOrder ENNReal

namespace AbelianGauge

open Extraction Polymer CubicalCell Parametrix ChamberDirac Localization SimpleGraph Matrix
  ExteriorAlgebra.WeightedEven

/-- **`Y = c⁻¹ R (1 + Re δ)` from `B = c Y = R (1 + δ)`**, `c ≠ 0`, `R` real: the real part of a
complex number read off two factorisations of one number. -/
theorem re_eq_inv_mul_one_add_of_eq_ofReal_mul {B Y δ : ℂ} {c R : ℝ} (hc : c ≠ 0)
    (hB : B = (c : ℂ) * Y) (hδ : B = (R : ℂ) * (1 + δ)) :
    Y.re = c⁻¹ * (R * (1 + δ.re)) := by
  have hY : Y = Complex.ofReal c⁻¹ * ((R : ℂ) * (1 + δ)) := by
    rw [← hδ, hB, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hc, Complex.ofReal_one,
      one_mul]
  rw [hY, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.add_re, Complex.one_re]

/-- **`Re Y_* = K R (1 + vrem)` from the Berezin form** (QED3_supplement.tex 4c4750b l.5270,
l.5286): if the Berezin integral of the density of the tower is `R (1 + δ)` with `‖δ‖ ≤ ε_1`
(at `ρ ≥ 0`, `L > 1`, a positive reference mass `μ` and a real vacuum energy), then the real part
of the iterated box density `towerFineDensity` at the seam `A_χ` is `K R (1 + vrem)`, with
`vrem = Re δ`, `|vrem| ≤ ε_1` and `K = (det 𝒟_M[1] / det 𝒟_M[A_χ])⁻¹` the inverse of the
carrier's normaliser, a positive real number. Proof:
`berezin_val_towerDensity_eq_mul_towerFineDensity_of_real`,
`det_chamberDiracC_one_div_det_seam_eq_ofReal`. -/
theorem exists_re_towerFineDensity_eq_of_berezin (L : ℕ) [NeZero L]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (ρ q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (μ m : ℝ) (hL : 1 < L) (hρ : 0 ≤ ρ) (hμ : 0 < μ)
    (εv : ℝ) (j N : ℕ) [NeZero N] (qb : Fin (j + 1) → ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) {R ε₁ : ℝ}
    (h : ∃ δ : ℂ, ExteriorAlgebra.berezin (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ
        Fin 2)) (ExteriorAlgebra.WeightedEven.val _ 1
          (towerDensity L bE ρ q αχ μ (εv : ℂ) m j N qb A)) = (R : ℂ) * (1 + δ) ∧ ‖δ‖ ≤ ε₁) :
    ∃ vr : ℝ, (towerFineDensity L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ bE (j + 1) N qb εv q
        (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ) m
        (chamberSeamField (towerSize L N (j + 1)) αχ) A).re =
      ((chamberDiracC (n := 2) (ZMod.torusCast (towerSize L N (j + 1))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ
          (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ) 1).det.re /
        (chamberDiracC (n := 2) (ZMod.torusCast (towerSize L N (j + 1))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ
          (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ)
          (linkPhaseC q (chamberSeamField (towerSize L N (j + 1)) αχ))).det.re)⁻¹ *
        (R * (1 + vr)) ∧ |vr| ≤ ε₁ := by
  obtain ⟨hcpos, hceq⟩ := det_chamberDiracC_one_div_det_seam_eq_ofReal (towerSize L N (j + 1))
    (ρ := ρ) (μ := μ) hρ hμ q αχ
  have hBr := berezin_val_towerDensity_eq_mul_towerFineDensity_of_real L bE ρ q αχ μ m hL hρ hμ
    εv j N qb A
  rw [hceq] at hBr
  obtain ⟨δ, hδ, hδε⟩ := h
  exact ⟨δ.re, re_eq_inv_mul_one_add_of_eq_ofReal_mul hcpos.ne' hBr hδ,
    (Complex.abs_re_le_norm δ).trans hδε⟩

/-- **Step 7 of Proposition 6.2 at the print's twist with the antiperiodic seam, from the density
identity on the print's domain** (QED3_supplement.tex 4c4750b l.5269–5310; a REDUCTION on the
identity `Y = K Rtw (1 + vrem)` and the twist bound of l.5286–5290, NOT the source statement): at
the fine twist `H_θ = θ/(qn)` (`n = L^k N`, Definition qcm:zero-flux-law l.8300) and the
antiperiodic seam `A_χ`, `α_χ = π/q`, of the doubled Pauli spins and the standard weights, the
radii `p_{0,j} = (v + (j + 1) log L/2)^9` of a log-charge `v ≥ 3` with `28 ≤ 9 v^8`, the curvature
threshold `p = v^{19}`, `c_k q = e_*`, `0 < r_1 ≤ 1` and `ϖ_0 ≤ ε_3 < 1` (`ϖ_0` of
eq:interacting-complement-constants at any `C_0 ≥ 1`): if for every `θ` and every mean-zero `A`
with `|curl A| ≤ p` the iterated box density at `c_k (A + θ/(e_* N))` has real part
`K R(θ) (1 + vrem)` with one `K > 0`, `|vrem| ≤ ε_1 < 1`, `R(θ) > 0` and `|log R(θ)| ≤ c_tw`,
then the twist average `ν̄` (tied to its definition) has, for every Borel set `𝓑` of the basis
coordinates, a pair of the print's set `𝖭` (l.5292: `θ ∈ [π - r_1, π]³`, `A` coclosed with
`Σ_z A(z, μ) = 0` and `|curl A| ≤ r_1`) with `𝖯^{0,A+c_θ}(𝓑) ≤ ϖ μ̄(𝓑)` at the print's `ϖ`
(l.5305–5307). The input `ν̄(1) ≤ ν̄(𝔊)/(1 - ε_3)` of l.5291 is discharged
(`twistAverage_measureReal_univ_le_towerGood_div`). Proof: `exists_twistAverage_measure_step_seven`
at `s_θ = (qN)⁻¹` and the pair `(θ, c_k⁻¹ A)`. -/
theorem exists_twistAverage_measure_step_seven_seam {L : ℕ} [NeZero L] (hL : Odd L) (hL2 : 2 ≤ L)
    (k N : ℕ) [NeZero N] (hk : 1 ≤ k) {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L)) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {M : ℝ} (hM : 0 < M - ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) (m εv : ℝ)
    {q es v : ℝ} (hq : 0 < q) (hes : towerCurlScale L (Fin 3) k * q = es) (hv : 3 ≤ v)
    (h28 : 28 ≤ ((9 : ℕ) : ℝ) * v ^ (9 - 1)) (qb : Fin k → ℝ)
    (hqb : ∀ t, qb t = (v + ((t : ℕ) + 1 : ℝ) * Real.log L / 2) ^ 9)
    {C₀ ε₁ ε₃ ctw K r₁ : ℝ} (hC₀ : 1 ≤ C₀)
    (hϖ : 18 * (N : ℝ) ^ 3 * Real.exp (-v ^ 9 / 2) +
      6 * (N : ℝ) ^ 3 * Real.exp (-(v ^ 19 - 1) ^ 2 / (2 * C₀ ^ 2)) ≤ ε₃)
    (hε₃ : ε₃ < 1) (hε₁ : ε₁ < 1) (hK : 0 < K) (hr₀ : 0 < r₁) (hr₁ : r₁ ≤ 1)
    (R : (Fin 3 → ℝ) → ℝ) (hR : ∀ θ, 0 < R θ ∧ |Real.log (R θ)| ≤ ctw)
    (hY : ∀ (θ : Fin 3 → ℝ), ∀ A ∈ terminalSmall (Fin 3) N (v ^ 19), dirMean A = 0 →
      ∃ vr : ℝ, (towerFineDensity L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ b k N qb εv q M m
          (chamberSeamField (towerSize L N k) (fun _ ↦ Real.pi / q))
          (towerCurlScale L (Fin 3) k • (A + fun e : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦
            θ e.dir / (es * N)))).re = K * (R θ * (1 + vr)) ∧ |vr| ≤ ε₁) :
    ∃ ν : Measure (EuclideanSpace ℝ (LatticePlaquette (Fin 3 → ZMod (towerSize L N k)) (Fin 3))),
      ν = (((volume[|Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi]).prod
        ((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
          (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL)).withDensity
        fun x ↦ ENNReal.ofReal (fineWeight (ZMod.torusCast (towerSize L N k)) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ εv q M m
          ((fun l ↦ ((towerTransversePotential (Fin 3) L k N x.2 l +
            ((L : ℝ) ^ k)⁻¹ * ((q * N)⁻¹ * x.1 l.dir) : ℝ) : ℂ)) +
            chamberSeamField (towerSize L N k) (fun _ ↦ Real.pi / q))).re).map Prod.snd ∧
      ∀ 𝓑 : Set (TowerBasisIndex (Fin 3) L κ N k → ℝ), MeasurableSet 𝓑 →
      ∃ θ ∈ Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (Real.pi - r₁) Real.pi,
      ∃ A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ,
        LatticeGauge.Abelian.divergence (Pi.single · 1) A = 0 ∧ (∀ μ, ∑ z, A ⟨z, μ⟩ = 0) ∧
        (∀ Q, |LatticeGauge.Abelian.curl (Pi.single · 1) A Q| ≤ r₁) ∧
        (∫ z in towerBox (Fin 3) L (κ := κ) k N qb, 𝓑.indicator (fun _ ↦ (1 : ℝ)) z *
            (fineWeight (ZMod.torusCast (towerSize L N k)) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              εv q M m ((fun l ↦ (towerFieldOfBasis (Fin 3) L b k N
                (towerCurlScale L (Fin 3) k • (A + fun e : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦
                  θ e.dir / (es * N))) z l : ℂ)) +
                chamberSeamField (towerSize L N k) (fun _ ↦ Real.pi / q))).re
            ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) /
          (towerFineDensity L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ b k N qb εv q M m
            (chamberSeamField (towerSize L N k) (fun _ ↦ Real.pi / q))
            (towerCurlScale L (Fin 3) k • (A + fun e : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦
              θ e.dir / (es * N)))).re ≤
        (1 + ε₁) * Real.exp (2 * ctw) / ((1 - ε₁) * (1 - ε₃)) * (2 * Real.pi / r₁) ^ 3 *
          ((gaussianReal 0 1).real {z | |z| ≤ r₁} ^
            Fintype.card (LatticePlaquette (Fin 3 → ZMod N) (Fin 3)))⁻¹ *
          (ν.real {F | towerBasisCoord (Fin 3) L b k N
            (fun c ↦ towerCoordOf (Fin 3) L k N F (.inr c)) ∈ 𝓑} / ν.real Set.univ) := by
  classical
  have hc : 0 < towerCurlScale L (Fin 3) k := towerCurlScale_pos (L := L) (ι := Fin 3) k
  have hci : 0 < (towerCurlScale L (Fin 3) k)⁻¹ := inv_pos.2 hc
  have hv19 : (1 : ℝ) ≤ v ^ 19 := one_le_pow₀ (by linarith only [hv])
  have e1 : (chamberGamma : Fin 3 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) =
      fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ) := rfl
  obtain ⟨r, hr⟩ : ∃ r : LatticeLink (Fin 3 → ZMod (towerSize L N k)) (Fin 3) → ℝ,
      (fun l ↦ (r l : ℂ)) = chamberSeamField (towerSize L N k) (fun _ ↦ Real.pi / q) :=
    ⟨fun l ↦ (chamberSeamField (towerSize L N k) (fun _ ↦ Real.pi / q) l).re,
      funext fun l ↦ by simp [chamberSeamField]⟩
  -- the twist in lattice units: `c_k θ/(e_* N) = θ/(qN)`
  have hF : ∀ x : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ),
      towerCurlScale L (Fin 3) k • ((towerCurlScale L (Fin 3) k)⁻¹ • x.2 +
        fun e : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ x.1 e.dir / (es * N)) =
      x.2 + fun e ↦ (q * N)⁻¹ * x.1 e.dir := fun x ↦ by
    funext e
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_add, mul_inv_cancel_left₀ hc.ne', ← hes, mul_assoc (towerCurlScale L (Fin 3) k) q,
      mul_div_assoc', mul_div_mul_left _ _ hc.ne', div_eq_inv_mul]
  have hrt : towerCurlScale L (Fin 3) k * r₁ ≤ towerCurlScale L (Fin 3) k * v ^ 19 :=
    mul_le_mul_of_nonneg_left (hr₁.trans hv19) hc.le
  obtain ⟨ν, hν, H7⟩ := exists_twistAverage_measure_step_seven hL k N (σ := pauli)
    isHermitian_pauli (w := ![6, 6 * √2, 6 * √2, 6]) (fun i ↦ (standardWeights_pos i).le) hρ0 hM
    m εv q b qb (q * N)⁻¹ hr₀ (hr₁.trans (by linarith only [Real.pi_gt_three])) hrt r
  refine ⟨ν, ?_, fun 𝓑 h𝓑 ↦ ?_⟩
  · rw [e1, ← hr]
    exact hν
  obtain ⟨Y, hYdef⟩ : ∃ Y : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → ℝ,
      Y = fun x ↦ (towerFineDensity L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ b k N qb εv q M m
        (chamberSeamField (towerSize L N k) (fun _ ↦ Real.pi / q))
        (towerCurlScale L (Fin 3) k • ((towerCurlScale L (Fin 3) k)⁻¹ • x.2 +
          fun e : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ x.1 e.dir / (es * N)))).re :=
    ⟨_, rfl⟩
  obtain ⟨P, hPdef⟩ : ∃ P : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → ℝ,
      P = fun x ↦ (∫ z in towerBox (Fin 3) L (κ := κ) k N qb, 𝓑.indicator (fun _ ↦ (1 : ℝ)) z *
        (fineWeight (ZMod.torusCast (towerSize L N k)) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ εv
          q M m ((fun l ↦ (towerFieldOfBasis (Fin 3) L b k N
            (towerCurlScale L (Fin 3) k • ((towerCurlScale L (Fin 3) k)⁻¹ • x.2 +
              fun e : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ x.1 e.dir / (es * N))) z l : ℂ)) +
            chamberSeamField (towerSize L N k) (fun _ ↦ Real.pi / q))).re
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) / Y x := ⟨_, rfl⟩
  have hYd : ∀ x, Y x = (towerFineDensity L (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
      ![6, 6 * √2, 6 * √2, 6] ρ b k N qb εv q M m (fun l ↦ (r l : ℂ))
      (x.2 + fun l ↦ (q * N)⁻¹ * x.1 l.dir)).re := fun x ↦ by
    rw [hYdef]
    dsimp only
    rw [hF x, e1, ← hr]
  have hPd : ∀ x, P x = (∫ z in towerBox (Fin 3) L (κ := κ) k N qb,
      𝓑.indicator (fun _ ↦ (1 : ℝ)) z *
        (fineWeight (ZMod.torusCast (towerSize L N k)) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
          ![6, 6 * √2, 6 * √2, 6] ρ εv q M m
          ((fun l ↦ (towerFieldOfBasis (Fin 3) L b k N (x.2 + fun l ↦ (q * N)⁻¹ * x.1 l.dir) z l :
            ℂ)) + fun l ↦ (r l : ℂ))).re
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) / Y x := fun x ↦ by
    rw [hPdef]
    dsimp only
    rw [hF x, e1, ← hr]
  -- the density identity on the print's domain, at the pair `(θ, c_k⁻¹ A)`
  have hYR : ∀ x : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ),
      x.2 ∈ terminalSmall (Fin 3) N (towerCurlScale L (Fin 3) k * v ^ 19) → dirMean x.2 = 0 →
      Y x = K * (R x.1 * (1 + (Y x / (K * R x.1) - 1))) ∧ |Y x / (K * R x.1) - 1| ≤ ε₁ ∧
        0 < R x.1 ∧ |Real.log (R x.1)| ≤ ctw := by
    intro x hx hmean
    have hx' : ∀ p, |LatticeGauge.Abelian.curl (Pi.single · 1) x.2 p| ≤
        towerCurlScale L (Fin 3) k * v ^ 19 := hx
    have hA : (towerCurlScale L (Fin 3) k)⁻¹ • x.2 ∈ terminalSmall (Fin 3) N (v ^ 19) := by
      intro p
      rw [map_smul, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hci]
      exact (mul_le_mul_of_nonneg_left (hx' p) hci.le).trans_eq
        (inv_mul_cancel_left₀ hc.ne' _)
    have hm0 : dirMean ((towerCurlScale L (Fin 3) k)⁻¹ • x.2) = 0 := by
      rw [dirMean_smul, hmean, smul_zero]
    obtain ⟨vr, hvr, hvr1⟩ := hY x.1 _ hA hm0
    have hYx : Y x = K * (R x.1 * (1 + vr)) := by
      rw [hYdef]
      exact hvr
    have hKR : K * R x.1 ≠ 0 := mul_ne_zero hK.ne' (hR x.1).1.ne'
    have hvv : Y x / (K * R x.1) - 1 = vr := by
      rw [hYx, ← mul_assoc, mul_div_cancel_left₀ _ hKR]
      ring
    rw [hvv]
    exact ⟨hYx, hvr1, hR x.1⟩
  -- the input `ν̄(1) ≤ ν̄(𝔊)/(1 - ε_3)` with the seam
  obtain ⟨⟨V, hV⟩, -, -, -, -⟩ := matterPartition_twistAverage_hypotheses_witness (towerSize L N k)
  have h2T : 2 ≤ towerSize L N k := by
    rw [towerSize_eq]
    exact hL2.trans ((le_self_pow (by omega : 1 ≤ L) (by omega : k ≠ 0)).trans
      (Nat.le_mul_of_pos_right _ (NeZero.pos N)))
  have hϖ1 : 18 * (N : ℝ) ^ 3 * Real.exp (-v ^ 9 / 2) +
      6 * (N : ℝ) ^ 3 * Real.exp (-(v ^ 19 - 1) ^ 2 / (2 * C₀ ^ 2)) < 1 := hϖ.trans_lt hε₃
  have h2245 := twistAverage_measureReal_univ_le_towerGood_div hL hL2 k N b hq isHermitian_pauli
    pauli_mul_add_pauli_mul (w := ![6, 6 * √2, 6 * √2, 6]) standardWeights_pos hρ0
    (abs_lt.2 ⟨by linarith only [hρ0], hρ1⟩) M m εv hM V.subtypeₗᵢ hV (l := [0, 1, 2])
    (by decide) (by simp) (fun _ _ ↦ h2T) hv h28 hC₀ hv19 hϖ1 r (fun c ↦ congrFun hr c) ν hν
  have hqbf : qb = fun t : Fin k ↦ (v + ((t : ℕ) + 1 : ℝ) * Real.log L / 2) ^ 9 := funext hqb
  have hνg : ν.real Set.univ ≤ ν.real (towerGood (Fin 3) L b k N qb
      (towerCurlScale L (Fin 3) k * v ^ 19)) / (1 - ε₃) := by
    rw [hqbf]
    exact h2245.trans (div_le_div_of_nonneg_left measureReal_nonneg (sub_pos.2 hε₃)
      (by linarith only [hϖ]))
  obtain ⟨x, hx, hPx⟩ := H7 𝓑 h𝓑 Y P (fun x ↦ R x.1) (fun x ↦ Y x / (K * R x.1) - 1) hYd hPd hK
    hYR hε₁ hε₃ hνg
  refine ⟨x.1, hx.1, (towerCurlScale L (Fin 3) k)⁻¹ • x.2, ?_, fun μ ↦ ?_, fun Q ↦ ?_, ?_⟩
  · rw [map_smul, hx.2.2.2, smul_zero]
  · have h := congrFun hx.2.2.1 μ
    simp only [dirMean, Pi.zero_apply] at h
    have hs : ∑ z, x.2 ⟨z, μ⟩ = 0 := (mul_eq_zero.1 h).resolve_left
      (inv_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero))
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hs, mul_zero]
  · have hQ : |LatticeGauge.Abelian.curl (Pi.single · 1) x.2 Q| ≤
        towerCurlScale L (Fin 3) k * r₁ := hx.2.1 Q
    rw [map_smul, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hci]
    exact (mul_le_mul_of_nonneg_left hQ hci.le).trans_eq (inv_mul_cancel_left₀ hc.ne' r₁)
  · rw [hPdef, hYdef] at hPx
    exact hPx

/-- WEAKER THAN THE PRINT, said first: the integers `r = 2`, `p₀ = 9`, `p = 19` and
`b_- = 1 - L⁻¹` of the carrier's terminal ceiling set, whose membership is a hypothesis as in
`exists_constants_forall_berezin_val_towerDensity_pos_of_mem_terminalCeilingSet_wilson`; the pair
is the carrier's tuned initial pair `chamberTunedFlowPair`; `r_1 ∈ (0, 1]` is a binder (the print
fixes one value, l.5133–5136); `c_tw = 2 C_D ℓ_*² e^{-c_τ ℓ_*}` is the carrier's twist bound at
`μ_- = μ_*`, `J = ℓ_*` (the print writes `c_tw = 2 ε_5(1/L) + C_Σ`, l.5289). STRONGER, said
second: `ε_3` is `ϖ_0` of eq:interacting-complement-constants at `C_0 = 1`, at most its value at
any `C_0 ≥ 1`.
**Step 7 of Proposition 6.2 at the stop of the tuned trajectory, with no numerical premise, at
every Wilson parameter `0 < ρ < 1`** (QED3_supplement.tex 4c4750b l.5269–5310): for odd `L` with
the flow condition, all large cube exponents `m` and a charge ceiling `ē > 0`: for every ceiling
`e'` of the terminal ceiling set at `C_0 = terminalCalibConst C_P γ_P C^F γ^F`, `c_κ = K_pol`, with
`e^{-v_K} ≤ e'`, on every side with `𝔫_0 ≤ 0`, every cutoff `K > s_*` and `e_* ≤ ē`, at the stop
level `j + 1 = k_*` with side `ℓ_*`, level-zero charge `q = e^{-v̂_K}`, stop log-charge `v_*`,
charge `e_* = e^{-v_*}`, coarse mass `μ_* = L^{k_*} μ_K`, the tuned pair at `p₀ = 9` and the radii
`v̂_{K-(j-t)}^9`, and every `0 < r_1 ≤ 1`: the twist average `ν̄` at `H_θ = θ/(qn)` with the
antiperiodic seam (tied to its definition) has, for every Borel set `𝓑` of the basis
coordinates, a pair of the print's set `𝖭` (`θ ∈ [π - r_1, π]³`, `A` coclosed with
`Σ_z A(z, μ) = 0` and `|curl A| ≤ r_1`) with `𝖯^{0,A+c_θ}(𝓑) ≤ ϖ μ̄(𝓑)`, `ϖ` the print's factor
(l.5305–5307) at `ε_1 = e_*^{1/4-9ε}/2`, `ε_3 = 18 ℓ_*³ e^{-v_*^9/2} + 6 ℓ_*³ e^{-(v_*^{19}-1)²/2}`
and `c_tw`. Proof: `exists_twistAverage_measure_step_seven_seam`; the identity of l.5286 from
`exists_constants_forall_berezin_val_towerDensity_pos_of_mem_terminalCeilingSet_wilson` through
`exists_re_towerFineDensity_eq_of_berezin`; the twist bound
`exists_abs_log_twistCoarseRatio_antiperiodic_le`; `ε_1 ≤ 1/16` and `28 ≤ 9 v_*^8` from
`stopConditions_of_mem_terminalCeilingSet`; `ε_3 ≤ 1/4` from `exists_halfLine_varpiZero_le`
below the charge ceiling; `c_k q = e_*` from `exp_neg_depthLogCharge_mul_towerCurlScale`. -/
theorem exists_constants_twistAverage_measure_step_seven_of_mem_terminalCeilingSet_wilson
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∃ CP γP : ℝ, 0 ≤ CP ∧ 0 < γP ∧ ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ CT ≥ 1, ∃ γT > 0, γT ≤ 1 ∧
    ∀ (L : ℕ) [NeZero L], Odd L →
    ∀ {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)),
    IsReflectionEigenbasis bE →
    61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 →
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
    ∀ᶠ m in atTop, ∃ ē : ℝ, 0 < ē ∧
      ∀ {CF γF : ℝ}, 𝒮 ≤ CF → 0 < γF → γF ≤ 24 →
      ∀ (T K : ℕ) (vK mbar eBar0 CSigma gammaSigma e' : ℝ), 0 ≤ CSigma → 0 ≤ gammaSigma →
      e' ∈ terminalCeilingSet eBar0 ε L ((L : ℝ) ^ m) (terminalCalibConst CP γP CF γF)
        orderedKZero CSigma gammaSigma →
      Real.exp (-vK) ≤ e' → depthSizeIndex L m 2 T vK 0 ≤ 0 →
      stopDepth L m 2 T vK < K → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m 2 T K vK)) ≤ ē →
      ∀ j : ℕ, j + 1 = stopLevel L m 2 T K vK → ∀ r₁ : ℝ, 0 < r₁ → r₁ ≤ 1 →
      let ℓ := L * (L ^ m * chamberFlowSide L m T K (j + 1))
      let q := Real.exp (-depthLogCharge L vK K)
      let v := depthLogCharge L vK (K - (j + 1))
      let es := Real.exp (-v)
      let μs := (L : ℝ) ^ (j + 1) * depthMass L mbar K
      let M := ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + depthMass L mbar K
      let pr := chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar ((9 : ℕ) : ℝ) 2
      let qb := fun t : Fin (j + 1) ↦ depthLogCharge L vK (K - (j - (t : ℕ))) ^ ((9 : ℕ) : ℝ)
      let ε₁ := 1 / 2 * es ^ (1 / 4 - 9 * ε)
      let ε₃ := 18 * (ℓ : ℝ) ^ 3 * Real.exp (-v ^ 9 / 2) +
        6 * (ℓ : ℝ) ^ 3 * Real.exp (-(v ^ 19 - 1) ^ 2 / 2)
      let ctw := 2 * (twistDetConst ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μs)
        (enlargedDerivConst (responseScaleConst CT γT))
        (enlargedRadiusConst μs (responseScaleConst CT γT)) * (ℓ : ℝ) ^ 2 *
        Real.exp (-(enlargedRadiusConst μs (responseScaleConst CT γT) * ℓ)))
      ∃ ν : Measure (EuclideanSpace ℝ
          (LatticePlaquette (Fin 3 → ZMod (towerSize L ℓ (j + 1))) (Fin 3))),
        ν = (((volume[|Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi]).prod
          ((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L ℓ (j + 1)))).map
            (exactCurvatureSpace (Fin 3) (towerSize L ℓ (j + 1))).subtypeL)).withDensity
          fun x ↦ ENNReal.ofReal (fineWeight (ZMod.torusCast (towerSize L ℓ (j + 1)))
            chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ pr.2 q M pr.1
            ((fun l ↦ ((towerTransversePotential (Fin 3) L (j + 1) ℓ x.2 l +
              ((L : ℝ) ^ (j + 1))⁻¹ * ((q * ℓ)⁻¹ * x.1 l.dir) : ℝ) : ℂ)) +
              chamberSeamField (towerSize L ℓ (j + 1)) (fun _ ↦ Real.pi / q))).re).map
          Prod.snd ∧
        ∀ 𝓑 : Set (TowerBasisIndex (Fin 3) L κb ℓ (j + 1) → ℝ), MeasurableSet 𝓑 →
        ∃ θ ∈ Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (Real.pi - r₁) Real.pi,
        ∃ A : LatticeLink (Fin 3 → ZMod ℓ) (Fin 3) → ℝ,
          LatticeGauge.Abelian.divergence (Pi.single · 1) A = 0 ∧ (∀ μ, ∑ z, A ⟨z, μ⟩ = 0) ∧
          (∀ Q, |LatticeGauge.Abelian.curl (Pi.single · 1) A Q| ≤ r₁) ∧
          (∫ z in towerBox (Fin 3) L (κ := κb) (j + 1) ℓ qb, 𝓑.indicator (fun _ ↦ (1 : ℝ)) z *
              (fineWeight (ZMod.torusCast (towerSize L ℓ (j + 1))) chamberGamma
                ![6, 6 * √2, 6 * √2, 6] ρ pr.2 q M pr.1
                ((fun l ↦ (towerFieldOfBasis (Fin 3) L bE (j + 1) ℓ
                  (towerCurlScale L (Fin 3) (j + 1) • (A +
                    fun e : LatticeLink (Fin 3 → ZMod ℓ) (Fin 3) ↦ θ e.dir / (es * ℓ))) z l :
                  ℂ)) + chamberSeamField (towerSize L ℓ (j + 1)) (fun _ ↦ Real.pi / q))).re
              ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) /
            (towerFineDensity L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ bE (j + 1) ℓ qb pr.2 q M
              pr.1 (chamberSeamField (towerSize L ℓ (j + 1)) (fun _ ↦ Real.pi / q))
              (towerCurlScale L (Fin 3) (j + 1) • (A +
                fun e : LatticeLink (Fin 3 → ZMod ℓ) (Fin 3) ↦ θ e.dir / (es * ℓ)))).re ≤
          (1 + ε₁) * Real.exp (2 * ctw) / ((1 - ε₁) * (1 - ε₃)) * (2 * Real.pi / r₁) ^ 3 *
            ((gaussianReal 0 1).real {z | |z| ≤ r₁} ^
              Fintype.card (LatticePlaquette (Fin 3 → ZMod ℓ) (Fin 3)))⁻¹ *
            (ν.real {F | towerBasisCoord (Fin 3) L bE (j + 1) ℓ
              (fun c ↦ towerCoordOf (Fin 3) L (j + 1) ℓ F (.inr c)) ∈ 𝓑} / ν.real Set.univ) := by
  obtain ⟨CP, γP, hCP, hγP, 𝒮, h𝒮, H⟩ :=
    exists_constants_forall_berezin_val_towerDensity_pos_of_mem_terminalCeilingSet_wilson hρ hρ1
      hα0 hα1
  obtain ⟨CT, hCT, γT, hγT, hγT1, -, HT⟩ :=
    exists_abs_log_twistCoarseRatio_antiperiodic_le hρ hρ1.le
  refine ⟨CP, γP, hCP, hγP, 𝒮, h𝒮, CT, hCT, γT, hγT, hγT1, fun L _ hL κb _ bE hbE hLfl ↦ ?_⟩
  intro κd hκd1 hκd2 ε hε hεbar hα
  obtain ⟨hL8, -⟩ := four_pow_le_and_le_rpow_of_flowParameter hLfl
  have hL13 : 13 ≤ L := by omega
  have hL1 : 1 < L := by omega
  refine (H L hL bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα ((9 : ℕ) : ℝ)).mono fun m hm ↦ ?_
  obtain ⟨ē, hē, H'⟩ := hm
  obtain ⟨V, -, hV⟩ := exists_halfLine_varpiZero_le L m 2 (p₀ := 9) (by norm_num)
    (ps := ((19 : ℕ) : ℝ)) (by norm_num) (C₀ := 1) le_rfl 0 0
  refine ⟨min ē (Real.exp (-V)), lt_min hē (Real.exp_pos _), ?_⟩
  intro CF γF hCF hγF hγF24 T K vK mbar eBar0 CSigma gammaSigma e' hCS hgS he' hvK hT hK hmbar
    hstop j hj r₁ hr₀ hr₁
  have hCF0 : 0 ≤ CF := (zero_le_one.trans h𝒮).trans hCF
  have hC0 : 0 ≤ terminalCalibConst CP γP CF γF :=
    zero_le_one.trans (one_le_terminalCalibConst _ _ hCF0 hγF)
  have hcK0 : 0 ≤ orderedKZero := by
    unfold orderedKZero
    positivity
  -- the scales of the stop
  obtain ⟨-, h8K, hlogK, hscale⟩ := scale_of_mem_terminalCeilingSet he' hvK
  have hvK0 : 0 < vK := by linarith only [h8K]
  obtain ⟨hk1, -⟩ := stopLevel_eq hL1 hvK0 hscale hT hK
  have hKs : K - (j + 1) = stopDepth L m 2 T vK := by omega
  have hjK : j + 1 ≤ K := by omega
  obtain ⟨-, -, g31, -⟩ := he'.2.2 vK hlogK
  have h31 : (31 * L + 16 : ℝ) < vK ^ 2 := by nlinarith only [g31, h8K, sq_nonneg (vK - 8)]
  obtain ⟨hunit, -, -⟩ := unitSide_eq_chamberFlowSide (K := K) (j := j + 1) hL13 hL hvK0
    hscale h31 hT (le_of_eq hKs.symm)
  have hN : L * (L ^ m * chamberFlowSide L m T K (j + 1)) = L ^ (T + (K - (j + 1))) := by
    rw [← mul_assoc, ← hunit]
  -- the stop conditions at the letters of the stop
  obtain ⟨-, -, c3, -, -, -, -, g28, -, -, -, -, hhi, -, -, -⟩ :=
    stopConditions_of_mem_terminalCeilingSet (mbar := mbar) he' hvK hT hmbar hC0 hcK0 hCS hgS
      rfl rfl rfl rfl rfl rfl
  rw [← hKs] at c3 g28 hhi
  rw [← hN] at hhi
  have hv8 : 8 ≤ depthLogCharge L vK (K - (j + 1)) := h8K.trans (le_depthLogCharge hL1.le _)
  have hstop' : Real.exp (-depthLogCharge L vK (K - (j + 1))) ≤ min ē (Real.exp (-V)) := by
    rw [hj]
    exact hstop
  have hVv : V ≤ depthLogCharge L vK (K - (j + 1)) := by
    have h := Real.exp_le_exp.1 (hstop'.trans (min_le_right _ _))
    linarith only [h]
  -- `ε_3 ≤ 1/4` and `ε_1 ≤ 1/16`
  obtain ⟨hϖ4, -⟩ := hV _ hVv _ (Nat.cast_nonneg _) hhi
    (depthLogCharge L vK (K - (j + 1)) ^ 19) (le_of_eq (Real.rpow_natCast _ 19))
  rw [one_pow, mul_one] at hϖ4
  have hε₃ : 18 * ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ) ^ 3 *
      Real.exp (-depthLogCharge L vK (K - (j + 1)) ^ 9 / 2) +
      6 * ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ) ^ 3 *
      Real.exp (-(depthLogCharge L vK (K - (j + 1)) ^ 19 - 1) ^ 2 / 2) < 1 := by
    linarith only [hϖ4]
  have hε₁ : 1 / 2 * Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 4 - 9 * ε) < 1 := by
    linarith only [c3]
  -- the masses
  have hμK : 0 < depthMass L mbar K := depthMass_pos hL1 hmbar K
  have hpm : ∀ n s : ℕ, (L : ℝ) ^ n * depthMass L mbar (s + n) = depthMass L mbar s := by
    intro n
    induction n with
    | zero => intro s; simp
    | succ n ih =>
      intro s
      rw [pow_succ, ← add_assoc, mul_assoc, mul_comm (L : ℝ), depthMass_succ_mul (NeZero.pos L),
        ih]
  have hμe : (L : ℝ) ^ (j + 1) * depthMass L mbar K = depthMass L mbar (K - (j + 1)) := by
    have h := hpm (j + 1) (K - (j + 1))
    rwa [Nat.sub_add_cancel hjK] at h
  have hμs0 : 0 < (L : ℝ) ^ (j + 1) * depthMass L mbar K :=
    mul_pos (pow_pos (by exact_mod_cast NeZero.pos L) _) hμK
  have hμs1 : (L : ℝ) ^ (j + 1) * depthMass L mbar K ≤ 1 :=
    hμe.trans_le (depthMass_le_one hL1 hmbar _)
  have hM : 0 < ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i +
      depthMass L mbar K - ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i := by
    change 0 < ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i +
      depthMass L mbar K - ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i
    linarith only [hμK]
  -- the normaliser
  obtain ⟨hcpos, -⟩ := det_chamberDiracC_one_div_det_seam_eq_ofReal
    (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)) (ρ := ρ)
    (μ := depthMass L mbar K) hρ.le hμK (Real.exp (-depthLogCharge L vK K))
    (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))
  -- `c_k q = e_*`
  have hes : towerCurlScale L (Fin 3) (j + 1) * Real.exp (-depthLogCharge L vK K) =
      Real.exp (-depthLogCharge L vK (K - (j + 1))) := by
    have h := exp_neg_depthLogCharge_mul_towerCurlScale (L := L) (vK := vK)
      (Nat.sub_le K (j + 1))
    rw [Nat.sub_sub_self hjK, mul_comm] at h
    exact h
  -- the radii
  have hqb : ∀ t : Fin (j + 1),
      depthLogCharge L vK (K - (j - (t : ℕ))) ^ ((9 : ℕ) : ℝ) =
        (depthLogCharge L vK (K - (j + 1)) + ((t : ℕ) + 1 : ℝ) * Real.log L / 2) ^ 9 := by
    intro t
    have ht : K - (j - (t : ℕ)) = (K - (j + 1)) + ((t : ℕ) + 1) := by
      have := t.isLt
      omega
    rw [Real.rpow_natCast, ht, depthLogCharge_add]
    congr 1
    push_cast
    ring
  -- the density identity at every pair of the domain
  have hY : ∀ (θ : Fin 3 → ℝ), ∀ A ∈ terminalSmall (Fin 3)
      (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (depthLogCharge L vK (K - (j + 1)) ^ 19),
      dirMean A = 0 → ∃ vr : ℝ,
        (towerFineDensity L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ bE (j + 1)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1)))
          (fun t : Fin (j + 1) ↦ depthLogCharge L vK (K - (j - (t : ℕ))) ^ ((9 : ℕ) : ℝ))
          (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar ((9 : ℕ) : ℝ) 2).2
          (Real.exp (-depthLogCharge L vK K))
          (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + depthMass L mbar K)
          (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar ((9 : ℕ) : ℝ) 2).1
          (chamberSeamField (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
            (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)))
          (towerCurlScale L (Fin 3) (j + 1) • (A + fun e : LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) (Fin 3) ↦
              θ e.dir / (Real.exp (-depthLogCharge L vK (K - (j + 1))) *
                ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ))))).re =
        ((chamberDiracC (n := 2) (ZMod.torusCast
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
            (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + depthMass L mbar K)
            1).det.re /
          (chamberDiracC (n := 2) (ZMod.torusCast
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
            (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + depthMass L mbar K)
            (linkPhaseC (Real.exp (-depthLogCharge L vK K))
              (chamberSeamField (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1)))
                (j + 1)) (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))))).det.re)⁻¹ *
          ((twistCoarseOperatorC (ZMod.torusCast (L ^ (j + 1) *
              (L * (L ^ m * chamberFlowSide L m T K (j + 1))))) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ ((L ^ (j + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (j + 1))
              ((L : ℝ) ^ (j + 1) * depthMass L mbar K)
              (fun ν ↦ ((θ ν + Real.pi : ℝ) : ℂ))).det.re /
            (twistCoarseOperatorC (ZMod.torusCast (L ^ (j + 1) *
              (L * (L ^ m * chamberFlowSide L m T K (j + 1))))) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ ((L ^ (j + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (j + 1))
              ((L : ℝ) ^ (j + 1) * depthMass L mbar K)
              (fun _ ↦ ((Real.pi : ℝ) : ℂ))).det.re * (1 + vr)) ∧
        |vr| ≤ 1 / 2 * Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 4 - 9 * ε) := by
    intro θ A hA hmean
    obtain ⟨h1, -, -⟩ := H' (CF := CF) (γF := γF) hCF hγF hγF24 T K vK mbar eBar0 CSigma
      gammaSigma e' hCS hgS he' hvK hT hK (by norm_num) hmbar (hstop.trans (min_le_left _ _))
      (fun _ _ _ ↦ 0) (fun _ _ ↦ rfl) j hj _ (by positivity) le_rfl θ A hA hmean
    simp only [Nat.add_sub_cancel] at h1
    rw [← towerCurlScale_fin_three_eq_rpow] at h1
    exact exists_re_towerFineDensity_eq_of_berezin L bE ρ _ _ _ _ hL1 hρ.le hμK _ j _ _ _ h1
  exact exists_twistAverage_measure_step_seven_seam hL (by omega) (j + 1)
    (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (by omega) bE hρ.le hρ1 hM
    (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar ((9 : ℕ) : ℝ) 2).1
    (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar ((9 : ℕ) : ℝ) 2).2 (Real.exp_pos _) hes
    (le_trans (by norm_num) hv8) g28 _ hqb (C₀ := 1) le_rfl
    (le_of_eq (by rw [one_pow, mul_one])) hε₃ hε₁ (inv_pos.2 hcpos) hr₀ hr₁
    (fun θ ↦ (twistCoarseOperatorC (ZMod.torusCast (L ^ (j + 1) *
        (L * (L ^ m * chamberFlowSide L m T K (j + 1))))) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        ((L ^ (j + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (j + 1))
        ((L : ℝ) ^ (j + 1) * depthMass L mbar K) (fun ν ↦ ((θ ν + Real.pi : ℝ) : ℂ))).det.re /
      (twistCoarseOperatorC (ZMod.torusCast (L ^ (j + 1) *
        (L * (L ^ m * chamberFlowSide L m T K (j + 1))))) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        ((L ^ (j + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (j + 1))
        ((L : ℝ) ^ (j + 1) * depthMass L mbar K) (fun _ ↦ ((Real.pi : ℝ) : ℂ))).det.re)
    (fun θ ↦ ⟨twistCoarseRatio_antiperiodic_pos_wilson (ZMod.torusCast (L ^ (j + 1) *
        (L * (L ^ m * chamberFlowSide L m T K (j + 1))))) hρ hL1
        (Nat.succ_le_succ (Nat.zero_le j)) (fun ν ↦ ZMod.torusCast_single _ ν) hμs0 hμs1 θ,
      HT L hL1 hL (j + 1) (L * (L ^ m * chamberFlowSide L m T K (j + 1)))
        (Nat.succ_le_succ (Nat.zero_le j)) hμs0 le_rfl hμs1 θ⟩) hY

/-- **A datum at which the hypotheses of
`exists_constants_twistAverage_measure_step_seven_of_mem_terminalCeilingSet_wilson` after its
charge ceiling hold** (a WITNESS): those of `exists_stopDatum_mem_terminalCeilingSet` (the
calibrated `C^F`, a ceiling of the terminal ceiling set below `ē`, the top side, the cutoff
`K = s_* + 1`, `m̄ = 1`) and the stop level `j + 1 = k_*` (`k_* ≥ 1`, `stopLevel_eq`); with
`r_1 = 1` every hypothesis of that statement after `ē` holds. It does not show that the constants
are those of the statement (they are free here), nor the conditions on `L`, `κ_d`, `α` and the
basis. -/
theorem exists_stopDatum_stopLevel_mem_terminalCeilingSet (CP γP : ℝ) {𝒮 ē ε : ℝ}
    (h𝒮 : 1 ≤ 𝒮) (hē : 0 < ē) (hε : 0 < ε) (hεbar : ε ≤ 1 / 200) {L : ℕ} (hL : 2 ≤ L)
    (m : ℕ) :
    ∃ (CF γF : ℝ) (T K : ℕ) (vK mbar eBar0 CSigma gammaSigma e' : ℝ) (j : ℕ),
      𝒮 ≤ CF ∧ 0 < γF ∧ γF ≤ 24 ∧ 0 ≤ CSigma ∧ 0 ≤ gammaSigma ∧
      e' ∈ terminalCeilingSet eBar0 ε L ((L : ℝ) ^ m) (terminalCalibConst CP γP CF γF)
        orderedKZero CSigma gammaSigma ∧
      Real.exp (-vK) ≤ e' ∧ depthSizeIndex L m 2 T vK 0 ≤ 0 ∧ stopDepth L m 2 T vK < K ∧
      0 < mbar ∧ Real.exp (-depthLogCharge L vK (K - stopLevel L m 2 T K vK)) ≤ ē ∧
      j + 1 = stopLevel L m 2 T K vK := by
  obtain ⟨CF, γF, T, K, vK, mbar, eBar0, CSigma, gammaSigma, e', h1, h2, h3, h4, h5, he', hvK,
    hT, hK, hm, hstop⟩ := exists_stopDatum_mem_terminalCeilingSet CP γP h𝒮 hē hε hεbar hL m
  obtain ⟨hL1, h8K, -, hscale⟩ := scale_of_mem_terminalCeilingSet he' hvK
  obtain ⟨-, hk⟩ := stopLevel_eq hL1 (by linarith only [h8K]) hscale hT hK
  exact ⟨CF, γF, T, K, vK, mbar, eBar0, CSigma, gammaSigma, e', stopLevel L m 2 T K vK - 1, h1,
    h2, h3, h4, h5, he', hvK, hT, hK, hm, hstop, by omega⟩

/-- **`μ̄ = ν̄/ν̄(1)` on every Borel set, for the twist average of Step 7 with the seam**
(QED3_supplement.tex 4c4750b l.5281: "By Definition qcm:zero-flux-law, `μ̄ = ν̄/ν̄(1)`"; QED3.tex
31a47c5 l.19151): for the twist average `ν̄` of `exists_twistAverage_measure_step_seven` at the
print's twist scale `s_θ = (qN)⁻¹` and the antiperiodic seam `A_χ`, `α_χ = π/q`, of the doubled
spins of Hermitian `σ` with the Clifford relations, positive weights, `0 ≤ ρ`, `ρ² ≠ 1`,
`M₀ - ρ/2 Σ w > 0` and every real mass `m`: `ν̄(S)/ν̄(1) = μ̄(S)` for every Borel set `S` of
curvatures, `μ̄` the zero-flux law at the mass `M₀ + m` and `r = 2π/q` read through the field
strength. Proof: the twist average does not see the seam
(`twistAverage_fineWeight_add_chamberSeamField`, as in
`twistAverage_measureReal_univ_le_towerGood_div`), and
`twistAverage_mul_fineWeight_div_eq_integral_zeroFluxLaw` at `Φ = 1_S` and `Φ = 1`. -/
theorem twistAverage_measureReal_div_eq_zeroFluxLaw {s : Type*} [DecidableEq s] [Fintype s]
    {L : ℕ} [NeZero L] (hL : Odd L) (k N : ℕ) [NeZero N] {q : ℝ} (hq : 0 < q)
    {σ : Fin 3 → Matrix s s ℂ} (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) {w : Fin 4 → ℝ}
    (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ^ 2 ≠ 1) (M₀ m εv : ℝ)
    (hM₀ : 0 < M₀ - ρ / 2 * ∑ i, w i)
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (f : F →ₗᵢ[ℝ] EuclideanSpace ℝ
      (CubicalCell (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i)) (Fin 3) 1))
    (hf : ∀ x, x ∈ Set.range f ↔ ∀ u ∈ CubicalCochain.cocycles ℝ
      (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i))) 1,
        ∑ c, u c * x.ofLp c = 0)
    (r : LatticeLink (Fin 3 → ZMod (towerSize L N k)) (Fin 3) → ℝ)
    (hr : ∀ c, (r c : ℂ) = chamberSeamField (towerSize L N k) (fun _ ↦ Real.pi / q) c)
    (ν : Measure (EuclideanSpace ℝ (LatticePlaquette (Fin 3 → ZMod (towerSize L N k)) (Fin 3))))
    (hν : ν = (((volume[|Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi]).prod
        ((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
          (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL)).withDensity
        fun x ↦ ENNReal.ofReal (fineWeight (ZMod.torusCast (towerSize L N k))
          (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv q M₀ m
          ((fun c ↦ ((towerTransversePotential (Fin 3) L k N x.2 c +
            ((L : ℝ) ^ k)⁻¹ * ((q * N)⁻¹ * x.1 c.dir) : ℝ) : ℂ)) + fun c ↦ (r c : ℂ))).re).map
        Prod.snd)
    {S : Set (EuclideanSpace ℝ (LatticePlaquette (Fin 3 → ZMod (towerSize L N k)) (Fin 3)))}
    (hS : MeasurableSet S) :
    ν.real S / ν.real Set.univ =
      (zeroFluxLaw (m := fun _ : Fin 3 ↦ towerSize L N k) σ w ρ (M₀ + m)
          (2 * Real.pi / q)).real
        ((fun x ↦ plaquetteRelabel 2 (towerSize L N k) (WithLp.toLp 2
          (fieldStrength (fun ν ↦ CubicalCochain.cubicProjHom (fun _ : Fin 3 ↦ towerSize L N k)
            (Pi.single ν 1)) (2 * Real.pi / q) 1 x))) ⁻¹' S) := by
  have := (integral_cond_twistBox fun _ ↦ 0).1
  have hq0 : q ≠ 0 := hq.ne'
  have hsc : ∀ a : ℝ, ((L : ℝ) ^ k)⁻¹ * ((q * N)⁻¹ * a) =
      a / (q * ((towerSize L N k : ℕ) : ℝ)) := fun a ↦ by
    rw [towerSize_eq]
    push_cast
    simp only [div_eq_mul_inv, mul_inv]
    ring
  have hfield : ∀ (θ : Fin 3 → ℝ)
      (G : EuclideanSpace ℝ (LatticePlaquette (Fin 3 → ZMod (towerSize L N k)) (Fin 3))),
      ((fun c ↦ ((towerTransversePotential (Fin 3) L k N G c +
        ((L : ℝ) ^ k)⁻¹ * ((q * N)⁻¹ * θ c.dir) : ℝ) : ℂ)) + fun c ↦ (r c : ℂ)) =
      (fun c ↦ ((towerTransversePotential (Fin 3) L k N G c +
        θ c.dir / (q * ((towerSize L N k : ℕ) : ℝ)) : ℝ) : ℂ)) +
        (0 + chamberSeamField (towerSize L N k) fun _ ↦ Real.pi / q) := fun θ G ↦ by
    funext c
    simp only [Pi.add_apply, zero_add, hsc, hr]
  obtain ⟨C, hC⟩ := exists_norm_fineWeight_le (ZMod.torusCast (towerSize L N k))
    (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv q M₀ m (fun c ↦ (r c : ℂ))
  have hre := fineWeight_ofReal_add_ofReal_eq_re (towerSize L N k) hσ (fun i ↦ (hw i).le) hρ0
    hM₀ m εv q
  have hfm : Measurable fun x : (Fin 3 → ℝ) × EuclideanSpace ℝ
      (LatticePlaquette (Fin 3 → ZMod (towerSize L N k)) (Fin 3)) ↦
      (fineWeight (ZMod.torusCast (towerSize L N k)) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ
        εv q M₀ m ((fun c ↦ ((towerTransversePotential (Fin 3) L k N x.2 c +
          ((L : ℝ) ^ k)⁻¹ * ((q * N)⁻¹ * x.1 c.dir) : ℝ) : ℂ)) + fun c ↦ (r c : ℂ))).re :=
    (Complex.continuous_re.comp ((continuous_fineWeight _ _ _ _ εv q M₀ m).comp
      ((continuous_pi fun c ↦ Complex.continuous_ofReal.comp
        (((continuous_apply c).comp ((continuous_towerTransversePotential k N).comp
          continuous_snd)).add (continuous_const.mul (continuous_const.mul
            ((continuous_apply c.dir).comp continuous_fst))))).add continuous_const))).measurable
  obtain ⟨-, hK⟩ := isFiniteMeasure_and_measureReal_twistWithDensity (towerSize L N k) _ hfm
    (fun x ↦ (hre _ r).2) (fun x ↦ (Complex.re_le_norm _).trans (hC _))
  have hbox : MeasurableSet (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  -- `ν̄(S)` as the complex twist average of the seam-free weight
  have key : ∀ S, MeasurableSet S → (ν.real S : ℂ) =
      ∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi, ((2 * Real.pi) ^ 3)⁻¹ •
        ∫ G, ((S.indicator 1 G : ℝ) : ℂ) *
          fineWeight (ZMod.torusCast (towerSize L N k)) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ))
            w ρ εv q M₀ m (fun c ↦ ((towerTransversePotential (Fin 3) L k N G c +
              θ c.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ))
          ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
            (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL) := by
    intro S hS
    have hseam := twistAverage_fineWeight_add_chamberSeamField (towerSize L N k) hq0
      (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv M₀ m
      (((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
        (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL).restrict S)
      (continuous_towerTransversePotential (ι := Fin 3) (L := L) k N).measurable 0
    rw [hν, hK S hS, (integral_cond_twistBox _).2, Complex.ofReal_mul,
      ← integral_complex_ofReal, ← integral_const_mul]
    refine (setIntegral_congr_fun hbox fun θ _ ↦ ?_).trans
      (hseam.trans (setIntegral_congr_fun hbox fun θ _ ↦ ?_))
    · rw [Complex.real_smul, ← integral_complex_ofReal]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun G ↦ ?_)
      exact (hre _ r).1.symm.trans (congrArg (fineWeight (ZMod.torusCast (towerSize L N k))
        (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv q M₀ m) (hfield θ G))
    · congr 1
      rw [← integral_indicator hS]
      refine integral_congr_ae (ae_of_all _ fun G ↦ ?_)
      by_cases hG : G ∈ S
      · simp only [Set.indicator_of_mem hG, Pi.one_apply, Complex.ofReal_one, one_mul, add_zero]
      · simp only [Set.indicator_of_notMem hG, Complex.ofReal_zero, zero_mul]
  have hU := key Set.univ MeasurableSet.univ
  simp only [Set.indicator_univ, Pi.one_apply, Complex.ofReal_one, one_mul] at hU
  have hΦm : Measurable fun G : EuclideanSpace ℝ
      (LatticePlaquette (Fin 3 → ZMod (towerSize L N k)) (Fin 3)) ↦
      ((S.indicator 1 G : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp (measurable_one.indicator hS)
  have hΦC : ∀ G : EuclideanSpace ℝ (LatticePlaquette (Fin 3 → ZMod (towerSize L N k)) (Fin 3)),
      ‖((S.indicator 1 G : ℝ) : ℂ)‖ ≤ 1 := fun G ↦ by
    by_cases hG : G ∈ S
    · simp [hG]
    · simp [hG]
  have hgm : Measurable fun x ↦ plaquetteRelabel 2 (towerSize L N k) (WithLp.toLp 2
      (fieldStrength (fun ν ↦ CubicalCochain.cubicProjHom (fun _ : Fin 3 ↦ towerSize L N k)
        (Pi.single ν 1)) (2 * Real.pi / q) 1 x)) :=
    ((plaquetteRelabel 2 (towerSize L N k)).continuous.comp
      (PiLp.continuous_toLp 2 _)).measurable.comp measurable_fieldStrength
  have h := (twistAverage_mul_fineWeight_div_eq_integral_zeroFluxLaw hL k N hq hσ hσσ hw hρ0 hρ M₀
    m εv hM₀ hΦm hΦC f hf).trans (integral_ofReal_indicator_comp _ hgm hS)
  rw [← key S hS, ← hU, ← Complex.ofReal_div] at h
  exact Complex.ofReal_injective h

/-- **Step 6 of Proposition 6.2 for the twist average of Step 7, the second half of
Proposition 6.2 (b)** (QED3_supplement.tex 4c4750b l.4919–4923, proof l.5252–5267): at the chamber
spins, the standard weights, `0 ≤ ρ < 1`, `M₀ - ρ/2 Σ w > 0` and every real mass `m`, on a side
`N = M t` with `t` odd and at least `13`, the twist average `ν̄` of Step 7 at `H_θ = θ/(qN)`
with the antiperiodic seam (tied to its definition) satisfies, for the Landau good event `𝒢` at
`j_1 = ⌈2 p log_L v⌉` levels, cubes of side `l = L^{2 j_1}` and `κ_1 = R` (the event of hgood,
formed when `2 j_1 ≤ k`): `μ̄(𝒢ᶜ) = ν̄(𝒢ᶜ)/ν̄(1) ≤ j_1 n³ e^{-(2R/C) v^{6p}}`, `n = L^k N`, with
`C = κ_∞` the supremum of the weighted column sums over the sides `M t`. Proof:
`twistAverage_measureReal_div_eq_zeroFluxLaw` and `zeroFlux_compl_towerLandauGood_le` at the
zero-flux law of mass `M₀ + m`, `r = 2π/q`. -/
theorem twistAverage_compl_towerLandauGood_le {L M : ℕ} [NeZero L] [NeZero M] (hL : Odd L)
    (h3 : 3 ≤ L) {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L))
    (k N : ℕ) [NeZero N] (hN : ∃ t : ℕ, Odd t ∧ 13 ≤ t ∧ N = M * t) {q : ℝ} (hq : 0 < q)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {M₀ : ℝ}
    (hM₀ : 0 < M₀ - ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) (m εv : ℝ)
    {v p : ℝ} (hv : 0 < v) (hcut : 2 * ⌈2 * p * Real.logb L v⌉₊ ≤ k)
    (ν : Measure (EuclideanSpace ℝ (LatticePlaquette (Fin 3 → ZMod (towerSize L N k)) (Fin 3))))
    (hν : ν = (((volume[|Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi]).prod
        ((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
          (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL)).withDensity
        fun x ↦ ENNReal.ofReal (fineWeight (ZMod.torusCast (towerSize L N k)) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ εv q M₀ m
          ((fun l ↦ ((towerTransversePotential (Fin 3) L k N x.2 l +
            ((L : ℝ) ^ k)⁻¹ * ((q * N)⁻¹ * x.1 l.dir) : ℝ) : ℂ)) +
            chamberSeamField (towerSize L N k) (fun _ ↦ Real.pi / q))).re).map Prod.snd) :
    let R := (lineFluctuationRowSup (Fin 3) L M b).toReal
    let C := sSup (landauWeightedColumnSums L b
      {m : ℕ+ | ∃ t : ℕ, Odd t ∧ 13 ≤ t ∧ (m : ℕ) = M * t})
    let J := ⌈2 * p * Real.logb L v⌉₊
    ν.real {F | towerBasisCoord (Fin 3) L b k N (fun c ↦ towerCoordOf (Fin 3) L k N F (.inr c)) ∈
        (towerLandauGood L b k N J (L ^ (2 * J)) (by omega) R)ᶜ} / ν.real Set.univ ≤
      J * (towerSize L N k : ℝ) ^ 3 * Real.exp (-(2 * R / C * v ^ (6 * p))) := by
  intro R C J
  obtain ⟨r, hr⟩ : ∃ r : LatticeLink (Fin 3 → ZMod (towerSize L N k)) (Fin 3) → ℝ,
      (fun l ↦ (r l : ℂ)) = chamberSeamField (towerSize L N k) (fun _ ↦ Real.pi / q) :=
    ⟨fun l ↦ (chamberSeamField (towerSize L N k) (fun _ ↦ Real.pi / q) l).re,
      funext fun l ↦ by simp [chamberSeamField]⟩
  have e1 : (chamberGamma : Fin 3 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) =
      fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ) := rfl
  rw [e1, ← hr] at hν
  obtain ⟨⟨V, hV⟩, -, -, -, -⟩ := matterPartition_twistAverage_hypotheses_witness (towerSize L N k)
  have hρ2 : ρ ^ 2 ≠ 1 := ne_of_lt (by nlinarith only [hρ0, hρ1])
  have hZ : Continuous fun F : EuclideanSpace ℝ
      (LatticePlaquette (Fin 3 → ZMod (towerSize L N k)) (Fin 3)) ↦
      towerBasisCoord (Fin 3) L b k N (fun c ↦ towerCoordOf (Fin 3) L k N F (.inr c)) :=
    (continuous_towerBasisCoord (ι := Fin 3) (L := L) b k N).comp
      (continuous_pi fun c ↦ (continuous_apply (Sum.inr c)).comp ((PiLp.continuous_ofLp 2 _).comp
        (continuous_towerCoordOf (ι := Fin 3) (L := L) k N)))
  have hS : MeasurableSet {F : EuclideanSpace ℝ
      (LatticePlaquette (Fin 3 → ZMod (towerSize L N k)) (Fin 3)) |
      towerBasisCoord (Fin 3) L b k N (fun c ↦ towerCoordOf (Fin 3) L k N F (.inr c)) ∈
        (towerLandauGood L b k N J (L ^ (2 * J)) (by omega) R)ᶜ} :=
    ((isClosed_towerLandauGood L b k N J (L ^ (2 * J)) (by omega) R).isOpen_compl.preimage
      hZ).measurableSet
  rw [twistAverage_measureReal_div_eq_zeroFluxLaw hL k N hq isHermitian_pauli
    pauli_mul_add_pauli_mul (w := ![6, 6 * √2, 6 * √2, 6]) standardWeights_pos hρ0 hρ2 M₀ m εv
    hM₀ V.subtypeₗᵢ hV r (fun c ↦ congrFun hr c) ν hν hS]
  obtain ⟨-, hle⟩ := zeroFlux_compl_towerLandauGood_le hL h3 b k N hN isHermitian_pauli
    pauli_mul_add_pauli_mul (w := ![6, 6 * √2, 6 * √2, 6])
    (fun i ↦ (standardWeights_pos i).ne') (standardWeights_pos 0).le
    (standardWeights_pos (Fin.last 3)).le (abs_lt.2 ⟨by linarith only [hρ0], hρ1⟩) (M₀ + m)
    (div_pos (mul_pos two_pos Real.pi_pos) hq) hv hcut
  have hm : MeasurableSet {F |
      towerBasisCoord (Fin 3) L b k N (fun c ↦ towerCoordOf (Fin 3) L k N
        (plaquetteRelabel 2 (towerSize L N k) (WithLp.toLp 2 F)) (.inr c)) ∉
        towerLandauGood L b k N J (L ^ (2 * J)) (by omega) R} :=
    hS.preimage ((plaquetteRelabel 2 (towerSize L N k)).continuous.comp
      (PiLp.continuous_toLp 2 _)).measurable
  rw [Measure.map_apply measurable_fieldStrength hm] at hle
  have hfin : (J : ℝ≥0∞) * ((towerSize L N k : ℕ) : ℝ≥0∞) ^ 3 *
      ENNReal.ofReal (Real.exp (-(2 * R / C * v ^ (6 * p)))) ≠ ⊤ := by
    finiteness
  have h := ENNReal.toReal_mono hfin hle
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (Real.exp_pos _).le] at h
  exact h

/-- WITNESS of the side and cutoff hypotheses of `twistAverage_compl_towerLandauGood_le` at a
nonzero number of levels: `L = 5`, `M = 3`, the side `N = 3 · 13`, `v = 25`, `p = 1/4`, so that
`j_1 = ⌈2 p log_5 25⌉ = 1` and the cutoff `2 j_1 ≤ k` holds at `k = 2`. The remaining hypotheses
are those of the chamber data (`matterPartition_twistAverage_hypotheses_witness`) and the tie of
`ν` to its definition. -/
example : (∃ t : ℕ, Odd t ∧ 13 ≤ t ∧ (3 * 13 : ℕ) = 3 * t) ∧
    ⌈2 * (1 / 4 : ℝ) * Real.logb 5 ((5 : ℝ) ^ 2)⌉₊ = 1 ∧
    2 * ⌈2 * (1 / 4 : ℝ) * Real.logb 5 ((5 : ℝ) ^ 2)⌉₊ ≤ 2 := by
  have h : ⌈2 * (1 / 4 : ℝ) * Real.logb 5 ((5 : ℝ) ^ 2)⌉₊ = 1 := by
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  exact ⟨⟨13, by decide, le_rfl, rfl⟩, h, by rw [h]⟩

/-- **A ratio of real parts is unchanged by a real factor almost everywhere**: if `f = c g`
almost everywhere on `S` with a real `c ≠ 0`, then
`∫_S 1_B Re f / Re ∫_S f = ∫_S 1_B Re g / Re ∫_S g`. -/
theorem div_re_setIntegral_eq_of_ae_eq_ofReal_mul {Z : Type*} [MeasurableSpace Z]
    {ν : Measure Z} {S B : Set Z} {f g : Z → ℂ} {c : ℝ} (hc : c ≠ 0)
    (h : ∀ᵐ z ∂(ν.restrict S), f z = (c : ℂ) * g z) :
    (∫ z in S, B.indicator (fun _ ↦ (1 : ℝ)) z * (f z).re ∂ν) / (∫ z in S, f z ∂ν).re =
      (∫ z in S, B.indicator (fun _ ↦ (1 : ℝ)) z * (g z).re ∂ν) / (∫ z in S, g z ∂ν).re := by
  have h1 : ∫ z in S, B.indicator (fun _ ↦ (1 : ℝ)) z * (f z).re ∂ν =
      c * ∫ z in S, B.indicator (fun _ ↦ (1 : ℝ)) z * (g z).re ∂ν := by
    rw [← integral_const_mul]
    refine integral_congr_ae (h.mono fun z hz ↦ ?_)
    simp only [hz, Complex.re_ofReal_mul]
    ring
  have h2 : (∫ z in S, f z ∂ν).re = c * (∫ z in S, g z ∂ν).re := by
    rw [integral_congr_ae h, integral_const_mul, Complex.re_ofReal_mul]
  rw [h1, h2, mul_div_mul_left _ _ hc]

/-- **The fine weight at a fluctuation is the mixture constant times `det B det 𝒟`, up to the
normaliser** (QED3_supplement.tex 4c4750b l.5165, l.5173–5174, Step 1 (i), the second identity
`y_0(Af_0(A', ζ)) = C_det det B det 𝒟`, read for the fine weight `w_N` of Step 7): for `L > 1`,
`ρ ≥ 0` and a positive reference mass `μ`, at every real added mass `m`, vacuum energy, depth,
side, terminal field and basis point `z` at which `det B` is a unit,
`(det 𝒟_M[1] / det 𝒟_M[A_χ]) w_N(A_0^↓(A, ζ(z)) + A_χ) = C_mix det B det 𝒟`, `M = ρ/2 Σ w + μ`,
`C_mix` the constant of the mixture. Proof: the closed form of the fine weight (the integrand
step of `mul_towerFineDensity_eq_mul_setIntegral_det`) and
`mixtureConstant_mul_det_towerBlockedOperator_mul_det_towerCoarseOperator`. -/
theorem det_div_det_mul_fineWeight_eq_mixtureConstant_mul (L : ℕ) [NeZero L] {κb : Type*}
    [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (ρ q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (μ m : ℝ) (hL : 1 < L) (hρ : 0 ≤ ρ) (hμ : 0 < μ)
    (εv : ℝ) (j N : ℕ) [NeZero N] (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (z : TowerBasisIndex (Fin 3) L κb N (j + 1) → ℝ)
    (hB : IsUnit (towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ
      (μ + m) A (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩)).det) :
    (chamberDiracC (n := 2) (ZMod.torusCast (towerSize L N (j + 1))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ
          (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ) 1).det /
        (chamberDiracC (n := 2) (ZMod.torusCast (towerSize L N (j + 1))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ
          (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ)
          (linkPhaseC q (chamberSeamField (towerSize L N (j + 1)) αχ))).det *
        fineWeight (ZMod.torusCast (towerSize L N (j + 1))) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          εv q (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ) m
          ((fun l ↦ (towerFieldOfBasis (Fin 3) L bE (j + 1) N A z l : ℂ)) +
            chamberSeamField (towerSize L N (j + 1)) αχ) =
      (Complex.exp (-((εv : ℂ) * ((towerSize L N (j + 1) : ℕ) : ℂ) ^ 3)) *
         (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (towerSize L N (j + 1))) chamberGamma
           ![6, 6 * √2, 6 * √2, 6] ρ
           (linkPhaseC q (chamberSeamField (towerSize L N (j + 1)) αχ)) i + (μ : ℂ) • 1).det⁻¹ /
        (((blockPenaltyCoeff (L : ℝ) (j + 1) : ℝ) : ℂ) ^
            Fintype.card ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) *
          (L : ℂ) ^ ((j + 1) * Fintype.card
            (((Fin 3 → ZMod (towerSize L N (j + 1))) × SignedPerm (Fin 3)) ×
              (Fin 2 ⊕ Fin 2))))) *
        ((towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ (μ + m) A
            (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩)).det *
          (towerCoarseOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ (μ + m) A
            (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩)).det) := by
  have h₁ := (det_chamberDiracC_chamberGamma_one_pos (towerSize L N (j + 1)) hρ hμ).ne'
  rw [mixtureConstant_mul_det_towerBlockedOperator_mul_det_towerCoarseOperator L ρ q αχ μ
    (εv : ℂ) hL m j N A _ hB, fineWeight]
  refine div_mul_mul_div_eq h₁ ?_ ?_ ?_
  · rw [chamberDiracC_eq_sum_bondDifferenceC_add_mass _ _ _ _ _ _ sum_smul_bondDirection_standard]
  · rw [Complex.ofReal_exp]
    congr 1
    simp [ZMod.card]
  · rw [show ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ + m =
        ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + (μ + m) by ring,
      chamberDiracC_eq_sum_bondDifferenceC_add_mass _ _ _ _ _ _ sum_smul_bondDirection_standard]
    rfl

/-- **The law matching of Step 7 and Step 9: `𝖯^{0,A'}(𝓑) = E^{A'}[det 𝒟; 𝓑] / E^{A'}[det 𝒟]`**
(QED3_supplement.tex 4c4750b l.5144, l.5160–5174, Step 1 (i), and the first line of Step 9,
l.5344): for `L > 1`, `ρ ≥ 0` and a positive reference mass `μ`, at every real added mass `m`,
vacuum energy, depth, side, radii and terminal field at which `det B` is a unit for almost every
point of the box, and for every set `𝓑` of basis coordinates, the probability of Step 7,
`∫_{Box} 1_𝓑 Re w_N / Re Y` (`Y` the iterated box density of `w_N` at the seam `A_χ`), equals
`∫_{Box} 1_𝓑 Re(det B det 𝒟) / Re ∫_{Box} det B det 𝒟`, the measure proportional to
`det B det 𝒟 = det 𝒟_0 / C_det` on the box at the lattice mass `μ + m`. Proof:
`det_div_det_mul_fineWeight_eq_mixtureConstant_mul`; the two constants agree up to the real
factor `e^{-ε^v T³} / (det 𝒟_M[1] b_{j+1}^n L^{(j+1) d})`
(`mixtureConstant_mul_eq_marginalConstant`); `div_re_setIntegral_eq_of_ae_eq_ofReal_mul`. -/
theorem setIntegral_indicator_re_fineWeight_div_eq_det (L : ℕ) [NeZero L] {κb : Type*}
    [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (ρ q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (μ m : ℝ) (hL : 1 < L) (hρ : 0 ≤ ρ) (hμ : 0 < μ)
    (εv : ℝ) (j N : ℕ) [NeZero N] (qb : Fin (j + 1) → ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (hU : ∀ᵐ z ∂((Measure.pi fun _ ↦ gaussianReal 0 1).restrict
        (towerBox (Fin 3) L (κ := κb) (j + 1) N qb)),
      IsUnit (towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ
        (μ + m) A (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩)).det)
    (𝓑 : Set (TowerBasisIndex (Fin 3) L κb N (j + 1) → ℝ)) :
    (∫ z in towerBox (Fin 3) L (κ := κb) (j + 1) N qb, 𝓑.indicator (fun _ ↦ (1 : ℝ)) z *
        (fineWeight (ZMod.torusCast (towerSize L N (j + 1))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ εv q
          (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ) m
          ((fun l ↦ (towerFieldOfBasis (Fin 3) L bE (j + 1) N A z l : ℂ)) +
            chamberSeamField (towerSize L N (j + 1)) αχ)).re
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) /
      (towerFineDensity L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ bE (j + 1) N qb εv q
        (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ) m
        (chamberSeamField (towerSize L N (j + 1)) αχ) A).re =
    (∫ z in towerBox (Fin 3) L (κ := κb) (j + 1) N qb, 𝓑.indicator (fun _ ↦ (1 : ℝ)) z *
        ((towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ (μ + m) A
            (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩)).det *
          (towerCoarseOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ (μ + m) A
            (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩)).det).re
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) /
      (∫ z in towerBox (Fin 3) L (κ := κb) (j + 1) N qb,
        (towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ (μ + m) A
            (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩)).det *
          (towerCoarseOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ (μ + m) A
            (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩)).det
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1)).re := by
  have h₁ := det_chamberDiracC_chamberGamma_one_pos (towerSize L N (j + 1)) hρ hμ
  obtain ⟨hcpos, hceq⟩ := det_chamberDiracC_one_div_det_seam_eq_ofReal (towerSize L N (j + 1))
    (ρ := ρ) (μ := μ) hρ hμ q αχ
  have hmarg := mixtureConstant_mul_eq_marginalConstant L hL hρ q αχ hμ εv j N
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  have hb : 0 < blockPenaltyCoeff (L : ℝ) (j + 1) :=
    lt_of_lt_of_le (sub_pos.2 (inv_lt_one_of_one_lt₀ hL1))
      (sub_le_blockPenaltyCoeff hL1 (k := j + 1) (Nat.succ_le_succ (Nat.zero_le j)))
  have hd := ofReal_re_eq_of_pos h₁
  have hP0 : (0 : ℝ) < blockPenaltyCoeff (L : ℝ) (j + 1) ^
      Fintype.card ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) * (L : ℝ) ^ ((j + 1) * Fintype.card
        (((Fin 3 → ZMod (towerSize L N (j + 1))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))) :=
    mul_pos (pow_pos hb _) (pow_pos (by linarith only [hL1]) _)
  have hd0 : 0 < (chamberDiracC (n := 2) (ZMod.torusCast (towerSize L N (j + 1))) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ
      (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ) 1).det.re :=
    (Complex.pos_iff.1 h₁).1
  refine div_re_setIntegral_eq_of_ae_eq_ofReal_mul (c := Real.exp (-(εv * Fintype.card
      (Fin 3 → ZMod (towerSize L N (j + 1))))) /
      ((chamberDiracC (n := 2) (ZMod.torusCast (towerSize L N (j + 1))) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ
        (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ) 1).det.re *
      (blockPenaltyCoeff (L : ℝ) (j + 1) ^ Fintype.card ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) *
        (L : ℝ) ^ ((j + 1) * Fintype.card
          (((Fin 3 → ZMod (towerSize L N (j + 1))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))))))
    (div_pos (Real.exp_pos _) (mul_pos hd0 hP0)).ne' (hU.mono fun z hz ↦ ?_)
  have hpt := det_div_det_mul_fineWeight_eq_mixtureConstant_mul L bE ρ q αχ μ m hL hρ hμ εv j N
    A z hz
  rw [hceq] at hpt hmarg
  have hn0 : (((chamberDiracC (n := 2) (ZMod.torusCast (towerSize L N (j + 1))) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ
      (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ) 1).det.re /
    (chamberDiracC (n := 2) (ZMod.torusCast (towerSize L N (j + 1))) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ
      (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + μ)
      (linkPhaseC q (chamberSeamField (towerSize L N (j + 1)) αχ))).det.re : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 hcpos.ne'
  have hPc : ((blockPenaltyCoeff (L : ℝ) (j + 1) : ℝ) : ℂ) ^
        Fintype.card ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) *
      (L : ℂ) ^ ((j + 1) * Fintype.card
        (((Fin 3 → ZMod (towerSize L N (j + 1))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.2 hb.ne'))
      (pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne L)))
  apply mul_left_cancel₀ hn0
  rw [hpt]
  rw [div_mul_cancel₀ _ hPc] at hmarg
  rw [hmarg]
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast]
  rw [hd]
  ring

/-- WITNESS of the hypothesis `hU` of `setIntegral_indicator_re_fineWeight_div_eq_det` at every
positive lattice mass `μ + m` (`μ > 0`, `m ≥ 0`), every charge, character, depth, side, radii and
terminal field: `det B` is a unit at every point
(`isUnit_det_towerBlockedOperator_and_towerCoarseOperator_chamberGamma_standard`). At the stop of
the pair trajectory, at either sign of the mass, `hU` is the second conclusion of
`exists_chargeCeiling_flowPairNative_stop_printForm`. -/
example (L : ℕ) [NeZero L] (hL : 1 < L) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) {ρ : ℝ} (hρ : 0 ≤ ρ) (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) {μ m : ℝ} (hμ : 0 < μ) (hm : 0 ≤ m) (j N : ℕ)
    [NeZero N] (qb : Fin (j + 1) → ℝ) (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) :
    ∀ᵐ z ∂((Measure.pi fun _ ↦ gaussianReal 0 1).restrict
        (towerBox (Fin 3) L (κ := κb) (j + 1) N qb)),
      IsUnit (towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (j + 1) N q αχ
        (μ + m) A (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) N z ⟨i, l⟩)).det :=
  ae_of_all _ fun _ ↦ (isUnit_det_towerBlockedOperator_and_towerCoarseOperator_chamberGamma_standard
    L hρ hL (Nat.succ_le_succ (Nat.zero_le j)) N q αχ (by linarith) A _).1

end AbelianGauge

/-- info: 'AbelianGauge.exists_abs_log_twistCoarseRatio_antiperiodic_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_abs_log_twistCoarseRatio_antiperiodic_le

/-- info: 'AbelianGauge.re_eq_inv_mul_one_add_of_eq_ofReal_mul'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.re_eq_inv_mul_one_add_of_eq_ofReal_mul

/-- info: 'AbelianGauge.exists_re_towerFineDensity_eq_of_berezin'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_re_towerFineDensity_eq_of_berezin

/-- info: 'AbelianGauge.exists_twistAverage_measure_step_seven_seam'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_twistAverage_measure_step_seven_seam

/-- info:
'AbelianGauge.exists_constants_twistAverage_measure_step_seven_of_mem_terminalCeilingSet_wilson'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.exists_constants_twistAverage_measure_step_seven_of_mem_terminalCeilingSet_wilson

/-- info: 'AbelianGauge.exists_stopDatum_stopLevel_mem_terminalCeilingSet'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_stopDatum_stopLevel_mem_terminalCeilingSet

/-- info: 'AbelianGauge.twistAverage_measureReal_div_eq_zeroFluxLaw'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.twistAverage_measureReal_div_eq_zeroFluxLaw

/-- info: 'AbelianGauge.twistAverage_compl_towerLandauGood_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.twistAverage_compl_towerLandauGood_le

/-- info: 'AbelianGauge.div_re_setIntegral_eq_of_ae_eq_ofReal_mul'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.div_re_setIntegral_eq_of_ae_eq_ofReal_mul

/-- info: 'AbelianGauge.det_div_det_mul_fineWeight_eq_mixtureConstant_mul'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.det_div_det_mul_fineWeight_eq_mixtureConstant_mul

/-- info: 'AbelianGauge.setIntegral_indicator_re_fineWeight_div_eq_det'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.setIntegral_indicator_re_fineWeight_div_eq_det
