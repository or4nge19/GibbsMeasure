/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairTunedStopConstants
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerDensityBerezin
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairTunedStopWilson
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalCommonPartitionWilson

/-!
# The Berezin integral of the density of the photon tower at the stop of the tuned trajectory

QED3_supplement.tex l.5162 (Proposition 6.2, proof, Step 1 (i)): "Both measures can be
normalised, as `𝓕_{k⋆}(A'; 0) ≠ 0` and `Y_*(A') > 0`", and l.5286, `Y_*(A + c_θ) = Rtw_θ (1 +
vrem)` with `|vrem| ≤ ε_1`, both cited from the construction paper. THE PRINT'S SOURCE: QED3.tex
(31a47c5) thm:term-density, eq:term-iterated-density (l.14140-14148: `Y_*` is the integral of
the fine weight `w_N` against the fluctuation boxes; l.5270 of the supplement says the same),
and prop:term-remainder, eq:term-density-remainder (l.14961-14971: `Y_*(A + c_θ) =
e^{-ε^v_k ℓ_*³} R^tw_θ (1 + r_*)`, `|r_*| ≤ ε_1`, for every mean-zero real `A` with
`‖dA‖_∞ ≤ p_*` and every `θ ∈ ℝ³`); `ε^v_{k⋆} = 0` on the tuned trajectory (l.13647-13667).

The carrier proves prop:term-remainder at the stop of the tuned trajectory for the iterated box
density `towerFineDensity`, at every Wilson parameter `0 < ρ < 1` and under numerical premises
(`exists_constants_forall_towerFineDensity_eq_mul_one_add_of_tunedFlowStop_wilson`). This file
reads
it for the Berezin integral of `towerDensity`, the object of Step 1: at every real added mass
that integral is the normaliser `det 𝒟_M[1] / det 𝒟_M[A_χ]` times `towerFineDensity`
(`berezin_val_towerDensity_eq_mul_towerFineDensity_of_real`), and the normaliser cancels the one
of the carrier's statement.

* `AbelianGauge.exists_constants_forall_berezin_val_towerDensity_pos_of_tunedFlowStop_wilson`: at
  every `0 < ρ < 1`; the statement at `ρ = 1/2`
  (`exists_constants_forall_berezin_val_towerDensity_pos_of_tunedFlowStop`) is its instance.

## References

* QED3_supplement.tex: l.5139-5184, l.5270, l.5286.
* QED3.tex 31a47c5: l.13647-13667, l.14062-14082, l.14140-14148, l.14961-14998.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm EuclideanSpace
open scoped ComplexOrder

namespace AbelianGauge

open Extraction Polymer CubicalCell Parametrix ChamberDirac Localization SimpleGraph Matrix
  ExteriorAlgebra.WeightedEven

/-- REDUCTION on the numerical premises of
`exists_constants_forall_towerFineDensity_eq_mul_one_add_of_tunedFlowStop_wilson`, all standing
and taken over unchanged (the decay of the Landau minimizer with constants `C_P`, `γ_P`; the
calibration premises `2 e C ℓ² P ≤ c_δ`, `4 C ℓ² P ≤ e^{-ε}`; the cube relations of `K'`; the
bounds on `M₀`, `𝒮`, `c_κ`, `c_fl`, the polymer sum and the weight `wt`; the stop conditions,
among them `e_*^{1/4-9ε} ≤ 1/8`). WEAKER THAN THE PRINT, said first: the pair is the carrier's
tuned initial pair `chamberTunedFlowPair`; the external families `𝔓_i` are parameters vanishing
at the zero connection; the items of that statement stand.

**`Y_*(A + c_θ) = R_θ (1 + vrem)`, `Y_*(A + c_θ) > 0`, and the second measure can be
normalised, at every Wilson parameter `0 < ρ < 1`** (QED3_supplement.tex l.5162, l.5286, at the
supplement's `0 < ρ < 1`, l.73, l.4412; QED3.tex 31a47c5 l.14961-14971): at the stop level
`j + 1 = k_*` of the tuned trajectory, for every `θ` and every mean-zero real `A` with
`|curl A| ≤ P ≤ (-log e_*)^p`, at the field `(L^{k_*})^{1/2}(A + c_θ)`, the Berezin integral
`Y` of the density of the tower from the tuned initial pair (the level-zero data
`(m̄_K, e_0, π / e_0)`, the trajectory's radii) satisfies: (1) `Y = R_θ (1 + δ)` with
`|δ| ≤ e_*^{1/4-9ε} / 2`, `R_θ` the real ratio of the twisted coarse determinants at `θ + π𝟙`
and `π𝟙`; (2) `Y` is a positive real number; (3) `∫_{Box} det 𝒟_0` is a positive real number,
`𝒟_0` the fine operator at the lattice mass `m̄_K + m_0` and the fine link field of the tower:
the measure proportional to `det 𝒟_0 mup` is finite and nonzero. Proof: the bridge
`berezin_val_towerDensity_eq_mul_towerFineDensity_of_real`, whose normaliser is the positive
real of `det_chamberDiracC_one_div_det_seam_eq_ofReal`; `R_θ > 0`
(`twistCoarseRatio_antiperiodic_pos_wilson`); `Y ≥ 0` (`berezin_val_towerDensity_nonneg`).
GENERALISATION of the statement at `ρ = 1/2`, its instance below; the proof uses of `ρ` only
`0 < ρ < 1` (`ρ < 1` for the remainder at the tuned stop). -/
theorem exists_constants_forall_berezin_val_towerDensity_pos_of_tunedFlowStop_wilson {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ M₀ : ℝ, ∃ cδ : ℝ, 0 < cδ ∧
    ∀ (L : ℕ) [NeZero L], Odd L →
    ∀ {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)),
    IsReflectionEigenbasis bE →
    61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 →
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
    ∀ p0 : ℝ, ∀ᶠ m in atTop, ∀ p : ℝ,
    ∃ ē : ℝ, 0 < ē ∧
      ∀ {CP γP : ℝ}, 0 ≤ CP → 0 < γP →
      (∀ (n N : ℕ) [NeZero n] [NeZero N], Odd n →
        ∀ (z' : Fin 3 → ZMod N) (ν : Fin 3) (y : Fin 3 → ZMod (n * N)) (μ : Fin 3),
          |(lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
              LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ) ⟨y, μ⟩| ≤
            CP * (n : ℝ)⁻¹ *
              Real.exp (-(γP * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖))) →
      ∀ {CF γF : ℝ}, 0 ≤ CF → 0 < γF →
      ∀ (r T K : ℕ) (vK mbar c : ℝ),
      (c + 2) * Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ^ ε ≤
        (1 - (L : ℝ) ^ (-ε / 2)) / 16 →
      15 ≤ vK → 2 ≤ r → (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) →
      (31 * L + 16 : ℝ) < vK ^ r → depthSizeIndex L m r T vK 0 ≤ 0 →
      stopDepth L m r T vK < K → 61 * (sizeConst * count₀) ≤ c → 1 ≤ p0 → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ≤ ē →
      ∀ 𝔓 : ∀ i : ℕ, Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K i)) →
          (LatticeLink (Fin 3 → ZMod (L ^ i * (L * (L ^ m * chamberFlowSide L m T K i))))
            (Fin 3) → ℂ) → ℂ,
      (∀ i X, 𝔓 i X 0 = 0) →
      ∀ j : ℕ, j + 1 = stopLevel L m r T K vK →
      ∀ P : ℝ, 0 ≤ P → P ≤ depthLogCharge L vK (K - (j + 1)) ^ p →
      ∀ (K' : ℕ) [NeZero K'] (cκ cfl : ℝ)
        (wt : ((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) ×
            (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℝ) [Fact (∀ g, 0 < wt g)],
      2 * Real.exp (-depthLogCharge L vK (K - (j + 1))) * terminalCalibConst CP γP CF γF *
          ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ) ^ 2 * P ≤ cδ →
      4 * terminalCalibConst CP γP CF γF * ((L * (L ^ m * chamberFlowSide L m T K
          (j + 1)) : ℕ) : ℝ) ^ 2 * P ≤ Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-ε) →
      (L ^ (j + 1) * L ^ m) * K' = L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))) →
      L ^ (j + 1) ∣ L ^ (j + 1) * L ^ m →
      Odd (L ^ (j + 1) * L ^ m / L ^ (j + 1)) →
      3 * (L ^ (j + 1) * L ^ m) + L ^ (j + 1) ≤ L ^ (j + 1) *
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))) →
      4 * L ^ (j + 1) < L ^ (j + 1) * L ^ m →
      M₀ * ((L ^ (j + 1) : ℕ) : ℝ) ≤ ((L ^ (j + 1) * L ^ m : ℕ) : ℝ) →
      226 * 𝒮 ^ 2 ≤ terminalCalibConst CP γP CF γF ^ 2 →
      0 ≤ cκ → 0 ≤ cfl →
      8 * terminalCalibConst CP γP CF γF ^ 2 * ((L * (L ^ m * chamberFlowSide L m T K
          (j + 1)) : ℕ) : ℝ) ^ 6 *
          ((blockPenaltyCoeff (L : ℝ) (j + 1))⁻¹ + ((L : ℝ) ^ (j + 1) * depthMass L mbar K)⁻¹) ≤
        Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-ε / 2) →
      4 * (2 * terminalCalibConst CP γP CF γF + cκ + 5 * cfl + 6) *
          ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ) ^ 3 ≤
        Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-ε) →
      Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 4 - 9 * ε) ≤ 1 / 8 →
      (∀ y, ∑ Z ∈ connectedPolymers (L * chamberFlowSide L m T K (j + 1)) with y ∈ Z,
        Real.exp (-κd * size (L * chamberFlowSide L m T K (j + 1)) Z) ≤ cκ) →
      (∀ g, wt g = (terminalCalibConst CP γP CF γF)⁻¹ *
        Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-(1 / 4) + ε)) →
      ∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))) P, dirMean A = 0 →
      (∃ δ : ℂ, berezin (Pi.basisFun ℂ (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j +
        1)))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) (WeightedEven.val _ 1 (towerDensity L bE ρ
        (Real.exp (-depthLogCharge L vK K)) (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))
        (depthMass L mbar K) (((chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 r).2 : ℝ)
        : ℂ) (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 r).1 j (L * (L ^ m *
        chamberFlowSide L m T K (j + 1))) (fun i ↦ depthLogCharge L vK (K - (j + 1 - 1 - i)) ^ p0)
        (((L : ℝ) ^ (j + 1)) ^ (1 / 2 : ℝ) • (A + fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m *
        chamberFlowSide L m T K (j + 1)))) (Fin 3) ↦ θ l.dir / (Real.exp (-depthLogCharge L vK (K -
        (j + 1))) * ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ)))))) =
        ((((twistCoarseOperatorC (ZMod.torusCast (L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T
        K (j + 1))))) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ ((L ^ (j + 1) : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L (j + 1)) ((L : ℝ) ^ (j + 1) * depthMass L mbar K) (fun ν ↦ ((θ ν +
        Real.pi : ℝ) : ℂ))).det.re / (twistCoarseOperatorC (ZMod.torusCast (L ^ (j + 1) * (L * (L ^
        m * chamberFlowSide L m T K (j + 1))))) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ ((L ^
        (j + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (j + 1)) ((L : ℝ) ^ (j + 1) * depthMass L mbar K)
        (fun _ ↦ ((Real.pi : ℝ) : ℂ))).det.re) : ℝ) : ℂ) * (1 + δ) ∧ ‖δ‖ ≤ 1 / 2 * Real.exp
        (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 4 - 9 * ε)) ∧
      0 < berezin (Pi.basisFun ℂ (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) ×
        (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) (WeightedEven.val _ 1 (towerDensity L bE ρ (Real.exp
        (-depthLogCharge L vK K)) (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) (depthMass L
        mbar K) (((chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 r).2 : ℝ) : ℂ)
        (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 r).1 j (L * (L ^ m *
        chamberFlowSide L m T K (j + 1))) (fun i ↦ depthLogCharge L vK (K - (j + 1 - 1 - i)) ^ p0)
        (((L : ℝ) ^ (j + 1)) ^ (1 / 2 : ℝ) • (A + fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m *
        chamberFlowSide L m T K (j + 1)))) (Fin 3) ↦ θ l.dir / (Real.exp (-depthLogCharge L vK (K -
        (j + 1))) * ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ)))))) ∧
      ∃ Z : ℝ, 0 < Z ∧ ∫ z in towerBox (Fin 3) L (κ := κb) (j + 1) (L * (L ^ m * chamberFlowSide L m
        T K (j + 1))) (fun i ↦ depthLogCharge L vK (K - (j + 1 - 1 - i)) ^ p0), (∑ i,
        bondDifferenceC (n := 2) (ZMod.torusCast (towerSize L (L * (L ^ m * chamberFlowSide L m T K
        (j + 1))) (j + 1))) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (towerSeamLinkField L (j +
        1) (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (Real.exp (-depthLogCharge L vK K)) (fun
        _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) (((L : ℝ) ^ (j + 1)) ^ (1 / 2 : ℝ) • (A +
        fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) (Fin 3) ↦
        θ l.dir / (Real.exp (-depthLogCharge L vK (K - (j + 1))) * ((L * (L ^ m * chamberFlowSide L
        m T K (j + 1)) : ℕ) : ℝ)))) (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) (L * (L ^ m *
        chamberFlowSide L m T K (j + 1))) z ⟨i, l⟩)) i + (((depthMass L mbar K) +
        (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 r).1 : ℝ) : ℂ) • 1).det
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1) = (Z : ℂ) := by
  obtain ⟨𝒮, h𝒮, M₀, cδ, hcδ, H⟩ :=
    exists_constants_forall_towerFineDensity_eq_mul_one_add_of_tunedFlowStop_wilson hρ hρ1
      hα0 hα1
  refine ⟨𝒮, h𝒮, M₀, cδ, hcδ, fun L _ hL κb _ bE hbE hLfl ↦ ?_⟩
  intro κd hκd1 hκd2 ε hε hεbar hα p0
  obtain ⟨hL8, hL2400⟩ := four_pow_le_and_le_rpow_of_flowParameter hLfl
  have hL1 : 1 < L := by omega
  have hL13 : 13 ≤ L := by omega
  refine (H L hL bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα p0).mono fun m hm p ↦ ?_
  obtain ⟨ē, hē, H'⟩ := hm p
  refine ⟨ē, hē, ?_⟩
  intro CP γP hCP hγP hLan CF γF hCF hγF r T K vK mbar c hc hvK hr hscale h31 hT hK hcX hp0 hmbar
    hstop 𝔓 h𝔓 j hj P hP0 hPle K' _ cκ cfl wt _ hδ1 hδ2 hK' hdvd hodd h3 h4 hM0 h226 hcκ hcfl
    h8 h4b he18 hpol hwt θ A hA hmean
  obtain ⟨δ, hY, hδ⟩ := H' hCP hγP hLan hCF hγF r T K vK mbar c hc hvK hr hscale h31 hT hK hcX
    hp0 hmbar hstop 𝔓 h𝔓 j hj P hP0 hPle K' cκ cfl wt hδ1 hδ2 hK' hdvd hodd h3 h4 hM0 h226 hcκ
    hcfl h8 h4b he18 hpol hwt θ A hA hmean
  have hjK : j + 1 ≤ K := by
    rw [hj]
    exact (chamberFlowSide_data_of_stopDepth_lt hL13 hL (by linarith) hscale h31 hT hK).2.1
  have hpm : ∀ n s : ℕ, (L : ℝ) ^ n * depthMass L mbar (s + n) = depthMass L mbar s := by
    intro n
    induction n with
    | zero => intro s; simp
    | succ n ih =>
      intro s
      rw [pow_succ, ← add_assoc, mul_assoc, mul_comm (L : ℝ), depthMass_succ_mul (NeZero.pos L),
        ih]
  have hμe := hpm (j + 1) (K - (j + 1))
  rw [Nat.sub_add_cancel hjK] at hμe
  have hμ0 : 0 < (L : ℝ) ^ (j + 1) * depthMass L mbar K :=
    mul_pos (pow_pos (by exact_mod_cast NeZero.pos L) _) (depthMass_pos hL1 hmbar K)
  have hμ1 : (L : ℝ) ^ (j + 1) * depthMass L mbar K ≤ 1 :=
    hμe.trans_le (depthMass_le_one hL1 hmbar _)
  have hμK : 0 < depthMass L mbar K := depthMass_pos hL1 hmbar K
  obtain ⟨hcpos, hceq⟩ := det_chamberDiracC_one_div_det_seam_eq_ofReal
    (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)) (ρ := ρ)
    (μ := depthMass L mbar K) hρ.le hμK
    (Real.exp (-depthLogCharge L vK K)) (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))
  have hR := twistCoarseRatio_antiperiodic_pos_wilson (ZMod.torusCast
    (L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))))) hρ hL1 (Nat.succ_pos j)
    (fun ν ↦ ZMod.torusCast_single _ ν) hμ0 hμ1 θ
  have hBr := berezin_val_towerDensity_eq_mul_towerFineDensity_of_real L bE ρ
    (Real.exp (-depthLogCharge L vK K)) (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))
    (depthMass L mbar K) (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 r).1 hL1
    hρ.le hμK (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 r).2 j
    (L * (L ^ m * chamberFlowSide L m T K (j + 1)))
    (fun i ↦ depthLogCharge L vK (K - (j + 1 - 1 - i)) ^ p0)
    (((L : ℝ) ^ (j + 1)) ^ (1 / 2 : ℝ) • (A + fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m *
      chamberFlowSide L m T K (j + 1)))) (Fin 3) ↦ θ l.dir / (Real.exp (-depthLogCharge L vK (K - (j
      + 1))) * ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ))))
  have key : ∀ (a b : ℝ) (z : ℂ), a ≠ 0 → (a : ℂ) * (((a⁻¹ * b : ℝ) : ℂ) * z) = (b : ℂ) * z := by
    intro a b z ha
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel_left₀ ha]
  rw [hceq, hY, key _ _ _ hcpos.ne'] at hBr
  have hδ16 : ‖δ‖ ≤ 1 / 16 := hδ.trans (by linarith)
  have h1δ : (1 : ℂ) + δ ≠ 0 := by
    intro h
    have hδe : δ = -1 := by linear_combination h
    rw [hδe, norm_neg, norm_one] at hδ16
    norm_num at hδ16
  have hne := ne_of_eq_of_ne hBr (mul_ne_zero (Complex.ofReal_ne_zero.2 hR.ne') h1δ)
  exact ⟨⟨δ, hBr, hδ⟩,
    lt_of_le_of_ne (berezin_val_towerDensity_nonneg L bE ρ _ _ _ _ hL1 hρ.le hμK
      _ j _ _ _) (Ne.symm hne),
    exists_pos_setIntegral_det_towerFineOperator_eq L bE ρ _ _ _ _ hL1 hρ.le _ j
      _ _ _ hne⟩

/-- **`Y_*(A + c_θ) = R_θ (1 + vrem)`, `Y_*(A + c_θ) > 0`, and the second measure can be
normalised, at `ρ = 1/2`** (the value QED3.tex 31a47c5 l.949–950 fixes for the continuum
theorem): the instance `ρ = 1/2` of
`exists_constants_forall_berezin_val_towerDensity_pos_of_tunedFlowStop_wilson`, with its
premises and its weaker-than-print items. -/
theorem exists_constants_forall_berezin_val_towerDensity_pos_of_tunedFlowStop {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ M₀ : ℝ, ∃ cδ : ℝ, 0 < cδ ∧
    ∀ (L : ℕ) [NeZero L], Odd L →
    ∀ {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)),
    IsReflectionEigenbasis bE →
    61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 →
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
    ∀ p0 : ℝ, ∀ᶠ m in atTop, ∀ p : ℝ,
    ∃ ē : ℝ, 0 < ē ∧
      ∀ {CP γP : ℝ}, 0 ≤ CP → 0 < γP →
      (∀ (n N : ℕ) [NeZero n] [NeZero N], Odd n →
        ∀ (z' : Fin 3 → ZMod N) (ν : Fin 3) (y : Fin 3 → ZMod (n * N)) (μ : Fin 3),
          |(lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
              LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ) ⟨y, μ⟩| ≤
            CP * (n : ℝ)⁻¹ *
              Real.exp (-(γP * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖))) →
      ∀ {CF γF : ℝ}, 0 ≤ CF → 0 < γF →
      ∀ (r T K : ℕ) (vK mbar c : ℝ),
      (c + 2) * Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ^ ε ≤
        (1 - (L : ℝ) ^ (-ε / 2)) / 16 →
      15 ≤ vK → 2 ≤ r → (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) →
      (31 * L + 16 : ℝ) < vK ^ r → depthSizeIndex L m r T vK 0 ≤ 0 →
      stopDepth L m r T vK < K → 61 * (sizeConst * count₀) ≤ c → 1 ≤ p0 → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ≤ ē →
      ∀ 𝔓 : ∀ i : ℕ, Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K i)) →
          (LatticeLink (Fin 3 → ZMod (L ^ i * (L * (L ^ m * chamberFlowSide L m T K i))))
            (Fin 3) → ℂ) → ℂ,
      (∀ i X, 𝔓 i X 0 = 0) →
      ∀ j : ℕ, j + 1 = stopLevel L m r T K vK →
      ∀ P : ℝ, 0 ≤ P → P ≤ depthLogCharge L vK (K - (j + 1)) ^ p →
      ∀ (K' : ℕ) [NeZero K'] (cκ cfl : ℝ)
        (wt : ((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) ×
            (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℝ) [Fact (∀ g, 0 < wt g)],
      2 * Real.exp (-depthLogCharge L vK (K - (j + 1))) * terminalCalibConst CP γP CF γF *
          ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ) ^ 2 * P ≤ cδ →
      4 * terminalCalibConst CP γP CF γF * ((L * (L ^ m * chamberFlowSide L m T K
          (j + 1)) : ℕ) : ℝ) ^ 2 * P ≤ Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-ε) →
      (L ^ (j + 1) * L ^ m) * K' = L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))) →
      L ^ (j + 1) ∣ L ^ (j + 1) * L ^ m →
      Odd (L ^ (j + 1) * L ^ m / L ^ (j + 1)) →
      3 * (L ^ (j + 1) * L ^ m) + L ^ (j + 1) ≤ L ^ (j + 1) *
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))) →
      4 * L ^ (j + 1) < L ^ (j + 1) * L ^ m →
      M₀ * ((L ^ (j + 1) : ℕ) : ℝ) ≤ ((L ^ (j + 1) * L ^ m : ℕ) : ℝ) →
      226 * 𝒮 ^ 2 ≤ terminalCalibConst CP γP CF γF ^ 2 →
      0 ≤ cκ → 0 ≤ cfl →
      8 * terminalCalibConst CP γP CF γF ^ 2 * ((L * (L ^ m * chamberFlowSide L m T K
          (j + 1)) : ℕ) : ℝ) ^ 6 *
          ((blockPenaltyCoeff (L : ℝ) (j + 1))⁻¹ + ((L : ℝ) ^ (j + 1) * depthMass L mbar K)⁻¹) ≤
        Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-ε / 2) →
      4 * (2 * terminalCalibConst CP γP CF γF + cκ + 5 * cfl + 6) *
          ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ) ^ 3 ≤
        Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-ε) →
      Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 4 - 9 * ε) ≤ 1 / 8 →
      (∀ y, ∑ Z ∈ connectedPolymers (L * chamberFlowSide L m T K (j + 1)) with y ∈ Z,
        Real.exp (-κd * size (L * chamberFlowSide L m T K (j + 1)) Z) ≤ cκ) →
      (∀ g, wt g = (terminalCalibConst CP γP CF γF)⁻¹ *
        Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-(1 / 4) + ε)) →
      ∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))) P, dirMean A = 0 →
      (∃ δ : ℂ, berezin (Pi.basisFun ℂ (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j +
        1)))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) (WeightedEven.val _ 1 (towerDensity L bE (1 / 2)
        (Real.exp (-depthLogCharge L vK K)) (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))
        (depthMass L mbar K) (((chamberTunedFlowPair L m T K vK ε α κd (1 / 2) bE mbar p0 r).2 : ℝ)
        : ℂ) (chamberTunedFlowPair L m T K vK ε α κd (1 / 2) bE mbar p0 r).1 j (L * (L ^ m *
        chamberFlowSide L m T K (j + 1))) (fun i ↦ depthLogCharge L vK (K - (j + 1 - 1 - i)) ^ p0)
        (((L : ℝ) ^ (j + 1)) ^ (1 / 2 : ℝ) • (A + fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m *
        chamberFlowSide L m T K (j + 1)))) (Fin 3) ↦ θ l.dir / (Real.exp (-depthLogCharge L vK (K -
        (j + 1))) * ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ)))))) =
        ((((twistCoarseOperatorC (ZMod.torusCast (L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T
        K (j + 1))))) chamberGamma ![6, 6 * √2, 6 * √2, 6] (1 / 2) ((L ^ (j + 1) : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L (j + 1)) ((L : ℝ) ^ (j + 1) * depthMass L mbar K) (fun ν ↦ ((θ ν +
        Real.pi : ℝ) : ℂ))).det.re / (twistCoarseOperatorC (ZMod.torusCast (L ^ (j + 1) * (L * (L ^
        m * chamberFlowSide L m T K (j + 1))))) chamberGamma ![6, 6 * √2, 6 * √2, 6] (1 / 2) ((L ^
        (j + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (j + 1)) ((L : ℝ) ^ (j + 1) * depthMass L mbar K)
        (fun _ ↦ ((Real.pi : ℝ) : ℂ))).det.re) : ℝ) : ℂ) * (1 + δ) ∧ ‖δ‖ ≤ 1 / 2 * Real.exp
        (-depthLogCharge L vK (K - (j + 1))) ^ (1 / 4 - 9 * ε)) ∧
      0 < berezin (Pi.basisFun ℂ (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) ×
        (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) (WeightedEven.val _ 1 (towerDensity L bE (1 / 2) (Real.exp
        (-depthLogCharge L vK K)) (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) (depthMass L
        mbar K) (((chamberTunedFlowPair L m T K vK ε α κd (1 / 2) bE mbar p0 r).2 : ℝ) : ℂ)
        (chamberTunedFlowPair L m T K vK ε α κd (1 / 2) bE mbar p0 r).1 j (L * (L ^ m *
        chamberFlowSide L m T K (j + 1))) (fun i ↦ depthLogCharge L vK (K - (j + 1 - 1 - i)) ^ p0)
        (((L : ℝ) ^ (j + 1)) ^ (1 / 2 : ℝ) • (A + fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m *
        chamberFlowSide L m T K (j + 1)))) (Fin 3) ↦ θ l.dir / (Real.exp (-depthLogCharge L vK (K -
        (j + 1))) * ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ)))))) ∧
      ∃ Z : ℝ, 0 < Z ∧ ∫ z in towerBox (Fin 3) L (κ := κb) (j + 1) (L * (L ^ m * chamberFlowSide L m
        T K (j + 1))) (fun i ↦ depthLogCharge L vK (K - (j + 1 - 1 - i)) ^ p0), (∑ i,
        bondDifferenceC (n := 2) (ZMod.torusCast (towerSize L (L * (L ^ m * chamberFlowSide L m T K
        (j + 1))) (j + 1))) chamberGamma ![6, 6 * √2, 6 * √2, 6] (1 / 2) (towerSeamLinkField L (j +
        1) (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (Real.exp (-depthLogCharge L vK K)) (fun
        _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) (((L : ℝ) ^ (j + 1)) ^ (1 / 2 : ℝ) • (A +
        fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) (Fin 3) ↦
        θ l.dir / (Real.exp (-depthLogCharge L vK (K - (j + 1))) * ((L * (L ^ m * chamberFlowSide L
        m T K (j + 1)) : ℕ) : ℝ)))) (fun i l ↦ towerFluctOfBasis (Fin 3) L bE (j + 1) (L * (L ^ m *
        chamberFlowSide L m T K (j + 1))) z ⟨i, l⟩)) i + (((depthMass L mbar K) +
        (chamberTunedFlowPair L m T K vK ε α κd (1 / 2) bE mbar p0 r).1 : ℝ) : ℂ) • 1).det
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1) = (Z : ℂ) :=
  exists_constants_forall_berezin_val_towerDensity_pos_of_tunedFlowStop_wilson (ρ := 1 / 2)
    (by norm_num) (by norm_num) hα0 hα1

end AbelianGauge

/-- info:
'AbelianGauge.exists_constants_forall_berezin_val_towerDensity_pos_of_tunedFlowStop'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_constants_forall_berezin_val_towerDensity_pos_of_tunedFlowStop

/-- info:
'AbelianGauge.exists_constants_forall_berezin_val_towerDensity_pos_of_tunedFlowStop_wilson'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.exists_constants_forall_berezin_val_towerDensity_pos_of_tunedFlowStop_wilson
