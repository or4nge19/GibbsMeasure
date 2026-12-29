/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelZeroStepEvaluation
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelZeroStepBridge
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelZeroStepIntegration
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepInverseBridge
public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroFiniteBounds
public import GibbsMeasure.Model.ChamberDirac.LevelZeroCovarianceUnit

/-!
# The covariance premise of the step at level zero at the step data

QED3.tex 31a47c5 eq:local-level-zero-families (l.7764–7767, "at `s = 1` these are the exact
operators") at the data of the step at level zero (thm:rgnl-current-step, l.12730–12741): the
premise `hΓ₀ : Γ_0(1) = F⁻¹` of `map_fortyEight_secondEvaluation_sum_levelZeroFiniteActivity_eq`
at the link field `e^{i e (𝒜 + 𝒞)}` and the phases of `P_L`, for the connection pairs of
`R̃_0^- × 𝔛_0` (prop:rgnl-finite-locality l.11580–11590), with `F` the operator of the block
integration, `F_0 = D_0(B) + μ + b_L 𝒜♯ 𝒜` (`K_0 = F_0`, l.10265–10271).

**Weaker than the print, said first.** The constants `G₀, C_V, C_C` are lane C9's existential
constants of `exists_levelZeroCovariance_one_eq_inv_and_isUnit_of_gauge`; the domain hypotheses
are those of lane C9's frame (the cube side `M` with `L ∣ M`, `M/L` odd, `4L < M`,
`3M + L ≤ L M`, `3M/2 + 3L + 2 ≤ L M`, `2⁵ C_C G₀ ≤ M`, the thresholds `θ₀`, `θ₁` and the two
charge conditions); the charge is `e > 0` (the print's `|q| = e` with `q = e`).

* `AbelianGauge.exists_levelZeroCovariance_one_eq_inv_splitGaugeDomain`: `Γ_0(1, 𝒜 + 𝒞) =
  F_0(𝒜 + 𝒞)⁻¹` on `R̃_0^- × 𝔛_0`, `F_0` FBM1's level-zero operator (`levelZeroDiracAt`), the
  equation half of lane C9's unit theorem through the reference of the pair.
* `AbelianGauge.levelZeroDiracAt_expPhaseC_eq_terminalFineMaps`: THE SEPARATE STEP: FBM1's `F_0`
  at the step's link field and phases IS the block integration's
  `terminalFineMaps (D_0(B) + μ) 𝒜 𝒜♯ b_L` (the `L`-blocks `⌊x/L⌋` of `(ℤ/L N)³`, the one-step
  block phases `χ_B`).
* `AbelianGauge.exists_levelZeroCovariance_one_eq_inv_terminalFineMaps_splitGaugeDomain`: `hΓ₀`
  at the step data, the two together.
* `AbelianGauge.exists_map_fortyEight_secondEvaluation_sum_levelZeroFiniteActivity_eq_gauge`:
  `h𝒴₀` with `hΓ₀` discharged, a REDUCTION on `h𝒴` only, added alongside
  `map_fortyEight_secondEvaluation_sum_levelZeroFiniteActivity_eq`.

## References

* QED3.tex 31a47c5: l.7757–7771, l.10252–10285, l.11580–11597, l.12730–12741, l.12753–12809.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix ExteriorAlgebra LatticeGauge CubicalCell AffineSignedPerm

namespace AbelianGauge

open Extraction Polymer SimpleGraph EuclideanSpace Metric LatticeGauge.Abelian Parametrix

/-- **`Γ_0(1, 𝒜 + 𝒞) = F_0(𝒜 + 𝒞)⁻¹` on `R̃_0^- × 𝔛_0`** (QED3.tex 31a47c5
eq:local-level-zero-families l.7764–7767 at `k = 0`, at the connection pairs of
prop:rgnl-finite-locality, l.11580–11590): with the constants `G₀, C_V, C_C` of
`exists_levelZeroCovariance_one_eq_inv_and_isUnit_of_gauge` at the chamber data, on the torus
`(ℤ/L M K')³` (written `L^0 L M K'`) with the `L`-blocks, FBM1's phases at depth one and cubes of
side `M` (`L ∣ M`, `M/L` odd, `4L < M`, `3M + L ≤ L M`, `3M/2 + 3L + 2 ≤ L M`, `2⁵ C_C G₀ ≤ M`),
at every pair `ζ = (𝒜, 𝒞) ∈ R̃_0^- × 𝔛_0` with `r₁ > 1`, `θ₀ ≥ e^{-3/4+ε}`,
`θ₁ ≥ e^{-3/4+ε} + e^{-1+2ε} + e^{-3/4+4ε}/4`, `2 e (3 L θ₁) ≤ 1` and
`C_V e 3L(θ₀ + 2θ₁) G₀ ≤ 1/2`, the covariance `Γ_0(1, 𝒜 + 𝒞)` is the inverse of FBM1's level-zero
operator `F_0(𝒜 + 𝒞) = D_z + b_L Π_L` (the equation half of lane C9's unit theorem; the reference of
`ζ`, `exists_levelZeroReference_of_mem_splitGaugeDomain`, gives FBM1's data near local pure
gauges; the same reduction as lane C9's `exists_isUnit_levelZeroCovariance_one_splitGaugeDomain`).
-/
theorem exists_levelZeroCovariance_one_eq_inv_splitGaugeDomain (w : Fin 4 → ℝ) (ρ : ℝ)
    (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i) (L : ℕ) [NeZero L] (hL : Odd L) {bL : ℝ} (hbL : 0 < bL) :
    ∃ G₀, 0 ≤ G₀ ∧ ∃ CV, 0 ≤ CV ∧ ∃ CC, 0 ≤ CC ∧
      ∀ (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ), Γ.IsHermitian → Γ * Γ = 1 →
        (∀ μ, Γ * chamberGamma μ * Γ = -chamberGamma μ) →
      ∀ (M K' : ℕ) [NeZero M] [NeZero K'] (m : ℝ), 0 ≤ m → L ∣ M → Odd (M / L) → 4 * L < M →
      3 * M + L ≤ L * M → 3 * (M : ℝ) / 2 + 3 * L + 2 ≤ L * M → (2 : ℝ) ^ 5 * CC * G₀ ≤ M →
      ∀ (e ε θ θ₀ θ₁ : ℝ), 0 < e → 1 < contourRadius₁ e ε → e ^ (-3 / 4 + ε) ≤ θ₀ →
      e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4 ≤ θ₁ →
      2 * e * (3 * L * θ₁) ≤ 1 → CV * (e * (3 * L * (θ₀ + 2 * θ₁))) * G₀ ≤ 1 / 2 →
      ∀ ζ : (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ),
      ζ ∈ splitGaugeDomain (L ^ 0) (L * (M * K')) M ((L : ℝ) * M) θ
          ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2)
          ((1 - e ^ ε) * connectionThreshold e ε 3) (connectionThreshold e ε 1)
          (connectionThreshold e ε 2) (connectionThreshold e ε 3) ×ˢ
          differenceDomain (L ^ 0) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) →
      levelZeroCovariance chamberGamma w ρ (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
          (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L
          (m + ρ / 2 * ∑ i, w i) Γ bL (L ^ 0 * M)
          (expLinkC e fun c ↦ (ζ.1 + ζ.2) (LatticeLink.equivCubicalCell.symm c))
          (expPhaseC e (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1
            ZMod.torusLift) fun c ↦ (ζ.1 + ζ.2) (LatticeLink.equivCubicalCell.symm c))
          (cubeNeighbours (ι := Fin 3) (N := L * K')) 1 =
        (levelZeroDiracAt (ZMod.torusCast (L ^ 0 * (L * (M * K')))) chamberGamma w ρ
          (m + ρ / 2 * ∑ i, w i)
          (expLinkC e fun c ↦ (ζ.1 + ζ.2) (LatticeLink.equivCubicalCell.symm c)) Γ
          (blockMeanUnits
            (fun v ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) v.1))
            (expPhaseC e (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1
              ZMod.torusLift) fun c ↦ (ζ.1 + ζ.2) (LatticeLink.equivCubicalCell.symm c)))
          bL 0)⁻¹ := by
  obtain ⟨G₀, hG₀, CV, hCV, CC, hCC, HU⟩ :=
    exists_levelZeroCovariance_one_eq_inv_and_isUnit_of_gauge (s := Fin 2 ⊕ Fin 2) chamberGamma w
      ρ (by norm_num) isHermitian_chamberGamma chamberGamma_mul_add_chamberGamma_mul hρ hw0 L hL
      hbL
  refine ⟨G₀, hG₀, CV, hCV, CC, hCC, fun Γ hΓ hΓΓ hanti M K' _ _ m hm hdvd hodd h4L h3ML hRM hM2
    e ε θ θ₀ θ₁ he hr₁ hθ₀n hθ₁n hqθ hsmall ζ hζ ↦ ?_⟩
  have hM' : L ^ 0 * M = M := by rw [pow_zero, one_mul]
  have hNK : L ^ 0 * M * (L * K') = L ^ 0 * (L * (M * K')) := by ring
  have hR0 : 3 * ((L ^ 0 * M : ℕ) : ℝ) / 2 + 3 * L + 2 ≤ L * M := by rw [hM']; exact hRM
  obtain ⟨A₀, ν, hA₀, hB⟩ := exists_levelZeroReference_of_mem_splitGaugeDomain (L := L)
    (N' := M * K') (sc := L ^ 0 * M) (K := L * K') (M := M) he hr₁ (NeZero.pos M) hNK hR0 hθ₀n
    hθ₁n hζ
  have hβ : IsTorusBlocks L fun x : Fin 3 → ZMod (L ^ 0 * (L * (M * K'))) ↦
      torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x) := by
    have h := isTorusBlocks_torusCoarse_torusCoarse (ι := Fin 3) (L ^ 0) L (M * K')
    rwa [show L * L ^ 0 = L by rw [pow_zero, mul_one]] at h
  have hb : ∀ x : Fin 3 → ZMod (L ^ 0 * (L * (M * K'))), blockIndex L (ZMod.torusLift x) =
      ZMod.torusLift (torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) := fun x ↦ by
    have h := blockIndex_pow_succ_torusLift (L := L) (N' := M * K') 0 x
    rwa [zero_add, pow_one] at h
  have hc : ∀ z : Fin 3 → ℤ, torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K'))
      (ZMod.torusCast (L ^ 0 * (L * (M * K'))) z)) = ZMod.torusCast (M * K') (blockIndex L z) :=
    fun z ↦ by
      have h := torusCoarse_torusCoarse_torusCast (L := L) (N' := M * K') 0 z
      rwa [zero_add, pow_one] at h
  have hp : ∀ μ : Fin 3,
      ZMod.torusCast (L ^ 0 * (L * (M * K'))) (Pi.single μ 1 : Fin 3 → ℤ) = Pi.single μ 1 :=
    fun μ ↦ ZMod.torusCast_single _ μ
  have h3 : ((2 : ℕ) : ℝ) + 1 = 3 := by norm_num
  have hN3 : 3 * (L ^ 0 * M) + L ≤ L ^ 0 * (L * (M * K')) := by
    rw [hM', pow_zero, one_mul]
    exact h3ML.trans (Nat.mul_le_mul_left L (Nat.le_mul_of_pos_right M (NeZero.pos K')))
  exact (HU Γ hΓ hΓΓ hanti (L ^ 0 * (L * (M * K'))) (ZMod.torusCast _) hp _ hβ m hm
    (L ^ 0 * M) (L * K') hNK (by rw [hM']; exact hdvd) (by rw [hM']; exact hodd) hN3
    (by rw [hM']; exact h4L) (by rw [hM']; exact hM2) e ZMod.torusLift
    (ZMod.torusCast_torusLift _) (fun x x' hxx ↦ by rw [hb, hb]; exact congrArg ZMod.torusLift hxx)
    (fun z x hzx ↦ by rw [hc, hzx, hb, ZMod.torusCast_torusLift]) A₀ ν θ₀ θ₁
    ((Real.rpow_pos_of_pos he _).le.trans hθ₀n) hA₀ (by rw [h3, abs_of_pos he]; exact hqθ)
    (by rw [h3, abs_of_pos he]; exact hsmall) (Fin 3 → ZMod (L * K')) cubeNeighbours _ hB).1

/-- **THE F OF THE COVARIANCE PREMISE IS THE BLOCK INTEGRATION'S F** (QED3.tex 31a47c5
l.10265–10271, `K_0 = F_0 = D_B + μ + b_L 𝒜♯ 𝒜`; l.10252–10258, `𝒜_0 = Q(B) J*` with the phases
`χ_B = e^{i q τB(z', z)}`; l.7640–7643 and l.7764–7767 for FBM1's `F_0`): on the level-zero torus
`(ℤ/L^0 (L N))³`, FBM1's level-zero operator at the link field `e^{i q B}`, the block mean of the
`L`-blocks `torusCoarse L N ∘ torusCoarse (L^0) (L N)` with FBM1's phases at depth one
`e^{i q τ₁ B}` and the penalty `b_L` is the terminal fine operator
`terminalFineMaps (D_0(B) + μ) 𝒜 𝒜♯ b_L` of the block integration (the chamber blocks
`x ↦ ⌊x / L⌋` of `(ℤ/L N)³` and the one-step block phases `χ_B` of level zero). No premise: the
phases at depth one are the one-step phases (`chamberSitePhase_zero_add_one_siteCast`), the blocks
are the same (`⌊x / L^0⌋ = x`), and the operator is the blocked operator at unit mesh
(`levelZeroDiracAt_blockMeanUnits_eq_blockedOperatorC`). -/
theorem levelZeroDiracAt_expPhaseC_eq_terminalFineMaps (L N : ℕ) [NeZero L] [NeZero N]
    (h₀ : L ^ 0 * (L * N) = L * N) (ρ μ bL q : ℝ)
    (B : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N))) (Fin 3) → ℂ)
    (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) :
    levelZeroDiracAt (ZMod.torusCast (L ^ 0 * (L * N))) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        (μ + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
        (expLinkC q fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) Γ
        (blockMeanUnits
          (fun v : ChamberSite (L ^ 0 * (L * N)) ↦
            torusCoarse L N (torusCoarse (L ^ 0) (L * N) v.1))
          (expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * N))) L 1 ZMod.torusLift)
            fun c ↦ B (LatticeLink.equivCubicalCell.symm c))) bL 0 =
      ChamberDirac.terminalFineMaps
        (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * N))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q B) i + (μ : ℂ) • 1)
        (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite (L ^ 0 * (L * N)) ↦ torusBlockIndex L N (siteCast h₀ v.1))
          fun v ↦ chamberBlockPhase L 0 N q B (siteCast h₀ v.1))
        (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite (L ^ 0 * (L * N)) ↦ torusBlockIndex L N (siteCast h₀ v.1))
          fun v ↦ chamberBlockPhase L 0 N q B (siteCast h₀ v.1)) bL := by
  have hv : ∀ (x : Fin 3 → ZMod (L ^ 0 * (L * N))) (μ' : Fin 3),
      (siteCast h₀ x μ').val = (x μ').val := fun x μ' ↦ by
    have : ∀ {M' : ℕ} (e : L ^ 0 * (L * N) = M'), (siteCast e x μ').val = (x μ').val :=
      fun e ↦ by subst e; rw [siteCast_rfl]
    exact this h₀
  have hβ : (fun v : ChamberSite (L ^ 0 * (L * N)) ↦
      torusCoarse L N (torusCoarse (L ^ 0) (L * N) v.1)) =
      fun v ↦ torusBlockIndex L N (siteCast h₀ v.1) := by
    funext v
    change torusBlockIndex L N (torusBlockIndex (L ^ 0) (L * N) v.1) = _
    congr 1
    funext μ'
    apply ZMod.val_injective
    rw [val_torusBlockIndex, hv]
    exact (congrArg (fun a ↦ (v.1 μ').val / a) (pow_zero L)).trans (Nat.div_one _)
  have hψ : expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * N))) L 1 ZMod.torusLift)
      (fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) =
      fun v ↦ chamberBlockPhase L 0 N q B (siteCast h₀ v.1) := by
    rw [expPhaseC_nestedPhaseMap_eq_chamberSitePhase]
    funext v
    exact chamberSitePhase_zero_add_one_siteCast L N rfl h₀ q B v.1
  rw [hβ, hψ, add_comm μ, ← linkPhaseC_eq_expLinkC]
  refine (levelZeroDiracAt_blockMeanUnits_eq_blockedOperatorC (L ^ 0 * (L * N))
    (fun x ↦ torusBlockIndex L N (siteCast h₀ x)) (fun x ↦ chamberBlockPhase L 0 N q B
      (siteCast h₀ x)) ρ μ bL (linkPhaseC q B) Γ).trans ?_
  rw [blockedOperatorC]
  simp only [Complex.ofReal_one, inv_one, one_smul]

/-- **`hΓ₀` at the step data at level zero** (QED3.tex 31a47c5 eq:local-level-zero-families
l.7764–7767 at `k = 0`; `K_0 = F_0`, l.10265–10271): with lane C9's constants and frame of
`exists_levelZeroCovariance_one_eq_inv_splitGaugeDomain` at the printed weights, at every pair
`ζ = (𝒜, 𝒞) ∈ R̃_0^- × 𝔛_0`, `Γ_0(1, 𝒜 + 𝒞) = F⁻¹` with `F` the block integration's operator
`terminalFineMaps (D_0(B) + m) 𝒜 𝒜♯ b_L` at `B = 𝒜 + 𝒞` (the chamber blocks of `(ℤ/L M K')³`,
the one-step block phases): the premise `hΓ₀` of
`map_fortyEight_secondEvaluation_sum_levelZeroFiniteActivity_eq` at that `F` (with
`levelZeroDiracAt_expPhaseC_eq_terminalFineMaps`). Weaker than the print: lane C9's existential
constants and frame (said in the module header). -/
theorem exists_levelZeroCovariance_one_eq_inv_terminalFineMaps_splitGaugeDomain (ρ : ℝ)
    (hρ : 0 < ρ) (L : ℕ) [NeZero L] (hL : Odd L) {bL : ℝ} (hbL : 0 < bL) :
    ∃ G₀, 0 ≤ G₀ ∧ ∃ CV, 0 ≤ CV ∧ ∃ CC, 0 ≤ CC ∧
      ∀ (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ), Γ.IsHermitian → Γ * Γ = 1 →
        (∀ μ, Γ * chamberGamma μ * Γ = -chamberGamma μ) →
      ∀ (M K' : ℕ) [NeZero M] [NeZero K'] (h₀ : L ^ 0 * (L * (M * K')) = L * (M * K')) (m : ℝ),
      0 ≤ m → L ∣ M → Odd (M / L) → 4 * L < M →
      3 * M + L ≤ L * M → 3 * (M : ℝ) / 2 + 3 * L + 2 ≤ L * M → (2 : ℝ) ^ 5 * CC * G₀ ≤ M →
      ∀ (e ε θ θ₀ θ₁ : ℝ), 0 < e → 1 < contourRadius₁ e ε → e ^ (-3 / 4 + ε) ≤ θ₀ →
      e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4 ≤ θ₁ →
      2 * e * (3 * L * θ₁) ≤ 1 → CV * (e * (3 * L * (θ₀ + 2 * θ₁))) * G₀ ≤ 1 / 2 →
      ∀ ζ : (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ),
      ζ ∈ splitGaugeDomain (L ^ 0) (L * (M * K')) M ((L : ℝ) * M) θ
          ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2)
          ((1 - e ^ ε) * connectionThreshold e ε 3) (connectionThreshold e ε 1)
          (connectionThreshold e ε 2) (connectionThreshold e ε 3) ×ˢ
          differenceDomain (L ^ 0) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) →
      levelZeroCovariance chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
          (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L
          (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) Γ bL (L ^ 0 * M)
          (expLinkC e fun c ↦ (ζ.1 + ζ.2) (LatticeLink.equivCubicalCell.symm c))
          (expPhaseC e (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1
            ZMod.torusLift) fun c ↦ (ζ.1 + ζ.2) (LatticeLink.equivCubicalCell.symm c))
          (cubeNeighbours (ι := Fin 3) (N := L * K')) 1 =
        (ChamberDirac.terminalFineMaps
          (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * (M * K')))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC e (ζ.1 + ζ.2)) i + (m : ℂ) • 1)
          (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
            (fun v : ChamberSite (L ^ 0 * (L * (M * K'))) ↦
              torusBlockIndex L (M * K') (siteCast h₀ v.1))
            fun v ↦ chamberBlockPhase L 0 (M * K') e (ζ.1 + ζ.2) (siteCast h₀ v.1))
          (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
            (fun v : ChamberSite (L ^ 0 * (L * (M * K'))) ↦
              torusBlockIndex L (M * K') (siteCast h₀ v.1))
            fun v ↦ chamberBlockPhase L 0 (M * K') e (ζ.1 + ζ.2) (siteCast h₀ v.1)) bL)⁻¹ := by
  obtain ⟨G₀, hG₀, CV, hCV, CC, hCC, H⟩ := exists_levelZeroCovariance_one_eq_inv_splitGaugeDomain
    ![6, 6 * √2, 6 * √2, 6] ρ hρ standardWeights_pos L hL hbL
  refine ⟨G₀, hG₀, CV, hCV, CC, hCC, fun Γ hΓ hΓΓ hanti M K' _ _ h₀ m hm hdvd hodd h4L h3ML hRM
    hM2 e ε θ θ₀ θ₁ he hr₁ hθ₀n hθ₁n hqθ hsmall ζ hζ ↦ ?_⟩
  rw [H Γ hΓ hΓΓ hanti M K' m hm hdvd hodd h4L h3ML hRM hM2 e ε θ θ₀ θ₁ he hr₁ hθ₀n hθ₁n hqθ
    hsmall ζ hζ, levelZeroDiracAt_expPhaseC_eq_terminalFineMaps L (M * K') h₀ ρ m bL e]

/-- **`h𝒴₀` with `hΓ₀` discharged, a REDUCTION on `h𝒴` only** (QED3.tex 31a47c5 l.12807–12809 at
`k = 0`, "Consequently `ev ∑_Y F(Y) = V_k^x`", with the shift identity l.12753–12756,
l.12795–12797, eq:rgnl-two-localization-sums l.11593–11597 and the contours l.12780–12787,
l.12802–12806; added alongside `map_fortyEight_secondEvaluation_sum_levelZeroFiniteActivity_eq`).
WEAKER THAN THE PRINT, said first: a REDUCTION on the PREMISE `h𝒴`, named first (the component
restriction of the first localization, prop:rgnl-finite-locality l.11593; open at level zero);
lane C9's existential constants and frame (module header). The covariance premise `hΓ₀` is
discharged at the step data
(`exists_levelZeroCovariance_one_eq_inv_terminalFineMaps_splitGaugeDomain`): `F` is the block
integration's `terminalFineMaps (D_0(B) + m) 𝒜 𝒜♯ b_L` at `B = 𝒜 + 𝒞`, the blocks and the phases
of level zero (the `L`-blocks, FBM1's phases at depth one `τ₁`, the cube side `M`, `s_c = M`,
`K = L K'`, the charge `e`). For every pair `ζ ∈ R̃_0^- × 𝔛_0`, every photon field
`Z(s')`, mass `m'`, insertions `Φ₀`, `φ`: with `ev = R_48 ∘ secondEvaluation Φ₀ (inr ∘ φ) 0 0
(evalMatrix 1 δ_B) (evalMatrix 1 δ_{-B})` (`R_48 : W ↦ 48 W`, `W̄ ↦ W̄`) and
`σ = inl ∘ pairMap ((48⁻¹ F)⁻ᵀ) 1 + inr ∘ φ`,
`ev ∑_{Y ∈ 𝒫} F_0(Y) = σ_* G(48⁻¹ (D_{B+Z(1)} - D_B)) + (σ_* G_{m'} - (inr ∘ φ)_* G_{m'})`.
No norm statement. -/
theorem exists_map_fortyEight_secondEvaluation_sum_levelZeroFiniteActivity_eq_gauge
    (ρ : ℝ) (hρ : 0 < ρ) (L : ℕ) [NeZero L] (hL : Odd L) {bL : ℝ} (hbL : 0 < bL) :
    ∃ G₀, 0 ≤ G₀ ∧ ∃ CV, 0 ≤ CV ∧ ∃ CC, 0 ≤ CC ∧
      ∀ (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ), Γ.IsHermitian → Γ * Γ = 1 →
        (∀ μ, Γ * chamberGamma μ * Γ = -chamberGamma μ) →
      ∀ (M K' : ℕ) [NeZero M] [NeZero K'] (h₀ : L ^ 0 * (L * (M * K')) = L * (M * K')) (m : ℝ),
      0 ≤ m → L ∣ M → Odd (M / L) → 4 * L < M →
      3 * M + L ≤ L * M → 3 * (M : ℝ) / 2 + 3 * L + 2 ≤ L * M → (2 : ℝ) ^ 5 * CC * G₀ ≤ M →
      ∀ (e ε θ θ₀ θ₁ : ℝ), 0 < e → 1 < contourRadius₁ e ε → e ^ (-3 / 4 + ε) ≤ θ₀ →
      e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4 ≤ θ₁ →
      2 * e * (3 * L * θ₁) ≤ 1 → CV * (e * (3 * L * (θ₀ + 2 * θ₁))) * G₀ ≤ 1 / 2 →
      ∀ ζ : (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ),
      ζ ∈ splitGaugeDomain (L ^ 0) (L * (M * K')) M ((L : ℝ) * M) θ
          ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2)
          ((1 - e ^ ε) * connectionThreshold e ε 3) (connectionThreshold e ε 1)
          (connectionThreshold e ε 2) (connectionThreshold e ε 3) ×ˢ
          differenceDomain (L ^ 0) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) →
      ∀ [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
        [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
        (α : ℝ) (m' : ℂ)
        (Zf : ((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K') → ℂ) →
          LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)
        {𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))},
      (∀ i, ∀ X ∈ 𝒳, ∀ P ⊆ univ \ ({c | Polymer.weakeningCells L c ⊆ X} : Finset _),
        X ∪ P.biUnion (Polymer.weakeningCells L) ∉ 𝒳 →
          Localization.interpolate ({c | Polymer.weakeningCells L c ⊆ X} : Finset _) P
            (levelZeroFirstFamily (sc := L ^ 0 * M) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (ZMod.torusCast (L ^ 0 * (L * (M * K')))) e Zf i X) = 0) →
      (∀ X, X ∈ 𝒳 ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
        (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
      ∀ {E : Type*} [AddCommGroup E] [Module ℂ E]
        (Φ₀ : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
          ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) × E)
        (φ : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ] E),
      ExteriorAlgebra.map ((pairMap
          ((48 : ℂ) • (1 : Matrix (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) _ ℂ))
          1).prodMap LinearMap.id)
        (secondEvaluation Φ₀ (LinearMap.inr ℂ _ E ∘ₗ φ) 0 0
          (evalMatrix
            (1 : Matrix (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) _ ℂ)
            (Matrix.holderQuotient (s := Fin 2 ⊕ Fin 2)
              (fun y : HolderPair (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) ↦ y.1.1)
              (fun y ↦ y.1.2) (fun y ↦ (max (ZMod.torusSupDist y.1.1.1 y.1.2.1 : ℝ) 1) ^ α)
              (fun y ↦ pairTransport e (ζ.1 + ζ.2) y.1.1.1 y.1.2.1)))
          (evalMatrix
            (1 : Matrix (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) _ ℂ)
            (Matrix.holderQuotient (s := Fin 2 ⊕ Fin 2)
              (fun y : HolderPair (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) ↦ y.1.1)
              (fun y ↦ y.1.2) (fun y ↦ (max (ZMod.torusSupDist y.1.1.1 y.1.2.1 : ℝ) 1) ^ α)
              (fun y ↦ pairTransport e (-(ζ.1 + ζ.2)) y.1.1.1 y.1.2.1)))
          (∑ Y ∈ 𝒳, levelZeroFiniteActivity (sc := L ^ 0 * M) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
            (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
            (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) e α L
            m' Zf 𝒳 ζ Y)) =
        ExteriorAlgebra.map (LinearMap.inl ℂ _ E ∘ₗ pairMap ((48 : ℂ)⁻¹ •
              ChamberDirac.terminalFineMaps
                (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
                  chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC e (ζ.1 + ζ.2)) i +
                    (m : ℂ) • 1)
                (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
                  (fun v : ChamberSite (L ^ 0 * (L * (M * K'))) ↦
                    torusBlockIndex L (M * K') (siteCast h₀ v.1))
                  fun v ↦ chamberBlockPhase L 0 (M * K') e (ζ.1 + ζ.2) (siteCast h₀ v.1))
                (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
                  (fun v : ChamberSite (L ^ 0 * (L * (M * K'))) ↦
                    torusBlockIndex L (M * K') (siteCast h₀ v.1))
                  fun v ↦ chamberBlockPhase L 0 (M * K') e (ζ.1 + ζ.2) (siteCast h₀ v.1))
                bL)⁻¹ᵀ 1 + LinearMap.inr ℂ _ E ∘ₗ φ)
          (gaussianForm ((48 : ℂ)⁻¹ •
            (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * (M * K')))) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC e (ζ.1 + ζ.2 + Zf 1)) i -
            ∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * (M * K')))) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC e (ζ.1 + ζ.2)) i))) +
          (ExteriorAlgebra.map (LinearMap.inl ℂ _ E ∘ₗ pairMap ((48 : ℂ)⁻¹ •
                ChamberDirac.terminalFineMaps
                  (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
                    chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC e (ζ.1 + ζ.2)) i +
                      (m : ℂ) • 1)
                  (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
                    (fun v : ChamberSite (L ^ 0 * (L * (M * K'))) ↦
                      torusBlockIndex L (M * K') (siteCast h₀ v.1))
                    fun v ↦ chamberBlockPhase L 0 (M * K') e (ζ.1 + ζ.2) (siteCast h₀ v.1))
                  (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
                    (fun v : ChamberSite (L ^ 0 * (L * (M * K'))) ↦
                      torusBlockIndex L (M * K') (siteCast h₀ v.1))
                    fun v ↦ chamberBlockPhase L 0 (M * K') e (ζ.1 + ζ.2) (siteCast h₀ v.1))
                  bL)⁻¹ᵀ 1 + LinearMap.inr ℂ _ E ∘ₗ φ)
              (gaussianForm (((48 : ℂ)⁻¹ * m') • 1)) -
            ExteriorAlgebra.map (LinearMap.inr ℂ _ E ∘ₗ φ)
              (gaussianForm (((48 : ℂ)⁻¹ * m') • 1))) := by
  obtain ⟨G₀, hG₀, CV, hCV, CC, hCC, H⟩ :=
    exists_levelZeroCovariance_one_eq_inv_terminalFineMaps_splitGaugeDomain ρ hρ L hL hbL
  refine ⟨G₀, hG₀, CV, hCV, CC, hCC, fun Γ hΓ hΓΓ hanti M K' _ _ h₀ m hm hdvd hodd h4L h3ML hRM
    hM2 e ε θ θ₀ θ₁ he hr₁ hθ₀n hθ₁n hqθ hsmall ζ hζ _ _ α m' Zf 𝒳 h𝒴 h𝒳 E _ _ Φ₀ φ ↦ ?_⟩
  have hβ : IsTorusBlocks L fun x : Fin 3 → ZMod (L ^ 0 * (L * (M * K'))) ↦
      torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x) := by
    have h := isTorusBlocks_torusCoarse_torusCoarse (ι := Fin 3) (L ^ 0) L (M * K')
    rwa [show L * L ^ 0 = L by rw [pow_zero, mul_one]] at h
  have hM1 : 1 ≤ M := NeZero.one_le
  have hK1 : 1 ≤ K' := NeZero.one_le
  have hT : 3 ≤ L ^ 0 * (L * (M * K')) := by
    rw [pow_zero, one_mul]
    have h1 : L * M ≤ L * (M * K') := Nat.mul_le_mul_left L (Nat.le_mul_of_pos_right M hK1)
    omega
  have hsc : 1 ≤ L ^ 0 * M := by rw [pow_zero, one_mul]; exact hM1
  have hNK : L ^ 0 * M * (L * K') = L ^ 0 * (L * (M * K')) := by ring
  have h2ℓ : 2 * L ≤ L ^ 0 * M := by rw [pow_zero, one_mul]; omega
  exact map_fortyEight_secondEvaluation_sum_levelZeroFiniteActivity_eq
    (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L ρ m Γ bL
    (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) e α L m' Zf h𝒴
    ζ _ (H Γ hΓ hΓΓ hanti M K' h₀ m hm hdvd hodd h4L h3ML hRM hM2 e ε θ θ₀ θ₁ he hr₁ hθ₀n hθ₁n
      hqθ hsmall ζ hζ) hT hsc hNK h2ℓ hL.pos hβ h𝒳 Φ₀ φ

end AbelianGauge
