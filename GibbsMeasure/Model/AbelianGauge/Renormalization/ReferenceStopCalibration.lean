/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.SeamTerminalInputFormula
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceTreeConstants

/-!
# The calibrated constants of the reference frame at the seam terminal input

QED3.tex 31a47c5 l.17382–17384 ("Use the calibrated constants `a' ≥ 1`, `0 < γ^F ≤ 1`") with
`𝒮 = C^F (24/γ^F)³` (l.17440) and eq:interacting-terminal-input (l.17409–17413): the constants
`C^F ≥ 1`, `0 < γ^F ≤ 1` of the terminal input at the antiperiodic seam
(`exists_isUnit_and_blockMajorantNorm_inv_blockedOperatorC_chamberSeamField_le`) satisfy the closed
conditions of the reference frame on `h_L`, `h_G`, `C_H`, `C_K`, `C_1`, `ϑ_0`, `α_G`, `C_V^ins`
and `K_pol` (`treeConstants_conditions`). The premises `B_hγ` (`0 < γ^F`) and `B_hγ1` (`γ^F ≤ 1`)
of the frame hold at the rate of that terminal input, at the same constants as the other
conditions.

* `exists_seamTerminalInput_and_treeConstants_conditions`.

## References

* QED3.tex 31a47c5: l.17382–17384, l.17409–17413, l.17438–17442, l.17782–17791.
-/

@[expose] public section

noncomputable section

open Finset Matrix ChamberDirac AffineSignedPerm LatticeGauge LatticeGauge.Abelian
open AbelianGauge.Extraction
open scoped NNReal

namespace AbelianGauge

/-- **The calibrated constants at the seam terminal input** (QED3.tex 31a47c5 l.17382–17384,
l.17409–17413, l.17438–17442, l.17782–17791). WEAKER THAN THE PRINT, said first: `C^F ≥ 1` and
`0 < γ^F ≤ 1` are EXISTENTIAL (those of
`exists_isUnit_and_blockMajorantNorm_inv_blockedOperatorC_chamberSeamField_le`, chosen after `ρ`
only), not the calibrated `C^F ≥ 608 e max(1, b) a'` of l.17382–17384; the terminal input is the
entry `S_*` at the antiperiodic seam only. For `ρ > 0` there are `C^F ≥ 1` and `0 < γ^F ≤ 1` with
`1 ≤ 𝒮 = C^F (24/γ^F)³` such that (i) at every `L > 1`, level `k ≥ 1`, coarse side `J`, mass
`0 ≤ μ ≤ 1` and charge `q ≠ 0` the blocked operator `F_k(A_χ)` of `(ℤ/L^k J)³` is invertible with
`‖F_k(A_χ)⁻¹‖_{γ^F/2} ≤ 𝒮`, and (ii) at every `L > 1` and `m ≥ 1` the conditions of
`treeConstants_conditions` hold at these `C^F`, `γ^F`. With the frame's `γ_F = γ^F` this gives its
premises `B_hγ`, `B_hγ1` together with the fourteen conditions of (ii). -/
theorem exists_seamTerminalInput_and_treeConstants_conditions {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ CF ≥ 1, ∃ γF > 0, γF ≤ 1 ∧ 1 ≤ responseScaleConst CF γF ∧
      (∀ (L : ℕ) [NeZero L], 1 < L → ∀ k : ℕ, 1 ≤ k → ∀ (J : ℕ) [NeZero J] (μ : ℝ), 0 ≤ μ →
        μ ≤ 1 → ∀ q : ℝ, q ≠ 0 →
        IsUnit (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * J)) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (torusBlockIndex (L ^ k) J) ((L ^ k : ℕ) : ℝ)⁻¹
            (blockPenaltyCoeff L k) μ
            (linkPhaseC q (chamberSeamField (L ^ k * J) fun _ ↦ Real.pi / q))
            (chamberSitePhase L k q (chamberSeamField (L ^ k * J) fun _ ↦ Real.pi / q))).det ∧
        (blockMajorantNorm (expWeight (γF / 2) fun y y' : Fin 3 → ZMod J ↦
            (ZMod.torusSupDist y y' : ℝ))
          (fun a : ((Fin 3 → ZMod (L ^ k * J)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
            torusBlockIndex (L ^ k) J a.1.1) (fun a ↦ torusBlockIndex (L ^ k) J a.1.1)
          (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * J)) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (torusBlockIndex (L ^ k) J) ((L ^ k : ℕ) : ℝ)⁻¹
            (blockPenaltyCoeff L k) μ
            (linkPhaseC q (chamberSeamField (L ^ k * J) fun _ ↦ Real.pi / q))
            (chamberSitePhase L k q (chamberSeamField (L ^ k * J) fun _ ↦ Real.pi / q)))⁻¹ :
            ℝ) ≤ responseScaleConst CF γF) ∧
      ∀ {L : ℕ}, 1 < L → ∀ {m : ℕ}, 1 ≤ m →
        let M : ℝ := ((L ^ m : ℕ) : ℝ)
        let sF : ℝ := (24 / γF) ^ 3
        let hLc : ℝ := 6 * responseScaleConst CF γF
        let CH : ℝ := legDerivConst M CF
        let CK : ℝ := 226 * responseScaleConst CF γF ^ 2
        let C₁ : ℝ := 226 * CF ^ 2
        let bm : ℝ := 1 - (L : ℝ)⁻¹
        let μm : ℝ := (L : ℝ)⁻¹ ^ 3
        let hG : ℝ := 1 + √(bm⁻¹ + μm⁻¹)
        let θCT : ℝ := μm / (12 * Real.exp 1)
        let ϑ₀ : ℝ := min (θCT / 2) (min (γF / 8) (1 / M))
        let αG : ℝ := 2 * bm⁻¹ + 4 * Real.exp 1 * μm⁻¹ * (24 / θCT) ^ 3
        0 ≤ αG ∧ 0 < ϑ₀ ∧ 0 ≤ insertionConst CH γF ∧ ϑ₀ * M ≤ 2 ∧ 1 ≤ hLc ∧ 1 ≤ hG ∧
          1 ≤ Polymer.count₀ ∧ ϑ₀ ≤ γF / 8 ∧ ϑ₀ * M ≤ 1 ∧ 0 ≤ CK ∧ CK ≤ CH * sF ^ 2 ∧ 2 ≤ CH ∧
          0 ≤ C₁ ∧ C₁ * sF ^ 2 ≤ CK := by
  obtain ⟨CF, hCF, γF, hγF, hγF1, h𝒮, hT⟩ :=
    exists_isUnit_and_blockMajorantNorm_inv_blockedOperatorC_chamberSeamField_le hρ
  exact ⟨CF, hCF, γF, hγF, hγF1, h𝒮, hT,
    @fun _ hL _ hm ↦ treeConstants_conditions hL hm hCF hγF hγF1⟩

end AbelianGauge

/-- info:
'AbelianGauge.exists_seamTerminalInput_and_treeConstants_conditions'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_seamTerminalInput_and_treeConstants_conditions
