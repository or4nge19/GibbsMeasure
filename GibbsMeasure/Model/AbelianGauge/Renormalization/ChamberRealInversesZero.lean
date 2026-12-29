/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberRealInverses
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelZeroOperators

/-!
# The determinants of the step operators at the zero connection

QED3.tex 31a47c5 prop:rg-step-real-inverses (l.10297–10302) has two sentences: "Let `B` be real
and `μ > 0`. The operators `𝒟_k(B)` and `K_k(B)` are invertible at every level." and "In
particular `det D_k(0)` and `δZ_k(0)` are nonzero, including the determinants on the chamber
space `𝒱_0`", with `δZ_k(B) = det K_k(B)` (l.10274). The first sentence is
`AbelianGauge.isUnit_det_chamberOperators_of_im_eq_zero`,
`AbelianGauge.isUnit_det_chamberTwoLevel_of_im_eq_zero` (levels `k ≥ 1`) and
`AbelianGauge.isUnit_det_chamberOperators_levelZero_of_im_eq_zero` (level zero, the chamber
modes). This file compiles the second sentence as their instances at `B = 0`:

* `AbelianGauge.isUnit_det_chamberOperators_zero`: `det D_k(0)`, `δZ_k(0) = det K_k(0)`, `k ≥ 1`;
* `AbelianGauge.isUnit_det_chamberOperators_levelZero_zero`: `det 𝒟_0(0)` and `det K_0(0)` on the
  chamber space `𝒱_0`;
* `AbelianGauge.isUnit_det_chamberGamma_zero`: the four together at the printed data
  (`γ_μ = diag(σ_μ, -σ_μ)`, weights `(6, 6√2, 6√2, 6)`, `ρ > 0`).

READING (the two zero connections). On the carrier's periodic torus `B = 0` is the zero link
field, and these theorems are the second sentence at it, literally. The print's spinors are
antiperiodic; the carrier puts the boundary character into the connection, so the print's
reference `B = 0` of the densities is the carrier's seam connection `A_χ` (label L1 of review
RV106: `δZ_k(0) = det K_k(A_χ)`). At that reading the second sentence is
`AbelianGauge.isUnit_det_coarseOperatorC_chamberSeamField`,
`AbelianGauge.isUnit_det_chamberTwoLevel_chamberSeamField` and
`AbelianGauge.isUnit_det_levelZero_chamberSeamField`. Both readings are compiled, so both printed
sentences of the proposition are compiled.

## References

* QED3.tex 31a47c5: prop:rg-step-real-inverses l.10297–10302, its proof l.10304–10331;
  `δZ_k(B) = det K_k(B)` l.10274; the chamber space `𝒱_0` l.10248–10258.
-/

@[expose] public section

noncomputable section

open Finset Matrix

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction

variable {s : Type*} [DecidableEq s] [Fintype s]

/-- **prop:rg-step-real-inverses, second sentence, levels `k ≥ 1`** (QED3.tex 31a47c5
l.10301–10302: "In particular `det D_k(0)` and `δZ_k(0)` are nonzero"; `δZ_k(B) = det K_k(B)`,
l.10274): for a Hermitian spin family `γ`, nonnegative balanced weights `w`, `ρ ≥ 0`, `L > 1`,
`k ≥ 1`, the torus `T = L^k (L N)`, every charge `q` and every mass `μ > 0`, the coarse operator
`D_k(0)` and `K_k(0) = D_k(0) + b_L 𝒜♯(0) 𝒜(0)` at the zero link field are invertible (at
`B = 0`, `isUnit_det_chamberOperators_of_im_eq_zero` and
`isUnit_det_chamberTwoLevel_of_im_eq_zero`). -/
theorem isUnit_det_chamberOperators_zero {γ : Fin 3 → Matrix s s ℂ}
    (hγ : ∀ ν, (γ ν).IsHermitian) {w : Fin 4 → ℝ} (hw0 : ∀ i, 0 ≤ w i)
    (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0) {ρ : ℝ} (hρ : 0 ≤ ρ) (L : ℕ) [NeZero L]
    (hL : 1 < L) (k N : ℕ) [NeZero N] (hk : 1 ≤ k) {T : ℕ} [NeZero T]
    (hT : T = L ^ k * (L * N)) {μ : ℝ} (hμ : 0 < μ) (q : ℝ) :
    IsUnit (coarseOperatorC (n := 2) (ZMod.torusCast T) γ w ρ
        (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L k) μ (linkPhaseC q (0 : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ))
        (chamberSitePhase L k q (0 : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ))).det ∧
      IsUnit (ChamberDirac.terminalFineMaps (coarseOperatorC (n := 2) (ZMod.torusCast T) γ w ρ
          (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μ
          (linkPhaseC q (0 : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ))
          (chamberSitePhase L k q (0 : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)))
        (blockAverageUnits (s := s) (torusBlockIndex L N)
          (chamberBlockPhase L k N q (0 : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)))
        (blockLiftUnits (s := s) (torusBlockIndex L N)
          (chamberBlockPhase L k N q (0 : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)))
        (1 / (L : ℝ))).det :=
  ⟨(isUnit_det_chamberOperators_of_im_eq_zero hγ hw0 hwb hρ L hL k hk hT hμ q 0
      fun _ ↦ Complex.zero_im).2,
    isUnit_det_chamberTwoLevel_of_im_eq_zero hγ hw0 hwb hρ L hL k N hk hT hμ q 0
      fun _ ↦ Complex.zero_im⟩

/-- **prop:rg-step-real-inverses, second sentence, on the chamber space `𝒱_0`** (QED3.tex 31a47c5
l.10301–10302: "including the determinants on the chamber space `𝒱_0`"; l.10248–10258,
l.10268–10271): for every charge `q` and mass `μ > 0`, `𝒟_0(0) = D_0 + μ = ∑ᵢ Δᵢ(0) + μ` on the
chamber modes and `K_0(0) = F_0(0)` (unit mesh, penalty `b_L = 1/L`, the one-step average with the
cluster mean) are invertible on the level-zero torus `(ℤ/L N)³` (the instance `B = 0` of
`isUnit_det_chamberOperators_levelZero_of_im_eq_zero`). -/
theorem isUnit_det_chamberOperators_levelZero_zero {γ : Fin 3 → Matrix s s ℂ}
    (hγ : ∀ ν, (γ ν).IsHermitian) {w : Fin 4 → ℝ} (hw0 : ∀ i, 0 ≤ w i)
    (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0) {ρ : ℝ} (hρ : 0 ≤ ρ) (L : ℕ) [NeZero L]
    (N : ℕ) [NeZero N] {μ : ℝ} (hμ : 0 < μ) (q : ℝ) :
    IsUnit (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L * N)) γ w ρ
        (linkPhaseC q (0 : LatticeLink (Fin 3 → ZMod (L * N)) (Fin 3) → ℂ)) i +
          (μ : ℂ) • 1).det ∧
      IsUnit (blockedOperatorC (n := 2) (ZMod.torusCast (L * N)) γ w ρ (torusBlockIndex L N) 1
        (1 / (L : ℝ)) μ (linkPhaseC q (0 : LatticeLink (Fin 3 → ZMod (L * N)) (Fin 3) → ℂ))
        (chamberBlockPhase L 0 N q (0 : LatticeLink (Fin 3 → ZMod (L * N)) (Fin 3) → ℂ))).det :=
  isUnit_det_chamberOperators_levelZero_of_im_eq_zero hγ hw0 hwb hρ L N hμ q 0
    fun _ ↦ Complex.zero_im

/-- **prop:rg-step-real-inverses, second sentence, at the printed data** (QED3.tex 31a47c5
l.10301–10302 with l.742–745, l.6477–6479, l.10646: `γ_μ = diag(σ_μ, -σ_μ)`, the weights
`(6, 6√2, 6√2, 6)`, `ρ > 0`): for `L > 1`, every level `k ≥ 1`, every charge and every `μ > 0`,
`det D_k(0)` and `δZ_k(0) = det K_k(0)` on the torus `(ℤ/L^k L N)³` and the determinants
`det 𝒟_0(0)`, `det K_0(0)` on the chamber space of the level-zero torus `(ℤ/L N)³` are nonzero.
With `isUnit_det_chamberOperators_of_im_eq_zero`, `isUnit_det_chamberTwoLevel_of_im_eq_zero` and
`isUnit_det_chamberOperators_levelZero_of_im_eq_zero` (the first sentence), both printed sentences
of the proposition are compiled; at the antiperiodic reading of the print's `B = 0` (the seam
connection `A_χ`, label L1) the second sentence is `isUnit_det_coarseOperatorC_chamberSeamField`,
`isUnit_det_chamberTwoLevel_chamberSeamField` and `isUnit_det_levelZero_chamberSeamField`. -/
theorem isUnit_det_chamberGamma_zero {ρ : ℝ} (hρ : 0 < ρ) (L : ℕ) [NeZero L] (hL : 1 < L)
    (k N : ℕ) [NeZero N] (hk : 1 ≤ k) {μ : ℝ} (hμ : 0 < μ) (q : ℝ) :
    (IsUnit (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
        (linkPhaseC q (0 : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℂ))
        (chamberSitePhase L k q
          (0 : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℂ))).det ∧
      IsUnit (ChamberDirac.terminalFineMaps (coarseOperatorC (n := 2)
          (ZMod.torusCast (L ^ k * (L * N))) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μ
          (linkPhaseC q (0 : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℂ))
          (chamberSitePhase L k q
            (0 : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℂ)))
        (blockAverageUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L N)
          (chamberBlockPhase L k N q
            (0 : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℂ)))
        (blockLiftUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L N)
          (chamberBlockPhase L k N q
            (0 : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℂ)))
        (1 / (L : ℝ))).det) ∧
    (IsUnit (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L * N)) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ
        (linkPhaseC q (0 : LatticeLink (Fin 3 → ZMod (L * N)) (Fin 3) → ℂ)) i +
          (μ : ℂ) • 1).det ∧
      IsUnit (blockedOperatorC (n := 2) (ZMod.torusCast (L * N)) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (torusBlockIndex L N) 1 (1 / (L : ℝ)) μ
        (linkPhaseC q (0 : LatticeLink (Fin 3 → ZMod (L * N)) (Fin 3) → ℂ))
        (chamberBlockPhase L 0 N q (0 : LatticeLink (Fin 3 → ZMod (L * N)) (Fin 3) → ℂ))).det) := by
  have hγ : ∀ μ, (chamberGamma μ).IsHermitian := fun μ ↦
    (isHermitian_pauli μ).fromBlocks (by simp) (isHermitian_pauli μ).neg
  exact ⟨isUnit_det_chamberOperators_zero hγ (fun i ↦ (standardWeights_pos i).le)
      sum_smul_bondDirection_standard hρ.le L hL k N hk rfl hμ q,
    isUnit_det_chamberOperators_levelZero_zero hγ (fun i ↦ (standardWeights_pos i).le)
      sum_smul_bondDirection_standard hρ.le L N hμ q⟩

end AbelianGauge
