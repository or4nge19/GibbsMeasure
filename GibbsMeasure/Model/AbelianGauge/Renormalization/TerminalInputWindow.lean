/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalInputTrajectory
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoarseSeamInsertion

/-!
# The terminal input at a trajectory connection, in the form of the response premise

QED3.tex 31a47c5 eq:interacting-terminal-input (l.17409–17413) at the source's chamber data (Pauli
spins doubled, the weights `(6, 6√2, 6√2, 6)`, `ρ > 0`, odd `L > 1`, mesh `L^{-k}`, penalty `b_k`,
the blocks of side `L^k` of `(ℤ/L^k N')³`, mass in `[0, 1]`) at a `U(1)` connection of the walk
window, in the exact form of the premise `hS` of the response chain:
`‖F_k(u, φ)⁻¹‖ ≤ 𝒮` in the block Schur norm of weight one (the premise of
`AbelianGauge.insertionBounds_chamberProbe_of_terminalInput` at the seam, and of
`AffineSignedPerm.insertionBounds_coarseOperatorC_of_terminalInput` and
`AffineSignedPerm.norm_tsum_trace_log_coarseOperatorC_le_of_terminalInput` at the weight one, which
meets all their weight hypotheses), and in the weight `e^{(ϑ/2) d₁}`.

WEAKER than the print, first: `ϑ`, `𝒮`, the cube threshold `M₀` and the closeness scale `c_δ` are
existential constants of the carrier's walk expansion (not the calibrated `C^F` and
`𝒮 = C^F (24/γ^F)³` of l.17382–17386, l.17440; Divergences QED3-ORDERED-CALIBRATION); the entry
`S_*` only; `U(1)` connections only (the complex domain is reached from a `U(1)` base by the
Neumann enlargement of the consumers); the domain is the carrier's walk window with the averaging
phases a hypothesis (`AffineSignedPerm.exists_blockMajorantNorm_inv_blockedOperatorC_torus_le`).
STRONGER: the constants are uniform in `L`, `k`, `N'`, the window, the mass and the connection.

* `exists_blockMajorantNorm_inv_blockedOperatorC_window_le`: the statement.

## References

* QED3.tex 31a47c5: l.17306–17319, l.17382–17413, l.17440.
-/

@[expose] public section

noncomputable section

open Finset Matrix ChamberDirac AffineSignedPerm LatticeGauge LatticeGauge.Abelian CubicalCell
open AbelianGauge.Extraction
open scoped NNReal

namespace AbelianGauge

/-- Label RV127-h: "eq:interacting-terminal-input, the entry S_* only, at ANY U(1) link field u and
Circle phases φ of the stated domain ('trajectory connection' names no object of the chain: that the
chain's connections and their nested averaging phases satisfy the two closeness hypotheses is not
shown). Hypotheses: (1) the print's domain G̃_* in carrier form, real part only: u within δ ≤ c_δ
L^{-k} of a pure gauge on the neighbouring cubes (the print: 11M-enlargements, with 6Le_*^ε ≤ 1 and
3Me_*^ε ≤ 1); (2) NOT in the print: the averaging phases are a free variable within L^k δ of that
gauge times a block constant (the print defines them from A, l.17329–17331, with the bound
(3/2)e_*|B|_∞, l.17334, so the hypothesis is met only after enlarging δ by 3/2). Window: ℓ_* ≥ 3M +
1, M odd > 4, M ≥ M₀ (the print: ℓ_* > 2M + 2, γ^F M ≥ 16). Constants ϑ, K = C^F ≥ 1, M₀, c_δ
existential, bound before the volume, mesh, window, penalty, mass and connection (window form:
before L). Conclusion of the trajectory statement: F invertible, the weighted Schur bound in the ℓ¹
distance, and the printed pointwise bound `|S_*|(y,y') ≤ C^F e^{-γ^F d(y,y')}` in the periodic sup
distance of the unit lattice, γ^F = min(ϑ/2, 1). The window statement concludes the two Schur-norm
forms only. Not stated: δS_*, H_*, δH_*, analyticity, the complex domain 𝒲."
**eq:interacting-terminal-input in the form of the response premise, at a `U(1)` trajectory
connection of the walk window** (QED3.tex 31a47c5 l.17409–17413 with l.17440). WEAKER than the
print, first: `ϑ`, `𝒮`, `M₀`, `c_δ` existential (not the calibrated `C^F`, `𝒮 = C^F (24/γ^F)³`);
the entry `S_*` only; `U(1)` links `u` and phases `φ`; the carrier's window, the closeness of `u`
to a pure gauge `g_j` on each cube neighbourhood within `δ ≤ c_δ L^{-k}` and of `φ` to `g_j` times
a block constant within `L^k δ` are hypotheses. At the source's chamber data with `ρ > 0`, for odd
`L > 1`, `k ≥ 1`, every `N'`, mass `0 ≤ μ ≤ 1` and cube side `sc ≥ M₀ L^k` of a window
`sc K' = L^k N'`: the physical blocked operator `F_k(u, φ)` of `(ℤ/L^k N')³` is invertible,
`‖F_k(u, φ)⁻¹‖_{e^{(ϑ/2) d₁}} ≤ 𝒮` and `‖F_k(u, φ)⁻¹‖ ≤ 𝒮` in the block Schur norm of weight one
(the premise `hS`). -/
theorem exists_blockMajorantNorm_inv_blockedOperatorC_window_le {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ M₀ : ℝ, ∃ cδ : ℝ, 0 < cδ ∧
      ∀ (L : ℕ) [NeZero L], Odd L → 1 < L → ∀ k : ℕ, 1 ≤ k → ∀ (N' : ℕ) [NeZero N'],
      ∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 →
      ∀ (sc K' : ℕ) [NeZero K'], sc * K' = L ^ k * N' → L ^ k ∣ sc → Odd (sc / L ^ k) →
      3 * sc + L ^ k ≤ L ^ k * N' → 4 * L ^ k < sc → M₀ * ((L ^ k : ℕ) : ℝ) ≤ sc →
      ∀ (u : CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → Circle)
        (φ : (Fin 3 → ZMod (L ^ k * N')) → Circle)
        (g : (Fin 3 → ZMod K') → (Fin 3 → ZMod (L ^ k * N')) → Circle) (δ : ℝ), 0 ≤ δ →
      δ * ((L ^ k : ℕ) : ℝ) ≤ cδ →
      (∀ j x ν, x ∈ cubeSites sc K' (cubeNeighbours j) →
        ‖(u (linkEquiv (x, ν)) : ℂ) -
          gaugeLinkField (ZMod.torusCast (L ^ k * N')) (g j) (linkEquiv (x, ν))‖ ≤ δ) →
      (∀ j, ∃ c₁ : (Fin 3 → ZMod N') → Circle, ∀ x, x ∈ cubeSites sc K' (cubeNeighbours j) →
        ‖(φ x : ℂ) - (g j x * c₁ (torusBlockIndex (L ^ k) N' x) : Circle)‖ ≤
          ((L ^ k : ℕ) : ℝ) * δ) →
      IsUnit (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (fun l ↦ (u l : ℂ))
          (fun x ↦ Circle.toUnits (φ x))).det ∧
      (blockMajorantNorm (expWeight (ϑ / 2) torusDist)
          (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
            torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
          (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
            torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
          (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (fun l ↦ (u l : ℂ))
            (fun x ↦ Circle.toUnits (φ x)))⁻¹ : ℝ) ≤ 𝒮 ∧
      (blockMajorantNorm (fun _ _ ↦ (1 : ℝ≥0))
          (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
            torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
          (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
            torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
          (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (fun l ↦ (u l : ℂ))
            (fun x ↦ Circle.toUnits (φ x)))⁻¹ : ℝ) ≤ 𝒮 := by
  obtain ⟨ϑ, hϑ, K, hK, M₀, cδ, hcδ, H⟩ :=
    exists_blockMajorantNorm_inv_blockedOperatorC_torus_le chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (by norm_num) isHermitian_chamberGamma
      (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) sum_smul_bondDirection_standard hρ
      standardWeights_pos (bl := 1 / 2) (bu := 1) (by norm_num) zero_le_one
  refine ⟨ϑ, hϑ, K, hK, M₀, cδ, hcδ, fun L _ hL hL1 k hk N' _ μ hμ hμ1 sc K' _ hNK hdvd hodd
    hN3 h4 hM u φ g δ hδ hδℓ hu hφ ↦ ?_⟩
  have hL1' : (1 : ℝ) < L := by exact_mod_cast hL1
  have hL3 : 3 ≤ L := by
    obtain ⟨r, hr⟩ := hL
    omega
  have hb1 : blockPenaltyCoeff (L : ℝ) k ≤ 1 := blockPenaltyCoeff_le_one hL1' hk
  have hb2 : (1 : ℝ) / 2 ≤ blockPenaltyCoeff (L : ℝ) k := by
    have hbm := sub_le_blockPenaltyCoeff hL1' hk
    have h3 : (3 : ℝ) ≤ L := by exact_mod_cast hL3
    have h3' : (L : ℝ)⁻¹ ≤ 1 / 3 := by
      rw [inv_eq_one_div]
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h3
    linarith
  obtain ⟨hF, hW, -⟩ := H (J := N') (L ^ k) (ZMod.torusCast (L ^ k * N'))
    (fun ν ↦ ZMod.torusCast_single _ ν) (blockPenaltyCoeff L k) hb2 hb1 μ hμ hμ1 sc K' hNK hdvd
    hodd hN3 h4 hM u φ g δ hδ hδℓ hu hφ
  have hϑ2 : 0 ≤ ϑ / 2 := by positivity
  have hw1 : ∀ y y' : Fin 3 → ZMod N', (1 : ℝ≥0) ≤ expWeight (ϑ / 2) torusDist y y' :=
    fun y y' ↦ one_le_expWeight hϑ2 (by unfold torusDist; positivity)
  simp only [siteCast_rfl]
  exact ⟨hF, hW, le_trans (NNReal.coe_le_coe.2 (max_le_max
    (weightedRowNorm_mono hw1 fun _ _ ↦ le_rfl) (weightedColNorm_mono hw1 fun _ _ ↦ le_rfl))) hW⟩

end AbelianGauge
