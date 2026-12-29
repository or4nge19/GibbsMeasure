/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalInputTrajectoryComplex
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalInputWindow

/-!
# The terminal input on the window at complex links and phases

QED3.tex 31a47c5 eq:interacting-terminal-input (l.17409–17413) at the source's chamber data
(Pauli spins doubled, the weights `(6, 6√2, 6√2, 6)`, `ρ > 0`, odd `L > 1`, mesh `L^{-k}`, penalty
`b_k`, the blocks of side `L^k` of `(ℤ/L^k N')³`, mass in `[0, 1]`) on the domain `𝒲`
(l.17416–17422), whose points carry a complex part: complex links `z` and complex averaging
phases `ψ` near a `U(1)` connection of the walk window, in the form of the premise `hS` of the
response chain, alongside the `U(1)` statement
`exists_blockMajorantNorm_inv_blockedOperatorC_window_le`.

WEAKER than the print, first: `ϑ`, `𝒮`, the cube threshold `M₀` and the closeness scales `c_δ`,
`c_ε` are existential constants (not the calibrated `C^F` and `𝒮 = C^F (24/γ^F)³` of
l.17382–17386, l.17440); the entry `S_*` only; the complex data a deviation `ε ≤ c_ε L^{-k}` of
the links, of their inverses and of the block ratios of the phases (`L^k ε`) from a `U(1)` datum
of the carrier's walk window; the Neumann route, not the print's walk expansion at complex `A`.

* `exists_blockMajorantNorm_inv_blockedOperatorC_window_complex_le`: the statement.

## References

* QED3.tex 31a47c5: l.17306–17319, l.17382–17422, l.17440.
-/

@[expose] public section

noncomputable section

open Finset Matrix ChamberDirac AffineSignedPerm LatticeGauge LatticeGauge.Abelian CubicalCell
open AbelianGauge.Extraction
open scoped NNReal

namespace AbelianGauge

/-- **eq:interacting-terminal-input in the form of the response premise, at complex links and
phases near a `U(1)` connection of the walk window** (QED3.tex 31a47c5 l.17409–17413 with l.17440,
on the domain `𝒲` of l.17416–17422). WEAKER than the print, first: `ϑ`, `𝒮`, `M₀`, `c_δ`, `c_ε`
existential (not the calibrated `C^F`, `𝒮 = C^F (24/γ^F)³`); the entry `S_*` only; the carrier's
window with the `U(1)` data `(u, φ)` and their closeness to a pure gauge as hypotheses, as in
`exists_blockMajorantNorm_inv_blockedOperatorC_window_le`; the complex links `z` within
`ε ≤ c_ε L^{-k}` of `u` (with their inverses) and the block ratios of the complex phases `ψ`
within `L^k ε` of those of `φ`; the Neumann route from the `U(1)` walk bound. At the source's
chamber data with `ρ > 0`, for odd `L > 1`, `k ≥ 1`, every `N'`, mass `0 ≤ μ ≤ 1` and window: the
physical blocked operator `F_k(z, ψ)` of `(ℤ/L^k N')³` is invertible,
`‖F_k(z, ψ)⁻¹‖_{e^{(ϑ/2) d₁}} ≤ 𝒮` and `‖F_k(z, ψ)⁻¹‖ ≤ 𝒮` in the block Schur norm of weight one.
At `z = coe ∘ u`, `ψ = Circle.toUnits ∘ φ` and `ε = 0` every complex hypothesis holds: the
conclusion is the `U(1)` statement's, with a constant at most twice its constant. -/
theorem exists_blockMajorantNorm_inv_blockedOperatorC_window_complex_le {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ M₀ : ℝ, ∃ cδ : ℝ, 0 < cδ ∧ ∃ cε : ℝ, 0 < cε ∧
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
      ∀ (z : CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℂ)
        (ψ : (Fin 3 → ZMod (L ^ k * N')) → ℂˣ) (ε : ℝ), 0 ≤ ε →
      ε * ((L ^ k : ℕ) : ℝ) ≤ cε →
      (∀ l, ‖z l - (u l : ℂ)‖ ≤ ε ∧ ‖(z l)⁻¹ - (u l : ℂ)⁻¹‖ ≤ ε) →
      (∀ x x', torusBlockIndex (L ^ k) N' x = torusBlockIndex (L ^ k) N' x' →
        ‖(ψ x : ℂ)⁻¹ * ψ x' - (φ x : ℂ)⁻¹ * φ x'‖ ≤ ((L ^ k : ℕ) : ℝ) * ε) →
      IsUnit (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ z ψ).det ∧
      (blockMajorantNorm (expWeight (ϑ / 2) torusDist)
          (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
            torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
          (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
            torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
          (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ z ψ)⁻¹ : ℝ) ≤ 𝒮 ∧
      (blockMajorantNorm (fun _ _ ↦ (1 : ℝ≥0))
          (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
            torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
          (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
            torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
          (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ z ψ)⁻¹ : ℝ) ≤ 𝒮 := by
  obtain ⟨ϑ, hϑ, K, hK, M₀, cδ, hcδ, cε, hcε, H⟩ :=
    exists_blockMajorantNorm_inv_blockedOperatorC_torus_complex_le chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (by norm_num) isHermitian_chamberGamma
      (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) sum_smul_bondDirection_standard hρ
      standardWeights_pos (bl := 1 / 2) (bu := 1) (by norm_num) zero_le_one
  refine ⟨ϑ, hϑ, K, hK, M₀, cδ, hcδ, cε, hcε, fun L _ hL hL1 k hk N' _ μ hμ hμ1 sc K' _ hNK hdvd
    hodd hN3 h4 hM u φ g δ hδ hδℓ hu hφ z ψ ε hε hεℓ hz hψ ↦ ?_⟩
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
    hodd hN3 h4 hM u φ g δ hδ hδℓ hu hφ z ψ ε hε hεℓ hz hψ
  have hϑ2 : 0 ≤ ϑ / 2 := by positivity
  have hw1 : ∀ y y' : Fin 3 → ZMod N', (1 : ℝ≥0) ≤ expWeight (ϑ / 2) torusDist y y' :=
    fun y y' ↦ one_le_expWeight hϑ2 (by unfold torusDist; positivity)
  simp only [siteCast_rfl]
  exact ⟨hF, hW, le_trans (NNReal.coe_le_coe.2 (max_le_max
    (weightedRowNorm_mono hw1 fun _ _ ↦ le_rfl) (weightedColNorm_mono hw1 fun _ _ ↦ le_rfl))) hW⟩

end AbelianGauge
