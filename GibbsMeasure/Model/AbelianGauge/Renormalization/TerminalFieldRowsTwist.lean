/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalInputTwistStep
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReconstructionScaling
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberRealInverses

/-!
# The rows of the field map at the step data

QED3.tex 31a47c5 eq:interacting-terminal-input (l.17394–17413), in the print's order: the entry
`S_*` (the blocked inverse, l.17394) and from it the entry `H_*` (the field map, l.17396), at a real
connection of the step data `B_t = c_θ + C + A_χ` (the constant connection of
eq:terminal-common-gauge l.14871–14875, a real field `C` near a gradient on every cube
neighbourhood, and the seam `A_χ`, l.6428–6431). At `C = H_k^ph A^g` this is the connection `B` of
prop:term-remainder (l.14871–14875), whose field rows are the premise `hH` of the step-data
reduction of lem:terminal-common-perturbation.

* `AffineSignedPerm.sum_norm_meanFieldC_le_of_blockMajorantNorm_inv`: the rows of
  `H = b F_∞⁻¹ Q♯(ψ)` from the weight-one block bound of `F_∞⁻¹` and `|ψ⁻¹| ≤ c`.
* `AbelianGauge.exists_sum_norm_meanFieldC_stepTwist_le`: the entries `S_*` and `H_*` at the step
  data, with the constants of `exists_blockMajorantNorm_inv_blockedOperatorC_stepTwist_le`.

## References

* QED3.tex 31a47c5: l.6428–6431, l.14871–14875, l.17382–17413, l.17440.
-/

@[expose] public section

noncomputable section

open Finset Matrix ChamberDirac AffineSignedPerm LatticeGauge LatticeGauge.Abelian CubicalCell
open AbelianGauge.Extraction
open scoped NNReal

namespace AffineSignedPerm

variable {n : ℕ} {X : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X]
  {s B : Type*} [Fintype s] [DecidableEq s] [Fintype B] [DecidableEq B]

/-- **The rows of the field map from the weight-one bound of the blocked inverse** (QED3.tex
31a47c5 l.17394–17396: the entry `H_*` from the entry `S_*` and the phase bound of the block lift,
"the block lift `JQ_*^T(-A)` contributes only its phase bound", l.17392–17393): if
`‖F_∞⁻¹‖ ≤ 𝒮` in the block Schur norm of weight one and `|ψ⁻¹| ≤ c`, then every row of the field
map `H = b F_∞⁻¹ Q♯(ψ)` has `∑_j |H(a, j)| ≤ b 𝒮 c` (`η > 0`, `b ≥ 0`, `c ≥ 0`). -/
theorem sum_norm_meanFieldC_le_of_blockMajorantNorm_inv (p : (Fin (n + 1) → ℤ) →+ X)
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ) (β : X → B) {η b : ℝ}
    (μ : ℝ) (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) (ψ : X → ℂˣ)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hη : 0 < η) (hb : 0 ≤ b) {c 𝒮 : ℝ}
    (hc : 0 ≤ c) (hψ : ∀ x, ‖(((ψ x)⁻¹ : ℂˣ) : ℂ)‖ ≤ c)
    (hS : (blockMajorantNorm (fun _ _ ↦ (1 : ℝ≥0))
      (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β a.1.1) (fun a ↦ β a.1.1)
      (blockedOperatorC p γ w ρ β η b μ z ψ)⁻¹ : ℝ) ≤ 𝒮)
    (a : (X × SignedPerm (Fin (n + 1))) × s) :
    ∑ j, ‖meanFieldC p γ w ρ β η b μ z ψ a j‖ ≤ b * 𝒮 * c := by
  have hid := blockMajorantNorm_inv_blockedOperatorC p γ w ρ β η b μ z ψ hw hη
    (fun _ _ ↦ (1 : ℝ≥0))
  have h := sum_norm_meanFieldC_le p γ w ρ β μ z ψ hw hη hb hc (ω := fun _ _ ↦ (1 : ℝ≥0))
    (fun _ _ ↦ le_rfl) (fun _ ↦ le_rfl) le_rfl hψ a
  calc ∑ j, ‖meanFieldC p γ w ρ β η b μ z ψ a j‖
      ≤ b * (η * (blockMajorantNorm (fun _ _ ↦ (1 : ℝ≥0))
          (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β a.1.1) (fun a ↦ β a.1.1)
          (terminalPropagatorMaps (chamberDiracC p γ w ρ (ρ / 2 * ∑ i, w i + η * μ) z)
            (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
              (fun v ↦ ψ v.1))
            (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
              (fun v ↦ ψ v.1)) (η * b)) : ℝ)) * c := h
    _ = b * (blockMajorantNorm (fun _ _ ↦ (1 : ℝ≥0))
          (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β a.1.1) (fun a ↦ β a.1.1)
          (blockedOperatorC p γ w ρ β η b μ z ψ)⁻¹ : ℝ) * c := by rw [hid]
    _ ≤ b * 𝒮 * c := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS hb) hc

end AffineSignedPerm

namespace AbelianGauge

/-- **The entries `S_*` and `H_*` at the step data** (QED3.tex 31a47c5
eq:interacting-terminal-input l.17394–17396, l.17409–17413 at `B_t = c_θ + C + A_χ`,
l.14871–14875; the seam l.6428–6431). WEAKER than the print, first: `ϑ`, `𝒮`, `M₀`, `c_δ`
existential (not the calibrated `C^F`, l.17382–17386); the entries `S_*` and `H_*` only (the
Hölder entries and the barred map are not stated here); the carrier's window for l.17306–17307;
`C` real and within `δ ≤ c_δ L^{-k}` of a gradient `d g_j` on the cube neighbourhood of every cube
`j` (the print: the domain `𝒲`, l.17416–17418). At the source's chamber data with `ρ > 0`, for odd
`L > 1`, `k ≥ 1`, every `N` and `T = L^k N`, mass `0 ≤ μ ≤ 1`, a window `sc K' = L^k N` with
`sc ≥ M₀ L^k`, every charge `q`, every real `c_θ`, `α_χ` and every real `C` as above, at
`R_t(l) = c_θ(dir l) + C(l) + seam α_χ (l)`: the blocked operator
`F_k(e^{i q R_t}, e^{i q τ_k R_t})` is invertible, its inverse has weight-one block norm at most
`𝒮`, and every row of the field map `H_k(R_t) = b_k F_k⁻¹ Q♯` has `∑_j |H_k(a, j)| ≤ 𝒮`
(`b_k ≤ 1`, the phases of a real connection have modulus one). The constants are chosen before
`L`, `k`, `N`, the mass, the window, the charge and the connection; they are those of
`exists_blockMajorantNorm_inv_blockedOperatorC_stepTwist_le`. -/
theorem exists_sum_norm_meanFieldC_stepTwist_le {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ M₀ : ℝ, ∃ cδ : ℝ, 0 < cδ ∧
      ∀ (L : ℕ) [NeZero L], Odd L → 1 < L → ∀ k : ℕ, 1 ≤ k → ∀ (N : ℕ) [NeZero N] {T : ℕ}
      [NeZero T] (hT : T = L ^ k * N), ∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 →
      ∀ (sc K' : ℕ) [NeZero K'], sc * K' = L ^ k * N → L ^ k ∣ sc → Odd (sc / L ^ k) →
      3 * sc + L ^ k ≤ L ^ k * N → 4 * L ^ k < sc → M₀ * ((L ^ k : ℕ) : ℝ) ≤ sc →
      ∀ (q : ℝ) (cθ : Fin 3 → ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
        (C Rt : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ),
      (∀ l, Rt l = cθ l.dir + C l +
        CubicalCochain.seam (n := fun _ ↦ T) αχ (LatticeLink.equivCubicalCell l)) →
      ∀ (g : (Fin 3 → ZMod K') → (Fin 3 → ZMod T) → ℝ) (δ : ℝ), 0 ≤ δ →
      δ * ((L ^ k : ℕ) : ℝ) ≤ cδ →
      (∀ j x ν, x ∈ cubeSites sc K' (cubeNeighbours j) →
        |q * C ⟨x, ν⟩ - (g j (x + Pi.single ν 1) - g j x)| ≤ δ) →
      IsUnit (blockedOperatorC (n := 2) (ZMod.torusCast T) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q fun l ↦ (Rt l : ℂ))
          (chamberSitePhase L k q fun l ↦ (Rt l : ℂ))).det ∧
      (blockMajorantNorm (fun _ _ ↦ (1 : ℝ≥0))
          (fun a : ((Fin 3 → ZMod T) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
            torusBlockIndex (L ^ k) N (siteCast hT a.1.1))
          (fun a ↦ torusBlockIndex (L ^ k) N (siteCast hT a.1.1))
          (blockedOperatorC (n := 2) (ZMod.torusCast T) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q fun l ↦ (Rt l : ℂ))
            (chamberSitePhase L k q fun l ↦ (Rt l : ℂ)))⁻¹ : ℝ) ≤ 𝒮 ∧
      ∀ a, ∑ j, ‖meanFieldC (n := 2) (ZMod.torusCast T) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q fun l ↦ (Rt l : ℂ))
          (chamberSitePhase L k q fun l ↦ (Rt l : ℂ)) a j‖ ≤ 𝒮 := by
  obtain ⟨ϑ, hϑ, 𝒮, h𝒮, M₀, cδ, hcδ, H⟩ :=
    exists_blockMajorantNorm_inv_blockedOperatorC_stepTwist_le hρ
  refine ⟨ϑ, hϑ, 𝒮, h𝒮, M₀, cδ, hcδ, fun L _ hL hL1 k hk N _ T _ hT μ hμ hμ1 sc K' _ hNK
    hdvd hodd hN3 h4 hM q cθ αχ C Rt hRt g δ hδ hδℓ hC ↦ ?_⟩
  obtain ⟨hF, -, hS⟩ := H L hL hL1 k hk N hT μ hμ hμ1 sc K' hNK hdvd hodd hN3 h4 hM q cθ αχ C
    Rt hRt g δ hδ hδℓ hC
  have hL1' : (1 : ℝ) < L := by exact_mod_cast hL1
  have hb1 : blockPenaltyCoeff (L : ℝ) k ≤ 1 := blockPenaltyCoeff_le_one hL1' hk
  have hb0 : 0 ≤ blockPenaltyCoeff (L : ℝ) k :=
    (sub_nonneg.2 (inv_le_one_of_one_le₀ hL1'.le)).trans (sub_le_blockPenaltyCoeff hL1' hk)
  have hη : (0 : ℝ) < ((L ^ k : ℕ) : ℝ)⁻¹ :=
    inv_pos.2 (by exact_mod_cast pow_pos (NeZero.pos L) k)
  refine ⟨hF, hS, fun a ↦ ?_⟩
  have hψ : ∀ x, ‖((((chamberSitePhase L k q fun l ↦ (Rt l : ℂ)) x)⁻¹ : ℂˣ) : ℂ)‖ ≤ 1 :=
    fun x ↦ le_of_eq (by
      rw [Units.val_inv_eq_inv_val, norm_inv,
        norm_chamberSitePhase_of_im_eq_zero L k q (fun l ↦ Complex.ofReal_im _) x, inv_one])
  have h := sum_norm_meanFieldC_le_of_blockMajorantNorm_inv (ZMod.torusCast T) chamberGamma
    ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) μ
    (linkPhaseC q fun l ↦ (Rt l : ℂ)) (chamberSitePhase L k q fun l ↦ (Rt l : ℂ))
    sum_smul_bondDirection_standard hη hb0 zero_le_one hψ hS a
  rw [mul_one] at h
  exact h.trans (mul_le_of_le_one_left (zero_le_one.trans h𝒮) hb1)

end AbelianGauge
