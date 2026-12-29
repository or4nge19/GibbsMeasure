/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalInputNestedPhase

/-!
# The insertion bounds at a real connection of the window, the phases read off the connection

`AffineSignedPerm.insertionBounds_coarseOperatorC_of_terminalInput` (the insertion bounds of the
proof of eq:interacting-free-coarse-log, QED3.tex 31a47c5 l.18222–18227) at the source's chamber
data, at the links `e^{iqB}` (`AffineSignedPerm.expLinkC`) and the print's averaging phases
`φ_A = e^{i q τ_k B}` (`AffineSignedPerm.nestedPhase`, l.17329–17331) of a real field `B`: the
terminal input `hF`, `hS` comes from
`exists_blockMajorantNorm_inv_blockedOperatorC_window_nestedPhase_le` at the weight one, and the
covariance `‖D_k⁻¹‖ ≤ g_1` from `AffineSignedPerm.norm_inv_coarseOperatorC_le_of_circle`
(`g_1 = b₋⁻¹ + 4/μ₋`, l.17784, l.17818–17824).

WEAKER than the print, first: `C_K' = 1328 𝒮²` for the proof's `C_K = 226 𝒮²`; `𝒮`, `M₀`,
`c_δ` existential (not the calibrated constants, l.17440); real connections only; the carrier's
window for l.17306–17307; the only closeness is the print's additive one on the cube
neighbourhoods (l.7213–7224); the curve data and `146 ε 𝒮 ≤ 1/2` are hypotheses, as in the
original.

## References

* QED3.tex 31a47c5: l.7213–7224, l.17306–17342, l.17409–17413, l.17784, l.17818–17824,
  l.18222–18227.
-/

@[expose] public section

noncomputable section

open Finset Matrix ChamberDirac AffineSignedPerm LatticeGauge LatticeGauge.Abelian CubicalCell
open AbelianGauge.Extraction
open scoped NNReal

namespace AbelianGauge

open scoped Matrix.Norms.L2Operator in
/-- **The insertion bounds at a real connection of the walk window, the averaging phases read off
the connection, the terminal input and the covariance discharged**
(`AffineSignedPerm.insertionBounds_coarseOperatorC_of_terminalInput` at the source's chamber data,
at the links `e^{iqB}` and the print's phases `e^{iqτ_k B}`; QED3.tex 31a47c5 l.18222–18227 with
eq:interacting-terminal-input l.17409–17413, the phases l.17329–17331 and `g_1 = b₋⁻¹ + 4/μ₋`,
l.17784). WEAKER than the print, first: `C_K' = 1328 𝒮²` for the proof's `C_K = 226 𝒮²`; `𝒮`,
`M₀`, `c_δ` existential (not the calibrated constants, l.17440); real connections only; the
carrier's window for l.17306–17307; the only closeness is the print's additive one, `q B` within
`δ` of a gradient on the cube neighbourhood of every cube (l.7213–7224); the curve data,
`146 ε 𝒮 ≤ 1/2`, `0 < μ`, `0 < b₋ ≤ b_k` and `0 < μ₋ ≤ μ` are hypotheses. The constants are chosen
before `L`, `k`, `N'`, the mass, the window, the charge, the connection and the curve. For
`T ∈ [0, 1]` the insertion `X(T) = D_k(0)⁻¹ (D_k(T) - D_k(0))` has `‖X(T)‖ ≤ 2 g_1 C_K' ε` and
`‖X(T)‖_{𝔖_1} ≤ 4 g_1 C_K' ε |P|`. -/
theorem exists_insertionBounds_coarseOperatorC_window_nestedPhase {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ M₀ : ℝ, ∃ cδ : ℝ, 0 < cδ ∧
      ∀ (L : ℕ) [NeZero L], Odd L → 1 < L → ∀ k : ℕ, 1 ≤ k → ∀ (N' : ℕ) [NeZero N'],
      ∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 →
      ∀ (sc K' : ℕ) [NeZero K'], sc * K' = L ^ k * N' → L ^ k ∣ sc → Odd (sc / L ^ k) →
      3 * sc + L ^ k ≤ L ^ k * N' → 4 * L ^ k < sc → M₀ * ((L ^ k : ℕ) : ℝ) ≤ sc →
      ∀ (q : ℝ) (B : CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℝ)
        (f : (Fin 3 → ZMod K') → (Fin 3 → ZMod (L ^ k * N')) → ℝ) (δ : ℝ), 0 ≤ δ →
      δ * ((L ^ k : ℕ) : ℝ) ≤ cδ →
      (∀ j x ν, x ∈ cubeSites sc K' (cubeNeighbours j) →
        |q * B (linkEquiv (x, ν)) - (f j (x + Pi.single ν 1) - f j x)| ≤ δ) →
      ∀ (c : CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℂ)
        (P : Finset (Fin 3 → ZMod N')) (ε θ h 𝔦 : ℝ), 0 ≤ ε → 0 ≤ θ → 0 ≤ h → θ * h ≤ 8 →
        𝔦 ≤ 1 / 4 →
      (∀ x, bondChargeC (ZMod.torusCast (L ^ k * N')) c x (Fin.last 3) ≠ 0 →
        torusBlockIndex (L ^ k) N' (siteCast rfl x.1) ∈ P ∧
          torusBlockIndex (L ^ k) N'
            (siteCast rfl (chamberNeighbor (ZMod.torusCast (L ^ k * N')) x (Fin.last 3)).1) ∈
            P) →
      (∀ x, ‖bondChargeC (ZMod.torusCast (L ^ k * N')) c x (Fin.last 3)‖ ≤
        ((L ^ k : ℕ) : ℝ)⁻¹ * ε) →
      (∀ (r : SignedPerm (Fin 3)) (α : Fin 2 ⊕ Fin 2),
        ∑ α', ‖bondHopping chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ r (Fin.last 3) α α'‖ ≤ h) →
      ∀ (U : ℂ → (Fin 3 → ZMod (L ^ k * N')) → ℂˣ) (d : (Fin 3 → ZMod (L ^ k * N')) → ℂ),
      (∀ r x, (U r x : ℂ) = Complex.exp (r * d x)) →
      (∀ x, ‖d x‖ ≤
        3 / 2 * ε * (if torusBlockIndex (L ^ k) N' (siteCast rfl x) ∈ P then 1 else 0)) →
      0 < μ →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x,
        bondChargeC (ZMod.torusCast (L ^ k * N')) c x (Fin.last 3) ≠ 0 →
        ‖bondPhaseC (ZMod.torusCast (L ^ k * N'))
          (fun l ↦ expLinkC q (fun b ↦ (B b : ℂ)) l * Complex.exp (t * c l)) x
          (Fin.last 3)‖ ≤ θ) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x,
        ‖(((nestedPhase (ZMod.torusCast (L ^ k * N')) q (fun b ↦ (B b : ℂ))) * U t) x : ℂ)‖ ≤
          Real.exp (3 * 𝔦 / 2)) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x,
        ‖(((((nestedPhase (ZMod.torusCast (L ^ k * N')) q (fun b ↦ (B b : ℂ))) * U t) x)⁻¹ :
          ℂˣ) : ℂ)‖ ≤
          Real.exp (3 * 𝔦 / 2)) →
      146 * ε * 𝒮 ≤ 1 / 2 → ∀ bm μm : ℝ, 0 < bm → bm ≤ blockPenaltyCoeff L k → 0 < μm →
      μm ≤ μ → ∀ T ∈ Set.Icc (0 : ℝ) 1,
      ‖(coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (expLinkC q (fun b ↦ (B b : ℂ)))
          (nestedPhase (ZMod.torusCast (L ^ k * N')) q (fun b ↦ (B b : ℂ))))⁻¹ *
        (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (fun l ↦ expLinkC q (fun b ↦ (B b : ℂ)) l * Complex.exp (T * c l))
          ((nestedPhase (ZMod.torusCast (L ^ k * N')) q (fun b ↦ (B b : ℂ))) * U T) -
        coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (expLinkC q (fun b ↦ (B b : ℂ)))
          (nestedPhase (ZMod.torusCast (L ^ k * N')) q (fun b ↦ (B b : ℂ))))‖ ≤
        2 * (bm⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * ε ∧
      traceNorm ((coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (expLinkC q (fun b ↦ (B b : ℂ)))
          (nestedPhase (ZMod.torusCast (L ^ k * N')) q (fun b ↦ (B b : ℂ))))⁻¹ *
        (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (fun l ↦ expLinkC q (fun b ↦ (B b : ℂ)) l * Complex.exp (T * c l))
          ((nestedPhase (ZMod.torusCast (L ^ k * N')) q (fun b ↦ (B b : ℂ))) * U T) -
        coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (expLinkC q (fun b ↦ (B b : ℂ)))
          (nestedPhase (ZMod.torusCast (L ^ k * N')) q (fun b ↦ (B b : ℂ))))) ≤
        4 * (bm⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * ε * #P := by
  obtain ⟨ϑ, -, 𝒮, h𝒮, M₀, cδ, hcδ, H⟩ :=
    exists_blockMajorantNorm_inv_blockedOperatorC_window_nestedPhase_le hρ
  refine ⟨𝒮, h𝒮, M₀, cδ, hcδ, fun L _ hL hL1 k hk N' _ μ hμ0 hμ1 sc K' _ hNK hdvd hodd hN3 h4 hM
    q B f δ hδ hδℓ hB c P ε θ h 𝔦 hε hθ hh hθh h𝔦 hcP hcε hhop U d hU hd hμ hz hψ hψ' hsmall
    bm μm hbm0 hbm hμm0 hμm T hT ↦ ?_⟩
  obtain ⟨hF, -, hS⟩ := H L hL hL1 k hk N' μ hμ0 hμ1 sc K' hNK hdvd hodd hN3 h4 hM q B f δ hδ
    hδℓ hB
  have hzB : expLinkC q (fun b ↦ (B b : ℂ)) = fun l ↦ ((Circle.exp (q * B l) : Circle) : ℂ) := by
    funext l
    rw [Circle.coe_exp]
    simp only [expLinkC]
    congr 1
    push_cast
    ring
  have hψu : ∀ x,
      ‖(nestedPhase (ZMod.torusCast (L ^ k * N')) q (fun b ↦ (B b : ℂ)) x : ℂ)‖ = 1 := by
    intro x
    obtain ⟨r, hr⟩ : ∃ r : ℝ, nestedPhaseMap (ZMod.torusCast (L ^ k * N')) L k ZMod.torusLift
        (fun b ↦ (B b : ℂ)) (x, 1) = (r : ℂ) := ⟨_, nestedPhaseMap_ofReal _ _ _ _ _ _⟩
    rw [nestedPhase, coe_expPhaseC, hr,
      show Complex.I * (q : ℂ) * (r : ℂ) = Complex.I * ((q * r : ℝ) : ℂ) by push_cast; ring]
    exact Complex.norm_exp_I_mul_ofReal _
  have hL1' : (1 : ℝ) < L := by exact_mod_cast hL1
  have hη : (0 : ℝ) < ((L ^ k : ℕ) : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast pow_pos (NeZero.pos L) k)
  have hb1 : blockPenaltyCoeff (L : ℝ) k ≤ 1 := blockPenaltyCoeff_le_one hL1' hk
  have hb0 : (0 : ℝ) < blockPenaltyCoeff (L : ℝ) k := by
    have hbm' := sub_le_blockPenaltyCoeff hL1' hk
    have h1 : (L : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hL1'
    linarith
  rw [hzB] at hF hS hz ⊢
  have hD := (norm_inv_coarseOperatorC_le_of_circle (ZMod.torusCast (L ^ k * N')) chamberGamma
    ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
    isHermitian_chamberGamma hρ.le (fun i ↦ (standardWeights_pos i).le)
    sum_smul_bondDirection_standard hη hb0 hμ (N := (L ^ k) ^ 3)
    (pow_ne_zero 3 (pow_ne_zero k (NeZero.ne L)))
    (fun e ↦ card_filter_torusBlockIndex_siteCast (L ^ k) rfl e) (fun l ↦ Circle.exp (q * B l))
    _ hψu hF hbm0 hbm hμm0 hμm).2
  exact insertionBounds_coarseOperatorC_of_terminalInput (ZMod.torusCast (L ^ k * N'))
    chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
    sum_smul_bondDirection_standard hη hb0.le hb1
    (nbr := fun z z' : Fin 3 → ZMod N' ↦ ∃ ν, z' = z + Pi.single ν 1 ∨ z = z' + Pi.single ν 1)
    (fun x ↦ by
      simpa only [siteCast_rfl] using
        torusBlockIndex_chamberNeighbor_last (fun ν ↦ ZMod.torusCast_single _ ν) x)
    card_filter_faceNeighbour_le card_filter_faceNeighbour_le' (ω := fun _ _ ↦ (1 : ℝ≥0))
    (fun _ _ ↦ le_rfl) (fun _ ↦ le_rfl) (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by rw [NNReal.coe_one]; exact Real.one_le_exp zero_le_one) (by simp) hε hθ hh hθh
    h𝔦 hcP hcε hhop (nestedPhase (ZMod.torusCast (L ^ k * N')) q (fun b ↦ (B b : ℂ))) d hU hd hz
    hψ hψ' h𝒮 hF hS hsmall hD hT

end AbelianGauge
