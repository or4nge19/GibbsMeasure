/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalInputWindow
public import GibbsMeasure.Model.AbelianGauge.Renormalization.NestedPhaseNearGauge
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoarseTwistDeriv
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelOperators

/-!
# The terminal input at a real connection of the window, the phases read off the connection

QED3.tex 31a47c5 eq:interacting-terminal-input (l.17409–17413) for the terminal operator
`F_*(A) = D_A + μ_* + b_* J P_*(A) J^*` (l.17311–17319) whose averaging phases are those of the
connection, `φ_A = e^{i e_* η_* τ_{k_*} A}` (l.17329–17331): at the lattice-unit field `B = η_* A`
and the charge `q = e_*`, the links `e^{iqB}` (`AffineSignedPerm.expLinkC`) and the phases
`AffineSignedPerm.nestedPhase` of `B`. The only closeness hypothesis is the print's: on the cube
neighbourhood of every cube, `q B` is within `δ` of a gradient `d f_j` (`A = B + dλ` on the cube
enlargements, l.7213–7224). The closeness of the phases to `e^{i f_j}` times a block constant,
a hypothesis of `exists_blockMajorantNorm_inv_blockedOperatorC_window_le`, is derived
(`AffineSignedPerm.norm_nestedPhase_sub_gauge_le`).

WEAKER than the print, first: `ϑ`, `𝒮`, `M₀`, `c_δ` existential (not the calibrated `C^F`,
`𝒮 = C^F (24/γ^F)³`, l.17382–17386, l.17440); the entry `S_*` only; real connections (`U(1)`)
only; the carrier's window (`sc K' = L^k N'`, `L^k ∣ sc`, `sc/L^k` odd, `3 sc + L^k ≤ L^k N'`,
`4 L^k < sc`, `sc ≥ M₀ L^k`) for `ℓ_* > 2M + 2`, `γ^F M ≥ 16` (l.17306–17307); the closeness on
the `3 × 3 × 3` cube neighbourhoods for the print's `3M` enlargements.

* `exists_blockMajorantNorm_inv_blockedOperatorC_window_nestedPhase_le`: the statement.
* `exists_blockMajorantNorm_inv_blockedOperatorC_window_nestedPhase_small_le`: a WITNESS of its
  closeness hypothesis, every small real field.
* `exists_norm_tsum_trace_log_coarseOperatorC_window_nestedPhase`:
  `AffineSignedPerm.norm_tsum_trace_log_coarseOperatorC_le_of_terminalInput` at a real connection
  with the print's phases, `hF` and `hS` discharged.

## References

* QED3.tex 31a47c5: l.7213–7224, l.17306–17342, l.17409–17413, l.17440, l.18169–18235.
-/

@[expose] public section

noncomputable section

open Finset Matrix ChamberDirac AffineSignedPerm LatticeGauge LatticeGauge.Abelian CubicalCell
open AbelianGauge.Extraction
open scoped NNReal

namespace AbelianGauge

/-- **eq:interacting-terminal-input at a real connection of the walk window, the averaging phases
read off the connection** (QED3.tex 31a47c5 l.17409–17413 with l.17311–17319, l.17329–17331 and
the domain l.7213–7224). WEAKER than the print, first: `ϑ`, `𝒮`, `M₀`, `c_δ` existential (not the
calibrated `C^F`, `𝒮 = C^F (24/γ^F)³`, l.17440); the entry `S_*` only; real connections only;
the carrier's window for l.17306–17307; the closeness on the cube neighbourhoods. At the source's
chamber data with `ρ > 0`, for odd `L > 1`, `k ≥ 1`, every `N'`, mass `0 ≤ μ ≤ 1`, a window
`sc K' = L^k N'` with `sc ≥ M₀ L^k`, every charge `q` and every real field `B` on the links of
`(ℤ/L^k N')³` such that on the cube neighbourhood of every cube `j` the field `q B` is within
`δ ≤ c_δ L^{-k}` of the gradient of a real `f_j`: the physical blocked operator
`F_k(e^{iqB}, e^{iqτ_k B})` is invertible, `‖F_k⁻¹‖_{e^{(ϑ/2) d₁}} ≤ 𝒮` and `‖F_k⁻¹‖ ≤ 𝒮` in the
block Schur norm of weight one (the premise `hS` of the response chain). The constants are chosen
before `L`, `k`, `N'`, the mass, the window, the charge and the connection. -/
theorem exists_blockMajorantNorm_inv_blockedOperatorC_window_nestedPhase_le {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ M₀ : ℝ, ∃ cδ : ℝ, 0 < cδ ∧
      ∀ (L : ℕ) [NeZero L], Odd L → 1 < L → ∀ k : ℕ, 1 ≤ k → ∀ (N' : ℕ) [NeZero N'],
      ∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 →
      ∀ (sc K' : ℕ) [NeZero K'], sc * K' = L ^ k * N' → L ^ k ∣ sc → Odd (sc / L ^ k) →
      3 * sc + L ^ k ≤ L ^ k * N' → 4 * L ^ k < sc → M₀ * ((L ^ k : ℕ) : ℝ) ≤ sc →
      ∀ (q : ℝ) (B : CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℝ)
        (f : (Fin 3 → ZMod K') → (Fin 3 → ZMod (L ^ k * N')) → ℝ) (δ : ℝ), 0 ≤ δ →
      δ * ((L ^ k : ℕ) : ℝ) ≤ cδ →
      (∀ j x ν, x ∈ cubeSites sc K' (cubeNeighbours j) →
        |q * B (linkEquiv (x, ν)) - (f j (x + Pi.single ν 1) - f j x)| ≤ δ) →
      IsUnit (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (expLinkC q (fun l ↦ (B l : ℂ)))
          (nestedPhase (ZMod.torusCast (L ^ k * N')) q (fun l ↦ (B l : ℂ)))).det ∧
      (blockMajorantNorm (expWeight (ϑ / 2) torusDist)
          (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
            torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
          (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
            torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
          (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (expLinkC q (fun l ↦ (B l : ℂ)))
            (nestedPhase (ZMod.torusCast (L ^ k * N')) q (fun l ↦ (B l : ℂ))))⁻¹ : ℝ) ≤ 𝒮 ∧
      (blockMajorantNorm (fun _ _ ↦ (1 : ℝ≥0))
          (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
            torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
          (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
            torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
          (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (expLinkC q (fun l ↦ (B l : ℂ)))
            (nestedPhase (ZMod.torusCast (L ^ k * N')) q (fun l ↦ (B l : ℂ))))⁻¹ : ℝ) ≤ 𝒮 := by
  obtain ⟨ϑ, hϑ, 𝒮, h𝒮, M₀, cδ, hcδ, H⟩ :=
    exists_blockMajorantNorm_inv_blockedOperatorC_window_le hρ
  refine ⟨ϑ, hϑ, 𝒮, h𝒮, M₀, cδ / 3, by positivity, fun L _ hL hL1 k hk N' _ μ hμ hμ1 sc K' _ hNK
    hdvd hodd hN3 h4 hM q B f δ hδ hδℓ hB ↦ ?_⟩
  have hz : expLinkC q (fun l ↦ (B l : ℂ)) = fun l ↦ ((Circle.exp (q * B l) : Circle) : ℂ) := by
    funext l
    rw [Circle.coe_exp]
    simp only [expLinkC]
    congr 1
    push_cast
    ring
  have hreal : ∀ x : Fin 3 → ZMod (L ^ k * N'), ∃ r : ℝ,
      nestedPhaseMap (ZMod.torusCast (L ^ k * N')) L k ZMod.torusLift (fun l ↦ (B l : ℂ)) (x, 1) =
        (r : ℂ) := fun x ↦ ⟨_, nestedPhaseMap_ofReal _ _ _ _ _ _⟩
  choose r hr using hreal
  have hψ : ∀ x, nestedPhase (ZMod.torusCast (L ^ k * N')) q (fun l ↦ (B l : ℂ)) x =
      Circle.toUnits (Circle.exp (q * r x)) := fun x ↦ Units.ext (by
    rw [Circle.toUnits_apply, Units.val_mk0, Circle.coe_exp, nestedPhase, coe_expPhaseC, hr x]
    congr 1
    push_cast
    ring)
  have hδ3 : 0 ≤ 3 * δ := by linarith
  have hδℓ3 : 3 * δ * ((L ^ k : ℕ) : ℝ) ≤ cδ := by linarith
  rw [hz, funext hψ]
  refine H L hL hL1 k hk N' μ hμ hμ1 sc K' hNK hdvd hodd hN3 h4 hM (fun l ↦ Circle.exp (q * B l))
    (fun x ↦ Circle.exp (q * r x)) (fun j y ↦ Circle.exp (f j y)) (3 * δ) hδ3 hδℓ3
    (fun j x ν hx ↦ ?_)
    (fun j ↦ ⟨fun y ↦ (Circle.exp (f j (torusBlockCenter (L ^ k) N' y)))⁻¹, fun x hx ↦ ?_⟩)
  · have h1 := norm_expLinkC_sub_gaugeLinkField_le (ZMod.torusCast (L ^ k * N')) q B (f j) x ν
    rw [ZMod.torusCast_single, hz] at h1
    exact h1.trans ((hB j x ν hx).trans (by linarith))
  · have h1 := norm_nestedPhase_sub_gauge_le hL hdvd q B (f j) _ (hB j) hx
    rw [hψ x, Circle.toUnits_apply, Units.val_mk0] at h1
    refine h1.trans_eq ?_
    push_cast
    ring

/-- **The closeness hypothesis of
`exists_blockMajorantNorm_inv_blockedOperatorC_window_nestedPhase_le` is met by every small real
field** (a WITNESS; QED3.tex 31a47c5 l.7213–7224 at `λ = 0`): with `f_j = 0` and
`δ = c_δ L^{-k}`, every real field with `|q B| ≤ c_δ L^{-k}` on every link (a constant field, for
example, which is not a pure gauge when its holonomy is nontrivial) gives the conclusions on every
window, with the print's phases `e^{iqτ_k B}`. WEAKER than the print as that statement. NOT SHOWN:
that the window hypotheses are met (that is
`exists_blockMajorantNorm_inv_blockedOperatorC_window_gauge_le`); fields near a pure gauge only
cube by cube; the calibrated constants. -/
theorem exists_blockMajorantNorm_inv_blockedOperatorC_window_nestedPhase_small_le {ρ : ℝ}
    (hρ : 0 < ρ) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ M₀ : ℝ, ∃ cδ : ℝ, 0 < cδ ∧
      ∀ (L : ℕ) [NeZero L], Odd L → 1 < L → ∀ k : ℕ, 1 ≤ k → ∀ (N' : ℕ) [NeZero N'],
      ∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 →
      ∀ (sc K' : ℕ) [NeZero K'], sc * K' = L ^ k * N' → L ^ k ∣ sc → Odd (sc / L ^ k) →
      3 * sc + L ^ k ≤ L ^ k * N' → 4 * L ^ k < sc → M₀ * ((L ^ k : ℕ) : ℝ) ≤ sc →
      ∀ (q : ℝ) (B : CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℝ),
      (∀ l, |q * B l| ≤ cδ / ((L ^ k : ℕ) : ℝ)) →
      IsUnit (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (expLinkC q (fun l ↦ (B l : ℂ)))
          (nestedPhase (ZMod.torusCast (L ^ k * N')) q (fun l ↦ (B l : ℂ)))).det ∧
      (blockMajorantNorm (expWeight (ϑ / 2) torusDist)
          (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
            torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
          (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
            torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
          (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (expLinkC q (fun l ↦ (B l : ℂ)))
            (nestedPhase (ZMod.torusCast (L ^ k * N')) q (fun l ↦ (B l : ℂ))))⁻¹ : ℝ) ≤ 𝒮 ∧
      (blockMajorantNorm (fun _ _ ↦ (1 : ℝ≥0))
          (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
            torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
          (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
            torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
          (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (expLinkC q (fun l ↦ (B l : ℂ)))
            (nestedPhase (ZMod.torusCast (L ^ k * N')) q (fun l ↦ (B l : ℂ))))⁻¹ : ℝ) ≤ 𝒮 := by
  obtain ⟨ϑ, hϑ, 𝒮, h𝒮, M₀, cδ, hcδ, H⟩ :=
    exists_blockMajorantNorm_inv_blockedOperatorC_window_nestedPhase_le hρ
  refine ⟨ϑ, hϑ, 𝒮, h𝒮, M₀, cδ, hcδ, fun L _ hL hL1 k hk N' _ μ hμ hμ1 sc K' _ hNK hdvd hodd hN3
    h4 hM q B hB ↦ ?_⟩
  have hLk' : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos (NeZero.pos L) k
  refine H L hL hL1 k hk N' μ hμ hμ1 sc K' hNK hdvd hodd hN3 h4 hM q B (fun _ _ ↦ 0)
    (cδ / ((L ^ k : ℕ) : ℝ)) (div_nonneg hcδ.le hLk'.le) (by rw [div_mul_cancel₀ _ hLk'.ne'])
    fun j x ν _ ↦ ?_
  simpa only [sub_self, sub_zero] using hB (linkEquiv (x, ν))

/-- **`|g_D^0| ≤ B_1` at a real connection of the walk window, the averaging phases read off the
connection and the terminal input discharged**
(`AffineSignedPerm.norm_tsum_trace_log_coarseOperatorC_le_of_terminalInput` at the source's
chamber data, at the links `e^{iqB}` and the print's phases `e^{iqτ_k B}`, with `hF`, `hS` from
`exists_blockMajorantNorm_inv_blockedOperatorC_window_nestedPhase_le` at the weight one; QED3.tex
31a47c5 eq:interacting-free-coarse-log l.18169–18172, `B_1` l.18180, condition l.18190, proof
l.18220–18235, with eq:interacting-terminal-input l.17409–17413 and the phases l.17329–17331).
WEAKER than the print, first: `C_K' = 1328 𝒮²` for the proof's `C_K`; `𝒮`, `M₀`, `c_δ`
existential (not the calibrated constants, l.17440); real connections only; the carrier's window
for l.17306–17307; the only closeness is the print's additive one, `q B` within `δ` of a gradient
on the cube neighbourhood of every cube (l.7213–7224); the curve data, `146 ε 𝒮 ≤ 1/2`, `0 < μ`
and `2 g_1 C_K' x ≤ 1/2` are hypotheses, as in the original. The constants are chosen before `L`,
`k`, `N'`, the mass, the window, the charge, the connection and the curve. For `T ∈ [0, 1]` the
trace of the logarithmic series of `X(T)` has modulus at most `16 g_1 C_K' p x`
(`g_1 = b₋⁻¹ + 4/μ₋`) and exponential `det D_k(T) / det D_k(0)`. -/
theorem exists_norm_tsum_trace_log_coarseOperatorC_window_nestedPhase {ρ : ℝ} (hρ : 0 < ρ) :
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
      μm ≤ μ → ∀ T ∈ Set.Icc (0 : ℝ) 1, ∀ p₀ xr : ℝ, (#P : ℝ) ≤ p₀ → ε ≤ xr →
      2 * (bm⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * xr ≤ 1 / 2 →
      ‖∑' i : ℕ, (-1) ^ (i + 1) * (((coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N'))
          chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μ (expLinkC q (fun b ↦ (B b : ℂ)))
          (nestedPhase (ZMod.torusCast (L ^ k * N')) q (fun b ↦ (B b : ℂ))))⁻¹ *
        (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (fun l ↦ expLinkC q (fun b ↦ (B b : ℂ)) l * Complex.exp (T * c l))
          ((nestedPhase (ZMod.torusCast (L ^ k * N')) q (fun b ↦ (B b : ℂ))) * U T) -
        coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (expLinkC q (fun b ↦ (B b : ℂ)))
          (nestedPhase (ZMod.torusCast (L ^ k * N')) q (fun b ↦ (B b : ℂ))))) ^ i).trace / i‖ ≤
        16 * (bm⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * p₀ * xr ∧
      Complex.exp
          (∑' i : ℕ, (-1) ^ (i + 1) * (((coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N'))
          chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μ (expLinkC q (fun b ↦ (B b : ℂ)))
          (nestedPhase (ZMod.torusCast (L ^ k * N')) q (fun b ↦ (B b : ℂ))))⁻¹ *
        (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (fun l ↦ expLinkC q (fun b ↦ (B b : ℂ)) l * Complex.exp (T * c l))
          ((nestedPhase (ZMod.torusCast (L ^ k * N')) q (fun b ↦ (B b : ℂ))) * U T) -
        coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (expLinkC q (fun b ↦ (B b : ℂ)))
          (nestedPhase (ZMod.torusCast (L ^ k * N')) q (fun b ↦ (B b : ℂ))))) ^ i).trace / i) =
        (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (fun l ↦ expLinkC q (fun b ↦ (B b : ℂ)) l * Complex.exp (T * c l))
          ((nestedPhase (ZMod.torusCast (L ^ k * N')) q (fun b ↦ (B b : ℂ))) * U T)).det /
          (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (expLinkC q (fun b ↦ (B b : ℂ)))
          (nestedPhase (ZMod.torusCast (L ^ k * N')) q (fun b ↦ (B b : ℂ)))).det := by
  obtain ⟨ϑ, -, 𝒮, h𝒮, M₀, cδ, hcδ, H⟩ :=
    exists_blockMajorantNorm_inv_blockedOperatorC_window_nestedPhase_le hρ
  refine ⟨𝒮, h𝒮, M₀, cδ, hcδ, fun L _ hL hL1 k hk N' _ μ hμ0 hμ1 sc K' _ hNK hdvd hodd hN3 h4 hM
    q B f δ hδ hδℓ hB c P ε θ h 𝔦 hε hθ hh hθh h𝔦 hcP hcε hhop U d hU hd hμ hz hψ hψ' hsmall
    bm μm hbm0 hbm hμm0 hμm T hT p₀ xr hP hεx hcond ↦ ?_⟩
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
  exact norm_tsum_trace_log_coarseOperatorC_le_of_terminalInput (ZMod.torusCast (L ^ k * N'))
    chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
    isHermitian_chamberGamma hρ.le (fun i ↦ (standardWeights_pos i).le)
    sum_smul_bondDirection_standard hη hb0 hb1
    (nbr := fun z z' : Fin 3 → ZMod N' ↦ ∃ ν, z' = z + Pi.single ν 1 ∨ z = z' + Pi.single ν 1)
    (fun x ↦ by
      simpa only [siteCast_rfl] using
        torusBlockIndex_chamberNeighbor_last (fun ν ↦ ZMod.torusCast_single _ ν) x)
    card_filter_faceNeighbour_le card_filter_faceNeighbour_le' (ω := fun _ _ ↦ (1 : ℝ≥0))
    (fun _ _ ↦ le_rfl) (fun _ ↦ le_rfl) (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by rw [NNReal.coe_one]; exact Real.one_le_exp zero_le_one) (by simp) hε hθ hh hθh
    h𝔦 hcP hcε hhop (nestedPhase (ZMod.torusCast (L ^ k * N')) q (fun b ↦ (B b : ℂ))) d hU hd hμ
    (N := (L ^ k) ^ 3) (pow_ne_zero 3 (pow_ne_zero k (NeZero.ne L)))
    (fun e ↦ card_filter_torusBlockIndex_siteCast (L ^ k) rfl e) (fun l ↦ Circle.exp (q * B l))
    hψu hz hψ hψ' h𝒮 hF hS hsmall hbm0 hbm hμm0 hμm hT hP hεx hcond

end AbelianGauge
