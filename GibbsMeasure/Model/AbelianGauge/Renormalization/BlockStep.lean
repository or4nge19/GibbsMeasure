/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalDensity
public import GibbsMeasure.Model.ChamberDirac.BlockComposition
public import GibbsMeasure.Model.ChamberDirac.BlockScaling

/-!
# The next quadratic density of the chamber block step

[NL1, §3.2] at complex connections, on the chamber operators of
`Renormalization/Reconstruction` and `Renormalization/TerminalDensity`. At level `k` the fine
chamber sites `X × SignedPerm` are blocked by a partition `β : X → B` of the photon sites into
blocks of `N` sites, with complex phases `ψ`, mesh `η`, penalty `b` and reference mass `μ`: the
blocked operator `F_∞ = blockedOperatorC`, the field map `H_k = meanFieldC` and the coarse operator
`D_k = coarseOperatorC`. The next block step averages the unit sites `B` over the blocks of a
partition `π : B → B'`, with phases `χ` and penalty `b_L`:
`K_k = D_k + b_L 𝒜♯𝒜` (`ChamberDirac.terminalFineMaps`), `D⁰_{k+1} = b_L - b_L² 𝒜 K_k⁻¹ 𝒜♯`.

In lattice units the outgoing chamber lattice is the incoming one; the outgoing level has the
composed partition `π ∘ β`, the composed phases `x ↦ χ(β x) ψ(x)` (the phase cocycle), the mesh
`η / L`, the mass `L μ` and the penalty `L b̄`, `b̄ = b b_L / (b + b_L)` (`b̄ = b_{k+1}/L` for the
penalties of the flow, `ChamberDirac.blockPenalty_comp`). The scaling `R_L` of [NL1] is the factor
`L⁻¹` of the fields.

* `isUnit_det_blockedOperatorC_succ`: the outgoing blocked operator is invertible whenever
  `F_∞` and `K_k` are ([NL1, eq:rg-step-fine-scaling]; no invertibility of `D_B + μ`);
* `terminalCoarseMaps_coarseOperatorC` ([NL1, eq:rg-step-coarse-scaling]):
  `D⁰_{k+1}(B) = L⁻¹ D_{k+1}(B')`;
* `meanFieldC_mul_terminalFieldMaps_coarseOperatorC` ([NL1, eq:rg-step-coarse-scaling],
  eq:rg-step-induced-fields): `H_k(B) (b_L Γ_k 𝒜♯) = H_{k+1}(B')`, so the field of the incoming
  level at the mean field of the outgoing generators is the outgoing field.

## References

* [NL1] *Nonlinear renormalization step* (`NLM1.tex` of the paper host), §3.2.
-/

@[expose] public section

noncomputable section

open Finset Matrix

namespace Matrix

/-- The chamber operator of the outgoing level is `L` times that of the incoming level:
`(η / L)⁻¹ D + L μ = L (η⁻¹ D + μ)`. -/
theorem inv_smul_add_smul_one_succ {ι : Type*} [Fintype ι] [DecidableEq ι] {η μ L : ℝ}
    (hL : L ≠ 0) (S : Matrix ι ι ℂ) :
    (((η / L : ℝ) : ℂ))⁻¹ • S + ((L * μ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) =
      (L : ℂ) • ((η : ℂ)⁻¹ • S + (μ : ℂ) • 1) := by
  have hL' : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hL
  push_cast
  rw [smul_add, smul_smul, smul_smul, inv_div, div_eq_mul_inv, mul_comm (L : ℂ)]

end Matrix

namespace AffineSignedPerm

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ : ℝ) {B B' : Type*} [DecidableEq B] [Fintype B] [DecidableEq B']
  [Fintype B'] (β : X → B) (π : B → B') (η b bL μ L : ℝ)
  (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) (ψ : X → ℂˣ) (χ : B → ℂˣ)

omit [AddCommGroup X] [DecidableEq X] [Fintype B] in
/-- Blocks of `N` photon sites have `N |SignedPerm|` chamber sites. -/
theorem card_filter_chamber_eq {N : ℕ} (hN : ∀ e, #{x | β x = e} = N) (e : B) :
    #{v : X × SignedPerm (Fin (n + 1)) | β v.1 = e} =
      N * Fintype.card (SignedPerm (Fin (n + 1))) := by
  have h : ({v : X × SignedPerm (Fin (n + 1)) | β v.1 = e} : Finset _) =
      ({x | β x = e} : Finset X) ×ˢ univ := by
    ext v
    simp
  rw [h, card_product, hN, card_univ]

omit [AddCommGroup X] [DecidableEq X] [Fintype B'] in
/-- The composed averages of the chamber sites. -/
theorem blockAverageUnits_mul_blockAverageUnits_chamber {N : ℕ}
    (hN : ∀ e, #{x | β x = e} = N) :
    blockAverageUnits (s := s) π χ *
        blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
          (fun v ↦ ψ v.1) =
      blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ (π ∘ β) v.1)
        (fun v ↦ χ (β v.1) * ψ v.1) :=
  blockAverageUnits_mul_blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
    (fun v ↦ ψ v.1) (card_filter_chamber_eq β hN) π χ

omit [AddCommGroup X] [DecidableEq X] [Fintype X] [Fintype B'] in
/-- The composed reverses of the chamber sites. -/
theorem blockLiftUnits_mul_blockLiftUnits_chamber :
    blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ ψ v.1) *
        blockLiftUnits (s := s) π χ =
      blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ (π ∘ β) v.1)
        (fun v ↦ χ (β v.1) * ψ v.1) :=
  blockLiftUnits_mul_blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
    (fun v ↦ ψ v.1) π χ

variable {p γ w ρ β π η b bL μ L z ψ χ}

/-- The incoming coarse operator with the second penalty is the first Schur complement
`K_k = D_k + b_L 𝒜♯𝒜`. -/
theorem blockedOperatorC_succ_eq (hL : L ≠ 0) {N : ℕ}
    (hN : ∀ e, #{x | β x = e} = N) :
    blockedOperatorC p γ w ρ (π ∘ β) (η / L) (L * (b * bL / (b + bL))) (L * μ) z
        (fun x ↦ χ (β x) * ψ x) =
      (L : ℂ) • ChamberDirac.terminalFineMaps ((η : ℂ)⁻¹ • ∑ i, bondDifferenceC p γ w ρ z i +
        (μ : ℂ) • 1)
        (blockAverageUnits (s := s) π χ *
          blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
            (fun v ↦ ψ v.1))
        (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ ψ v.1) *
          blockLiftUnits (s := s) π χ) (b * bL / (b + bL)) := by
  rw [blockedOperatorC, Matrix.inv_smul_add_smul_one_succ hL,
    blockAverageUnits_mul_blockAverageUnits_chamber β π ψ χ hN,
    blockLiftUnits_mul_blockLiftUnits_chamber, ChamberDirac.terminalFineMaps_smul]

/-- **The outgoing blocked operator is invertible** ([NL1, eq:rg-step-fine-scaling]) whenever the
incoming blocked operator `F_∞` and the first Schur complement `K_k = D_k + b_L 𝒜♯𝒜` are. -/
theorem isUnit_det_blockedOperatorC_succ (hL : L ≠ 0) (hb : b ≠ 0) (hbL : b + bL ≠ 0) {N : ℕ}
    (hN : ∀ e, #{x | β x = e} = N) (hπ : Function.Surjective π)
    (hF : IsUnit (blockedOperatorC p γ w ρ β η b μ z ψ).det)
    (hK : IsUnit (ChamberDirac.terminalFineMaps (coarseOperatorC p γ w ρ β η b μ z ψ)
      (blockAverageUnits (s := s) π χ) (blockLiftUnits (s := s) π χ) bL).det) :
    IsUnit (blockedOperatorC p γ w ρ (π ∘ β) (η / L) (L * (b * bL / (b + bL))) (L * μ) z
      (fun x ↦ χ (β x) * ψ x)).det := by
  rw [blockedOperatorC_succ_eq hL hN, det_smul]
  refine (IsUnit.pow _ (Complex.ofReal_ne_zero.2 hL).isUnit).mul ?_
  exact ChamberDirac.isUnit_det_terminalFineMaps_comp hb hbL
    (blockAverageUnits_mul_blockLiftUnits (s := s) π χ hπ) hF hK

/-- **The coarse operators of two levels** ([NL1, eq:rg-step-coarse-scaling]):
`D⁰_{k+1}(B) = b_L - b_L² 𝒜 K_k⁻¹ 𝒜♯ = L⁻¹ D_{k+1}(B')`. -/
theorem terminalCoarseMaps_coarseOperatorC (hL : L ≠ 0) (hb : b ≠ 0) (hbL : b + bL ≠ 0)
    {N : ℕ} (hN : ∀ e, #{x | β x = e} = N) (hπ : Function.Surjective π)
    (hF : IsUnit (blockedOperatorC p γ w ρ β η b μ z ψ).det)
    (hK : IsUnit (ChamberDirac.terminalFineMaps (coarseOperatorC p γ w ρ β η b μ z ψ)
      (blockAverageUnits (s := s) π χ) (blockLiftUnits (s := s) π χ) bL).det) :
    ChamberDirac.terminalCoarseMaps (coarseOperatorC p γ w ρ β η b μ z ψ)
        (blockAverageUnits (s := s) π χ) (blockLiftUnits (s := s) π χ) bL =
      (L : ℂ)⁻¹ • coarseOperatorC p γ w ρ (π ∘ β) (η / L) (L * (b * bL / (b + bL))) (L * μ) z
        (fun x ↦ χ (β x) * ψ x) := by
  have hL' : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hL
  rw [coarseOperatorC, ChamberDirac.terminalCoarseMaps_terminalCoarseMaps hb hbL
    (blockAverageUnits_mul_blockLiftUnits (s := s) π χ hπ) hF hK, coarseOperatorC,
    Matrix.inv_smul_add_smul_one_succ hL, ChamberDirac.terminalCoarseMaps_smul _ _ _ _ _ hL,
    ← blockAverageUnits_mul_blockAverageUnits_chamber β π ψ χ hN,
    ← blockLiftUnits_mul_blockLiftUnits_chamber, smul_smul, inv_mul_cancel₀ hL', one_smul]

/-- **The field maps of two levels** ([NL1, eq:rg-step-coarse-scaling],
eq:rg-step-induced-fields): `H_k(B) (b_L Γ_k 𝒜♯) = H_{k+1}(B')`. -/
theorem meanFieldC_mul_terminalFieldMaps_coarseOperatorC (hL : L ≠ 0) (hb : b ≠ 0)
    (hbL : b + bL ≠ 0) {N : ℕ} (hN : ∀ e, #{x | β x = e} = N) (hπ : Function.Surjective π)
    (hF : IsUnit (blockedOperatorC p γ w ρ β η b μ z ψ).det)
    (hK : IsUnit (ChamberDirac.terminalFineMaps (coarseOperatorC p γ w ρ β η b μ z ψ)
      (blockAverageUnits (s := s) π χ) (blockLiftUnits (s := s) π χ) bL).det) :
    meanFieldC p γ w ρ β η b μ z ψ * ChamberDirac.terminalFieldMaps
        (coarseOperatorC p γ w ρ β η b μ z ψ) (blockAverageUnits (s := s) π χ)
        (blockLiftUnits (s := s) π χ) bL =
      meanFieldC p γ w ρ (π ∘ β) (η / L) (L * (b * bL / (b + bL))) (L * μ) z
        (fun x ↦ χ (β x) * ψ x) := by
  rw [meanFieldC, coarseOperatorC, ChamberDirac.terminalFieldMaps_mul_terminalFieldMaps hb hbL
    (blockAverageUnits_mul_blockLiftUnits (s := s) π χ hπ) hF hK, meanFieldC,
    Matrix.inv_smul_add_smul_one_succ hL, ChamberDirac.terminalFieldMaps_smul _ _ _ _ _ hL,
    ← blockAverageUnits_mul_blockAverageUnits_chamber β π ψ χ hN,
    ← blockLiftUnits_mul_blockLiftUnits_chamber]

end AffineSignedPerm
