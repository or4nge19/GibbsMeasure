/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.WeakenedFamiliesOneTorus
public import GibbsMeasure.Model.AbelianGauge.Renormalization.BarMeanFieldRows
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepInverseDomain
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepDeterminantQuotient
public import GibbsMeasure.Model.ChamberDirac.WeakenedChargeConjugation

/-!
# The kernel families at full strength on `G̃_k` and at the connections of the step

The proof of thm:rgnl-current-step (QED3.tex 31a47c5 l.12748–12751) opens with "The kernel
families recover their exact operators at full strength: `H_k(1, B) = H_k(B)`,
`Γ_k(1, B) = Γ_k(B)`, and `∑_X M_k(X, B) = b_k - D_k(B)` for `k ≥ 1`" (route step B1 of the
proof of (EX∃)). This file makes B1 a theorem at the data of the step: no premise beyond the
data of the frozen typing.

* `AbelianGauge.weakenedFamilies_one_eq_stepOperators_of_transported`: the full-strength
  identities `chamberWeakenedFamilies_one_eq_of_transported` for any Hermitian Clifford family
  `γ`, balanced weights `w` and involution `Γ` (the spinor data enter only through the bridges);
  a REDUCTION on the three exact values in the transported frame.
* `AbelianGauge.exists_chargeCeiling_chamberWeakenedFamilies_one_eq` (**B1 on `G̃_k`**): for
  `ρ > 0`, odd `L > 1` and `ε > 0` there are a charge ceiling `ē₀ > 0` and a cube threshold `M₀`,
  uniform in the level, as the print needs (l.6250–6252); also uniform in the side `M ≥ M₀`, which
  is more than the print's order, where `M` is fixed before `ē₀`; such that for every charge
  `0 < q ≤ ē₀`, level `k ≥ 1`, side `M` (`L ∣ M`, `M/L` odd, `4 L < M`, `M ≥ M₀`), `K' ≥ 13`,
  printed mass `μ = L^k m₀ ∈ [0, 1]`, polymer labels `X'` and link field `B ∈ G̃_k` (bound
  `q^{-1+ε}`, enlargement `5 M`) the weakened families of lane C9's chain at `t = 1` are the
  operators of the step density at `(linkPhaseC q B, chamberSitePhase L k q B)`:
  `H(1) = meanFieldC`, `H̄(1) = barMeanFieldC` (the barred family `barWeakenedMeanField` at the
  chain's charge conjugation `V = iγ₁`, `V' = -V`), `∑_Z M(Z) = b_k - coarseOperatorC` and
  `Γ(1) = K_k(B)⁻¹`, `K_k = terminalFineMaps D_k 𝒜 𝒜♯ (1/L)`. The three unbarred identities are
  `exists_chargeCeiling_weakenedFamiliesC_one_torus` and the frame change; the barred one is their
  charge-conjugation corollary: `H̄` is the weakened mean field of `(-γᵀ, γ₅ᵀ)` at `-B`
  (`barWeakenedMeanField_eq`), `-B ∈ G̃_k` (`IsLocallyGaugeBounded.neg`), and the step's `H̄_k(B)`
  is `meanFieldC` of `-γᵀ` at the reversed phases (`barMeanFieldC_eq_meanFieldC`).
* `AbelianGauge.exists_chargeCeiling_chamberWeakenedFamilies_one_eq_chamberStep` (**B1 at the
  step connections**, in the frame of route step B4): the four identities at
  `B(ζ) = L^{1/2} H_{k+1}^ph A' + 𝒵(ζ) + 𝒞'_L + A_χ` for every `ζ` in the box and at
  `𝒯 + A_χ = L^{1/2} H_{k+1}^ph A' + 𝒞'_L + A_χ`, for every `A' ∈ Dom_{k+1}`, `𝒞' ∈ 𝔛_{k+1}` and
  character: B1 on `G̃_k` with the membership
  `exists_chargeCeiling_isLocallyGaugeBounded_chamberStepConnection` (at `ζ = 0` for `𝒯 + A_χ`).
* `AbelianGauge.chamberWeakenedFamilies_one_eq_witness`: the hypotheses of B1 on `G̃_k` are
  jointly satisfiable in the printed regime, at a nonzero connection with an antiperiodic
  character (`exists_chamberDeterminantQuotient_data`), where the four identities hold.

## References

* QED3.tex 31a47c5: l.12748–12751 (full strength), l.7745–7768 (eq:local-coarse-families at
  `s = 1`), l.7206–7218 (`G̃_k`), l.10593–10619 (the step connections lie in `G̃_k`).
-/

@[expose] public section

noncomputable section

open Finset Matrix
open scoped Kronecker

namespace AbelianGauge

open Function CubicalCell ChamberDirac AffineSignedPerm Extraction LatticeGauge
  LatticeGauge.Abelian

section Step

variable (L : ℕ) [NeZero L] (k N : ℕ) [NeZero N] {K : ℕ} [NeZero K] {κ' : Type*} [Fintype κ']
  [DecidableEq κ'] (X' : (Fin 3 → ZMod K) → Finset κ') (sc : ℕ) (ρ m₀ q : ℝ)
  (B : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℂ) {s : Type*} [DecidableEq s]
  [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (Γ : Matrix s s ℂ)

/-- **B1 from the transported frame at any spinor data** (QED3.tex 31a47c5 l.12748–12751;
Divergences DEF-CHAMBER-HK-PHASE): `chamberWeakenedFamilies_one_eq_of_transported` for any
family `γ`, balanced weights `w` and matrix `Γ` (used at the barred data `(-γᵀ, γ₅ᵀ)` of the
step). If the weakened families at the torus data of lane C9's chain in the transported frame
(fine phases `e^{iqτ_{k+1} A}`, coarse phases `1`) take the three exact values at `t = 1`, then
at the source phases `(e^{iqτ_k A}, e^{iqτA(z', z)})` they are the step's operators:
`H(1) = H_k(B)`, `∑_X M(X) = b_k - D_k(B)`, `Γ(1) = K_k(B)⁻¹`. REDUCTION on `hH`, `hM`, `hG`; the
frame change is `weakenedFamilies_one_frame`, the identification
`weakenedFamilies_one_eq_meshOperators` with the bridges of `ChamberStepInverseBridge`. -/
theorem weakenedFamilies_one_eq_stepOperators_of_transported
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hL : Odd L) {μ : ℝ}
    (hμ : μ = (L : ℝ) ^ k * m₀)
    (hH : weakenedMeanField γ w ρ
        (ZMod.torusCast (L ^ k * (L * N))) L (L ^ k) (torusBlockIndex (L ^ k) (L * N))
        (m₀ + ρ / 2 * ∑ i, w i) sc Γ X'
        (torusBlockIndex L N) 1
        (1 / ((L ^ k : ℕ) : ℝ)) (blockPenaltyCoeff L k)
        (expLinkC q fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
        (expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N))) L (k + 1) ZMod.torusLift)
          fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) 1 =
      ((1 / ((L ^ k : ℕ) : ℝ) * blockPenaltyCoeff L k : ℝ) : ℂ) •
        ((penalizedOperatorC γ w ρ
          (ZMod.torusCast (L ^ k * (L * N))) (torusBlockIndex (L ^ k) (L * N))
          (m₀ + ρ / 2 * ∑ i, w i) Γ
          (torusBlockIndex L N) 1
          (expLinkC q fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
          (expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N))) L (k + 1) ZMod.torusLift)
            fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
          fun _ ↦ ((1 / ((L ^ k : ℕ) : ℝ) * blockPenaltyCoeff L k : ℝ) : ℂ))⁻¹ *
        blockLiftUnits (s := s)
          (fun v : (Fin 3 → ZMod (L ^ k * (L * N))) × SignedPerm (Fin 3) ↦
            torusBlockIndex (L ^ k) (L * N) v.1)
          (expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N))) L (k + 1) ZMod.torusLift)
            fun c ↦ B (LatticeLink.equivCubicalCell.symm c))))
    (hM : ∑ Z, weakenedDiracPrimitive γ w ρ
        (ZMod.torusCast (L ^ k * (L * N))) L (L ^ k) (torusBlockIndex (L ^ k) (L * N))
        (m₀ + ρ / 2 * ∑ i, w i) sc Γ X'
        (torusBlockIndex L N) 1
        (1 / ((L ^ k : ℕ) : ℝ)) (blockPenaltyCoeff L k)
        (expLinkC q fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
        (expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N))) L (k + 1) ZMod.torusLift)
          fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) Z =
      ((1 / ((L ^ k : ℕ) : ℝ) * blockPenaltyCoeff L k ^ 2 : ℝ) : ℂ) •
        (blockAverageUnits (s := s)
          (fun v : (Fin 3 → ZMod (L ^ k * (L * N))) × SignedPerm (Fin 3) ↦
            torusBlockIndex (L ^ k) (L * N) v.1)
          (expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N))) L (k + 1) ZMod.torusLift)
            fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) *
        (penalizedOperatorC γ w ρ
          (ZMod.torusCast (L ^ k * (L * N))) (torusBlockIndex (L ^ k) (L * N))
          (m₀ + ρ / 2 * ∑ i, w i) Γ
          (torusBlockIndex L N) 1
          (expLinkC q fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
          (expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N))) L (k + 1) ZMod.torusLift)
            fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
          fun _ ↦ ((1 / ((L ^ k : ℕ) : ℝ) * blockPenaltyCoeff L k : ℝ) : ℂ))⁻¹ *
        blockLiftUnits (s := s)
          (fun v : (Fin 3 → ZMod (L ^ k * (L * N))) × SignedPerm (Fin 3) ↦
            torusBlockIndex (L ^ k) (L * N) v.1)
          (expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N))) L (k + 1) ZMod.torusLift)
            fun c ↦ B (LatticeLink.equivCubicalCell.symm c))))
    (hG : weakenedCovariance γ w ρ
        (ZMod.torusCast (L ^ k * (L * N))) L (L ^ k) (torusBlockIndex (L ^ k) (L * N))
        (m₀ + ρ / 2 * ∑ i, w i) sc Γ X'
        (torusBlockIndex L N) 1
        (1 / ((L ^ k : ℕ) : ℝ)) (blockPenaltyCoeff L k) (L : ℝ)⁻¹
        (expLinkC q fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
        (expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N))) L (k + 1) ZMod.torusLift)
          fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) 1 =
      ((blockPenaltyCoeff L k : ℂ) • 1 + (((L : ℝ)⁻¹ : ℝ) : ℂ) •
          blockMeanUnits (s := s) (torusBlockIndex L N) 1 -
        ∑ Z, weakenedDiracPrimitive γ w ρ
          (ZMod.torusCast (L ^ k * (L * N))) L (L ^ k) (torusBlockIndex (L ^ k) (L * N))
          (m₀ + ρ / 2 * ∑ i, w i) sc Γ X'
          (torusBlockIndex L N) 1
          (1 / ((L ^ k : ℕ) : ℝ)) (blockPenaltyCoeff L k)
          (expLinkC q fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
          (expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N))) L (k + 1) ZMod.torusLift)
            fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) Z)⁻¹) :
    weakenedMeanField γ w ρ
        (ZMod.torusCast (L ^ k * (L * N))) L (L ^ k) (torusBlockIndex (L ^ k) (L * N))
        (m₀ + ρ / 2 * ∑ i, w i) sc Γ X'
        (torusBlockIndex L N)
        (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * N))) L k (L * N))
          fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
        (1 / ((L ^ k : ℕ) : ℝ)) (blockPenaltyCoeff L k)
        (expLinkC q fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
        (expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N))) L k ZMod.torusLift)
          fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) 1 =
      meanFieldC (ZMod.torusCast (L ^ k * (L * N))) γ w ρ
        (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B) ∧
    ∑ Z, weakenedDiracPrimitive γ w ρ
        (ZMod.torusCast (L ^ k * (L * N))) L (L ^ k) (torusBlockIndex (L ^ k) (L * N))
        (m₀ + ρ / 2 * ∑ i, w i) sc Γ X'
        (torusBlockIndex L N)
        (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * N))) L k (L * N))
          fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
        (1 / ((L ^ k : ℕ) : ℝ)) (blockPenaltyCoeff L k)
        (expLinkC q fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
        (expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N))) L k ZMod.torusLift)
          fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) Z =
      (blockPenaltyCoeff L k : ℂ) • 1 -
        coarseOperatorC (ZMod.torusCast (L ^ k * (L * N))) γ
          w ρ (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q B)
          (chamberSitePhase L k q B) ∧
    weakenedCovariance γ w ρ
        (ZMod.torusCast (L ^ k * (L * N))) L (L ^ k) (torusBlockIndex (L ^ k) (L * N))
        (m₀ + ρ / 2 * ∑ i, w i) sc Γ X'
        (torusBlockIndex L N)
        (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * N))) L k (L * N))
          fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
        (1 / ((L ^ k : ℕ) : ℝ)) (blockPenaltyCoeff L k) (L : ℝ)⁻¹
        (expLinkC q fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
        (expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N))) L k ZMod.torusLift)
          fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) 1 =
      (terminalFineMaps (coarseOperatorC (ZMod.torusCast (L ^ k * (L * N))) γ
          w ρ (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q B)
          (chamberSitePhase L k q B))
        (blockAverageUnits (s := s) (torusBlockIndex L N)
          (chamberBlockPhase L k N q B))
        (blockLiftUnits (s := s) (torusBlockIndex L N)
          (chamberBlockPhase L k N q B)) (1 / (L : ℝ)))⁻¹ := by
  obtain ⟨h1, h2, h3⟩ := weakenedFamilies_one_frame γ w ρ
    (ZMod.torusCast (L ^ k * (L * N))) L (L ^ k) (torusBlockIndex (L ^ k) (L * N))
    (m₀ + ρ / 2 * ∑ i, w i) sc Γ X'
    (torusBlockIndex L N) (1 / ((L ^ k : ℕ) : ℝ)) (blockPenaltyCoeff L k) (L : ℝ)⁻¹
    (expLinkC q fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) (ZMod.torusCast_single _)
    q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N))) L (k + 1) ZMod.torusLift)
    (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N))) L k ZMod.torusLift)
    (coarseTransportMap (ZMod.torusCast (L ^ k * (L * N))) L k (L * N))
    (coarseTransportMap_frame_conditions (n := 2) (N' := N) k hL).1 _ hH hM hG
  have hψ := expPhaseC_nestedPhaseMap_eq_chamberSitePhase L k q B
  have hβ : (fun x : Fin 3 → ZMod (L ^ k * (L * N)) ↦
      torusBlockIndex (L ^ k) (L * N) (siteCast rfl x)) = torusBlockIndex (L ^ k) (L * N) :=
    funext fun x ↦ by rw [siteCast_rfl]
  have ha : (1 / ((L ^ k : ℕ) : ℝ)) ≠ 0 :=
    one_div_ne_zero (Nat.cast_ne_zero.2 (pow_ne_zero _ (NeZero.ne L)))
  have hmass : (1 / ((L ^ k : ℕ) : ℝ))⁻¹ * m₀ = μ := by
    rw [one_div, inv_inv, hμ, Nat.cast_pow]
  rw [hψ] at h1 h2 h3 ⊢
  obtain ⟨g1, g2, g3⟩ := weakenedFamilies_one_eq_meshOperators γ w ρ
    (ZMod.torusCast (L ^ k * (L * N))) L (L ^ k)
    (torusBlockIndex (L ^ k) (L * N)) m₀ sc Γ X' (torusBlockIndex L N)
    (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * N))) L k (L * N))
      fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
    (1 / ((L ^ k : ℕ) : ℝ)) (blockPenaltyCoeff L k) (L : ℝ)⁻¹
    (expLinkC q fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) (chamberSitePhase L k q B)
    hw ha h1 h2 h3
  rw [hβ, ← one_div, ← hmass, linkPhaseC_eq_expLinkC]
  refine ⟨g1, g2, ?_⟩
  rw [g3, ChamberDirac.terminalFineMaps,
    blockLiftUnits_mul_blockAverageUnits_chamberBlockPhase L k q B N, one_div (L : ℝ)]
  rfl

end Step

section Domain

/-- **B1 on `G̃_k`: the kernel families recover the step's operators at full strength**
(QED3.tex 31a47c5 l.12748–12751: `H_k(1, B) = H_k(B)`, `Γ_k(1, B) = Γ_k(B)`,
`∑_X M_k(X, B) = b_k - D_k(B)`, `k ≥ 1`; with the barred family `H̄_k(1, B) = H̄_k(B)`; the domain
`G̃_k` l.7206–7218). For `ρ > 0`, odd `L > 1` and `ε > 0` there are a charge ceiling `ē₀ > 0` and
a cube threshold `M₀` such that for every charge `0 < q ≤ ē₀`, level `k ≥ 1`, side `M`
(`L ∣ M`, `M/L` odd, `4 L < M`, `M ≥ M₀`), `K' ≥ 13`, printed mass `μ = L^k m₀ ∈ [0, 1]`,
polymer labels `X'` and link field `B ∈ G̃_k` (bound `q^{-1+ε}`, enlargement `5 M`), the weakened
families of lane C9's chain at `t = 1` (chamber spinors, source frame, cubes of side `L^k M`) are
`meanFieldC`, `barMeanFieldC`, `b_k - coarseOperatorC` and `K_k(B)⁻¹` at
`(linkPhaseC q B, chamberSitePhase L k q B)`, mesh `L^{-k}`, mass `μ`. A theorem: no premise
beyond the data. -/
theorem exists_chargeCeiling_chamberWeakenedFamilies_one_eq {ρ : ℝ} (hρ : 0 < ρ) (L : ℕ)
    [NeZero L] (hL : Odd L) (hL1 : 1 < L) {ε : ℝ} (hε : 0 < ε) :
    ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∃ M₀ : ℝ, ∀ q : ℝ, 0 < q → q ≤ ē₀ →
      ∀ (k M K' : ℕ) [NeZero M] [NeZero K'], 1 ≤ k → L ∣ M → Odd (M / L) → 4 * L < M →
      M₀ ≤ M → 13 ≤ K' → ∀ μ m₀ : ℝ, μ = (L : ℝ) ^ k * m₀ → 0 ≤ μ → μ ≤ 1 →
      ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (X' : (Fin 3 → ZMod (L * K')) → Finset κ')
        (B : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ),
      IsLocallyGaugeBounded (L ^ k) (L * (M * K')) M ((5 * M : ℕ) : ℝ) (q ^ (-1 + ε)) B →
      weakenedMeanField chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (ZMod.torusCast (L ^ k * (L * (M * K')))) L (L ^ k)
              (torusBlockIndex (L ^ k) (L * (M * K')))
          (m₀ + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
              (L ^ k * M) chamberGammaFive X'
          (torusBlockIndex L (M * K'))
          (expPhaseC q
              (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k (L * (M * K')))
            fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
          (1 / ((L ^ k : ℕ) : ℝ)) (blockPenaltyCoeff L k)
          (expLinkC q fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
          (expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k ZMod.torusLift)
            fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) 1 =
        meanFieldC (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B) ∧
      barWeakenedMeanField chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (ZMod.torusCast (L ^ k * (L * (M * K')))) L (L ^ k)
              (torusBlockIndex (L ^ k) (L * (M * K')))
          (m₀ + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
              (L ^ k * M) chamberGammaFive X'
          (torusBlockIndex L (M * K'))
          (expPhaseC q
              (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k (L * (M * K')))
            fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
          (1 / ((L ^ k : ℕ) : ℝ)) (blockPenaltyCoeff L k)
          (expLinkC q fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
          (expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k ZMod.torusLift)
            fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
          (Complex.I • chamberGamma 1) (-(Complex.I • chamberGamma 1)) 1 =
        barMeanFieldC
            (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B) ∧
      ∑ Z, weakenedDiracPrimitive chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (ZMod.torusCast (L ^ k * (L * (M * K')))) L (L ^ k)
              (torusBlockIndex (L ^ k) (L * (M * K')))
          (m₀ + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
              (L ^ k * M) chamberGammaFive X'
          (torusBlockIndex L (M * K'))
          (expPhaseC q
              (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k (L * (M * K')))
            fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
          (1 / ((L ^ k : ℕ) : ℝ)) (blockPenaltyCoeff L k)
          (expLinkC q fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
          (expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k ZMod.torusLift)
            fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) Z =
        (blockPenaltyCoeff L k : ℂ) • 1 -
          coarseOperatorC (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
                (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q B)
            (chamberSitePhase L k q B) ∧
      weakenedCovariance chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (ZMod.torusCast (L ^ k * (L * (M * K')))) L (L ^ k)
              (torusBlockIndex (L ^ k) (L * (M * K')))
          (m₀ + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
              (L ^ k * M) chamberGammaFive X'
          (torusBlockIndex L (M * K'))
          (expPhaseC q
              (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k (L * (M * K')))
            fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
          (1 / ((L ^ k : ℕ) : ℝ)) (blockPenaltyCoeff L k) (L : ℝ)⁻¹
          (expLinkC q fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
          (expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k ZMod.torusLift)
            fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) 1 =
        (terminalFineMaps (coarseOperatorC (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
                (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q B)
            (chamberSitePhase L k q B))
          (blockAverageUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L (M * K'))
            (chamberBlockPhase L k (M * K') q B))
          (blockLiftUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L (M * K'))
            (chamberBlockPhase L k (M * K') q B)) (1 / (L : ℝ)))⁻¹ := by
  obtain ⟨ē₁, hē₁, M₁, H₁⟩ := exists_chargeCeiling_weakenedFamiliesC_one_torus chamberGamma
    ![6, 6 * √2, 6 * √2, 6] ρ isHermitian_chamberGamma chamberGamma_mul_add_chamberGamma_mul
    sum_smul_bondDirection_standard hρ standardWeights_pos L hL hL1 hε
  obtain ⟨ē₂, hē₂, M₂, H₂⟩ := exists_chargeCeiling_weakenedFamiliesC_one_torus
    (fun μ ↦ -(chamberGamma μ)ᵀ) ![6, 6 * √2, 6 * √2, 6] ρ
    (isHermitian_neg_transpose isHermitian_chamberGamma)
    (neg_transpose_mul_add_mul chamberGamma_mul_add_chamberGamma_mul)
    sum_smul_bondDirection_standard hρ standardWeights_pos L hL hL1 hε
  refine ⟨min ē₁ ē₂, lt_min hē₁ hē₂, max M₁ M₂, fun q hq hqē k M K' _ _ hk hLM hodd h4 hM₀ hK'
    μ m₀ hμ hμ0 hμ1 κ' _ _ X' B hB ↦ ?_⟩
  have hLk : (0 : ℝ) < (L : ℝ) ^ k := by positivity
  have hm0 : 0 ≤ m₀ := (mul_nonneg_iff_of_pos_left hLk).1 (hμ ▸ hμ0)
  have hm1 : m₀ ≤ 1 / ((L ^ k : ℕ) : ℝ) := by
    rw [Nat.cast_pow, le_div_iff₀ hLk, mul_comm]
    exact hμ ▸ hμ1
  have hΓT : chamberGammaFiveᵀ * chamberGammaFiveᵀ = 1 := by
    rw [← Matrix.transpose_mul, chamberGammaFive_mul_self, Matrix.transpose_one]
  obtain ⟨hH, hM, hG⟩ := H₁ q hq (hqē.trans (min_le_left _ _)) k M K' hk hLM hodd h4
    ((le_max_left _ _).trans hM₀) hK' chamberGammaFive isHermitian_chamberGammaFive
    chamberGammaFive_mul_self m₀ hm0 hm1 κ' X' B hB
  obtain ⟨hH', hM', hG'⟩ := H₂ q hq (hqē.trans (min_le_right _ _)) k M K' hk hLM hodd h4
    ((le_max_right _ _).trans hM₀) hK' chamberGammaFiveᵀ isHermitian_chamberGammaFive.transpose
    hΓT m₀ hm0 hm1 κ' X' (-B) hB.neg
  obtain ⟨g1, g2, g3⟩ := chamberWeakenedFamilies_one_eq_of_transported L k (M * K') X'
    (L ^ k * M) ρ m₀ q B hL hμ hH hM hG
  have hbarH := (weakenedFamilies_one_eq_stepOperators_of_transported L k (M * K') X'
    (L ^ k * M) ρ m₀ q (-B) (fun μ ↦ -(chamberGamma μ)ᵀ) ![6, 6 * √2, 6 * √2, 6]
    chamberGammaFiveᵀ sum_smul_bondDirection_standard hL hμ hH' hM' hG').1
  refine ⟨g1, ?_, g2, g3⟩
  -- the barred family: charge conjugation `V = i γ₁`, `V' = -V`
  obtain ⟨-, -, -, hCdef, -, -, hCC, -, hγC, hΓC, -⟩ := chamberChargeConj_spec
  have hVeq : Complex.I • chamberGamma 1 =
      fromBlocks (Complex.I • pauli 1) 0 0 ((-Complex.I) • pauli 1) := hCdef.symm
  have hV : Complex.I • chamberGamma 1 * -(Complex.I • chamberGamma 1) = 1 := by
    rw [hVeq]
    exact hCC
  have hγV : ∀ μ, Complex.I • chamberGamma 1 * (-(chamberGamma μ)ᵀ) *
      -(Complex.I • chamberGamma 1) = chamberGamma μ := fun μ ↦ by
    rw [hVeq]
    exact hγC μ
  have hΓV : Complex.I • chamberGamma 1 * chamberGammaFiveᵀ * -(Complex.I • chamberGamma 1) =
      chamberGammaFive ∨
      Complex.I • chamberGamma 1 * chamberGammaFiveᵀ * -(Complex.I • chamberGamma 1) =
        -chamberGammaFive := Or.inr (by rw [hVeq]; exact hΓC)
  -- the reversed connection `-A`
  have hzn : (expLinkC q fun c ↦ B (LatticeLink.equivCubicalCell.symm c))⁻¹ =
      expLinkC q fun c ↦ (-B) (LatticeLink.equivCubicalCell.symm c) :=
    (expLinkC_neg (q := q) (A := fun c ↦ B (LatticeLink.equivCubicalCell.symm c))).symm
  have hψn : (expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k
      ZMod.torusLift) fun c ↦ B (LatticeLink.equivCubicalCell.symm c))⁻¹ =
      expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k
        ZMod.torusLift) fun c ↦ (-B) (LatticeLink.equivCubicalCell.symm c) :=
    (expPhaseC_neg (q := q) (A := fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
      (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k ZMod.torusLift)).symm
  have hψLn : (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k
      (L * (M * K'))) fun c ↦ B (LatticeLink.equivCubicalCell.symm c))⁻¹ =
      expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k
        (L * (M * K'))) fun c ↦ (-B) (LatticeLink.equivCubicalCell.symm c) :=
    (expPhaseC_neg (q := q) (A := fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
      (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k (L * (M * K')))).symm
  have hlink : linkPhaseC q (-B) = (linkPhaseC q B)⁻¹ :=
    expLinkC_neg (q := q) (A := fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
  have hsite : chamberSitePhase L k q (-B) = (chamberSitePhase L k q B)⁻¹ := funext fun x ↦
    congrFun (expPhaseC_neg (q := q) (A := fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
      (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k ZMod.torusLift)) (x, 1)
  rw [barWeakenedMeanField_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hV hγV hΓV,
    barMeanFieldC_eq_meanFieldC _ _ _ _ _ _ _ _ _ _ sum_smul_bondDirection_standard, ← hlink,
    ← hsite, hzn, hψn, hψLn]
  exact hbarH

/-- **B1 at the connections of the step** (QED3.tex 31a47c5 l.12748–12751 at the connections of
the step density, l.10593–10619: "`𝒯`, `𝒯 + 𝒵` and `𝒯 + 𝒵 - dω_k` […] belong to `G̃_k`"; the
frame of route step B4): for `ρ > 0`, odd `L` with `L^{3/4} ≥ 8/3`, `0 < ε ≤ 1/200`, `0 ≤ α < 1`
and the block basis `b` there are a charge ceiling `ē₀ > 0` and a cube threshold `M₀` such that
for every charge `0 < q ≤ ē₀`, side `M ≥ 9`, level `k ≥ 1`, `K' ≥ 13` (`L ∣ M`, `M/L` odd,
`4 L < M`, `M ≥ M₀`), `A' ∈ Dom_{k+1}`, `𝒞' ∈ 𝔛_{k+1}` at the charge `L^{1/2} q`, printed mass
`μ = L^k m₀ ∈ [0, 1]`, character `α_χ` and polymer labels `X'`, the four full-strength identities
of `exists_chargeCeiling_chamberWeakenedFamilies_one_eq` hold at
`B(ζ) = L^{1/2} H_{k+1}^ph A' + 𝒵(ζ) + 𝒞'_L + A_χ` for every `ζ` in the box of radius
`p₀ ≤ q^{-ε/4}` and at `𝒯 + A_χ = L^{1/2} H_{k+1}^ph A' + 𝒞'_L + A_χ`. A theorem: the membership
is `exists_chargeCeiling_isLocallyGaugeBounded_chamberStepConnection` (at `ζ = 0`, `p₀ = 0` for
`𝒯 + A_χ`, `chamberPhotonField_chamberBlockFluctuation_zero`). -/
theorem exists_chargeCeiling_chamberWeakenedFamilies_one_eq_chamberStep {ρ : ℝ} (hρ : 0 < ρ)
    (L : ℕ) [NeZero L] (hL : Odd L) (hL38 : (8 / 3 : ℝ) ≤ (L : ℝ) ^ (3 / 4 : ℝ)) {ε α : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1 / 200) (hα0 : 0 ≤ α) (hα1 : α < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) :
    ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∃ M₀ : ℝ, ∀ q : ℝ, 0 < q → q ≤ ē₀ →
      ∀ (M k K' : ℕ) [NeZero M] [NeZero K'], 1 ≤ k → 9 ≤ M → 13 ≤ K' → L ∣ M →
      Odd (M / L) → 4 * L < M → M₀ ≤ M →
      ∀ A' : LatticeLink (Fin 3 → ZMod (M * K')) (Fin 3) → ℝ,
        A' ∈ chamberPhotonDomain L (k + 1) (M * K') (L * L ^ k) (by ring) M
          ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε α →
      ∀ C' : LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ,
        C' ∈ differenceDomain (ι := Fin 3) (L * L ^ k)
          (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 2 * ε))
          (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 3 * ε)) →
      ∀ μ m₀ : ℝ, μ = (L : ℝ) ^ k * m₀ → 0 ≤ μ → μ ≤ 1 →
      ∀ (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (κ' : Type) [Fintype κ'] [DecidableEq κ']
        (X' : (Fin 3 → ZMod (L * K')) → Finset κ')
        (B : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ),
      ((∃ p₀ : ℝ, p₀ ≤ q ^ (-ε / 4) ∧ ∃ ζ ∈ Set.univ.pi fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕
          NoncentralFace (Fin 3) L (M * K') ↦ Set.Icc (-p₀) p₀,
        B = (((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) (M * K')
              (show L ^ k * (L * (M * K')) = L ^ (k + 1) * (M * K') by ring) A' +
            chamberPhotonField L k (L * (M * K')) rfl
              (chamberBlockFluctuation L (M * K') k bE ζ) +
            (connectionScale L (L ^ k) (M * K') (C', 0)).1 +
            chamberSeamField (L ^ k * (L * (M * K'))) αχ) ∨
        B = (((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) (M * K')
              (show L ^ k * (L * (M * K')) = L ^ (k + 1) * (M * K') by ring) A' +
            (connectionScale L (L ^ k) (M * K') (C', 0)).1 +
            chamberSeamField (L ^ k * (L * (M * K'))) αχ) →
      weakenedMeanField chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (ZMod.torusCast (L ^ k * (L * (M * K')))) L (L ^ k)
              (torusBlockIndex (L ^ k) (L * (M * K')))
          (m₀ + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
              (L ^ k * M) chamberGammaFive X'
          (torusBlockIndex L (M * K'))
          (expPhaseC q
              (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k (L * (M * K')))
            fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
          (1 / ((L ^ k : ℕ) : ℝ)) (blockPenaltyCoeff L k)
          (expLinkC q fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
          (expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k ZMod.torusLift)
            fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) 1 =
        meanFieldC (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B) ∧
      barWeakenedMeanField chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (ZMod.torusCast (L ^ k * (L * (M * K')))) L (L ^ k)
              (torusBlockIndex (L ^ k) (L * (M * K')))
          (m₀ + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
              (L ^ k * M) chamberGammaFive X'
          (torusBlockIndex L (M * K'))
          (expPhaseC q
              (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k (L * (M * K')))
            fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
          (1 / ((L ^ k : ℕ) : ℝ)) (blockPenaltyCoeff L k)
          (expLinkC q fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
          (expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k ZMod.torusLift)
            fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
          (Complex.I • chamberGamma 1) (-(Complex.I • chamberGamma 1)) 1 =
        barMeanFieldC
            (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B) ∧
      ∑ Z, weakenedDiracPrimitive chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (ZMod.torusCast (L ^ k * (L * (M * K')))) L (L ^ k)
              (torusBlockIndex (L ^ k) (L * (M * K')))
          (m₀ + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
              (L ^ k * M) chamberGammaFive X'
          (torusBlockIndex L (M * K'))
          (expPhaseC q
              (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k (L * (M * K')))
            fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
          (1 / ((L ^ k : ℕ) : ℝ)) (blockPenaltyCoeff L k)
          (expLinkC q fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
          (expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k ZMod.torusLift)
            fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) Z =
        (blockPenaltyCoeff L k : ℂ) • 1 -
          coarseOperatorC (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
                (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q B)
            (chamberSitePhase L k q B) ∧
      weakenedCovariance chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (ZMod.torusCast (L ^ k * (L * (M * K')))) L (L ^ k)
              (torusBlockIndex (L ^ k) (L * (M * K')))
          (m₀ + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
              (L ^ k * M) chamberGammaFive X'
          (torusBlockIndex L (M * K'))
          (expPhaseC q
              (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k (L * (M * K')))
            fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
          (1 / ((L ^ k : ℕ) : ℝ)) (blockPenaltyCoeff L k) (L : ℝ)⁻¹
          (expLinkC q fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
          (expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k ZMod.torusLift)
            fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) 1 =
        (terminalFineMaps (coarseOperatorC (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
                (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q B)
            (chamberSitePhase L k q B))
          (blockAverageUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L (M * K'))
            (chamberBlockPhase L k (M * K') q B))
          (blockLiftUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L (M * K'))
            (chamberBlockPhase L k (M * K') q B)) (1 / (L : ℝ)))⁻¹ := by
  have hL5 := five_le_of_odd_of_le_rpow hL hL38
  obtain ⟨ē₁, hē₁, M₁, H₁⟩ :=
    exists_chargeCeiling_chamberWeakenedFamilies_one_eq hρ L hL (by omega) hε
  obtain ⟨ē₂, hē₂, H₂⟩ :=
    exists_chargeCeiling_isLocallyGaugeBounded_chamberStepConnection L hL hL38 hε hε' hα0 hα1 bE
  refine ⟨min ē₁ ē₂, lt_min hē₁ hē₂, M₁, fun q hq hqē M k K' _ _ hk hM hK' hLM hodd h4 hM₀ A'
    hA' C' hC' μ m₀ hμ hμ0 hμ1 αχ κ' _ _ X' B hBeq ↦ ?_⟩
  refine H₁ q hq (hqē.trans (min_le_left _ _)) k M K' hk hLM hodd h4 hM₀ hK' μ m₀ hμ hμ0 hμ1 κ'
    X' B ?_
  rcases hBeq with ⟨p₀, hp₀, ζ, hζ, rfl⟩ | rfl
  · exact H₂ q hq (hqē.trans (min_le_right _ _)) M k K' hM hK' p₀ hp₀ A' hA' C' hC' αχ ζ hζ
  · have h := H₂ q hq (hqē.trans (min_le_right _ _)) M k K' hM hK' 0 (Real.rpow_nonneg hq.le _)
      A' hA' C' hC' αχ 0 (fun _ _ ↦ by simp)
    rwa [chamberPhotonField_chamberBlockFluctuation_zero, add_zero] at h

/-- **The hypotheses of B1 on `G̃_k` are jointly satisfiable in the printed regime** (witness of
`exists_chargeCeiling_chamberWeakenedFamilies_one_eq`): for `ρ > 0`, odd `L ≥ 5` and `ε > 0` there
are a charge `q > 0`, a cube side `M` (`L ∣ M`, `M/L` odd, `4 L < M`), an ANTIPERIODIC character
`α_χ` (`e^{iqα_χ} = -1`) and a NONZERO connection `𝒜` with `𝒜 + 0 + A_χ ∈ G̃_1` on the torus of
side `L (L M 13)` (`k = 1`, `K' = 13`; lane C9-B's `exists_chamberDeterminantQuotient_data`, below
the ceiling and above the threshold of B1) at which the four full-strength identities hold, at the
mass `μ = m₀ = 0` and the polymer labels `cubeNeighbours`. -/
theorem chamberWeakenedFamilies_one_eq_witness {ρ : ℝ} (hρ : 0 < ρ) (L : ℕ) [NeZero L]
    (hL : Odd L) (hL5 : 5 ≤ L) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℝ, 0 < q ∧ ∃ (M : ℕ) (_ : NeZero M), L ∣ M ∧ Odd (M / L) ∧ 4 * L < M ∧
      ∃ αχ : Set.powersetCard (Fin 3) 1 → ℝ, (∀ I, Complex.exp (Complex.I * q * αχ I) = -1) ∧
      ∃ 𝒜 : LatticeLink (Fin 3 → ZMod (L ^ 1 * (L * (M * 13)))) (Fin 3) → ℂ, 𝒜 ≠ 0 ∧
      ∃ B : LatticeLink (Fin 3 → ZMod (L ^ 1 * (L * (M * 13)))) (Fin 3) → ℂ,
        B = 𝒜 + 0 + chamberSeamField (L ^ 1 * (L * (M * 13))) αχ ∧
        IsLocallyGaugeBounded (L ^ 1) (L * (M * 13)) M ((5 * M : ℕ) : ℝ) (q ^ (-1 + ε)) B ∧
        weakenedMeanField chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (ZMod.torusCast (L ^ 1 * (L * (M * 13)))) L (L ^ 1)
                (torusBlockIndex (L ^ 1) (L * (M * 13)))
            (0 + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
                (L ^ 1 * M) chamberGammaFive (cubeNeighbours (N := L * 13))
            (torusBlockIndex L (M * 13))
            (expPhaseC q
                (coarseTransportMap (ZMod.torusCast (L ^ 1 * (L * (M * 13)))) L 1 (L * (M * 13)))
              fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
            (1 / ((L ^ 1 : ℕ) : ℝ)) (blockPenaltyCoeff L 1)
            (expLinkC q fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
            (expPhaseC q
                (nestedPhaseMap (ZMod.torusCast (L ^ 1 * (L * (M * 13)))) L 1 ZMod.torusLift)
              fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) 1 =
          meanFieldC
              (ZMod.torusCast (L ^ 1 * (L * (M * 13)))) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ 1) (L * (M * 13)) (siteCast rfl x)) ((L ^ 1 : ℕ) : ℝ)⁻¹
            (blockPenaltyCoeff L 1) 0 (linkPhaseC q B) (chamberSitePhase L 1 q B) ∧
        barWeakenedMeanField chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (ZMod.torusCast (L ^ 1 * (L * (M * 13)))) L (L ^ 1)
                (torusBlockIndex (L ^ 1) (L * (M * 13)))
            (0 + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
                (L ^ 1 * M) chamberGammaFive (cubeNeighbours (N := L * 13))
            (torusBlockIndex L (M * 13))
            (expPhaseC q
                (coarseTransportMap (ZMod.torusCast (L ^ 1 * (L * (M * 13)))) L 1 (L * (M * 13)))
              fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
            (1 / ((L ^ 1 : ℕ) : ℝ)) (blockPenaltyCoeff L 1)
            (expLinkC q fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
            (expPhaseC q
                (nestedPhaseMap (ZMod.torusCast (L ^ 1 * (L * (M * 13)))) L 1 ZMod.torusLift)
              fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
            (Complex.I • chamberGamma 1) (-(Complex.I • chamberGamma 1)) 1 =
          barMeanFieldC
              (ZMod.torusCast (L ^ 1 * (L * (M * 13)))) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ 1) (L * (M * 13)) (siteCast rfl x)) ((L ^ 1 : ℕ) : ℝ)⁻¹
            (blockPenaltyCoeff L 1) 0 (linkPhaseC q B) (chamberSitePhase L 1 q B) ∧
        ∑ Z, weakenedDiracPrimitive chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (ZMod.torusCast (L ^ 1 * (L * (M * 13)))) L (L ^ 1)
                (torusBlockIndex (L ^ 1) (L * (M * 13)))
            (0 + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
                (L ^ 1 * M) chamberGammaFive (cubeNeighbours (N := L * 13))
            (torusBlockIndex L (M * 13))
            (expPhaseC q
                (coarseTransportMap (ZMod.torusCast (L ^ 1 * (L * (M * 13)))) L 1 (L * (M * 13)))
              fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
            (1 / ((L ^ 1 : ℕ) : ℝ)) (blockPenaltyCoeff L 1)
            (expLinkC q fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
            (expPhaseC q
                (nestedPhaseMap (ZMod.torusCast (L ^ 1 * (L * (M * 13)))) L 1 ZMod.torusLift)
              fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) Z =
          (blockPenaltyCoeff L 1 : ℂ) • 1 -
            coarseOperatorC (ZMod.torusCast (L ^ 1 * (L * (M * 13)))) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ
                  (fun x ↦ torusBlockIndex (L ^ 1) (L * (M * 13)) (siteCast rfl x))
              ((L ^ 1 : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L 1) 0 (linkPhaseC q B)
              (chamberSitePhase L 1 q B) ∧
        weakenedCovariance chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (ZMod.torusCast (L ^ 1 * (L * (M * 13)))) L (L ^ 1)
                (torusBlockIndex (L ^ 1) (L * (M * 13)))
            (0 + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
                (L ^ 1 * M) chamberGammaFive (cubeNeighbours (N := L * 13))
            (torusBlockIndex L (M * 13))
            (expPhaseC q
                (coarseTransportMap (ZMod.torusCast (L ^ 1 * (L * (M * 13)))) L 1 (L * (M * 13)))
              fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
            (1 / ((L ^ 1 : ℕ) : ℝ)) (blockPenaltyCoeff L 1) (L : ℝ)⁻¹
            (expLinkC q fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
            (expPhaseC q
                (nestedPhaseMap (ZMod.torusCast (L ^ 1 * (L * (M * 13)))) L 1 ZMod.torusLift)
              fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) 1 =
          (terminalFineMaps (coarseOperatorC (ZMod.torusCast (L ^ 1 * (L * (M * 13)))) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ
                  (fun x ↦ torusBlockIndex (L ^ 1) (L * (M * 13)) (siteCast rfl x))
              ((L ^ 1 : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L 1) 0 (linkPhaseC q B)
              (chamberSitePhase L 1 q B))
            (blockAverageUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L (M * 13))
              (chamberBlockPhase L 1 (M * 13) q B))
            (blockLiftUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L (M * 13))
              (chamberBlockPhase L 1 (M * 13) q B)) (1 / (L : ℝ)))⁻¹ := by
  obtain ⟨ē₀, hē₀, M₀, H⟩ :=
    exists_chargeCeiling_chamberWeakenedFamilies_one_eq hρ L hL (by omega) hε
  obtain ⟨q, hq, hqē, M, _, hLM, hodd, h4, hM₀, αχ, hχ, -, 𝒜, h𝒜, hB⟩ :=
    exists_chamberDeterminantQuotient_data L hL hL5 ε M₀ ē₀ hē₀
  exact ⟨q, hq, M, inferInstance, hLM, hodd, h4, αχ, hχ, 𝒜, h𝒜, _, rfl, hB,
    H q hq hqē 1 M 13 le_rfl hLM hodd h4 hM₀ le_rfl 0 0 (mul_zero _).symm le_rfl zero_le_one _
      (cubeNeighbours (N := L * 13)) _ hB⟩

end Domain

end AbelianGauge
