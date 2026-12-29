/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelOperators
public import GibbsMeasure.Model.AbelianGauge.Renormalization.WeakenedPrimitives

/-!
# The density's operators are FBM1's operators

The fine and coarse inverse estimates of the step (QED3.tex 31a47c5 prop:walk-propagator-bounds
l.7375–7393, prop:fine-coarse-resolvents l.7684–7697) are proved in the carrier at FBM1's objects:
the penalized operator `blockedChamberDiracC` with a constant penalty and the coarse determinant
`coarseDetC` (FBM1's `δZ_k`). The density of the step reads RN1's objects: the blocked operator
`F_∞ = blockedOperatorC` at the printed mesh `η_k = L^{-k}` and `K_k = D_k + b_L 𝒜♯𝒜` with
`D_k = coarseOperatorC`. This file identifies them, at every level `k` (pure algebra).

* `chamberDiracC_mesh_eq_smul` (mass convention): FBM1's unit-mesh Dirac matrix at mass
  `η μ + ρ/2 ∑ w` is `η (η⁻¹ ∑ Δᵢ + μ)`, the printed-mesh `D_B + μ` times `η`.
* `blockedChamberDiracC_const_eq_blockedOperatorC_one`,
  `blockedChamberDiracC_const_eq_smul_blockedOperatorC`: FBM1's `F_∞` (constant penalty `η b`,
  FBM1's phases `e^{i q τ_k A}`) is RN1's `F_∞(1, η b, η μ) = η F_∞(η, b, μ)`, when FBM1's phases
  are the phases `ψ₀` of the sites.
* `coarseDetC_eq_det_terminalFineMaps_coarseOperatorC`: FBM1's `δZ_k(A)` at `a = η`, the coarse
  mean `P₀ = Π(π, ψ_L)` and `b_L = c` is `det (D_k + c 𝒜♯𝒜)`, `𝒜 = Q(π, ψ_L)`.
* `torusBlockIndex_eq_torusCoarse`, `torusBlockIndex_siteCast_rfl_eq_torusCoarse`: the blocks of
  RN1 are FBM1's blocks.
* `chamberGamma_eq_fromBlocks`, `chamberGammaFive_eq_fromBlocks`: the chamber Dirac matrices are
  FBM1's `diag(σ_μ, -σ_μ)` and `γ₅ = (0 1; 1 0)`.
* `linkPhaseC_eq_expLinkC`, `expPhaseC_nestedPhaseMap_eq_chamberSitePhase`: the link field and
  the block phases of the density are FBM1's `e^{i q A}` and `e^{i q τ_k A}`; FBM1's phases do
  not depend on the chamber label.
* `chamberBlockPhase_eq_expPhaseC`, `blockLiftUnits_mul_blockAverageUnits_chamberBlockPhase`: the
  one-step phases are FBM1's transports and `𝒜♯𝒜` is FBM1's transported coarse mean `P_L(A)`.

## References

* QED3.tex 31a47c5: eq:coarse-dirac-definition l.7663–7668, eq:fine-resolvent-perturbation
  l.7678–7682, prop:fine-coarse-resolvents l.7684–7697, the step operators l.10252–10282.
-/

@[expose] public section

noncomputable section

open Finset Matrix LatticeGauge LatticeGauge.Abelian EuclideanSpace
open scoped Kronecker

namespace AffineSignedPerm

section Bridge

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ) {N : ℕ} [NeZero N]
  (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) {B₁ Bc : Type*} [DecidableEq B₁]
  [Fintype B₁] [DecidableEq Bc] (β : (Fin (n + 1) → ZMod N) → B₁) (Γ : Matrix s s ℂ)
  (π : B₁ → Bc) (ψL : B₁ → ℂˣ) (b μ q : ℝ) (L k : ℕ)
  (lift : (Fin (n + 1) → ZMod N) → Fin (n + 1) → ℤ)
  (A : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
  (ψ₀ : (Fin (n + 1) → ZMod N) → ℂˣ) (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) {η : ℝ}

omit [Fintype s] [NeZero N] in
include hw in
/-- **The mass convention** (QED3.tex 31a47c5 eq:coarse-dirac-definition l.7663–7668 against
FBM1's unit-mesh operator): FBM1's chamber Dirac matrix at the mass `η μ + ρ/2 ∑ w` is `η` times
the printed-mesh operator `η⁻¹ ∑ᵢ Δᵢ + μ`. -/
theorem chamberDiracC_mesh_eq_smul (hη : η ≠ 0)
    (z : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ) :
    chamberDiracC p γ w ρ (η * μ + ρ / 2 * ∑ i, w i) z =
      (η : ℂ) • ((η : ℂ)⁻¹ • ∑ i, bondDifferenceC p γ w ρ z i + (μ : ℂ) • 1) := by
  rw [add_comm (η * μ), chamberDiracC_eq_sum_bondDifferenceC_add_mass p γ w ρ (η * μ) z hw,
    ofReal_smul_inv_smul_add_smul_one hη, Complex.ofReal_one, inv_one, one_smul]

include hw in
/-- **FBM1's `F_∞` is RN1's unit-mesh blocked operator** (QED3.tex 31a47c5
eq:fine-resolvent-perturbation l.7678–7682 with eq:coarse-dirac-definition l.7663–7668): with the
constant penalty `η b`, the mass `η μ + ρ/2 ∑ w` and FBM1's phases `e^{i q τ_k A}` equal to the
phases `ψ₀` of the sites, `D_z + η μ + η b Π₁ = F_∞(1, η b, η μ)` at `z = e^{i q A}`. -/
theorem blockedChamberDiracC_const_eq_blockedOperatorC_one
    (hψ : expPhaseC q (nestedPhaseMap p L k lift) A = fun v ↦ ψ₀ v.1) :
    blockedChamberDiracC γ w ρ p (η * μ + ρ / 2 * ∑ i, w i) (expLinkC q A) (1 ⊗ₖ Γ)
        (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1)
            (expPhaseC q (nestedPhaseMap p L k lift) A) *
          blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1)
            (expPhaseC q (nestedPhaseMap p L k lift) A))
        (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1)
            (expPhaseC q (nestedPhaseMap p L k lift) A) * blockMeanUnits (s := s) π ψL *
          blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1)
            (expPhaseC q (nestedPhaseMap p L k lift) A))
        (fun _ ↦ ((η * b : ℝ) : ℂ)) =
      blockedOperatorC p γ w ρ β 1 (η * b) (η * μ) (expLinkC q A) ψ₀ := by
  rw [hψ]
  exact penalizedOperatorC_const_eq_blockedOperatorC γ w ρ p β (η * μ) Γ π ψL (η * b)
    (expLinkC q A) ψ₀ hw

include hw in
/-- **FBM1's `F_∞` is `η` times the density's `F_∞`** (QED3.tex 31a47c5 l.7663–7682; the mesh
`η = η_k = L^{-k}`, the printed mass `μ`, FBM1's unit-mesh mass `η μ`, FBM1's penalty `η b_k`):
`F_∞^{FBM1} = η F_∞(η, b, μ)`, given that FBM1's phases are the phases `ψ₀` of the sites. -/
theorem blockedChamberDiracC_const_eq_smul_blockedOperatorC (hη : η ≠ 0)
    (hψ : expPhaseC q (nestedPhaseMap p L k lift) A = fun v ↦ ψ₀ v.1) :
    blockedChamberDiracC γ w ρ p (η * μ + ρ / 2 * ∑ i, w i) (expLinkC q A) (1 ⊗ₖ Γ)
        (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1)
            (expPhaseC q (nestedPhaseMap p L k lift) A) *
          blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1)
            (expPhaseC q (nestedPhaseMap p L k lift) A))
        (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1)
            (expPhaseC q (nestedPhaseMap p L k lift) A) * blockMeanUnits (s := s) π ψL *
          blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1)
            (expPhaseC q (nestedPhaseMap p L k lift) A))
        (fun _ ↦ ((η * b : ℝ) : ℂ)) =
      (η : ℂ) • blockedOperatorC p γ w ρ β η b μ (expLinkC q A) ψ₀ := by
  rw [blockedChamberDiracC_const_eq_blockedOperatorC_one γ w ρ p β Γ π ψL b μ q L k lift A ψ₀
      hw hψ,
    blockedOperatorC_eq_inv_smul p γ w ρ β b μ _ ψ₀ hη, smul_smul,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hη), one_smul]

include hw in
/-- **FBM1's `δZ_k` is `det K_k`** (QED3.tex 31a47c5 prop:fine-coarse-resolvents l.7695–7697,
`δZ_k(A) = det (D_k + b_L P_L)`, with eq:coarse-dirac-definition l.7667,
`D_k = b_k - b_k² 𝒬_k S_k 𝒬_k♯`): FBM1's coarse determinant at the weakening `a = η`, the penalty
`b`, the coarse coefficient `c`, the coarse mean `P₀ = Π(π, ψ_L)` and FBM1's phases equal to the
phases `ψ₀` of the sites is `det (D_k + c 𝒜♯𝒜)`, `D_k = coarseOperatorC` at the mesh `η`, the
mass `μ` and the link field `e^{i q A}`, `𝒜 = Q(π, ψ_L)`, `𝒜♯ = Q♯(π, ψ_L)`. -/
theorem coarseDetC_eq_det_terminalFineMaps_coarseOperatorC [Fintype Bc] (hη : η ≠ 0) (c : ℝ)
    (hψ : expPhaseC q (nestedPhaseMap p L k lift) A = fun v ↦ ψ₀ v.1) :
    coarseDetC γ w ρ p (η * μ + ρ / 2 * ∑ i, w i) β Γ (blockMeanUnits π ψL) b c η q L k lift A =
      (ChamberDirac.terminalFineMaps (coarseOperatorC p γ w ρ β η b μ (expLinkC q A) ψ₀)
        (blockAverageUnits (s := s) π ψL) (blockLiftUnits (s := s) π ψL) c).det := by
  have hη' : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hη
  have h1 : (η : ℂ)⁻¹ * ((η * b : ℝ) : ℂ) = (b : ℂ) := by
    rw [inv_mul_eq_iff_eq_mul₀ hη']
    push_cast
    ring
  have h2 : (η : ℂ)⁻¹ * ((η * b : ℝ) : ℂ) ^ 2 = ((η * b ^ 2 : ℝ) : ℂ) := by
    rw [inv_mul_eq_iff_eq_mul₀ hη']
    push_cast
    ring
  unfold coarseDetC
  congr 1
  rw [blockedChamberDiracC_const_eq_blockedOperatorC_one γ w ρ p β Γ π ψL b μ q L k lift A ψ₀
      hw hψ,
    hψ, ChamberDirac.terminalFineMaps, blockLiftUnits_mul_blockAverageUnits,
    coarseOperatorC_eq_inv_smul p γ w ρ β b μ _ ψ₀ hη, coarseOperatorC,
    ChamberDirac.terminalCoarseMaps_eq]
  unfold blockedOperatorC
  rw [Matrix.mul_smul, smul_sub, smul_smul, smul_smul, h1, h2]
  abel

end Bridge

end AffineSignedPerm

namespace LatticeGauge

variable {ι : Type*}

/-- **RN1's blocks are FBM1's blocks**: `torusBlockIndex L N = torusCoarse L N`, both `⌊x / L⌋` in
the coordinates `0 ≤ x < L N`. -/
theorem torusBlockIndex_eq_torusCoarse (L N : ℕ) :
    (torusBlockIndex L N : (ι → ZMod (L * N)) → ι → ZMod N) = EuclideanSpace.torusCoarse L N :=
  rfl

/-- The block map of the level-`k` density, `x ↦ torusBlockIndex (L^k) N (siteCast rfl x)`, is
FBM1's `torusCoarse (L^k) N`. -/
theorem torusBlockIndex_siteCast_rfl_eq_torusCoarse (L N : ℕ) :
    (fun x : ι → ZMod (L * N) ↦ torusBlockIndex L N (Abelian.siteCast rfl x)) =
      EuclideanSpace.torusCoarse L N := by
  funext x
  rw [Abelian.siteCast_rfl]
  rfl

end LatticeGauge

namespace AbelianGauge.Extraction

/-- **The chamber Dirac matrices are FBM1's** `γ_μ = diag(σ_μ, -σ_μ)` (QED3.tex 31a47c5
l.742–745). -/
theorem chamberGamma_eq_fromBlocks :
    chamberGamma = fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ) :=
  rfl

/-- **The chirality matrix is FBM1's** `γ₅ = (0 1; 1 0)` (QED3.tex 31a47c5 l.6477–6479). -/
theorem chamberGammaFive_eq_fromBlocks : chamberGammaFive = fromBlocks 0 1 1 0 :=
  rfl

end AbelianGauge.Extraction

namespace AbelianGauge

open AffineSignedPerm

section Phases

variable (L k : ℕ) {T : ℕ} (q : ℝ) (B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)

/-- **The link field of the density is FBM1's** `e^{i q A}` at `A = B ∘ equivCubicalCell⁻¹`. -/
theorem linkPhaseC_eq_expLinkC :
    linkPhaseC q B = expLinkC q fun c ↦ B (LatticeLink.equivCubicalCell.symm c) :=
  rfl

/-- **The block phases of the density are FBM1's phases** (QED3.tex 31a47c5 l.7640–7643):
`e^{i q τ_k A}(x, g) = chamberSitePhase L k q B x` for every chamber label `g`; FBM1's phase map
reads the photon site only (`nestedPhaseMap_apply`). -/
theorem expPhaseC_nestedPhaseMap_eq_chamberSitePhase :
    expPhaseC q (nestedPhaseMap (ZMod.torusCast T) L k ZMod.torusLift)
        (fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) =
      fun v ↦ chamberSitePhase L k q B v.1 := by
  funext v
  ext
  rw [chamberSitePhase, coe_expPhaseC, coe_expPhaseC, nestedPhaseMap_apply, nestedPhaseMap_apply]

/-- **The one-step phases are FBM1's transports** (QED3.tex 31a47c5 l.10252–10258):
`χ_B = e^{i q τ A(z', z)}`, `coarseTransportMap`. -/
theorem chamberBlockPhase_eq_expPhaseC (N : ℕ) :
    chamberBlockPhase L k N q B = expPhaseC q (coarseTransportMap (ZMod.torusCast T) L k (L * N))
      (fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) :=
  rfl

/-- **`𝒜♯𝒜` is FBM1's transported coarse mean** `P_L(A)` (QED3.tex 31a47c5 l.10280–10282 and
FBM1's `P_L(A)` at depth `k`): the one-step lift times the one-step average of the density is
the block mean `Π(torusCoarse L N, e^{i q τ A(z', z)})` of `coarseDetC`. -/
theorem blockLiftUnits_mul_blockAverageUnits_chamberBlockPhase {s : Type*} [DecidableEq s]
    [Fintype s] (N : ℕ) [NeZero N] [NeZero L] :
    blockLiftUnits (s := s) (torusBlockIndex L N) (chamberBlockPhase L k N q B) *
        blockAverageUnits (s := s) (torusBlockIndex L N) (chamberBlockPhase L k N q B) =
      blockMeanUnits (EuclideanSpace.torusCoarse L N)
        (expPhaseC q (coarseTransportMap (ZMod.torusCast T) L k (L * N))
          (fun c ↦ B (LatticeLink.equivCubicalCell.symm c))) :=
  blockLiftUnits_mul_blockAverageUnits _ _

end Phases

end AbelianGauge
