/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.WeakenedPrimitives
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelOperators
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepInverseBridge
public import GibbsMeasure.Model.AbelianGauge.Renormalization.WeakenedSourceFrame
public import GibbsMeasure.Model.ChamberDirac.WeakenedFamiliesOne

/-!
# The weakened kernel families at full strength, in the operators of the step

The proof of thm:rgnl-current-step (QED3.tex 31a47c5 l.12748–12751) opens with "The kernel
families recover their exact operators at full strength: `H_k(1, B) = H_k(B)`,
`Γ_k(1, B) = Γ_k(B)`, and `∑_X M_k(X, B) = b_k - D_k(B)` for `k ≥ 1`" (route step B1 of the
proof of (EX∃)). The weakened families are FBM1's `weakenedMeanField`, `weakenedCovariance`,
`weakenedDiracPrimitive` at unit mesh with the weakening `a`; the step's operators are RN1's
`meanFieldC`, `coarseOperatorC` and `K_k = D_k + b_L P_L` (`ChamberDirac.terminalFineMaps`) at the
printed mesh `η_k = a`, the penalty `b_k` and the mass `μ_k = a⁻¹ m`.

* `AffineSignedPerm.weakenedFamilies_one_eq_meshOperators`: at any `a ≠ 0` and block phases of
  the sites, the three values at `t = 1` of `exists_weakenedFamiliesC_spec` give
  `H(1) = H(a, b, a⁻¹ m)`, `∑_X M(X) = b - D(a, b, a⁻¹ m)` and `Γ(1) = (D(a, b, a⁻¹ m) + c P)⁻¹`.
* `AbelianGauge.chamberWeakenedFamilies_one_eq`: the same at the data of lane C9's chain
  (`chamberActivityLogarithm`: `p = torusCast`, the unit blocks `torusBlockIndex (L^k)`, the
  `L`-blocks `torusBlockIndex L`, `γ₅`, `a = 1/L^k`, `b_k`, `c = L⁻¹`, the link field
  `e^{iqA}`, the fine phases `e^{iqτ_k A}` and the transported coarse phases `e^{iqτ A(z', z)}`
  of a link field `B`, `A = B ∘ equivCubicalCell⁻¹`), with the right sides written in the
  objects of the density at the step data: `meanFieldC` and `coarseOperatorC` at
  `(linkPhaseC q B, chamberSitePhase L k q B)`, mesh `L^{-k}`, mass `μ = L^k m₀`, and
  `K_k(B) = terminalFineMaps D_k(B) 𝒜(B) 𝒜♯(B) (1/L)` with the one-step maps of
  `chamberBlockPhase L k N q B`.

Both are REDUCTIONS on the three values at `t = 1` (`hH`, `hM`, `hG`, the conjuncts
`H 1 = a b F_∞⁻¹ 𝒬♯`, `∑_Z M Z = a b² 𝒬 F_∞⁻¹ 𝒬♯`, `G 1 = (b + c P - ∑_Z M Z)⁻¹` of
`exists_weakenedFamiliesC_spec` at these data); the identities themselves are algebra.

* `AbelianGauge.chamberWeakenedFamilies_one_eq_of_transported`: the same identities from the three
  values in the carrier chain's transported frame (fine phases `e^{iqτ_{k+1} A}`, coarse phases
  `1`), the form that `AffineSignedPerm.exists_weakenedFamiliesC_one_of_gauge` provides near a
  locally gauge-trivial connection; the frame change is `weakenedFamilies_one_frame` at
  `τ_{k+1} = τ_k + τ(z', z) ∘ β₁` (`coarseTransportMap_frame_conditions`, odd `L`). A REDUCTION
  on those three values. -/

@[expose] public section

noncomputable section

open Finset Matrix
open scoped Kronecker

namespace AffineSignedPerm

section Mesh

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ) {N K : ℕ} [NeZero N]
  [NeZero K] (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) {B₁ Bc : Type*}
  [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc] (L ℓ₁ : ℕ) [NeZero L] [NeZero ℓ₁]
  (β₁ : (Fin (n + 1) → ZMod N) → B₁) (m : ℝ) (sc : ℕ)
  (Γ : Matrix s s ℂ) {κ' : Type*}
  [Fintype κ'] [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ') (π : B₁ → Bc)
  (ψL : B₁ → ℂˣ) (a b c : ℝ) (z : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
  (ψ₀ : (Fin (n + 1) → ZMod N) → ℂˣ) (hw : ∀ r, ∑ i, w i • bondDirection r i = 0)

include hw in
/-- **The weakened families at full strength are the operators at the mesh `a`** (QED3.tex
31a47c5 l.12748–12751, FBM1 eq:local-coarse-families at `s = 1`): for `a ≠ 0`, block phases of the
sites and the three values at `t = 1` of `exists_weakenedFamiliesC_spec` (`hH`, `hM`, `hG`),
`H(1) = H(a, b, a⁻¹ m)`, `∑_X M(X) = b - D(a, b, a⁻¹ m)` and `Γ(1) = (D(a, b, a⁻¹ m) + c P)⁻¹`,
`P = blockMeanUnits π ψL` (RN1's operators at the printed mesh `η = a` and mass `μ = a⁻¹ m`;
`a = 1` is `weakenedMeanField_one_eq_meanFieldC`, `sum_weakenedDiracPrimitive_one`,
`weakenedCovariance_one_eq_inv`). REDUCTION on `hH`, `hM`, `hG`. -/
theorem weakenedFamilies_one_eq_meshOperators (ha : a ≠ 0)
    (hH : weakenedMeanField γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ X' π ψL a b z
        (fun v ↦ ψ₀ v.1) 1 =
      ((a * b : ℝ) : ℂ) • ((penalizedOperatorC γ w ρ p β₁ (m + ρ / 2 * ∑ i, w i) Γ π ψL z
        (fun v ↦ ψ₀ v.1) fun _ ↦ ((a * b : ℝ) : ℂ))⁻¹ *
        blockLiftUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
          (fun v ↦ ψ₀ v.1)))
    (hM : ∑ Z, weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ X' π
        ψL a b z (fun v ↦ ψ₀ v.1) Z =
      ((a * b ^ 2 : ℝ) : ℂ) • (blockAverageUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
          (fun v ↦ ψ₀ v.1) *
        (penalizedOperatorC γ w ρ p β₁ (m + ρ / 2 * ∑ i, w i) Γ π ψL z
          (fun v ↦ ψ₀ v.1) fun _ ↦ ((a * b : ℝ) : ℂ))⁻¹ *
        blockLiftUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
          (fun v ↦ ψ₀ v.1)))
    (hG : weakenedCovariance γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ X' π ψL a b c
        z (fun v ↦ ψ₀ v.1) 1 =
      ((b : ℂ) • 1 + (c : ℂ) • blockMeanUnits (s := s) π ψL -
        ∑ Z, weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ X'
          π ψL a b z (fun v ↦ ψ₀ v.1) Z)⁻¹) :
    weakenedMeanField γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ X' π ψL a b z
        (fun v ↦ ψ₀ v.1) 1 = meanFieldC p γ w ρ β₁ a b (a⁻¹ * m) z ψ₀ ∧
      ∑ Z, weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ X' π ψL a b z
          (fun v ↦ ψ₀ v.1) Z =
        (b : ℂ) • 1 - coarseOperatorC p γ w ρ β₁ a b (a⁻¹ * m) z ψ₀ ∧
      weakenedCovariance γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ X' π ψL a b c z
          (fun v ↦ ψ₀ v.1) 1 =
        (coarseOperatorC p γ w ρ β₁ a b (a⁻¹ * m) z ψ₀ +
          (c : ℂ) • blockMeanUnits (s := s) π ψL)⁻¹ := by
  have hS := (smul_eq_sub_coarseOperatorC_one_iff p γ w ρ β₁ b z ψ₀ ha m _).1
    (smul_sum_weakenedDiracPrimitive_eq_sub_coarseOperatorC γ w ρ p L ℓ₁ β₁ m sc Γ X' π ψL a b z
      ψ₀ hw hM)
  refine ⟨?_, hS, ?_⟩
  · rw [weakenedMeanField_one_eq_meanFieldC γ w ρ p L ℓ₁ β₁ m sc Γ X' π ψL a b z ψ₀ hw hH,
      meanFieldC_eq_meanFieldC_one p γ w ρ β₁ b (a⁻¹ * m) z ψ₀ ha, mul_inv_cancel_left₀ ha]
  · rw [hG, hS]
    congr 1
    abel

end Mesh

end AffineSignedPerm

namespace AbelianGauge

open Function CubicalCell ChamberDirac AffineSignedPerm Extraction LatticeGauge
  LatticeGauge.Abelian

section Step

variable (L : ℕ) [NeZero L] (k N : ℕ) [NeZero N] {K : ℕ} [NeZero K] {κ' : Type*} [Fintype κ']
  [DecidableEq κ'] (X' : (Fin 3 → ZMod K) → Finset κ') (sc : ℕ) (ρ m₀ q : ℝ)
  (B : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℂ)

/-- **B1: the kernel families recover the step's operators at full strength** (QED3.tex
31a47c5 l.12748–12751: `H_k(1, B) = H_k(B)`, `Γ_k(1, B) = Γ_k(B)`, `∑_X M_k(X, B) = b_k - D_k(B)`,
`k ≥ 1`), at the data of lane C9's chain (`chamberActivityLogarithm`: chamber Dirac matrices,
standard weights, `p = torusCast`, unit blocks `torusBlockIndex (L^k) (L N)`, `L`-blocks
`torusBlockIndex L N`, `γ₅`, `a = 1/L^k`, `b_k`, `c = L⁻¹`, the unit-mesh mass `m₀`, the link
field `e^{iqA}`, the fine phases `e^{iqτ_k A}` and the transported coarse phases
`e^{iqτ A(z', z)}`, `A = B ∘ equivCubicalCell⁻¹`), for every link field `B` of the level-`k` torus:
the weakened mean field at `t = 1` is the step's `meanFieldC`, the local Dirac primitives sum to
`b_k - D_k(B)` and the weakened covariance at `t = 1` is `K_k(B)⁻¹`,
`K_k(B) = terminalFineMaps D_k(B) 𝒜(B) 𝒜♯(B) (1/L)` with the one-step maps of
`chamberBlockPhase` — all in the objects of the density at the step data (`linkPhaseC q B`,
`chamberSitePhase L k q B`, mesh `L^{-k}`, printed mass `μ = L^k m₀`). REDUCTION on the three
values at `t = 1` of `exists_weakenedFamiliesC_spec` at these data (`hH`, `hM`, `hG`); the
identification is `weakenedFamilies_one_eq_meshOperators` with the bridges
`expPhaseC_nestedPhaseMap_eq_chamberSitePhase`, `linkPhaseC_eq_expLinkC` and
`blockLiftUnits_mul_blockAverageUnits_chamberBlockPhase`. -/
theorem chamberWeakenedFamilies_one_eq {μ : ℝ} (hμ : μ = (L : ℝ) ^ k * m₀)
    (hH : weakenedMeanField chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        (ZMod.torusCast (L ^ k * (L * N))) L (L ^ k) (torusBlockIndex (L ^ k) (L * N))
        (m₀ + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) sc chamberGammaFive X'
        (torusBlockIndex L N)
        (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * N))) L k (L * N))
          fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
        (1 / ((L ^ k : ℕ) : ℝ)) (blockPenaltyCoeff L k)
        (expLinkC q fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
        (expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N))) L k ZMod.torusLift)
          fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) 1 =
      ((1 / ((L ^ k : ℕ) : ℝ) * blockPenaltyCoeff L k : ℝ) : ℂ) •
        ((penalizedOperatorC chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (ZMod.torusCast (L ^ k * (L * N))) (torusBlockIndex (L ^ k) (L * N))
          (m₀ + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) chamberGammaFive
          (torusBlockIndex L N)
          (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * N))) L k (L * N))
            fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
          (expLinkC q fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
          (expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N))) L k ZMod.torusLift)
            fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
          fun _ ↦ ((1 / ((L ^ k : ℕ) : ℝ) * blockPenaltyCoeff L k : ℝ) : ℂ))⁻¹ *
        blockLiftUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : (Fin 3 → ZMod (L ^ k * (L * N))) × SignedPerm (Fin 3) ↦
            torusBlockIndex (L ^ k) (L * N) v.1)
          (expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N))) L k ZMod.torusLift)
            fun c ↦ B (LatticeLink.equivCubicalCell.symm c))))
    (hM : ∑ Z, weakenedDiracPrimitive chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        (ZMod.torusCast (L ^ k * (L * N))) L (L ^ k) (torusBlockIndex (L ^ k) (L * N))
        (m₀ + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) sc chamberGammaFive X'
        (torusBlockIndex L N)
        (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * N))) L k (L * N))
          fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
        (1 / ((L ^ k : ℕ) : ℝ)) (blockPenaltyCoeff L k)
        (expLinkC q fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
        (expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N))) L k ZMod.torusLift)
          fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) Z =
      ((1 / ((L ^ k : ℕ) : ℝ) * blockPenaltyCoeff L k ^ 2 : ℝ) : ℂ) •
        (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : (Fin 3 → ZMod (L ^ k * (L * N))) × SignedPerm (Fin 3) ↦
            torusBlockIndex (L ^ k) (L * N) v.1)
          (expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N))) L k ZMod.torusLift)
            fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) *
        (penalizedOperatorC chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (ZMod.torusCast (L ^ k * (L * N))) (torusBlockIndex (L ^ k) (L * N))
          (m₀ + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) chamberGammaFive
          (torusBlockIndex L N)
          (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * N))) L k (L * N))
            fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
          (expLinkC q fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
          (expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N))) L k ZMod.torusLift)
            fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
          fun _ ↦ ((1 / ((L ^ k : ℕ) : ℝ) * blockPenaltyCoeff L k : ℝ) : ℂ))⁻¹ *
        blockLiftUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : (Fin 3 → ZMod (L ^ k * (L * N))) × SignedPerm (Fin 3) ↦
            torusBlockIndex (L ^ k) (L * N) v.1)
          (expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N))) L k ZMod.torusLift)
            fun c ↦ B (LatticeLink.equivCubicalCell.symm c))))
    (hG : weakenedCovariance chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        (ZMod.torusCast (L ^ k * (L * N))) L (L ^ k) (torusBlockIndex (L ^ k) (L * N))
        (m₀ + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) sc chamberGammaFive X'
        (torusBlockIndex L N)
        (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * N))) L k (L * N))
          fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
        (1 / ((L ^ k : ℕ) : ℝ)) (blockPenaltyCoeff L k) (L : ℝ)⁻¹
        (expLinkC q fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
        (expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N))) L k ZMod.torusLift)
          fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) 1 =
      ((blockPenaltyCoeff L k : ℂ) • 1 + (((L : ℝ)⁻¹ : ℝ) : ℂ) •
          blockMeanUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L N)
            (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * N))) L k (L * N))
              fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) -
        ∑ Z, weakenedDiracPrimitive chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (ZMod.torusCast (L ^ k * (L * N))) L (L ^ k) (torusBlockIndex (L ^ k) (L * N))
          (m₀ + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) sc chamberGammaFive X'
          (torusBlockIndex L N)
          (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * N))) L k (L * N))
            fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
          (1 / ((L ^ k : ℕ) : ℝ)) (blockPenaltyCoeff L k)
          (expLinkC q fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
          (expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N))) L k ZMod.torusLift)
            fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) Z)⁻¹) :
    weakenedMeanField chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        (ZMod.torusCast (L ^ k * (L * N))) L (L ^ k) (torusBlockIndex (L ^ k) (L * N))
        (m₀ + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) sc chamberGammaFive X'
        (torusBlockIndex L N)
        (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * N))) L k (L * N))
          fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
        (1 / ((L ^ k : ℕ) : ℝ)) (blockPenaltyCoeff L k)
        (expLinkC q fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
        (expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N))) L k ZMod.torusLift)
          fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) 1 =
      meanFieldC (ZMod.torusCast (L ^ k * (L * N))) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B) ∧
    ∑ Z, weakenedDiracPrimitive chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        (ZMod.torusCast (L ^ k * (L * N))) L (L ^ k) (torusBlockIndex (L ^ k) (L * N))
        (m₀ + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) sc chamberGammaFive X'
        (torusBlockIndex L N)
        (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * N))) L k (L * N))
          fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
        (1 / ((L ^ k : ℕ) : ℝ)) (blockPenaltyCoeff L k)
        (expLinkC q fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
        (expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N))) L k ZMod.torusLift)
          fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) Z =
      (blockPenaltyCoeff L k : ℂ) • 1 -
        coarseOperatorC (ZMod.torusCast (L ^ k * (L * N))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q B)
          (chamberSitePhase L k q B) ∧
    weakenedCovariance chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        (ZMod.torusCast (L ^ k * (L * N))) L (L ^ k) (torusBlockIndex (L ^ k) (L * N))
        (m₀ + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) sc chamberGammaFive X'
        (torusBlockIndex L N)
        (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * N))) L k (L * N))
          fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
        (1 / ((L ^ k : ℕ) : ℝ)) (blockPenaltyCoeff L k) (L : ℝ)⁻¹
        (expLinkC q fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
        (expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N))) L k ZMod.torusLift)
          fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) 1 =
      (terminalFineMaps (coarseOperatorC (ZMod.torusCast (L ^ k * (L * N))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q B)
          (chamberSitePhase L k q B))
        (blockAverageUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L N)
          (chamberBlockPhase L k N q B))
        (blockLiftUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L N)
          (chamberBlockPhase L k N q B)) (1 / (L : ℝ)))⁻¹ := by
  have hψ := expPhaseC_nestedPhaseMap_eq_chamberSitePhase L k q B
  have hβ : (fun x : Fin 3 → ZMod (L ^ k * (L * N)) ↦
      torusBlockIndex (L ^ k) (L * N) (siteCast rfl x)) = torusBlockIndex (L ^ k) (L * N) :=
    funext fun x ↦ by rw [siteCast_rfl]
  have ha : (1 / ((L ^ k : ℕ) : ℝ)) ≠ 0 :=
    one_div_ne_zero (Nat.cast_ne_zero.2 (pow_ne_zero _ (NeZero.ne L)))
  have hmass : (1 / ((L ^ k : ℕ) : ℝ))⁻¹ * m₀ = μ := by
    rw [one_div, inv_inv, hμ, Nat.cast_pow]
  rw [hψ] at hH hM hG ⊢
  obtain ⟨h1, h2, h3⟩ := weakenedFamilies_one_eq_meshOperators chamberGamma
    ![6, 6 * √2, 6 * √2, 6] ρ (ZMod.torusCast (L ^ k * (L * N))) L (L ^ k)
    (torusBlockIndex (L ^ k) (L * N)) m₀ sc chamberGammaFive X' (torusBlockIndex L N)
    (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * N))) L k (L * N))
      fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
    (1 / ((L ^ k : ℕ) : ℝ)) (blockPenaltyCoeff L k) (L : ℝ)⁻¹
    (expLinkC q fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) (chamberSitePhase L k q B)
    sum_smul_bondDirection_standard ha hH hM hG
  rw [hβ, ← one_div, ← hmass, linkPhaseC_eq_expLinkC]
  refine ⟨h1, h2, ?_⟩
  rw [h3, ChamberDirac.terminalFineMaps,
    blockLiftUnits_mul_blockAverageUnits_chamberBlockPhase L k q B N, one_div (L : ℝ)]
  rfl

/-- **B1 from the transported frame** (QED3.tex 31a47c5 l.12748–12751; Divergences
DEF-CHAMBER-HK-PHASE): if the weakened families at the chain's data in the transported frame
(fine phases `e^{iqτ_{k+1} A}`, coarse phases `1`, the frame of the carrier's gauge forms) take the
three exact values at `t = 1` (`hH`, `hM`, `hG`, as `exists_weakenedFamiliesC_one_of_gauge` gives
them), then the families at the source phases `(e^{iqτ_k A}, e^{iqτA(z', z)})` of lane C9's chain
recover the step's operators: `H(1) = H_k(B)`, `∑_X M(X) = b_k - D_k(B)`, `Γ(1) = K_k(B)⁻¹`
(`chamberWeakenedFamilies_one_eq`), for odd `L`, every `k` and every link field `B`. The frame
change is `weakenedFamilies_one_frame` at `τ_{k+1} = τ_k + τ(z', z) ∘ β₁`
(`coarseTransportMap_frame_conditions`). REDUCTION on `hH`, `hM`, `hG`. -/
theorem chamberWeakenedFamilies_one_eq_of_transported (hL : Odd L) {μ : ℝ}
    (hμ : μ = (L : ℝ) ^ k * m₀)
    (hH : weakenedMeanField chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        (ZMod.torusCast (L ^ k * (L * N))) L (L ^ k) (torusBlockIndex (L ^ k) (L * N))
        (m₀ + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) sc chamberGammaFive X'
        (torusBlockIndex L N) 1
        (1 / ((L ^ k : ℕ) : ℝ)) (blockPenaltyCoeff L k)
        (expLinkC q fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
        (expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N))) L (k + 1) ZMod.torusLift)
          fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) 1 =
      ((1 / ((L ^ k : ℕ) : ℝ) * blockPenaltyCoeff L k : ℝ) : ℂ) •
        ((penalizedOperatorC chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (ZMod.torusCast (L ^ k * (L * N))) (torusBlockIndex (L ^ k) (L * N))
          (m₀ + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) chamberGammaFive
          (torusBlockIndex L N) 1
          (expLinkC q fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
          (expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N))) L (k + 1) ZMod.torusLift)
            fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
          fun _ ↦ ((1 / ((L ^ k : ℕ) : ℝ) * blockPenaltyCoeff L k : ℝ) : ℂ))⁻¹ *
        blockLiftUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : (Fin 3 → ZMod (L ^ k * (L * N))) × SignedPerm (Fin 3) ↦
            torusBlockIndex (L ^ k) (L * N) v.1)
          (expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N))) L (k + 1) ZMod.torusLift)
            fun c ↦ B (LatticeLink.equivCubicalCell.symm c))))
    (hM : ∑ Z, weakenedDiracPrimitive chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        (ZMod.torusCast (L ^ k * (L * N))) L (L ^ k) (torusBlockIndex (L ^ k) (L * N))
        (m₀ + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) sc chamberGammaFive X'
        (torusBlockIndex L N) 1
        (1 / ((L ^ k : ℕ) : ℝ)) (blockPenaltyCoeff L k)
        (expLinkC q fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
        (expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N))) L (k + 1) ZMod.torusLift)
          fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) Z =
      ((1 / ((L ^ k : ℕ) : ℝ) * blockPenaltyCoeff L k ^ 2 : ℝ) : ℂ) •
        (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : (Fin 3 → ZMod (L ^ k * (L * N))) × SignedPerm (Fin 3) ↦
            torusBlockIndex (L ^ k) (L * N) v.1)
          (expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N))) L (k + 1) ZMod.torusLift)
            fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) *
        (penalizedOperatorC chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (ZMod.torusCast (L ^ k * (L * N))) (torusBlockIndex (L ^ k) (L * N))
          (m₀ + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) chamberGammaFive
          (torusBlockIndex L N) 1
          (expLinkC q fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
          (expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N))) L (k + 1) ZMod.torusLift)
            fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
          fun _ ↦ ((1 / ((L ^ k : ℕ) : ℝ) * blockPenaltyCoeff L k : ℝ) : ℂ))⁻¹ *
        blockLiftUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : (Fin 3 → ZMod (L ^ k * (L * N))) × SignedPerm (Fin 3) ↦
            torusBlockIndex (L ^ k) (L * N) v.1)
          (expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N))) L (k + 1) ZMod.torusLift)
            fun c ↦ B (LatticeLink.equivCubicalCell.symm c))))
    (hG : weakenedCovariance chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        (ZMod.torusCast (L ^ k * (L * N))) L (L ^ k) (torusBlockIndex (L ^ k) (L * N))
        (m₀ + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) sc chamberGammaFive X'
        (torusBlockIndex L N) 1
        (1 / ((L ^ k : ℕ) : ℝ)) (blockPenaltyCoeff L k) (L : ℝ)⁻¹
        (expLinkC q fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
        (expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N))) L (k + 1) ZMod.torusLift)
          fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) 1 =
      ((blockPenaltyCoeff L k : ℂ) • 1 + (((L : ℝ)⁻¹ : ℝ) : ℂ) •
          blockMeanUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L N) 1 -
        ∑ Z, weakenedDiracPrimitive chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (ZMod.torusCast (L ^ k * (L * N))) L (L ^ k) (torusBlockIndex (L ^ k) (L * N))
          (m₀ + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) sc chamberGammaFive X'
          (torusBlockIndex L N) 1
          (1 / ((L ^ k : ℕ) : ℝ)) (blockPenaltyCoeff L k)
          (expLinkC q fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
          (expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N))) L (k + 1) ZMod.torusLift)
            fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) Z)⁻¹) :
    weakenedMeanField chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        (ZMod.torusCast (L ^ k * (L * N))) L (L ^ k) (torusBlockIndex (L ^ k) (L * N))
        (m₀ + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) sc chamberGammaFive X'
        (torusBlockIndex L N)
        (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * N))) L k (L * N))
          fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
        (1 / ((L ^ k : ℕ) : ℝ)) (blockPenaltyCoeff L k)
        (expLinkC q fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
        (expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N))) L k ZMod.torusLift)
          fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) 1 =
      meanFieldC (ZMod.torusCast (L ^ k * (L * N))) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B) ∧
    ∑ Z, weakenedDiracPrimitive chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        (ZMod.torusCast (L ^ k * (L * N))) L (L ^ k) (torusBlockIndex (L ^ k) (L * N))
        (m₀ + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) sc chamberGammaFive X'
        (torusBlockIndex L N)
        (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * N))) L k (L * N))
          fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
        (1 / ((L ^ k : ℕ) : ℝ)) (blockPenaltyCoeff L k)
        (expLinkC q fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
        (expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N))) L k ZMod.torusLift)
          fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) Z =
      (blockPenaltyCoeff L k : ℂ) • 1 -
        coarseOperatorC (ZMod.torusCast (L ^ k * (L * N))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q B)
          (chamberSitePhase L k q B) ∧
    weakenedCovariance chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        (ZMod.torusCast (L ^ k * (L * N))) L (L ^ k) (torusBlockIndex (L ^ k) (L * N))
        (m₀ + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) sc chamberGammaFive X'
        (torusBlockIndex L N)
        (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * N))) L k (L * N))
          fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
        (1 / ((L ^ k : ℕ) : ℝ)) (blockPenaltyCoeff L k) (L : ℝ)⁻¹
        (expLinkC q fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
        (expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N))) L k ZMod.torusLift)
          fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) 1 =
      (terminalFineMaps (coarseOperatorC (ZMod.torusCast (L ^ k * (L * N))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q B)
          (chamberSitePhase L k q B))
        (blockAverageUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L N)
          (chamberBlockPhase L k N q B))
        (blockLiftUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L N)
          (chamberBlockPhase L k N q B)) (1 / (L : ℝ)))⁻¹ := by
  obtain ⟨h1, h2, h3⟩ := weakenedFamilies_one_frame chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
    (ZMod.torusCast (L ^ k * (L * N))) L (L ^ k) (torusBlockIndex (L ^ k) (L * N))
    (m₀ + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) sc chamberGammaFive X'
    (torusBlockIndex L N) (1 / ((L ^ k : ℕ) : ℝ)) (blockPenaltyCoeff L k) (L : ℝ)⁻¹
    (expLinkC q fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) (ZMod.torusCast_single _)
    q (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N))) L (k + 1) ZMod.torusLift)
    (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N))) L k ZMod.torusLift)
    (coarseTransportMap (ZMod.torusCast (L ^ k * (L * N))) L k (L * N))
    (coarseTransportMap_frame_conditions (n := 2) (N' := N) k hL).1 _ hH hM hG
  exact chamberWeakenedFamilies_one_eq L k N X' sc ρ m₀ q B hμ h1 h2 h3

end Step

end AbelianGauge
