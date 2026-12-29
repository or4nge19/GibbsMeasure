/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.ZeroRowCalibration
public import GibbsMeasure.Model.ChamberDirac.WeakenedCovarianceGauge

/-!
# The weakened families from given chart zero-field bounds (calibration of `a'`, S3(c))

The input forms of the carrier's one-constant-set specifications of the weakened families
(reductions of FBM1 Propositions 4.1–4.3 and NLM1's Hölder rows; NOT the source statements:
the carrier's `ℓ¹`-weighted pair-row norm and its `C_V(ϑ)`, `C_C(ϑ)` in place of `N_γ` and the
printed constants, Divergences DEF-W111-SCALE (13)). In place of the existential constants of
`exists_weakenedFamiliesC_holder_spec`, the rate `ϑ` and the constant `C` are given, and the
zero-field inverse and Hölder bounds of the auxiliary chart torus (eq:zero-row-bounds, QED3.tex
31a47c5 l.7155–7157, at `C ℓ₁`) are hypotheses; the conclusions hold at every `C' ≥ e^{3ϑ} C`
and `C_C ≥ C_C(ϑ)` (`holderParametrix_blockedChamberDirac_of_zeroRowBounds`).

## Main results

* `AffineSignedPerm.weakenedFamiliesC_holder_spec_of_zeroRowBounds`: the input form of
  `exists_weakenedFamiliesC_holder_spec`.
* `AffineSignedPerm.weakenedFamiliesC_holder_spec_of_gauge_of_zeroRowBounds`: the input form of
  `exists_weakenedFamiliesC_holder_spec_of_gauge` (the body of `WeakenedHolderGaugeBounds` with
  the chart bounds as hypotheses).
* `AffineSignedPerm.weakenedFamiliesC_covariance_spec_of_gauge_of_zeroRowBounds`: the input form
  of the covariance part of `exists_weakenedFamiliesC_covariance_spec_of_gauge` (the body of
  `WeakenedCovarianceGaugeBounds`); with the previous one at the same data, its one constant set.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell Parametrix
open scoped Kronecker NNReal

namespace AffineSignedPerm

section HolderSpecInput

universe uQ

open ChamberDirac

variable {s : Type*} [DecidableEq s] [Fintype s]

/-- **Reduction of FBM1 Propositions 4.2, 4.3 and the Hölder rows at a complex connection, from
given chart zero-field bounds** (the input form of `exists_weakenedFamiliesC_holder_spec`; three
dimensions; eq:zero-row-bounds, QED3.tex 31a47c5 l.7155–7157, as INPUT at the auxiliary chart
torus for both coefficient families, FBM1's penalty coefficients `blockPenaltyCoeffs a b' c' 0`
and the constant `a b'`; NOT the source statements: the carrier's `ℓ¹`-weighted pair-row norm,
`C_V(ϑ)`, `C_C(ϑ)` in place of `N_γ` and the printed constants, Divergences DEF-W111-SCALE (13)).
For every rate `ϑ > 0`, `C ≥ 0`, `C' ≥ e^{3ϑ} C` and `C_C ≥ C_C(ϑ)`: if the four chart bounds hold
at `C ℓ₁` and `C_V(ϑ) δ C ℓ₁ ≤ 1/2`, every conclusion of `exists_weakenedFamiliesC_holder_spec`
holds at `(ϑ, C', C_C)` (`holderParametrix_blockedChamberDirac_of_zeroRowBounds` at both
coefficient families, then the constant-explicit forms `weakenedFamiliesC_spec_of_local` and
`weightedRowNorm_holderQuotient_mul_weakenedSum_perturbedPolymerKernel_le_of_local`). The
hypotheses `0 ≤ α` and `m ≤ 1/ℓ₁` of the existential form are not needed and are dropped. -/
theorem weakenedFamiliesC_holder_spec_of_zeroRowBounds
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ) {α : ℝ} (hα1 : α ≤ 1)
    {ϑ : ℝ} (hϑ : 0 < ϑ) {C C' CC : ℝ} (hC : 0 ≤ C) (hC' : Real.exp (3 * ϑ) * C ≤ C')
    (hCC : Real.pi * (Real.exp ϑ * (Fintype.card s * (|w 3| / 2 * (|ρ| + 1))) +
      4 * (b * (3 * L * ((1 + (Fintype.card s : ℝ)) / 2 * (2 * Real.exp (3 * ϑ * L)))))) ≤ CC) :
      ∀ {B B₁ Bc : Type*} [DecidableEq B] [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc]
      (N : ℕ) [NeZero N]
      (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ (ℓ₁ : ℕ) [NeZero ℓ₁] (β : (Fin 3 → ZMod N) → B), IsTorusBlocks (L * ℓ₁) β →
      ∀ (β₁ : (Fin 3 → ZMod N) → B₁), IsTorusBlocks ℓ₁ β₁ →
      ∀ (φ₁ : (Fin 3 → ZMod N) × SignedPerm (Fin 3) → Circle),
      blockMean (s := s)
          (fun v : (Fin 3 → ZMod N) × SignedPerm (Fin 3) ↦ β v.1) 1 *
          blockMean (fun v ↦ β₁ v.1) φ₁ = blockMean (fun v ↦ β v.1) 1 →
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ (a b' c' : ℝ), 0 < b' → 0 ≤ c' →
      (∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ^ 2 ≤ b / ℓ₁ * (blockPenaltyCoeffs a b' c' 0 x).re) →
      (∀ σ, 0 ≤ (blockPenaltyCoeffs a b' c' 0 (σ, false)).re) →
      (∀ σ, κ / ℓ₁ ≤ (blockPenaltyCoeffs a b' c' 0 (σ, true)).re) →
      ‖((a * b' : ℝ) : ℂ)‖ ^ 2 ≤ b / ℓ₁ * (a * b') → 0 ≤ a * b' → κ / ℓ₁ ≤ a * b' →
      ∀ m : ℝ, 0 ≤ m →
      ∀ (sc K : ℕ) [NeZero K], sc * K = N → L * ℓ₁ ∣ sc → Odd (sc / (L * ℓ₁)) →
      3 * sc + L * ℓ₁ ≤ N → 4 * (L * ℓ₁) < sc →
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin 3 → ZMod (chartSide (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2))) ×
            SignedPerm (Fin 3)) × s ↦ torusDist x.1.1 x'.1.1))
          (blockedChamberDirac γ w ρ (ZMod.torusCast _) (m + ρ / 2 * ∑ i, w i) (fun _ ↦ 1)
            (1 ⊗ₖ Γ)
            (blockMean (fun v : (Fin 3 → ZMod (chartSide (L * ℓ₁)
              (3 * (sc / (L * ℓ₁)) / 2))) × SignedPerm (Fin 3) ↦
                fun ν ↦ (v.1 ν).val / ℓ₁) 1)
            (blockMean (fun v : (Fin 3 → ZMod (chartSide (L * ℓ₁)
              (3 * (sc / (L * ℓ₁)) / 2))) × SignedPerm (Fin 3) ↦
                fun ν ↦ (v.1 ν).val / (L * ℓ₁)) 1)
                (blockPenaltyCoeffs a b' c' 0))⁻¹ : ℝ) ≤ C * ℓ₁ →
      (∀ (Q : Type uQ) [Fintype Q] (fst snd : Q → (Fin 3 → ZMod (chartSide (L * ℓ₁)
          (3 * (sc / (L * ℓ₁)) / 2))) × SignedPerm (Fin 3)),
        (∀ q, ZMod.torusSupDist (fst q).1 (snd q).1 ≤ ℓ₁) →
        (weightedRowNorm (expWeight (ϑ / ℓ₁)
            (fun r x' ↦ torusDist (fst (r : Q × s).1).1 (x' : ((Fin 3 → ZMod (chartSide
              (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2))) × SignedPerm (Fin 3)) × s).1.1))
            (Matrix.holderQuotient (s := s) fst snd
              (fun q ↦ (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / ℓ₁) ^ α)
                (1 : Q → ℂ) *
              (blockedChamberDirac γ w ρ (ZMod.torusCast _) (m + ρ / 2 * ∑ i, w i)
                (fun _ ↦ 1) (1 ⊗ₖ Γ)
                (blockMean (fun v : (Fin 3 → ZMod (chartSide (L * ℓ₁)
                  (3 * (sc / (L * ℓ₁)) / 2))) × SignedPerm (Fin 3) ↦
                    fun ν ↦ (v.1 ν).val / ℓ₁) 1)
                (blockMean (fun v : (Fin 3 → ZMod (chartSide (L * ℓ₁)
                  (3 * (sc / (L * ℓ₁)) / 2))) × SignedPerm (Fin 3) ↦
                    fun ν ↦ (v.1 ν).val / (L * ℓ₁)) 1)
                (blockPenaltyCoeffs a b' c' 0))⁻¹) : ℝ) ≤ C * ℓ₁) →
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin 3 → ZMod (chartSide (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2))) ×
            SignedPerm (Fin 3)) × s ↦ torusDist x.1.1 x'.1.1))
          (blockedChamberDirac γ w ρ (ZMod.torusCast _) (m + ρ / 2 * ∑ i, w i) (fun _ ↦ 1)
            (1 ⊗ₖ Γ)
            (blockMean (fun v : (Fin 3 → ZMod (chartSide (L * ℓ₁)
              (3 * (sc / (L * ℓ₁)) / 2))) × SignedPerm (Fin 3) ↦
                fun ν ↦ (v.1 ν).val / ℓ₁) 1)
            (blockMean (fun v : (Fin 3 → ZMod (chartSide (L * ℓ₁)
              (3 * (sc / (L * ℓ₁)) / 2))) × SignedPerm (Fin 3) ↦
                fun ν ↦ (v.1 ν).val / (L * ℓ₁)) 1)
                (fun _ ↦ ((a * b' : ℝ) : ℂ)))⁻¹ : ℝ) ≤ C * ℓ₁ →
      (∀ (Q : Type uQ) [Fintype Q] (fst snd : Q → (Fin 3 → ZMod (chartSide (L * ℓ₁)
          (3 * (sc / (L * ℓ₁)) / 2))) × SignedPerm (Fin 3)),
        (∀ q, ZMod.torusSupDist (fst q).1 (snd q).1 ≤ ℓ₁) →
        (weightedRowNorm (expWeight (ϑ / ℓ₁)
            (fun r x' ↦ torusDist (fst (r : Q × s).1).1 (x' : ((Fin 3 → ZMod (chartSide
              (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2))) × SignedPerm (Fin 3)) × s).1.1))
            (Matrix.holderQuotient (s := s) fst snd
              (fun q ↦ (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / ℓ₁) ^ α)
                (1 : Q → ℂ) *
              (blockedChamberDirac γ w ρ (ZMod.torusCast _) (m + ρ / 2 * ∑ i, w i)
                (fun _ ↦ 1) (1 ⊗ₖ Γ)
                (blockMean (fun v : (Fin 3 → ZMod (chartSide (L * ℓ₁)
                  (3 * (sc / (L * ℓ₁)) / 2))) × SignedPerm (Fin 3) ↦
                    fun ν ↦ (v.1 ν).val / ℓ₁) 1)
                (blockMean (fun v : (Fin 3 → ZMod (chartSide (L * ℓ₁)
                  (3 * (sc / (L * ℓ₁)) / 2))) × SignedPerm (Fin 3) ↦
                    fun ν ↦ (v.1 ν).val / (L * ℓ₁)) 1)
                (fun _ ↦ ((a * b' : ℝ) : ℂ)))⁻¹) : ℝ) ≤ C * ℓ₁) →
      ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (X' : (Fin 3 → ZMod K) → Finset κ')
        (Kc : ℕ), (∀ k, #(X' k) ≤ Kc) → ∀ r : ℝ, 1 ≤ r →
      ∀ (u : CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → Circle)
        (φ₁' φL : (Fin 3 → ZMod N) × SignedPerm (Fin 3) → Circle)
        (g : (Fin 3 → ZMod K) → (Fin 3 → ZMod N) → Circle) (δ : ℝ), 0 ≤ δ →
      (∀ k x μ, x ∈ cubeSites sc K (cubeNeighbours k) →
        ‖(u (linkEquiv (x, μ)) : ℂ) - gaugeLinkField p (g k) (linkEquiv (x, μ))‖ ≤ δ) →
      (∀ k, ∃ c₁ : B₁ → Circle, ∀ v : (Fin 3 → ZMod N) × SignedPerm (Fin 3),
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φ₁' v : ℂ) -
            (φ₁ v * g k v.1 * c₁ (β₁ v.1) : Circle)‖ ≤ ℓ₁ * δ) →
      (∀ k, ∃ cL : B → Circle, ∀ v : (Fin 3 → ZMod N) × SignedPerm (Fin 3),
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φL v : ℂ) -
            (g k v.1 * cL (β v.1) : Circle)‖ ≤ ℓ₁ * δ) →
      (Real.exp ϑ * (Fintype.card s * (|w 3| / 2 * (|ρ| + 1))) +
        4 * b * ((1 + Fintype.card s) / 2) * (4 * Real.exp (3 * ϑ * L))) * δ * (C * ℓ₁) ≤
          1 / 2 →
      ∀ (Y : Type uQ) [Finite Y] (fst snd : Y → (Fin 3 → ZMod N) × SignedPerm (Fin 3)),
      (∀ q, ZMod.torusSupDist (fst q).1 (snd q).1 ≤ ℓ₁) → ∀ (U : Y → ℂ) (θ : ℝ≥0),
      (∀ k q, (fst q).1 ∈ cubeSites sc K (cubeNeighbours k) → (snd q).1 ∈ cubeSites sc K
          (cubeNeighbours k) →
        ‖U q * (g k (fst q).1 : ℂ) * starRingEnd ℂ (g k (snd q).1) - 1‖ ≤
          θ * (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / ℓ₁) ^ α) →
      ∀ (π : B₁ → Bc) (ψL : B₁ → ℂˣ),
      let P := blockMeanUnits (s := s) π ψL
      ∀ (z : CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℂ)
        (ψ : (Fin 3 → ZMod N) × SignedPerm (Fin 3) → ℂˣ) (e ε₁ h v₁ v₂ : ℝ),
      0 ≤ ε₁ → 0 ≤ h → (∀ l, ‖z l - u l‖ ≤ ε₁ ∧ ‖(z l)⁻¹ - ((u l : ℂ))⁻¹‖ ≤ ε₁) →
      (∀ (r : SignedPerm (Fin 3)) (σ : s),
        ∑ τ, ‖bondHopping γ w ρ r (Fin.last 3) σ τ‖ ≤ h) →
      Real.exp (ϑ / ℓ₁) * (ε₁ * h) ≤ v₁ →
      (∀ a, (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s ↦
            torusDist x.1.1 x'.1.1))
          (penaltyPiece (1 ⊗ₖ Γ)
            (blockLiftUnits (fun v : (Fin 3 → ZMod N) × SignedPerm (Fin 3) ↦ β₁ v.1)
              ψ * blockAverageUnits (fun v : (Fin 3 → ZMod N) ×
                SignedPerm (Fin 3) ↦ β₁ v.1) ψ)
            (blockLiftUnits (fun v : (Fin 3 → ZMod N) × SignedPerm (Fin 3) ↦ β₁ v.1)
              ψ * P * blockAverageUnits (fun v : (Fin 3 → ZMod N) ×
                SignedPerm (Fin 3) ↦ β₁ v.1) ψ) a -
            penaltyPiece (1 ⊗ₖ Γ) (blockMean (fun v ↦ β₁ v.1) φ₁')
              (blockMean (fun v ↦ β v.1) φL) a) : ℝ) ≤ v₂) →
      (∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ≤ e) → ‖((a * b' : ℝ) : ℂ)‖ ≤ e →
      (∀ a x e', penaltyPiece (1 ⊗ₖ Γ)
          (blockLiftUnits (fun v : (Fin 3 → ZMod N) × SignedPerm (Fin 3) ↦ β₁ v.1)
            ψ * blockAverageUnits (fun v : (Fin 3 → ZMod N) ×
              SignedPerm (Fin 3) ↦ β₁ v.1) ψ)
          (blockLiftUnits (fun v : (Fin 3 → ZMod N) × SignedPerm (Fin 3) ↦ β₁ v.1)
            ψ * P * blockAverageUnits (fun v : (Fin 3 → ZMod N) ×
              SignedPerm (Fin 3) ↦ β₁ v.1) ψ) a x e' ≠ 0 →
        ZMod.torusSupDist x.1.1 e'.1.1 ≤ L * ℓ₁) →
      2 * (v₁ + 4 * e * v₂) * (2 * (C' * ℓ₁)) ≤ 1 / 2 →
      (2 : ℝ) ^ (2 + 3) * r ^ Kc * (CC / sc + (v₁ + 4 * e * v₂)) * (C' * ℓ₁) ≤ 1 / 2 →
      ∀ (c₀ c₁ : ℝ), 0 ≤ c₀ →
      0 ≤ c₁ → (∀ v, ‖(ψ v : ℂ)‖ ≤ c₀) → (∀ v, ‖(((ψ v)⁻¹ : ℂˣ) : ℂ)‖ ≤ c₁) →
      ∀ (dY : B₁ → B₁ → ℝ) (D : ℝ), (∀ x x', (ℓ₁ : ℝ) * dY (β₁ x) (β₁ x') ≤ torusDist x x' + D) →
      (∀ x y z, dY x z ≤ dY x y + dY y z) →
      ∀ (cL₀ cL₁ : ℝ), 0 ≤ cL₀ → 0 ≤ cL₁ →
      (∀ z, ‖(ψL z : ℂ)‖ ≤ cL₀) → (∀ z, ‖(((ψL z)⁻¹ : ℂˣ) : ℂ)‖ ≤ cL₁) →
      ∀ R : ℝ, (∀ z z', π z = π z' → dY z z' ≤ R) →
      let H := weakenedMeanField γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ X' π ψL a b' z ψ
      let G := weakenedCovariance γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ X' π ψL a b' c' z
        ψ
      let Mk := weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ X' π ψL a b' z
        ψ
      let F := penalizedOperatorC γ w ρ p β₁ (m + ρ / 2 * ∑ i, w i) Γ π ψL z ψ
        fun _ ↦ ((a * b' : ℝ) : ℂ)
      let Rk := chartPenalizedOperatorC (K := K) γ w ρ L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i)
          (3 * (sc / (L * ℓ₁)) / 2) sc Γ π ψL
        z ψ fun _ ↦ ((a * b' : ℝ) : ℂ)
      let Q := blockAverageUnits (s := s)
        (fun v : (Fin 3 → ZMod N) × SignedPerm (Fin 3) ↦ β₁ v.1) ψ
      let Q' := blockLiftUnits (s := s)
        (fun v : (Fin 3 → ZMod N) × SignedPerm (Fin 3) ↦ β₁ v.1) ψ
      (∀ t : κ' → ℂ, (∀ i, ‖t i‖ ≤ r) → ∀ x, ∑ e, ‖H t x e‖ ≤
        |a * b'| * (c₁ * (2 ^ (2 + 4) * r ^ Kc * (C' * ℓ₁)))) ∧
      (∀ t : κ' → ℂ, (∀ i, ‖t i‖ ≤ r) → ∀ y y', blockMajorant Prod.fst Prod.fst (G t) y y' ≤
        ((1 + cL₀ * cL₁) / b' * Real.exp (ϑ * R) + |a| * (1 + cL₀ * cL₁) ^ 2 * (c₀ * c₁ *
          (2 ^ (2 + 4) * r ^ Kc * (C' * ℓ₁))) * Real.exp (ϑ / ℓ₁ * D) * Real.exp (ϑ * (R + R))) *
          Real.exp (-(ϑ * dY y y'))) ∧
      (∀ Z y y', blockMajorant Prod.fst Prod.fst (Mk Z) y y' ≤
        |a| * b' ^ 2 * (c₀ * c₁ * (2 ^ (2 + 4) * r ^ Kc * (C' * ℓ₁) / r ^ #Z)) *
          Real.exp (ϑ / ℓ₁ * D) * Real.exp (-(ϑ * dY y y'))) ∧
      IsUnit F ∧
      (∀ k, IsUnit (perturbedLocalOperator L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc Rk F k)) ∧
      (∀ k, IsUnit (perturbedLocalOperatorLeft L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc Rk F k)) ∧
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s ↦
            torusDist x.1.1 x'.1.1))
          (∑ k, (perturbedParametrixPiece L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc Rk F k).map (‖·‖)) : ℝ)
            ≤
        2 ^ (2 + 3) * (C' * ℓ₁) ∧
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s ↦
            torusDist x.1.1 x'.1.1))
          (∑ k, (perturbedParametrixDefect L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc Rk F k).map
              (‖·‖)) : ℝ) ≤ 2 ^ (2 + 3) *
            (CC / sc + (v₁ + 4 * e * v₂)) * (C' * ℓ₁) ∧
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s ↦
            torusDist x.1.1 x'.1.1))
          (∑ k, (perturbedParametrixPieceLeft L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc Rk F k).map
              (‖·‖)) : ℝ) ≤
        2 ^ (2 + 3) * (C' * ℓ₁) ∧
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s ↦
            torusDist x.1.1 x'.1.1))
          (∑ k, (perturbedParametrixDefectLeft L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc Rk F k).map (‖·‖))
            :
              ℝ) ≤ 2 ^ (2 + 3) *
            (CC / sc + (v₁ + 4 * e * v₂)) * (C' * ℓ₁) ∧
      H 1 = ((a * b' : ℝ) : ℂ) • (F⁻¹ * Q') ∧
      ∑ Z, Mk Z = ((a * b' ^ 2 : ℝ) : ℂ) • (Q * F⁻¹ * Q') ∧
      IsUnit ((b' : ℂ) • 1 + (c' : ℂ) • P - ∑ Z, Mk Z) ∧
      G 1 = ((b' : ℂ) • 1 + (c' : ℂ) • P - ∑ Z, Mk Z)⁻¹ ∧
      ∀ t : κ' → ℂ, (∀ i, ‖t i‖ ≤ r) → ∀ q, ∑ e, ‖(Matrix.holderQuotient (s := s) fst snd
          (fun q ↦ (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / ℓ₁) ^ α) U * H t) q e‖ ≤
        |a * b'| * (c₁ * (32 * r ^ Kc * (2 + 2 * θ + 3 * Real.pi) * (C' * ℓ₁)))
    := by
  intro B B₁ Bc _ _ _ _ N _ p hp ℓ₁ _ β hβt β₁ hβ₁t φ₁ hL₁ Γ hΓ hΓΓ a b' c' hb' hc' hdy hfy
    hcy hdi hfi hci m hm0 sc K _ hNK hdvd hodd hN3 hsc hF₀y hH₀y hF₀i hH₀i κ' _ _ X' Kc hX' r hr
    u φ₁' φL g δ hδ hu hφ₁ hφL hsmall Y _ fst snd hshort U θ hU π ψL P z ψ e ε₁ h v₁ v₂ hε₁ hh
    hzu hhop hv₁ hV₂ hey hei hPs hvG hrq c₀ c₁ hc₀ hc₁ hψ₀ hψ₁ dY D hd htri cL₀ cL₁ hcL₀ hcL₁
    hψL₀ hψL₁ R hπ H G Mk F Rk Q Q'
  have : Fintype Y := Fintype.ofFinite Y
  have hℓ₁0' : (0 : ℝ) ≤ ℓ₁ := Nat.cast_nonneg _
  have hCC0 : 0 ≤ CC := le_trans (by positivity) hCC
  have hC'0 : 0 ≤ C' := le_trans (by positivity) hC'
  have h2C : ∀ x : ℝ, x ≤ 2 * (Real.exp (3 * ϑ) * C * ℓ₁) → x ≤ 2 * (C' * ℓ₁) := fun x hx ↦
    hx.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC' hℓ₁0') zero_le_two)
  have hcc : ∀ x : ℝ, x ≤ (Real.pi * (Real.exp ϑ * (Fintype.card s * (|w 3| / 2 * (|ρ| + 1))) +
        4 * (b * (3 * L * ((1 + (Fintype.card s : ℝ)) / 2 * (2 * Real.exp (3 * ϑ * L))))))) / sc →
      x ≤ CC / sc := fun x hx ↦ hx.trans (div_le_div_of_nonneg_right hCC (Nat.cast_nonneg _))
  obtain ⟨-, -, -, -, hlocy, hcommy, -⟩ := holderParametrix_blockedChamberDirac_of_zeroRowBounds γ
    w ρ hγ hγγ hw hρ hw0 L hb hκ hα1 hϑ hC N p hp ℓ₁ β hβt β₁ hβ₁t φ₁ hL₁ Γ hΓ hΓΓ
    (blockPenaltyCoeffs a b' c' 0) hdy hfy hcy m hm0 sc K hNK hdvd hodd hN3 hsc hF₀y hH₀y u φ₁' φL
    g δ hδ hu hφ₁ hφL hsmall Y fst snd hshort U θ hU
  obtain ⟨-, -, -, -, hloci, hcommi, hfirstY⟩ :=
    holderParametrix_blockedChamberDirac_of_zeroRowBounds γ w ρ hγ hγγ hw hρ hw0 L hb hκ hα1 hϑ hC
    N p hp ℓ₁ β hβt β₁ hβ₁t φ₁ hL₁ Γ hΓ hΓΓ
    (fun _ ↦ ((a * b' : ℝ) : ℂ)) (fun _ ↦ by rw [Complex.ofReal_re]; exact hdi)
    (fun _ ↦ by rw [Complex.ofReal_re]; exact hfi) (fun _ ↦ by rw [Complex.ofReal_re]; exact hci)
    m hm0 sc K hNK hdvd hodd hN3 hsc hF₀i hH₀i u φ₁' φL g δ hδ hu hφ₁ hφL hsmall Y fst snd hshort U
    θ hU
  have hspec := weakenedFamiliesC_spec_of_local γ w ρ L hϑ hC'0 hCC0 hp hβt hβ₁t Γ
    hΓΓ a hb' hc' m hNK hdvd hodd hN3 hsc X' hX' hr u φ₁' φL
    (fun k ↦ ⟨(hlocy k).1, h2C _ (hlocy k).2.1⟩) (fun k ↦ hcc _ (hcommy k))
    (fun k ↦ ⟨(hloci k).1, h2C _ (hloci k).2.1⟩) (fun k ↦ hcc _ (hcommi k)) π ψL z ψ e ε₁ h v₁ v₂
    hε₁ hh hzu hhop hv₁ hV₂ hey hei hPs hvG hrq c₀ c₁ hc₀ hc₁ hψ₀ hψ₁ dY D hd htri cL₀ cL₁ hcL₀
    hcL₁ hψL₀ hψL₁ R hπ
  dsimp only at hspec
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, -⟩ := hspec
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, fun t ht q ↦ ?_⟩
  -- the Hölder rows of the weakened mean field
  have hLℓ : 1 ≤ L * ℓ₁ := Nat.one_le_iff_ne_zero.2 (mul_ne_zero (NeZero.ne L) (NeZero.ne ℓ₁))
  have hϑℓ : 0 ≤ ϑ / ℓ₁ := div_nonneg hϑ.le (Nat.cast_nonneg _)
  have hK : 2 ≤ K := by have := three_le_of_three_mul_add_le hNK hN3; omega
  have hv₁0 : 0 ≤ v₁ := le_trans (by positivity) hv₁
  have he0 : 0 ≤ e := (norm_nonneg _).trans hei
  have hv₂0 : 0 ≤ v₂ := (NNReal.coe_nonneg _).trans (hV₂ (true, true))
  have hV₁ : (weightedRowNorm (expWeight (ϑ / ℓ₁)
      (fun x x' : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s ↦ torusDist x.1.1 x'.1.1))
      (chamberDiracC p γ w ρ (m + ρ / 2 * ∑ i, w i) z -
        chamberDirac p γ w ρ (m + ρ / 2 * ∑ i, w i) u) : ℝ) ≤ v₁ := by
    rcases isEmpty_or_nonempty s with hs | hs
    · exact coe_weightedRowNorm_le hv₁0 fun a ↦ (IsEmpty.false a.2).elim
    rw [← chamberDiracC_coe]
    exact (coe_weightedRowNorm_chamberDiracC_sub_le γ w ρ _ hp hϑℓ hε₁
      (fun x ↦ norm_bondPhaseC_sub_le p hε₁ hzu x _) hhop).trans hv₁
  have hCℓ : 0 ≤ C' * ℓ₁ := mul_nonneg hC'0 (Nat.cast_nonneg _)
  have hvG' : (v₁ + 4 * e * v₂) * (2 * (C' * ℓ₁)) ≤ 1 / 2 := by
    have h0 : 0 ≤ (v₁ + 4 * e * v₂) * (2 * (C' * ℓ₁)) := mul_nonneg
      (add_nonneg hv₁0 (mul_nonneg (mul_nonneg zero_le_four he0) hv₂0)) (mul_nonneg zero_le_two hCℓ)
    have h2 : 2 * (v₁ + 4 * e * v₂) * (2 * (C' * ℓ₁)) =
        2 * ((v₁ + 4 * e * v₂) * (2 * (C' * ℓ₁))) := by ring
    linarith only [h0, hvG, h2]
  have hwin : 3 * sc + 3 ≤ 4 * (L * ℓ₁ * (3 * (sc / (L * ℓ₁)) / 2)) := by
    have := window_three_mul_div_two hdvd hodd (R := 0)
      (by have := Nat.pos_of_ne_zero (NeZero.ne (L * ℓ₁)); omega)
    omega
  have hS := weightedRowNorm_holderQuotient_mul_weakenedSum_perturbedPolymerKernel_le_of_local γ w
    ρ L hϑ hC'0 hCC0 hp hβt hβ₁t Γ (fun _ ↦ ((a * b' : ℝ) : ℂ)) m hNK hK hsc
      ((two_mul_mul_three_mul_div_two_add_one hdvd hodd).trans_le hN3)
    (by have := two_mul_mul_three_mul_div_two_add_one hdvd hodd; omega) hwin X' hX'
        hr u φ₁' φL
    (fun k ↦ ⟨(hloci k).1, h2C _ (hloci k).2.1⟩) (fun k ↦ hcc _ (hcommi k)) F
    (weightedRowNorm_blockedChamberDiracC_sub_le γ w ρ p _ z u hV₁ hV₂ (fun _ ↦ hei)) Rk
    (fun k ↦ (weightedRowNorm_chartBlockedChamberDiracC_sub_le γ w ρ hβt hβ₁t
      ((two_mul_mul_three_mul_div_two_add_one hdvd hodd).trans_le hN3) _ hϑℓ hε₁
      hh hzu hhop Γ φ₁' φL hV₂ (fun _ ↦ hei)).trans (by linarith))
    (fun x e' h ↦ torusSupDist_le_of_blockedChamberDiracC_apply_ne_zero γ w ρ _ hp hLℓ hPs h) hvG'
    hrq hshort U θ (fun k Y' ↦ (hfirstY k Y').trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC' hℓ₁0') (by positivity))
      (NNReal.coe_nonneg _))) t ht
  have hℓ₁0 : (0 : ℝ) < ℓ₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ℓ₁)
  have hw1 : ∀ i j, 1 ≤ expWeight (ϑ / ℓ₁)
      (fun a x' ↦ torusDist (fst (a : Y × s).1).1 (x' : ((Fin 3 → ZMod N) ×
        SignedPerm (Fin 3)) × s).1.1) i j := fun i j ↦
    one_le_expWeight (div_nonneg hϑ.le hℓ₁0.le) (sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
  set HQ := Matrix.holderQuotient (s := s) fst snd
    (fun q ↦ (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / ℓ₁) ^ α) U with hHQ
  set S := weakenedSum (perturbedPolymerKernel L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc Rk F X') t
    with hSdef
  have hH : HQ * H t = ((a * b' : ℝ) : ℂ) • (HQ * S * Q') := by
    simp only [H, weakenedMeanField, hSdef, Matrix.mul_smul, Matrix.mul_assoc]
    rfl
  have hrow : ∑ e, ‖(HQ * S * Q') q e‖ ≤
      c₁ * (32 * r ^ Kc * (2 + 2 * θ + 3 * Real.pi) * (C' * ℓ₁)) := by
    refine (sum_norm_mul_blockLiftUnits_apply_le (s := s)
      (fun v : (Fin 3 → ZMod N) × SignedPerm (Fin 3) ↦ β₁ v.1) ψ hψ₁ _ q).trans
      (mul_le_mul_of_nonneg_left ?_ hc₁)
    have h := NNReal.coe_le_coe.2 (sum_nnnorm_le_weightedRowNorm (A := HQ * S) hw1 q)
    push_cast at h
    exact h.trans hS
  rw [hH]
  simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    ← Finset.mul_sum, ← abs_mul]
  exact mul_le_mul_of_nonneg_left hrow (abs_nonneg _)

/-- **Reduction of FBM1 Propositions 4.1 and 4.3 near a locally gauge-trivial connection, from
given chart zero-field bounds** (the input form of
`exists_weakenedFamiliesC_holder_spec_of_gauge`; three dimensions; eq:zero-row-bounds, QED3.tex
31a47c5 l.7155–7157, as INPUT at the auxiliary chart torus for FBM1's penalty coefficients and
the constant `a b'`; NOT the source statements: the carrier's `ℓ¹`-weighted pair-row norm,
`C_V(ϑ)`, `C_C(ϑ)` in place of `N_γ` and the printed constants, Divergences DEF-W111-SCALE (13)).
For every rate `ϑ > 0`, `C ≥ 0`, `C' ≥ e^{3ϑ} C` and `C_C ≥ C_C(ϑ)`, the body of
`WeakenedHolderGaugeBounds` at `(ϑ, C', C_V(ϑ), C_C)` holds with the four chart bounds at `C ℓ₁`
added as hypotheses, the reference smallness `C_V(ϑ) |q| (ℓ₁ + Λ) θ₀ C ≤ 1/2` at the input
constant `C`, and `m ≤ 1/ℓ₁` dropped (`weakenedFamiliesC_holder_spec_of_zeroRowBounds`). -/
theorem weakenedFamiliesC_holder_spec_of_gauge_of_zeroRowBounds
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ) {α : ℝ} (hα1 : α ≤ 1)
    {ϑ : ℝ} (hϑ : 0 < ϑ) {C C' CC : ℝ} (hC : 0 ≤ C) (hC' : Real.exp (3 * ϑ) * C ≤ C')
    (hCC : Real.pi * (Real.exp ϑ * (Fintype.card s * (|w 3| / 2 * (|ρ| + 1))) +
      4 * (b * (3 * L * ((1 + (Fintype.card s : ℝ)) / 2 * (2 * Real.exp (3 * ϑ * L)))))) ≤ CC) :
      ∀ {B B₁ Bc : Type*} [DecidableEq B] [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc]
        (N : ℕ) [NeZero N] (p : (Fin (2 + 1) → ℤ) →+ (Fin (2 + 1) → ZMod N)),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ (ℓ₁ : ℕ) [NeZero ℓ₁] (β : (Fin (2 + 1) → ZMod N) → B), IsTorusBlocks (L * ℓ₁) β →
      ∀ (β₁ : (Fin (2 + 1) → ZMod N) → B₁), IsTorusBlocks ℓ₁ β₁ →
      blockMean (s := s)
          (fun v : (Fin (2 + 1) → ZMod N) × SignedPerm (Fin (2 + 1)) ↦ β v.1) 1 *
          blockMean (fun v ↦ β₁ v.1) 1 = blockMean (fun v ↦ β v.1) 1 →
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ (a b' c' : ℝ), 0 < b' → 0 ≤ c' →
      (∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ^ 2 ≤ b / ℓ₁ * (blockPenaltyCoeffs a b' c' 0 x).re) →
      (∀ σ, 0 ≤ (blockPenaltyCoeffs a b' c' 0 (σ, false)).re) →
      (∀ σ, κ / ℓ₁ ≤ (blockPenaltyCoeffs a b' c' 0 (σ, true)).re) →
      ‖((a * b' : ℝ) : ℂ)‖ ^ 2 ≤ b / ℓ₁ * (a * b') → 0 ≤ a * b' → κ / ℓ₁ ≤ a * b' →
      ∀ m : ℝ, 0 ≤ m →
      ∀ (sc K : ℕ) [NeZero K], sc * K = N → L * ℓ₁ ∣ sc → Odd (sc / (L * ℓ₁)) →
      3 * sc + L * ℓ₁ ≤ N → 4 * (L * ℓ₁) < sc →
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin 3 → ZMod (chartSide (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2))) ×
            SignedPerm (Fin 3)) × s ↦ torusDist x.1.1 x'.1.1))
          (blockedChamberDirac γ w ρ (ZMod.torusCast _) (m + ρ / 2 * ∑ i, w i) (fun _ ↦ 1)
            (1 ⊗ₖ Γ)
            (blockMean (fun v : (Fin 3 → ZMod (chartSide (L * ℓ₁)
              (3 * (sc / (L * ℓ₁)) / 2))) × SignedPerm (Fin 3) ↦
                fun ν ↦ (v.1 ν).val / ℓ₁) 1)
            (blockMean (fun v : (Fin 3 → ZMod (chartSide (L * ℓ₁)
              (3 * (sc / (L * ℓ₁)) / 2))) × SignedPerm (Fin 3) ↦
                fun ν ↦ (v.1 ν).val / (L * ℓ₁)) 1)
            (blockPenaltyCoeffs a b' c' 0))⁻¹ : ℝ) ≤ C * ℓ₁ →
      (∀ (Q : Type uQ) [Fintype Q] (fst snd : Q → (Fin 3 → ZMod (chartSide (L * ℓ₁)
          (3 * (sc / (L * ℓ₁)) / 2))) × SignedPerm (Fin 3)),
        (∀ q, ZMod.torusSupDist (fst q).1 (snd q).1 ≤ ℓ₁) →
        (weightedRowNorm (expWeight (ϑ / ℓ₁)
            (fun r x' ↦ torusDist (fst (r : Q × s).1).1 (x' : ((Fin 3 → ZMod (chartSide
              (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2))) × SignedPerm (Fin 3)) × s).1.1))
            (Matrix.holderQuotient (s := s) fst snd
              (fun q ↦ (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / ℓ₁) ^ α)
                (1 : Q → ℂ) *
              (blockedChamberDirac γ w ρ (ZMod.torusCast _) (m + ρ / 2 * ∑ i, w i)
                (fun _ ↦ 1) (1 ⊗ₖ Γ)
                (blockMean (fun v : (Fin 3 → ZMod (chartSide (L * ℓ₁)
                  (3 * (sc / (L * ℓ₁)) / 2))) × SignedPerm (Fin 3) ↦
                    fun ν ↦ (v.1 ν).val / ℓ₁) 1)
                (blockMean (fun v : (Fin 3 → ZMod (chartSide (L * ℓ₁)
                  (3 * (sc / (L * ℓ₁)) / 2))) × SignedPerm (Fin 3) ↦
                    fun ν ↦ (v.1 ν).val / (L * ℓ₁)) 1)
                (blockPenaltyCoeffs a b' c' 0))⁻¹) : ℝ) ≤ C * ℓ₁) →
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin 3 → ZMod (chartSide (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2))) ×
            SignedPerm (Fin 3)) × s ↦ torusDist x.1.1 x'.1.1))
          (blockedChamberDirac γ w ρ (ZMod.torusCast _) (m + ρ / 2 * ∑ i, w i) (fun _ ↦ 1)
            (1 ⊗ₖ Γ)
            (blockMean (fun v : (Fin 3 → ZMod (chartSide (L * ℓ₁)
              (3 * (sc / (L * ℓ₁)) / 2))) × SignedPerm (Fin 3) ↦
                fun ν ↦ (v.1 ν).val / ℓ₁) 1)
            (blockMean (fun v : (Fin 3 → ZMod (chartSide (L * ℓ₁)
              (3 * (sc / (L * ℓ₁)) / 2))) × SignedPerm (Fin 3) ↦
                fun ν ↦ (v.1 ν).val / (L * ℓ₁)) 1)
            (fun _ ↦ ((a * b' : ℝ) : ℂ)))⁻¹ : ℝ) ≤ C * ℓ₁ →
      (∀ (Q : Type uQ) [Fintype Q] (fst snd : Q → (Fin 3 → ZMod (chartSide (L * ℓ₁)
          (3 * (sc / (L * ℓ₁)) / 2))) × SignedPerm (Fin 3)),
        (∀ q, ZMod.torusSupDist (fst q).1 (snd q).1 ≤ ℓ₁) →
        (weightedRowNorm (expWeight (ϑ / ℓ₁)
            (fun r x' ↦ torusDist (fst (r : Q × s).1).1 (x' : ((Fin 3 → ZMod (chartSide
              (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2))) × SignedPerm (Fin 3)) × s).1.1))
            (Matrix.holderQuotient (s := s) fst snd
              (fun q ↦ (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / ℓ₁) ^ α)
                (1 : Q → ℂ) *
              (blockedChamberDirac γ w ρ (ZMod.torusCast _) (m + ρ / 2 * ∑ i, w i)
                (fun _ ↦ 1) (1 ⊗ₖ Γ)
                (blockMean (fun v : (Fin 3 → ZMod (chartSide (L * ℓ₁)
                  (3 * (sc / (L * ℓ₁)) / 2))) × SignedPerm (Fin 3) ↦
                    fun ν ↦ (v.1 ν).val / ℓ₁) 1)
                (blockMean (fun v : (Fin 3 → ZMod (chartSide (L * ℓ₁)
                  (3 * (sc / (L * ℓ₁)) / 2))) × SignedPerm (Fin 3) ↦
                    fun ν ↦ (v.1 ν).val / (L * ℓ₁)) 1)
                (fun _ ↦ ((a * b' : ℝ) : ℂ)))⁻¹) : ℝ) ≤ C * ℓ₁) →
      ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (X' : (Fin (2 + 1) → ZMod K) → Finset κ')
        (Kc : ℕ), (∀ k, #(X' k) ≤ Kc) → ∀ r : ℝ, 1 ≤ r →
      ∀ π : B₁ → Bc, (∀ ψ : (Fin (2 + 1) → ZMod N) × SignedPerm (Fin (2 + 1)) → ℂˣ,
        blockLiftUnits (s := s) (fun v : (Fin (2 + 1) → ZMod N) × SignedPerm (Fin (2 + 1)) ↦
          β₁ v.1) ψ * blockMeanUnits π 1 * blockAverageUnits (fun v : (Fin (2 + 1) → ZMod N) ×
            SignedPerm (Fin (2 + 1)) ↦ β₁ v.1) ψ = blockMeanUnits (fun v ↦ β v.1) ψ) →
      ∀ (q : ℝ) (τ : (CubicalCell (Fin (2 + 1) → ZMod N) (Fin (2 + 1)) 1 → ℂ) →ₗ[ℂ]
        ((Fin (2 + 1) → ZMod N) × SignedPerm (Fin (2 + 1)) → ℂ))
        (ctr : (Fin (2 + 1) → ZMod N) → Fin (2 + 1) → ZMod N) (Λ : ℝ), 1 ≤ Λ →
      (∀ x x', β x = β x' → ctr x = ctr x') →
      (∀ (f : (Fin (2 + 1) → ZMod N) → ℝ) v, τ (fun l ↦ ((f ((linkEquiv.symm l).1 +
          p (Pi.single (linkEquiv.symm l).2 1)) - f (linkEquiv.symm l).1 : ℝ) : ℂ)) v =
        ((f v.1 - f (ctr v.1) : ℝ) : ℂ)) →
      (∀ (A : CubicalCell (Fin (2 + 1) → ZMod N) (Fin (2 + 1)) 1 → ℝ) v,
        (τ (fun l ↦ (A l : ℂ)) v).im = 0) →
      (∀ (A : CubicalCell (Fin (2 + 1) → ZMod N) (Fin (2 + 1)) 1 → ℂ) v (ε : ℝ),
        (∀ y μ, β y = β v.1 → ‖A (linkEquiv (y, μ))‖ ≤ ε) → ‖τ A v‖ ≤ Λ * ε) →
      ∀ (A₀ : CubicalCell (Fin (2 + 1) → ZMod N) (Fin (2 + 1)) 1 → ℝ)
        (ν : (Fin (2 + 1) → ZMod K) → (Fin (2 + 1) → ZMod N) → ℝ) (θ₀ θ₁ : ℝ), 0 ≤ θ₀ →
      (∀ k x μ, (∃ x', β x' = β x ∧ x' ∈ cubeSites sc K (cubeNeighbours k)) →
        |A₀ (linkEquiv (x, μ)) - (ν k (x + p (Pi.single μ 1)) - ν k x)| ≤ θ₀) →
      (Real.exp ϑ * (Fintype.card s * (|w 3| / 2 * (|ρ| + 1))) +
        4 * b * ((1 + Fintype.card s) / 2) * (4 * Real.exp (3 * ϑ * L))) *
        (|q| * ((ℓ₁ + Λ) * θ₀)) * C ≤ 1 / 2 →
      2 * |q| * (Λ * θ₁) ≤ 1 →
      ∀ e : ℝ, (∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ≤ e) → |a * b'| ≤ e →
      2 * (Real.exp (ϑ / ℓ₁) * (2 * |q| * θ₁ * (Fintype.card s * (|w (Fin.last (2 + 1))| / 2 *
          (|ρ| + 1)))) + 4 * e * ((1 + Fintype.card s) / 2 *
            (2 * (Real.exp (ϑ * ((2 + 1) * L)) * (4 * |q| * (Λ * θ₁)))))) *
        (2 * (C' * ℓ₁)) ≤ 1 / 2 →
      (2 : ℝ) ^ (2 + 3) * r ^ Kc * (CC / sc + (Real.exp (ϑ / ℓ₁) * (2 * |q| * θ₁ *
          (Fintype.card s * (|w (Fin.last (2 + 1))| / 2 * (|ρ| + 1)))) +
          4 * e * ((1 + Fintype.card s) / 2 *
            (2 * (Real.exp (ϑ * ((2 + 1) * L)) * (4 * |q| * (Λ * θ₁))))))) * (C' * ℓ₁) ≤
        1 / 2 →
      ∀ (dY : B₁ → B₁ → ℝ) (D : ℝ), (∀ x x', (ℓ₁ : ℝ) * dY (β₁ x) (β₁ x') ≤ torusDist x x' + D) →
      (∀ x y z, dY x z ≤ dY x y + dY y z) →
      ∀ R : ℝ, (∀ z z', π z = π z' → dY z z' ≤ R) →
      (∀ A : CubicalCell (Fin (2 + 1) → ZMod N) (Fin (2 + 1)) 1 → ℂ,
        (∀ l, ‖A l - A₀ l‖ ≤ θ₁) →
        (∀ t : κ' → ℂ, (∀ i, ‖t i‖ ≤ r) → ∀ x, ∑ e', ‖weakenedMeanField γ w ρ p L ℓ₁ β₁
          (m + ρ / 2 * ∑ i, w i) sc Γ X' π 1 a b' (expLinkC q A) (expPhaseC q τ A) t x e'‖ ≤
            |a * b'| * (Real.exp (|q| * (Λ * θ₁)) * (2 ^ (2 + 4) * r ^ Kc * (C' * ℓ₁)))) ∧
        (∀ (Z : Finset κ') (y y' : B₁), blockMajorant Prod.fst Prod.fst
          (weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ X' π 1 a b'
            (expLinkC q A) (expPhaseC q τ A) Z) y y' ≤
          |a| * b' ^ 2 * (Real.exp (|q| * (Λ * θ₁)) * Real.exp (|q| * (Λ * θ₁)) *
            (2 ^ (2 + 4) * r ^ Kc * (C' * ℓ₁) / r ^ #Z)) * Real.exp (ϑ / ℓ₁ * D) *
            Real.exp (-(ϑ * dY y y'))) ∧
        ∀ (Q : Type uQ) [Fintype Q] (fst snd : Q → (Fin 3 → ZMod N) × SignedPerm (Fin 3)),
        (∀ q', ZMod.torusSupDist (fst q').1 (snd q').1 ≤ ℓ₁) → ∀ (U : Q → ℂ) (θ : ℝ≥0),
        (∀ k q', (fst q').1 ∈ cubeSites sc K (cubeNeighbours k) → (snd q').1 ∈ cubeSites sc K
            (cubeNeighbours k) →
          ‖U q' * (Circle.exp (q * ν k (fst q').1) : ℂ) *
              starRingEnd ℂ (Circle.exp (q * ν k (snd q').1)) - 1‖ ≤
            θ * (max (ZMod.torusSupDist (fst q').1 (snd q').1 : ℝ) 1 / ℓ₁) ^ α) →
        ∀ t : κ' → ℂ, (∀ i, ‖t i‖ ≤ r) → ∀ i,
        ∑ e', ‖(Matrix.holderQuotient (s := s) fst snd
            (fun q' ↦ (max (ZMod.torusSupDist (fst q').1 (snd q').1 : ℝ) 1 / ℓ₁) ^ α) U *
          weakenedMeanField γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ X' π 1 a b'
            (expLinkC q A) (expPhaseC q τ A) t) i e'‖ ≤
          |a * b'| * (Real.exp (|q| * (Λ * θ₁)) *
            (32 * r ^ Kc * (2 + 2 * θ + 3 * Real.pi) * (C' * ℓ₁)))) ∧
      ∀ (U : Set ℂ), IsOpen U →
      ∀ A : ℂ → CubicalCell (Fin (2 + 1) → ZMod N) (Fin (2 + 1)) 1 → ℂ,
      (∀ l, DifferentiableOn ℂ (fun t ↦ A t l) U) → (∀ t ∈ U, ∀ l, ‖A t l - A₀ l‖ ≤ θ₁) →
      (∀ (Z : Finset κ') (x y : B₁ × s),
        DifferentiableOn ℂ (fun t ↦ weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i)
          sc Γ X' π 1 a b'
          (expLinkC q (A t)) (expPhaseC q τ (A t)) Z x y) U) ∧
      ∀ (t' : κ' → ℂ) (x : ((Fin (2 + 1) → ZMod N) × SignedPerm (Fin (2 + 1))) × s)
        (e' : B₁ × s),
        DifferentiableOn ℂ (fun t ↦ weakenedMeanField γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc
          Γ X' π 1 a b' (expLinkC q (A t)) (expPhaseC q τ (A t)) t' x e') U := by
  intro B B₁ Bc _ _ _ _ N _ p hp ℓ₁ _ β hβt β₁ hβ₁t hL₁ Γ hΓ hΓΓ a b' c' hb' hc' hdy hfy hcy hdi
    hfi hci m hm0 sc K _ hNK hdvd hodd hN3 hsc hF₀y hH₀y hF₀i hH₀i κ' _ _ X' Kc hX' r hr π hQPQ q
    τ ctr Λ hΛ hctr hτd hτr hτb A₀ ν θ₀ θ₁ hθ₀ hA₀ h1 h2 e hey hei hvG hrq dY D hd htri R hπ
  set CV := (Real.exp ϑ * (Fintype.card s * (|w 3| / 2 * (|ρ| + 1))) +
      4 * b * ((1 + Fintype.card s) / 2) * (4 * Real.exp (3 * ϑ * L))) with hCVdef
  have hspec := weakenedFamiliesC_holder_spec_of_zeroRowBounds γ w ρ hγ hγγ hw hρ hw0 L hb hκ hα1
    hϑ hC hC' hCC (B := B) (B₁ := B₁) (Bc := Bc)
  have hC'0 : 0 ≤ C' := le_trans (by positivity) hC'
  classical
  have hβ := fun x ↦ hβt.exists_photonCube (Nat.pos_of_ne_zero (NeZero.ne (L * ℓ₁))) hp x
  have hnest : ∀ x x', β₁ x = β₁ x' → β x = β x' := fun _ _ h ↦ hβt.nest hβ₁t h
  obtain ⟨hu, hφ₁, hφL⟩ := gaugeReference_spec p hnest sc q τ ctr hctr hτd hτb A₀ ν hA₀
  obtain ⟨hδ0, hδu, hδφ, hδ1⟩ := gaugeReference_distances_le (q := q)
    (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne ℓ₁))) (by linarith : (0 : ℝ) ≤ Λ) hθ₀ CV C
  replace hu := fun k x μ hx ↦ (hu k x μ hx).trans hδu
  replace hφ₁ := fun k ↦ (hφ₁ k).imp fun _ h v hv ↦ (h v hv).trans hδφ
  replace hφL := fun k ↦ (hφL k).imp fun _ h v hv ↦ (h v hv).trans hδφ
  replace h1 := hδ1.trans_le h1
  have hϑℓ : 0 ≤ ϑ / ℓ₁ := by positivity
  have hqθ : ∀ {A : CubicalCell (Fin (2 + 1) → ZMod N) (Fin (2 + 1)) 1 → ℂ},
      (∀ l, ‖A l - A₀ l‖ ≤ θ₁) → |q| * θ₁ ≤ 1 / 2 := fun hA ↦ by
    have hθ₁ : 0 ≤ θ₁ := (norm_nonneg _).trans (hA (linkEquiv (0, 0)))
    have : |q| * θ₁ ≤ |q| * (Λ * θ₁) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hθ₁ hΛ) (abs_nonneg q)
    linarith
  have hε : ∀ {A : CubicalCell (Fin (2 + 1) → ZMod N) (Fin (2 + 1)) 1 → ℂ},
      (∀ l, ‖A l - A₀ l‖ ≤ θ₁) → 0 ≤ 2 * |q| * θ₁ := fun hA ↦ by
    have hθ₁ : 0 ≤ θ₁ := (norm_nonneg _).trans (hA (linkEquiv (0, 0)))
    positivity
  have hψ : ∀ {A : CubicalCell (Fin (2 + 1) → ZMod N) (Fin (2 + 1)) 1 → ℂ},
      (∀ l, ‖A l - A₀ l‖ ≤ θ₁) → ∀ v, ‖(expPhaseC q τ A v : ℂ)‖ ≤ Real.exp (|q| * (Λ * θ₁)) ∧
        ‖(((expPhaseC q τ A v)⁻¹ : ℂˣ) : ℂ)‖ ≤ Real.exp (|q| * (Λ * θ₁)) := fun hA ↦
    norm_expPhaseC_le_and_norm_inv_le q τ (fun v ↦ hτr A₀ v) fun v ↦ by
      rw [← Pi.sub_apply, ← map_sub]
      exact hτb _ v θ₁ fun y μ _ ↦ hA _
  -- the family spec at every connection near `A₀`
  have key := fun (A : CubicalCell (Fin (2 + 1) → ZMod N) (Fin (2 + 1)) 1 → ℂ)
      (hA : ∀ l, ‖A l - A₀ l‖ ≤ θ₁) ↦
    hspec N p hp ℓ₁ β hβt β₁ hβ₁t 1 hL₁ Γ hΓ hΓΓ a b' c' hb' hc' hdy hfy hcy hdi hfi
    hci m hm0 sc K hNK hdvd hodd hN3 hsc hF₀y hH₀y hF₀i hH₀i κ' X' Kc hX' r hr
    (fun l ↦ Circle.exp (q * A₀ l))
    (fun v ↦ Circle.exp (q * (τ (fun l ↦ (A₀ l : ℂ)) v).re))
    (fun v ↦ Circle.exp (q * (τ (fun l ↦ (A₀ l : ℂ)) v).re))
    (fun k x ↦ Circle.exp (q * ν k x)) (|q| * ((ℓ₁ + Λ) * θ₀) / ℓ₁)
    hδ0 hu hφ₁ hφL h1 PEmpty.{uQ + 1}
    PEmpty.elim PEmpty.elim (fun q ↦ q.elim) PEmpty.elim 0 (fun _ q ↦ q.elim) π 1
    (expLinkC q A) (expPhaseC q τ A) e (2 * |q| * θ₁)
    (Fintype.card s * (|w (Fin.last (2 + 1))| / 2 * (|ρ| + 1))) _ _ (hε hA) (by positivity)
    (fun l ↦ norm_expLinkC_sub_circleExp_le q (hA l) (hqθ hA))
    (fun r σ ↦ sum_norm_bondHopping_apply_le hγ hγγ w ρ r _ σ) le_rfl
    (coe_weightedRowNorm_penaltyPiece_expPhaseC_sub_le hp hβ hnest hΓ hΓΓ π hQPQ q τ hΛ hτr hτb
      hA h2 hϑ.le)
    hey (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hei)
    (fun a' x e' h ↦ (torusSupDist_le_of_penaltyPiece_blockMeanUnits_one_ne_zero hp hβ hnest Γ π
      hQPQ _ a' x e' h))
    hvG hrq _ _ (Real.exp_pos _).le (Real.exp_pos _).le (fun v ↦ (hψ hA v).1)
    (fun v ↦ (hψ hA v).2) dY D hd htri 1 1 zero_le_one zero_le_one (fun _ ↦ by simp)
    (fun _ ↦ by simp) R hπ
  dsimp only at key
  refine ⟨fun A hA ↦ ⟨(key A hA).1, (key A hA).2.2.1, fun Q _ fst snd hshort U θ hU ↦ ?_⟩,
    fun U hU A hAd hAU ↦ ?_⟩
  · -- the short-pair Hölder rows, at the same constants
    have hQ := hspec N p hp ℓ₁ β hβt β₁ hβ₁t 1 hL₁ Γ hΓ hΓΓ a b' c' hb' hc' hdy hfy hcy hdi
      hfi hci m hm0 sc K hNK hdvd hodd hN3 hsc hF₀y hH₀y hF₀i hH₀i κ' X' Kc hX' r hr
      (fun l ↦ Circle.exp (q * A₀ l))
      (fun v ↦ Circle.exp (q * (τ (fun l ↦ (A₀ l : ℂ)) v).re))
      (fun v ↦ Circle.exp (q * (τ (fun l ↦ (A₀ l : ℂ)) v).re))
      (fun k x ↦ Circle.exp (q * ν k x)) (|q| * ((ℓ₁ + Λ) * θ₀) / ℓ₁)
      hδ0 hu hφ₁ hφL h1 Q fst snd hshort U
      θ hU π 1 (expLinkC q A) (expPhaseC q τ A) e (2 * |q| * θ₁)
      (Fintype.card s * (|w (Fin.last (2 + 1))| / 2 * (|ρ| + 1))) _ _ (hε hA) (by positivity)
      (fun l ↦ norm_expLinkC_sub_circleExp_le q (hA l) (hqθ hA))
      (fun r σ ↦ sum_norm_bondHopping_apply_le hγ hγγ w ρ r _ σ) le_rfl
      (coe_weightedRowNorm_penaltyPiece_expPhaseC_sub_le hp hβ hnest hΓ hΓΓ π hQPQ q τ hΛ hτr
        hτb hA h2 hϑ.le)
      hey (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hei)
      (fun a' x e' h ↦ (torusSupDist_le_of_penaltyPiece_blockMeanUnits_one_ne_zero hp hβ hnest Γ π
        hQPQ _ a' x e' h))
      hvG hrq _ _ (Real.exp_pos _).le (Real.exp_pos _).le (fun v ↦ (hψ hA v).1)
      (fun v ↦ (hψ hA v).2) dY D hd htri 1 1 zero_le_one zero_le_one (fun _ ↦ by simp)
      (fun _ ↦ by simp) R hπ
    dsimp only at hQ
    exact hQ.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  set ω := expWeight (ϑ / ℓ₁)
    (fun x x' : ((Fin (2 + 1) → ZMod N) × SignedPerm (Fin (2 + 1))) × s ↦
      torusDist x.1.1 x'.1.1) with hωdef
  have hω0 : ∀ i j, ω i j ≠ 0 := expWeight_ne_zero _ _
  have hωm : ∀ i j k, ω i k ≤ ω i j * ω j k :=
    expWeight_le_mul hϑℓ fun x y z ↦ torusDist_triangle x.1.1 y.1.1 z.1.1
  set V := Real.exp (ϑ / ℓ₁) * (2 * |q| * θ₁ * (Fintype.card s * (|w (Fin.last (2 + 1))| / 2 *
    (|ρ| + 1)))) + 4 * e * ((1 + Fintype.card s) / 2 *
      (2 * (Real.exp (ϑ * ((2 + 1) * L)) * (4 * |q| * (Λ * θ₁))))) with hVdef
  have hC0 : (0 : ℝ) ≤ 2 ^ (2 + 3) * (C' * ℓ₁) := by positivity
  have hq0 : ∀ t ∈ U, (0 : ℝ) ≤ 2 ^ (2 + 3) * (CC / sc + V) * (C' * ℓ₁) := fun t ht ↦
    (NNReal.coe_nonneg _).trans (key (A t) (hAU t ht)).2.2.2.2.2.2.2.1
  rcases U.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · exact ⟨fun _ _ _ ↦ differentiableOn_empty, fun _ _ _ ↦ differentiableOn_empty⟩
  have hq1 : 2 ^ (2 + 3) * (CC / sc + V) * (C' * ℓ₁) ≤ 1 / 2 :=
    calc 2 ^ (2 + 3) * (CC / sc + V) * (C' * ℓ₁)
        ≤ r ^ Kc * (2 ^ (2 + 3) * (CC / sc + V) * (C' * ℓ₁)) :=
          le_mul_of_one_le_left (hq0 t₀ ht₀) (one_le_pow₀ hr)
      _ = 2 ^ (2 + 3) * r ^ Kc * (CC / sc + V) * (C' * ℓ₁) := by ring
      _ ≤ 1 / 2 := hrq
  have hz := fun l ↦ differentiableOn_expLinkC_apply q hAd l
  have hψU := fun v ↦ differentiableOn_coe_expPhaseC_apply q τ hAd v
  have hψL : ∀ e : B₁, DifferentiableOn ℂ (fun _ : ℂ ↦ (((1 : B₁ → ℂˣ) e : ℂˣ) : ℂ)) U :=
    fun _ ↦ differentiableOn_const _
  have hP := fun t ht ↦
    (Real.le_toNNReal_iff_coe_le hC0).2 (key (A t) (hAU t ht)).2.2.2.2.2.2.1
  have hT := fun t ht ↦
    (Real.le_toNNReal_iff_coe_le (hq0 t₀ ht₀)).2 (key (A t) (hAU t ht)).2.2.2.2.2.2.2.1
  have hq' : (2 ^ (2 + 3) * (CC / sc + V) * (C' * ℓ₁)).toNNReal < 1 :=
    Real.toNNReal_lt_one.2 (by linarith)
  refine ⟨fun Z x y ↦ differentiableOn_weakenedDiracPrimitive_apply γ w ρ p L ℓ₁ β₁
    (m + ρ / 2 * ∑ i, w i) _ sc Γ X' π a b' rfl hU (z := fun t ↦ expLinkC q (A t))
    (ψ := fun t ↦ expPhaseC q τ (A t)) (ψL := fun _ ↦ 1) hz (fun t _ l ↦ expLinkC_ne_zero q _ l)
    hψU hψL
    (fun t ht ↦ (key (A t) (hAU t ht)).2.2.2.2.1)
    (fun t ht ↦ (key (A t) (hAU t ht)).2.2.2.2.2.1) hω0 hωm hP hT
    (fun t ht ↦ (Real.le_toNNReal_iff_coe_le hC0).2 (key (A t) (hAU t ht)).2.2.2.2.2.2.2.2.1)
    (fun t ht ↦ (Real.le_toNNReal_iff_coe_le (hq0 t₀ ht₀)).2
      (key (A t) (hAU t ht)).2.2.2.2.2.2.2.2.2.1) hq' Z x y,
    fun t' x e' ↦ ?_⟩
  have hF := fun i j ↦ differentiableOn_penalizedOperatorC_apply γ w ρ p β₁ (m + ρ / 2 * ∑ i, w i)
    Γ π (fun _ ↦ ((a * b' : ℝ) : ℂ)) (z := fun t ↦ expLinkC q (A t))
    (ψ := fun t ↦ expPhaseC q τ (A t)) (ψL := fun _ ↦ 1) hz
    (fun t _ l ↦ expLinkC_ne_zero q _ l) hψU hψL i j
  have hR := fun (k : Fin (2 + 1) → ZMod K) i j ↦ differentiableOn_chartPenalizedOperatorC_apply
    γ w ρ L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) (3 * (sc / (L * ℓ₁)) / 2) sc Γ π
        (fun _ ↦ ((a * b' : ℝ) : ℂ))
    (z := fun t ↦ expLinkC q (A t)) (ψ := fun t ↦ expPhaseC q τ (A t)) (ψL := fun _ ↦ 1) hz
    (fun t _ l ↦ expLinkC_ne_zero q _ l) hψU hψL k i j
  have hS := fun (Z : Finset κ') i j ↦ differentiableOn_perturbedPolymerKernel_apply L ℓ₁ _ sc hU
    hF hR (fun t ht ↦ (key (A t) (hAU t ht)).2.2.2.2.1) hω0 hωm hP hT hq' X' Z i j
  have hL := fun i j ↦ differentiableOn_blockLiftUnits_apply (s := s)
    (fun v : (Fin (2 + 1) → ZMod N) × SignedPerm (Fin (2 + 1)) ↦ β₁ v.1) hψU i j
  simp only [weakenedMeanField, weakenedSum, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.sum_apply]
  exact (DifferentiableOn.fun_sum fun j _ ↦ (DifferentiableOn.fun_sum fun Z _ ↦
    (hS Z x j).const_mul _).mul (hL j e')).const_mul _

/-- **FBM1's weakened covariance bound near a locally gauge-trivial connection, from given chart
zero-field bounds** (the input form of the covariance part of
`exists_weakenedFamiliesC_covariance_spec_of_gauge`; three dimensions; eq:zero-row-bounds,
QED3.tex 31a47c5 l.7155–7157, as INPUT at the auxiliary chart torus for FBM1's penalty
coefficients and the constant `a b'`; NOT the source statement: the carrier's `ℓ¹`-weighted
pair-row norm, `C_V(ϑ)`, `C_C(ϑ)` in place of `N_γ` and the printed constants, Divergences
DEF-W111-SCALE (13)). For every rate `ϑ > 0`, `C ≥ 0`, `C' ≥ e^{3ϑ} C` and `C_C ≥ C_C(ϑ)`, the
body of `WeakenedCovarianceGaugeBounds` at `(ϑ, C', C_V(ϑ), C_C)` holds with the four chart bounds
at `C ℓ₁` added as hypotheses, the reference smallness at the input constant `C`, and `m ≤ 1/ℓ₁`
dropped. With `weakenedFamiliesC_holder_spec_of_gauge_of_zeroRowBounds` at the same data this is
the one constant set of `exists_weakenedFamiliesC_covariance_spec_of_gauge`. -/
theorem weakenedFamiliesC_covariance_spec_of_gauge_of_zeroRowBounds
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ) {α : ℝ} (hα1 : α ≤ 1)
    {ϑ : ℝ} (hϑ : 0 < ϑ) {C C' CC : ℝ} (hC : 0 ≤ C) (hC' : Real.exp (3 * ϑ) * C ≤ C')
    (hCC : Real.pi * (Real.exp ϑ * (Fintype.card s * (|w 3| / 2 * (|ρ| + 1))) +
      4 * (b * (3 * L * ((1 + (Fintype.card s : ℝ)) / 2 * (2 * Real.exp (3 * ϑ * L)))))) ≤ CC) :
      ∀ {B B₁ Bc : Type*} [DecidableEq B] [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc]
        (N : ℕ) [NeZero N] (p : (Fin (2 + 1) → ℤ) →+ (Fin (2 + 1) → ZMod N)),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ (ℓ₁ : ℕ) [NeZero ℓ₁] (β : (Fin (2 + 1) → ZMod N) → B), IsTorusBlocks (L * ℓ₁) β →
      ∀ (β₁ : (Fin (2 + 1) → ZMod N) → B₁), IsTorusBlocks ℓ₁ β₁ →
      blockMean (s := s)
          (fun v : (Fin (2 + 1) → ZMod N) × SignedPerm (Fin (2 + 1)) ↦ β v.1) 1 *
          blockMean (fun v ↦ β₁ v.1) 1 = blockMean (fun v ↦ β v.1) 1 →
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ (a b' c' : ℝ), 0 < b' → 0 ≤ c' →
      (∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ^ 2 ≤ b / ℓ₁ * (blockPenaltyCoeffs a b' c' 0 x).re) →
      (∀ σ, 0 ≤ (blockPenaltyCoeffs a b' c' 0 (σ, false)).re) →
      (∀ σ, κ / ℓ₁ ≤ (blockPenaltyCoeffs a b' c' 0 (σ, true)).re) →
      ‖((a * b' : ℝ) : ℂ)‖ ^ 2 ≤ b / ℓ₁ * (a * b') → 0 ≤ a * b' → κ / ℓ₁ ≤ a * b' →
      ∀ m : ℝ, 0 ≤ m →
      ∀ (sc K : ℕ) [NeZero K], sc * K = N → L * ℓ₁ ∣ sc → Odd (sc / (L * ℓ₁)) →
      3 * sc + L * ℓ₁ ≤ N → 4 * (L * ℓ₁) < sc →
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin 3 → ZMod (chartSide (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2))) ×
            SignedPerm (Fin 3)) × s ↦ torusDist x.1.1 x'.1.1))
          (blockedChamberDirac γ w ρ (ZMod.torusCast _) (m + ρ / 2 * ∑ i, w i) (fun _ ↦ 1)
            (1 ⊗ₖ Γ)
            (blockMean (fun v : (Fin 3 → ZMod (chartSide (L * ℓ₁)
              (3 * (sc / (L * ℓ₁)) / 2))) × SignedPerm (Fin 3) ↦
                fun ν ↦ (v.1 ν).val / ℓ₁) 1)
            (blockMean (fun v : (Fin 3 → ZMod (chartSide (L * ℓ₁)
              (3 * (sc / (L * ℓ₁)) / 2))) × SignedPerm (Fin 3) ↦
                fun ν ↦ (v.1 ν).val / (L * ℓ₁)) 1)
            (blockPenaltyCoeffs a b' c' 0))⁻¹ : ℝ) ≤ C * ℓ₁ →
      (∀ (Q : Type uQ) [Fintype Q] (fst snd : Q → (Fin 3 → ZMod (chartSide (L * ℓ₁)
          (3 * (sc / (L * ℓ₁)) / 2))) × SignedPerm (Fin 3)),
        (∀ q, ZMod.torusSupDist (fst q).1 (snd q).1 ≤ ℓ₁) →
        (weightedRowNorm (expWeight (ϑ / ℓ₁)
            (fun r x' ↦ torusDist (fst (r : Q × s).1).1 (x' : ((Fin 3 → ZMod (chartSide
              (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2))) × SignedPerm (Fin 3)) × s).1.1))
            (Matrix.holderQuotient (s := s) fst snd
              (fun q ↦ (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / ℓ₁) ^ α)
                (1 : Q → ℂ) *
              (blockedChamberDirac γ w ρ (ZMod.torusCast _) (m + ρ / 2 * ∑ i, w i)
                (fun _ ↦ 1) (1 ⊗ₖ Γ)
                (blockMean (fun v : (Fin 3 → ZMod (chartSide (L * ℓ₁)
                  (3 * (sc / (L * ℓ₁)) / 2))) × SignedPerm (Fin 3) ↦
                    fun ν ↦ (v.1 ν).val / ℓ₁) 1)
                (blockMean (fun v : (Fin 3 → ZMod (chartSide (L * ℓ₁)
                  (3 * (sc / (L * ℓ₁)) / 2))) × SignedPerm (Fin 3) ↦
                    fun ν ↦ (v.1 ν).val / (L * ℓ₁)) 1)
                (blockPenaltyCoeffs a b' c' 0))⁻¹) : ℝ) ≤ C * ℓ₁) →
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin 3 → ZMod (chartSide (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2))) ×
            SignedPerm (Fin 3)) × s ↦ torusDist x.1.1 x'.1.1))
          (blockedChamberDirac γ w ρ (ZMod.torusCast _) (m + ρ / 2 * ∑ i, w i) (fun _ ↦ 1)
            (1 ⊗ₖ Γ)
            (blockMean (fun v : (Fin 3 → ZMod (chartSide (L * ℓ₁)
              (3 * (sc / (L * ℓ₁)) / 2))) × SignedPerm (Fin 3) ↦
                fun ν ↦ (v.1 ν).val / ℓ₁) 1)
            (blockMean (fun v : (Fin 3 → ZMod (chartSide (L * ℓ₁)
              (3 * (sc / (L * ℓ₁)) / 2))) × SignedPerm (Fin 3) ↦
                fun ν ↦ (v.1 ν).val / (L * ℓ₁)) 1)
            (fun _ ↦ ((a * b' : ℝ) : ℂ)))⁻¹ : ℝ) ≤ C * ℓ₁ →
      (∀ (Q : Type uQ) [Fintype Q] (fst snd : Q → (Fin 3 → ZMod (chartSide (L * ℓ₁)
          (3 * (sc / (L * ℓ₁)) / 2))) × SignedPerm (Fin 3)),
        (∀ q, ZMod.torusSupDist (fst q).1 (snd q).1 ≤ ℓ₁) →
        (weightedRowNorm (expWeight (ϑ / ℓ₁)
            (fun r x' ↦ torusDist (fst (r : Q × s).1).1 (x' : ((Fin 3 → ZMod (chartSide
              (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2))) × SignedPerm (Fin 3)) × s).1.1))
            (Matrix.holderQuotient (s := s) fst snd
              (fun q ↦ (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / ℓ₁) ^ α)
                (1 : Q → ℂ) *
              (blockedChamberDirac γ w ρ (ZMod.torusCast _) (m + ρ / 2 * ∑ i, w i)
                (fun _ ↦ 1) (1 ⊗ₖ Γ)
                (blockMean (fun v : (Fin 3 → ZMod (chartSide (L * ℓ₁)
                  (3 * (sc / (L * ℓ₁)) / 2))) × SignedPerm (Fin 3) ↦
                    fun ν ↦ (v.1 ν).val / ℓ₁) 1)
                (blockMean (fun v : (Fin 3 → ZMod (chartSide (L * ℓ₁)
                  (3 * (sc / (L * ℓ₁)) / 2))) × SignedPerm (Fin 3) ↦
                    fun ν ↦ (v.1 ν).val / (L * ℓ₁)) 1)
                (fun _ ↦ ((a * b' : ℝ) : ℂ)))⁻¹) : ℝ) ≤ C * ℓ₁) →
      ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (X' : (Fin (2 + 1) → ZMod K) → Finset κ')
        (Kc : ℕ), (∀ k, #(X' k) ≤ Kc) → ∀ r : ℝ, 1 ≤ r →
      ∀ π : B₁ → Bc, (∀ ψ : (Fin (2 + 1) → ZMod N) × SignedPerm (Fin (2 + 1)) → ℂˣ,
        blockLiftUnits (s := s) (fun v : (Fin (2 + 1) → ZMod N) × SignedPerm (Fin (2 + 1)) ↦
          β₁ v.1) ψ * blockMeanUnits π 1 * blockAverageUnits (fun v : (Fin (2 + 1) → ZMod N) ×
            SignedPerm (Fin (2 + 1)) ↦ β₁ v.1) ψ = blockMeanUnits (fun v ↦ β v.1) ψ) →
      ∀ (q : ℝ) (τ : (CubicalCell (Fin (2 + 1) → ZMod N) (Fin (2 + 1)) 1 → ℂ) →ₗ[ℂ]
        ((Fin (2 + 1) → ZMod N) × SignedPerm (Fin (2 + 1)) → ℂ))
        (ctr : (Fin (2 + 1) → ZMod N) → Fin (2 + 1) → ZMod N) (Λ : ℝ), 1 ≤ Λ →
      (∀ x x', β x = β x' → ctr x = ctr x') →
      (∀ (f : (Fin (2 + 1) → ZMod N) → ℝ) v, τ (fun l ↦ ((f ((linkEquiv.symm l).1 +
          p (Pi.single (linkEquiv.symm l).2 1)) - f (linkEquiv.symm l).1 : ℝ) : ℂ)) v =
        ((f v.1 - f (ctr v.1) : ℝ) : ℂ)) →
      (∀ (A : CubicalCell (Fin (2 + 1) → ZMod N) (Fin (2 + 1)) 1 → ℝ) v,
        (τ (fun l ↦ (A l : ℂ)) v).im = 0) →
      (∀ (A : CubicalCell (Fin (2 + 1) → ZMod N) (Fin (2 + 1)) 1 → ℂ) v (ε : ℝ),
        (∀ y μ, β y = β v.1 → ‖A (linkEquiv (y, μ))‖ ≤ ε) → ‖τ A v‖ ≤ Λ * ε) →
      ∀ (A₀ : CubicalCell (Fin (2 + 1) → ZMod N) (Fin (2 + 1)) 1 → ℝ)
        (ν : (Fin (2 + 1) → ZMod K) → (Fin (2 + 1) → ZMod N) → ℝ) (θ₀ θ₁ : ℝ), 0 ≤ θ₀ →
      (∀ k x μ, (∃ x', β x' = β x ∧ x' ∈ cubeSites sc K (cubeNeighbours k)) →
        |A₀ (linkEquiv (x, μ)) - (ν k (x + p (Pi.single μ 1)) - ν k x)| ≤ θ₀) →
      (Real.exp ϑ * (Fintype.card s * (|w 3| / 2 * (|ρ| + 1))) +
        4 * b * ((1 + Fintype.card s) / 2) * (4 * Real.exp (3 * ϑ * L))) *
        (|q| * ((ℓ₁ + Λ) * θ₀)) * C ≤ 1 / 2 →
      2 * |q| * (Λ * θ₁) ≤ 1 →
      ∀ e : ℝ, (∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ≤ e) → |a * b'| ≤ e →
      2 * (Real.exp (ϑ / ℓ₁) * (2 * |q| * θ₁ * (Fintype.card s * (|w (Fin.last (2 + 1))| / 2 *
          (|ρ| + 1)))) + 4 * e * ((1 + Fintype.card s) / 2 *
            (2 * (Real.exp (ϑ * ((2 + 1) * L)) * (4 * |q| * (Λ * θ₁)))))) *
        (2 * (C' * ℓ₁)) ≤ 1 / 2 →
      (2 : ℝ) ^ (2 + 3) * r ^ Kc * (CC / sc + (Real.exp (ϑ / ℓ₁) * (2 * |q| * θ₁ *
          (Fintype.card s * (|w (Fin.last (2 + 1))| / 2 * (|ρ| + 1)))) +
          4 * e * ((1 + Fintype.card s) / 2 *
            (2 * (Real.exp (ϑ * ((2 + 1) * L)) * (4 * |q| * (Λ * θ₁))))))) * (C' * ℓ₁) ≤
        1 / 2 →
      ∀ (dY : B₁ → B₁ → ℝ) (D : ℝ), (∀ x x', (ℓ₁ : ℝ) * dY (β₁ x) (β₁ x') ≤ torusDist x x' + D) →
      (∀ x y z, dY x z ≤ dY x y + dY y z) →
      ∀ R : ℝ, (∀ z z', π z = π z' → dY z z' ≤ R) →
      ∀ A : CubicalCell (Fin (2 + 1) → ZMod N) (Fin (2 + 1)) 1 → ℂ, (∀ l, ‖A l - A₀ l‖ ≤ θ₁) →
      ∀ t : κ' → ℂ, (∀ i, ‖t i‖ ≤ r) → ∀ y y' : B₁, blockMajorant Prod.fst Prod.fst
        (weakenedCovariance γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ X' π 1 a b' c'
          (expLinkC q A) (expPhaseC q τ A) t) y y' ≤
        (2 / b' * Real.exp (ϑ * R) + |a| * 4 * (Real.exp (|q| * (Λ * θ₁)) *
          Real.exp (|q| * (Λ * θ₁)) * (2 ^ (2 + 4) * r ^ Kc * (C' * ℓ₁))) *
          Real.exp (ϑ / ℓ₁ * D) * Real.exp (ϑ * (R + R))) * Real.exp (-(ϑ * dY y y')) := by
  intro B B₁ Bc _ _ _ _ N _ p hp ℓ₁ _ β hβt β₁ hβ₁t hL₁ Γ hΓ hΓΓ a b' c' hb' hc' hdy hfy hcy hdi
    hfi hci m hm0 sc K _ hNK hdvd hodd hN3 hsc hF₀y hH₀y hF₀i hH₀i κ' _ _ X' Kc hX' r hr π hQPQ q
    τ ctr Λ hΛ hctr hτd hτr hτb A₀ ν θ₀ θ₁ hθ₀ hA₀ h1 h2 e hey hei hvG hrq dY D hd htri R hπ A hA t
    ht y y'
  set CV := (Real.exp ϑ * (Fintype.card s * (|w 3| / 2 * (|ρ| + 1))) +
      4 * b * ((1 + Fintype.card s) / 2) * (4 * Real.exp (3 * ϑ * L))) with hCVdef
  have hspec := weakenedFamiliesC_holder_spec_of_zeroRowBounds.{uQ} γ w ρ hγ hγγ hw hρ hw0 L hb hκ
    hα1 hϑ hC hC' hCC (B := B) (B₁ := B₁) (Bc := Bc)
  have hC'0 : 0 ≤ C' := le_trans (by positivity) hC'
  classical
  have hβ := fun x ↦ hβt.exists_photonCube (Nat.pos_of_ne_zero (NeZero.ne (L * ℓ₁))) hp x
  have hnest : ∀ x x', β₁ x = β₁ x' → β x = β x' := fun _ _ h ↦ hβt.nest hβ₁t h
  obtain ⟨hu, hφ₁, hφL⟩ := gaugeReference_spec p hnest sc q τ ctr hctr hτd hτb A₀ ν hA₀
  obtain ⟨hδ0, hδu, hδφ, hδ1⟩ := gaugeReference_distances_le (q := q)
    (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne ℓ₁))) (by linarith : (0 : ℝ) ≤ Λ) hθ₀ CV C
  replace hu := fun k x μ hx ↦ (hu k x μ hx).trans hδu
  replace hφ₁ := fun k ↦ (hφ₁ k).imp fun _ h v hv ↦ (h v hv).trans hδφ
  replace hφL := fun k ↦ (hφL k).imp fun _ h v hv ↦ (h v hv).trans hδφ
  replace h1 := hδ1.trans_le h1
  have hϑℓ : 0 ≤ ϑ / ℓ₁ := by positivity
  have hqθ : ∀ {A : CubicalCell (Fin (2 + 1) → ZMod N) (Fin (2 + 1)) 1 → ℂ},
      (∀ l, ‖A l - A₀ l‖ ≤ θ₁) → |q| * θ₁ ≤ 1 / 2 := fun hA ↦ by
    have hθ₁ : 0 ≤ θ₁ := (norm_nonneg _).trans (hA (linkEquiv (0, 0)))
    have : |q| * θ₁ ≤ |q| * (Λ * θ₁) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hθ₁ hΛ) (abs_nonneg q)
    linarith
  have hε : ∀ {A : CubicalCell (Fin (2 + 1) → ZMod N) (Fin (2 + 1)) 1 → ℂ},
      (∀ l, ‖A l - A₀ l‖ ≤ θ₁) → 0 ≤ 2 * |q| * θ₁ := fun hA ↦ by
    have hθ₁ : 0 ≤ θ₁ := (norm_nonneg _).trans (hA (linkEquiv (0, 0)))
    positivity
  have hψ : ∀ {A : CubicalCell (Fin (2 + 1) → ZMod N) (Fin (2 + 1)) 1 → ℂ},
      (∀ l, ‖A l - A₀ l‖ ≤ θ₁) → ∀ v, ‖(expPhaseC q τ A v : ℂ)‖ ≤ Real.exp (|q| * (Λ * θ₁)) ∧
        ‖(((expPhaseC q τ A v)⁻¹ : ℂˣ) : ℂ)‖ ≤ Real.exp (|q| * (Λ * θ₁)) := fun hA ↦
    norm_expPhaseC_le_and_norm_inv_le q τ (fun v ↦ hτr A₀ v) fun v ↦ by
      rw [← Pi.sub_apply, ← map_sub]
      exact hτb _ v θ₁ fun y μ _ ↦ hA _
  -- the family spec at every connection near `A₀`
  have key := fun (A : CubicalCell (Fin (2 + 1) → ZMod N) (Fin (2 + 1)) 1 → ℂ)
      (hA : ∀ l, ‖A l - A₀ l‖ ≤ θ₁) ↦
    hspec N p hp ℓ₁ β hβt β₁ hβ₁t 1 hL₁ Γ hΓ hΓΓ a b' c' hb' hc' hdy hfy hcy hdi hfi
    hci m hm0 sc K hNK hdvd hodd hN3 hsc hF₀y hH₀y hF₀i hH₀i κ' X' Kc hX' r hr
    (fun l ↦ Circle.exp (q * A₀ l))
    (fun v ↦ Circle.exp (q * (τ (fun l ↦ (A₀ l : ℂ)) v).re))
    (fun v ↦ Circle.exp (q * (τ (fun l ↦ (A₀ l : ℂ)) v).re))
    (fun k x ↦ Circle.exp (q * ν k x)) (|q| * ((ℓ₁ + Λ) * θ₀) / ℓ₁)
    hδ0 hu hφ₁ hφL h1 PEmpty.{uQ + 1}
    PEmpty.elim PEmpty.elim (fun q ↦ q.elim) PEmpty.elim 0 (fun _ q ↦ q.elim) π 1
    (expLinkC q A) (expPhaseC q τ A) e (2 * |q| * θ₁)
    (Fintype.card s * (|w (Fin.last (2 + 1))| / 2 * (|ρ| + 1))) _ _ (hε hA) (by positivity)
    (fun l ↦ norm_expLinkC_sub_circleExp_le q (hA l) (hqθ hA))
    (fun r σ ↦ sum_norm_bondHopping_apply_le hγ hγγ w ρ r _ σ) le_rfl
    (coe_weightedRowNorm_penaltyPiece_expPhaseC_sub_le hp hβ hnest hΓ hΓΓ π hQPQ q τ hΛ hτr hτb
      hA h2 hϑ.le)
    hey (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hei)
    (fun a' x e' h ↦ (torusSupDist_le_of_penaltyPiece_blockMeanUnits_one_ne_zero hp hβ hnest Γ π
      hQPQ _ a' x e' h))
    hvG hrq _ _ (Real.exp_pos _).le (Real.exp_pos _).le (fun v ↦ (hψ hA v).1)
    (fun v ↦ (hψ hA v).2) dY D hd htri 1 1 zero_le_one zero_le_one (fun _ ↦ by simp)
    (fun _ ↦ by simp) R hπ
  dsimp only at key
  exact le_of_le_of_eq ((key A hA).2.1 t ht y y') (by norm_num)

end HolderSpecInput

end AffineSignedPerm
