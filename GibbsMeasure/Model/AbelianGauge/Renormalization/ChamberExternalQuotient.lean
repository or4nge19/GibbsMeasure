/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepDeterminantQuotient

/-!
# The external determinant quotient of the step

The determinant telescope of the reference response (QED3.tex 31a47c5
eq:interacting-determinant-telescope, l.17991–18027) divides the one-step determinant identity by
its zero-field version and uses eq:local-determinant-quotient at an external connection alone:
`δZ_j(a^{[j]}) / δZ_j(0) = exp ∑_X E_j^det(X, a^{[j]})` (l.18013–18020). This is route step B4
(`exists_chargeCeiling_det_div_det_eq_exp_sum_determinantShift`, lane C9-B) at the zero
background `𝒜 = 0`, where `δE^det(X; 0, 𝒞) = E^d(X, 𝒞) - E^d(X, 𝒞) = 0`.

* `exists_chargeCeiling_det_div_det_eq_exp_sum_externalDeterminant`: at the printed data, one
  charge ceiling and one cube threshold such that at every level `k ≥ 1` and every external
  connection `𝒞` with `𝒞 + A_χ ∈ G̃_k`,
  `det K_k(𝒞 + A_χ) / det K_k(A_χ) = exp ∑_{X ∈ 𝒫_k} E_k^det(X, 𝒞)`, the hypothesis `hz` of
  `Extraction.div_eq_exp_sum_accumulatedDeterminant_mul` at the levels `j ≥ 1` (the print's
  `δZ_k(0)` at the antiperiodic boundary is the carrier's `det K_k(A_χ)`, Divergences
  DEF-W111-CHAR). The level `j = 0` (the level-zero quotient) is owed (lane C9-B).

## References

* QED3.tex 31a47c5: eq:local-determinant-quotient l.8289–8292, l.12819–12825, l.17991–18027.
-/

@[expose] public section

noncomputable section

open Finset Matrix LatticeGauge LatticeGauge.Abelian EuclideanSpace
open scoped Kronecker

namespace AbelianGauge

open AffineSignedPerm Extraction

/-- **The normalized external determinant quotient of the step** (QED3.tex 31a47c5 l.18013–18020
with eq:local-determinant-quotient l.8289–8292): route step B4 at the zero background. At the
printed data (`γ_μ = diag(σ_μ, -σ_μ)`, weights `(6, 6√2, 6√2, 6)`, `0 < ρ ≤ 1`, odd `L > 1`,
`ε > 0`) there are a charge ceiling `ē₀ > 0` and a cube threshold `M₀` such that for every charge
`0 < q ≤ ē₀`, level `k ≥ 1`, cube side `M` (`L ∣ M`, `M/L` odd, `4 L < M`, `M ≥ M₀`), `K' ≥ 13`,
mass `μ = L^k m₀ ∈ [0, 1]`, real character `α_χ` and external connection `𝒞` with
`𝒞 + A_χ ∈ G̃_k`: `det K_k(𝒞 + A_χ) / det K_k(A_χ) = exp ∑_{X ∈ 𝒫_k} E_k^det(X, 𝒞)`. -/
theorem exists_chargeCeiling_det_div_det_eq_exp_sum_externalDeterminant {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL1 : 1 < L) {ε : ℝ} (hε : 0 < ε) :
    ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∃ M₀ : ℝ, ∀ q : ℝ, 0 < q → q ≤ ē₀ →
      ∀ (k M K' : ℕ) [NeZero M] [NeZero K'], 1 ≤ k → L ∣ M → Odd (M / L) → 4 * L < M →
      M₀ ≤ M → 13 ≤ K' → ∀ μ m₀ : ℝ, μ = (L : ℝ) ^ k * m₀ → 0 ≤ μ → μ ≤ 1 →
      ∀ αχ : Set.powersetCard (Fin 3) 1 → ℝ,
      (∀ I, Complex.exp (Complex.I * q * αχ I) ^ 2 = 1) →
      ∀ 𝒞 : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ,
        IsLocallyGaugeBounded (L ^ k) (L * (M * K')) M ((5 * M : ℕ) : ℝ) (q ^ (-1 + ε))
          (𝒞 + chamberSeamField (L ^ k * (L * (M * K'))) αχ) →
        (ChamberDirac.terminalFineMaps (coarseOperatorC (n := 2)
          (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μ
          (linkPhaseC q (𝒞 + chamberSeamField (L ^ k * (L * (M * K'))) αχ))
          (chamberSitePhase L k q (𝒞 + chamberSeamField (L ^ k * (L * (M * K'))) αχ)))
          (blockAverageUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L (M * K'))
            (chamberBlockPhase L k (M * K') q
              (𝒞 + chamberSeamField (L ^ k * (L * (M * K'))) αχ)))
          (blockLiftUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L (M * K'))
            (chamberBlockPhase L k (M * K') q
              (𝒞 + chamberSeamField (L ^ k * (L * (M * K'))) αχ)))
          (1 / (L : ℝ))).det /
        (ChamberDirac.terminalFineMaps (coarseOperatorC (n := 2)
          (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μ (linkPhaseC q (chamberSeamField (L ^ k * (L * (M * K'))) αχ))
          (chamberSitePhase L k q (chamberSeamField (L ^ k * (L * (M * K'))) αχ)))
          (blockAverageUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L (M * K'))
            (chamberBlockPhase L k (M * K') q (chamberSeamField (L ^ k * (L * (M * K'))) αχ)))
          (blockLiftUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L (M * K'))
            (chamberBlockPhase L k (M * K') q (chamberSeamField (L ^ k * (L * (M * K'))) αχ)))
          (1 / (L : ℝ))).det =
          Complex.exp (∑ X ∈ connectedPolymers (L * K'),
              externalDeterminant (chamberDeterminantTerm ρ L M K' k m₀ q αχ) X 𝒞) := by
  obtain ⟨ē₀, hē₀, M₀, H⟩ :=
    exists_chargeCeiling_det_div_det_eq_exp_sum_determinantShift hρ hρ1 L hL hL1 hε
  refine ⟨ē₀, hē₀, M₀, fun q hq hqē k M K' _ _ hk hLM hodd h4 hM₀ hK' μ m₀ hμ hμ0 hμ1 αχ hχ 𝒞
    hB ↦ ?_⟩
  have h := H q hq hqē k M K' hk hLM hodd h4 hM₀ hK' μ m₀ hμ hμ0 hμ1 αχ hχ 0 𝒞
    (by simpa only [zero_add] using hB)
  have hs : ∑ X ∈ connectedPolymers (L * K'),
      determinantShift (chamberDeterminantTerm ρ L M K' k m₀ q αχ) X (0, 𝒞) = 0 :=
    sum_eq_zero fun X _ ↦ by simp only [determinantShift, zero_add, sub_self]
  simpa only [hs, zero_add] using h

end AbelianGauge
