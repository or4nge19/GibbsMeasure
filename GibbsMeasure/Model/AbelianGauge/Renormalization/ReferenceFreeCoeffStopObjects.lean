/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceFreeCoeffStop
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceStopObjects

/-!
# The reference coefficients are the jets of the named stop free logarithm

QED3.tex 31a47c5 `c_m = N_0^{(m)}(0)` (l.17911) with eq:interacting-one-cell-free-log
(l.18195–18200): the statement
`exists_chargeCeiling_ofReal_referenceFreeCoeff_eq_iteratedDeriv_oneCellFreeLog` with the free
logarithm of the base cell at the stop written as `chamberStopFreeLog`; and
`exists_chargeCeiling_analyticOnNhd_oneCellFreeLog_and_freeRatio_eq_exp` (`ℓ_0` analytic on the
printed disc, `N_0 = e^{ℓ_0}` there) on the same named object.

* `AbelianGauge.exists_chargeCeiling_ofReal_referenceFreeCoeff_eq_iteratedDeriv_chamberStopFreeLog`
* `AbelianGauge.exists_chargeCeiling_analyticOnNhd_chamberStopFreeLog_and_freeRatio_eq_exp`

## References

* QED3.tex 31a47c5: l.17911, l.18195–18200.
-/

@[expose] public section

noncomputable section

open Finset Matrix LatticeGauge LatticeGauge.Abelian
open scoped ContDiff Matrix.Norms.L2Operator

namespace AbelianGauge

open AffineSignedPerm Extraction SimpleGraph EuclideanSpace Polymer CubicalCochain ChamberDirac

/-- WEAKER THAN THE PRINT, said first: everything said first in
`exists_chargeCeiling_ofReal_referenceFreeCoeff_eq_iteratedDeriv_oneCellFreeLog`.
**The reference coefficients are the jets of the stop free logarithm, on the named free
logarithm** (QED3.tex 31a47c5 `c_m = N_0^{(m)}(0)` l.17911 with eq:interacting-one-cell-free-log
l.18195–18200), a THEOREM: no premise is another statement's conclusion. CONCLUSION: for every `d`,
`referenceFreeCoeff n p W ρ m_ref η v β d = (e^{ℓ_0})^{(d)}(0)` with
`ℓ_0 = chamberStopFreeLog ρ L m T K k μ̂_K q α_χ ĉ` at the fine mass `μ̂_K = depthMass L m̄ K`.
Proof: that statement (`chamberStopFreeLog_def`).
BINDER ORDER: as that statement. -/
theorem exists_chargeCeiling_ofReal_referenceFreeCoeff_eq_iteratedDeriv_chamberStopFreeLog {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) {ε : ℝ}
    (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) {αh : ℝ} (hαh0 : 0 < αh) (hαh1 : αh < 1) :
    ∃ a' : ℝ, 0 ≤ a' ∧ ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ M₀ : ℝ,
      ∀ m T K k : ℕ, L ∣ L ^ m → Odd (L ^ m / L) → 4 * L < L ^ m →
      fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a' 2 ≤ ((L ^ m : ℕ) : ℝ) →
      M₀ ≤ ((L ^ m : ℕ) : ℝ) → 1 ≤ k →
      (∀ j, j < k → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1))) →
      ∀ mbar : ℝ, 0 < mbar →
      ∀ (q : ℕ → ℝ) (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ),
        (∀ j, j < k → 0 < q j ∧ q j ≤ ē₀) →
        (∀ j, j < k → q (j + 1) = (L : ℝ) ^ (1 / 2 : ℝ) * q j) →
        (∀ j, j < k → αχ (j + 1) = (L : ℝ) ^ (-(1 / 2) : ℝ) • αχ j) →
        (∀ j, j < k → ∀ I, Complex.exp (Complex.I * q j * αχ j I) ^ 2 = 1) →
      ∀ (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (z : ProbeSpace) (η r B : ℝ), 0 < η → η ≤ 1 →
      0 ≤ r → 0 < B → (∀ μ ν, ContDiff ℝ ∞ (β μ ν)) → (∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) →
      (∀ i μ ν y, |partialDeriv i (β μ ν) y| ≤ B) →
      (∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (β μ ν)) y| ≤ B) →
      ∀ (p : ℕ) (v : ProbeSpace),
      L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) = L * p →
      (∀ y : ProbeSpace, ‖y - (z + v)‖ ≤ r + 2 →
        ∀ μ, (p : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((p : ℝ) * (η / 2)) / 8) →
      ∀ h e : ℝ, 0 < e → q k ≤ 1 → q k = e * √(η * ((L ^ k : ℕ) : ℝ)) →
      η * ((L ^ k : ℕ) : ℝ) ≤ h →
      ∀ ĉ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
        (Fin 3) → ℝ,
      (∀ l, ĉ l = e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ *
        periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
          (referenceCellForm p η v β 0) (LatticeLink.equivCubicalCell l)) →
      ∀ μm : ℝ, 0 < μm → μm ≤ (L : ℝ) ^ k * depthMass L mbar K →
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * q k ^ (2 * ε) ≤ 1 / 2 →
      (∀ I, Complex.exp (Complex.I * q 0 * αχ 0 I) = -1) →
      ∀ (n : ℕ) [NeZero n], L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)) = n →
      ∀ mref : ℝ, mref * η = depthMass L mbar K →
    ∀ dd : ℕ, (referenceFreeCoeff n p ![6, 6 * √2, 6 * √2, 6] ρ mref η v β dd : ℂ) =
      iteratedDeriv dd (fun s ↦ Complex.exp
        (chamberStopFreeLog ρ L m T K k (depthMass L mbar K) q αχ ĉ s)) 0 :=
  exists_chargeCeiling_ofReal_referenceFreeCoeff_eq_iteratedDeriv_oneCellFreeLog hρ hρ1 L hL hL5
    hε hε2 hαh0 hαh1

/-- WEAKER THAN THE PRINT, said first: everything said first in
`exists_chargeCeiling_analyticOnNhd_oneCellFreeLog_and_freeRatio_eq_exp`.
**`ℓ₀` is analytic on the printed disc and `N₀(t) = e^{ℓ₀(t)}` there, on the named free
logarithm** (QED3.tex 31a47c5 prop:interacting-one-cell, eq:interacting-one-cell-free-log
l.18195–18200, at `θ = 0`), a THEOREM: no premise is another statement's conclusion. CONCLUSION:
that statement's, with `ℓ₀ = chamberStopFreeLog ρ L m T K k μ̂_K q α_χ ĉ` at the fine mass
`μ̂_K = depthMass L m̄ K`. Proof: that statement, whose `ℓ₀` is the unfolded definition
(`chamberStopFreeLog_def`). BINDER ORDER: as that statement. -/
theorem exists_chargeCeiling_analyticOnNhd_chamberStopFreeLog_and_freeRatio_eq_exp {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) {ε : ℝ}
    (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) {αh : ℝ} (hαh0 : 0 < αh) (hαh1 : αh < 1) :
    ∃ a' : ℝ, 0 ≤ a' ∧ ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ M₀ : ℝ,
      ∀ m T K k : ℕ, L ∣ L ^ m → Odd (L ^ m / L) → 4 * L < L ^ m →
      fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a' 2 ≤ ((L ^ m : ℕ) : ℝ) →
      M₀ ≤ ((L ^ m : ℕ) : ℝ) → 1 ≤ k →
      ∀ hlev : (∀ j, j < k → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1))),
      ∀ mbar : ℝ, 0 < mbar →
      ∀ (q : ℕ → ℝ) (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ),
        (∀ j, j < k → 0 < q j ∧ q j ≤ ē₀) →
        (∀ j, j < k → q (j + 1) = (L : ℝ) ^ (1 / 2 : ℝ) * q j) →
        (∀ j, j < k → αχ (j + 1) = (L : ℝ) ^ (-(1 / 2) : ℝ) • αχ j) →
        (∀ j, j < k → ∀ I, Complex.exp (Complex.I * q j * αχ j I) ^ 2 = 1) →
      ∀ (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (z : ProbeSpace) (η r B : ℝ), 0 < η → η ≤ 1 →
      0 ≤ r → 0 < B → (∀ μ ν, ContDiff ℝ ∞ (β μ ν)) → (∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) →
      (∀ i μ ν y, |partialDeriv i (β μ ν) y| ≤ B) →
      (∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (β μ ν)) y| ≤ B) →
      ∀ (p : ℕ) (v : ProbeSpace) (c : Fin 3 → ℕ),
      L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) = L * p →
      (∀ y : ProbeSpace, ‖y - (z + v)‖ ≤ r + 2 →
        ∀ μ, (p : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((p : ℝ) * (η / 2)) / 8) →
      ∀ h e : ℝ, 0 < e → q k ≤ 1 → q k = e * √(η * ((L ^ k : ℕ) : ℝ)) →
      η * ((L ^ k : ℕ) : ℝ) ≤ h →
      ∀ ĉ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
        (Fin 3) → ℝ,
      (∀ l, ĉ l = e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ *
        periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
          (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell l)) →
      ∀ μm : ℝ, 0 < μm → μm ≤ (L : ℝ) ^ k * depthMass L mbar K →
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * q k ^ (2 * ε) ≤ 1 / 2 →
    let N₀ : ℂ → ℂ := fun t ↦
        (∑ i, bondDifferenceC (n := 2)
            (ZMod.torusCast (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
            (fun b ↦ Complex.exp (Complex.I * (t * ((√η * periodizedSource
                (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
                (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell
                  (LatticeLink.congr (siteCast (pow_mul_chamberFlowSide_eq L m T K hlev
                    (Nat.zero_le k))) (Equiv.refl (Fin 3))
                    (LatticeLink.equivCubicalCell.symm b))) : ℝ) : ℂ))) *
              linkPhaseC (q 0)
                (chamberSeamField (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))) (αχ 0)) b)
            i + (depthMass L mbar K : ℂ) • 1).det /
          (∑ i, bondDifferenceC (n := 2)
            (ZMod.torusCast (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
            (linkPhaseC (q 0)
              (chamberSeamField (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))) (αχ 0))) i +
            (depthMass L mbar K : ℂ) • 1).det
    AnalyticOnNhd ℂ (chamberStopFreeLog ρ L m T K k (depthMass L mbar K) q αχ ĉ)
        (Metric.ball (0 : ℂ) (q k ^ (3 * ε) / (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B)))) ∧
      ∀ t ∈ Metric.ball (0 : ℂ) (q k ^ (3 * ε) / (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B))),
        N₀ t = Complex.exp
          (chamberStopFreeLog ρ L m T K k (depthMass L mbar K) q αχ ĉ t) :=
  exists_chargeCeiling_analyticOnNhd_oneCellFreeLog_and_freeRatio_eq_exp hρ hρ1 L hL hL5 hε hε2
    hαh0 hαh1

end AbelianGauge
