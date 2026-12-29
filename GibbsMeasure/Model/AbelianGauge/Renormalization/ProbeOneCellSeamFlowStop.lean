/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellSeamConnectionDomain
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairStopRemainder
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepInverse
public import GibbsMeasure.Model.AbelianGauge.Renormalization.LocalizationResummation

/-!
# The one-cell statement at the stop of the tuned flow

QED3.tex 31a47c5 prop:interacting-one-cell (l.18184–18216) at the stop level `k_*` of the tuned
trajectory (l.13547–13550, thm:rgfl-terminal-zero-pair l.13647–13664), with the activity and mass
inputs of lem:terminal-common-perturbation (l.14899–14902) taken from the trajectory.

* `AbelianGauge.exists_oneCellFreeLog_and_oneCellError_of_seam_flowStop`: the one-cell statement
  with the activity, mass and leg-weight bounds and the charge and seam conditions of the frame
  discharged at the stop of the tuned flow (REDUCTION on the remaining premises).

## References

* QED3.tex 31a47c5: l.13377, l.13547–13550, l.13647–13664, l.14899–14902, l.18035–18039,
  l.18184–18216.
-/

@[expose] public section

noncomputable section

open Finset Matrix ChamberDirac AffineSignedPerm LatticeGauge LatticeGauge.Abelian CubicalCell
open AbelianGauge.Extraction ExteriorAlgebra Filter Topology
open scoped NNReal ContDiff Matrix.Norms.L2Operator

namespace AbelianGauge

open SimpleGraph EuclideanSpace Polymer CubicalCochain

/-- REDUCTION, premises named first: `hE`, the activity bound
`‖E_s‖_{h, κ_d, d, Dom_{k_*}} ≤ e_*^{1/4-7ε}` of the stop activity `E_s` at the leg weight
`h = (e_*^{-1/4}, e_*^{-1/4+ε})`, the rate `κ_d` and the polymer size `d`, and `hm`, the
terminal mass bound `|m_*| ≤ e_*^{3/4-8ε}`: the two bounds of eq:interacting-activity-input
(l.18035–18038; the print's `4e_*^{1/4-6ε}` and `e_*^{3/4-8ε}/8` there are stronger) in the premise
form of lem:terminal-common-perturbation (l.14899–14902); and the remaining premises of
`exists_oneCellFreeLog_and_oneCellError_of_seam_flowStop`. The existential ceiling `ē₀` is unused
after its introduction (the statement reads the ceiling `ē`; the proof takes `ē := ē₀`).
**prop:interacting-one-cell at a stop given by its activity and its terminal mass** (QED3.tex
31a47c5 l.18184–18216): everything said in `exists_oneCellFreeLog_and_oneCellError_of_seam_flowStop`
but the trajectory: the stop activity `E_s` and the terminal mass `m_*` are binders in the place of
the pair activity of the tuned trajectory and the mass `0`; the leg weight bound is proved here;
the hypotheses only the tuned flow reads (`2400 ≤ L^{1/8-3/400}`, `0 ≤ α`, the reflection
eigenbasis `b_E` and the flow parameter condition) are not hypotheses here.
No proof reads the trajectory otherwise, so the statement holds at `m_* ≠ 0`, as at the print's
reference stop (eq:rgfl-reference-terminal-input l.13807–13812). BINDER ORDER: as that statement,
with `∀ E_s m_*`, `hE`, `hm` in the place of its let-bound mass and activity. The tuned flow is its
instance (`exists_oneCellFreeLog_and_oneCellError_of_seam_flowStop`); at the reference trajectory
run at the projected photon family from an initial mass whose produced masses lie in the window up
to the stop, `hE` and `hm` are
`exists_chargeCeiling_activityNorm_chamberFlowPairActivityOf_projected_le_of_rate`. No mass gap is
claimed. -/
theorem exists_oneCellFreeLog_and_oneCellError_of_activityBound_flowStop {ρ : ℝ}
    (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL8 : 4 ^ 8 ≤ L) {α : ℝ} (hα1 : α < 1)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
    {ε : ℝ} (hε : 0 < ε) (hε200 : ε ≤ 1 / 200) (hεα : 1 - ε < α) {αh : ℝ} (hαh0 : 0 < αh)
    (hαh1 : αh < 1) :
    ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ a : ℝ, 0 ≤ a ∧ ∀ κ : ℝ, κ ≤ L * (κ - decay₀ - 1) →
      ∃ ē₀ : ℝ, 0 < ē₀ ∧
      ∀ CF CPph γw : ℝ, 0 ≤ γw → 32 * a * Real.exp (27 * (κ + 2)) ≤ CF →
      ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
      ∀ᶠ m in atTop, ∀ p0 : ℝ, ∃ ē : ℝ, 0 < ē ∧
      ∀ (rf T K : ℕ) (vK mbar cf : ℝ),
      (cf + 2) * Real.exp (-depthLogCharge L vK (K - stopLevel L m rf T K vK)) ^ ε ≤
        (1 - (L : ℝ) ^ (-ε / 2)) / 16 →
      15 ≤ vK → 2 ≤ rf → (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ rf < L) →
      (31 * L + 16 : ℝ) < vK ^ rf → depthSizeIndex L m rf T vK 0 ≤ 0 →
      stopDepth L m rf T vK < K → 61 * (sizeConst * count₀) ≤ cf → 1 ≤ p0 → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m rf T K vK)) ≤ ē →
      ∀ k₀ : ℕ, k₀ + 1 = stopLevel L m rf T K vK →
      ∀ hlev : (∀ j, j < (k₀ + 1) → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1))),
      2 ≤ chamberFlowSide L m T K (k₀ + 1) →
      31 * (L : ℝ) + 16 < ((L * chamberFlowSide L m T K (k₀ + 1) : ℕ) : ℝ) →
      (∀ j ≤ (k₀ + 1), (L : ℝ) ^ j * depthMass L mbar K ≤ 1) →
      ∀ q : ℕ → ℝ, (∀ i, q i = Real.exp (-depthLogCharge L vK (K - i))) →
      ∀ αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ, (∀ i, αχ i = fun _ ↦ Real.pi / q i) →
      ∀ Cd : ℝ, Cd = determinantCalibConst CF CPph γw ((L ^ m : ℕ) : ℝ) →
      ∀ (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (z : ProbeSpace) (η r B : ℝ), 0 < η → η ≤ 1 →
      0 ≤ r → 0 < B → (∀ μ ν, ContDiff ℝ ∞ (β μ ν)) → (∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) →
      (∀ i μ ν y, |partialDeriv i (β μ ν) y| ≤ B) →
      (∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (β μ ν)) y| ≤ B) →
      2 * (r + 3 * η / 2 + η) <
        ((L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))) : ℕ) : ℝ) * η →
      ∀ (p : ℕ) (v : ProbeSpace),
      L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))) = L * p →
      (∀ y : ProbeSpace, ‖y - (z + v)‖ ≤ r + 2 →
        ∀ μ, (p : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((p : ℝ) * (η / 2)) / 8) →
      ∀ h e Cβ D : ℝ, 0 < h → 0 < e → q (k₀ + 1) ≤ 1 → q (k₀ + 1) = e * √(η * ((L ^ (k₀ + 1) : ℕ) :
          ℝ)) →
      (η * ((L ^ (k₀ + 1) : ℕ) : ℝ) = h / L ∨ η * ((L ^ (k₀ + 1) : ℕ) : ℝ) = h / L ^ 2) →
      Cβ = 2 * √h * (1 + h + 3 * h ^ 2) * B → 2 * r + 4 ≤ D →
      ∀ ĉ : (Fin 3 → ℕ) → LatticeLink
        (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))))) (Fin 3) →
            ℝ,
      (∀ c l, ĉ c l = e⁻¹ * (√((L ^ (k₀ + 1) : ℕ) : ℝ))⁻¹ *
        periodizedSource (fun _ ↦ L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))) η
          (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell l)) →
      ∀ μm : ℝ, 0 < μm → μm ≤ (L : ℝ) ^ (k₀ + 1) * depthMass L mbar K →
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * q (k₀ + 1) ^ (2 * ε) ≤ 1 / 2 →
      48 * q (k₀ + 1) ^ (2 * ε) ≤ μm →
    let N₀ : (Fin 3 → ℕ) → ℂ → ℂ := fun c t ↦
        (∑ i, bondDifferenceC (n := 2)
            (ZMod.torusCast (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
            (fun b ↦ Complex.exp (Complex.I * (t * ((√η * periodizedSource
                (fun _ ↦ L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))) η
                (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell
                  (LatticeLink.congr (siteCast (pow_mul_chamberFlowSide_eq L m T K hlev
                    (Nat.zero_le (k₀ + 1)))) (Equiv.refl (Fin 3))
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
    let mj : ℕ → ℝ := fun _ ↦ depthMass L mbar K
    let ej : ℕ → ℝ := q
    let μ : ℝ := (L : ℝ) ^ (k₀ + 1) * depthMass L mbar K
    let qc : ℝ := q (k₀ + 1)
    let αc : Set.powersetCard (Fin 3) 1 → ℝ := αχ (k₀ + 1)
    let 𝔓X : Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K (k₀ + 1))) →
        (LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ +
            1)))))
          (Fin 3) → ℂ) → ℂ := fun X ζ ↦
        accumulatedDeterminant
          (C := fun j ↦ Fin 3 → ZMod (L * chamberFlowSide L m T K j))
          (A := fun j ↦ LatticeLink
            (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))) (Fin 3) → ℂ)
          (fun j ↦ connectedPolymers (L * chamberFlowSide L m T K j))
          (fun j X ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
            (X.image (torusCoarse L (chamberFlowSide L m T K j))).map (siteCast h).toEmbedding
            else ∅)
          (fun j c ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
            (connectionScale L (L ^ j) (L ^ m * chamberFlowSide L m T K j)
              ((fun l : LatticeLink
                  (Fin 3 → ZMod (L * L ^ j * (L ^ m * chamberFlowSide L m T K j))) (Fin 3) ↦
                c (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j (L ^ m) h))
                  (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
          (fun j ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K j) j (mj j)
            (ej j) (αχ j))
          (k₀ + 1) X ζ
    let 𝔓 : (LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ +
        1)))))
        (Fin 3) → ℝ) → ℂ → ℂ := fun ĉ₀ t ↦
      ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K (k₀ + 1)), 𝔓X X (fun l ↦ t * (ĉ₀ l : ℂ))
    let ℓ₀ : (LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ +
        1)))))
        (Fin 3) → ℝ) → ℂ → ℂ := fun ĉ₀ t ↦
      𝔓 ĉ₀ t +
      ∑' i : ℕ, (-1) ^ (i + 1) *
        (((coarseOperatorC (n := 2)
            (ZMod.torusCast (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))))
            chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ (k₀ + 1)) (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))
              (siteCast rfl x))
            ((L ^ (k₀ + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (k₀ + 1)) μ
            (linkPhaseC qc (chamberSeamField
                (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))) αc))
            (chamberSitePhase L (k₀ + 1) qc (chamberSeamField
                (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))) αc)))⁻¹ *
          ((coarseOperatorC (n := 2)
              (ZMod.torusCast (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))))
              chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ (k₀ + 1)) (L * (L ^ m * chamberFlowSide L m T K (k₀ +
                  1)))
                (siteCast rfl x))
              ((L ^ (k₀ + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (k₀ + 1)) μ
              (linkPhaseC qc ((fun l ↦ t * (ĉ₀ l : ℂ)) +
                  chamberSeamField (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))))
                      αc))
              (chamberSitePhase L (k₀ + 1) qc ((fun l ↦ t * (ĉ₀ l : ℂ)) +
                  chamberSeamField (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))))
                      αc))) -
            (coarseOperatorC (n := 2)
              (ZMod.torusCast (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))))
              chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ (k₀ + 1)) (L * (L ^ m * chamberFlowSide L m T K (k₀ +
                  1)))
                (siteCast rfl x))
              ((L ^ (k₀ + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (k₀ + 1)) μ
              (linkPhaseC qc (chamberSeamField
                  (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))) αc))
              (chamberSitePhase L (k₀ + 1) qc (chamberSeamField
                  (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))) αc))))) ^
                      i).trace / i
    let tx : ℝ := q (k₀ + 1) ^ (3 * ε) / (√h * Cβ)
    let g₁ : ℝ := (1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm
    let pβ : ℝ := (D / (η * ((L ^ (k₀ + 1) : ℕ) : ℝ)) + 2 * ((L ^ m : ℕ) : ℝ) + 4) ^ 3
    let Cfr : ℝ := 2592 * Cd * count₀ * Cβ ^ 2 *
      (((L ^ m : ℕ) : ℝ) ^ 2 * D ^ 3 * ((L : ℝ) ^ 4 / h ^ 2) + 8 * ((L ^ m : ℕ) : ℝ) ^ 5 * h)
    let Bwr : ℝ := 16 * Real.exp 6 * Cd * ((L ^ m : ℕ) : ℝ) ^ 3 * count₀ * pβ *
      Real.exp (-((L * chamberFlowSide L m T K (k₀ + 1) : ℕ) : ℝ))
    let B₁ : ℝ := 16 * g₁ * (1328 * 𝒮 ^ 2) * pβ * q (k₀ + 1) ^ (2 * ε)
    (∀ c : Fin 3 → ℕ, AnalyticOnNhd ℂ (ℓ₀ (ĉ c)) (Metric.ball (0 : ℂ) tx)) ∧
      (∀ c : Fin 3 → ℕ, ∀ t ∈ Metric.ball (0 : ℂ) tx, N₀ c t = Complex.exp (ℓ₀ (ĉ c) t)) ∧
      (∀ c c' : Fin 3 → ℕ, ∀ t ∈ Metric.ball (0 : ℂ) tx, ℓ₀ (ĉ c) t = ℓ₀ (ĉ c') t) ∧
      (∀ (w : Fin 3 → ℤ) (ĉ' : (Fin 3 → ℕ) → LatticeLink
          (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))))) (Fin 3) →
              ℝ),
        (∀ c l, ĉ' c l = e⁻¹ * (√((L ^ (k₀ + 1) : ℕ) : ℝ))⁻¹ *
          periodizedSource (fun _ ↦ L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))))
              η
            (referenceCellForm p η (v + latticePoint η w) β c) (LatticeLink.equivCubicalCell l)) →
        ∀ c c' : Fin 3 → ℕ, ∀ t ∈ Metric.ball (0 : ℂ) tx, ℓ₀ (ĉ' c') t = ℓ₀ (ĉ c) t) ∧
      (∀ (c c' : Fin 3 → ℕ) (t : ℂ),
        ℓ₀ (ĉ (fun i ↦ 2 * c i)) t = ℓ₀ (ĉ (fun i ↦ 2 * c' i)) t) ∧
      (∀ (c : Fin 3 → ℕ) (t : ℂ), ℓ₀ (ĉ c) (-t) = ℓ₀ (ĉ c) t) ∧
      (∀ (c : Fin 3 → ℕ) (t : ℝ), starRingEnd ℂ (ℓ₀ (ĉ c) t) = ℓ₀ (ĉ c) t) ∧
      (∀ (c : Fin 3 → ℕ) (t : ℂ), ‖t‖ * (√h * Cβ) < q (k₀ + 1) ^ (3 * ε) →
        ‖𝔓 (ĉ c) t‖ ≤ Cfr * q (k₀ + 1) ^ (-2 * ε) * ‖t‖ ^ 2 + Bwr) ∧
      (∀ (c : Fin 3 → ℕ) (t : ℂ), ‖t‖ ≤ q (k₀ + 1) ^ (3 * ε) / (1 + √h * Cβ) →
        ‖ℓ₀ (ĉ c) t‖ ≤ Cfr * q (k₀ + 1) ^ (4 * ε) + Bwr + B₁) ∧
      (∀ ĉ₀ : LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ +
          1)))))
          (Fin 3) → ℝ, ℓ₀ ĉ₀ 0 = 0) ∧
      (∀ (c : Fin 3 → ℕ) (u : ℂ), ‖u‖ ≤ q (k₀ + 1) ^ (3 * ε) / (1 + √h * Cβ) →
        ‖ℓ₀ (ĉ c) u‖ ≤ (Cfr * q (k₀ + 1) ^ (4 * ε) + Bwr + B₁) * ‖u‖ ^ 2 /
          (q (k₀ + 1) ^ (3 * ε) / (1 + √h * Cβ)) ^ 2) ∧
      ∀ {hop hop' cs : ℝ}, 0 ≤ hop → 0 ≤ hop' →
      (∀ (r : SignedPerm (Fin 3)) (α : Fin 2 ⊕ Fin 2),
        ∑ α', ‖bondHopping chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ r (Fin.last 3) α α'‖ ≤ hop) →
      (∀ (r : SignedPerm (Fin 3)) (α : Fin 2 ⊕ Fin 2),
        ∑ α', ‖bondHopping (fun ν ↦ -(chamberGamma ν)ᵀ) ![6, 6 * √2, 6 * √2, 6] ρ r
          (Fin.last 3) α α'‖ ≤ hop') →
      0 < cs → cs ≤ 1 / 8 →
      cs * (2 * √(hop * hop') + 6) ≤ (L : ℝ) ^ (k₀ + 1) * depthMass L mbar K / 2 →
      cs + q (k₀ + 1) ^ (3 * ε) ≤ 1 / 4 → Real.exp (cs + q (k₀ + 1) ^ (3 * ε)) * hop ≤ 8 →
      146 * (cs + q (k₀ + 1) ^ (3 * ε)) * 𝒮 ≤ 1 / 2 →
      1 ≤ cs * ((L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)) : ℕ) : ℝ) →
      ∀ c : Fin 3 → ℕ,
    let gD : (LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ +
        1)))))
        (Fin 3) → ℂ) → ℂ → ℂ := fun C₀ t ↦
      ∑' i : ℕ, (-1) ^ (i + 1) *
        (((coarseOperatorC (n := 2)
            (ZMod.torusCast (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))))
            chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ (k₀ + 1)) (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))
              (siteCast rfl x))
            ((L ^ (k₀ + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (k₀ + 1)) μ
            (linkPhaseC qc C₀)
            (chamberSitePhase L (k₀ + 1) qc C₀))⁻¹ *
          ((coarseOperatorC (n := 2)
              (ZMod.torusCast (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))))
              chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ (k₀ + 1)) (L * (L ^ m * chamberFlowSide L m T K (k₀ +
                  1)))
                (siteCast rfl x))
              ((L ^ (k₀ + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (k₀ + 1)) μ
              (linkPhaseC qc ((fun l ↦ t * (ĉ c l : ℂ)) + C₀))
              (chamberSitePhase L (k₀ + 1) qc ((fun l ↦ t * (ĉ c l : ℂ)) + C₀)))
            -
            (coarseOperatorC (n := 2)
              (ZMod.torusCast (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))))
              chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ (k₀ + 1)) (L * (L ^ m * chamberFlowSide L m T K (k₀ +
                  1)))
                (siteCast rfl x))
              ((L ^ (k₀ + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (k₀ + 1)) μ
              (linkPhaseC qc C₀)
              (chamberSitePhase L (k₀ + 1) qc C₀)))) ^ i).trace / i
    ∀ (θ : Fin 3 → ℝ) (εv : ℂ)
      (A : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))) (Fin 3) → ℝ)
      (V : ℂ → ExteriorAlgebra.WeightedEven (Pi.basisFun ℂ
        (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))) × (Fin 2 ⊕ Fin 2)) ×ₗ
          Fin 2)) 1),
    let sc : ℕ := L ^ (k₀ + 1) * L ^ m
    let cube : ChamberSite (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))) →
        Fin 3 → ZMod (L * chamberFlowSide L m T K (k₀ + 1)) :=
      fun x ↦ cubeIndex (L ^ (k₀ + 1) * L ^ m) (L * chamberFlowSide L m T K (k₀ + 1)) x.1
    ∀ (Es : chamberFlowPairSpace L m T K vK ε α κd (k₀ + 1)) (mc : ℂ),
    activityNorm (fun g : ActivityLeg (L ^ (k₀ + 1) * (L * (L ^ m *
          chamberFlowSide L m T K (k₀ + 1)))) (L ^ (k₀ + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
        activityLegWeight (q (k₀ + 1) ^ (-1 / 4 : ℝ))
          (q (k₀ + 1) ^ (-1 / 4 + ε)) (ofLex g).1) κd
        (size (L * chamberFlowSide L m T K (k₀ + 1)))
        (connectionDomain (ι := Fin 3) (L ^ (k₀ + 1))
          (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))) (L ^ m) ((L : ℝ) * ((L ^ m : ℕ) : ℝ)) α
          (connectionThreshold (q (k₀ + 1)) ε 1)
          (connectionThreshold (q (k₀ + 1)) ε 2)
          (connectionThreshold (q (k₀ + 1)) ε 3)
          (q (k₀ + 1) ^ (-1 + 2 * ε))
          (q (k₀ + 1) ^ (-1 + 3 * ε)))
        (extendFamily _ Es.1.1) ≤
      ENNReal.ofReal (q (k₀ + 1) ^ (1 / 4 - 7 * ε)) →
    ‖mc‖ ≤ q (k₀ + 1) ^ (3 / 4 - 8 * ε) →
    let 𝓔 : Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K (k₀ + 1))) →
        (LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ +
            1))))) (Fin 3) →
          ℂ) × (LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀
              + 1)))))
            (Fin 3) → ℂ) →
          ExteriorAlgebra ℂ (ActivityLeg (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ +
              1)))) sc
            (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ) :=
      extendFamily _ Es.1.1
    let h𝓔 : ∀ X ζ, 𝓔 X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _) :=
      extendFamily_mem_even_of_mem_chamberActivitySpace
        (chamberRealActivitySpace.val_mem_chamberActivitySpace _)
    let Aθ : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))) (Fin 3) → ℝ
        :=
      fun l ↦ A l + θ l.dir / (q (k₀ + 1) * ((L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)) : ℕ) :
          ℝ))
    let C₀ : LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ +
        1)))))
        (Fin 3) → ℂ :=
      (fun l : LatticeLink
          (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))))) (Fin 3) ↦
        ((θ l.dir / (q (k₀ + 1) * ((L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))
            : ℕ) : ℝ)) :
          ℝ) : ℂ)) +
        chamberSeamField (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))))
          fun _ ↦ Real.pi / q (k₀ + 1)
    let y : ℂ → ℂ := fun t ↦
      chamberTerminalDensity ρ μ L (k₀ + 1) (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))) sc rfl
          cube qc α
        αc εv mc (connectedPolymers (L * chamberFlowSide L m T K (k₀ + 1))) 𝔓X 𝓔 h𝓔 Aθ
        (fun l ↦ t * (ĉ c l : ℂ))
    let d : ℂ → ℂ := fun t ↦ (coarseOperatorC (n := 2)
      (ZMod.torusCast (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))))
          chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ
      (fun x ↦ torusBlockIndex (L ^ (k₀ + 1)) (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))
          (siteCast rfl x))
      ((L ^ (k₀ + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (k₀ + 1)) μ
      (linkPhaseC qc ((fun l ↦ t * (ĉ c l : ℂ)) + C₀))
      (chamberSitePhase L (k₀ + 1) qc ((fun l ↦ t * (ĉ c l : ℂ)) + C₀))).det
    let d₀ : ℂ := (coarseOperatorC (n := 2)
      (ZMod.torusCast (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))))
          chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ
      (fun x ↦ torusBlockIndex (L ^ (k₀ + 1)) (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))
          (siteCast rfl x))
      ((L ^ (k₀ + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (k₀ + 1)) μ (linkPhaseC qc C₀)
      (chamberSitePhase L (k₀ + 1) qc C₀)).det
    let dA : ℂ := (coarseOperatorC (n := 2)
      (ZMod.torusCast (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))))
          chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ
      (fun x ↦ torusBlockIndex (L ^ (k₀ + 1)) (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))
          (siteCast rfl x))
      ((L ^ (k₀ + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (k₀ + 1)) μ
      (linkPhaseC qc (chamberSeamField (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ +
          1)))) αc))
      (chamberSitePhase L (k₀ + 1) qc
        (chamberSeamField (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))))
            αc))).det
    let 𝒜 := chamberPhotonField L (k₀ + 1) (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))) rfl Aθ
    let W : LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ +
        1)))))
        (Fin 3) → ℂ :=
      𝒜 - fun l ↦ ((θ l.dir / (q (k₀ + 1) * ((L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K
          (k₀ + 1))) : ℕ) :
        ℝ)) : ℝ) : ℂ)
    ∀ {Cr cfl εB ϑ 𝔦 : ℝ}
      {Pc : Finset (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))))}
      {wt : ((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))) × (Fin 2 ⊕ Fin 2)) ×ₗ
          Fin 2 →
        ℝ} [Fact (∀ g, 0 < wt g)],
    Aθ ∈ chamberPhotonDomain L (k₀ + 1) (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))) (L ^ (k₀ +
        1)) rfl
      (L ^ m) (q (k₀ + 1)) ε α →
    (∀ t ∈ Metric.ball (0 : ℂ) tx, ∀ j, ∑ i, ‖evalMatrix (meanFieldC (n := 2)
      (ZMod.torusCast (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))))
          chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ
      (fun x ↦ torusBlockIndex (L ^ (k₀ + 1)) (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))
          (siteCast rfl x))
      ((L ^ (k₀ + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (k₀ + 1)) μ
      (linkPhaseC qc (𝒜 + (fun l ↦ t * (ĉ c l : ℂ)) +
        chamberSeamField (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))) αc))
      (chamberSitePhase L (k₀ + 1) qc (𝒜 + (fun l ↦ t * (ĉ c l : ℂ)) +
        chamberSeamField (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))) αc)))
      (chamberPairQuotient L (k₀ + 1) sc qc α (𝒜 + (fun l ↦ t * (ĉ c l : ℂ)) +
        chamberSeamField (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))) αc)) i j‖
            ≤ Cr) →
    (∀ t ∈ Metric.ball (0 : ℂ) tx, ∀ j, ∑ i, ‖evalMatrix (barMeanFieldC (n := 2)
      (ZMod.torusCast (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))))
          chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ
      (fun x ↦ torusBlockIndex (L ^ (k₀ + 1)) (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))
          (siteCast rfl x))
      ((L ^ (k₀ + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (k₀ + 1)) μ
      (linkPhaseC qc (𝒜 + (fun l ↦ t * (ĉ c l : ℂ)) +
        chamberSeamField (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))) αc))
      (chamberSitePhase L (k₀ + 1) qc (𝒜 + (fun l ↦ t * (ĉ c l : ℂ)) +
        chamberSeamField (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))) αc)))
      (chamberPairQuotient L (k₀ + 1) sc qc α (-(𝒜 + (fun l ↦ t * (ĉ c l : ℂ)) +
        chamberSeamField (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))) αc))) i
            j‖ ≤ Cr) →
    0 ≤ εB → 0 ≤ ϑ → ϑ * hop ≤ 8 → 𝔦 ≤ 1 / 4 →
    (∀ x, bondChargeC (ZMod.torusCast (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ +
        1)))))
        (fun l ↦ Complex.I * qc * W (LatticeLink.equivCubicalCell.symm l)) x (Fin.last 3) ≠ 0 →
      torusBlockIndex (L ^ (k₀ + 1)) (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))) (siteCast rfl
          x.1) ∈ Pc ∧
        torusBlockIndex (L ^ (k₀ + 1)) (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))
          (siteCast rfl (chamberNeighbor
            (ZMod.torusCast (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))))) x
            (Fin.last 3)).1) ∈ Pc) →
    (∀ x, ‖bondChargeC (ZMod.torusCast (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ +
        1)))))
        (fun l ↦ Complex.I * qc * W (LatticeLink.equivCubicalCell.symm l)) x (Fin.last 3)‖ ≤
      ((L ^ (k₀ + 1) : ℕ) : ℝ)⁻¹ * εB) →
    (∀ x, ‖Complex.I * qc * nestedPhaseMap
        (ZMod.torusCast (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))))) L (k₀ +
            1) ZMod.torusLift
        (fun b ↦ W (LatticeLink.equivCubicalCell.symm b)) (x, 1)‖ ≤
      3 / 2 * εB * (if torusBlockIndex (L ^ (k₀ + 1)) (L * (L ^ m * chamberFlowSide L m T K (k₀ +
          1)))
        (siteCast rfl x) ∈ Pc then 1 else 0)) →
    (∀ t ∈ Metric.ball (0 : ℂ) tx, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x,
      bondChargeC (ZMod.torusCast (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))))
          (fun l ↦ Complex.I * qc * W (LatticeLink.equivCubicalCell.symm l)) x (Fin.last 3) ≠ 0 →
        ‖bondPhaseC (ZMod.torusCast (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ +
            1)))))
          (fun l ↦ linkPhaseC qc ((fun l ↦ t * (ĉ c l : ℂ)) + C₀) l *
            Complex.exp (s * (Complex.I * qc * W (LatticeLink.equivCubicalCell.symm l)))) x
          (Fin.last 3)‖ ≤ ϑ) →
    (∀ t ∈ Metric.ball (0 : ℂ) tx, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x,
      ‖((chamberSitePhase L (k₀ + 1) qc ((fun l ↦ t * (ĉ c l : ℂ)) + C₀) * fun y ↦
          Units.mk0 (Complex.exp (s * (Complex.I * qc * nestedPhaseMap
            (ZMod.torusCast (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))))) L (k₀
                + 1) ZMod.torusLift
            (fun b ↦ W (LatticeLink.equivCubicalCell.symm b)) (y, 1))))
            (Complex.exp_ne_zero _)) x : ℂ)‖ ≤ Real.exp (3 * 𝔦 / 2)) →
    (∀ t ∈ Metric.ball (0 : ℂ) tx, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x,
      ‖((((chamberSitePhase L (k₀ + 1) qc ((fun l ↦ t * (ĉ c l : ℂ)) + C₀) * fun y ↦
          Units.mk0 (Complex.exp (s * (Complex.I * qc * nestedPhaseMap
            (ZMod.torusCast (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))))) L (k₀
                + 1) ZMod.torusLift
            (fun b ↦ W (LatticeLink.equivCubicalCell.symm b)) (y, 1))))
            (Complex.exp_ne_zero _)) x)⁻¹ : ℂˣ) : ℂ)‖ ≤ Real.exp (3 * 𝔦 / 2)) →
    146 * εB * 𝒮 ≤ 1 / 2 → 1 ≤ Cr → 226 * 𝒮 ^ 2 ≤ Cr ^ 2 → 0 ≤ cfl →
    4 * Cr * ((L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)) : ℕ) : ℝ) ^ 3 * g₁ ≤
      q (k₀ + 1) ^ (-(1 / 4) + ε) →
    4 * (2 * Cr + Polymer.count₀ + 5 * cfl + 6) *
        ((L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)) : ℕ) : ℝ) ^ 3 ≤
      q (k₀ + 1) ^ (-ε) →
    εB ≤ q (k₀ + 1) ^ (1 - ε) / 2 →
    (∀ g, wt g = Cr⁻¹ * q (k₀ + 1) ^ (-(1 / 4) + ε)) →
    (∀ t, ExteriorAlgebra.WeightedEven.val _ 1 (V t) = chamberStepInteraction ρ μ L (k₀ + 1)
      (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))) sc rfl cube qc α αc mc
      (connectedPolymers (L * chamberFlowSide L m T K (k₀ + 1))) 𝓔
      (chamberPhotonField L (k₀ + 1) (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))) rfl Aθ)
      (fun l ↦ t * (ĉ c l : ℂ))) →
    AnalyticOnNhd ℂ V (Metric.ball 0 tx) →
    (∀ t ∈ Metric.ball (0 : ℂ) tx, (blockedOperatorC (n := 2)
      (ZMod.torusCast (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))))
          chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ
      (fun x ↦ torusBlockIndex (L ^ (k₀ + 1)) (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))
          (siteCast rfl x))
      ((L ^ (k₀ + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (k₀ + 1)) μ
      (linkPhaseC qc (chamberPhotonField L (k₀ + 1) (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))
          rfl Aθ +
        (fun l ↦ t * (ĉ c l : ℂ)) +
        chamberSeamField (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))) αc))
      (chamberSitePhase L (k₀ + 1) qc
        (chamberPhotonField L (k₀ + 1) (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))) rfl Aθ +
          (fun l ↦ t * (ĉ c l : ℂ)) +
          chamberSeamField (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))))
              αc))).det ≠ 0) →
    q (k₀ + 1) ^ (1 / 4 - 9 * ε) ≤ 1 / 8 →
    52 * (16 * g₁ * (1328 * 𝒮 ^ 2) * pβ * q (k₀ + 1) ^ (2 * ε)) *
        Real.exp (-(cs * ((L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)) : ℕ) : ℝ))) ≤
      q (k₀ + 1) ^ (1 / 4 - 9 * ε) →
    (∀ t ∈ Metric.ball (0 : ℂ) tx, ∃ r₁ : ℂ,
      y t = Complex.exp (-(εv * ((L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)) : ℕ) : ℂ) ^ 3) +
        𝔓 (ĉ c) t) * (d t / dA) * (1 + r₁) ∧ ‖r₁‖ ≤ 1 / 2 * q (k₀ + 1) ^ (1 / 4 - 9 * ε)) ∧
    (∀ t ∈ Metric.ball (0 : ℂ) tx, Complex.exp (gD C₀ t) = d t / d₀) ∧
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (Metric.ball 0 tx) ∧ G 0 = 0 ∧
      Set.EqOn (Complex.exp ∘ G) (fun t ↦ y t / y 0) (Metric.ball 0 tx) ∧
      (∀ G' : ℂ → ℂ, ContinuousOn G' (Metric.ball 0 tx) →
        Set.EqOn (Complex.exp ∘ G') (fun t ↦ y t / y 0) (Metric.ball 0 tx) → G' 0 = 0 →
          Set.EqOn G' G (Metric.ball 0 tx)) ∧
      AnalyticOnNhd ℂ (fun t ↦ G t - ℓ₀ (ĉ c) t) (Metric.ball (0 : ℂ) tx) ∧ G 0 - ℓ₀ (ĉ c) 0 = 0 ∧
      (∀ t ∈ Metric.ball (0 : ℂ) tx, ‖G t - ℓ₀ (ĉ c) t‖ ≤ 3 * q (k₀ + 1) ^ (1 / 4 - 9 * ε)) ∧
      (∀ t ∈ Metric.ball (0 : ℂ) tx,
        ‖G t - ℓ₀ (ĉ c) t‖ ≤ 3 * q (k₀ + 1) ^ (1 / 4 - 9 * ε) / tx * ‖t‖) ∧
      ∀ G' : ℂ → ℂ, ContinuousOn G' (Metric.ball 0 tx) →
        Set.EqOn (Complex.exp ∘ G') (fun t ↦ y t / y 0) (Metric.ball 0 tx) → G' 0 = 0 →
        ∀ u : ℂ, ‖u‖ ≤ q (k₀ + 1) ^ (3 * ε) / (1 + √h * Cβ) →
          ‖G' u - ℓ₀ (ĉ c) u‖ ≤ 3 / 8 * ‖u‖ / (q (k₀ + 1) ^ (3 * ε) / (1 + √h * Cβ)) := by
  have hL5 : 5 ≤ L := le_trans (by norm_num) hL8
  obtain ⟨𝒮, h𝒮, M₀, a, ha, H⟩ :=
    exists_oneCellFreeLog_and_oneCellError_of_seam_connectionDomain hρ hρ1 L hL hL5 hε
      (by linarith) hαh0 hαh1
  refine ⟨𝒮, h𝒮, a, ha, fun κ hκ ↦ ?_⟩
  obtain ⟨ē₀, hē₀, H⟩ := H κ hκ
  refine ⟨ē₀, hē₀, fun CF CPph γw hγw hCF κd hκd1 hκd2 ↦ ?_⟩
  filter_upwards [Filter.eventually_map.1 (eventually_chamberInverse_conditions hL hL5 M₀),
    Filter.eventually_map.1 (eventually_chamberInverse_conditions hL hL5
      (fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a (κ + 2)))] with m hm₁ hm₂
  obtain ⟨-, hLM, hodd, h4, hM₀⟩ := hm₁
  obtain ⟨-, -, -, -, hthr⟩ := hm₂
  intro p0
  refine ⟨ē₀, hē₀, fun rf T K vK mbar cf hcharge hvK hr2 hscale h31 hT hK hcf
    hp0 hmbar hstop k₀ hks hlev hK2 hrs hm1 q hq αχ hαχ Cd hCd β z η r B hη hη1 hr hB hβ hβz
    hB₁ hB₂ hsep p v hp hpv h e Cβ D hh he hqk1 hes hash hCβ hD ĉ hĉ μm hμm0 hμm hcond hμ48 ↦ ?_⟩
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hqpos : ∀ i, 0 < q i := fun i ↦ by
    rw [hq i]
    exact Real.exp_pos _
  have hstop' : q (k₀ + 1) ≤ ē₀ := by
    rw [hq, hks]
    exact hstop
  have hq0 : ∀ j, j < k₀ + 1 → 0 < q j ∧ q j ≤ ē₀ := fun j hj ↦ ⟨hqpos j, by
    have h1 : q j ≤ q (k₀ + 1) := by
      rw [hq, hq]
      exact exp_neg_depthLogCharge_le NeZero.one_le (by omega)
    exact h1.trans hstop'⟩
  have hqs : ∀ j, j < k₀ + 1 → q (j + 1) = (L : ℝ) ^ (1 / 2 : ℝ) * q j := fun j hj ↦ by
    have hK' : K - j = (K - (j + 1)) + 1 := by
      have := (hlev j hj).1
      omega
    rw [hq, hq, hK', ← exp_neg_depthLogCharge_succ_mul_sqrt (NeZero.pos L) (K - (j + 1)),
      Real.sqrt_eq_rpow]
    ring
  have hαs : ∀ j, j < k₀ + 1 → αχ (j + 1) = (L : ℝ) ^ (-(1 / 2) : ℝ) • αχ j := fun j hj ↦ by
    rw [hαχ, hαχ, hqs j hj]
    funext I
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [Real.rpow_neg hL0.le]
    ring
  have hπ : ∀ j, Complex.I * (q j : ℂ) * ((Real.pi / q j : ℝ) : ℂ) = Real.pi * Complex.I :=
    fun j ↦ by
      have h2 : (q j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hqpos j).ne'
      rw [Complex.ofReal_div, mul_div_assoc', div_eq_iff h2]
      ring
  have hχ : ∀ j, j < k₀ + 1 → ∀ I, Complex.exp (Complex.I * q j * αχ j I) ^ 2 = 1 :=
    fun j _ I ↦ by
      rw [show αχ j I = Real.pi / q j by rw [hαχ j], hπ j, Complex.exp_pi_mul_I]
      norm_num
  have hanti : ∀ ν, Complex.exp (Complex.I * q 0 * αχ 0 (Set.powersetCard.ofSingleton ν)) = -1 :=
    fun ν ↦ by
      rw [show αχ 0 (Set.powersetCard.ofSingleton ν) = Real.pi / q 0 by rw [hαχ 0], hπ 0,
        Complex.exp_pi_mul_I]
  have H' := H CF CPph γw hγw hCF m T K (k₀ + 1) hLM hodd h4 hthr hM₀ (by omega) hlev hK2 hrs
    mbar hmbar hm1 q αχ hq0 hqs hαs hχ hanti (hαχ (k₀ + 1)) Cd hCd β z η r B hη hη1 hr hB hβ
    hβz hB₁ hB₂ hsep p v hp hpv h e Cβ D hh he hqk1 hes hash hCβ hD ĉ hĉ μm hμm0 hμm hcond hμ48
  have hcmp : q (k₀ + 1) ^ (-1 / 4 + ε) ≤ q (k₀ + 1) ^ (-1 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge (hqpos _) hqk1 (by linarith)
  have hw : ∀ x : ActivityLeg (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))))
      (L ^ (k₀ + 1) * L ^ m) (Fin 2 ⊕ Fin 2),
      q (k₀ + 1) ^ (-1 / 4 + ε) ≤
        activityLegWeight (q (k₀ + 1) ^ (-1 / 4 : ℝ)) (q (k₀ + 1) ^ (-1 / 4 + ε)) x := by
    intro x
    rcases x with x | x
    · exact hcmp
    · exact le_rfl
  have hwa : ∀ g : ActivityLeg (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))))
      (L ^ (k₀ + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      q (k₀ + 1) ^ (-(1 / 4) + ε) ≤
        activityLegWeight (q (k₀ + 1) ^ (-1 / 4 : ℝ)) (q (k₀ + 1) ^ (-1 / 4 + ε)) (ofLex g).1 :=
    fun g ↦ by
      rw [show (-(1 / 4) + ε : ℝ) = -1 / 4 + ε by ring]
      exact hw _
  intro N₀ mj ej μ qc αc 𝔓X 𝔓 ℓ₀ tx g₁ pβ Cfr Bwr B₁
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c9a, c9b, c10⟩ := H'
  refine ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c9a, c9b, ?_⟩
  intro hop hop' cs hhop0 hhop0' hhop hhop' hcs hcs8 hcsμ hcsε hexpcs h146 hτ c gD θ εv A V sc
    cube Es mc hE hm 𝓔 h𝓔 Aθ C₀ y d d₀ dA 𝒜 W Cr cfl εB ϑ 𝔦 Pc wt _ hAθ hH hHb hεB0 hϑ hϑh h𝔦 hcP
    hcε hd hz hψ hψ' hsmallB hCr hCK hcfl hg hs₂ hεB hwt hVal hV hF hs₃ hcδ
  exact c10 hhop0 hhop0' hhop hhop' hcs hcs8 hcsμ hcsε hexpcs h146 hτ c θ sc cube α εv mc 𝓔 h𝓔
    A V α hAθ (by linarith [Polymer.decay₀_nonneg]) hE hm hH hHb hεB0 hϑ hϑh h𝔦 hcP hcε hd hz
    hψ hψ' hsmallB hCr hCK hcfl hg hs₂ hεB hwa hwt hVal hV hF hs₃ hcδ

/-- **prop:interacting-one-cell at the stop of the tuned flow, with the activity and mass bounds of
(F) discharged: a REDUCTION** (QED3.tex 31a47c5 l.18184–18216; lem:terminal-common-perturbation
l.14899–14902 at the stop of the tuned trajectory, l.13547–13550, l.13647–13664). WEAKER than the
print, said first: everything said first in
`exists_oneCellFreeLog_and_oneCellError_of_seam_connectionDomain`, whose premises this statement
keeps except those listed as discharged below; the frame of
`exists_chargeCeiling_flowStop_activityNorm_le_printedUnits` with its weaker-than-print items
(odd `L` with `4^8 ≤ L` and `2400 ≤ L^{1/8-3/400}`, the print's `c_fl` condition of l.13377,
`0 < ε ≤ 1/200`, `1 - ε < α`, an eventual cube exponent `m`, one existential ceiling `ē`); the
data conditions of the one-cell frame (`hlev`, the two side conditions, the depth-mass bound) are
hypotheses beside those of the flow. FIXED as in the stop statement: the level `k₀ + 1 = k_*`, the
charges `q_j = e^{-v̂_{K-j}}`, the seam `α_{χ,j} = π/q_j`, the mass `m_{k_*} = 0`
(l.13649–13650), the activity the extension by zero of the pair activity of the tuned trajectory
with the leg weight `(e_*^{-1/4}, e_*^{-1/4+ε})`, the rate `κ_d` and the Hölder exponent `α` (also
the `α` of the pair quotient), the window `L^{k_*} L^m` with its cube map. DISCHARGED: the
activity bound on `R̃_k × 𝔛_k` (eq:interacting-activity-input l.18035–18039), the mass bound, the
leg weight, `κ₀ ≤ κ_d`, and the charge and seam conditions of the frame (`q_{j+1} = L^{1/2} q_j`
by `exp_neg_depthLogCharge_succ_mul_sqrt`, `q_j ≤ ē₀`, `e^{2i q_j α_{χ,j}} = 1`,
`e^{i q_0 α_{χ,0}} = -1`); the conditions on `m` hold eventually
(`eventually_chamberInverse_conditions`). BINDER ORDER (read off the statement): the frame;
`∃ 𝒮, a` (the threshold `M₀` of the one-cell statement is absorbed into `∀ᶠ m`); `∀ κ`; `∃ ē₀`
(unused after its introduction: the statement reads the ceiling `ē`); `∀ C^F, C^ph, γ_w`;
`∀ κ_d`; `∀ᶠ m`; `∀ p_0`; `∃ ē`; the flow data `(r, T, K, v_K, m̄, c)` with their hypotheses
and `e_{k_*} ≤ ē`; `k₀` with `k₀ + 1 = k_*`; then the one-cell data as there.
Conclusion: that of `exists_oneCellFreeLog_and_oneCellError_of_seam_connectionDomain`
at these objects. Lean proof:
`exists_oneCellFreeLog_and_oneCellError_of_activityBound_flowStop` at the pair activity of the
tuned trajectory and the mass `0`; its activity bound is
`exists_chargeCeiling_flowStop_activityNorm_le_printedUnits`. -/
theorem exists_oneCellFreeLog_and_oneCellError_of_seam_flowStop {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL8 : 4 ^ 8 ≤ L)
    (hL2400 : 2400 ≤ (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400)) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (hbE : IsReflectionEigenbasis bE)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
    {ε : ℝ} (hε : 0 < ε) (hε200 : ε ≤ 1 / 200) (hεα : 1 - ε < α) {αh : ℝ} (hαh0 : 0 < αh)
    (hαh1 : αh < 1) :
    ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ a : ℝ, 0 ≤ a ∧ ∀ κ : ℝ, κ ≤ L * (κ - decay₀ - 1) →
      ∃ ē₀ : ℝ, 0 < ē₀ ∧
      ∀ CF CPph γw : ℝ, 0 ≤ γw → 32 * a * Real.exp (27 * (κ + 2)) ≤ CF →
      ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
      ∀ᶠ m in atTop, ∀ p0 : ℝ, ∃ ē : ℝ, 0 < ē ∧
      ∀ (rf T K : ℕ) (vK mbar cf : ℝ),
      (cf + 2) * Real.exp (-depthLogCharge L vK (K - stopLevel L m rf T K vK)) ^ ε ≤
        (1 - (L : ℝ) ^ (-ε / 2)) / 16 →
      15 ≤ vK → 2 ≤ rf → (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ rf < L) →
      (31 * L + 16 : ℝ) < vK ^ rf → depthSizeIndex L m rf T vK 0 ≤ 0 →
      stopDepth L m rf T vK < K → 61 * (sizeConst * count₀) ≤ cf → 1 ≤ p0 → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m rf T K vK)) ≤ ē →
      ∀ k₀ : ℕ, k₀ + 1 = stopLevel L m rf T K vK →
      ∀ hlev : (∀ j, j < (k₀ + 1) → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1))),
      2 ≤ chamberFlowSide L m T K (k₀ + 1) →
      31 * (L : ℝ) + 16 < ((L * chamberFlowSide L m T K (k₀ + 1) : ℕ) : ℝ) →
      (∀ j ≤ (k₀ + 1), (L : ℝ) ^ j * depthMass L mbar K ≤ 1) →
      ∀ q : ℕ → ℝ, (∀ i, q i = Real.exp (-depthLogCharge L vK (K - i))) →
      ∀ αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ, (∀ i, αχ i = fun _ ↦ Real.pi / q i) →
      ∀ Cd : ℝ, Cd = determinantCalibConst CF CPph γw ((L ^ m : ℕ) : ℝ) →
      ∀ (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (z : ProbeSpace) (η r B : ℝ), 0 < η → η ≤ 1 →
      0 ≤ r → 0 < B → (∀ μ ν, ContDiff ℝ ∞ (β μ ν)) → (∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) →
      (∀ i μ ν y, |partialDeriv i (β μ ν) y| ≤ B) →
      (∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (β μ ν)) y| ≤ B) →
      2 * (r + 3 * η / 2 + η) <
        ((L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))) : ℕ) : ℝ) * η →
      ∀ (p : ℕ) (v : ProbeSpace),
      L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))) = L * p →
      (∀ y : ProbeSpace, ‖y - (z + v)‖ ≤ r + 2 →
        ∀ μ, (p : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((p : ℝ) * (η / 2)) / 8) →
      ∀ h e Cβ D : ℝ, 0 < h → 0 < e → q (k₀ + 1) ≤ 1 → q (k₀ + 1) = e * √(η * ((L ^ (k₀ + 1) : ℕ) :
          ℝ)) →
      (η * ((L ^ (k₀ + 1) : ℕ) : ℝ) = h / L ∨ η * ((L ^ (k₀ + 1) : ℕ) : ℝ) = h / L ^ 2) →
      Cβ = 2 * √h * (1 + h + 3 * h ^ 2) * B → 2 * r + 4 ≤ D →
      ∀ ĉ : (Fin 3 → ℕ) → LatticeLink
        (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))))) (Fin 3) →
            ℝ,
      (∀ c l, ĉ c l = e⁻¹ * (√((L ^ (k₀ + 1) : ℕ) : ℝ))⁻¹ *
        periodizedSource (fun _ ↦ L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))) η
          (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell l)) →
      ∀ μm : ℝ, 0 < μm → μm ≤ (L : ℝ) ^ (k₀ + 1) * depthMass L mbar K →
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * q (k₀ + 1) ^ (2 * ε) ≤ 1 / 2 →
      48 * q (k₀ + 1) ^ (2 * ε) ≤ μm →
    let N₀ : (Fin 3 → ℕ) → ℂ → ℂ := fun c t ↦
        (∑ i, bondDifferenceC (n := 2)
            (ZMod.torusCast (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
            (fun b ↦ Complex.exp (Complex.I * (t * ((√η * periodizedSource
                (fun _ ↦ L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))) η
                (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell
                  (LatticeLink.congr (siteCast (pow_mul_chamberFlowSide_eq L m T K hlev
                    (Nat.zero_le (k₀ + 1)))) (Equiv.refl (Fin 3))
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
    let mj : ℕ → ℝ := fun _ ↦ depthMass L mbar K
    let ej : ℕ → ℝ := q
    let μ : ℝ := (L : ℝ) ^ (k₀ + 1) * depthMass L mbar K
    let qc : ℝ := q (k₀ + 1)
    let αc : Set.powersetCard (Fin 3) 1 → ℝ := αχ (k₀ + 1)
    let 𝔓X : Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K (k₀ + 1))) →
        (LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ +
            1)))))
          (Fin 3) → ℂ) → ℂ := fun X ζ ↦
        accumulatedDeterminant
          (C := fun j ↦ Fin 3 → ZMod (L * chamberFlowSide L m T K j))
          (A := fun j ↦ LatticeLink
            (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))) (Fin 3) → ℂ)
          (fun j ↦ connectedPolymers (L * chamberFlowSide L m T K j))
          (fun j X ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
            (X.image (torusCoarse L (chamberFlowSide L m T K j))).map (siteCast h).toEmbedding
            else ∅)
          (fun j c ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
            (connectionScale L (L ^ j) (L ^ m * chamberFlowSide L m T K j)
              ((fun l : LatticeLink
                  (Fin 3 → ZMod (L * L ^ j * (L ^ m * chamberFlowSide L m T K j))) (Fin 3) ↦
                c (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j (L ^ m) h))
                  (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
          (fun j ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K j) j (mj j)
            (ej j) (αχ j))
          (k₀ + 1) X ζ
    let 𝔓 : (LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ +
        1)))))
        (Fin 3) → ℝ) → ℂ → ℂ := fun ĉ₀ t ↦
      ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K (k₀ + 1)), 𝔓X X (fun l ↦ t * (ĉ₀ l : ℂ))
    let ℓ₀ : (LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ +
        1)))))
        (Fin 3) → ℝ) → ℂ → ℂ := fun ĉ₀ t ↦
      𝔓 ĉ₀ t +
      ∑' i : ℕ, (-1) ^ (i + 1) *
        (((coarseOperatorC (n := 2)
            (ZMod.torusCast (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))))
            chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ (k₀ + 1)) (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))
              (siteCast rfl x))
            ((L ^ (k₀ + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (k₀ + 1)) μ
            (linkPhaseC qc (chamberSeamField
                (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))) αc))
            (chamberSitePhase L (k₀ + 1) qc (chamberSeamField
                (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))) αc)))⁻¹ *
          ((coarseOperatorC (n := 2)
              (ZMod.torusCast (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))))
              chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ (k₀ + 1)) (L * (L ^ m * chamberFlowSide L m T K (k₀ +
                  1)))
                (siteCast rfl x))
              ((L ^ (k₀ + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (k₀ + 1)) μ
              (linkPhaseC qc ((fun l ↦ t * (ĉ₀ l : ℂ)) +
                  chamberSeamField (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))))
                      αc))
              (chamberSitePhase L (k₀ + 1) qc ((fun l ↦ t * (ĉ₀ l : ℂ)) +
                  chamberSeamField (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))))
                      αc))) -
            (coarseOperatorC (n := 2)
              (ZMod.torusCast (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))))
              chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ (k₀ + 1)) (L * (L ^ m * chamberFlowSide L m T K (k₀ +
                  1)))
                (siteCast rfl x))
              ((L ^ (k₀ + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (k₀ + 1)) μ
              (linkPhaseC qc (chamberSeamField
                  (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))) αc))
              (chamberSitePhase L (k₀ + 1) qc (chamberSeamField
                  (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))) αc))))) ^
                      i).trace / i
    let tx : ℝ := q (k₀ + 1) ^ (3 * ε) / (√h * Cβ)
    let g₁ : ℝ := (1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm
    let pβ : ℝ := (D / (η * ((L ^ (k₀ + 1) : ℕ) : ℝ)) + 2 * ((L ^ m : ℕ) : ℝ) + 4) ^ 3
    let Cfr : ℝ := 2592 * Cd * count₀ * Cβ ^ 2 *
      (((L ^ m : ℕ) : ℝ) ^ 2 * D ^ 3 * ((L : ℝ) ^ 4 / h ^ 2) + 8 * ((L ^ m : ℕ) : ℝ) ^ 5 * h)
    let Bwr : ℝ := 16 * Real.exp 6 * Cd * ((L ^ m : ℕ) : ℝ) ^ 3 * count₀ * pβ *
      Real.exp (-((L * chamberFlowSide L m T K (k₀ + 1) : ℕ) : ℝ))
    let B₁ : ℝ := 16 * g₁ * (1328 * 𝒮 ^ 2) * pβ * q (k₀ + 1) ^ (2 * ε)
    (∀ c : Fin 3 → ℕ, AnalyticOnNhd ℂ (ℓ₀ (ĉ c)) (Metric.ball (0 : ℂ) tx)) ∧
      (∀ c : Fin 3 → ℕ, ∀ t ∈ Metric.ball (0 : ℂ) tx, N₀ c t = Complex.exp (ℓ₀ (ĉ c) t)) ∧
      (∀ c c' : Fin 3 → ℕ, ∀ t ∈ Metric.ball (0 : ℂ) tx, ℓ₀ (ĉ c) t = ℓ₀ (ĉ c') t) ∧
      (∀ (w : Fin 3 → ℤ) (ĉ' : (Fin 3 → ℕ) → LatticeLink
          (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))))) (Fin 3) →
              ℝ),
        (∀ c l, ĉ' c l = e⁻¹ * (√((L ^ (k₀ + 1) : ℕ) : ℝ))⁻¹ *
          periodizedSource (fun _ ↦ L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))))
              η
            (referenceCellForm p η (v + latticePoint η w) β c) (LatticeLink.equivCubicalCell l)) →
        ∀ c c' : Fin 3 → ℕ, ∀ t ∈ Metric.ball (0 : ℂ) tx, ℓ₀ (ĉ' c') t = ℓ₀ (ĉ c) t) ∧
      (∀ (c c' : Fin 3 → ℕ) (t : ℂ),
        ℓ₀ (ĉ (fun i ↦ 2 * c i)) t = ℓ₀ (ĉ (fun i ↦ 2 * c' i)) t) ∧
      (∀ (c : Fin 3 → ℕ) (t : ℂ), ℓ₀ (ĉ c) (-t) = ℓ₀ (ĉ c) t) ∧
      (∀ (c : Fin 3 → ℕ) (t : ℝ), starRingEnd ℂ (ℓ₀ (ĉ c) t) = ℓ₀ (ĉ c) t) ∧
      (∀ (c : Fin 3 → ℕ) (t : ℂ), ‖t‖ * (√h * Cβ) < q (k₀ + 1) ^ (3 * ε) →
        ‖𝔓 (ĉ c) t‖ ≤ Cfr * q (k₀ + 1) ^ (-2 * ε) * ‖t‖ ^ 2 + Bwr) ∧
      (∀ (c : Fin 3 → ℕ) (t : ℂ), ‖t‖ ≤ q (k₀ + 1) ^ (3 * ε) / (1 + √h * Cβ) →
        ‖ℓ₀ (ĉ c) t‖ ≤ Cfr * q (k₀ + 1) ^ (4 * ε) + Bwr + B₁) ∧
      (∀ ĉ₀ : LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ +
          1)))))
          (Fin 3) → ℝ, ℓ₀ ĉ₀ 0 = 0) ∧
      (∀ (c : Fin 3 → ℕ) (u : ℂ), ‖u‖ ≤ q (k₀ + 1) ^ (3 * ε) / (1 + √h * Cβ) →
        ‖ℓ₀ (ĉ c) u‖ ≤ (Cfr * q (k₀ + 1) ^ (4 * ε) + Bwr + B₁) * ‖u‖ ^ 2 /
          (q (k₀ + 1) ^ (3 * ε) / (1 + √h * Cβ)) ^ 2) ∧
      ∀ {hop hop' cs : ℝ}, 0 ≤ hop → 0 ≤ hop' →
      (∀ (r : SignedPerm (Fin 3)) (α : Fin 2 ⊕ Fin 2),
        ∑ α', ‖bondHopping chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ r (Fin.last 3) α α'‖ ≤ hop) →
      (∀ (r : SignedPerm (Fin 3)) (α : Fin 2 ⊕ Fin 2),
        ∑ α', ‖bondHopping (fun ν ↦ -(chamberGamma ν)ᵀ) ![6, 6 * √2, 6 * √2, 6] ρ r
          (Fin.last 3) α α'‖ ≤ hop') →
      0 < cs → cs ≤ 1 / 8 →
      cs * (2 * √(hop * hop') + 6) ≤ (L : ℝ) ^ (k₀ + 1) * depthMass L mbar K / 2 →
      cs + q (k₀ + 1) ^ (3 * ε) ≤ 1 / 4 → Real.exp (cs + q (k₀ + 1) ^ (3 * ε)) * hop ≤ 8 →
      146 * (cs + q (k₀ + 1) ^ (3 * ε)) * 𝒮 ≤ 1 / 2 →
      1 ≤ cs * ((L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)) : ℕ) : ℝ) →
      ∀ c : Fin 3 → ℕ,
    let gD : (LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ +
        1)))))
        (Fin 3) → ℂ) → ℂ → ℂ := fun C₀ t ↦
      ∑' i : ℕ, (-1) ^ (i + 1) *
        (((coarseOperatorC (n := 2)
            (ZMod.torusCast (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))))
            chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ (k₀ + 1)) (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))
              (siteCast rfl x))
            ((L ^ (k₀ + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (k₀ + 1)) μ
            (linkPhaseC qc C₀)
            (chamberSitePhase L (k₀ + 1) qc C₀))⁻¹ *
          ((coarseOperatorC (n := 2)
              (ZMod.torusCast (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))))
              chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ (k₀ + 1)) (L * (L ^ m * chamberFlowSide L m T K (k₀ +
                  1)))
                (siteCast rfl x))
              ((L ^ (k₀ + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (k₀ + 1)) μ
              (linkPhaseC qc ((fun l ↦ t * (ĉ c l : ℂ)) + C₀))
              (chamberSitePhase L (k₀ + 1) qc ((fun l ↦ t * (ĉ c l : ℂ)) + C₀)))
            -
            (coarseOperatorC (n := 2)
              (ZMod.torusCast (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))))
              chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ (k₀ + 1)) (L * (L ^ m * chamberFlowSide L m T K (k₀ +
                  1)))
                (siteCast rfl x))
              ((L ^ (k₀ + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (k₀ + 1)) μ
              (linkPhaseC qc C₀)
              (chamberSitePhase L (k₀ + 1) qc C₀)))) ^ i).trace / i
    ∀ (θ : Fin 3 → ℝ) (εv : ℂ)
      (A : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))) (Fin 3) → ℝ)
      (V : ℂ → ExteriorAlgebra.WeightedEven (Pi.basisFun ℂ
        (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))) × (Fin 2 ⊕ Fin 2)) ×ₗ
          Fin 2)) 1),
    let sc : ℕ := L ^ (k₀ + 1) * L ^ m
    let cube : ChamberSite (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))) →
        Fin 3 → ZMod (L * chamberFlowSide L m T K (k₀ + 1)) :=
      fun x ↦ cubeIndex (L ^ (k₀ + 1) * L ^ m) (L * chamberFlowSide L m T K (k₀ + 1)) x.1
    let mc : ℂ := 0
    let 𝓔 : Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K (k₀ + 1))) →
        (LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ +
            1))))) (Fin 3) →
          ℂ) × (LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀
              + 1)))))
            (Fin 3) → ℂ) →
          ExteriorAlgebra ℂ (ActivityLeg (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ +
              1)))) sc
            (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ) :=
      extendFamily _ (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0
        (tunedFlowMass (stopLevel L m rf T K vK) L
          (fun i ↦ Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε))
          (fun i ↦ Real.exp (-depthLogCharge L vK (K - i)) ^ (1 / 4 - 7 * ε))
          (chamberFlowMass L m T K vK ε α κd) (chamberFlowStep ρ L m T K vK ε α κd bE mbar p0))
        (k₀ + 1)).1.1
    let h𝓔 : ∀ X ζ, 𝓔 X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _) :=
      extendFamily_mem_even_of_mem_chamberActivitySpace
        (chamberRealActivitySpace.val_mem_chamberActivitySpace _)
    let Aθ : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))) (Fin 3) → ℝ
        :=
      fun l ↦ A l + θ l.dir / (q (k₀ + 1) * ((L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)) : ℕ) :
          ℝ))
    let C₀ : LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ +
        1)))))
        (Fin 3) → ℂ :=
      (fun l : LatticeLink
          (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))))) (Fin 3) ↦
        ((θ l.dir / (q (k₀ + 1) * ((L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))
            : ℕ) : ℝ)) :
          ℝ) : ℂ)) +
        chamberSeamField (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))))
          fun _ ↦ Real.pi / q (k₀ + 1)
    let y : ℂ → ℂ := fun t ↦
      chamberTerminalDensity ρ μ L (k₀ + 1) (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))) sc rfl
          cube qc α
        αc εv mc (connectedPolymers (L * chamberFlowSide L m T K (k₀ + 1))) 𝔓X 𝓔 h𝓔 Aθ
        (fun l ↦ t * (ĉ c l : ℂ))
    let d : ℂ → ℂ := fun t ↦ (coarseOperatorC (n := 2)
      (ZMod.torusCast (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))))
          chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ
      (fun x ↦ torusBlockIndex (L ^ (k₀ + 1)) (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))
          (siteCast rfl x))
      ((L ^ (k₀ + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (k₀ + 1)) μ
      (linkPhaseC qc ((fun l ↦ t * (ĉ c l : ℂ)) + C₀))
      (chamberSitePhase L (k₀ + 1) qc ((fun l ↦ t * (ĉ c l : ℂ)) + C₀))).det
    let d₀ : ℂ := (coarseOperatorC (n := 2)
      (ZMod.torusCast (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))))
          chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ
      (fun x ↦ torusBlockIndex (L ^ (k₀ + 1)) (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))
          (siteCast rfl x))
      ((L ^ (k₀ + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (k₀ + 1)) μ (linkPhaseC qc C₀)
      (chamberSitePhase L (k₀ + 1) qc C₀)).det
    let dA : ℂ := (coarseOperatorC (n := 2)
      (ZMod.torusCast (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))))
          chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ
      (fun x ↦ torusBlockIndex (L ^ (k₀ + 1)) (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))
          (siteCast rfl x))
      ((L ^ (k₀ + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (k₀ + 1)) μ
      (linkPhaseC qc (chamberSeamField (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ +
          1)))) αc))
      (chamberSitePhase L (k₀ + 1) qc
        (chamberSeamField (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))))
            αc))).det
    let 𝒜 := chamberPhotonField L (k₀ + 1) (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))) rfl Aθ
    let W : LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ +
        1)))))
        (Fin 3) → ℂ :=
      𝒜 - fun l ↦ ((θ l.dir / (q (k₀ + 1) * ((L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K
          (k₀ + 1))) : ℕ) :
        ℝ)) : ℝ) : ℂ)
    ∀ {Cr cfl εB ϑ 𝔦 : ℝ}
      {Pc : Finset (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))))}
      {wt : ((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))) × (Fin 2 ⊕ Fin 2)) ×ₗ
          Fin 2 →
        ℝ} [Fact (∀ g, 0 < wt g)],
    Aθ ∈ chamberPhotonDomain L (k₀ + 1) (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))) (L ^ (k₀ +
        1)) rfl
      (L ^ m) (q (k₀ + 1)) ε α →
    (∀ t ∈ Metric.ball (0 : ℂ) tx, ∀ j, ∑ i, ‖evalMatrix (meanFieldC (n := 2)
      (ZMod.torusCast (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))))
          chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ
      (fun x ↦ torusBlockIndex (L ^ (k₀ + 1)) (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))
          (siteCast rfl x))
      ((L ^ (k₀ + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (k₀ + 1)) μ
      (linkPhaseC qc (𝒜 + (fun l ↦ t * (ĉ c l : ℂ)) +
        chamberSeamField (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))) αc))
      (chamberSitePhase L (k₀ + 1) qc (𝒜 + (fun l ↦ t * (ĉ c l : ℂ)) +
        chamberSeamField (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))) αc)))
      (chamberPairQuotient L (k₀ + 1) sc qc α (𝒜 + (fun l ↦ t * (ĉ c l : ℂ)) +
        chamberSeamField (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))) αc)) i j‖
            ≤ Cr) →
    (∀ t ∈ Metric.ball (0 : ℂ) tx, ∀ j, ∑ i, ‖evalMatrix (barMeanFieldC (n := 2)
      (ZMod.torusCast (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))))
          chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ
      (fun x ↦ torusBlockIndex (L ^ (k₀ + 1)) (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))
          (siteCast rfl x))
      ((L ^ (k₀ + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (k₀ + 1)) μ
      (linkPhaseC qc (𝒜 + (fun l ↦ t * (ĉ c l : ℂ)) +
        chamberSeamField (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))) αc))
      (chamberSitePhase L (k₀ + 1) qc (𝒜 + (fun l ↦ t * (ĉ c l : ℂ)) +
        chamberSeamField (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))) αc)))
      (chamberPairQuotient L (k₀ + 1) sc qc α (-(𝒜 + (fun l ↦ t * (ĉ c l : ℂ)) +
        chamberSeamField (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))) αc))) i
            j‖ ≤ Cr) →
    0 ≤ εB → 0 ≤ ϑ → ϑ * hop ≤ 8 → 𝔦 ≤ 1 / 4 →
    (∀ x, bondChargeC (ZMod.torusCast (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ +
        1)))))
        (fun l ↦ Complex.I * qc * W (LatticeLink.equivCubicalCell.symm l)) x (Fin.last 3) ≠ 0 →
      torusBlockIndex (L ^ (k₀ + 1)) (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))) (siteCast rfl
          x.1) ∈ Pc ∧
        torusBlockIndex (L ^ (k₀ + 1)) (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))
          (siteCast rfl (chamberNeighbor
            (ZMod.torusCast (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))))) x
            (Fin.last 3)).1) ∈ Pc) →
    (∀ x, ‖bondChargeC (ZMod.torusCast (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ +
        1)))))
        (fun l ↦ Complex.I * qc * W (LatticeLink.equivCubicalCell.symm l)) x (Fin.last 3)‖ ≤
      ((L ^ (k₀ + 1) : ℕ) : ℝ)⁻¹ * εB) →
    (∀ x, ‖Complex.I * qc * nestedPhaseMap
        (ZMod.torusCast (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))))) L (k₀ +
            1) ZMod.torusLift
        (fun b ↦ W (LatticeLink.equivCubicalCell.symm b)) (x, 1)‖ ≤
      3 / 2 * εB * (if torusBlockIndex (L ^ (k₀ + 1)) (L * (L ^ m * chamberFlowSide L m T K (k₀ +
          1)))
        (siteCast rfl x) ∈ Pc then 1 else 0)) →
    (∀ t ∈ Metric.ball (0 : ℂ) tx, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x,
      bondChargeC (ZMod.torusCast (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))))
          (fun l ↦ Complex.I * qc * W (LatticeLink.equivCubicalCell.symm l)) x (Fin.last 3) ≠ 0 →
        ‖bondPhaseC (ZMod.torusCast (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ +
            1)))))
          (fun l ↦ linkPhaseC qc ((fun l ↦ t * (ĉ c l : ℂ)) + C₀) l *
            Complex.exp (s * (Complex.I * qc * W (LatticeLink.equivCubicalCell.symm l)))) x
          (Fin.last 3)‖ ≤ ϑ) →
    (∀ t ∈ Metric.ball (0 : ℂ) tx, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x,
      ‖((chamberSitePhase L (k₀ + 1) qc ((fun l ↦ t * (ĉ c l : ℂ)) + C₀) * fun y ↦
          Units.mk0 (Complex.exp (s * (Complex.I * qc * nestedPhaseMap
            (ZMod.torusCast (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))))) L (k₀
                + 1) ZMod.torusLift
            (fun b ↦ W (LatticeLink.equivCubicalCell.symm b)) (y, 1))))
            (Complex.exp_ne_zero _)) x : ℂ)‖ ≤ Real.exp (3 * 𝔦 / 2)) →
    (∀ t ∈ Metric.ball (0 : ℂ) tx, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x,
      ‖((((chamberSitePhase L (k₀ + 1) qc ((fun l ↦ t * (ĉ c l : ℂ)) + C₀) * fun y ↦
          Units.mk0 (Complex.exp (s * (Complex.I * qc * nestedPhaseMap
            (ZMod.torusCast (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))))) L (k₀
                + 1) ZMod.torusLift
            (fun b ↦ W (LatticeLink.equivCubicalCell.symm b)) (y, 1))))
            (Complex.exp_ne_zero _)) x)⁻¹ : ℂˣ) : ℂ)‖ ≤ Real.exp (3 * 𝔦 / 2)) →
    146 * εB * 𝒮 ≤ 1 / 2 → 1 ≤ Cr → 226 * 𝒮 ^ 2 ≤ Cr ^ 2 → 0 ≤ cfl →
    4 * Cr * ((L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)) : ℕ) : ℝ) ^ 3 * g₁ ≤
      q (k₀ + 1) ^ (-(1 / 4) + ε) →
    4 * (2 * Cr + Polymer.count₀ + 5 * cfl + 6) *
        ((L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)) : ℕ) : ℝ) ^ 3 ≤
      q (k₀ + 1) ^ (-ε) →
    εB ≤ q (k₀ + 1) ^ (1 - ε) / 2 →
    (∀ g, wt g = Cr⁻¹ * q (k₀ + 1) ^ (-(1 / 4) + ε)) →
    (∀ t, ExteriorAlgebra.WeightedEven.val _ 1 (V t) = chamberStepInteraction ρ μ L (k₀ + 1)
      (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))) sc rfl cube qc α αc mc
      (connectedPolymers (L * chamberFlowSide L m T K (k₀ + 1))) 𝓔
      (chamberPhotonField L (k₀ + 1) (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))) rfl Aθ)
      (fun l ↦ t * (ĉ c l : ℂ))) →
    AnalyticOnNhd ℂ V (Metric.ball 0 tx) →
    (∀ t ∈ Metric.ball (0 : ℂ) tx, (blockedOperatorC (n := 2)
      (ZMod.torusCast (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))))
          chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ
      (fun x ↦ torusBlockIndex (L ^ (k₀ + 1)) (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))
          (siteCast rfl x))
      ((L ^ (k₀ + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (k₀ + 1)) μ
      (linkPhaseC qc (chamberPhotonField L (k₀ + 1) (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))
          rfl Aθ +
        (fun l ↦ t * (ĉ c l : ℂ)) +
        chamberSeamField (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))) αc))
      (chamberSitePhase L (k₀ + 1) qc
        (chamberPhotonField L (k₀ + 1) (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))) rfl Aθ +
          (fun l ↦ t * (ĉ c l : ℂ)) +
          chamberSeamField (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))))
              αc))).det ≠ 0) →
    q (k₀ + 1) ^ (1 / 4 - 9 * ε) ≤ 1 / 8 →
    52 * (16 * g₁ * (1328 * 𝒮 ^ 2) * pβ * q (k₀ + 1) ^ (2 * ε)) *
        Real.exp (-(cs * ((L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)) : ℕ) : ℝ))) ≤
      q (k₀ + 1) ^ (1 / 4 - 9 * ε) →
    (∀ t ∈ Metric.ball (0 : ℂ) tx, ∃ r₁ : ℂ,
      y t = Complex.exp (-(εv * ((L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)) : ℕ) : ℂ) ^ 3) +
        𝔓 (ĉ c) t) * (d t / dA) * (1 + r₁) ∧ ‖r₁‖ ≤ 1 / 2 * q (k₀ + 1) ^ (1 / 4 - 9 * ε)) ∧
    (∀ t ∈ Metric.ball (0 : ℂ) tx, Complex.exp (gD C₀ t) = d t / d₀) ∧
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (Metric.ball 0 tx) ∧ G 0 = 0 ∧
      Set.EqOn (Complex.exp ∘ G) (fun t ↦ y t / y 0) (Metric.ball 0 tx) ∧
      (∀ G' : ℂ → ℂ, ContinuousOn G' (Metric.ball 0 tx) →
        Set.EqOn (Complex.exp ∘ G') (fun t ↦ y t / y 0) (Metric.ball 0 tx) → G' 0 = 0 →
          Set.EqOn G' G (Metric.ball 0 tx)) ∧
      AnalyticOnNhd ℂ (fun t ↦ G t - ℓ₀ (ĉ c) t) (Metric.ball (0 : ℂ) tx) ∧ G 0 - ℓ₀ (ĉ c) 0 = 0 ∧
      (∀ t ∈ Metric.ball (0 : ℂ) tx, ‖G t - ℓ₀ (ĉ c) t‖ ≤ 3 * q (k₀ + 1) ^ (1 / 4 - 9 * ε)) ∧
      (∀ t ∈ Metric.ball (0 : ℂ) tx,
        ‖G t - ℓ₀ (ĉ c) t‖ ≤ 3 * q (k₀ + 1) ^ (1 / 4 - 9 * ε) / tx * ‖t‖) ∧
      ∀ G' : ℂ → ℂ, ContinuousOn G' (Metric.ball 0 tx) →
        Set.EqOn (Complex.exp ∘ G') (fun t ↦ y t / y 0) (Metric.ball 0 tx) → G' 0 = 0 →
        ∀ u : ℂ, ‖u‖ ≤ q (k₀ + 1) ^ (3 * ε) / (1 + √h * Cβ) →
          ‖G' u - ℓ₀ (ĉ c) u‖ ≤ 3 / 8 * ‖u‖ / (q (k₀ + 1) ^ (3 * ε) / (1 + √h * Cβ)) := by
  obtain ⟨𝒮, h𝒮, a, ha, H⟩ :=
    exists_oneCellFreeLog_and_oneCellError_of_activityBound_flowStop
      hρ hρ1 L hL hL8 hα1 hε hε200 hεα hαh0 hαh1
  refine ⟨𝒮, h𝒮, a, ha, fun κ hκ ↦ ?_⟩
  obtain ⟨ē₀, hē₀, H⟩ := H κ hκ
  refine ⟨ē₀, hē₀, fun CF CPph γw hγw hCF κd hκd1 hκd2 ↦ ?_⟩
  filter_upwards [H CF CPph γw hγw hCF κd hκd1 hκd2,
    exists_chargeCeiling_flowStop_activityNorm_le_printedUnits hρ hρ1 L hL hL8
      hL2400 hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hε200 hεα] with m Ht Hm
  intro p0
  obtain ⟨ē₁, hē₁, H₁⟩ := Hm p0
  obtain ⟨ē₂, hē₂, H₂⟩ := Ht p0
  refine ⟨min ē₁ ē₂, lt_min hē₁ hē₂, fun rf T K vK mbar cf hcharge hvK hr2 hscale h31 hT hK hcf
    hp0 hmbar hstop k₀ hks hlev hK2 hrs hm1 q hq αχ hαχ Cd hCd β z η r B hη hη1 hr hB hβ hβz
    hB₁ hB₂ hsep p v hp hpv h e Cβ D hh he hqk1 hes hash hCβ hD ĉ hĉ μm hμm0 hμm hcond hμ48 ↦ ?_⟩
  obtain ⟨-, hE, -, -, -, -⟩ := H₁ rf T K vK mbar cf hcharge hvK hr2 hscale h31 hT hK hcf hp0
    hmbar (hstop.trans (min_le_left _ _)) k₀ hks (hq (k₀ + 1))
  have hq0 : 0 ≤ q (k₀ + 1) := by
    rw [hq]
    exact (Real.exp_pos _).le
  have H' := H₂ rf T K vK mbar cf hcharge hvK hr2 hscale h31 hT hK hcf hp0 hmbar
    (hstop.trans (min_le_right _ _)) k₀ hks hlev hK2 hrs hm1 q hq αχ hαχ Cd hCd β z η r B hη hη1
    hr hB hβ hβz hB₁ hB₂ hsep p v hp hpv h e Cβ D hh he hqk1 hes hash hCβ hD ĉ hĉ μm hμm0 hμm
    hcond hμ48
  intro N₀ mj ej μ qc αc 𝔓X 𝔓 ℓ₀ tx g₁ pβ Cfr Bwr B₁
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c9a, c9b, c10⟩ := H'
  refine ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c9a, c9b, ?_⟩
  intro hop hop' cs hhop0 hhop0' hhop hhop' hcs hcs8 hcsμ hcsε hexpcs h146 hτ c gD θ εv A V sc
    cube mc 𝓔 h𝓔
  exact c10 hhop0 hhop0' hhop hhop' hcs hcs8 hcsμ hcsε hexpcs h146 hτ c θ εv A V
    (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0
      (tunedFlowMass (stopLevel L m rf T K vK) L
        (fun i ↦ Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε))
        (fun i ↦ Real.exp (-depthLogCharge L vK (K - i)) ^ (1 / 4 - 7 * ε))
        (chamberFlowMass L m T K vK ε α κd) (chamberFlowStep ρ L m T K vK ε α κd bE mbar p0))
      (k₀ + 1)) 0 hE (norm_zero.trans_le (Real.rpow_nonneg hq0 _))

end AbelianGauge

/--
info: 'AbelianGauge.exists_oneCellFreeLog_and_oneCellError_of_activityBound_flowStop' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_oneCellFreeLog_and_oneCellError_of_activityBound_flowStop

/--
info: 'AbelianGauge.exists_oneCellFreeLog_and_oneCellError_of_seam_flowStop' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_oneCellFreeLog_and_oneCellError_of_seam_flowStop
