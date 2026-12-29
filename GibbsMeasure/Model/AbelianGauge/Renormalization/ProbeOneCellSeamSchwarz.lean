/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellSeamCovariance
public import GibbsMeasure.Mathlib.Analysis.Complex.Schwarz

/-!
# The Schwarz steps of the one-cell logarithms

QED3.tex 31a47c5 prop:interacting-one-cell (l.18184–18216) with the two Schwarz steps of the proof
of prop:interacting-complement (l.19190–19195: evenness and the double zero of `ℓ₀` give
`|ℓ₀(t)| ≤ B₀ |t|² / t_x²`, and the zero of `w_c` gives `|w_c(t)| ≤ (3/8) |t| / t_x`), at the
mark radii `t_x = e_*^{3ε} / (1 + √h C_β)` and `t_x^+ = e_*^{3ε} / (√h C_β)`
(eq:interacting-mark-radii l.17919–17923).

* `AbelianGauge.exists_oneCellFreeLog_and_oneCellError_of_seam_schwarz`: the one-cell statement
  at the print's `g_1` with three more clauses: `ℓ₀(0) = 0` (l.18344–18345), the order-two
  Schwarz step for `ℓ₀` on `|t| ≤ t_x`, and the order-one Schwarz step for `w_c = 𝒢 - ℓ₀` on
  `|t| < t_x^+`, with its form `(3/8) |t| / t_x` on `|t| ≤ t_x` for every continuous logarithm
  of the terminal ratio vanishing at `0` (REDUCTION on the remaining premises).

## References

* QED3.tex 31a47c5: l.17919–17923, l.17963–17964, l.18080–18083, l.18184–18216,
  l.18339–18345, l.19190–19195.
-/

@[expose] public section

noncomputable section

open Finset Matrix ChamberDirac AffineSignedPerm LatticeGauge LatticeGauge.Abelian CubicalCell
open AbelianGauge.Extraction
open scoped NNReal ContDiff Matrix.Norms.L2Operator

namespace AbelianGauge

open SimpleGraph EuclideanSpace Polymer CubicalCochain

/-- **prop:interacting-one-cell with the Schwarz steps of the proof of prop:interacting-complement:
a REDUCTION** (QED3.tex 31a47c5 l.18184–18216; l.19190–19195; l.18344–18345). WEAKER than the
print, said first: everything said first in
`exists_oneCellFreeLog_and_oneCellError_of_seam_smallComplexMass`, whose premises this statement
keeps (the activity and mass bounds, the domain, the field rows, the bounds of `W` and of the
phases along the curve, the factor and stop conditions, and (iii)) and whose constants it keeps
in the same order (`𝒮`, `M₀`, `a` after `(ρ, L, ε, α_h)`, `ē₀` after `κ`, all four before every
datum). ADDED clauses: `ℓ₀(0) = 0` for every real bond field (the series vanishes at `X = 0`
and `𝔓_*(X, 0) = 0`, l.17963–17964, `accumulatedDeterminant_flow_apply_zero`); the order-two
step `|ℓ₀(t)| ≤ B₀ |t|² / t_x²` on `|t| ≤ t_x`, at `B₀ = C_fr e_*^{4ε} + B_wr + B_1` of
eq:interacting-free-log-bound (l.18207), from evenness and that zero
(`Complex.norm_le_mul_div_sq_of_mapsTo_ball_of_even`; the print's `B₀ ≤ 1/4` of l.18191 is not
used by this step and is not asked); in the block of the one-cell error, the order-one step
`|w_c(t)| ≤ 3 e_*^{1/4-9ε} |t| / t_x^+` on `|t| < t_x^+`
(`Complex.dist_le_div_mul_dist_of_mapsTo_ball`) and, for every continuous logarithm `𝒢'` of
the terminal ratio `y(t)/y(0)` on `|t| < t_x^+` with `𝒢'(0) = 0` (each equal to `𝒢` there),
`|𝒢'(t) - ℓ₀(t)| ≤ (3/8) |t| / t_x` on `|t| ≤ t_x`, from `e_*^{1/4-9ε} ≤ 1/8` (l.18080–18083)
and `t_x < t_x^+`. -/
theorem exists_oneCellFreeLog_and_oneCellError_of_seam_schwarz {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) {ε : ℝ} (hε : 0 < ε)
    (hε2 : ε ≤ 1 / 2) {αh : ℝ} (hαh0 : 0 < αh) (hαh1 : αh < 1) :
    ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ M₀ : ℝ, ∃ a : ℝ, 0 ≤ a ∧ ∀ κ : ℝ, κ ≤ L * (κ - decay₀ - 1) →
      ∃ ē₀ : ℝ, 0 < ē₀ ∧
      ∀ CF CPph γw : ℝ, 0 ≤ γw → 32 * a * Real.exp (27 * (κ + 2)) ≤ CF →
      ∀ m T K k : ℕ, L ∣ L ^ m → Odd (L ^ m / L) → 4 * L < L ^ m →
      fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a (κ + 2) ≤ ((L ^ m : ℕ) : ℝ) →
      M₀ ≤ ((L ^ m : ℕ) : ℝ) → 1 ≤ k →
      ∀ hlev : (∀ j, j < k → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1))),
      2 ≤ chamberFlowSide L m T K k →
      31 * (L : ℝ) + 16 < ((L * chamberFlowSide L m T K k : ℕ) : ℝ) →
      ∀ mbar : ℝ, 0 < mbar → (∀ j ≤ k, (L : ℝ) ^ j * depthMass L mbar K ≤ 1) →
      ∀ (q : ℕ → ℝ) (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ),
        (∀ j, j < k → 0 < q j ∧ q j ≤ ē₀) →
        (∀ j, j < k → q (j + 1) = (L : ℝ) ^ (1 / 2 : ℝ) * q j) →
        (∀ j, j < k → αχ (j + 1) = (L : ℝ) ^ (-(1 / 2) : ℝ) • αχ j) →
        (∀ j, j < k → ∀ I, Complex.exp (Complex.I * q j * αχ j I) ^ 2 = 1) →
        (∀ ν, Complex.exp (Complex.I * q 0 * αχ 0 (Set.powersetCard.ofSingleton ν)) = -1) →
        αχ k = (fun _ ↦ Real.pi / q k) →
      ∀ Cd : ℝ, Cd = determinantCalibConst CF CPph γw ((L ^ m : ℕ) : ℝ) →
      ∀ (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (z : ProbeSpace) (η r B : ℝ), 0 < η → η ≤ 1 →
      0 ≤ r → 0 < B → (∀ μ ν, ContDiff ℝ ∞ (β μ ν)) → (∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) →
      (∀ i μ ν y, |partialDeriv i (β μ ν) y| ≤ B) →
      (∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (β μ ν)) y| ≤ B) →
      2 * (r + 3 * η / 2 + η) <
        ((L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) : ℕ) : ℝ) * η →
      ∀ (p : ℕ) (v : ProbeSpace),
      L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) = L * p →
      (∀ y : ProbeSpace, ‖y - (z + v)‖ ≤ r + 2 →
        ∀ μ, (p : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((p : ℝ) * (η / 2)) / 8) →
      ∀ h e Cβ D : ℝ, 0 < h → 0 < e → q k ≤ 1 → q k = e * √(η * ((L ^ k : ℕ) : ℝ)) →
      (η * ((L ^ k : ℕ) : ℝ) = h / L ∨ η * ((L ^ k : ℕ) : ℝ) = h / L ^ 2) →
      Cβ = 2 * √h * (1 + h + 3 * h ^ 2) * B → 2 * r + 4 ≤ D →
      ∀ ĉ : (Fin 3 → ℕ) → LatticeLink
        (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) → ℝ,
      (∀ c l, ĉ c l = e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ *
        periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
          (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell l)) →
      ∀ μm : ℝ, 0 < μm → μm ≤ (L : ℝ) ^ k * depthMass L mbar K →
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * q k ^ (2 * ε) ≤ 1 / 2 →
      48 * q k ^ (2 * ε) ≤ μm →
    let N₀ : (Fin 3 → ℕ) → ℂ → ℂ := fun c t ↦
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
    let mj : ℕ → ℝ := fun _ ↦ depthMass L mbar K
    let ej : ℕ → ℝ := q
    let μ : ℝ := (L : ℝ) ^ k * depthMass L mbar K
    let qc : ℝ := q k
    let αc : Set.powersetCard (Fin 3) 1 → ℝ := αχ k
    let 𝔓X : Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K k)) →
        (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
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
          k X ζ
    let 𝔓 : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
        (Fin 3) → ℝ) → ℂ → ℂ := fun ĉ₀ t ↦
      ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K k), 𝔓X X (fun l ↦ t * (ĉ₀ l : ℂ))
    let ℓ₀ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
        (Fin 3) → ℝ) → ℂ → ℂ := fun ĉ₀ t ↦
      𝔓 ĉ₀ t +
      ∑' i : ℕ, (-1) ^ (i + 1) *
        (((coarseOperatorC (n := 2)
            (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
            chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
              (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
            (linkPhaseC qc (chamberSeamField
                (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))
            (chamberSitePhase L k qc (chamberSeamField
                (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc)))⁻¹ *
          ((coarseOperatorC (n := 2)
              (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
              chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
                (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
              (linkPhaseC qc ((fun l ↦ t * (ĉ₀ l : ℂ)) +
                  chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))
              (chamberSitePhase L k qc ((fun l ↦ t * (ĉ₀ l : ℂ)) +
                  chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))) -
            (coarseOperatorC (n := 2)
              (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
              chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
                (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
              (linkPhaseC qc (chamberSeamField
                  (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))
              (chamberSitePhase L k qc (chamberSeamField
                  (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))))) ^ i).trace / i
    let tx : ℝ := q k ^ (3 * ε) / (√h * Cβ)
    let g₁ : ℝ := (1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm
    let pβ : ℝ := (D / (η * ((L ^ k : ℕ) : ℝ)) + 2 * ((L ^ m : ℕ) : ℝ) + 4) ^ 3
    let Cfr : ℝ := 2592 * Cd * count₀ * Cβ ^ 2 *
      (((L ^ m : ℕ) : ℝ) ^ 2 * D ^ 3 * ((L : ℝ) ^ 4 / h ^ 2) + 8 * ((L ^ m : ℕ) : ℝ) ^ 5 * h)
    let Bwr : ℝ := 16 * Real.exp 6 * Cd * ((L ^ m : ℕ) : ℝ) ^ 3 * count₀ * pβ *
      Real.exp (-((L * chamberFlowSide L m T K k : ℕ) : ℝ))
    let B₁ : ℝ := 16 * g₁ * (1328 * 𝒮 ^ 2) * pβ * q k ^ (2 * ε)
    (∀ c : Fin 3 → ℕ, AnalyticOnNhd ℂ (ℓ₀ (ĉ c)) (Metric.ball (0 : ℂ) tx)) ∧
      (∀ c : Fin 3 → ℕ, ∀ t ∈ Metric.ball (0 : ℂ) tx, N₀ c t = Complex.exp (ℓ₀ (ĉ c) t)) ∧
      (∀ c c' : Fin 3 → ℕ, ∀ t ∈ Metric.ball (0 : ℂ) tx, ℓ₀ (ĉ c) t = ℓ₀ (ĉ c') t) ∧
      (∀ (w : Fin 3 → ℤ) (ĉ' : (Fin 3 → ℕ) → LatticeLink
          (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) → ℝ),
        (∀ c l, ĉ' c l = e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ *
          periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
            (referenceCellForm p η (v + latticePoint η w) β c) (LatticeLink.equivCubicalCell l)) →
        ∀ c c' : Fin 3 → ℕ, ∀ t ∈ Metric.ball (0 : ℂ) tx, ℓ₀ (ĉ' c') t = ℓ₀ (ĉ c) t) ∧
      (∀ (c c' : Fin 3 → ℕ) (t : ℂ),
        ℓ₀ (ĉ (fun i ↦ 2 * c i)) t = ℓ₀ (ĉ (fun i ↦ 2 * c' i)) t) ∧
      (∀ (c : Fin 3 → ℕ) (t : ℂ), ℓ₀ (ĉ c) (-t) = ℓ₀ (ĉ c) t) ∧
      (∀ (c : Fin 3 → ℕ) (t : ℝ), starRingEnd ℂ (ℓ₀ (ĉ c) t) = ℓ₀ (ĉ c) t) ∧
      (∀ (c : Fin 3 → ℕ) (t : ℂ), ‖t‖ * (√h * Cβ) < q k ^ (3 * ε) →
        ‖𝔓 (ĉ c) t‖ ≤ Cfr * q k ^ (-2 * ε) * ‖t‖ ^ 2 + Bwr) ∧
      (∀ (c : Fin 3 → ℕ) (t : ℂ), ‖t‖ ≤ q k ^ (3 * ε) / (1 + √h * Cβ) →
        ‖ℓ₀ (ĉ c) t‖ ≤ Cfr * q k ^ (4 * ε) + Bwr + B₁) ∧
      (∀ ĉ₀ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
          (Fin 3) → ℝ, ℓ₀ ĉ₀ 0 = 0) ∧
      (∀ (c : Fin 3 → ℕ) (u : ℂ), ‖u‖ ≤ q k ^ (3 * ε) / (1 + √h * Cβ) →
        ‖ℓ₀ (ĉ c) u‖ ≤ (Cfr * q k ^ (4 * ε) + Bwr + B₁) * ‖u‖ ^ 2 /
          (q k ^ (3 * ε) / (1 + √h * Cβ)) ^ 2) ∧
      ∀ {hop hop' cs : ℝ}, 0 ≤ hop → 0 ≤ hop' →
      (∀ (r : SignedPerm (Fin 3)) (α : Fin 2 ⊕ Fin 2),
        ∑ α', ‖bondHopping chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ r (Fin.last 3) α α'‖ ≤ hop) →
      (∀ (r : SignedPerm (Fin 3)) (α : Fin 2 ⊕ Fin 2),
        ∑ α', ‖bondHopping (fun ν ↦ -(chamberGamma ν)ᵀ) ![6, 6 * √2, 6 * √2, 6] ρ r
          (Fin.last 3) α α'‖ ≤ hop') →
      0 < cs → cs ≤ 1 / 8 →
      cs * (2 * √(hop * hop') + 6) ≤ (L : ℝ) ^ k * depthMass L mbar K / 2 →
      cs + q k ^ (3 * ε) ≤ 1 / 4 → Real.exp (cs + q k ^ (3 * ε)) * hop ≤ 8 →
      146 * (cs + q k ^ (3 * ε)) * 𝒮 ≤ 1 / 2 →
      1 ≤ cs * ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ) →
      ∀ c : Fin 3 → ℕ,
    let gD : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
        (Fin 3) → ℂ) → ℂ → ℂ := fun C₀ t ↦
      ∑' i : ℕ, (-1) ^ (i + 1) *
        (((coarseOperatorC (n := 2)
            (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
            chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
              (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
            (linkPhaseC qc C₀)
            (chamberSitePhase L k qc C₀))⁻¹ *
          ((coarseOperatorC (n := 2)
              (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
              chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
                (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
              (linkPhaseC qc ((fun l ↦ t * (ĉ c l : ℂ)) + C₀))
              (chamberSitePhase L k qc ((fun l ↦ t * (ĉ c l : ℂ)) + C₀)))
            -
            (coarseOperatorC (n := 2)
              (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
              chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
                (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
              (linkPhaseC qc C₀)
              (chamberSitePhase L k qc C₀)))) ^ i).trace / i
    ∀ (θ : Fin 3 → ℝ) (sc : ℕ)
      [LinearOrder ((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) × (Fin 2 ⊕ Fin 2))]
      [LinearOrder (ActivityLeg (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) sc
        (Fin 2 ⊕ Fin 2))]
      (cube : ChamberSite (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) →
        Fin 3 → ZMod (L * chamberFlowSide L m T K k))
      (α : ℝ) (εv mc : ℂ)
      (𝓔 : Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K k)) →
        (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) →
          ℂ) × (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
            (Fin 3) → ℂ) →
          ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) sc
            (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
      (h𝓔 : ∀ X ζ, 𝓔 X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _))
      (A : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)
      (V : ℂ → ExteriorAlgebra.WeightedEven (Pi.basisFun ℂ
        (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ
          Fin 2)) 1),
    let Aθ : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ :=
      fun l ↦ A l + θ l.dir / (q k * ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ))
    let C₀ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
        (Fin 3) → ℂ :=
      (fun l : LatticeLink
          (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) ↦
        ((θ l.dir / (q k * ((L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) : ℕ) : ℝ)) :
          ℝ) : ℂ)) +
        chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))
          fun _ ↦ Real.pi / q k
    let y : ℂ → ℂ := fun t ↦
      chamberTerminalDensity ρ μ L k (L * (L ^ m * chamberFlowSide L m T K k)) sc rfl cube qc α
        αc εv mc (connectedPolymers (L * chamberFlowSide L m T K k)) 𝔓X 𝓔 h𝓔 Aθ
        (fun l ↦ t * (ĉ c l : ℂ))
    let d : ℂ → ℂ := fun t ↦ (coarseOperatorC (n := 2)
      (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ
      (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k)) (siteCast rfl x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
      (linkPhaseC qc ((fun l ↦ t * (ĉ c l : ℂ)) + C₀))
      (chamberSitePhase L k qc ((fun l ↦ t * (ĉ c l : ℂ)) + C₀))).det
    let d₀ : ℂ := (coarseOperatorC (n := 2)
      (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ
      (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k)) (siteCast rfl x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC qc C₀)
      (chamberSitePhase L k qc C₀)).det
    let dA : ℂ := (coarseOperatorC (n := 2)
      (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ
      (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k)) (siteCast rfl x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
      (linkPhaseC qc (chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))
      (chamberSitePhase L k qc
        (chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))).det
    let 𝒜 := chamberPhotonField L k (L * (L ^ m * chamberFlowSide L m T K k)) rfl Aθ
    let W : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
        (Fin 3) → ℂ :=
      𝒜 - fun l ↦ ((θ l.dir / (q k * ((L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) : ℕ) :
        ℝ)) : ℝ) : ℂ)
    ∀ {wa : ActivityLeg (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) sc (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℝ} {κa : ℝ} {dist : Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K k)) → ℝ}
      {dom : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
          (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) →
          ℂ))}
      {Cr cκ cfl εB ϑ 𝔦 : ℝ}
      {Pc : Finset (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k)))}
      {wt : ((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 →
        ℝ} [Fact (∀ g, 0 < wt g)],
    activityNorm wa κa dist dom 𝓔 ≤ ENNReal.ofReal (q k ^ (1 / 4 - 7 * ε)) →
    (∀ t ∈ Metric.ball (0 : ℂ) tx, (𝒜, fun l ↦ t * (ĉ c l : ℂ)) ∈ dom) →
    ‖mc‖ ≤ q k ^ (3 / 4 - 8 * ε) →
    (∀ t ∈ Metric.ball (0 : ℂ) tx, ∀ j, ∑ i, ‖evalMatrix (meanFieldC (n := 2)
      (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ
      (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k)) (siteCast rfl x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
      (linkPhaseC qc (𝒜 + (fun l ↦ t * (ĉ c l : ℂ)) +
        chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))
      (chamberSitePhase L k qc (𝒜 + (fun l ↦ t * (ĉ c l : ℂ)) +
        chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc)))
      (chamberPairQuotient L k sc qc α (𝒜 + (fun l ↦ t * (ĉ c l : ℂ)) +
        chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc)) i j‖ ≤ Cr) →
    (∀ t ∈ Metric.ball (0 : ℂ) tx, ∀ j, ∑ i, ‖evalMatrix (barMeanFieldC (n := 2)
      (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ
      (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k)) (siteCast rfl x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
      (linkPhaseC qc (𝒜 + (fun l ↦ t * (ĉ c l : ℂ)) +
        chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))
      (chamberSitePhase L k qc (𝒜 + (fun l ↦ t * (ĉ c l : ℂ)) +
        chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc)))
      (chamberPairQuotient L k sc qc α (-(𝒜 + (fun l ↦ t * (ĉ c l : ℂ)) +
        chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))) i j‖ ≤ Cr) →
    0 ≤ εB → 0 ≤ ϑ → ϑ * hop ≤ 8 → 𝔦 ≤ 1 / 4 →
    (∀ x, bondChargeC (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
        (fun l ↦ Complex.I * qc * W (LatticeLink.equivCubicalCell.symm l)) x (Fin.last 3) ≠ 0 →
      torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k)) (siteCast rfl x.1) ∈ Pc ∧
        torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
          (siteCast rfl (chamberNeighbor
            (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) x
            (Fin.last 3)).1) ∈ Pc) →
    (∀ x, ‖bondChargeC (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
        (fun l ↦ Complex.I * qc * W (LatticeLink.equivCubicalCell.symm l)) x (Fin.last 3)‖ ≤
      ((L ^ k : ℕ) : ℝ)⁻¹ * εB) →
    (∀ x, ‖Complex.I * qc * nestedPhaseMap
        (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) L k ZMod.torusLift
        (fun b ↦ W (LatticeLink.equivCubicalCell.symm b)) (x, 1)‖ ≤
      3 / 2 * εB * (if torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
        (siteCast rfl x) ∈ Pc then 1 else 0)) →
    (∀ t ∈ Metric.ball (0 : ℂ) tx, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x,
      bondChargeC (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
          (fun l ↦ Complex.I * qc * W (LatticeLink.equivCubicalCell.symm l)) x (Fin.last 3) ≠ 0 →
        ‖bondPhaseC (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
          (fun l ↦ linkPhaseC qc ((fun l ↦ t * (ĉ c l : ℂ)) + C₀) l *
            Complex.exp (s * (Complex.I * qc * W (LatticeLink.equivCubicalCell.symm l)))) x
          (Fin.last 3)‖ ≤ ϑ) →
    (∀ t ∈ Metric.ball (0 : ℂ) tx, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x,
      ‖((chamberSitePhase L k qc ((fun l ↦ t * (ĉ c l : ℂ)) + C₀) * fun y ↦
          Units.mk0 (Complex.exp (s * (Complex.I * qc * nestedPhaseMap
            (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) L k ZMod.torusLift
            (fun b ↦ W (LatticeLink.equivCubicalCell.symm b)) (y, 1))))
            (Complex.exp_ne_zero _)) x : ℂ)‖ ≤ Real.exp (3 * 𝔦 / 2)) →
    (∀ t ∈ Metric.ball (0 : ℂ) tx, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x,
      ‖((((chamberSitePhase L k qc ((fun l ↦ t * (ĉ c l : ℂ)) + C₀) * fun y ↦
          Units.mk0 (Complex.exp (s * (Complex.I * qc * nestedPhaseMap
            (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) L k ZMod.torusLift
            (fun b ↦ W (LatticeLink.equivCubicalCell.symm b)) (y, 1))))
            (Complex.exp_ne_zero _)) x)⁻¹ : ℂˣ) : ℂ)‖ ≤ Real.exp (3 * 𝔦 / 2)) →
    146 * εB * 𝒮 ≤ 1 / 2 → 1 ≤ Cr → 226 * 𝒮 ^ 2 ≤ Cr ^ 2 → 0 ≤ cfl →
    4 * Cr * ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ) ^ 3 * g₁ ≤
      q k ^ (-(1 / 4) + ε) →
    4 * (2 * Cr + cκ + 5 * cfl + 6) * ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ) ^ 3 ≤
      q k ^ (-ε) →
    εB ≤ q k ^ (1 - ε) / 2 → (∀ g, q k ^ (-(1 / 4) + ε) ≤ wa g) → 0 ≤ cκ →
    (∀ y, ∑ Z ∈ connectedPolymers (L * chamberFlowSide L m T K k) with y ∈ Z,
      Real.exp (-κa * dist Z) ≤ cκ) →
    (∀ g, wt g = Cr⁻¹ * q k ^ (-(1 / 4) + ε)) →
    (∀ t, ExteriorAlgebra.WeightedEven.val _ 1 (V t) = chamberStepInteraction ρ μ L k
      (L * (L ^ m * chamberFlowSide L m T K k)) sc rfl cube qc α αc mc
      (connectedPolymers (L * chamberFlowSide L m T K k)) 𝓔
      (chamberPhotonField L k (L * (L ^ m * chamberFlowSide L m T K k)) rfl Aθ)
      (fun l ↦ t * (ĉ c l : ℂ))) →
    AnalyticOnNhd ℂ V (Metric.ball 0 tx) →
    (∀ t ∈ Metric.ball (0 : ℂ) tx, (blockedOperatorC (n := 2)
      (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ
      (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k)) (siteCast rfl x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
      (linkPhaseC qc (chamberPhotonField L k (L * (L ^ m * chamberFlowSide L m T K k)) rfl Aθ +
        (fun l ↦ t * (ĉ c l : ℂ)) +
        chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))
      (chamberSitePhase L k qc
        (chamberPhotonField L k (L * (L ^ m * chamberFlowSide L m T K k)) rfl Aθ +
          (fun l ↦ t * (ĉ c l : ℂ)) +
          chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))).det ≠ 0) →
    q k ^ (1 / 4 - 9 * ε) ≤ 1 / 8 →
    52 * (16 * g₁ * (1328 * 𝒮 ^ 2) * pβ * q k ^ (2 * ε)) *
        Real.exp (-(cs * ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ))) ≤
      q k ^ (1 / 4 - 9 * ε) →
    (∀ t ∈ Metric.ball (0 : ℂ) tx, ∃ r₁ : ℂ,
      y t = Complex.exp (-(εv * ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℂ) ^ 3) +
        𝔓 (ĉ c) t) * (d t / dA) * (1 + r₁) ∧ ‖r₁‖ ≤ 1 / 2 * q k ^ (1 / 4 - 9 * ε)) ∧
    (∀ t ∈ Metric.ball (0 : ℂ) tx, Complex.exp (gD C₀ t) = d t / d₀) ∧
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (Metric.ball 0 tx) ∧ G 0 = 0 ∧
      Set.EqOn (Complex.exp ∘ G) (fun t ↦ y t / y 0) (Metric.ball 0 tx) ∧
      (∀ G' : ℂ → ℂ, ContinuousOn G' (Metric.ball 0 tx) →
        Set.EqOn (Complex.exp ∘ G') (fun t ↦ y t / y 0) (Metric.ball 0 tx) → G' 0 = 0 →
          Set.EqOn G' G (Metric.ball 0 tx)) ∧
      AnalyticOnNhd ℂ (fun t ↦ G t - ℓ₀ (ĉ c) t) (Metric.ball (0 : ℂ) tx) ∧ G 0 - ℓ₀ (ĉ c) 0 = 0 ∧
      (∀ t ∈ Metric.ball (0 : ℂ) tx, ‖G t - ℓ₀ (ĉ c) t‖ ≤ 3 * q k ^ (1 / 4 - 9 * ε)) ∧
      (∀ t ∈ Metric.ball (0 : ℂ) tx,
        ‖G t - ℓ₀ (ĉ c) t‖ ≤ 3 * q k ^ (1 / 4 - 9 * ε) / tx * ‖t‖) ∧
      ∀ G' : ℂ → ℂ, ContinuousOn G' (Metric.ball 0 tx) →
        Set.EqOn (Complex.exp ∘ G') (fun t ↦ y t / y 0) (Metric.ball 0 tx) → G' 0 = 0 →
        ∀ u : ℂ, ‖u‖ ≤ q k ^ (3 * ε) / (1 + √h * Cβ) →
          ‖G' u - ℓ₀ (ĉ c) u‖ ≤ 3 / 8 * ‖u‖ / (q k ^ (3 * ε) / (1 + √h * Cβ)) := by
  obtain ⟨𝒮, h𝒮, M₀, a, ha, H⟩ :=
    exists_oneCellFreeLog_and_oneCellError_of_seam_smallComplexMass hρ hρ1 L hL hL5 hε hε2 hαh0
      hαh1
  refine ⟨𝒮, h𝒮, M₀, a, ha, fun κ hκ ↦ ?_⟩
  obtain ⟨ē₀, hē₀, H⟩ := H κ hκ
  refine ⟨ē₀, hē₀, fun CF CPph γw hγw hCF m T K k hLM hodd h4 hthr hM₀ hk hlev hK2 hrs mbar
    hmbar hm1 q αχ hq0 hq hα hχ hanti hαk Cd hCd β z η r B hη hη1 hr hB hβ hβz hB₁ hB₂ hsep p v
    hp hpv h e Cβ D hh he hqk1 hes hash hCβ hD ĉ hĉ μm hμm0 hμm hcond hμ48 ↦ ?_⟩
  have H' := H CF CPph γw hγw hCF m T K k hLM hodd h4 hthr hM₀ hk hlev hK2 hrs mbar hmbar hm1 q
    αχ hq0 hq hα hχ hanti hαk Cd hCd β z η r B hη hη1 hr hB hβ hβz hB₁ hB₂ hsep p v hp hpv h e Cβ
    D hh he hqk1 hes hash hCβ hD ĉ hĉ μm hμm0 hμm hcond hμ48
  intro N₀ mj ej μ qc αc 𝔓X 𝔓 ℓ₀ tx g₁ pβ Cfr Bwr B₁
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := H'
  have hL0 : 0 < L := NeZero.pos L
  have hLk : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := Nat.cast_pos.2 (pow_pos hL0 k)
  have hqk0 : 0 < q k := by
    rw [hes]
    exact mul_pos he (Real.sqrt_pos.2 (mul_pos hη hLk))
  have hsh : 0 < √h := Real.sqrt_pos.2 hh
  have hCβ0 : 0 < Cβ := by
    rw [hCβ]
    exact mul_pos (mul_pos (mul_pos two_pos hsh)
      (add_pos_of_pos_of_nonneg (add_pos one_pos hh) (by positivity))) hB
  have hX : 0 < q k ^ (3 * ε) := Real.rpow_pos_of_pos hqk0 _
  have hsC : 0 < √h * Cβ := mul_pos hsh hCβ0
  have htxm0 : 0 < q k ^ (3 * ε) / (1 + √h * Cβ) := div_pos hX (by linarith)
  have htxlt : q k ^ (3 * ε) / (1 + √h * Cβ) < tx :=
    div_lt_div_of_pos_left hX hsC (by linarith)
  have c1' : ∀ c : Fin 3 → ℕ, AnalyticOnNhd ℂ (ℓ₀ (ĉ c)) (Metric.ball (0 : ℂ) tx) := c1
  have c6' : ∀ (c : Fin 3 → ℕ) (t : ℂ), ℓ₀ (ĉ c) (-t) = ℓ₀ (ĉ c) t := c6
  have c9' : ∀ (c : Fin 3 → ℕ) (t : ℂ), ‖t‖ ≤ q k ^ (3 * ε) / (1 + √h * Cβ) →
      ‖ℓ₀ (ĉ c) t‖ ≤ Cfr * q k ^ (4 * ε) + Bwr + B₁ := c9
  have hz0 : ∀ ĉ₀ : LatticeLink
      (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) → ℝ,
      ℓ₀ ĉ₀ 0 = 0 := by
    intro ĉ₀
    have h0 : (fun l ↦ (0 : ℂ) * (ĉ₀ l : ℂ)) = 0 := by
      funext l
      simp
    have h𝔓0 : 𝔓 ĉ₀ 0 = 0 := by
      simp only [𝔓]
      rw [h0]
      exact Finset.sum_eq_zero fun X _ ↦ accumulatedDeterminant_flow_apply_zero L m T K _ k X
    have hs : (fun l ↦ (0 : ℂ) * (ĉ₀ l : ℂ)) +
        chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc =
        chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc := by
      rw [h0, zero_add]
    simp only [ℓ₀]
    rw [h𝔓0, hs, sub_self, mul_zero, tsum_trace_log_zero, add_zero]
  have hsq : ∀ (c : Fin 3 → ℕ) (u : ℂ), ‖u‖ ≤ q k ^ (3 * ε) / (1 + √h * Cβ) →
      ‖ℓ₀ (ĉ c) u‖ ≤ (Cfr * q k ^ (4 * ε) + Bwr + B₁) * ‖u‖ ^ 2 /
        (q k ^ (3 * ε) / (1 + √h * Cβ)) ^ 2 := by
    intro c u hu
    rcases hu.lt_or_eq with hlt | heq
    · have hdif : DifferentiableOn ℂ (ℓ₀ (ĉ c))
          (Metric.ball 0 (q k ^ (3 * ε) / (1 + √h * Cβ))) :=
        ((c1' c).mono (Metric.ball_subset_ball htxlt.le)).differentiableOn
      have hmp : Set.MapsTo (ℓ₀ (ĉ c)) (Metric.ball 0 (q k ^ (3 * ε) / (1 + √h * Cβ)))
          (Metric.closedBall 0 (Cfr * q k ^ (4 * ε) + Bwr + B₁)) := by
        intro w hw
        rw [Metric.mem_closedBall, dist_zero_right]
        exact c9' c w (mem_ball_zero_iff.1 hw).le
      have hev : ∀ w ∈ Metric.ball (0 : ℂ) (q k ^ (3 * ε) / (1 + √h * Cβ)),
          ℓ₀ (ĉ c) (-w) = ℓ₀ (ĉ c) w := fun w _ ↦ c6' c w
      have h1 := Complex.norm_le_mul_div_sq_of_mapsTo_ball_of_even hdif hmp (hz0 (ĉ c)) hev
        (mem_ball_zero_iff.2 hlt)
      rw [div_pow, ← mul_div_assoc] at h1
      exact h1
    · rw [heq, mul_div_assoc, div_self (pow_ne_zero 2 htxm0.ne'), mul_one]
      exact c9' c u hu
  refine ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, hz0, hsq, ?_⟩
  intro hop hop' cs hhop0 hhop0' hhop hhop' hcs hcs8 hcsμ hcsε hexpcs h146 hτ c gD θ sc _ _
    cube α εv mc 𝓔 h𝓔 A V Aθ C₀ y d d₀ dA 𝒜 W wa κa dist dom Cr cκ cfl εB ϑ 𝔦 Pc wt _
    hE hζ hm hH hHb hεB0 hϑ hϑh h𝔦 hcP hcε hd hz hψ hψ' hsmallB hCr hCK hcfl hg hs₂ hεB hwa
    hcκ0 hcκ hwt hVal hV hF hs₃ hcδ
  obtain ⟨f1, f2, G, hGa, hG0, hGe, hGu, hwa', hw0, hwb⟩ := c10 hhop0 hhop0' hhop hhop' hcs hcs8
    hcsμ hcsε hexpcs h146 hτ c θ sc cube α εv mc 𝓔 h𝓔 A V hE hζ hm hH hHb hεB0 hϑ hϑh h𝔦 hcP hcε
    hd hz hψ hψ' hsmallB hCr hCK hcfl hg hs₂ hεB hwa hcκ0 hcκ hwt hVal hV hF hs₃ hcδ
  have hwa'' : AnalyticOnNhd ℂ (fun t ↦ G t - ℓ₀ (ĉ c) t) (Metric.ball (0 : ℂ) tx) := hwa'
  have hw0' : G 0 - ℓ₀ (ĉ c) 0 = 0 := hw0
  have hwb' : ∀ t ∈ Metric.ball (0 : ℂ) tx, ‖G t - ℓ₀ (ĉ c) t‖ ≤ 3 * q k ^ (1 / 4 - 9 * ε) :=
    hwb
  have hGu' : ∀ G' : ℂ → ℂ, ContinuousOn G' (Metric.ball 0 tx) →
      Set.EqOn (Complex.exp ∘ G') (fun t ↦ y t / y 0) (Metric.ball 0 tx) → G' 0 = 0 →
        Set.EqOn G' G (Metric.ball 0 tx) := hGu
  have hmp : Set.MapsTo (fun t ↦ G t - ℓ₀ (ĉ c) t) (Metric.ball 0 tx)
      (Metric.closedBall ((fun t ↦ G t - ℓ₀ (ĉ c) t) 0) (3 * q k ^ (1 / 4 - 9 * ε))) := by
    intro w hw
    simp only [Metric.mem_closedBall, hw0', dist_zero_right]
    exact hwb' w hw
  have hwS : ∀ t ∈ Metric.ball (0 : ℂ) tx,
      ‖G t - ℓ₀ (ĉ c) t‖ ≤ 3 * q k ^ (1 / 4 - 9 * ε) / tx * ‖t‖ := by
    intro t ht
    have h1 := Complex.dist_le_div_mul_dist_of_mapsTo_ball hwa''.differentiableOn hmp ht
    simp only [hw0', dist_zero_right] at h1
    exact h1
  have hW : ∀ G' : ℂ → ℂ, ContinuousOn G' (Metric.ball 0 tx) →
      Set.EqOn (Complex.exp ∘ G') (fun t ↦ y t / y 0) (Metric.ball 0 tx) → G' 0 = 0 →
      ∀ u : ℂ, ‖u‖ ≤ q k ^ (3 * ε) / (1 + √h * Cβ) →
        ‖G' u - ℓ₀ (ĉ c) u‖ ≤ 3 / 8 * ‖u‖ / (q k ^ (3 * ε) / (1 + √h * Cβ)) := by
    intro G' hc' he' h0' u hu
    have hub : u ∈ Metric.ball (0 : ℂ) tx := mem_ball_zero_iff.2 (hu.trans_lt htxlt)
    rw [hGu' G' hc' he' h0' hub]
    have hq8 : 3 * q k ^ (1 / 4 - 9 * ε) ≤ 3 / 8 := by linarith
    have hfr : 3 * q k ^ (1 / 4 - 9 * ε) / tx ≤ 3 / 8 / (q k ^ (3 * ε) / (1 + √h * Cβ)) :=
      div_le_div₀ (by norm_num) hq8 htxm0 htxlt.le
    calc ‖G u - ℓ₀ (ĉ c) u‖ ≤ 3 * q k ^ (1 / 4 - 9 * ε) / tx * ‖u‖ := hwS u hub
      _ ≤ 3 / 8 / (q k ^ (3 * ε) / (1 + √h * Cβ)) * ‖u‖ :=
          mul_le_mul_of_nonneg_right hfr (norm_nonneg u)
      _ = 3 / 8 * ‖u‖ / (q k ^ (3 * ε) / (1 + √h * Cβ)) := by ring
  exact ⟨f1, f2, G, hGa, hG0, hGe, hGu, hwa', hw0, hwb, hwS, hW⟩

end AbelianGauge
