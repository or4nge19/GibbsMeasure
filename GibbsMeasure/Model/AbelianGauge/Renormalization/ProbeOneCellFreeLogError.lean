/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellFreeLogPlaced
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellGain
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellFreeLogBound
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellErrorFactor

/-!
# The one-cell free logarithm and the one-cell interacting error in one frame

QED3.tex 31a47c5 prop:interacting-one-cell (l.18184–18216, proof l.18237–18408): the free
logarithm `ℓ₀` of the placed probe (its identity with the free ratio, analyticity, independence
of the cell and of the placement, evenness and reality, the probe gain and the bound `B₀`) and the
one-cell interacting error `w_c = 𝒢 - ℓ₀` stated at one tuple of constants and one datum.

* `AbelianGauge.exists_oneCellFreeLog_and_oneCellError_of_seam_factor`: the clauses of
  prop:interacting-one-cell in one frame, a REDUCTION on the placement statement and on the
  premises of the factor bound.

## References

* QED3.tex 31a47c5: l.17133–17159, l.17409–17440, l.17920–17923, l.18078–18122,
  l.18176–18216, l.18237–18408.
-/

@[expose] public section

noncomputable section

open Finset Matrix ChamberDirac AffineSignedPerm LatticeGauge LatticeGauge.Abelian CubicalCell
open AbelianGauge.Extraction
open scoped NNReal ContDiff Matrix.Norms.L2Operator

namespace AbelianGauge

open SimpleGraph EuclideanSpace Polymer CubicalCochain

/-- **prop:interacting-one-cell in one frame: the free logarithm and the one-cell error at one
tuple of constants, a REDUCTION** (QED3.tex 31a47c5 l.18184–18216, proof l.18237–18408).
PREMISES, named first: `hpl`, the statement type of
`exists_chargeCeiling_oneCellFreeLog_cell_placement_eq_of_terminalInput` at `(ρ, L, ε)` (`ℓ₀`
independent of the cell and of a placement `v + η w`, `w ∈ ℤ³`, on the disc, at a given terminal
constant; l.18200–18201, proof l.18237–18238); and, in the clause of `w_c`, the premises of
`exists_log_terminalRatio_sub_oneCellFreeLog_of_seam_factor`: (G) the gauge invariance of the
fine determinant at the chamber data, (F) the hypotheses of the factor bound at every `t` of the
disc (l.14901–14902, l.17409–17427, l.17819–17823, l.18035–18039), (iii) the interaction
analytic in `t` and the fine block operator invertible at `B(t)` (l.18056–18059, l.17414).
THE CONSTANTS, said first (from the binders): `𝒮`, the threshold `M₀` and the exponent `a` are
bound after `(ρ, L, ε, α_h)` and the premise `hpl` only; the ceiling `ē₀` after the rate `κ`; all
four before every datum (the level, the masses, the charges, the source, the cell, the placement,
the stop letters, the strip `c_τ`, the twist, the field and the activities). `𝒮` is ONE constant
for the terminal input at the seam, the first condition of l.18190 (`C_K' = 1328 𝒮²`), `B_1` and the
response scale of the factor conditions (the print's one `𝒮`, l.17440, at an existential value,
not the calibrated `C^F (24/γ^F)³`). WEAKER than the print, said first: the premises; what is said
first in the four statements joined here,
`exists_chargeCeiling_oneCellFreeLog_analytic_exp_even_real_twoMulCell`,
`exists_fermionThreshold_norm_sum_accumulatedDeterminant_le_of_referenceCellForm`,
`exists_norm_oneCellFreeLog_le` and the factor statement above: the separation
`2 (r + 5η/2) < n η` of the periodic copies, one bound `B` of the first and second partials of
`β`, `D_β^buf` read as `D ≥ 2r + 4`, `ε ≤ 1/2`, the seam `α_χ = π/q_k` with `e^{i q_0 α_0} = -1`,
one real twist `θ`, the open carrier strip `c_τ` (`cs`) with the hop rows of the chamber blocks,
and the masses `L^j m̂_K ≤ 1` for `j ≤ k`. THE DATA AT THE PRINT'S VALUES: `e_* = q_k`,
`a_* = η L^k`, `m_j = m̂_K`, `e_j = q_j`, `g_1 = b₋⁻¹ + 4/μ₋` with `b₋ = 1 - L⁻¹` (l.17784),
`p_β = (D/a_* + 2M + 4)³`, `M = L^m`, the insertion size `e_*^{3ε}`, the disc
`t_x^+ = e_*^{3ε}/(√h C_β)` (l.17923), `τ_s = c_τ ℓ_*`, and the stop probe `ĉ_c = e⁻¹ L^{-k/2} â_c`
of the copy in the cell `c` (l.17155–17159; its sup bound, the blocks it meets and their number
are derived here). CONCLUSION, the print's clauses in order: `ℓ₀` analytic on `|t| < t_x^+` and
`N₀ = e^{ℓ₀}` there (l.18195–18200); `ℓ₀` the same at every two cells and at every placement
`v + η w` on that disc, and the same at every two even cells for every complex `t`
(l.18200–18201); `ℓ₀` even and real on the real axis (l.18201–18202);
eq:interacting-P-probe-gain on `|t| √h C_β < e_*^{3ε}` (l.18204–18206);
eq:interacting-free-log-bound `|ℓ₀| ≤ B₀ = C_fr e_*^{4ε} + B_wr + B_1` on `|t| ≤ t_x`
(l.18207, constants l.18176–18181); and, for every strip `c_τ` with the print's conditions,
every cell, every real twist and every field and activity under (G), (F), (iii): the factor form,
the determinant form of `g_D^θ`, `𝒢` and `|w_c| ≤ 3 e_*^{1/4-9ε}` on the disc (l.18210–18216),
with `52 B_1 e^{-τ_s} ≤ e_*^{1/4-9ε}` (l.18193) a hypothesis as in the print. -/
theorem exists_oneCellFreeLog_and_oneCellError_of_seam_factor {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) {ε : ℝ} (hε : 0 < ε)
    (hε2 : ε ≤ 1 / 2) {αh : ℝ} (hαh0 : 0 < αh) (hαh1 : αh < 1)
    (hpl :
    ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∃ M₀ : ℝ,
      ∀ m T K k : ℕ, L ∣ L ^ m → Odd (L ^ m / L) → 4 * L < L ^ m →
      M₀ ≤ ((L ^ m : ℕ) : ℝ) → 1 ≤ k →
      (∀ j, j < k → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1))) →
      ∀ mbar : ℝ, 0 < mbar →
      ∀ (q : ℕ → ℝ) (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ),
        (∀ j, j < k → 0 < q j ∧ q j ≤ ē₀) →
        (∀ j, j < k → q (j + 1) = (L : ℝ) ^ (1 / 2 : ℝ) * q j) →
        (∀ j, j < k → αχ (j + 1) = (L : ℝ) ^ (-(1 / 2) : ℝ) • αχ j) →
        (∀ j, j < k → ∀ I, Complex.exp (Complex.I * q j * αχ j I) ^ 2 = 1) →
        (∀ ν, Complex.exp (Complex.I * q 0 * αχ 0 (Set.powersetCard.ofSingleton ν)) = -1) →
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
      ∀ ĉ : (Fin 3 → ℕ) → LatticeLink
        (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) → ℝ,
      (∀ c l, ĉ c l = e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ *
        periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
          (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell l)) →
      ∀ μm : ℝ, 0 < μm → μm ≤ (L : ℝ) ^ k * depthMass L mbar K →
      ∀ 𝒮 : ℝ, 1 ≤ 𝒮 →
      (blockMajorantNorm (fun _ _ ↦ (1 : ℝ≥0))
        (fun a : ((Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) ×
            SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k)) (siteCast rfl a.1.1))
        (fun a : ((Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) ×
            SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k)) (siteCast rfl a.1.1))
        (blockedOperatorC (n := 2)
          (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
            (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) ((L : ℝ) ^ k * depthMass L mbar K)
          (linkPhaseC (q k)
            (chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) (αχ k)))
          (chamberSitePhase L k (q k)
            (chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) (αχ k))))⁻¹ :
        ℝ) ≤ 𝒮 →
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * q k ^ (2 * ε) ≤ 1 / 2 →
    let mj : ℕ → ℝ := fun _ ↦ depthMass L mbar K
    let ej : ℕ → ℝ := q
    let μ : ℝ := (L : ℝ) ^ k * depthMass L mbar K
    let qc : ℝ := q k
    let αc : Set.powersetCard (Fin 3) 1 → ℝ := αχ k
    let ℓ₀ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
        (Fin 3) → ℝ) → ℂ → ℂ := fun ĉ₀ t ↦
      (∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K k),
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
          k X (fun l ↦ t * (ĉ₀ l : ℂ))) +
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
    (∀ c c' : Fin 3 → ℕ,
      ∀ t ∈ Metric.ball (0 : ℂ) (q k ^ (3 * ε) / (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B))),
        ℓ₀ (ĉ c) t = ℓ₀ (ĉ c') t) ∧
    ∀ (w : Fin 3 → ℤ) (ĉ' : (Fin 3 → ℕ) → LatticeLink
        (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) → ℝ),
      (∀ c l, ĉ' c l = e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ *
        periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
          (referenceCellForm p η (v + latticePoint η w) β c) (LatticeLink.equivCubicalCell l)) →
      ∀ c c' : Fin 3 → ℕ,
        ∀ t ∈ Metric.ball (0 : ℂ) (q k ^ (3 * ε) / (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B))),
          ℓ₀ (ĉ' c') t = ℓ₀ (ĉ c) t) :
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
      {Cr cκ cfl 𝒮r g₁c εB ϑ 𝔦 : ℝ}
      {Pc : Finset (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k)))}
      {wt : ((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 →
        ℝ} [Fact (∀ g, 0 < wt g)],
    (∀ (B : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
        (Fin 3) → ℂ) (gw : (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) → ℝ),
      (blockedOperatorC (n := 2)
        (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ
        (torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k)))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
        (linkPhaseC qc (B - fun l ↦ (gradient (Pi.single · 1) gw l : ℂ)))
        (chamberSitePhase L k qc (B - fun l ↦ (gradient (Pi.single · 1) gw l : ℂ)))).det =
      (blockedOperatorC (n := 2)
        (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ
        (torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k)))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC qc B)
        (chamberSitePhase L k qc B)).det) →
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
    1 ≤ 𝒮r →
    (∀ t ∈ Metric.ball (0 : ℂ) tx, (blockMajorantNorm (fun _ _ ↦ (1 : ℝ≥0))
      (fun a : ((Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) ×
          SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k)) (siteCast rfl a.1.1))
      (fun a ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
        (siteCast rfl a.1.1))
      (blockedOperatorC (n := 2)
        (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ
        (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k)) (siteCast rfl x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
        (linkPhaseC qc ((fun l ↦ t * (ĉ c l : ℂ)) + C₀))
        (chamberSitePhase L k qc ((fun l ↦ t * (ĉ c l : ℂ)) + C₀)))⁻¹ : ℝ) ≤ 𝒮r) →
    (∀ t ∈ Metric.ball (0 : ℂ) tx, ‖(coarseOperatorC (n := 2)
      (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ
      (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k)) (siteCast rfl x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
      (linkPhaseC qc ((fun l ↦ t * (ĉ c l : ℂ)) + C₀))
      (chamberSitePhase L k qc ((fun l ↦ t * (ĉ c l : ℂ)) + C₀)))⁻¹‖ ≤ g₁c) →
    1 ≤ g₁c → 0 ≤ εB → 0 ≤ ϑ → ϑ * hop ≤ 8 → 𝔦 ≤ 1 / 4 →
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
    146 * εB * 𝒮r ≤ 1 / 2 → 1 ≤ Cr → 226 * 𝒮r ^ 2 ≤ Cr ^ 2 → 0 ≤ cfl →
    4 * Cr * ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ) ^ 3 * g₁c ≤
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
      ∀ t ∈ Metric.ball (0 : ℂ) tx, ‖G t - ℓ₀ (ĉ c) t‖ ≤ 3 * q k ^ (1 / 4 - 9 * ε) := by
  obtain ⟨a₁, ha₁, ē₁, hē₁, 𝒮₁, h𝒮₁, M₁, HP⟩ :=
    exists_chargeCeiling_oneCellFreeLog_analytic_exp_even_real_twoMulCell hρ hρ1 L hL hL5 hε hε2
      hαh0 hαh1
  obtain ⟨a₂, ha₂, HG⟩ :=
    exists_fermionThreshold_norm_sum_accumulatedDeterminant_le_of_referenceCellForm hρ hρ1 L hL
      hL5 hε hε2 hαh0 hαh1
  obtain ⟨𝒮₃, h𝒮₃, M₃, a₃, ha₃, HB⟩ :=
    exists_norm_oneCellFreeLog_le hρ hρ1 L hL hL5 hε hε2 hαh0 hαh1
  obtain ⟨CFe, -, γFe, -, -, hRSC, a₄, ha₄, ē₄, hē₄, HE⟩ :=
    exists_log_terminalRatio_sub_oneCellFreeLog_of_seam_factor hρ hρ1 L hL hL5 hε
      (hε2.trans (by norm_num))
  obtain ⟨_ϑ, -, 𝒮₅, -, M₅, HS⟩ :=
    exists_blockMajorantNorm_inv_blockedOperatorC_chamberSeamField_le hρ L hL (by omega)
  obtain ⟨ē₆, hē₆, M₆, HC⟩ := hpl
  obtain ⟨𝒮, h𝒮, h𝒮₁le, h𝒮₃le, h𝒮₅le, hRSCle⟩ : ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ 𝒮₁ ≤ 𝒮 ∧ 𝒮₃ ≤ 𝒮 ∧
      𝒮₅ ≤ 𝒮 ∧ responseScaleConst CFe γFe ≤ 𝒮 :=
    ⟨max (max 𝒮₁ 𝒮₃) (max 𝒮₅ (responseScaleConst CFe γFe)),
      h𝒮₁.trans ((le_max_left _ _).trans (le_max_left _ _)),
      (le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
      (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  obtain ⟨M₀, hM₁le, hM₃le, hM₅le, hM₆le⟩ : ∃ M₀ : ℝ, M₁ ≤ M₀ ∧ M₃ ≤ M₀ ∧ M₅ ≤ M₀ ∧ M₆ ≤ M₀ :=
    ⟨max (max M₁ M₃) (max M₅ M₆), (le_max_left _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_left _ _), (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  obtain ⟨a, ha, ha₁le, ha₂le, ha₃le, ha₄le⟩ :
      ∃ a : ℝ, 0 ≤ a ∧ a₁ ≤ a ∧ a₂ ≤ a ∧ a₃ ≤ a ∧ a₄ ≤ a :=
    ⟨max (max a₁ a₂) (max a₃ a₄), ha₁.trans ((le_max_left _ _).trans (le_max_left _ _)),
      (le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
      (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  refine ⟨𝒮, h𝒮, M₀, a, ha, fun κ hκ ↦ ?_⟩
  obtain ⟨ē₂, hē₂, HG⟩ := HG κ hκ
  obtain ⟨ē₃, hē₃, HB⟩ := HB κ hκ
  obtain ⟨ē₀, hē₀, hē₁le, hē₂le, hē₃le, hē₄le, hē₆le⟩ : ∃ ē₀ : ℝ, 0 < ē₀ ∧ ē₀ ≤ ē₁ ∧
      ē₀ ≤ ē₂ ∧ ē₀ ≤ ē₃ ∧ ē₀ ≤ ē₄ ∧ ē₀ ≤ ē₆ :=
    ⟨min (min (min ē₁ ē₂) (min ē₃ ē₄)) ē₆,
      lt_min (lt_min (lt_min hē₁ hē₂) (lt_min hē₃ hē₄)) hē₆,
      (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)),
      (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)),
      (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)),
      min_le_right _ _⟩
  refine ⟨ē₀, hē₀, fun CF CPph γw hγw hCF m T K k hLM hodd h4 hthr hM₀ hk hlev hK2 hrs mbar
    hmbar hm1 q αχ hq0 hq hα hχ hanti hαk Cd hCd β z η r B hη hη1 hr hB hβ hβz hB₁ hB₂ hsep p v
    hp hpv h e Cβ D hh he hqk1 hes hash hCβ hD ĉ hĉ μm hμm0 hμm hcond ↦ ?_⟩
  subst hCβ
  intro N₀ mj ej μ qc αc 𝔓X 𝔓 ℓ₀ tx g₁ pβ Cfr Bwr B₁
  set Cb : ℝ := 2 * √h * (1 + h + 3 * h ^ 2) * B with hCbdef
  have hL0 : 0 < L := NeZero.pos L
  have hL1 : 1 < L := by omega
  have hL0r : (0 : ℝ) < L := Nat.cast_pos.2 hL0
  have hL1r : (1 : ℝ) < L := by exact_mod_cast hL1
  have hLk : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := Nat.cast_pos.2 (pow_pos hL0 k)
  have hκ0 : 0 ≤ κ := by
    have hd : 0 ≤ decay₀ := by
      unfold Polymer.decay₀
      exact mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
    have h5 : (5 : ℝ) ≤ L := by exact_mod_cast hL5
    nlinarith only [hκ, hd, h5, mul_nonneg (sub_nonneg.2 h5) hd]
  have hCV : (0 : ℝ) ≤ 2 * Real.exp 1 * (42 + 6 * 1) := by positivity
  have hthr2 : ∀ a' : ℝ, 0 ≤ a' → a' ≤ a →
      fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a' 2 ≤ ((L ^ m : ℕ) : ℝ) :=
    fun a' h0 h1 ↦ by
      refine le_trans ?_ ((fermionThreshold_mono hCV h0 h1).trans hthr)
      unfold fermionThreshold
      exact max_le_max le_rfl (max_le_max le_rfl (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (by linarith only [hκ0])) (mul_nonneg (by positivity) h0)))
  have hthrκ : ∀ a' : ℝ, 0 ≤ a' → a' ≤ a →
      fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a' (κ + 2) ≤ ((L ^ m : ℕ) : ℝ) :=
    fun a' h0 h1 ↦ (fermionThreshold_mono hCV h0 h1).trans hthr
  have hCFκ : ∀ a' : ℝ, a' ≤ a → 32 * a' * Real.exp (27 * (κ + 2)) ≤ CF :=
    fun a' h1 ↦ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num))
      (Real.exp_pos _).le).trans hCF
  have hkK : k ≤ K := by
    have := (hlev (k - 1) (by omega)).1
    omega
  have hmk : m + 1 ≤ T + (K - k) := by
    have := (hlev (k - 1) (by omega)).2
    omega
  have hqk0 : 0 < q k := by
    rw [hes]
    exact mul_pos he (Real.sqrt_pos.2 (mul_pos hη hLk))
  have hqrec : ∀ d j, j + d ≤ k → q j * (L : ℝ) ^ (((d : ℕ) : ℝ) / 2) = q (j + d) := by
    intro d
    induction d with
    | zero =>
      intro j _
      simp
    | succ d ih =>
      intro j hjd
      rw [show j + (d + 1) = j + d + 1 by omega, hq (j + d) (by omega), ← ih j (by omega),
        show (((d + 1 : ℕ) : ℝ) / 2) = ((d : ℕ) : ℝ) / 2 + 1 / 2 by push_cast; ring,
        Real.rpow_add hL0r]
      ring
  have hlevj : ∀ j < k, 0 < η * (L : ℝ) ^ j ∧
      η * (L : ℝ) ^ j * (L : ℝ) ^ (k - j) = η * ((L ^ k : ℕ) : ℝ) ∧
      q j * (L : ℝ) ^ (((k - j : ℕ) : ℝ) / 2) = q k := by
    intro j hj
    refine ⟨mul_pos hη (pow_pos hL0r j), ?_, ?_⟩
    · rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hj.le, Nat.cast_pow]
    · have h1 := hqrec (k - j) j (by omega)
      rwa [Nat.add_sub_of_le hj.le] at h1
  have hqle : ∀ j < k, q j ≤ q k := by
    intro j hj
    have h2 : (1 : ℝ) ≤ (L : ℝ) ^ (((k - j : ℕ) : ℝ) / 2) :=
      Real.one_le_rpow hL1r.le (by positivity)
    calc q j = q j * 1 := (mul_one _).symm
      _ ≤ q j * (L : ℝ) ^ (((k - j : ℕ) : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left h2 (hq0 j hj).1.le
      _ = q k := (hlevj j hj).2.2
  have hah : η * ((L ^ k : ℕ) : ℝ) ≤ h := by
    rcases hash with h1 | h1
    · rw [h1]
      exact div_le_self hh.le hL1r.le
    · rw [h1]
      exact div_le_self hh.le (one_le_pow₀ hL1r.le)
  have hm₀ : 0 < depthMass L mbar K := depthMass_pos hL1 hmbar K
  have hμ0 : 0 < (L : ℝ) ^ k * depthMass L mbar K := mul_pos (pow_pos hL0r k) hm₀
  have hμ1 : (L : ℝ) ^ k * depthMass L mbar K ≤ 1 := hm1 k le_rfl
  have hdata : ∀ ē : ℝ, ē₀ ≤ ē → ∀ j < k, 0 ≤ mj j ∧ mj j ≤ 1 / (L ^ j : ℕ) ∧ 0 < ej j ∧
      ej j ≤ ē ∧ ∀ I, Complex.exp (Complex.I * ej j * αχ j I) ^ 2 = 1 := by
    intro ē hē j hj
    refine ⟨hm₀.le, ?_, (hq0 j hj).1, (hq0 j hj).2.trans hē, hχ j hj⟩
    change depthMass L mbar K ≤ 1 / ((L ^ j : ℕ) : ℝ)
    rw [Nat.cast_pow, le_div_iff₀ (pow_pos hL0r j), mul_comm]
    exact hm1 j hj.le
  have hq₁ : ∀ j, j < k → 0 < q j ∧ q j ≤ ē₁ := fun j hj ↦
    ⟨(hq0 j hj).1, (hq0 j hj).2.trans hē₁le⟩
  have hq₆ : ∀ j, j < k → 0 < q j ∧ q j ≤ ē₆ := fun j hj ↦
    ⟨(hq0 j hj).1, (hq0 j hj).2.trans hē₆le⟩
  have hqE : ∀ j < k, 0 < q j ∧ q j ≤ ē₄ ∧ q j ≤ q k ∧
      ∀ I, Complex.exp (Complex.I * q j * αχ j I) ^ 2 = 1 := fun j hj ↦
    ⟨(hq0 j hj).1, (hq0 j hj).2.trans hē₄le, hqle j hj, hχ j hj⟩
  have hbm : 0 < 1 - (L : ℝ)⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hL1r)
  have hg₁0 : 0 ≤ g₁ := add_nonneg (inv_nonneg.2 hbm.le) (div_nonneg (by norm_num) hμm0.le)
  have hx2 : 0 ≤ q k ^ (2 * ε) := Real.rpow_nonneg hqk0.le _
  have hmono2 : ∀ {S' : ℝ}, 0 ≤ S' → S' ≤ 𝒮 →
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * S' ^ 2) * q k ^ (2 * ε) ≤ 1 / 2 := by
    intro S' h0 h1
    refine le_trans ?_ hcond
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ h0 h1 2) (by norm_num)) (mul_nonneg zero_le_two hg₁0)) hx2
  have has0 : 0 < η * ((L ^ k : ℕ) : ℝ) := mul_pos hη hLk
  have hpβ0 : 0 ≤ pβ := pow_nonneg (add_nonneg (add_nonneg (div_nonneg
    (by linarith only [hD, hr]) has0.le)
    (mul_nonneg zero_le_two (Nat.cast_nonneg _))) (by norm_num)) 3
  have hmono16 : ∀ {S' : ℝ}, 0 ≤ S' → S' ≤ 𝒮 →
      16 * g₁ * (1328 * S' ^ 2) * pβ * q k ^ (2 * ε) ≤ B₁ := by
    intro S' h0 h1
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h1 2) (by norm_num))
      (mul_nonneg (by norm_num) hg₁0)) hpβ0) hx2
  have hsh : 0 < √h := Real.sqrt_pos.2 hh
  have hCb : 0 < Cb :=
    mul_pos (mul_pos (mul_pos two_pos hsh)
      (add_pos_of_pos_of_nonneg (add_pos one_pos hh) (by positivity))) hB
  have hS𝒮 := ((HS k hk (L ^ m) (chamberFlowSide L m T K k) hLM hodd h4 (hM₅le.trans hM₀) hK2
    _ hμ0 hμ1 (q k) (αχ k)).2.2).trans h𝒮₅le
  have HP' := HP m T K k hLM hodd h4 (hthr2 a₁ ha₁ ha₁le) (hM₁le.trans hM₀) hk hlev mbar hmbar q αχ
    hq₁ hq hα hχ β z η r B hη hη1 hr hB hβ hβz hB₁ hB₂ p v hp hpv h e he hqk1 hes hah ĉ hĉ μm
    hμm0 hμm (hmono2 (zero_le_one.trans h𝒮₁) h𝒮₁le)
  have HC' := HC m T K k hLM hodd h4 (hM₆le.trans hM₀) hk hlev mbar hmbar q αχ hq₆ hq hα hχ hanti
    β z η r B hη hη1 hr hB hβ hβz hB₁ hB₂ p v hp hpv h e he hqk1 hes hah ĉ hĉ μm hμm0 hμm 𝒮 h𝒮
    hS𝒮 hcond
  refine ⟨fun c ↦ HP'.1 c, fun c ↦ HP'.2.1 c, HC'.1, HC'.2, HP'.2.2.2.2,
    fun c t ↦ HP'.2.2.1 c t, fun c t ↦ HP'.2.2.2.1 c t, fun c t ht ↦ ?_, fun c t ht ↦ ?_, ?_⟩
  · exact HG CF CPph γw hγw (hCFκ a₂ ha₂le) m T K k hLM hodd h4 (hthrκ a₂ ha₂ ha₂le) hkK hmk hlev
      mj ej αχ (hdata ē₂ hē₂le) Cd hCd β z η r B hη hr hB hβ hβz hB₁ hB₂ hsep p v c (ĉ c)
      (fun j ↦ η * (L : ℝ) ^ j) (η * ((L ^ k : ℕ) : ℝ)) (q k) h Cb D e hh he (hĉ c) rfl hash
      hes hqk1 hCbdef (by linarith only [hD, hη1]) hlevj hrs t ht
  · have hqabs : |q k| ≤ q k := (abs_of_pos hqk0).le
    exact (HB CF CPph γw hγw (hCFκ a₃ ha₃le) m T K k hLM hodd h4 (hthrκ a₃ ha₃ ha₃le) hkK hmk hlev
      mj ej αχ (hdata ē₃ hē₃le) Cd hCd β z η r B hη hη1 hr hB hβ hβz hB₁ hB₂ hsep p v c (ĉ c)
      (fun j ↦ η * (L : ℝ) ^ j) (η * ((L ^ k : ℕ) : ℝ)) (q k) h Cb D e hh he (hĉ c) rfl hash
      hes hqk1 hCbdef hD hlevj hrs hk (hM₃le.trans hM₀) hK2 μ μm hμm0 hμm hμ1 qc αc hqabs
      (hmono2 (zero_le_one.trans h𝒮₃) h𝒮₃le) t ht).trans
      (add_le_add le_rfl (hmono16 (zero_le_one.trans h𝒮₃) h𝒮₃le))
  · intro hop hop' cs hhop0 hhop0' hhop hhop' hcs hcs8 hcsμ hcsε hexpcs h146 hτ c gD θ sc _ _
      cube α εv mc 𝓔 h𝓔 A V Aθ C₀ y d d₀ dA 𝒜 W wa κa dist dom Cr cκ cfl 𝒮r g₁c εB ϑ 𝔦 Pc wt _
      hFg hE hζ hm hH hHb h𝒮r hS hK hg₁c hεB0 hϑ hϑh h𝔦 hcP hcε hd hz hψ hψ' hsmallB hCr hCK
      hcfl hg hs₂ hεB hwa hcκ0 hcκ hwt hVal hV hF hs₃ hcδ
    have hcl := (stopClauses_mul_periodizedSource_referenceCellForm (N := L ^ k) hη he
      (pow_pos hL0 k) hB hβ hβz hB₁ hB₂ hsep hah p v c (ĉ c) (hĉ c)).2.2.2
    have hMc : ∀ l, |ĉ c l| ≤ Cb / e / ((L ^ k : ℕ) : ℝ) := fun l ↦ by
      rw [le_div_iff₀ hLk, mul_comm]
      exact hcl l
    have hX : 0 < q k ^ (3 * ε) := Real.rpow_pos_of_pos hqk0 _
    have hLk' : ((L ^ k : ℕ) : ℝ) ≠ 0 := hLk.ne'
    have he' : e ≠ 0 := he.ne'
    have hqe : q k ≤ √h * e := by
      rw [hes, mul_comm e]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hah) he.le
    have hM1 : ((L ^ k : ℕ) : ℝ) * (Cb / e / ((L ^ k : ℕ) : ℝ)) = Cb / e := by
      rw [mul_div_assoc', mul_div_cancel_left₀ _ hLk']
    have hrM1 : q k ^ (3 * ε) / (√h * Cb) * (Cb / e) = q k ^ (3 * ε) / (√h * e) := by
      have h1 : √h ≠ 0 := hsh.ne'
      have h2 : Cb ≠ 0 := hCb.ne'
      field_simp
    have hrad : tx * (((L ^ k : ℕ) : ℝ) * (Cb / e / ((L ^ k : ℕ) : ℝ))) ≤
        q k ^ (-1 + ε) := by
      rw [hM1]
      change q k ^ (3 * ε) / (√h * Cb) * (Cb / e) ≤ q k ^ (-1 + ε)
      rw [hrM1]
      calc q k ^ (3 * ε) / (√h * e) ≤ q k ^ (3 * ε) / q k :=
            div_le_div_of_nonneg_left hX.le hqk0 hqe
        _ = q k ^ (3 * ε - 1) := (Real.rpow_sub_one hqk0.ne' _).symm
        _ ≤ q k ^ (-1 + ε) :=
            Real.rpow_le_rpow_of_exponent_ge hqk0 hqk1 (by linarith only [hε])
    have hrM : (L : ℝ) ^ k * |q k| * tx * (Cb / e / ((L ^ k : ℕ) : ℝ)) ≤ q k ^ (3 * ε) := by
      rw [abs_of_pos hqk0]
      have e1 : (L : ℝ) ^ k * q k * tx * (Cb / e / ((L ^ k : ℕ) : ℝ)) =
          q k * (tx * (((L ^ k : ℕ) : ℝ) * (Cb / e / ((L ^ k : ℕ) : ℝ)))) := by
        rw [Nat.cast_pow]
        ring
      rw [e1, hM1]
      change q k * (q k ^ (3 * ε) / (√h * Cb) * (Cb / e)) ≤ q k ^ (3 * ε)
      rw [hrM1]
      calc q k * (q k ^ (3 * ε) / (√h * e)) = q k ^ (3 * ε) * (q k / (√h * e)) := by ring
        _ ≤ q k ^ (3 * ε) * 1 :=
            mul_le_mul_of_nonneg_left ((div_le_one (mul_pos hsh he)).2 hqe) hX.le
        _ = q k ^ (3 * ε) := mul_one _
    have hcount := card_image_cubeIndex_pow_probe_referenceCellForm_le L m T K k hη hη1 hr hβz p
      v c (ĉ c) (hĉ c)
    have has' : η * (L : ℝ) ^ k = η * ((L ^ k : ℕ) : ℝ) := by rw [Nat.cast_pow]
    have hq0' : 0 ≤ (2 * r + 4) / (η * (L : ℝ) ^ k) + 2 * ((L ^ m : ℕ) : ℝ) + 4 := by
      have h1 : 0 ≤ (2 * r + 4) / (η * (L : ℝ) ^ k) := by
        rw [has']
        exact div_nonneg (by linarith only [hr]) has0.le
      have h2 : (0 : ℝ) ≤ ((L ^ m : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith only [h1, h2]
    have hle : (2 * r + 4) / (η * (L : ℝ) ^ k) + 2 * ((L ^ m : ℕ) : ℝ) + 4 ≤
        D / (η * ((L ^ k : ℕ) : ℝ)) + 2 * ((L ^ m : ℕ) : ℝ) + 4 := by
      have h1 : (2 * r + 4) / (η * (L : ℝ) ^ k) ≤ D / (η * ((L ^ k : ℕ) : ℝ)) := by
        rw [has']
        exact div_le_div_of_nonneg_right hD has0.le
      linarith only [h1]
    have hPc : ((((univ : Finset (Fin 3 → ZMod (L ^ k * (L * (L ^ m *
        chamberFlowSide L m T K k))))).filter
        fun x ↦ ∃ μ, ĉ c ⟨x, μ⟩ ≠ 0 ∨ ĉ c ⟨x - Pi.single μ 1, μ⟩ ≠ 0).image
          (cubeIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k)))).card : ℝ) ≤ pβ :=
      hcount.trans (pow_le_pow_left₀ hq0' hle 3)
    have hg₁E : (blockPenaltyCoeff (L : ℝ) k)⁻¹ + 4 / ((L : ℝ) ^ k * depthMass L mbar K) ≤ g₁ :=
      add_le_add (inv_anti₀ hbm (sub_le_blockPenaltyCoeff hL1r hk))
        (div_le_div_of_nonneg_left (by norm_num) hμm0 hμm)
    have hεx : q k ^ (3 * ε) ≤ q k ^ (2 * ε) :=
      Real.rpow_le_rpow_of_exponent_ge hqk0 hqk1 (by linarith only [hε])
    have h146E : 146 * (cs + q k ^ (3 * ε)) * responseScaleConst CFe γFe ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left hRSCle
        (mul_nonneg (by norm_num) (add_nonneg hcs.le hX.le))).trans h146
    have hcδE : 52 * (16 * g₁ * (1328 * responseScaleConst CFe γFe ^ 2) * pβ * q k ^ (2 * ε)) *
        Real.exp (-(cs * ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ))) ≤
        q k ^ (1 / 4 - 9 * ε) :=
      le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (hmono16 (zero_le_one.trans hRSC) hRSCle) (by norm_num)) (Real.exp_pos _).le) hcδ
    exact HE m T K k hLM hodd h4 (hthr2 a₄ ha₄ ha₄le) hlev hk q (depthMass L mbar K) αχ hqE hqk0
      hqk1 hαk hm₀ hm1 hhop0 hhop0' hhop hhop' hcs hcs8 hcsμ hX.le hcsε hexpcs h146E hg₁E hPc hεx
      (hmono2 (zero_le_one.trans hRSC) hRSCle) hτ (ĉ c) (div_pos hX (mul_pos hsh hCb)) hMc
      (fun y ν hy ↦ ⟨mem_image.2 ⟨y, mem_filter.2 ⟨mem_univ _, ν, Or.inl hy⟩, rfl⟩,
        mem_image.2 ⟨y + Pi.single ν 1, mem_filter.2 ⟨mem_univ _, ν,
          Or.inr (by rwa [add_sub_cancel_right])⟩, rfl⟩⟩)
      hrad hrM θ sc cube α εv mc 𝓔 h𝓔 A V hFg hE hζ hm hH hHb h𝒮r hS hK hg₁c hεB0 hϑ hϑh h𝔦
      hcP hcε hd hz hψ hψ' hsmallB hCr hCK hcfl hg hs₂ hεB hwa hcκ0 hcκ hwt hVal hV hF hs₃ hcδE

end AbelianGauge
