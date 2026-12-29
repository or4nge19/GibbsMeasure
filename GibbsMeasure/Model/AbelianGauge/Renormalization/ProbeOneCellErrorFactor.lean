/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellSeamDeterminant
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellErrorTerminalRatio

/-!
# The one-cell interacting error with the factor form and the determinant form discharged

QED3.tex 31a47c5 prop:interacting-one-cell (l.18210–18216, proof l.18353–18408) with
prop:interacting-factor (l.18078–18101, proof l.18110–18120): the reduction
`exists_log_terminalRatio_sub_oneCellFreeLog_of_seam` restated with its factor form supplied by
`exists_chamberTerminalDensity_eq_mul_one_add_of_complexMark` at the reference
`t ĉ + c_θ + A_χ` at every point of the disc, and its determinant form of `g_D^θ` and its fine
invertibility at the reference supplied by
`exists_oneCellError_analyticOnNhd_and_det_ratio_of_seam_probe`.

* `AbelianGauge.det_blockedOperatorC_seam_insertion_eq_curve`: the fine determinant at the seam
  with an inserted field is that of the shifted pure-twist curve, a REDUCTION on the gauge
  invariance of the fine determinant at the chamber data.
* `AbelianGauge.exists_log_terminalRatio_sub_oneCellFreeLog_of_seam_factor`: the factor form and
  the determinant form at every point of the disc and the one-cell error, with the premises of the
  factor bound in place of the factor form (REDUCTION).

## References

* QED3.tex 31a47c5: l.6428–6431, l.14732–14734, l.14871–14882, l.14901–14902, l.17409–17427,
  l.17819–17823, l.18035–18039, l.18056–18059, l.18078–18120, l.18168–18172, l.18186–18233,
  l.18353–18408.
-/

@[expose] public section

noncomputable section

open Finset Matrix ChamberDirac AffineSignedPerm LatticeGauge LatticeGauge.Abelian CubicalCell
open AbelianGauge.Extraction
open scoped NNReal Matrix.Norms.L2Operator

namespace AbelianGauge

/-- **The fine determinant at the antiperiodic seam with an inserted field is that of the
shifted pure-twist curve: a REDUCTION** (QED3.tex 31a47c5 l.17414, the fine block operator at
`c_θ + t ĉ_c`, with the seam l.6428–6431 and the real twist of l.14732–14734). PREMISE, named
first: the determinant of the fine block operator at the chamber data is invariant under a real
gauge, `det F(B - ∇ω) = det F(B)` for every link field `B` and real `ω` (the determinant form of
the gauge covariance `blockedOperatorC_gauge` at the chamber data). A FORM, said first: the
print's antiperiodic `F_*(c_θ + X)` is the carrier's periodic fine operator at `X + θ/(q T) + A_χ`,
`α_χ = π/q` in every direction; `θ` is real. On `(ℤ/T)³`, `T = L^k (L N)`, at the chamber data
and every `ρ`, mesh `η`, penalty `b`, mass `μ` and charge `q ≠ 0`: for `R = θ/(q T) + A_χ`, a
complex link field `X` and `u ∈ ℂ`, `det F(u X + R) = det F(c_{θ+π} e^{u c}, ψ_{θ+π} e^{u d})`,
`c = i q X`, `d = i q τ_k X`, the twist `θ + π𝟙` written as any `θc` equal to it
(`det_coarseOperatorC_seam_insertion_eq_curve` for the fine block). -/
theorem det_blockedOperatorC_seam_insertion_eq_curve (ρ : ℝ) (L : ℕ) [NeZero L] (k N : ℕ)
    [NeZero N] (η b μ : ℝ) {q : ℝ}
    (hFg : ∀ (B : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℂ)
      (ω : (Fin 3 → ZMod (L ^ k * (L * N))) → ℝ),
      (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (torusBlockIndex (L ^ k) (L * N)) η b μ
        (linkPhaseC q (B - fun l ↦ (gradient (Pi.single · 1) ω l : ℂ)))
        (chamberSitePhase L k q (B - fun l ↦ (gradient (Pi.single · 1) ω l : ℂ)))).det =
      (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (torusBlockIndex (L ^ k) (L * N)) η b μ (linkPhaseC q B)
        (chamberSitePhase L k q B)).det)
    (hq : q ≠ 0) (θ : Fin 3 → ℝ) (θc : Fin 3 → ℂ) (hθc : θc = fun ν ↦ ((θ ν + Real.pi : ℝ) : ℂ))
    (R X : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℂ)
    (hR : R = (fun l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) ↦
        ((θ l.dir / (q * ((L ^ k * (L * N) : ℕ) : ℝ)) : ℝ) : ℂ)) +
      chamberSeamField (L ^ k * (L * N)) (fun _ ↦ Real.pi / q)) (u : ℂ) :
    (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x))
        η b μ (linkPhaseC q (u • X + R)) (chamberSitePhase L k q (u • X + R))).det =
      (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (torusBlockIndex (L ^ k) (L * N)) η b μ
        (fun l ↦ constantLinkC (fun ν ↦ θc ν / ((L ^ k * (L * N) : ℕ) : ℂ)) l *
          Complex.exp (u * (Complex.I * q * X (LatticeLink.equivCubicalCell.symm l))))
        (twistBlockPhase L k (L * N) θc * fun x ↦
          Units.mk0 (Complex.exp (u * (Complex.I * q *
            nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N))) L k ZMod.torusLift
              (fun b ↦ X (LatticeLink.equivCubicalCell.symm b)) (x, 1))))
            (Complex.exp_ne_zero _))).det := by
  subst hθc
  have hθπ : (fun l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) ↦
      ((θ l.dir / (q * ((L ^ k * (L * N) : ℕ) : ℝ)) +
        CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * N)) (fun _ ↦ Real.pi / q)
          (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) = R := by
    rw [hR]
    funext l
    simp [chamberSeamField]
  have hR' : R = (fun l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) ↦
      (((θ l.dir + Real.pi) / (q * ((L ^ k * (L * N) : ℕ) : ℝ)) : ℝ) : ℂ)) - fun l ↦
        (gradient (Pi.single · 1) (fun y : Fin 3 → ZMod (L ^ k * (L * N)) ↦
          Real.pi / q * ∑ μ, ((y μ).val : ℝ) / ((L ^ k * (L * N) : ℕ) : ℝ)) l : ℂ) := by
    rw [← hθπ]
    exact linkField_twist_add_seam_eq_sub_gradient hq θ
  rw [hR', ← add_sub_assoc]
  simp only [siteCast_rfl]
  rw [hFg, linkPhaseC_smul_add q X _ u,
    linkPhaseC_twist_eq_constantLinkC (L ^ k * (L * N)) hq (fun ν ↦ θ ν + Real.pi),
    chamberSitePhase_smul_add L k q X _ u,
    chamberSitePhase_const_eq_twistBlockPhase L k (L * N) hq (fun ν ↦ θ ν + Real.pi)]

section

open SimpleGraph EuclideanSpace

/-- **eq:interacting-one-cell-error with `𝒢` formed, the determinant form of `g_D^θ` discharged
and the factor form replaced by the hypotheses of prop:interacting-factor: a REDUCTION** (QED3.tex
31a47c5 prop:interacting-one-cell l.18210–18216, proof l.18353–18408; prop:interacting-factor
l.18078–18101, proof l.18110–18120). PREMISES, named first: (G) the determinant of the fine block
operator at the chamber data is invariant under a real gauge, `det F(B - ∇ω) = det F(B)` (the
determinant form of `blockedOperatorC_gauge` at the chamber data); (F) the hypotheses of
`exists_chamberTerminalDensity_eq_mul_one_add_of_complexMark` at every `t` of the disc, at the
reference `t ĉ + c_θ + A_χ`, the point `B(t) = H_k^ph(A + c_θ) + t ĉ + A_χ` and the curve
`c = i q W`, `d = i q τ_k W` between them, `W = H_k^ph(A + c_θ) - c_θ`: the activity and mass
bounds (l.14901–14902, l.18035–18039), the field rows at `B(t)` (l.17424–17427), the terminal
input at the reference (l.17409–17414) and its coarse inverse bound `g₁'` (l.17819–17823), the
bounds of `W` and of the phases along the curve (l.14871–14882), the first factor condition and
the stop conditions; (iii) the print's own (l.18056–18059, l.17414): an even family `V(t)` with
value `I_k^x[m, 𝓔](H_k^ph(A + c_θ), t ĉ)` analytic on the disc, and the fine block operator
invertible at `B(t)`. DISCHARGED: the factor form at every `t` (by
`exists_chamberTerminalDensity_eq_mul_one_add_of_complexMark`, with the fine and coarse
invertibility at the reference, the curve identities, the polymers nonempty and the cube count
proved here); the determinant form `e^{g_D^θ(t)} = det D_k(t ĉ + c_θ + A_χ) / det D_k(c_θ + A_χ)`
and `det D_k(c_θ + A_χ) ≠ 0` (by `exists_oneCellError_analyticOnNhd_and_det_ratio_of_seam_probe`
at its own `C^F`, `γ^F`); the fine invertibility at `t ĉ + c_θ + A_χ` (on (G), by
`det_blockedOperatorC_seam_insertion_eq_curve` from the curve form there). WEAKER than the
print, said first: the premises above; everything said first in
`exists_log_terminalRatio_sub_oneCellFreeLog_of_seam` (the open carrier strip narrower than
`τ_s`, the existential `C^F`, `γ^F`, `a'`, `ē₀`, one real twist `θ`, `α_χ = π/q_k`, `e_* = q_k`).
Conclusion: the factor form at every `t` of the disc,
`y(t) = e^{-ε^v ℓ_*³ + ∑_X 𝔓_*(X, t ĉ)} (det D_k(t ĉ + c_θ + A_χ) / det D_k(A_χ)) (1 + r_t)` with
`‖r_t‖ ≤ ½ e_*^{1/4-9ε}` (eq:interacting-factor-bound l.18089–18092, density form
l.18124–18130); the determinant form `e^{g_D^θ(t)} = det D_k(t ĉ + c_θ + A_χ) / det D_k(c_θ + A_χ)`
at every `t` (l.18231–18233); and, as there, `𝒢` is the logarithm of the terminal ratio
`R_tm(t) = y(t)/y(0)`
(analytic on the disc, `𝒢(0) = 0`, unique among the continuous logarithms vanishing at `0`), and
`w_c = 𝒢 - ℓ₀` is analytic on the disc, vanishes at `0` and `|w_c(t)| ≤ 3 e_*^{1/4-9ε}`
(eq:interacting-one-cell-error l.18213–18216). -/
theorem exists_log_terminalRatio_sub_oneCellFreeLog_of_seam_factor {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ CF ≥ 1, ∃ γF > 0, γF ≤ 1 ∧ 1 ≤ responseScaleConst CF γF ∧ ∃ a' : ℝ, 0 ≤ a' ∧
      ∃ ē₀ : ℝ, 0 < ē₀ ∧
      ∀ m T K k : ℕ, L ∣ L ^ m → Odd (L ^ m / L) → 4 * L < L ^ m →
      fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a' 2 ≤ ((L ^ m : ℕ) : ℝ) →
      (∀ j, j < k → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1))) → 1 ≤ k →
      ∀ (q : ℕ → ℝ) (m₀ : ℝ) (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ),
      (∀ j < k, 0 < q j ∧ q j ≤ ē₀ ∧ q j ≤ q k ∧
        ∀ I, Complex.exp (Complex.I * q j * αχ j I) ^ 2 = 1) →
      0 < q k → q k ≤ 1 → αχ k = (fun _ ↦ Real.pi / q k) →
      0 < m₀ → (∀ j ≤ k, (L : ℝ) ^ j * m₀ ≤ 1) →
      ∀ {h h' cs εi g₁ p₀ x : ℝ}, 0 ≤ h → 0 ≤ h' →
      (∀ (r : SignedPerm (Fin 3)) (α : Fin 2 ⊕ Fin 2),
        ∑ α', ‖bondHopping chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ r (Fin.last 3) α α'‖ ≤ h) →
      (∀ (r : SignedPerm (Fin 3)) (α : Fin 2 ⊕ Fin 2),
        ∑ α', ‖bondHopping (fun ν ↦ -(chamberGamma ν)ᵀ) ![6, 6 * √2, 6 * √2, 6] ρ r
          (Fin.last 3) α α'‖ ≤ h') →
      0 < cs → cs ≤ 1 / 8 → cs * (2 * √(h * h') + 6) ≤ (L : ℝ) ^ k * m₀ / 2 → 0 ≤ εi →
      cs + εi ≤ 1 / 4 → Real.exp (cs + εi) * h ≤ 8 →
      146 * (cs + εi) * responseScaleConst CF γF ≤ 1 / 2 →
      (blockPenaltyCoeff L k)⁻¹ + 4 / ((L : ℝ) ^ k * m₀) ≤ g₁ →
      ∀ {P : Finset (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k)))},
      (#P : ℝ) ≤ p₀ → εi ≤ x → 2 * g₁ * (1328 * responseScaleConst CF γF ^ 2) * x ≤ 1 / 2 →
      1 ≤ cs * ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ) →
      ∀ (ĉ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
        (Fin 3) → ℝ) {r M : ℝ}, 0 < r → (∀ l, |ĉ l| ≤ M) →
      (∀ (y : Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (ν : Fin 3),
        ĉ ⟨y, ν⟩ ≠ 0 →
        torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k)) y ∈ P ∧
          torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
            (y + Pi.single ν 1) ∈ P) →
      r * (((L ^ k : ℕ) : ℝ) * M) ≤ q k ^ (-1 + ε) →
      (L : ℝ) ^ k * |q k| * r * M ≤ εi →
    let mj : ℕ → ℝ := fun _ ↦ m₀
    let ej : ℕ → ℝ := q
    let μ : ℝ := (L : ℝ) ^ k * m₀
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
              (linkPhaseC qc ((fun l ↦ t * (ĉ l : ℂ)) + C₀))
              (chamberSitePhase L k qc ((fun l ↦ t * (ĉ l : ℂ)) + C₀)))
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
        (fun l ↦ t * (ĉ l : ℂ))
    let d : ℂ → ℂ := fun t ↦ (coarseOperatorC (n := 2)
      (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ
      (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k)) (siteCast rfl x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
      (linkPhaseC qc ((fun l ↦ t * (ĉ l : ℂ)) + C₀))
      (chamberSitePhase L k qc ((fun l ↦ t * (ĉ l : ℂ)) + C₀))).det
    let d₀ : ℂ := (coarseOperatorC (n := 2)
      (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ
      (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k)) (siteCast rfl x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC qc C₀)
      (chamberSitePhase L k qc C₀)).det
    let a : ℂ := (coarseOperatorC (n := 2)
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
        Fin 2 → ℝ} {κ : ℝ} {dist : Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K k)) → ℝ}
      {dom : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
          (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) →
          ℂ))}
      {Cr cκ cfl 𝒮r g₁c εB ϑ 𝔦 : ℝ}
      {Pc : Finset (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k)))}
      {wt : ((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 →
        ℝ} [Fact (∀ g, 0 < wt g)],
    (∀ (B : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
        (Fin 3) → ℂ) (ω : (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) → ℝ),
      (blockedOperatorC (n := 2)
        (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ
        (torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k)))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
        (linkPhaseC qc (B - fun l ↦ (gradient (Pi.single · 1) ω l : ℂ)))
        (chamberSitePhase L k qc (B - fun l ↦ (gradient (Pi.single · 1) ω l : ℂ)))).det =
      (blockedOperatorC (n := 2)
        (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ
        (torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k)))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC qc B)
        (chamberSitePhase L k qc B)).det) →
    activityNorm wa κ dist dom 𝓔 ≤ ENNReal.ofReal (q k ^ (1 / 4 - 7 * ε)) →
    (∀ t ∈ Metric.ball (0 : ℂ) r, (𝒜, fun l ↦ t * (ĉ l : ℂ)) ∈ dom) →
    ‖mc‖ ≤ q k ^ (3 / 4 - 8 * ε) →
    (∀ t ∈ Metric.ball (0 : ℂ) r, ∀ j, ∑ i, ‖evalMatrix (meanFieldC (n := 2)
      (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ
      (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k)) (siteCast rfl x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
      (linkPhaseC qc (𝒜 + (fun l ↦ t * (ĉ l : ℂ)) +
        chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))
      (chamberSitePhase L k qc (𝒜 + (fun l ↦ t * (ĉ l : ℂ)) +
        chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc)))
      (chamberPairQuotient L k sc qc α (𝒜 + (fun l ↦ t * (ĉ l : ℂ)) +
        chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc)) i j‖ ≤ Cr) →
    (∀ t ∈ Metric.ball (0 : ℂ) r, ∀ j, ∑ i, ‖evalMatrix (barMeanFieldC (n := 2)
      (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ
      (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k)) (siteCast rfl x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
      (linkPhaseC qc (𝒜 + (fun l ↦ t * (ĉ l : ℂ)) +
        chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))
      (chamberSitePhase L k qc (𝒜 + (fun l ↦ t * (ĉ l : ℂ)) +
        chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc)))
      (chamberPairQuotient L k sc qc α (-(𝒜 + (fun l ↦ t * (ĉ l : ℂ)) +
        chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))) i j‖ ≤ Cr) →
    1 ≤ 𝒮r →
    (∀ t ∈ Metric.ball (0 : ℂ) r, (blockMajorantNorm (fun _ _ ↦ (1 : ℝ≥0))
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
        (linkPhaseC qc ((fun l ↦ t * (ĉ l : ℂ)) + C₀))
        (chamberSitePhase L k qc ((fun l ↦ t * (ĉ l : ℂ)) + C₀)))⁻¹ : ℝ) ≤ 𝒮r) →
    (∀ t ∈ Metric.ball (0 : ℂ) r, ‖(coarseOperatorC (n := 2)
      (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ
      (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k)) (siteCast rfl x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
      (linkPhaseC qc ((fun l ↦ t * (ĉ l : ℂ)) + C₀))
      (chamberSitePhase L k qc ((fun l ↦ t * (ĉ l : ℂ)) + C₀)))⁻¹‖ ≤ g₁c) →
    1 ≤ g₁c → 0 ≤ εB → 0 ≤ ϑ → ϑ * h ≤ 8 → 𝔦 ≤ 1 / 4 →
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
    (∀ t ∈ Metric.ball (0 : ℂ) r, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x,
      bondChargeC (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
          (fun l ↦ Complex.I * qc * W (LatticeLink.equivCubicalCell.symm l)) x (Fin.last 3) ≠ 0 →
        ‖bondPhaseC (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
          (fun l ↦ linkPhaseC qc ((fun l ↦ t * (ĉ l : ℂ)) + C₀) l *
            Complex.exp (s * (Complex.I * qc * W (LatticeLink.equivCubicalCell.symm l)))) x
          (Fin.last 3)‖ ≤ ϑ) →
    (∀ t ∈ Metric.ball (0 : ℂ) r, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x,
      ‖((chamberSitePhase L k qc ((fun l ↦ t * (ĉ l : ℂ)) + C₀) * fun y ↦
          Units.mk0 (Complex.exp (s * (Complex.I * qc * nestedPhaseMap
            (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) L k ZMod.torusLift
            (fun b ↦ W (LatticeLink.equivCubicalCell.symm b)) (y, 1))))
            (Complex.exp_ne_zero _)) x : ℂ)‖ ≤ Real.exp (3 * 𝔦 / 2)) →
    (∀ t ∈ Metric.ball (0 : ℂ) r, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x,
      ‖((((chamberSitePhase L k qc ((fun l ↦ t * (ĉ l : ℂ)) + C₀) * fun y ↦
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
      Real.exp (-κ * dist Z) ≤ cκ) →
    (∀ g, wt g = Cr⁻¹ * q k ^ (-(1 / 4) + ε)) →
    (∀ t, ExteriorAlgebra.WeightedEven.val _ 1 (V t) = chamberStepInteraction ρ μ L k
      (L * (L ^ m * chamberFlowSide L m T K k)) sc rfl cube qc α αc mc
      (connectedPolymers (L * chamberFlowSide L m T K k)) 𝓔
      (chamberPhotonField L k (L * (L ^ m * chamberFlowSide L m T K k)) rfl Aθ)
      (fun l ↦ t * (ĉ l : ℂ))) →
    AnalyticOnNhd ℂ V (Metric.ball 0 r) →
    (∀ t ∈ Metric.ball (0 : ℂ) r, (blockedOperatorC (n := 2)
      (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ
      (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k)) (siteCast rfl x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
      (linkPhaseC qc (chamberPhotonField L k (L * (L ^ m * chamberFlowSide L m T K k)) rfl Aθ +
        (fun l ↦ t * (ĉ l : ℂ)) +
        chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))
      (chamberSitePhase L k qc
        (chamberPhotonField L k (L * (L ^ m * chamberFlowSide L m T K k)) rfl Aθ +
          (fun l ↦ t * (ĉ l : ℂ)) +
          chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))).det ≠ 0) →
    q k ^ (1 / 4 - 9 * ε) ≤ 1 / 8 →
    52 * (16 * g₁ * (1328 * responseScaleConst CF γF ^ 2) * p₀ * x) *
        Real.exp (-(cs * ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ))) ≤
      q k ^ (1 / 4 - 9 * ε) →
    (∀ t ∈ Metric.ball (0 : ℂ) r, ∃ r₁ : ℂ,
      y t = Complex.exp (-(εv * ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℂ) ^ 3) +
        𝔓 ĉ t) * (d t / a) * (1 + r₁) ∧ ‖r₁‖ ≤ 1 / 2 * q k ^ (1 / 4 - 9 * ε)) ∧
    (∀ t ∈ Metric.ball (0 : ℂ) r, Complex.exp (gD C₀ t) = d t / d₀) ∧
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (Metric.ball 0 r) ∧ G 0 = 0 ∧
      Set.EqOn (Complex.exp ∘ G) (fun t ↦ y t / y 0) (Metric.ball 0 r) ∧
      (∀ G' : ℂ → ℂ, ContinuousOn G' (Metric.ball 0 r) →
        Set.EqOn (Complex.exp ∘ G') (fun t ↦ y t / y 0) (Metric.ball 0 r) → G' 0 = 0 →
          Set.EqOn G' G (Metric.ball 0 r)) ∧
      AnalyticOnNhd ℂ (fun t ↦ G t - ℓ₀ ĉ t) (Metric.ball (0 : ℂ) r) ∧ G 0 - ℓ₀ ĉ 0 = 0 ∧
      ∀ t ∈ Metric.ball (0 : ℂ) r, ‖G t - ℓ₀ ĉ t‖ ≤ 3 * q k ^ (1 / 4 - 9 * ε) := by
  obtain ⟨CF, hCF, γF, hγF, hγF1, h𝒮, H⟩ :=
    exists_oneCellError_analyticOnNhd_and_det_ratio_of_seam_probe hρ (bl := 1 / 2) (by norm_num)
  obtain ⟨a', ha', ē₀, hē₀, D⟩ :=
    exists_chargeCeiling_analyticOnNhd_sum_accumulatedDeterminant_mul hρ hρ1 L hL hL5 hε
      (αh := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨CF, hCF, γF, hγF, hγF1, h𝒮, a', ha', ē₀, hē₀, ?_⟩
  intro m T K k hLM hodd h4 hthr hlev hk q m₀ αχ hq0 hqk0 hqk1 hαk hm₀ hm1 h h' cs εi g₁ p₀ x
    hh hh' hhop hhop' hcs hcs8 hcsμ hεi h4' hθh hsmall hg₁ P hP hεx hcond hτ ĉ r M hr hM hĉP
    hrad hrM mj ej μ qc αc 𝔓X 𝔓 ℓ₀ gD θ sc _ _ cube α εv mc 𝓔 h𝓔 A V Aθ C₀ y d d₀ a 𝒜 W
    wa κ dist dom Cr cκ cfl 𝒮r g₁c εB ϑ 𝔦 Pc wt _ hFg hE hζ hm hH hHb h𝒮r hS hK hg₁c hεB0 hϑ
    hϑh h𝔦 hcP hcε hd hz hψ hψ' hsmallB hCr hCK hcfl hg hs₂ hεB hwa hcκ0 hcκ hwt hVal hV hF
    hs₃ hcδ
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hL1 : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  have hb : (1 / 2 : ℝ) ≤ blockPenaltyCoeff (L : ℝ) k := by
    refine le_trans ?_ (sub_le_blockPenaltyCoeff hL1 hk)
    have h2 : (2 : ℝ) ≤ L := by exact_mod_cast (show 2 ≤ L by omega)
    have h3 : (L : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]
      exact div_le_div_of_nonneg_left zero_le_one (by norm_num) h2
    linarith
  have hP𝔓 : AnalyticOnNhd ℂ (𝔓 ĉ) (Metric.ball (0 : ℂ) r) :=
    D m T K k hLM hodd h4 hthr hlev mj ej αχ
      (fun j hj ↦ ⟨hm₀.le, by
        change m₀ ≤ 1 / ((L ^ j : ℕ) : ℝ)
        rw [Nat.cast_pow, le_div_iff₀ (pow_pos hL0 j)]
        linarith [hm1 j hj.le], (hq0 j hj).1, (hq0 j hj).2.1, (hq0 j hj).2.2.2⟩)
      (fun _ ↦ q k ^ (-1 + ε))
      (fun j hj ↦ ⟨Real.rpow_le_rpow_of_nonpos (hq0 j hj).1 (hq0 j hj).2.2.1 (by linarith),
        le_rfl⟩)
      (Real.rpow_pos_of_pos hqk0 _) ĉ r
      (fun l ↦ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hM l)
        (Nat.cast_nonneg _)) hr.le).trans hrad)
  have h𝔓0 : 𝔓 ĉ 0 = 0 := by
    have h0 : (fun l ↦ (0 : ℂ) * (ĉ l : ℂ)) = 0 := by
      funext l
      simp
    simp only [𝔓]
    rw [h0]
    exact Finset.sum_eq_zero fun X _ ↦ accumulatedDeterminant_flow_apply_zero L m T K _ k X
  have hℓ : ∀ t, ℓ₀ ĉ t = 𝔓 ĉ t +
      gD (chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))
        fun _ ↦ Real.pi / q k) t := by
    intro t
    rw [← hαk]
  have hδ1 : q k ^ (1 / 4 - 9 * ε) ≤ 1 := hs₃.trans (by norm_num)
  obtain ⟨HA, HB⟩ := H (L := L) (k := k) (N := L ^ m * chamberFlowSide L m T K k) hL hb
    (blockPenaltyCoeff_le_one hL1 hk) (mul_pos (pow_pos hL0 k) hm₀) (hm1 k le_rfl) hh hh' hhop
    hhop' hcs hcs8 hcsμ hεi h4' hθh hsmall hg₁ hP hεx hcond hτ hqk0.ne' ĉ hr hM hĉP hrM
  have hCb : (Fintype.card (Fin 3 → ZMod (L * chamberFlowSide L m T K k)) : ℝ) ≤
      ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ) ^ 3 := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    have hle : L * chamberFlowSide L m T K k ≤ L * (L ^ m * chamberFlowSide L m T K k) :=
      Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (pow_pos (NeZero.pos L) _))
    exact_mod_cast Nat.pow_le_pow_left hle 3
  have hFr : ∀ t ∈ Metric.ball (0 : ℂ) r, (blockedOperatorC (n := 2)
      (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ
      (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k)) (siteCast rfl x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
      (linkPhaseC qc ((fun l ↦ t * (ĉ l : ℂ)) + C₀))
      (chamberSitePhase L k qc ((fun l ↦ t * (ĉ l : ℂ)) + C₀))).det ≠ 0 := by
    intro t ht h0
    have e1 : ((1 : ℝ) : ℂ) • (fun l ↦ t * (ĉ l : ℂ)) = fun l ↦ t * (ĉ l : ℂ) := by
      rw [Complex.ofReal_one, one_smul]
    have e2 : ((fun i ↦ (θ i : ℂ)) + fun _ ↦ ((Real.pi : ℝ) : ℂ)) =
        fun ν ↦ ((θ ν + Real.pi : ℝ) : ℂ) := by
      funext ν
      simp
    have e := det_blockedOperatorC_seam_insertion_eq_curve ρ L k
      (L ^ m * chamberFlowSide L m T K k) ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ hFg
      hqk0.ne' θ _ e2 _ (fun l ↦ t * (ĉ l : ℂ)) rfl ((1 : ℝ) : ℂ)
    rw [e1] at e
    exact (HA θ t ht).1 (e.symm.trans h0)
  have hfac : ∀ t ∈ Metric.ball (0 : ℂ) r, ∃ r₁ : ℂ,
      y t = Complex.exp (-(εv * ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℂ) ^ 3) +
        𝔓 ĉ t) * (d t / a) * (1 + r₁) ∧ ‖r₁‖ ≤ 1 / 2 * q k ^ (1 / 4 - 9 * ε) := by
    intro t ht
    have hgt : Complex.exp (gD C₀ t) = d t / d₀ := (HA θ t ht).2.2.2
    have hdt : d t ≠ 0 := by
      intro h0
      rw [h0, zero_div] at hgt
      exact Complex.exp_ne_zero _ hgt
    have eB : 𝒜 + (fun l ↦ t * (ĉ l : ℂ)) +
        chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc =
        (1 : ℂ) • W + ((fun l ↦ t * (ĉ l : ℂ)) + C₀) := by
      funext l
      simp only [W, C₀, αc, hαk, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        one_mul]
      ring
    exact exists_chamberTerminalDensity_eq_mul_one_add_of_complexMark ρ μ L (by omega) k hk
      (L * (L ^ m * chamberFlowSide L m T K k)) hρ.le (mul_pos (pow_pos hL0 k) hm₀) sc rfl cube
      qc α αc mc (connectedPolymers (L * chamberFlowSide L m T K k)) εv 𝔓X 𝓔 h𝓔 𝒜
      (fun l ↦ t * (ĉ l : ℂ)) Aθ rfl hE (hζ t ht) hm (hH t ht) (hHb t ht)
      (linkPhaseC qc ((fun l ↦ t * (ĉ l : ℂ)) + C₀))
      (chamberSitePhase L k qc ((fun l ↦ t * (ĉ l : ℂ)) + C₀)) h𝒮r
      (isUnit_iff_ne_zero.2 (hFr t ht)) (hS t ht) (isUnit_iff_ne_zero.2 hdt) (hK t ht) hg₁c
      (c := fun l ↦ Complex.I * qc * W (LatticeLink.equivCubicalCell.symm l))
      (U := fun s y ↦ Units.mk0 (Complex.exp (s * (Complex.I * qc * nestedPhaseMap
        (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) L k ZMod.torusLift
        (fun b ↦ W (LatticeLink.equivCubicalCell.symm b)) (y, 1)))) (Complex.exp_ne_zero _))
      (fun y ↦ Complex.I * qc * nestedPhaseMap
        (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) L k ZMod.torusLift
        (fun b ↦ W (LatticeLink.equivCubicalCell.symm b)) (y, 1))
      (by rw [eB, linkPhaseC_smul_add]; simp only [one_mul])
      (by rw [eB, chamberSitePhase_smul_add])
      hεB0 hϑ hh hϑh h𝔦 hcP hcε hhop (fun _ _ ↦ rfl) hd (hz t ht) (hψ t ht) (hψ' t ht) hsmallB
      hqk0 hqk1 hε.le hCr hCK hs₃ hcfl hg hs₂ hεB hwa
      (fun Z hZ ↦ by
        obtain ⟨⟨x, hx⟩⟩ := (mem_connectedPolymers.1 hZ).nonempty
        exact ⟨x, Finset.mem_coe.1 hx⟩)
      hcκ0 hcκ hCb hwt
  obtain ⟨hfc, hf, G, hGa, hG0, hGe, hGu, hexp⟩ :=
    exists_log_chamberTerminalDensity_div_of_factor hρ.le μ (mul_pos (pow_pos hL0 k) hm₀) L
      (by omega) k hk (L * (L ^ m * chamberFlowSide L m T K k)) sc rfl cube qc α αc εv mc
      (connectedPolymers (L * chamberFlowSide L m T K k)) 𝔓X 𝓔 h𝓔 Aθ (fun l ↦ (ĉ l : ℂ)) C₀ hr
      hδ1 V hVal hV hP𝔓 h𝔓0 hF hFr (gD C₀)
      (fun t ht ↦ by
        obtain ⟨r₁, hy, hr₁⟩ := hfac t ht
        exact ⟨r₁, hy, hr₁.trans_eq (by ring)⟩)
      fun t ht ↦ (HA θ t ht).2.2.2
  obtain ⟨h1, h2, h3⟩ := HB θ hδ1 hcδ hGa hP𝔓 hfc.continuousOn hf hG0 h𝔓0 hexp
  refine ⟨hfac, fun t ht ↦ (HA θ t ht).2.2.2, G, hGa, hG0, hGe, hGu, ?_, ?_,
    fun t ht ↦ ?_⟩
  · have e : (fun t ↦ G t - ℓ₀ ĉ t) = fun t ↦ G t - (𝔓 ĉ t +
        gD (chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))
          fun _ ↦ Real.pi / q k) t) := funext fun t ↦ by rw [hℓ]
    rw [e]
    exact h1
  · rw [hℓ]
    exact h2
  · rw [hℓ]
    exact h3 t ht

end

end AbelianGauge
