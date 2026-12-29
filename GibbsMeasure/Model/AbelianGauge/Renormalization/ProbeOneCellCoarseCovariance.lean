/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellFreeLogError
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.MatrixRelativeInverse

/-!
# The coarse inverse at the complex reference, and the one-cell statement without it as a premise

QED3.tex 31a47c5 eq:interacting-complex-covariance (l.17807–17824), used in the proof of
prop:interacting-factor (l.18110–18112: "gives `K_C` with norm at most `g_1`"), at the reference
`t ĉ + c_θ + A_χ` of prop:interacting-one-cell (l.18210–18216, proof l.18220–18233).

* `AbelianGauge.isUnit_det_and_l2_opNorm_inv_coarseOperatorC_seam_insertion_le`: the coarse
  inverse at the seam with an inserted field has the norm of the inverse on the shifted pure-twist
  curve (the transport identity, a unit-modulus diagonal conjugation).
* `AbelianGauge.exists_oneCellFreeLog_and_oneCellError_of_seam_strip`: the one-frame statement of
  prop:interacting-one-cell with the coarse-inverse premise discharged at `2 g_1` (REDUCTION on the
  remaining premises).

## References

* QED3.tex 31a47c5: l.10788–10792, l.14748–14752, l.17784, l.17807–17824, l.18110–18112,
  l.18184–18233, l.18353–18408.
-/

@[expose] public section

noncomputable section

open Finset Matrix ChamberDirac AffineSignedPerm LatticeGauge LatticeGauge.Abelian CubicalCell
open AbelianGauge.Extraction
open scoped NNReal ContDiff Matrix.Norms.L2Operator

namespace AbelianGauge

open SimpleGraph EuclideanSpace Polymer CubicalCochain

/-- **The coarse inverse at the seam with an inserted field is that of the shifted pure-twist
curve** (QED3.tex 31a47c5 eq:interacting-complex-covariance l.17818–17824 at the twisted base
`D_*(c_θ)` of l.18220–18225; the transport identity l.10788–10792), a THEOREM. On
`(ℤ/L^k L N)³` at the chamber data, for a real twist `θ`, a charge `q ≠ 0`, an inserted field `X`
and `u ∈ ℂ`: if the coarse operator `D` on the curve
`(c_{θ+π} e^{u i q X}, ψ_{θ+π} e^{u i q τ_k X})` is invertible with `‖D⁻¹‖ ≤ K` (`L²` operator
norm), then `D_k(u X + θ/(qT) + A_χ)` at the seam `α_χ = π/q` is invertible with `‖D_k⁻¹‖ ≤ K`:
`D_k(B - ∇ω) = u D_k(B) u⁻¹` with `|u| = 1` (`coarseOperatorC_chamber_sub_gradient`), the seam
`θ/(qT) + A_χ = (θ + π)/(qT) - ∇ω` (`linkField_twist_add_seam_eq_sub_gradient`). -/
theorem isUnit_det_and_l2_opNorm_inv_coarseOperatorC_seam_insertion_le (ρ : ℝ) (L : ℕ)
    [NeZero L] (k N : ℕ) [NeZero N] (η b μ : ℝ) (hη : η ≠ 0) {q : ℝ} (hq : q ≠ 0)
    (θ : Fin 3 → ℝ) (θc : Fin 3 → ℂ) (hθc : θc = fun ν ↦ ((θ ν + Real.pi : ℝ) : ℂ))
    (R X : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℂ)
    (hR : R = (fun l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) ↦
        ((θ l.dir / (q * ((L ^ k * (L * N) : ℕ) : ℝ)) : ℝ) : ℂ)) +
      chamberSeamField (L ^ k * (L * N)) (fun _ ↦ Real.pi / q)) (u : ℂ) {K : ℝ}
    (hD : IsUnit (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (torusBlockIndex (L ^ k) (L * N)) η b μ
        (fun l ↦ constantLinkC (fun ν ↦ θc ν / ((L ^ k * (L * N) : ℕ) : ℂ)) l *
          Complex.exp (u * (Complex.I * q * X (LatticeLink.equivCubicalCell.symm l))))
        (twistBlockPhase L k (L * N) θc * fun x ↦
          Units.mk0 (Complex.exp (u * (Complex.I * q *
            nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N))) L k ZMod.torusLift
              (fun b ↦ X (LatticeLink.equivCubicalCell.symm b)) (x, 1))))
            (Complex.exp_ne_zero _))).det)
    (hK : ‖(coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (torusBlockIndex (L ^ k) (L * N)) η b μ
        (fun l ↦ constantLinkC (fun ν ↦ θc ν / ((L ^ k * (L * N) : ℕ) : ℂ)) l *
          Complex.exp (u * (Complex.I * q * X (LatticeLink.equivCubicalCell.symm l))))
        (twistBlockPhase L k (L * N) θc * fun x ↦
          Units.mk0 (Complex.exp (u * (Complex.I * q *
            nestedPhaseMap (ZMod.torusCast (L ^ k * (L * N))) L k ZMod.torusLift
              (fun b ↦ X (LatticeLink.equivCubicalCell.symm b)) (x, 1))))
            (Complex.exp_ne_zero _)))⁻¹‖ ≤ K) :
    IsUnit (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x))
        η b μ (linkPhaseC q (u • X + R)) (chamberSitePhase L k q (u • X + R))).det ∧
      ‖(coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x))
        η b μ (linkPhaseC q (u • X + R)) (chamberSitePhase L k q (u • X + R)))⁻¹‖ ≤ K := by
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
  rw [hR', ← add_sub_assoc, coarseOperatorC_chamber_sub_gradient L k N rfl ρ η b μ q hη,
    linkPhaseC_smul_add q X _ u,
    linkPhaseC_twist_eq_constantLinkC (L ^ k * (L * N)) hq (fun ν ↦ θ ν + Real.pi),
    chamberSitePhase_smul_add L k q X _ u,
    chamberSitePhase_const_eq_twistBlockPhase L k (L * N) hq (fun ν ↦ θ ν + Real.pi)]
  simp only [siteCast_rfl]
  exact Matrix.isUnit_det_and_l2_opNorm_inv_diagonal_mul_mul_diagonal_le
    (fun a ↦ by simp only [chamberUnitGaugePhase, Circle.toUnits_apply, Units.val_mk0,
      Circle.norm_coe]) hD hK

/-- **prop:interacting-one-cell in one frame with the coarse inverse at the complex reference
discharged: a REDUCTION** (QED3.tex 31a47c5 l.18184–18216, proof l.18237–18408;
eq:interacting-complex-covariance l.17807–17824 as used at l.18110–18112). PREMISES, named first:
those of `exists_oneCellFreeLog_and_oneCellError_of_seam_factor` except its coarse-inverse
premise: `hpl` (the placement statement type), (G), (F) without the bound `‖D_k(t ĉ + c_θ +
A_χ)⁻¹‖ ≤ g₁'`, (iii). DISCHARGED: that bound, at `g₁' = 2 g_1`, for every `t` of the disc and
every real twist: the strip bound `‖D^tw(θ + π𝟙)⁻¹‖ ≤ b⁻¹ + 4/μ`
(`isUnit_det_and_l2_opNorm_inv_twistCoarseOperatorC_le_of_strip`), the insertion
`‖D^tw⁻¹ (D(curve) - D^tw)‖ ≤ 1/2`
(`exists_oneCellError_analyticOnNhd_and_det_ratio_of_seam_probe`),
the relative perturbation `‖D(curve)⁻¹‖ ≤ 2 ‖D^tw⁻¹‖`
(`Matrix.isUnit_det_and_l2_opNorm_inv_le_of_l2_opNorm_inv_mul_sub_le`) and the gauge transport to
the seam form (`isUnit_det_and_l2_opNorm_inv_coarseOperatorC_seam_insertion_le`). WEAKER than the
print, said first: the bound is `2 g_1`, not the print's `g_1` (eq:interacting-complex-covariance
directly at `A = c_θ + t ĉ`, l.17809–17823), so the first factor condition reads
`4 C_0 ℓ_*³ (2 g_1) ≤ e_*^{-1/4+ε}` (l.18080) at a factor 2; everything said first in
`exists_oneCellFreeLog_and_oneCellError_of_seam_factor`. THE CONSTANTS: `𝒮`, `M₀`, `a` bound after
`(ρ, L, ε, α_h)` and the premise `hpl` only, `ē₀` after the rate `κ`, all before every datum (the
binders of that statement); `𝒮` also dominates the response scale of the insertion bound.
Conclusion: that of `exists_oneCellFreeLog_and_oneCellError_of_seam_factor`. -/
theorem exists_oneCellFreeLog_and_oneCellError_of_seam_strip {ρ : ℝ} (hρ : 0 < ρ)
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
      {Cr cκ cfl 𝒮r εB ϑ 𝔦 : ℝ}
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
    146 * εB * 𝒮r ≤ 1 / 2 → 1 ≤ Cr → 226 * 𝒮r ^ 2 ≤ Cr ^ 2 → 0 ≤ cfl →
    4 * Cr * ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ) ^ 3 * (2 * g₁) ≤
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
  obtain ⟨CF₇, -, γF₇, -, -, hRSC₇, H₇⟩ :=
    exists_oneCellError_analyticOnNhd_and_det_ratio_of_seam_probe hρ (bl := 1 / 2) (by norm_num)
  obtain ⟨𝒮₁, h𝒮₁, M₀, a, ha, H1⟩ :=
    exists_oneCellFreeLog_and_oneCellError_of_seam_factor hρ hρ1 L hL hL5 hε hε2 hαh0 hαh1 hpl
  obtain ⟨𝒮, h𝒮, h𝒮₁le, hRSCle⟩ :
      ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ 𝒮₁ ≤ 𝒮 ∧ responseScaleConst CF₇ γF₇ ≤ 𝒮 :=
    ⟨max 𝒮₁ (responseScaleConst CF₇ γF₇), h𝒮₁.trans (le_max_left _ _), le_max_left _ _,
      le_max_right _ _⟩
  refine ⟨𝒮, h𝒮, M₀, a, ha, fun κ hκ ↦ ?_⟩
  obtain ⟨ē₀, hē₀, H1⟩ := H1 κ hκ
  refine ⟨ē₀, hē₀, fun CF CPph γw hγw hCF m T K k hLM hodd h4 hthr hM₀ hk hlev hK2 hrs mbar
    hmbar hm1 q αχ hq0 hq hα hχ hanti hαk Cd hCd β z η r B hη hη1 hr hB hβ hβz hB₁ hB₂ hsep p v
    hp hpv h e Cβ D hh he hqk1 hes hash hCβ hD ĉ hĉ μm hμm0 hμm hcond ↦ ?_⟩
  have hL0 : 0 < L := NeZero.pos L
  have hL1 : 1 < L := by omega
  have hL0r : (0 : ℝ) < L := Nat.cast_pos.2 hL0
  have hL1r : (1 : ℝ) < L := by exact_mod_cast hL1
  have hLk : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := Nat.cast_pos.2 (pow_pos hL0 k)
  have hqk0 : 0 < q k := by
    rw [hes]
    exact mul_pos he (Real.sqrt_pos.2 (mul_pos hη hLk))
  have hbm : 0 < 1 - (L : ℝ)⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hL1r)
  have hgm0 : 0 ≤ (1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm :=
    add_nonneg (inv_nonneg.2 hbm.le) (div_nonneg (by norm_num) hμm0.le)
  have hx2 : 0 ≤ q k ^ (2 * ε) := Real.rpow_nonneg hqk0.le _
  have hmono2 : ∀ {S' : ℝ}, 0 ≤ S' → S' ≤ 𝒮 →
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * S' ^ 2) * q k ^ (2 * ε) ≤ 1 / 2 := by
    intro S' h0 h1
    refine le_trans ?_ hcond
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ h0 h1 2) (by norm_num)) (mul_nonneg zero_le_two hgm0)) hx2
  have H1' := H1 CF CPph γw hγw hCF m T K k hLM hodd h4 hthr hM₀ hk hlev hK2 hrs mbar hmbar hm1
    q αχ hq0 hq hα hχ hanti hαk Cd hCd β z η r B hη hη1 hr hB hβ hβz hB₁ hB₂ hsep p v hp hpv h e
    Cβ D hh he hqk1 hes hash hCβ hD ĉ hĉ μm hμm0 hμm (hmono2 (zero_le_one.trans h𝒮₁) h𝒮₁le)
  subst hCβ
  intro N₀ mj ej μ qc αc 𝔓X 𝔓 ℓ₀ tx g₁ pβ Cfr Bwr B₁
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := H1'
  set Cb : ℝ := 2 * √h * (1 + h + 3 * h ^ 2) * B
  have has0 : 0 < η * ((L ^ k : ℕ) : ℝ) := mul_pos hη hLk
  have hg₁0 : 0 ≤ g₁ := hgm0
  have hpβ0 : 0 ≤ pβ := pow_nonneg (add_nonneg (add_nonneg (div_nonneg
    (by linarith only [hD, hr]) has0.le)
    (mul_nonneg zero_le_two (Nat.cast_nonneg _))) (by norm_num)) 3
  have hmono16 : ∀ {S' : ℝ}, 0 ≤ S' → S' ≤ 𝒮 →
      16 * g₁ * (1328 * S' ^ 2) * pβ * q k ^ (2 * ε) ≤ B₁ := by
    intro S' h0 h1
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h1 2) (by norm_num))
      (mul_nonneg (by norm_num) hg₁0)) hpβ0) hx2
  refine ⟨c1, c2, c3, c4, c5, c6, c7, c8, fun c t ht ↦ (c9 c t ht).trans
    (add_le_add le_rfl (hmono16 (zero_le_one.trans h𝒮₁) h𝒮₁le)), ?_⟩
  intro hop hop' cs hhop0 hhop0' hhop hhop' hcs hcs8 hcsμ hcsε hexpcs h146 hτ c gD θ sc _ _
    cube α εv mc 𝓔 h𝓔 A V Aθ C₀ y d d₀ dA 𝒜 W wa κa dist dom Cr cκ cfl 𝒮r εB ϑ 𝔦 Pc wt _
    hFg hE hζ hm hH hHb h𝒮r hS hεB0 hϑ hϑh h𝔦 hcP hcε hd hz hψ hψ' hsmallB hCr hCK
    hcfl hg hs₂ hεB hwa hcκ0 hcκ hwt hVal hV hF hs₃ hcδ
  have hah : η * ((L ^ k : ℕ) : ℝ) ≤ h := by
    rcases hash with h1 | h1
    · rw [h1]
      exact div_le_self hh.le hL1r.le
    · rw [h1]
      exact div_le_self hh.le (one_le_pow₀ hL1r.le)
  have hm₀ : 0 < depthMass L mbar K := depthMass_pos hL1 hmbar K
  have hμ0 : 0 < (L : ℝ) ^ k * depthMass L mbar K := mul_pos (pow_pos hL0r k) hm₀
  have hμ1 : (L : ℝ) ^ k * depthMass L mbar K ≤ 1 := hm1 k le_rfl
  have hsh : 0 < √h := Real.sqrt_pos.2 hh
  have hCb : 0 < Cb :=
    mul_pos (mul_pos (mul_pos two_pos hsh)
      (add_pos_of_pos_of_nonneg (add_pos one_pos hh) (by positivity))) hB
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
  have hb : (1 / 2 : ℝ) ≤ blockPenaltyCoeff (L : ℝ) k := by
    refine le_trans ?_ (sub_le_blockPenaltyCoeff hL1r hk)
    have h2 : (2 : ℝ) ≤ L := by exact_mod_cast (show 2 ≤ L by omega)
    have h3 : (L : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]
      exact div_le_div_of_nonneg_left zero_le_one (by norm_num) h2
    linarith only [h3]
  have hcs0 : 0 ≤ cs + q k ^ (3 * ε) := add_nonneg hcs.le hX.le
  have h146₇ : 146 * (cs + q k ^ (3 * ε)) * responseScaleConst CF₇ γF₇ ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hRSCle (mul_nonneg (by norm_num) hcs0)).trans h146
  have h146₁ : 146 * (cs + q k ^ (3 * ε)) * 𝒮₁ ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left h𝒮₁le (mul_nonneg (by norm_num) hcs0)).trans h146
  have hcδ₁ : 52 * (16 * g₁ * (1328 * 𝒮₁ ^ 2) * pβ * q k ^ (2 * ε)) *
      Real.exp (-(cs * ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ))) ≤
      q k ^ (1 / 4 - 9 * ε) :=
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (hmono16 (zero_le_one.trans h𝒮₁) h𝒮₁le) (by norm_num)) (Real.exp_pos _).le) hcδ
  obtain ⟨HA, -⟩ := H₇ (L := L) (k := k) (N := L ^ m * chamberFlowSide L m T K k) hL hb
    (blockPenaltyCoeff_le_one hL1r hk) hμ0 hμ1 hhop0 hhop0' hhop hhop' hcs hcs8 hcsμ hX.le hcsε
    hexpcs h146₇ hg₁E hPc hεx (hmono2 (zero_le_one.trans hRSC₇) hRSCle) hτ hqk0.ne' (ĉ c)
    (div_pos hX (mul_pos hsh hCb)) hMc
    (fun y ν hy ↦ ⟨mem_image.2 ⟨y, mem_filter.2 ⟨mem_univ _, ν, Or.inl hy⟩, rfl⟩,
      mem_image.2 ⟨y + Pi.single ν 1, mem_filter.2 ⟨mem_univ _, ν,
        Or.inr (by rwa [add_sub_cancel_right])⟩, rfl⟩⟩) hrM
  have e2 : ((fun i ↦ (θ i : ℂ)) + fun _ ↦ ((Real.pi : ℝ) : ℂ)) =
      fun ν ↦ ((θ ν + Real.pi : ℝ) : ℂ) := by
    funext ν
    simp
  obtain ⟨hTu, hTn⟩ := isUnit_det_and_l2_opNorm_inv_twistCoarseOperatorC_le_of_strip
    (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) chamberGamma
    ![6, 6 * √2, 6 * √2, 6] ρ (blockPenaltyCoeff L k) μ isHermitian_chamberGamma hρ.le
    (fun i ↦ (standardWeights_pos i).le) sum_smul_bondDirection_standard hL
    (lt_of_lt_of_le (by norm_num) hb) (blockPenaltyCoeff_le_one hL1r hk) hμ0 hhop0 hhop0' hhop
    hhop' hcs hcs8 hcsμ ((fun i ↦ (θ i : ℂ)) + fun _ ↦ ((Real.pi : ℝ) : ℂ)) (fun ν ↦ by
      simp only [Pi.add_apply, Complex.add_im, Complex.ofReal_im, add_zero, abs_zero]
      exact mul_nonneg hcs.le (Nat.cast_nonneg _))
  have hK : ∀ t ∈ Metric.ball (0 : ℂ) tx, ‖(coarseOperatorC (n := 2)
      (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ
      (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k)) (siteCast rfl x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
      (linkPhaseC qc ((fun l ↦ t * (ĉ c l : ℂ)) + C₀))
      (chamberSitePhase L k qc ((fun l ↦ t * (ĉ c l : ℂ)) + C₀)))⁻¹‖ ≤ 2 * g₁ := by
    intro t ht
    obtain ⟨hCu, hCn⟩ :=
      Matrix.isUnit_det_and_l2_opNorm_inv_le_of_l2_opNorm_inv_mul_sub_le hTu (HA θ t ht).2.1
    have e1 : ((1 : ℝ) : ℂ) • (fun l ↦ t * (ĉ c l : ℂ)) = fun l ↦ t * (ĉ c l : ℂ) := by
      rw [Complex.ofReal_one, one_smul]
    have hKt := (isUnit_det_and_l2_opNorm_inv_coarseOperatorC_seam_insertion_le ρ L k
      (L ^ m * chamberFlowSide L m T K k) ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
      (inv_ne_zero hLk') hqk0.ne' θ _ e2 C₀ (fun l ↦ t * (ĉ c l : ℂ)) rfl ((1 : ℝ) : ℂ) hCu
      (hCn.trans (mul_le_mul_of_nonneg_left (hTn.trans hg₁E) zero_le_two))).2
    rw [e1] at hKt
    exact hKt
  have h2g : 1 ≤ 2 * g₁ := by
    have h1 : 1 ≤ (1 - (L : ℝ)⁻¹)⁻¹ :=
      (one_le_inv₀ hbm).2 (by linarith only [inv_pos.2 hL0r])
    have h2 : 0 ≤ 4 / μm := div_nonneg (by norm_num) hμm0.le
    change 1 ≤ 2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm)
    linarith only [h1, h2]
  exact c10 hhop0 hhop0' hhop hhop' hcs hcs8 hcsμ hcsε hexpcs h146₁ hτ c θ sc cube α εv mc 𝓔 h𝓔
    A V hFg hE hζ hm hH hHb h𝒮r hS hK h2g hεB0 hϑ hϑh h𝔦 hcP hcε hd hz hψ hψ' hsmallB hCr hCK
    hcfl hg hs₂ hεB hwa hcκ0 hcκ hwt hVal hV hF hs₃ hcδ₁

end AbelianGauge
