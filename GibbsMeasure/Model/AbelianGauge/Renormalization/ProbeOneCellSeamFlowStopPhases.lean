/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellSeamFlowStop
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalPhasesTwistSeam

/-!
# The one-cell statement at the stop with the phases and charges of the photon segment

QED3.tex 31a47c5 prop:interacting-one-cell (l.18184–18216) at the stop level of the tuned
trajectory is used along the real segment `s W`, `W = H_k^ph A_θ - c_θ`, at the reference
`t ĉ + C₀`, `C₀ = c_θ + A_χ` (l.14879–14882, l.17416–17423). There the three phase premises and
the three charge premises of the one-cell statement follow from a sup bound of the probe and a
sup bound of `q W`.

* `AbelianGauge.exists_oneCellFreeLog_and_oneCellError_of_seam_photon_segment_flowStop`: the
  one-cell statement at the stop with those six premises discharged (REDUCTION on the rest).

## References

* QED3.tex 31a47c5: l.14711, l.14876–14882, l.14926, l.17340–17342, l.17416–17423,
  l.18184–18216.
-/

@[expose] public section

noncomputable section

open Finset Matrix ChamberDirac AffineSignedPerm LatticeGauge LatticeGauge.Abelian CubicalCell
open AbelianGauge.Extraction ExteriorAlgebra Filter Topology
open scoped NNReal ContDiff Matrix.Norms.L2Operator

namespace AbelianGauge

open SimpleGraph EuclideanSpace Polymer CubicalCochain

/-- **prop:interacting-one-cell at the stop of the tuned flow, with the phase and charge premises
of the photon segment discharged: a REDUCTION** (QED3.tex 31a47c5 l.18184–18216 along the segment
`s W`, `W = H_k^ph A_θ - c_θ`, at the reference `t ĉ + C₀`, `C₀ = c_θ + A_χ`, l.14879–14882,
l.17416–17423; the charges l.14876–14877, l.14926, `ε_B = e_* |𝒜⁰|_∞` l.14711). WEAKER than the
print, said first: everything said first in
`exists_oneCellFreeLog_and_oneCellError_of_seam_flowStop`, whose premises this statement keeps
except the six listed as discharged below; the phase bounds are taken at `ϑ = e^{|q| τ M}` and
`𝔦 = L^k |q| τ M` for a sup bound `M` of the probe `ĉ_c`, not calibrated to the print's
constants, and the support set of the charges is the whole block lattice, so no locality of the
charges is recorded. Here `q = q_{k_*}`, `k = k_*`, and `τ = e_*^{3ε}/(√h C_β)` is the radius of
the disc of marks of that statement. PREMISES, named first: in place of the six, `|ĉ_c| ≤ M` on
every link and `|q (Re H_k^ph A_θ - c_θ)| ≤ L^{-k} ε_B` on every link; the two scalar premises
of that statement on `ϑ` and `𝔦` are read at these values, `e^{|q| τ M} · hop ≤ 8` and
`L^k |q| τ M ≤ 1/4`; all its other premises stand. DISCHARGED: the support clause, the
bond-charge bound and the nested-phase bound of `i q W`
(`norm_charges_chamberPhotonField_sub_ofReal_le`), and the bond-phase bound and the two
block-phase bounds along the segment
(`norm_phases_chamberProbe_seam_chamberPhotonField_segment_le`). BINDER ORDER (read off the
statement): that of `exists_oneCellFreeLog_and_oneCellError_of_seam_flowStop` up to the photon
field `𝒜` (the name `W` of that statement is not bound here: it occurs only in the six
premises); then the implicit `C_r, c_fl, ε_B, M` and the weight; the domain and row premises;
`0 ≤ ε_B`; the two displayed inequalities; the probe bound; the field bound; then the
remaining premises of that statement in its order. Conclusion: verbatim that of
`exists_oneCellFreeLog_and_oneCellError_of_seam_flowStop`. -/
theorem exists_oneCellFreeLog_and_oneCellError_of_seam_photon_segment_flowStop {ρ : ℝ} (hρ : 0 < ρ)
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
    ∀ {Cr cfl εB M : ℝ}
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
    0 ≤ εB → Real.exp (|q (k₀ + 1)| * (tx * M)) * hop ≤ 8 →
    (L : ℝ) ^ (k₀ + 1) * |q (k₀ + 1)| * (tx * M) ≤ 1 / 4 →
    (∀ l, |ĉ c l| ≤ M) →
    (∀ l : LatticeLink (Fin 3 → ZMod
        (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))))) (Fin 3),
      |q (k₀ + 1) * ((𝒜 l).re - θ l.dir / (q (k₀ + 1) *
        ((L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))) : ℕ) : ℝ)))| ≤
          ((L ^ (k₀ + 1) : ℕ) : ℝ)⁻¹ * εB) →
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
  have H0 := exists_oneCellFreeLog_and_oneCellError_of_seam_flowStop hρ hρ1 L hL hL8 hL2400 hα0
    hα1 bE hbE hLfl hε hε200 hεα hαh0 hαh1
  refine H0.elim fun 𝒮 H1 ↦ ⟨𝒮, H1.1, ?_⟩
  refine H1.2.elim fun a H2 ↦ ⟨a, H2.1, fun κ hκ ↦ ?_⟩
  refine (H2.2 κ hκ).elim fun ē₀ H3 ↦ ⟨ē₀, H3.1, fun CF CPph γw hγw hCF κd hκd1 hκd2 ↦ ?_⟩
  refine (H3.2 CF CPph γw hγw hCF κd hκd1 hκd2).mono fun m Hm p0 ↦ ?_
  refine (Hm p0).elim fun ē H4 ↦ ⟨ē, H4.1, fun rf T K vK mbar cf hcharge hvK hr2 hscale h31 hT
    hK hcf hp0 hmbar hstop k₀ hks hlev hK2 hrs hm1 q hq αχ hαχ Cd hCd β z η r B hη hη1 hr hB hβ
    hβz hB₁ hB₂ hsep p v hp hpv h e Cβ D hh he hqk1 hes hash hCβ hD ĉ hĉ μm hμm0 hμm hcond
    hμ48 ↦ ?_⟩
  have H' := H4.2 rf T K vK mbar cf hcharge hvK hr2 hscale h31 hT hK hcf hp0 hmbar hstop k₀ hks
    hlev hK2 hrs hm1 q hq αχ hαχ Cd hCd β z η r B hη hη1 hr hB hβ hβz hB₁ hB₂ hsep p v hp hpv h
    e Cβ D hh he hqk1 hes hash hCβ hD ĉ hĉ μm hμm0 hμm hcond hμ48
  intro N₀ mj ej μ qc αc 𝔓X 𝔓 ℓ₀ tx g₁ pβ Cfr Bwr B₁
  refine ⟨H'.1, H'.2.1, H'.2.2.1, H'.2.2.2.1, H'.2.2.2.2.1, H'.2.2.2.2.2.1, H'.2.2.2.2.2.2.1,
    H'.2.2.2.2.2.2.2.1, H'.2.2.2.2.2.2.2.2.1, H'.2.2.2.2.2.2.2.2.2.1,
    H'.2.2.2.2.2.2.2.2.2.2.1, ?_⟩
  intro hop hop' cs hhop0 hhop0' hhop hhop' hcs hcs8 hcsμ hcsε hexpcs h146 hτ c gD θ εv A V sc
    cube mc 𝓔 h𝓔 Aθ C₀ y d d₀ dA 𝒜 Cr cfl εB M wt _ hAθ hH hHb hεB0 hϑh h𝔦 hĉM hqW hsmallB
    hCr hCK hcfl hg hs₂ hεB hwt hVal hV hF hs₃ hcδ
  have hph := norm_phases_chamberProbe_seam_chamberPhotonField_segment_le hL (k₀ + 1)
    (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))
    (T := L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))) rfl
    (q (k₀ + 1)) (fun _ ↦ Real.pi / q (k₀ + 1))
    (fun l : LatticeLink (Fin 3 → ZMod
        (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))))) (Fin 3) ↦
      θ l.dir / (q (k₀ + 1) *
        ((L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))) : ℕ) : ℝ)))
    Aθ hĉM tx
  have hch := norm_charges_chamberPhotonField_sub_ofReal_le hL (k₀ + 1)
    (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))
    (T := L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))) rfl
    (q (k₀ + 1))
    (fun l : LatticeLink (Fin 3 → ZMod
        (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))))) (Fin 3) ↦
      θ l.dir / (q (k₀ + 1) *
        ((L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))) : ℕ) : ℝ)))
    Aθ hεB0 hqW
  exact H'.2.2.2.2.2.2.2.2.2.2.2 hhop0 hhop0' hhop hhop' hcs hcs8 hcsμ hcsε hexpcs h146 hτ c
    θ εv A V hAθ hH hHb hεB0 (Real.exp_pos (|q (k₀ + 1)| * (tx * M))).le hϑh h𝔦 hch.1 hch.2.1
    hch.2.2 hph.1 hph.2.1 hph.2.2 hsmallB hCr hCK hcfl hg hs₂ hεB hwt hVal hV hF hs₃ hcδ

end AbelianGauge
