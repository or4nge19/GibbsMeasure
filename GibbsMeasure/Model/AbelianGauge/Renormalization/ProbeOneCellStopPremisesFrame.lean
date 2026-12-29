/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellSeamFlowStop
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellStopPremises

/-!
# The one-cell premises of the reference error at the radii of the print

QED3.tex 31a47c5 prop:interacting-one-cell (l.18185–18216) at the stop of the tuned flow, read at
the radii of eq:interacting-mark-radii (l.17920–17925): `t_x = e_*^{3ε}/(1 + √h C_β)`,
`t_x^+ = e_*^{3ε}/(√h C_β)`, `r = t_x/4`, and `R = 2r = t_x/2` (l.19297–19298). The free logarithm
`ℓ_0` of the one-cell statement is holomorphic on `|t| < t_x^+` and bounded by `B_0` on
`|t| ≤ t_x`; with `B_0 ≤ 1/4` (l.18191) this gives the premises of the stop form of
eq:interacting-Theta-bound on `ℓ_0` (l.18416), and the one-cell error is controlled on the circle
`|s| = R` from a continuous logarithm of the one-cell ratio.

* `AbelianGauge.exists_diffContOnCl_oneCellFreeLog_and_oneCellError_of_seam_flowStop`
* `AbelianGauge.markRadii_pos_and_radius_conditions`: the radii of the print meet the radius
  conditions of the stop identity, of the one-cell premises and of the stop form together.

## References

* QED3.tex 31a47c5: l.17920–17925, l.18185–18216, l.18416, l.19297–19298.
-/

@[expose] public section

noncomputable section

open Finset Matrix ChamberDirac AffineSignedPerm LatticeGauge LatticeGauge.Abelian CubicalCell
open AbelianGauge.Extraction ExteriorAlgebra Filter Topology
open scoped NNReal ContDiff Matrix.Norms.L2Operator

namespace AbelianGauge

open SimpleGraph EuclideanSpace Polymer CubicalCochain

/-- WEAKER THAN THE PRINT, said first: everything said first in
`exists_oneCellFreeLog_and_oneCellError_of_seam_flowStop` (its frame and its premises); the
free-log constant is that statement's bound `B_0 = C_fr e_*^{4ε} + B_wr + B_1` of `ℓ_0` on
`|t| ≤ t_x`, and `B_0 ≤ 1/4` (l.18191) is a premise; the one-cell part is stated for an abstract
logarithm `𝒢`, density `Y`, connection map `𝒞` and continuous logarithm `g`: the identification of
`Y_x ∘ 𝒞` with the stop density, of `g` with the one-cell logarithm and its bound
`|g - ℓ_0| ≤ M_1` (eq:interacting-one-cell-error l.18213–18215) are premises.
**The one-cell premises of the reference error at the radii of the print** (QED3.tex 31a47c5
prop:interacting-one-cell l.18185–18216 at eq:interacting-mark-radii l.17920–17925,
`t_x = e_*^{3ε}/(1 + √h C_β)`, `t_x^+ = e_*^{3ε}/(√h C_β)`, `r = t_x/4`, `R = 2r = t_x/2`,
l.18416, l.19297–19298), a REDUCTION. PREMISES, named first: `B_0 ≤ 1/4`; for the one-cell part,
`𝒢(·; x)` holomorphic on the open and continuous on the closed polydisc of radius `t_x/2`,
`Y_x(𝒞(t)) = Y_x(𝒞(0)) e^{𝒢(t; x)}` on the polydisc of radius `t_x`, `𝒢(0; x) = 0`, and
`g_{c,x}` a continuous logarithm of `s ↦ Y_x(𝒞(s e_c))/Y_x(𝒞(0))` on the disc of radius `t_x^+`
with `g_{c,x}(0) = 0` and `|g_{c,x} - ℓ_0(ĉ_{c₁})| ≤ M_1` there. CONCLUSION: for every cell `c`,
`ℓ_0(ĉ_c)` vanishes at `0` and is holomorphic on the disc of radius `t_x/2`, `e^{ℓ_0(ĉ_c)}` is
holomorphic on the disc of radius `4r = t_x` and continuous on its closure, and
`|e^{ℓ_0(ĉ_c)} - 1| ≤ 1/2` on the circle `|t| = t_x`; and for every cell `c₁`,
`s ↦ 𝒢(s e_c; x) - ℓ_0(ĉ_{c₁})(s)` is holomorphic on the disc of radius `R = t_x/2`, continuous
on its closure and bounded by `M_1` on the circle `|s| = R`. APPLICATION of
`exists_oneCellFreeLog_and_oneCellError_of_seam_flowStop` (the holomorphy of `ℓ_0` on the disc of
radius `t_x^+`, its bound on `|t| ≤ t_x`, `ℓ_0(0) = 0`),
`diffContOnCl_cexp_and_norm_cexp_sub_one_le_of_norm_le` and
`diffContOnCl_sub_and_norm_sub_le_of_exp_comp_eqOn`. BINDER ORDER: that of the first statement
up to `48 e_*^{2ε} ≤ μ_m`, its let-bound objects but `N_0`, then `t_x`, the premise `B_0 ≤ 1/4`,
the conjunction (the cell `c₁` and the abstract one-cell data in its second part). -/
theorem exists_diffContOnCl_oneCellFreeLog_and_oneCellError_of_seam_flowStop
    {ρ : ℝ} (hρ : 0 < ρ)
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
      (∀ j, j < (k₀ + 1) → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1))) →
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
    let tx₀ : ℝ := q (k₀ + 1) ^ (3 * ε) / (1 + √h * Cβ)
    Cfr * q (k₀ + 1) ^ (4 * ε) + Bwr + B₁ ≤ 1 / 4 →
    (∀ c : Fin 3 → ℕ, ℓ₀ (ĉ c) 0 = 0 ∧ DifferentiableOn ℂ (ℓ₀ (ĉ c)) (Metric.ball 0 (tx₀ / 2)) ∧
      DiffContOnCl ℂ (fun s ↦ Complex.exp (ℓ₀ (ĉ c) s)) (Metric.ball 0 (4 * (tx₀ / 4))) ∧
      ∀ z ∈ Metric.sphere (0 : ℂ) (4 * (tx₀ / 4)), ‖Complex.exp (ℓ₀ (ĉ c) z) - 1‖ ≤ 1 / 2) ∧
    ∀ (c₁ : Fin 3 → ℕ) {σ' Ω Cext : Type} [Finite σ'] [DecidableEq σ']
      {G : (σ' → ℂ) → Ω → ℂ} {Ωsf : Set Ω} {Y : Ω → Cext → ℂ} {𝒞 : (σ' → ℂ) → Cext}
      {g : σ' → Ω → ℂ → ℂ} {M₁ : ℝ},
      (∀ x ∈ Ωsf, DifferentiableOn ℂ (fun t ↦ G t x)
        (Set.univ.pi fun _ : σ' ↦ Metric.ball (0 : ℂ) (tx₀ / 2))) →
      (∀ x ∈ Ωsf, ContinuousOn (fun t ↦ G t x)
        (Set.univ.pi fun _ : σ' ↦ Metric.closedBall (0 : ℂ) (tx₀ / 2))) →
      (∀ x ∈ Ωsf, ∀ t : σ' → ℂ, (∀ i, ‖t i‖ < tx₀) →
        Y x (𝒞 t) = Y x (𝒞 0) * Complex.exp (G t x)) →
      (∀ x ∈ Ωsf, G 0 x = 0) →
      (∀ x ∈ Ωsf, ∀ c, ContinuousOn (g c x) (Metric.ball 0 tx)) →
      (∀ x ∈ Ωsf, ∀ c, Set.EqOn (Complex.exp ∘ g c x)
        (fun s ↦ Y x (𝒞 (Pi.single c s)) / Y x (𝒞 0)) (Metric.ball 0 tx)) →
      (∀ x ∈ Ωsf, ∀ c, g c x 0 = 0) →
      (∀ x ∈ Ωsf, ∀ c, ∀ s ∈ Metric.ball (0 : ℂ) tx, ‖g c x s - ℓ₀ (ĉ c₁) s‖ ≤ M₁) →
      (∀ x ∈ Ωsf, ∀ c, DiffContOnCl ℂ (fun s ↦ G (Pi.single c s) x - ℓ₀ (ĉ c₁) s)
          (Metric.ball 0 (tx₀ / 2))) ∧
        ∀ x ∈ Ωsf, ∀ c, ∀ z ∈ Metric.sphere (0 : ℂ) (tx₀ / 2),
          ‖G (Pi.single c z) x - ℓ₀ (ĉ c₁) z‖ ≤ M₁ := by
  obtain ⟨𝒮, h𝒮, a, ha, H⟩ := exists_oneCellFreeLog_and_oneCellError_of_seam_flowStop hρ hρ1 L
    hL hL8 hL2400 hα0 hα1 bE hbE hLfl hε hε200 hεα hαh0 hαh1
  refine ⟨𝒮, h𝒮, a, ha, fun κ hκ ↦ ?_⟩
  obtain ⟨ē₀, hē₀, H⟩ := H κ hκ
  refine ⟨ē₀, hē₀, fun CF CPph γw hγw hCF κd hκd1 hκd2 ↦
    (H CF CPph γw hγw hCF κd hκd1 hκd2).mono fun m Hm p0 ↦ ?_⟩
  obtain ⟨ē, hē, H⟩ := Hm p0
  refine ⟨ē, hē, fun rf T K vK mbar cf a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 k₀ hk₀ hlev b1 b2 b3
    q hq αχ hαχ Cd hCd β z η r B c1 c2 c3 c4 c5 c6 c7 c8 c9 p v d1 d2 h e Cβ D hh he e3 e4 e5
    hCβ e7 ĉ hĉ μm f1 f2 f3 f4 ↦ ?_⟩
  have H' := H rf T K vK mbar cf a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 k₀ hk₀ hlev b1 b2 b3 q hq αχ
    hαχ Cd hCd β z η r B c1 c2 c3 c4 c5 c6 c7 c8 c9 p v d1 d2 h e Cβ D hh he e3 e4 e5 hCβ e7 ĉ hĉ
    μm f1 f2 f3 f4
  intro mj ej μ qc αc 𝔓X 𝔓 ℓ₀ tx g₁ pβ Cfr Bwr B₁ tx₀ hB₀
  obtain ⟨hA, -, -, -, -, -, -, -, hBd, h0, -, -⟩ := H'
  have htx₀ : tx₀ = q (k₀ + 1) ^ (3 * ε) / (1 + √h * Cβ) := rfl
  have htxe : tx = q (k₀ + 1) ^ (3 * ε) / (√h * Cβ) := rfl
  have hq0 : 0 < q (k₀ + 1) := by
    rw [hq]
    exact Real.exp_pos _
  have hCβ0 : 0 < Cβ := by
    rw [hCβ]
    exact mul_pos (mul_pos (mul_pos two_pos (Real.sqrt_pos.2 hh))
      (add_pos_of_pos_of_nonneg (add_pos one_pos hh) (by positivity))) c4
  have hs0 : 0 < √h * Cβ := mul_pos (Real.sqrt_pos.2 hh) hCβ0
  have hqe : 0 < q (k₀ + 1) ^ (3 * ε) := Real.rpow_pos_of_pos hq0 _
  have htx0 : 0 < tx₀ := by
    rw [htx₀]
    exact div_pos hqe (add_pos_of_pos_of_nonneg one_pos hs0.le)
  have htx : tx₀ < tx := by
    rw [htx₀, htxe]
    exact div_lt_div_of_pos_left hqe hs0 (lt_one_add _)
  refine ⟨fun c ↦ ⟨h0 (ĉ c), ?_⟩, ?_⟩
  · exact diffContOnCl_cexp_and_norm_cexp_sub_one_le_of_norm_le (hA c) (hBd c) hB₀
      (by linarith) (by linarith) (by linarith)
  · intro c₁ σ' Ω Cext _ _ G Ωsf Y 𝒞 g M₁ hGa hGc hG hG0 hgc hge hg0 hgM
    exact diffContOnCl_sub_and_norm_sub_le_of_exp_comp_eqOn hGa hGc hG hG0
      (hA c₁).differentiableOn hgc hge hg0 hgM (by linarith) le_rfl (by linarith)


/-- NOT A WITNESS of an identity or of a bound, said first: a test of the radius premises only,
which shows that the radius conditions of
`exists_chargeCeiling_seamStop_chamberTerminalDensity_add_twist_eq_mul_tower_marks` (the
polydisc `|t_c| < t_x` with `t_x √h C_β ≤ e_*^{3ε}`), of
`diffContOnCl_cexp_and_norm_cexp_sub_one_le_of_norm_le` (at `ρ = t_x^+`, `ρ_1 = t_x`, `r = t_x/4`),
of `diffContOnCl_sub_and_norm_sub_le_of_exp_comp_eqOn` (at `R = t_x/2`, `ρ = t_x^+`) and of the
stop form of eq:interacting-Theta-bound (the Cauchy radius `0 < ρ_t < t_x/2` at `ρ_t = r`,
`0 < r`, `2r ≤ R`, `2r ≤ t_x/2`) hold together at the radii of the print, all of them positive;
no other premise of those statements is tested.
**The radii of the print meet the radius conditions of the reference error** (QED3.tex 31a47c5
eq:interacting-mark-radii l.17920–17925, `t_x = e_*^{3ε}/(1 + √h C_β)`,
`t_x^+ = e_*^{3ε}/(√h C_β)`, `r = t_x/4`; `R = t_x/2`, `R' = r`, l.19297–19298), for `e_* > 0`,
`h > 0` and `C_β > 0`. -/
theorem markRadii_pos_and_radius_conditions {es h Cβ ε : ℝ} (hes : 0 < es) (hh : 0 < h)
    (hCβ : 0 < Cβ) :
    let tx : ℝ := es ^ (3 * ε) / (1 + √h * Cβ)
    let txp : ℝ := es ^ (3 * ε) / (√h * Cβ)
    let r : ℝ := tx / 4
    let R : ℝ := tx / 2
    (0 < tx ∧ tx * (√h * Cβ) ≤ es ^ (3 * ε)) ∧
      (4 * r ≤ tx ∧ 4 * r < txp ∧ tx / 2 ≤ txp) ∧
      (0 < R ∧ R ≤ tx / 2 ∧ R < txp) ∧
      (0 < r ∧ r < tx / 2 ∧ 2 * r ≤ R ∧ 2 * r ≤ tx / 2) := by
  intro tx txp r R
  have hs : 0 < √h * Cβ := mul_pos (Real.sqrt_pos.2 hh) hCβ
  have hb : 0 < 1 + √h * Cβ := add_pos_of_pos_of_nonneg one_pos hs.le
  have hqe : 0 < es ^ (3 * ε) := Real.rpow_pos_of_pos hes _
  have htx : tx = es ^ (3 * ε) / (1 + √h * Cβ) := rfl
  have hr : r = tx / 4 := rfl
  have hR : R = tx / 2 := rfl
  have htxp : tx < txp := div_lt_div_of_pos_left hqe hs (lt_one_add _)
  have htx0 : 0 < tx := div_pos hqe hb
  have h1 : tx * (√h * Cβ) ≤ es ^ (3 * ε) := by
    rw [htx, div_mul_eq_mul_div, div_le_iff₀ hb]
    nlinarith
  exact ⟨⟨htx0, h1⟩, ⟨by linarith, by linarith, by linarith⟩,
    ⟨by linarith, by linarith, by linarith⟩, ⟨by linarith, by linarith, by linarith, by linarith⟩⟩

end AbelianGauge
