/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeReferenceThetaSeam
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeReferenceThetaSeamStop
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellStopPremisesFrame

/-!
# The reference error at the stop of the tuned flow

QED3.tex 31a47c5 thm:interacting-reference-error (l.19335–19345) bounds the centered mixed
derivative `Θ` through eq:interacting-Theta-bound. Its stop form takes as premises the stop
identity at the antiperiodic base and the premises of prop:interacting-one-cell (l.18185–18216) on
the free logarithm `ℓ_0`. Here the premises on `ℓ_0` are proved at the radii of
eq:interacting-mark-radii (l.17920–17925): `t_x = e_*^{3ε}/(1 + √h C_β)`, `r = t_x/4` and
`R = t_x/2` (l.19297–19298), first at a stop given by its stop identity (the initial mass, the
vacuum energy and the stop density binders), then at the stop of the tuned flow, where the stop
identity is proved.

* `AbelianGauge.exists_rpow_abs_centeredMixedDeriv_le_of_stopIdentity_flowStop`
* `AbelianGauge.exists_rpow_abs_centeredMixedDeriv_le_of_seam_flowStop`

## References

* QED3.tex 31a47c5: l.17920–17925, l.18185–18216, l.19297–19298, l.19335–19345.
-/

@[expose] public section

noncomputable section

universe v

open MeasureTheory ProbabilityTheory CubicalCochain CubicalCell AffineSignedPerm Matrix
  LatticeGauge LatticeGauge.Abelian
open Finset MvPolynomial SimpleGraph EuclideanSpace
open scoped ComplexOrder ContDiff Topology

namespace AbelianGauge

open Extraction Polymer

/-- WEAKER THAN THE PRINT, said first: everything said first in
`exists_rpow_abs_centeredMixedDeriv_le_of_seam_flowStop` but the stop of the tuned flow: the
trajectory is abstract, the initial mass `m_t`, the vacuum energy `ε^v` and the stop density
`Y_*` are binders, and the only fact read about them is the stop identity at the antiperiodic base
(thm:term-density l.14140–14152 at the marks, eq:interacting-terminal-ratio l.18095–18098), a
premise.
**thm:interacting-reference-error, eq:interacting-Theta-bound at a stop given by its stop
identity** (QED3.tex 31a47c5 l.19335–19345, at the radii of l.17920–17925, l.19297–19298), a
REDUCTION. PREMISES, named first: `S_hstop`, for every mark `t` on the polydisc of radius `t_x`,
every `θ` and every field `A` of the small set of radius `p_t` with zero directional mean,
`Y_*(A + c_θ; ∑_c t_c ĉ_c) = c(θ, A) Y(c_k (A + θ/(e_0 c_k N)))` with one factor `c(θ, A) ≠ 0`,
`Y` the iterated box density at the levels `(v + (i + 1) log L / 2)^{p_0}`, at the vacuum energy
`ε^v`, the fine charge `e_0`, the fine mass and the mass `m_t`, at the antiperiodic base
`a(t) + A_χ` (the form of the stop premise of
`exists_fermionThreshold_rpow_abs_centeredMixedDeriv_le_of_seamStop_of_scalarPart`); the premises
of `exists_rpow_abs_centeredMixedDeriv_le_of_seam_flowStop`. DISCHARGED: as there, but the stop
identity. BINDER ORDER: as that statement, with `∀ m_t ε^v Y_*` in the place of its three
let-bound objects and `S_hstop` after `p_t ≤ v^{p_s}`. Conclusion: as that statement. The tuned
flow is one instance (`exists_rpow_abs_centeredMixedDeriv_le_of_seam_flowStop`, whose stop
identity is `exists_chargeCeiling_seamStop_chamberTerminalDensity_add_twist_eq_mul_tower_marks`);
at the reference torus run from the top tuned pair, with a terminal mass `m_* ≠ 0`
(eq:rgfl-reference-terminal-input l.13807–13812), the stop identity is owed.
The premise on the logarithm of the terminal ratio (`hG`, the premise read as `Ystop (P θ A) (𝒞 t) =
Ystop (P θ A) (𝒞 0) * exp (G t (θ, A))`, prop:interacting-factor l.18094–18106) is asked only at `θ
∈ [-π, π]³`, the box of `Ω_sf`, which is all the proof reads (the premise is read at `x ∈ [-π, π]³ ×
{χ_* = 1}` in `twistAverage_div_eq_integral_cexp_of_stop` and at `x ∈ Ω_sf` in
`exists_rpow_abs_centeredMixedDeriv_le_of_stopIdentity_flowStop`); the premise at every `θ` gives it
by restriction.
JOINT WITNESS: its instance at the leaf's data is reached from
`forall_order_referenceRoot_le_leafData_of_stopRows` (ReferenceStopFieldJoinTheta) through
`exists_forall_order_referenceRoot_le_of_topPair_flowStop_of_compl_freeLog_box_mixed`, where the
frame's premises come from the carrier's statements at the leaf's data and the four named premises
of the join (owed; ruling 452 as ruling 473 applies it). -/
theorem exists_rpow_abs_centeredMixedDeriv_le_of_stopIdentity_flowStop
    {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ < 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL8 : 4 ^ 8 ≤ L)
    (hL2400 : 2400 ≤ (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400)) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (hbE : IsReflectionEigenbasis bE)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
    {ε : ℝ} (hε : 0 < ε) (hε200 : ε ≤ 1 / 200) (hεα : 1 - ε < α) {αh : ℝ} (hαh0 : 0 < αh)
    (hαh1 : αh < 1) :
    ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ a : ℝ, 0 ≤ a ∧ ∀ κ : ℝ, κ ≤ L * (κ - decay₀ - 1) →
      Polymer.sizeConst * Polymer.count₀ * L ^ 3 *
        Real.exp (-(L * (κ - Polymer.decay₀ - 1) - κ)) ≤ 1 / 2 →
      ∀ CF CPph γw : ℝ, 0 ≤ γw → 32 * a * Real.exp (27 * (κ + 2)) ≤ CF →
      ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
      ∀ p₀ : ℕ, ∀ᶠ m in Filter.atTop, ∀ ps : ℝ, ∃ ē : ℝ, 0 < ē ∧
      ∀ (rf T K : ℕ) (vK mbar cf : ℝ),
      (cf + 2) * Real.exp (-depthLogCharge L vK (K - stopLevel L m rf T K vK)) ^ ε ≤
        (1 - (L : ℝ) ^ (-ε / 2)) / 16 →
      15 ≤ vK → 2 ≤ rf → (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ rf < L) →
      (31 * L + 16 : ℝ) < vK ^ rf → depthSizeIndex L m rf T vK 0 ≤ 0 →
      stopDepth L m rf T vK < K → 61 * (sizeConst * count₀) ≤ cf → 1 ≤ p₀ → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m rf T K vK)) ≤ ē →
      ∀ k₀ : ℕ, k₀ + 1 = stopLevel L m rf T K vK →
      let k : ℕ := k₀ + 1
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
      ∀ F : Finset (Fin 3 → ℕ), (∀ c ∈ F, ∀ μ, c μ < 2 * L) →
      ∀ h e Cβ Dβ : ℝ, 0 < h → 0 < e → q (k₀ + 1) ≤ 1 → q (k₀ + 1) = e * √(η * ((L ^ (k₀ + 1) : ℕ) :
          ℝ)) →
      (η * ((L ^ (k₀ + 1) : ℕ) : ℝ) = h / L ∨ η * ((L ^ (k₀ + 1) : ℕ) : ℝ) = h / L ^ 2) →
      Cβ = 2 * √h * (1 + h + 3 * h ^ 2) * B → 2 * r + 4 ≤ Dβ →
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
    let txp : ℝ := q (k₀ + 1) ^ (3 * ε) / (√h * Cβ)
    let g₁ : ℝ := (1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm
    let pβ : ℝ := (Dβ / (η * ((L ^ (k₀ + 1) : ℕ) : ℝ)) + 2 * ((L ^ m : ℕ) : ℝ) + 4) ^ 3
    let Cfr : ℝ := 2592 * Cd * count₀ * Cβ ^ 2 *
      (((L ^ m : ℕ) : ℝ) ^ 2 * Dβ ^ 3 * ((L : ℝ) ^ 4 / h ^ 2) + 8 * ((L ^ m : ℕ) : ℝ) ^ 5 * h)
    let Bwr : ℝ := 16 * Real.exp 6 * Cd * ((L ^ m : ℕ) : ℝ) ^ 3 * count₀ * pβ *
      Real.exp (-((L * chamberFlowSide L m T K (k₀ + 1) : ℕ) : ℝ))
    let B₁ : ℝ := 16 * g₁ * (1328 * 𝒮 ^ 2) * pβ * q (k₀ + 1) ^ (2 * ε)
    let tx : ℝ := q (k₀ + 1) ^ (3 * ε) / (1 + √h * Cβ)
    let rt : ℝ := tx / 4
    let vt : ℝ := depthLogCharge L vK (K - k)
    ∀ (mt εv : ℝ)
      (Ystop : (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) →
        ℝ) → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
          (Fin 3) → ℂ) → ℂ),
    let P : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k)))
        (Fin 3) → ℝ) → LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k)))
        (Fin 3) → ℝ := fun θ A ↦ A +
          fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k)))
              (Fin 3) ↦ θ l.dir / (Real.exp (-depthLogCharge L vK (K - k)) *
                ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ))
    Cfr * q (k₀ + 1) ^ (4 * ε) + Bwr + B₁ ≤ 1 / 4 →
      28 ≤ p₀ * vt ^ (p₀ - 1) →
      ∀ (pt : ℝ),
      1 ≤ pt →
      pt ≤ depthLogCharge L vK (K - k) ^ ps →
      (∃ c : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k)))
        (Fin 3) → ℝ) → ℂ, (∀ θ A, c θ A ≠ 0) ∧ ∀ t : ↥F → ℂ, (∀ i, ‖t i‖ < tx) → ∀ θ : Fin 3 → ℝ, ∀
        A ∈ terminalSmall (Fin 3) (L * (L ^ m * chamberFlowSide L m T K k)) pt, dirMean A = 0 →
        Ystop (P θ A) (fun l ↦ ∑ u : ↥F, t u * (ĉ u l : ℂ)) = c θ A * towerFineDensity L
        chamberGamma (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ bE k (L * (L ^ m * chamberFlowSide L m
        T K k)) (fun j ↦ (vt + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀) εv (ej 0) (ρ / 2 * ∑ i,
        (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i + mj 0) mt ((fun l : LatticeLink (Fin 3 → ZMod
        (towerSize L (L * (L ^ m * chamberFlowSide L m T K k)) k)) (Fin 3) ↦ ∑ u : ↥F, t u * ((e⁻¹ *
        periodizedSource (fun _ ↦ towerSize L (L * (L ^ m * chamberFlowSide L m T K k)) k) η
        (referenceCellForm p η v β u) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) +
        chamberSeamField (towerSize L (L * (L ^ m * chamberFlowSide L m T K k)) k) fun _ ↦
        Real.pi / ej 0) (towerCurlScale L (Fin 3) k • (A + fun lt ↦ θ lt.dir / ((ej 0) *
        towerCurlScale L (Fin 3) k * ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ))))) →
      let Ωsf : Set ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m
        T K k))) (Fin 3) → ℝ)) := (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ
        terminalSmall (Fin 3) (L * (L ^ m * chamberFlowSide L m T K k)) pt
      ∀ (G : (↥F → ℂ) → (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T
        K k))) (Fin 3) → ℝ) → ℂ),
      (∀ t : ↥F → ℂ, (∀ i, ‖t i‖ < tx) → ∀ θ ∈ Set.univ.pi (fun _ : Fin 3 ↦ Set.Icc (-Real.pi)
          Real.pi), ∀ A ∈ terminalSmall (Fin 3) (L * (L ^ m *
        chamberFlowSide L m T K k)) pt, dirMean A = 0 → Ystop (P θ A) (fun l ↦ ∑ u : ↥F, t u * (ĉ u
        l : ℂ)) = Ystop (P θ A) (fun l ↦ ∑ u : ↥F, (0 : ↥F → ℂ) u * (ĉ u l : ℂ)) * Complex.exp (G t
        (θ, A))) →
      ∀ (Φ Rsf Lc : (↥F → ℂ) → ℂ),
      ∀ c₁ : Fin 3 → ℕ,
      ∀ (Bt M₁ κ₁ sκ ϖ ϖp ν : ℝ),
      ∀ (dd : ℕ),
      (∀ t : ↥F → ℂ, Rsf t = (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi, ((2 *
        Real.pi) ^ 3)⁻¹ • ∫ Fc in towerGood (Fin 3) L bE k (L * (L ^ m * chamberFlowSide L m T K k))
        (fun j ↦ (vt + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀) (towerCurlScale L (Fin 3) k * pt),
        fineWeight (ZMod.torusCast (towerSize L (L * (L ^ m * chamberFlowSide L m T K k)) k))
        chamberGamma (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ εv (ej 0) (ρ / 2 * ∑ i, (![6, 6 * √2, 6
        * √2, 6] : Fin 4 → ℝ) i + mj 0) mt ((fun lt ↦ ((towerTransversePotential (Fin 3) L k (L * (L
        ^ m * chamberFlowSide L m T K k)) Fc lt + θ lt.dir / ((ej 0) * (towerSize L (L * (L ^ m *
        chamberFlowSide L m T K k)) k : ℕ)) : ℝ) : ℂ)) + (fun l : LatticeLink (Fin 3 → ZMod
        (towerSize L (L * (L ^ m * chamberFlowSide L m T K k)) k)) (Fin 3) ↦ ∑ u : ↥F, t u * ((e⁻¹ *
        periodizedSource (fun _ ↦ towerSize L (L * (L ^ m * chamberFlowSide L m T K k)) k) η
        (referenceCellForm p η v β u) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))) ∂((stdGaussian
        (exactCurvatureSpace (Fin 3) (towerSize L (L * (L ^ m * chamberFlowSide L m T K k)) k))).map
        (exactCurvatureSpace (Fin 3) (towerSize L (L * (L ^ m * chamberFlowSide L m T K k))
        k)).subtypeL)) / (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi, ((2 *
        Real.pi) ^ 3)⁻¹ • ∫ Fc, fineWeight (ZMod.torusCast (towerSize L (L * (L ^ m *
        chamberFlowSide L m T K k)) k)) chamberGamma (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ εv (ej
        0) (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i + mj 0) mt (fun lt ↦
        ((towerTransversePotential (Fin 3) L k (L * (L ^ m * chamberFlowSide L m T K k)) Fc lt + θ
        lt.dir / ((ej 0) * (towerSize L (L * (L ^ m * chamberFlowSide L m T K k)) k : ℕ)) : ℝ) : ℂ))
        ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L (L * (L ^ m * chamberFlowSide L m T
        K k)) k))).map (exactCurvatureSpace (Fin 3) (towerSize L (L * (L ^ m * chamberFlowSide L m T
        K k)) k)).subtypeL))) →
      (∀ t ∈ Set.univ.pi fun _ : ↥F ↦ Metric.ball (0 : ℂ) (tx / 2), Φ t = Rsf t + Lc t) →
      DifferentiableOn ℂ Lc (Set.univ.pi fun _ : ↥F ↦ Metric.ball (0 : ℂ) (tx / 2)) →
      weightedCoeffNorm rt (∑ β ∈ Icc 0 (Finsupp.equivFunOnFinite.symm fun _ : ↥F ↦ 4), monomial β
        ((∑ n ∈ range (4 * Fintype.card ↥F + 1), ∑ vt : Fin n → ↥F, C (((n.factorial : ℂ))⁻¹ *
        iteratedFDeriv ℂ n Lc 0 (fun lt ↦ Pi.single (vt lt) 1)) * ∏ lt, X (vt lt)).coeff β)) ≤ ν ^
        Fintype.card ↥F →
      ∀ g : ↥F → (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K
        k))) (Fin 3) → ℝ) → ℂ → ℂ,
      (∀ x ∈ Ωsf, dirMean x.2 = 0 → ∀ c,
        ContinuousOn (g c x) (Metric.ball 0 txp)) →
      (∀ x ∈ Ωsf, dirMean x.2 = 0 → ∀ c,
        Set.EqOn (Complex.exp ∘ g c x) (fun s ↦ Ystop (P x.1 x.2) (fun l ↦ ∑ u : ↥F,
          (Pi.single c s : ↥F → ℂ) u * (ĉ u l : ℂ)) / Ystop (P x.1 x.2) (fun l ↦ ∑ u : ↥F,
          (0 : ↥F → ℂ) u * (ĉ u l : ℂ))) (Metric.ball 0 txp)) →
      (∀ x ∈ Ωsf, dirMean x.2 = 0 → ∀ c, g c x 0 = 0) →
      (∀ x ∈ Ωsf, dirMean x.2 = 0 → ∀ c,
        ∀ s ∈ Metric.ball (0 : ℂ) txp, ‖g c x s - ℓ₀ (ĉ c₁) s‖ ≤ M₁) →
      (∀ x ∈ Ωsf, dirMean x.2 ≠ 0 → ∀ c,
        DiffContOnCl ℂ (fun s ↦ G (Pi.single c s) x - ℓ₀ (ĉ c₁) s) (Metric.ball 0 (tx / 2))) →
      (∀ x ∈ Ωsf, dirMean x.2 ≠ 0 → ∀ c,
        ∀ z ∈ Metric.sphere (0 : ℂ) (tx / 2), ‖G (Pi.single c z) x - ℓ₀ (ĉ c₁) z‖ ≤ M₁) →
      ∀ (ψ : (↥F → ℝ) → ℝ),
      (∀ x : ↥F → ℝ, (∀ i, |x i| < tx / 2) → (ψ x : ℂ) = Φ fun i ↦ (x i : ℂ)) →
      ∀ (c₀ : ℝ),
      (c₀ : ℂ) = iteratedDeriv dd (fun sκ ↦ Complex.exp (ℓ₀ (ĉ c₁) sκ)) 0 →
      ∀ (cs : List ↥F),
      cs.Nodup →
      (∀ i, i ∈ cs) →
      DifferentiableOn ℂ Φ (Set.univ.pi fun _ : ↥F ↦ Metric.ball (0 : ℂ) (tx / 2)) →
      (∀ x ∈ Ωsf, DifferentiableOn ℂ (fun t ↦ G t x) (Set.univ.pi fun
        _ : ↥F ↦ Metric.ball (0 : ℂ) (tx / 2))) →
      (∀ x ∈ Ωsf, ContinuousOn (fun t ↦ G t x) (Set.univ.pi fun _ :
        ↥F ↦ Metric.closedBall (0 : ℂ) (tx / 2))) →
      (∀ t, Measurable fun x ↦ G t x) →
      (∀ x ∈ Ωsf, ∀ t : ↥F → ℂ, (∀ c, ‖t c‖ = rt) → ‖Complex.exp (G t
        x)‖ ≤ Bt) →
      (∀ x ∈ Ωsf, G 0 x = 0) →
      0 ≤ κ₁ →
      2 * M₁ ≤ κ₁ →
      κ₁ ≤ 1 →
      0 ≤ sκ →
      2 * ϖp ≤ κ₁ ^ Fintype.card ↥F →
      (Fintype.card ↥F : ℝ) * κ₁ ^ (1 - sκ) ≤ 1 / 2 →
      2 ≤ Fintype.card ↥F →
      0 ≤ ν →
      ν ≤ κ₁ ^ sκ →
      dd ≠ 0 →
      dd ≤ 4 →
      ∀ (D : (↥F → ℂ) → ℂ) (W : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
        chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → (↥F → ℂ) → ℂ) (d : ↥F → ↥F → ℝ) (αG ϑ₀ dsep qx
        CV h_G M Kpol rs CW : ℝ) (N : ℕ),
      ∀ (Mg Ng : Type v) [AddCommGroup Mg] [Module ℂ Mg] [AddCommGroup Ng] [Module ℂ Ng] (Ig Jg Pg
        Zg : Type v) [Fintype Ig] [LinearOrder Ig] [Fintype Jg] [LinearOrder Jg] [Fintype Zg]
        [DecidableEq Zg] (bM : Module.Basis Ig ℂ Mg) (bN : Module.Basis Jg ℂ Ng) (Hf : ((Fin 3 → ℝ)
        × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → (↥F
        → ℂ) → Mg →ₗ[ℂ] Ng) (gF : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
        chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → (↥F → ℂ) → Mg →ₗ[ℂ] Ng) (GF : ((Fin 3 → ℝ)
        × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F →
        ↥F → (↥F → ℂ) → Mg →ₗ[ℂ] Ng) (𝒳 : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
        chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → Finset Pg) (𝒳P : ((Fin 3 → ℝ) × (LatticeLink
        (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → Finset Pg) (E
        : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin
        3) → ℝ)) → Pg → (↥F → ℂ) → ExteriorAlgebra ℂ Mg) (DEf : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 →
        ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → Pg → (↥F → ℂ) →
        ExteriorAlgebra ℂ Mg) (DDEf : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
        chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → ↥F → Pg → (↥F → ℂ) → ExteriorAlgebra ℂ Mg)
        (Kc : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k)))
        (Fin 3) → ℝ)) → (↥F → ℂ) → Jg → Jg → ℂ) (supp : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L
        * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → Pg → Finset Ig) (dJ : ((Fin 3 → ℝ) ×
        (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → Jg →
        Jg → ℕ) (eX : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T
        K k))) (Fin 3) → ℝ)) → Pg → Jg → ℕ) (DX dM : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L *
        (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → Pg → ℝ) (dXP dPX : ((Fin 3 → ℝ) ×
        (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F →
        Pg → ℝ) (dP : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T
        K k))) (Fin 3) → ℝ)) → ↥F → Jg → ℕ) (Pz Qz : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L *
        (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → Finset Zg) (dZ : ((Fin 3 → ℝ) ×
        (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → Zg →
        Pg → ℝ) (π' : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T
        K k))) (Fin 3) → ℝ)) → Jg → Zg) (pos : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m
        * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → Ig → Fin 2 → Zg) (dY : ((Fin 3 → ℝ) ×
        (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → Zg →
        Zg → ℝ) (A₁f : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T
        K k))) (Fin 3) → ℝ)) → ↥F → (↥F → ℂ) → Jg → Jg → ℂ) (A₂f : ((Fin 3 → ℝ) × (LatticeLink (Fin
        3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → ↥F → (↥F → ℂ) → Jg
        → Jg → ℂ) (DVf : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m
        T K k))) (Fin 3) → ℝ)) → ↥F → (↥F → ℂ) → ExteriorAlgebra ℂ Ng) (DDVf : ((Fin 3 → ℝ) ×
        (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F →
        ↥F → (↥F → ℂ) → ExteriorAlgebra ℂ Ng) (dPs : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L *
        (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → Zg → ℕ) (d₀f : ((Fin 3 → ℝ) ×
        (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F →
        ↥F → ℝ) (Jr₁ : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T
        K k))) (Fin 3) → ℝ)) → ↥F → (↥F → ℂ) → Finset Jg) (Jr₂ : ((Fin 3 → ℝ) × (LatticeLink (Fin 3
        → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → ↥F → (↥F → ℂ) →
        Finset Jg) (hLc γF κV CK eV εV KV αV CH sF εc εc' C₁ : ℝ),
      (∀ t : ↥F → ℂ, D t = ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K k),
        accumulatedDeterminant (C := fun j ↦ Fin 3 → ZMod (L * chamberFlowSide L m T K j)) (A := fun
        j ↦ LatticeLink (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))) (Fin 3) →
        ℂ) (fun j ↦ connectedPolymers (L * chamberFlowSide L m T K j)) (fun j X ↦ if h :
        chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then (X.image (torusCoarse L
        (chamberFlowSide L m T K j))).map (siteCast h).toEmbedding else ∅) (fun j c ↦ if h :
        chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then (connectionScale L (L ^
        j) (L ^ m * chamberFlowSide L m T K j) ((fun l : LatticeLink (Fin 3 → ZMod (L * L ^ j * (L ^
        m * chamberFlowSide L m T K j))) (Fin 3) ↦ c (LatticeLink.congr (siteCast
        (outputSide_eq_of_eq_mul L j (L ^ m) h)) (Equiv.refl (Fin 3)) l)), 0)).1 else 0) (fun j ↦
        chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K j) j (mj j) (ej j) (αχ j)) k X
        (fun l ↦ ∑ c : ↥F, t c * (ĉ c l : ℂ))) →
      (∀ x ∈ Ωsf, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → G t x = D t
        + W x t - W x 0) →
      (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤
        tx / 2) → ‖iteratedFDeriv ℂ 2 (W x - (fun u ↦ ∑ X ∈ 𝒳 x, ExteriorAlgebra.algebraMapInv (E x
        X u))) t ![Pi.single c 1, Pi.single c' 1]‖ ≤ 2 * ExteriorAlgebra.treeSumNorm bN h_G (fun _ ↦
        1) (DDVf x c c' t) + 2 * αG * ExteriorAlgebra.treeSumNorm bN h_G
        (ExteriorAlgebra.setDistWeight ϑ₀ (dP x c)) (DVf x c t) * ExteriorAlgebra.treeRootNorm bN
        h_G (ExteriorAlgebra.setDistWeight ϑ₀ (dP x c')) (DVf x c' t) * Real.exp (-ϑ₀ * d c c')) →
      (∀ x ∈ Ωsf, ∀ X ∈ 𝒳 x, ∀ S, DifferentiableOn ℂ (fun u ↦
        bM.ExteriorAlgebra.repr (E x X u) S) (Set.univ.pi fun _ ↦ Metric.closedBall 0 tx)) →
      (∀ x ∈ Ωsf, ∀ X ∈ 𝒳 x, ∀ u ∈ Set.univ.pi (fun _ : ↥F ↦
        Metric.closedBall (0 : ℂ) tx), ExteriorAlgebra.weightedCoeffNorm bM (fun _ ↦ 5 * hLc * h_G)
        (E x X u) ≤ eV ^ (1 / 4 - 7 * εV) * Real.exp (-(κV * dM x X))) →
      (∀ x ∈ Ωsf, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x, ∀
        s, bM.ExteriorAlgebra.repr (E x X t) s ≠ 0 → s ⊆ supp x X) →
      (∀ x ∈ Ωsf, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x, ∀
        i ∈ supp x X, ∑ j, ‖bN.repr (Hf x t (bM i)) j‖ * Real.exp (ϑ₀ * eX x X j) ≤ hLc) →
      (∀ x ∈ Ωsf, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x, ∀
        i ∈ supp x X, ∀ j, ‖bN.repr (Hf x t (bM i)) j‖ * Real.exp (ϑ₀ * eX x X j) ≤ Real.exp (-(γF /
        4 * eX x X j)) * hLc) →
      (∀ x ∈ Ωsf, ∀ j, dJ x j j = 0) →
      (∀ x ∈ Ωsf, ∀ X ∈ 𝒳 x, ∀ i j, (dJ x i j : ℝ) ≤ eX x X i + DX x
        X + eX x X j) →
      (∀ x ∈ Ωsf, ∀ X ∈ 𝒳 x, 0 ≤ DX x X) →
      (∀ x ∈ Ωsf, ∀ X ∈ 𝒳 x, ϑ₀ * DX x X ≤ dM x X + 3) →
      (∀ x ∈ Ωsf, ∀ j, ∑ X ∈ 𝒳 x, Real.exp (-(γF / 4 * eX x X j)) *
        Real.exp (-((κV - 1) * dM x X)) ≤ 32 * KV) →
      (∀ x ∈ Ωsf, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) →
        ExteriorAlgebra.treeRootNorm bN h_G (ExteriorAlgebra.diamWeight ϑ₀ (dJ x)) (∑ j, ∑ j', Kc x
        t j j' • (ExteriorAlgebra.ι ℂ (bN j) * ExteriorAlgebra.ι ℂ (bN j'))) ≤ 4 * h_G ^ 2 * CK * eV
        ^ (2 * εV)) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, 𝒳P x c ⊆ 𝒳 x) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀
        X ∈ 𝒳 x, X ∉ 𝒳P x c → DEf x c X t = 0) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀
        X ∈ 𝒳P x c, ∀ s, bM.ExteriorAlgebra.repr (DEf x c X t) s ≠ 0 → s ⊆ supp x X) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ X ∈ 𝒳P x c, ∀ j, (dP x c j : ℝ) ≤ DX x
        X + eX x X j) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∑ X ∈ 𝒳P x c, Real.exp (-((κV - 1) * dM
        x X)) ≤ KV * pβ) →
      (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤
        tx / 2) → ∀ᶠ w in 𝓝 (t c'), ∀ j j', HasDerivAt (fun z ↦ Kc x (Function.update
        (Function.update t c' w) c z) j j') (A₁f x c (Function.update t c' w) j j') (t c)) →
      (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤
        tx / 2) → ∀ᶠ w in 𝓝 (t c'), ∀ i j, HasDerivAt (fun z ↦ bN.repr (Hf x (Function.update
        (Function.update t c' w) c z) (bM i)) j) (bN.repr (gF x c (Function.update t c' w) (bM i))
        j) (t c)) →
      (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤
        tx / 2) → ∀ᶠ w in 𝓝 (t c'), ∀ S, HasDerivAt (fun z ↦ bN.ExteriorAlgebra.repr (-(∑ j, ∑ j',
        Kc x (Function.update (Function.update t c' w) c z) j j' • (ExteriorAlgebra.ι ℂ (bN j) *
        ExteriorAlgebra.ι ℂ (bN j'))) + ∑ X ∈ 𝒳 x, ExteriorAlgebra.map (Hf x (Function.update
        (Function.update t c' w) c z)) (E x X (Function.update (Function.update t c' w) c z)) -
        algebraMap ℂ (ExteriorAlgebra ℂ Ng) (∑ X ∈ 𝒳 x, ExteriorAlgebra.algebraMapInv (E x X
        (Function.update (Function.update t c' w) c z)))) S) (bN.ExteriorAlgebra.repr (DVf x c
        (Function.update t c' w)) S) (t c)) →
      (∀ x ∈ Ωsf, ∀ ξ y, 0 ≤ dY x ξ y) →
      (∀ x ∈ Ωsf, ∀ ξ y z, dY x ξ z ≤ dY x ξ y + dY x y z) →
      (∀ x ∈ Ωsf, ∀ ξ, ∑ y, Real.exp (-(γF / 2 * dY x ξ y)) ≤ sF) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀
        X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀ y', ∑ j ∈ univ.filter (fun j ↦ π' x j = y'), ‖bN.repr (gF x c t
        (bM i)) j‖ ≤ CH * εc * ∑ k, ∑ z ∈ Pz x c, Real.exp (-(γF * dY x (pos x i k) z)) * Real.exp
        (-(γF * dY x z y'))) →
      (∀ x ∈ Ωsf, ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀ k j, (eX x X j : ℝ) ≤
        dY x (pos x i k) (π' x j)) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀ k, ∀ z ∈ Pz
        x c, dXP x c X ≤ dY x (pos x i k) z + (M + 1)) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀ k, ∀ z ∈ Pz
        x c, dZ x z X ≤ dY x (pos x i k) z) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ X ∈ 𝒳 x, ∀ j, (dP x c j : ℝ) ≤ DX x X
        + dXP x c X + eX x X j) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ X ∈ 𝒳 x, 0 ≤ dXP x c X) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ z ∈ Pz x c, ∑ X ∈ 𝒳 x, Real.exp (-(γF
        / 2 * dZ x z X)) * Real.exp (-((κV - 1) * dM x X)) ≤ 32 * KV) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ((Pz x c).card : ℝ) ≤ pβ) →
      (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤
        tx / 2) → ∀ j j', HasDerivAt (fun w ↦ A₁f x c (Function.update t c' w) j j') (A₂f x c c' t j
        j') (t c')) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀
        i j, HasDerivAt (fun w ↦ bN.repr (Hf x (Function.update t c w) (bM i)) j) (bN.repr (gF x c t
        (bM i)) j) (t c)) →
      (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤
        tx / 2) → ∀ i j, HasDerivAt (fun w ↦ bN.repr (gF x c (Function.update t c' w) (bM i)) j)
        (bN.repr (GF x c c' t (bM i)) j) (t c')) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀
        X ∈ 𝒳 x, ∀ S, HasDerivAt (fun w ↦ bM.ExteriorAlgebra.repr (E x X (Function.update t c w)) S)
        (bM.ExteriorAlgebra.repr (DEf x c X t) S) (t c)) →
      (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤
        tx / 2) → ∀ X ∈ 𝒳 x, ∀ S, HasDerivAt (fun w ↦ bM.ExteriorAlgebra.repr (DEf x c X
        (Function.update t c' w)) S) (bM.ExteriorAlgebra.repr (DDEf x c c' X t) S) (t c')) →
      (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤
        tx / 2) → ∀ S, HasDerivAt (fun w ↦ bN.ExteriorAlgebra.repr (DVf x c (Function.update t c'
        w)) S) (bN.ExteriorAlgebra.repr (DDVf x c c' t) S) (t c')) →
      (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤
        tx / 2) → ∀ X ∈ 𝒳 x, X ∉ 𝒳P x c ∨ X ∉ 𝒳P x c' → DDEf x c c' X t = 0) →
      (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤
        tx / 2) → ∀ X ∈ 𝒳P x c, ∀ s, bM.ExteriorAlgebra.repr (DDEf x c c' X t) s ≠ 0 → s ⊆ supp x X)
        →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ X ∈ 𝒳P x c, dPX x c X = 0) →
      (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤
        tx / 2) → ∀ z ∈ Metric.closedBall (t c') (tx / 2), ∀ X ∈ 𝒳 x, ∀ S, HasDerivAt (fun w ↦
        bM.ExteriorAlgebra.repr (E x X (Function.update (Function.update t c' z) c w)) S)
        (bM.ExteriorAlgebra.repr (DEf x c X (Function.update t c' z)) S) (t c)) →
      (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤
        tx / 2) → ∀ X ∈ 𝒳 x, ∀ S, DifferentiableOn ℂ (fun z ↦ bM.ExteriorAlgebra.repr (DEf x c X
        (Function.update t c' z)) S) (Metric.closedBall (t c') (tx / 2))) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀
        X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀ y', ∑ j ∈ univ.filter (fun j ↦ π' x j = y'), ‖bN.repr (gF x c t
        (bM i)) j‖ ≤ CH * εc' * ∑ k, ∑ z ∈ Pz x c, Real.exp (-(γF * dY x (pos x i k) z)) * Real.exp
        (-(γF * dY x z y'))) →
      (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤
        tx / 2) → ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀ y', ∑ j ∈ univ.filter (fun j ↦ π' x j = y'), ‖bN.repr
        (GF x c c' t (bM i)) j‖ ≤ CH ^ 2 * εc * εc' * ∑ k, ∑ z ∈ Pz x c, ∑ z' ∈ Pz x c', (Real.exp
        (-(γF * dY x (pos x i k) z)) * Real.exp (-(γF * dY x z z')) * Real.exp (-(γF * dY x z' y'))
        + Real.exp (-(γF * dY x (pos x i k) z')) * Real.exp (-(γF * dY x z' z)) * Real.exp (-(γF *
        dY x z y')))) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀ k, ∀ z ∈ Pz
        x c, dPX x c X ≤ dY x (pos x i k) z) →
      (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ z ∈ Pz x c, ∀ z' ∈ Pz x
        c', d₀f x c c' ≤ dY x z z' ∧ d₀f x c c' ≤ dY x z' z) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ X ∈ 𝒳 x, ∃ z ∈ Pz x c, dZ x z X ≤ dPX
        x c X) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ X ∈ 𝒳 x, 0 ≤ dPX x c X) →
      (∀ x ∈ Ωsf, ∀ X ∈ 𝒳 x, 0 ≤ dM x X) →
      (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ X ∈ 𝒳 x, d₀f x c c' ≤ dPX
        x c X + dPX x c' X + M * dM x X + 2 * M + 2) →
      (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → dsep - 2 * M - 2 ≤ d₀f x c
        c') →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ z ∈ Pz x c, ∑ X ∈ 𝒳 x, Real.exp (-(γF
        / 4 * dZ x z X)) * Real.exp (-((κV - 1) * dM x X)) ≤ 32 * KV) →
      (∀ x ∈ Ωsf, ∀ ξ y, dY x ξ y = dY x y ξ) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀
        j j', A₁f x c t j j' ≠ 0 → j ∈ Jr₁ x c t) →
      (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤
        tx / 2) → ∀ j j', A₂f x c c' t j j' ≠ 0 → j ∈ Jr₂ x c c' t) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀
        y, (((Jr₁ x c t).filter fun j ↦ π' x j = y).card : ℝ) ≤ 4) →
      (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤
        tx / 2) → ∀ y, (((Jr₂ x c c' t).filter fun j ↦ π' x j = y).card : ℝ) ≤ 4) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ j, dP x c j = dPs x c (π' x j)) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ y, ∀ z ∈ Qz x c, (dPs x c y : ℝ) ≤ dY
        x y z) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀
        j y', ∑ j' ∈ univ.filter (fun j' ↦ π' x j' = y'), ‖A₁f x c t j j'‖ ≤ C₁ * εc * ∑ z ∈ Qz x c,
        Real.exp (-(γF * dY x (π' x j) z)) * Real.exp (-(γF * dY x z y'))) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀
        j' y, ∑ j ∈ univ.filter (fun j ↦ π' x j = y), ‖A₁f x c t j j'‖ ≤ C₁ * εc * ∑ z ∈ Qz x c,
        Real.exp (-(γF * dY x y z)) * Real.exp (-(γF * dY x z (π' x j')))) →
      (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤
        tx / 2) → ∀ j y', ∑ j' ∈ univ.filter (fun j' ↦ π' x j' = y'), ‖A₂f x c c' t j j'‖ ≤ CH ^ 2 *
        εc * εc' * ∑ z ∈ Qz x c, ∑ z' ∈ Qz x c', (Real.exp (-(γF * dY x (π' x j) z)) * Real.exp
        (-(γF * dY x z z')) * Real.exp (-(γF * dY x z' y')) + Real.exp (-(γF * dY x (π' x j) z')) *
        Real.exp (-(γF * dY x z' z)) * Real.exp (-(γF * dY x z y')))) →
      (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ z ∈ Qz x c, ∀ z' ∈ Qz x
        c', dsep ≤ dY x z z') →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ((Qz x c).card : ℝ) ≤ pβ) →
      (∀ x ∈ Ωsf, AnalyticOnNhd ℂ (W x) (Set.univ.pi fun _ : ↥F ↦
        Metric.ball (0 : ℂ) tx)) →
      qx = 2 / tx → (∀ c c', c ≠ c' → dsep ≤ d c c') →
      0 ≤ αG → 0 ≤ ϑ₀ → 0 ≤ CV →
      decay₀ + 2 ≤ κ → ϑ₀ * ((L ^ m : ℕ) : ℝ) ≤ 2 →
      3 * ((L ^ m : ℕ) : ℝ) ≤ ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ) / (8 * L) - 1 →
      M = ((L ^ m : ℕ) : ℝ) → Kpol = count₀ → rs = ((L * chamberFlowSide L m T K k : ℕ) : ℝ) →
      dsep = M * rs / (8 * L) - 1 →
      Fintype.card ↥F ≤ N →
      CW = 3 * CV * h_G ^ 2 + 2 * αG * CV ^ 2 * h_G ^ 4 + 4 * Real.exp 6 * Cd * M ^ 3 * Kpol →
      ϖ = 2 ^ N * CW * pβ * Real.exp (-ϑ₀ * (dsep - 4 * M - 6)) →
      ϖp = 2 ^ N * CW * pβ * Real.exp (-ϑ₀ * (M * rs / (8 * L) - 4 * M - 7)) →
      5 * hLc * h_G ≤ eV ^ (-1 / 4 + εV) →
      (4 + M ^ 3 / 2) * eV ^ εV ≤ 1 →
      αV * (4 * h_G ^ 2 * CK * eV ^ (2 * εV) + 650 * KV * eV ^ (1 / 4 - 7 * εV)) ≤ 1 / 2 →
      6 * M + 8 ≤ dsep →
      sF = (24 / γF) ^ 3 →
      CV = 10 ^ 3 * CH ^ 2 * sF ^ 4 * KV →
      1 ≤ hLc →
      1 ≤ h_G →
      0 < γF →
      γF ≤ 1 →
      1 ≤ KV →
      0 < eV →
      ϑ₀ ≤ γF / 8 →
      ϑ₀ * M ≤ 1 →
      0 ≤ εc →
      0 ≤ CK →
      εc ≤ qx →
      eV ^ (1 / 4 - 7 * εV) ≤ 1 / 8 →
      CK ≤ CH * sF ^ 2 →
      2 ≤ CH →
      0 ≤ εc' →
      εc' ≤ qx →
      0 ≤ C₁ →
      C₁ * sF ^ 2 ≤ CK →
    |ProbabilityTheory.centeredMixedDeriv dd c₀ cs ψ| ^ (1 / (Fintype.card ↥F : ℝ)) ≤
        (dd.factorial : ℝ) / rt ^ dd * (2 * Real.exp 1 * κ₁ ^ sκ + ν) ∧
      (dd.factorial : ℝ) / rt ^ dd * (2 * Real.exp 1 * κ₁ ^ sκ + ν) ≤
        8 * (dd.factorial : ℝ) / rt ^ dd * κ₁ ^ sκ := by
  have hL1 : 1 < L := lt_of_lt_of_le (by norm_num) hL8
  have hL5 : 5 ≤ L := le_trans (by norm_num) hL8
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hL1r : (1 : ℝ) ≤ L := Nat.one_le_cast.2 hL1.le
  have H1 :=
    exists_diffContOnCl_oneCellFreeLog_and_oneCellError_of_seam_flowStop hρ hρ1.le L hL hL8
      hL2400 hα0 hα1 bE hbE hLfl hε hε200 hεα hαh0 hαh1
  refine H1.elim fun 𝒮 H1 ↦ ?_
  have h𝒮 := H1.1
  refine H1.2.elim fun a₁ H1 ↦ ?_
  have ha₁ := H1.1
  replace H1 := H1.2
  have H2 :=
    exists_fermionThreshold_rpow_abs_centeredMixedDeriv_le_of_seamStop_of_scalarPart hρ hρ1.le L
      hL hL5 hε (by linarith only [hε200]) hαh0 hαh1
  refine H2.elim fun a₂ H2 ↦ ?_
  replace H2 := H2.2
  refine ⟨𝒮, h𝒮, max a₁ a₂, le_max_of_le_left ha₁, fun κ hκ1 hκ2 CF CPph γw hγw hCF κd hκd1 hκd2
    p₀ ↦ ?_⟩
  refine (H1 κ hκ1).elim fun _ H1 ↦ ?_
  replace H1 := H1.2
  refine (H2 κ hκ1 hκ2).elim fun ē₂ H2 ↦ ?_
  have hē₂ := H2.1
  replace H2 := H2.2
  have hx0 : (0 : ℝ) ≤ Real.exp (27 * (κ + 2)) := (Real.exp_pos _).le
  have hCF1 : 32 * a₁ * Real.exp (27 * (κ + 2)) ≤ CF :=
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left a₁ a₂)
      (by norm_num)) hx0) hCF
  have hCF2 : 32 * a₂ * Real.exp (27 * (κ + 2)) ≤ CF :=
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right a₁ a₂)
      (by norm_num)) hx0) hCF
  have hT : Filter.Tendsto (fun n : ℕ ↦ (L : ℝ) ^ n) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 hL1)
  have hev := ((H1 CF CPph γw hγw hCF1 κd hκd1 hκd2).and
    (Filter.eventually_ge_atTop 3)).and
    (hT.eventually_ge_atTop (fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a₂ (κ + 2)))
  refine hev.mono fun m hm ↦ ?_
  have Hm1 := hm.1.1
  have hm3 := hm.1.2
  have hmF := hm.2
  have hm0 : m ≠ 0 := by omega
  have hoddM : Odd (L ^ m / L) := by
    have h := Nat.pow_div (show 1 ≤ m by omega) (NeZero.pos L)
    rw [pow_one] at h
    rw [h]
    exact hL.pow
  have h4M : 4 * L < L ^ m := by
    have h25 : 25 * L ≤ L ^ 3 := by
      calc 25 * L = 5 * 5 * L := by norm_num
        _ ≤ L * L * L := Nat.mul_le_mul (Nat.mul_le_mul hL5 hL5) le_rfl
        _ = L ^ 3 := by ring
    have h3m : L ^ 3 ≤ L ^ m := Nat.pow_le_pow_right (NeZero.pos L) hm3
    omega
  have hthr : fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a₂ (κ + 2) ≤
      ((L ^ m : ℕ) : ℝ) := by
    rw [Nat.cast_pow]
    exact hmF
  intro ps
  refine (Hm1 (p₀ : ℝ)).elim fun ē₁ H4 ↦ ?_
  have hē₁ := H4.1
  replace H4 := H4.2
  refine ⟨min ē₁ ē₂, lt_min hē₁ hē₂, ?_⟩
  intro rf T K vK mbar cf a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 k₀ hk₀ k b1 b2 b3 b4 q hqv αχ hαχ Cd
    hCd β z η r B c1 c2 c3 c4 c5 c6 c7 c8 c9 p v d1 d2 F hF h e Cβ Dβ hh he e3 e4 e5 hCβ e7 ĉ hĉ μm
    f1 f2 f3 f4 mj ej μ qc αc 𝔓X 𝔓 ℓ₀ txp g₁ pβ Cfr Bwr B₁ tx rt vt mt εv Ystop P hB₀ h28 pt hpt1
    hpt S_hstop Ωsf
  have hkK : k₀ + 1 ≤ K := by
    have hsl := stopLevel_eq hL1 (by linarith only [a2]) a4 a6 a7
    rw [hk₀, hsl.1]
    exact Nat.sub_le _ _
  have hqpos : ∀ i, 0 < q i := fun i ↦ by
    rw [hqv i]
    exact Real.exp_pos _
  have hqk : q (k₀ + 1) ≤ min ē₁ ē₂ := by
    rw [hqv, hk₀]
    exact a11
  have hCβ0 : 0 < Cβ := by
    rw [hCβ]
    exact mul_pos (mul_pos (mul_pos two_pos (Real.sqrt_pos.2 hh))
      (add_pos_of_pos_of_nonneg (add_pos one_pos hh) (by positivity))) c4
  have hs0 : 0 < √h * Cβ := mul_pos (Real.sqrt_pos.2 hh) hCβ0
  have xmr := (markRadii_pos_and_radius_conditions (ε := ε) (hqpos (k₀ + 1)) hh hCβ0).1
  have xtx' : 0 < tx := xmr.1
  have xrad1 : tx * (√h * Cβ) ≤ q (k₀ + 1) ^ (3 * ε) := xmr.2
  have hrt : rt = tx / 4 := rfl
  have xτ0 : 0 ≤ tx / 2 := (half_pos xtx').le
  have xrt0 : 0 < rt := div_pos xtx' four_pos
  have xrtx : rt < tx / 2 := by
    rw [hrt]
    linarith only [xtx']
  have xrR : 2 * rt ≤ tx / 2 := by
    rw [hrt]
    linarith only [xtx']
  have xpoly : tx / 2 * (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B)) < q (k₀ + 1) ^ (3 * ε) := by
    rw [← hCβ]
    have h1 : 0 < tx * (√h * Cβ) := mul_pos xtx' hs0
    linarith only [xrad1, h1]
  have xηh : η * ((L ^ (k₀ + 1) : ℕ) : ℝ) ≤ h := by
    rcases e5 with e5 | e5 <;> rw [e5]
    · exact div_le_self hh.le hL1r
    · exact div_le_self hh.le (one_le_pow₀ hL1r)
  have xesh : q (k₀ + 1) ≤ e * √h := by
    rw [e4]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt xηh) he.le
  have xej : ∀ j < k, ej j * (L : ℝ) ^ (((k - j : ℕ) : ℝ) / 2) = q (k₀ + 1) := by
    intro j hj
    have hj' : j < k₀ + 1 := hj
    change q j * (L : ℝ) ^ (((k₀ + 1 - j : ℕ) : ℝ) / 2) = q (k₀ + 1)
    rw [hqv j, hqv (k₀ + 1), Real.rpow_def_of_pos hL0, ← Real.exp_add]
    congr 1
    simp only [depthLogCharge]
    rw [Nat.cast_sub (hj'.le.trans hkK), Nat.cast_sub hkK, Nat.cast_sub hj'.le]
    push_cast
    ring
  have xdata : ∀ j < k, 0 ≤ mj j ∧ mj j ≤ 1 / (L ^ j : ℕ) ∧ 0 < ej j ∧ ej j ≤ ē₂ ∧
      ∀ I, Complex.exp (Complex.I * ej j * αχ j I) ^ 2 = 1 := by
    intro j hj
    have hj' : j < k₀ + 1 := hj
    have hm0 : 0 < depthMass L mbar K := depthMass_pos hL1 a10 K
    have hqj : q j ≤ q (k₀ + 1) := by
      have h2 : (1 : ℝ) ≤ (L : ℝ) ^ (((k - j : ℕ) : ℝ) / 2) :=
        Real.one_le_rpow hL1r (by positivity)
      calc q j ≤ q j * (L : ℝ) ^ (((k - j : ℕ) : ℝ) / 2) :=
            le_mul_of_one_le_right (hqpos j).le h2
        _ = q (k₀ + 1) := xej j hj
    refine ⟨hm0.le, ?_, hqpos j,
      hqj.trans (hqk.trans (min_le_right _ _)), fun I ↦ ?_⟩
    · change depthMass L mbar K ≤ 1 / ((L ^ j : ℕ) : ℝ)
      rw [Nat.cast_pow, le_div_iff₀ (pow_pos hL0 j), mul_comm]
      exact b4 j hj'.le
    · rw [hαχ j]
      have hne : ((q j : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hqpos j).ne'
      have hpi : ((q j : ℝ) : ℂ) * ((Real.pi : ℂ) / (q j : ℂ)) = Real.pi := by field_simp
      have hexp : Complex.exp (Complex.I * (q j : ℂ) * ((Real.pi / q j : ℝ) : ℂ)) = -1 := by
        rw [Complex.ofReal_div, mul_assoc, hpi, mul_comm]
        exact Complex.exp_pi_mul_I
      change Complex.exp (Complex.I * (q j : ℂ) * ((Real.pi / q j : ℝ) : ℂ)) ^ 2 = 1
      rw [hexp]
      norm_num
  have xvt : 3 ≤ vt := by
    change 3 ≤ depthLogCharge L vK (K - (k₀ + 1))
    simp only [depthLogCharge]
    have h1 : (0 : ℝ) ≤ ((K - (k₀ + 1) : ℕ) : ℝ) / 2 * Real.log L :=
      mul_nonneg (by positivity) (Real.log_nonneg hL1r)
    linarith only [h1, a2]
  have xH4 := H4 rf T K vK mbar cf a1 a2 a3 a4 a5 a6 a7 a8 (Nat.one_le_cast.2 a9) a10
    (a11.trans (min_le_left _ _)) k₀ hk₀ b1 b2 b3 b4 q hqv αχ hαχ Cd
    hCd β z η r B c1 c2 c3 c4 c5 c6 c7 c8 c9 p v d1 d2 h e Cβ Dβ hh he e3 e4 e5 hCβ e7 ĉ hĉ μm f1
    f2 f3 f4 hB₀
  have xℓ := xH4.1
  have xii := xH4.2
  intro G S_hG Φ Rsf Lc c₁ Bt M₁ κ₁ sκ ϖ ϖp ν dd S_hRsf S_hΦ S_hLa S_hL4 g hgc hge hg0 hgM hw1 hw1M
    ψ S_hψ c₀ S_hc₀ cs S_hcs S_hcsu S_hΦa S_hGa S_hGc S_hGm S_hGb S_hG0 S_hκ0 S_hM₁ S_hκ1 S_hs0
    S_hjet S_hNκ S_hN2 S_hν S_hνκ S_hd0 S_hd4 D W d αG ϑ₀ dsep qx CV h_G M Kpol rs CW N Mg Ng _ _ _
    _ Ig Jg Pg Zg _ _ _ _ _ _ bM bN Hf gF GF 𝒳 𝒳P E DEf DDEf Kc supp dJ eX DX dM dXP dPX dP Pz Qz dZ
    π' pos dY A₁f A₂f DVf DDVf dPs d₀f Jr₁ Jr₂ hLc γF κV CK eV εV KV αV CH sF εc εc' C₁ hD hrep
    hmixed B_hEan B_hE B_hsupp B_hleg B_hfix B_hd0 B_hd B_hDX B_hdiam B_hpol B_hQ B_h𝒳c B_hloc
    B_hsuppD B_hmeet B_hcount B_hK B_hF B_hDV B_hdY0 B_hdYtri B_hsumY B_hmaj B_heX B_hXP B_hdZ
    B_hcmp B_hdXP B_hpolD B_hPc B_hdA₁ B_hF' B_hG' B_hDE' B_hDDE B_hdDV B_hlocDD B_hsuppDD B_h𝒳c₁
    B_hDEb B_hDEd B_hmaj' B_hmajM B_hd₁ B_hd₀ B_hd₁Z B_hd₁0 B_hdM0 B_htri B_hd₀sep B_hpol₁ B_hdYs
    B_hJr₁ B_hJr₂ B_hfib₁ B_hfib₂ B_hdPs B_hdPz B_hrow₁ B_hcol₁ B_hrow₂ B_hsepQ B_hQc hW hq hsep hαG
    hϑ₀ hCV hκ2 hϑL h3 hM hKpol hrs hdsep hN hCW hϖ hϖp B__hsmall₁ B__hsmall₂ B__hsmall₃ B_hsep
    B_hsF B_hCV B_hhL B_hhG B_hγ B_hγ1 B_hKpol B_heS B_hϑγ B_hϑM B_hεc0 B_hCK0 B_hεc B_hwE B_hCK
    B_hCH B_hεc'0 B_hεc' B_hC₁ B_hCK₁
  have xpβ : ((2 * r + 4) / (η * (L : ℝ) ^ k) + 2 * M + 4) ^ 3 ≤ pβ := by
    have hηL : 0 < η * (L : ℝ) ^ (k₀ + 1) := mul_pos c1 (pow_pos hL0 _)
    have h1 : 0 ≤ (2 * r + 4) / (η * (L : ℝ) ^ (k₀ + 1)) := div_nonneg (by linarith only [c3])
        hηL.le
    have h2 : (2 * r + 4) / (η * (L : ℝ) ^ (k₀ + 1)) ≤ Dβ / (η * (L : ℝ) ^ (k₀ + 1)) :=
      div_le_div_of_nonneg_right e7 hηL.le
    change ((2 * r + 4) / (η * (L : ℝ) ^ (k₀ + 1)) + 2 * M + 4) ^ 3 ≤
      (Dβ / (η * ((L ^ (k₀ + 1) : ℕ) : ℝ)) + 2 * ((L ^ m : ℕ) : ℝ) + 4) ^ 3
    rw [hM]
    simp only [Nat.cast_pow]
    exact pow_le_pow_left₀ (add_nonneg (add_nonneg h1 (by positivity)) (by norm_num))
      (by linarith only [h2]) 3
  have xℓ1 := xℓ c₁
  have xii' := xii c₁ (σ' := ↥F) (G := G)
    (Ωsf := Ωsf ∩
        {x : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k)))
          (Fin 3) → ℝ) | dirMean x.2 = 0})
    (Y := fun (x : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K
      k))) (Fin 3) → ℝ)) ζ ↦ Ystop (P x.1 x.2) ζ)
    (𝒞 := fun (t : ↥F → ℂ) l ↦ ∑ u : ↥F, t u * (ĉ u l : ℂ))
    (g := g) (M₁ := M₁) (fun x hx ↦ S_hGa x hx.1) (fun x hx ↦ S_hGc x hx.1)
    (fun x hx t ht ↦ S_hG t ht x.1 hx.1.1 x.2 hx.1.2 hx.2) (fun x hx ↦ S_hG0 x hx.1)
    (fun x hx ↦ hgc x hx.1 hx.2) (fun x hx ↦ hge x hx.1 hx.2) (fun x hx ↦ hg0 x hx.1 hx.2)
    (fun x hx ↦ hgM x hx.1 hx.2)
  have xw1 : ∀ x ∈ Ωsf, ∀ c : ↥F,
      DiffContOnCl ℂ (fun s ↦ G (Pi.single c s) x - ℓ₀ (ĉ c₁) s) (Metric.ball 0 (tx / 2)) := by
    intro x hx c
    by_cases h0 : dirMean x.2 = 0
    · exact xii'.1 x ⟨hx, h0⟩ c
    · exact hw1 x hx h0 c
  have xw1M : ∀ x ∈ Ωsf, ∀ c : ↥F,
      ∀ z ∈ Metric.sphere (0 : ℂ) (tx / 2), ‖G (Pi.single c z) x - ℓ₀ (ĉ c₁) z‖ ≤ M₁ := by
    intro x hx c
    by_cases h0 : dirMean x.2 = 0
    · exact xii'.2 x ⟨hx, h0⟩ c
    · exact hw1M x hx h0 c
  exact H2 CF CPph γw hγw hCF2 m T K k (dvd_pow_self L hm0) hoddM h4M hthr b1 mj ej αχ xdata Cd hCd
    β z η r B c1 c2 c3 c4 c5 c6 c7 c8 p v d1 d2 F hF (tx / 2) h e (q (k₀ + 1)) xτ0 he (hqpos _) e3
    xesh xηh xpoly xej ĉ hĉ κb bE (hqpos 0) hρ1 mt εv (depthMass_pos hL1 a10 K) vt xvt p₀ h28 1
    le_rfl pt hpt1 Ystop P G tx S_hstop S_hG xtx' Φ Rsf Lc (ℓ₀ (ĉ c₁))
    (fun c s x ↦ G (Pi.single c s) x - ℓ₀ (ĉ c₁) s) rt Bt rt (tx / 2) M₁ κ₁ sκ ϖ ϖp ν dd S_hRsf S_hΦ
    S_hLa S_hL4 xw1 xw1M ψ S_hψ c₀ S_hc₀ cs S_hcs S_hcsu S_hΦa S_hGa S_hGc S_hGm xrt0 xrtx S_hGb
    S_hG0 xℓ1.1 (fun _ _ _ ↦ rfl) xℓ1.2.1 xℓ1.2.2.1 xℓ1.2.2.2 xrt0 xrR xrR S_hκ0 S_hM₁ S_hκ1 S_hs0
    S_hjet S_hNκ S_hN2 S_hν S_hνκ S_hd0 S_hd4 D W d αG ϑ₀ dsep qx CV h_G pβ M Kpol rs CW N Mg Ng Ig
    Jg Pg Zg bM bN Hf gF GF 𝒳 𝒳P E DEf DDEf Kc supp dJ eX DX dM dXP dPX dP Pz Qz dZ π' pos dY A₁f
    A₂f DVf DDVf dPs d₀f Jr₁ Jr₂ hLc γF κV CK eV εV KV αV CH sF εc εc' C₁ hD hrep hmixed B_hEan B_hE
    B_hsupp B_hleg B_hfix B_hd0 B_hd B_hDX B_hdiam B_hpol B_hQ B_h𝒳c B_hloc B_hsuppD B_hmeet
    B_hcount B_hK B_hF B_hDV B_hdY0 B_hdYtri B_hsumY B_hmaj B_heX B_hXP B_hdZ B_hcmp B_hdXP B_hpolD
    B_hPc B_hdA₁ B_hF' B_hG' B_hDE' B_hDDE B_hdDV B_hlocDD B_hsuppDD B_h𝒳c₁ B_hDEb B_hDEd B_hmaj'
    B_hmajM B_hd₁ B_hd₀ B_hd₁Z B_hd₁0 B_hdM0 B_htri B_hd₀sep B_hpol₁ B_hdYs B_hJr₁ B_hJr₂ B_hfib₁
    B_hfib₂ B_hdPs B_hdPz B_hrow₁ B_hcol₁ B_hrow₂ B_hsepQ B_hQc hW le_rfl hq hsep hαG hϑ₀ hCV hκ2
    hϑL h3 hM hKpol hrs hdsep xpβ hN hCW hϖ hϖp B__hsmall₁ B__hsmall₂ B__hsmall₃ B_hsep B_hsF B_hCV
    B_hhL B_hhG B_hγ B_hγ1 B_hKpol B_heS B_hϑγ B_hϑM B_hεc0 B_hCK0 B_hεc B_hwE B_hCK B_hCH B_hεc'0
    B_hεc' B_hC₁ B_hCK₁

/-- WEAKER THAN THE PRINT, said first: everything said first in
`exists_fermionThreshold_rpow_abs_centeredMixedDeriv_le_of_seamStop_of_scalarPart` but the stop
identity and the premises on `ℓ_0`, and everything said first in
`exists_diffContOnCl_oneCellFreeLog_and_oneCellError_of_seam_flowStop` and in
`exists_chargeCeiling_seamStop_chamberTerminalDensity_add_twist_eq_mul_tower_marks`; the free
logarithm `ℓ_0` of the reference error is `ℓ_0(ĉ_{c₁})` for one cell `c₁`; the multi-mark
logarithm `𝒢` stays abstract (its identity with the stop density, its holomorphy and its bounds
are premises); a continuous logarithm `g` of the one-cell ratio of the stop density on the disc
of radius `t_x^+` with `|g - ℓ_0(ĉ_{c₁})| ≤ M_1` there (eq:interacting-one-cell-error
l.18213–18215) is a premise at the fields of zero directional mean, and the one-cell error on the
circle `|s| = R` stays a premise at the fields with `dirMean A ≠ 0`; `B_0 ≤ 1/4` (l.18191) is a
premise.
**thm:interacting-reference-error, eq:interacting-Theta-bound at the stop of the tuned flow, with
the stop identity and the premises on `ℓ_0` proved** (QED3.tex 31a47c5 l.19335–19345, at
`t_x = e_*^{3ε}/(1 + √h C_β)`, `t_x^+ = e_*^{3ε}/(√h C_β)`, `r = t_x/4`, `R = t_x/2`,
l.17920–17925, l.19297–19298), a REDUCTION. PREMISES, named first: `B_0 ≤ 1/4`; `g` with
`g(0) = 0`, `e^g` the one-cell ratio of `Y_*` and `|g - ℓ_0(ĉ_{c₁})| ≤ M_1` on `|s| < t_x^+`, at
the fields of zero directional mean; the one-cell error at the fields with `dirMean A ≠ 0`; the
premises of the reference error on `𝒢`, `Φ`, `L_c`, `ψ` and the scalar part. DISCHARGED: the
stop identity at the antiperiodic base; `ℓ_0(0) = 0`, the holomorphy of `ℓ_0` on `|t| < t_x/2`
and of `e^{ℓ_0}` on `|t| < 4r`, with `|e^{ℓ_0} - 1| ≤ 1/2` on `|t| = 4r`; the one-cell error at
the fields of zero directional mean; the radii; the level data `e_j = e^{-v̂_{K-j}}`,
`m_j = μ̂_K`, `α_χ = π/e_j`, `e_* = e_k`; the four conditions on the cube side `L^m` (eventually
in `m`); the lower bound of `p_β`. BINDER ORDER: the frame of
`exists_diffContOnCl_oneCellFreeLog_and_oneCellError_of_seam_flowStop` with `p_0 ∈ ℕ` before
`∀ᶠ m`, the least of the three ceilings as `ē`, its flow and probe data with `k = k_0 + 1` and
`F` after the placement, its let-bound objects with `t_x^+`, `t_x`, `r`, `v`, `m_t`, `ε_v`,
`Y_*`, `P`, the premise `B_0 ≤ 1/4`, then the premises of the reference error that remain, in
its order, with the set `Ω_sf = [-π, π]³ × {χ_* = 1}` of its fields let-bound after `p_t`.
Conclusion: as that statement at `r = t_x/4`,
`Θ ≤ d! r^{-d} (2 e κ^s + λ_L) ≤ 8 d! r^{-d} κ^s`. Proof:
`exists_rpow_abs_centeredMixedDeriv_le_of_stopIdentity_flowStop` at the tuned flow, with
the stop identity
`exists_chargeCeiling_seamStop_chamberTerminalDensity_add_twist_eq_mul_tower_marks`. -/
theorem exists_rpow_abs_centeredMixedDeriv_le_of_seam_flowStop
    {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ < 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL8 : 4 ^ 8 ≤ L)
    (hL2400 : 2400 ≤ (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400)) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (hbE : IsReflectionEigenbasis bE)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
    {ε : ℝ} (hε : 0 < ε) (hε200 : ε ≤ 1 / 200) (hεα : 1 - ε < α) {αh : ℝ} (hαh0 : 0 < αh)
    (hαh1 : αh < 1) :
    ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ a : ℝ, 0 ≤ a ∧ ∀ κ : ℝ, κ ≤ L * (κ - decay₀ - 1) →
      Polymer.sizeConst * Polymer.count₀ * L ^ 3 *
        Real.exp (-(L * (κ - Polymer.decay₀ - 1) - κ)) ≤ 1 / 2 →
      ∀ CF CPph γw : ℝ, 0 ≤ γw → 32 * a * Real.exp (27 * (κ + 2)) ≤ CF →
      ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
      ∀ p₀ : ℕ, ∀ᶠ m in Filter.atTop, ∀ ps : ℝ, ∃ ē : ℝ, 0 < ē ∧
      ∀ (rf T K : ℕ) (vK mbar cf : ℝ),
      (cf + 2) * Real.exp (-depthLogCharge L vK (K - stopLevel L m rf T K vK)) ^ ε ≤
        (1 - (L : ℝ) ^ (-ε / 2)) / 16 →
      15 ≤ vK → 2 ≤ rf → (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ rf < L) →
      (31 * L + 16 : ℝ) < vK ^ rf → depthSizeIndex L m rf T vK 0 ≤ 0 →
      stopDepth L m rf T vK < K → 61 * (sizeConst * count₀) ≤ cf → 1 ≤ p₀ → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m rf T K vK)) ≤ ē →
      ∀ k₀ : ℕ, k₀ + 1 = stopLevel L m rf T K vK →
      let k : ℕ := k₀ + 1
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
      ∀ F : Finset (Fin 3 → ℕ), (∀ c ∈ F, ∀ μ, c μ < 2 * L) →
      ∀ h e Cβ Dβ : ℝ, 0 < h → 0 < e → q (k₀ + 1) ≤ 1 → q (k₀ + 1) = e * √(η * ((L ^ (k₀ + 1) : ℕ) :
          ℝ)) →
      (η * ((L ^ (k₀ + 1) : ℕ) : ℝ) = h / L ∨ η * ((L ^ (k₀ + 1) : ℕ) : ℝ) = h / L ^ 2) →
      Cβ = 2 * √h * (1 + h + 3 * h ^ 2) * B → 2 * r + 4 ≤ Dβ →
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
    let txp : ℝ := q (k₀ + 1) ^ (3 * ε) / (√h * Cβ)
    let g₁ : ℝ := (1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm
    let pβ : ℝ := (Dβ / (η * ((L ^ (k₀ + 1) : ℕ) : ℝ)) + 2 * ((L ^ m : ℕ) : ℝ) + 4) ^ 3
    let Cfr : ℝ := 2592 * Cd * count₀ * Cβ ^ 2 *
      (((L ^ m : ℕ) : ℝ) ^ 2 * Dβ ^ 3 * ((L : ℝ) ^ 4 / h ^ 2) + 8 * ((L ^ m : ℕ) : ℝ) ^ 5 * h)
    let Bwr : ℝ := 16 * Real.exp 6 * Cd * ((L ^ m : ℕ) : ℝ) ^ 3 * count₀ * pβ *
      Real.exp (-((L * chamberFlowSide L m T K (k₀ + 1) : ℕ) : ℝ))
    let B₁ : ℝ := 16 * g₁ * (1328 * 𝒮 ^ 2) * pβ * q (k₀ + 1) ^ (2 * ε)
    let tx : ℝ := q (k₀ + 1) ^ (3 * ε) / (1 + √h * Cβ)
    let rt : ℝ := tx / 4
    let vt : ℝ := depthLogCharge L vK (K - k)
    let mt : ℝ := (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar (p₀ : ℝ) rf).1
    let εv : ℝ := (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar (p₀ : ℝ) rf).2
    let Ystop : (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) →
        ℝ) → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
          (Fin 3) → ℂ) → ℂ := fun A ζ ↦
        chamberTerminalDensity ρ ((L : ℝ) ^ (k₀ + 1) * depthMass L mbar K) L (k₀ + 1)
          (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))) (L ^ (k₀ + 1) * L ^ m) rfl
          (fun x ↦ cubeIndex (L ^ (k₀ + 1) * L ^ m) (L * chamberFlowSide L m T K (k₀ + 1)) x.1)
          (Real.exp (-depthLogCharge L vK (K - (k₀ + 1)))) α
          (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (k₀ + 1)))) 0 0
          (connectedPolymers (L * chamberFlowSide L m T K (k₀ + 1)))
          (accumulatedDeterminant
            (C := fun n ↦ Fin 3 → ZMod (L * chamberFlowSide L m T K n))
            (A := fun n ↦ LatticeLink
              (Fin 3 → ZMod (L ^ n * (L * (L ^ m * chamberFlowSide L m T K n)))) (Fin 3) → ℂ)
            (fun n ↦ connectedPolymers (L * chamberFlowSide L m T K n))
            (fun n Y ↦ if h : chamberFlowSide L m T K n = L * chamberFlowSide L m T K (n + 1) then
              (Y.image (torusCoarse L (chamberFlowSide L m T K n))).map (siteCast h).toEmbedding
              else ∅)
            (fun n Cn ↦ if h : chamberFlowSide L m T K n = L * chamberFlowSide L m T K (n + 1) then
              (connectionScale L (L ^ n) (L ^ m * chamberFlowSide L m T K n)
                ((fun l : LatticeLink
                    (Fin 3 → ZMod (L * L ^ n * (L ^ m * chamberFlowSide L m T K n))) (Fin 3) ↦
                  Cn (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L n (L ^ m) h))
                    (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
            (fun n ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K n) n
              (depthMass L mbar K) (Real.exp (-depthLogCharge L vK (K - n)))
              (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - n))))
            (k₀ + 1))
          (extendFamily _ (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar (p₀ : ℝ)
            (tunedFlowMass (stopLevel L m rf T K vK) L
              (fun i ↦ Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε))
              (fun i ↦ Real.exp (-depthLogCharge L vK (K - i)) ^ (1 / 4 - 7 * ε))
              (chamberFlowMass L m T K vK ε α κd)
              (chamberFlowStep ρ L m T K vK ε α κd bE mbar (p₀ : ℝ))) (k₀ + 1)).1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _))
            A ζ
    let P : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k)))
        (Fin 3) → ℝ) → LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k)))
        (Fin 3) → ℝ := fun θ A ↦ A +
          fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k)))
              (Fin 3) ↦ θ l.dir / (Real.exp (-depthLogCharge L vK (K - k)) *
                ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ))
    Cfr * q (k₀ + 1) ^ (4 * ε) + Bwr + B₁ ≤ 1 / 4 →
      28 ≤ p₀ * vt ^ (p₀ - 1) →
      ∀ (pt : ℝ),
      1 ≤ pt →
      pt ≤ depthLogCharge L vK (K - k) ^ ps →
      let Ωsf : Set ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m
        T K k))) (Fin 3) → ℝ)) := (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ
        terminalSmall (Fin 3) (L * (L ^ m * chamberFlowSide L m T K k)) pt
      ∀ (G : (↥F → ℂ) → (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T
        K k))) (Fin 3) → ℝ) → ℂ),
      (∀ t : ↥F → ℂ, (∀ i, ‖t i‖ < tx) → ∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) (L * (L ^ m *
        chamberFlowSide L m T K k)) pt, dirMean A = 0 → Ystop (P θ A) (fun l ↦ ∑ u : ↥F, t u * (ĉ u
        l : ℂ)) = Ystop (P θ A) (fun l ↦ ∑ u : ↥F, (0 : ↥F → ℂ) u * (ĉ u l : ℂ)) * Complex.exp (G t
        (θ, A))) →
      ∀ (Φ Rsf Lc : (↥F → ℂ) → ℂ),
      ∀ c₁ : Fin 3 → ℕ,
      ∀ (Bt M₁ κ₁ sκ ϖ ϖp ν : ℝ),
      ∀ (dd : ℕ),
      (∀ t : ↥F → ℂ, Rsf t = (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi, ((2 *
        Real.pi) ^ 3)⁻¹ • ∫ Fc in towerGood (Fin 3) L bE k (L * (L ^ m * chamberFlowSide L m T K k))
        (fun j ↦ (vt + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀) (towerCurlScale L (Fin 3) k * pt),
        fineWeight (ZMod.torusCast (towerSize L (L * (L ^ m * chamberFlowSide L m T K k)) k))
        chamberGamma (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ εv (ej 0) (ρ / 2 * ∑ i, (![6, 6 * √2, 6
        * √2, 6] : Fin 4 → ℝ) i + mj 0) mt ((fun lt ↦ ((towerTransversePotential (Fin 3) L k (L * (L
        ^ m * chamberFlowSide L m T K k)) Fc lt + θ lt.dir / ((ej 0) * (towerSize L (L * (L ^ m *
        chamberFlowSide L m T K k)) k : ℕ)) : ℝ) : ℂ)) + (fun l : LatticeLink (Fin 3 → ZMod
        (towerSize L (L * (L ^ m * chamberFlowSide L m T K k)) k)) (Fin 3) ↦ ∑ u : ↥F, t u * ((e⁻¹ *
        periodizedSource (fun _ ↦ towerSize L (L * (L ^ m * chamberFlowSide L m T K k)) k) η
        (referenceCellForm p η v β u) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))) ∂((stdGaussian
        (exactCurvatureSpace (Fin 3) (towerSize L (L * (L ^ m * chamberFlowSide L m T K k)) k))).map
        (exactCurvatureSpace (Fin 3) (towerSize L (L * (L ^ m * chamberFlowSide L m T K k))
        k)).subtypeL)) / (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi, ((2 *
        Real.pi) ^ 3)⁻¹ • ∫ Fc, fineWeight (ZMod.torusCast (towerSize L (L * (L ^ m *
        chamberFlowSide L m T K k)) k)) chamberGamma (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ εv (ej
        0) (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i + mj 0) mt (fun lt ↦
        ((towerTransversePotential (Fin 3) L k (L * (L ^ m * chamberFlowSide L m T K k)) Fc lt + θ
        lt.dir / ((ej 0) * (towerSize L (L * (L ^ m * chamberFlowSide L m T K k)) k : ℕ)) : ℝ) : ℂ))
        ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L (L * (L ^ m * chamberFlowSide L m T
        K k)) k))).map (exactCurvatureSpace (Fin 3) (towerSize L (L * (L ^ m * chamberFlowSide L m T
        K k)) k)).subtypeL))) →
      (∀ t ∈ Set.univ.pi fun _ : ↥F ↦ Metric.ball (0 : ℂ) (tx / 2), Φ t = Rsf t + Lc t) →
      DifferentiableOn ℂ Lc (Set.univ.pi fun _ : ↥F ↦ Metric.ball (0 : ℂ) (tx / 2)) →
      weightedCoeffNorm rt (∑ β ∈ Icc 0 (Finsupp.equivFunOnFinite.symm fun _ : ↥F ↦ 4), monomial β
        ((∑ n ∈ range (4 * Fintype.card ↥F + 1), ∑ vt : Fin n → ↥F, C (((n.factorial : ℂ))⁻¹ *
        iteratedFDeriv ℂ n Lc 0 (fun lt ↦ Pi.single (vt lt) 1)) * ∏ lt, X (vt lt)).coeff β)) ≤ ν ^
        Fintype.card ↥F →
      ∀ g : ↥F → (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K
        k))) (Fin 3) → ℝ) → ℂ → ℂ,
      (∀ x ∈ Ωsf, dirMean x.2 = 0 → ∀ c,
        ContinuousOn (g c x) (Metric.ball 0 txp)) →
      (∀ x ∈ Ωsf, dirMean x.2 = 0 → ∀ c,
        Set.EqOn (Complex.exp ∘ g c x) (fun s ↦ Ystop (P x.1 x.2) (fun l ↦ ∑ u : ↥F,
          (Pi.single c s : ↥F → ℂ) u * (ĉ u l : ℂ)) / Ystop (P x.1 x.2) (fun l ↦ ∑ u : ↥F,
          (0 : ↥F → ℂ) u * (ĉ u l : ℂ))) (Metric.ball 0 txp)) →
      (∀ x ∈ Ωsf, dirMean x.2 = 0 → ∀ c, g c x 0 = 0) →
      (∀ x ∈ Ωsf, dirMean x.2 = 0 → ∀ c,
        ∀ s ∈ Metric.ball (0 : ℂ) txp, ‖g c x s - ℓ₀ (ĉ c₁) s‖ ≤ M₁) →
      (∀ x ∈ Ωsf, dirMean x.2 ≠ 0 → ∀ c,
        DiffContOnCl ℂ (fun s ↦ G (Pi.single c s) x - ℓ₀ (ĉ c₁) s) (Metric.ball 0 (tx / 2))) →
      (∀ x ∈ Ωsf, dirMean x.2 ≠ 0 → ∀ c,
        ∀ z ∈ Metric.sphere (0 : ℂ) (tx / 2), ‖G (Pi.single c z) x - ℓ₀ (ĉ c₁) z‖ ≤ M₁) →
      ∀ (ψ : (↥F → ℝ) → ℝ),
      (∀ x : ↥F → ℝ, (∀ i, |x i| < tx / 2) → (ψ x : ℂ) = Φ fun i ↦ (x i : ℂ)) →
      ∀ (c₀ : ℝ),
      (c₀ : ℂ) = iteratedDeriv dd (fun sκ ↦ Complex.exp (ℓ₀ (ĉ c₁) sκ)) 0 →
      ∀ (cs : List ↥F),
      cs.Nodup →
      (∀ i, i ∈ cs) →
      DifferentiableOn ℂ Φ (Set.univ.pi fun _ : ↥F ↦ Metric.ball (0 : ℂ) (tx / 2)) →
      (∀ x ∈ Ωsf, DifferentiableOn ℂ (fun t ↦ G t x) (Set.univ.pi fun
        _ : ↥F ↦ Metric.ball (0 : ℂ) (tx / 2))) →
      (∀ x ∈ Ωsf, ContinuousOn (fun t ↦ G t x) (Set.univ.pi fun _ :
        ↥F ↦ Metric.closedBall (0 : ℂ) (tx / 2))) →
      (∀ t, Measurable fun x ↦ G t x) →
      (∀ x ∈ Ωsf, ∀ t : ↥F → ℂ, (∀ c, ‖t c‖ = rt) → ‖Complex.exp (G t
        x)‖ ≤ Bt) →
      (∀ x ∈ Ωsf, G 0 x = 0) →
      0 ≤ κ₁ →
      2 * M₁ ≤ κ₁ →
      κ₁ ≤ 1 →
      0 ≤ sκ →
      2 * ϖp ≤ κ₁ ^ Fintype.card ↥F →
      (Fintype.card ↥F : ℝ) * κ₁ ^ (1 - sκ) ≤ 1 / 2 →
      2 ≤ Fintype.card ↥F →
      0 ≤ ν →
      ν ≤ κ₁ ^ sκ →
      dd ≠ 0 →
      dd ≤ 4 →
      ∀ (D : (↥F → ℂ) → ℂ) (W : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
        chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → (↥F → ℂ) → ℂ) (d : ↥F → ↥F → ℝ) (αG ϑ₀ dsep qx
        CV h_G M Kpol rs CW : ℝ) (N : ℕ),
      ∀ (Mg Ng : Type v) [AddCommGroup Mg] [Module ℂ Mg] [AddCommGroup Ng] [Module ℂ Ng] (Ig Jg Pg
        Zg : Type v) [Fintype Ig] [LinearOrder Ig] [Fintype Jg] [LinearOrder Jg] [Fintype Zg]
        [DecidableEq Zg] (bM : Module.Basis Ig ℂ Mg) (bN : Module.Basis Jg ℂ Ng) (Hf : ((Fin 3 → ℝ)
        × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → (↥F
        → ℂ) → Mg →ₗ[ℂ] Ng) (gF : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
        chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → (↥F → ℂ) → Mg →ₗ[ℂ] Ng) (GF : ((Fin 3 → ℝ)
        × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F →
        ↥F → (↥F → ℂ) → Mg →ₗ[ℂ] Ng) (𝒳 : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
        chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → Finset Pg) (𝒳P : ((Fin 3 → ℝ) × (LatticeLink
        (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → Finset Pg) (E
        : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin
        3) → ℝ)) → Pg → (↥F → ℂ) → ExteriorAlgebra ℂ Mg) (DEf : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 →
        ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → Pg → (↥F → ℂ) →
        ExteriorAlgebra ℂ Mg) (DDEf : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
        chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → ↥F → Pg → (↥F → ℂ) → ExteriorAlgebra ℂ Mg)
        (Kc : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k)))
        (Fin 3) → ℝ)) → (↥F → ℂ) → Jg → Jg → ℂ) (supp : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L
        * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → Pg → Finset Ig) (dJ : ((Fin 3 → ℝ) ×
        (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → Jg →
        Jg → ℕ) (eX : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T
        K k))) (Fin 3) → ℝ)) → Pg → Jg → ℕ) (DX dM : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L *
        (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → Pg → ℝ) (dXP dPX : ((Fin 3 → ℝ) ×
        (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F →
        Pg → ℝ) (dP : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T
        K k))) (Fin 3) → ℝ)) → ↥F → Jg → ℕ) (Pz Qz : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L *
        (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → Finset Zg) (dZ : ((Fin 3 → ℝ) ×
        (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → Zg →
        Pg → ℝ) (π' : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T
        K k))) (Fin 3) → ℝ)) → Jg → Zg) (pos : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m
        * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → Ig → Fin 2 → Zg) (dY : ((Fin 3 → ℝ) ×
        (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → Zg →
        Zg → ℝ) (A₁f : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T
        K k))) (Fin 3) → ℝ)) → ↥F → (↥F → ℂ) → Jg → Jg → ℂ) (A₂f : ((Fin 3 → ℝ) × (LatticeLink (Fin
        3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → ↥F → (↥F → ℂ) → Jg
        → Jg → ℂ) (DVf : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m
        T K k))) (Fin 3) → ℝ)) → ↥F → (↥F → ℂ) → ExteriorAlgebra ℂ Ng) (DDVf : ((Fin 3 → ℝ) ×
        (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F →
        ↥F → (↥F → ℂ) → ExteriorAlgebra ℂ Ng) (dPs : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L *
        (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → Zg → ℕ) (d₀f : ((Fin 3 → ℝ) ×
        (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F →
        ↥F → ℝ) (Jr₁ : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T
        K k))) (Fin 3) → ℝ)) → ↥F → (↥F → ℂ) → Finset Jg) (Jr₂ : ((Fin 3 → ℝ) × (LatticeLink (Fin 3
        → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → ↥F → (↥F → ℂ) →
        Finset Jg) (hLc γF κV CK eV εV KV αV CH sF εc εc' C₁ : ℝ),
      (∀ t : ↥F → ℂ, D t = ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K k),
        accumulatedDeterminant (C := fun j ↦ Fin 3 → ZMod (L * chamberFlowSide L m T K j)) (A := fun
        j ↦ LatticeLink (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))) (Fin 3) →
        ℂ) (fun j ↦ connectedPolymers (L * chamberFlowSide L m T K j)) (fun j X ↦ if h :
        chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then (X.image (torusCoarse L
        (chamberFlowSide L m T K j))).map (siteCast h).toEmbedding else ∅) (fun j c ↦ if h :
        chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then (connectionScale L (L ^
        j) (L ^ m * chamberFlowSide L m T K j) ((fun l : LatticeLink (Fin 3 → ZMod (L * L ^ j * (L ^
        m * chamberFlowSide L m T K j))) (Fin 3) ↦ c (LatticeLink.congr (siteCast
        (outputSide_eq_of_eq_mul L j (L ^ m) h)) (Equiv.refl (Fin 3)) l)), 0)).1 else 0) (fun j ↦
        chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K j) j (mj j) (ej j) (αχ j)) k X
        (fun l ↦ ∑ c : ↥F, t c * (ĉ c l : ℂ))) →
      (∀ x ∈ Ωsf, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → G t x = D t
        + W x t - W x 0) →
      (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤
        tx / 2) → ‖iteratedFDeriv ℂ 2 (W x - (fun u ↦ ∑ X ∈ 𝒳 x, ExteriorAlgebra.algebraMapInv (E x
        X u))) t ![Pi.single c 1, Pi.single c' 1]‖ ≤ 2 * ExteriorAlgebra.treeSumNorm bN h_G (fun _ ↦
        1) (DDVf x c c' t) + 2 * αG * ExteriorAlgebra.treeSumNorm bN h_G
        (ExteriorAlgebra.setDistWeight ϑ₀ (dP x c)) (DVf x c t) * ExteriorAlgebra.treeRootNorm bN
        h_G (ExteriorAlgebra.setDistWeight ϑ₀ (dP x c')) (DVf x c' t) * Real.exp (-ϑ₀ * d c c')) →
      (∀ x ∈ Ωsf, ∀ X ∈ 𝒳 x, ∀ S, DifferentiableOn ℂ (fun u ↦
        bM.ExteriorAlgebra.repr (E x X u) S) (Set.univ.pi fun _ ↦ Metric.closedBall 0 tx)) →
      (∀ x ∈ Ωsf, ∀ X ∈ 𝒳 x, ∀ u ∈ Set.univ.pi (fun _ : ↥F ↦
        Metric.closedBall (0 : ℂ) tx), ExteriorAlgebra.weightedCoeffNorm bM (fun _ ↦ 5 * hLc * h_G)
        (E x X u) ≤ eV ^ (1 / 4 - 7 * εV) * Real.exp (-(κV * dM x X))) →
      (∀ x ∈ Ωsf, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x, ∀
        s, bM.ExteriorAlgebra.repr (E x X t) s ≠ 0 → s ⊆ supp x X) →
      (∀ x ∈ Ωsf, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x, ∀
        i ∈ supp x X, ∑ j, ‖bN.repr (Hf x t (bM i)) j‖ * Real.exp (ϑ₀ * eX x X j) ≤ hLc) →
      (∀ x ∈ Ωsf, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x, ∀
        i ∈ supp x X, ∀ j, ‖bN.repr (Hf x t (bM i)) j‖ * Real.exp (ϑ₀ * eX x X j) ≤ Real.exp (-(γF /
        4 * eX x X j)) * hLc) →
      (∀ x ∈ Ωsf, ∀ j, dJ x j j = 0) →
      (∀ x ∈ Ωsf, ∀ X ∈ 𝒳 x, ∀ i j, (dJ x i j : ℝ) ≤ eX x X i + DX x
        X + eX x X j) →
      (∀ x ∈ Ωsf, ∀ X ∈ 𝒳 x, 0 ≤ DX x X) →
      (∀ x ∈ Ωsf, ∀ X ∈ 𝒳 x, ϑ₀ * DX x X ≤ dM x X + 3) →
      (∀ x ∈ Ωsf, ∀ j, ∑ X ∈ 𝒳 x, Real.exp (-(γF / 4 * eX x X j)) *
        Real.exp (-((κV - 1) * dM x X)) ≤ 32 * KV) →
      (∀ x ∈ Ωsf, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) →
        ExteriorAlgebra.treeRootNorm bN h_G (ExteriorAlgebra.diamWeight ϑ₀ (dJ x)) (∑ j, ∑ j', Kc x
        t j j' • (ExteriorAlgebra.ι ℂ (bN j) * ExteriorAlgebra.ι ℂ (bN j'))) ≤ 4 * h_G ^ 2 * CK * eV
        ^ (2 * εV)) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, 𝒳P x c ⊆ 𝒳 x) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀
        X ∈ 𝒳 x, X ∉ 𝒳P x c → DEf x c X t = 0) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀
        X ∈ 𝒳P x c, ∀ s, bM.ExteriorAlgebra.repr (DEf x c X t) s ≠ 0 → s ⊆ supp x X) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ X ∈ 𝒳P x c, ∀ j, (dP x c j : ℝ) ≤ DX x
        X + eX x X j) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∑ X ∈ 𝒳P x c, Real.exp (-((κV - 1) * dM
        x X)) ≤ KV * pβ) →
      (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤
        tx / 2) → ∀ᶠ w in 𝓝 (t c'), ∀ j j', HasDerivAt (fun z ↦ Kc x (Function.update
        (Function.update t c' w) c z) j j') (A₁f x c (Function.update t c' w) j j') (t c)) →
      (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤
        tx / 2) → ∀ᶠ w in 𝓝 (t c'), ∀ i j, HasDerivAt (fun z ↦ bN.repr (Hf x (Function.update
        (Function.update t c' w) c z) (bM i)) j) (bN.repr (gF x c (Function.update t c' w) (bM i))
        j) (t c)) →
      (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤
        tx / 2) → ∀ᶠ w in 𝓝 (t c'), ∀ S, HasDerivAt (fun z ↦ bN.ExteriorAlgebra.repr (-(∑ j, ∑ j',
        Kc x (Function.update (Function.update t c' w) c z) j j' • (ExteriorAlgebra.ι ℂ (bN j) *
        ExteriorAlgebra.ι ℂ (bN j'))) + ∑ X ∈ 𝒳 x, ExteriorAlgebra.map (Hf x (Function.update
        (Function.update t c' w) c z)) (E x X (Function.update (Function.update t c' w) c z)) -
        algebraMap ℂ (ExteriorAlgebra ℂ Ng) (∑ X ∈ 𝒳 x, ExteriorAlgebra.algebraMapInv (E x X
        (Function.update (Function.update t c' w) c z)))) S) (bN.ExteriorAlgebra.repr (DVf x c
        (Function.update t c' w)) S) (t c)) →
      (∀ x ∈ Ωsf, ∀ ξ y, 0 ≤ dY x ξ y) →
      (∀ x ∈ Ωsf, ∀ ξ y z, dY x ξ z ≤ dY x ξ y + dY x y z) →
      (∀ x ∈ Ωsf, ∀ ξ, ∑ y, Real.exp (-(γF / 2 * dY x ξ y)) ≤ sF) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀
        X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀ y', ∑ j ∈ univ.filter (fun j ↦ π' x j = y'), ‖bN.repr (gF x c t
        (bM i)) j‖ ≤ CH * εc * ∑ k, ∑ z ∈ Pz x c, Real.exp (-(γF * dY x (pos x i k) z)) * Real.exp
        (-(γF * dY x z y'))) →
      (∀ x ∈ Ωsf, ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀ k j, (eX x X j : ℝ) ≤
        dY x (pos x i k) (π' x j)) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀ k, ∀ z ∈ Pz
        x c, dXP x c X ≤ dY x (pos x i k) z + (M + 1)) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀ k, ∀ z ∈ Pz
        x c, dZ x z X ≤ dY x (pos x i k) z) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ X ∈ 𝒳 x, ∀ j, (dP x c j : ℝ) ≤ DX x X
        + dXP x c X + eX x X j) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ X ∈ 𝒳 x, 0 ≤ dXP x c X) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ z ∈ Pz x c, ∑ X ∈ 𝒳 x, Real.exp (-(γF
        / 2 * dZ x z X)) * Real.exp (-((κV - 1) * dM x X)) ≤ 32 * KV) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ((Pz x c).card : ℝ) ≤ pβ) →
      (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤
        tx / 2) → ∀ j j', HasDerivAt (fun w ↦ A₁f x c (Function.update t c' w) j j') (A₂f x c c' t j
        j') (t c')) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀
        i j, HasDerivAt (fun w ↦ bN.repr (Hf x (Function.update t c w) (bM i)) j) (bN.repr (gF x c t
        (bM i)) j) (t c)) →
      (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤
        tx / 2) → ∀ i j, HasDerivAt (fun w ↦ bN.repr (gF x c (Function.update t c' w) (bM i)) j)
        (bN.repr (GF x c c' t (bM i)) j) (t c')) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀
        X ∈ 𝒳 x, ∀ S, HasDerivAt (fun w ↦ bM.ExteriorAlgebra.repr (E x X (Function.update t c w)) S)
        (bM.ExteriorAlgebra.repr (DEf x c X t) S) (t c)) →
      (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤
        tx / 2) → ∀ X ∈ 𝒳 x, ∀ S, HasDerivAt (fun w ↦ bM.ExteriorAlgebra.repr (DEf x c X
        (Function.update t c' w)) S) (bM.ExteriorAlgebra.repr (DDEf x c c' X t) S) (t c')) →
      (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤
        tx / 2) → ∀ S, HasDerivAt (fun w ↦ bN.ExteriorAlgebra.repr (DVf x c (Function.update t c'
        w)) S) (bN.ExteriorAlgebra.repr (DDVf x c c' t) S) (t c')) →
      (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤
        tx / 2) → ∀ X ∈ 𝒳 x, X ∉ 𝒳P x c ∨ X ∉ 𝒳P x c' → DDEf x c c' X t = 0) →
      (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤
        tx / 2) → ∀ X ∈ 𝒳P x c, ∀ s, bM.ExteriorAlgebra.repr (DDEf x c c' X t) s ≠ 0 → s ⊆ supp x X)
        →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ X ∈ 𝒳P x c, dPX x c X = 0) →
      (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤
        tx / 2) → ∀ z ∈ Metric.closedBall (t c') (tx / 2), ∀ X ∈ 𝒳 x, ∀ S, HasDerivAt (fun w ↦
        bM.ExteriorAlgebra.repr (E x X (Function.update (Function.update t c' z) c w)) S)
        (bM.ExteriorAlgebra.repr (DEf x c X (Function.update t c' z)) S) (t c)) →
      (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤
        tx / 2) → ∀ X ∈ 𝒳 x, ∀ S, DifferentiableOn ℂ (fun z ↦ bM.ExteriorAlgebra.repr (DEf x c X
        (Function.update t c' z)) S) (Metric.closedBall (t c') (tx / 2))) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀
        X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀ y', ∑ j ∈ univ.filter (fun j ↦ π' x j = y'), ‖bN.repr (gF x c t
        (bM i)) j‖ ≤ CH * εc' * ∑ k, ∑ z ∈ Pz x c, Real.exp (-(γF * dY x (pos x i k) z)) * Real.exp
        (-(γF * dY x z y'))) →
      (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤
        tx / 2) → ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀ y', ∑ j ∈ univ.filter (fun j ↦ π' x j = y'), ‖bN.repr
        (GF x c c' t (bM i)) j‖ ≤ CH ^ 2 * εc * εc' * ∑ k, ∑ z ∈ Pz x c, ∑ z' ∈ Pz x c', (Real.exp
        (-(γF * dY x (pos x i k) z)) * Real.exp (-(γF * dY x z z')) * Real.exp (-(γF * dY x z' y'))
        + Real.exp (-(γF * dY x (pos x i k) z')) * Real.exp (-(γF * dY x z' z)) * Real.exp (-(γF *
        dY x z y')))) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀ k, ∀ z ∈ Pz
        x c, dPX x c X ≤ dY x (pos x i k) z) →
      (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ z ∈ Pz x c, ∀ z' ∈ Pz x
        c', d₀f x c c' ≤ dY x z z' ∧ d₀f x c c' ≤ dY x z' z) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ X ∈ 𝒳 x, ∃ z ∈ Pz x c, dZ x z X ≤ dPX
        x c X) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ X ∈ 𝒳 x, 0 ≤ dPX x c X) →
      (∀ x ∈ Ωsf, ∀ X ∈ 𝒳 x, 0 ≤ dM x X) →
      (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ X ∈ 𝒳 x, d₀f x c c' ≤ dPX
        x c X + dPX x c' X + M * dM x X + 2 * M + 2) →
      (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → dsep - 2 * M - 2 ≤ d₀f x c
        c') →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ z ∈ Pz x c, ∑ X ∈ 𝒳 x, Real.exp (-(γF
        / 4 * dZ x z X)) * Real.exp (-((κV - 1) * dM x X)) ≤ 32 * KV) →
      (∀ x ∈ Ωsf, ∀ ξ y, dY x ξ y = dY x y ξ) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀
        j j', A₁f x c t j j' ≠ 0 → j ∈ Jr₁ x c t) →
      (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤
        tx / 2) → ∀ j j', A₂f x c c' t j j' ≠ 0 → j ∈ Jr₂ x c c' t) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀
        y, (((Jr₁ x c t).filter fun j ↦ π' x j = y).card : ℝ) ≤ 4) →
      (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤
        tx / 2) → ∀ y, (((Jr₂ x c c' t).filter fun j ↦ π' x j = y).card : ℝ) ≤ 4) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ j, dP x c j = dPs x c (π' x j)) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ y, ∀ z ∈ Qz x c, (dPs x c y : ℝ) ≤ dY
        x y z) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀
        j y', ∑ j' ∈ univ.filter (fun j' ↦ π' x j' = y'), ‖A₁f x c t j j'‖ ≤ C₁ * εc * ∑ z ∈ Qz x c,
        Real.exp (-(γF * dY x (π' x j) z)) * Real.exp (-(γF * dY x z y'))) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀
        j' y, ∑ j ∈ univ.filter (fun j ↦ π' x j = y), ‖A₁f x c t j j'‖ ≤ C₁ * εc * ∑ z ∈ Qz x c,
        Real.exp (-(γF * dY x y z)) * Real.exp (-(γF * dY x z (π' x j')))) →
      (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤
        tx / 2) → ∀ j y', ∑ j' ∈ univ.filter (fun j' ↦ π' x j' = y'), ‖A₂f x c c' t j j'‖ ≤ CH ^ 2 *
        εc * εc' * ∑ z ∈ Qz x c, ∑ z' ∈ Qz x c', (Real.exp (-(γF * dY x (π' x j) z)) * Real.exp
        (-(γF * dY x z z')) * Real.exp (-(γF * dY x z' y')) + Real.exp (-(γF * dY x (π' x j) z')) *
        Real.exp (-(γF * dY x z' z)) * Real.exp (-(γF * dY x z y')))) →
      (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ z ∈ Qz x c, ∀ z' ∈ Qz x
        c', dsep ≤ dY x z z') →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ((Qz x c).card : ℝ) ≤ pβ) →
      (∀ x ∈ Ωsf, AnalyticOnNhd ℂ (W x) (Set.univ.pi fun _ : ↥F ↦
        Metric.ball (0 : ℂ) tx)) →
      qx = 2 / tx → (∀ c c', c ≠ c' → dsep ≤ d c c') →
      0 ≤ αG → 0 ≤ ϑ₀ → 0 ≤ CV →
      decay₀ + 2 ≤ κ → ϑ₀ * ((L ^ m : ℕ) : ℝ) ≤ 2 →
      3 * ((L ^ m : ℕ) : ℝ) ≤ ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ) / (8 * L) - 1 →
      M = ((L ^ m : ℕ) : ℝ) → Kpol = count₀ → rs = ((L * chamberFlowSide L m T K k : ℕ) : ℝ) →
      dsep = M * rs / (8 * L) - 1 →
      Fintype.card ↥F ≤ N →
      CW = 3 * CV * h_G ^ 2 + 2 * αG * CV ^ 2 * h_G ^ 4 + 4 * Real.exp 6 * Cd * M ^ 3 * Kpol →
      ϖ = 2 ^ N * CW * pβ * Real.exp (-ϑ₀ * (dsep - 4 * M - 6)) →
      ϖp = 2 ^ N * CW * pβ * Real.exp (-ϑ₀ * (M * rs / (8 * L) - 4 * M - 7)) →
      5 * hLc * h_G ≤ eV ^ (-1 / 4 + εV) →
      (4 + M ^ 3 / 2) * eV ^ εV ≤ 1 →
      αV * (4 * h_G ^ 2 * CK * eV ^ (2 * εV) + 650 * KV * eV ^ (1 / 4 - 7 * εV)) ≤ 1 / 2 →
      6 * M + 8 ≤ dsep →
      sF = (24 / γF) ^ 3 →
      CV = 10 ^ 3 * CH ^ 2 * sF ^ 4 * KV →
      1 ≤ hLc →
      1 ≤ h_G →
      0 < γF →
      γF ≤ 1 →
      1 ≤ KV →
      0 < eV →
      ϑ₀ ≤ γF / 8 →
      ϑ₀ * M ≤ 1 →
      0 ≤ εc →
      0 ≤ CK →
      εc ≤ qx →
      eV ^ (1 / 4 - 7 * εV) ≤ 1 / 8 →
      CK ≤ CH * sF ^ 2 →
      2 ≤ CH →
      0 ≤ εc' →
      εc' ≤ qx →
      0 ≤ C₁ →
      C₁ * sF ^ 2 ≤ CK →
    |ProbabilityTheory.centeredMixedDeriv dd c₀ cs ψ| ^ (1 / (Fintype.card ↥F : ℝ)) ≤
        (dd.factorial : ℝ) / rt ^ dd * (2 * Real.exp 1 * κ₁ ^ sκ + ν) ∧
      (dd.factorial : ℝ) / rt ^ dd * (2 * Real.exp 1 * κ₁ ^ sκ + ν) ≤
        8 * (dd.factorial : ℝ) / rt ^ dd * κ₁ ^ sκ := by
  have hL1 : 1 < L := lt_of_lt_of_le (by norm_num) hL8
  have hL1r : (1 : ℝ) ≤ L := Nat.one_le_cast.2 hL1.le
  have H := exists_rpow_abs_centeredMixedDeriv_le_of_stopIdentity_flowStop hρ hρ1 L hL hL8 hL2400
    hα0 hα1 bE hbE hLfl hε hε200 hεα hαh0 hαh1
  refine H.elim fun 𝒮 H ↦ H.2.elim fun a H' ↦ ⟨𝒮, H.1, a, H'.1, fun κ hκ1 hκ2 CF CPph γw hγw hCF
    κd hκd1 hκd2 p₀ ↦ ?_⟩
  refine ((H'.2 κ hκ1 hκ2 CF CPph γw hγw hCF κd hκd1 hκd2 p₀).and
    (exists_chargeCeiling_seamStop_chamberTerminalDensity_add_twist_eq_mul_tower_marks hρ hρ1 L hL
      hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hε200 hεα p₀)).mono fun m hm ps ↦ ?_
  refine (hm.1 ps).elim fun ē₁ HA ↦ (hm.2 ps).elim fun ē₃ H3 ↦
    ⟨min ē₁ ē₃, lt_min HA.1 H3.1, ?_⟩
  intro rf T K vK mbar cf a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 k₀ hk₀ k b1 b2 b3 b4 q hqv αχ hαχ Cd
    hCd β z η r B c1 c2 c3 c4 c5 c6 c7 c8 c9 p v d1 d2 F hF h e Cβ Dβ hh he e3 e4 e5 hCβ e7 ĉ hĉ μm
    f1 f2 f3 f4 mj ej μ qc αc 𝔓X 𝔓 ℓ₀ txp g₁ pβ Cfr Bwr B₁ tx rt vt mt εv Ystop P hB₀ h28 pt hpt1
    hpt
  have hqpos : ∀ i, 0 < q i := fun i ↦ by
    rw [hqv i]
    exact Real.exp_pos _
  have hCβ0 : 0 < Cβ := by
    rw [hCβ]
    exact mul_pos (mul_pos (mul_pos two_pos (Real.sqrt_pos.2 hh))
      (add_pos_of_pos_of_nonneg (add_pos one_pos hh) (by positivity))) c4
  have xrad1 : tx * (√h * Cβ) ≤ q (k₀ + 1) ^ (3 * ε) :=
    (markRadii_pos_and_radius_conditions (ε := ε) (hqpos (k₀ + 1)) hh hCβ0).1.2
  have xrad : tx * (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B)) ≤
      Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) ^ (3 * ε) := by
    rw [← hCβ, ← hqv]
    exact xrad1
  have xηh : η * ((L ^ (k₀ + 1) : ℕ) : ℝ) ≤ h := by
    rcases e5 with e5 | e5 <;> rw [e5]
    · exact div_le_self hh.le hL1r
    · exact div_le_self hh.le (one_le_pow₀ hL1r)
  have xesh : q (k₀ + 1) ≤ e * √h := by
    rw [e4]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt xηh) he.le
  have xesh' : Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) ≤ e * √h := by
    rw [← hqv]
    exact xesh
  intro Ωsf G hGθ
  have hAS := HA.2 rf T K vK mbar cf a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 (a11.trans (min_le_left _ _)) k₀
    hk₀ b1 b2 b3 b4 q hqv αχ hαχ Cd hCd β z η r B c1 c2 c3 c4 c5 c6 c7 c8 c9 p v d1 d2 F hF h e Cβ
    Dβ hh he e3 e4 e5 hCβ e7 ĉ hĉ μm f1 f2 f3 f4 mt εv Ystop hB₀ h28 pt hpt1 hpt
    (H3.2 rf T K vK mbar cf a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 (a11.trans (min_le_right _ _)) k₀ hk₀ p
      η e B r h β z v F d1 c1 c2 he c4 c3 c5 c6 c7 c8 xηh d2 hF xesh' ĉ hĉ ej mj
      (by change q 0 = _; rw [hqv 0, Nat.sub_zero]) rfl vt rfl tx xrad pt (zero_le_one.trans hpt1)
      hpt)
  -- unfold the statement's local definitions: the goal then matches the instantiated stop-identity
  -- form syntactically, and the final application stays within the default heartbeat budget
  dsimp only [k, mj, ej, μ, qc, αc, 𝔓X, 𝔓, ℓ₀, txp, g₁, pβ, Cfr, Bwr, B₁, tx, rt, vt, P, Ωsf]
  exact hAS G (fun t ht θ _ ↦ hGθ t ht θ)

end AbelianGauge

/-- info:
'AbelianGauge.exists_rpow_abs_centeredMixedDeriv_le_of_stopIdentity_flowStop'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_rpow_abs_centeredMixedDeriv_le_of_stopIdentity_flowStop

/-- info:
'AbelianGauge.exists_rpow_abs_centeredMixedDeriv_le_of_seam_flowStop'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_rpow_abs_centeredMixedDeriv_le_of_seam_flowStop
