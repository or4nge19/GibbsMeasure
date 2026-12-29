/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceFreeJetFlowStop
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceStopObjects

/-!
# The free jet at the stop of the tuned flow, on the named free logarithm

QED3.tex 31a47c5 eq:interacting-free-jet (l.18413–18421): the statement
`exists_norm_iteratedDeriv_cexp_oneCellFreeLog_le_of_seam_flowStop` with the free logarithm at the
stop written as `chamberStopFreeLog` (eq:interacting-one-cell-free-log l.18195–18198).

* `AbelianGauge.exists_norm_iteratedDeriv_cexp_chamberStopFreeLog_le_of_seam_flowStop`

## References

* QED3.tex 31a47c5: l.18195–18198, l.18413–18421.
-/

@[expose] public section

noncomputable section

open Finset Matrix ChamberDirac AffineSignedPerm LatticeGauge LatticeGauge.Abelian CubicalCell
open AbelianGauge.Extraction ExteriorAlgebra Filter Topology
open scoped NNReal ContDiff Matrix.Norms.L2Operator

namespace AbelianGauge

open SimpleGraph EuclideanSpace Polymer CubicalCochain

/-- WEAKER THAN THE PRINT, said first: everything said first in
`exists_norm_iteratedDeriv_cexp_oneCellFreeLog_le_of_seam_flowStop`.
**eq:interacting-free-jet at the stop of the tuned flow, on the named free logarithm** (QED3.tex
31a47c5 l.18413–18421), a REDUCTION. PREMISES, named first: those of
`exists_norm_iteratedDeriv_cexp_oneCellFreeLog_le_of_seam_flowStop`; nothing else. CONCLUSION: for
every cell `c` and `d ≠ 0`, `|(e^{ℓ_0(ĉ_c)})^{(d)}(0)| ≤ d!·(1/2)/t_x^d` with
`ℓ_0 = chamberStopFreeLog` at the stop level `k₀ + 1` and the fine mass `depthMass L m̄ K`. Proof:
that statement (`chamberStopFreeLog_def`). BINDER ORDER: as that statement. -/
theorem exists_norm_iteratedDeriv_cexp_chamberStopFreeLog_le_of_seam_flowStop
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
    let g₁ : ℝ := (1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm
    let pβ : ℝ := (D / (η * ((L ^ (k₀ + 1) : ℕ) : ℝ)) + 2 * ((L ^ m : ℕ) : ℝ) + 4) ^ 3
    let Cfr : ℝ := 2592 * Cd * count₀ * Cβ ^ 2 *
      (((L ^ m : ℕ) : ℝ) ^ 2 * D ^ 3 * ((L : ℝ) ^ 4 / h ^ 2) + 8 * ((L ^ m : ℕ) : ℝ) ^ 5 * h)
    let Bwr : ℝ := 16 * Real.exp 6 * Cd * ((L ^ m : ℕ) : ℝ) ^ 3 * count₀ * pβ *
      Real.exp (-((L * chamberFlowSide L m T K (k₀ + 1) : ℕ) : ℝ))
    let B₁ : ℝ := 16 * g₁ * (1328 * 𝒮 ^ 2) * pβ * q (k₀ + 1) ^ (2 * ε)
    let tx₀ : ℝ := q (k₀ + 1) ^ (3 * ε) / (1 + √h * Cβ)
    Cfr * q (k₀ + 1) ^ (4 * ε) + Bwr + B₁ ≤ 1 / 4 →
    ∀ (c : Fin 3 → ℕ) (dd : ℕ), dd ≠ 0 →
      ‖iteratedDeriv dd (fun s ↦ Complex.exp
          (chamberStopFreeLog ρ L m T K (k₀ + 1) (depthMass L mbar K) q αχ (ĉ c) s)) 0‖ ≤
        (dd.factorial : ℝ) * (1 / 2) / (4 * (tx₀ / 4)) ^ dd :=
  exists_norm_iteratedDeriv_cexp_oneCellFreeLog_le_of_seam_flowStop hρ hρ1 L hL hL8 hL2400 hα0
    hα1 bE hbE hLfl hε hε200 hεα hαh0 hαh1

end AbelianGauge
