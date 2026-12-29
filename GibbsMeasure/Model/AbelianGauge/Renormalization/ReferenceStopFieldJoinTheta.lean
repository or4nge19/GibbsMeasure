/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceFreeInputsLeafData
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceFrameClosedConditionsLeafData
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceRootFlowStopOrders
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceProjectedScalarBounds
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceTopPairLeafData
public import GibbsMeasure.Model.AbelianGauge.Renormalization.StopTreeRepresentation
public import GibbsMeasure.Model.AbelianGauge.Renormalization.StopTerminalInputPhotonBase
public import GibbsMeasure.Model.AbelianGauge.Renormalization.SmallFieldMeasureAnyMass
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceComplementStopIdentity
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeReferenceThetaSeam
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeReferenceThetaFlowStop
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceStopFieldJoinBridges
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeMixedLogarithmDepthCharge
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceStopLogHeadPremises
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceTreeConstants
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceStopFieldJoin
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceStopFieldJoinPremises
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceStopFieldJoinRows
public import GibbsMeasure.Model.AbelianGauge.Renormalization.PhotonWeakenedBounds
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceStopTreeConditions
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceStopMarkDirections
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceTailDerivativeSplit
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceCellBoxHolomorphic
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceRootZeroProbe
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceStopFieldLeafData
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceRootThetaBoxMixed

/-!
# The join of the reference frame at the leaf's data: the premise `hΘ` from the named premises

QED3.tex 31a47c5 thm:interacting-reference-error, eq:interacting-Theta-bound l.19335–19345 at the
reference roots of the top tuned pair, at the leaf's data, as the premise `hΘ` of
`referenceRoot_chamberTunedPair_le_probeBall_of_forall_order_referenceRoot_le` for `ρ < 1`, and
then the premise `hroot` of `exists_commonPair_referenceWick_le_of_referenceRemainder_probeBall`,
from the four named premises of the join (`ReferenceStopFieldJoinPremises`, compact form; a
discharger of the frame's let form composes through the conversion's `.1`). Three statements,
each within the default elaboration budget, and a witness:

* `AbelianGauge.forall_order_referenceRoot_le_leafData_of_stopRows`: at fixed response constants,
  from the bodies of the four premises at each datum (the frame
  `exists_forall_order_referenceRoot_le_of_topPair_flowStop_of_compl_freeLog_box_mixed` at the
  leaf's objects, its remaining rows from the carrier's statements at the leaf's data).
* `AbelianGauge.forall_order_referenceRoot_le_leafData_of_stopPremises_compact`: from the four
  premises at the defined objects (compact form).
* `AbelianGauge.referenceRoot_chamberTunedPair_le_probeBall_of_stopPremises`: the premise `hroot`
  of `exists_commonPair_referenceWick_le_of_referenceRemainder_probeBall` from the same premises.
* `AbelianGauge.referenceRoot_chamberTunedPair_le_probeBall_of_stopPremises_witness`: the premises
  other than the four named ones together at a leaf probe.

## References

* QED3.tex 31a47c5: l.19335–19345, l.19808–19816.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm CubicalCochain EuclideanSpace
open scoped Real ContDiff

namespace AbelianGauge

open Extraction Polymer CubicalCell Parametrix ChamberDirac Localization SimpleGraph Matrix

open Classical in
/-- WEAKER THAN THE PRINT, said first: a REDUCTION (below); the response constants `C^F_0 ≥ 1`,
`0 < γ^F_0 < 1` are given. RANGE: `0 < ρ < 1` is the print's range (QED3.tex 31a47c5 l.516), not
a weakening; it is narrower only than the consumer
`referenceRoot_chamberTunedPair_le_probeBall_of_forall_order_referenceRoot_le`,
which allows `ρ ≤ 1` (the leaf `exists_commonPair_referenceWick_le` has `ρ < 1`). **The premise
`hΘ` of the probe-ball leaf reduction from the stop rows
at each datum** (QED3.tex 31a47c5 eq:interacting-Theta-bound l.19335–19345 at the reference roots
of the top tuned pair, at the leaf's data), a REDUCTION. PREMISES, named first: at every datum of
`hΘ` with `N ≥ 3` (the charge `e_* = e^{-v̂_{K-k}}` written out), the bodies there of the four
named premises of the join: the right-hand sides of `stopKernelRows_oneCellLog_iff_compact`,
`stopLegRows_iff_compact`, `stopTreeLog_rows_iff_compact`, `stopLog_package_iff_compact` after
their cutoff. Conclusion: `hΘ` at that datum. Proof: the frame
`exists_forall_order_referenceRoot_le_of_topPair_flowStop_of_compl_freeLog_box_mixed` at the leaf's
constants and objects, its head from `exists_chargeCeiling_topPairFrame_closedConditions_leafData`,
its rows from the four bodies, `stopGeometryRows_leafData`,
`hasDerivAt_polymerInteraction_markDerivs_of_split`,
`exists_chargeCeiling_referenceTail_stopActivity_of_topPair`,
`exists_referenceTail_hF_hF'_hG'_stopLegMap_chamberPhotonField`, `treeConstants_conditions`,
`exists_chargeCeiling_treeConditions_referenceStop`, `norm_stopLog_single_sub_le_of_oneCellLog`,
`norm_stopLog_single_sub_le_of_oneCellLog_closedBall`,
`exists_equiv_referenceCellBox_compensatedMGF_eq_of_towerSize_eq` and
`differentiableOn_of_eqOn_add_twistAverage_setIntegral_fineWeight_div_marks`; the zero probe by
`forall_order_referenceRoot_le_of_copy_eq_zero`. No mass gap is claimed. -/
theorem forall_order_referenceRoot_le_leafData_of_stopRows {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
    {P : Type*} (adm : P → Prop) (β : P → Fin 3 → Fin 3 → ProbeSpace → ℝ)
    (hβ : ∀ p, adm p → ∀ μ ν, ContDiff ℝ ∞ (β p μ ν) ∧ HasCompactSupport (β p μ ν))
    (CF₀ γF₀ : ℝ) (hCF₀ : 1 ≤ CF₀) (hγ0 : 0 < γF₀) (hγ1' : γF₀ < 1) :
    ∀ (L : ℕ) [NeZero L] (hL : Odd L),
      61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 →
      ∀ {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)),
      IsReflectionEigenbasis bE →
      ∀ᶠ m in atTop, ∀ mbar : ℝ, 0 < mbar → mbar ≤ 1 → ∀ p : P, adm p →
      ∀ (z : ProbeSpace) (r : ℝ), (∀ μ ν y, β p μ ν y ≠ 0 → ‖y - z‖ ≤ r) → 0 ≤ r →
      ∀ B : ℝ, 0 < B → (∀ i μ ν y, |partialDeriv i (β p μ ν) y| ≤ B) →
        (∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (β p μ ν)) y| ≤ B) →
      ∃ eΘ : ℝ, 0 < eΘ ∧ ∀ e : ℝ, 0 < e → e ≤ eΘ →
      ∀ (vK : ℝ) (Tr ℓ : ℕ) [NeZero ℓ],
      vK = -Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)) →
      Tr + 1 = m + depthSizeExp L 2 vK 0 → L * ℓ = L ^ (Tr + (Int.log L mbar⁻¹).toNat) →
      ∃ NΘ : ℕ, ∀ N, NΘ ≤ N → ∀ w : ProbeLattice,
      (∀ y : ProbeSpace, ‖y - (z + latticePoint ((L : ℝ) ^ (-(N : ℤ))) w)‖ ≤ r + 2 →
        ∀ μ, ((ℓ * L ^ N : ℕ) : ℝ) * ((L : ℝ) ^ (-(N : ℤ)) / 2) / 8 ≤ y μ ∧
          y μ ≤ 7 * (((ℓ * L ^ N : ℕ) : ℝ) * ((L : ℝ) ^ (-(N : ℤ)) / 2)) / 8) →
      ∀ K k₀ : ℕ, K = N + (Int.log L mbar⁻¹).toNat → k₀ + 1 = stopLevel L m 2 Tr K vK →
      ∀ αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ, (∀ i, αχ i = fun _ ↦ Real.pi / Real.exp
        (-depthLogCharge L vK (K - i))) →
      ∀ ĉ₀ : LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m *
          chamberFlowSide L m Tr K (k₀ + 1))))) (Fin 3) → ℝ,
        (∀ l, ĉ₀ l = e⁻¹ * (√((L ^ (k₀ + 1) : ℕ) : ℝ))⁻¹ *
          periodizedSource (fun _ ↦ L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K
            (k₀ + 1)))) ((L : ℝ) ^ (-(N : ℤ)))
            (referenceCellForm (ℓ * L ^ N) ((L : ℝ) ^ (-(N : ℤ)))
              (latticePoint ((L : ℝ) ^ (-(N : ℤ))) w) (β p) 0)
            (LatticeLink.equivCubicalCell l)) →
      ∀ h Cβ rt κ₁ sκ : ℝ, h = ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) →
        Cβ = 2 * √h * (1 + h + 3 * h ^ 2) * B →
        rt = Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) ^ (3 * orderedEpsilon) / (1 + √h * Cβ) /
          4 →
        κ₁ = 6 * Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) ^ (1 / 4 - 9 * orderedEpsilon) → sκ
          = 1 / 2 →
      (∀ ĉ : (Fin 3 → ℕ) → LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m *
            chamberFlowSide L m Tr K (k₀ + 1))))) (Fin 3) → ℝ,
          (∀ c l, ĉ c l = e⁻¹ * (√((L ^ (k₀ + 1) : ℕ) : ℝ))⁻¹ *
            periodizedSource (fun _ ↦ L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K
              (k₀ + 1)))) ((L : ℝ) ^ (-(N : ℤ)))
              (referenceCellForm (ℓ * L ^ N) ((L : ℝ) ^ (-(N : ℤ)))
                (latticePoint ((L : ℝ) ^ (-(N : ℤ))) w) (β p) c)
              (LatticeLink.equivCubicalCell l)) →
        ∀ h Cβ : ℝ, h = ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) →
          Cβ = 2 * √h * (1 + h + 3 * h ^ 2) * B →
        let k : ℕ := k₀ + 1
        let F : Finset (Fin 3 → ℕ) := Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (2 * L)
        let tx : ℝ := Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) ^ (3 * orderedEpsilon) / (1 +
          √h * Cβ)
        let txp : ℝ := Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) ^ (3 * orderedEpsilon) / (√h *
          Cβ)
        let pt : ℝ := depthLogCharge L vK (K - (k₀ + 1)) ^ 19
        let Ωsf : Set ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) :=
            (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3)
            (L * (L ^ m * chamberFlowSide L m Tr K k)) pt
        let mt : ℝ := (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
            (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).1
        let εv : ℝ := (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
            (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).2
        let Ystop : (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3)
            → ℝ) → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k))))
            (Fin 3) → ℂ) → ℂ := fun A ζ ↦ chamberFlowStopDensity ρ L hL m Tr K vK orderedEpsilon
            (399 / 400) (7 * decay₀ + 7) bE mbar ((9 : ℕ) : ℝ) mt εv k₀ A ζ
        let P : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ) → LatticeLink
            (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ := fun θ A ↦ A +
            fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) ↦
            θ l.dir / (Real.exp (-depthLogCharge L vK (K - k)) *
            ((L * (L ^ m * chamberFlowSide L m Tr K k) : ℕ) : ℝ))
        let cθ : (Fin 3 → ℝ) → Fin 3 → ℝ := fun θ μ ↦ θ μ /
            (Real.exp (-depthLogCharge L vK (K - k)) * ((L * (L ^ m * chamberFlowSide L m Tr K k) :
            ℕ) : ℝ))
        let CFc : ℝ := 3 * responseScaleConst CF₀ γF₀
        let γF : ℝ := γF₀ / 2
        let M : ℝ := ((L ^ m : ℕ) : ℝ)
        let CH : ℝ := legDerivConst M CFc
        let CK : ℝ := 226 * responseScaleConst CFc γF ^ 2
        let C₁ : ℝ := 226 * CFc ^ 2
        let h_G : ℝ := 1 + √((1 - (L : ℝ)⁻¹)⁻¹ + ((L : ℝ)⁻¹ ^ 3)⁻¹)
        let ϑ₀ : ℝ := min ((L : ℝ)⁻¹ ^ 3 / (12 * Real.exp 1) / 2) (min (γF / 8) (1 / M))
        let M₁ : ℝ := 3 * Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) ^ (1 / 4 - 9 *
          orderedEpsilon)
        let εc : ℝ := √h * Cβ
        let εc' : ℝ := √h * Cβ
        let eV : ℝ := Real.exp (-depthLogCharge L vK (K - (k₀ + 1)))
        let εV : ℝ := orderedEpsilon
        let bN := Pi.basisFun ℂ (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) ×
            (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)
        let π' : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) →
            (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin
            2) → (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) := fun _ j ↦
            (ofLex j).1.1
        let dY : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) →
            (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) →
            (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) → ℝ := fun _ y y' ↦
            (ZMod.torusSupDist y y' : ℝ)
        let dJ : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) →
            (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin
            2) → (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ
            Fin 2) → ℕ := fun x i j ↦ ZMod.torusSupDist (π' x i) (π' x j)
        let Q : ↥F → Finset (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) := fun c ↦
            unitBlockSupport (L ^ k) (L * (L ^ m * chamberFlowSide L m Tr K k)) (ĉ c)
        let Qz : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ↥F → Finset
            (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) := fun _ c ↦ Q c
        let Kc : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → (↥F → ℂ) →
            (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin
            2) → (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ
            Fin 2) → ℂ := fun x t j j' ↦ chamberStopKernelDiff ρ L k
            (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl ((L : ℝ) ^ k * depthMass L mbar K)
              (Real.exp (-depthLogCharge L vK (K - k)))
            (αχ k) (fun c : ↥F ↦ ĉ c) cθ x t j j'
        (∀ x ∈ Ωsf, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx) → ExteriorAlgebra.treeRootNorm bN h_G
            (ExteriorAlgebra.diamWeight ϑ₀ (dJ x)) (∑ j, ∑ j', Kc x t j j' •
            (ExteriorAlgebra.ι ℂ (bN j) * ExteriorAlgebra.ι ℂ (bN j'))) ≤ 4 * h_G ^ 2 * CK * eV ^
            (2 * εV)) ∧
        (∃ (A₁f : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ↥F → (↥F → ℂ) →
            (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin
            2) → (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ
            Fin 2) → ℂ)
            (A₂f : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
                (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ↥F → ↥F → (↥F → ℂ) →
                (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ
                Fin 2) → (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) ×
                (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℂ)
            (Jr₁ : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
                (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ↥F → (↥F → ℂ) → Finset
                (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ
                Fin 2))
            (Jr₂ : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
                (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ↥F → ↥F → (↥F → ℂ) →
                Finset (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) ×
                (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)),
            (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ᶠ w in 𝓝
                (t c'), ∀ j j', HasDerivAt (fun z ↦ Kc x
                (Function.update (Function.update t c' w) c z) j j')
                (A₁f x c (Function.update t c' w) j j') (t c)) ∧
            (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ j j',
                HasDerivAt (fun w ↦ A₁f x c (Function.update t c' w) j j') (A₂f x c c' t j j')
                (t c')) ∧
            (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ j j', A₁f x c t j j' ≠ 0
                → j ∈ Jr₁ x c t) ∧
            (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ j j', A₂f x c
                c' t j j' ≠ 0 → j ∈ Jr₂ x c c' t) ∧
            (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ y,
                (((Jr₁ x c t).filter fun j ↦ π' x j = y).card : ℝ) ≤ 4) ∧
            (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ y,
                (((Jr₂ x c c' t).filter fun j ↦ π' x j = y).card : ℝ) ≤ 4) ∧
            (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ j y', ∑ j' ∈ univ.filter
                (fun j' ↦ π' x j' = y'), ‖A₁f x c t j j'‖ ≤ C₁ * εc * ∑ z ∈ Qz x c, Real.exp
                (-(γF * dY x (π' x j) z)) * Real.exp (-(γF * dY x z y'))) ∧
            (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ j' y, ∑ j ∈ univ.filter
                (fun j ↦ π' x j = y), ‖A₁f x c t j j'‖ ≤ C₁ * εc * ∑ z ∈ Qz x c, Real.exp
                (-(γF * dY x y z)) * Real.exp (-(γF * dY x z (π' x j')))) ∧
            (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ j y', ∑ j' ∈
                univ.filter (fun j' ↦ π' x j' = y'), ‖A₂f x c c' t j j'‖ ≤ CH ^ 2 * εc * εc' * ∑ z
                ∈ Qz x c, ∑ z' ∈ Qz x c', (Real.exp (-(γF * dY x (π' x j) z)) * Real.exp
                (-(γF * dY x z z')) * Real.exp (-(γF * dY x z' y')) + Real.exp
                (-(γF * dY x (π' x j) z')) * Real.exp (-(γF * dY x z' z)) * Real.exp
                (-(γF * dY x z y'))))) ∧
        ∃ g : ↥F → ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ℂ → ℂ,
            (∀ x ∈ Ωsf, ∀ c, ContinuousOn (g c x) (Metric.ball 0 txp)) ∧
            (∀ x ∈ Ωsf, ∀ c, Set.EqOn (Complex.exp ∘ g c x)
                (fun s ↦ Ystop (P x.1 x.2) (fun l ↦ ∑ u : ↥F, (Pi.single c s : ↥F → ℂ) u *
                (ĉ u l : ℂ)) / Ystop (P x.1 x.2) (fun l ↦ ∑ u : ↥F, (0 : ↥F → ℂ) u * (ĉ u l : ℂ)))
                (Metric.ball 0 txp)) ∧
            (∀ x ∈ Ωsf, ∀ c, g c x 0 = 0) ∧
            (∀ x ∈ Ωsf, ∀ c, ∀ s ∈ Metric.ball (0 : ℂ) txp, ‖g c x s -
                (chamberStopFreeLog ρ L m Tr K k (depthMass L mbar K) (fun i ↦ Real.exp
                  (-depthLogCharge L vK (K - i))) αχ (ĉ 0)) s‖ ≤ M₁)) →
      (∀ ĉ : (Fin 3 → ℕ) → LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m *
            chamberFlowSide L m Tr K (k₀ + 1))))) (Fin 3) → ℝ,
          (∀ c l, ĉ c l = e⁻¹ * (√((L ^ (k₀ + 1) : ℕ) : ℝ))⁻¹ *
            periodizedSource (fun _ ↦ L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K
              (k₀ + 1)))) ((L : ℝ) ^ (-(N : ℤ)))
              (referenceCellForm (ℓ * L ^ N) ((L : ℝ) ^ (-(N : ℤ)))
                (latticePoint ((L : ℝ) ^ (-(N : ℤ))) w) (β p) c)
              (LatticeLink.equivCubicalCell l)) →
        ∀ h Cβ : ℝ, h = ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) →
          Cβ = 2 * √h * (1 + h + 3 * h ^ 2) * B →
        let k : ℕ := k₀ + 1
        let F : Finset (Fin 3 → ℕ) := Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (2 * L)
        let tx : ℝ := Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) ^ (3 * orderedEpsilon) / (1 +
          √h * Cβ)
        let pt : ℝ := depthLogCharge L vK (K - (k₀ + 1)) ^ 19
        let Ωsf : Set ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) :=
            (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3)
            (L * (L ^ m * chamberFlowSide L m Tr K k)) pt
        let cθ : (Fin 3 → ℝ) → Fin 3 → ℝ := fun θ μ ↦ θ μ /
            (Real.exp (-depthLogCharge L vK (K - k)) * ((L * (L ^ m * chamberFlowSide L m Tr K k) :
            ℕ) : ℝ))
        let CFc : ℝ := 3 * responseScaleConst CF₀ γF₀
        let γF : ℝ := γF₀ / 2
        let M : ℝ := ((L ^ m : ℕ) : ℝ)
        let hLc : ℝ := 6 * responseScaleConst CFc γF
        let CH : ℝ := legDerivConst M CFc
        let ϑ₀ : ℝ := min ((L : ℝ)⁻¹ ^ 3 / (12 * Real.exp 1) / 2) (min (γF / 8) (1 / M))
        let εc : ℝ := √h * Cβ
        let εc' : ℝ := √h * Cβ
        let bM := Pi.basisFun ℂ (ActivityLeg (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k)))
            (L ^ k * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2)
        let bN := Pi.basisFun ℂ (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) ×
            (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)
        let 𝒳 : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → Finset
            (Finset (Fin 3 → ZMod (L * chamberFlowSide L m Tr K k))) := fun _ ↦ connectedPolymers
            (L * chamberFlowSide L m Tr K k)
        let π' : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) →
            (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin
            2) → (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) := fun _ j ↦
            (ofLex j).1.1
        let dY : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) →
            (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) →
            (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) → ℝ := fun _ y y' ↦
            (ZMod.torusSupDist y y' : ℝ)
        let Q : ↥F → Finset (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) := fun c ↦
            unitBlockSupport (L ^ k) (L * (L ^ m * chamberFlowSide L m Tr K k)) (ĉ c)
        let Qz : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ↥F → Finset
            (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) := fun _ c ↦ Q c
        let Pz : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ↥F → Finset
            (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) := fun x c ↦
            torusSupNeighbourhood (Qz x c) (L ^ m + 1)
        let Xp : (Finset (Fin 3 → ZMod (L * chamberFlowSide L m Tr K k))) → Finset
            (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) := fun X ↦
            polymerUnitNeighbourhood (L ^ m) (L * chamberFlowSide L m Tr K k) X
        let eX : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) →
            (Finset (Fin 3 → ZMod (L * chamberFlowSide L m Tr K k))) →
            (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin
            2) → ℕ := fun x X j ↦ ZMod.setTorusSupDist {π' x j} (Xp X)
        let pos : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) →
            (ActivityLeg (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k))) (L ^ k * L ^ m)
            (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) → Fin 2 → (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) := fun _ i o ↦ chamberLegPosition L k
            (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl (L ^ k * L ^ m) (ofLex i).1 o
        let Hf : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → (↥F → ℂ) →
            ((ActivityLeg (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k))) (L ^ k * L ^ m)
            (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) → ℂ) →ₗ[ℂ] ((((Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℂ) :=
            fun x t ↦ chamberStopLegMap ρ L k (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl
            ((L : ℝ) ^ k * depthMass L mbar K) (Real.exp (-depthLogCharge L vK (K - k))) (399 / 400)
              (αχ k) (L ^ k * L ^ m)
            (fun c : ↥F ↦ ĉ c) cθ x t
        let supp : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) (Fin 3) → ℝ) → Finset
            (Fin 3 → ZMod (L * chamberFlowSide L m Tr K (k₀ + 1))) → Finset
            (ActivityLeg (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))))
            (L ^ (k₀ + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) := fun _ X ↦ univ.filter fun g ↦ g ∈
            activityLegs ((Int.castAddHom (ZMod (L ^ (k₀ + 1) *
            (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))))).compLeft (Fin 3))
            (L ^ (k₀ + 1) * L ^ m) (L * chamberFlowSide L m Tr K (k₀ + 1)) X
        (∀ x ∈ Ωsf, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∑ j, ‖bN.repr
            (Hf x t (bM i)) j‖ * Real.exp (ϑ₀ * eX x X j) ≤ hLc) ∧
            (∀ x ∈ Ωsf, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀ j,
                ‖bN.repr (Hf x t (bM i)) j‖ * Real.exp (ϑ₀ * eX x X j) ≤ Real.exp
                (-(γF / 4 * eX x X j)) * hLc) ∧
        ∀ (gF : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ↥F → (↥F → ℂ) →
            ((ActivityLeg (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k))) (L ^ k * L ^ m)
            (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) → ℂ) →ₗ[ℂ] ((((Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℂ))
            (GF : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
                (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ↥F → ↥F → (↥F → ℂ) →
                ((ActivityLeg (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k))) (L ^ k * L ^ m)
                (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) → ℂ) →ₗ[ℂ] ((((Fin 3 → ZMod
                (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℂ)),
            (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ᶠ w in 𝓝
                (t c'), ∀ i j, HasDerivAt (fun z ↦ bN.repr
                (Hf x (Function.update (Function.update t c' w) c z) (bM i)) j)
                (bN.repr (gF x c (Function.update t c' w) (bM i)) j) (t c)) →
            (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ i j, HasDerivAt
                (fun w ↦ bN.repr (Hf x (Function.update t c w) (bM i)) j)
                (bN.repr (gF x c t (bM i)) j) (t c)) →
            (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ i j,
                HasDerivAt (fun w ↦ bN.repr (gF x c (Function.update t c' w) (bM i)) j)
                (bN.repr (GF x c c' t (bM i)) j) (t c')) →
            (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X,
                ∀ y', ∑ j ∈ univ.filter (fun j ↦ π' x j = y'), ‖bN.repr (gF x c t (bM i)) j‖ ≤ CH *
                εc * ∑ k, ∑ z ∈ Pz x c, Real.exp (-(γF * dY x (pos x i k) z)) * Real.exp
                (-(γF * dY x z y'))) ∧
            (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X,
                ∀ y', ∑ j ∈ univ.filter (fun j ↦ π' x j = y'), ‖bN.repr (gF x c t (bM i)) j‖ ≤ CH *
                εc' * ∑ k, ∑ z ∈ Pz x c, Real.exp (-(γF * dY x (pos x i k) z)) * Real.exp
                (-(γF * dY x z y'))) ∧
            (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x, ∀ i
                ∈ supp x X, ∀ y', ∑ j ∈ univ.filter (fun j ↦ π' x j = y'), ‖bN.repr
                (GF x c c' t (bM i)) j‖ ≤ CH ^ 2 * εc * εc' * ∑ k, ∑ z ∈ Pz x c, ∑ z' ∈ Pz x c',
                (Real.exp (-(γF * dY x (pos x i k) z)) * Real.exp (-(γF * dY x z z')) * Real.exp
                (-(γF * dY x z' y')) + Real.exp (-(γF * dY x (pos x i k) z')) * Real.exp
                (-(γF * dY x z' z)) * Real.exp (-(γF * dY x z y'))))) →
      (∀ ĉ : (Fin 3 → ℕ) → LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m *
            chamberFlowSide L m Tr K (k₀ + 1))))) (Fin 3) → ℝ,
          (∀ c l, ĉ c l = e⁻¹ * (√((L ^ (k₀ + 1) : ℕ) : ℝ))⁻¹ *
            periodizedSource (fun _ ↦ L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K
              (k₀ + 1)))) ((L : ℝ) ^ (-(N : ℤ)))
              (referenceCellForm (ℓ * L ^ N) ((L : ℝ) ^ (-(N : ℤ)))
                (latticePoint ((L : ℝ) ^ (-(N : ℤ))) w) (β p) c)
              (LatticeLink.equivCubicalCell l)) →
        ∀ h Cβ : ℝ, h = ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) →
          Cβ = 2 * √h * (1 + h + 3 * h ^ 2) * B →
        let k : ℕ := k₀ + 1
        let F : Finset (Fin 3 → ℕ) := Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (2 * L)
        let tx : ℝ := Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) ^ (3 * orderedEpsilon) / (1 +
          √h * Cβ)
        let pt : ℝ := depthLogCharge L vK (K - (k₀ + 1)) ^ 19
        let Ωsf : Set ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) :=
            (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3)
            (L * (L ^ m * chamberFlowSide L m Tr K k)) pt
        let cθ : (Fin 3 → ℝ) → Fin 3 → ℝ := fun θ μ ↦ θ μ /
            (Real.exp (-depthLogCharge L vK (K - k)) * ((L * (L ^ m * chamberFlowSide L m Tr K k) :
            ℕ) : ℝ))
        let γF : ℝ := γF₀ / 2
        let M : ℝ := ((L ^ m : ℕ) : ℝ)
        let rs : ℝ := ((L * chamberFlowSide L m Tr K k : ℕ) : ℝ)
        let dsep : ℝ := M * rs / (8 * L) - 1
        let h_G : ℝ := 1 + √((1 - (L : ℝ)⁻¹)⁻¹ + ((L : ℝ)⁻¹ ^ 3)⁻¹)
        let ϑ₀ : ℝ := min ((L : ℝ)⁻¹ ^ 3 / (12 * Real.exp 1) / 2) (min (γF / 8) (1 / M))
        let αG : ℝ := 2 * (1 - (L : ℝ)⁻¹)⁻¹ + 4 * Real.exp 1 * ((L : ℝ)⁻¹ ^ 3)⁻¹ *
            (24 / ((L : ℝ)⁻¹ ^ 3 / (12 * Real.exp 1))) ^ 3
        let bN := Pi.basisFun ℂ (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) ×
            (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)
        let 𝒳 : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → Finset
            (Finset (Fin 3 → ZMod (L * chamberFlowSide L m Tr K k))) := fun _ ↦ connectedPolymers
            (L * chamberFlowSide L m Tr K k)
        let π' : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) →
            (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin
            2) → (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) := fun _ j ↦
            (ofLex j).1.1
        let Q : ↥F → Finset (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) := fun c ↦
            unitBlockSupport (L ^ k) (L * (L ^ m * chamberFlowSide L m Tr K k)) (ĉ c)
        let Qz : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ↥F → Finset
            (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) := fun _ c ↦ Q c
        let dPs : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ↥F →
            (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) → ℕ := fun x c y ↦
            ZMod.setTorusSupDist {y} (Qz x c)
        let dP : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ↥F →
            (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin
            2) → ℕ := fun x c j ↦ dPs x c (π' x j)
        let d : ↥F → ↥F → ℝ := fun c c' ↦ markSeparation Q dsep c c'
        let Hf : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → (↥F → ℂ) →
            ((ActivityLeg (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k))) (L ^ k * L ^ m)
            (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) → ℂ) →ₗ[ℂ] ((((Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℂ) :=
            fun x t ↦ chamberStopLegMap ρ L k (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl
            ((L : ℝ) ^ k * depthMass L mbar K) (Real.exp (-depthLogCharge L vK (K - k))) (399 / 400)
              (αχ k) (L ^ k * L ^ m)
            (fun c : ↥F ↦ ĉ c) cθ x t
        let Kc : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → (↥F → ℂ) →
            (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin
            2) → (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ
            Fin 2) → ℂ := fun x t j j' ↦ chamberStopKernelDiff ρ L k
            (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl ((L : ℝ) ^ k * depthMass L mbar K)
              (Real.exp (-depthLogCharge L vK (K - k)))
            (αχ k) (fun c : ↥F ↦ ĉ c) cθ x t j j'
        let μs : ℕ → ℝ := fun i ↦ (chamberFlowPairProducedOf ρ L m Tr K vK orderedEpsilon
            (399 / 400) (7 * decay₀ + 7) mbar ((9 : ℕ) : ℝ)
            (chamberFlowProjectedFamily L hL m Tr K bE)
            (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7) ρ
            bE mbar ((9 : ℕ) : ℝ) 2).1 i).1
        let mtc : ℂ := ((μs (k₀ + 1) : ℝ) : ℂ)
        let E : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) (Fin 3) → ℝ) → Finset
            (Fin 3 → ZMod (L * chamberFlowSide L m Tr K (k₀ + 1))) → (↥F → ℂ) → ExteriorAlgebra ℂ
            (ActivityLeg (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))))
            (L ^ (k₀ + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ) := fun x X u ↦ localInteraction
            (fun y : ChamberSite (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K
            (k₀ + 1)))) ↦ cubeIndex (L ^ (k₀ + 1) * L ^ m) (L * chamberFlowSide L m Tr K (k₀ + 1))
            y.1) (fun b : ChamberSite (L ^ (k₀ + 1) * (L *
            (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) × (Fin 2 ⊕ Fin 2) ↦
            (toLex (Sum.inl b, 0) : ActivityLeg (L ^ (k₀ + 1) *
            (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) (L ^ (k₀ + 1) * L ^ m)
            (Fin 2 ⊕ Fin 2) ×ₗ Fin 2)) (fun b : ChamberSite (L ^ (k₀ + 1) *
            (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) × (Fin 2 ⊕ Fin 2) ↦
            (toLex (Sum.inl b, 1) : ActivityLeg (L ^ (k₀ + 1) *
            (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) (L ^ (k₀ + 1) * L ^ m)
            (Fin 2 ⊕ Fin 2) ×ₗ Fin 2)) (((L ^ (k₀ + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48) mtc
            (fun X ↦ extendFamily _ (chamberFlowPairActivityOf ρ L m Tr K vK orderedEpsilon
            (399 / 400) (7 * decay₀ + 7) mbar ((9 : ℕ) : ℝ)
            (chamberFlowProjectedFamily L hL m Tr K bE) μs (k₀ + 1)).1.1 X
            (chamberPhotonField L (k₀ + 1) (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))) rfl
            (x.2 + fun l : LatticeLink (Fin 3 → ZMod (L *
            (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) (Fin 3) ↦ x.1 l.dir /
            (Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) *
            ((L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)) : ℕ) : ℝ))), fun l ↦ ∑ u' : ↥F, u u'
            * (ĉ u' l : ℂ))) X
        let W : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → (↥F → ℂ) → ℂ := fun x t ↦
            chamberStopTreeLog ρ L k (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl
            ((L : ℝ) ^ k * depthMass L mbar K) (Real.exp (-depthLogCharge L vK (K - k))) (399 / 400)
              (αχ k) (L ^ k * L ^ m)
            (fun c : ↥F ↦ ĉ c) cθ x (𝒳 x) (E x) t
        (∀ x ∈ Ωsf, AnalyticOnNhd ℂ (W x) (Set.univ.pi fun _ : ↥F ↦ Metric.ball (0 : ℂ) tx)) ∧
        ∀ (DVf : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ↥F → (↥F → ℂ) →
            ExteriorAlgebra ℂ ((((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) ×
            (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℂ))
            (DDVf : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
                (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ↥F → ↥F → (↥F → ℂ) →
                ExteriorAlgebra ℂ ((((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) ×
                (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℂ)),
            (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ᶠ w in 𝓝
                (t c'), ∀ S, HasDerivAt (fun z ↦ bN.ExteriorAlgebra.repr
                (-(∑ j, ∑ j', Kc x (Function.update (Function.update t c' w) c z) j j' •
                (ExteriorAlgebra.ι ℂ (bN j) * ExteriorAlgebra.ι ℂ (bN j'))) + ∑ X ∈ 𝒳 x,
                ExteriorAlgebra.map (Hf x (Function.update (Function.update t c' w) c z))
                (E x X (Function.update (Function.update t c' w) c z)) - algebraMap ℂ
                (ExteriorAlgebra ℂ ((((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) ×
                (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℂ)) (∑ X ∈ 𝒳 x, ExteriorAlgebra.algebraMapInv
                (E x X (Function.update (Function.update t c' w) c z)))) S)
                (bN.ExteriorAlgebra.repr (DVf x c (Function.update t c' w)) S) (t c)) →
            (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ S, HasDerivAt
                (fun w ↦ bN.ExteriorAlgebra.repr (DVf x c (Function.update t c' w)) S)
                (bN.ExteriorAlgebra.repr (DDVf x c c' t) S) (t c')) →
            (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ‖iteratedFDeriv
                ℂ 2 (W x - (fun u ↦ ∑ X ∈ 𝒳 x, ExteriorAlgebra.algebraMapInv (E x X u))) t
                ![Pi.single c 1, Pi.single c' 1]‖ ≤ 2 * ExteriorAlgebra.treeSumNorm bN h_G
                (fun _ ↦ 1) (DDVf x c c' t) + 2 * αG * ExteriorAlgebra.treeSumNorm bN h_G
                (ExteriorAlgebra.setDistWeight ϑ₀ (dP x c)) (DVf x c t) *
                ExteriorAlgebra.treeRootNorm bN h_G (ExteriorAlgebra.setDistWeight ϑ₀ (dP x c'))
                (DVf x c' t) * Real.exp (-ϑ₀ * d c c'))) →
      (∀ ĉ : (Fin 3 → ℕ) → LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m *
            chamberFlowSide L m Tr K (k₀ + 1))))) (Fin 3) → ℝ,
          (∀ c l, ĉ c l = e⁻¹ * (√((L ^ (k₀ + 1) : ℕ) : ℝ))⁻¹ *
            periodizedSource (fun _ ↦ L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K
              (k₀ + 1)))) ((L : ℝ) ^ (-(N : ℤ)))
              (referenceCellForm (ℓ * L ^ N) ((L : ℝ) ^ (-(N : ℤ)))
                (latticePoint ((L : ℝ) ^ (-(N : ℤ))) w) (β p) c)
              (LatticeLink.equivCubicalCell l)) →
        ∀ h Cβ : ℝ, h = ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) →
          Cβ = 2 * √h * (1 + h + 3 * h ^ 2) * B →
        let k : ℕ := k₀ + 1
        let F : Finset (Fin 3 → ℕ) := Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (2 * L)
        let tx : ℝ := Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) ^ (3 * orderedEpsilon) / (1 +
          √h * Cβ)
        let rt : ℝ := tx / 4
        let pt : ℝ := depthLogCharge L vK (K - (k₀ + 1)) ^ 19
        let Ωsf : Set ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) :=
            (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3)
            (L * (L ^ m * chamberFlowSide L m Tr K k)) pt
        let mt : ℝ := (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
            (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).1
        let εv : ℝ := (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
            (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).2
        let Ystop : (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3)
            → ℝ) → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k))))
            (Fin 3) → ℂ) → ℂ := fun A ζ ↦ chamberFlowStopDensity ρ L hL m Tr K vK orderedEpsilon
            (399 / 400) (7 * decay₀ + 7) bE mbar ((9 : ℕ) : ℝ) mt εv k₀ A ζ
        let P : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ) → LatticeLink
            (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ := fun θ A ↦ A +
            fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) ↦
            θ l.dir / (Real.exp (-depthLogCharge L vK (K - k)) *
            ((L * (L ^ m * chamberFlowSide L m Tr K k) : ℕ) : ℝ))
        let cθ : (Fin 3 → ℝ) → Fin 3 → ℝ := fun θ μ ↦ θ μ /
            (Real.exp (-depthLogCharge L vK (K - k)) * ((L * (L ^ m * chamberFlowSide L m Tr K k) :
            ℕ) : ℝ))
        let μs : ℕ → ℝ := fun i ↦ (chamberFlowPairProducedOf ρ L m Tr K vK orderedEpsilon
            (399 / 400) (7 * decay₀ + 7) mbar ((9 : ℕ) : ℝ)
            (chamberFlowProjectedFamily L hL m Tr K bE)
            (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7) ρ
            bE mbar ((9 : ℕ) : ℝ) 2).1 i).1
        let mtc : ℂ := ((μs (k₀ + 1) : ℝ) : ℂ)
        let E : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) (Fin 3) → ℝ) → Finset
            (Fin 3 → ZMod (L * chamberFlowSide L m Tr K (k₀ + 1))) → (↥F → ℂ) → ExteriorAlgebra ℂ
            (ActivityLeg (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))))
            (L ^ (k₀ + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ) := fun x X u ↦ localInteraction
            (fun y : ChamberSite (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K
            (k₀ + 1)))) ↦ cubeIndex (L ^ (k₀ + 1) * L ^ m) (L * chamberFlowSide L m Tr K (k₀ + 1))
            y.1) (fun b : ChamberSite (L ^ (k₀ + 1) * (L *
            (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) × (Fin 2 ⊕ Fin 2) ↦
            (toLex (Sum.inl b, 0) : ActivityLeg (L ^ (k₀ + 1) *
            (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) (L ^ (k₀ + 1) * L ^ m)
            (Fin 2 ⊕ Fin 2) ×ₗ Fin 2)) (fun b : ChamberSite (L ^ (k₀ + 1) *
            (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) × (Fin 2 ⊕ Fin 2) ↦
            (toLex (Sum.inl b, 1) : ActivityLeg (L ^ (k₀ + 1) *
            (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) (L ^ (k₀ + 1) * L ^ m)
            (Fin 2 ⊕ Fin 2) ×ₗ Fin 2)) (((L ^ (k₀ + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48) mtc
            (fun X ↦ extendFamily _ (chamberFlowPairActivityOf ρ L m Tr K vK orderedEpsilon
            (399 / 400) (7 * decay₀ + 7) mbar ((9 : ℕ) : ℝ)
            (chamberFlowProjectedFamily L hL m Tr K bE) μs (k₀ + 1)).1.1 X
            (chamberPhotonField L (k₀ + 1) (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))) rfl
            (x.2 + fun l : LatticeLink (Fin 3 → ZMod (L *
            (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) (Fin 3) ↦ x.1 l.dir /
            (Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) *
            ((L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)) : ℕ) : ℝ))), fun l ↦ ∑ u' : ↥F, u u'
            * (ĉ u' l : ℂ))) X
        let W : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → (↥F → ℂ) → ℂ := fun x t ↦
            chamberStopTreeLog ρ L k (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl
            ((L : ℝ) ^ k * depthMass L mbar K) (Real.exp (-depthLogCharge L vK (K - k))) (399 / 400)
              (αχ k) (L ^ k * L ^ m)
            (fun c : ↥F ↦ ĉ c) cθ x (connectedPolymers (L * chamberFlowSide L m Tr K k)) (E x) t
        let D : (↥F → ℂ) → ℂ := fun t ↦ ∑ X ∈ connectedPolymers (L * chamberFlowSide L m Tr K k),
            chamberFlowAccumulatedDeterminant ρ L m Tr K (depthMass L mbar K) (fun i ↦ Real.exp
              (-depthLogCharge L vK (K - i))) αχ k X
            (fun l ↦ ∑ c : ↥F, t c * (ĉ c l : ℂ))
        ∃ G : (↥F → ℂ) → ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ℂ,
            (∀ t : ↥F → ℂ, (∀ i, ‖t i‖ < tx) → ∀ θ ∈ Set.univ.pi
                (fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi), ∀ A ∈ terminalSmall (Fin 3)
                (L * (L ^ m * chamberFlowSide L m Tr K k)) pt, Ystop (P θ A)
                (fun l ↦ ∑ u : ↥F, t u * (ĉ u l : ℂ)) = Ystop (P θ A)
                (fun l ↦ ∑ u : ↥F, (0 : ↥F → ℂ) u * (ĉ u l : ℂ)) * Complex.exp (G t (θ, A))) ∧
            (∀ x ∈ Ωsf, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → G t x = D t + W x t - W x 0) ∧
            (∀ t, Measurable fun x ↦ G t x) ∧
            ∃ Bt : ℝ,
            (∀ x ∈ Ωsf, ∀ t : ↥F → ℂ, (∀ c, ‖t c‖ = rt) → ‖Complex.exp (G t x)‖ ≤ Bt)) →
      ∃ ν : ℝ, ∀ dd : ℕ, dd ≠ 0 → dd ≤ 4 → ∀ c₀ : ℝ,
        (c₀ : ℂ) = iteratedDeriv dd (fun s ↦ Complex.exp
          (chamberStopFreeLog ρ L m Tr K (k₀ + 1) (depthMass L mbar K) (fun i ↦ Real.exp
            (-depthLogCharge L vK (K - i))) αχ ĉ₀ s)) 0 →
        referenceRoot (L * (ℓ * L ^ N)) (ℓ * L ^ N) L ![6, 6 * √2, 6 * √2, 6] ρ
            (depthMass L mbar K + (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon
              (399 / 400) (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).1)
            (Real.exp (-depthLogCharge L vK (K - 0))) ((L : ℝ) ^ (-(N : ℤ))) e c₀ (latticePoint ((L
              : ℝ) ^ (-(N : ℤ))) w) (β p)
            dd ≤
            (dd.factorial : ℝ) / rt ^ dd * (2 * Real.exp 1 * κ₁ ^ sκ + ν) ∧
          (dd.factorial : ℝ) / rt ^ dd * (2 * Real.exp 1 * κ₁ ^ sκ + ν) ≤
            8 * (dd.factorial : ℝ) / rt ^ dd * κ₁ ^ sκ := by
  intro L _ hLo hLfl κb _ bE hbE
  have hL : Odd L := hLo
  have hLD := leafData_flowParameters hLfl
  have hL8 := hLD.1
  have hL2400 := hLD.2.1
  have hL2 := hLD.2.2.1
  have hκd := hLD.2.2.2.1
  have hε0 := hLD.2.2.2.2.1
  have hε1 := hLD.2.2.2.2.2.1
  have hεα := hLD.2.2.2.2.2.2.1
  have hα0 := hLD.2.2.2.2.2.2.2.1
  have hα1 := hLD.2.2.2.2.2.2.2.2.1
  have hL13 : 13 ≤ L := le_trans (by norm_num) hL8
  have hL0 : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have H := exists_forall_order_referenceRoot_le_of_topPair_flowStop_of_compl_freeLog_box_mixed.{0}
    hρ hρ1 L hLo hL8 hL2400 hα0 hα1 bE hbE hLfl hε0 hε1 hεα (αh := 1 / 2) (by norm_num)
    (by norm_num)
  refine H.elim fun 𝒮 H ↦ H.2.elim fun a H' ↦ ?_
  refine (exists_reblockRate_of_two_le hL2).elim fun κ hκ ↦ ?_
  have hκ1 := hκ.1
  have hκ2 := hκ.2.1
  have hκ3 := hκ.2.2
  have HO0 := H'.2 κ hκ1 hκ2 (32 * a * Real.exp (27 * (κ + 2))) 0 0 le_rfl le_rfl
    (7 * decay₀ + 7) le_rfl hκd 9
  have HD00 := exists_chargeCeiling_analyticOnNhd_stopDeterminant_leafData hρ hρ1.le hLo hL13
  have HL00 := exists_chargeCeiling_analyticOnNhd_chamberStopFreeLog_leafData hρ hρ1.le hLo hL13
  refine (exists_photonConstants (ι := Fin 3) (θ := 0) le_rfl one_pos L hLo bE).elim
    fun CP hC ↦ hC.elim fun γP hC ↦ ?_
  have hCP4 := hC.1
  have hγP := hC.2.1
  have hP := hC.2.2.2.1
  have hCP0 : (0 : ℝ) ≤ CP := (by positivity : (0 : ℝ) ≤ 4 * Real.exp 2).trans hCP4
  refine (exists_referenceTail_hF_hF'_hG'_stopLegMap_chamberPhotonField.{0} hρ hρ1.le).elim
    fun 𝒮' H4 ↦ H4.2.elim fun M₀ H4 ↦ H4.elim fun cδ H4 ↦ ?_
  have HT30 := exists_chargeCeiling_referenceTail_stopActivity_of_topPair hρ hρ1 L hLo bE hbE hLfl
  have H5920 := exists_chargeCeiling_stopLegMap_conditions_leafData hLo hL13 𝒮' M₀ cδ H4.1 CP γP
    CF₀ γF₀
  have H16e := eventually_sixteen_le_mul_pow (half_pos hγ0) hL2
  refine (HO0.and ((exists_chargeCeiling_topPairFrame_closedConditions_leafData hLo hLfl).and
    ((eventually_exists_chargeCeiling_projectedScalarBounds hρ hρ1 L hLo hLfl bE hbE).and
    (HD00.and (HL00.and ((eventually_ge_atTop 1).and
    (HT30.and (H5920.and H16e)))))))).mono fun m hm ↦ ?_
  have HO1 := hm.1
  have HB0 := hm.2.1
  have HW0 := hm.2.2.1
  have HD1 := hm.2.2.2.1
  have HL1 := hm.2.2.2.2.1
  have hm1 : 1 ≤ m := hm.2.2.2.2.2.1
  have HT31 := hm.2.2.2.2.2.2.1
  have H5921 := hm.2.2.2.2.2.2.2.1
  have H16m := hm.2.2.2.2.2.2.2.2
  intro mbar hmbar hmbar1 p hp z r hsupp hr B hB hB1 hB2
  refine (HO1 ((19 : ℕ) : ℝ)).elim fun ē HO ↦ HW0.elim fun ēw HW ↦ ?_
  refine (HT31 ((19 : ℕ) : ℝ)).elim fun ē3 HT3 ↦ ?_
  refine (H5921 mbar hmbar hmbar1).elim fun e592 H592 ↦ ?_
  refine (HD1 mbar hmbar hmbar1).elim fun eD HD2 ↦ ?_
  refine (HL1 mbar hmbar hmbar1).elim fun eL HL2 ↦ ?_
  refine (exists_chargeCeiling_sixteen_mul_oneCellBound_le_leafData hL2 m hmbar).elim
    fun e16 H16 ↦ ?_
  have hCFc : 1 ≤ 3 * responseScaleConst CF₀ γF₀ := by
    have h24 : (1 : ℝ) ≤ 24 / γF₀ := (one_le_div hγ0).2 (by linarith only [hγ1'])
    have hp3 : (1 : ℝ) ≤ (24 / γF₀) ^ 3 := one_le_pow₀ h24
    have hm3 := mul_le_mul hCF₀ hp3 zero_le_one (zero_le_one.trans hCF₀)
    rw [responseScaleConst]
    linarith only [hm3]
  have HT8 := treeConstants_conditions (L := L) (lt_of_lt_of_le (by norm_num) hL8) hm1 hCFc
    (half_pos hγ0) (by linarith only [hγ1'])
  have hCd : 0 ≤ determinantCalibConst (32 * a * Real.exp (27 * (κ + 2))) 0 0
      ((L ^ m : ℕ) : ℝ) := determinantCalibConst_nonneg _ _ (Nat.cast_nonneg _)
  let CFc : ℝ := 3 * responseScaleConst CF₀ γF₀
  let γF : ℝ := γF₀ / 2
  let M : ℝ := ((L ^ m : ℕ) : ℝ)
  let CH : ℝ := legDerivConst M CFc
  let CK : ℝ := 226 * responseScaleConst CFc γF ^ 2
  let C₁ : ℝ := 226 * CFc ^ 2
  let h_G : ℝ := 1 + √((1 - (L : ℝ)⁻¹)⁻¹ + ((L : ℝ)⁻¹ ^ 3)⁻¹)
  let ϑ₀ : ℝ := min ((L : ℝ)⁻¹ ^ 3 / (12 * Real.exp 1) / 2) (min (γF / 8) (1 / M))
  let hLc : ℝ := 6 * responseScaleConst CFc γF
  let αG : ℝ := 2 * (1 - (L : ℝ)⁻¹)⁻¹ +
    4 * Real.exp 1 * ((L : ℝ)⁻¹ ^ 3)⁻¹ * (24 / ((L : ℝ)⁻¹ ^ 3 / (12 * Real.exp 1))) ^ 3
  let sF : ℝ := (24 / γF) ^ 3
  let KV : ℝ := count₀
  let CV : ℝ := 10 ^ 3 * CH ^ 2 * sF ^ 4 * KV
  let CF : ℝ := 32 * a * Real.exp (27 * (κ + 2))
  let Cd : ℝ := determinantCalibConst CF 0 0 M
  let CW : ℝ := 3 * CV * h_G ^ 2 + 2 * αG * CV ^ 2 * h_G ^ 4 + 4 * Real.exp 6 * Cd * M ^ 3 * KV
  have hαG : 0 ≤ αG := HT8.1
  have hϑ₀ : 0 < ϑ₀ := HT8.2.1
  have hKV : 1 ≤ KV := HT8.2.2.2.2.2.2.1
  have hCV : 0 ≤ CV := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg CH))
    (Even.pow_nonneg (by decide) sF)) (zero_le_one.trans hKV)
  have hCW : 0 ≤ CW := add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCV)
    (sq_nonneg _)) (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hαG) (sq_nonneg _))
    (Even.pow_nonneg (by decide) _))) (mul_nonneg (mul_nonneg (mul_nonneg
    (mul_nonneg (by norm_num) (Real.exp_pos _).le) hCd)
    (pow_nonneg (Nat.cast_nonneg _) 3)) (zero_le_one.trans hKV))
  refine (HB0 mbar hmbar hmbar1 r B hr hB 𝒮 Cd CW ϑ₀ ē hCd hCW hϑ₀
    HO.1 (Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (2 * L)) rfl).elim
    fun e₀ HB ↦ ?_
  have hsh : 0 < √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) :=
    Real.sqrt_pos.2 (Nat.cast_pos.2 (pow_pos hL0 _))
  refine (exists_chargeCeiling_treeConditions_referenceStop (L := L)
    (lt_of_lt_of_le (by norm_num) hL8) hε0 (hε1.trans_lt (by norm_num))
    (h := ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ)) (Nat.cast_pos.2 (pow_pos hL0 _)) m (r := 2)
    one_le_two hLc h_G CK αG count₀).elim fun e9 H9 ↦ ?_
  refine ⟨min (min (min e₀ (ēw / √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ)))
    (min e16 (min eD eL))) (min (ē3 / √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ)) (min e592 e9)),
    lt_min (lt_min (lt_min HB.1 (div_pos HW.1 hsh)) (lt_min H16.1 (lt_min HD2.1 HL2.1)))
    (lt_min (div_pos HT3.1 hsh) (lt_min H592.1 H9.1)),
    fun e he heΘ' vK Tr ℓ _ hvK hTr hℓ ↦ ?_⟩
  have hm1' := heΘ'.trans (min_le_left _ _)
  have heN := heΘ'.trans (min_le_right _ _)
  have heT3 : e ≤ ē3 / √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) := heN.trans (min_le_left _ _)
  have he592 : e ≤ e592 := (heN.trans (min_le_right _ _)).trans (min_le_left _ _)
  have he9 : e ≤ e9 := (heN.trans (min_le_right _ _)).trans (min_le_right _ _)
  have heB : e ≤ e₀ := (hm1'.trans (min_le_left _ _)).trans (min_le_left _ _)
  have heW : e ≤ ēw / √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) :=
    (hm1'.trans (min_le_left _ _)).trans (min_le_right _ _)
  have he16 : e ≤ e16 := (hm1'.trans (min_le_right _ _)).trans (min_le_left _ _)
  have heD : e ≤ eD :=
    ((hm1'.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have heL : e ≤ eL :=
    ((hm1'.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  refine ⟨3, fun N hN3 x hx K k₀ hK hk₀ αχ hαχ ĉ₀ hĉ₀ h Cβ rt κ₁ sκ hh hCβ
    hrt hκ₁ hsκ R1h R3h R4h R5h ↦ ?_⟩
  let q : ℕ → ℝ := fun i ↦ Real.exp (-depthLogCharge L vK (K - i))
  have hq : ∀ i, q i = Real.exp (-depthLogCharge L vK (K - i)) := fun _ ↦ rfl
  have hK3 : 3 ≤ K := by
    rw [hK]
    exact hN3.trans (Nat.le_add_right _ _)
  have HB' := HB.2 e he heB vK Tr N K ℓ hvK hTr hℓ hK hK3 k₀ hk₀
  have cc1 := HB'.1
  have ccr1 := HB'.2
  have cc2 := ccr1.1
  have ccr2 := ccr1.2
  have cc3 := ccr2.1
  have ccr3 := ccr2.2
  have cc4 := ccr3.1
  have ccr4 := ccr3.2
  have cc5 := ccr4.1
  have ccr5 := ccr4.2
  have cc6 := ccr5.1
  have ccr6 := ccr5.2
  have cc7 := ccr6.1
  have ccr7 := ccr6.2
  have cc8 := ccr7.1
  have ccr8 := ccr7.2
  have cc9 := ccr8.1
  have ccr9 := ccr8.2
  have cc10 := ccr9.1
  have ccr10 := ccr9.2
  have cc11 := ccr10.1
  have ccr11 := ccr10.2
  have cc12 := ccr11.1
  have ccr12 := ccr11.2
  have cc13 := ccr12.1
  have ccr13 := ccr12.2
  have cc14 := ccr13.1
  have ccr14 := ccr13.2
  have cc15 := ccr14.1
  have ccr15 := ccr14.2
  have cc16 := ccr15.1
  have ccr16 := ccr15.2
  have cc17 := ccr16.1
  have ccr17 := ccr16.2
  have cc18 := ccr17.1
  have ccr18 := ccr17.2
  have cc19 := ccr18.1
  have ccr19 := ccr18.2
  have cc20 := ccr19.1
  have ccr20 := ccr19.2
  have cc21 := ccr20.1
  have ccr21 := ccr20.2
  have cc22 := ccr21.1
  have ccr22 := ccr21.2
  have cc23 := ccr22.1
  have ccr23 := ccr22.2
  have cc24 := ccr23.1
  have ccr24 := ccr23.2
  have cc25 := ccr24.1
  have ccr25 := ccr24.2
  have cc26 := ccr25.1
  have ccr26 := ccr25.2
  have cc27 := ccr26.1
  have ccr27 := ccr26.2
  have cc28 := ccr27.1
  have ccr28 := ccr27.2
  have cc29 := ccr28.1
  have ccr29 := ccr28.2
  have cc30 := ccr29.1
  have ccr30 := ccr29.2
  have cc31 := ccr30.1
  have ccr31 := ccr30.2
  have cc32 := ccr31.1
  have ccr32 := ccr31.2
  have cc33 := ccr32.1
  have ccr33 := ccr32.2
  have cc34 := ccr33.1
  have ccr34 := ccr33.2
  have cc35 := ccr34.1
  have ccr35 := ccr34.2
  have cc36 := ccr35.1
  have ccr36 := ccr35.2
  have cc37 := ccr36.1
  have ccr37 := ccr36.2
  have cc38 := ccr37.1
  have ccr38 := ccr37.2
  have cc39 := ccr38.1
  have ccr39 := ccr38.2
  have cc40 := ccr39.1
  have ccr40 := ccr39.2
  have cc41 := ccr40.1
  have cc42 := ccr40.2
  have hew : e * √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) ≤ ēw := (le_div_iff₀ hsh).1 heW
  have HW' := HW.2 mbar hmbar hmbar1 e he hew vK Tr hvK hTr N K hK hK3
  have HD' := HD2.2 e he heD vK Tr N K ℓ hvK hTr hℓ hK hK3 k₀ hk₀ q hq αχ hαχ (β p) z r B hr hB
    (fun μ ν ↦ (hβ p hp μ ν).1) hsupp hB1 hB2 x hx
    (Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (2 * L)) cc16
    (fun c l ↦ e⁻¹ * (√((L ^ (k₀ + 1) : ℕ) : ℝ))⁻¹ *
      periodizedSource (fun _ ↦ L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K
        (k₀ + 1)))) ((L : ℝ) ^ (-(N : ℤ)))
        (referenceCellForm (ℓ * L ^ N) ((L : ℝ) ^ (-(N : ℤ)))
          (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) c) (LatticeLink.equivCubicalCell l))
    (fun _ _ ↦ rfl) h Cβ hh hCβ
  have HL' := HL2.2 e he heL vK Tr N K ℓ hvK hTr hℓ hK hK3 k₀ hk₀ q hq αχ hαχ (β p) z r B hr hB
    (fun μ ν ↦ (hβ p hp μ ν).1) hsupp hB1 hB2 x hx 0 ĉ₀ hĉ₀ h Cβ hh hCβ
  have H16' := H16.2 e he he16 vK Tr K hvK hTr hK3 q hq (k₀ + 1)
  have hh0 : (0 : ℝ) < h := by
    rw [hh]
    exact Nat.cast_pos.2 (pow_pos hL0 _)
  have hCβ0 : 0 < Cβ := by
    rw [hCβ]
    exact mul_pos (mul_pos (mul_pos two_pos (Real.sqrt_pos.2 hh0))
      (add_pos_of_pos_of_nonneg (add_pos one_pos hh0) (by positivity))) hB
  have hq0 : 0 < q (k₀ + 1) := by
    rw [hq]
    exact Real.exp_pos _
  have hrad := markRadii_pos_and_radius_conditions (ε := orderedEpsilon) hq0 hh0 hCβ0
  have htx0 := hrad.1.1
  subst hh hCβ hrt hκ₁ hsκ
  obtain rfl : ĉ₀ = fun l ↦ e⁻¹ * (√((L ^ (k₀ + 1) : ℕ) : ℝ))⁻¹ *
      periodizedSource (fun _ ↦ L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K
        (k₀ + 1)))) ((L : ℝ) ^ (-(N : ℤ)))
        (referenceCellForm (ℓ * L ^ N) ((L : ℝ) ^ (-(N : ℤ)))
          (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) 0) (LatticeLink.equivCubicalCell l) :=
    funext hĉ₀
  have R1 := R1h _ (fun _ _ ↦ rfl) _ _ rfl rfl
  have R3 := R3h _ (fun _ _ ↦ rfl) _ _ rfl rfl
  have R4 := R4h _ (fun _ _ ↦ rfl) _ _ rfl rfl
  have R5 := R5h _ (fun _ _ ↦ rfl) _ _ rfl rfl
  have HH := HO.2 2 Tr K vK mbar orderedFluctuationConstant cc1 cc2 le_rfl cc3 cc4
    cc5 cc6 orderedFluctuationConstant_eq_sizeConst_mul_count₀.ge (by norm_num) hmbar
    cc7 k₀ hk₀ cc8 cc9 cc10 cc11 _ (fun _ ↦ rfl) αχ hαχ _ rfl (β p) z
    ((L : ℝ) ^ (-(N : ℤ))) r B cc12 cc13 hr hB (fun μ ν ↦ (hβ p hp μ ν).1) hsupp hB1 hB2
    cc14 (ℓ * L ^ N) x cc15 hx (Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (2 * L))
    cc16 ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) e _ (2 * r + 4)
    (Nat.cast_pos.2 (pow_pos hL0 _)) he cc17 cc18 cc19 rfl le_rfl
    (fun c l ↦ e⁻¹ * (√((L ^ (k₀ + 1) : ℕ) : ℝ))⁻¹ *
      periodizedSource (fun _ ↦ L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K
        (k₀ + 1)))) ((L : ℝ) ^ (-(N : ℤ)))
        (referenceCellForm (ℓ * L ^ N) ((L : ℝ) ^ (-(N : ℤ)))
          (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) c) (LatticeLink.equivCubicalCell l))
    (fun _ _ ↦ rfl) ((L : ℝ) ^ (k₀ + 1) * depthMass L mbar K) cc20 le_rfl cc21 cc22
    cc23 cc24 (depthLogCharge L vK (K - (k₀ + 1)) ^ 19) cc25 cc26
    (fun i hi ↦ (HW' i hi.le).1.trans
      (mul_le_of_le_one_left (Real.rpow_nonneg (Real.exp_pos _).le _) (by norm_num)))
  let h : ℝ := ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ)
  let Cβ : ℝ := 2 * √h * (1 + h + 3 * h ^ 2) * B
  let ĉ : (Fin 3 → ℕ) → LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m *
      chamberFlowSide L m Tr K (k₀ + 1))))) (Fin 3) → ℝ := fun c l ↦
    e⁻¹ * (√((L ^ (k₀ + 1) : ℕ) : ℝ))⁻¹ *
      periodizedSource (fun _ ↦ L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K
        (k₀ + 1)))) ((L : ℝ) ^ (-(N : ℤ)))
        (referenceCellForm (ℓ * L ^ N) ((L : ℝ) ^ (-(N : ℤ)))
          (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) c) (LatticeLink.equivCubicalCell l)
  let F : Finset (Fin 3 → ℕ) := Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (2 * L)
  let tx : ℝ := q (k₀ + 1) ^ (3 * orderedEpsilon) / (1 + √h * Cβ)
  let txp : ℝ := q (k₀ + 1) ^ (3 * orderedEpsilon) / (√h * Cβ)
  let pt : ℝ := depthLogCharge L vK (K - (k₀ + 1)) ^ 19
  let Ωsf : Set ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K (k₀
    + 1)))) (Fin 3) → ℝ)) :=
    (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ
      terminalSmall (Fin 3) (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))) pt
  let mt : ℝ := (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7)
    ρ bE mbar ((9 : ℕ) : ℝ) 2).1
  let εv : ℝ := (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7)
    ρ bE mbar ((9 : ℕ) : ℝ) 2).2
  let Ystop : (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) (Fin 3)
    →
      ℝ) → (LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K (k₀ +
        1)))))
        (Fin 3) → ℂ) → ℂ := fun A ζ ↦ chamberFlowStopDensity ρ L hL m Tr K vK orderedEpsilon (399 /
          400)
      (7 * decay₀ + 7) bE mbar ((9 : ℕ) : ℝ) mt εv k₀ A ζ
  let P : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K (k₀ +
    1))))
      (Fin 3) → ℝ) → LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))))
      (Fin 3) → ℝ := fun θ A ↦ A +
        fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))))
            (Fin 3) ↦ θ l.dir / (Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) *
              ((L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)) : ℕ) : ℝ))
  let cθ : (Fin 3 → ℝ) → Fin 3 → ℝ := fun θ μ ↦ θ μ /
      (Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) * ((L * (L ^ m * chamberFlowSide L m Tr K (k₀
        + 1)) : ℕ) : ℝ))
  let M₁ : ℝ := 3 * q (k₀ + 1) ^ (1 / 4 - 9 * orderedEpsilon)
  let εc : ℝ := √h * Cβ
  let εc' : ℝ := √h * Cβ
  let eV : ℝ := q (k₀ + 1)
  let εV : ℝ := orderedEpsilon
  let bN := Pi.basisFun ℂ (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) × (Fin
    2 ⊕ Fin 2)) ×ₗ Fin 2)
  let π' : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K (k₀ +
    1)))) (Fin 3) → ℝ)) → (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) × (Fin
      2 ⊕ Fin 2)) ×ₗ Fin 2) → (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) :=
        fun _ j ↦ (ofLex j).1.1
  let dY : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K (k₀ +
    1)))) (Fin 3) → ℝ)) → (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) → (Fin 3
      → ZMod (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) → ℝ :=
    fun _ y y' ↦ (ZMod.torusSupDist y y' : ℝ)
  let dJ : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K (k₀ +
    1)))) (Fin 3) → ℝ)) → (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) × (Fin
      2 ⊕ Fin 2)) ×ₗ Fin 2) → (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) ×
        (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℕ :=
    fun x i j ↦ ZMod.torusSupDist (π' x i) (π' x j)
  let Q : ↥F → Finset (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) :=
    fun c ↦ unitBlockSupport (L ^ (k₀ + 1)) (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))) (ĉ c)
  let Qz : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K (k₀ +
    1)))) (Fin 3) → ℝ)) → ↥F → Finset (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K (k₀ +
      1)))) := fun _ c ↦ Q c
  let Kc : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K (k₀ +
    1)))) (Fin 3) → ℝ)) → (↥F → ℂ) → (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K (k₀ +
      1)))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K
        (k₀ + 1)))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℂ :=
    fun x t j j' ↦ chamberStopKernelDiff ρ L (k₀ + 1) (L * (L ^ m * chamberFlowSide L m Tr K (k₀ +
      1))) rfl
      ((L : ℝ) ^ (k₀ + 1) * depthMass L mbar K) (q (k₀ + 1)) (αχ (k₀ + 1)) (fun c : ↥F ↦ ĉ c) cθ x t
        j j'
  let bM := Pi.basisFun ℂ (ActivityLeg (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K (k₀ +
    1)))) (L ^ (k₀ + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2)
  let 𝒳 : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K (k₀ +
    1)))) (Fin 3) → ℝ)) → Finset (Finset (Fin 3 → ZMod (L * chamberFlowSide L m Tr K (k₀ + 1)))) :=
    fun _ ↦ connectedPolymers (L * chamberFlowSide L m Tr K (k₀ + 1))
  let Pz : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K (k₀ +
    1)))) (Fin 3) → ℝ)) → ↥F → Finset (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K (k₀ +
      1)))) :=
    fun x c ↦ torusSupNeighbourhood (Qz x c) (L ^ m + 1)
  let Xp : (Finset (Fin 3 → ZMod (L * chamberFlowSide L m Tr K (k₀ + 1)))) → Finset (Fin 3 → ZMod (L
    * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) :=
    fun X ↦ polymerUnitNeighbourhood (L ^ m) (L * chamberFlowSide L m Tr K (k₀ + 1)) X
  let eX : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K (k₀ +
    1)))) (Fin 3) → ℝ)) → (Finset (Fin 3 → ZMod (L * chamberFlowSide L m Tr K (k₀ + 1)))) → (((Fin 3
      → ZMod (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℕ :=
    fun x X j ↦ ZMod.setTorusSupDist {π' x j} (Xp X)
  let pos : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K (k₀ +
    1)))) (Fin 3) → ℝ)) → (ActivityLeg (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K (k₀ +
      1)))) (L ^ (k₀ + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) → Fin 2 → (Fin 3 → ZMod (L * (L ^ m *
        chamberFlowSide L m Tr K (k₀ + 1)))) :=
    fun _ i o ↦ chamberLegPosition L (k₀ + 1) (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))) rfl
      (L ^ (k₀ + 1) * L ^ m)
      (ofLex i).1 o
  let Hf : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K (k₀ +
    1)))) (Fin 3) → ℝ)) → (↥F → ℂ) → ((ActivityLeg (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m
      Tr K (k₀ + 1)))) (L ^ (k₀ + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) → ℂ) →ₗ[ℂ] ((((Fin 3 → ZMod
        (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℂ) :=
    fun x t ↦ chamberStopLegMap ρ L (k₀ + 1) (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))) rfl
      ((L : ℝ) ^ (k₀ + 1) * depthMass L mbar K) (q (k₀ + 1)) (399 / 400) (αχ (k₀ + 1)) (L ^ (k₀ + 1)
        * L ^ m) (fun c : ↥F ↦ ĉ c) cθ x t
  let supp : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
      chamberFlowSide L m Tr K (k₀ + 1)))) (Fin 3) → ℝ) →
      Finset (Fin 3 → ZMod (L * chamberFlowSide L m Tr K (k₀ + 1))) →
      Finset (ActivityLeg (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))))
        (L ^ (k₀ + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) :=
    fun _ X ↦ univ.filter fun g ↦ g ∈ activityLegs ((Int.castAddHom (ZMod (L ^ (k₀ + 1) *
      (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))))).compLeft (Fin 3))
        (L ^ (k₀ + 1) * L ^ m) (L * chamberFlowSide L m Tr K (k₀ + 1)) X
  let rs : ℝ := ((L * chamberFlowSide L m Tr K (k₀ + 1) : ℕ) : ℝ)
  let dsep : ℝ := M * rs / (8 * L) - 1
  let dPs : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K (k₀ +
    1)))) (Fin 3) → ℝ)) → ↥F → (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) → ℕ
      :=
    fun x c y ↦ ZMod.setTorusSupDist {y} (Qz x c)
  let dP : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K (k₀ +
    1)))) (Fin 3) → ℝ)) → ↥F → (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) ×
      (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℕ := fun x c j ↦ dPs x c (π' x j)
  let d : ↥F → ↥F → ℝ := fun c c' ↦ markSeparation Q dsep c c'
  let μs : ℕ → ℝ := fun i ↦
    (chamberFlowPairProducedOf ρ L m Tr K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7) mbar
      ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE)
      (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7) ρ bE
        mbar ((9 : ℕ) : ℝ) 2).1 i).1
  let mtc : ℂ := ((μs (k₀ + 1) : ℝ) : ℂ)
  let E : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
      chamberFlowSide L m Tr K (k₀ + 1)))) (Fin 3) → ℝ) →
      Finset (Fin 3 → ZMod (L * chamberFlowSide L m Tr K (k₀ + 1))) → (↥F → ℂ) →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ (k₀ + 1) * (L * (L ^ m *
        chamberFlowSide L m Tr K (k₀ + 1)))) (L ^ (k₀ + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 →
          ℂ) :=
    fun x X u ↦ localInteraction
      (fun y : ChamberSite (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) ↦
        cubeIndex (L ^ (k₀ + 1) * L ^ m) (L * chamberFlowSide L m Tr K (k₀ + 1)) y.1)
      (fun b : ChamberSite (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) ×
          (Fin 2 ⊕ Fin 2) ↦ (toLex (Sum.inl b, 0) : ActivityLeg (L ^ (k₀ + 1) * (L * (L ^ m *
            chamberFlowSide L m Tr K (k₀ + 1)))) (L ^ (k₀ + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
      (fun b : ChamberSite (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) ×
          (Fin 2 ⊕ Fin 2) ↦ (toLex (Sum.inl b, 1) : ActivityLeg (L ^ (k₀ + 1) * (L * (L ^ m *
            chamberFlowSide L m Tr K (k₀ + 1)))) (L ^ (k₀ + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
      (((L ^ (k₀ + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48) mtc
      (fun X ↦ extendFamily _ (chamberFlowPairActivityOf ρ L m Tr K vK orderedEpsilon (399 / 400)
        (7 * decay₀ + 7) mbar ((9 : ℕ) : ℝ)
        (chamberFlowProjectedFamily L hL m Tr K bE) μs (k₀ + 1)).1.1 X
        (chamberPhotonField L (k₀ + 1) (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))) rfl
          (x.2 + fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m *
              chamberFlowSide L m Tr K (k₀ + 1)))) (Fin 3) ↦
            x.1 l.dir / (Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) *
              ((L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)) : ℕ) : ℝ))),
          fun l ↦ ∑ u' : ↥F, u u' * (ĉ u' l : ℂ))) X
  let W : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K (k₀ +
    1)))) (Fin 3) → ℝ)) → (↥F → ℂ) → ℂ :=
    fun x t ↦ chamberStopTreeLog ρ L (k₀ + 1) (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))) rfl
      ((L : ℝ) ^ (k₀ + 1) * depthMass L mbar K) (q (k₀ + 1)) (399 / 400) (αχ (k₀ + 1)) (L ^ (k₀ + 1)
        * L ^ m) (fun c : ↥F ↦ ĉ c) cθ x
      (𝒳 x) (E x) t
  let rt : ℝ := tx / 4
  let D : (↥F → ℂ) → ℂ := fun t ↦ ∑ X ∈ connectedPolymers (L * chamberFlowSide L m Tr K (k₀ + 1)),
      chamberFlowAccumulatedDeterminant ρ L m Tr K (depthMass L mbar K) q αχ (k₀ + 1) X
        (fun l ↦ ∑ c : ↥F, t c * (ĉ c l : ℂ))
  let Dj : ℝ := 48 * B ^ 2 * (2 * r + 4) ^ 3
  let t₂ : ℝ := e * min (√(Fintype.card ↥F : ℝ))⁻¹ (min Cβ⁻¹ (2 * √(Fintype.card ↥F * Dj))⁻¹)
  let pβ : ℝ := ((2 * r + 4) / ((L : ℝ) ^ (-(N : ℤ)) * ((L ^ (k₀ + 1) : ℕ) : ℝ)) +
    2 * ((L ^ m : ℕ) : ℝ) + 4) ^ 3
  let ν : ℝ := ((√(18 * ((L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)) : ℕ) : ℝ) ^ 3 *
      Real.exp (-depthLogCharge L vK (K - (k₀ + 1)) ^ 9 / 2) +
      6 * ((L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)) : ℕ) : ℝ) ^ 3 *
        Real.exp (-(pt - 1) ^ 2 / (2 * 1 ^ 2))) * Real.exp (Dj / 2)) ^ (1 / 3 : ℝ) *
      (2 + Real.exp (Dj / 2)) ^ (2 / 3 : ℝ)) ^ (1 / Fintype.card ↥F : ℝ) * 5 *
        (2 * Fintype.card ↥F * rt / t₂) ^ 4
  let ϖ : ℝ := 2 ^ Fintype.card ↥F * CW * pβ * Real.exp (-ϑ₀ * (dsep - 4 * M - 6))
  let ϖp : ℝ := 2 ^ Fintype.card ↥F * CW * pβ * Real.exp (-ϑ₀ * (M * rs / (8 * L) - 4 * M - 7))
  refine R5.elim fun G hG5 ↦ ?_
  refine hG5.2.2.2.elim fun Bt hBt ↦ ?_
  refine R1.2.2.elim fun g hg ↦ ?_
  have HR := stopLog_regularity_of_eq_add_sub (σ := ↥F) Ωsf G _ _
    (chamberStopFreeLog ρ L m Tr K (k₀ + 1) (depthMass L mbar K) q αχ (ĉ 0)) htx0 HL'.2 HL'.2
      hG5.2.1
    R4.1 HD' (sum_accumulatedDeterminant_flow_sum_mark_zero ρ L m Tr K (k₀ + 1)
      (fun _ ↦ depthMass L mbar K) q αχ (fun c : ↥F ↦ ĉ c)) HL'.1
  have hcard2 : (2 : ℝ) ≤ Fintype.card ↥F := by exact_mod_cast cc42
  have ht₂4 : 4 * t₂ ≤ tx := (mul_le_mul_of_nonneg_right
    (by linarith only [hcard2] : (4 : ℝ) ≤ 8 * (Fintype.card ↥F : ℝ)) cc27.le).trans cc28
  have hNhw := norm_stopLog_single_sub_le_of_oneCellLog (σ := ↥F) Ωsf
    (fun _ ↦ True) G
    (chamberStopFreeLog ρ L m Tr K (k₀ + 1) (depthMass L mbar K) q αχ (ĉ 0)) g
    (fun x (ζ : ↥F → ℂ) ↦ Ystop (P x.1 x.2) (fun l ↦ ∑ u : ↥F, ζ u * (ĉ u l : ℂ)))
    htx0 HL'.2.le ht₂4 H16' (HL'.1.differentiableOn.mono (Metric.ball_subset_ball HL'.2.le))
    (chamberStopFreeLog_zero ρ L m Tr K (k₀ + 1) (depthMass L mbar K) q αχ (ĉ 0)) HR.1 HR.2.2.1
    (fun x hx hdm c s hs ↦ hG5.1 (Pi.single c s) (fun i ↦ by
      rcases eq_or_ne i c with rfl | hi
      · rwa [Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hi, norm_zero]
        exact htx0) x.1 hx.1 x.2 hx.2)
    (fun x hx _ ↦ hg.1 x hx) (fun x hx _ ↦ hg.2.1 x hx) (fun x hx _ ↦ hg.2.2.1 x hx)
    (fun x hx _ ↦ hg.2.2.2 x hx) (fun _ _ h ↦ absurd trivial h) (fun _ _ h ↦ absurd trivial h)
  have HH3 := HH G (fun t ht θ hθ A hA _ ↦ hG5.1 t ht θ hθ A hA)
    _ _ _ 0 Bt M₁ (6 * q (k₀ + 1) ^ (1 / 4 - 9 * orderedEpsilon)) (1 / 2)
    ϖ ϖp
    ν 
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) 1 t₂ Dj le_rfl hNhw
  have hγ12 : γF₀ / 2 ≤ 12 := by linarith only [hγ1']
  have hκV : decay₀ + 1 ≤ 7 * decay₀ + 7 := by
    have h0 : 0 ≤ decay₀ := mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
    linarith only [h0]
  have H9' := H9.2 e he he9 vK hvK Tr K hTr hK3
  have hew3 : e * √((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) ≤ ē3 := (le_div_iff₀ hsh).1 heT3
  have HT3' := HT3.2 mbar hmbar hmbar1 e he hew3 vK Tr hvK hTr N K hK hK3 k₀ hk₀ (β p) z
    ((L : ℝ) ^ (-(N : ℤ))) r B cc12 cc13 hr hB (fun μ ν ↦ (hβ p hp μ ν).1) hsupp hB1 hB2
    cc14 (ℓ * L ^ N) x cc15 hx (Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (2 * L)) cc16
    h e Cβ (Nat.cast_pos.2 (pow_pos hL0 _)) he cc18 cc19 rfl ĉ (fun _ _ ↦ rfl) _
    (zero_le_one.trans cc25) cc26 (5 * hLc * h_G)
    (mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans HT8.2.2.2.2.1))
      (zero_le_one.trans HT8.2.2.2.2.2.1)) (hk₀ ▸ H9'.1)
  have H592' := H592.2 e he he592 vK Tr N K ℓ hvK hTr hℓ hK hK3 k₀ hk₀ q (fun _ ↦ rfl) (β p) z r B
    hr hB (fun μ ν ↦ (hβ p hp μ ν).1) hsupp hB1 hB2 x hx
    (Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (2 * L)) cc16 ĉ (fun _ _ ↦ rfl) h Cβ rfl rfl
  have H4' := H4.2 hCP0 hγP hP CF₀ γF₀ L hLo (lt_of_lt_of_le (by norm_num) hL8) (k₀ + 1)
    (Nat.succ_pos k₀) (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))) rfl
    ((L : ℝ) ^ (k₀ + 1) * depthMass L mbar K) ((L : ℝ) ^ (k₀ + 1) * depthMass L mbar K)
    H592'.2.2.2.2.2.2.2.2.2.2.2.2.2.1 le_rfl H592'.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    (L ^ (k₀ + 1) * L ^ m) (L * chamberFlowSide L m Tr K (k₀ + 1)) H592'.1.1 H592'.1.2.1
    H592'.1.2.2.1 H592'.1.2.2.2.1 H592'.1.2.2.2.2.1 H592'.1.2.2.2.2.2 (q (k₀ + 1)) (399 / 400)
    (depthLogCharge L vK (K - (k₀ + 1)) ^ 19) (αχ (k₀ + 1)) (L ^ (k₀ + 1) * L ^ m) ↥F
    (fun c : ↥F ↦ ĉ c) e (q (k₀ + 1)) h Cβ orderedEpsilon tx H592'.2.2.1 H592'.2.2.2.1
    H592'.2.2.2.2.1 H592'.2.2.2.2.2.1 H592'.2.2.2.2.2.2.1 hε0.le H592'.2.2.2.2.2.2.2.1 H592'.2.1
    H592'.2.2.2.2.2.2.2.2.1 H592'.2.2.2.2.2.2.2.2.2.1 H592'.2.2.2.2.2.2.2.2.2.2.1
    H592'.2.2.2.2.2.2.2.2.2.2.2.1 H592'.2.2.2.2.2.2.2.2.2.2.2.2.1 cθ Ωsf (fun x hx ↦ hx.2) Hf
    (fun _ _ ↦ rfl)
  rcases Classical.em (∃ c₀, ĉ c₀ ≠ 0) with hne | hzero
  · have P7 := stopGeometryRows_leafData cc15 cc12 cc13 hr hsupp
      (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) hx ĉ (fun _ _ ↦ rfl) hne cc16 (γF := γF₀ / 2)
      (κV := 7 * decay₀ + 7) (KV := count₀) (ϑ₀ := ϑ₀) (half_pos hγ0) hγ12 H16m hκV le_rfl
      HT8.2.1.le HT8.2.2.2.2.2.2.2.2.1 Ωsf
    have gg1 := P7.1
    have ggr1 := P7.2
    have gg2 := ggr1.1
    have ggr2 := ggr1.2
    have gg3 := ggr2.1
    have ggr3 := ggr2.2
    have gg4 := ggr3.1
    have ggr4 := ggr3.2
    have gg5 := ggr4.1
    have ggr5 := ggr4.2
    have gg6 := ggr5.1
    have ggr6 := ggr5.2
    have gg7 := ggr6.1
    have ggr7 := ggr6.2
    have gg8 := ggr7.1
    have ggr8 := ggr7.2
    have gg9 := ggr8.1
    have ggr9 := ggr8.2
    have gg10 := ggr9.1
    have ggr10 := ggr9.2
    have gg11 := ggr10.1
    have ggr11 := ggr10.2
    have gg12 := ggr11.1
    have ggr12 := ggr11.2
    have gg13 := ggr12.1
    have ggr13 := ggr12.2
    have gg14 := ggr13.1
    have ggr14 := ggr13.2
    have gg15 := ggr14.1
    have ggr15 := ggr14.2
    have gg16 := ggr15.1
    have ggr16 := ggr15.2
    have gg17 := ggr16.1
    have ggr17 := ggr16.2
    have gg18 := ggr17.1
    have ggr18 := ggr17.2
    have gg19 := ggr18.1
    have ggr19 := ggr18.2
    have gg20 := ggr19.1
    have ggr20 := ggr19.2
    have gg21 := ggr20.1
    have ggr21 := ggr20.2
    have gg22 := ggr21.1
    have ggr22 := ggr21.2
    have gg23 := ggr22.1
    have ggr23 := ggr22.2
    have gg24 := ggr23.1
    have ggr24 := ggr23.2
    have gg25 := ggr24.1
    have ggr25 := ggr24.2
    have gg26 := ggr25.1
    have ggr26 := ggr25.2
    have gg27 := ggr26.1
    have ggr27 := ggr26.2
    have gg28 := ggr27.1
    have ggr28 := ggr27.2
    have gg29 := ggr28.1
    have ggr29 := ggr28.2
    have gg30 := ggr29.1
    have ggr30 := ggr29.2
    have gg31 := ggr30.1
    have ggr31 := ggr30.2
    have gg32 := ggr31.1
    have gg33 := ggr31.2
    refine H4'.elim fun gF H4g ↦ H4g.elim fun GF hFF ↦ ?_
    refine R1.2.1.elim fun A₁f HA ↦ HA.elim fun A₂f HA ↦ HA.elim fun Jr₁ HA ↦
      HA.elim fun Jr₂ HA ↦ ?_
    refine HT3'.2.2.2.elim fun DEf HE ↦ HE.elim fun DDEf HE ↦ ?_
    let 𝒳P : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K (k₀ +
      1)))) (Fin 3) → ℝ)) → ↥F → Finset (Finset (Fin 3 → ZMod (L * chamberFlowSide L m Tr K (k₀ +
        1)))) :=
      fun x c ↦ (𝒳 x).filter fun X ↦ ¬Disjoint X ((Qz x c).image
      (cubeIndex (L ^ m) (L * chamberFlowSide L m Tr K (k₀ + 1))))
    let DX : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K (k₀ +
      1)))) (Fin 3) → ℝ)) → Finset (Fin 3 → ZMod (L * chamberFlowSide L m Tr K (k₀ + 1))) → ℝ := fun
        _ X ↦
      (((Xp X ×ˢ Xp X).sup fun q ↦ ZMod.torusSupDist q.1 q.2 : ℕ) : ℝ)
    let dM : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K (k₀ +
      1)))) (Fin 3) → ℝ)) → Finset (Fin 3 → ZMod (L * chamberFlowSide L m Tr K (k₀ + 1))) → ℝ := fun
        _ X ↦
      Polymer.size (L * chamberFlowSide L m Tr K (k₀ + 1)) X
    let dXP : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K (k₀ +
      1)))) (Fin 3) → ℝ)) → ↥F → Finset (Fin 3 → ZMod (L * chamberFlowSide L m Tr K (k₀ + 1))) → ℝ
        :=
      fun x c X ↦ (ZMod.setTorusSupDist (Xp X) (Qz x c) : ℝ)
    let dPX : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K (k₀ +
      1)))) (Fin 3) → ℝ)) → ↥F → Finset (Fin 3 → ZMod (L * chamberFlowSide L m Tr K (k₀ + 1))) → ℝ
        :=
      fun x c X ↦ (ZMod.setTorusSupDist (Xp X) (Pz x c) : ℝ)
    let dZ : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K (k₀ +
      1)))) (Fin 3) → ℝ)) → (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) →
        Finset (Fin 3 → ZMod (L * chamberFlowSide L m Tr K (k₀ + 1))) → ℝ := fun _ z X ↦
      (ZMod.setTorusSupDist {z} (Xp X) : ℝ)
    let d₀f : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K (k₀ +
      1)))) (Fin 3) → ℝ)) → ↥F → ↥F → ℝ := fun x c c' ↦ (ZMod.setTorusSupDist (Pz x c) (Pz x c') :
        ℝ)
    let DVf : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K (k₀ +
      1)))) (Fin 3) → ℝ)) → ↥F → (↥F → ℂ) → ExteriorAlgebra ℂ ((((Fin 3 → ZMod (L * (L ^ m *
        chamberFlowSide L m Tr K (k₀ + 1)))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℂ) := fun x c u ↦
      -(∑ j, ∑ j', A₁f x c u j j' • (ExteriorAlgebra.ι ℂ (bN j) * ExteriorAlgebra.ι ℂ (bN j'))) +
      (∑ X ∈ 𝒳 x, ExteriorAlgebra.map (Hf x u) (DEf x c X u) -
        algebraMap ℂ (ExteriorAlgebra ℂ ((((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K (k₀
          + 1)))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℂ)) (∑ X ∈ 𝒳 x, ExteriorAlgebra.algebraMapInv (DEf
            x c X u))) +
      ∑ X ∈ 𝒳 x, ExteriorAlgebra.mapDeriv (Hf x u) (gF x c u) (E x X u)
    let DDVf : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K (k₀
      + 1)))) (Fin 3) → ℝ)) → ↥F → ↥F → (↥F → ℂ) → ExteriorAlgebra ℂ ((((Fin 3 → ZMod (L * (L ^ m *
        chamberFlowSide L m Tr K (k₀ + 1)))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℂ) := fun x c c' t ↦
      -(∑ j, ∑ j', A₂f x c c' t j j' • (ExteriorAlgebra.ι ℂ (bN j) * ExteriorAlgebra.ι ℂ (bN j'))) +
      ((∑ X ∈ 𝒳 x, (ExteriorAlgebra.map (Hf x t) (DDEf x c c' X t) +
          ExteriorAlgebra.mapDeriv (Hf x t) (gF x c' t) (DEf x c X t)) -
        algebraMap ℂ (ExteriorAlgebra ℂ ((((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K (k₀
          + 1)))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℂ))
          (∑ X ∈ 𝒳 x, ExteriorAlgebra.algebraMapInv (DDEf x c c' X t))) +
      ∑ X ∈ 𝒳 x, (ExteriorAlgebra.mapDeriv (Hf x t) (GF x c c' t) (E x X t) +
        ExteriorAlgebra.mapDeriv (Hf x t) (gF x c t) (DEf x c' X t) +
        ∑ i, ExteriorAlgebra.ι ℂ (gF x c t (bM i)) * ExteriorAlgebra.mapDeriv (Hf x t) (gF x c' t)
          (CliffordAlgebra.contractLeft (bM.coord i) (E x X t))))
    have T6 := fun (x : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m
      Tr K (k₀ + 1)))) (Fin 3) → ℝ))) (hx : x ∈ Ωsf) ↦
      hasDerivAt_polymerInteraction_markDerivs_of_split bM bN (𝒳 x) (Kc x) (Hf x) (E x) (A₁f x)
        (A₂f x) (gF x) (GF x) (DEf x) (DDEf x) (DV := DVf x) (DDV := DDVf x) (fun _ _ ↦ rfl)
        (fun _ _ _ ↦ rfl) (tx := tx) htx0 (HA.1 x hx) (hFF.1 x hx)
        (fun c c' hcc t ht z hz X _ S ↦ HE.2.2.1 x hx c c' hcc t ht z hz X S) (HA.2.1 x hx)
        (hFF.2.1 x hx) (hFF.2.2 x hx) (fun c t ht X _ S ↦ HE.1 x hx c t ht X S)
        (fun c c' hcc t ht X _ S ↦ HE.2.1 x hx c c' hcc t ht X S)
    have hmix := R4.2 DVf DDVf (fun x hx ↦ (T6 x hx).1) (fun x hx ↦ (T6 x hx).2)
    have HM := R3.2.2 gF GF hFF.1 hFF.2.1 hFF.2.2
    have H9k := H9'
    rw [← hk₀] at H9k
    have hγF1 : γF₀ / 2 ≤ 1 := by linarith only [hγ1']
    have hεc0 : 0 ≤ √h * Cβ := (mul_pos (Real.sqrt_pos.2 hh0) hCβ0).le
    have hq1 : q (k₀ + 1) ^ (3 * orderedEpsilon) ≤ 1 :=
      Real.rpow_le_one hq0.le cc17 (by norm_num [orderedEpsilon])
    have hεcq : √h * Cβ ≤ 2 / tx :=
      (le_div_iff₀ htx0).2 ((mul_comm _ _).trans_le (hrad.1.2.trans (hq1.trans one_le_two)))
    have ht₂0 : (0 : ℝ) < t₂ := cc27
    have ht₂h : t₂ ≤ tx / 2 := by linarith only [ht₂4, ht₂0]
    have S273 := norm_stopLog_single_sub_le_of_oneCellLog_closedBall (σ := ↥F) Ωsf G
      (chamberStopFreeLog ρ L m Tr K (k₀ + 1) (depthMass L mbar K) q αχ (ĉ 0)) g
      (fun x (ζ : ↥F → ℂ) ↦ Ystop (P x.1 x.2) (fun l ↦ ∑ u : ↥F, ζ u * (ĉ u l : ℂ)))
      htx0 hrad.2.2.1.2.2 HR.2.1 HR.2.2.1
      (fun x hx c s hs ↦ hG5.1 (Pi.single c s) (fun i ↦ by
        rcases eq_or_ne i c with rfl | hi
        · rwa [Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne hi, norm_zero]
          exact htx0) x.1 hx.1 x.2 hx.2)
      hg.1 hg.2.1 hg.2.2.1 hg.2.2.2
    have htow : towerSize L (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))) (k₀ + 1) =
        L * (ℓ * L ^ N) := (towerSize_eq _).trans cc15
    have hdm : 0 < depthMass L mbar K := depthMass_pos (lt_of_lt_of_le (by norm_num) hL13) hmbar K
    have hS := (isClosed_towerGood bE (k₀ + 1) (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))
      (fun j ↦ ((depthLogCharge L vK (K - (k₀ + 1))) + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ 9)
      (towerCurlScale L (Fin 3) (k₀ + 1) * pt)).measurableSet
    refine (exists_equiv_referenceCellBox_compensatedMGF_eq_of_towerSize_eq hLo (F := F)
      rfl).2.2.2.elim fun eF HeF ↦ ?_
    have Ψ := HeF.2 (k₀ + 1) (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))) (ℓ * L ^ N) cc15
      (L * (ℓ * L ^ N)) htow (q 0) (Real.exp_pos _) ![6, 6 * √2, 6 * √2, 6]
      (fun i ↦ (standardWeights_pos i).le) ρ hρ.le (depthMass L mbar K) hdm mt εv (β p)
      (fun μ ν ↦ (hβ p hp μ ν).1) z r hr hsupp ((L : ℝ) ^ (-(N : ℤ))) cc12 cc13 x hx e _ hS
      _ _ _ tx (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    have P1 := differentiableOn_of_eqOn_add_twistAverage_setIntegral_fineWeight_div_marks hLo
      (k₀ + 1) (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))) (le_of_le_of_eq cc33 htow.symm)
      (q := q 0) (Real.exp_pos _) (σ := pauli) isHermitian_pauli (w := ![6, 6 * √2, 6 * √2, 6])
      (fun i ↦ (standardWeights_pos i).le) hρ.le
      (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i + depthMass L mbar K) mt εv
      (by rw [add_sub_cancel_left]; exact hdm) hS (fun (u : ↥F) l ↦ e⁻¹ * periodizedSource (fun _ ↦
        towerSize L (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))) (k₀ + 1)) ((L : ℝ) ^ (-(N :
          ℤ))) (referenceCellForm (ℓ * L ^ N) ((L : ℝ) ^ (-(N : ℤ))) (latticePoint ((L : ℝ) ^ (-(N :
            ℤ))) x) (β p) u) (LatticeLink.equivCubicalCell l)) _ _ _
      (Set.univ.pi fun _ : ↥F ↦ Metric.ball (0 : ℂ) (tx / 2)) (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun _ _ ↦ rfl)
    have HH4 := HH3
      cc27 cc28 cc29 cc30 le_rfl cc31 rfl g (fun x hx _ ↦ hg.1 x hx) (fun x hx _ ↦ hg.2.1 x hx)
      (fun x hx _ ↦ hg.2.2.1 x hx) (fun x hx _ ↦ hg.2.2.2 x hx) (fun x hx _ ↦ HR.2.2.2 x hx)
      (fun x hx _ c z hz ↦ S273 x hx c z (Metric.sphere_subset_closedBall hz))
      (L * (ℓ * L ^ N)) ![6, 6 * √2, 6 * √2, 6] (depthMass L mbar K + mt) (q 0) cc33 cc34 cc35
      cc36 (Real.exp_pos _) eF Ψ P1 HR.1 HR.2.1 hG5.2.2.1 hBt HR.2.2.1 cc37 cc38 cc39
      (by norm_num) (by norm_num) cc40 cc41 cc42 cc32
      D W d αG ϑ₀ dsep (2 / tx) CV h_G M count₀ rs CW (Fintype.card ↥F) ((ActivityLeg (L ^ (k₀ + 1)
        * (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) (L ^ (k₀ + 1) * L ^ m) (Fin 2 ⊕ Fin 2)
          ×ₗ Fin 2) → ℂ) ((((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) × (Fin
            2 ⊕ Fin 2)) ×ₗ Fin 2) → ℂ) (ActivityLeg (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L
              m Tr K (k₀ + 1)))) (L ^ (k₀ + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) (((Fin 3 → ZMod (L
                * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) (Finset
                  (Fin 3 → ZMod (L * chamberFlowSide L m Tr K (k₀ + 1)))) (Fin 3 → ZMod (L * (L ^ m
                    * chamberFlowSide L m Tr K (k₀ + 1)))) bM bN Hf gF GF 𝒳 𝒳P E DEf DDEf Kc supp dJ
                      eX DX dM dXP dPX dP Pz Qz dZ π' pos dY A₁f A₂f DVf DDVf dPs d₀f Jr₁ Jr₂ hLc γF
                        (7 * decay₀ + 7) CK eV εV KV αG CH sF εc εc' C₁
      (fun _ ↦ rfl)
      (hG5.2.1)
      (hmix)
      (fun x hx X _ S ↦ HT3'.1 x hx X S)
      (fun x hx X _ u hu ↦ HT3'.2.1 x hx X u hu)
      (fun x hx t ht X _ s hs ↦ HT3'.2.2.1 x hx t ht X s hs)
      (R3.1)
      (R3.2.1)
      (gg1)
      (gg2)
      (gg3)
      (gg4)
      (gg5)
      (fun x hx t ht ↦ R1.1 x hx t fun b ↦ (ht b).trans (half_le_self htx0.le))
      (gg6)
      (fun x hx c t ht X hX hXP ↦ HE.2.2.2.2.2.2.1 x hx c t ht X (fun h ↦ hXP (Finset.mem_filter.2
        ⟨hX, (Finset.mem_filter.1 h).2⟩)))
      (fun x hx c t ht X _ s hs ↦ HE.2.2.2.2.1 x hx c t ht X s hs)
      (gg7)
      (gg8)
      (HA.1)
      (hFF.1)
      (fun x hx ↦ (T6 x hx).1)
      (gg9)
      (gg10)
      (gg11)
      (HM.1)
      (gg12)
      (gg13)
      (gg14)
      (gg15)
      (gg16)
      (gg17)
      (gg18)
      (HA.2.1)
      (hFF.2.1)
      (hFF.2.2)
      (fun x hx c t ht X _ S ↦ HE.1 x hx c t ht X S)
      (fun x hx c c' hcc t ht X _ S ↦ HE.2.1 x hx c c' hcc t ht X S)
      (fun x hx ↦ (T6 x hx).2)
      (fun x hx c c' hcc t ht X hX hXP ↦ HE.2.2.2.2.2.2.2 x hx c c' hcc t ht X (hXP.imp (fun h1 h ↦
        h1 (Finset.mem_filter.2 ⟨hX, (Finset.mem_filter.1 h).2⟩)) (fun h1 h ↦ h1
          (Finset.mem_filter.2 ⟨hX, (Finset.mem_filter.1 h).2⟩))))
      (fun x hx c c' hcc t ht X _ s hs ↦ HE.2.2.2.2.2.1 x hx c c' hcc t ht X s hs)
      (gg19)
      (fun x hx c c' hcc t ht z hz X _ S ↦ HE.2.2.1 x hx c c' hcc t ht z hz X S)
      (fun x hx c c' hcc t ht X _ S ↦ HE.2.2.2.1 x hx c c' hcc t ht X S)
      (HM.2.1)
      (HM.2.2)
      (gg20)
      (gg21)
      (gg22)
      (gg23)
      (gg24)
      (gg25)
      (gg26)
      (gg27)
      (gg28)
      (HA.2.2.1)
      (HA.2.2.2.1)
      (HA.2.2.2.2.1)
      (HA.2.2.2.2.2.1)
      (gg29)
      (gg30)
      (HA.2.2.2.2.2.2.1)
      (HA.2.2.2.2.2.2.2.1)
      (HA.2.2.2.2.2.2.2.2)
      (gg31)
      (gg32)
      (R4.1)
      (rfl)
      (gg33)
      (HT8.1)
      (HT8.2.1.le)
      (hCV)
      (hκ3)
      (HT8.2.2.2.1)
      (H9k.2.2.2.2.2)
      (rfl)
      (rfl)
      (rfl)
      (rfl)
      (le_rfl)
      (rfl)
      (rfl)
      (rfl)
      (H9k.1)
      (H9k.2.1)
      (H9k.2.2.1)
      (H9k.2.2.2.2.1)
      (rfl)
      (rfl)
      (HT8.2.2.2.2.1)
      (HT8.2.2.2.2.2.1)
      (half_pos hγ0)
      (hγF1)
      (hKV)
      (hq0)
      (HT8.2.2.2.2.2.2.2.1)
      (HT8.2.2.2.2.2.2.2.2.1)
      (hεc0)
      (HT8.2.2.2.2.2.2.2.2.2.1)
      (hεcq)
      (H9k.2.2.2.1)
      (HT8.2.2.2.2.2.2.2.2.2.2.1)
      (HT8.2.2.2.2.2.2.2.2.2.2.2.1)
      (hεc0)
      (hεcq)
      (HT8.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (HT8.2.2.2.2.2.2.2.2.2.2.2.2.2)
    exact ⟨ν, fun dd hdd0 hdd4 c₀ hc₀ ↦ HH4 dd hdd0 hdd4 c₀ hc₀⟩
  · refine ⟨0, fun dd hdd0 _ c₀ hc₀ ↦ ?_⟩
    have hz : ĉ 0 = 0 := not_not.1 fun h ↦ hzero ⟨0, h⟩
    have h14 := cc14
    have hfit : 2 * ((r : ℝ) + (L : ℝ) ^ (-(N : ℤ)) + (L : ℝ) ^ (-(N : ℤ))) < (L : ℝ) ^ (-(N : ℤ)) *
        ((L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))) : ℕ) : ℝ) := by
      have h12 : (0 : ℝ) < (L : ℝ) ^ (-(N : ℤ)) := cc12
      rw [mul_comm]
      linarith only [h14, h12]
    have hκ : e⁻¹ * (√((L ^ (k₀ + 1) : ℕ) : ℝ))⁻¹ ≠ 0 :=
      mul_ne_zero (inv_ne_zero he.ne') (inv_ne_zero (Real.sqrt_pos.2 (Nat.cast_pos.2
        (pow_pos hL0 _))).ne')
    have Z := forall_order_referenceRoot_le_of_copy_eq_zero
      (n := L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) (p := ℓ * L ^ N) (L :=
        L)
      ![6, 6 * √2, 6 * √2, 6] ρ (depthMass L mbar K + mt) (q 0) cc12 e
      (fun μ ν ↦ (hβ p hp μ ν).1) hsupp hfit x (κ := e⁻¹ * (√((L ^ (k₀ + 1) : ℕ) : ℝ))⁻¹) hκ ĉ
      (fun _ _ ↦ rfl) hz (chamberStopFreeLog ρ L m Tr K (k₀ + 1) (depthMass L mbar K) q αχ)
      (fun s ↦ (chamberStopFreeLog_zero_source ρ L m Tr K (k₀ + 1) (depthMass L mbar K) q αχ
        s).trans (chamberStopFreeLog_zero_source ρ L m Tr K (k₀ + 1) (depthMass L mbar K) q αχ
        0).symm) 0 (sκ := 1 / 2) (div_pos htx0 four_pos).le cc37 le_rfl (Real.rpow_nonneg cc37 _)
      dd hdd0 c₀ hc₀
    have hroot : ∀ {a b : ℕ} [NeZero a] [NeZero b], a = b →
        referenceRoot a (ℓ * L ^ N) L ![6, 6 * √2, 6 * √2, 6] ρ (depthMass L mbar K + mt) (q 0)
          ((L : ℝ) ^ (-(N : ℤ))) e c₀ (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) dd =
        referenceRoot b (ℓ * L ^ N) L ![6, 6 * √2, 6 * √2, 6] ρ (depthMass L mbar K + mt) (q 0)
          ((L : ℝ) ^ (-(N : ℤ))) e c₀ (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) dd := by
      intro a b _ _ hab
      subst hab
      rfl
    rw [← hroot cc15]
    exact Z

open Classical in
/-- WEAKER THAN THE PRINT, said first: a REDUCTION (below). RANGE: `0 < ρ < 1` is the print's
range (QED3.tex 31a47c5 l.516), not a weakening, as in
`forall_order_referenceRoot_le_leafData_of_stopRows`; it is narrower only than the consumer
`referenceRoot_chamberTunedPair_le_probeBall_of_forall_order_referenceRoot_le`,
which allows `ρ ≤ 1`. **The premise `hΘ` of the probe-ball leaf
reduction from the four named premises of the join at the defined objects** (QED3.tex 31a47c5
l.19335–19345), a REDUCTION. PREMISES, named first: `hβ`, every admitted probe is smooth with
compact support; `N1`, `N3`, `N4`, `N5`, the right-hand sides (compact form) of
`stopKernelRows_oneCellLog_iff_compact`, `stopLegRows_iff_compact`,
`stopTreeLog_rows_iff_compact`, `stopLog_package_iff_compact`. Conclusion: `hΘ` of
`referenceRoot_chamberTunedPair_le_probeBall_of_forall_order_referenceRoot_le`, token for token,
for `ρ < 1`. Proof: the response constants from the premises' filters, the cutoffs merged, then
`forall_order_referenceRoot_le_leafData_of_stopRows` with the premises' bodies at each datum. No
mass gap is claimed. -/
theorem forall_order_referenceRoot_le_leafData_of_stopPremises_compact {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ
  < 1)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
    {P : Type*} (adm : P → Prop) (β : P → Fin 3 → Fin 3 → ProbeSpace → ℝ)
    (hβ : ∀ p, adm p → ∀ μ ν, ContDiff ℝ ∞ (β p μ ν) ∧ HasCompactSupport (β p μ ν))
    (N1 :
      ∀ᶠ CF₀ in (atTop : Filter ℝ), ∀ᶠ γF₀ in 𝓝[>] (0 : ℝ),
      ∀ (L : ℕ) [NeZero L] (hL : Odd L),
        61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 →
        ∀ {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)),
        IsReflectionEigenbasis bE →
        ∀ᶠ m in atTop, ∀ mbar : ℝ, 0 < mbar → mbar ≤ 1 → ∀ p : P, adm p →
        ∀ (z : ProbeSpace) (r : ℝ), (∀ μ ν y, β p μ ν y ≠ 0 → ‖y - z‖ ≤ r) → 0 ≤ r →
        ∀ B : ℝ, 0 < B → (∀ i μ ν y, |partialDeriv i (β p μ ν) y| ≤ B) →
          (∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (β p μ ν)) y| ≤ B) →
        ∃ eΘ : ℝ, 0 < eΘ ∧ ∀ e : ℝ, 0 < e → e ≤ eΘ →
        ∀ (vK : ℝ) (Tr ℓ : ℕ) [NeZero ℓ],
        vK = -Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)) →
        Tr + 1 = m + depthSizeExp L 2 vK 0 → L * ℓ = L ^ (Tr + (Int.log L mbar⁻¹).toNat) →
        ∃ NΘ : ℕ, ∀ N, NΘ ≤ N → ∀ w : ProbeLattice,
        (∀ y : ProbeSpace, ‖y - (z + latticePoint ((L : ℝ) ^ (-(N : ℤ))) w)‖ ≤ r + 2 →
          ∀ μ, ((ℓ * L ^ N : ℕ) : ℝ) * ((L : ℝ) ^ (-(N : ℤ)) / 2) / 8 ≤ y μ ∧
            y μ ≤ 7 * (((ℓ * L ^ N : ℕ) : ℝ) * ((L : ℝ) ^ (-(N : ℤ)) / 2)) / 8) →
        ∀ K k₀ : ℕ, K = N + (Int.log L mbar⁻¹).toNat → k₀ + 1 = stopLevel L m 2 Tr K vK →
        ∀ q : ℕ → ℝ, (∀ i, q i = Real.exp (-depthLogCharge L vK (K - i))) →
        ∀ αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ, (∀ i, αχ i = fun _ ↦ Real.pi / q i) →
        ∀ ĉ : (Fin 3 → ℕ) → LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m *
            chamberFlowSide L m Tr K (k₀ + 1))))) (Fin 3) → ℝ,
          (∀ c l, ĉ c l = e⁻¹ * (√((L ^ (k₀ + 1) : ℕ) : ℝ))⁻¹ *
            periodizedSource (fun _ ↦ L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K
              (k₀ + 1)))) ((L : ℝ) ^ (-(N : ℤ)))
              (referenceCellForm (ℓ * L ^ N) ((L : ℝ) ^ (-(N : ℤ)))
                (latticePoint ((L : ℝ) ^ (-(N : ℤ))) w) (β p) c)
              (LatticeLink.equivCubicalCell l)) →
        ∀ h Cβ : ℝ, h = ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) →
          Cβ = 2 * √h * (1 + h + 3 * h ^ 2) * B →
        let k : ℕ := k₀ + 1
        let F : Finset (Fin 3 → ℕ) := Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (2 * L)
        let tx : ℝ := q (k₀ + 1) ^ (3 * orderedEpsilon) / (1 + √h * Cβ)
        let txp : ℝ := q (k₀ + 1) ^ (3 * orderedEpsilon) / (√h * Cβ)
        let pt : ℝ := depthLogCharge L vK (K - (k₀ + 1)) ^ 19
        let Ωsf : Set ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) :=
            (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3)
            (L * (L ^ m * chamberFlowSide L m Tr K k)) pt
        let mt : ℝ := (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
            (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).1
        let εv : ℝ := (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
            (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).2
        let Ystop : (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3)
            → ℝ) → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k))))
            (Fin 3) → ℂ) → ℂ := fun A ζ ↦ chamberFlowStopDensity ρ L hL m Tr K vK orderedEpsilon
            (399 / 400) (7 * decay₀ + 7) bE mbar ((9 : ℕ) : ℝ) mt εv k₀ A ζ
        let P : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ) → LatticeLink
            (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ := fun θ A ↦ A +
            fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) ↦
            θ l.dir / (Real.exp (-depthLogCharge L vK (K - k)) *
            ((L * (L ^ m * chamberFlowSide L m Tr K k) : ℕ) : ℝ))
        let cθ : (Fin 3 → ℝ) → Fin 3 → ℝ := fun θ μ ↦ θ μ /
            (Real.exp (-depthLogCharge L vK (K - k)) * ((L * (L ^ m * chamberFlowSide L m Tr K k) :
            ℕ) : ℝ))
        let CFc : ℝ := 3 * responseScaleConst CF₀ γF₀
        let γF : ℝ := γF₀ / 2
        let M : ℝ := ((L ^ m : ℕ) : ℝ)
        let CH : ℝ := legDerivConst M CFc
        let CK : ℝ := 226 * responseScaleConst CFc γF ^ 2
        let C₁ : ℝ := 226 * CFc ^ 2
        let h_G : ℝ := 1 + √((1 - (L : ℝ)⁻¹)⁻¹ + ((L : ℝ)⁻¹ ^ 3)⁻¹)
        let ϑ₀ : ℝ := min ((L : ℝ)⁻¹ ^ 3 / (12 * Real.exp 1) / 2) (min (γF / 8) (1 / M))
        let M₁ : ℝ := 3 * q (k₀ + 1) ^ (1 / 4 - 9 * orderedEpsilon)
        let εc : ℝ := √h * Cβ
        let εc' : ℝ := √h * Cβ
        let eV : ℝ := q (k₀ + 1)
        let εV : ℝ := orderedEpsilon
        let bN := Pi.basisFun ℂ (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) ×
            (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)
        let π' : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) →
            (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin
            2) → (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) := fun _ j ↦
            (ofLex j).1.1
        let dY : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) →
            (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) →
            (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) → ℝ := fun _ y y' ↦
            (ZMod.torusSupDist y y' : ℝ)
        let dJ : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) →
            (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin
            2) → (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ
            Fin 2) → ℕ := fun x i j ↦ ZMod.torusSupDist (π' x i) (π' x j)
        let Q : ↥F → Finset (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) := fun c ↦
            unitBlockSupport (L ^ k) (L * (L ^ m * chamberFlowSide L m Tr K k)) (ĉ c)
        let Qz : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ↥F → Finset
            (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) := fun _ c ↦ Q c
        let Kc : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → (↥F → ℂ) →
            (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin
            2) → (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ
            Fin 2) → ℂ := fun x t j j' ↦ chamberStopKernelDiff ρ L k
            (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl ((L : ℝ) ^ k * depthMass L mbar K) (q k)
            (αχ k) (fun c : ↥F ↦ ĉ c) cθ x t j j'
        (∀ x ∈ Ωsf, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx) → ExteriorAlgebra.treeRootNorm bN h_G
            (ExteriorAlgebra.diamWeight ϑ₀ (dJ x)) (∑ j, ∑ j', Kc x t j j' •
            (ExteriorAlgebra.ι ℂ (bN j) * ExteriorAlgebra.ι ℂ (bN j'))) ≤ 4 * h_G ^ 2 * CK * eV ^
            (2 * εV)) ∧
        (∃ (A₁f : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ↥F → (↥F → ℂ) →
            (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin
            2) → (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ
            Fin 2) → ℂ)
            (A₂f : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
                (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ↥F → ↥F → (↥F → ℂ) →
                (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ
                Fin 2) → (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) ×
                (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℂ)
            (Jr₁ : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
                (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ↥F → (↥F → ℂ) → Finset
                (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ
                Fin 2))
            (Jr₂ : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
                (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ↥F → ↥F → (↥F → ℂ) →
                Finset (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) ×
                (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)),
            (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ᶠ w in 𝓝
                (t c'), ∀ j j', HasDerivAt (fun z ↦ Kc x
                (Function.update (Function.update t c' w) c z) j j')
                (A₁f x c (Function.update t c' w) j j') (t c)) ∧
            (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ j j',
                HasDerivAt (fun w ↦ A₁f x c (Function.update t c' w) j j') (A₂f x c c' t j j')
                (t c')) ∧
            (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ j j', A₁f x c t j j' ≠ 0
                → j ∈ Jr₁ x c t) ∧
            (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ j j', A₂f x c
                c' t j j' ≠ 0 → j ∈ Jr₂ x c c' t) ∧
            (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ y,
                (((Jr₁ x c t).filter fun j ↦ π' x j = y).card : ℝ) ≤ 4) ∧
            (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ y,
                (((Jr₂ x c c' t).filter fun j ↦ π' x j = y).card : ℝ) ≤ 4) ∧
            (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ j y', ∑ j' ∈ univ.filter
                (fun j' ↦ π' x j' = y'), ‖A₁f x c t j j'‖ ≤ C₁ * εc * ∑ z ∈ Qz x c, Real.exp
                (-(γF * dY x (π' x j) z)) * Real.exp (-(γF * dY x z y'))) ∧
            (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ j' y, ∑ j ∈ univ.filter
                (fun j ↦ π' x j = y), ‖A₁f x c t j j'‖ ≤ C₁ * εc * ∑ z ∈ Qz x c, Real.exp
                (-(γF * dY x y z)) * Real.exp (-(γF * dY x z (π' x j')))) ∧
            (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ j y', ∑ j' ∈
                univ.filter (fun j' ↦ π' x j' = y'), ‖A₂f x c c' t j j'‖ ≤ CH ^ 2 * εc * εc' * ∑ z
                ∈ Qz x c, ∑ z' ∈ Qz x c', (Real.exp (-(γF * dY x (π' x j) z)) * Real.exp
                (-(γF * dY x z z')) * Real.exp (-(γF * dY x z' y')) + Real.exp
                (-(γF * dY x (π' x j) z')) * Real.exp (-(γF * dY x z' z)) * Real.exp
                (-(γF * dY x z y'))))) ∧
        ∃ g : ↥F → ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ℂ → ℂ,
            (∀ x ∈ Ωsf, ∀ c, ContinuousOn (g c x) (Metric.ball 0 txp)) ∧
            (∀ x ∈ Ωsf, ∀ c, Set.EqOn (Complex.exp ∘ g c x)
                (fun s ↦ Ystop (P x.1 x.2) (fun l ↦ ∑ u : ↥F, (Pi.single c s : ↥F → ℂ) u *
                (ĉ u l : ℂ)) / Ystop (P x.1 x.2) (fun l ↦ ∑ u : ↥F, (0 : ↥F → ℂ) u * (ĉ u l : ℂ)))
                (Metric.ball 0 txp)) ∧
            (∀ x ∈ Ωsf, ∀ c, g c x 0 = 0) ∧
            (∀ x ∈ Ωsf, ∀ c, ∀ s ∈ Metric.ball (0 : ℂ) txp, ‖g c x s -
                (chamberStopFreeLog ρ L m Tr K k (depthMass L mbar K) q αχ (ĉ 0)) s‖ ≤ M₁))
    (N3 :
      ∀ᶠ CF₀ in (atTop : Filter ℝ), ∀ᶠ γF₀ in 𝓝[>] (0 : ℝ),
      ∀ (L : ℕ) [NeZero L], Odd L →
        61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 →
        ∀ {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)),
        IsReflectionEigenbasis bE →
        ∀ᶠ m in atTop, ∀ mbar : ℝ, 0 < mbar → mbar ≤ 1 → ∀ p : P, adm p →
        ∀ (z : ProbeSpace) (r : ℝ), (∀ μ ν y, β p μ ν y ≠ 0 → ‖y - z‖ ≤ r) → 0 ≤ r →
        ∀ B : ℝ, 0 < B → (∀ i μ ν y, |partialDeriv i (β p μ ν) y| ≤ B) →
          (∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (β p μ ν)) y| ≤ B) →
        ∃ eΘ : ℝ, 0 < eΘ ∧ ∀ e : ℝ, 0 < e → e ≤ eΘ →
        ∀ (vK : ℝ) (Tr ℓ : ℕ) [NeZero ℓ],
        vK = -Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)) →
        Tr + 1 = m + depthSizeExp L 2 vK 0 → L * ℓ = L ^ (Tr + (Int.log L mbar⁻¹).toNat) →
        ∃ NΘ : ℕ, ∀ N, NΘ ≤ N → ∀ w : ProbeLattice,
        (∀ y : ProbeSpace, ‖y - (z + latticePoint ((L : ℝ) ^ (-(N : ℤ))) w)‖ ≤ r + 2 →
          ∀ μ, ((ℓ * L ^ N : ℕ) : ℝ) * ((L : ℝ) ^ (-(N : ℤ)) / 2) / 8 ≤ y μ ∧
            y μ ≤ 7 * (((ℓ * L ^ N : ℕ) : ℝ) * ((L : ℝ) ^ (-(N : ℤ)) / 2)) / 8) →
        ∀ K k₀ : ℕ, K = N + (Int.log L mbar⁻¹).toNat → k₀ + 1 = stopLevel L m 2 Tr K vK →
        ∀ q : ℕ → ℝ, (∀ i, q i = Real.exp (-depthLogCharge L vK (K - i))) →
        ∀ αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ, (∀ i, αχ i = fun _ ↦ Real.pi / q i) →
        ∀ ĉ : (Fin 3 → ℕ) → LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m *
            chamberFlowSide L m Tr K (k₀ + 1))))) (Fin 3) → ℝ,
          (∀ c l, ĉ c l = e⁻¹ * (√((L ^ (k₀ + 1) : ℕ) : ℝ))⁻¹ *
            periodizedSource (fun _ ↦ L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K
              (k₀ + 1)))) ((L : ℝ) ^ (-(N : ℤ)))
              (referenceCellForm (ℓ * L ^ N) ((L : ℝ) ^ (-(N : ℤ)))
                (latticePoint ((L : ℝ) ^ (-(N : ℤ))) w) (β p) c)
              (LatticeLink.equivCubicalCell l)) →
        ∀ h Cβ : ℝ, h = ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) →
          Cβ = 2 * √h * (1 + h + 3 * h ^ 2) * B →
        let k : ℕ := k₀ + 1
        let F : Finset (Fin 3 → ℕ) := Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (2 * L)
        let tx : ℝ := q (k₀ + 1) ^ (3 * orderedEpsilon) / (1 + √h * Cβ)
        let pt : ℝ := depthLogCharge L vK (K - (k₀ + 1)) ^ 19
        let Ωsf : Set ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) :=
            (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3)
            (L * (L ^ m * chamberFlowSide L m Tr K k)) pt
        let cθ : (Fin 3 → ℝ) → Fin 3 → ℝ := fun θ μ ↦ θ μ /
            (Real.exp (-depthLogCharge L vK (K - k)) * ((L * (L ^ m * chamberFlowSide L m Tr K k) :
            ℕ) : ℝ))
        let CFc : ℝ := 3 * responseScaleConst CF₀ γF₀
        let γF : ℝ := γF₀ / 2
        let M : ℝ := ((L ^ m : ℕ) : ℝ)
        let hLc : ℝ := 6 * responseScaleConst CFc γF
        let CH : ℝ := legDerivConst M CFc
        let ϑ₀ : ℝ := min ((L : ℝ)⁻¹ ^ 3 / (12 * Real.exp 1) / 2) (min (γF / 8) (1 / M))
        let εc : ℝ := √h * Cβ
        let εc' : ℝ := √h * Cβ
        let bM := Pi.basisFun ℂ (ActivityLeg (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k)))
            (L ^ k * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2)
        let bN := Pi.basisFun ℂ (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) ×
            (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)
        let 𝒳 : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → Finset
            (Finset (Fin 3 → ZMod (L * chamberFlowSide L m Tr K k))) := fun _ ↦ connectedPolymers
            (L * chamberFlowSide L m Tr K k)
        let π' : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) →
            (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin
            2) → (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) := fun _ j ↦
            (ofLex j).1.1
        let dY : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) →
            (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) →
            (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) → ℝ := fun _ y y' ↦
            (ZMod.torusSupDist y y' : ℝ)
        let Q : ↥F → Finset (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) := fun c ↦
            unitBlockSupport (L ^ k) (L * (L ^ m * chamberFlowSide L m Tr K k)) (ĉ c)
        let Qz : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ↥F → Finset
            (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) := fun _ c ↦ Q c
        let Pz : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ↥F → Finset
            (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) := fun x c ↦
            torusSupNeighbourhood (Qz x c) (L ^ m + 1)
        let Xp : (Finset (Fin 3 → ZMod (L * chamberFlowSide L m Tr K k))) → Finset
            (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) := fun X ↦
            polymerUnitNeighbourhood (L ^ m) (L * chamberFlowSide L m Tr K k) X
        let eX : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) →
            (Finset (Fin 3 → ZMod (L * chamberFlowSide L m Tr K k))) →
            (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin
            2) → ℕ := fun x X j ↦ ZMod.setTorusSupDist {π' x j} (Xp X)
        let pos : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) →
            (ActivityLeg (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k))) (L ^ k * L ^ m)
            (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) → Fin 2 → (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) := fun _ i o ↦ chamberLegPosition L k
            (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl (L ^ k * L ^ m) (ofLex i).1 o
        let Hf : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → (↥F → ℂ) →
            ((ActivityLeg (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k))) (L ^ k * L ^ m)
            (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) → ℂ) →ₗ[ℂ] ((((Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℂ) :=
            fun x t ↦ chamberStopLegMap ρ L k (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl
            ((L : ℝ) ^ k * depthMass L mbar K) (q k) (399 / 400) (αχ k) (L ^ k * L ^ m)
            (fun c : ↥F ↦ ĉ c) cθ x t
        let supp : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) (Fin 3) → ℝ) → Finset
            (Fin 3 → ZMod (L * chamberFlowSide L m Tr K (k₀ + 1))) → Finset
            (ActivityLeg (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))))
            (L ^ (k₀ + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) := fun _ X ↦ univ.filter fun g ↦ g ∈
            activityLegs ((Int.castAddHom (ZMod (L ^ (k₀ + 1) *
            (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))))).compLeft (Fin 3))
            (L ^ (k₀ + 1) * L ^ m) (L * chamberFlowSide L m Tr K (k₀ + 1)) X
        (∀ x ∈ Ωsf, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∑ j, ‖bN.repr
            (Hf x t (bM i)) j‖ * Real.exp (ϑ₀ * eX x X j) ≤ hLc) ∧
            (∀ x ∈ Ωsf, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀ j,
                ‖bN.repr (Hf x t (bM i)) j‖ * Real.exp (ϑ₀ * eX x X j) ≤ Real.exp
                (-(γF / 4 * eX x X j)) * hLc) ∧
        ∀ (gF : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ↥F → (↥F → ℂ) →
            ((ActivityLeg (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k))) (L ^ k * L ^ m)
            (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) → ℂ) →ₗ[ℂ] ((((Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℂ))
            (GF : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
                (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ↥F → ↥F → (↥F → ℂ) →
                ((ActivityLeg (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k))) (L ^ k * L ^ m)
                (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) → ℂ) →ₗ[ℂ] ((((Fin 3 → ZMod
                (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℂ)),
            (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ᶠ w in 𝓝
                (t c'), ∀ i j, HasDerivAt (fun z ↦ bN.repr
                (Hf x (Function.update (Function.update t c' w) c z) (bM i)) j)
                (bN.repr (gF x c (Function.update t c' w) (bM i)) j) (t c)) →
            (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ i j, HasDerivAt
                (fun w ↦ bN.repr (Hf x (Function.update t c w) (bM i)) j)
                (bN.repr (gF x c t (bM i)) j) (t c)) →
            (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ i j,
                HasDerivAt (fun w ↦ bN.repr (gF x c (Function.update t c' w) (bM i)) j)
                (bN.repr (GF x c c' t (bM i)) j) (t c')) →
            (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X,
                ∀ y', ∑ j ∈ univ.filter (fun j ↦ π' x j = y'), ‖bN.repr (gF x c t (bM i)) j‖ ≤ CH *
                εc * ∑ k, ∑ z ∈ Pz x c, Real.exp (-(γF * dY x (pos x i k) z)) * Real.exp
                (-(γF * dY x z y'))) ∧
            (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X,
                ∀ y', ∑ j ∈ univ.filter (fun j ↦ π' x j = y'), ‖bN.repr (gF x c t (bM i)) j‖ ≤ CH *
                εc' * ∑ k, ∑ z ∈ Pz x c, Real.exp (-(γF * dY x (pos x i k) z)) * Real.exp
                (-(γF * dY x z y'))) ∧
            (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x, ∀ i
                ∈ supp x X, ∀ y', ∑ j ∈ univ.filter (fun j ↦ π' x j = y'), ‖bN.repr
                (GF x c c' t (bM i)) j‖ ≤ CH ^ 2 * εc * εc' * ∑ k, ∑ z ∈ Pz x c, ∑ z' ∈ Pz x c',
                (Real.exp (-(γF * dY x (pos x i k) z)) * Real.exp (-(γF * dY x z z')) * Real.exp
                (-(γF * dY x z' y')) + Real.exp (-(γF * dY x (pos x i k) z')) * Real.exp
                (-(γF * dY x z' z)) * Real.exp (-(γF * dY x z y')))))
    (N4 :
      ∀ᶠ γF₀ in 𝓝[>] (0 : ℝ),
      ∀ (L : ℕ) [NeZero L] (hL : Odd L),
        61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 →
        ∀ {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)),
        IsReflectionEigenbasis bE →
        ∀ᶠ m in atTop, ∀ mbar : ℝ, 0 < mbar → mbar ≤ 1 → ∀ p : P, adm p →
        ∀ (z : ProbeSpace) (r : ℝ), (∀ μ ν y, β p μ ν y ≠ 0 → ‖y - z‖ ≤ r) → 0 ≤ r →
        ∀ B : ℝ, 0 < B → (∀ i μ ν y, |partialDeriv i (β p μ ν) y| ≤ B) →
          (∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (β p μ ν)) y| ≤ B) →
        ∃ eΘ : ℝ, 0 < eΘ ∧ ∀ e : ℝ, 0 < e → e ≤ eΘ →
        ∀ (vK : ℝ) (Tr ℓ : ℕ) [NeZero ℓ],
        vK = -Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)) →
        Tr + 1 = m + depthSizeExp L 2 vK 0 → L * ℓ = L ^ (Tr + (Int.log L mbar⁻¹).toNat) →
        ∃ NΘ : ℕ, ∀ N, NΘ ≤ N → ∀ w : ProbeLattice,
        (∀ y : ProbeSpace, ‖y - (z + latticePoint ((L : ℝ) ^ (-(N : ℤ))) w)‖ ≤ r + 2 →
          ∀ μ, ((ℓ * L ^ N : ℕ) : ℝ) * ((L : ℝ) ^ (-(N : ℤ)) / 2) / 8 ≤ y μ ∧
            y μ ≤ 7 * (((ℓ * L ^ N : ℕ) : ℝ) * ((L : ℝ) ^ (-(N : ℤ)) / 2)) / 8) →
        ∀ K k₀ : ℕ, K = N + (Int.log L mbar⁻¹).toNat → k₀ + 1 = stopLevel L m 2 Tr K vK →
        ∀ q : ℕ → ℝ, (∀ i, q i = Real.exp (-depthLogCharge L vK (K - i))) →
        ∀ αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ, (∀ i, αχ i = fun _ ↦ Real.pi / q i) →
        ∀ ĉ : (Fin 3 → ℕ) → LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m *
            chamberFlowSide L m Tr K (k₀ + 1))))) (Fin 3) → ℝ,
          (∀ c l, ĉ c l = e⁻¹ * (√((L ^ (k₀ + 1) : ℕ) : ℝ))⁻¹ *
            periodizedSource (fun _ ↦ L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K
              (k₀ + 1)))) ((L : ℝ) ^ (-(N : ℤ)))
              (referenceCellForm (ℓ * L ^ N) ((L : ℝ) ^ (-(N : ℤ)))
                (latticePoint ((L : ℝ) ^ (-(N : ℤ))) w) (β p) c)
              (LatticeLink.equivCubicalCell l)) →
        ∀ h Cβ : ℝ, h = ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) →
          Cβ = 2 * √h * (1 + h + 3 * h ^ 2) * B →
        let k : ℕ := k₀ + 1
        let F : Finset (Fin 3 → ℕ) := Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (2 * L)
        let tx : ℝ := q (k₀ + 1) ^ (3 * orderedEpsilon) / (1 + √h * Cβ)
        let pt : ℝ := depthLogCharge L vK (K - (k₀ + 1)) ^ 19
        let Ωsf : Set ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) :=
            (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3)
            (L * (L ^ m * chamberFlowSide L m Tr K k)) pt
        let cθ : (Fin 3 → ℝ) → Fin 3 → ℝ := fun θ μ ↦ θ μ /
            (Real.exp (-depthLogCharge L vK (K - k)) * ((L * (L ^ m * chamberFlowSide L m Tr K k) :
            ℕ) : ℝ))
        let γF : ℝ := γF₀ / 2
        let M : ℝ := ((L ^ m : ℕ) : ℝ)
        let rs : ℝ := ((L * chamberFlowSide L m Tr K k : ℕ) : ℝ)
        let dsep : ℝ := M * rs / (8 * L) - 1
        let h_G : ℝ := 1 + √((1 - (L : ℝ)⁻¹)⁻¹ + ((L : ℝ)⁻¹ ^ 3)⁻¹)
        let ϑ₀ : ℝ := min ((L : ℝ)⁻¹ ^ 3 / (12 * Real.exp 1) / 2) (min (γF / 8) (1 / M))
        let αG : ℝ := 2 * (1 - (L : ℝ)⁻¹)⁻¹ + 4 * Real.exp 1 * ((L : ℝ)⁻¹ ^ 3)⁻¹ *
            (24 / ((L : ℝ)⁻¹ ^ 3 / (12 * Real.exp 1))) ^ 3
        let bN := Pi.basisFun ℂ (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) ×
            (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)
        let 𝒳 : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → Finset
            (Finset (Fin 3 → ZMod (L * chamberFlowSide L m Tr K k))) := fun _ ↦ connectedPolymers
            (L * chamberFlowSide L m Tr K k)
        let π' : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) →
            (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin
            2) → (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) := fun _ j ↦
            (ofLex j).1.1
        let Q : ↥F → Finset (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) := fun c ↦
            unitBlockSupport (L ^ k) (L * (L ^ m * chamberFlowSide L m Tr K k)) (ĉ c)
        let Qz : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ↥F → Finset
            (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) := fun _ c ↦ Q c
        let dPs : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ↥F →
            (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) → ℕ := fun x c y ↦
            ZMod.setTorusSupDist {y} (Qz x c)
        let dP : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ↥F →
            (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin
            2) → ℕ := fun x c j ↦ dPs x c (π' x j)
        let d : ↥F → ↥F → ℝ := fun c c' ↦ markSeparation Q dsep c c'
        let Hf : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → (↥F → ℂ) →
            ((ActivityLeg (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k))) (L ^ k * L ^ m)
            (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) → ℂ) →ₗ[ℂ] ((((Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℂ) :=
            fun x t ↦ chamberStopLegMap ρ L k (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl
            ((L : ℝ) ^ k * depthMass L mbar K) (q k) (399 / 400) (αχ k) (L ^ k * L ^ m)
            (fun c : ↥F ↦ ĉ c) cθ x t
        let Kc : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → (↥F → ℂ) →
            (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin
            2) → (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ
            Fin 2) → ℂ := fun x t j j' ↦ chamberStopKernelDiff ρ L k
            (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl ((L : ℝ) ^ k * depthMass L mbar K) (q k)
            (αχ k) (fun c : ↥F ↦ ĉ c) cθ x t j j'
        let μs : ℕ → ℝ := fun i ↦ (chamberFlowPairProducedOf ρ L m Tr K vK orderedEpsilon
            (399 / 400) (7 * decay₀ + 7) mbar ((9 : ℕ) : ℝ)
            (chamberFlowProjectedFamily L hL m Tr K bE)
            (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7) ρ
            bE mbar ((9 : ℕ) : ℝ) 2).1 i).1
        let mtc : ℂ := ((μs (k₀ + 1) : ℝ) : ℂ)
        let E : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) (Fin 3) → ℝ) → Finset
            (Fin 3 → ZMod (L * chamberFlowSide L m Tr K (k₀ + 1))) → (↥F → ℂ) → ExteriorAlgebra ℂ
            (ActivityLeg (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))))
            (L ^ (k₀ + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ) := fun x X u ↦ localInteraction
            (fun y : ChamberSite (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K
            (k₀ + 1)))) ↦ cubeIndex (L ^ (k₀ + 1) * L ^ m) (L * chamberFlowSide L m Tr K (k₀ + 1))
            y.1) (fun b : ChamberSite (L ^ (k₀ + 1) * (L *
            (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) × (Fin 2 ⊕ Fin 2) ↦
            (toLex (Sum.inl b, 0) : ActivityLeg (L ^ (k₀ + 1) *
            (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) (L ^ (k₀ + 1) * L ^ m)
            (Fin 2 ⊕ Fin 2) ×ₗ Fin 2)) (fun b : ChamberSite (L ^ (k₀ + 1) *
            (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) × (Fin 2 ⊕ Fin 2) ↦
            (toLex (Sum.inl b, 1) : ActivityLeg (L ^ (k₀ + 1) *
            (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) (L ^ (k₀ + 1) * L ^ m)
            (Fin 2 ⊕ Fin 2) ×ₗ Fin 2)) (((L ^ (k₀ + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48) mtc
            (fun X ↦ extendFamily _ (chamberFlowPairActivityOf ρ L m Tr K vK orderedEpsilon
            (399 / 400) (7 * decay₀ + 7) mbar ((9 : ℕ) : ℝ)
            (chamberFlowProjectedFamily L hL m Tr K bE) μs (k₀ + 1)).1.1 X
            (chamberPhotonField L (k₀ + 1) (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))) rfl
            (x.2 + fun l : LatticeLink (Fin 3 → ZMod (L *
            (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) (Fin 3) ↦ x.1 l.dir /
            (Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) *
            ((L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)) : ℕ) : ℝ))), fun l ↦ ∑ u' : ↥F, u u'
            * (ĉ u' l : ℂ))) X
        let W : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → (↥F → ℂ) → ℂ := fun x t ↦
            chamberStopTreeLog ρ L k (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl
            ((L : ℝ) ^ k * depthMass L mbar K) (q k) (399 / 400) (αχ k) (L ^ k * L ^ m)
            (fun c : ↥F ↦ ĉ c) cθ x (𝒳 x) (E x) t
        (∀ x ∈ Ωsf, AnalyticOnNhd ℂ (W x) (Set.univ.pi fun _ : ↥F ↦ Metric.ball (0 : ℂ) tx)) ∧
        ∀ (DVf : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ↥F → (↥F → ℂ) →
            ExteriorAlgebra ℂ ((((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) ×
            (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℂ))
            (DDVf : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
                (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ↥F → ↥F → (↥F → ℂ) →
                ExteriorAlgebra ℂ ((((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) ×
                (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℂ)),
            (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ᶠ w in 𝓝
                (t c'), ∀ S, HasDerivAt (fun z ↦ bN.ExteriorAlgebra.repr
                (-(∑ j, ∑ j', Kc x (Function.update (Function.update t c' w) c z) j j' •
                (ExteriorAlgebra.ι ℂ (bN j) * ExteriorAlgebra.ι ℂ (bN j'))) + ∑ X ∈ 𝒳 x,
                ExteriorAlgebra.map (Hf x (Function.update (Function.update t c' w) c z))
                (E x X (Function.update (Function.update t c' w) c z)) - algebraMap ℂ
                (ExteriorAlgebra ℂ ((((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) ×
                (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℂ)) (∑ X ∈ 𝒳 x, ExteriorAlgebra.algebraMapInv
                (E x X (Function.update (Function.update t c' w) c z)))) S)
                (bN.ExteriorAlgebra.repr (DVf x c (Function.update t c' w)) S) (t c)) →
            (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ S, HasDerivAt
                (fun w ↦ bN.ExteriorAlgebra.repr (DVf x c (Function.update t c' w)) S)
                (bN.ExteriorAlgebra.repr (DDVf x c c' t) S) (t c')) →
            (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ‖iteratedFDeriv
                ℂ 2 (W x - (fun u ↦ ∑ X ∈ 𝒳 x, ExteriorAlgebra.algebraMapInv (E x X u))) t
                ![Pi.single c 1, Pi.single c' 1]‖ ≤ 2 * ExteriorAlgebra.treeSumNorm bN h_G
                (fun _ ↦ 1) (DDVf x c c' t) + 2 * αG * ExteriorAlgebra.treeSumNorm bN h_G
                (ExteriorAlgebra.setDistWeight ϑ₀ (dP x c)) (DVf x c t) *
                ExteriorAlgebra.treeRootNorm bN h_G (ExteriorAlgebra.setDistWeight ϑ₀ (dP x c'))
                (DVf x c' t) * Real.exp (-ϑ₀ * d c c')))
    (N5 :
      ∀ᶠ _CF₀ in (atTop : Filter ℝ), ∀ᶠ _γF₀ in 𝓝[>] (0 : ℝ),
      ∀ (L : ℕ) [NeZero L] (hL : Odd L),
        61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 →
        ∀ {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)),
        IsReflectionEigenbasis bE →
        ∀ᶠ m in atTop, ∀ mbar : ℝ, 0 < mbar → mbar ≤ 1 → ∀ p : P, adm p →
        ∀ (z : ProbeSpace) (r : ℝ), (∀ μ ν y, β p μ ν y ≠ 0 → ‖y - z‖ ≤ r) → 0 ≤ r →
        ∀ B : ℝ, 0 < B → (∀ i μ ν y, |partialDeriv i (β p μ ν) y| ≤ B) →
          (∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (β p μ ν)) y| ≤ B) →
        ∃ eΘ : ℝ, 0 < eΘ ∧ ∀ e : ℝ, 0 < e → e ≤ eΘ →
        ∀ (vK : ℝ) (Tr ℓ : ℕ) [NeZero ℓ],
        vK = -Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)) →
        Tr + 1 = m + depthSizeExp L 2 vK 0 → L * ℓ = L ^ (Tr + (Int.log L mbar⁻¹).toNat) →
        ∃ NΘ : ℕ, ∀ N, NΘ ≤ N → ∀ w : ProbeLattice,
        (∀ y : ProbeSpace, ‖y - (z + latticePoint ((L : ℝ) ^ (-(N : ℤ))) w)‖ ≤ r + 2 →
          ∀ μ, ((ℓ * L ^ N : ℕ) : ℝ) * ((L : ℝ) ^ (-(N : ℤ)) / 2) / 8 ≤ y μ ∧
            y μ ≤ 7 * (((ℓ * L ^ N : ℕ) : ℝ) * ((L : ℝ) ^ (-(N : ℤ)) / 2)) / 8) →
        ∀ K k₀ : ℕ, K = N + (Int.log L mbar⁻¹).toNat → k₀ + 1 = stopLevel L m 2 Tr K vK →
        ∀ q : ℕ → ℝ, (∀ i, q i = Real.exp (-depthLogCharge L vK (K - i))) →
        ∀ αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ, (∀ i, αχ i = fun _ ↦ Real.pi / q i) →
        ∀ ĉ : (Fin 3 → ℕ) → LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m *
            chamberFlowSide L m Tr K (k₀ + 1))))) (Fin 3) → ℝ,
          (∀ c l, ĉ c l = e⁻¹ * (√((L ^ (k₀ + 1) : ℕ) : ℝ))⁻¹ *
            periodizedSource (fun _ ↦ L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K
              (k₀ + 1)))) ((L : ℝ) ^ (-(N : ℤ)))
              (referenceCellForm (ℓ * L ^ N) ((L : ℝ) ^ (-(N : ℤ)))
                (latticePoint ((L : ℝ) ^ (-(N : ℤ))) w) (β p) c)
              (LatticeLink.equivCubicalCell l)) →
        ∀ h Cβ : ℝ, h = ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) →
          Cβ = 2 * √h * (1 + h + 3 * h ^ 2) * B →
        let k : ℕ := k₀ + 1
        let F : Finset (Fin 3 → ℕ) := Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (2 * L)
        let tx : ℝ := q (k₀ + 1) ^ (3 * orderedEpsilon) / (1 + √h * Cβ)
        let rt : ℝ := tx / 4
        let pt : ℝ := depthLogCharge L vK (K - (k₀ + 1)) ^ 19
        let Ωsf : Set ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) :=
            (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3)
            (L * (L ^ m * chamberFlowSide L m Tr K k)) pt
        let mt : ℝ := (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
            (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).1
        let εv : ℝ := (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
            (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).2
        let Ystop : (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3)
            → ℝ) → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k))))
            (Fin 3) → ℂ) → ℂ := fun A ζ ↦ chamberFlowStopDensity ρ L hL m Tr K vK orderedEpsilon
            (399 / 400) (7 * decay₀ + 7) bE mbar ((9 : ℕ) : ℝ) mt εv k₀ A ζ
        let P : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ) → LatticeLink
            (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ := fun θ A ↦ A +
            fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) ↦
            θ l.dir / (Real.exp (-depthLogCharge L vK (K - k)) *
            ((L * (L ^ m * chamberFlowSide L m Tr K k) : ℕ) : ℝ))
        let cθ : (Fin 3 → ℝ) → Fin 3 → ℝ := fun θ μ ↦ θ μ /
            (Real.exp (-depthLogCharge L vK (K - k)) * ((L * (L ^ m * chamberFlowSide L m Tr K k) :
            ℕ) : ℝ))
        let μs : ℕ → ℝ := fun i ↦ (chamberFlowPairProducedOf ρ L m Tr K vK orderedEpsilon
            (399 / 400) (7 * decay₀ + 7) mbar ((9 : ℕ) : ℝ)
            (chamberFlowProjectedFamily L hL m Tr K bE)
            (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7) ρ
            bE mbar ((9 : ℕ) : ℝ) 2).1 i).1
        let mtc : ℂ := ((μs (k₀ + 1) : ℝ) : ℂ)
        let E : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) (Fin 3) → ℝ) → Finset
            (Fin 3 → ZMod (L * chamberFlowSide L m Tr K (k₀ + 1))) → (↥F → ℂ) → ExteriorAlgebra ℂ
            (ActivityLeg (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))))
            (L ^ (k₀ + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ) := fun x X u ↦ localInteraction
            (fun y : ChamberSite (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K
            (k₀ + 1)))) ↦ cubeIndex (L ^ (k₀ + 1) * L ^ m) (L * chamberFlowSide L m Tr K (k₀ + 1))
            y.1) (fun b : ChamberSite (L ^ (k₀ + 1) * (L *
            (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) × (Fin 2 ⊕ Fin 2) ↦
            (toLex (Sum.inl b, 0) : ActivityLeg (L ^ (k₀ + 1) *
            (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) (L ^ (k₀ + 1) * L ^ m)
            (Fin 2 ⊕ Fin 2) ×ₗ Fin 2)) (fun b : ChamberSite (L ^ (k₀ + 1) *
            (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) × (Fin 2 ⊕ Fin 2) ↦
            (toLex (Sum.inl b, 1) : ActivityLeg (L ^ (k₀ + 1) *
            (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) (L ^ (k₀ + 1) * L ^ m)
            (Fin 2 ⊕ Fin 2) ×ₗ Fin 2)) (((L ^ (k₀ + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48) mtc
            (fun X ↦ extendFamily _ (chamberFlowPairActivityOf ρ L m Tr K vK orderedEpsilon
            (399 / 400) (7 * decay₀ + 7) mbar ((9 : ℕ) : ℝ)
            (chamberFlowProjectedFamily L hL m Tr K bE) μs (k₀ + 1)).1.1 X
            (chamberPhotonField L (k₀ + 1) (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))) rfl
            (x.2 + fun l : LatticeLink (Fin 3 → ZMod (L *
            (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) (Fin 3) ↦ x.1 l.dir /
            (Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) *
            ((L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)) : ℕ) : ℝ))), fun l ↦ ∑ u' : ↥F, u u'
            * (ĉ u' l : ℂ))) X
        let W : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → (↥F → ℂ) → ℂ := fun x t ↦
            chamberStopTreeLog ρ L k (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl
            ((L : ℝ) ^ k * depthMass L mbar K) (q k) (399 / 400) (αχ k) (L ^ k * L ^ m)
            (fun c : ↥F ↦ ĉ c) cθ x (connectedPolymers (L * chamberFlowSide L m Tr K k)) (E x) t
        let D : (↥F → ℂ) → ℂ := fun t ↦ ∑ X ∈ connectedPolymers (L * chamberFlowSide L m Tr K k),
            chamberFlowAccumulatedDeterminant ρ L m Tr K (depthMass L mbar K) q αχ k X
            (fun l ↦ ∑ c : ↥F, t c * (ĉ c l : ℂ))
        ∃ G : (↥F → ℂ) → ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ℂ,
            (∀ t : ↥F → ℂ, (∀ i, ‖t i‖ < tx) → ∀ θ ∈ Set.univ.pi
                (fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi), ∀ A ∈ terminalSmall (Fin 3)
                (L * (L ^ m * chamberFlowSide L m Tr K k)) pt, Ystop (P θ A)
                (fun l ↦ ∑ u : ↥F, t u * (ĉ u l : ℂ)) = Ystop (P θ A)
                (fun l ↦ ∑ u : ↥F, (0 : ↥F → ℂ) u * (ĉ u l : ℂ)) * Complex.exp (G t (θ, A))) ∧
            (∀ x ∈ Ωsf, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → G t x = D t + W x t - W x 0) ∧
            (∀ t, Measurable fun x ↦ G t x) ∧
            ∃ Bt : ℝ,
            (∀ x ∈ Ωsf, ∀ t : ↥F → ℂ, (∀ c, ‖t c‖ = rt) → ‖Complex.exp (G t x)‖ ≤ Bt)) :
    ∀ (L : ℕ) [NeZero L], Odd L →
      61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 →
      ∀ {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)),
      IsReflectionEigenbasis bE →
      ∀ᶠ m in atTop, ∀ mbar : ℝ, 0 < mbar → mbar ≤ 1 → ∀ p : P, adm p →
      ∀ (z : ProbeSpace) (r : ℝ), (∀ μ ν y, β p μ ν y ≠ 0 → ‖y - z‖ ≤ r) → 0 ≤ r →
      ∀ B : ℝ, 0 < B → (∀ i μ ν y, |partialDeriv i (β p μ ν) y| ≤ B) →
        (∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (β p μ ν)) y| ≤ B) →
      ∃ eΘ : ℝ, 0 < eΘ ∧ ∀ e : ℝ, 0 < e → e ≤ eΘ →
      ∀ (vK : ℝ) (Tr ℓ : ℕ) [NeZero ℓ],
      vK = -Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)) →
      Tr + 1 = m + depthSizeExp L 2 vK 0 → L * ℓ = L ^ (Tr + (Int.log L mbar⁻¹).toNat) →
      ∃ NΘ : ℕ, ∀ N, NΘ ≤ N → ∀ x : ProbeLattice,
      (∀ y : ProbeSpace, ‖y - (z + latticePoint ((L : ℝ) ^ (-(N : ℤ))) x)‖ ≤ r + 2 →
        ∀ μ, ((ℓ * L ^ N : ℕ) : ℝ) * ((L : ℝ) ^ (-(N : ℤ)) / 2) / 8 ≤ y μ ∧
          y μ ≤ 7 * (((ℓ * L ^ N : ℕ) : ℝ) * ((L : ℝ) ^ (-(N : ℤ)) / 2)) / 8) →
      ∀ K k₀ : ℕ, K = N + (Int.log L mbar⁻¹).toNat → k₀ + 1 = stopLevel L m 2 Tr K vK →
      ∀ q : ℕ → ℝ, (∀ i, q i = Real.exp (-depthLogCharge L vK (K - i))) →
      ∀ αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ, (∀ i, αχ i = fun _ ↦ Real.pi / q i) →
      ∀ ĉ₀ : LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m *
          chamberFlowSide L m Tr K (k₀ + 1))))) (Fin 3) → ℝ,
        (∀ l, ĉ₀ l = e⁻¹ * (√((L ^ (k₀ + 1) : ℕ) : ℝ))⁻¹ *
          periodizedSource (fun _ ↦ L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K
            (k₀ + 1)))) ((L : ℝ) ^ (-(N : ℤ)))
            (referenceCellForm (ℓ * L ^ N) ((L : ℝ) ^ (-(N : ℤ)))
              (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) 0)
            (LatticeLink.equivCubicalCell l)) →
      ∀ h Cβ rt κ₁ sκ : ℝ, h = ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) →
        Cβ = 2 * √h * (1 + h + 3 * h ^ 2) * B →
        rt = q (k₀ + 1) ^ (3 * orderedEpsilon) / (1 + √h * Cβ) / 4 →
        κ₁ = 6 * q (k₀ + 1) ^ (1 / 4 - 9 * orderedEpsilon) → sκ = 1 / 2 →
      ∃ ν : ℝ, ∀ dd : ℕ, dd ≠ 0 → dd ≤ 4 → ∀ c₀ : ℝ,
        (c₀ : ℂ) = iteratedDeriv dd (fun s ↦ Complex.exp
          (chamberStopFreeLog ρ L m Tr K (k₀ + 1) (depthMass L mbar K) q αχ ĉ₀ s)) 0 →
        referenceRoot (L * (ℓ * L ^ N)) (ℓ * L ^ N) L ![6, 6 * √2, 6 * √2, 6] ρ
            (depthMass L mbar K + (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon
              (399 / 400) (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).1)
            (q 0) ((L : ℝ) ^ (-(N : ℤ))) e c₀ (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p)
            dd ≤
            (dd.factorial : ℝ) / rt ^ dd * (2 * Real.exp 1 * κ₁ ^ sκ + ν) ∧
          (dd.factorial : ℝ) / rt ^ dd * (2 * Real.exp 1 * κ₁ ^ sκ + ν) ≤
            8 * (dd.factorial : ℝ) / rt ^ dd * κ₁ ^ sκ := by
  have hγ1 : ∀ᶠ γF₀ in 𝓝[>] (0 : ℝ), γF₀ ∈ Set.Ioo 0 1 := Ioo_mem_nhdsGT one_pos
  refine (((N1.and (N3.and N5)).and (eventually_ge_atTop (1 : ℝ))).exists).elim
    fun CF₀ hP ↦ ?_
  refine ((hP.1.1.and (hP.1.2.1.and (hP.1.2.2.and (N4.and hγ1)))).exists).elim
    fun γF₀ hQ ↦ ?_
  intro L _ hL hLfl κb _ bE hbE
  have T := forall_order_referenceRoot_le_leafData_of_stopRows hρ hρ1 adm β hβ CF₀ γF₀ hP.2
    hQ.2.2.2.2.1 hQ.2.2.2.2.2 L hL hLfl bE hbE
  refine (T.and ((hQ.1 L hL hLfl bE hbE).and ((hQ.2.1 L hL hLfl bE hbE).and
    ((hQ.2.2.2.1 L hL hLfl bE hbE).and (hQ.2.2.1 L hL hLfl bE hbE))))).mono fun m hm ↦ ?_
  intro mbar hmbar hmbar1 p hp z r hsupp hr B hB hB1 hB2
  refine (hm.1 mbar hmbar hmbar1 p hp z r hsupp hr B hB hB1 hB2).elim fun eT HT ↦ ?_
  refine (hm.2.1 mbar hmbar hmbar1 p hp z r hsupp hr B hB hB1 hB2).elim fun e1 G1 ↦ ?_
  refine (hm.2.2.1 mbar hmbar hmbar1 p hp z r hsupp hr B hB hB1 hB2).elim fun e3 G3 ↦ ?_
  refine (hm.2.2.2.1 mbar hmbar hmbar1 p hp z r hsupp hr B hB hB1 hB2).elim fun e4 G4 ↦ ?_
  refine (hm.2.2.2.2 mbar hmbar hmbar1 p hp z r hsupp hr B hB hB1 hB2).elim fun e5 G5 ↦ ?_
  refine ⟨min eT (min (min e1 e3) (min e4 e5)), lt_min HT.1 (lt_min (lt_min G1.1 G3.1)
    (lt_min G4.1 G5.1)), fun e he heΘ vK Tr ℓ _ hvK hTr hℓ ↦ ?_⟩
  have hT := heΘ.trans (min_le_left _ _)
  have hG := heΘ.trans (min_le_right _ _)
  refine (HT.2 e he hT vK Tr ℓ hvK hTr hℓ).elim fun nT HT ↦ ?_
  refine (G1.2 e he ((hG.trans (min_le_left _ _)).trans (min_le_left _ _)) vK Tr ℓ hvK hTr
    hℓ).elim fun n1 G1 ↦ ?_
  refine (G3.2 e he ((hG.trans (min_le_left _ _)).trans (min_le_right _ _)) vK Tr ℓ hvK hTr
    hℓ).elim fun n3 G3 ↦ ?_
  refine (G4.2 e he ((hG.trans (min_le_right _ _)).trans (min_le_left _ _)) vK Tr ℓ hvK hTr
    hℓ).elim fun n4 G4 ↦ ?_
  refine (G5.2 e he ((hG.trans (min_le_right _ _)).trans (min_le_right _ _)) vK Tr ℓ hvK hTr
    hℓ).elim fun n5 G5 ↦ ?_
  refine ⟨max nT (max (max n1 n3) (max n4 n5)), fun N hN x hx K k₀ hK hk₀ q hq αχ hαχ ĉ₀ hĉ₀ h Cβ
    rt κ₁ sκ hh hCβ hrt hκ₁ hsκ ↦ ?_⟩
  obtain rfl : q = fun i ↦ Real.exp (-depthLogCharge L vK (K - i)) := funext hq
  have hNT : nT ≤ N := (le_max_left _ _).trans hN
  have hNG := (le_max_right _ _).trans hN
  exact HT N hNT x hx K k₀ hK hk₀ αχ hαχ ĉ₀ hĉ₀ h Cβ rt κ₁ sκ hh hCβ hrt hκ₁ hsκ
    (G1 N ((le_max_left _ _).trans ((le_max_left _ _).trans hNG)) x hx K k₀ hK hk₀ _ (fun _ ↦ rfl)
      αχ hαχ)
    (G3 N ((le_max_right _ _).trans ((le_max_left _ _).trans hNG)) x hx K k₀ hK hk₀ _ (fun _ ↦ rfl)
      αχ hαχ)
    (G4 N ((le_max_left _ _).trans ((le_max_right _ _).trans hNG)) x hx K k₀ hK hk₀ _ (fun _ ↦ rfl)
      αχ hαχ)
    (G5 N ((le_max_right _ _).trans ((le_max_right _ _).trans hNG)) x hx K k₀ hK hk₀ _ (fun _ ↦ rfl)
      αχ
      hαχ)

open Classical in
/-- WEAKER THAN THE PRINT, said first: a REDUCTION to the four named premises of the join, NOT the
source statement (below). RANGE: `0 < ρ < 1` is the print's range (QED3.tex 31a47c5 l.516), not a
weakening; it is narrower only than the carrier lemma
`referenceRoot_chamberTunedPair_le_probeBall_of_forall_order_referenceRoot_le`,
which allows `ρ ≤ 1` (the leaf `exists_commonPair_referenceWick_le` and its reduction
`exists_commonPair_referenceWick_le_of_referenceRemainder_probeBall` have `ρ < 1`).
**The premise `hroot` of the probe-ball leaf reduction from the four named premises of the join**
(QED3.tex 31a47c5 eq:transfer-terminal-input l.19808–19816 from eq:interacting-Theta-bound
l.19335–19345), a REDUCTION, NOT the source statement. PREMISES, named first, with their owners:
`N1` (owner QED-GEOM), `N3`, `N4`, `N5` (owner QED-REF; of `N5`, the row P5), the right-hand
sides (compact form) of `stopKernelRows_oneCellLog_iff_compact`, `stopLegRows_iff_compact`,
`stopTreeLog_rows_iff_compact`, `stopLog_package_iff_compact`; a discharger of the frame's let form
composes through the conversion's `.1` at its own site. Then `hβ`, every admitted probe is smooth
with compact support. CONCLUSION: the premise `hroot` of
`exists_commonPair_referenceWick_le_of_referenceRemainder_probeBall`, token for token. Proof:
`forall_order_referenceRoot_le_leafData_of_stopPremises_compact` gives the premise `hΘ` of
`referenceRoot_chamberTunedPair_le_probeBall_of_forall_order_referenceRoot_le`, whose conclusion is
`hroot`. JOINT WITNESS: `referenceRoot_chamberTunedPair_le_probeBall_of_stopPremises_witness` for
`hρ`, `hρ1`, `hβ` together; `N1`, `N3`, `N4`, `N5` are owed, no witness here. No mass gap is
claimed. -/
theorem referenceRoot_chamberTunedPair_le_probeBall_of_stopPremises {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ < 1)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
    {P : Type*} (adm : P → Prop) (β : P → Fin 3 → Fin 3 → ProbeSpace → ℝ)
    (hβ : ∀ p, adm p → ∀ μ ν, ContDiff ℝ ∞ (β p μ ν) ∧ HasCompactSupport (β p μ ν))
    (N1 :
      ∀ᶠ CF₀ in (atTop : Filter ℝ), ∀ᶠ γF₀ in 𝓝[>] (0 : ℝ),
      ∀ (L : ℕ) [NeZero L] (hL : Odd L),
        61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 →
        ∀ {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)),
        IsReflectionEigenbasis bE →
        ∀ᶠ m in atTop, ∀ mbar : ℝ, 0 < mbar → mbar ≤ 1 → ∀ p : P, adm p →
        ∀ (z : ProbeSpace) (r : ℝ), (∀ μ ν y, β p μ ν y ≠ 0 → ‖y - z‖ ≤ r) → 0 ≤ r →
        ∀ B : ℝ, 0 < B → (∀ i μ ν y, |partialDeriv i (β p μ ν) y| ≤ B) →
          (∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (β p μ ν)) y| ≤ B) →
        ∃ eΘ : ℝ, 0 < eΘ ∧ ∀ e : ℝ, 0 < e → e ≤ eΘ →
        ∀ (vK : ℝ) (Tr ℓ : ℕ) [NeZero ℓ],
        vK = -Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)) →
        Tr + 1 = m + depthSizeExp L 2 vK 0 → L * ℓ = L ^ (Tr + (Int.log L mbar⁻¹).toNat) →
        ∃ NΘ : ℕ, ∀ N, NΘ ≤ N → ∀ w : ProbeLattice,
        (∀ y : ProbeSpace, ‖y - (z + latticePoint ((L : ℝ) ^ (-(N : ℤ))) w)‖ ≤ r + 2 →
          ∀ μ, ((ℓ * L ^ N : ℕ) : ℝ) * ((L : ℝ) ^ (-(N : ℤ)) / 2) / 8 ≤ y μ ∧
            y μ ≤ 7 * (((ℓ * L ^ N : ℕ) : ℝ) * ((L : ℝ) ^ (-(N : ℤ)) / 2)) / 8) →
        ∀ K k₀ : ℕ, K = N + (Int.log L mbar⁻¹).toNat → k₀ + 1 = stopLevel L m 2 Tr K vK →
        ∀ q : ℕ → ℝ, (∀ i, q i = Real.exp (-depthLogCharge L vK (K - i))) →
        ∀ αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ, (∀ i, αχ i = fun _ ↦ Real.pi / q i) →
        ∀ ĉ : (Fin 3 → ℕ) → LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m *
            chamberFlowSide L m Tr K (k₀ + 1))))) (Fin 3) → ℝ,
          (∀ c l, ĉ c l = e⁻¹ * (√((L ^ (k₀ + 1) : ℕ) : ℝ))⁻¹ *
            periodizedSource (fun _ ↦ L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K
              (k₀ + 1)))) ((L : ℝ) ^ (-(N : ℤ)))
              (referenceCellForm (ℓ * L ^ N) ((L : ℝ) ^ (-(N : ℤ)))
                (latticePoint ((L : ℝ) ^ (-(N : ℤ))) w) (β p) c)
              (LatticeLink.equivCubicalCell l)) →
        ∀ h Cβ : ℝ, h = ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) →
          Cβ = 2 * √h * (1 + h + 3 * h ^ 2) * B →
        let k : ℕ := k₀ + 1
        let F : Finset (Fin 3 → ℕ) := Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (2 * L)
        let tx : ℝ := q (k₀ + 1) ^ (3 * orderedEpsilon) / (1 + √h * Cβ)
        let txp : ℝ := q (k₀ + 1) ^ (3 * orderedEpsilon) / (√h * Cβ)
        let pt : ℝ := depthLogCharge L vK (K - (k₀ + 1)) ^ 19
        let Ωsf : Set ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) :=
            (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3)
            (L * (L ^ m * chamberFlowSide L m Tr K k)) pt
        let mt : ℝ := (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
            (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).1
        let εv : ℝ := (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
            (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).2
        let Ystop : (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3)
            → ℝ) → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k))))
            (Fin 3) → ℂ) → ℂ := fun A ζ ↦ chamberFlowStopDensity ρ L hL m Tr K vK orderedEpsilon
            (399 / 400) (7 * decay₀ + 7) bE mbar ((9 : ℕ) : ℝ) mt εv k₀ A ζ
        let P : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ) → LatticeLink
            (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ := fun θ A ↦ A +
            fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) ↦
            θ l.dir / (Real.exp (-depthLogCharge L vK (K - k)) *
            ((L * (L ^ m * chamberFlowSide L m Tr K k) : ℕ) : ℝ))
        let cθ : (Fin 3 → ℝ) → Fin 3 → ℝ := fun θ μ ↦ θ μ /
            (Real.exp (-depthLogCharge L vK (K - k)) * ((L * (L ^ m * chamberFlowSide L m Tr K k) :
            ℕ) : ℝ))
        let CFc : ℝ := 3 * responseScaleConst CF₀ γF₀
        let γF : ℝ := γF₀ / 2
        let M : ℝ := ((L ^ m : ℕ) : ℝ)
        let CH : ℝ := legDerivConst M CFc
        let CK : ℝ := 226 * responseScaleConst CFc γF ^ 2
        let C₁ : ℝ := 226 * CFc ^ 2
        let h_G : ℝ := 1 + √((1 - (L : ℝ)⁻¹)⁻¹ + ((L : ℝ)⁻¹ ^ 3)⁻¹)
        let ϑ₀ : ℝ := min ((L : ℝ)⁻¹ ^ 3 / (12 * Real.exp 1) / 2) (min (γF / 8) (1 / M))
        let M₁ : ℝ := 3 * q (k₀ + 1) ^ (1 / 4 - 9 * orderedEpsilon)
        let εc : ℝ := √h * Cβ
        let εc' : ℝ := √h * Cβ
        let eV : ℝ := q (k₀ + 1)
        let εV : ℝ := orderedEpsilon
        let bN := Pi.basisFun ℂ (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) ×
            (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)
        let π' : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) →
            (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin
            2) → (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) := fun _ j ↦
            (ofLex j).1.1
        let dY : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) →
            (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) →
            (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) → ℝ := fun _ y y' ↦
            (ZMod.torusSupDist y y' : ℝ)
        let dJ : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) →
            (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin
            2) → (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ
            Fin 2) → ℕ := fun x i j ↦ ZMod.torusSupDist (π' x i) (π' x j)
        let Q : ↥F → Finset (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) := fun c ↦
            unitBlockSupport (L ^ k) (L * (L ^ m * chamberFlowSide L m Tr K k)) (ĉ c)
        let Qz : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ↥F → Finset
            (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) := fun _ c ↦ Q c
        let Kc : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → (↥F → ℂ) →
            (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin
            2) → (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ
            Fin 2) → ℂ := fun x t j j' ↦ chamberStopKernelDiff ρ L k
            (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl ((L : ℝ) ^ k * depthMass L mbar K) (q k)
            (αχ k) (fun c : ↥F ↦ ĉ c) cθ x t j j'
        (∀ x ∈ Ωsf, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx) → ExteriorAlgebra.treeRootNorm bN h_G
            (ExteriorAlgebra.diamWeight ϑ₀ (dJ x)) (∑ j, ∑ j', Kc x t j j' •
            (ExteriorAlgebra.ι ℂ (bN j) * ExteriorAlgebra.ι ℂ (bN j'))) ≤ 4 * h_G ^ 2 * CK * eV ^
            (2 * εV)) ∧
        (∃ (A₁f : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ↥F → (↥F → ℂ) →
            (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin
            2) → (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ
            Fin 2) → ℂ)
            (A₂f : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
                (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ↥F → ↥F → (↥F → ℂ) →
                (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ
                Fin 2) → (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) ×
                (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℂ)
            (Jr₁ : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
                (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ↥F → (↥F → ℂ) → Finset
                (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ
                Fin 2))
            (Jr₂ : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
                (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ↥F → ↥F → (↥F → ℂ) →
                Finset (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) ×
                (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)),
            (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ᶠ w in 𝓝
                (t c'), ∀ j j', HasDerivAt (fun z ↦ Kc x
                (Function.update (Function.update t c' w) c z) j j')
                (A₁f x c (Function.update t c' w) j j') (t c)) ∧
            (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ j j',
                HasDerivAt (fun w ↦ A₁f x c (Function.update t c' w) j j') (A₂f x c c' t j j')
                (t c')) ∧
            (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ j j', A₁f x c t j j' ≠ 0
                → j ∈ Jr₁ x c t) ∧
            (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ j j', A₂f x c
                c' t j j' ≠ 0 → j ∈ Jr₂ x c c' t) ∧
            (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ y,
                (((Jr₁ x c t).filter fun j ↦ π' x j = y).card : ℝ) ≤ 4) ∧
            (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ y,
                (((Jr₂ x c c' t).filter fun j ↦ π' x j = y).card : ℝ) ≤ 4) ∧
            (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ j y', ∑ j' ∈ univ.filter
                (fun j' ↦ π' x j' = y'), ‖A₁f x c t j j'‖ ≤ C₁ * εc * ∑ z ∈ Qz x c, Real.exp
                (-(γF * dY x (π' x j) z)) * Real.exp (-(γF * dY x z y'))) ∧
            (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ j' y, ∑ j ∈ univ.filter
                (fun j ↦ π' x j = y), ‖A₁f x c t j j'‖ ≤ C₁ * εc * ∑ z ∈ Qz x c, Real.exp
                (-(γF * dY x y z)) * Real.exp (-(γF * dY x z (π' x j')))) ∧
            (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ j y', ∑ j' ∈
                univ.filter (fun j' ↦ π' x j' = y'), ‖A₂f x c c' t j j'‖ ≤ CH ^ 2 * εc * εc' * ∑ z
                ∈ Qz x c, ∑ z' ∈ Qz x c', (Real.exp (-(γF * dY x (π' x j) z)) * Real.exp
                (-(γF * dY x z z')) * Real.exp (-(γF * dY x z' y')) + Real.exp
                (-(γF * dY x (π' x j) z')) * Real.exp (-(γF * dY x z' z)) * Real.exp
                (-(γF * dY x z y'))))) ∧
        ∃ g : ↥F → ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ℂ → ℂ,
            (∀ x ∈ Ωsf, ∀ c, ContinuousOn (g c x) (Metric.ball 0 txp)) ∧
            (∀ x ∈ Ωsf, ∀ c, Set.EqOn (Complex.exp ∘ g c x)
                (fun s ↦ Ystop (P x.1 x.2) (fun l ↦ ∑ u : ↥F, (Pi.single c s : ↥F → ℂ) u *
                (ĉ u l : ℂ)) / Ystop (P x.1 x.2) (fun l ↦ ∑ u : ↥F, (0 : ↥F → ℂ) u * (ĉ u l : ℂ)))
                (Metric.ball 0 txp)) ∧
            (∀ x ∈ Ωsf, ∀ c, g c x 0 = 0) ∧
            (∀ x ∈ Ωsf, ∀ c, ∀ s ∈ Metric.ball (0 : ℂ) txp, ‖g c x s -
                (chamberStopFreeLog ρ L m Tr K k (depthMass L mbar K) q αχ (ĉ 0)) s‖ ≤ M₁))
    (N3 :
      ∀ᶠ CF₀ in (atTop : Filter ℝ), ∀ᶠ γF₀ in 𝓝[>] (0 : ℝ),
      ∀ (L : ℕ) [NeZero L], Odd L →
        61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 →
        ∀ {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)),
        IsReflectionEigenbasis bE →
        ∀ᶠ m in atTop, ∀ mbar : ℝ, 0 < mbar → mbar ≤ 1 → ∀ p : P, adm p →
        ∀ (z : ProbeSpace) (r : ℝ), (∀ μ ν y, β p μ ν y ≠ 0 → ‖y - z‖ ≤ r) → 0 ≤ r →
        ∀ B : ℝ, 0 < B → (∀ i μ ν y, |partialDeriv i (β p μ ν) y| ≤ B) →
          (∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (β p μ ν)) y| ≤ B) →
        ∃ eΘ : ℝ, 0 < eΘ ∧ ∀ e : ℝ, 0 < e → e ≤ eΘ →
        ∀ (vK : ℝ) (Tr ℓ : ℕ) [NeZero ℓ],
        vK = -Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)) →
        Tr + 1 = m + depthSizeExp L 2 vK 0 → L * ℓ = L ^ (Tr + (Int.log L mbar⁻¹).toNat) →
        ∃ NΘ : ℕ, ∀ N, NΘ ≤ N → ∀ w : ProbeLattice,
        (∀ y : ProbeSpace, ‖y - (z + latticePoint ((L : ℝ) ^ (-(N : ℤ))) w)‖ ≤ r + 2 →
          ∀ μ, ((ℓ * L ^ N : ℕ) : ℝ) * ((L : ℝ) ^ (-(N : ℤ)) / 2) / 8 ≤ y μ ∧
            y μ ≤ 7 * (((ℓ * L ^ N : ℕ) : ℝ) * ((L : ℝ) ^ (-(N : ℤ)) / 2)) / 8) →
        ∀ K k₀ : ℕ, K = N + (Int.log L mbar⁻¹).toNat → k₀ + 1 = stopLevel L m 2 Tr K vK →
        ∀ q : ℕ → ℝ, (∀ i, q i = Real.exp (-depthLogCharge L vK (K - i))) →
        ∀ αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ, (∀ i, αχ i = fun _ ↦ Real.pi / q i) →
        ∀ ĉ : (Fin 3 → ℕ) → LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m *
            chamberFlowSide L m Tr K (k₀ + 1))))) (Fin 3) → ℝ,
          (∀ c l, ĉ c l = e⁻¹ * (√((L ^ (k₀ + 1) : ℕ) : ℝ))⁻¹ *
            periodizedSource (fun _ ↦ L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K
              (k₀ + 1)))) ((L : ℝ) ^ (-(N : ℤ)))
              (referenceCellForm (ℓ * L ^ N) ((L : ℝ) ^ (-(N : ℤ)))
                (latticePoint ((L : ℝ) ^ (-(N : ℤ))) w) (β p) c)
              (LatticeLink.equivCubicalCell l)) →
        ∀ h Cβ : ℝ, h = ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) →
          Cβ = 2 * √h * (1 + h + 3 * h ^ 2) * B →
        let k : ℕ := k₀ + 1
        let F : Finset (Fin 3 → ℕ) := Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (2 * L)
        let tx : ℝ := q (k₀ + 1) ^ (3 * orderedEpsilon) / (1 + √h * Cβ)
        let pt : ℝ := depthLogCharge L vK (K - (k₀ + 1)) ^ 19
        let Ωsf : Set ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) :=
            (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3)
            (L * (L ^ m * chamberFlowSide L m Tr K k)) pt
        let cθ : (Fin 3 → ℝ) → Fin 3 → ℝ := fun θ μ ↦ θ μ /
            (Real.exp (-depthLogCharge L vK (K - k)) * ((L * (L ^ m * chamberFlowSide L m Tr K k) :
            ℕ) : ℝ))
        let CFc : ℝ := 3 * responseScaleConst CF₀ γF₀
        let γF : ℝ := γF₀ / 2
        let M : ℝ := ((L ^ m : ℕ) : ℝ)
        let hLc : ℝ := 6 * responseScaleConst CFc γF
        let CH : ℝ := legDerivConst M CFc
        let ϑ₀ : ℝ := min ((L : ℝ)⁻¹ ^ 3 / (12 * Real.exp 1) / 2) (min (γF / 8) (1 / M))
        let εc : ℝ := √h * Cβ
        let εc' : ℝ := √h * Cβ
        let bM := Pi.basisFun ℂ (ActivityLeg (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k)))
            (L ^ k * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2)
        let bN := Pi.basisFun ℂ (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) ×
            (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)
        let 𝒳 : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → Finset
            (Finset (Fin 3 → ZMod (L * chamberFlowSide L m Tr K k))) := fun _ ↦ connectedPolymers
            (L * chamberFlowSide L m Tr K k)
        let π' : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) →
            (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin
            2) → (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) := fun _ j ↦
            (ofLex j).1.1
        let dY : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) →
            (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) →
            (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) → ℝ := fun _ y y' ↦
            (ZMod.torusSupDist y y' : ℝ)
        let Q : ↥F → Finset (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) := fun c ↦
            unitBlockSupport (L ^ k) (L * (L ^ m * chamberFlowSide L m Tr K k)) (ĉ c)
        let Qz : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ↥F → Finset
            (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) := fun _ c ↦ Q c
        let Pz : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ↥F → Finset
            (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) := fun x c ↦
            torusSupNeighbourhood (Qz x c) (L ^ m + 1)
        let Xp : (Finset (Fin 3 → ZMod (L * chamberFlowSide L m Tr K k))) → Finset
            (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) := fun X ↦
            polymerUnitNeighbourhood (L ^ m) (L * chamberFlowSide L m Tr K k) X
        let eX : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) →
            (Finset (Fin 3 → ZMod (L * chamberFlowSide L m Tr K k))) →
            (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin
            2) → ℕ := fun x X j ↦ ZMod.setTorusSupDist {π' x j} (Xp X)
        let pos : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) →
            (ActivityLeg (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k))) (L ^ k * L ^ m)
            (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) → Fin 2 → (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) := fun _ i o ↦ chamberLegPosition L k
            (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl (L ^ k * L ^ m) (ofLex i).1 o
        let Hf : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → (↥F → ℂ) →
            ((ActivityLeg (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k))) (L ^ k * L ^ m)
            (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) → ℂ) →ₗ[ℂ] ((((Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℂ) :=
            fun x t ↦ chamberStopLegMap ρ L k (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl
            ((L : ℝ) ^ k * depthMass L mbar K) (q k) (399 / 400) (αχ k) (L ^ k * L ^ m)
            (fun c : ↥F ↦ ĉ c) cθ x t
        let supp : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) (Fin 3) → ℝ) → Finset
            (Fin 3 → ZMod (L * chamberFlowSide L m Tr K (k₀ + 1))) → Finset
            (ActivityLeg (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))))
            (L ^ (k₀ + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) := fun _ X ↦ univ.filter fun g ↦ g ∈
            activityLegs ((Int.castAddHom (ZMod (L ^ (k₀ + 1) *
            (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))))).compLeft (Fin 3))
            (L ^ (k₀ + 1) * L ^ m) (L * chamberFlowSide L m Tr K (k₀ + 1)) X
        (∀ x ∈ Ωsf, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∑ j, ‖bN.repr
            (Hf x t (bM i)) j‖ * Real.exp (ϑ₀ * eX x X j) ≤ hLc) ∧
            (∀ x ∈ Ωsf, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀ j,
                ‖bN.repr (Hf x t (bM i)) j‖ * Real.exp (ϑ₀ * eX x X j) ≤ Real.exp
                (-(γF / 4 * eX x X j)) * hLc) ∧
        ∀ (gF : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ↥F → (↥F → ℂ) →
            ((ActivityLeg (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k))) (L ^ k * L ^ m)
            (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) → ℂ) →ₗ[ℂ] ((((Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℂ))
            (GF : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
                (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ↥F → ↥F → (↥F → ℂ) →
                ((ActivityLeg (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k))) (L ^ k * L ^ m)
                (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) → ℂ) →ₗ[ℂ] ((((Fin 3 → ZMod
                (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℂ)),
            (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ᶠ w in 𝓝
                (t c'), ∀ i j, HasDerivAt (fun z ↦ bN.repr
                (Hf x (Function.update (Function.update t c' w) c z) (bM i)) j)
                (bN.repr (gF x c (Function.update t c' w) (bM i)) j) (t c)) →
            (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ i j, HasDerivAt
                (fun w ↦ bN.repr (Hf x (Function.update t c w) (bM i)) j)
                (bN.repr (gF x c t (bM i)) j) (t c)) →
            (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ i j,
                HasDerivAt (fun w ↦ bN.repr (gF x c (Function.update t c' w) (bM i)) j)
                (bN.repr (GF x c c' t (bM i)) j) (t c')) →
            (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X,
                ∀ y', ∑ j ∈ univ.filter (fun j ↦ π' x j = y'), ‖bN.repr (gF x c t (bM i)) j‖ ≤ CH *
                εc * ∑ k, ∑ z ∈ Pz x c, Real.exp (-(γF * dY x (pos x i k) z)) * Real.exp
                (-(γF * dY x z y'))) ∧
            (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X,
                ∀ y', ∑ j ∈ univ.filter (fun j ↦ π' x j = y'), ‖bN.repr (gF x c t (bM i)) j‖ ≤ CH *
                εc' * ∑ k, ∑ z ∈ Pz x c, Real.exp (-(γF * dY x (pos x i k) z)) * Real.exp
                (-(γF * dY x z y'))) ∧
            (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x, ∀ i
                ∈ supp x X, ∀ y', ∑ j ∈ univ.filter (fun j ↦ π' x j = y'), ‖bN.repr
                (GF x c c' t (bM i)) j‖ ≤ CH ^ 2 * εc * εc' * ∑ k, ∑ z ∈ Pz x c, ∑ z' ∈ Pz x c',
                (Real.exp (-(γF * dY x (pos x i k) z)) * Real.exp (-(γF * dY x z z')) * Real.exp
                (-(γF * dY x z' y')) + Real.exp (-(γF * dY x (pos x i k) z')) * Real.exp
                (-(γF * dY x z' z)) * Real.exp (-(γF * dY x z y')))))
    (N4 :
      ∀ᶠ γF₀ in 𝓝[>] (0 : ℝ),
      ∀ (L : ℕ) [NeZero L] (hL : Odd L),
        61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 →
        ∀ {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)),
        IsReflectionEigenbasis bE →
        ∀ᶠ m in atTop, ∀ mbar : ℝ, 0 < mbar → mbar ≤ 1 → ∀ p : P, adm p →
        ∀ (z : ProbeSpace) (r : ℝ), (∀ μ ν y, β p μ ν y ≠ 0 → ‖y - z‖ ≤ r) → 0 ≤ r →
        ∀ B : ℝ, 0 < B → (∀ i μ ν y, |partialDeriv i (β p μ ν) y| ≤ B) →
          (∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (β p μ ν)) y| ≤ B) →
        ∃ eΘ : ℝ, 0 < eΘ ∧ ∀ e : ℝ, 0 < e → e ≤ eΘ →
        ∀ (vK : ℝ) (Tr ℓ : ℕ) [NeZero ℓ],
        vK = -Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)) →
        Tr + 1 = m + depthSizeExp L 2 vK 0 → L * ℓ = L ^ (Tr + (Int.log L mbar⁻¹).toNat) →
        ∃ NΘ : ℕ, ∀ N, NΘ ≤ N → ∀ w : ProbeLattice,
        (∀ y : ProbeSpace, ‖y - (z + latticePoint ((L : ℝ) ^ (-(N : ℤ))) w)‖ ≤ r + 2 →
          ∀ μ, ((ℓ * L ^ N : ℕ) : ℝ) * ((L : ℝ) ^ (-(N : ℤ)) / 2) / 8 ≤ y μ ∧
            y μ ≤ 7 * (((ℓ * L ^ N : ℕ) : ℝ) * ((L : ℝ) ^ (-(N : ℤ)) / 2)) / 8) →
        ∀ K k₀ : ℕ, K = N + (Int.log L mbar⁻¹).toNat → k₀ + 1 = stopLevel L m 2 Tr K vK →
        ∀ q : ℕ → ℝ, (∀ i, q i = Real.exp (-depthLogCharge L vK (K - i))) →
        ∀ αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ, (∀ i, αχ i = fun _ ↦ Real.pi / q i) →
        ∀ ĉ : (Fin 3 → ℕ) → LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m *
            chamberFlowSide L m Tr K (k₀ + 1))))) (Fin 3) → ℝ,
          (∀ c l, ĉ c l = e⁻¹ * (√((L ^ (k₀ + 1) : ℕ) : ℝ))⁻¹ *
            periodizedSource (fun _ ↦ L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K
              (k₀ + 1)))) ((L : ℝ) ^ (-(N : ℤ)))
              (referenceCellForm (ℓ * L ^ N) ((L : ℝ) ^ (-(N : ℤ)))
                (latticePoint ((L : ℝ) ^ (-(N : ℤ))) w) (β p) c)
              (LatticeLink.equivCubicalCell l)) →
        ∀ h Cβ : ℝ, h = ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) →
          Cβ = 2 * √h * (1 + h + 3 * h ^ 2) * B →
        let k : ℕ := k₀ + 1
        let F : Finset (Fin 3 → ℕ) := Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (2 * L)
        let tx : ℝ := q (k₀ + 1) ^ (3 * orderedEpsilon) / (1 + √h * Cβ)
        let pt : ℝ := depthLogCharge L vK (K - (k₀ + 1)) ^ 19
        let Ωsf : Set ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) :=
            (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3)
            (L * (L ^ m * chamberFlowSide L m Tr K k)) pt
        let cθ : (Fin 3 → ℝ) → Fin 3 → ℝ := fun θ μ ↦ θ μ /
            (Real.exp (-depthLogCharge L vK (K - k)) * ((L * (L ^ m * chamberFlowSide L m Tr K k) :
            ℕ) : ℝ))
        let γF : ℝ := γF₀ / 2
        let M : ℝ := ((L ^ m : ℕ) : ℝ)
        let rs : ℝ := ((L * chamberFlowSide L m Tr K k : ℕ) : ℝ)
        let dsep : ℝ := M * rs / (8 * L) - 1
        let h_G : ℝ := 1 + √((1 - (L : ℝ)⁻¹)⁻¹ + ((L : ℝ)⁻¹ ^ 3)⁻¹)
        let ϑ₀ : ℝ := min ((L : ℝ)⁻¹ ^ 3 / (12 * Real.exp 1) / 2) (min (γF / 8) (1 / M))
        let αG : ℝ := 2 * (1 - (L : ℝ)⁻¹)⁻¹ + 4 * Real.exp 1 * ((L : ℝ)⁻¹ ^ 3)⁻¹ *
            (24 / ((L : ℝ)⁻¹ ^ 3 / (12 * Real.exp 1))) ^ 3
        let bN := Pi.basisFun ℂ (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) ×
            (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)
        let 𝒳 : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → Finset
            (Finset (Fin 3 → ZMod (L * chamberFlowSide L m Tr K k))) := fun _ ↦ connectedPolymers
            (L * chamberFlowSide L m Tr K k)
        let π' : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) →
            (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin
            2) → (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) := fun _ j ↦
            (ofLex j).1.1
        let Q : ↥F → Finset (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) := fun c ↦
            unitBlockSupport (L ^ k) (L * (L ^ m * chamberFlowSide L m Tr K k)) (ĉ c)
        let Qz : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ↥F → Finset
            (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) := fun _ c ↦ Q c
        let dPs : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ↥F →
            (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) → ℕ := fun x c y ↦
            ZMod.setTorusSupDist {y} (Qz x c)
        let dP : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ↥F →
            (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin
            2) → ℕ := fun x c j ↦ dPs x c (π' x j)
        let d : ↥F → ↥F → ℝ := fun c c' ↦ markSeparation Q dsep c c'
        let Hf : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → (↥F → ℂ) →
            ((ActivityLeg (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k))) (L ^ k * L ^ m)
            (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) → ℂ) →ₗ[ℂ] ((((Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℂ) :=
            fun x t ↦ chamberStopLegMap ρ L k (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl
            ((L : ℝ) ^ k * depthMass L mbar K) (q k) (399 / 400) (αχ k) (L ^ k * L ^ m)
            (fun c : ↥F ↦ ĉ c) cθ x t
        let Kc : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → (↥F → ℂ) →
            (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin
            2) → (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ
            Fin 2) → ℂ := fun x t j j' ↦ chamberStopKernelDiff ρ L k
            (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl ((L : ℝ) ^ k * depthMass L mbar K) (q k)
            (αχ k) (fun c : ↥F ↦ ĉ c) cθ x t j j'
        let μs : ℕ → ℝ := fun i ↦ (chamberFlowPairProducedOf ρ L m Tr K vK orderedEpsilon
            (399 / 400) (7 * decay₀ + 7) mbar ((9 : ℕ) : ℝ)
            (chamberFlowProjectedFamily L hL m Tr K bE)
            (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7) ρ
            bE mbar ((9 : ℕ) : ℝ) 2).1 i).1
        let mtc : ℂ := ((μs (k₀ + 1) : ℝ) : ℂ)
        let E : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) (Fin 3) → ℝ) → Finset
            (Fin 3 → ZMod (L * chamberFlowSide L m Tr K (k₀ + 1))) → (↥F → ℂ) → ExteriorAlgebra ℂ
            (ActivityLeg (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))))
            (L ^ (k₀ + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ) := fun x X u ↦ localInteraction
            (fun y : ChamberSite (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K
            (k₀ + 1)))) ↦ cubeIndex (L ^ (k₀ + 1) * L ^ m) (L * chamberFlowSide L m Tr K (k₀ + 1))
            y.1) (fun b : ChamberSite (L ^ (k₀ + 1) * (L *
            (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) × (Fin 2 ⊕ Fin 2) ↦
            (toLex (Sum.inl b, 0) : ActivityLeg (L ^ (k₀ + 1) *
            (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) (L ^ (k₀ + 1) * L ^ m)
            (Fin 2 ⊕ Fin 2) ×ₗ Fin 2)) (fun b : ChamberSite (L ^ (k₀ + 1) *
            (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) × (Fin 2 ⊕ Fin 2) ↦
            (toLex (Sum.inl b, 1) : ActivityLeg (L ^ (k₀ + 1) *
            (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) (L ^ (k₀ + 1) * L ^ m)
            (Fin 2 ⊕ Fin 2) ×ₗ Fin 2)) (((L ^ (k₀ + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48) mtc
            (fun X ↦ extendFamily _ (chamberFlowPairActivityOf ρ L m Tr K vK orderedEpsilon
            (399 / 400) (7 * decay₀ + 7) mbar ((9 : ℕ) : ℝ)
            (chamberFlowProjectedFamily L hL m Tr K bE) μs (k₀ + 1)).1.1 X
            (chamberPhotonField L (k₀ + 1) (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))) rfl
            (x.2 + fun l : LatticeLink (Fin 3 → ZMod (L *
            (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) (Fin 3) ↦ x.1 l.dir /
            (Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) *
            ((L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)) : ℕ) : ℝ))), fun l ↦ ∑ u' : ↥F, u u'
            * (ĉ u' l : ℂ))) X
        let W : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → (↥F → ℂ) → ℂ := fun x t ↦
            chamberStopTreeLog ρ L k (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl
            ((L : ℝ) ^ k * depthMass L mbar K) (q k) (399 / 400) (αχ k) (L ^ k * L ^ m)
            (fun c : ↥F ↦ ĉ c) cθ x (𝒳 x) (E x) t
        (∀ x ∈ Ωsf, AnalyticOnNhd ℂ (W x) (Set.univ.pi fun _ : ↥F ↦ Metric.ball (0 : ℂ) tx)) ∧
        ∀ (DVf : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ↥F → (↥F → ℂ) →
            ExteriorAlgebra ℂ ((((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) ×
            (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℂ))
            (DDVf : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
                (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ↥F → ↥F → (↥F → ℂ) →
                ExteriorAlgebra ℂ ((((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) ×
                (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℂ)),
            (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ᶠ w in 𝓝
                (t c'), ∀ S, HasDerivAt (fun z ↦ bN.ExteriorAlgebra.repr
                (-(∑ j, ∑ j', Kc x (Function.update (Function.update t c' w) c z) j j' •
                (ExteriorAlgebra.ι ℂ (bN j) * ExteriorAlgebra.ι ℂ (bN j'))) + ∑ X ∈ 𝒳 x,
                ExteriorAlgebra.map (Hf x (Function.update (Function.update t c' w) c z))
                (E x X (Function.update (Function.update t c' w) c z)) - algebraMap ℂ
                (ExteriorAlgebra ℂ ((((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) ×
                (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℂ)) (∑ X ∈ 𝒳 x, ExteriorAlgebra.algebraMapInv
                (E x X (Function.update (Function.update t c' w) c z)))) S)
                (bN.ExteriorAlgebra.repr (DVf x c (Function.update t c' w)) S) (t c)) →
            (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ S, HasDerivAt
                (fun w ↦ bN.ExteriorAlgebra.repr (DVf x c (Function.update t c' w)) S)
                (bN.ExteriorAlgebra.repr (DDVf x c c' t) S) (t c')) →
            (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ‖iteratedFDeriv
                ℂ 2 (W x - (fun u ↦ ∑ X ∈ 𝒳 x, ExteriorAlgebra.algebraMapInv (E x X u))) t
                ![Pi.single c 1, Pi.single c' 1]‖ ≤ 2 * ExteriorAlgebra.treeSumNorm bN h_G
                (fun _ ↦ 1) (DDVf x c c' t) + 2 * αG * ExteriorAlgebra.treeSumNorm bN h_G
                (ExteriorAlgebra.setDistWeight ϑ₀ (dP x c)) (DVf x c t) *
                ExteriorAlgebra.treeRootNorm bN h_G (ExteriorAlgebra.setDistWeight ϑ₀ (dP x c'))
                (DVf x c' t) * Real.exp (-ϑ₀ * d c c')))
    (N5 :
      ∀ᶠ _CF₀ in (atTop : Filter ℝ), ∀ᶠ _γF₀ in 𝓝[>] (0 : ℝ),
      ∀ (L : ℕ) [NeZero L] (hL : Odd L),
        61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 →
        ∀ {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)),
        IsReflectionEigenbasis bE →
        ∀ᶠ m in atTop, ∀ mbar : ℝ, 0 < mbar → mbar ≤ 1 → ∀ p : P, adm p →
        ∀ (z : ProbeSpace) (r : ℝ), (∀ μ ν y, β p μ ν y ≠ 0 → ‖y - z‖ ≤ r) → 0 ≤ r →
        ∀ B : ℝ, 0 < B → (∀ i μ ν y, |partialDeriv i (β p μ ν) y| ≤ B) →
          (∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (β p μ ν)) y| ≤ B) →
        ∃ eΘ : ℝ, 0 < eΘ ∧ ∀ e : ℝ, 0 < e → e ≤ eΘ →
        ∀ (vK : ℝ) (Tr ℓ : ℕ) [NeZero ℓ],
        vK = -Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)) →
        Tr + 1 = m + depthSizeExp L 2 vK 0 → L * ℓ = L ^ (Tr + (Int.log L mbar⁻¹).toNat) →
        ∃ NΘ : ℕ, ∀ N, NΘ ≤ N → ∀ w : ProbeLattice,
        (∀ y : ProbeSpace, ‖y - (z + latticePoint ((L : ℝ) ^ (-(N : ℤ))) w)‖ ≤ r + 2 →
          ∀ μ, ((ℓ * L ^ N : ℕ) : ℝ) * ((L : ℝ) ^ (-(N : ℤ)) / 2) / 8 ≤ y μ ∧
            y μ ≤ 7 * (((ℓ * L ^ N : ℕ) : ℝ) * ((L : ℝ) ^ (-(N : ℤ)) / 2)) / 8) →
        ∀ K k₀ : ℕ, K = N + (Int.log L mbar⁻¹).toNat → k₀ + 1 = stopLevel L m 2 Tr K vK →
        ∀ q : ℕ → ℝ, (∀ i, q i = Real.exp (-depthLogCharge L vK (K - i))) →
        ∀ αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ, (∀ i, αχ i = fun _ ↦ Real.pi / q i) →
        ∀ ĉ : (Fin 3 → ℕ) → LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m *
            chamberFlowSide L m Tr K (k₀ + 1))))) (Fin 3) → ℝ,
          (∀ c l, ĉ c l = e⁻¹ * (√((L ^ (k₀ + 1) : ℕ) : ℝ))⁻¹ *
            periodizedSource (fun _ ↦ L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K
              (k₀ + 1)))) ((L : ℝ) ^ (-(N : ℤ)))
              (referenceCellForm (ℓ * L ^ N) ((L : ℝ) ^ (-(N : ℤ)))
                (latticePoint ((L : ℝ) ^ (-(N : ℤ))) w) (β p) c)
              (LatticeLink.equivCubicalCell l)) →
        ∀ h Cβ : ℝ, h = ((L ^ (Int.log L mbar⁻¹).toNat : ℕ) : ℝ) →
          Cβ = 2 * √h * (1 + h + 3 * h ^ 2) * B →
        let k : ℕ := k₀ + 1
        let F : Finset (Fin 3 → ℕ) := Fintype.piFinset fun _ : Fin 3 ↦ Finset.range (2 * L)
        let tx : ℝ := q (k₀ + 1) ^ (3 * orderedEpsilon) / (1 + √h * Cβ)
        let rt : ℝ := tx / 4
        let pt : ℝ := depthLogCharge L vK (K - (k₀ + 1)) ^ 19
        let Ωsf : Set ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) :=
            (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3)
            (L * (L ^ m * chamberFlowSide L m Tr K k)) pt
        let mt : ℝ := (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
            (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).1
        let εv : ℝ := (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400)
            (7 * decay₀ + 7) ρ bE mbar ((9 : ℕ) : ℝ) 2).2
        let Ystop : (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3)
            → ℝ) → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k))))
            (Fin 3) → ℂ) → ℂ := fun A ζ ↦ chamberFlowStopDensity ρ L hL m Tr K vK orderedEpsilon
            (399 / 400) (7 * decay₀ + 7) bE mbar ((9 : ℕ) : ℝ) mt εv k₀ A ζ
        let P : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ) → LatticeLink
            (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ := fun θ A ↦ A +
            fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) ↦
            θ l.dir / (Real.exp (-depthLogCharge L vK (K - k)) *
            ((L * (L ^ m * chamberFlowSide L m Tr K k) : ℕ) : ℝ))
        let cθ : (Fin 3 → ℝ) → Fin 3 → ℝ := fun θ μ ↦ θ μ /
            (Real.exp (-depthLogCharge L vK (K - k)) * ((L * (L ^ m * chamberFlowSide L m Tr K k) :
            ℕ) : ℝ))
        let μs : ℕ → ℝ := fun i ↦ (chamberFlowPairProducedOf ρ L m Tr K vK orderedEpsilon
            (399 / 400) (7 * decay₀ + 7) mbar ((9 : ℕ) : ℝ)
            (chamberFlowProjectedFamily L hL m Tr K bE)
            (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7) ρ
            bE mbar ((9 : ℕ) : ℝ) 2).1 i).1
        let mtc : ℂ := ((μs (k₀ + 1) : ℝ) : ℂ)
        let E : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) (Fin 3) → ℝ) → Finset
            (Fin 3 → ZMod (L * chamberFlowSide L m Tr K (k₀ + 1))) → (↥F → ℂ) → ExteriorAlgebra ℂ
            (ActivityLeg (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))))
            (L ^ (k₀ + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ) := fun x X u ↦ localInteraction
            (fun y : ChamberSite (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m Tr K
            (k₀ + 1)))) ↦ cubeIndex (L ^ (k₀ + 1) * L ^ m) (L * chamberFlowSide L m Tr K (k₀ + 1))
            y.1) (fun b : ChamberSite (L ^ (k₀ + 1) * (L *
            (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) × (Fin 2 ⊕ Fin 2) ↦
            (toLex (Sum.inl b, 0) : ActivityLeg (L ^ (k₀ + 1) *
            (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) (L ^ (k₀ + 1) * L ^ m)
            (Fin 2 ⊕ Fin 2) ×ₗ Fin 2)) (fun b : ChamberSite (L ^ (k₀ + 1) *
            (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) × (Fin 2 ⊕ Fin 2) ↦
            (toLex (Sum.inl b, 1) : ActivityLeg (L ^ (k₀ + 1) *
            (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) (L ^ (k₀ + 1) * L ^ m)
            (Fin 2 ⊕ Fin 2) ×ₗ Fin 2)) (((L ^ (k₀ + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48) mtc
            (fun X ↦ extendFamily _ (chamberFlowPairActivityOf ρ L m Tr K vK orderedEpsilon
            (399 / 400) (7 * decay₀ + 7) mbar ((9 : ℕ) : ℝ)
            (chamberFlowProjectedFamily L hL m Tr K bE) μs (k₀ + 1)).1.1 X
            (chamberPhotonField L (k₀ + 1) (L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1))) rfl
            (x.2 + fun l : LatticeLink (Fin 3 → ZMod (L *
            (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)))) (Fin 3) ↦ x.1 l.dir /
            (Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) *
            ((L * (L ^ m * chamberFlowSide L m Tr K (k₀ + 1)) : ℕ) : ℝ))), fun l ↦ ∑ u' : ↥F, u u'
            * (ĉ u' l : ℂ))) X
        let W : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → (↥F → ℂ) → ℂ := fun x t ↦
            chamberStopTreeLog ρ L k (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl
            ((L : ℝ) ^ k * depthMass L mbar K) (q k) (399 / 400) (αχ k) (L ^ k * L ^ m)
            (fun c : ↥F ↦ ĉ c) cθ x (connectedPolymers (L * chamberFlowSide L m Tr K k)) (E x) t
        let D : (↥F → ℂ) → ℂ := fun t ↦ ∑ X ∈ connectedPolymers (L * chamberFlowSide L m Tr K k),
            chamberFlowAccumulatedDeterminant ρ L m Tr K (depthMass L mbar K) q αχ k X
            (fun l ↦ ∑ c : ↥F, t c * (ĉ c l : ℂ))
        ∃ G : (↥F → ℂ) → ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod
            (L * (L ^ m * chamberFlowSide L m Tr K k))) (Fin 3) → ℝ)) → ℂ,
            (∀ t : ↥F → ℂ, (∀ i, ‖t i‖ < tx) → ∀ θ ∈ Set.univ.pi
                (fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi), ∀ A ∈ terminalSmall (Fin 3)
                (L * (L ^ m * chamberFlowSide L m Tr K k)) pt, Ystop (P θ A)
                (fun l ↦ ∑ u : ↥F, t u * (ĉ u l : ℂ)) = Ystop (P θ A)
                (fun l ↦ ∑ u : ↥F, (0 : ↥F → ℂ) u * (ĉ u l : ℂ)) * Complex.exp (G t (θ, A))) ∧
            (∀ x ∈ Ωsf, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → G t x = D t + W x t - W x 0) ∧
            (∀ t, Measurable fun x ↦ G t x) ∧
            ∃ Bt : ℝ,
            (∀ x ∈ Ωsf, ∀ t : ↥F → ℂ, (∀ c, ‖t c‖ = rt) → ‖Complex.exp (G t x)‖ ≤ Bt)) :
    ∀ (L : ℕ) [NeZero L], Odd L →
      61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 →
      ∀ {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)),
      IsReflectionEigenbasis bE →
      ∀ᶠ m in atTop, ∀ mbar : ℝ, 0 < mbar → mbar ≤ 1 → ∀ p : P, adm p →
      ∀ (z : ProbeSpace) (r : ℝ), (∀ μ ν y, β p μ ν y ≠ 0 → ‖y - z‖ ≤ r) → 0 ≤ r →
      ∃ Cref eθ : ℝ, 0 < eθ ∧ ∀ e : ℝ, 0 < e → e ≤ eθ →
      ∀ (vK : ℝ) (Tr ℓ : ℕ) [NeZero ℓ],
      vK = -Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)) →
      Tr + 1 = m + depthSizeExp L 2 vK 0 → L * ℓ = L ^ (Tr + (Int.log L mbar⁻¹).toNat) →
      ∃ Nθ : ℕ, ∀ N, Nθ ≤ N → ∀ x : ProbeLattice,
      (∀ y : ProbeSpace, ‖y - (z + latticePoint ((L : ℝ) ^ (-(N : ℤ))) x)‖ ≤ r + 2 →
        ∀ μ, ((ℓ * L ^ N : ℕ) : ℝ) * ((L : ℝ) ^ (-(N : ℤ)) / 2) / 8 ≤ y μ ∧
          y μ ≤ 7 * (((ℓ * L ^ N : ℕ) : ℝ) * ((L : ℝ) ^ (-(N : ℤ)) / 2)) / 8) →
      referenceRoot (L * (ℓ * L ^ N)) (ℓ * L ^ N) L ![6, 6 * √2, 6 * √2, 6] ρ
          (mbar * (L : ℝ) ^ (-(N : ℤ)) + (chamberTunedPair ρ L m 2 orderedEpsilon (399 / 400)
            (7 * decay₀ + 7) bE mbar ((9 : ℕ) : ℝ) N e).1)
          (e * √((L : ℝ) ^ (-(N : ℤ)))) ((L : ℝ) ^ (-(N : ℤ))) e
          (referenceFreeCoeff (L * (ℓ * L ^ N)) (ℓ * L ^ N) ![6, 6 * √2, 6 * √2, 6] ρ mbar
            ((L : ℝ) ^ (-(N : ℤ))) (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) 4)
          (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) 4 ≤
        Cref * e ^ (1 / 2 * (1 / 4 - 9 * orderedEpsilon) - 12 * orderedEpsilon) ∧
      (1 + |referenceFreeCoeff (L * (ℓ * L ^ N)) (ℓ * L ^ N) ![6, 6 * √2, 6 * √2, 6] ρ mbar
          ((L : ℝ) ^ (-(N : ℤ))) (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) 2|) *
        referenceRoot (L * (ℓ * L ^ N)) (ℓ * L ^ N) L ![6, 6 * √2, 6 * √2, 6] ρ
          (mbar * (L : ℝ) ^ (-(N : ℤ)) + (chamberTunedPair ρ L m 2 orderedEpsilon (399 / 400)
            (7 * decay₀ + 7) bE mbar ((9 : ℕ) : ℝ) N e).1)
          (e * √((L : ℝ) ^ (-(N : ℤ)))) ((L : ℝ) ^ (-(N : ℤ))) e
          (referenceFreeCoeff (L * (ℓ * L ^ N)) (ℓ * L ^ N) ![6, 6 * √2, 6 * √2, 6] ρ mbar
            ((L : ℝ) ^ (-(N : ℤ))) (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) 2)
          (latticePoint ((L : ℝ) ^ (-(N : ℤ))) x) (β p) 2 ≤
        Cref * e ^ (1 / 2 * (1 / 4 - 9 * orderedEpsilon) - 12 * orderedEpsilon) :=
  referenceRoot_chamberTunedPair_le_probeBall_of_forall_order_referenceRoot_le hρ hρ1.le adm β hβ
    (forall_order_referenceRoot_le_leafData_of_stopPremises_compact hρ hρ1 adm β hβ N1 N3 N4 N5)

/-- **The premises of the join other than its four named premises hold together at a leaf probe**
(a witness for `referenceRoot_chamberTunedPair_le_probeBall_of_stopPremises` and
`forall_order_referenceRoot_le_leafData_of_stopPremises_compact`): at `ρ = 1/2`, the probe
class `Unit` with every probe admitted and the two-form `β_{01} = φ = -β_{10}` (`φ` the smooth bump
at `0` with radii `1/2` and `1`, `β_{01}(0) = 1`; as in `exists_leafData_probeBall_witness`),
`0 < ρ`, `ρ < 1` and the smoothness and compact support of every admitted probe hold. -/
theorem referenceRoot_chamberTunedPair_le_probeBall_of_stopPremises_witness :
    ∃ (ρ : ℝ) (β : Unit → Fin 3 → Fin 3 → ProbeSpace → ℝ), 0 < ρ ∧ ρ < 1 ∧
      (∀ p, (fun _ : Unit ↦ True) p → ∀ μ ν, ContDiff ℝ ∞ (β p μ ν) ∧ HasCompactSupport (β p μ ν)) ∧
      β () 0 1 0 = 1 := by
  let φ : ContDiffBump (0 : ProbeSpace) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  refine ⟨1 / 2, fun _ μ ν ↦ if μ = 0 ∧ ν = 1 then ⇑φ else if μ = 1 ∧ ν = 0 then -⇑φ else 0,
    by norm_num, by norm_num, fun _ _ μ ν ↦ ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact ⟨φ.contDiff, φ.hasCompactSupport⟩
    · exact ⟨φ.contDiff.neg, φ.hasCompactSupport.neg⟩
    · exact ⟨contDiff_const, HasCompactSupport.zero⟩
  · simp [φ.one_of_mem_closedBall (Metric.mem_closedBall_self φ.rIn_pos.le)]

end AbelianGauge

/-- info:
'AbelianGauge.forall_order_referenceRoot_le_leafData_of_stopRows'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.forall_order_referenceRoot_le_leafData_of_stopRows

/-- info:
'AbelianGauge.forall_order_referenceRoot_le_leafData_of_stopPremises_compact'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.forall_order_referenceRoot_le_leafData_of_stopPremises_compact

/-- info:
'AbelianGauge.referenceRoot_chamberTunedPair_le_probeBall_of_stopPremises'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.referenceRoot_chamberTunedPair_le_probeBall_of_stopPremises

/-- info:
'AbelianGauge.referenceRoot_chamberTunedPair_le_probeBall_of_stopPremises_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.referenceRoot_chamberTunedPair_le_probeBall_of_stopPremises_witness
