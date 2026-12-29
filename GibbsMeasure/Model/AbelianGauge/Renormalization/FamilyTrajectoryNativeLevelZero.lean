/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairNativeLevelZero
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FamilyTrajectoryMember
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FamilyTrajectoryLevelZeroBound
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FamilyTrajectoryStop
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairLevelZeroExternal

/-!
# The level-zero step of the tower at a sequence of photon fluctuation families

The level-zero step of the tower identity of the produced trajectory (QED3.tex 31a47c5
thm:term-density, proof l.14179–14186, at `k = 0`, with thm:rgnl-current-step at `k = 0`,
l.12730–12743, and eq:rgfl-slot-recursion l.13536–13540), at a sequence of photon fluctuation
families (the diagonal family of eq:rgnl-weakened-photon at `k = 0`, l.11271–11276) in the place
of the torus's own `weakenedBasisFluctuation`: the twins of
`exists_chargeCeiling_chamberTerminalDensity_levelZeroStep_eq_chamberFlowPairActivity_of_rate`
(ChamberFlowPairLevelZeroOutput),
`exists_chargeCeiling_chamberTerminalDensity_flowPairOne_eq_setIntegral_levelZero`
(ChamberFlowPairLevelZeroTower) and
`exists_chargeCeiling_chamberTerminalDensity_flowPairNative_one_eq_setIntegral`
(ChamberFlowPairNativeLevelZero), with the premise of the r47 continuation at each level below
the stop; the level-zero external field reads the member `Z 0` with its premise at the radii of
the level-zero step. NARROWER THAN THE PRINT: the photon fluctuation family only. Nothing here is
a claim about a mass gap.

## References

* QED3.tex 31a47c5: l.11271–11276, l.12730–12743, l.13536–13540, l.14179–14186.

## Main results (the twins, with their sources)

* `exists_chargeCeiling_chamberTerminalDensity_levelZeroStep_eq_chamberFlowPairActivityOf`
  (source in ChamberFlowPairLevelZeroOutput.lean).
* `exists_chargeCeiling_chamberTerminalDensity_flowPairOneOf_eq_setIntegral_levelZero`
  (source in ChamberFlowPairLevelZeroTower.lean).
* `exists_chargeCeiling_chamberTerminalDensity_flowPairNativeOf_one_eq_setIntegral`
  (source in ChamberFlowPairNativeLevelZero.lean).
-/

@[expose] public section

noncomputable section

namespace AbelianGauge

section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm EuclideanSpace
  Filter Topology
open Extraction Polymer

/-- The twin of
`exists_chargeCeiling_chamberTerminalDensity_levelZeroStep_eq_chamberFlowPairActivity_of_rate`
(ChamberFlowPairLevelZeroOutput.lean) at a photon fluctuation family: its statement with a family
`Z` of box coordinates and photon parameters in the place of the torus's own
`weakenedBasisFluctuation`; the sequence `Z` of families (one per level) is bound INSIDE the
statement after the hypotheses of the source on the scales, with the PREMISE (as in the r47
continuation `exists_chargeCeiling_norm_chamberFlowPairActivityOf_le_of_rate`) that its member at
each level `i < k_*` is a weakened photon fluctuation family at the radii of the step (polydisc
`M^{1/54}`, box `(log e_i^{-1})^{p₀}`, charge `e_i`) when the level data are non-degenerate; the
trajectory is `chamberFlowPairActivityOf` at `Z`, and the step at level `j + 1` reads the member `Z
(j + 1)`. The print's lines are those of the source. The statement is the source's text under that
substitution; the proof is its case at the zero external connection of
`exists_chargeCeiling_chamberTerminalDensity_levelZeroStepOf_eq_of_external`. -/
theorem exists_chargeCeiling_chamberTerminalDensity_levelZeroStep_eq_chamberFlowPairActivityOf
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL8 : 4 ^ 8 ≤ L)
    (hL2400 : 2400 ≤ (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400)) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (hbE : IsReflectionEigenbasis bE)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
      ∀ᶠ m in atTop, ∀ p0 : ℝ, ∃ ē : ℝ, 0 < ē ∧
      ∀ (r T K : ℕ) (vK mbar : ℝ), 1 ≤ vK → 2 ≤ r →
      (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) → (31 * L + 16 : ℝ) < vK ^ r →
      depthSizeIndex L m r T vK 0 ≤ 0 → stopDepth L m r T vK < K → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ≤ ē →
      ∀ (Z : ∀ j : ℕ,
          ((Fin 3 → ZMod (L ^ m * chamberFlowSide L m T K j)) × κb ⊕
              NoncentralFace (Fin 3) L (L ^ m * chamberFlowSide L m T K j) → ℝ) →
            ((Fin 3 → ZMod (L * chamberFlowSide L m T K j)) ⊕
              (Fin 3 → ZMod (chamberFlowSide L m T K j)) → ℂ) →
            LatticeLink (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j))))
              (Fin 3) → ℂ),
      (∀ i < stopLevel L m r T K vK, 1 < L ∧ 0 < depthLogCharge L vK (K - i) ∧ i + 1 ≤ K ∧
          m + 2 ≤ T + (K - (i + 1)) →
        IsWeakenedFluctuationFamily L i (L ^ m) (chamberFlowSide L m T K i) bE
          (((L ^ m : ℕ) : ℝ) ^ (1 / 54 : ℝ)) (depthLogCharge L vK (K - i) ^ p0)
          (Real.exp (-depthLogCharge L vK (K - i))) ε α (Z i)) →
      ∀ μ : ℕ → ℝ, (∀ i < stopLevel L m r T K vK,
        |μ i| ≤ Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε)) →
      0 < stopLevel L m r T K vK →
      ∀ h : 1 < L ∧ 0 < depthLogCharge L vK K ∧ 0 + 1 ≤ K ∧ m + 2 ≤ T + (K - (0 + 1)),
    haveI hp : Fact (0 < depthLogCharge L vK K ^ p0) := ⟨Real.rpow_pos_of_pos h.2.1 _⟩
    haveI he : 0 < Real.exp (-depthLogCharge L vK K) := Real.exp_pos _
    haveI hw₁ : 0 < Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4 :=
      div_pos (Real.rpow_pos_of_pos he _) four_pos
    haveI hw₂ : 0 < Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4 :=
      div_pos (Real.rpow_pos_of_pos he _) four_pos
    haveI hl : Fact (∀ g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
        (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
        0 < activityLegWeight (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4)
          (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4) (ofLex g).1) :=
      ⟨fun _ ↦ activityLegWeight_pos hw₁ hw₂ _⟩
    haveI hl' : Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48)
        (fun g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
          (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
          activityLegWeight (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4)
            (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4) (ofLex g).1)
        (ofLex g : ((ChamberSite (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))) ×
          (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _)) :=
      ⟨fun g ↦ by
        rcases ofLex g with _ | b
        · exact Real.sqrt_pos.2 (by norm_num)
        · exact activityLegWeight_pos hw₁ hw₂ _⟩
    haveI hf : Fact (∀ g : ActivityLeg (L * L ^ 0 * (L ^ m * chamberFlowSide L m T K 0))
        (L * L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
        0 < (activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) *
          Real.exp (-depthLogCharge L vK K)) ^ (-1 / 4 : ℝ))
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ^
            (-1 / 4 + ε)) (ofLex g).1).toNNReal) :=
      fact_activityLegWeight_pos (mul_pos (Real.rpow_pos_of_pos
        (Nat.cast_pos.2 (NeZero.pos L)) _) he)
    haveI hf' := chamberFlowSpace.fact_weight_pos L m T K vK ε 0
      ∀ (μk : ℝ) (αχ' : Set.powersetCard (Fin 3) 1 → ℝ) (εv ms : ℂ)
        (𝔓 : Finset (Fin 3 → ZMod (chamberFlowSide L m T K 0)) →
          (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (L ^ m * chamberFlowSide L m T K 0)))
            (Fin 3) → ℂ) → ℂ)
        (𝔓' : Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K (0 + 1))) →
          (LatticeLink (Fin 3 → ZMod (L ^ (0 + 1) *
            (L * (L ^ m * chamberFlowSide L m T K (0 + 1))))) (Fin 3) → ℂ) → ℂ),
      ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K (0 + 1)), 𝔓' X 0 =
        ∑ X ∈ connectedPolymers (chamberFlowSide L m T K 0), 𝔓 X 0 →
      ∀ A' ∈ chamberPhotonDomain L (0 + 1) (L ^ m * chamberFlowSide L m T K 0)
          (L * L ^ 0) (by ring) (L ^ m)
          ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ε α,
      ∀ h𝓔 : ∀ Y ζ,
            reblockFamily (connectedPolymers (L * chamberFlowSide L m T K 0))
                (fun X ↦ X.image (torusCoarse L (chamberFlowSide L m T K 0)))
                (chamberLegScaling (show L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)) =
                    L * L ^ 0 * (L ^ m * chamberFlowSide L m T K 0) by ring)
                  (show L ^ 0 * L ^ m ≤ L * L ^ 0 * L ^ m by
                    rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α)
                (connectionScale L (L ^ 0) (L ^ m * chamberFlowSide L m T K 0))
                (fun X ζ ↦ algebraMap ℂ (ExteriorAlgebra ℂ (ActivityLeg (L ^ 0 * (L * (L ^ m *
                  chamberFlowSide L m T K 0))) (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
                  (determinantShift (chamberDeterminantTerm ρ L (L ^ m)
                    (chamberFlowSide L m T K 0) 0 (depthMass L mbar K)
                    (Real.exp (-depthLogCharge L vK K))
                    (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))) X ζ)) Y ζ +
              levelZeroScaledCorrectionOf chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
                (ZMod.torusCast (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))))
                (fun x ↦ torusCoarse L (L ^ m * chamberFlowSide L m T K 0)
                  (torusCoarse (L ^ 0) (L * (L ^ m * chamberFlowSide L m T K 0)) x)) L
                (depthMass L mbar K) chamberGammaFive (L : ℝ)⁻¹
                (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (L ^ m *
                  chamberFlowSide L m T K 0)))) L 1 ZMod.torusLift)
                (Real.exp (-depthLogCharge L vK K)) α
                (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) (μ 0 : ℂ)
                (connectedPolymers (L * chamberFlowSide L m T K 0)) (Z 0)
                (depthLogCharge L vK K ^ p0)
                (fun g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
                    (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
                  activityLegWeight (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4)
                    (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4) (ofLex g).1)
                (connectedPolymers (L * chamberFlowSide L m T K 0))
                (connectedPolymers (L * chamberFlowSide L m T K 0))
                (connectedPolymers (L * chamberFlowSide L m T K 0)) Y ζ ∈
          CliffordAlgebra.even (0 : QuadraticForm ℂ _),
      chamberTerminalDensity ρ μk L (0 + 1) (L ^ m * chamberFlowSide L m T K 0) (L * L ^ 0 * L ^ m)
          (show L * L ^ 0 * (L ^ m * chamberFlowSide L m T K 0) =
            L ^ (0 + 1) * (L ^ m * chamberFlowSide L m T K 0) by ring)
          (fun x ↦ cubeIndex (L * L ^ 0 * L ^ m) (chamberFlowSide L m T K 0) x.1)
          ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) α αχ' εv ms
          (connectedPolymers (chamberFlowSide L m T K 0)) 𝔓
            (fun Y ζ ↦ reblockFamily (connectedPolymers (L * chamberFlowSide L m T K 0))
                (fun X ↦ X.image (torusCoarse L (chamberFlowSide L m T K 0)))
                (chamberLegScaling (show L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)) =
                    L * L ^ 0 * (L ^ m * chamberFlowSide L m T K 0) by ring)
                  (show L ^ 0 * L ^ m ≤ L * L ^ 0 * L ^ m by
                    rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α)
                (connectionScale L (L ^ 0) (L ^ m * chamberFlowSide L m T K 0))
                (fun X ζ ↦ algebraMap ℂ (ExteriorAlgebra ℂ (ActivityLeg (L ^ 0 * (L * (L ^ m *
                  chamberFlowSide L m T K 0))) (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
                  (determinantShift (chamberDeterminantTerm ρ L (L ^ m)
                    (chamberFlowSide L m T K 0) 0 (depthMass L mbar K)
                    (Real.exp (-depthLogCharge L vK K))
                    (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))) X ζ)) Y ζ +
              levelZeroScaledCorrectionOf chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
                (ZMod.torusCast (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))))
                (fun x ↦ torusCoarse L (L ^ m * chamberFlowSide L m T K 0)
                  (torusCoarse (L ^ 0) (L * (L ^ m * chamberFlowSide L m T K 0)) x)) L
                (depthMass L mbar K) chamberGammaFive (L : ℝ)⁻¹
                (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (L ^ m *
                  chamberFlowSide L m T K 0)))) L 1 ZMod.torusLift)
                (Real.exp (-depthLogCharge L vK K)) α
                (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) (μ 0 : ℂ)
                (connectedPolymers (L * chamberFlowSide L m T K 0)) (Z 0)
                (depthLogCharge L vK K ^ p0)
                (fun g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
                    (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
                  activityLegWeight (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4)
                    (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4) (ofLex g).1)
                (connectedPolymers (L * chamberFlowSide L m T K 0))
                (connectedPolymers (L * chamberFlowSide L m T K 0))
                (connectedPolymers (L * chamberFlowSide L m T K 0)) Y ζ)
          h𝓔 A' 0 =
        chamberTerminalDensity ρ μk L (0 + 1)
          (L * (L ^ m * chamberFlowSide L m T K (0 + 1))) (L ^ (0 + 1) * L ^ m) rfl
          (fun x ↦ cubeIndex (L ^ (0 + 1) * L ^ m) (L * chamberFlowSide L m T K (0 + 1)) x.1)
          (Real.exp (-depthLogCharge L vK (K - (0 + 1)))) α αχ' εv ms
          (connectedPolymers (L * chamberFlowSide L m T K (0 + 1))) 𝔓'
          (extendFamily _
            (chamberFlowPairActivityOf ρ L m T K vK ε α κd mbar p0 Z μ (0 + 1)).1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _))
          (linkTransport (by rw [chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2]; ring) A') 0 := by
  intro κd hκd1 hκd2 ε hε hεbar hα
  filter_upwards [exists_chargeCeiling_chamberTerminalDensity_levelZeroStepOf_eq_of_external
    hρ hρ1 L hL hL8 hL2400 hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα] with m HF
  intro p0
  refine (HF p0).elim fun ē H ↦ ⟨ē, H.1, fun r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop Z
    hZ μ hμ ht h μk αχ' εv ms 𝔓 𝔓' h𝔓 A' hA' ↦ H.2 r T K vK mbar hvK hr hscale h31 hT hK hmbar
    hstop Z hZ μ hμ ht h μk αχ' εv ms 𝔓 𝔓' 0
    (zero_mem_differenceDomain_chamber (mul_pos (Real.rpow_pos_of_pos
      (Nat.cast_pos.2 (NeZero.pos L)) _) (Real.exp_pos _)))
    0 (fun _ ↦ rfl) h𝔓 A' hA'⟩

end

end AbelianGauge

namespace AbelianGauge

section

open Finset MeasureTheory ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm
  EuclideanSpace Filter Topology
open Extraction Polymer

/-- The twin of `exists_chargeCeiling_chamberTerminalDensity_flowPairOne_eq_setIntegral_levelZero`
(ChamberFlowPairLevelZeroTower.lean) at a photon fluctuation family: its statement with a family `Z`
of box coordinates and photon parameters in the place of the torus's own `weakenedBasisFluctuation`;
the sequence `Z` of families (one per level) is bound INSIDE the statement after the hypotheses of
the source on the scales, with the PREMISE (as in the r47 continuation
`exists_chargeCeiling_norm_chamberFlowPairActivityOf_le_of_rate`) that its member at each level `i <
k_*` is a weakened photon fluctuation family at the radii of the step (polydisc `M^{1/54}`, box
`(log e_i^{-1})^{p₀}`, charge `e_i`) when the level data are non-degenerate; the trajectory is
`chamberFlowPairActivityOf` at `Z`, and the step at level `j + 1` reads the member `Z (j + 1)`. The
print's lines are those of the source. The statement is the source's text under that substitution;
the proof is its case at the zero external connection of
`exists_chargeCeiling_flowPairOneOf_eq_setIntegral_levelZero_of_external`. -/
theorem exists_chargeCeiling_chamberTerminalDensity_flowPairOneOf_eq_setIntegral_levelZero
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL8 : 4 ^ 8 ≤ L)
    (hL2400 : 2400 ≤ (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400)) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (hbE : IsReflectionEigenbasis bE)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
      ∀ p0 : ℝ, ∀ᶠ m in atTop, ∃ ē : ℝ, 0 < ē ∧
      ∀ (r T K : ℕ) (vK mbar : ℝ), 1 ≤ vK → 2 ≤ r →
      (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) → (31 * L + 16 : ℝ) < vK ^ r →
      depthSizeIndex L m r T vK 0 ≤ 0 → stopDepth L m r T vK < K → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ≤ ē →
      ∀ (Z : ∀ j : ℕ,
          ((Fin 3 → ZMod (L ^ m * chamberFlowSide L m T K j)) × κb ⊕
              NoncentralFace (Fin 3) L (L ^ m * chamberFlowSide L m T K j) → ℝ) →
            ((Fin 3 → ZMod (L * chamberFlowSide L m T K j)) ⊕
              (Fin 3 → ZMod (chamberFlowSide L m T K j)) → ℂ) →
            LatticeLink (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j))))
              (Fin 3) → ℂ),
      (∀ i < stopLevel L m r T K vK, 1 < L ∧ 0 < depthLogCharge L vK (K - i) ∧ i + 1 ≤ K ∧
          m + 2 ≤ T + (K - (i + 1)) →
        IsWeakenedFluctuationFamily L i (L ^ m) (chamberFlowSide L m T K i) bE
          (((L ^ m : ℕ) : ℝ) ^ (1 / 54 : ℝ)) (depthLogCharge L vK (K - i) ^ p0)
          (Real.exp (-depthLogCharge L vK (K - i))) ε α (Z i)) →
      ∀ μ : ℕ → ℝ, (∀ i < stopLevel L m r T K vK,
        |μ i| ≤ Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε)) →
      0 < stopLevel L m r T K vK →
      ∀ h : 1 < L ∧ 0 < depthLogCharge L vK K ∧ 0 + 1 ≤ K ∧ m + 2 ≤ T + (K - (0 + 1)),
    haveI hp : Fact (0 < depthLogCharge L vK K ^ p0) := ⟨Real.rpow_pos_of_pos h.2.1 _⟩
    haveI he : 0 < Real.exp (-depthLogCharge L vK K) := Real.exp_pos _
    haveI hw₁ : 0 < Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4 :=
      div_pos (Real.rpow_pos_of_pos he _) four_pos
    haveI hw₂ : 0 < Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4 :=
      div_pos (Real.rpow_pos_of_pos he _) four_pos
    haveI hl : Fact (∀ g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
        (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
        0 < activityLegWeight (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4)
          (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4) (ofLex g).1) :=
      ⟨fun _ ↦ activityLegWeight_pos hw₁ hw₂ _⟩
    haveI hl' : Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48)
        (fun g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
          (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
          activityLegWeight (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4)
            (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4) (ofLex g).1)
        (ofLex g : ((ChamberSite (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))) ×
          (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _)) :=
      ⟨fun g ↦ by
        rcases ofLex g with _ | b
        · exact Real.sqrt_pos.2 (by norm_num)
        · exact activityLegWeight_pos hw₁ hw₂ _⟩
    haveI hf : Fact (∀ g : ActivityLeg (L * L ^ 0 * (L ^ m * chamberFlowSide L m T K 0))
        (L * L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
        0 < (activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) *
          Real.exp (-depthLogCharge L vK K)) ^ (-1 / 4 : ℝ))
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ^
            (-1 / 4 + ε)) (ofLex g).1).toNNReal) :=
      fact_activityLegWeight_pos (mul_pos (Real.rpow_pos_of_pos
        (Nat.cast_pos.2 (NeZero.pos L)) _) he)
    haveI hf' := chamberFlowSpace.fact_weight_pos L m T K vK ε 0
      ∀ (εv₀ : ℂ)
        (𝔓₀ : Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K 0)) →
          (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))))
            (Fin 3) → ℂ) → ℂ)
        (𝔓' : Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K (0 + 1))) →
          (LatticeLink (Fin 3 → ZMod (L ^ (0 + 1) *
            (L * (L ^ m * chamberFlowSide L m T K (0 + 1))))) (Fin 3) → ℂ) → ℂ),
      ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K (0 + 1)), 𝔓' X 0 =
        ∑ Y ∈ connectedPolymers (chamberFlowSide L m T K 0),
          ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K 0) with
              X.image (torusCoarse L (chamberFlowSide L m T K 0)) = Y,
            (𝔓₀ X 0 + externalDeterminant (chamberDeterminantTerm ρ L (L ^ m)
              (chamberFlowSide L m T K 0) 0 (depthMass L mbar K)
              (Real.exp (-depthLogCharge L vK K))
              (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))) X 0) →
      ∀ (S : ℕ) [NeZero S] (hS : S = L ^ m * chamberFlowSide L m T K 0)
        (hT : L * S = L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
        (A : LatticeLink (Fin 3 → ZMod S) (Fin 3) → ℝ),
      linkTransport hS A ∈ chamberPhotonDomain L (0 + 1) (L ^ m * chamberFlowSide L m T K 0)
          (L * L ^ 0) (by ring) (L ^ m)
          ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ε α →
      chamberTerminalDensity ρ ((L : ℝ) * depthMass L mbar K) L (0 + 1)
          (L * (L ^ m * chamberFlowSide L m T K (0 + 1))) (L ^ (0 + 1) * L ^ m) rfl
          (fun x ↦ cubeIndex (L ^ (0 + 1) * L ^ m) (L * chamberFlowSide L m T K (0 + 1)) x.1)
          (Real.exp (-depthLogCharge L vK (K - (0 + 1)))) α
          ((L : ℝ) ^ (-(1 / 2) : ℝ) •
            fun _ : Set.powersetCard (Fin 3) 1 ↦ Real.pi / Real.exp (-depthLogCharge L vK K))
          ((L : ℂ) ^ 3 * (εv₀ + (sliceBoxEnergy (Fin 3) L κb (L ^ m * chamberFlowSide L m T K 0)
            (depthLogCharge L vK K ^ p0) : ℂ))) ((L : ℂ) * (μ 0 : ℂ))
          (connectedPolymers (L * chamberFlowSide L m T K (0 + 1))) 𝔓'
          (extendFamily _
            (chamberFlowPairActivityOf ρ L m T K vK ε α κd mbar p0 Z μ (0 + 1)).1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _))
          (linkTransport (by rw [chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2]; ring)
            (linkTransport hS A)) 0 =
        ∫ z in Set.univ.pi fun _ ↦ Set.Icc (-(depthLogCharge L vK K ^ p0))
            (depthLogCharge L vK K ^ p0),
          berezin (Pi.basisFun ℂ ((ChamberSite (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))) ×
              (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
            (WeightedEven.val _ 1 (chamberLevelZeroDensity ρ (depthMass L mbar K)
              (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
              (Real.exp (-depthLogCharge L vK K))
              (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) εv₀ (μ 0 : ℂ)
              (connectedPolymers (L * chamberFlowSide L m T K 0)) 𝔓₀
              (linkTransport hT (chamberBlockField L S 0 bE A z)) 0))
          ∂(Measure.pi fun _ : (Fin 3 → ZMod S) × κb ⊕ NoncentralFace (Fin 3) L S ↦
            ProbabilityTheory.gaussianReal 0 1) := by
  intro κd hκd1 hκd2 ε hε hεbar hα p0
  filter_upwards [exists_chargeCeiling_flowPairOneOf_eq_setIntegral_levelZero_of_external
    hρ hρ1 L hL hL8 hL2400 hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα p0] with m HF
  refine HF.elim fun ē H ↦ ⟨ē, H.1, fun r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop Z hZ μ
    hμ ht h εv₀ 𝔓₀ 𝔓' h𝔓 S _ hS hT' A hA ↦ H.2 r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop Z
    hZ μ hμ ht h εv₀ 𝔓₀ 𝔓' 0
    (zero_mem_differenceDomain_chamber (mul_pos (Real.rpow_pos_of_pos
      (Nat.cast_pos.2 (NeZero.pos L)) _) (Real.exp_pos _)))
    0 (fun _ ↦ rfl) 0 (by funext l; simp only [connectionScale, Pi.zero_apply, mul_zero])
    (h𝔓.trans (sum_congr rfl fun Y _ ↦ by
      rw [chamberExternalStep_zero]
      simp only [externalDeterminant, sub_self, add_zero])) S hS hT' A hA⟩

end

end AbelianGauge

namespace AbelianGauge

section

open Finset Filter Topology MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm EuclideanSpace
open Extraction Polymer CubicalCell Parametrix ChamberDirac Localization SimpleGraph Matrix
  ExteriorAlgebra.WeightedEven

/-- The twin of `exists_chargeCeiling_chamberTerminalDensity_flowPairNative_one_eq_setIntegral`
(ChamberFlowPairNativeLevelZero.lean) at a photon fluctuation family: its statement with a family
`Z` of box coordinates and photon parameters in the place of the torus's own
`weakenedBasisFluctuation`; the sequence `Z` of families (one per level) is bound INSIDE the
statement after the hypotheses of the source on the scales, with the PREMISE (as in the r47
continuation `exists_chargeCeiling_norm_chamberFlowPairActivityOf_le_of_rate`) that its member at
each level `i < k_*` is a weakened photon fluctuation family at the radii of the step (polydisc
`M^{1/54}`, box `(log e_i^{-1})^{p₀}`, charge `e_i`) when the level data are non-degenerate; the
trajectory is `chamberFlowPairActivityOf` at `Z`, and the step at level `j + 1` reads the member `Z
(j + 1)`. The print's lines are those of the source. The statement is the source's text under that
substitution; the proof is its case at the zero external connection of
`exists_chargeCeiling_flowPairNativeOf_one_eq_setIntegral_of_external` at the family that is zero at
level zero and the given one above. -/
theorem exists_chargeCeiling_chamberTerminalDensity_flowPairNativeOf_one_eq_setIntegral
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (hbE : IsReflectionEigenbasis bE)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
      ∀ p0 : ℝ, ∀ᶠ m in atTop, ∃ ē : ℝ, 0 < ē ∧
      ∀ (r T K : ℕ) (vK mbar : ℝ), 1 ≤ vK → 2 ≤ r →
      (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) → (31 * L + 16 : ℝ) < vK ^ r →
      depthSizeIndex L m r T vK 0 ≤ 0 → stopDepth L m r T vK < K → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ≤ ē →
      ∀ (Z : ∀ j : ℕ,
          ((Fin 3 → ZMod (L ^ m * chamberFlowSide L m T K j)) × κb ⊕
              NoncentralFace (Fin 3) L (L ^ m * chamberFlowSide L m T K j) → ℝ) →
            ((Fin 3 → ZMod (L * chamberFlowSide L m T K j)) ⊕
              (Fin 3 → ZMod (chamberFlowSide L m T K j)) → ℂ) →
            LatticeLink (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j))))
              (Fin 3) → ℂ),
      (∀ i < stopLevel L m r T K vK, 1 < L ∧ 0 < depthLogCharge L vK (K - i) ∧ i + 1 ≤ K ∧
          m + 2 ≤ T + (K - (i + 1)) →
        IsWeakenedFluctuationFamily L i (L ^ m) (chamberFlowSide L m T K i) bE
          (((L ^ m : ℕ) : ℝ) ^ (1 / 54 : ℝ)) (depthLogCharge L vK (K - i) ^ p0)
          (Real.exp (-depthLogCharge L vK (K - i))) ε α (Z i)) →
      ∀ mIn εIn : ℝ, (∀ i < stopLevel L m r T K vK,
        |(chamberFlowPairProducedOf ρ L m T K vK ε α κd mbar p0 Z mIn i).1| ≤
          Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε)) →
      ∀ 𝔓 : ∀ i : ℕ, Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K i)) →
          (LatticeLink (Fin 3 → ZMod (L ^ i * (L * (L ^ m * chamberFlowSide L m T K i))))
            (Fin 3) → ℂ) → ℂ,
      (∀ i X, 𝔓 i X 0 = 0) →
      ∀ (S : ℕ) [NeZero S] (_hS : S = L ^ m * chamberFlowSide L m T K 0)
        (hS' : S = L * (L ^ m * chamberFlowSide L m T K (0 + 1)))
        (hT' : L * S = L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
        (A : LatticeLink (Fin 3 → ZMod S) (Fin 3) → ℝ),
      A ∈ chamberPhotonDomain L (0 + 1) S (L ^ (0 + 1)) rfl (L ^ m)
          (Real.exp (-depthLogCharge L vK (K - (0 + 1)))) ε α →
      chamberTerminalDensity ρ ((L : ℝ) ^ (0 + 1) * depthMass L mbar K) L (0 + 1)
          (L * (L ^ m * chamberFlowSide L m T K (0 + 1))) (L ^ (0 + 1) * L ^ m) rfl
          (fun x ↦ cubeIndex (L ^ (0 + 1) * L ^ m) (L * chamberFlowSide L m T K (0 + 1)) x.1)
          (Real.exp (-depthLogCharge L vK (K - (0 + 1)))) α
          (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (0 + 1))))
          (chamberFlowPairVacuumOf ρ L m T K vK ε α κd mbar p0 Z mIn εIn (0 + 1) : ℂ)
          ((chamberFlowPairProducedOf ρ L m T K vK ε α κd mbar p0 Z mIn (0 + 1)).1 : ℂ)
          (connectedPolymers (L * chamberFlowSide L m T K (0 + 1))) (𝔓 (0 + 1))
          (extendFamily _ (chamberFlowPairActivityOf ρ L m T K vK ε α κd mbar p0 Z
            (fun n ↦ (chamberFlowPairProducedOf ρ L m T K vK ε α κd mbar p0 Z mIn n).1)
            (0 + 1)).1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _))
          (linkTransport hS' A) 0 =
        ∫ z in Set.univ.pi fun _ ↦ Set.Icc (-(depthLogCharge L vK K ^ p0))
            (depthLogCharge L vK K ^ p0),
          berezin (Pi.basisFun ℂ ((ChamberSite (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))) ×
              (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
            (WeightedEven.val _ 1 (chamberLevelZeroDensity ρ (depthMass L mbar K)
              (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
              (Real.exp (-depthLogCharge L vK K))
              (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) (εIn : ℂ) (mIn : ℂ)
              (connectedPolymers (L * chamberFlowSide L m T K 0)) (fun _ _ ↦ 0)
              (linkTransport hT' (chamberBlockField L S 0 bE A z)) 0))
          ∂(Measure.pi fun _ : (Fin 3 → ZMod S) × κb ⊕ NoncentralFace (Fin 3) L S ↦
            ProbabilityTheory.gaussianReal 0 1) := by
  intro κd hκd1 hκd2 ε hε hεbar hα p0
  filter_upwards [exists_chargeCeiling_flowPairNativeOf_one_eq_setIntegral_of_external hρ hρ1 L hL
    hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα p0] with m HF
  refine HF.elim fun ē H ↦ ⟨ē, H.1, fun r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop Z hZ mIn
    εIn hμ 𝔓 h𝔓 S _ hS hS' hT' A hA ↦ H.2 r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop Z hZ mIn
    εIn hμ (fun i ↦ match i with | 0 => fun _ _ ↦ 0 | i + 1 => 𝔓 (i + 1))
    (fun _ _ ↦ rfl) S hS hS' hT' A hA 0 0 (fun _ ↦ rfl)
    (zero_mem_differenceDomain_chamber (mul_pos (Real.rpow_pos_of_pos
      (Nat.cast_pos.2 (NeZero.pos L)) _) (Real.exp_pos _)))
    0 (by funext l; simp only [connectionScale, Pi.zero_apply, mul_zero])
    (sum_eq_sum_chamberExternalStep_zero_of_forall _ _ _ _ (𝔓 := fun _ _ ↦ 0) (fun _ ↦ rfl) _
      (h𝔓 (0 + 1)))⟩

end

end AbelianGauge
