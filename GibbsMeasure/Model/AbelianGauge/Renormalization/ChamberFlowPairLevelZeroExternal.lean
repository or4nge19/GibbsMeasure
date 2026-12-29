/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairNativeLevelZero
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairOutputActivityExternal
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairNativeStepExternal
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FamilyTrajectoryLevelZeroBound

/-!
# The level-zero step of the pair trajectory at an external connection

QED3.tex 31a47c5 thm:term-density, proof l.14172–14189 at `j = 0`, with the external field of
l.14051–14055 (`a^{[j]} ∈ 𝔛_j`; "Its external connection has the required scaling because
`(a^{[j+1]})_L = a^{[j]}`", l.14181–14183): the output density of the level-zero step is the
level-one density of the pair trajectory at an external connection; the level-zero integrated step
at that connection, the bound of `F` supplied; the same step onto the native density of level one.

* `AbelianGauge.exists_chargeCeiling_chamberTerminalDensity_levelZeroStepOf_eq_of_external`.
* `AbelianGauge.exists_chargeCeiling_chamberTerminalDensity_levelZeroStep_eq_of_external`.
* `AbelianGauge.exists_chargeCeiling_flowPairOneOf_eq_setIntegral_levelZero_of_external`.
* `AbelianGauge.exists_chargeCeiling_flowPairOne_eq_setIntegral_levelZero_of_external`.
* `AbelianGauge.exists_chargeCeiling_flowPairNativeOf_one_eq_setIntegral_of_external`.
* `AbelianGauge.exists_chargeCeiling_flowPairNative_one_eq_setIntegral_of_external`.

## References

* QED3.tex 31a47c5: l.11822–11824, l.12659–12663, l.12699–12701, l.12710–12716, l.12730–12734,
  l.13377, l.13520, l.14051–14055, l.14172–14189.
-/

@[expose] public section

noncomputable section

section LevelZeroOutputExternal

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm EuclideanSpace
  Filter Topology

namespace AbelianGauge

open Extraction Polymer

/-- The family twin of `exists_chargeCeiling_chamberTerminalDensity_levelZeroStep_eq_of_external`,
said first: its statement with a sequence `Z` of photon fluctuation families (one per level) in the
place of the torus's own `weakenedBasisFluctuation`, bound after the hypotheses on the scales with
the PREMISE that its member at each level `i < k_*` is a weakened photon fluctuation family at the
radii of the step (polydisc `M^{1/54}`, box `v̂_{K-i}^{p₀}`, charge `e_i`) when the level data are
non-degenerate; the trajectory objects at `Z` (`chamberFlowPairActivityOf`,
`chamberFlowPairProducedOf`, `chamberFlowPairVacuumOf`, `chamberActivityLogarithmOf` at `Z (j +
1)`). The print's lines are those of that statement (QED3.tex 31a47c5; the family:
eq:rgnl-weakened-photon l.11271–11276). Statement and proof are those of the statement that follows
under that substitution, with the family pieces in the place of the native ones
(`exists_chargeCeiling_chamberFlowPairActivityOf_eq_castSide_of_rate`, `levelZeroScaledCorrectionOf`
at `Z 0`); the statement that follows is its instance at the torus's own sequence
(`chamberFlowPairActivityOf_weakenedBasisFluctuation`), the premise by
`exists_chargeCeiling_forall_isWeakenedFluctuationFamily_weakenedBasisFluctuation`. NARROWER THAN
THE PRINT: the photon fluctuation family only. -/
theorem exists_chargeCeiling_chamberTerminalDensity_levelZeroStepOf_eq_of_external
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
      ∀ C' : LatticeLink (Fin 3 → ZMod (L * L ^ 0 *
          (L ^ m * chamberFlowSide L m T K 0))) (Fin 3) → ℂ,
        C' ∈ differenceDomain (ι := Fin 3) (L * L ^ 0)
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ^ (-1 + 2 * ε))
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ^ (-1 + 3 * ε)) →
      ∀ C₁ : LatticeLink (Fin 3 → ZMod (L ^ (0 + 1) *
          (L * (L ^ m * chamberFlowSide L m T K (0 + 1))))) (Fin 3) → ℂ,
        (∀ l, C₁ (LatticeLink.congr (siteCast (ι := Fin 3) (show L * L ^ 0 *
            (L ^ m * chamberFlowSide L m T K 0) =
              L ^ (0 + 1) * (L * (L ^ m * chamberFlowSide L m T K (0 + 1))) by
            rw [chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2]; ring)) (Equiv.refl (Fin 3)) l) =
          C' l) →
      ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K (0 + 1)), 𝔓' X C₁ =
        ∑ X ∈ connectedPolymers (chamberFlowSide L m T K 0), 𝔓 X C' →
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
          h𝓔 A' C' =
        chamberTerminalDensity ρ μk L (0 + 1)
          (L * (L ^ m * chamberFlowSide L m T K (0 + 1))) (L ^ (0 + 1) * L ^ m) rfl
          (fun x ↦ cubeIndex (L ^ (0 + 1) * L ^ m) (L * chamberFlowSide L m T K (0 + 1)) x.1)
          (Real.exp (-depthLogCharge L vK (K - (0 + 1)))) α αχ' εv ms
          (connectedPolymers (L * chamberFlowSide L m T K (0 + 1))) 𝔓'
          (extendFamily _
            (chamberFlowPairActivityOf ρ L m T K vK ε α κd mbar p0 Z μ (0 + 1)).1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _))
          (linkTransport (by rw [chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2]; ring) A') C₁ := by
  intro κd hκd1 hκd2 ε hε hεbar hα
  refine (exists_chargeCeiling_chamberFlowPairActivityOf_eq_castSide_of_rate hρ hρ1 L hL hL8
    hL2400 hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα).mono fun m hm p0 ↦ ?_
  obtain ⟨ē, hē, H⟩ := hm p0
  refine ⟨ē, hē, fun r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop Z hZ μ hμ ht h ↦ ?_⟩
  obtain ⟨F, hF, hcast⟩ := (H r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop Z hZ μ
    hμ).2.1 ht h
  intro μk αχ' εv ms 𝔓 𝔓' C' hC' C₁ hC h𝔓 A' hA' h𝓔
  have hp : Fact (0 < depthLogCharge L vK K ^ p0) := ⟨Real.rpow_pos_of_pos h.2.1 _⟩
  have he : 0 < Real.exp (-depthLogCharge L vK K) := Real.exp_pos _
  have hw₁ : 0 < Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4 :=
    div_pos (Real.rpow_pos_of_pos he _) four_pos
  have hw₂ : 0 < Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4 :=
    div_pos (Real.rpow_pos_of_pos he _) four_pos
  have hl : Fact (∀ g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
      (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      0 < activityLegWeight (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4) (ofLex g).1) :=
    ⟨fun _ ↦ activityLegWeight_pos hw₁ hw₂ _⟩
  have hl' : Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48)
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
  have hf : Fact (∀ g : ActivityLeg (L * L ^ 0 * (L ^ m * chamberFlowSide L m T K 0))
      (L * L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      0 < (activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) *
        Real.exp (-depthLogCharge L vK K)) ^ (-1 / 4 : ℝ))
        (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ^
          (-1 / 4 + ε)) (ofLex g).1).toNNReal) :=
    fact_activityLegWeight_pos (mul_pos (Real.rpow_pos_of_pos
      (Nat.cast_pos.2 (NeZero.pos L)) _) he)
  have hf' := chamberFlowSpace.fact_weight_pos L m T K vK ε 0
  have hpos : (0 : ℝ) < (L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K) :=
    mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.2 (NeZero.pos L)) _) he
  have hdom := Set.mk_mem_prod (prod_zero_mem_connectionDomain_of_mem_chamberPhotonDomain_of_eq L
    (0 + 1) (L ^ m * chamberFlowSide L m T K 0) (L ^ m) (L * L ^ 0) (by ring) hpos
    (Real.rpow_pos_of_pos hpos (-1 + 2 * ε)) (Real.rpow_pos_of_pos hpos (-1 + 3 * ε)) hA').1 hC'
  have hside := chamberTerminalDensity_castSide_of_external ρ μk L (0 + 1)
    (pow_succ' L 0).symm
    (show L ^ m * chamberFlowSide L m T K 0 =
        L * (L ^ m * chamberFlowSide L m T K (0 + 1)) by
      rw [chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2]; ring)
    (chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2)
    (show (L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K) =
        Real.exp (-depthLogCharge L vK (K - (0 + 1))) by
      have hs : K = K - (0 + 1) + 1 := by omega
      rw [show depthLogCharge L vK K = depthLogCharge L vK (K - (0 + 1) + 1) by rw [← hs],
        ← exp_neg_depthLogCharge_succ_mul_sqrt (NeZero.pos L) (K - (0 + 1)),
        Real.sqrt_eq_rpow, mul_comm])
    (show L * L ^ 0 * (L ^ m * chamberFlowSide L m T K 0) =
        L ^ (0 + 1) * (L ^ m * chamberFlowSide L m T K 0) by ring) rfl
    (show L * L ^ 0 * (L ^ m * chamberFlowSide L m T K 0) =
        L ^ (0 + 1) * (L * (L ^ m * chamberFlowSide L m T K (0 + 1))) by
      rw [chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2]; ring)
    F αχ' εv ms 𝔓 𝔓' C' C₁ hC h𝔓 A'
  refine (chamberTerminalDensity_congr_of_apply_eq ρ μk L (0 + 1)
    (L ^ m * chamberFlowSide L m T K 0) (L * L ^ 0 * L ^ m)
    (show L * L ^ 0 * (L ^ m * chamberFlowSide L m T K 0) =
      L ^ (0 + 1) * (L ^ m * chamberFlowSide L m T K 0) by ring)
    (fun x ↦ cubeIndex (L * L ^ 0 * L ^ m) (chamberFlowSide L m T K 0) x.1)
    ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) α αχ' εv ms
    (connectedPolymers (chamberFlowSide L m T K 0)) 𝔓 𝔓 _ (extendFamily _ F.1.1) h𝓔
    (extendFamily_mem_even_of_mem_chamberActivitySpace
      (chamberRealActivitySpace.val_mem_chamberActivitySpace F)) A' C' rfl fun X ↦ ?_).trans
    (hside.symm.trans ?_)
  · exact ((extendFamily_apply_of_mem F.1.1 hdom).trans
      ((congrFun (congrFun hF X) ⟨_, hdom⟩).trans
        (restrictFamily_apply _ _ X ⟨_, hdom⟩))).symm
  · exact congrArg (fun x : chamberFlowPairSpace L m T K vK ε α κd (0 + 1) ↦
      chamberTerminalDensity ρ μk L (0 + 1)
        (L * (L ^ m * chamberFlowSide L m T K (0 + 1))) (L ^ (0 + 1) * L ^ m) rfl
        (fun y ↦ cubeIndex (L ^ (0 + 1) * L ^ m) (L * chamberFlowSide L m T K (0 + 1)) y.1)
        (Real.exp (-depthLogCharge L vK (K - (0 + 1)))) α αχ' εv ms
        (connectedPolymers (L * chamberFlowSide L m T K (0 + 1))) 𝔓' (extendFamily _ x.1.1)
        (extendFamily_mem_even_of_mem_chamberActivitySpace
          (chamberRealActivitySpace.val_mem_chamberActivitySpace x))
        (linkTransport (by rw [chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2]; ring) A') C₁)
      hcast.symm

/-- WEAKER than the print, said first: only the ACTIVITY part of "Its coupling maps are the
actual trajectory maps" (l.14184–14185) is stated, at the first step `j = 0`, as in
`exists_chargeCeiling_chamberTerminalDensity_levelZeroStep_eq_chamberFlowPairActivity_of_rate`:
the reference mass `μ_k`, the output character `α_χ'`, the vacuum `ε^v` and the mass `m_s` are
free and the same on both sides; the external families are two families, `𝔓` on the output side
of the level-zero step and `𝔓'` on the native side of level `1`, tied only by the hypothesis that
their sums agree at the two connections; the print's `a^{[1]}` (l.14051–14055) is not an object
here: the statement is for every `𝒞' ∈ 𝔛_1` of the output torus of the step and every connection
`𝒞₁` of the native torus whose transport is `𝒞'`. The frame is that of the zero-connection
statement (an existential threshold on `m`, a ceiling `ē` asked of `e_{k_*}`, the hypotheses of
prop:rgfl-scales), with `0 < k_*` and the non-degenerate level data of level `0`.
GENERALISATION of that statement: every `𝒞' ∈ 𝔛_1` in place of the zero external connection.

**The output density of the level-zero step at an external connection is the level-one density
of the pair trajectory** (QED3.tex 31a47c5 thm:term-density, proof l.14174–14185 at `j = 0`, the
step's activity l.12730–12734, at the external field of l.14051–14055): for every background
`A' ∈ Dom_1` and every `𝒞' ∈ 𝔛_1` on the output torus of the level-zero step, the density of
level `1` on the output side of the step, with the activity `𝓛δE_0^det + E_0^*(μ_0, ·)` of the
step, at `(A', 𝒞')` equals the density of level `1` on its native side, with the activity `𝓔_1`
of the pair trajectory, at `linkTransport A'` and `𝒞₁`. Proof: as at the zero connection, with
the pair `(H A', 𝒞')` in `R̃_1 × 𝔛_1` (a product; the first factor by
`prod_zero_mem_connectionDomain_of_mem_chamberPhotonDomain_of_eq`) and
`chamberTerminalDensity_castSide_of_external`.

HYPOTHESES ON `L`: `4 ^ 8 ≤ L` and `2400 ≤ L ^ (1/8 - 3/400)` beside the print's condition
`c_fl L^{−3/8+6/200} ≤ 1/16` (l.13377); they follow from it by arithmetic
(`four_pow_le_and_le_rpow_of_flowParameter`).
Lean proof: the instance of the family twin above at the torus's own sequence of photon
families, its premise by
`exists_chargeCeiling_forall_isWeakenedFluctuationFamily_weakenedBasisFluctuation`. -/
theorem exists_chargeCeiling_chamberTerminalDensity_levelZeroStep_eq_of_external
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
      ∀ C' : LatticeLink (Fin 3 → ZMod (L * L ^ 0 *
          (L ^ m * chamberFlowSide L m T K 0))) (Fin 3) → ℂ,
        C' ∈ differenceDomain (ι := Fin 3) (L * L ^ 0)
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ^ (-1 + 2 * ε))
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ^ (-1 + 3 * ε)) →
      ∀ C₁ : LatticeLink (Fin 3 → ZMod (L ^ (0 + 1) *
          (L * (L ^ m * chamberFlowSide L m T K (0 + 1))))) (Fin 3) → ℂ,
        (∀ l, C₁ (LatticeLink.congr (siteCast (ι := Fin 3) (show L * L ^ 0 *
            (L ^ m * chamberFlowSide L m T K 0) =
              L ^ (0 + 1) * (L * (L ^ m * chamberFlowSide L m T K (0 + 1))) by
            rw [chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2]; ring)) (Equiv.refl (Fin 3)) l) =
          C' l) →
      ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K (0 + 1)), 𝔓' X C₁ =
        ∑ X ∈ connectedPolymers (chamberFlowSide L m T K 0), 𝔓 X C' →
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
              levelZeroScaledCorrection chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
                (ZMod.torusCast (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))))
                (fun x ↦ torusCoarse L (L ^ m * chamberFlowSide L m T K 0)
                  (torusCoarse (L ^ 0) (L * (L ^ m * chamberFlowSide L m T K 0)) x)) L
                (depthMass L mbar K) chamberGammaFive (L : ℝ)⁻¹
                (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (L ^ m *
                  chamberFlowSide L m T K 0)))) L 1 ZMod.torusLift)
                (Real.exp (-depthLogCharge L vK K)) α
                (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) (μ 0 : ℂ)
                (connectedPolymers (L * chamberFlowSide L m T K 0)) bE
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
              levelZeroScaledCorrection chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
                (ZMod.torusCast (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))))
                (fun x ↦ torusCoarse L (L ^ m * chamberFlowSide L m T K 0)
                  (torusCoarse (L ^ 0) (L * (L ^ m * chamberFlowSide L m T K 0)) x)) L
                (depthMass L mbar K) chamberGammaFive (L : ℝ)⁻¹
                (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (L ^ m *
                  chamberFlowSide L m T K 0)))) L 1 ZMod.torusLift)
                (Real.exp (-depthLogCharge L vK K)) α
                (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) (μ 0 : ℂ)
                (connectedPolymers (L * chamberFlowSide L m T K 0)) bE
                (depthLogCharge L vK K ^ p0)
                (fun g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
                    (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
                  activityLegWeight (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4)
                    (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4) (ofLex g).1)
                (connectedPolymers (L * chamberFlowSide L m T K 0))
                (connectedPolymers (L * chamberFlowSide L m T K 0))
                (connectedPolymers (L * chamberFlowSide L m T K 0)) Y ζ)
          h𝓔 A' C' =
        chamberTerminalDensity ρ μk L (0 + 1)
          (L * (L ^ m * chamberFlowSide L m T K (0 + 1))) (L ^ (0 + 1) * L ^ m) rfl
          (fun x ↦ cubeIndex (L ^ (0 + 1) * L ^ m) (L * chamberFlowSide L m T K (0 + 1)) x.1)
          (Real.exp (-depthLogCharge L vK (K - (0 + 1)))) α αχ' εv ms
          (connectedPolymers (L * chamberFlowSide L m T K (0 + 1))) 𝔓'
          (extendFamily _
            (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0 μ (0 + 1)).1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _))
          (linkTransport (by rw [chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2]; ring) A') C₁ := by
  have hL1 : 1 < L := lt_of_lt_of_le (by norm_num) hL8
  intro κd hκd1 hκd2 ε hε hεbar hα
  filter_upwards
    [exists_chargeCeiling_chamberTerminalDensity_levelZeroStepOf_eq_of_external
      hρ hρ1 L hL hL8 hL2400 hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα,
    exists_chargeCeiling_forall_isWeakenedFluctuationFamily_weakenedBasisFluctuation hL
      (le_trans (by norm_num) hL8) hα0 hα1 bE hε] with m HF HZ
  intro p0
  refine (HF p0).elim fun ē₁ H1 ↦ (HZ p0).elim fun ē₂ H2 ↦ ⟨min ē₁ ē₂, lt_min H1.1 H2.1,
    fun r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop μ hμ ht h ↦ ?_⟩
  have key := H1.2 r T K vK mbar hvK hr hscale h31 hT hK hmbar (hstop.trans (min_le_left _ _))
    (fun i ↦ weakenedBasisFluctuation (L ^ i) L (L ^ m) (L * chamberFlowSide L m T K i) (L ^ m)
      (chamberFlowSide L m T K i) i bE)
    (fun i hi hdat ↦ H2.2 T K vK i ((exp_neg_depthLogCharge_le_of_le_stopLevel hL1.le hi.le).trans
      (hstop.trans (min_le_right _ _))) hdat.2.1.le)
    μ hμ ht h
  rw [chamberFlowPairActivityOf_weakenedBasisFluctuation] at key
  dsimp only [levelZeroScaledCorrectionOf_weakenedBasisFluctuation] at key
  exact key

/-- info:
'AbelianGauge.exists_chargeCeiling_chamberTerminalDensity_levelZeroStepOf_eq_of_external'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.exists_chargeCeiling_chamberTerminalDensity_levelZeroStepOf_eq_of_external

/-- info:
'AbelianGauge.exists_chargeCeiling_chamberTerminalDensity_levelZeroStep_eq_of_external'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_chargeCeiling_chamberTerminalDensity_levelZeroStep_eq_of_external


end AbelianGauge

end LevelZeroOutputExternal

section LevelZeroTowerExternal

open Finset MeasureTheory ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm
  EuclideanSpace Filter Topology

namespace AbelianGauge

open Extraction Polymer

/-- The family twin of `exists_chargeCeiling_flowPairOne_eq_setIntegral_levelZero_of_external`, said
first: its statement with a sequence `Z` of photon fluctuation families (one per level) in the place
of the torus's own `weakenedBasisFluctuation`, bound after the hypotheses on the scales with the
PREMISE that its member at each level `i < k_*` is a weakened photon fluctuation family at the radii
of the step (polydisc `M^{1/54}`, box `v̂_{K-i}^{p₀}`, charge `e_i`) when the level data are
non-degenerate; the trajectory objects at `Z` (`chamberFlowPairActivityOf`,
`chamberFlowPairProducedOf`, `chamberFlowPairVacuumOf`, `chamberActivityLogarithmOf` at `Z (j +
1)`). The print's lines are those of that statement (QED3.tex 31a47c5; the family:
eq:rgnl-weakened-photon l.11271–11276). Statement and proof are those of the statement that follows
under that substitution, with the family pieces in the place of the native ones (the family twin of
the level-zero step above,
`exists_pow_chargeCeiling_berezin_chamberInputDensity_eq_setIntegral_levelZeroOf_externalField`);
the statement that follows is its instance at the torus's own sequence
(`chamberFlowPairActivityOf_weakenedBasisFluctuation`), the premise by
`exists_chargeCeiling_forall_isWeakenedFluctuationFamily_weakenedBasisFluctuation`. NARROWER THAN
THE PRINT: the photon fluctuation family only. -/
theorem exists_chargeCeiling_flowPairOneOf_eq_setIntegral_levelZero_of_external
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
      ∀ C' : LatticeLink (Fin 3 → ZMod (L * L ^ 0 *
          (L ^ m * chamberFlowSide L m T K 0))) (Fin 3) → ℂ,
        C' ∈ differenceDomain (ι := Fin 3) (L * L ^ 0)
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ^ (-1 + 2 * ε))
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ^ (-1 + 3 * ε)) →
      ∀ C₁ : LatticeLink (Fin 3 → ZMod (L ^ (0 + 1) *
          (L * (L ^ m * chamberFlowSide L m T K (0 + 1))))) (Fin 3) → ℂ,
        (∀ l, C₁ (LatticeLink.congr (siteCast (ι := Fin 3) (show L * L ^ 0 *
            (L ^ m * chamberFlowSide L m T K 0) =
              L ^ (0 + 1) * (L * (L ^ m * chamberFlowSide L m T K (0 + 1))) by
            rw [chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2]; ring)) (Equiv.refl (Fin 3)) l) =
          C' l) →
      ∀ C₀ : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))))
          (Fin 3) → ℂ,
        C₀ = (connectionScale L (L ^ 0) (L ^ m * chamberFlowSide L m T K 0) (C', 0)).1 →
      ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K (0 + 1)), 𝔓' X C₁ =
        ∑ Y ∈ connectedPolymers (chamberFlowSide L m T K 0),
          chamberExternalStep ρ L (L ^ m) (chamberFlowSide L m T K 0) 0 (depthMass L mbar K)
            (Real.exp (-depthLogCharge L vK K))
            (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))
            (connectedPolymers (L * chamberFlowSide L m T K 0)) 𝔓₀ Y C' →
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
            (linkTransport hS A)) C₁ =
        ∫ z in Set.univ.pi fun _ ↦ Set.Icc (-(depthLogCharge L vK K ^ p0))
            (depthLogCharge L vK K ^ p0),
          berezin (Pi.basisFun ℂ ((ChamberSite (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))) ×
              (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
            (WeightedEven.val _ 1 (chamberLevelZeroDensity ρ (depthMass L mbar K)
              (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
              (Real.exp (-depthLogCharge L vK K))
              (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) εv₀ (μ 0 : ℂ)
              (connectedPolymers (L * chamberFlowSide L m T K 0)) 𝔓₀
              (linkTransport hT (chamberBlockField L S 0 bE A z)) C₀))
          ∂(Measure.pi fun _ : (Fin 3 → ZMod S) × κb ⊕ NoncentralFace (Fin 3) L S ↦
            ProbabilityTheory.gaussianReal 0 1) := by
  intro κd hκd1 hκd2 ε hε hεbar hα p0
  have hL5 : 5 ≤ L := le_trans (by norm_num) hL8
  have hL13 : 13 ≤ L := le_trans (by norm_num) hL8
  have hL1 : 1 < L := by omega
  filter_upwards
    [exists_chargeCeiling_chamberTerminalDensity_levelZeroStepOf_eq_of_external
      hρ hρ1 L hL hL8 hL2400 hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα,
    Filter.eventually_map.1
      (exists_pow_chargeCeiling_berezin_chamberInputDensity_eq_setIntegral_levelZeroOf_externalField
        (κb := κb) (G := Unit) hρ hρ1 L hL hL5 hε hεbar bE hα0 p0)] with m H1m H2m
  obtain ⟨ē₁, hē₁, H1⟩ := H1m p0
  obtain ⟨ē₂, hē₂, H2⟩ := @H2m ⟨pow_ne_zero m (NeZero.ne L)⟩
  refine ⟨min ē₁ ē₂, lt_min hē₁ hē₂, fun r T K vK mbar hvK hr hscale h31 hTs hKs hmbar hstop Z hZ μ
      hμ
    ht h ↦ ?_⟩
  intro εv₀ 𝔓₀ 𝔓' C' hC' C₁ hC C₀ hC₀ h𝔓 S _ hS hT A hA
  subst hC₀
  have hp : Fact (0 < depthLogCharge L vK K ^ p0) := ⟨Real.rpow_pos_of_pos h.2.1 _⟩
  have he : 0 < Real.exp (-depthLogCharge L vK K) := Real.exp_pos _
  have hw₁ : 0 < Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4 :=
    div_pos (Real.rpow_pos_of_pos he _) four_pos
  have hw₂ : 0 < Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4 :=
    div_pos (Real.rpow_pos_of_pos he _) four_pos
  have hl : Fact (∀ g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
      (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      0 < activityLegWeight (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4) (ofLex g).1) :=
    ⟨fun _ ↦ activityLegWeight_pos hw₁ hw₂ _⟩
  have hl' : Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48)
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
  have hf : Fact (∀ g : ActivityLeg (L * L ^ 0 * (L ^ m * chamberFlowSide L m T K 0))
      (L * L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      0 < (activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) *
        Real.exp (-depthLogCharge L vK K)) ^ (-1 / 4 : ℝ))
        (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ^
          (-1 / 4 + ε)) (ofLex g).1).toNNReal) :=
    fact_activityLegWeight_pos (mul_pos (Real.rpow_pos_of_pos
      (Nat.cast_pos.2 (NeZero.pos L)) _) he)
  have hf' := chamberFlowSpace.fact_weight_pos L m T K vK ε 0
  have he0 : Real.exp (-depthLogCharge L vK K) ≤ ē₂ := by
    have h0le := exp_neg_depthLogCharge_le_of_le_stopLevel (m := m) (r := r) (T := T) (K := K)
      (vK := vK) hL1.le (Nat.zero_le (stopLevel L m r T K vK))
    rw [Nat.sub_zero] at h0le
    exact h0le.trans (hstop.trans (min_le_right _ _))
  obtain ⟨-, HEB⟩ := H2 _ he he0
  have hK13 : 13 ≤ chamberFlowSide L m T K 0 := by
    have hexp : T + (K - 0) - m - 1 ≠ 0 := by omega
    exact hL13.trans (le_self_pow (by omega) hexp)
  have hμ0 : 0 < depthMass L mbar K := depthMass_pos hL1 hmbar K
  have hμ1 : depthMass L mbar K ≤ 1 :=
    (depthMass_le_one_div_pow_of_succ_le hL1 hmbar (j := 0) h.2.2.1).trans
      ((div_le_one (by exact_mod_cast pow_pos (NeZero.pos L) _)).2
        (by exact_mod_cast Nat.one_le_pow _ _ (NeZero.pos L)))
  have hanti : ∀ i, chamberGammaFive * chamberGamma i * chamberGammaFive = -chamberGamma i :=
    fun i ↦ by
      rw [chamberGammaFive_mul_chamberGamma, Matrix.neg_mul, Matrix.mul_assoc,
        chamberGammaFive_mul_self, Matrix.mul_one]
  have hm : ‖(μ 0 : ℂ)‖ ≤ 8 * Real.exp (-depthLogCharge L vK K) ^ (3 / 4 - 8 * ε) := by
    have h0 := hμ 0 ht
    rw [Nat.sub_zero] at h0
    rw [Complex.norm_real, Real.norm_eq_abs]
    linarith [Real.rpow_nonneg he.le (3 / 4 - 8 * ε)]
  have hp0eq : depthLogCharge L vK K ^ p0 =
      (-Real.log (Real.exp (-depthLogCharge L vK K))) ^ p0 := by
    rw [Real.log_exp, neg_neg]
  let lblk : (Fin 3 → ZMod (L ^ m * chamberFlowSide L m T K 0)) × κb ⊕
      NoncentralFace (Fin 3) L (L ^ m * chamberFlowSide L m T K 0) →
        Fin 3 → ZMod (L * chamberFlowSide L m T K 0) :=
    fun Υ ↦ cubeIndex (L ^ m) (L * chamberFlowSide L m T K 0)
      (sliceBasisPoints_nonempty (L := L) Υ).choose
  have hlblk : ∀ Υ, ∃ x ∈ sliceBasisSites L (L ^ m * chamberFlowSide L m T K 0) Υ,
      cubeIndex (L ^ m) (L * chamberFlowSide L m T K 0) x = lblk Υ :=
    fun Υ ↦ ⟨_, sliceBasisPoints_subset_sliceBasisSites Υ
      (sliceBasisPoints_nonempty (L := L) Υ).choose_spec, rfl⟩
  have HE := (HEB (chamberFlowSide L m T K 0) (Z 0)
    (by rw [Real.log_exp, neg_neg]; exact hZ 0 ht h) hK13 (depthMass L mbar K) hμ0 hμ1
    (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))
    (fun _ ↦ by rw [exp_I_mul_ofReal_mul_ofReal_pi_div he.ne']; norm_num)
    chamberGammaFive isHermitian_chamberGammaFive chamberGammaFive_mul_self hanti α hα0 εv₀
    (μ 0 : ℂ) hm 𝔓₀ (depthLogCharge L vK K ^ p0) hp0eq (by ring)
    (fun _ ↦ mem_connectedPolymers)
    (fun g : ActivityLeg (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
        (L ^ 0 * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
      activityLegWeight (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK K) ^ (-1 / 4 + ε) / 4) (ofLex g).1)
    (fun _ ↦ rfl) lblk hlblk 0
    (fun x ↦ cubeIndex (L * L ^ 0 * L ^ m) (chamberFlowSide L m T K 0) x.1) S hS hT A C' hA
    hC').2
  have S1 := H1 r T K vK mbar hvK hr hscale h31 hTs hKs hmbar (hstop.trans (min_le_left _ _)) Z hZ
      μ hμ
    ht h ((L : ℝ) * depthMass L mbar K)
    ((L : ℝ) ^ (-(1 / 2) : ℝ) •
      fun _ : Set.powersetCard (Fin 3) 1 ↦ Real.pi / Real.exp (-depthLogCharge L vK K))
    ((L : ℂ) ^ 3 * (εv₀ + (sliceBoxEnergy (Fin 3) L κb (L ^ m * chamberFlowSide L m T K 0)
      (depthLogCharge L vK K ^ p0) : ℂ))) ((L : ℂ) * (μ 0 : ℂ))
    (fun (Y : Finset (Fin 3 → ZMod (chamberFlowSide L m T K 0)))
        (C'' : LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (L ^ m * chamberFlowSide L m T K 0)))
          (Fin 3) → ℂ) ↦
      ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K 0) with
          X.image (torusCoarse L (chamberFlowSide L m T K 0)) = Y,
        (𝔓₀ X (connectionScale L (L ^ 0) (L ^ m * chamberFlowSide L m T K 0) (C'', 0)).1 +
          externalDeterminant (chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K 0) 0
            (depthMass L mbar K) (Real.exp (-depthLogCharge L vK K))
            (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))) X
            (connectionScale L (L ^ 0) (L ^ m * chamberFlowSide L m T K 0) (C'', 0)).1))
    𝔓' C' hC' C₁ hC h𝔓 (linkTransport hS A) hA
    (fun Y ζ ↦ by apply levelZeroStepActivityOf_mem_even)
  refine (S1.symm.trans ?_).trans HE
  apply chamberTerminalDensity_congr_of_apply_eq
  · rfl
  · intro X
    simp only [reblockFamily_algebraMap, one_div]

/-- WEAKER than the print, said first: (1) the frame of
`exists_chargeCeiling_chamberFlowPairActivity_eq_castSide_of_rate` (an existential threshold on
`m`, one ceiling `ē` asked of `e_{k_*}`, the hypotheses of prop:rgfl-scales), with `0 < k_*` and
the non-degenerate level data of level `0`; the radius exponent `p₀` is bound BEFORE the
threshold on `m`; (2) the external family `𝔓'` of level `1` is a parameter tied to the step's
output family only by the equality of the sums at the two connections (`∑_X 𝔓'(X, 𝒞₁)` and the
sum over the polymers of `K'_0` of `chamberExternalStep 𝔓_0` at `𝒞'`), and the level-zero family
`𝔓_0` and vacuum `ε^v_0` are free; (3) the vacuum and the mass of level `1` are the step's outputs
`L³(ε^v_0 + δε_0^0)` and `L μ_0` (l.12730–12734); (4) the reference mass `L m̄_K` and the
character `L^{-1/2} π/e_0` are written as the step's output data; (5) "Its coupling maps are the
actual trajectory maps" (l.14184–14185) enters for the ACTIVITY only; (6) the print's `a^{[1]}`
and `a^{[0]}` (l.14051–14055) are not objects here: the statement is for every `𝒞' ∈ 𝔛_1` of the
output torus of the step, every connection `𝒞₁` of the native torus of level `1` whose transport
is `𝒞'`, and `𝒞₀ = 𝒞'_L` (the relation `(a^{[1]})_L = a^{[0]}`, l.14181–14183). NOT a REDUCTION:
its only premise on another object is the equality of the sums of the free family `𝔓'`.
GENERALISATION of
`exists_chargeCeiling_chamberTerminalDensity_flowPairOne_eq_setIntegral_levelZero`: the three
connections in place of the zero external connection.

**E6(b) at the trajectory's level-zero data at an external connection** (QED3.tex 31a47c5
eq:rgnl-integrated-step at `k = 0`, l.12710–12716, on `A' ∈ Dom_1` and `𝒞' ∈ 𝔛_1`,
l.12699–12701, with eq:rgnl-F-bound l.11822–11824 supplied; the first identity of the iteration
in the proof of thm:term-density, l.14172–14189, at `j = 0`): for every side `S = L^m K'_0` of
the tower and every field `A` on it with `A ∈ Dom_1`, the integrated density of level `1` of the
pair trajectory (activity `𝓔_1`, read on its native side) at `(A, 𝒞₁)` is the box integral,
radius `v̂_K^{p₀}`, for the standard Gaussian of the coordinates, of the counting Berezin
integral of the level-zero density at the trajectory's level-zero data at the block field
`A_0^min(A) + Sq_0 ζ` read on `L S`, at `𝒞₀`. Proof: the supply of the bound of `F`
(`exists_pow_chargeCeiling_berezin_chamberInputDensity_eq_setIntegral_levelZero_externalField`)
at `𝒞'`, then `exists_chargeCeiling_chamberTerminalDensity_levelZeroStep_eq_of_external` and
`chamberTerminalDensity_congr_of_apply_eq`.

HYPOTHESES ON `L`: `4 ^ 8 ≤ L` and `2400 ≤ L ^ (1/8 - 3/400)` beside the print's condition
`c_fl L^{−3/8+6/200} ≤ 1/16` (l.13377); they follow from it by arithmetic
(`four_pow_le_and_le_rpow_of_flowParameter`).
Lean proof: the instance of the family twin above at the torus's own sequence of photon
families, its premise by
`exists_chargeCeiling_forall_isWeakenedFluctuationFamily_weakenedBasisFluctuation`. -/
theorem exists_chargeCeiling_flowPairOne_eq_setIntegral_levelZero_of_external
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
      ∀ C' : LatticeLink (Fin 3 → ZMod (L * L ^ 0 *
          (L ^ m * chamberFlowSide L m T K 0))) (Fin 3) → ℂ,
        C' ∈ differenceDomain (ι := Fin 3) (L * L ^ 0)
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ^ (-1 + 2 * ε))
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ^ (-1 + 3 * ε)) →
      ∀ C₁ : LatticeLink (Fin 3 → ZMod (L ^ (0 + 1) *
          (L * (L ^ m * chamberFlowSide L m T K (0 + 1))))) (Fin 3) → ℂ,
        (∀ l, C₁ (LatticeLink.congr (siteCast (ι := Fin 3) (show L * L ^ 0 *
            (L ^ m * chamberFlowSide L m T K 0) =
              L ^ (0 + 1) * (L * (L ^ m * chamberFlowSide L m T K (0 + 1))) by
            rw [chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2]; ring)) (Equiv.refl (Fin 3)) l) =
          C' l) →
      ∀ C₀ : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))))
          (Fin 3) → ℂ,
        C₀ = (connectionScale L (L ^ 0) (L ^ m * chamberFlowSide L m T K 0) (C', 0)).1 →
      ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K (0 + 1)), 𝔓' X C₁ =
        ∑ Y ∈ connectedPolymers (chamberFlowSide L m T K 0),
          chamberExternalStep ρ L (L ^ m) (chamberFlowSide L m T K 0) 0 (depthMass L mbar K)
            (Real.exp (-depthLogCharge L vK K))
            (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))
            (connectedPolymers (L * chamberFlowSide L m T K 0)) 𝔓₀ Y C' →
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
            (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0 μ (0 + 1)).1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _))
          (linkTransport (by rw [chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2]; ring)
            (linkTransport hS A)) C₁ =
        ∫ z in Set.univ.pi fun _ ↦ Set.Icc (-(depthLogCharge L vK K ^ p0))
            (depthLogCharge L vK K ^ p0),
          berezin (Pi.basisFun ℂ ((ChamberSite (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))) ×
              (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
            (WeightedEven.val _ 1 (chamberLevelZeroDensity ρ (depthMass L mbar K)
              (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
              (Real.exp (-depthLogCharge L vK K))
              (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) εv₀ (μ 0 : ℂ)
              (connectedPolymers (L * chamberFlowSide L m T K 0)) 𝔓₀
              (linkTransport hT (chamberBlockField L S 0 bE A z)) C₀))
          ∂(Measure.pi fun _ : (Fin 3 → ZMod S) × κb ⊕ NoncentralFace (Fin 3) L S ↦
            ProbabilityTheory.gaussianReal 0 1) := by
  have hL1 : 1 < L := lt_of_lt_of_le (by norm_num) hL8
  intro κd hκd1 hκd2 ε hε hεbar hα p0
  filter_upwards
    [exists_chargeCeiling_flowPairOneOf_eq_setIntegral_levelZero_of_external
      hρ hρ1 L hL hL8 hL2400 hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα p0,
    exists_chargeCeiling_forall_isWeakenedFluctuationFamily_weakenedBasisFluctuation hL
      (le_trans (by norm_num) hL8) hα0 hα1 bE hε] with m HF HZ
  refine HF.elim fun ē₁ H1 ↦ (HZ p0).elim fun ē₂ H2 ↦ ⟨min ē₁ ē₂, lt_min H1.1 H2.1,
    fun r T K vK mbar hvK hr hscale h31 hTs hKs hmbar hstop μ hμ ht h ↦ ?_⟩
  have key := H1.2 r T K vK mbar hvK hr hscale h31 hTs hKs hmbar (hstop.trans (min_le_left _ _))
    (fun i ↦ weakenedBasisFluctuation (L ^ i) L (L ^ m) (L * chamberFlowSide L m T K i) (L ^ m)
      (chamberFlowSide L m T K i) i bE)
    (fun i hi hdat ↦ H2.2 T K vK i ((exp_neg_depthLogCharge_le_of_le_stopLevel hL1.le hi.le).trans
      (hstop.trans (min_le_right _ _))) hdat.2.1.le)
    μ hμ ht h
  rw [chamberFlowPairActivityOf_weakenedBasisFluctuation] at key
  exact key

/-- info:
'AbelianGauge.exists_chargeCeiling_flowPairOneOf_eq_setIntegral_levelZero_of_external'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_chargeCeiling_flowPairOneOf_eq_setIntegral_levelZero_of_external

/-- info:
'AbelianGauge.exists_chargeCeiling_flowPairOne_eq_setIntegral_levelZero_of_external'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_chargeCeiling_flowPairOne_eq_setIntegral_levelZero_of_external


end AbelianGauge

end LevelZeroTowerExternal

section NativeLevelZeroExternal

open Finset Filter Topology MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm EuclideanSpace

namespace AbelianGauge

open Extraction Polymer CubicalCell Parametrix ChamberDirac Localization SimpleGraph Matrix
  ExteriorAlgebra.WeightedEven

/-- The family twin of `exists_chargeCeiling_flowPairNative_one_eq_setIntegral_of_external`, said
first: its statement with a sequence `Z` of photon fluctuation families (one per level) in the place
of the torus's own `weakenedBasisFluctuation`, bound after the hypotheses on the scales with the
PREMISE that its member at each level `i < k_*` is a weakened photon fluctuation family at the radii
of the step (polydisc `M^{1/54}`, box `v̂_{K-i}^{p₀}`, charge `e_i`) when the level data are
non-degenerate; the trajectory objects at `Z` (`chamberFlowPairActivityOf`,
`chamberFlowPairProducedOf`, `chamberFlowPairVacuumOf`, `chamberActivityLogarithmOf` at `Z (j +
1)`). The print's lines are those of that statement (QED3.tex 31a47c5; the family:
eq:rgnl-weakened-photon l.11271–11276). Statement and proof are those of the statement that follows
under that substitution, with the family pieces in the place of the native ones (the family twin of
the level-zero integrated step above, `chamberFlowPairVacuumOf_one`,
`chamberFlowPairProducedOf_fst_one`); the statement that follows is its instance at the torus's own
sequence (`chamberFlowPairActivityOf_weakenedBasisFluctuation`), the premise by
`exists_chargeCeiling_forall_isWeakenedFluctuationFamily_weakenedBasisFluctuation`. NARROWER THAN
THE PRINT: the photon fluctuation family only. -/
theorem exists_chargeCeiling_flowPairNativeOf_one_eq_setIntegral_of_external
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
      (∀ X C, 𝔓 0 X C = 0) →
      ∀ (S : ℕ) [NeZero S] (hS : S = L ^ m * chamberFlowSide L m T K 0)
        (hS' : S = L * (L ^ m * chamberFlowSide L m T K (0 + 1)))
        (hT' : L * S = L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
        (A : LatticeLink (Fin 3 → ZMod S) (Fin 3) → ℝ),
      A ∈ chamberPhotonDomain L (0 + 1) S (L ^ (0 + 1)) rfl (L ^ m)
          (Real.exp (-depthLogCharge L vK (K - (0 + 1)))) ε α →
      ∀ (C₁ : LatticeLink (Fin 3 → ZMod (L ^ (0 + 1) *
          (L * (L ^ m * chamberFlowSide L m T K (0 + 1))))) (Fin 3) → ℂ)
        (C' : LatticeLink (Fin 3 → ZMod (L * L ^ 0 *
          (L ^ m * chamberFlowSide L m T K 0))) (Fin 3) → ℂ),
      (∀ l, C₁ (LatticeLink.congr (siteCast (ι := Fin 3) (show L * L ^ 0 *
          (L ^ m * chamberFlowSide L m T K 0) =
            L ^ (0 + 1) * (L * (L ^ m * chamberFlowSide L m T K (0 + 1))) by
          rw [← hS, hS']; ring)) (Equiv.refl (Fin 3)) l) = C' l) →
      C' ∈ differenceDomain (ι := Fin 3) (L * L ^ 0)
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ^ (-1 + 2 * ε))
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ^ (-1 + 3 * ε)) →
      ∀ C₀ : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))))
          (Fin 3) → ℂ,
      C₀ = (connectionScale L (L ^ 0) (L ^ m * chamberFlowSide L m T K 0) (C', 0)).1 →
      ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K (0 + 1)), 𝔓 (0 + 1) X C₁ =
        ∑ X ∈ connectedPolymers (chamberFlowSide L m T K 0),
          chamberExternalStep ρ L (L ^ m) (chamberFlowSide L m T K 0) 0 (depthMass L mbar K)
            (Real.exp (-depthLogCharge L vK K))
            (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))
            (connectedPolymers (L * chamberFlowSide L m T K 0)) (𝔓 0) X C' →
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
          (linkTransport hS' A) C₁ =
        ∫ z in Set.univ.pi fun _ ↦ Set.Icc (-(depthLogCharge L vK K ^ p0))
            (depthLogCharge L vK K ^ p0),
          berezin (Pi.basisFun ℂ ((ChamberSite (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))) ×
              (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
            (WeightedEven.val _ 1 (chamberLevelZeroDensity ρ (depthMass L mbar K)
              (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
              (Real.exp (-depthLogCharge L vK K))
              (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) (εIn : ℂ) (mIn : ℂ)
              (connectedPolymers (L * chamberFlowSide L m T K 0)) (fun _ _ ↦ 0)
              (linkTransport hT' (chamberBlockField L S 0 bE A z)) C₀))
          ∂(Measure.pi fun _ : (Fin 3 → ZMod S) × κb ⊕ NoncentralFace (Fin 3) L S ↦
            ProbabilityTheory.gaussianReal 0 1) := by
  have hL8 : 4 ^ 8 ≤ L := (four_pow_le_and_le_rpow_of_flowParameter hLfl).1
  have hL2400 := (four_pow_le_and_le_rpow_of_flowParameter hLfl).2
  have hL1 : 1 < L := by omega
  intro κd hκd1 hκd2 ε hε hεbar hα p0
  filter_upwards
    [exists_chargeCeiling_flowPairOneOf_eq_setIntegral_levelZero_of_external hρ hρ1 L hL
      hL8 hL2400 hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα p0] with m Hm
  obtain ⟨ē, hē, H⟩ := Hm
  refine ⟨ē, hē, fun r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop Z hZ mIn εIn hμ 𝔓 h𝔓 S _ hS
    hS' hT' A hA C₁ C' hC hC' C₀ hC₀ h𝔓C ↦ ?_⟩
  have hdat := chamberFlowSide_data_of_stopDepth_lt (le_trans (by norm_num) hL8) hL
    (zero_lt_one.trans_le hvK) hscale h31 hT hK
  have hk0 : 0 < stopLevel L m r T K vK := hdat.1
  have h0 := hdat.2.2.1 0 hk0
  have hlog : 0 < depthLogCharge L vK K :=
    (zero_lt_one.trans_le hvK).trans_le (le_depthLogCharge (L := L) NeZero.one_le _)
  have hsucc : (L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K) =
      Real.exp (-depthLogCharge L vK (K - (0 + 1))) := by
    have h := exp_neg_depthLogCharge_succ_mul_sqrt (vK := vK) (NeZero.pos L) (K - (0 + 1))
    rw [show K - (0 + 1) + 1 = K by omega] at h
    rw [← h, Real.sqrt_eq_rpow, mul_comm]
  have hc : ∀ (n₁ n₂ : ℕ)
      (h₁ : n₁ * (L ^ m * chamberFlowSide L m T K 0) =
        L ^ (0 + 1) * (L ^ m * chamberFlowSide L m T K 0))
      (h₂ : n₂ * (L ^ m * chamberFlowSide L m T K 0) =
        L ^ (0 + 1) * (L ^ m * chamberFlowSide L m T K 0)) (e : ℝ), n₁ = n₂ →
      chamberPhotonDomain L (0 + 1) (L ^ m * chamberFlowSide L m T K 0) n₁ h₁ (L ^ m) e ε α =
        chamberPhotonDomain L (0 + 1) (L ^ m * chamberFlowSide L m T K 0) n₂ h₂ (L ^ m) e ε α := by
    intro n₁ n₂ h₁ h₂ e h
    subst h
    rfl
  have hA0 : linkTransport hS A ∈ chamberPhotonDomain L (0 + 1)
      (L ^ m * chamberFlowSide L m T K 0) (L ^ (0 + 1)) rfl (L ^ m)
      (Real.exp (-depthLogCharge L vK (K - (0 + 1)))) ε α := by
    subst hS
    rw [linkTransport_self]
    exact hA
  have hA' : linkTransport hS A ∈ chamberPhotonDomain L (0 + 1)
      (L ^ m * chamberFlowSide L m T K 0) (L * L ^ 0) (by ring) (L ^ m)
      ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ε α := by
    have hce := hc (L ^ (0 + 1)) (L * L ^ 0) rfl (by ring)
      (Real.exp (-depthLogCharge L vK (K - (0 + 1)))) (by ring)
    rw [hsucc, ← hce]
    exact hA0
  have h𝔓0 : 𝔓 0 = fun _ _ ↦ 0 := funext fun X ↦ funext fun C ↦ h𝔓 X C
  rw [h𝔓0] at h𝔓C
  have HL := H r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop Z hZ
    (fun n ↦ (chamberFlowPairProducedOf ρ L m T K vK ε α κd mbar p0 Z mIn n).1) hμ hk0
    ⟨hL1, hlog, h0.1, h0.2⟩ (εIn : ℂ) (fun _ _ ↦ 0) (𝔓 (0 + 1)) C' hC' C₁ hC C₀ hC₀ h𝔓C
    S hS hT' A hA'
  have hcongr : ∀ (μ₁ μ₂ : ℝ) (χ₁ χ₂ : Set.powersetCard (Fin 3) 1 → ℝ) (v₁ v₂ m₁ m₂ : ℂ)
      (X₁ X₂ : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (0 + 1))))
        (Fin 3) → ℝ),
      μ₁ = μ₂ → χ₁ = χ₂ → v₁ = v₂ → m₁ = m₂ → X₁ = X₂ →
      chamberTerminalDensity ρ μ₁ L (0 + 1)
          (L * (L ^ m * chamberFlowSide L m T K (0 + 1))) (L ^ (0 + 1) * L ^ m) rfl
          (fun x ↦ cubeIndex (L ^ (0 + 1) * L ^ m) (L * chamberFlowSide L m T K (0 + 1)) x.1)
          (Real.exp (-depthLogCharge L vK (K - (0 + 1)))) α χ₁ v₁ m₁
          (connectedPolymers (L * chamberFlowSide L m T K (0 + 1))) (𝔓 (0 + 1))
          (extendFamily _ (chamberFlowPairActivityOf ρ L m T K vK ε α κd mbar p0 Z
            (fun n ↦ (chamberFlowPairProducedOf ρ L m T K vK ε α κd mbar p0 Z mIn n).1)
            (0 + 1)).1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _)) X₁ C₁ =
        chamberTerminalDensity ρ μ₂ L (0 + 1)
          (L * (L ^ m * chamberFlowSide L m T K (0 + 1))) (L ^ (0 + 1) * L ^ m) rfl
          (fun x ↦ cubeIndex (L ^ (0 + 1) * L ^ m) (L * chamberFlowSide L m T K (0 + 1)) x.1)
          (Real.exp (-depthLogCharge L vK (K - (0 + 1)))) α χ₂ v₂ m₂
          (connectedPolymers (L * chamberFlowSide L m T K (0 + 1))) (𝔓 (0 + 1))
          (extendFamily _ (chamberFlowPairActivityOf ρ L m T K vK ε α κd mbar p0 Z
            (fun n ↦ (chamberFlowPairProducedOf ρ L m T K vK ε α κd mbar p0 Z mIn n).1)
            (0 + 1)).1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _)) X₂ C₁ := by
    intro μ₁ μ₂ χ₁ χ₂ v₁ v₂ m₁ m₂ X₁ X₂ h1 h2 h3 h4 h5
    subst h1 h2 h3 h4 h5
    rfl
  have e1 : (L : ℝ) ^ (0 + 1) * depthMass L mbar K = (L : ℝ) * depthMass L mbar K := by ring
  have e2 : (fun _ : Set.powersetCard (Fin 3) 1 ↦
      Real.pi / Real.exp (-depthLogCharge L vK (K - (0 + 1)))) =
      (L : ℝ) ^ (-(1 / 2) : ℝ) • fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K) := by
    funext I
    have h := pi_div_exp_neg_depthLogCharge_eq_rpow_mul (NeZero.pos L) vK (K - (0 + 1))
    rw [show K - (0 + 1) + 1 = K by omega] at h
    simp only [Pi.smul_apply, smul_eq_mul]
    exact h
  have e3 : (chamberFlowPairVacuumOf ρ L m T K vK ε α κd mbar p0 Z mIn εIn (0 + 1) : ℂ) =
      (L : ℂ) ^ 3 * ((εIn : ℂ) + (sliceBoxEnergy (Fin 3) L κb (L ^ m * chamberFlowSide L m T K 0)
        (depthLogCharge L vK K ^ p0) : ℂ)) := by
    exact_mod_cast chamberFlowPairVacuumOf_one ρ L m T K vK ε α κd mbar p0 Z mIn εIn
  have e4 : ((chamberFlowPairProducedOf ρ L m T K vK ε α κd mbar p0 Z mIn (0 + 1)).1 : ℂ) =
      (L : ℂ) * (mIn : ℂ) := by
    exact_mod_cast chamberFlowPairProducedOf_fst_one ρ L m T K vK ε α κd mbar p0 Z mIn
  refine Eq.trans ?_ HL
  exact hcongr _ _ _ _ _ _ _ _ _ _ e1 e2 e3 e4 (linkTransport_linkTransport hS _ A).symm

/-- REDUCTION on the external-sum identity of level one (named first: `∑_{X ∈ 𝒫_1} 𝔓_1(X, 𝒞₁)`
equals the sum over the polymers of `K'_0` of `chamberExternalStep 𝔓_0` at `𝒞'`, the external
family that the level-zero step outputs, eq:rgnl-external-scalar-map l.12659–12663; for the
accumulated family of the flow it is
`sum_accumulatedDeterminant_flow_succ_eq_sum_chamberExternalStep` at `i = 0`). WEAKER THAN THE
PRINT, said first: the external family of level one is a member of a parameter family tied only
by that identity, with the print's `𝔓_0 = 0` (l.13520) a hypothesis; the external field of the
print (l.14051–14055) enters through the connection `𝒞₁` of level `1`, its transport `𝒞'` to the
output torus of the level-zero step, asked in `𝔛_1` on that torus (at the charge
`L^{1/2} e_0 = e_1`), and `𝒞₀ = 𝒞'_L`; the masses and vacua are the produced ones from
`(m_in, ε_in^v)`, with the window `|m_i| ≤ e_i^{3/4-8ε}` below the stop a PREMISE; the side
equations `S = L^m K'_0`, `S = L (L^m K'_1)` and `L S = L^0 (L (L^m K'_0))` are binders; the
frame is that of `exists_chargeCeiling_chamberTerminalDensity_flowPairNative_one_eq_setIntegral`
(`p₀` fixed before the threshold on `m`, a ceiling `ē` asked of `e_{k_*}`, the hypotheses of
prop:rgfl-scales). GENERALISATION of that statement: the three connections in place of the zero
external connection.

**The level-zero integrated step onto the native density of level one at an external
connection** (QED3.tex 31a47c5 thm:term-density, proof l.14172–14189 at `j = 0`: "Its external
connection has the required scaling because `(a^{[j+1]})_L = a^{[j]}`"): for every field
`A ∈ Dom_1` on a torus `S` presented as the side `L^m K'_0` of the level-zero step, the native
density of level one (the produced vacuum `ε^v_1` and mass `m_1`, the family `𝔓_1` and the pair
activity `𝓔_1`) at `(A, 𝒞₁)` equals the box integral, with radius `v̂_K^{p₀}`, of the Berezin
integral of the level-zero density at `(m̄_K, e_0, π/e_0, ε_in^v, m_in)`, the connected polymers
and the zero family, at `A_0^min(A) + Sq_0 ζ` and `𝒞₀`. Proof:
`exists_chargeCeiling_flowPairOne_eq_setIntegral_levelZero_of_external` at `ε^v_0 = ε_in^v`,
`𝔓_0 = 0`, `𝔓' = 𝔓_1`, then the slots as at the zero connection (`chamberFlowPairVacuum_one`,
`chamberFlowPairProduced_fst_one`, `pi_div_exp_neg_depthLogCharge_eq_rpow_mul`). HYPOTHESES ON
`L`: odd, and the print's condition `c_fl L^{-3/8+6/200} ≤ 1/16` (l.13377) alone
(`four_pow_le_and_le_rpow_of_flowParameter`).
Lean proof: the instance of the family twin above at the torus's own sequence of photon
families, its premise by
`exists_chargeCeiling_forall_isWeakenedFluctuationFamily_weakenedBasisFluctuation`. -/
theorem exists_chargeCeiling_flowPairNative_one_eq_setIntegral_of_external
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
      ∀ mIn εIn : ℝ, (∀ i < stopLevel L m r T K vK,
        |(chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn i).1| ≤
          Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε)) →
      ∀ 𝔓 : ∀ i : ℕ, Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K i)) →
          (LatticeLink (Fin 3 → ZMod (L ^ i * (L * (L ^ m * chamberFlowSide L m T K i))))
            (Fin 3) → ℂ) → ℂ,
      (∀ X C, 𝔓 0 X C = 0) →
      ∀ (S : ℕ) [NeZero S] (hS : S = L ^ m * chamberFlowSide L m T K 0)
        (hS' : S = L * (L ^ m * chamberFlowSide L m T K (0 + 1)))
        (hT' : L * S = L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
        (A : LatticeLink (Fin 3 → ZMod S) (Fin 3) → ℝ),
      A ∈ chamberPhotonDomain L (0 + 1) S (L ^ (0 + 1)) rfl (L ^ m)
          (Real.exp (-depthLogCharge L vK (K - (0 + 1)))) ε α →
      ∀ (C₁ : LatticeLink (Fin 3 → ZMod (L ^ (0 + 1) *
          (L * (L ^ m * chamberFlowSide L m T K (0 + 1))))) (Fin 3) → ℂ)
        (C' : LatticeLink (Fin 3 → ZMod (L * L ^ 0 *
          (L ^ m * chamberFlowSide L m T K 0))) (Fin 3) → ℂ),
      (∀ l, C₁ (LatticeLink.congr (siteCast (ι := Fin 3) (show L * L ^ 0 *
          (L ^ m * chamberFlowSide L m T K 0) =
            L ^ (0 + 1) * (L * (L ^ m * chamberFlowSide L m T K (0 + 1))) by
          rw [← hS, hS']; ring)) (Equiv.refl (Fin 3)) l) = C' l) →
      C' ∈ differenceDomain (ι := Fin 3) (L * L ^ 0)
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ^ (-1 + 2 * ε))
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK K)) ^ (-1 + 3 * ε)) →
      ∀ C₀ : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))))
          (Fin 3) → ℂ,
      C₀ = (connectionScale L (L ^ 0) (L ^ m * chamberFlowSide L m T K 0) (C', 0)).1 →
      ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K (0 + 1)), 𝔓 (0 + 1) X C₁ =
        ∑ X ∈ connectedPolymers (chamberFlowSide L m T K 0),
          chamberExternalStep ρ L (L ^ m) (chamberFlowSide L m T K 0) 0 (depthMass L mbar K)
            (Real.exp (-depthLogCharge L vK K))
            (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))
            (connectedPolymers (L * chamberFlowSide L m T K 0)) (𝔓 0) X C' →
      chamberTerminalDensity ρ ((L : ℝ) ^ (0 + 1) * depthMass L mbar K) L (0 + 1)
          (L * (L ^ m * chamberFlowSide L m T K (0 + 1))) (L ^ (0 + 1) * L ^ m) rfl
          (fun x ↦ cubeIndex (L ^ (0 + 1) * L ^ m) (L * chamberFlowSide L m T K (0 + 1)) x.1)
          (Real.exp (-depthLogCharge L vK (K - (0 + 1)))) α
          (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (0 + 1))))
          (chamberFlowPairVacuum ρ L m T K vK ε α κd bE mbar p0 mIn εIn (0 + 1) : ℂ)
          ((chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn (0 + 1)).1 : ℂ)
          (connectedPolymers (L * chamberFlowSide L m T K (0 + 1))) (𝔓 (0 + 1))
          (extendFamily _ (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0
            (fun n ↦ (chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn n).1)
            (0 + 1)).1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _))
          (linkTransport hS' A) C₁ =
        ∫ z in Set.univ.pi fun _ ↦ Set.Icc (-(depthLogCharge L vK K ^ p0))
            (depthLogCharge L vK K ^ p0),
          berezin (Pi.basisFun ℂ ((ChamberSite (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))) ×
              (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
            (WeightedEven.val _ 1 (chamberLevelZeroDensity ρ (depthMass L mbar K)
              (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
              (Real.exp (-depthLogCharge L vK K))
              (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) (εIn : ℂ) (mIn : ℂ)
              (connectedPolymers (L * chamberFlowSide L m T K 0)) (fun _ _ ↦ 0)
              (linkTransport hT' (chamberBlockField L S 0 bE A z)) C₀))
          ∂(Measure.pi fun _ : (Fin 3 → ZMod S) × κb ⊕ NoncentralFace (Fin 3) L S ↦
            ProbabilityTheory.gaussianReal 0 1) := by
  have hL8 : 4 ^ 8 ≤ L := (four_pow_le_and_le_rpow_of_flowParameter hLfl).1
  have hL1 : 1 < L := lt_of_lt_of_le (by norm_num) hL8
  intro κd hκd1 hκd2 ε hε hεbar hα p0
  filter_upwards
    [exists_chargeCeiling_flowPairNativeOf_one_eq_setIntegral_of_external
      hρ hρ1 L hL hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα p0,
    exists_chargeCeiling_forall_isWeakenedFluctuationFamily_weakenedBasisFluctuation hL
      (le_trans (by norm_num) hL8) hα0 hα1 bE hε] with m HF HZ
  refine HF.elim fun ē₁ H1 ↦ (HZ p0).elim fun ē₂ H2 ↦ ⟨min ē₁ ē₂, lt_min H1.1 H2.1,
    fun r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop mIn εIn hμ 𝔓 h𝔓 ↦ ?_⟩
  have key := H1.2 r T K vK mbar hvK hr hscale h31 hT hK hmbar (hstop.trans (min_le_left _ _))
    (fun i ↦ weakenedBasisFluctuation (L ^ i) L (L ^ m) (L * chamberFlowSide L m T K i) (L ^ m)
      (chamberFlowSide L m T K i) i bE)
    (fun i hi hdat ↦ H2.2 T K vK i ((exp_neg_depthLogCharge_le_of_le_stopLevel hL1.le hi.le).trans
      (hstop.trans (min_le_right _ _))) hdat.2.1.le)
    mIn εIn (fun i hi ↦ by rw [chamberFlowPairProducedOf_weakenedBasisFluctuation]; exact hμ i hi)
    𝔓 h𝔓
  simp only [chamberFlowPairProducedOf_weakenedBasisFluctuation,
    chamberFlowPairVacuumOf_weakenedBasisFluctuation,
    chamberFlowPairActivityOf_weakenedBasisFluctuation] at key
  exact key

/-- info:
'AbelianGauge.exists_chargeCeiling_flowPairNativeOf_one_eq_setIntegral_of_external'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_chargeCeiling_flowPairNativeOf_one_eq_setIntegral_of_external

/-- info:
'AbelianGauge.exists_chargeCeiling_flowPairNative_one_eq_setIntegral_of_external'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_chargeCeiling_flowPairNative_one_eq_setIntegral_of_external


end AbelianGauge

end NativeLevelZeroExternal
