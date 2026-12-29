/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairNativeStep
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FamilyTrajectoryOutputActivity
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FamilyTrajectoryIntegratedStep
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FamilyTrajectoryProducedMasses
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairNativeStepExternal

/-!
# The native step of the tower at a sequence of photon fluctuation families

The step of the tower identity at a level `j + 1 ≥ 1` of the produced trajectory (QED3.tex 31a47c5
thm:term-density, proof l.14179–14186: 'its coupling maps are the actual trajectory maps, and its
vacuum includes the box normalization'; eq:rgfl-slot-recursion l.13536–13540,
eq:rgfl-coupling-recursion
l.13528–13531), at a sequence of photon fluctuation families (eq:rgnl-weakened-photon,
l.11271–11273) in the place of the torus's own `weakenedBasisFluctuation`: the twin of
`exists_chargeCeiling_chamberTerminalDensity_flowPairNative_succ_eq_setIntegral`
(ChamberFlowPairNativeStep), at the produced masses and vacua at the sequence
(`chamberFlowPairProducedOf`, `chamberFlowPairVacuumOf`), with the premise of the r47 continuation
at each level below the stop. NARROWER THAN THE PRINT: the photon fluctuation family only. Nothing
here is a claim about a mass gap.

## References

* QED3.tex 31a47c5: l.11271–11273, l.13528–13540, l.14179–14186.

## Main results (the twin, with its source)

* `exists_chargeCeiling_chamberTerminalDensity_flowPairNativeOf_succ_eq_setIntegral`
  (source in ChamberFlowPairNativeStep.lean).
-/

@[expose] public section

noncomputable section

namespace AbelianGauge

section

open Finset Filter Topology MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm EuclideanSpace
open Extraction Polymer CubicalCell Parametrix ChamberDirac Localization SimpleGraph Matrix
  ExteriorAlgebra.WeightedEven

/-- The twin of `exists_chargeCeiling_chamberTerminalDensity_flowPairNative_succ_eq_setIntegral`
(ChamberFlowPairNativeStep.lean) at a photon fluctuation family: its statement with a family `Z` of
box coordinates and photon parameters in the place of the torus's own `weakenedBasisFluctuation`;
the sequence `Z` of families (one per level) is bound INSIDE the statement after the hypotheses of
the source on the scales, with the PREMISE (as in the r47 continuation
`exists_chargeCeiling_norm_chamberFlowPairActivityOf_le_of_rate`) that its member at each level `i <
k_*` is a weakened photon fluctuation family at the radii of the step (polydisc `M^{1/54}`, box
`(log e_i^{-1})^{p₀}`, charge `e_i`) when the level data are non-degenerate; the trajectory is
`chamberFlowPairActivityOf` at `Z`, and the step at level `j + 1` reads the member `Z (j + 1)`. The
print's lines are those of the source. The statement is the source's text under that substitution;
the proof is its case at the zero external connection of
`exists_chargeCeiling_flowPairNativeOf_succ_eq_setIntegral_of_external`. -/
theorem exists_chargeCeiling_chamberTerminalDensity_flowPairNativeOf_succ_eq_setIntegral
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (L : ℕ) [NeZero L] (hL : Odd L) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) {κb : Type} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (hbE : IsReflectionEigenbasis bE)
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
      ∀ mIn εIn : ℝ, (∀ i < stopLevel L m r T K vK,
        |(chamberFlowPairProducedOf ρ L m T K vK ε α κd mbar p0 Z mIn i).1| ≤
          Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε)) →
      ∀ 𝔓 : ∀ i : ℕ, Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K i)) →
          (LatticeLink (Fin 3 → ZMod (L ^ i * (L * (L ^ m * chamberFlowSide L m T K i))))
            (Fin 3) → ℂ) → ℂ,
      (∀ i X, 𝔓 i X 0 = 0) →
      ∀ j, j + 2 ≤ stopLevel L m r T K vK →
      ∀ (S : ℕ) [NeZero S] (hS : S = L ^ m * chamberFlowSide L m T K (j + 1))
        (hS' : S = L * (L ^ m * chamberFlowSide L m T K (j + 1 + 1)))
        (B : LatticeLink (Fin 3 → ZMod S) (Fin 3) → ℝ),
      B ∈ chamberPhotonDomain L (j + 1 + 1) S (L ^ (j + 1 + 1)) rfl (L ^ m)
          (Real.exp (-depthLogCharge L vK (K - (j + 1 + 1)))) ε α →
      chamberTerminalDensity ρ ((L : ℝ) ^ (j + 1 + 1) * depthMass L mbar K) L (j + 1 + 1)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1 + 1))) (L ^ (j + 1 + 1) * L ^ m) rfl
          (fun x ↦ cubeIndex (L ^ (j + 1 + 1) * L ^ m) (L * chamberFlowSide L m T K (j + 1 + 1))
            x.1)
          (Real.exp (-depthLogCharge L vK (K - (j + 1 + 1)))) α
          (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1 + 1))))
          (chamberFlowPairVacuumOf ρ L m T K vK ε α κd mbar p0 Z mIn εIn (j + 1 + 1) : ℂ)
          ((chamberFlowPairProducedOf ρ L m T K vK ε α κd mbar p0 Z mIn (j + 1 + 1)).1 : ℂ)
          (connectedPolymers (L * chamberFlowSide L m T K (j + 1 + 1))) (𝔓 (j + 1 + 1))
          (extendFamily _ (chamberFlowPairActivityOf ρ L m T K vK ε α κd mbar p0 Z
            (fun n ↦ (chamberFlowPairProducedOf ρ L m T K vK ε α κd mbar p0 Z mIn n).1)
            (j + 1 + 1)).1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _))
          (linkTransport hS' B) 0 =
        ∫ ζ in Set.univ.pi fun _ ↦ Set.Icc (-(depthLogCharge L vK (K - (j + 1)) ^ p0))
            (depthLogCharge L vK (K - (j + 1)) ^ p0),
          chamberTerminalDensity ρ ((L : ℝ) ^ (j + 1) * depthMass L mbar K) L (j + 1)
            (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (L ^ (j + 1) * L ^ m) rfl
            (fun x ↦ cubeIndex (L ^ (j + 1) * L ^ m) (L * chamberFlowSide L m T K (j + 1)) x.1)
            (Real.exp (-depthLogCharge L vK (K - (j + 1)))) α
            (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1))))
            (chamberFlowPairVacuumOf ρ L m T K vK ε α κd mbar p0 Z mIn εIn (j + 1) : ℂ)
            ((chamberFlowPairProducedOf ρ L m T K vK ε α κd mbar p0 Z mIn (j + 1)).1 : ℂ)
            (connectedPolymers (L * chamberFlowSide L m T K (j + 1))) (𝔓 (j + 1))
            (extendFamily _ (chamberFlowPairActivityOf ρ L m T K vK ε α κd mbar p0 Z
              (fun n ↦ (chamberFlowPairProducedOf ρ L m T K vK ε α κd mbar p0 Z mIn n).1)
              (j + 1)).1.1)
            (extendFamily_mem_even_of_mem_chamberActivitySpace
              (chamberRealActivitySpace.val_mem_chamberActivitySpace _))
            (chamberBlockField L (L ^ m * chamberFlowSide L m T K (j + 1)) (j + 1) bE
              (linkTransport hS B) ζ) 0
          ∂(Measure.pi fun _ ↦ gaussianReal 0 1) := by
  intro κd hκd1 hκd2 ε hε hεbar hα
  filter_upwards [exists_chargeCeiling_flowPairNativeOf_succ_eq_setIntegral_of_external hρ hρ1 L
    hL hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα] with m HF
  intro p0
  refine (HF p0).elim fun ē H ↦ ⟨ē, H.1, fun r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop Z
    hZ mIn εIn hμ 𝔓 h𝔓 j hj S _ hS hS' B hB ↦ H.2 r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop
    Z hZ mIn εIn hμ 𝔓 j hj S hS hS' B hB 0 0 (fun _ ↦ rfl)
    (zero_mem_differenceDomain_chamber (mul_pos (Real.rpow_pos_of_pos
      (Nat.cast_pos.2 (NeZero.pos L)) _) (Real.exp_pos _)))
    0 (by funext l; simp only [connectionScale, Pi.zero_apply, mul_zero])
    (sum_eq_sum_chamberExternalStep_zero_of_forall _ _ _ _ (h𝔓 (j + 1)) _ (h𝔓 (j + 1 + 1)))⟩

end

end AbelianGauge
