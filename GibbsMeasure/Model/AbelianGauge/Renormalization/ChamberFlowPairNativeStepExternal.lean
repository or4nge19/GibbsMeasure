/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairNativeStep
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairIntegratedStepExternal
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairOutputActivityExternal
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairLevels
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepReblock
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberExternalTelescope
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FamilyTrajectoryProducedMasses

/-!
# The integrated step between two native densities of the trajectory at an external connection

QED3.tex 31a47c5 thm:term-density, proof l.14173–14186, with the external field of l.14051–14055
(`a^{[j]} ∈ 𝔛_j`, "Its external connection has the required scaling because
`(a^{[j+1]})_L = a^{[j]}`"): the identity between the native densities of two consecutive levels
`1 ≤ j + 1 < j + 2 ≤ k_*` of the pair trajectory at two external connections related by the
scaling, and the external sums of the accumulated family of the flow across one step.

* `AbelianGauge.sum_accumulatedDeterminant_flow_succ_eq_sum_chamberExternalStep`.
* `AbelianGauge.exists_chargeCeiling_flowPairNativeOf_succ_eq_setIntegral_of_external`.
* `AbelianGauge.exists_chargeCeiling_flowPairNative_succ_eq_setIntegral_of_external`.

## References

* QED3.tex 31a47c5: l.12659–12663, l.12835–12836, l.13377, l.13527–13540, l.14051–14055,
  l.14173–14186, l.17957–17962.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm EuclideanSpace

namespace AbelianGauge

open Extraction Polymer CubicalCell Parametrix ChamberDirac Localization SimpleGraph Matrix
  ExteriorAlgebra.WeightedEven

/-- **The external sums of the accumulated family of the flow across one step** (QED3.tex 31a47c5
eq:interacting-P-recursion l.17957–17962 with eq:rgnl-external-scalar-map l.12659–12663 and
l.12835–12836): when `K'_i = L K'_{i+1}` and the local determinant family of level `i` is
`chamberDeterminantTerm` at the data `(m₀, q, α_χ)`, for every connection `𝒞` of the level-`(i+1)`
torus, `∑_{Y ∈ 𝒫_{i+1}} 𝔓_{i+1}(Y, 𝒞)` is the sum over the polymers of `K'_i` of the external
family `chamberExternalStep 𝔓_i` of the step at the transport of `𝒞` to the output torus
`L L^i (L^m K'_i)`: both are `∑_{X ∈ 𝒫_i} (𝔓_i(X, 𝒞_L) + E_i^det(X, 𝒞_L))` (`sum_externalStep`,
`sum_chamberExternalStep_connectedPolymers`). `𝔓_i` is `Extraction.accumulatedDeterminant` at the
level family of the flow, as in `accumulatedDeterminant_flow_apply_zero`. -/
theorem sum_accumulatedDeterminant_flow_succ_eq_sum_chamberExternalStep (ρ : ℝ) (L m T K : ℕ)
    [NeZero L]
    (Ed : ∀ j, Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K j)) →
      (LatticeLink (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))) (Fin 3) →
        ℂ) → ℂ)
    (i : ℕ) (hi : chamberFlowSide L m T K i = L * chamberFlowSide L m T K (i + 1)) (m₀ q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (hEd : Ed i = chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K i) i m₀ q αχ)
    (C : LatticeLink (Fin 3 → ZMod (L ^ (i + 1) * (L * (L ^ m * chamberFlowSide L m T K (i + 1)))))
      (Fin 3) → ℂ) :
    ∑ Y ∈ connectedPolymers (L * chamberFlowSide L m T K (i + 1)),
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
          Ed (i + 1) Y C =
      ∑ Y ∈ connectedPolymers (chamberFlowSide L m T K i),
        chamberExternalStep ρ L (L ^ m) (chamberFlowSide L m T K i) i m₀ q αχ
          (connectedPolymers (L * chamberFlowSide L m T K i))
          (accumulatedDeterminant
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
            Ed i) Y
          (fun l ↦ C (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L i (L ^ m) hi))
            (Equiv.refl (Fin 3)) l)) := by
  have h𝒴 : ∀ X ∈ connectedPolymers (L * chamberFlowSide L m T K i),
      (if h : chamberFlowSide L m T K i = L * chamberFlowSide L m T K (i + 1) then
        (X.image (torusCoarse L (chamberFlowSide L m T K i))).map (siteCast h).toEmbedding
        else ∅) ∈ connectedPolymers (L * chamberFlowSide L m T K (i + 1)) := by
    intro X hX
    rw [dite_eq_left hi, mem_connectedPolymers_map_siteCast]
    exact image_connectedPolymers_subset L _ (Finset.mem_image_of_mem _ hX)
  rw [accumulatedDeterminant_succ, sum_externalStep _ _ _ _ _ h𝒴 C,
    sum_chamberExternalStep_connectedPolymers, ← sum_add_distrib]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  rw [dite_eq_left hi, hEd]

/-- The family twin of `exists_chargeCeiling_flowPairNative_succ_eq_setIntegral_of_external`, said
first: its statement with a sequence `Z` of photon fluctuation families (one per level) in the place
of the torus's own `weakenedBasisFluctuation`, bound after the hypotheses on the scales with the
PREMISE that its member at each level `i < k_*` is a weakened photon fluctuation family at the radii
of the step (polydisc `M^{1/54}`, box `v̂_{K-i}^{p₀}`, charge `e_i`) when the level data are
non-degenerate; the trajectory objects at `Z` (`chamberFlowPairActivityOf`,
`chamberFlowPairProducedOf`, `chamberFlowPairVacuumOf`, `chamberActivityLogarithmOf` at `Z (j +
1)`). The print's lines are those of that statement (QED3.tex 31a47c5; the family:
eq:rgnl-weakened-photon l.11271–11276). Statement and proof are those of the statement that follows
under that substitution, with the family pieces in the place of the native ones (the family twins of
the integrated step and of the output activity above,
`ofReal_mul_add_chamberMassExtraction_eq_chamberFlowPairProducedOf`,
`ofReal_pow_mul_add_chamberVacuumExtraction_eq_chamberFlowPairVacuumOf`); the statement that follows
is its instance at the torus's own sequence (`chamberFlowPairActivityOf_weakenedBasisFluctuation`),
the premise by `exists_chargeCeiling_forall_isWeakenedFluctuationFamily_weakenedBasisFluctuation`.
NARROWER THAN THE PRINT: the photon fluctuation family only. -/
theorem exists_chargeCeiling_flowPairNativeOf_succ_eq_setIntegral_of_external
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
      ∀ j, j + 2 ≤ stopLevel L m r T K vK →
      ∀ (S : ℕ) [NeZero S] (hS : S = L ^ m * chamberFlowSide L m T K (j + 1))
        (hS' : S = L * (L ^ m * chamberFlowSide L m T K (j + 1 + 1)))
        (B : LatticeLink (Fin 3 → ZMod S) (Fin 3) → ℝ),
      B ∈ chamberPhotonDomain L (j + 1 + 1) S (L ^ (j + 1 + 1)) rfl (L ^ m)
          (Real.exp (-depthLogCharge L vK (K - (j + 1 + 1)))) ε α →
      ∀ (C₂ : LatticeLink (Fin 3 → ZMod (L ^ (j + 1 + 1) *
          (L * (L ^ m * chamberFlowSide L m T K (j + 1 + 1))))) (Fin 3) → ℂ)
        (C' : LatticeLink (Fin 3 → ZMod (L * L ^ (j + 1) *
          (L ^ m * chamberFlowSide L m T K (j + 1)))) (Fin 3) → ℂ),
      (∀ l, C₂ (LatticeLink.congr (siteCast (ι := Fin 3) (show L * L ^ (j + 1) *
          (L ^ m * chamberFlowSide L m T K (j + 1)) =
            L ^ (j + 1 + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1 + 1))) by
          rw [← hS, hS']; ring)) (Equiv.refl (Fin 3)) l) = C' l) →
      C' ∈ differenceDomain (ι := Fin 3) (L * L ^ (j + 1))
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^ (-1 + 2 * ε))
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^ (-1 + 3 * ε)) →
      ∀ C₁ : LatticeLink (Fin 3 → ZMod (L ^ (j + 1) *
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))))) (Fin 3) → ℂ,
      C₁ = (connectionScale L (L ^ (j + 1)) (L ^ m * chamberFlowSide L m T K (j + 1)) (C', 0)).1 →
      ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K (j + 1 + 1)), 𝔓 (j + 1 + 1) X C₂ =
        ∑ X ∈ connectedPolymers (chamberFlowSide L m T K (j + 1)),
          chamberExternalStep ρ L (L ^ m) (chamberFlowSide L m T K (j + 1)) (j + 1)
            (depthMass L mbar K) (Real.exp (-depthLogCharge L vK (K - (j + 1))))
            (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1))))
            (connectedPolymers (L * chamberFlowSide L m T K (j + 1))) (𝔓 (j + 1)) X C' →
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
          (linkTransport hS' B) C₂ =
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
              (linkTransport hS B) ζ) C₁
          ∂(Measure.pi fun _ ↦ gaussianReal 0 1) := by
  have hL8 : 4 ^ 8 ≤ L := (four_pow_le_and_le_rpow_of_flowParameter hLfl).1
  have hL2400 := (four_pow_le_and_le_rpow_of_flowParameter hLfl).2
  have hL1 : 1 < L := by omega
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hχq : ∀ q : ℝ, q ≠ 0 → Complex.exp (Complex.I * q * ((Real.pi / q : ℝ) : ℂ)) = -1 := by
    intro q hq
    have hq' : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq
    have h2 : Complex.I * q * ((Real.pi / q : ℝ) : ℂ) = Real.pi * Complex.I := by
      rw [Complex.ofReal_div]
      calc Complex.I * q * ((Real.pi : ℂ) / q) = Real.pi * Complex.I * (q / q) := by ring
        _ = Real.pi * Complex.I := by rw [div_self hq', mul_one]
    rw [h2]
    exact Complex.exp_pi_mul_I
  intro κd hκd1 hκd2 ε hε hεbar hα
  filter_upwards
    [exists_chargeCeiling_terminalDensity_succ_eq_setIntegral_flowPairOf_of_external
      hρ hρ1 L hL hL8 hL2400 hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα,
    exists_chargeCeiling_chamberTerminalDensity_stepActivityOf_eq_of_external
      hρ hρ1.le L hL hL8 hL2400 hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα] with m H1m H2m
  intro p0
  obtain ⟨ē₁, hē₁, H1⟩ := H1m p0
  obtain ⟨ē₂, hē₂, H2⟩ := H2m p0
  refine ⟨min ē₁ ē₂, lt_min hē₁ hē₂, fun r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop
    Z hZ mIn εIn hμ 𝔓 j hj S _ hS hS' B hB C₂ C' hC hC' C₁ hC₁ h𝔓C ↦ ?_⟩
  have hdat := chamberFlowSide_data_of_stopDepth_lt (le_trans (by norm_num) hL8) hL
    (zero_lt_one.trans_le hvK) hscale h31 hT hK
  have hj1 := hdat.2.2.1 (j + 1) (by omega)
  have hK13 := (hdat.2.2.2 (j + 1) (by omega)).2
  have hlog : 0 < depthLogCharge L vK (K - (j + 1)) :=
    (zero_lt_one.trans_le hvK).trans_le (le_depthLogCharge (L := L) NeZero.one_le _)
  have hsucc : (L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1))) =
      Real.exp (-depthLogCharge L vK (K - (j + 1 + 1))) := by
    have h := exp_neg_depthLogCharge_succ_mul_sqrt (vK := vK) (NeZero.pos L) (K - (j + 1 + 1))
    rw [show K - (j + 1 + 1) + 1 = K - (j + 1) by omega] at h
    rw [← h, Real.sqrt_eq_rpow, mul_comm]
  have hc : ∀ (n₁ n₂ : ℕ)
      (h₁ : n₁ * (L ^ m * chamberFlowSide L m T K (j + 1)) =
        L ^ (j + 1 + 1) * (L ^ m * chamberFlowSide L m T K (j + 1)))
      (h₂ : n₂ * (L ^ m * chamberFlowSide L m T K (j + 1)) =
        L ^ (j + 1 + 1) * (L ^ m * chamberFlowSide L m T K (j + 1))) (e : ℝ), n₁ = n₂ →
      chamberPhotonDomain L (j + 1 + 1) (L ^ m * chamberFlowSide L m T K (j + 1)) n₁ h₁ (L ^ m)
          e ε α =
        chamberPhotonDomain L (j + 1 + 1) (L ^ m * chamberFlowSide L m T K (j + 1)) n₂ h₂
          (L ^ m) e ε α := by
    intro n₁ n₂ h₁ h₂ e h
    subst h
    rfl
  have hB0 : linkTransport hS B ∈ chamberPhotonDomain L (j + 1 + 1)
      (L ^ m * chamberFlowSide L m T K (j + 1)) (L ^ (j + 1 + 1)) rfl (L ^ m)
      (Real.exp (-depthLogCharge L vK (K - (j + 1 + 1)))) ε α := by
    subst hS
    rw [linkTransport_self]
    exact hB
  have hB' : linkTransport hS B ∈ chamberPhotonDomain L (j + 1 + 1)
      (L ^ m * chamberFlowSide L m T K (j + 1)) (L * L ^ (j + 1)) (by ring) (L ^ m)
      ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε α := by
    have hce := hc (L ^ (j + 1 + 1)) (L * L ^ (j + 1)) rfl (by ring)
      (Real.exp (-depthLogCharge L vK (K - (j + 1 + 1)))) (by ring)
    rw [hsucc, ← hce]
    exact hB0
  have hμk0 : 0 < (L : ℝ) ^ (j + 1) * depthMass L mbar K :=
    mul_pos (pow_pos hL0 _) (depthMass_pos hL1 hmbar K)
  have hμk1 : (L : ℝ) ^ (j + 1) * depthMass L mbar K ≤ 1 / L := by
    have h := depthMass_le_one_div_pow_of_succ_le hL1 hmbar (K := K) (j := j + 1) hj1.1
    rw [Nat.cast_pow] at h
    have h2 := (le_div_iff₀ (pow_pos hL0 (j + 1 + 1))).1 h
    rw [le_div_iff₀ hL0]
    calc (L : ℝ) ^ (j + 1) * depthMass L mbar K * L =
          depthMass L mbar K * (L : ℝ) ^ (j + 1 + 1) := by ring
      _ ≤ 1 := h2
  have hodd : Odd (L ^ (j + 1) * L ^ m) := hL.pow.mul hL.pow
  have hK' : 2 * (L + 2) ≤ L * chamberFlowSide L m T K (j + 1) :=
    le_trans (by omega) (Nat.mul_le_mul (le_refl L) hK13)
  obtain ⟨h𝓔p, hstep⟩ := H1 r T K vK mbar hvK hr hscale h31 hT hK hmbar
    (hstop.trans (min_le_left _ _)) Z hZ
    (fun n ↦ (chamberFlowPairProducedOf ρ L m T K vK ε α κd mbar p0 Z mIn n).1) hμ j hj
    ((L : ℝ) ^ (j + 1) * depthMass L mbar K) (depthMass L mbar K) rfl hμk0 hμk1
    (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1))))
    (fun _ ↦ hχq _ (Real.exp_pos _).ne')
    (chamberFlowPairVacuumOf ρ L m T K vK ε α κd mbar p0 Z mIn εIn (j + 1)) (𝔓 (j + 1))
    (linkTransport hS B) hB' C' hC'
  have hO := H2 r T K vK mbar hvK hr hscale h31 hT hK hmbar (hstop.trans (min_le_right _ _)) Z hZ
    (fun n ↦ (chamberFlowPairProducedOf ρ L m T K vK ε α κd mbar p0 Z mIn n).1) hμ j
    (by omega) ⟨hL1, hlog, hj1.1, hj1.2⟩ (depthMass L mbar K) rfl
    (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1)))) rfl
    ((L : ℝ) * ((L : ℝ) ^ (j + 1) * depthMass L mbar K))
    ((L : ℝ) ^ (-(1 / 2) : ℝ) •
      fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1))))
    ((L : ℂ) ^ 3 *
      ((chamberFlowPairVacuumOf ρ L m T K vK ε α κd mbar p0 Z mIn εIn (j + 1) : ℂ) +
        chamberVacuumExtraction L (j + 1) (L ^ m) (chamberFlowSide L m T K (j + 1))
          (((L ^ (j + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48)
          (chamberFlowPairActivityOf ρ L m T K vK ε α κd mbar p0 Z
            (fun n ↦ (chamberFlowPairProducedOf ρ L m T K vK ε α κd mbar p0 Z mIn n).1)
            (j + 1)).1.1 +
        (sliceBoxEnergy (Fin 3) L κb (L ^ m * chamberFlowSide L m T K (j + 1))
          (depthLogCharge L vK (K - (j + 1)) ^ p0) : ℂ)))
    ((L : ℂ) * (((chamberFlowPairProducedOf ρ L m T K vK ε α κd mbar p0 Z mIn (j + 1)).1 : ℂ) +
      chamberMassExtraction L (j + 1) (L ^ m) (chamberFlowSide L m T K (j + 1))
        (((L ^ (j + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48)
        (chamberFlowPairActivityOf ρ L m T K vK ε α κd mbar p0 Z
          (fun n ↦ (chamberFlowPairProducedOf ρ L m T K vK ε α κd mbar p0 Z mIn n).1)
          (j + 1)).1.1))
    (chamberExternalStep ρ L (L ^ m) (chamberFlowSide L m T K (j + 1)) (j + 1)
      (depthMass L mbar K) (Real.exp (-depthLogCharge L vK (K - (j + 1))))
      (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1))))
      (connectedPolymers (L * chamberFlowSide L m T K (j + 1))) (𝔓 (j + 1)))
    (𝔓 (j + 1 + 1))
    C' hC' C₂ hC h𝔓C
    (linkTransport hS B) hB' h𝓔p
  have e1 : (L : ℝ) * ((L : ℝ) ^ (j + 1) * depthMass L mbar K) =
      (L : ℝ) ^ (j + 1 + 1) * depthMass L mbar K := by ring
  have e2 : ((L : ℝ) ^ (-(1 / 2) : ℝ) • fun _ : Set.powersetCard (Fin 3) 1 ↦
      Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1)))) =
      fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1 + 1))) := by
    funext I
    have h := pi_div_exp_neg_depthLogCharge_eq_rpow_mul (NeZero.pos L) vK (K - (j + 1 + 1))
    rw [show K - (j + 1 + 1) + 1 = K - (j + 1) by omega] at h
    simp only [Pi.smul_apply, smul_eq_mul]
    exact h.symm
  have hcongr : ∀ (μ₁ μ₂ : ℝ) (χ₁ χ₂ : Set.powersetCard (Fin 3) 1 → ℝ) (v₁ v₂ m₁ m₂ : ℂ)
      (X₁ X₂ : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1 + 1))))
        (Fin 3) → ℝ),
      μ₁ = μ₂ → χ₁ = χ₂ → v₁ = v₂ → m₁ = m₂ → X₁ = X₂ →
      chamberTerminalDensity ρ μ₁ L (j + 1 + 1)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1 + 1))) (L ^ (j + 1 + 1) * L ^ m) rfl
          (fun x ↦ cubeIndex (L ^ (j + 1 + 1) * L ^ m) (L * chamberFlowSide L m T K (j + 1 + 1))
            x.1)
          (Real.exp (-depthLogCharge L vK (K - (j + 1 + 1)))) α χ₁ v₁ m₁
          (connectedPolymers (L * chamberFlowSide L m T K (j + 1 + 1))) (𝔓 (j + 1 + 1))
          (extendFamily _ (chamberFlowPairActivityOf ρ L m T K vK ε α κd mbar p0 Z
            (fun n ↦ (chamberFlowPairProducedOf ρ L m T K vK ε α κd mbar p0 Z mIn n).1)
            (j + 1 + 1)).1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _)) X₁ C₂ =
        chamberTerminalDensity ρ μ₂ L (j + 1 + 1)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1 + 1))) (L ^ (j + 1 + 1) * L ^ m) rfl
          (fun x ↦ cubeIndex (L ^ (j + 1 + 1) * L ^ m) (L * chamberFlowSide L m T K (j + 1 + 1))
            x.1)
          (Real.exp (-depthLogCharge L vK (K - (j + 1 + 1)))) α χ₂ v₂ m₂
          (connectedPolymers (L * chamberFlowSide L m T K (j + 1 + 1))) (𝔓 (j + 1 + 1))
          (extendFamily _ (chamberFlowPairActivityOf ρ L m T K vK ε α κd mbar p0 Z
            (fun n ↦ (chamberFlowPairProducedOf ρ L m T K vK ε α κd mbar p0 Z mIn n).1)
            (j + 1 + 1)).1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _)) X₂ C₂ := by
    intro μ₁ μ₂ χ₁ χ₂ v₁ v₂ m₁ m₂ X₁ X₂ h1 h2 h3 h4 h5
    subst h1 h2 h3 h4 h5
    rfl
  refine Eq.trans ?_ (hO.symm.trans (hstep.trans (setIntegral_congr_fun
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun ζ _ ↦ ?_)))
  · exact hcongr _ _ _ _ _ _ _ _ _ _ e1.symm e2.symm
      (ofReal_pow_mul_add_chamberVacuumExtraction_eq_chamberFlowPairVacuumOf ρ L m T K vK ε α κd
        mbar p0 Z mIn εIn j).symm
      (ofReal_mul_add_chamberMassExtraction_eq_chamberFlowPairProducedOf ρ L m T K vK ε α κd
        mbar p0 Z mIn j hodd hK').symm
      (linkTransport_linkTransport hS _ B).symm
  · rw [hC₁]

/-- REDUCTION on the external-sum identity at the step (named first:
`∑_{X ∈ 𝒫_{j+2}} 𝔓_{j+2}(X, 𝒞₂) = ∑_Y 𝔓'(Y, 𝒞')`, `𝔓' = chamberExternalStep 𝔓_{j+1}` the
external family that the step outputs; for the accumulated family of the flow it is
`sum_accumulatedDeterminant_flow_succ_eq_sum_chamberExternalStep`). WEAKER THAN THE PRINT, said
first: the external families `𝔓_i` are a parameter family tied only by that identity at the two
connections of the step; the external field of the print (l.14051–14055) enters through the
connection `𝒞₂` of level `j + 2`, its transport `𝒞'` to the output torus of the step, asked in
`𝔛_{j+2}` on that torus (at the charge `L^{1/2} e_{j+1} = e_{j+2}`), and `𝒞₁ = 𝒞'_L` of level
`j + 1`; the masses are the produced masses from `m_in` with the window `|m_i| ≤ e_i^{3/4-8ε}`
below the stop a PREMISE, the vacua the produced vacua from `ε_in^v`; the frame of
`exists_chargeCeiling_chamberTerminalDensity_flowPairNative_succ_eq_setIntegral` (an existential
threshold on `m`, then `p₀`, a ceiling `ē` asked of `e_{k_*}`, the hypotheses of prop:rgfl-scales);
on `L` only odd and the print's condition `c_fl L^{-3/8+6/200} ≤ 1/16` (l.13377). GENERALISATION of
that statement: the two connections in place of the zero external connection.

**The exact integrated step between the native densities of two consecutive levels of the pair
trajectory at an external connection** (QED3.tex 31a47c5 thm:term-density, proof l.14173–14186,
"`y_{j+1}^x(A'; a^{[j+1]}) = ∫_{Box_j} dμ_I(ζ_j) y_j^x(A_j^min(A') + Sq_j ζ_j; a^{[j]})` … Its
external connection has the required scaling because `(a^{[j+1]})_L = a^{[j]}`", at the levels
`1 ≤ j + 1 < k_*`): for every field `B ∈ Dom_{j+2}` on a torus `S` presented as the side of the
step, the native density of level `j + 2` at `(B, 𝒞₂)` equals the box integral, with radius
`v̂_{K-(j+1)}^{p₀}`, of the native density of level `j + 1` at
`(A^min_{j+1}(B) + Sq_{j+1} ζ, 𝒞₁)`. Proof:
`exists_chargeCeiling_chamberTerminalDensity_succ_eq_setIntegral_flowPair_of_external` at `𝒞'`,
`exists_chargeCeiling_chamberTerminalDensity_stepActivity_eq_of_external` at `(𝒞', 𝒞₂)` with the
external-sum identity, and the slots of the zero-connection statement (reference mass, character,
vacuum, mass).
Lean proof: the instance of the family twin above at the torus's own sequence of photon
families, its premise by
`exists_chargeCeiling_forall_isWeakenedFluctuationFamily_weakenedBasisFluctuation`. -/
theorem exists_chargeCeiling_flowPairNative_succ_eq_setIntegral_of_external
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
      ∀ mIn εIn : ℝ, (∀ i < stopLevel L m r T K vK,
        |(chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn i).1| ≤
          Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε)) →
      ∀ 𝔓 : ∀ i : ℕ, Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K i)) →
          (LatticeLink (Fin 3 → ZMod (L ^ i * (L * (L ^ m * chamberFlowSide L m T K i))))
            (Fin 3) → ℂ) → ℂ,
      ∀ j, j + 2 ≤ stopLevel L m r T K vK →
      ∀ (S : ℕ) [NeZero S] (hS : S = L ^ m * chamberFlowSide L m T K (j + 1))
        (hS' : S = L * (L ^ m * chamberFlowSide L m T K (j + 1 + 1)))
        (B : LatticeLink (Fin 3 → ZMod S) (Fin 3) → ℝ),
      B ∈ chamberPhotonDomain L (j + 1 + 1) S (L ^ (j + 1 + 1)) rfl (L ^ m)
          (Real.exp (-depthLogCharge L vK (K - (j + 1 + 1)))) ε α →
      ∀ (C₂ : LatticeLink (Fin 3 → ZMod (L ^ (j + 1 + 1) *
          (L * (L ^ m * chamberFlowSide L m T K (j + 1 + 1))))) (Fin 3) → ℂ)
        (C' : LatticeLink (Fin 3 → ZMod (L * L ^ (j + 1) *
          (L ^ m * chamberFlowSide L m T K (j + 1)))) (Fin 3) → ℂ),
      (∀ l, C₂ (LatticeLink.congr (siteCast (ι := Fin 3) (show L * L ^ (j + 1) *
          (L ^ m * chamberFlowSide L m T K (j + 1)) =
            L ^ (j + 1 + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1 + 1))) by
          rw [← hS, hS']; ring)) (Equiv.refl (Fin 3)) l) = C' l) →
      C' ∈ differenceDomain (ι := Fin 3) (L * L ^ (j + 1))
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^ (-1 + 2 * ε))
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^ (-1 + 3 * ε)) →
      ∀ C₁ : LatticeLink (Fin 3 → ZMod (L ^ (j + 1) *
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))))) (Fin 3) → ℂ,
      C₁ = (connectionScale L (L ^ (j + 1)) (L ^ m * chamberFlowSide L m T K (j + 1)) (C', 0)).1 →
      ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K (j + 1 + 1)), 𝔓 (j + 1 + 1) X C₂ =
        ∑ X ∈ connectedPolymers (chamberFlowSide L m T K (j + 1)),
          chamberExternalStep ρ L (L ^ m) (chamberFlowSide L m T K (j + 1)) (j + 1)
            (depthMass L mbar K) (Real.exp (-depthLogCharge L vK (K - (j + 1))))
            (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1))))
            (connectedPolymers (L * chamberFlowSide L m T K (j + 1))) (𝔓 (j + 1)) X C' →
      chamberTerminalDensity ρ ((L : ℝ) ^ (j + 1 + 1) * depthMass L mbar K) L (j + 1 + 1)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1 + 1))) (L ^ (j + 1 + 1) * L ^ m) rfl
          (fun x ↦ cubeIndex (L ^ (j + 1 + 1) * L ^ m) (L * chamberFlowSide L m T K (j + 1 + 1))
            x.1)
          (Real.exp (-depthLogCharge L vK (K - (j + 1 + 1)))) α
          (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1 + 1))))
          (chamberFlowPairVacuum ρ L m T K vK ε α κd bE mbar p0 mIn εIn (j + 1 + 1) : ℂ)
          ((chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn (j + 1 + 1)).1 : ℂ)
          (connectedPolymers (L * chamberFlowSide L m T K (j + 1 + 1))) (𝔓 (j + 1 + 1))
          (extendFamily _ (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0
            (fun n ↦ (chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn n).1)
            (j + 1 + 1)).1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _))
          (linkTransport hS' B) C₂ =
        ∫ ζ in Set.univ.pi fun _ ↦ Set.Icc (-(depthLogCharge L vK (K - (j + 1)) ^ p0))
            (depthLogCharge L vK (K - (j + 1)) ^ p0),
          chamberTerminalDensity ρ ((L : ℝ) ^ (j + 1) * depthMass L mbar K) L (j + 1)
            (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (L ^ (j + 1) * L ^ m) rfl
            (fun x ↦ cubeIndex (L ^ (j + 1) * L ^ m) (L * chamberFlowSide L m T K (j + 1)) x.1)
            (Real.exp (-depthLogCharge L vK (K - (j + 1)))) α
            (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1))))
            (chamberFlowPairVacuum ρ L m T K vK ε α κd bE mbar p0 mIn εIn (j + 1) : ℂ)
            ((chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn (j + 1)).1 : ℂ)
            (connectedPolymers (L * chamberFlowSide L m T K (j + 1))) (𝔓 (j + 1))
            (extendFamily _ (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0
              (fun n ↦ (chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn n).1)
              (j + 1)).1.1)
            (extendFamily_mem_even_of_mem_chamberActivitySpace
              (chamberRealActivitySpace.val_mem_chamberActivitySpace _))
            (chamberBlockField L (L ^ m * chamberFlowSide L m T K (j + 1)) (j + 1) bE
              (linkTransport hS B) ζ) C₁
          ∂(Measure.pi fun _ ↦ gaussianReal 0 1) := by
  have hL8 : 4 ^ 8 ≤ L := (four_pow_le_and_le_rpow_of_flowParameter hLfl).1
  have hL1 : 1 < L := lt_of_lt_of_le (by norm_num) hL8
  intro κd hκd1 hκd2 ε hε hεbar hα
  filter_upwards
    [exists_chargeCeiling_flowPairNativeOf_succ_eq_setIntegral_of_external
      hρ hρ1 L hL hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα,
    exists_chargeCeiling_forall_isWeakenedFluctuationFamily_weakenedBasisFluctuation hL
      (le_trans (by norm_num) hL8) hα0 hα1 bE hε] with m HF HZ
  intro p0
  refine (HF p0).elim fun ē₁ H1 ↦ (HZ p0).elim fun ē₂ H2 ↦ ⟨min ē₁ ē₂, lt_min H1.1 H2.1,
    fun r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop mIn εIn
    hμ 𝔓 j hj ↦ ?_⟩
  have key := H1.2 r T K vK mbar hvK hr hscale h31 hT hK hmbar (hstop.trans (min_le_left _ _))
    (fun i ↦ weakenedBasisFluctuation (L ^ i) L (L ^ m) (L * chamberFlowSide L m T K i) (L ^ m)
      (chamberFlowSide L m T K i) i bE)
    (fun i hi hdat ↦ H2.2 T K vK i ((exp_neg_depthLogCharge_le_of_le_stopLevel hL1.le hi.le).trans
      (hstop.trans (min_le_right _ _))) hdat.2.1.le)
    mIn εIn (fun i hi ↦ by rw [chamberFlowPairProducedOf_weakenedBasisFluctuation]; exact hμ i hi)
    𝔓 j hj
  simp only [chamberFlowPairProducedOf_weakenedBasisFluctuation,
    chamberFlowPairVacuumOf_weakenedBasisFluctuation,
    chamberFlowPairActivityOf_weakenedBasisFluctuation] at key
  exact key

/-- info:
'AbelianGauge.exists_chargeCeiling_flowPairNativeOf_succ_eq_setIntegral_of_external'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_chargeCeiling_flowPairNativeOf_succ_eq_setIntegral_of_external

/-- info:
'AbelianGauge.exists_chargeCeiling_flowPairNative_succ_eq_setIntegral_of_external'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_chargeCeiling_flowPairNative_succ_eq_setIntegral_of_external


end AbelianGauge
