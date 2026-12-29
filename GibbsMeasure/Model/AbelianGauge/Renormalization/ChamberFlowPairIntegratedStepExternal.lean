/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairIntegratedStep
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FamilyTrajectoryIntegratedStep

/-!
# The integrated step of the pair trajectory at every external connection of the output domain

QED3.tex 31a47c5 thm:term-density, proof l.14174–14181: "The exact integrated step gives
`y_{j+1}^x(A'; a^{[j+1]}) = ∫_{Box_j} dμ_I(ζ_j) y_j^x(A_j^min(A') + Sq_j ζ_j; a^{[j]})`", with the
external field `a^{[j]} ∈ 𝔛_j` of l.14051–14055. The step at the data of the pair trajectory is
`exists_chargeCeiling_chamberTerminalDensity_succ_eq_setIntegral_chamberFlowPairActivity`
(ChamberFlowPairIntegratedStep) at the zero external connection; the frozen typing it rests on
holds at every external connection `𝒞'` of the output difference domain `𝔛_{j+2}`. This file states
the step of the trajectory there:

* `exists_chargeCeiling_terminalDensity_succ_eq_setIntegral_flowPairOf_of_external`; its case at the
  zero external connection,
  `exists_chargeCeiling_chamberTerminalDensity_succ_eq_setIntegral_chamberFlowPairActivityOf`.
* `exists_chargeCeiling_chamberTerminalDensity_succ_eq_setIntegral_flowPair_of_external`: the
  integrated step along the pair trajectory at every `𝒞' ∈ 𝔛_{j+2}`, the input density read at the
  rescaled connection `𝒞'_L`.

No carrier statement is edited.

## References

* QED3.tex (31a47c5): §RGNL eq:rgnl-integrated-step (l.12709–12715); §RGFL prop:rgfl-continuation
  (l.13602–13634); §TERM the external field (l.14051–14055), thm:term-density, proof
  l.14174–14184.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm EuclideanSpace

namespace AbelianGauge

open Extraction Polymer CubicalCell Parametrix ChamberDirac Localization SimpleGraph Matrix
  ExteriorAlgebra.WeightedEven

/-- **The torus's own photon family at every level `i` is a weakened photon fluctuation family at
the radii of the step, below one charge ceiling** (QED3.tex 31a47c5 eq:rgnl-weakened-photon
l.11269–11272 at the data of thm:rgnl-current-step: polydisc radius `r = M^{1/54}`, `M = L^m`, box
radius `p_{0,i} = v̂_{K-i}^{p₀}`, charge `e_i = exp(-v̂_{K-i})`): for odd `L ≥ 13`, `0 ≤ α < 1` and
`ε > 0`, for every large `m` and every `p₀` there is a ceiling `ē > 0` such that at every `T, K,
v_K` and every level `i` with `e_i ≤ ē` and `v̂_{K-i} ≥ 0`, `weakenedBasisFluctuation` at the level
`i` satisfies every clause of `IsWeakenedFluctuationFamily` at those radii, the charge `e_i`, the
exponent `ε` and the Hölder exponent `α`. The premise of the family twins of the external chain at
the torus's own sequence. Proof: that of
`exists_chargeCeiling_forall_isWeakenedFluctuationFamily_chamberFlowProjectedFamily`, with the
photon constants of `isWeakenedFluctuationFamily_weakenedBasisFluctuation`. -/
theorem exists_chargeCeiling_forall_isWeakenedFluctuationFamily_weakenedBasisFluctuation
    {L : ℕ} [NeZero L] (hL : Odd L) (hL13 : 13 ≤ L) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ p0 : ℝ, ∃ ē : ℝ, 0 < ē ∧ ∀ (T K : ℕ) (vK : ℝ) (i : ℕ),
      Real.exp (-depthLogCharge L vK (K - i)) ≤ ē → 0 ≤ depthLogCharge L vK (K - i) →
      IsWeakenedFluctuationFamily L i (L ^ m) (chamberFlowSide L m T K i) bE
        (((L ^ m : ℕ) : ℝ) ^ (1 / 54 : ℝ)) (depthLogCharge L vK (K - i) ^ p0)
        (Real.exp (-depthLogCharge L vK (K - i))) ε α
        (weakenedBasisFluctuation (L ^ i) L (L ^ m) (L * chamberFlowSide L m T K i) (L ^ m)
          (chamberFlowSide L m T K i) i bE) := by
  have hL1 : 1 < L := by omega
  have hL1' : (1 : ℝ) ≤ L := by exact_mod_cast hL1.le
  obtain ⟨C, γ, -, hγ, HP⟩ := isWeakenedFluctuationFamily_weakenedBasisFluctuation hL hα0 hα1 bE
  filter_upwards [Filter.eventually_map.1 (eventually_mul_log_rpow_le_map_pow
      (minimizerParamCount (Fin 3)) (half_pos hγ) hL1),
    Filter.eventually_map.1 (eventually_mul_log_rpow_le_map_pow (rootParamCount (Fin 3))
      (half_pos hγ) hL1),
    Filter.eventually_ge_atTop 1] with m hl₁ hl₂ hm1 p0
  have hM1 : (1 : ℝ) ≤ ((L ^ m : ℕ) : ℝ) := by
    rw [Nat.cast_pow]
    exact one_le_pow₀ hL1'
  have hr : 1 ≤ ((L ^ m : ℕ) : ℝ) ^ (1 / 54 : ℝ) := Real.one_le_rpow hM1 (by norm_num)
  obtain ⟨ē₂, hē₂, H₂⟩ := exists_pos_forall_le_of_eventually_nhdsGT
    (eventually_mul_rpow_le (2 * (C * (((L ^ m : ℕ) : ℝ) ^ (1 / 54 : ℝ)) ^
      (minimizerParamCount (Fin 3) + rootParamCount (Fin 3)))) one_pos
      (by positivity : (0 : ℝ) < ε / 4))
  obtain ⟨ē₃, hē₃, H₃⟩ := exists_chargeCeiling_rpow_le_exp_neg_rpow p0 hε
  refine ⟨min ē₂ ē₃, lt_min hē₂ hē₃, fun T K vK i hq h ↦ ?_⟩
  have he : 0 < Real.exp (-depthLogCharge L vK (K - i)) := Real.exp_pos _
  have h9 : 9 ≤ L ^ i * L ^ m :=
    le_trans (by omega : 9 ≤ L) ((Nat.le_self_pow (by omega : m ≠ 0) L).trans
      (Nat.le_mul_of_pos_left _ (pow_pos (by omega) i)))
  have hM2 : 2 ≤ L ^ m := le_trans (by omega : 2 ≤ L) (Nat.le_self_pow (by omega) L)
  have hK2 : 2 ≤ L * chamberFlowSide L m T K i :=
    le_trans (by omega : 2 ≤ L) (Nat.le_mul_of_pos_right L (NeZero.pos _))
  have hl₂' : (rootParamCount (Fin 3) : ℝ) * Real.log (((L ^ m : ℕ) : ℝ) ^ (1 / 54 : ℝ)) ≤
      γ / 2 * (L * ((L ^ m : ℕ) : ℝ)) :=
    hl₂.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Nat.cast_nonneg _) hL1')
      (half_pos hγ).le)
  exact HP (L ^ m) (chamberFlowSide L m T K i) i h9 hK2 hM2 _ hr hl₁ hl₂' he
    (Real.rpow_nonneg h p0) (H₃ _ (hq.trans (min_le_right _ _)))
    (H₂ _ he (hq.trans (min_le_left _ _)))

/-- The family twin of
`exists_chargeCeiling_chamberTerminalDensity_succ_eq_setIntegral_flowPair_of_external`, said first:
its statement with a sequence `Z` of photon fluctuation families (one per level) in the place of the
torus's own `weakenedBasisFluctuation`, bound after the hypotheses on the scales with the PREMISE
that its member at each level `i < k_*` is a weakened photon fluctuation family at the radii of the
step (polydisc `M^{1/54}`, box `v̂_{K-i}^{p₀}`, charge `e_i`) when the level data are
non-degenerate; the trajectory objects at `Z` (`chamberFlowPairActivityOf`,
`chamberFlowPairProducedOf`, `chamberFlowPairVacuumOf`, `chamberActivityLogarithmOf` at `Z (j +
1)`). The print's lines are those of that statement (QED3.tex 31a47c5; the family:
eq:rgnl-weakened-photon l.11271–11276). Statement and proof are those of the statement that follows
under that substitution, with the family pieces in the place of the native ones
(`eventually_chamberTerminalDensity_succ_eq_setIntegral_of_mem_chamberRealActivitySpace_of_family`,
`exists_chargeCeiling_norm_chamberFlowPairActivityOf_le_of_rate`); the statement that follows is its
instance at the torus's own sequence (`chamberFlowPairActivityOf_weakenedBasisFluctuation`), the
premise by `exists_chargeCeiling_forall_isWeakenedFluctuationFamily_weakenedBasisFluctuation`.
NARROWER THAN THE PRINT: the photon fluctuation family only. -/
theorem exists_chargeCeiling_terminalDensity_succ_eq_setIntegral_flowPairOf_of_external
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL8 : 4 ^ 8 ≤ L)
    (hL2400 : (2400 : ℝ) ≤ (L : ℝ) ^ (1 / 8 - 3 / 400 : ℝ)) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (hbE : IsReflectionEigenbasis bE)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
      ∀ᶠ m in atTop, ∀ p0 : ℝ, ∃ ē : ℝ, 0 < ē ∧
      ∀ (r T K : ℕ) (vK mbar : ℝ) (hvK : 1 ≤ vK), 2 ≤ r →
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
      ∀ j, j + 2 ≤ stopLevel L m r T K vK →
      ∀ (μk m₀ : ℝ), μk = L ^ (j + 1) * m₀ → 0 < μk → μk ≤ 1 / L →
      ∀ (αχ : Set.powersetCard (Fin 3) 1 → ℝ), (∀ I, Complex.exp (Complex.I *
        Real.exp (-depthLogCharge L vK (K - (j + 1))) * αχ I) = -1) →
      ∀ (εv : ℝ) (𝔓 : Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K (j + 1))) →
        (LatticeLink (Fin 3 → ZMod (L ^ (j + 1) * (L * (L ^ m *
          chamberFlowSide L m T K (j + 1))))) (Fin 3) → ℂ) → ℂ),
      ∀ A' ∈ chamberPhotonDomain L (j + 1 + 1) (L ^ m * chamberFlowSide L m T K (j + 1))
          (L * L ^ (j + 1)) (by ring) (L ^ m)
          ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε α,
      ∀ (C' : LatticeLink (Fin 3 → ZMod (L * L ^ (j + 1) *
          (L ^ m * chamberFlowSide L m T K (j + 1)))) (Fin 3) → ℂ),
        C' ∈ differenceDomain (ι := Fin 3) (L * L ^ (j + 1))
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^ (-1 + 2 * ε))
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^ (-1 + 3 * ε)) →
    haveI : Fact (0 < depthLogCharge L vK (K - (j + 1)) ^ p0) := ⟨Real.rpow_pos_of_pos
      ((zero_lt_one.trans_le hvK).trans_le (le_depthLogCharge (L := L) NeZero.one_le _)) _⟩
    haveI := fact_legWeight_reconstructionRowConstant_pos
      (N := L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
      (sc := L ^ (j + 1) * L ^ m) (s := Fin 2 ⊕ Fin 2)
      (B₁ := Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
      (lt_of_lt_of_le (by norm_num) hL8) (Real.exp_pos (-depthLogCharge L vK (K - (j + 1)))) ε
    haveI := fact_sumElim_one_legWeight_pos
      (N := L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
      (sc := L ^ (j + 1) * L ^ m) (s := Fin 2 ⊕ Fin 2)
      (B₁ := Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
      (lt_of_lt_of_le (by norm_num) hL8) (Real.exp_pos (-depthLogCharge L vK (K - (j + 1)))) ε
    haveI : DecidablePred fun S : Finset (ActivityLeg (L ^ (j + 1) * (L * ((L ^ m) *
        (chamberFlowSide L m T K (j + 1))))) (L ^ (j + 1) * (L ^ m))
        (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) ↦ S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false :=
      fun _ ↦ @instDecidableAnd _ _ inferInstance Finset.decidableDforallFinset
    ∃ h𝓔p : ∀ Y ζ,
        stepActivity (fun x : ChamberSite (L ^ (j + 1) * (L * ((L ^ m) *
            (chamberFlowSide L m T K (j + 1))))) ↦
            cubeIndex (L ^ (j + 1) * (L ^ m)) (L * (chamberFlowSide L m T K (j + 1))) x.1)
          (fun a ↦ toLex (Sum.inl a, 0)) (fun a ↦ toLex (Sum.inl a, 1))
          (fun S : Finset (ActivityLeg (L ^ (j + 1) * (L * ((L ^ m) *
              (chamberFlowSide L m T K (j + 1))))) (L ^ (j + 1) * (L ^ m)) (Fin 2 ⊕ Fin 2) ×ₗ
            Fin 2) ↦ S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false)
          (connectedPolymers (L * (chamberFlowSide L m T K (j + 1)))) (fun X ↦ X.image (torusCoarse
              L (chamberFlowSide L m T K (j + 1))))
          (chamberLegScaling (show L ^ (j + 1) * (L * ((L ^ m) *
              (chamberFlowSide L m T K (j + 1)))) = L * L ^ (j + 1) * ((L ^ m) *
              (chamberFlowSide L m T K (j + 1))) by ring)
            (show L ^ (j + 1) * (L ^ m) ≤ L * L ^ (j + 1) * (L ^ m) by
              rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α)
          (connectionScale L (L ^ (j + 1)) ((L ^ m) * (chamberFlowSide L m T K (j + 1))))
              (smallPolymers (L * (chamberFlowSide L m T K (j + 1))) L)
          (((L ^ (j + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48) (polymerLiftSign (L ^ (j + 1) * (L ^ m)) (L *
              (chamberFlowSide L m T K (j + 1))))
          (fun X ζ ↦ chamberChainImg (show L ^ (j + 1) * (L ^ m) * (L *
              (chamberFlowSide L m T K (j + 1))) = L ^ (j + 1) * (L * ((L ^ m) *
              (chamberFlowSide L m T K (j + 1)))) by ring)
            (L ^ (j + 1)) (Real.exp (-depthLogCharge L vK (K - (j + 1)))) α (polymerLiftSign
                (L ^ (j + 1) * (L ^ m)) (L * (chamberFlowSide L m T K (j + 1)))) X ζ)
          (chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K (j + 1)) (j + 1) m₀ (Real.exp
              (-depthLogCharge L vK (K - (j + 1)))) αχ)
          (fun X ζ ↦ chamberActivityLogarithmOf ![6, 6 * √2, 6 * √2, 6] ρ L α (L ^ m) (j + 1)
              (chamberFlowSide L m T K (j + 1)) (Z (j + 1)) m₀ (Real.exp (-depthLogCharge L vK (K -
                  (j + 1))))
              αχ
            (((L ^ (j + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48) (connectedPolymers (L *
                (chamberFlowSide L m T K (j + 1)))) (depthLogCharge L vK (K - (j + 1)) ^ p0) 1
            (legWeight (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * (Real.exp (-depthLogCharge L
                vK (K - (j + 1)))) ^ (-1 / 4 : ℝ) / 4)
              ((Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^ (-1 / 4 : ℝ) / 4) ((Real.exp
                  (-depthLogCharge L vK (K - (j + 1)))) ^ (-1 / 4 + ε) / 4))
            (nestedPhaseMap (ZMod.torusCast _) L (j + 1) ZMod.torusLift)
            (coarseTransportMap (ZMod.torusCast _) L (j + 1) (L * ((L ^ m) *
                (chamberFlowSide L m T K (j + 1)))))
            (connectedPolymers (L * (chamberFlowSide L m T K (j + 1)))) (connectedPolymers (L *
                (chamberFlowSide L m T K (j + 1)))) ((μ (j + 1)) : ℂ)
            (chamberFlowPairActivityOf ρ L m T K vK ε α κd mbar p0 Z μ (j + 1)).1.1 X ζ)
                (extendFamily _ (chamberFlowPairActivityOf ρ L m T K vK ε α κd mbar p0 Z μ
                (j + 1)).1.1) Y ζ ∈
          CliffordAlgebra.even (0 : QuadraticForm ℂ _),
      chamberTerminalDensity ρ (L * μk) L ((j + 1) + 1) ((L ^ m) *
          (chamberFlowSide L m T K (j + 1))) (L * L ^ (j + 1) * (L ^ m))
          (show L * L ^ (j + 1) * ((L ^ m) * (chamberFlowSide L m T K (j + 1))) = L ^
              ((j + 1) + 1) * ((L ^ m) * (chamberFlowSide L m T K (j + 1))) by ring)
          (fun x ↦ cubeIndex (L * L ^ (j + 1) * (L ^ m)) (chamberFlowSide L m T K (j + 1)) x.1)
              ((L : ℝ) ^ (1 / 2 : ℝ) * (Real.exp (-depthLogCharge L vK (K - (j + 1))))) α
          ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ)
          ((L : ℂ) ^ 3 * ((εv : ℂ) +
            chamberVacuumExtraction L (j + 1) (L ^ m) (chamberFlowSide L m T K (j + 1))
                (((L ^ (j + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48)
              (chamberFlowPairActivityOf ρ L m T K vK ε α κd mbar p0 Z μ (j + 1)).1.1 +
            (sliceBoxEnergy (Fin 3) L κb ((L ^ m) * (chamberFlowSide L m T K (j + 1)))
                (depthLogCharge L vK (K - (j + 1)) ^ p0) : ℂ)))
          ((L : ℂ) * (((μ (j + 1)) : ℂ) +
            chamberMassExtraction L (j + 1) (L ^ m) (chamberFlowSide L m T K (j + 1))
                (((L ^ (j + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48)
              (chamberFlowPairActivityOf ρ L m T K vK ε α κd mbar p0 Z μ (j + 1)).1.1))
          (connectedPolymers (chamberFlowSide L m T K (j + 1)))
          (chamberExternalStep ρ L (L ^ m) (chamberFlowSide L m T K (j + 1)) (j + 1) m₀ (Real.exp
              (-depthLogCharge L vK (K - (j + 1)))) αχ (connectedPolymers (L *
              (chamberFlowSide L m T K (j + 1)))) 𝔓)
          (stepActivity (fun x : ChamberSite (L ^ (j + 1) * (L * ((L ^ m) *
              (chamberFlowSide L m T K (j + 1))))) ↦
              cubeIndex (L ^ (j + 1) * (L ^ m)) (L * (chamberFlowSide L m T K (j + 1))) x.1)
            (fun a ↦ toLex (Sum.inl a, 0)) (fun a ↦ toLex (Sum.inl a, 1))
            (fun S : Finset (ActivityLeg (L ^ (j + 1) * (L * ((L ^ m) *
                (chamberFlowSide L m T K (j + 1))))) (L ^ (j + 1) * (L ^ m)) (Fin 2 ⊕ Fin 2) ×ₗ
              Fin 2) ↦ S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false)
            (connectedPolymers (L * (chamberFlowSide L m T K (j + 1)))) (fun X ↦ X.image
                (torusCoarse L (chamberFlowSide L m T K (j + 1))))
            (chamberLegScaling (show L ^ (j + 1) * (L * ((L ^ m) *
                (chamberFlowSide L m T K (j + 1)))) = L * L ^ (j + 1) * ((L ^ m) *
                (chamberFlowSide L m T K (j + 1))) by ring)
              (show L ^ (j + 1) * (L ^ m) ≤ L * L ^ (j + 1) * (L ^ m) by
                rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α)
            (connectionScale L (L ^ (j + 1)) ((L ^ m) * (chamberFlowSide L m T K (j + 1))))
                (smallPolymers (L * (chamberFlowSide L m T K (j + 1))) L)
            (((L ^ (j + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48) (polymerLiftSign (L ^ (j + 1) * (L ^ m)) (L *
                (chamberFlowSide L m T K (j + 1))))
            (fun X ζ ↦ chamberChainImg (show L ^ (j + 1) * (L ^ m) * (L *
                (chamberFlowSide L m T K (j + 1))) = L ^ (j + 1) * (L * ((L ^ m) *
                (chamberFlowSide L m T K (j + 1)))) by ring)
              (L ^ (j + 1)) (Real.exp (-depthLogCharge L vK (K - (j + 1)))) α (polymerLiftSign
                  (L ^ (j + 1) * (L ^ m)) (L * (chamberFlowSide L m T K (j + 1)))) X ζ)
            (chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K (j + 1)) (j + 1) m₀
                (Real.exp (-depthLogCharge L vK (K - (j + 1)))) αχ)
            (fun X ζ ↦ chamberActivityLogarithmOf ![6, 6 * √2, 6 * √2, 6] ρ L α (L ^ m) (j + 1)
                (chamberFlowSide L m T K (j + 1)) (Z (j + 1)) m₀ (Real.exp (-depthLogCharge L vK (K
                    - (j + 1))))
                αχ
              (((L ^ (j + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48) (connectedPolymers (L *
                  (chamberFlowSide L m T K (j + 1)))) (depthLogCharge L vK (K - (j + 1)) ^ p0) 1
              (legWeight (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * (Real.exp (-depthLogCharge L
                  vK (K - (j + 1)))) ^ (-1 / 4 : ℝ) / 4)
                ((Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^ (-1 / 4 : ℝ) / 4) ((Real.exp
                    (-depthLogCharge L vK (K - (j + 1)))) ^ (-1 / 4 + ε) / 4))
              (nestedPhaseMap (ZMod.torusCast _) L (j + 1) ZMod.torusLift)
              (coarseTransportMap (ZMod.torusCast _) L (j + 1) (L * ((L ^ m) *
                  (chamberFlowSide L m T K (j + 1)))))
              (connectedPolymers (L * (chamberFlowSide L m T K (j + 1)))) (connectedPolymers (L *
                  (chamberFlowSide L m T K (j + 1)))) ((μ (j + 1)) : ℂ)
              (chamberFlowPairActivityOf ρ L m T K vK ε α κd mbar p0 Z μ (j + 1)).1.1 X ζ)
                  (extendFamily _ (chamberFlowPairActivityOf ρ L m T K vK ε α κd mbar p0 Z μ
                  (j + 1)).1.1))
          h𝓔p A' C' =
        ∫ ζ in Set.univ.pi fun _ ↦ Set.Icc (-(depthLogCharge L vK (K - (j + 1)) ^ p0))
            (depthLogCharge L vK (K - (j + 1)) ^ p0),
          chamberTerminalDensity ρ μk L (j + 1) (L * ((L ^ m) * (chamberFlowSide L m T K (j + 1))))
              (L ^ (j + 1) * (L ^ m)) rfl
            (fun x ↦ cubeIndex (L ^ (j + 1) * (L ^ m)) (L * (chamberFlowSide L m T K (j + 1))) x.1)
                (Real.exp (-depthLogCharge L vK (K - (j + 1)))) α αχ (εv : ℂ) ((μ (j + 1)) : ℂ)
            (connectedPolymers (L * (chamberFlowSide L m T K (j + 1)))) 𝔓 (extendFamily _
                (chamberFlowPairActivityOf ρ L m T K vK ε α κd mbar p0 Z μ (j + 1)).1.1)
            (extendFamily_mem_even_of_mem_chamberActivitySpace
                (chamberRealActivitySpace.val_mem_chamberActivitySpace (chamberFlowPairActivityOf ρ
                    L
                m T K vK ε α κd mbar p0 Z μ (j + 1))))
            (chamberBlockField L ((L ^ m) * (chamberFlowSide L m T K (j + 1))) (j + 1) bE A' ζ)
            (connectionScale L (L ^ (j + 1)) ((L ^ m) * (chamberFlowSide L m T K (j + 1)))
              (C', 0)).1
          ∂(Measure.pi fun _ : (Fin 3 → ZMod ((L ^ m) * (chamberFlowSide L m T K (j + 1)))) × κb ⊕
              NoncentralFace (Fin 3) L ((L ^ m) * (chamberFlowSide L m T K (j + 1))) ↦
            gaussianReal 0 1) := by
  have hL13 : 13 ≤ L := le_trans (by norm_num) hL8
  have hL1 : 1 < L := by omega
  have hL5 : 5 ≤ L := by omega
  have hL38 : (8 / 3 : ℝ) ≤ (L : ℝ) ^ (3 / 4 : ℝ) := by
    have hL5' : (5 : ℝ) ≤ L := by exact_mod_cast hL5
    have hL0 : (0 : ℝ) ≤ L := by positivity
    have key : ((L : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) = (L : ℝ) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0]
      norm_num
    refine le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) (by positivity) ?_
    rw [key]
    have h125 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5) hL5' 3
    norm_num at h125 ⊢
    linarith
  intro κd hκd1 hκd2 ε hε hεbar hα
  have HGm := Filter.eventually_map.1
    (eventually_chamberTerminalDensity_succ_eq_setIntegral_of_mem_chamberRealActivitySpace_of_family
        ρ hρ
      hρ1 L hL hL8 hL2400 ε hε hεbar α hα hα1 bE hbE κd hκd1 hκd2)
  filter_upwards [HGm, exists_chargeCeiling_norm_chamberFlowPairActivityOf_le_of_rate hρ hρ1.le L
    hL hL8 hL2400 hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα] with m HG HN
  intro p0
  have hLm : NeZero (L ^ m) := ⟨pow_ne_zero _ (NeZero.ne L)⟩
  refine (@HG hLm).elim fun ē₀ hG ↦ (HN p0).elim fun ēN hN ↦
    (exists_chargeCeiling_integratedStep_conditions hε hεbar p0).elim fun ēc hc ↦
    ⟨min ē₀ (min ēN ēc), lt_min hG.1 (lt_min hN.1 hc.1), fun r T K vK mbar hvK hr hscale h31 hT
      hK hmbar hstop Z hZ μ hμ j hj μk m₀ hμk hμk0 hμk1 αχ hχ εv 𝔓 A' hA' C' hC' ↦ ?_⟩
  have hvK0 : 0 < vK := zero_lt_one.trans_le hvK
  have hdat := chamberFlowSide_data_of_stopDepth_lt hL13 hL hvK0 hscale h31 hT hK
  have hq : 0 < Real.exp (-depthLogCharge L vK (K - (j + 1))) := Real.exp_pos _
  have hsucc : (L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1))) =
      Real.exp (-depthLogCharge L vK (K - (j + 2))) := by
    have h := exp_neg_depthLogCharge_succ_mul_sqrt (vK := vK) (NeZero.pos L) (K - (j + 2))
    rw [show K - (j + 2) + 1 = K - (j + 1) by omega] at h
    rw [← h, Real.sqrt_eq_rpow, mul_comm]
  have hle2 : Real.exp (-depthLogCharge L vK (K - (j + 2))) ≤ min ē₀ (min ēN ēc) :=
    (exp_neg_depthLogCharge_le_of_le_stopLevel hL1.le hj).trans hstop
  have hle1 : Real.exp (-depthLogCharge L vK (K - (j + 1))) ≤
      Real.exp (-depthLogCharge L vK (K - (j + 2))) := by
    rw [← hsucc]
    exact le_mul_of_one_le_left hq.le (Real.one_le_rpow (Nat.one_le_cast.2 hL1.le) (by norm_num))
  have hc' := hc.2 _ hq (hle1.trans (hle2.trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hv0 : 0 < depthLogCharge L vK (K - (j + 1)) :=
    hvK0.trans_le (le_depthLogCharge hL1.le _)
  have hp : Fact (0 < depthLogCharge L vK (K - (j + 1)) ^ p0) := ⟨Real.rpow_pos_of_pos hv0 _⟩
  have hp0 : depthLogCharge L vK (K - (j + 1)) ^ p0 ≤
      Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-ε / 4) := by
    have h := hc'.2.2.2
    rwa [Real.log_exp, neg_neg] at h
  have hk := (stopLevel_eq hL1 hvK0 hscale hT hK).1
  have hs : stopDepth L m r T vK ≤ K - (j + 1) := by omega
  have hv := sq_depthLogCharge_le_unitSide hL13 hvK hr hscale h31 hT hs
  have hvol : Real.log (Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^ 2 ≤
      (L : ℝ) * (chamberFlowSide L m T K (j + 1) : ℝ) := by
    rw [Real.log_exp, neg_sq]
    unfold chamberFlowSide
    push_cast
    exact hv
  have hK1 := hdat.2.2.2 (j + 1) (by omega)
  have hK2 := hdat.2.2.2 (j + 1 + 1) (by omega)
  have hKK : chamberFlowSide L m T K (j + 1) = L * chamberFlowSide L m T K (j + 1 + 1) :=
    chamberFlowSide_eq_mul_succ (hdat.2.2.1 (j + 1) (by omega)).1
      (hdat.2.2.1 (j + 1) (by omega)).2
  have hB := hN.2 r T K vK mbar hvK hr hscale h31 hT hK hmbar
    (hstop.trans ((min_le_right _ _).trans (min_le_left _ _))) Z hZ μ hμ (j + 1) (by omega)
  have hfi := chamberFlowSpace.fact_weight_pos L m T K vK ε j
  have hnorm := (chamberFlowPairSpace.norm_succ_eq L m T K vK ε α κd j
    (chamberFlowPairActivityOf ρ L m T K vK ε α κd mbar p0 Z μ (j + 1))).symm.trans_le
    (hB.1.trans (hB.2.1.trans hB.2.2))
  have hf1 := fact_legWeight_reconstructionRowConstant_pos
    (N := L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
    (sc := L ^ (j + 1) * L ^ m) (s := Fin 2 ⊕ Fin 2)
    (B₁ := Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
    (lt_of_lt_of_le (by norm_num) hL8) (Real.exp_pos (-depthLogCharge L vK (K - (j + 1)))) ε
  have hf2 := fact_sumElim_one_legWeight_pos
    (N := L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
    (sc := L ^ (j + 1) * L ^ m) (s := Fin 2 ⊕ Fin 2)
    (B₁ := Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
    (lt_of_lt_of_le (by norm_num) hL8) (Real.exp_pos (-depthLogCharge L vK (K - (j + 1)))) ε
  exact hG.2 (Real.exp (-depthLogCharge L vK (K - (j + 1)))) hq
    (hsucc.trans_le (hle2.trans (min_le_left _ _))) hc'.1 hc'.2.1 ⟨hc'.2.2.1, hL38⟩ (j + 1)
    (chamberFlowSide L m T K (j + 1)) (chamberFlowSide L m T K (j + 1 + 1)) (by omega) hK1.1 hK1.2
    hK2.1 hK2.2 hKK hvol (depthLogCharge L vK (K - (j + 1)) ^ p0) hp0 (Z (j + 1))
    (hZ (j + 1) (by omega) ⟨hL1, hv0, (hdat.2.2.1 (j + 1) (by omega)).1,
      (hdat.2.2.1 (j + 1) (by omega)).2⟩) μk m₀ hμk hμk0 hμk1 αχ hχ εv
    (μ (j + 1)) 𝔓 (chamberFlowPairActivityOf ρ L m T K vK ε α κd mbar p0 Z μ (j + 1)) hnorm
    (hμ (j + 1) (by omega)) A' hA' C' hC'

/-- The twin of
`exists_chargeCeiling_chamberTerminalDensity_succ_eq_setIntegral_chamberFlowPairActivity`
(ChamberFlowPairIntegratedStep.lean) at a photon fluctuation family: its statement with a family `Z`
of box coordinates and photon parameters in the place of the torus's own `weakenedBasisFluctuation`;
the sequence `Z` of families (one per level) is bound INSIDE the statement after the hypotheses of
the source on the scales, with the PREMISE (as in the r47 continuation
`exists_chargeCeiling_norm_chamberFlowPairActivityOf_le_of_rate`) that its member at each level `i <
k_*` is a weakened photon fluctuation family at the radii of the step (polydisc `M^{1/54}`, box
`(log e_i^{-1})^{p₀}`, charge `e_i`) when the level data are non-degenerate; the trajectory is
`chamberFlowPairActivityOf` at `Z`, and the step at level `j + 1` reads the member `Z (j + 1)`. The
print's lines are those of the source. The statement is the source's text under that
substitution. Proof: the case `𝒞' = 0` (`zero_mem_differenceDomain_chamber`) of
`exists_chargeCeiling_terminalDensity_succ_eq_setIntegral_flowPairOf_of_external`.
-/
theorem exists_chargeCeiling_chamberTerminalDensity_succ_eq_setIntegral_chamberFlowPairActivityOf
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL8 : 4 ^ 8 ≤ L)
    (hL2400 : (2400 : ℝ) ≤ (L : ℝ) ^ (1 / 8 - 3 / 400 : ℝ)) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (hbE : IsReflectionEigenbasis bE)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
      ∀ᶠ m in atTop, ∀ p0 : ℝ, ∃ ē : ℝ, 0 < ē ∧
      ∀ (r T K : ℕ) (vK mbar : ℝ) (hvK : 1 ≤ vK), 2 ≤ r →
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
      ∀ j, j + 2 ≤ stopLevel L m r T K vK →
      ∀ (μk m₀ : ℝ), μk = L ^ (j + 1) * m₀ → 0 < μk → μk ≤ 1 / L →
      ∀ (αχ : Set.powersetCard (Fin 3) 1 → ℝ), (∀ I, Complex.exp (Complex.I *
        Real.exp (-depthLogCharge L vK (K - (j + 1))) * αχ I) = -1) →
      ∀ (εv : ℝ) (𝔓 : Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K (j + 1))) →
        (LatticeLink (Fin 3 → ZMod (L ^ (j + 1) * (L * (L ^ m *
          chamberFlowSide L m T K (j + 1))))) (Fin 3) → ℂ) → ℂ),
      ∀ A' ∈ chamberPhotonDomain L (j + 1 + 1) (L ^ m * chamberFlowSide L m T K (j + 1))
          (L * L ^ (j + 1)) (by ring) (L ^ m)
          ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε α,
    haveI : Fact (0 < depthLogCharge L vK (K - (j + 1)) ^ p0) := ⟨Real.rpow_pos_of_pos
      ((zero_lt_one.trans_le hvK).trans_le (le_depthLogCharge (L := L) NeZero.one_le _)) _⟩
    haveI := fact_legWeight_reconstructionRowConstant_pos
      (N := L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
      (sc := L ^ (j + 1) * L ^ m) (s := Fin 2 ⊕ Fin 2)
      (B₁ := Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
      (lt_of_lt_of_le (by norm_num) hL8) (Real.exp_pos (-depthLogCharge L vK (K - (j + 1)))) ε
    haveI := fact_sumElim_one_legWeight_pos
      (N := L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
      (sc := L ^ (j + 1) * L ^ m) (s := Fin 2 ⊕ Fin 2)
      (B₁ := Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
      (lt_of_lt_of_le (by norm_num) hL8) (Real.exp_pos (-depthLogCharge L vK (K - (j + 1)))) ε
    haveI : DecidablePred fun S : Finset (ActivityLeg (L ^ (j + 1) * (L * ((L ^ m) *
        (chamberFlowSide L m T K (j + 1))))) (L ^ (j + 1) * (L ^ m))
        (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) ↦ S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false :=
      fun _ ↦ @instDecidableAnd _ _ inferInstance Finset.decidableDforallFinset
    ∃ h𝓔p : ∀ Y ζ,
        stepActivity (fun x : ChamberSite (L ^ (j + 1) * (L * ((L ^ m) *
            (chamberFlowSide L m T K (j + 1))))) ↦
            cubeIndex (L ^ (j + 1) * (L ^ m)) (L * (chamberFlowSide L m T K (j + 1))) x.1)
          (fun a ↦ toLex (Sum.inl a, 0)) (fun a ↦ toLex (Sum.inl a, 1))
          (fun S : Finset (ActivityLeg (L ^ (j + 1) * (L * ((L ^ m) *
              (chamberFlowSide L m T K (j + 1))))) (L ^ (j + 1) * (L ^ m)) (Fin 2 ⊕ Fin 2) ×ₗ
            Fin 2) ↦ S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false)
          (connectedPolymers (L * (chamberFlowSide L m T K (j + 1)))) (fun X ↦ X.image (torusCoarse
              L (chamberFlowSide L m T K (j + 1))))
          (chamberLegScaling (show L ^ (j + 1) * (L * ((L ^ m) *
              (chamberFlowSide L m T K (j + 1)))) = L * L ^ (j + 1) * ((L ^ m) *
              (chamberFlowSide L m T K (j + 1))) by ring)
            (show L ^ (j + 1) * (L ^ m) ≤ L * L ^ (j + 1) * (L ^ m) by
              rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α)
          (connectionScale L (L ^ (j + 1)) ((L ^ m) * (chamberFlowSide L m T K (j + 1))))
              (smallPolymers (L * (chamberFlowSide L m T K (j + 1))) L)
          (((L ^ (j + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48) (polymerLiftSign (L ^ (j + 1) * (L ^ m)) (L *
              (chamberFlowSide L m T K (j + 1))))
          (fun X ζ ↦ chamberChainImg (show L ^ (j + 1) * (L ^ m) * (L *
              (chamberFlowSide L m T K (j + 1))) = L ^ (j + 1) * (L * ((L ^ m) *
              (chamberFlowSide L m T K (j + 1)))) by ring)
            (L ^ (j + 1)) (Real.exp (-depthLogCharge L vK (K - (j + 1)))) α (polymerLiftSign
                (L ^ (j + 1) * (L ^ m)) (L * (chamberFlowSide L m T K (j + 1)))) X ζ)
          (chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K (j + 1)) (j + 1) m₀ (Real.exp
              (-depthLogCharge L vK (K - (j + 1)))) αχ)
          (fun X ζ ↦ chamberActivityLogarithmOf ![6, 6 * √2, 6 * √2, 6] ρ L α (L ^ m) (j + 1)
              (chamberFlowSide L m T K (j + 1)) (Z (j + 1)) m₀ (Real.exp (-depthLogCharge L vK (K -
                  (j + 1))))
              αχ
            (((L ^ (j + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48) (connectedPolymers (L *
                (chamberFlowSide L m T K (j + 1)))) (depthLogCharge L vK (K - (j + 1)) ^ p0) 1
            (legWeight (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * (Real.exp (-depthLogCharge L
                vK (K - (j + 1)))) ^ (-1 / 4 : ℝ) / 4)
              ((Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^ (-1 / 4 : ℝ) / 4) ((Real.exp
                  (-depthLogCharge L vK (K - (j + 1)))) ^ (-1 / 4 + ε) / 4))
            (nestedPhaseMap (ZMod.torusCast _) L (j + 1) ZMod.torusLift)
            (coarseTransportMap (ZMod.torusCast _) L (j + 1) (L * ((L ^ m) *
                (chamberFlowSide L m T K (j + 1)))))
            (connectedPolymers (L * (chamberFlowSide L m T K (j + 1)))) (connectedPolymers (L *
                (chamberFlowSide L m T K (j + 1)))) ((μ (j + 1)) : ℂ)
            (chamberFlowPairActivityOf ρ L m T K vK ε α κd mbar p0 Z μ (j + 1)).1.1 X ζ)
                (extendFamily _ (chamberFlowPairActivityOf ρ L m T K vK ε α κd mbar p0 Z μ
                (j + 1)).1.1) Y ζ ∈
          CliffordAlgebra.even (0 : QuadraticForm ℂ _),
      chamberTerminalDensity ρ (L * μk) L ((j + 1) + 1) ((L ^ m) *
          (chamberFlowSide L m T K (j + 1))) (L * L ^ (j + 1) * (L ^ m))
          (show L * L ^ (j + 1) * ((L ^ m) * (chamberFlowSide L m T K (j + 1))) = L ^
              ((j + 1) + 1) * ((L ^ m) * (chamberFlowSide L m T K (j + 1))) by ring)
          (fun x ↦ cubeIndex (L * L ^ (j + 1) * (L ^ m)) (chamberFlowSide L m T K (j + 1)) x.1)
              ((L : ℝ) ^ (1 / 2 : ℝ) * (Real.exp (-depthLogCharge L vK (K - (j + 1))))) α
          ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ)
          ((L : ℂ) ^ 3 * ((εv : ℂ) +
            chamberVacuumExtraction L (j + 1) (L ^ m) (chamberFlowSide L m T K (j + 1))
                (((L ^ (j + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48)
              (chamberFlowPairActivityOf ρ L m T K vK ε α κd mbar p0 Z μ (j + 1)).1.1 +
            (sliceBoxEnergy (Fin 3) L κb ((L ^ m) * (chamberFlowSide L m T K (j + 1)))
                (depthLogCharge L vK (K - (j + 1)) ^ p0) : ℂ)))
          ((L : ℂ) * (((μ (j + 1)) : ℂ) +
            chamberMassExtraction L (j + 1) (L ^ m) (chamberFlowSide L m T K (j + 1))
                (((L ^ (j + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48)
              (chamberFlowPairActivityOf ρ L m T K vK ε α κd mbar p0 Z μ (j + 1)).1.1))
          (connectedPolymers (chamberFlowSide L m T K (j + 1)))
          (chamberExternalStep ρ L (L ^ m) (chamberFlowSide L m T K (j + 1)) (j + 1) m₀ (Real.exp
              (-depthLogCharge L vK (K - (j + 1)))) αχ (connectedPolymers (L *
              (chamberFlowSide L m T K (j + 1)))) 𝔓)
          (stepActivity (fun x : ChamberSite (L ^ (j + 1) * (L * ((L ^ m) *
              (chamberFlowSide L m T K (j + 1))))) ↦
              cubeIndex (L ^ (j + 1) * (L ^ m)) (L * (chamberFlowSide L m T K (j + 1))) x.1)
            (fun a ↦ toLex (Sum.inl a, 0)) (fun a ↦ toLex (Sum.inl a, 1))
            (fun S : Finset (ActivityLeg (L ^ (j + 1) * (L * ((L ^ m) *
                (chamberFlowSide L m T K (j + 1))))) (L ^ (j + 1) * (L ^ m)) (Fin 2 ⊕ Fin 2) ×ₗ
              Fin 2) ↦ S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false)
            (connectedPolymers (L * (chamberFlowSide L m T K (j + 1)))) (fun X ↦ X.image
                (torusCoarse L (chamberFlowSide L m T K (j + 1))))
            (chamberLegScaling (show L ^ (j + 1) * (L * ((L ^ m) *
                (chamberFlowSide L m T K (j + 1)))) = L * L ^ (j + 1) * ((L ^ m) *
                (chamberFlowSide L m T K (j + 1))) by ring)
              (show L ^ (j + 1) * (L ^ m) ≤ L * L ^ (j + 1) * (L ^ m) by
                rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α)
            (connectionScale L (L ^ (j + 1)) ((L ^ m) * (chamberFlowSide L m T K (j + 1))))
                (smallPolymers (L * (chamberFlowSide L m T K (j + 1))) L)
            (((L ^ (j + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48) (polymerLiftSign (L ^ (j + 1) * (L ^ m)) (L *
                (chamberFlowSide L m T K (j + 1))))
            (fun X ζ ↦ chamberChainImg (show L ^ (j + 1) * (L ^ m) * (L *
                (chamberFlowSide L m T K (j + 1))) = L ^ (j + 1) * (L * ((L ^ m) *
                (chamberFlowSide L m T K (j + 1)))) by ring)
              (L ^ (j + 1)) (Real.exp (-depthLogCharge L vK (K - (j + 1)))) α (polymerLiftSign
                  (L ^ (j + 1) * (L ^ m)) (L * (chamberFlowSide L m T K (j + 1)))) X ζ)
            (chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K (j + 1)) (j + 1) m₀
                (Real.exp (-depthLogCharge L vK (K - (j + 1)))) αχ)
            (fun X ζ ↦ chamberActivityLogarithmOf ![6, 6 * √2, 6 * √2, 6] ρ L α (L ^ m) (j + 1)
                (chamberFlowSide L m T K (j + 1)) (Z (j + 1)) m₀ (Real.exp (-depthLogCharge L vK (K
                    - (j + 1))))
                αχ
              (((L ^ (j + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48) (connectedPolymers (L *
                  (chamberFlowSide L m T K (j + 1)))) (depthLogCharge L vK (K - (j + 1)) ^ p0) 1
              (legWeight (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * (Real.exp (-depthLogCharge L
                  vK (K - (j + 1)))) ^ (-1 / 4 : ℝ) / 4)
                ((Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^ (-1 / 4 : ℝ) / 4) ((Real.exp
                    (-depthLogCharge L vK (K - (j + 1)))) ^ (-1 / 4 + ε) / 4))
              (nestedPhaseMap (ZMod.torusCast _) L (j + 1) ZMod.torusLift)
              (coarseTransportMap (ZMod.torusCast _) L (j + 1) (L * ((L ^ m) *
                  (chamberFlowSide L m T K (j + 1)))))
              (connectedPolymers (L * (chamberFlowSide L m T K (j + 1)))) (connectedPolymers (L *
                  (chamberFlowSide L m T K (j + 1)))) ((μ (j + 1)) : ℂ)
              (chamberFlowPairActivityOf ρ L m T K vK ε α κd mbar p0 Z μ (j + 1)).1.1 X ζ)
                  (extendFamily _ (chamberFlowPairActivityOf ρ L m T K vK ε α κd mbar p0 Z μ
                  (j + 1)).1.1))
          h𝓔p A' 0 =
        ∫ ζ in Set.univ.pi fun _ ↦ Set.Icc (-(depthLogCharge L vK (K - (j + 1)) ^ p0))
            (depthLogCharge L vK (K - (j + 1)) ^ p0),
          chamberTerminalDensity ρ μk L (j + 1) (L * ((L ^ m) * (chamberFlowSide L m T K (j + 1))))
              (L ^ (j + 1) * (L ^ m)) rfl
            (fun x ↦ cubeIndex (L ^ (j + 1) * (L ^ m)) (L * (chamberFlowSide L m T K (j + 1))) x.1)
                (Real.exp (-depthLogCharge L vK (K - (j + 1)))) α αχ (εv : ℂ) ((μ (j + 1)) : ℂ)
            (connectedPolymers (L * (chamberFlowSide L m T K (j + 1)))) 𝔓 (extendFamily _
                (chamberFlowPairActivityOf ρ L m T K vK ε α κd mbar p0 Z μ (j + 1)).1.1)
            (extendFamily_mem_even_of_mem_chamberActivitySpace
                (chamberRealActivitySpace.val_mem_chamberActivitySpace (chamberFlowPairActivityOf ρ
                    L
                m T K vK ε α κd mbar p0 Z μ (j + 1))))
            (chamberBlockField L ((L ^ m) * (chamberFlowSide L m T K (j + 1))) (j + 1) bE A' ζ)
            (connectionScale L (L ^ (j + 1)) ((L ^ m) * (chamberFlowSide L m T K (j + 1))) (0, 0)).1
          ∂(Measure.pi fun _ : (Fin 3 → ZMod ((L ^ m) * (chamberFlowSide L m T K (j + 1)))) × κb ⊕
              NoncentralFace (Fin 3) L ((L ^ m) * (chamberFlowSide L m T K (j + 1))) ↦
            gaussianReal 0 1) := by
  intro κd hκd1 hκd2 ε hε hεbar hα
  filter_upwards [exists_chargeCeiling_terminalDensity_succ_eq_setIntegral_flowPairOf_of_external
    hρ hρ1 L hL hL8 hL2400 hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα] with m HF
  intro p0
  refine (HF p0).elim fun ē H ↦ ⟨ē, H.1, fun r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop Z
    hZ μ hμ j hj μk m₀ hμk hμk0 hμk1 αχ hχ εv 𝔓 A' hA' ↦ H.2 r T K vK mbar hvK hr hscale h31 hT hK
    hmbar hstop Z hZ μ hμ j hj μk m₀ hμk hμk0 hμk1 αχ hχ εv 𝔓 A' hA' 0
    (zero_mem_differenceDomain_chamber (mul_pos (Real.rpow_pos_of_pos
      (Nat.cast_pos.2 (NeZero.pos L)) _) (Real.exp_pos _)))⟩

/-- WEAKER than the print, said first: as
`exists_chargeCeiling_chamberTerminalDensity_succ_eq_setIntegral_chamberFlowPairActivity` (the free
step data `μ_k = L^k m₀`, `0 < μ_k ≤ 1/L`, `α_χ` with `e^{i q α_χ} = -1`, `ε^v`, `𝔓` and the
background `A' ∈ Dom_{j+2}` stay binders; the mass sequence is GIVEN in the window; the existential
frame; the hypotheses of prop:rgfl-scales, `v_K ≥ 1`, `r ≥ 2`, `m̄ > 0`). The print's external field
`a^{[j+1]}` is not an object here: the statement is for EVERY `𝒞' ∈ 𝔛_{j+2}` (the difference domain
of the output at the charge `L^{1/2} e_{j+1}`), which contains `a^{[j+1]}` exactly when the standing
condition `a^{[j+1]} ∈ 𝔛_{j+2}` of l.14051–14055 holds; the scaling `(a^{[j+1]})_L = a^{[j]}`
(l.14182–14184) is not stated. GENERALISATION of the zero external connection of that statement:
every `𝒞' ∈ 𝔛_{j+2}`. Label RV144-q. FRAME, beside the trajectory statements: this statement is at
`0 < ρ < 1` and for a basis index type `κb : Type`; the statements of the trajectory are at
`0 < ρ ≤ 1` and in every universe, and a composition is at the smaller frame. The step data `m₀` and
`α_χ` are binders: the output activity is the next activity of the pair trajectory only at
`m₀ = m̄_K` (`depthMass`) and `α_χ = π/e_{j+1}`, and that identification
(`exists_chargeCeiling_chamberTerminalDensity_stepActivity_eq_chamberFlowPairActivity_of_rate`) is
at the zero external connection only; at `𝒞' ≠ 0` the output density of this statement is not
compared here with the density of level `j + 2` of the trajectory. The hypothesis `0 < μ_k ≤ 1/L` at
`k = j + 1` is the print's `0 < μ_{j+2} ≤ 1` (l.13416).

**The integrated step along the pair trajectory at every external connection** (QED3.tex 31a47c5
thm:term-density, proof l.14174–14181, eq:rgnl-integrated-step l.12709–12715, along the trajectory
of prop:rgfl-continuation l.13602–13634): at every level `k = j + 1 ≥ 1` with `j + 2 ≤ k_*`, every
external connection `𝒞' ∈ 𝔛_{j+2}` and every background `A' ∈ Dom_{j+2}`, the density of level
`j + 2` that the step outputs, at `(A', 𝒞')`, is the box integral of the density of level `j + 1`
of the pair trajectory at the block field of `A'` and the rescaled connection `𝒞'_L`. Proof: the
proof of the zero-connection statement, with `𝒞'` and its membership in place of `0` and
`0 ∈ 𝔛_{j+2}`.

HYPOTHESES ON `L`: `4 ^ 8 ≤ L` and `2400 ≤ L ^ (1/8 - 3/400)` follow from the third,
`61 c_X K_pol L^{-3/8+6/200} ≤ 1/16` (the print's l.13377 at `c_fl = 61 c_X K_pol`, l.20876, with
`c_X = 54`, `K_pol = 72^{54}/36`): it gives `L^{69/200} ≥ 1464 · 72^{54}`, hence
`L^{47/400} > 72^{18}`. This implication is arithmetic and is not proved in this file. `1 - ε < α`,
beside `1 - ε̄ < α < 1` with `ε̄ = 1/200` (l.20874, l.20879) and `0 < ε ≤ 1/200` (l.13374): not
decided against the print.
Lean proof: the instance of the family twin above at the torus's own sequence of photon
families, its premise by
`exists_chargeCeiling_forall_isWeakenedFluctuationFamily_weakenedBasisFluctuation`. -/
theorem exists_chargeCeiling_chamberTerminalDensity_succ_eq_setIntegral_flowPair_of_external
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL8 : 4 ^ 8 ≤ L)
    (hL2400 : (2400 : ℝ) ≤ (L : ℝ) ^ (1 / 8 - 3 / 400 : ℝ)) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (hbE : IsReflectionEigenbasis bE)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
      ∀ᶠ m in atTop, ∀ p0 : ℝ, ∃ ē : ℝ, 0 < ē ∧
      ∀ (r T K : ℕ) (vK mbar : ℝ) (hvK : 1 ≤ vK), 2 ≤ r →
      (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) → (31 * L + 16 : ℝ) < vK ^ r →
      depthSizeIndex L m r T vK 0 ≤ 0 → stopDepth L m r T vK < K → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ≤ ē →
      ∀ μ : ℕ → ℝ, (∀ i < stopLevel L m r T K vK,
        |μ i| ≤ Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε)) →
      ∀ j, j + 2 ≤ stopLevel L m r T K vK →
      ∀ (μk m₀ : ℝ), μk = L ^ (j + 1) * m₀ → 0 < μk → μk ≤ 1 / L →
      ∀ (αχ : Set.powersetCard (Fin 3) 1 → ℝ), (∀ I, Complex.exp (Complex.I *
        Real.exp (-depthLogCharge L vK (K - (j + 1))) * αχ I) = -1) →
      ∀ (εv : ℝ) (𝔓 : Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K (j + 1))) →
        (LatticeLink (Fin 3 → ZMod (L ^ (j + 1) * (L * (L ^ m *
          chamberFlowSide L m T K (j + 1))))) (Fin 3) → ℂ) → ℂ),
      ∀ A' ∈ chamberPhotonDomain L (j + 1 + 1) (L ^ m * chamberFlowSide L m T K (j + 1))
          (L * L ^ (j + 1)) (by ring) (L ^ m)
          ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε α,
      ∀ (C' : LatticeLink (Fin 3 → ZMod (L * L ^ (j + 1) *
          (L ^ m * chamberFlowSide L m T K (j + 1)))) (Fin 3) → ℂ),
        C' ∈ differenceDomain (ι := Fin 3) (L * L ^ (j + 1))
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^ (-1 + 2 * ε))
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^ (-1 + 3 * ε)) →
    haveI : Fact (0 < depthLogCharge L vK (K - (j + 1)) ^ p0) := ⟨Real.rpow_pos_of_pos
      ((zero_lt_one.trans_le hvK).trans_le (le_depthLogCharge (L := L) NeZero.one_le _)) _⟩
    haveI := fact_legWeight_reconstructionRowConstant_pos
      (N := L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
      (sc := L ^ (j + 1) * L ^ m) (s := Fin 2 ⊕ Fin 2)
      (B₁ := Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
      (lt_of_lt_of_le (by norm_num) hL8) (Real.exp_pos (-depthLogCharge L vK (K - (j + 1)))) ε
    haveI := fact_sumElim_one_legWeight_pos
      (N := L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
      (sc := L ^ (j + 1) * L ^ m) (s := Fin 2 ⊕ Fin 2)
      (B₁ := Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
      (lt_of_lt_of_le (by norm_num) hL8) (Real.exp_pos (-depthLogCharge L vK (K - (j + 1)))) ε
    haveI : DecidablePred fun S : Finset (ActivityLeg (L ^ (j + 1) * (L * ((L ^ m) *
        (chamberFlowSide L m T K (j + 1))))) (L ^ (j + 1) * (L ^ m))
        (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) ↦ S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false :=
      fun _ ↦ @instDecidableAnd _ _ inferInstance Finset.decidableDforallFinset
    ∃ h𝓔p : ∀ Y ζ,
        stepActivity (fun x : ChamberSite (L ^ (j + 1) * (L * ((L ^ m) *
            (chamberFlowSide L m T K (j + 1))))) ↦
            cubeIndex (L ^ (j + 1) * (L ^ m)) (L * (chamberFlowSide L m T K (j + 1))) x.1)
          (fun a ↦ toLex (Sum.inl a, 0)) (fun a ↦ toLex (Sum.inl a, 1))
          (fun S : Finset (ActivityLeg (L ^ (j + 1) * (L * ((L ^ m) *
              (chamberFlowSide L m T K (j + 1))))) (L ^ (j + 1) * (L ^ m)) (Fin 2 ⊕ Fin 2) ×ₗ
            Fin 2) ↦ S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false)
          (connectedPolymers (L * (chamberFlowSide L m T K (j + 1)))) (fun X ↦ X.image (torusCoarse
              L (chamberFlowSide L m T K (j + 1))))
          (chamberLegScaling (show L ^ (j + 1) * (L * ((L ^ m) *
              (chamberFlowSide L m T K (j + 1)))) = L * L ^ (j + 1) * ((L ^ m) *
              (chamberFlowSide L m T K (j + 1))) by ring)
            (show L ^ (j + 1) * (L ^ m) ≤ L * L ^ (j + 1) * (L ^ m) by
              rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α)
          (connectionScale L (L ^ (j + 1)) ((L ^ m) * (chamberFlowSide L m T K (j + 1))))
              (smallPolymers (L * (chamberFlowSide L m T K (j + 1))) L)
          (((L ^ (j + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48) (polymerLiftSign (L ^ (j + 1) * (L ^ m)) (L *
              (chamberFlowSide L m T K (j + 1))))
          (fun X ζ ↦ chamberChainImg (show L ^ (j + 1) * (L ^ m) * (L *
              (chamberFlowSide L m T K (j + 1))) = L ^ (j + 1) * (L * ((L ^ m) *
              (chamberFlowSide L m T K (j + 1)))) by ring)
            (L ^ (j + 1)) (Real.exp (-depthLogCharge L vK (K - (j + 1)))) α (polymerLiftSign
                (L ^ (j + 1) * (L ^ m)) (L * (chamberFlowSide L m T K (j + 1)))) X ζ)
          (chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K (j + 1)) (j + 1) m₀ (Real.exp
              (-depthLogCharge L vK (K - (j + 1)))) αχ)
          (fun X ζ ↦ chamberActivityLogarithm ![6, 6 * √2, 6 * √2, 6] ρ L α bE (L ^ m) (j + 1)
              (chamberFlowSide L m T K (j + 1)) m₀ (Real.exp (-depthLogCharge L vK (K - (j + 1))))
              αχ
            (((L ^ (j + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48) (connectedPolymers (L *
                (chamberFlowSide L m T K (j + 1)))) (depthLogCharge L vK (K - (j + 1)) ^ p0) 1
            (legWeight (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * (Real.exp (-depthLogCharge L
                vK (K - (j + 1)))) ^ (-1 / 4 : ℝ) / 4)
              ((Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^ (-1 / 4 : ℝ) / 4) ((Real.exp
                  (-depthLogCharge L vK (K - (j + 1)))) ^ (-1 / 4 + ε) / 4))
            (nestedPhaseMap (ZMod.torusCast _) L (j + 1) ZMod.torusLift)
            (coarseTransportMap (ZMod.torusCast _) L (j + 1) (L * ((L ^ m) *
                (chamberFlowSide L m T K (j + 1)))))
            (connectedPolymers (L * (chamberFlowSide L m T K (j + 1)))) (connectedPolymers (L *
                (chamberFlowSide L m T K (j + 1)))) ((μ (j + 1)) : ℂ)
            (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0 μ (j + 1)).1.1 X ζ)
                (extendFamily _ (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0 μ
                (j + 1)).1.1) Y ζ ∈
          CliffordAlgebra.even (0 : QuadraticForm ℂ _),
      chamberTerminalDensity ρ (L * μk) L ((j + 1) + 1) ((L ^ m) *
          (chamberFlowSide L m T K (j + 1))) (L * L ^ (j + 1) * (L ^ m))
          (show L * L ^ (j + 1) * ((L ^ m) * (chamberFlowSide L m T K (j + 1))) = L ^
              ((j + 1) + 1) * ((L ^ m) * (chamberFlowSide L m T K (j + 1))) by ring)
          (fun x ↦ cubeIndex (L * L ^ (j + 1) * (L ^ m)) (chamberFlowSide L m T K (j + 1)) x.1)
              ((L : ℝ) ^ (1 / 2 : ℝ) * (Real.exp (-depthLogCharge L vK (K - (j + 1))))) α
          ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ)
          ((L : ℂ) ^ 3 * ((εv : ℂ) +
            chamberVacuumExtraction L (j + 1) (L ^ m) (chamberFlowSide L m T K (j + 1))
                (((L ^ (j + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48)
              (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0 μ (j + 1)).1.1 +
            (sliceBoxEnergy (Fin 3) L κb ((L ^ m) * (chamberFlowSide L m T K (j + 1)))
                (depthLogCharge L vK (K - (j + 1)) ^ p0) : ℂ)))
          ((L : ℂ) * (((μ (j + 1)) : ℂ) +
            chamberMassExtraction L (j + 1) (L ^ m) (chamberFlowSide L m T K (j + 1))
                (((L ^ (j + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48)
              (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0 μ (j + 1)).1.1))
          (connectedPolymers (chamberFlowSide L m T K (j + 1)))
          (chamberExternalStep ρ L (L ^ m) (chamberFlowSide L m T K (j + 1)) (j + 1) m₀ (Real.exp
              (-depthLogCharge L vK (K - (j + 1)))) αχ (connectedPolymers (L *
              (chamberFlowSide L m T K (j + 1)))) 𝔓)
          (stepActivity (fun x : ChamberSite (L ^ (j + 1) * (L * ((L ^ m) *
              (chamberFlowSide L m T K (j + 1))))) ↦
              cubeIndex (L ^ (j + 1) * (L ^ m)) (L * (chamberFlowSide L m T K (j + 1))) x.1)
            (fun a ↦ toLex (Sum.inl a, 0)) (fun a ↦ toLex (Sum.inl a, 1))
            (fun S : Finset (ActivityLeg (L ^ (j + 1) * (L * ((L ^ m) *
                (chamberFlowSide L m T K (j + 1))))) (L ^ (j + 1) * (L ^ m)) (Fin 2 ⊕ Fin 2) ×ₗ
              Fin 2) ↦ S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false)
            (connectedPolymers (L * (chamberFlowSide L m T K (j + 1)))) (fun X ↦ X.image
                (torusCoarse L (chamberFlowSide L m T K (j + 1))))
            (chamberLegScaling (show L ^ (j + 1) * (L * ((L ^ m) *
                (chamberFlowSide L m T K (j + 1)))) = L * L ^ (j + 1) * ((L ^ m) *
                (chamberFlowSide L m T K (j + 1))) by ring)
              (show L ^ (j + 1) * (L ^ m) ≤ L * L ^ (j + 1) * (L ^ m) by
                rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α)
            (connectionScale L (L ^ (j + 1)) ((L ^ m) * (chamberFlowSide L m T K (j + 1))))
                (smallPolymers (L * (chamberFlowSide L m T K (j + 1))) L)
            (((L ^ (j + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48) (polymerLiftSign (L ^ (j + 1) * (L ^ m)) (L *
                (chamberFlowSide L m T K (j + 1))))
            (fun X ζ ↦ chamberChainImg (show L ^ (j + 1) * (L ^ m) * (L *
                (chamberFlowSide L m T K (j + 1))) = L ^ (j + 1) * (L * ((L ^ m) *
                (chamberFlowSide L m T K (j + 1)))) by ring)
              (L ^ (j + 1)) (Real.exp (-depthLogCharge L vK (K - (j + 1)))) α (polymerLiftSign
                  (L ^ (j + 1) * (L ^ m)) (L * (chamberFlowSide L m T K (j + 1)))) X ζ)
            (chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K (j + 1)) (j + 1) m₀
                (Real.exp (-depthLogCharge L vK (K - (j + 1)))) αχ)
            (fun X ζ ↦ chamberActivityLogarithm ![6, 6 * √2, 6 * √2, 6] ρ L α bE (L ^ m) (j + 1)
                (chamberFlowSide L m T K (j + 1)) m₀ (Real.exp (-depthLogCharge L vK (K - (j + 1))))
                αχ
              (((L ^ (j + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48) (connectedPolymers (L *
                  (chamberFlowSide L m T K (j + 1)))) (depthLogCharge L vK (K - (j + 1)) ^ p0) 1
              (legWeight (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * (Real.exp (-depthLogCharge L
                  vK (K - (j + 1)))) ^ (-1 / 4 : ℝ) / 4)
                ((Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^ (-1 / 4 : ℝ) / 4) ((Real.exp
                    (-depthLogCharge L vK (K - (j + 1)))) ^ (-1 / 4 + ε) / 4))
              (nestedPhaseMap (ZMod.torusCast _) L (j + 1) ZMod.torusLift)
              (coarseTransportMap (ZMod.torusCast _) L (j + 1) (L * ((L ^ m) *
                  (chamberFlowSide L m T K (j + 1)))))
              (connectedPolymers (L * (chamberFlowSide L m T K (j + 1)))) (connectedPolymers (L *
                  (chamberFlowSide L m T K (j + 1)))) ((μ (j + 1)) : ℂ)
              (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0 μ (j + 1)).1.1 X ζ)
                  (extendFamily _ (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0 μ
                  (j + 1)).1.1))
          h𝓔p A' C' =
        ∫ ζ in Set.univ.pi fun _ ↦ Set.Icc (-(depthLogCharge L vK (K - (j + 1)) ^ p0))
            (depthLogCharge L vK (K - (j + 1)) ^ p0),
          chamberTerminalDensity ρ μk L (j + 1) (L * ((L ^ m) * (chamberFlowSide L m T K (j + 1))))
              (L ^ (j + 1) * (L ^ m)) rfl
            (fun x ↦ cubeIndex (L ^ (j + 1) * (L ^ m)) (L * (chamberFlowSide L m T K (j + 1))) x.1)
                (Real.exp (-depthLogCharge L vK (K - (j + 1)))) α αχ (εv : ℂ) ((μ (j + 1)) : ℂ)
            (connectedPolymers (L * (chamberFlowSide L m T K (j + 1)))) 𝔓 (extendFamily _
                (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0 μ (j + 1)).1.1)
            (extendFamily_mem_even_of_mem_chamberActivitySpace
                (chamberRealActivitySpace.val_mem_chamberActivitySpace (chamberFlowPairActivity ρ L
                m T K vK ε α κd bE mbar p0 μ (j + 1))))
            (chamberBlockField L ((L ^ m) * (chamberFlowSide L m T K (j + 1))) (j + 1) bE A' ζ)
            (connectionScale L (L ^ (j + 1)) ((L ^ m) * (chamberFlowSide L m T K (j + 1)))
              (C', 0)).1
          ∂(Measure.pi fun _ : (Fin 3 → ZMod ((L ^ m) * (chamberFlowSide L m T K (j + 1)))) × κb ⊕
              NoncentralFace (Fin 3) L ((L ^ m) * (chamberFlowSide L m T K (j + 1))) ↦
            gaussianReal 0 1) := by
  have hL1 : 1 < L := lt_of_lt_of_le (by norm_num) hL8
  intro κd hκd1 hκd2 ε hε hεbar hα
  filter_upwards
    [exists_chargeCeiling_terminalDensity_succ_eq_setIntegral_flowPairOf_of_external
      hρ hρ1 L hL hL8 hL2400 hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα,
    exists_chargeCeiling_forall_isWeakenedFluctuationFamily_weakenedBasisFluctuation hL
      (le_trans (by norm_num) hL8) hα0 hα1 bE hε] with m HF HZ
  intro p0
  refine (HF p0).elim fun ē₁ H1 ↦ (HZ p0).elim fun ē₂ H2 ↦ ⟨min ē₁ ē₂, lt_min H1.1 H2.1,
    fun r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop μ hμ j hj
    μk m₀ hμk hμk0 hμk1 αχ hχ εv 𝔓 A' hA' C' hC' ↦ ?_⟩
  have key := H1.2 r T K vK mbar hvK hr hscale h31 hT hK hmbar (hstop.trans (min_le_left _ _))
    (fun i ↦ weakenedBasisFluctuation (L ^ i) L (L ^ m) (L * chamberFlowSide L m T K i) (L ^ m)
      (chamberFlowSide L m T K i) i bE)
    (fun i hi hdat ↦ H2.2 T K vK i ((exp_neg_depthLogCharge_le_of_le_stopLevel hL1.le hi.le).trans
      (hstop.trans (min_le_right _ _))) hdat.2.1.le)
    μ hμ j hj μk m₀ hμk hμk0 hμk1 αχ hχ εv 𝔓 A' hA' C' hC'
  rw [chamberFlowPairActivityOf_weakenedBasisFluctuation] at key
  dsimp only [chamberActivityLogarithmOf_weakenedBasisFluctuation] at key
  exact key

/-- info:
'AbelianGauge.exists_chargeCeiling_forall_isWeakenedFluctuationFamily_weakenedBasisFluctuation'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.exists_chargeCeiling_forall_isWeakenedFluctuationFamily_weakenedBasisFluctuation

/-- info:
'AbelianGauge.exists_chargeCeiling_terminalDensity_succ_eq_setIntegral_flowPairOf_of_external'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.exists_chargeCeiling_terminalDensity_succ_eq_setIntegral_flowPairOf_of_external

/-- info:
'AbelianGauge.exists_chargeCeiling_chamberTerminalDensity_succ_eq_setIntegral_flowPair_of_external'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.exists_chargeCeiling_chamberTerminalDensity_succ_eq_setIntegral_flowPair_of_external


end AbelianGauge
