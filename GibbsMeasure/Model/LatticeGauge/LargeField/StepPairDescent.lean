/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepSubstitution
public import GibbsMeasure.Model.LatticeGauge.LargeField.MayerCongruence

/-!
# Pair descent of the real fluctuation step

The fluctuation contribution of YM3_main.tex @5d883a6 (II-53-23, L41578–41582) preserves
the pair when its fourth potential does. At height zero that potential is zero (L41166),
so the actual first step reads every representative in the full source core.

At every height the integral and derivative reads are controlled by the existing cutoff:
pair congruence of the fourth potential on any open field ball containing the cutoff
implies congruence of the entire fluctuation. Admission of the source core to the actual
logarithm domains remains separate, as do actual-ray holomorphy and coefficient bounds.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
    [Fintype κ] [DecidableEq κ] (D : ConstructionData ι n) [NeZero D.L]
    (N K k : ℕ) [NeZero N]
    [NeZero (cubeCount (towerSize D.L N K) D.w D.L k)]
    [NeZero (cubeCount (towerSize D.L N K) D.M D.L k)]

/-- At every height, equality of the fourth potential on an open field ball containing
the cutoff suffices for equality of the entire real fluctuation (II-53-23). The tested
Mayer integrands and the bond derivative germs require no equality outside that ball. -/
theorem realFluctuationAt_actualShift_congr_of_ball (t R : ℝ)
    (hR : max 0 (stepThreshold D t) < R)
    (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n))
    (V' : (Y : Region ι D.L N K D.M k) → Triple ι n (BareSite ι D.L N K) →
      (NonpivotCoord κ D N K k Y → ℂ) → ℂ)
    (X : Region ι D.L N K D.M (k + 1))
    (z : ι → ZMod (towerSize D.L N (K - (k + 1))))
    {P P' : Triple ι n (BareSite ι D.L N K)}
    (hP : triplePair (levelSpacing D.L (k + 1)) P =
      triplePair (levelSpacing D.L (k + 1)) P')
    (hV : ∀ Y B, IsLocalizationDomain (cubeCount (towerSize D.L N K) D.M D.L k) Y →
      sharpRegion D.L N K D.M k Y ⊆ X → ‖coordinateField D N K k b Y B‖ < R →
      V' Y (restrictToRegion D N K k Y P) B =
        V' Y (restrictToRegion D N K k Y P') B) :
    realFluctuationAt D N K k t b (actualShift D N K k) V' X z P =
      realFluctuationAt D N K k t b (actualShift D N K k) V' X z P' := by
  have hr (Y : Region ι D.L N K D.M k) :
      triplePair (levelSpacing D.L (k + 1)) (restrictToRegion D N K k Y P) =
        triplePair (levelSpacing D.L (k + 1)) (restrictToRegion D N K k Y P') :=
    triplePair_restrictTriple_congr D N K le_rfl _ hP
  simp only [realFluctuationAt, jacobianPotential_congr D N K k t b _ _ (hr _),
    gaugePotential_congr D N K k t b _ _ (hr _),
    actionPotentialAt_actualShift_congr D N K k t b _ _ (hr _),
    localGaussian_congr D N K k b X _ _ hP]
  unfold fluctuationSiteTerm fluctuationBondTerm
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  apply congrArg (fun a : ℂ ↦ (bondTent D.L N K k z c : ℂ) * a)
  apply congrArg (fun a : ℂ ↦ _ + a)
  exact interactionPathTerm_congr_fourth_of_cutoff D N K k b _ R hR 1 _ _ _ _ _ _ _ X hV c

/-- The total fluctuation operations preserve equality of the input pair when the fourth
potential agrees at all of their regional coordinate reads (II-53-23). This is a
congruence lemma; source admission and holomorphy are not conclusions. -/
theorem realFluctuationAt_actualShift_congr (t : ℝ)
    (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n))
    (V' : (Y : Region ι D.L N K D.M k) → Triple ι n (BareSite ι D.L N K) →
      (NonpivotCoord κ D N K k Y → ℂ) → ℂ)
    (X : Region ι D.L N K D.M (k + 1))
    (z : ι → ZMod (towerSize D.L N (K - (k + 1))))
    {P P' : Triple ι n (BareSite ι D.L N K)}
    (hP : triplePair (levelSpacing D.L (k + 1)) P =
      triplePair (levelSpacing D.L (k + 1)) P')
    (hV : ∀ Y B, V' Y (restrictToRegion D N K k Y P) B =
      V' Y (restrictToRegion D N K k Y P') B) :
    realFluctuationAt D N K k t b (actualShift D N K k) V' X z P =
      realFluctuationAt D N K k t b (actualShift D N K k) V' X z P' := by
  apply realFluctuationAt_actualShift_congr_of_ball D N K k t
    (max 0 (stepThreshold D t) + 1) (by linarith) b V' X z hP
  intro Y B _ _ _
  exact hV Y B

/-- The complete actual fluctuation preserves the pair at every height if its four
substitution families lie in the logarithm domains on an open ball containing the
cutoff. This is a conditional domain lemma; the full source-core estimate is separate. -/
theorem realFluctuationAt_actualShift_congr_of_logDefined
    (hn : Fintype.card n < 4) (t R : ℝ) (hR : max 0 (stepThreshold D t) < R)
    (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n))
    (old : EarlierArray ι n D.L N K D.M k) (X : Region ι D.L N K D.M (k + 1))
    (z : ι → ZMod (towerSize D.L N (K - (k + 1))))
    {P P' : Triple ι n (BareSite ι D.L N K)}
    (hP : triplePair (levelSpacing D.L (k + 1)) P =
      triplePair (levelSpacing D.L (k + 1)) P')
    (hlog : ∀ Q ∈ ({P, P'} : Set (Triple ι n (BareSite ι D.L N K))), ∀ Y B,
      IsLocalizationDomain (cubeCount (towerSize D.L N K) D.M D.L k) Y →
      sharpRegion D.L N K D.M k Y ⊆ X → ‖coordinateField D N K k b Y B‖ < R →
        actualFourthPotentialLogDefined D N K k Y (restrictToRegion D N K k Y Q)
          (potentialCoupling t • coordinateField D N K k b Y B)) :
    realFluctuationAt D N K k t b (actualShift D N K k)
        (fourthPotential D (combOrder ι) D.aorb D.datumRadius D.uniquenessRadius N K
          (stepMean D N) k t b old (actualShift D N K k)) X z P =
      realFluctuationAt D N K k t b (actualShift D N K k)
        (fourthPotential D (combOrder ι) D.aorb D.datumRadius D.uniquenessRadius N K
          (stepMean D N) k t b old (actualShift D N K k)) X z P' := by
  apply realFluctuationAt_actualShift_congr_of_ball D N K k t R hR b _ X z hP
  intro Y B hY hYX hB
  exact fourthPotential_actualShift_congr D N K k hn t b old Y B
    (triplePair_restrictTriple_congr D N K le_rfl _ hP)
    (hlog P (by simp) Y B hY hYX hB) (hlog P' (by simp) Y B hY hYX hB)

/-- On every set whose four substitution families satisfy the logarithm check on an
open field ball containing the cutoff, the full fluctuation is a function of the pair.
In particular the set can be the entire source core, without intersecting it with a
new domain. Its admission estimate remains a premise (II-16-13, II-53-23). -/
theorem isPairFunction_realFluctuationAt_of_logDefined
    (hn : Fintype.card n < 4) (t R : ℝ) (hR : max 0 (stepThreshold D t) < R)
    (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n))
    (old : EarlierArray ι n D.L N K D.M k) (X : Region ι D.L N K D.M (k + 1))
    (z : ι → ZMod (towerSize D.L N (K - (k + 1))))
    (𝒰 : Set (Triple ι n (BareSite ι D.L N K)))
    (hlog : ∀ P ∈ 𝒰, ∀ Y B,
      IsLocalizationDomain (cubeCount (towerSize D.L N K) D.M D.L k) Y →
      sharpRegion D.L N K D.M k Y ⊆ X → ‖coordinateField D N K k b Y B‖ < R →
      actualFourthPotentialLogDefined D N K k Y (restrictToRegion D N K k Y P)
        (potentialCoupling t • coordinateField D N K k b Y B)) :
    IsPairFunction ι n 𝒰 (levelSpacing D.L (k + 1))
      (realFluctuationAt D N K k t b (actualShift D N K k)
        (fourthPotential D (combOrder ι) D.aorb D.datumRadius D.uniquenessRadius N K
          (stepMean D N) k t b old (actualShift D N K k)) X z) := by
  intro P hP P' hP' hpair
  apply realFluctuationAt_actualShift_congr_of_logDefined D N K k hn t R hR b old X z hpair
  intro Q hQ
  rcases Set.mem_insert_iff.1 hQ with hQ | hQ
  · simpa only [hQ] using hlog P hP
  · simpa only [Set.mem_singleton_iff.1 hQ] using hlog P' hP'

/-- At every height, the actual step reads every representative of the full source core
once that core's four substitution families satisfy their logarithm check on an open
ball containing the cutoff. This conditional readout does not assert source admission,
holomorphy or convergence (II-16-13, II-53-25, L42298–42307). -/
theorem actualStep_apply_triplePair_of_logDefined
    (hn : Fintype.card n < 4) (t R : ℝ) (hR : max 0 (stepThreshold D t) < R)
    (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n))
    (old : EarlierArray ι n D.L N K D.M k) (X : Region ι D.L N K D.M (k + 1))
    (z : ι → ZMod (towerSize D.L N (K - (k + 1)))) (g : ℝ)
    (hlog : ∀ P ∈ analyticCoreTriple D (combOrder ι) D.aorb N K (stepMean D N) (k + 1)
      (domainSites (towerSize D.L N K) D.M D.L (k + 1) X) D.α₀ D.α₁ D.α₀,
      ∀ Y B, IsLocalizationDomain (cubeCount (towerSize D.L N K) D.M D.L k) Y →
        sharpRegion D.L N K D.M k Y ⊆ X → ‖coordinateField D N K k b Y B‖ < R →
        actualFourthPotentialLogDefined D N K k Y (restrictToRegion D N K k Y P)
          (potentialCoupling t • coordinateField D N K k b Y B))
    {P : Triple ι n (BareSite ι D.L N K)}
    (hP : P ∈ analyticCoreTriple D (combOrder ι) D.aorb N K (stepMean D N) (k + 1)
      (domainSites (towerSize D.L N K) D.M D.L (k + 1) X) D.α₀ D.α₁ D.α₀) :
    actualStep D b N K k t old (k + 1) X z g (triplePair (levelSpacing D.L (k + 1)) P) =
      normalizerPointed D N K (flatGap D.flatGapConstant) D.Ca (connectedFormRate D.L D.δcv)
          b (k + 1) X z g (triplePair (levelSpacing D.L (k + 1)) P) +
        realFluctuationAt D N K k t b (actualShift D N K k)
          (fourthPotential D (combOrder ι) D.aorb D.datumRadius D.uniquenessRadius N K
            (stepMean D N) k t b old (actualShift D N K k)) X z P := by
  rw [actualStep_eq, realStepOutput_succ]
  rw [pairDescent_triplePair
    (isPairFunction_realFluctuationAt_of_logDefined D N K k hn t R hR b old X z _ hlog) hP]

omit [NeZero (cubeCount (towerSize D.L N K) D.w D.L k)]
  [NeZero (cubeCount (towerSize D.L N K) D.M D.L k)] in
/-- At height zero the entire actual fluctuation depends only on the pair. All four
families of its fourth potential are empty (L41166); no logarithm-domain or selector
existence premise is needed for this equality of the total first-step operations. -/
theorem realFluctuationAt_zero_actualShift_congr
    [NeZero (cubeCount (towerSize D.L N K) D.w D.L 0)]
    [NeZero (cubeCount (towerSize D.L N K) D.M D.L 0)] (t : ℝ)
    (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n))
    (old : EarlierArray ι n D.L N K D.M 0) (X : Region ι D.L N K D.M 1)
    (z : ι → ZMod (towerSize D.L N (K - 1)))
    {P P' : Triple ι n (BareSite ι D.L N K)}
    (hP : triplePair (levelSpacing D.L 1) P = triplePair (levelSpacing D.L 1) P') :
    realFluctuationAt D N K 0 t b (actualShift D N K 0)
        (fourthPotential D (combOrder ι) D.aorb D.datumRadius D.uniquenessRadius N K
          (stepMean D N) 0 t b old (actualShift D N K 0)) X z P =
      realFluctuationAt D N K 0 t b (actualShift D N K 0)
        (fourthPotential D (combOrder ι) D.aorb D.datumRadius D.uniquenessRadius N K
          (stepMean D N) 0 t b old (actualShift D N K 0)) X z P' := by
  apply realFluctuationAt_actualShift_congr D N K 0 t b _ X z hP
  intro Y B
  simp only [fourthPotential, fourthPotentialAt_zero]

omit [NeZero (cubeCount (towerSize D.L N K) D.w D.L k)]
  [NeZero (cubeCount (towerSize D.L N K) D.M D.L k)] in
/-- The full first-step fluctuation is a function of the pair on every set of triples,
in particular on the entire analytic core (II-16-13, II-53-23 at height zero). -/
theorem isPairFunction_realFluctuationAt_zero
    [NeZero (cubeCount (towerSize D.L N K) D.w D.L 0)]
    [NeZero (cubeCount (towerSize D.L N K) D.M D.L 0)] (t : ℝ)
    (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n))
    (old : EarlierArray ι n D.L N K D.M 0) (X : Region ι D.L N K D.M 1)
    (z : ι → ZMod (towerSize D.L N (K - 1)))
    (𝒰 : Set (Triple ι n (BareSite ι D.L N K))) :
    IsPairFunction ι n 𝒰 (levelSpacing D.L 1)
      (realFluctuationAt D N K 0 t b (actualShift D N K 0)
        (fourthPotential D (combOrder ι) D.aorb D.datumRadius D.uniquenessRadius N K
          (stepMean D N) 0 t b old (actualShift D N K 0)) X z) :=
  fun _ _ _ _ hP ↦ realFluctuationAt_zero_actualShift_congr D N K t b old X z hP

omit [NeZero (cubeCount (towerSize D.L N K) D.w D.L k)]
  [NeZero (cubeCount (towerSize D.L N K) D.M D.L k)] in
/-- At the actual first step the pair descent reads the full fluctuation at every
representative in the source core (II-16-13, II-53-25 at height zero). This is an identity
of the constructed operations, without a convergence, holomorphy or bound claim. -/
theorem actualStep_zero_apply_triplePair
    [NeZero (cubeCount (towerSize D.L N K) D.w D.L 0)]
    [NeZero (cubeCount (towerSize D.L N K) D.M D.L 0)] (t : ℝ)
    (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n))
    (old : EarlierArray ι n D.L N K D.M 0) (X : Region ι D.L N K D.M 1)
    (z : ι → ZMod (towerSize D.L N (K - 1))) (g : ℝ)
    {P : Triple ι n (BareSite ι D.L N K)}
    (hP : P ∈ analyticCoreTriple D (combOrder ι) D.aorb N K (stepMean D N) 1
      (domainSites (towerSize D.L N K) D.M D.L 1 X) D.α₀ D.α₁ D.α₀) :
    actualStep D b N K 0 t old 1 X z g (triplePair (levelSpacing D.L 1) P) =
      normalizerPointed D N K (flatGap D.flatGapConstant) D.Ca (connectedFormRate D.L D.δcv)
          b 1 X z g (triplePair (levelSpacing D.L 1) P) +
        realFluctuationAt D N K 0 t b (actualShift D N K 0)
          (fourthPotential D (combOrder ι) D.aorb D.datumRadius D.uniquenessRadius N K
            (stepMean D N) 0 t b old (actualShift D N K 0)) X z P := by
  rw [actualStep_eq, realStepOutput_succ]
  rw [pairDescent_triplePair (isPairFunction_realFluctuationAt_zero D N K t b old X z _) hP]

end LatticeGauge.LargeField
