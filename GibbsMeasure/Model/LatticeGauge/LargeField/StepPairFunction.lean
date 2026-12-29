/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ActualStepDomain

/-!
# Dependence of the actual YM3 potentials on the pair

YM3_main.tex @5d883a6, II-16-13 (L37263–37272), II-41-79 (L39125–39129): equality of the
represented pair preserves the actual shift, the Jacobian, gauge and action potentials,
and the local Gaussian data. These identities hold for the total definitions; they need
no existence or differentiability premise and restrict to every source core.

The fourth potential additionally uses `shiftTriple` in the narrow and wide substitutions.
Its dependence on the pair needs the logarithm-domain identity for that substitution.
This file does not infer that identity or the pair-function property of the fluctuation
contribution from the pair-function properties of the three elementary potentials.
-/

@[expose] public section

noncomputable section

namespace LatticeGauge.LargeField

open scoped Matrix.Norms.L2Operator

variable {ι n κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]

omit [Fintype ι] in
/-- Restricting two representations of the same pair gives the same restricted pair
(II-16-16, L37219–37223), including the incident crossing bonds. -/
theorem triplePair_restrictTriple_congr (D : ConstructionData ι n) (N K : ℕ) {j' j : ℕ}
    (h : j ≤ j') (Ξ : Set (BareSite ι D.L N K))
    {P P' : Triple ι n (BareSite ι D.L N K)}
    (hP : triplePair (levelSpacing D.L j') P = triplePair (levelSpacing D.L j') P') :
    triplePair (levelSpacing D.L j) (restrictTriple D N K j' j Ξ P) =
      triplePair (levelSpacing D.L j) (restrictTriple D N K j' j Ξ P') := by
  classical
  have hJ : P.2.2 = P'.2.2 := by
    funext l
    exact Subtype.ext (congrFun (congrArg Prod.snd hP) l)
  refine Prod.ext (funext fun l ↦ ?_) ?_
  · by_cases hl : l.Meets (Pi.single · 1) Ξ
    · rw [triplePair_restrictTriple_of_meets h hl, triplePair_restrictTriple_of_meets h hl]
      exact congrFun (congrArg Prod.fst hP) l
    · simp only [triplePair, twistedField, restrictTriple, hl, ite_false]
  · simp only [triplePair, restrictTriple, hJ]

variable (D : ConstructionData ι n) [NeZero D.L] (N K k : ℕ) [NeZero N]
    {P P' : Triple ι n (BareSite ι D.L N K)}

omit [NeZero D.L] [NeZero N] in
/-- The step block field is determined by the configuration of the pair (L38770–38772). -/
theorem stepBlockField_congr
    (hP : triplePair (levelSpacing D.L (k + 1)) P =
      triplePair (levelSpacing D.L (k + 1)) P') :
    stepBlockField n D.L N K k P = stepBlockField n D.L N K k P' := by
  simp only [stepBlockField, levelBlockField, bareField, hP]

variable [Fintype κ]

/-- The Jacobian potential depends only on the pair (II-41-37, II-41-79). -/
theorem jacobianPotential_congr (t : ℝ)
    (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n))
    (Y : Region ι D.L N K D.M k) (B : NonpivotCoord κ D N K k Y → ℂ)
    (hP : triplePair (levelSpacing D.L (k + 1)) P =
      triplePair (levelSpacing D.L (k + 1)) P') :
    jacobianPotential D N K k t b Y P B = jacobianPotential D N K k t b Y P' B := by
  simp only [jacobianPotential, stepBlockField_congr D N K k hP]

/-- The gauge potential depends only on the pair (II-41-36, II-41-79). -/
theorem gaugePotential_congr (t : ℝ)
    (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n))
    (Y : Region ι D.L N K D.M k) (B : NonpivotCoord κ D N K k Y → ℂ)
    (hP : triplePair (levelSpacing D.L (k + 1)) P =
      triplePair (levelSpacing D.L (k + 1)) P') :
    gaugePotential D N K k t b Y P B = gaugePotential D N K k t b Y P' B := by
  simp only [gaugePotential, stepBlockField_congr D N K k hP]

omit [Fintype κ] in
/-- The constructed shift depends only on the pair (II-51-35, II-51-52).
Its maps, propagators and row datum are equal before selecting a decoupled triple. -/
theorem actualShift_congr (Y : Region ι D.L N K D.M k)
    (𝒜 : NonpivotField ι n D.L (towerSize D.L N (K - (k + 1))))
    (s : Cubes ι D.L N K D.M k → ℂ)
    (hP : triplePair (levelSpacing D.L (k + 1)) P =
      triplePair (levelSpacing D.L (k + 1)) P') :
    actualShift D N K k Y P 𝒜 s = actualShift D N K k Y P' 𝒜 s := by
  have hsource : shiftSource D N K k Y P 𝒜 = shiftSource D N K k Y P' 𝒜 := by
    unfold shiftSource
    rw [stepBlockField_congr D N K k hP]
  have hrow : shiftRowDatum D N K k Y P 𝒜 = shiftRowDatum D N K k Y P' 𝒜 := by
    funext c
    exact congrFun hsource _
  unfold actualShift responseShift
  split
  · rfl
  · simp only [shiftResponseMaps, shiftPropagators, shiftPair, stepPair, hP, hrow]

/-- The action potential at the constructed shift depends only on the pair (II-41-79).
This includes both the height-zero formula and the shifted rooted differences. -/
theorem actionPotentialAt_actualShift_congr (t : ℝ)
    (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n))
    (Y : Region ι D.L N K D.M k) (B : NonpivotCoord κ D N K k Y → ℂ)
    (hP : triplePair (levelSpacing D.L (k + 1)) P =
      triplePair (levelSpacing D.L (k + 1)) P') :
    actionPotentialAt D N K k t b (actualShift D N K k) Y P B =
      actionPotentialAt D N K k t b (actualShift D N K k) Y P' B := by
  cases k with
  | zero =>
    have hf : firstStepAction D N K t b Y P = firstStepAction D N K t b Y P' := by
      funext B
      simp only [firstStepAction, bareField, hP, stepBlockField_congr D N K 0 hP]
    simp only [actionPotentialAt_zero, firstStepActionPotential, hf]
  | succ k =>
    simp only [actionPotentialAt_succ, shiftedActionPotentialOn, shiftedActionOn,
      actualShift_congr D N K (k + 1) _ _ _ hP, bareField, hP]

/-- The elementary interaction at the actual shift depends only on the pair (II-41-42,
II-41-79). -/
theorem interactionPotentialAt_actualShift_congr (t : ℝ) (τ : ℂ)
    (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n))
    (Y : Region ι D.L N K D.M k) (B : NonpivotCoord κ D N K k Y → ℂ)
    (hP : triplePair (levelSpacing D.L (k + 1)) P =
      triplePair (levelSpacing D.L (k + 1)) P') :
    interactionPotentialAt D N K k t τ b (actualShift D N K k) Y P B =
      interactionPotentialAt D N K k t τ b (actualShift D N K k) Y P' B := by
  rw [interactionPotentialAt, interactionPotentialAt, jacobianPotential_congr D N K k t b Y B hP,
    gaugePotential_congr D N K k t b Y B hP,
    actionPotentialAt_actualShift_congr D N K k t b Y B hP]

/-- The local Gaussian data depend only on the pair (II-38-12/15). No inverse domain is
inferred from this equality of the total matrix formulas. -/
theorem localGaussian_congr [DecidableEq κ]
    [NeZero (cubeCount (towerSize D.L N K) D.w D.L k)]
    (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n))
    (R : Region ι D.L N K D.M (k + 1)) (Z₀ : Region ι D.L N K D.M k)
    (s : Cubes ι D.L N K D.M (k + 1) → ℂ)
    (hP : triplePair (levelSpacing D.L (k + 1)) P =
      triplePair (levelSpacing D.L (k + 1)) P') :
    localGaussian D N K k b R Z₀ P s = localGaussian D N K k b R Z₀ P' s := by
  simp only [localGaussian, stepPair, hP]

/-- The three elementary potentials in `realFluctuationAt` are functions of the pair on
the entire source core (II-16-13; the pair clause of II-41-79), with the actual shift and
the restrictions to `Y` used by the step. No restriction to a single real frame is imposed.
The pair clause for the fourth potential and for the full fluctuation term is separate. -/
theorem isPairFunction_actualPotentials_core (t : ℝ)
    (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n))
    (X : Region ι D.L N K D.M (k + 1)) (Y : Region ι D.L N K D.M k)
    (B : NonpivotCoord κ D N K k Y → ℂ) :
    let 𝒰 := analyticCoreTriple D (combOrder ι) D.aorb N K (stepMean D N) (k + 1)
      (domainSites (towerSize D.L N K) D.M D.L (k + 1) X) D.α₀ D.α₁ D.α₀
    IsPairFunction ι n 𝒰 (levelSpacing D.L (k + 1))
        (fun P ↦ jacobianPotential D N K k t b Y (restrictToRegion D N K k Y P) B) ∧
      IsPairFunction ι n 𝒰 (levelSpacing D.L (k + 1))
        (fun P ↦ gaugePotential D N K k t b Y (restrictToRegion D N K k Y P) B) ∧
      IsPairFunction ι n 𝒰 (levelSpacing D.L (k + 1))
        (fun P ↦ actionPotentialAt D N K k t b (actualShift D N K k) Y
          (restrictToRegion D N K k Y P) B) := by
  have hr {P P' : Triple ι n (BareSite ι D.L N K)}
      (hP : triplePair (levelSpacing D.L (k + 1)) P =
        triplePair (levelSpacing D.L (k + 1)) P') :
      triplePair (levelSpacing D.L (k + 1)) (restrictToRegion D N K k Y P) =
        triplePair (levelSpacing D.L (k + 1)) (restrictToRegion D N K k Y P') :=
    triplePair_restrictTriple_congr D N K le_rfl _ hP
  exact ⟨fun _ _ _ _ hP ↦ jacobianPotential_congr D N K k t b Y B (hr hP),
    fun _ _ _ _ hP ↦ gaugePotential_congr D N K k t b Y B (hr hP),
    fun _ _ _ _ hP ↦ actionPotentialAt_actualShift_congr D N K k t b Y B (hr hP)⟩

end LatticeGauge.LargeField
