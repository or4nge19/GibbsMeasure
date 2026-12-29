/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.FluctuationContribution
public import GibbsMeasure.Model.LatticeGauge.LargeField.GaussianCoefficients
public import GibbsMeasure.Model.LatticeGauge.LargeField.OneTermPotential

/-!
# The real step at a fourth potential

`YM3/YM3_main.tex` @5d883a6 (YM3), the actual output of a step `k → k + 1` (II-53-25,
L42298–42307; rs113 (6.7)) on the real diagonal `t = x` of the real progression
(eq:real-progression-recursion, L43788–43798), where `τ = x/t = 1`: `𝕍^q = 0`, `𝐆_1 = 0`
(L43798) and the Gaussian structure is unscaled (II-53-18 at `τ = 1`), so
`E^{(k+1)} = 𝐍^{(k+1)} + 𝐅[𝕍′]`. The local input (Definition II-53-12, L41430–41474) is the
constructed one at a GIVEN shift family `𝔥` (`ShiftFamily`; the source stages the shift so,
L38999–39025; no hypothesis on it):

* `restrictToRegion D N K k Y P`: `P|_Y`, the restriction of a triple of level `k + 1` to the sites
  of a region `Y` of level `k` (II-16-16 at one level, `λ = 1`; "All restrictions of triples in this
  subsection are at level `k + 1`", L41476).
* `realFluctuationAt D N K k t b 𝔥 V' X z P`: `𝐅[𝕍′](X, P, z)` (II-53-23, L41578–41582) at
  `τ = 1`: `fluctuationSiteTerm` with the local Gaussian data on `R = X` (`localGaussian`,
  II-38-15), the Jacobian, gauge and action potentials (`jacobianPotential`, `gaugePotential`,
  `actionPotentialAt` at `𝔥`) and the fourth potential `𝕍′` evaluated at the restrictions of `P`
  ("with the Gaussian data on `R = X` and the potentials evaluated at restrictions of `P`",
  L41563–41564), the threshold `𝔟(t)` (`stepThreshold`, L43760), one colour basis `b` for the
  coordinates, the forms and the bond sizes.
* `realStepOutput D oc aorb A N K k t γ Ca δa b 𝔥 V'`: the pointed family `𝐍^{(k+1)} + 𝐅[𝕍′]`,
  only in the slot `k + 1` (rs113 §9 Lane D), the fluctuation term read on the pairs by its
  pair descent (`pairDescent`, II-16-13) on the core `𝒰°_{k+1}(X; α₀, α₁)` of the progression
  (II-147-20, L43805–43806; `analyticCoreTriple` at the construction's radii);
  `realStepOutput_succ`, `realStepOutput_of_ne`.
* `interpolatedPotential_one_eq_interactionPotentialAt`: at the actual potentials, the interpolated
  interaction at `v = 1` is `𝕍^int = 𝕍^J + 𝕍^G + τ𝕍^A` (II-41-42, `interactionPotentialAt`),
  under the `C²` hypothesis on the ray and `g′(0) = 0` (`interpolatedPotential_one`).

`𝐅[𝕍′]` is the source's operation on a fourth-potential family (II-53-23: "`𝐅[𝕍′](X, P, z)`";
Proposition II-53-39 is stated for every local input `𝕍′`). The actual step is its value at the
fourth potential `𝕍′[𝔤]` of the earlier array (II-52-78), owed by Lane C (YM3-C r7: on the octet
evaluation `E^□`, II-48-33, Lane B, and the near lift `z_X`, II-15-10): then
`actualStep … old := realStepOutput … (fourthPotential … old)` (Divergences
YM3-STEP-D-STEP-BLOCKED). The general step `τ = x/t ≠ 1` also needs `𝐆_τ` and `𝕍^q`, i.e. the
gauge-fixing operator `Ĝ_□(P)` (II-41-31, Lane C); the real progression reads only `τ = 1`.

The core reads, as `analyticCore`, the background data: the combs `oc`, the class constant
`a_orb` and YM3's one-step real maps `A` (`𝓜`, owed by W118) as parameters, and the normalizer the
existence-only constants `γ, C_a, δ_a` of YM3-C (R5-1).
-/

@[expose] public section

noncomputable section

open Finset

namespace LatticeGauge.LargeField

variable {ι n κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Fintype κ]
  [DecidableEq κ]

/-- **The restriction of a triple to a region of the step** `P|_Y` (II-16-16 at one level,
L37219–37223; L41476): `restrictTriple` at `j' = j = k + 1` (`λ = 1`) on the bare sites of the
level-`k` region `Y`. -/
noncomputable def restrictToRegion (D : ConstructionData ι n) [NeZero D.L] (N K k : ℕ)
    (Y : Region ι D.L N K D.M k) (P : Triple ι n (BareSite ι D.L N K)) :
    Triple ι n (BareSite ι D.L N K) :=
  restrictTriple D N K (k + 1) (k + 1) (domainSites (towerSize D.L N K) D.M D.L k Y) P

/-- **The fluctuation contribution of the real step** `𝐅[𝕍′](X, P, z)` at `τ = 1` (II-53-23,
L41578–41582; II-20-115, L41559–41577): the site term `∑_b h_z(b) (E^χ + E^•[𝕍′])(X, b; P)` with
`𝕍^q = 0`, the local Gaussian data on `R = X` at `P` (`localGaussian`), the potentials
`𝕍^J, 𝕍^G, 𝕍^A` (at the shift family `𝔥`) and `𝕍′` at the restrictions `P|_Y`, the threshold
`𝔟(t) = A₁ (log t)^{𝔭₀}`, and one colour basis `b`. -/
noncomputable def realFluctuationAt (D : ConstructionData ι n) [NeZero D.L] (N K k : ℕ)
    [NeZero N] [NeZero (cubeCount (towerSize D.L N K) D.w D.L k)]
    [NeZero (cubeCount (towerSize D.L N K) D.M D.L k)] (t : ℝ)
    (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (𝔥 : ShiftFamily ι n D N K k)
    (V' : (Y : Region ι D.L N K D.M k) → Triple ι n (BareSite ι D.L N K) →
      (NonpivotCoord κ D N K k Y → ℂ) → ℂ)
    (X : Region ι D.L N K D.M (k + 1)) (z : ι → ZMod (towerSize D.L N (K - (k + 1))))
    (P : Triple ι n (BareSite ι D.L N K)) : ℂ :=
  fluctuationSiteTerm D N K k b (stepThreshold D t) 1 (fun _ _ ↦ 0)
    (fun Y B ↦ jacobianPotential D N K k t b Y (restrictToRegion D N K k Y P) B)
    (fun Y B ↦ gaugePotential D N K k t b Y (restrictToRegion D N K k Y P) B)
    (fun Y B ↦ actionPotentialAt D N K k t b 𝔥 Y (restrictToRegion D N K k Y P) B)
    (fun Y B ↦ V' Y (restrictToRegion D N K k Y P) B)
    (fun Z₀ s ↦ localGaussian D N K k b X Z₀ P s) X z

/-- **The output of the real step at a fourth potential** `E^{(k+1)} = 𝐍^{(k+1)} + 𝐅[𝕍′]`
(II-53-25, L42298–42307, at `τ = 1`: `𝐆_1 = 0`, L43798), only in the slot `k + 1` (rs113 §9
Lane D): the pointed normalizer (`normalizerPointed`, II-44-21) plus the pair descent
(`pairDescent`, II-16-13) of `realFluctuationAt` on the core `𝒰°_{k+1}(X; α₀, α₁)`
(`analyticCoreTriple` on the bare sites of `X`, II-147-20) at the spacing `η_{k+1}`. -/
noncomputable def realStepOutput (D : ConstructionData ι n) [NeZero D.L] (oc : List ι)
    (aorb : ℝ) (N K : ℕ) [NeZero N]
    (A : (i : ℕ) → LevelField ι n D.L N (i + 1) → LevelField ι n D.L N i) (k : ℕ)
    [NeZero (cubeCount (towerSize D.L N K) D.w D.L k)]
    [NeZero (cubeCount (towerSize D.L N K) D.M D.L k)] (t γ Ca δa : ℝ)
    (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (𝔥 : ShiftFamily ι n D N K k)
    (V' : (Y : Region ι D.L N K D.M k) → Triple ι n (BareSite ι D.L N K) →
      (NonpivotCoord κ D N K k Y → ℂ) → ℂ) :
    Pointed ι n D.L N K D.M
  | 0, _, _, _, _ => 0
  | i + 1, X, z, g, Q =>
    if h : i = k then by
      subst h
      exact normalizerPointed D N K γ Ca δa b (i + 1) X z g Q +
        pairDescent (analyticCoreTriple D oc aorb N K A (i + 1)
            (domainSites (towerSize D.L N K) D.M D.L (i + 1) X) D.α₀ D.α₁ D.α₀)
          (levelSpacing D.L (i + 1)) (realFluctuationAt D N K i t b 𝔥 V' X z) Q
    else 0

/-- **The slot of the real step** (II-53-25): `E^{(k+1)} = 𝐍^{(k+1)} + 𝐅[𝕍′]` on the pairs. -/
theorem realStepOutput_succ (D : ConstructionData ι n) [NeZero D.L] (oc : List ι)
    (aorb : ℝ) (N K : ℕ) [NeZero N]
    (A : (i : ℕ) → LevelField ι n D.L N (i + 1) → LevelField ι n D.L N i) (k : ℕ)
    [NeZero (cubeCount (towerSize D.L N K) D.w D.L k)]
    [NeZero (cubeCount (towerSize D.L N K) D.M D.L k)] (t γ Ca δa : ℝ)
    (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (𝔥 : ShiftFamily ι n D N K k)
    (V' : (Y : Region ι D.L N K D.M k) → Triple ι n (BareSite ι D.L N K) →
      (NonpivotCoord κ D N K k Y → ℂ) → ℂ)
    (X : Region ι D.L N K D.M (k + 1)) (z : ι → ZMod (towerSize D.L N (K - (k + 1)))) (g : ℝ)
    (Q : Pair ι n (BareSite ι D.L N K)) :
    realStepOutput D oc aorb N K A k t γ Ca δa b 𝔥 V' (k + 1) X z g Q =
      normalizerPointed D N K γ Ca δa b (k + 1) X z g Q +
        pairDescent (analyticCoreTriple D oc aorb N K A (k + 1)
            (domainSites (towerSize D.L N K) D.M D.L (k + 1) X) D.α₀ D.α₁ D.α₀)
          (levelSpacing D.L (k + 1)) (realFluctuationAt D N K k t b 𝔥 V' X z) Q := by
  simp only [realStepOutput, dite_true]

/-- **The real step populates only its slot**: every slot other than `k + 1` is zero. -/
theorem realStepOutput_of_ne (D : ConstructionData ι n) [NeZero D.L] (oc : List ι)
    (aorb : ℝ) (N K : ℕ) [NeZero N]
    (A : (i : ℕ) → LevelField ι n D.L N (i + 1) → LevelField ι n D.L N i) (k : ℕ)
    [NeZero (cubeCount (towerSize D.L N K) D.w D.L k)]
    [NeZero (cubeCount (towerSize D.L N K) D.M D.L k)] (t γ Ca δa : ℝ)
    (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (𝔥 : ShiftFamily ι n D N K k)
    (V' : (Y : Region ι D.L N K D.M k) → Triple ι n (BareSite ι D.L N K) →
      (NonpivotCoord κ D N K k Y → ℂ) → ℂ) {i : ℕ} (hi : i ≠ k + 1) :
    realStepOutput D oc aorb N K A k t γ Ca δa b 𝔥 V' i = 0 := by
  funext X z g Q
  rcases i with _ | i
  · rfl
  · have : i ≠ k := fun h ↦ hi (by rw [h])
    simp only [realStepOutput, this, dite_false]
    rfl

omit [DecidableEq κ] in
/-- **At the actual potentials the interpolation at `v = 1` is `𝕍^int`** (II-20-105 at `v = 1`,
II-41-42, L39089–39091): `𝕍^int_1(Y; B) = 𝕍^J + 𝕍^G + τ𝕍^A = interactionPotentialAt`, if the ray
`g(x) = [𝕍^G + τ𝕍^A](Y; P, x B)` is `C²` on `[0, 1]` with `g′(0) = 0`; `g(0) = 0` is
`gaugePotential_apply_zero` and `actionPotentialAt_apply_zero` (the source's "vanish through degree
two", L39093–39096, gives both hypotheses; they are owed with the holomorphy of Proposition
II-41-79). -/
theorem interpolatedPotential_one_eq_interactionPotentialAt (D : ConstructionData ι n)
    [NeZero D.L] (N K k : ℕ) [NeZero N] (t : ℝ) (τ : ℂ)
    (b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)) (𝔥 : ShiftFamily ι n D N K k)
    (P : Triple ι n (BareSite ι D.L N K)) (Y : Region ι D.L N K D.M k)
    (B : NonpivotCoord κ D N K k Y → ℂ)
    (hg : ∀ x ∈ Set.uIcc 0 1, ContDiffAt ℝ 2 (fun x : ℝ ↦ gaugePotential D N K k t b Y P
      ((x : ℂ) • B) + τ * actionPotentialAt D N K k t b 𝔥 Y P ((x : ℂ) • B)) x)
    (h1 : deriv (fun x : ℝ ↦ gaugePotential D N K k t b Y P ((x : ℂ) • B) +
      τ * actionPotentialAt D N K k t b 𝔥 Y P ((x : ℂ) • B)) 0 = 0) :
    interpolatedPotential D N K k τ (fun Y B ↦ jacobianPotential D N K k t b Y P B)
        (fun Y B ↦ gaugePotential D N K k t b Y P B)
        (fun Y B ↦ actionPotentialAt D N K k t b 𝔥 Y P B) (fun _ ↦ 1) Y B =
      interactionPotentialAt D N K k t τ b 𝔥 Y P B := by
  have h0 : gaugePotential D N K k t b Y P 0 + τ * actionPotentialAt D N K k t b 𝔥 Y P 0 = 0 := by
    rw [gaugePotential_apply_zero, actionPotentialAt_apply_zero, mul_zero, add_zero]
  rw [interpolatedPotential_one D N K k τ _ _ _ Y B hg h0 h1, interactionPotentialAt]

end LatticeGauge.LargeField
