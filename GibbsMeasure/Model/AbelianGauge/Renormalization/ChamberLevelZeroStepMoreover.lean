/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelZeroFiniteBoundStep
public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroStepActivity
public import GibbsMeasure.Model.AbelianGauge.Renormalization.StepScalars
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberMassCounterterm
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberScaledCorrection

/-!
# The exact step at level zero with its Moreover clauses, at one datum

QED3.tex 31a47c5 thm:rgnl-current-step at `k = 0`: the exact step eq:rgnl-exact-step
(l.12702–12706) on `A' ∈ Dom_1`, `𝒞' ∈ 𝔛_1` together with "Moreover `𝓔⁺ ∈ K_{k+1}^x`" and
eq:rgnl-activity-step-bound (l.12717–12722) at `𝓔 = 0`, the data `m⁺ = L m`,
`ε^{v,+} = L³(ε^v + δε_0^0)` (l.12732–12738) and "In particular
`0 ≤ ε^{v,+} - L³ ε^v ≤ L³ q^7`" (l.12739–12741), in an existential frame; the integral of the
step eq:rgnl-integrated-step (l.12710–12716) is not in it.

* `exists_pow_chargeCeiling_stepTransform_eq_chamberInputDensity_levelZero_and_moreover`: one
  statement, at one datum.

## References

* QED3.tex 31a47c5: l.6237–6238, l.8688–8689, l.11247–11268, l.12688–12690, l.12699–12741,
  l.20847–20849, l.20912–20921, l.21016–21018, l.21145–21148.
-/

@[expose] public section

noncomputable section

open Finset Matrix MeasureTheory ExteriorAlgebra
open LatticeGauge LatticeGauge.Abelian AffineSignedPerm

namespace AbelianGauge

open Extraction Polymer SimpleGraph EuclideanSpace CubicalCell

section LevelZeroStepMoreover

/-- **thm:rgnl-current-step at `k = 0`: the exact step and its Moreover clauses at one datum, in
an existential frame** (QED3.tex 31a47c5 eq:rgnl-exact-step l.12702–12706 on `A' ∈ Dom_1`,
`𝒞' ∈ 𝔛_1`, l.12699–12701; l.12717–12741 at `𝓔 = 0`), ONE statement, a THEOREM. SAID FIRST, WHAT
IS WEAKER THAN THE PRINT: the frames of the two statements it joins
(`exists_pow_chargeCeiling_stepTransform_eq_chamberInputDensity_levelZero`, its docstring lists
the frame of the step, and
`exists_chargeCeiling_levelZeroStepActivity_mem_chamberRealActivitySpace`); `𝓔⁺ ∈ K_1^x` is
stated for the carrier's `𝓔⁺ = 𝓛δE_0^det + E_0^*(m, 0)` (the cornered determinant term; for the
printed `𝓔⁺` the membership is a REDUCTION on the reading of the determinant blocks, as that
statement's docstring says) restricted to the level-one connection domain; the matrix of the step
is `Γ = γ_5` (`chamberGammaFive`, the one at which the activity bound is stated; the step holds at
every `Γ` of its conditions); added to the frame of the step: the rate `κ ≥ 7κ₀ + 7` with
`κ ≤ L(κ - 6κ₀ - 4) - 1`, MBM1's reflection eigenbasis, the Hölder exponent `0 < α_h < 1`, the
constants `γ_d > 0`, `a' ≥ 0` of the zero-row bounds (existential, before `M`), the constants
`C^F ≥ 32 a' e^{27(κ+2)}`, `C_P^{ph}`, `γ_w ≥ 0` of `C_d` with the fixed charge condition
`8 c_rb L³ C_d M³ q^{2ε} ≤ 1` (l.12688–12690), the fixed-range condition
`12 e^{-p_0²/2} ≤ q^7` at `p_0 = (-log q)^p` (eq:rgnl-fixed-smallness, l.11247–11263), an odd
`K' ≥ 13` with `M (-log q)² ≤ L M K'`, the antiperiodic character `e^{i q α_χ} = -1`, a real mass
slot `m`; the clauses with `𝓔 ≠ 0` (there is no incoming activity at level zero) and the mass and
vacuum bounds at `𝓔 ≠ 0` are not stated. NOT IN THIS STATEMENT: eq:rgnl-integrated-step
(l.12710–12716), the integral of the step (at an external field of `𝔛_1` it is
`exists_pow_chargeCeiling_berezin_chamberInputDensity_eq_setIntegral_levelZero_externalField`,
not composed with this statement). THE ORDER IS THE PRINT'S: after the fixed parameters
and `p`, the constants `γ_d`, `a'`, every sufficiently large power `M` of `L`, then one charge
ceiling `ē` that depends on `M` (the least of the two ceilings and `1`). CONCLUSION, clause by
clause against l.12702–12741 at `k = 0`: (M0) the exact step eq:rgnl-exact-step, its output the
density of level one with the data of l.12734–12737: activity
`𝓔⁺ = 𝓛δE_0^det + E_0^*(m, 0)` (the `reblockFamily` of the determinant shift plus
`levelZeroScaledCorrection`), MASS SLOT `m⁺ = L m` (the argument `(L : ℂ) * m`, l.12735, so
eq:rgnl-mass-step-bound l.12723–12724 holds at `𝓔 = 0` with equality), vacuum
`ε^{v,+} = L³(ε^v + δε_0^0)` (l.12736–12737, `δε_0^0` the box energy `sliceBoxEnergy` at
`p_0 = (-log q)^p`); (M1) `𝓔⁺ ∈ K_1^x` (l.12717): the restriction of that activity to the
level-one connection domain (charge `e_1 = L^{1/2} q`, radius `L M`) is the family of an element
`E` of `chamberRealActivitySpace`; (M2) eq:rgnl-activity-step-bound at `𝓔 = 0` (l.12719–12721):
its norm is at most `e_1^{1/4-2ε} + q^{1/4-6ε}`; (M4) "In particular" (l.12739–12741):
`ε^{v,+} - L³ ε^v = L³ δε_0^0` with `0 ≤ L³ δε_0^0 ≤ L³ q^7` (so eq:rgnl-vacuum-step-bound
l.12726–12727 holds at `𝓔 = 0`). Proof: the two statements at one datum (`m := μ`, `e := q`,
`m' := m`, the four polymer families `:= 𝒳`, `Γ := γ_5`, `b_L = 1/L`), the box energy bound
`sliceBoxEnergy_rpow_neg_log_nonneg_and_le_pow_seven`. BINDER ORDER: `κb`, `G`, `ρ`, `κ`, `L`, `ε`,
`bE`, `θ`, `α_h`, `p`; `∃ γ_d`, `∃ a'`; `∀ᶠ M`; `∃ ē`; `q`; `C^F`, `C_P^{ph}`, `γ_w` with their
conditions; the fixed-range condition; `K'` with its conditions; `μ`; `α_χ`; then the data of the
step as in the step's statement, with the reality of `m` after its bound. -/
theorem exists_pow_chargeCeiling_stepTransform_eq_chamberInputDensity_levelZero_and_moreover
    {κb : Type*} [Fintype κb] {G : Type*}
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {κ : ℝ} (hκ : 7 * decay₀ + 7 ≤ κ) (L : ℕ) [NeZero L]
    (hLo : Odd L) (hL5 : 5 ≤ L) (hLκ : κ ≤ L * (κ - 6 * decay₀ - 4) - 1) {ε : ℝ} (hε : 0 < ε)
    (hε' : ε ≤ 1 / 200) (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (hb : IsReflectionEigenbasis bE) {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ < 1) {αh : ℝ}
    (hαh0 : 0 < αh) (hαh1 : αh < 1) (p : ℝ) :
    ∃ γd : ℝ, 0 < γd ∧ ∃ a' : ℝ, 0 ≤ a' ∧ (∀ t : ℕ → ℕ, IsZeroRowConstant ρ L αh γd a' t) ∧
    ∀ᶠ M : ℕ in Filter.map (L ^ ·) Filter.atTop, ∀ [NeZero M], ∃ ē : ℝ, 0 < ē ∧
      ∀ q : ℝ, 0 < q → q ≤ ē → 0 < (-Real.log q) ^ p ∧
      ∀ CF CPph γw : ℝ, 0 ≤ γw → 32 * a' * Real.exp (27 * (κ + 2)) ≤ CF →
      8 * (sizeConst * count₀) * (L : ℝ) ^ 3 * determinantCalibConst CF CPph γw M * (M : ℝ) ^ 3 *
        q ^ (2 * ε) ≤ 1 →
      12 * Real.exp (-((-Real.log q) ^ p) ^ 2 / 2) ≤ q ^ 7 →
      ∀ (K' : ℕ) [NeZero K'], 13 ≤ K' → Odd K' →
      (M : ℝ) * (-Real.log q) ^ 2 ≤ ((L * (M * K') : ℕ) : ℝ) →
      ∀ μ : ℝ, 0 < μ → μ ≤ 1 → ∀ αχ : Set.powersetCard (Fin 3) 1 → ℝ,
      (∀ ν, Complex.exp (Complex.I * q * αχ (Set.powersetCard.ofSingleton ν)) = -1) →
      ∀
    (α : ℝ) (_ : 0 ≤ α) (εv m : ℂ) (_ : ‖m‖ ≤ 8 * q ^ (3 / 4 - 8 * ε)) (_ : starRingEnd ℂ m = m)
    (𝔓 : Finset (Fin 3 → ZMod (L * K')) →
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) → ℂ)
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((Fin 3 → ZMod (M * K')) × (Fin 2 ⊕ Fin 2))]
    (p₀ : ℝ) [Fact (0 < p₀)] (_ : p₀ = (-Real.log q) ^ p)
    (A' : LatticeLink (Fin 3 → ZMod (M * K')) (Fin 3) → ℝ)
    (C' : LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ)
    (h₀ : L ^ 0 * (L * (M * K')) = L * (M * K')) (h₁ : L * (M * K') = L ^ 0 * (L * (M * K')))
    (_ : towerSize L (M * K') 1 = L ^ 0 * (L * (M * K')))
    (h : L ^ 0 * (L * (M * K')) = L ^ (0 + 1) * (M * K'))
    (hT' : L * L ^ 0 * (M * K') = L ^ (0 + 1) * (M * K'))
    (_ : L * L ^ 0 * (M * K') = L ^ 0 * (L * (M * K')))
    (B : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)
    (_ : B = (((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (0 + 1) (M * K') h A' +
      (connectionScale L (L ^ 0) (M * K') (C', 0)).1 + chamberSeamField (L ^ 0 * (L * (M * K'))) αχ)
    {𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))}
    (_ : ∀ X, X ∈ 𝒳 ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected)
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (_ : ∀ g, wl g = activityLegWeight (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4)
      (ofLex g).1)
    (ζ₀ : (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ))
    (_ : ζ₀ = ((connectionScale L (L ^ 0) (M * K')
        (chamberPhotonField L (0 + 1) (M * K') hT' A', C')).1 +
      fun l : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) ↦
        ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K'))) αχ
        (LatticeLink.equivCubicalCell l) : ℝ) : ℂ),
      (connectionScale L (L ^ 0) (M * K') (chamberPhotonField L (0 + 1) (M * K') hT' A', C')).2))
    (_ : A' ∈ chamberPhotonDomain L (0 + 1) (M * K') (L * L ^ 0) hT' M
      ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε θ)
    (_ : C' ∈ differenceDomain (ι := Fin 3) (L * L ^ 0)
      (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 2 * ε)) (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 3 * ε)))
    (lblk : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') →
      Fin 3 → ZMod (L * K'))
    (_ : ∀ Υ, ∃ x ∈ sliceBasisSites L (M * K') Υ, cubeIndex M (L * K') x = lblk Υ)
    (φ : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
      (((Fin 3 → ZMod (M * K')) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ))
    (_ : φ =
      ((L : ℂ)⁻¹ • pairMap (ChamberDirac.terminalFieldMaps
        (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * (M * K')))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q B) i + (μ : ℂ) • 1)
        (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ torusBlockIndex L (M * K') (siteCast h₀
              v.1))
          fun v ↦ chamberBlockPhase L 0 (M * K') q B (siteCast h₀ v.1))
        (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ torusBlockIndex L (M * K') (siteCast h₀
              v.1))
          fun v ↦ chamberBlockPhase L 0 (M * K') q B (siteCast h₀ v.1))
        (1 / (L : ℝ)))ᵀ
        (ChamberDirac.terminalFieldMaps
        (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * (M * K')))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q B) i + (μ : ℂ) • 1)ᵀ
        (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ torusBlockIndex L (M * K') (siteCast h₀
              v.1))
          fun v ↦ (chamberBlockPhase L 0 (M * K') q B (siteCast h₀ v.1))⁻¹)
        (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ torusBlockIndex L (M * K') (siteCast h₀
              v.1))
          fun v ↦ (chamberBlockPhase L 0 (M * K') q B (siteCast h₀ v.1))⁻¹)
        (1 / (L : ℝ)))ᵀ))
    (u : WeightedEven (Pi.basisFun ℂ (((Fin 3 → ZMod (M * K')) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1)
    (_ : WeightedEven.val _ 1 u = ExteriorAlgebra.map φ (gaussianForm (((48 : ℂ)⁻¹ * m) •
      (1 : Matrix (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) (ChamberSite (L ^ 0 * (L
          * (M * K'))) × (Fin 2 ⊕ Fin 2)) ℂ))))
    (Ψ : Finset (Fin 3 → ZMod (L * K')) →
      WeightedEven (Pi.basisFun ℂ (((Fin 3 → ZMod (M * K')) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1)
    (_ : ∀ X ∈ connectedPolymers (L * K'), WeightedEven.val _ 1 (Ψ X) =
      ExteriorAlgebra.map (φ ∘ₗ pairMap
        (evalMatrix (1 : Matrix (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) _ ℂ)
          (Matrix.holderQuotient (s := (Fin 2 ⊕ Fin 2))
            (fun y : HolderPair (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) ↦ y.1.1)
            (fun y ↦ y.1.2) (fun y ↦ (max (ZMod.torusSupDist y.1.1.1 y.1.2.1 : ℝ) 1) ^ α)
            (fun y ↦ pairTransport q (ζ₀.1 + ζ₀.2) y.1.1.1 y.1.2.1)))
        (evalMatrix (1 : Matrix (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) _ ℂ)
          (Matrix.holderQuotient (s := (Fin 2 ⊕ Fin 2))
            (fun y : HolderPair (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) ↦ y.1.1)
            (fun y ↦ y.1.2) (fun y ↦ (max (ZMod.torusSupDist y.1.1.1 y.1.2.1 : ℝ) 1) ^ α)
            (fun y ↦ pairTransport q (-(ζ₀.1 + ζ₀.2)) y.1.1.1 y.1.2.1))))
      (levelZeroFluctuationLogarithm chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        (ZMod.torusCast (L ^ 0 * (L * (M * K')))) (fun x : Fin 3 → ZMod (L ^ 0 * (L * (M * K'))) ↦
          torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L μ
          chamberGammaFive (1 / (L : ℝ))
        (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) q α m 𝒳 bE
        p₀ wl 𝒳 𝒳 X ζ₀))
    (f : (G → ℂ) →ₗ[ℂ] (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M)
      (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (cube : ChamberSite (L * L ^ 0 * (M * K')) → (Fin 3 → ZMod K')),
      stepTransform (s := Fin 2 ⊕ Fin 2) 1 p₀
          (fun x : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ torusBlockIndex L (M * K') (siteCast h₀
            x.1))
          (fun x : ChamberSite (L ^ 0 * (L * (M * K'))) ↦
            chamberStepBlockPhase L 0 (M * K') q αχ A' C' (siteCast h₀ x.1)) (1 / L) L
          (chamberStepOutgoingPhase L 0 (M * K') q A')
          (fun z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ ↦
            chamberLevelZeroDensity ρ μ (L ^ 0 * (L * (M * K'))) q αχ εv m
            (connectedPolymers (L * K')) 𝔓
            (linkTransport h₁ (chamberBlockField L (M * K') 0 bE A' z))
            (connectionScale L (L ^ 0) (M * K') (C', 0)).1) =
      chamberInputDensity ρ ((L : ℝ) * μ) L (0 + 1) (M * K') (L * L ^ 0 * M) hT' cube
        ((L : ℝ) ^ (1 / 2 : ℝ) * q) α ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ)
        ((L : ℂ) ^ 3 * (εv + (sliceBoxEnergy (Fin 3) L κb (M * K') p₀ : ℂ))) ((L : ℂ) * m)
        (connectedPolymers K')
        (fun (Y : Finset (Fin 3 → ZMod K'))
            (C'' : LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ) ↦
          ∑ X ∈ connectedPolymers (L * K') with X.image (torusCoarse L K') = Y,
            (𝔓 X (connectionScale L (L ^ 0) (M * K') (C'', 0)).1 +
              externalDeterminant (chamberDeterminantTerm ρ L M K' 0 μ q αχ) X
                (connectionScale L (L ^ 0) (M * K') (C'', 0)).1))
        (fun (Y : Finset (Fin 3 → ZMod K'))
            (ζ' : (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ) ×
              (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ)) ↦
          reblockFamily 𝒳 (fun X : Finset (Fin 3 → ZMod (L * K')) ↦ X.image (torusCoarse L K')) f
              (connectionScale L (L ^ 0) (M * K'))
              (fun X ζ ↦ algebraMap ℂ (ExteriorAlgebra ℂ (G → ℂ))
                (determinantShift (chamberDeterminantTerm ρ L M K' 0 μ q αχ) X ζ)) Y ζ' +
            levelZeroScaledCorrection chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
              (fun x : Fin 3 → ZMod (L ^ 0 * (L * (M * K'))) ↦
                torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L μ chamberGammaFive
              (1 / (L : ℝ)) (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1
                ZMod.torusLift) q α αχ m 𝒳 bE p₀ wl 𝒳 𝒳 𝒳 Y ζ')
        (levelZeroStepActivity_mem_even chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (ZMod.torusCast (L ^ 0 * (L * (M * K')))) (fun x : Fin 3 → ZMod (L ^ 0 * (L * (M * K'))) ↦
            torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L μ
            chamberGammaFive (1 / (L : ℝ))
          (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) q α αχ m
          𝒳 bE p₀ wl 𝒳 𝒳 𝒳 f (chamberDeterminantTerm ρ L M K' 0 μ q αχ))
        A' C' ∧
      (∃ E ∈ chamberRealActivitySpace (L * L ^ 0) (M * K') M K' ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε θ
            κ ((L : ℝ) * M),
          E.1 = restrictFamily (connectionDomain (ι := Fin 3) (L * L ^ 0) (M * K') M ((L : ℝ) * M)
              θ (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 1)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 2)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 3)
              (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 2 * ε))
              (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 3 * ε)))
            (fun Y ζ ↦ reblockFamily 𝒳 (fun X ↦ X.image (torusCoarse L K')) f
                (connectionScale L (L ^ 0) (M * K'))
                (fun X ζ ↦ algebraMap ℂ (ExteriorAlgebra ℂ (G → ℂ))
                  (determinantShift (chamberDeterminantTerm ρ L M K' 0 μ q αχ) X ζ)) Y ζ +
              levelZeroScaledCorrection chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
                (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
                (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L μ
                chamberGammaFive (1 / (L : ℝ))
                (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) q
                α αχ m 𝒳 bE p₀ wl 𝒳 𝒳 𝒳 Y ζ) ∧
          activityNorm (fun g : ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M)
              (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦ activityLegWeight
                (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 / 4 : ℝ))
                (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 / 4 + ε)) (ofLex g).1) κ (size K') Set.univ
            E.1 ≤ ENNReal.ofReal (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (1 / 4 - 2 * ε) +
              q ^ (1 / 4 - 6 * ε))) ∧
      (L : ℂ) ^ 3 * (εv + (sliceBoxEnergy (Fin 3) L κb (M * K') p₀ : ℂ)) - (L : ℂ) ^ 3 * εv =
        (((L : ℝ) ^ 3 * sliceBoxEnergy (Fin 3) L κb (M * K') p₀ : ℝ) : ℂ) ∧
      0 ≤ (L : ℝ) ^ 3 * sliceBoxEnergy (Fin 3) L κb (M * K') p₀ ∧
      (L : ℝ) ^ 3 * sliceBoxEnergy (Fin 3) L κb (M * K') p₀ ≤ (L : ℝ) ^ 3 * q ^ 7 := by
  refine (exists_chargeCeiling_levelZeroStepActivity_mem_chamberRealActivitySpace ρ hρ hρ1 hκ L
    hLo hL5 hLκ hθ hθ1 hb hε hε' hαh0 hαh1).elim fun γd hγ ↦ hγ.2.elim fun a' ha ↦
      ⟨γd, hγ.1, a', ha.1, ha.2.1, ?_⟩
  have H₂ := exists_pow_chargeCeiling_stepTransform_eq_chamberInputDensity_levelZero (κb := κb)
    (G := G) hρ hρ1 L hLo hL5 hε hε' bE hθ hθ1 p
  filter_upwards [ha.2.2, H₂] with M hM₁ hM₂
  intro hM0
  refine (@hM₁ hM0 p).elim fun ē₁ hē₁ ↦ (@hM₂ hM0).elim fun ē₂ hē₂ ↦
    ⟨min (min ē₁ ē₂) 1, lt_min (lt_min hē₁.1 hē₂.1) one_pos, fun q hq hqē ↦ ?_⟩
  have hq₁ : q ≤ ē₁ := hqē.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hq₂ : q ≤ ē₂ := hqē.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hq₃ : q ≤ 1 := hqē.trans (min_le_right _ _)
  have H₂q := hē₂.2 q hq hq₂
  refine ⟨H₂q.1, ?_⟩
  intro CF CPph γw hγw hCF hcal hfix K' _ hK' hK'o hvol μ hμ hμ1 αχ hαχ α hα εv m hm hmr 𝔓 _ _ _ _
    p₀ _ hp₀ A' C' h₀ h₁ htw h hT' h' B hB 𝒳 h𝒳 wl _ _ hwl ζ₀ hζ₀ hA' hC' lblk hlblk φ hφ u hu Ψ hΨ
    f cube
  subst hp₀
  have hχ2 : ∀ I, Complex.exp (Complex.I * q * αχ I) ^ 2 = 1 := fun I ↦ by
    have h1 := hαχ (Set.powersetCard.ofSingleton.symm I)
    rw [Equiv.apply_symm_apply] at h1
    rw [h1]
    norm_num
  have hanti : ∀ i, chamberGammaFive * chamberGamma i * chamberGammaFive = -chamberGamma i :=
    fun i ↦ by
      rw [chamberGammaFive_mul_chamberGamma, Matrix.neg_mul, Matrix.mul_assoc,
        chamberGammaFive_mul_self, Matrix.mul_one]
  have h0 := H₂q.2 K' hK' μ hμ hμ1 αχ hχ2 chamberGammaFive isHermitian_chamberGammaFive
    chamberGammaFive_mul_self hanti α hα εv m hm 𝔓 ((-Real.log q) ^ p) rfl A' C' h₀ h₁ htw h hT' h'
    B hB h𝒳 wl hwl ζ₀ hζ₀ hA' hC' lblk hlblk φ hφ u hu Ψ hΨ f cube
  have hE := hē₁.2 q hq hq₁ CF CPph γw hγw hCF hcal K' μ hμ.le hμ1 hK' hK'o hvol α hα αχ hαχ m hm
    hmr h𝒳 h𝒳 h𝒳 h𝒳 wl hwl f
  rw [← one_div (L : ℝ)] at hE
  have hδ := sliceBoxEnergy_rpow_neg_log_nonneg_and_le_pow_seven bE (M * K') hq hq₃ hfix
  have hL3 : (0 : ℝ) ≤ (L : ℝ) ^ 3 := pow_nonneg (Nat.cast_nonneg L) 3
  refine ⟨h0, hE, ?_, mul_nonneg hL3 hδ.1, mul_le_mul_of_nonneg_left (hδ.2.1.trans hδ.2.2) hL3⟩
  push_cast
  ring

end LevelZeroStepMoreover

end AbelianGauge
