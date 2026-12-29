/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepExactIdentityChamber
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepMarginal

/-!
# The exact and the integrated identities of the step at `k ≥ 1` (the frozen typing)

QED3.tex 31a47c5 eq:rgnl-exact-step (l.12702–12706) and eq:rgnl-integrated-step (l.12709–12715)
of thm:rgnl-current-step at `k ≥ 1`, in the frozen typing of the consumers (W/lanes/c9det/r7/
ExIn.lean, `(EX)` and `(IN)`, source order `∀ κ`), at the native chamber data.

* `eventually_stepTransform_chamberInputDensity_eq_succ`: `(EX)`.
* `eventually_chamberTerminalDensity_succ_eq_setIntegral`: `(IN)`, from `(EX)` and the marginal
  of the step
  (`exists_chargeCeiling_chamberTerminalDensity_succ_eq_setIntegral_of_stepTransform_eq`).
* `exists_chargeCeiling_chamberStep_exactIdentity_data_ne_zero`: the hypotheses of the native
  instance hold jointly at a nonzero background `A'` and a nonzero activity `𝓔`.

Nothing here is named after thm:rgnl-current-step: its "Moreover" sentence and its level-zero
sentence (l.12717–12741) are not typed here.

## References

* QED3.tex 31a47c5: l.11236–11268, l.12695–12847.
-/

@[expose] public section

noncomputable section

open Finset Matrix ExteriorAlgebra

namespace AbelianGauge

section IntegratedIdentity

open Function Metric ExteriorAlgebra CubicalCell Parametrix ChamberDirac AffineSignedPerm
  Localization Extraction Polymer SimpleGraph MeasureTheory ProbabilityTheory EuclideanSpace
  ExteriorAlgebra.WeightedEven Filter Matrix LatticeGauge LatticeGauge.Abelian

/-- **The exact identity of the step at `k ≥ 1`, at every rate: the frozen typing `(EX)`**
(W/lanes/c9det/r7/ExIn.lean; QED3.tex 31a47c5 eq:rgnl-exact-step l.12702–12706,
`T_k^x 𝓕_k^x[ε^v, m, 𝓔] = 𝓕_{k+1}^x[ε^{v,+}, m⁺, 𝓔⁺]` with `𝔓_k` on the left and `𝔓_{k+1}` on the
right).
LABEL RV118-b (review RV118, coordinator ruling 39): "AS PRINTED at k ≥ 1, IN AN
EXISTENTIAL FRAME. QED3.tex 31a47c5 eq:rgnl-exact-step l.12702–12706 (eq:rgnl-integrated-step
l.12709–12715) with eq:rgnl-full-step l.12650–12664, at the native chamber data. WEAKER THAN THE
PRINT, first: k ≥ 1 (the print: every k ≥ 0, 𝓔 = 0 at k = 0); the cube threshold (M = L^j
eventually) and the charge ceiling are existential, in the print's order of choice (κ, then M, then
the ceiling: l.11236–11264, l.6250–6252); that the printed conditions l.11240–11268 imply them is
not shown (the ceiling contains the reading of l.9540–9545 of route step B3). CARRIER OBJECTS:
E^d = chamberDeterminantTerm (the carrier's block convention, Divergences DEF-W111-CHAR (a)); the
weight w_W = 1 of chamberActivityLogarithm (pinned). AS PRINTED: the antiperiodic character
(l.8572–8576); other characters OPEN. GENERALISATION: every box radius 0 < p₀ ≤ q^{−ε/4} (the
print: p_{0,k} = (−log e_k)^{p₀} with 12 exp(−p²/2) ≤ e⁷, l.6237–6239, l.11249–11250); ℓ ≥ M v_k²
(the print: ℓ ≥ M r_k, l.11205, l.8441–8442). The hypotheses the proof does not use are hypotheses
of the print." The hypotheses of the frozen typing that the proof does not use (the reflection
eigenbasis, `q < 1`, the explicit charge conditions, `K'` odd with `K' = L K''`, the volume
condition, the reality of `𝓔`, `ρ < 1`) are kept as typed. Proof:
`eventually_stepTransform_chamberInputDensity_eq_succ_chamberStep` at the rate `κ`. -/
theorem eventually_stepTransform_chamberInputDensity_eq_succ :
    ∀ (ρ : ℝ), 0 < ρ → ρ < 1 →
    ∀ (L : ℕ) [NeZero L], Odd L → 4 ^ 8 ≤ L → (2400 : ℝ) ≤ (L : ℝ) ^ (1 / 8 - 3 / 400 : ℝ) →
    ∀ (ε : ℝ), 0 < ε → ε ≤ 1 / 200 →
    ∀ (α : ℝ), 1 - ε < α → α < 1 →
    ∀ {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)),
      IsReflectionEigenbasis bE →
    ∀ (κ : ℝ), 7 * decay₀ + 7 ≤ κ → κ ≤ L * (κ - 6 * decay₀ - 4) - 1 →
    ∀ᶠ M in Filter.map (L ^ ·) Filter.atTop, ∀ [NeZero M], ∃ ē₀ : ℝ, 0 < ē₀ ∧
    ∀ (q : ℝ), 0 < q → (L : ℝ) ^ (1 / 2 : ℝ) * q ≤ ē₀ →
      q < 1 → (q ^ ε ≤ 1 / 4 ∧ q ^ (1 / 4 : ℝ) + q ^ ε ≤ 1 ∧
        4 * q ^ (1 / 4 + 2 * ε) + 2 * q ^ (3 * ε) ≤ 1) →
      (8 * q ^ (3 / 4 - 7 * ε / 2) ≤ 1 ∧ (8 / 3 : ℝ) ≤ (L : ℝ) ^ (3 / 4 : ℝ)) →
    ∀ (k K' K'' : ℕ) [NeZero K'], 1 ≤ k → Odd K' → 13 ≤ K' → Odd K'' → 13 ≤ K'' →
      K' = L * K'' → Real.log q ^ 2 ≤ L * K' →
    ∀ (p₀ : ℝ) [Fact (0 < p₀)], p₀ ≤ q ^ (-ε / 4) →
    ∀ (μk m₀ : ℝ), μk = L ^ k * m₀ → 0 < μk → μk ≤ 1 / L →
    ∀ (αχ : Set.powersetCard (Fin 3) 1 → ℝ), (∀ I, Complex.exp (Complex.I * q * αχ I) = -1) →
    ∀ [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
      [LinearOrder ((Fin 3 → ZMod (M * K')) × (Fin 2 ⊕ Fin 2))]
      [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
      [LinearOrder (ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2))]
      [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))))],
    ∀ [Fact (∀ j, 0 < legWeight (N := L ^ k * (L * (M * K'))) (sc := L ^ k * M)
        (s := Fin 2 ⊕ Fin 2) (B₁ := Fin 3 → ZMod (L * (M * K')))
        (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
        (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4) j)]
      [Fact (∀ g, 0 < Sum.elim (fun _ ↦ (1 : ℝ)) (legWeight (N := L ^ k * (L * (M * K')))
        (sc := L ^ k * M) (s := Fin 2 ⊕ Fin 2) (B₁ := Fin 3 → ZMod (L * (M * K')))
        (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
        (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4))
        (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))],
    ∀ (εv m : ℝ)
      (𝔓 : Finset (Fin 3 → ZMod (L * K')) →
        (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) → ℂ)
      (𝓔 : Finset (Fin 3 → ZMod (L * K')) →
        connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M ((L : ℝ) * M) α
          (connectionThreshold q ε 1) (connectionThreshold q ε 2) (connectionThreshold q ε 3)
          (q ^ (-1 + 2 * ε)) (q ^ (-1 + 3 * ε)) →
          ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
            Fin 2 → ℂ)),
    ∀ (h𝓔K : 𝓔 ∈ chamberActivitySpace (L ^ k) (L * (M * K')) M (L * K') q ε α κ ((L : ℝ) * M)),
    IsRealFamily (chamberReality (chamberGammaFive * (Complex.I • chamberGamma 1)))
      (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M ((L : ℝ) * M) α
        (connectionThreshold q ε 1) (connectionThreshold q ε 2) (connectionThreshold q ε 3)
        (q ^ (-1 + 2 * ε)) (q ^ (-1 + 3 * ε))) (extendFamily _ 𝓔) →
    activityNorm (fun g : ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M)
        (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦ activityLegWeight (q ^ (-1 / 4 : ℝ)) (q ^ (-1 / 4 + ε))
          (ofLex g).1) κ (size (L * K')) Set.univ 𝓔 ≤
      ENNReal.ofReal (q ^ (1 / 4 - 7 * ε)) →
    |m| ≤ q ^ (3 / 4 - 8 * ε) →
    ∀ (A' : LatticeLink (Fin 3 → ZMod (M * K')) (Fin 3) → ℝ),
      A' ∈ chamberPhotonDomain L (k + 1) (M * K') (L * L ^ k) (by ring) M
        ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε α →
    ∀ (C' : LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ),
      C' ∈ differenceDomain (ι := Fin 3) (L * L ^ k)
        (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 2 * ε)) (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 3 * ε)) →
    haveI : DecidablePred fun S : Finset (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M)
        (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) ↦ S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false :=
      fun _ ↦ @instDecidableAnd _ _ inferInstance Finset.decidableDforallFinset
    ∃ h𝓔p : ∀ Y ζ,
        stepActivity (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
            cubeIndex (L ^ k * M) (L * K') x.1)
          (fun a ↦ toLex (Sum.inl a, 0)) (fun a ↦ toLex (Sum.inl a, 1))
          (fun S : Finset (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
            Fin 2) ↦ S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false)
          (connectedPolymers (L * K')) (fun X ↦ X.image (torusCoarse L K'))
          (chamberLegScaling (show L ^ k * (L * (M * K')) = L * L ^ k * (M * K') by ring)
            (show L ^ k * M ≤ L * L ^ k * M by
              rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α)
          (connectionScale L (L ^ k) (M * K')) (smallPolymers (L * K') L)
          (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) (polymerLiftSign (L ^ k * M) (L * K'))
          (fun X ζ ↦ chamberChainImg (show L ^ k * M * (L * K') = L ^ k * (L * (M * K')) by ring)
            (L ^ k) q α (polymerLiftSign (L ^ k * M) (L * K')) X ζ)
          (chamberDeterminantTerm ρ L M K' k m₀ q αχ)
          (fun X ζ ↦ chamberActivityLogarithm ![6, 6 * √2, 6 * √2, 6] ρ L α bE M k K' m₀ q αχ
            (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) (connectedPolymers (L * K')) p₀ 1
            (legWeight (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
              (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4))
            (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
            (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K')))
            (connectedPolymers (L * K')) (connectedPolymers (L * K')) (m : ℂ)
            𝓔 X ζ) (extendFamily _ 𝓔) Y ζ ∈
          CliffordAlgebra.even (0 : QuadraticForm ℂ _),
      stepTransform (s := Fin 2 ⊕ Fin 2) 1 p₀ (torusBlockIndex L (M * K'))
          (chamberStepBlockPhase L k (M * K') q αχ A' C') (1 / L) L
          (chamberStepOutgoingPhase L k (M * K') q A')
          (fun ζ ↦ chamberInputDensity ρ μk L k (L * (M * K')) (L ^ k * M) rfl
            (fun x ↦ cubeIndex (L ^ k * M) (L * K') x.1) q α αχ (εv : ℂ) (m : ℂ)
            (connectedPolymers (L * K')) 𝔓 (extendFamily _ 𝓔)
            (extendFamily_mem_even_of_mem_chamberActivitySpace h𝓔K)
            (chamberBlockField L (M * K') k bE A' ζ)
            (connectionScale L (L ^ k) (M * K') (C', 0)).1) =
        chamberInputDensity ρ (L * μk) L (k + 1) (M * K') (L * L ^ k * M)
          (show L * L ^ k * (M * K') = L ^ (k + 1) * (M * K') by ring)
          (fun x ↦ cubeIndex (L * L ^ k * M) K' x.1) ((L : ℝ) ^ (1 / 2 : ℝ) * q) α
          ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ)
          ((L : ℂ) ^ 3 * ((εv : ℂ) +
            chamberVacuumExtraction L k M K' (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48)
              𝓔 +
            (sliceBoxEnergy (Fin 3) L κb (M * K') p₀ : ℂ)))
          ((L : ℂ) * ((m : ℂ) +
            chamberMassExtraction L k M K' (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48)
              𝓔))
          (connectedPolymers K')
          (chamberExternalStep ρ L M K' k m₀ q αχ (connectedPolymers (L * K')) 𝔓)
          (stepActivity (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
              cubeIndex (L ^ k * M) (L * K') x.1)
            (fun a ↦ toLex (Sum.inl a, 0)) (fun a ↦ toLex (Sum.inl a, 1))
            (fun S : Finset (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
              Fin 2) ↦ S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false)
            (connectedPolymers (L * K')) (fun X ↦ X.image (torusCoarse L K'))
            (chamberLegScaling (show L ^ k * (L * (M * K')) = L * L ^ k * (M * K') by ring)
              (show L ^ k * M ≤ L * L ^ k * M by
                rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α)
            (connectionScale L (L ^ k) (M * K')) (smallPolymers (L * K') L)
            (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) (polymerLiftSign (L ^ k * M) (L * K'))
            (fun X ζ ↦ chamberChainImg (show L ^ k * M * (L * K') = L ^ k * (L * (M * K')) by ring)
              (L ^ k) q α (polymerLiftSign (L ^ k * M) (L * K')) X ζ)
            (chamberDeterminantTerm ρ L M K' k m₀ q αχ)
            (fun X ζ ↦ chamberActivityLogarithm ![6, 6 * √2, 6 * √2, 6] ρ L α bE M k K' m₀ q αχ
              (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) (connectedPolymers (L * K')) p₀ 1
              (legWeight (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
                (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4))
              (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
              (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K')))
              (connectedPolymers (L * K')) (connectedPolymers (L * K')) (m : ℂ)
              𝓔 X ζ) (extendFamily _ 𝓔))
          h𝓔p A' C' := by
  intro ρ hρ hρ1 L _ hL hL8 _ ε hε hε' α hα hα1 κb _ bE _ κ hκ hκL
  filter_upwards [eventually_stepTransform_chamberInputDensity_eq_succ_chamberStep hρ hρ1.le L hL
    hL8 hε hε' (by linarith) hα1 bE κ hκ hκL] with M hM
  intro _
  obtain ⟨ē₀, hē₀, H⟩ := @hM ‹_›
  exact ⟨ē₀, hē₀, fun q hq hqē _ _ _ k K' _ _ hk _ hK' _ _ _ _ p₀ _ hp₀ μ m₀ hμ hμ0 hμ1 αχ hχ
    _ _ _ _ _ _ _ εv m 𝔓 𝓔 h𝓔K _ hn hm A' hA' C' hC' ↦ H q hq hqē k K' hk hK' p₀ hp₀ μ m₀ hμ hμ0
    hμ1 αχ hχ εv m 𝔓 𝓔 h𝓔K hn hm A' hA' C' hC'⟩

/-- **The integrated identity of the step at `k ≥ 1`, at every rate: the frozen typing `(IN)`**
(W/lanes/c9det/r7/ExIn.lean; QED3.tex 31a47c5 eq:rgnl-integrated-step l.12709–12715,
`y_{k+1}^x(A'; 𝒞') = ∫_{Box_k} dμ_I(ζ) y_k^x(A_k^min(A') + Sq_k ζ; 𝒞'_L)` with the unnormalised
`μ_I` on the box, l.12711–12713, and the data and scalar family of each level).
LABEL RV118-b (review RV118, coordinator ruling 39): "AS PRINTED at k ≥ 1, IN AN
EXISTENTIAL FRAME. QED3.tex 31a47c5 eq:rgnl-exact-step l.12702–12706 (eq:rgnl-integrated-step
l.12709–12715) with eq:rgnl-full-step l.12650–12664, at the native chamber data. WEAKER THAN THE
PRINT, first: k ≥ 1 (the print: every k ≥ 0, 𝓔 = 0 at k = 0); the cube threshold (M = L^j
eventually) and the charge ceiling are existential, in the print's order of choice (κ, then M, then
the ceiling: l.11236–11264, l.6250–6252); that the printed conditions l.11240–11268 imply them is
not shown (the ceiling contains the reading of l.9540–9545 of route step B3). CARRIER OBJECTS:
E^d = chamberDeterminantTerm (the carrier's block convention, Divergences DEF-W111-CHAR (a)); the
weight w_W = 1 of chamberActivityLogarithm (pinned). AS PRINTED: the antiperiodic character
(l.8572–8576); other characters OPEN. GENERALISATION: every box radius 0 < p₀ ≤ q^{−ε/4} (the
print: p_{0,k} = (−log e_k)^{p₀} with 12 exp(−p²/2) ≤ e⁷, l.6237–6239, l.11249–11250); ℓ ≥ M v_k²
(the print: ℓ ≥ M r_k, l.11205, l.8441–8442). The hypotheses the proof does not use are hypotheses
of the print." Proof: the native exact identity
`eventually_stepTransform_chamberInputDensity_eq_succ_chamberStep` and the marginal of the step
(`exists_chargeCeiling_chamberTerminalDensity_succ_eq_setIntegral_of_stepTransform_eq`, l.12843–
12847), their frames merged along `M = L^j` (`eventually_chamberInverse_conditions`). -/
theorem eventually_chamberTerminalDensity_succ_eq_setIntegral :
    ∀ (ρ : ℝ), 0 < ρ → ρ < 1 →
    ∀ (L : ℕ) [NeZero L], Odd L → 4 ^ 8 ≤ L → (2400 : ℝ) ≤ (L : ℝ) ^ (1 / 8 - 3 / 400 : ℝ) →
    ∀ (ε : ℝ), 0 < ε → ε ≤ 1 / 200 →
    ∀ (α : ℝ), 1 - ε < α → α < 1 →
    ∀ {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)),
      IsReflectionEigenbasis bE →
    ∀ (κ : ℝ), 7 * decay₀ + 7 ≤ κ → κ ≤ L * (κ - 6 * decay₀ - 4) - 1 →
    ∀ᶠ M in Filter.map (L ^ ·) Filter.atTop, ∀ [NeZero M], ∃ ē₀ : ℝ, 0 < ē₀ ∧
    ∀ (q : ℝ), 0 < q → (L : ℝ) ^ (1 / 2 : ℝ) * q ≤ ē₀ →
      q < 1 → (q ^ ε ≤ 1 / 4 ∧ q ^ (1 / 4 : ℝ) + q ^ ε ≤ 1 ∧
        4 * q ^ (1 / 4 + 2 * ε) + 2 * q ^ (3 * ε) ≤ 1) →
      (8 * q ^ (3 / 4 - 7 * ε / 2) ≤ 1 ∧ (8 / 3 : ℝ) ≤ (L : ℝ) ^ (3 / 4 : ℝ)) →
    ∀ (k K' K'' : ℕ) [NeZero K'], 1 ≤ k → Odd K' → 13 ≤ K' → Odd K'' → 13 ≤ K'' →
      K' = L * K'' → Real.log q ^ 2 ≤ L * K' →
    ∀ (p₀ : ℝ) [Fact (0 < p₀)], p₀ ≤ q ^ (-ε / 4) →
    ∀ (μk m₀ : ℝ), μk = L ^ k * m₀ → 0 < μk → μk ≤ 1 / L →
    ∀ (αχ : Set.powersetCard (Fin 3) 1 → ℝ), (∀ I, Complex.exp (Complex.I * q * αχ I) = -1) →
    ∀ [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
      [LinearOrder ((Fin 3 → ZMod (M * K')) × (Fin 2 ⊕ Fin 2))]
      [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
      [LinearOrder (ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2))]
      [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))))],
    ∀ [Fact (∀ j, 0 < legWeight (N := L ^ k * (L * (M * K'))) (sc := L ^ k * M)
        (s := Fin 2 ⊕ Fin 2) (B₁ := Fin 3 → ZMod (L * (M * K')))
        (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
        (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4) j)]
      [Fact (∀ g, 0 < Sum.elim (fun _ ↦ (1 : ℝ)) (legWeight (N := L ^ k * (L * (M * K')))
        (sc := L ^ k * M) (s := Fin 2 ⊕ Fin 2) (B₁ := Fin 3 → ZMod (L * (M * K')))
        (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
        (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4))
        (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))],
    ∀ (εv m : ℝ)
      (𝔓 : Finset (Fin 3 → ZMod (L * K')) →
        (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) → ℂ)
      (𝓔 : Finset (Fin 3 → ZMod (L * K')) →
        connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M ((L : ℝ) * M) α
          (connectionThreshold q ε 1) (connectionThreshold q ε 2) (connectionThreshold q ε 3)
          (q ^ (-1 + 2 * ε)) (q ^ (-1 + 3 * ε)) →
          ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
            Fin 2 → ℂ)),
    ∀ (h𝓔K : 𝓔 ∈ chamberActivitySpace (L ^ k) (L * (M * K')) M (L * K') q ε α κ ((L : ℝ) * M)),
    IsRealFamily (chamberReality (chamberGammaFive * (Complex.I • chamberGamma 1)))
      (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M ((L : ℝ) * M) α
        (connectionThreshold q ε 1) (connectionThreshold q ε 2) (connectionThreshold q ε 3)
        (q ^ (-1 + 2 * ε)) (q ^ (-1 + 3 * ε))) (extendFamily _ 𝓔) →
    activityNorm (fun g : ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M)
        (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦ activityLegWeight (q ^ (-1 / 4 : ℝ)) (q ^ (-1 / 4 + ε))
          (ofLex g).1) κ (size (L * K')) Set.univ 𝓔 ≤
      ENNReal.ofReal (q ^ (1 / 4 - 7 * ε)) →
    |m| ≤ q ^ (3 / 4 - 8 * ε) →
    ∀ (A' : LatticeLink (Fin 3 → ZMod (M * K')) (Fin 3) → ℝ),
      A' ∈ chamberPhotonDomain L (k + 1) (M * K') (L * L ^ k) (by ring) M
        ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε α →
    ∀ (C' : LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ),
      C' ∈ differenceDomain (ι := Fin 3) (L * L ^ k)
        (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 2 * ε)) (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 3 * ε)) →
    haveI : DecidablePred fun S : Finset (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M)
        (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) ↦ S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false :=
      fun _ ↦ @instDecidableAnd _ _ inferInstance Finset.decidableDforallFinset
    ∃ h𝓔p : ∀ Y ζ,
        stepActivity (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
            cubeIndex (L ^ k * M) (L * K') x.1)
          (fun a ↦ toLex (Sum.inl a, 0)) (fun a ↦ toLex (Sum.inl a, 1))
          (fun S : Finset (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
            Fin 2) ↦ S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false)
          (connectedPolymers (L * K')) (fun X ↦ X.image (torusCoarse L K'))
          (chamberLegScaling (show L ^ k * (L * (M * K')) = L * L ^ k * (M * K') by ring)
            (show L ^ k * M ≤ L * L ^ k * M by
              rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α)
          (connectionScale L (L ^ k) (M * K')) (smallPolymers (L * K') L)
          (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) (polymerLiftSign (L ^ k * M) (L * K'))
          (fun X ζ ↦ chamberChainImg (show L ^ k * M * (L * K') = L ^ k * (L * (M * K')) by ring)
            (L ^ k) q α (polymerLiftSign (L ^ k * M) (L * K')) X ζ)
          (chamberDeterminantTerm ρ L M K' k m₀ q αχ)
          (fun X ζ ↦ chamberActivityLogarithm ![6, 6 * √2, 6 * √2, 6] ρ L α bE M k K' m₀ q αχ
            (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) (connectedPolymers (L * K')) p₀ 1
            (legWeight (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
              (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4))
            (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
            (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K')))
            (connectedPolymers (L * K')) (connectedPolymers (L * K')) (m : ℂ)
            𝓔 X ζ) (extendFamily _ 𝓔) Y ζ ∈
          CliffordAlgebra.even (0 : QuadraticForm ℂ _),
      chamberTerminalDensity ρ (L * μk) L (k + 1) (M * K') (L * L ^ k * M)
          (show L * L ^ k * (M * K') = L ^ (k + 1) * (M * K') by ring)
          (fun x ↦ cubeIndex (L * L ^ k * M) K' x.1) ((L : ℝ) ^ (1 / 2 : ℝ) * q) α
          ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ)
          ((L : ℂ) ^ 3 * ((εv : ℂ) +
            chamberVacuumExtraction L k M K' (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48)
              𝓔 +
            (sliceBoxEnergy (Fin 3) L κb (M * K') p₀ : ℂ)))
          ((L : ℂ) * ((m : ℂ) +
            chamberMassExtraction L k M K' (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48)
              𝓔))
          (connectedPolymers K')
          (chamberExternalStep ρ L M K' k m₀ q αχ (connectedPolymers (L * K')) 𝔓)
          (stepActivity (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
              cubeIndex (L ^ k * M) (L * K') x.1)
            (fun a ↦ toLex (Sum.inl a, 0)) (fun a ↦ toLex (Sum.inl a, 1))
            (fun S : Finset (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
              Fin 2) ↦ S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false)
            (connectedPolymers (L * K')) (fun X ↦ X.image (torusCoarse L K'))
            (chamberLegScaling (show L ^ k * (L * (M * K')) = L * L ^ k * (M * K') by ring)
              (show L ^ k * M ≤ L * L ^ k * M by
                rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α)
            (connectionScale L (L ^ k) (M * K')) (smallPolymers (L * K') L)
            (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) (polymerLiftSign (L ^ k * M) (L * K'))
            (fun X ζ ↦ chamberChainImg (show L ^ k * M * (L * K') = L ^ k * (L * (M * K')) by ring)
              (L ^ k) q α (polymerLiftSign (L ^ k * M) (L * K')) X ζ)
            (chamberDeterminantTerm ρ L M K' k m₀ q αχ)
            (fun X ζ ↦ chamberActivityLogarithm ![6, 6 * √2, 6 * √2, 6] ρ L α bE M k K' m₀ q αχ
              (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) (connectedPolymers (L * K')) p₀ 1
              (legWeight (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
                (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4))
              (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
              (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K')))
              (connectedPolymers (L * K')) (connectedPolymers (L * K')) (m : ℂ)
              𝓔 X ζ) (extendFamily _ 𝓔))
          h𝓔p A' C' =
        ∫ ζ in Set.univ.pi fun _ ↦ Set.Icc (-p₀) p₀,
          chamberTerminalDensity ρ μk L k (L * (M * K')) (L ^ k * M) rfl
            (fun x ↦ cubeIndex (L ^ k * M) (L * K') x.1) q α αχ (εv : ℂ) (m : ℂ)
            (connectedPolymers (L * K')) 𝔓 (extendFamily _ 𝓔)
            (extendFamily_mem_even_of_mem_chamberActivitySpace h𝓔K)
            (chamberBlockField L (M * K') k bE A' ζ)
            (connectionScale L (L ^ k) (M * K') (C', 0)).1
          ∂(Measure.pi fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') ↦
            gaussianReal 0 1) := by
  intro ρ hρ hρ1 L _ hL hL8 _ ε hε hε' α hα hα1 κb _ bE _ κ hκ hκL
  have hL5 : 5 ≤ L := le_trans (by norm_num) hL8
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
  obtain ⟨ēI, hēI, MI, HI⟩ :=
    exists_chargeCeiling_chamberTerminalDensity_succ_eq_setIntegral_of_stepTransform_eq L hρ hL
      hL38 hε hε' (by linarith) hα1 bE
  filter_upwards [eventually_chamberInverse_conditions hL hL5 MI,
    eventually_stepTransform_chamberInputDensity_eq_succ_chamberStep hρ hρ1.le L hL hL8 hε hε'
      (by linarith) hα1 bE κ hκ hκL] with M hM HX
  intro _
  obtain ⟨h9, hLM, hodd, h4, hM₀⟩ := hM
  obtain ⟨ēX, hēX, HX⟩ := @HX ‹_›
  refine ⟨min ēX ēI, lt_min hēX hēI, fun q hq hqē _ _ _ k K' _ _ hk _ hK' _ _ _ _ p₀ _ hp₀ μ m₀
    hμ hμ0 hμ1 αχ hχ _ _ _ _ _ _ _ εv m 𝔓 𝓔 h𝓔K _ hn hm A' hA' C' hC' ↦ ?_⟩
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  have hq' : q ≤ min ēX ēI :=
    (le_mul_of_one_le_left hq.le (Real.one_le_rpow hL1 (by norm_num))).trans hqē
  obtain ⟨h𝓔p, hEX⟩ := HX q hq (hqē.trans (min_le_left _ _)) k K' hk hK' p₀ hp₀ μ m₀ hμ hμ0 hμ1
    αχ hχ εv m 𝔓 𝓔 h𝓔K hn hm A' hA' C' hC'
  exact ⟨h𝓔p, HI q hq (hq'.trans (min_le_right _ _)) M k K' hk h9 hK' hLM hodd h4 hM₀ p₀ hp₀ A'
    hA' C' hC' αχ μ hμ0.le (hμ1.trans ((div_le_one hL0).2 hL1)) (εv : ℂ) (m : ℂ)
    (connectedPolymers (L * K')) 𝔓 κ 𝓔 h𝓔K _ _ _ _ _ h𝓔p hEX⟩

/-- **The hypotheses of the exact identity hold jointly at nonzero data** (a witness for
`eventually_stepTransform_chamberInputDensity_eq_succ_chamberStep` and the frozen `(EX)`, `(IN)`):
below a charge ceiling, at every odd cube side `M ≥ 9` (every `M = L^j`, `j ≥ 2`), level `k`,
`K' ≥ 13` and rate `κ`, there are a NONZERO background `A' ∈ Dom_{k+1}`, the external connection
`𝒞' = 0 ∈ 𝔛_{k+1}`, a NONZERO activity `𝓔 ∈ K_k^x(κ)` in the ball `‖𝓔‖ ≤ q^{1/4-7ε}`, an
antiperiodic character `α_χ = π/q` and a mass `μ_k = L^k m₀ = 1/L` (with `ε^v = m = 0`, `𝔓_k = 0`
and `p₀ = q^{-ε/4}` the remaining hypotheses are immediate). Not witnessed: the hypotheses of the
frozen typing that the proof does not use (the reflection eigenbasis, the explicit charge
conditions, `K' = L K''`, the volume condition, the reality of `𝓔`). It does NOT show (review
RV118, finding 6): the reality of the nonzero `𝓔`; the frame of `(EX)` itself (its ceiling is
another; `q < 1`, the charge conditions, `K' = L K''`, the volume condition); that either side of
`(EX)` is nonzero. -/
theorem exists_chargeCeiling_chamberStep_exactIdentity_data_ne_zero (L : ℕ) [NeZero L]
    (hL : Odd L) (hL38 : (8 / 3 : ℝ) ≤ (L : ℝ) ^ (3 / 4 : ℝ)) {ε α : ℝ} (hε : 0 < ε)
    (hε' : ε ≤ 1 / 200) (hα0 : 0 ≤ α) (hα1 : α < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) :
    ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∀ q : ℝ, 0 < q → q ≤ ē₀ →
    ∀ (M k K' : ℕ) [NeZero M] [NeZero K']
      [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))],
      9 ≤ M → Odd M → 13 ≤ K' → ∀ κ : ℝ,
    (∃ A' : LatticeLink (Fin 3 → ZMod (M * K')) (Fin 3) → ℝ, A' ≠ 0 ∧
      A' ∈ chamberPhotonDomain L (k + 1) (M * K') (L * L ^ k) (by ring) M
        ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε α) ∧
    (0 : LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ) ∈
      differenceDomain (ι := Fin 3) (L * L ^ k)
        (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 2 * ε))
        (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 3 * ε)) ∧
    (∃ 𝓔 ∈ chamberActivitySpace (L ^ k) (L * (M * K')) M (L * K') q ε α κ ((L : ℝ) * M),
      𝓔 ≠ 0 ∧ activityNorm (fun g ↦ activityLegWeight (q ^ (-1 / 4 : ℝ)) (q ^ (-1 / 4 + ε))
        (ofLex g).1) κ (size (L * K')) Set.univ 𝓔 ≤ ENNReal.ofReal (q ^ (1 / 4 - 7 * ε))) ∧
    (∃ αχ : Set.powersetCard (Fin 3) 1 → ℝ, ∀ I, Complex.exp (Complex.I * q * αχ I) = -1) ∧
    (∃ μk m₀ : ℝ, μk = L ^ k * m₀ ∧ 0 < μk ∧ μk ≤ 1 / L) := by
  obtain ⟨ē, hē, hW⟩ := exists_chargeCeiling_stepTransform_hypotheses L hL hL38 hε hε' hα0 hα1 bE
  refine ⟨ē, hē, fun q hq hqē M k K' _ _ _ hM hMo hK' κ ↦ ?_⟩
  obtain ⟨A', hA'0, hA', -, hC'⟩ := hW q hq hqē M k K' hM hMo hK' κ
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq.ne'
  refine ⟨⟨A', hA'0, hA'⟩, hC',
    exists_ne_zero_mem_chamberActivitySpace_activityNorm_le (by ring) hL.pow hMo hq
      (Real.rpow_pos_of_pos hq _), ⟨fun _ ↦ Real.pi / q, fun I ↦ ?_⟩,
    ⟨1 / L, 1 / (L * (L : ℝ) ^ k), ?_, one_div_pos.2 hL0, le_rfl⟩⟩
  · have h : Complex.I * (q : ℂ) * ((Real.pi / q : ℝ) : ℂ) = Real.pi * Complex.I := by
      rw [Complex.ofReal_div]
      field_simp
    rw [h]
    exact Complex.exp_pi_mul_I
  · field_simp

end IntegratedIdentity

end AbelianGauge
